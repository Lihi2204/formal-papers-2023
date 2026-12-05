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

public import Papers.arxiv_2307_09853.ProductIdentities

/-!
# Matching Theta and Product Identities (`\eqref{rf1}`, `\eqref{rf11}`, `\eqref{rf2}`)

Proves `substAlgHom` compatibility for `seriesR1` and `seriesR2`, establishes the modulo-8
product/theta relations (including Weierstrass three-term identities, Ramanujan's modular
equations, and sign determination via constant coefficients), and proves `\eqref{rf1}`,
`\eqref{rf11}`, and `\eqref{rf2}` equating $R_1(q)$ and $R_2(q)$ to $f_1(q^2) - q f_3(q^2)$ and
$f_2(q^2) - q f_4(q^2)$.

## Main declarations

* `Papers.arxiv_2307_09853.substAlgHom_seriesR1`,
  `Papers.arxiv_2307_09853.substAlgHom_seriesR2`:
  `substAlgHom` compatibility for `seriesR1` and `seriesR2`.
* `Papers.arxiv_2307_09853.seriesR1_eq_f1_sub_q_mul_f3`: identity `\eqref{rf1}`.
* `Papers.arxiv_2307_09853.rf1_jPair_form`: $J_{r,16}/J_{r,64}$ form `\eqref{rf11}` of
  `\eqref{rf1}`.
* `Papers.arxiv_2307_09853.seriesR2_eq_f2_sub_q_mul_f4`: identity `\eqref{rf2}`.

## Source correspondence

`main.tex`: Section 4 (`\eqref{rf1}`–`\eqref{rf2}` and
`\eqref{rf11}`, lines 889–925).

## Formalization Notes

None (uses the mathematically intended `seriesR2` carrying `[q^2, -q^3, -q^3; q^8]_\infty`; see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries PowerSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Helpers and `substAlgHom` Compatibility for `seriesR1` and `seriesR2` -/

section HelpersAndSubst

private lemma orderTop_pow_pos' {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop)
    {m : ℕ} (hm : 0 < m) : 0 < (q ^ m).orderTop := by
  by_cases hq0 : q = 0
  · simp [hq0, hm.ne']
  · exact (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < ↑m)).trans_le (orderTop_pow_ge_nat hq0 hq m)

private lemma orderTop_pow_nonneg' {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 ≤ q.orderTop)
    (n : ℕ) : 0 ≤ (q ^ n).orderTop := by
  simpa using (nsmul_nonneg hq n).trans orderTop_nsmul_le_orderTop_pow

private lemma orderTop_mul_pos_nonneg {K : Type*} [Field K] {a b : K⸨X⸩}
    (ha : 0 < a.orderTop) (hb : 0 ≤ b.orderTop) : 0 < (a * b).orderTop :=
  (add_pos_of_pos_of_nonneg ha hb).trans_le orderTop_add_le_mul

private lemma order_zpow_eq' {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0) (n : ℤ) :
    (q ^ n).order = n * q.order := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, HahnSeries.order_pow, nsmul_eq_mul]
  | negSucc k =>
    have hinv : q ^ Int.negSucc k * q ^ (k + 1) = 1 := by
      rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero (k + 1) hq0)]
    have hmul := congrArg HahnSeries.order hinv
    rw [HahnSeries.order_mul (zpow_ne_zero _ hq0) (pow_ne_zero _ hq0),
      HahnSeries.order_pow, HahnSeries.order_one, nsmul_eq_mul] at hmul
    have h1 : (q ^ Int.negSucc k).order = -((k + 1 : ℕ) : ℤ) * q.order := by linarith
    rw [h1, Int.negSucc_eq]; push_cast; ring

private lemma two_ne_zero_laurent' {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (2 : K⸨X⸩) ≠ 0 := fun h0 ↦ h2 <| by
  have hC : (HahnSeries.C (2 : K) : K⸨X⸩) = 0 := by simpa only [map_ofNat] using h0
  have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) hC
  simpa [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] using hc

private lemma qBracket_pm_pow_ne_zero' {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {r m : ℕ} (hr0 : 0 < r) (hrm : r < m)
    {s : K⸨X⸩} (hs : s = 1 ∨ s = -1) : qBracket (s * q ^ r) (q ^ m) ≠ 0 := by
  have hqm : 0 < (q ^ m).orderTop := orderTop_pow_pos' hq (lt_trans hr0 hrm)
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hs_ord : s.order = 0 := by rcases hs with rfl | rfl <;> simp [HahnSeries.order_neg]
  rw [qBracket_ne_zero_iff (mul_ne_zero hs0 (pow_ne_zero r hq0)) (pow_ne_zero m hq0) hqm]
  intro n h
  have hqo : 0 < q.order := (zero_lt_orderTop_iff hq0).mp hq
  have hord := congrArg HahnSeries.order h
  rw [HahnSeries.order_mul hs0 (pow_ne_zero r hq0), hs_ord, zero_add,
    ← zpow_natCast q r, ← zpow_natCast q m, ← zpow_mul, order_zpow_eq' hq0,
    order_zpow_eq' hq0] at hord
  have heq : (r : ℤ) = (m : ℤ) * n := mul_right_cancel₀ hqo.ne' hord
  rcases le_or_gt n 0 with hn | hn <;> nlinarith

private lemma qBracket_pow_ne_zero' {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {r m : ℕ} (hr0 : 0 < r) (hrm : r < m) :
    qBracket (q ^ r) (q ^ m) ≠ 0 := by
  simpa using qBracket_pm_pow_ne_zero' hq0 hq hr0 hrm (Or.inl rfl)

private lemma qBracket_neg_pow_ne_zero' {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {r m : ℕ} (hr0 : 0 < r) (hrm : r < m) :
    qBracket (-q ^ r) (q ^ m) ≠ 0 := by
  simpa using qBracket_pm_pow_ne_zero' hq0 hq hr0 hrm (Or.inr rfl)

private lemma qBracket_neg_one_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {m : ℕ} (hm : 0 < m) :
    qBracket (-1) (q ^ m) ≠ 0 := by
  rw [qBracket_ne_zero_iff (by simp) (pow_ne_zero m hq0) (orderTop_pow_pos' hq hm)]
  intro n h
  have hqo : 0 < q.order := (zero_lt_orderTop_iff hq0).mp hq
  have hord := congrArg HahnSeries.order h
  rw [HahnSeries.order_neg, HahnSeries.order_one, ← zpow_natCast, ← zpow_mul,
    order_zpow_eq' hq0] at hord
  have hmn : (m : ℤ) * n = 0 := mul_right_cancel₀ hqo.ne' (by linarith)
  rcases mul_eq_zero.mp hmn with hm0 | hn0
  · exact absurd hm0 (by positivity)
  · subst hn0; rw [zpow_zero] at h; exact two_ne_zero_laurent' h2 (by linear_combination -h)

private lemma four_ne_zero_laurent' {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (4 : K⸨X⸩) ≠ 0 := by
  have h2q : (2 : K⸨X⸩) ≠ 0 := two_ne_zero_laurent' h2
  rw [show (4 : K⸨X⸩) = 2 * 2 by ring]; exact mul_ne_zero h2q h2q

private lemma mod8_pos_ne_zero {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket q (q ^ 8) ≠ 0 ∧ qBracket (q ^ 2) (q ^ 8) ≠ 0 ∧
      qBracket (q ^ 3) (q ^ 8) ≠ 0 ∧ qBracket (q ^ 4) (q ^ 8) ≠ 0 :=
  ⟨by simpa using qBracket_pow_ne_zero' hq0 hq (r := 1) one_pos (by omega),
   qBracket_pow_ne_zero' hq0 hq (by omega) (by omega),
   qBracket_pow_ne_zero' hq0 hq (by omega) (by omega),
   qBracket_pow_ne_zero' hq0 hq (by omega) (by omega)⟩

private lemma mod8_neg_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket (-1) (q ^ 8) ≠ 0 ∧ qBracket (-q ^ 2) (q ^ 8) ≠ 0 ∧
      qBracket (-q ^ 4) (q ^ 8) ≠ 0 :=
  ⟨qBracket_neg_one_ne_zero h2 hq0 hq (by omega),
   qBracket_neg_pow_ne_zero' hq0 hq (by omega) (by omega),
   qBracket_neg_pow_ne_zero' hq0 hq (by omega) (by omega)⟩

private lemma qBracket_pow_symm {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) {r m : ℕ} (hrm : r ≤ m) :
    qBracket (q ^ (m - r)) (q ^ m) = qBracket (q ^ r) (q ^ m) := by
  rw [← show q ^ m / q ^ r = q ^ (m - r) by
    rw [div_eq_iff (pow_ne_zero r hq0), ← pow_add, Nat.sub_add_cancel hrm]]
  exact qBracket_symm (pow_ne_zero r hq0) (pow_ne_zero m hq0)

private lemma qBracket_neg_pow_symm {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) {r m : ℕ} (hrm : r ≤ m) :
    qBracket (-q ^ (m - r)) (q ^ m) = qBracket (-q ^ r) (q ^ m) := by
  rw [← show q ^ m / (-q ^ r) = -q ^ (m - r) by
    rw [div_eq_iff (neg_ne_zero.mpr (pow_ne_zero r hq0)), mul_neg, neg_mul, neg_neg,
      ← pow_add, Nat.sub_add_cancel hrm]]
  exact qBracket_symm (neg_ne_zero.mpr (pow_ne_zero r hq0)) (pow_ne_zero m hq0)

private lemma qBracket_mod2_split_symm' {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {r m : ℕ} (hr0 : 0 < r) (hrm : r < m)
    {s : K⸨X⸩} (hs : s = 1 ∨ s = -1) :
    qBracket (s * q ^ r) (q ^ (2 * m)) * qBracket (s * q ^ (m - r)) (q ^ (2 * m)) =
      qBracket (s * q ^ r) (q ^ m) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hsplit := qBracket_mod_split (mul_ne_zero hs0 (pow_ne_zero r hq0))
    (pow_ne_zero m hq0) (orderTop_pow_pos' hq (lt_trans hr0 hrm)) two_pos
  rw [show Finset.range 2 = Finset.range (1 + 1) from rfl, Finset.prod_range_succ,
    Finset.prod_range_one, pow_zero, mul_one, pow_one, ← pow_mul, mul_comm m 2] at hsplit
  have hdiv : q ^ (2 * m) / (s * q ^ (r + m)) = s * q ^ (m - r) := by
    rw [div_eq_iff (mul_ne_zero hs0 (pow_ne_zero _ hq0)), mul_mul_mul_comm, hs2, one_mul,
      ← pow_add, show m - r + (r + m) = 2 * m by omega]
  have hsymm : qBracket (s * q ^ r * q ^ m) (q ^ (2 * m)) =
      qBracket (s * q ^ (m - r)) (q ^ (2 * m)) := by
    rw [show s * q ^ r * q ^ m = s * q ^ (r + m) by rw [pow_add]; ring,
      ← qBracket_symm (mul_ne_zero hs0 (pow_ne_zero _ hq0)) (pow_ne_zero _ hq0), hdiv]
  rw [hsymm] at hsplit
  exact hsplit.symm

private lemma orderTop_qPochhammer_nonneg' {K : Type*} [Field K] {a q : K⸨X⸩}
    (ha : 0 ≤ a.orderTop) (hq : 0 < q.orderTop) (M : ℕ) :
    0 ≤ (TauCeti.qPochhammer a q M).orderTop := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ]
    have haqk : 0 ≤ (a * q ^ k).orderTop :=
      (add_nonneg ha (orderTop_pow_nonneg' hq.le k)).trans orderTop_add_le_mul
    have hfac : 0 ≤ (1 - a * q ^ k).orderTop := by
      rw [sub_eq_add_neg]
      exact (le_min (orderTop_one (R := K)).ge (by rwa [orderTop_neg])).trans
        min_orderTop_le_orderTop_add
    exact (add_nonneg ih hfac).trans orderTop_add_le_mul

private lemma orderTop_qPochInf_nonneg' {K : Type*} [Field K] {a q : K⸨X⸩}
    (ha : 0 ≤ a.orderTop) (hq : 0 < q.orderTop) : 0 ≤ (qPochInf a q).orderTop := by
  obtain ⟨B, hB⟩ := orderTop_sub_prod_range_qPochInf a hq 1
  have hsub : 0 ≤ (qPochInf a q - TauCeti.qPochhammer a q B).orderTop :=
    le_trans (WithTop.coe_nonneg.mpr zero_le_one) (hB B le_rfl)
  rw [show qPochInf a q = (qPochInf a q - TauCeti.qPochhammer a q B) +
      TauCeti.qPochhammer a q B by ring]
  exact (le_min hsub (orderTop_qPochhammer_nonneg' ha hq B)).trans min_orderTop_le_orderTop_add

private lemma coeff_zero_mul_of_nonneg' {K : Type*} [Field K] {f g : K⸨X⸩}
    (hf : 0 ≤ f.orderTop) (hg : 0 ≤ g.orderTop) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  change (f * g).coeff ((0 : ℕ) : ℤ) = f.coeff ((0 : ℕ) : ℤ) * g.coeff ((0 : ℕ) : ℤ)
  simp_rw [← coeff_toPowerSeries _ 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [toPowerSeries_mul hf hg, map_mul]

private lemma coeff_zero_qPochInf_of_pos' {K : Type*} [Field K] {a q : K⸨X⸩}
    (ha : 0 < a.orderTop) (hq : 0 < q.orderTop) :
    (qPochInf a q).coeff 0 = 1 := by
  have hpk : ∀ k : ℕ, (TauCeti.qPochhammer a q k).coeff 0 = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have haqm : 0 < (a * q ^ m).orderTop :=
        orderTop_mul_pos_nonneg ha (orderTop_pow_nonneg' hq.le m)
      have hfac : 0 ≤ (1 - a * q ^ m).orderTop := by
        rw [sub_eq_add_neg]
        exact (le_min (orderTop_one (R := K)).ge (by rw [orderTop_neg]; exact haqm.le)).trans
          min_orderTop_le_orderTop_add
      rw [TauCeti.qPochhammer_succ,
        coeff_zero_mul_of_nonneg' (orderTop_qPochhammer_nonneg' ha.le hq m) hfac, ih, one_mul]
      have hc0 : (a * q ^ m).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_orderTop haqm
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_one, ite_eq_left rfl, hc0, sub_zero]
  obtain ⟨B, hB⟩ := orderTop_sub_prod_range_qPochInf a hq 1
  have hdiff : (qPochInf a q - TauCeti.qPochhammer a q B).coeff 0 = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr zero_lt_one).trans_le (hB B le_rfl))
  rw [HahnSeries.coeff_sub, sub_eq_zero] at hdiff
  rw [hdiff, hpk B]

private lemma qBracket_mod8_order_coeff_zero {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {r : ℕ} (hr0 : 0 < r) (hr8 : r < 8)
    {s : K⸨X⸩} (hs : s = 1 ∨ s = -1) :
    0 ≤ (qBracket (s * q ^ r) (q ^ 8)).orderTop ∧
      (qBracket (s * q ^ r) (q ^ 8)).coeff 0 = 1 := by
  have hq8 : 0 < (q ^ 8).orderTop := orderTop_pow_pos' hq (by omega : 0 < 8)
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hsord : (0 : WithTop ℤ) ≤ s.orderTop := by
    rcases hs with rfl | rfl <;> simp [orderTop_neg, orderTop_one]
  have ha : 0 < (s * q ^ r).orderTop := by
    rw [mul_comm]; exact orderTop_mul_pos_nonneg (orderTop_pow_pos' hq hr0) hsord
  have hdiv : q ^ 8 / (s * q ^ r) = s * q ^ (8 - r) := by
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
    rw [div_eq_iff (mul_ne_zero hs0 (pow_ne_zero r hq0)), mul_mul_mul_comm, hs2, one_mul,
      ← pow_add, Nat.sub_add_cancel hr8.le]
  have hqa : 0 < (q ^ 8 / (s * q ^ r)).orderTop := by
    rw [hdiv, mul_comm]; exact orderTop_mul_pos_nonneg (orderTop_pow_pos' hq (by omega)) hsord
  refine ⟨?_, ?_⟩
  · rw [qBracket_def]
    exact (add_nonneg (orderTop_qPochInf_nonneg' ha.le hq8)
      (orderTop_qPochInf_nonneg' hqa.le hq8)).trans orderTop_add_le_mul
  · rw [qBracket_def, coeff_zero_mul_of_nonneg' (orderTop_qPochInf_nonneg' ha.le hq8)
      (orderTop_qPochInf_nonneg' hqa.le hq8), coeff_zero_qPochInf_of_pos' ha hq8,
      coeff_zero_qPochInf_of_pos' hqa hq8, mul_one]

open TauCeti.LaurentSeries in
/-- `substAlgHom` commutes with `seriesR1` when `0 < q.orderTop`. -/
theorem substAlgHom_seriesR1 {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (seriesR1 q) = seriesR1 (substAlgHom hφ hφ₀ q) := by
  have hq8 : 0 < (q ^ 8).orderTop := orderTop_pow_pos' hq (by omega : 0 < 8)
  simp only [seriesR1_def, map_sub, map_neg, map_mul, map_div₀, map_pow, map_one,
    map_ofNat, substAlgHom_qBracket hφ hφ₀ _ hq8, substAlgHom_jSeries hφ hφ₀ one_pos hq,
    substAlgHom_jSeries hφ hφ₀ (by omega : 0 < 8) hq]

open TauCeti.LaurentSeries in
/-- `substAlgHom` commutes with `seriesR2` when `0 < q.orderTop`. -/
theorem substAlgHom_seriesR2 {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (seriesR2 q) = seriesR2 (substAlgHom hφ hφ₀ q) := by
  have hq8 : 0 < (q ^ 8).orderTop := orderTop_pow_pos' hq (by omega : 0 < 8)
  simp only [seriesR2_def, map_add, map_sub, map_neg, map_mul, map_div₀, map_pow, map_one,
    map_ofNat, substAlgHom_qBracket hφ hφ₀ _ hq8, substAlgHom_jSeries hφ hφ₀ one_pos hq,
    substAlgHom_jSeries hφ hφ₀ (by omega : 0 < 8) hq]

end HelpersAndSubst

/-! ### Section 2: Modulo-8 Bracket and Modular Theta Identities -/

section ModEightTheta

private lemma mod8_neg_one_neg_four_mul_four {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket (-1) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8) * qBracket (q ^ 4) (q ^ 8) = 2 := by
  have hq8 : 0 < (q ^ 8).orderTop := orderTop_pow_pos' hq (by omega : 0 < 8)
  have hj16 : jSeries 16 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 16) hq
  have hb0 : qBracket (-1) (q ^ 8) = 2 * qPochInf (-q ^ 8) (q ^ 8) ^ 2 := by
    rw [qBracket_def, show q ^ 8 / (-1 : K⸨X⸩) = -q ^ 8 by ring,
      qPochInf_succ_left (-1) hq8, neg_one_mul, show (1 - (-1 : K⸨X⸩)) = 2 by ring]; ring
  have hbm4 : qBracket (-q ^ 4) (q ^ 8) = qPochInf (-q ^ 4) (q ^ 8) ^ 2 := by
    rw [qBracket_def, show q ^ 8 / (-q ^ 4) = -q ^ 4 by
      rw [div_eq_iff (neg_ne_zero.mpr (pow_ne_zero 4 hq0))]; ring, sq]
  have hbp4 : qBracket (q ^ 4) (q ^ 8) = qPochInf (q ^ 4) (q ^ 8) ^ 2 := by
    rw [qBracket_def, show q ^ 8 / q ^ 4 = q ^ 4 by
      rw [div_eq_iff (pow_ne_zero 4 hq0), ← pow_add], sq]
  have hm4 := qPochInf_mul_qPochInf_neg (q ^ 4) hq8
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show (q ^ 8) ^ 2 = q ^ 16 by ring] at hm4
  have hev : qPochInf (q ^ 8) (q ^ 8) = qPochInf (q ^ 8) (q ^ 16) * jSeries 16 q := by
    rw [qPochInf_even_odd_split (q ^ 8) hq8, show (q ^ 8) ^ 2 = q ^ 16 by ring,
      show q ^ 8 * q ^ 8 = q ^ 16 by ring, jSeries_def]
  have hm8 := qPochInf_mul_qPochInf_neg (q ^ 8) hq8
  rw [show (q ^ 8) ^ 2 = q ^ 16 by ring, ← jSeries_def 16 q, hev] at hm8
  have heuler : qPochInf (q ^ 8) (q ^ 16) * qPochInf (-q ^ 8) (q ^ 8) = 1 :=
    mul_right_cancel₀ hj16 (by linear_combination hm8)
  rw [hb0, hbm4, hbp4,
    show 2 * qPochInf (-q ^ 8) (q ^ 8) ^ 2 * qPochInf (-q ^ 4) (q ^ 8) ^ 2 *
        qPochInf (q ^ 4) (q ^ 8) ^ 2 =
      2 * ((qPochInf (q ^ 4) (q ^ 8) * qPochInf (-q ^ 4) (q ^ 8)) *
        qPochInf (-q ^ 8) (q ^ 8)) ^ 2 by ring, hm4, heuler, one_pow, mul_one]

private lemma mod8_one_three_prod {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket q (q ^ 8) * qBracket (-q) (q ^ 8) *
        qBracket (q ^ 3) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) =
      qBracket (q ^ 2) (q ^ 8) := by
  have hq8 : 0 < (q ^ 8).orderTop := orderTop_pow_pos' hq (by omega : 0 < 8)
  have h1 := qBracket_mul_neg hq0 hq8
  have h3 := qBracket_mul_neg (pow_ne_zero 3 hq0) hq8
  rw [show (q ^ 8) ^ 2 = q ^ 16 by ring] at h1 h3
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring] at h3
  have hs := qBracket_mod2_split_symm' hq0 hq (r := 2) (m := 8)
    (by omega) (by omega) (Or.inl rfl)
  simp only [one_mul, show (8 - 2 : ℕ) = 6 by omega, show (2 * 8 : ℕ) = 16 by omega] at hs
  rw [mul_assoc (qBracket q (q ^ 8) * qBracket (-q) (q ^ 8)), h1, h3, hs]

private lemma mod8_two_sq_mul_neg_two_sq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket (q ^ 2) (q ^ 8) ^ 2 * qBracket (-q ^ 2) (q ^ 8) ^ 2 = qBracket (q ^ 4) (q ^ 8) := by
  have hq8 : 0 < (q ^ 8).orderTop := orderTop_pow_pos' hq (by omega : 0 < 8)
  have hmul := qBracket_mul_neg (pow_ne_zero 2 hq0) hq8
  have hev := qPochInf_even_odd_split (q ^ 4) hq8
  rw [show (q ^ 8) ^ 2 = q ^ 16 by ring, show q ^ 4 * q ^ 8 = q ^ 12 by ring] at hev
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 8) ^ 2 = q ^ 16 by ring,
    qBracket_def (q ^ 4) (q ^ 16),
    show q ^ 16 / q ^ 4 = q ^ 12 by rw [div_eq_iff (pow_ne_zero 4 hq0), ← pow_add], ← hev] at hmul
  rw [← mul_pow, hmul, qBracket_def,
    show q ^ 8 / q ^ 4 = q ^ 4 by rw [div_eq_iff (pow_ne_zero 4 hq0), ← pow_add], sq]

private lemma mod8_wm {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket (-q ^ 2) (q ^ 8) *
        (qBracket (-q ^ 3) (q ^ 8) ^ 2 * qBracket (-q ^ 4) (q ^ 8) -
          q ^ 2 * qBracket (-q) (q ^ 8) ^ 2 * qBracket (-1) (q ^ 8)) =
      qBracket (q ^ 3) (q ^ 8) ^ 2 * qBracket (q ^ 2) (q ^ 8) * qBracket (q ^ 4) (q ^ 8) := by
  have hq8 : 0 < (q ^ 8).orderTop := orderTop_pow_pos' hq (by omega : 0 < 8)
  have hw := weierstrass_three_term hq8 (neg_ne_zero.mpr (pow_ne_zero 4 hq0))
    (inv_ne_zero hq0) (neg_ne_zero.mpr hq0) (pow_ne_zero 3 hq0)
  have hs_m5 := qBracket_neg_pow_symm hq0 (r := 3) (m := 8) (by omega)
  have hs_m7 : qBracket (-q ^ 7) (q ^ 8) = qBracket (-q) (q ^ 8) := by
    simpa [pow_one] using qBracket_neg_pow_symm hq0 (r := 1) (m := 8) (by omega)
  have hs_5 := qBracket_pow_symm hq0 (r := 3) (m := 8) (by omega)
  have hi_m2 : qBracket (-(q ^ 2)⁻¹) (q ^ 8) = (q ^ 2)⁻¹ * qBracket (-q ^ 2) (q ^ 8) := by
    rw [show (-(q ^ 2)⁻¹ : K⸨X⸩) = (-q ^ 2)⁻¹ by ring,
      qBracket_inv (neg_ne_zero.mpr (pow_ne_zero 2 hq0)) hq8]; ring
  rw [show (-q ^ 4) * q⁻¹ = -q ^ 3 by field_simp [hq0],
    show (-q ^ 4) / q⁻¹ = -q ^ 5 by field_simp [hq0], hs_m5,
    show (-q) * q ^ 3 = -q ^ 4 by ring,
    show (-q) / q ^ 3 = -(q ^ 2)⁻¹ by field_simp [hq0], hi_m2,
    show (-q ^ 4) * q ^ 3 = -q ^ 7 by ring, hs_m7,
    show (-q ^ 4) / q ^ 3 = -q by field_simp [hq0],
    show (-q) * q⁻¹ = (-1 : K⸨X⸩) by field_simp [hq0],
    show (-q) / q⁻¹ = -q ^ 2 by field_simp [hq0],
    show (-q ^ 4) * (-q) = q ^ 5 by ring, hs_5,
    show (-q ^ 4) / (-q) = q ^ 3 by field_simp [hq0],
    show q⁻¹ * q ^ 3 = q ^ 2 by field_simp [hq0],
    show q⁻¹ / q ^ 3 = (q ^ 4)⁻¹ by field_simp [hq0],
    qBracket_inv (pow_ne_zero 4 hq0) hq8] at hw
  apply mul_right_cancel₀ (pow_ne_zero 3 hq0)
  calc _ * q ^ 3
      = (q⁻¹ * qBracket (-q ^ 3) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) *
          qBracket (-q ^ 4) (q ^ 8) * ((q ^ 2)⁻¹ * qBracket (-q ^ 2) (q ^ 8)) -
        q⁻¹ * qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (-1) (q ^ 8) *
          qBracket (-q ^ 2) (q ^ 8)) * q ^ 6 := by field_simp [hq0]
    _ = (-q * qBracket (q ^ 3) (q ^ 8) * qBracket (q ^ 3) (q ^ 8) *
          qBracket (q ^ 2) (q ^ 8) * (-(q ^ 4)⁻¹ * qBracket (q ^ 4) (q ^ 8))) * q ^ 6 := by
        rw [hw]
    _ = _ := by field_simp [hq0]

private lemma mod8_pos1 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) ^ 3 +
        q * qBracket q (q ^ 8) ^ 3 * qBracket (q ^ 3) (q ^ 8) =
      qBracket (q ^ 2) (q ^ 8) ^ 3 * qBracket (q ^ 4) (q ^ 8) := by
  have hq8 : 0 < (q ^ 8).orderTop := orderTop_pow_pos' hq (by omega : 0 < 8)
  have hw := weierstrass_three_term hq8 (pow_ne_zero 4 hq0) (pow_ne_zero 3 hq0)
    (pow_ne_zero 2 hq0) hq0
  have hs7 : qBracket (q ^ 7) (q ^ 8) = qBracket q (q ^ 8) := by
    simpa [pow_one] using qBracket_pow_symm hq0 (r := 1) (m := 8) (by omega)
  have hs6 := qBracket_pow_symm hq0 (r := 2) (m := 8) (by omega)
  have hs5 := qBracket_pow_symm hq0 (r := 3) (m := 8) (by omega)
  rw [show (8 - 2 : ℕ) = 6 by omega] at hs6
  rw [show (8 - 3 : ℕ) = 5 by omega] at hs5
  rw [show q ^ 4 * q ^ 3 = q ^ 7 by ring, show q ^ 4 / q ^ 3 = q by field_simp [hq0],
    show q ^ 2 * q = q ^ 3 by ring, show q ^ 2 / q = q by field_simp [hq0],
    show q ^ 4 * q = q ^ 5 by ring, show q ^ 4 / q = q ^ 3 by field_simp [hq0],
    show q ^ 2 * q ^ 3 = q ^ 5 by ring, show q ^ 2 / q ^ 3 = q⁻¹ by field_simp [hq0],
    show q ^ 4 * q ^ 2 = q ^ 6 by ring, show q ^ 4 / q ^ 2 = q ^ 2 by field_simp [hq0],
    show q ^ 3 * q = q ^ 4 by ring, show q ^ 3 / q = q ^ 2 by field_simp [hq0],
    hs7, hs6, hs5, qBracket_inv hq0 hq8] at hw
  field_simp [hq0] at hw
  linear_combination hw

private lemma mod8_pos2 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket (q ^ 2) (q ^ 8) ^ 2 * (qBracket (q ^ 3) (q ^ 8) ^ 2 - q * qBracket q (q ^ 8) ^ 2) =
      qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) * qBracket (q ^ 4) (q ^ 8) ^ 2 := by
  have hq8 : 0 < (q ^ 8).orderTop := orderTop_pow_pos' hq (by omega : 0 < 8)
  have hw := weierstrass_three_term hq8 (neg_ne_zero.mpr (inv_ne_zero hq0))
    (neg_ne_zero.mpr (pow_ne_zero 4 hq0)) (neg_ne_zero.mpr (pow_ne_zero 2 hq0))
    (by simp : (-1 : K⸨X⸩) ≠ 0)
  have hs5 := qBracket_pow_symm hq0 (r := 3) (m := 8) (by omega)
  have hs6 := qBracket_pow_symm hq0 (r := 2) (m := 8) (by omega)
  rw [show (-q⁻¹) * (-q ^ 4) = q ^ 3 by field_simp [hq0],
    show (-q⁻¹) / (-q ^ 4) = (q ^ 5)⁻¹ by field_simp [hq0],
    show (-q ^ 2) * (-1) = q ^ 2 by ring, show (-q ^ 2) / (-1) = q ^ 2 by ring,
    show (-q⁻¹) * (-1) = q⁻¹ by ring, show (-q⁻¹) / (-1) = q⁻¹ by ring,
    show (-q ^ 2) * (-q ^ 4) = q ^ 6 by ring,
    show (-q ^ 2) / (-q ^ 4) = (q ^ 2)⁻¹ by field_simp [hq0],
    show (-q⁻¹) * (-q ^ 2) = q by field_simp [hq0],
    show (-q⁻¹) / (-q ^ 2) = (q ^ 3)⁻¹ by field_simp [hq0],
    show (-q ^ 4) * (-1) = q ^ 4 by ring, show (-q ^ 4) / (-1) = q ^ 4 by ring,
    qBracket_inv (pow_ne_zero 5 hq0) hq8, hs5, hs6, qBracket_inv hq0 hq8,
    qBracket_inv (pow_ne_zero 2 hq0) hq8, qBracket_inv (pow_ne_zero 3 hq0) hq8] at hw
  apply mul_right_cancel₀ (pow_ne_zero 5 hq0)
  calc _ * q ^ 5
      = (-q ^ 4 * qBracket (q ^ 3) (q ^ 8) * (-(q ^ 5)⁻¹ * qBracket (q ^ 3) (q ^ 8)) *
          qBracket (q ^ 2) (q ^ 8) * qBracket (q ^ 2) (q ^ 8) -
        -q ^ 4 * (-q⁻¹ * qBracket q (q ^ 8)) * (-q⁻¹ * qBracket q (q ^ 8)) *
          qBracket (q ^ 2) (q ^ 8) * (-(q ^ 2)⁻¹ * qBracket (q ^ 2) (q ^ 8))) *
          q ^ 6 := by field_simp [hq0]
    _ = (-q ^ 2 * qBracket q (q ^ 8) * (-(q ^ 3)⁻¹ * qBracket (q ^ 3) (q ^ 8)) *
          qBracket (q ^ 4) (q ^ 8) * qBracket (q ^ 4) (q ^ 8)) * q ^ 6 := by rw [hw]
    _ = _ := by field_simp [hq0]

private lemma mod8_jSeries4_sq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    jSeries 4 q ^ 2 = qBracket (q ^ 4) (q ^ 8) * jSeries 8 q ^ 2 := by
  have hq4 : 0 < (q ^ 4).orderTop := orderTop_pow_pos' hq (by omega : 0 < 4)
  rw [jSeries_def, qPochInf_even_odd_split (q ^ 4) hq4, show (q ^ 4) ^ 2 = q ^ 8 by ring,
    show q ^ 4 * q ^ 4 = q ^ 8 by ring, ← jSeries_def 8 q, mul_pow, qBracket_def,
    show q ^ 8 / q ^ 4 = q ^ 4 by rw [div_eq_iff (pow_ne_zero 4 hq0), ← pow_add], sq]

private lemma mod8_jSeries2_sq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    jSeries 2 q ^ 2 =
      qBracket (q ^ 2) (q ^ 8) ^ 2 * qBracket (q ^ 4) (q ^ 8) * jSeries 8 q ^ 2 := by
  have hq4 : 0 < (q ^ 4).orderTop := orderTop_pow_pos' hq (by omega : 0 < 4)
  rw [jSeries_def, qPochInf_even_odd_split (q ^ 2) (orderTop_pow_pos' hq (by omega : 0 < 2)),
    show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring, ← jSeries_def 4 q,
    qPochInf_even_odd_split (q ^ 2) hq4, show (q ^ 4) ^ 2 = q ^ 8 by ring,
    show q ^ 2 * q ^ 4 = q ^ 6 by ring, qBracket_def,
    show q ^ 8 / q ^ 2 = q ^ 6 by rw [div_eq_iff (pow_ne_zero 2 hq0), ← pow_add],
    mul_pow, mod8_jSeries4_sq hq0 hq]
  ring

private lemma mod8_jSeries1_eq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    jSeries 1 q = qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) * jSeries 2 q := by
  have hq2 : 0 < (q ^ 2).orderTop := orderTop_pow_pos' hq (by omega : 0 < 2)
  rw [jSeries_def, jSeries_def, pow_one, qPochInf_even_odd_split q hq, ← sq,
    qPochInf_mod_split q hq2 (by omega : 0 < 4),
    show Finset.range 4 = {0, 1, 2, 3} from by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
  rw [show (q ^ 2) ^ 4 = q ^ 8 by ring, pow_zero, mul_one, pow_one,
    show q * q ^ 2 = q ^ 3 by ring, show q * (q ^ 2) ^ 2 = q ^ 5 by ring,
    show q * (q ^ 2) ^ 3 = q ^ 7 by ring, qBracket_def, qBracket_def,
    show q ^ 8 / q = q ^ 7 by rw [div_eq_iff hq0]; ring,
    show q ^ 8 / q ^ 3 = q ^ 5 by rw [div_eq_iff (pow_ne_zero 3 hq0), ← pow_add]]
  ring

private lemma mod8_jSeries1_neg_eq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    jSeries 1 (-q) = qBracket (-q) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) * jSeries 2 q := by
  have h := mod8_jSeries1_eq (neg_ne_zero.mpr hq0) (by rwa [orderTop_neg])
  simpa [jSeries_def, show (-q) ^ 8 = q ^ 8 by ring, show (-q) ^ 2 = q ^ 2 by ring,
    show (-q) ^ 3 = -q ^ 3 by ring] using h

private lemma mod8_phi_neg_sq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    phiSeries (-q) ^ 2 =
      qBracket q (q ^ 8) ^ 4 * qBracket (q ^ 2) (q ^ 8) ^ 2 * qBracket (q ^ 3) (q ^ 8) ^ 4 *
        qBracket (q ^ 4) (q ^ 8) * jSeries 8 q ^ 2 := by
  have hj1 : jSeries 1 q ≠ 0 := jSeries_ne_zero one_pos hq
  have hj2 : jSeries 2 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 2) hq
  have hj4 : jSeries 4 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 4) hq
  have h1n : jSeries 1 q * jSeries 1 (-q) = jSeries 2 q ^ 3 / jSeries 4 q := by
    have hq2 : 0 < (q ^ 2).orderTop := orderTop_pow_pos' hq (by omega : 0 < 2)
    have h1 : jSeries 1 q = qPochInf q (q ^ 2) * jSeries 2 q := by
      rw [jSeries_def, jSeries_def, pow_one, qPochInf_even_odd_split q hq, ← sq]
    have h2 : jSeries 2 q = qPochInf (q ^ 2) (q ^ 4) * jSeries 4 q := by
      rw [jSeries_def, jSeries_def, qPochInf_even_odd_split (q ^ 2) hq2,
        show (q ^ 2) ^ 2 = q ^ 4 by ring, show q ^ 2 * q ^ 2 = q ^ 4 by ring]
    have hm := qPochInf_mul_qPochInf_neg q hq2
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hm
    rw [jSeries_one_neg_eq_qPochInf_mul_jSeries_two hq, h1,
      show (qPochInf q (q ^ 2) * jSeries 2 q) * (qPochInf (-q) (q ^ 2) * jSeries 2 q) =
        (qPochInf q (q ^ 2) * qPochInf (-q) (q ^ 2)) * jSeries 2 q ^ 2 by ring, hm,
      eq_div_iff hj4]
    linear_combination -jSeries 2 q ^ 2 * h2
  have hpe : phiSeries (-q) = jSeries 1 q ^ 2 / jSeries 2 q := by
    rw [phiSeries_def, jSeries_def 2, show (-q) ^ 2 = q ^ 2 by ring, ← jSeries_def 2 q,
      jSeries_def 4, show (-q) ^ 4 = q ^ 4 by ring, ← jSeries_def 4 q]
    have hm : jSeries 1 (-q) = jSeries 2 q ^ 3 / (jSeries 1 q * jSeries 4 q) := by
      field_simp [hj1, hj4] at h1n ⊢; linear_combination h1n
    rw [hm]; field_simp [hj1, hj2, hj4]
  rw [hpe, mod8_jSeries1_eq hq0 hq]
  have hs := mod8_jSeries2_sq hq0 hq
  rw [show ((qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) * jSeries 2 q) ^ 2 / jSeries 2 q) ^ 2 =
      qBracket q (q ^ 8) ^ 4 * qBracket (q ^ 3) (q ^ 8) ^ 4 * jSeries 2 q ^ 2 by
    field_simp [hj2], hs]
  ring

private lemma mod8_phi_q2_sq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    phiSeries (q ^ 2) ^ 2 =
      qBracket (q ^ 4) (q ^ 8) ^ 3 / qBracket (q ^ 2) (q ^ 8) ^ 4 * jSeries 8 q ^ 2 := by
  have hj8 : jSeries 8 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 8) hq
  have hb2 : qBracket (q ^ 2) (q ^ 8) ≠ 0 := qBracket_pow_ne_zero' hq0 hq (by omega) (by omega)
  have hb4 : qBracket (q ^ 4) (q ^ 8) ≠ 0 := qBracket_pow_ne_zero' hq0 hq (by omega) (by omega)
  rw [phiSeries_def, jSeries_def 2, jSeries_def 1, jSeries_def 4,
    show (q ^ 2) ^ 2 = q ^ 4 by ring, pow_one, show (q ^ 2) ^ 4 = q ^ 8 by ring,
    ← jSeries_def 4 q, ← jSeries_def 2 q, ← jSeries_def 8 q, div_pow, mul_pow,
    ← pow_mul, ← pow_mul, ← pow_mul,
    show jSeries 4 q ^ 10 = qBracket (q ^ 4) (q ^ 8) ^ 5 * jSeries 8 q ^ 10 by
      rw [show jSeries 4 q ^ 10 = (jSeries 4 q ^ 2) ^ 5 by ring, mod8_jSeries4_sq hq0 hq]; ring,
    show jSeries 2 q ^ 4 = qBracket (q ^ 2) (q ^ 8) ^ 4 * qBracket (q ^ 4) (q ^ 8) ^ 2 *
        jSeries 8 q ^ 4 by
      rw [show jSeries 2 q ^ 4 = (jSeries 2 q ^ 2) ^ 2 by ring, mod8_jSeries2_sq hq0 hq]; ring]
  field_simp [hj8, hb2, hb4]

private lemma mod8_inhom {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket q (q ^ 8) ^ 4 * qBracket (q ^ 2) (q ^ 8) ^ 6 * qBracket (q ^ 3) (q ^ 8) ^ 4 *
        qBracket (q ^ 4) (q ^ 8) ^ 2 =
      qBracket (q ^ 4) (q ^ 8) ^ 4 - 4 * q * qBracket (q ^ 2) (q ^ 8) ^ 4 := by
  have hnq : 0 < (-q).orderTop := by rwa [orderTop_neg]
  have hj8 : jSeries 8 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 8) hq
  have hb2 : qBracket (q ^ 2) (q ^ 8) ≠ 0 := qBracket_pow_ne_zero' hq0 hq (by omega) (by omega)
  have hb4 : qBracket (q ^ 4) (q ^ 8) ≠ 0 := qBracket_pow_ne_zero' hq0 hq (by omega) (by omega)
  have hpsi_q4 : psiSeries (q ^ 4) ^ 2 = jSeries 8 q ^ 2 / qBracket (q ^ 4) (q ^ 8) := by
    rw [psiSeries_def, jSeries_def 2, jSeries_def 1, pow_one, show (q ^ 4) ^ 2 = q ^ 8 by ring,
      ← jSeries_def 8 q, ← jSeries_def 4 q, div_pow, ← pow_mul, mod8_jSeries4_sq hq0 hq]
    field_simp [hj8, hb4]
  have hd := (phiSeries_sq_eq_four_dissect hnq).1
  rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring,
    mod8_phi_neg_sq hq0 hq, mod8_phi_q2_sq hq0 hq, hpsi_q4] at hd
  have hd' := congrArg (· * (qBracket (q ^ 2) (q ^ 8) ^ 4 * qBracket (q ^ 4) (q ^ 8))) hd
  field_simp [hb2, hb4] at hd'
  linear_combination hd'

private lemma mod8_wp {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (qBracket (-q ^ 3) (q ^ 8) ^ 2 * qBracket (-q ^ 4) (q ^ 8) +
          q ^ 2 * qBracket (-q) (q ^ 8) ^ 2 * qBracket (-1) (q ^ 8)) *
        qBracket (-q ^ 2) (q ^ 8) * qBracket q (q ^ 8) ^ 3 * qBracket (q ^ 3) (q ^ 8) =
      qBracket (q ^ 3) (q ^ 8) ^ 2 - 3 * q * qBracket q (q ^ 8) ^ 2 := by
  have hq8 : 0 < (q ^ 8).orderTop := orderTop_pow_pos' hq (by omega : 0 < 8)
  have hb2 : qBracket (q ^ 2) (q ^ 8) ≠ 0 := qBracket_pow_ne_zero' hq0 hq (by omega) (by omega)
  have hb4 : qBracket (q ^ 4) (q ^ 8) ≠ 0 := qBracket_pow_ne_zero' hq0 hq (by omega) (by omega)
  set B1 := qBracket q (q ^ 8); set B2 := qBracket (q ^ 2) (q ^ 8)
  set B3 := qBracket (q ^ 3) (q ^ 8); set B4 := qBracket (q ^ 4) (q ^ 8)
  set BN0 := qBracket (-1) (q ^ 8); set BN1 := qBracket (-q) (q ^ 8)
  set BN2 := qBracket (-q ^ 2) (q ^ 8); set BN3 := qBracket (-q ^ 3) (q ^ 8)
  set BN4 := qBracket (-q ^ 4) (q ^ 8)
  set A := BN2 * BN3 ^ 2 * BN4; set C := q ^ 2 * BN2 * BN1 ^ 2 * BN0
  set u := (BN3 ^ 2 * BN4 + q ^ 2 * BN1 ^ 2 * BN0) * BN2 * B1 ^ 3 * B3
  set v := B3 ^ 2 - 3 * q * B1 ^ 2
  have hwm : A - C = B3 ^ 2 * B2 * B4 := by linear_combination mod8_wm hq0 hq
  have hac_eq : A * C * B1 ^ 2 * B3 ^ 2 = 2 * q ^ 2 := by
    have h1 := mod8_neg_one_neg_four_mul_four hq0 hq
    have h2' := mod8_one_three_prod hq0 hq
    have h3 := mod8_two_sq_mul_neg_two_sq hq0 hq
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hb2) hb4)
    calc (A * C * B1 ^ 2 * B3 ^ 2) * (B2 ^ 2 * B4)
        = q ^ 2 * (BN0 * BN4 * B4) * (B2 ^ 2 * BN2 ^ 2) * (B1 * BN1 * B3 * BN3) ^ 2 := by
          dsimp [A, C]; ring
      _ = q ^ 2 * 2 * B4 * B2 ^ 2 := by rw [h1, h2', h3]
      _ = (2 * q ^ 2) * (B2 ^ 2 * B4) := by ring
  have hu2 : u ^ 2 = B1 ^ 6 * B2 ^ 2 * B3 ^ 6 * B4 ^ 2 + 8 * q ^ 2 * B1 ^ 4 := by
    have hsum : (A + C) ^ 2 = (A - C) ^ 2 + 4 * (A * C) := by ring
    calc u ^ 2 = (A + C) ^ 2 * B1 ^ 6 * B3 ^ 2 := by dsimp [u, A, C]; ring
      _ = (A - C) ^ 2 * B1 ^ 6 * B3 ^ 2 + 4 * (A * C * B1 ^ 2 * B3 ^ 2) * B1 ^ 4 := by
          rw [hsum]; ring
      _ = (B3 ^ 2 * B2 * B4) ^ 2 * B1 ^ 6 * B3 ^ 2 + 4 * (2 * q ^ 2) * B1 ^ 4 := by
          rw [hwm, hac_eq]
      _ = B1 ^ 6 * B2 ^ 2 * B3 ^ 6 * B4 ^ 2 + 8 * q ^ 2 * B1 ^ 4 := by ring
  have huv2 : u ^ 2 = v ^ 2 := by
    have hinh := mod8_inhom hq0 hq
    have hpos2 := mod8_pos2 hq0 hq
    apply mul_left_cancel₀ (pow_ne_zero 4 hb2)
    have h1 : B2 ^ 4 * (B1 ^ 6 * B2 ^ 2 * B3 ^ 6 * B4 ^ 2) =
        B1 ^ 2 * B3 ^ 2 * (B4 ^ 4 - 4 * q * B2 ^ 4) := by
      calc B2 ^ 4 * (B1 ^ 6 * B2 ^ 2 * B3 ^ 6 * B4 ^ 2)
          = B1 ^ 2 * B3 ^ 2 * (B1 ^ 4 * B2 ^ 6 * B3 ^ 4 * B4 ^ 2) := by ring
        _ = B1 ^ 2 * B3 ^ 2 * (B4 ^ 4 - 4 * q * B2 ^ 4) := by rw [hinh]
    have h2' : B1 ^ 2 * B3 ^ 2 * B4 ^ 4 = B2 ^ 4 * (B3 ^ 2 - q * B1 ^ 2) ^ 2 := by
      calc B1 ^ 2 * B3 ^ 2 * B4 ^ 4 = (B1 * B3 * B4 ^ 2) ^ 2 := by ring
        _ = (B2 ^ 2 * (B3 ^ 2 - q * B1 ^ 2)) ^ 2 := by rw [hpos2]
        _ = B2 ^ 4 * (B3 ^ 2 - q * B1 ^ 2) ^ 2 := by ring
    calc B2 ^ 4 * u ^ 2
        = B2 ^ 4 * (B1 ^ 6 * B2 ^ 2 * B3 ^ 6 * B4 ^ 2) + 8 * q ^ 2 * B1 ^ 4 * B2 ^ 4 := by
          rw [hu2]; ring
      _ = B1 ^ 2 * B3 ^ 2 * B4 ^ 4 - 4 * q * B1 ^ 2 * B3 ^ 2 * B2 ^ 4 +
            8 * q ^ 2 * B1 ^ 4 * B2 ^ 4 := by rw [h1]; ring
      _ = B2 ^ 4 * ((B3 ^ 2 - q * B1 ^ 2) ^ 2 - 4 * q * B1 ^ 2 * B3 ^ 2 +
            8 * q ^ 2 * B1 ^ 4) := by rw [h2']; ring
      _ = B2 ^ 4 * v ^ 2 := by dsimp [v]; ring
  have hord := fun {r : ℕ} {s : K⸨X⸩} hr0 hr8 hs ↦
    qBracket_mod8_order_coeff_zero hq0 hq (r := r) (s := s) hr0 hr8 hs
  obtain ⟨hoB1, hcB1⟩ : 0 ≤ B1.orderTop ∧ B1.coeff 0 = 1 := by
    simpa only [one_mul, pow_one] using hord one_pos (by omega) (Or.inl rfl)
  obtain ⟨hoB3, hcB3⟩ : 0 ≤ B3.orderTop ∧ B3.coeff 0 = 1 := by
    simpa only [one_mul] using hord (r := 3) (by omega) (by omega) (Or.inl rfl)
  obtain ⟨hoBN1, hcBN1⟩ : 0 ≤ BN1.orderTop ∧ BN1.coeff 0 = 1 := by
    simpa only [neg_one_mul, pow_one] using hord one_pos (by omega) (Or.inr rfl)
  obtain ⟨hoBN2, hcBN2⟩ : 0 ≤ BN2.orderTop ∧ BN2.coeff 0 = 1 := by
    simpa only [neg_one_mul] using hord (r := 2) (by omega) (by omega) (Or.inr rfl)
  obtain ⟨hoBN3, hcBN3⟩ : 0 ≤ BN3.orderTop ∧ BN3.coeff 0 = 1 := by
    simpa only [neg_one_mul] using hord (r := 3) (by omega) (by omega) (Or.inr rfl)
  obtain ⟨hoBN4, hcBN4⟩ : 0 ≤ BN4.orderTop ∧ BN4.coeff 0 = 1 := by
    simpa only [neg_one_mul] using hord (r := 4) (by omega) (by omega) (Or.inr rfl)
  have hoBN0 : 0 ≤ BN0.orderTop := by
    have ha : (0 : WithTop ℤ) ≤ (-1 : K⸨X⸩).orderTop := by rw [orderTop_neg, orderTop_one]
    have hqa : (0 : WithTop ℤ) ≤ (q ^ 8 / (-1 : K⸨X⸩)).orderTop := by
      rw [div_neg, div_one, orderTop_neg]; exact hq8.le
    rw [show BN0 = qBracket (-1) (q ^ 8) from rfl, qBracket_def]
    exact (add_nonneg (orderTop_qPochInf_nonneg' ha hq8)
      (orderTop_qPochInf_nonneg' hqa hq8)).trans orderTop_add_le_mul
  have hmul_nn : ∀ {a b : K⸨X⸩}, 0 ≤ a.orderTop → 0 ≤ b.orderTop → 0 ≤ (a * b).orderTop :=
    fun ha hb ↦ (add_nonneg ha hb).trans orderTop_add_le_mul
  have hpow_c0 : ∀ {a : K⸨X⸩}, 0 ≤ a.orderTop → ∀ k : ℕ, (a ^ k).coeff 0 = a.coeff 0 ^ k := by
    intro a ha k; induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, coeff_zero_mul_of_nonneg' (orderTop_pow_nonneg' ha m) ha, ih, pow_succ]
  have h3_nn : (0 : WithTop ℤ) ≤ (3 : K⸨X⸩).orderTop := by
    rw [show (3 : K⸨X⸩) = 1 + (1 + 1) by ring]
    have ho1 : (0 : WithTop ℤ) ≤ (1 : K⸨X⸩).orderTop := (orderTop_one (R := K)).ge
    exact (le_min ho1 ((le_min ho1 ho1).trans min_orderTop_le_orderTop_add)).trans
      min_orderTop_le_orderTop_add
  have hq2_tail : 0 < (q ^ 2 * BN1 ^ 2 * BN0).orderTop := by
    rw [mul_assoc]; exact orderTop_mul_pos_nonneg (orderTop_pow_pos' hq (by omega : 0 < 2))
      (hmul_nn (orderTop_pow_nonneg' hoBN1 2) hoBN0)
  have h3q_tail : 0 < (3 * q * B1 ^ 2).orderTop := by
    rw [mul_assoc, mul_left_comm]
    exact orderTop_mul_pos_nonneg hq (hmul_nn h3_nn (orderTop_pow_nonneg' hoB1 2))
  have hcu : u.coeff 0 = 1 := by
    have hsum_nn : 0 ≤ (BN3 ^ 2 * BN4 + q ^ 2 * BN1 ^ 2 * BN0).orderTop :=
      (le_min (hmul_nn (orderTop_pow_nonneg' hoBN3 2) hoBN4) hq2_tail.le).trans
        min_orderTop_le_orderTop_add
    have hsum_c0 : (BN3 ^ 2 * BN4 + q ^ 2 * BN1 ^ 2 * BN0).coeff 0 = 1 := by
      rw [HahnSeries.coeff_add, coeff_zero_mul_of_nonneg' (orderTop_pow_nonneg' hoBN3 2) hoBN4,
        hpow_c0 hoBN3 2, hcBN3, hcBN4, HahnSeries.coeff_eq_zero_of_lt_orderTop hq2_tail]; norm_num
    dsimp [u]
    rw [coeff_zero_mul_of_nonneg'
        (hmul_nn (hmul_nn hsum_nn hoBN2) (orderTop_pow_nonneg' hoB1 3)) hoB3,
      coeff_zero_mul_of_nonneg' (hmul_nn hsum_nn hoBN2) (orderTop_pow_nonneg' hoB1 3),
      coeff_zero_mul_of_nonneg' hsum_nn hoBN2, hsum_c0, hcBN2, hpow_c0 hoB1 3, hcB1, hcB3]
    norm_num
  have hcv : v.coeff 0 = 1 := by
    dsimp [v]
    rw [hpow_c0 hoB3 2, hcB3, HahnSeries.coeff_eq_zero_of_lt_orderTop h3q_tail]; norm_num
  rcases mul_eq_zero.mp (by linear_combination huv2 : (u - v) * (u + v) = 0) with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) hadd
    rw [HahnSeries.coeff_add, HahnSeries.coeff_zero, hcu, hcv] at hc
    exact h2 (by linear_combination hc)

private lemma mod8_bn0_bn4_bn2_sq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket (-1) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) ^ 2 *
        qBracket (q ^ 2) (q ^ 8) ^ 2 = 2 := by
  calc qBracket (-1) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) ^ 2 *
          qBracket (q ^ 2) (q ^ 8) ^ 2
      = qBracket (-1) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8) *
          (qBracket (q ^ 2) (q ^ 8) ^ 2 * qBracket (-q ^ 2) (q ^ 8) ^ 2) := by ring
    _ = qBracket (-1) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8) * qBracket (q ^ 4) (q ^ 8) := by
        rw [mod8_two_sq_mul_neg_two_sq hq0 hq]
    _ = 2 := mod8_neg_one_neg_four_mul_four hq0 hq

private lemma series_zero_evals {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    seriesR1 (0 : K⸨X⸩) = 1 / 4 ∧ seriesR2 (0 : K⸨X⸩) = -(1 / 4) ∧
      seriesF1 (0 : K⸨X⸩) = 1 / 4 ∧ seriesF2 (0 : K⸨X⸩) = -(1 / 4) := by
  have h2q : (2 : K⸨X⸩) ≠ 0 := two_ne_zero_laurent' h2
  have hj0 : ∀ {m : ℕ}, 0 < m → jSeries m (0 : K⸨X⸩) = 1 := fun hm ↦ by
    rw [jSeries_def, zero_pow hm.ne', qPochInf_zero_left]
  have hqb0 : qBracket (0 : K⸨X⸩) 0 = 1 := by
    rw [qBracket_def, zero_div, qPochInf_zero_left, mul_one]
  have hqbm1 : qBracket (-1 : K⸨X⸩) 0 = 2 := by
    rw [qBracket_def, zero_div, qPochInf_zero_right, qPochInf_zero_left, mul_one]; ring
  have hp0 : ∀ {n : ℕ}, n ≠ 0 → (0 : K⸨X⸩) ^ n = 0 := fun hn ↦ zero_pow hn
  have ha0 : seriesA0 (0 : K⸨X⸩) = 1 := by
    rw [seriesA0_eq_qBracket, hp0 (by decide), hp0 (by decide), neg_zero,
      hj0 (by omega), hqb0, mul_one, div_one]
  have hb0 : seriesB0 (0 : K⸨X⸩) = 1 := by
    rw [seriesB0_eq_qBracket, hp0 (by decide), hp0 (by decide), hp0 (by decide),
      neg_zero, hj0 (by omega), hqb0, mul_one, div_one]
  have hphi0 : phiSeries (0 : K⸨X⸩) = 1 := by
    rw [phiSeries_def, hj0 (by omega), hj0 (by omega), hj0 (by omega)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [seriesR1_def, hp0 (by decide : 8 ≠ 0), hp0 (by decide : 4 ≠ 0),
      hp0 (by decide : 3 ≠ 0), hp0 (by decide : 2 ≠ 0), neg_zero, hqb0, hqbm1,
      hj0 one_pos, hj0 (m := 8) (by decide), sub_zero, zero_div, one_pow, mul_one]
    rw [show (4 : K⸨X⸩) = 2 * 2 by ring]; field_simp [h2q]
  · simp only [seriesR2_def, hp0 (by decide : 8 ≠ 0), hp0 (by decide : 4 ≠ 0),
      hp0 (by decide : 3 ≠ 0), hp0 (by decide : 2 ≠ 0), neg_zero, hqb0, hqbm1,
      hj0 one_pos, hj0 (m := 8) (by decide), mul_zero, zero_div, sub_zero, add_zero,
      one_pow, mul_one]
    rw [show (4 : K⸨X⸩) = 2 * 2 by ring]; field_simp [h2q]; ring
  · simp only [seriesF1_def, ha0, hb0, hj0 one_pos, zero_div, zero_mul, add_zero, mul_one]
  · simp only [seriesF2_def, ha0, hb0, hphi0, hj0 one_pos, hp0 (by decide : 2 ≠ 0),
      zero_div, zero_mul, sub_zero, one_pow, mul_one]

end ModEightTheta

/-! ### Section 3: Identities `\eqref{rf1}` and `\eqref{rf11}` -/

section Rf1Identities

/-- **Matching identity `\eqref{rf1}`** (`main.tex` line 891):
$R_1(q) = f_1(q^2) - q f_3(q^2)$ for `(2 : K) ≠ 0` and `0 < q.orderTop`. -/
theorem seriesR1_eq_f1_sub_q_mul_f3 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    seriesR1 q = seriesF1 (q ^ 2) - q * seriesF3 (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    obtain ⟨hr1, _, hf1, _⟩ := series_zero_evals h2
    rw [hr1, zero_pow (by decide : 2 ≠ 0), hf1, zero_mul, sub_zero]
  have h2q : (2 : K⸨X⸩) ≠ 0 := two_ne_zero_laurent' h2
  have h4q : (4 : K⸨X⸩) ≠ 0 := four_ne_zero_laurent' h2
  obtain ⟨hb1, hb2, hb3, hb4⟩ := mod8_pos_ne_zero hq0 hq
  obtain ⟨hbn0, hbn2, hbn4⟩ := mod8_neg_ne_zero h2 hq0 hq
  have hj2 : jSeries 2 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 2) hq
  have hj8 : jSeries 8 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 8) hq
  set B1 := qBracket q (q ^ 8); set B2 := qBracket (q ^ 2) (q ^ 8)
  set B3 := qBracket (q ^ 3) (q ^ 8); set B4 := qBracket (q ^ 4) (q ^ 8)
  set BN0 := qBracket (-1) (q ^ 8); set BN1 := qBracket (-q) (q ^ 8)
  set BN2 := qBracket (-q ^ 2) (q ^ 8); set BN3 := qBracket (-q ^ 3) (q ^ 8)
  set BN4 := qBracket (-q ^ 4) (q ^ 8); set J8 := jSeries 8 q
  have hR1 : seriesR1 q = B2 ^ 2 * J8 / (4 * B1 ^ 2 * B3) := by
    have hJ1sq : jSeries 1 q ^ 2 = B1 ^ 2 * B2 ^ 2 * B3 ^ 2 * B4 * J8 ^ 2 := by
      rw [mod8_jSeries1_eq hq0 hq, mul_pow, mul_pow, mod8_jSeries2_sq hq0 hq]; ring
    have hsub : BN3 ^ 2 / BN0 - q ^ 2 * BN1 ^ 2 / BN4 =
        B3 ^ 2 * B2 * B4 / (BN0 * BN2 * BN4) := by
      field_simp [hbn0, hbn2, hbn4]; linear_combination mod8_wm hq0 hq
    have hmod_bn : BN0 * BN4 * BN2 ^ 2 * B2 ^ 2 = 2 := mod8_bn0_bn4_bn2_sq hq0 hq
    rw [seriesR1_def, hJ1sq]
    change (BN3 ^ 2 / BN0 - q ^ 2 * BN1 ^ 2 / BN4) *
        (B2 * J8 ^ 3 / (2 * (BN2 * B3) * (B1 ^ 2 * B2 ^ 2 * B3 ^ 2 * B4 * J8 ^ 2))) =
      B2 ^ 2 * J8 / (4 * B1 ^ 2 * B3)
    rw [hsub, show (4 : K⸨X⸩) = 2 * (BN0 * BN4 * BN2 ^ 2 * B2 ^ 2) by rw [hmod_bn]; ring]
    field_simp [h2q, hbn0, hbn2, hbn4, hb1, hb2, hb3, hb4, hj8]
  have hF : seriesF1 (q ^ 2) - q * seriesF3 (q ^ 2) = BN1 * BN3 * B2 * J8 / (4 * B1) := by
    have hj12 : jSeries 1 (q ^ 2) = jSeries 2 q := by rw [jSeries_def, jSeries_def, pow_one]
    have hfac : seriesF1 (q ^ 2) - q * seriesF3 (q ^ 2) =
        (seriesA0 (q ^ 2) + q * seriesA2 (q ^ 2)) *
          (seriesB0 (q ^ 2) + q * seriesB2 (q ^ 2)) / (4 * jSeries 2 q) := by
      rw [seriesF1_def, seriesF3_def, hj12]; ring
    rw [hfac, ← jSeries_one_neg_eq_seriesA0_add_q_mul_seriesA2 hq,
      seriesB0_add_q_mul_seriesB2_eq_seriesA0_neg hq, mod8_jSeries1_neg_eq hq0 hq,
      seriesA0_eq_qBracket, jSeries_def 8 (-q), show (-q) ^ 8 = q ^ 8 by ring,
      ← jSeries_def 8 q, show (-q) ^ 2 = q ^ 2 by ring, neg_neg]
    change BN1 * BN3 * jSeries 2 q * (J8 * B2 / B1) / (4 * jSeries 2 q) =
      BN1 * BN3 * B2 * J8 / (4 * B1)
    field_simp [h4q, hj2, hb1]
  have hbn13 : BN1 * BN3 = B2 / (B1 * B3) := by
    field_simp [hb1, hb3]; linear_combination mod8_one_three_prod hq0 hq
  rw [hR1, hF, hbn13]
  field_simp [h4q, hb1, hb3]

private lemma qBracket_pow_mod4_split {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {r : ℕ} (hr0 : 0 < r) (hr16 : r < 16) :
    qBracket (q ^ r) (q ^ 16) =
      qBracket (q ^ r) (q ^ 64) * qBracket (q ^ (16 - r)) (q ^ 64) *
        qBracket (q ^ (16 + r)) (q ^ 64) * qBracket (q ^ (32 - r)) (q ^ 64) := by
  have h := qBracket_mod_split (pow_ne_zero r hq0) (pow_ne_zero 16 hq0)
    (orderTop_pow_pos' hq (by omega : 0 < 16)) (by omega : 0 < 4)
  rw [show Finset.range 4 = {0, 1, 2, 3} from by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton] at h
  have hs1 : qBracket (q ^ r * (q ^ 16) ^ 2) (q ^ 64) = qBracket (q ^ (32 - r)) (q ^ 64) := by
    rw [← pow_mul, ← pow_add, add_comm r (16 * 2),
      ← qBracket_pow_symm hq0 (r := 32 - r) (m := 64) (by omega),
      show 64 - (32 - r) = 32 + r by omega]
  have hs2 : qBracket (q ^ r * (q ^ 16) ^ 3) (q ^ 64) = qBracket (q ^ (16 - r)) (q ^ 64) := by
    rw [← pow_mul, ← pow_add, add_comm r (16 * 3),
      ← qBracket_pow_symm hq0 (r := 16 - r) (m := 64) (by omega),
      show 64 - (16 - r) = 48 + r by omega]
  rw [pow_zero, mul_one, pow_one, show (q ^ 16) ^ 4 = q ^ 64 by ring,
    ← pow_add, add_comm r 16, hs1, hs2] at h
  rw [h]; ring

private lemma mod64_jSeries16_eq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    jSeries 16 q = qBracket (q ^ 16) (q ^ 64) * jSeries 32 q := by
  rw [jSeries_def, jSeries_def, qPochInf_even_odd_split (q ^ 16)
    (orderTop_pow_pos' hq (by omega : 0 < 16)), show (q ^ 16) ^ 2 = q ^ 32 by ring,
    show q ^ 16 * q ^ 16 = q ^ 32 by ring,
    qPochInf_even_odd_split (q ^ 16) (orderTop_pow_pos' hq (by omega : 0 < 32)), qBracket_def,
    show (q ^ 32) ^ 2 = q ^ 64 by ring, show q ^ 16 * q ^ 32 = q ^ 48 by ring,
    show q ^ 64 / q ^ 16 = q ^ 48 by rw [div_eq_iff (pow_ne_zero 16 hq0), ← pow_add]]

private lemma mod64_jSeries8_eq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    jSeries 8 q = qBracket (q ^ 8) (q ^ 64) * qBracket (q ^ 24) (q ^ 64) * jSeries 16 q := by
  have h1 : jSeries 8 q = qBracket (q ^ 8) (q ^ 32) * jSeries 16 q := by
    rw [jSeries_def, jSeries_def, qPochInf_even_odd_split (q ^ 8)
      (orderTop_pow_pos' hq (by omega : 0 < 8)), show (q ^ 8) ^ 2 = q ^ 16 by ring,
      show q ^ 8 * q ^ 8 = q ^ 16 by ring,
      qPochInf_even_odd_split (q ^ 8) (orderTop_pow_pos' hq (by omega : 0 < 16)), qBracket_def,
      show (q ^ 16) ^ 2 = q ^ 32 by ring, show q ^ 8 * q ^ 16 = q ^ 24 by ring,
      show q ^ 32 / q ^ 8 = q ^ 24 by rw [div_eq_iff (pow_ne_zero 8 hq0), ← pow_add]]
  have h3 := qBracket_mod2_split_symm' hq0 hq (r := 8) (m := 32)
    (by omega) (by omega) (Or.inl rfl)
  simp only [one_mul, show (32 - 8 : ℕ) = 24 by omega, show (2 * 32 : ℕ) = 64 by omega] at h3
  rw [h1, ← h3]

private lemma mod64_jSeries2_eq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    jSeries 2 q =
      jSeries 8 q * qBracket (q ^ 2) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) *
        qBracket (q ^ 4) (q ^ 32) * qBracket (q ^ 12) (q ^ 32) := by
  have h1 : jSeries 2 q = qBracket (q ^ 2) (q ^ 8) * qPochInf (q ^ 4) (q ^ 8) * jSeries 8 q := by
    rw [jSeries_def, qPochInf_mod_split (q ^ 2) (orderTop_pow_pos' hq (by omega : 0 < 2))
      (by omega : 0 < 4), show Finset.range 4 = {0, 1, 2, 3} from by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    rw [pow_zero, mul_one, pow_one, show (q ^ 2) ^ 4 = q ^ 8 by ring,
      show q ^ 2 * q ^ 2 = q ^ 4 by ring, show q ^ 2 * (q ^ 2) ^ 2 = q ^ 6 by ring,
      show q ^ 2 * (q ^ 2) ^ 3 = q ^ 8 by ring, ← jSeries_def 8 q, qBracket_def,
      show q ^ 8 / q ^ 2 = q ^ 6 by rw [div_eq_iff (pow_ne_zero 2 hq0), ← pow_add]]; ring
  have h2 := qBracket_mod2_split_symm' hq0 hq (r := 2) (m := 8) (by omega) (by omega) (Or.inl rfl)
  simp only [one_mul, show (8 - 2 : ℕ) = 6 by omega, show (2 * 8 : ℕ) = 16 by omega] at h2
  have h3 : qPochInf (q ^ 4) (q ^ 8) =
      qBracket (q ^ 4) (q ^ 32) * qBracket (q ^ 12) (q ^ 32) := by
    rw [qPochInf_mod_split (q ^ 4) (orderTop_pow_pos' hq (by omega : 0 < 8)) (by omega : 0 < 4),
      show Finset.range 4 = {0, 1, 2, 3} from by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    rw [pow_zero, mul_one, pow_one, show (q ^ 8) ^ 4 = q ^ 32 by ring,
      show q ^ 4 * q ^ 8 = q ^ 12 by ring, show q ^ 4 * (q ^ 8) ^ 2 = q ^ 20 by ring,
      show q ^ 4 * (q ^ 8) ^ 3 = q ^ 28 by ring, qBracket_def, qBracket_def,
      show q ^ 32 / q ^ 4 = q ^ 28 by rw [div_eq_iff (pow_ne_zero 4 hq0), ← pow_add],
      show q ^ 32 / q ^ 12 = q ^ 20 by rw [div_eq_iff (pow_ne_zero 12 hq0), ← pow_add]]; ring
  rw [h1, ← h2, h3]; ring

private lemma mod8_split_16 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {r : ℕ} (hr0 : 0 < r) (hr8 : r < 8) :
    qBracket (q ^ r) (q ^ 8) = qBracket (q ^ r) (q ^ 16) * qBracket (q ^ (8 - r)) (q ^ 16) := by
  have h := qBracket_mod2_split_symm' hq0 hq hr0 hr8 (Or.inl rfl)
  simp only [one_mul, show 2 * 8 = 16 by omega] at h; exact h.symm

private lemma mod8_neg_16 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {r : ℕ} (hr0 : 0 < r) (hr8 : r < 8) :
    qBracket (-q ^ r) (q ^ 8) =
      qBracket (q ^ (2 * r)) (q ^ 16) /
        (qBracket (q ^ r) (q ^ 16) * qBracket (q ^ (8 - r)) (q ^ 16)) := by
  have hm := qBracket_mul_neg (pow_ne_zero r hq0) (orderTop_pow_pos' hq (by omega : 0 < 8))
  rw [← pow_mul, mul_comm r 2, show (q ^ 8) ^ 2 = q ^ 16 by ring] at hm
  rw [← hm, mod8_split_16 hq0 hq hr0 hr8]
  field_simp [qBracket_pow_ne_zero' hq0 hq hr0 (by omega : r < 16),
    qBracket_pow_ne_zero' hq0 hq (by omega : 0 < 8 - r) (by omega : 8 - r < 16)]

private lemma rf1_lhs_alg {F : Type*} [Field F] {q P1 P2 P3 P4 P5 P6 P7 P8 J8 J16 : F}
    (hq0 : q ≠ 0) (h2 : (2 : F) ≠ 0) (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0) (hP3 : P3 ≠ 0)
    (hP4 : P4 ≠ 0) (hP5 : P5 ≠ 0) (hP6 : P6 ≠ 0) (hP7 : P7 ≠ 0) (hP8 : P8 ≠ 0)
    (hJ16 : J16 ≠ 0) (hJ8 : J8 ^ 2 = P8 * J16 ^ 2) :
    (P3 ^ 3 * P4 * P5 ^ 3 * J8 ^ 13 / (q ^ 6 * J16 ^ 14)) *
        (((P6 / (P3 * P5)) ^ 2 / (2 / P8) -
            q ^ 2 * (P2 / (P1 * P7)) ^ 2 / (P8 / (P4 * P4))) *
          (P2 * P6 * J8 ^ 3 / (2 * (P4 / (P2 * P6) * (P3 * P5)) *
            (P1 ^ 2 * P2 ^ 2 * P3 ^ 2 * P4 ^ 2 * P5 ^ 2 * P6 ^ 2 * P7 ^ 2 * P8 *
              J16 ^ 2)))) =
      (P6 * J16) ^ 2 * (P8 * J16) ^ 8 /
          (4 * q ^ 6 * (P1 * J16) ^ 2 * (P3 * J16) ^ 2 * (P4 * J16) ^ 2 *
            (P5 * J16) ^ 2 * (P7 * J16) ^ 2) -
        (P2 * J16) ^ 2 * (P8 * J16) ^ 6 /
          (2 * q ^ 4 * (P1 * J16) ^ 4 * (P7 * J16) ^ 4) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hJ16pow : J8 ^ 13 * J8 ^ 3 = P8 ^ 8 * J16 ^ 16 := by
    calc J8 ^ 13 * J8 ^ 3 = (J8 ^ 2) ^ 8 := by ring
      _ = (P8 * J16 ^ 2) ^ 8 := by rw [hJ8]
      _ = P8 ^ 8 * J16 ^ 16 := by ring
  calc (P3 ^ 3 * P4 * P5 ^ 3 * J8 ^ 13 / (q ^ 6 * J16 ^ 14)) *
        (((P6 / (P3 * P5)) ^ 2 / (2 / P8) - q ^ 2 * (P2 / (P1 * P7)) ^ 2 / (P8 / (P4 * P4))) *
          (P2 * P6 * J8 ^ 3 / (2 * (P4 / (P2 * P6) * (P3 * P5)) *
            (P1 ^ 2 * P2 ^ 2 * P3 ^ 2 * P4 ^ 2 * P5 ^ 2 * P6 ^ 2 * P7 ^ 2 * P8 * J16 ^ 2))))
      = (P3 ^ 3 * P4 * P5 ^ 3 / (q ^ 6 * J16 ^ 14)) *
          (((P6 / (P3 * P5)) ^ 2 / (2 / P8) -
              q ^ 2 * (P2 / (P1 * P7)) ^ 2 / (P8 / (P4 * P4))) *
            (P2 * P6 / (2 * (P4 / (P2 * P6) * (P3 * P5)) *
              (P1 ^ 2 * P2 ^ 2 * P3 ^ 2 * P4 ^ 2 * P5 ^ 2 * P6 ^ 2 * P7 ^ 2 * P8 *
                J16 ^ 2)))) * (J8 ^ 13 * J8 ^ 3) := by ring
    _ = _ := by
        rw [hJ16pow]
        field_simp [hq0, h2, h4, hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hJ16]
        ring

private lemma rf1_lhs_jPair {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (qBracket (q ^ 3) (q ^ 16) ^ 3 * qBracket (q ^ 4) (q ^ 16) *
          qBracket (q ^ 5) (q ^ 16) ^ 3 * jSeries 8 q ^ 13 / (q ^ 6 * jSeries 16 q ^ 14)) *
        seriesR1 q =
      jPair 6 16 q ^ 2 * jPair 8 16 q ^ 8 /
          (4 * q ^ 6 * jPair 1 16 q ^ 2 * jPair 3 16 q ^ 2 * jPair 4 16 q ^ 2 *
            jPair 5 16 q ^ 2 * jPair 7 16 q ^ 2) -
        jPair 2 16 q ^ 2 * jPair 8 16 q ^ 6 /
          (2 * q ^ 4 * jPair 1 16 q ^ 4 * jPair 7 16 q ^ 4) := by
  have hp : ∀ {r : ℕ}, 0 < r → r < 16 → qBracket (q ^ r) (q ^ 16) ≠ 0 := fun hr0 hr16 ↦
    qBracket_pow_ne_zero' hq0 hq hr0 hr16
  have hbn0 : qBracket (-1) (q ^ 8) = 2 / qBracket (q ^ 8) (q ^ 16) := by
    have h044 := mod8_neg_one_neg_four_mul_four hq0 hq
    rw [mod8_neg_16 hq0 hq (by omega) (by omega), mod8_split_16 hq0 hq (by omega) (by omega)]
      at h044
    field_simp [hp (r := 4) (by decide) (by decide),
      hp (r := 8) (by decide) (by decide)] at h044 ⊢
    linear_combination h044
  have hj8sq : jSeries 8 q ^ 2 = qBracket (q ^ 8) (q ^ 16) * jSeries 16 q ^ 2 := by
    rw [jSeries_def 8, jSeries_def 16, qPochInf_even_odd_split (q ^ 8)
      (orderTop_pow_pos' hq (by omega : 0 < 8)), show (q ^ 8) ^ 2 = q ^ 16 by ring,
      show q ^ 8 * q ^ 8 = q ^ 16 by ring, qBracket_def,
      show q ^ 16 / q ^ 8 = q ^ 8 by rw [div_eq_iff (pow_ne_zero 8 hq0), ← pow_add]]
    ring
  have hj1sq : jSeries 1 q ^ 2 =
      qBracket q (q ^ 16) ^ 2 * qBracket (q ^ 2) (q ^ 16) ^ 2 * qBracket (q ^ 3) (q ^ 16) ^ 2 *
        qBracket (q ^ 4) (q ^ 16) ^ 2 * qBracket (q ^ 5) (q ^ 16) ^ 2 *
        qBracket (q ^ 6) (q ^ 16) ^ 2 * qBracket (q ^ 7) (q ^ 16) ^ 2 *
        qBracket (q ^ 8) (q ^ 16) * jSeries 16 q ^ 2 := by
    rw [mod8_jSeries1_eq hq0 hq, mul_pow, mul_pow, mod8_jSeries2_sq hq0 hq,
      show qBracket q (q ^ 8) = qBracket q (q ^ 16) * qBracket (q ^ 7) (q ^ 16) by
        simpa using mod8_split_16 hq0 hq one_pos (by omega),
      mod8_split_16 hq0 hq (by omega : 0 < 2) (by omega),
      mod8_split_16 hq0 hq (by omega : 0 < 3) (by omega),
      mod8_split_16 hq0 hq (by omega : 0 < 4) (by omega), hj8sq]; ring
  have hb2 := mod8_split_16 hq0 hq (by omega : 0 < 2) (by omega)
  have hb3 := mod8_split_16 hq0 hq (by omega : 0 < 3) (by omega)
  have hbn1 : qBracket (-q) (q ^ 8) =
      qBracket (q ^ 2) (q ^ 16) / (qBracket q (q ^ 16) * qBracket (q ^ 7) (q ^ 16)) := by
    simpa using mod8_neg_16 hq0 hq one_pos (by omega)
  have hbn2 := mod8_neg_16 hq0 hq (by omega : 0 < 2) (by omega)
  have hbn3 := mod8_neg_16 hq0 hq (by omega : 0 < 3) (by omega)
  have hbn4 := mod8_neg_16 hq0 hq (by omega : 0 < 4) (by omega)
  simp only [Nat.reduceSub, Nat.reduceMul] at hb2 hb3 hbn2 hbn3 hbn4
  have hjP := fun (r : ℕ) (hr : r ≤ 16) ↦ jPair_eq_qBracket_mul_jSeries hr hq0
  rw [hjP 1 (by decide), hjP 2 (by decide), hjP 3 (by decide), hjP 4 (by decide),
    hjP 5 (by decide), hjP 6 (by decide), hjP 7 (by decide), hjP 8 (by decide), pow_one,
    seriesR1_def, hbn0, hbn1, hbn2, hbn3, hbn4, hb2, hb3, hj1sq]
  exact rf1_lhs_alg hq0 (two_ne_zero_laurent' h2) (by simpa using hp one_pos (by omega))
    (hp (by omega) (by omega)) (hp (by omega) (by omega)) (hp (by omega) (by omega))
    (hp (by omega) (by omega)) (hp (by omega) (by omega)) (hp (by omega) (by omega))
    (hp (by omega) (by omega)) (jSeries_ne_zero (by omega : 0 < 16) hq) hj8sq

private lemma rf1_hjratio_alg {F : Type*} [Field F]
    {q Q8 Q16 Q24 B3 B4 B5 B12 D28 J2 J8 J16 J32 : F}
    (hq0 : q ≠ 0) (h4 : (4 : F) ≠ 0) (hQ16 : Q16 ≠ 0) (hD28 : D28 ≠ 0)
    (hJ8nz : J8 ≠ 0) (hJ16nz : J16 ≠ 0) (hJ32nz : J32 ≠ 0)
    (hJ16 : J16 = Q16 * J32) (hJ8 : J8 = Q8 * Q24 * J16) (hJ2 : J2 = J8 * D28) :
    (B3 ^ 3 * B4 * B5 ^ 3 * J8 ^ 13 / (q ^ 6 * J16 ^ 14)) *
        (J16 * B4 * (J32 * B12) / (4 * J2)) =
      B3 ^ 3 * B5 ^ 3 * Q8 ^ 12 * Q24 ^ 12 * B4 ^ 2 * B12 / (4 * q ^ 6 * Q16 * D28) := by
  have h12 : J8 ^ 13 = (Q8 * Q24) ^ 12 * J16 ^ 12 * J8 := by
    rw [show J8 ^ 13 = J8 ^ 12 * J8 by ring, hJ8]; ring
  have h14 : J16 ^ 14 = J16 ^ 13 * (Q16 * J32) := by
    rw [show J16 ^ 14 = J16 ^ 13 * J16 by ring, hJ16]
  rw [hJ2, h12, h14]
  field_simp [hq0, h4, hQ16, hD28, hJ8nz, hJ16nz, hJ32nz]

private lemma rf1_rhs_alg {F : Type*} [Field F]
    {q Q2 Q4 Q6 Q10 Q12 Q14 Q16 Q18 Q20 Q22 Q26 Q28 Q30 K J64 : F}
    (hq0 : q ≠ 0) (h4 : (4 : F) ≠ 0) (hQ2 : Q2 ≠ 0) (hQ4 : Q4 ≠ 0) (hQ6 : Q6 ≠ 0)
    (hQ10 : Q10 ≠ 0) (hQ12 : Q12 ≠ 0) (hQ14 : Q14 ≠ 0) (hQ16 : Q16 ≠ 0) (hQ18 : Q18 ≠ 0)
    (hQ20 : Q20 ≠ 0) (hQ22 : Q22 ≠ 0) (hQ26 : Q26 ≠ 0) (hQ28 : Q28 ≠ 0) (hQ30 : Q30 ≠ 0)
    (hJ64 : J64 ≠ 0) :
    let D28 := Q2 * Q4 * Q6 * Q10 * Q12 * Q14 * Q18 * Q20 * Q22 * Q26 * Q28 * Q30
    let FF := K * Q4 ^ 2 * Q12 ^ 3 * Q20 ^ 3 * Q28 ^ 2 / (4 * q ^ 6 * Q16 * D28)
    FF / ((Q4 * Q28) / (Q2 * Q14 * Q18 * Q30) * (Q12 / (Q6 * Q26))) =
        K * Q12 * Q20 ^ 2 * J64 ^ 51 /
          (4 * q ^ 6 * (Q10 * J64) * (Q16 * J64) * (Q22 * J64) * J64 ^ 48) ∧
      q ^ 2 * FF / ((Q12 * Q20) / (Q6 * Q10 * Q22 * Q26) * (Q20 / (Q10 * Q22))) =
        K * Q4 * Q10 * Q12 * Q22 * Q28 * J64 ^ 53 /
          (4 * q ^ 4 * (Q2 * J64) * (Q14 * J64) * (Q16 * J64) * (Q18 * J64) *
            (Q30 * J64) * J64 ^ 48) ∧
      q * FF / ((Q4 * Q28) / (Q2 * Q14 * Q18 * Q30) * (Q20 / (Q10 * Q22))) =
        K * Q12 ^ 2 * Q20 * J64 ^ 51 /
          (4 * q ^ 5 * (Q6 * J64) * (Q16 * J64) * (Q26 * J64) * J64 ^ 48) ∧
      q * FF / ((Q12 * Q20) / (Q6 * Q10 * Q22 * Q26) * (Q12 / (Q6 * Q26))) =
        K * Q4 * Q6 * Q20 * Q26 * Q28 * J64 ^ 53 /
          (4 * q ^ 5 * (Q2 * J64) * (Q14 * J64) * (Q16 * J64) * (Q18 * J64) *
            (Q30 * J64) * J64 ^ 48) := by
  intro D28 FF
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · dsimp [FF, D28]
    field_simp [hq0, h4, hJ64, hQ2, hQ4, hQ6, hQ10, hQ12, hQ14, hQ16, hQ18, hQ20, hQ22, hQ26,
      hQ28, hQ30]

private lemma rf1_rhs_num_alg {R : Type*} [CommRing R]
    (Q3 Q4 Q5 Q6 Q8 Q10 Q11 Q12 Q13 Q19 Q20 Q21 Q22 Q24 Q26 Q27 Q28 Q29 J64 : R) :
    let K := Q3 ^ 3 * Q5 ^ 3 * Q8 ^ 12 * Q11 ^ 3 * Q13 ^ 3 * Q19 ^ 3 * Q21 ^ 3 *
      Q24 ^ 12 * Q27 ^ 3 * Q29 ^ 3
    (Q3 * J64) ^ 3 * (Q5 * J64) ^ 3 * (Q8 * J64) ^ 12 * (Q11 * J64) ^ 3 * (Q12 * J64) *
        (Q13 * J64) ^ 3 * (Q19 * J64) ^ 3 * (Q20 * J64) ^ 2 * (Q21 * J64) ^ 3 *
        (Q24 * J64) ^ 12 * (Q27 * J64) ^ 3 * (Q29 * J64) ^ 3 =
      K * Q12 * Q20 ^ 2 * J64 ^ 51 ∧
    (Q3 * J64) ^ 3 * (Q4 * J64) * (Q5 * J64) ^ 3 * (Q8 * J64) ^ 12 * (Q10 * J64) *
        (Q11 * J64) ^ 3 * (Q12 * J64) * (Q13 * J64) ^ 3 * (Q19 * J64) ^ 3 * (Q21 * J64) ^ 3 *
        (Q22 * J64) * (Q24 * J64) ^ 12 * (Q27 * J64) ^ 3 * (Q28 * J64) * (Q29 * J64) ^ 3 =
      K * Q4 * Q10 * Q12 * Q22 * Q28 * J64 ^ 53 ∧
    (Q3 * J64) ^ 3 * (Q5 * J64) ^ 3 * (Q8 * J64) ^ 12 * (Q11 * J64) ^ 3 * (Q12 * J64) ^ 2 *
        (Q13 * J64) ^ 3 * (Q19 * J64) ^ 3 * (Q20 * J64) * (Q21 * J64) ^ 3 * (Q24 * J64) ^ 12 *
        (Q27 * J64) ^ 3 * (Q29 * J64) ^ 3 =
      K * Q12 ^ 2 * Q20 * J64 ^ 51 ∧
    (Q3 * J64) ^ 3 * (Q4 * J64) * (Q5 * J64) ^ 3 * (Q6 * J64) * (Q8 * J64) ^ 12 *
        (Q11 * J64) ^ 3 * (Q13 * J64) ^ 3 * (Q19 * J64) ^ 3 * (Q20 * J64) * (Q21 * J64) ^ 3 *
        (Q24 * J64) ^ 12 * (Q26 * J64) * (Q27 * J64) ^ 3 * (Q28 * J64) * (Q29 * J64) ^ 3 =
      K * Q4 * Q6 * Q20 * Q26 * Q28 * J64 ^ 53 := by
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma rf1_rhs_jPair {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (qBracket (q ^ 3) (q ^ 16) ^ 3 * qBracket (q ^ 4) (q ^ 16) *
          qBracket (q ^ 5) (q ^ 16) ^ 3 * jSeries 8 q ^ 13 / (q ^ 6 * jSeries 16 q ^ 14)) *
        (seriesF1 (q ^ 2) - q * seriesF3 (q ^ 2)) =
      jPair 3 64 q ^ 3 * jPair 5 64 q ^ 3 * jPair 8 64 q ^ 12 * jPair 11 64 q ^ 3 *
            jPair 12 64 q * jPair 13 64 q ^ 3 * jPair 19 64 q ^ 3 * jPair 20 64 q ^ 2 *
            jPair 21 64 q ^ 3 * jPair 24 64 q ^ 12 * jPair 27 64 q ^ 3 * jPair 29 64 q ^ 3 /
          (4 * q ^ 6 * jPair 10 64 q * jPair 16 64 q * jPair 22 64 q * jSeries 64 q ^ 48) +
        jPair 3 64 q ^ 3 * jPair 4 64 q * jPair 5 64 q ^ 3 * jPair 8 64 q ^ 12 *
            jPair 10 64 q * jPair 11 64 q ^ 3 * jPair 12 64 q * jPair 13 64 q ^ 3 *
            jPair 19 64 q ^ 3 * jPair 21 64 q ^ 3 * jPair 22 64 q * jPair 24 64 q ^ 12 *
            jPair 27 64 q ^ 3 * jPair 28 64 q * jPair 29 64 q ^ 3 /
          (4 * q ^ 4 * jPair 2 64 q * jPair 14 64 q * jPair 16 64 q * jPair 18 64 q *
            jPair 30 64 q * jSeries 64 q ^ 48) +
        jPair 3 64 q ^ 3 * jPair 5 64 q ^ 3 * jPair 8 64 q ^ 12 * jPair 11 64 q ^ 3 *
            jPair 12 64 q ^ 2 * jPair 13 64 q ^ 3 * jPair 19 64 q ^ 3 * jPair 20 64 q *
            jPair 21 64 q ^ 3 * jPair 24 64 q ^ 12 * jPair 27 64 q ^ 3 * jPair 29 64 q ^ 3 /
          (4 * q ^ 5 * jPair 6 64 q * jPair 16 64 q * jPair 26 64 q * jSeries 64 q ^ 48) +
        jPair 3 64 q ^ 3 * jPair 4 64 q * jPair 5 64 q ^ 3 * jPair 6 64 q *
            jPair 8 64 q ^ 12 * jPair 11 64 q ^ 3 * jPair 13 64 q ^ 3 * jPair 19 64 q ^ 3 *
            jPair 20 64 q * jPair 21 64 q ^ 3 * jPair 24 64 q ^ 12 * jPair 26 64 q *
            jPair 27 64 q ^ 3 * jPair 28 64 q * jPair 29 64 q ^ 3 /
          (4 * q ^ 5 * jPair 2 64 q * jPair 14 64 q * jPair 16 64 q * jPair 18 64 q *
            jPair 30 64 q * jSeries 64 q ^ 48) := by
  have h2q : (2 : K⸨X⸩) ≠ 0 := two_ne_zero_laurent' h2
  have h4q : (4 : K⸨X⸩) ≠ 0 := by
    rw [show (4 : K⸨X⸩) = 2 * 2 by ring]; exact mul_ne_zero h2q h2q
  have hqnz : ∀ {r : ℕ}, 0 < r → r < 64 → qBracket (q ^ r) (q ^ 64) ≠ 0 := fun hr0 hr64 ↦
    qBracket_pow_ne_zero' hq0 hq hr0 hr64
  have hj2 : jSeries 2 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 2) hq
  have hj8 : jSeries 8 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 8) hq
  have hj16 : jSeries 16 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 16) hq
  have hj32 : jSeries 32 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 32) hq
  have hj64 : jSeries 64 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 64) hq
  have hbm2 : qBracket (-q ^ 2) (q ^ 16) ≠ 0 :=
    qBracket_neg_pow_ne_zero' hq0 hq (r := 2) (m := 16) (by omega) (by omega)
  have hbm6 : qBracket (-q ^ 6) (q ^ 16) ≠ 0 :=
    qBracket_neg_pow_ne_zero' hq0 hq (r := 6) (m := 16) (by omega) (by omega)
  have hbm6_32 : qBracket (-q ^ 6) (q ^ 32) ≠ 0 :=
    qBracket_neg_pow_ne_zero' hq0 hq (r := 6) (m := 32) (by omega) (by omega)
  have hbm10_32 : qBracket (-q ^ 10) (q ^ 32) ≠ 0 :=
    qBracket_neg_pow_ne_zero' hq0 hq (r := 10) (m := 32) (by omega) (by omega)
  set Q2 := qBracket (q ^ 2) (q ^ 64); set Q3 := qBracket (q ^ 3) (q ^ 64)
  set Q4 := qBracket (q ^ 4) (q ^ 64); set Q5 := qBracket (q ^ 5) (q ^ 64)
  set Q6 := qBracket (q ^ 6) (q ^ 64); set Q8 := qBracket (q ^ 8) (q ^ 64)
  set Q10 := qBracket (q ^ 10) (q ^ 64); set Q11 := qBracket (q ^ 11) (q ^ 64)
  set Q12 := qBracket (q ^ 12) (q ^ 64); set Q13 := qBracket (q ^ 13) (q ^ 64)
  set Q14 := qBracket (q ^ 14) (q ^ 64); set Q16 := qBracket (q ^ 16) (q ^ 64)
  set Q18 := qBracket (q ^ 18) (q ^ 64); set Q19 := qBracket (q ^ 19) (q ^ 64)
  set Q20 := qBracket (q ^ 20) (q ^ 64); set Q21 := qBracket (q ^ 21) (q ^ 64)
  set Q22 := qBracket (q ^ 22) (q ^ 64); set Q24 := qBracket (q ^ 24) (q ^ 64)
  set Q26 := qBracket (q ^ 26) (q ^ 64); set Q27 := qBracket (q ^ 27) (q ^ 64)
  set Q28 := qBracket (q ^ 28) (q ^ 64); set Q29 := qBracket (q ^ 29) (q ^ 64)
  set Q30 := qBracket (q ^ 30) (q ^ 64)
  have hQ (r : ℕ) (h1 : 0 < r := by decide) (h2 : r < 64 := by decide) :
      qBracket (q ^ r) (q ^ 64) ≠ 0 := hqnz h1 h2
  have hs16 := fun (r : ℕ) (h1 : 0 < r) (h2 : r < 16) ↦ qBracket_pow_mod4_split hq0 hq h1 h2
  have hp2_64 : qBracket (q ^ 2) (q ^ 16) = Q2 * Q14 * Q18 * Q30 := by
    simpa using hs16 2 (by decide) (by decide)
  have hp3_64 : qBracket (q ^ 3) (q ^ 16) = Q3 * Q13 * Q19 * Q29 := by
    simpa using hs16 3 (by decide) (by decide)
  have hp4_64 : qBracket (q ^ 4) (q ^ 16) = Q4 * Q12 * Q20 * Q28 := by
    simpa using hs16 4 (by decide) (by decide)
  have hp5_64 : qBracket (q ^ 5) (q ^ 16) = Q5 * Q11 * Q21 * Q27 := by
    simpa using hs16 5 (by decide) (by decide)
  have hp6_64 : qBracket (q ^ 6) (q ^ 16) = Q6 * Q10 * Q22 * Q26 := by
    simpa using hs16 6 (by decide) (by decide)
  have hs32 : ∀ {r : ℕ}, 0 < r → r < 32 →
      qBracket (q ^ r) (q ^ 32) = qBracket (q ^ r) (q ^ 64) * qBracket (q ^ (32 - r)) (q ^ 64) :=
    fun h1 h2 ↦ by simpa using (qBracket_mod2_split_symm' hq0 hq h1 h2 (Or.inl rfl)).symm
  have hb4_32 : qBracket (q ^ 4) (q ^ 32) = Q4 * Q28 := hs32 (by decide) (by decide)
  have hb6_32 : qBracket (q ^ 6) (q ^ 32) = Q6 * Q26 := hs32 (by decide) (by decide)
  have hb10_32 : qBracket (q ^ 10) (q ^ 32) = Q10 * Q22 := hs32 (by decide) (by decide)
  have hb12_32 : qBracket (q ^ 12) (q ^ 32) = Q12 * Q20 := hs32 (by decide) (by decide)
  have hbm2_64 : qBracket (-q ^ 2) (q ^ 16) = (Q4 * Q28) / (Q2 * Q14 * Q18 * Q30) := by
    have hm := qBracket_mul_neg (pow_ne_zero 2 hq0) (orderTop_pow_pos' hq (by omega : 0 < 16))
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 16) ^ 2 = q ^ 32 by ring,
      hp2_64, hb4_32] at hm
    rw [eq_div_iff (show Q2 * Q14 * Q18 * Q30 ≠ 0 from
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hQ 2) (hQ 14)) (hQ 18)) (hQ 30)), mul_comm, hm]
  have hbm6_64 : qBracket (-q ^ 6) (q ^ 16) = (Q12 * Q20) / (Q6 * Q10 * Q22 * Q26) := by
    have hm := qBracket_mul_neg (pow_ne_zero 6 hq0) (orderTop_pow_pos' hq (by omega : 0 < 16))
    rw [show (q ^ 6) ^ 2 = q ^ 12 by ring, show (q ^ 16) ^ 2 = q ^ 32 by ring,
      hp6_64, hb12_32] at hm
    rw [eq_div_iff (show Q6 * Q10 * Q22 * Q26 ≠ 0 from
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hQ 6) (hQ 10)) (hQ 22)) (hQ 26)), mul_comm, hm]
  have hbm6_32_eq : qBracket (-q ^ 6) (q ^ 32) = Q12 / (Q6 * Q26) := by
    have hm := qBracket_mul_neg (pow_ne_zero 6 hq0) (orderTop_pow_pos' hq (by omega : 0 < 32))
    rw [show (q ^ 6) ^ 2 = q ^ 12 by ring, show (q ^ 32) ^ 2 = q ^ 64 by ring] at hm
    dsimp [Q12]; rw [← hb6_32, ← hm]
    exact (mul_div_cancel_left₀ _ (hb6_32 ▸ mul_ne_zero (hQ 6) (hQ 26))).symm
  have hbm10_32_eq : qBracket (-q ^ 10) (q ^ 32) = Q20 / (Q10 * Q22) := by
    have hm := qBracket_mul_neg (pow_ne_zero 10 hq0) (orderTop_pow_pos' hq (by omega : 0 < 32))
    rw [show (q ^ 10) ^ 2 = q ^ 20 by ring, show (q ^ 32) ^ 2 = q ^ 64 by ring] at hm
    dsimp [Q20]; rw [← hb10_32, ← hm]
    exact (mul_div_cancel_left₀ _ (hb10_32 ▸ mul_ne_zero (hQ 10) (hQ 22))).symm
  set D28 := Q2 * Q4 * Q6 * Q10 * Q12 * Q14 * Q18 * Q20 * Q22 * Q26 * Q28 * Q30
  have hD28 : D28 ≠ 0 := by
    simp only [D28, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hQ 2, hQ 4⟩, hQ 6⟩, hQ 10⟩, hQ 12⟩, hQ 14⟩, hQ 18⟩, hQ 20⟩, hQ 22⟩,
      hQ 26⟩, hQ 28⟩, hQ 30⟩
  have hj2_64 : jSeries 2 q = jSeries 8 q * D28 := by
    rw [mod64_jSeries2_eq hq0 hq, hp2_64, hp6_64, hb4_32, hb12_32]; dsimp [D28]; ring
  set Kv := Q3 ^ 3 * Q5 ^ 3 * Q8 ^ 12 * Q11 ^ 3 * Q13 ^ 3 * Q19 ^ 3 * Q21 ^ 3 *
    Q24 ^ 12 * Q27 ^ 3 * Q29 ^ 3
  set Fv := Kv * Q4 ^ 2 * Q12 ^ 3 * Q20 ^ 3 * Q28 ^ 2 / (4 * q ^ 6 * Q16 * D28)
  have hjRatio : (qBracket (q ^ 3) (q ^ 16) ^ 3 * qBracket (q ^ 4) (q ^ 16) *
        qBracket (q ^ 5) (q ^ 16) ^ 3 * jSeries 8 q ^ 13 / (q ^ 6 * jSeries 16 q ^ 14)) *
      (jSeries 16 q * qBracket (q ^ 4) (q ^ 16) * (jSeries 32 q * qBracket (q ^ 12) (q ^ 32)) /
        (4 * jSeries 2 q)) = Fv := by
    have hstep := rf1_hjratio_alg hq0 h4q (hQ 16) hD28 hj8 hj16 hj32
      (mod64_jSeries16_eq hq0 hq) (mod64_jSeries8_eq hq0 hq) hj2_64
      (B3 := qBracket (q ^ 3) (q ^ 16)) (B4 := qBracket (q ^ 4) (q ^ 16))
      (B5 := qBracket (q ^ 5) (q ^ 16)) (B12 := qBracket (q ^ 12) (q ^ 32))
    rw [hstep, hp3_64, hp4_64, hp5_64, hb12_32,
      show qBracket (q ^ 8) (q ^ 64) = Q8 from rfl,
      show qBracket (q ^ 24) (q ^ 64) = Q24 from rfl]
    dsimp [Fv, Kv]; ring
  have hLHS_split : (qBracket (q ^ 3) (q ^ 16) ^ 3 * qBracket (q ^ 4) (q ^ 16) *
        qBracket (q ^ 5) (q ^ 16) ^ 3 * jSeries 8 q ^ 13 / (q ^ 6 * jSeries 16 q ^ 14)) *
      (seriesF1 (q ^ 2) - q * seriesF3 (q ^ 2)) =
      Fv / (qBracket (-q ^ 2) (q ^ 16) * qBracket (-q ^ 6) (q ^ 32)) +
        q ^ 2 * Fv / (qBracket (-q ^ 6) (q ^ 16) * qBracket (-q ^ 10) (q ^ 32)) +
        q * Fv / (qBracket (-q ^ 2) (q ^ 16) * qBracket (-q ^ 10) (q ^ 32)) +
        q * Fv / (qBracket (-q ^ 6) (q ^ 16) * qBracket (-q ^ 6) (q ^ 32)) := by
    have hj12 : jSeries 1 (q ^ 2) = jSeries 2 q := by rw [jSeries_def, jSeries_def, pow_one]
    have hA0 : seriesA0 (q ^ 2) =
        jSeries 16 q * qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16) := by
      rw [seriesA0_eq_qBracket, jSeries_def, jSeries_def,
        show (q ^ 2) ^ 8 = q ^ 16 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring]
    have hA2 : seriesA2 (q ^ 2) =
        jSeries 16 q * qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16) := by
      rw [seriesA2_eq_qBracket, jSeries_def, jSeries_def, show (q ^ 2) ^ 8 = q ^ 16 by ring,
        show (q ^ 2) ^ 2 = q ^ 4 by ring, show -((q ^ 2) ^ 3) = -q ^ 6 by ring]
    have hB0 : seriesB0 (q ^ 2) =
        jSeries 32 q * qBracket (q ^ 12) (q ^ 32) / qBracket (-q ^ 6) (q ^ 32) := by
      rw [seriesB0_eq_qBracket, jSeries_def, jSeries_def, show (q ^ 2) ^ 16 = q ^ 32 by ring,
        show (q ^ 2) ^ 6 = q ^ 12 by ring, show -((q ^ 2) ^ 3) = -q ^ 6 by ring]
    have hB2 : seriesB2 (q ^ 2) =
        jSeries 32 q * qBracket (q ^ 12) (q ^ 32) / qBracket (-q ^ 10) (q ^ 32) := by
      rw [seriesB2_eq_qBracket, jSeries_def, jSeries_def, show (q ^ 2) ^ 16 = q ^ 32 by ring,
        show (q ^ 2) ^ 6 = q ^ 12 by ring, show -((q ^ 2) ^ 5) = -q ^ 10 by ring]
    rw [seriesF1_def, seriesF3_def, hj12, hA0, hA2, hB0, hB2, ← hjRatio]
    field_simp [hbm2, hbm6, hbm6_32, hbm10_32, h4q, hj2]; ring
  rw [hLHS_split, hbm2_64, hbm6_64, hbm6_32_eq, hbm10_32_eq]
  have hjP := fun (r : ℕ) (hr : r ≤ 64) ↦ jPair_eq_qBracket_mul_jSeries hr hq0
  rw [hjP 2 (by decide), hjP 3 (by decide), hjP 4 (by decide), hjP 5 (by decide),
    hjP 6 (by decide), hjP 8 (by decide), hjP 10 (by decide), hjP 11 (by decide),
    hjP 12 (by decide), hjP 13 (by decide), hjP 14 (by decide), hjP 16 (by decide),
    hjP 18 (by decide), hjP 19 (by decide), hjP 20 (by decide), hjP 21 (by decide),
    hjP 22 (by decide), hjP 24 (by decide), hjP 26 (by decide), hjP 27 (by decide),
    hjP 28 (by decide), hjP 29 (by decide), hjP 30 (by decide)]
  obtain ⟨hT3, hT4, hT5, hT6⟩ := rf1_rhs_alg (K := Kv) (J64 := jSeries 64 q) hq0 h4q
    (hQ 2) (hQ 4) (hQ 6) (hQ 10) (hQ 12) (hQ 14) (hQ 16) (hQ 18) (hQ 20) (hQ 22) (hQ 26)
    (hQ 28) (hQ 30) hj64
  obtain ⟨hR3, hR4, hR5, hR6⟩ := rf1_rhs_num_alg Q3 Q4 Q5 Q6 Q8 Q10 Q11 Q12 Q13 Q19 Q20 Q21
    Q22 Q24 Q26 Q27 Q28 Q29 (jSeries 64 q)
  rw [hR3, hR4, hR5, hR6, ← hT3, ← hT4, ← hT5, ← hT6]

/-- **$J_{r,16}/J_{r,64}$ modular-function form `\eqref{rf11}` of `\eqref{rf1}`**
(`main.tex` lines 898–917). -/
theorem rf1_jPair_form {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    jPair 6 16 q ^ 2 * jPair 8 16 q ^ 8 /
          (4 * q ^ 6 * jPair 1 16 q ^ 2 * jPair 3 16 q ^ 2 * jPair 4 16 q ^ 2 *
            jPair 5 16 q ^ 2 * jPair 7 16 q ^ 2) -
        jPair 2 16 q ^ 2 * jPair 8 16 q ^ 6 /
          (2 * q ^ 4 * jPair 1 16 q ^ 4 * jPair 7 16 q ^ 4) -
        jPair 3 64 q ^ 3 * jPair 5 64 q ^ 3 * jPair 8 64 q ^ 12 * jPair 11 64 q ^ 3 *
            jPair 12 64 q * jPair 13 64 q ^ 3 * jPair 19 64 q ^ 3 * jPair 20 64 q ^ 2 *
            jPair 21 64 q ^ 3 * jPair 24 64 q ^ 12 * jPair 27 64 q ^ 3 * jPair 29 64 q ^ 3 /
          (4 * q ^ 6 * jPair 10 64 q * jPair 16 64 q * jPair 22 64 q * jSeries 64 q ^ 48) -
        jPair 3 64 q ^ 3 * jPair 4 64 q * jPair 5 64 q ^ 3 * jPair 8 64 q ^ 12 *
            jPair 10 64 q * jPair 11 64 q ^ 3 * jPair 12 64 q * jPair 13 64 q ^ 3 *
            jPair 19 64 q ^ 3 * jPair 21 64 q ^ 3 * jPair 22 64 q * jPair 24 64 q ^ 12 *
            jPair 27 64 q ^ 3 * jPair 28 64 q * jPair 29 64 q ^ 3 /
          (4 * q ^ 4 * jPair 2 64 q * jPair 14 64 q * jPair 16 64 q * jPair 18 64 q *
            jPair 30 64 q * jSeries 64 q ^ 48) -
        jPair 3 64 q ^ 3 * jPair 5 64 q ^ 3 * jPair 8 64 q ^ 12 * jPair 11 64 q ^ 3 *
            jPair 12 64 q ^ 2 * jPair 13 64 q ^ 3 * jPair 19 64 q ^ 3 * jPair 20 64 q *
            jPair 21 64 q ^ 3 * jPair 24 64 q ^ 12 * jPair 27 64 q ^ 3 * jPair 29 64 q ^ 3 /
          (4 * q ^ 5 * jPair 6 64 q * jPair 16 64 q * jPair 26 64 q * jSeries 64 q ^ 48) -
        jPair 3 64 q ^ 3 * jPair 4 64 q * jPair 5 64 q ^ 3 * jPair 6 64 q *
            jPair 8 64 q ^ 12 * jPair 11 64 q ^ 3 * jPair 13 64 q ^ 3 * jPair 19 64 q ^ 3 *
            jPair 20 64 q * jPair 21 64 q ^ 3 * jPair 24 64 q ^ 12 * jPair 26 64 q *
            jPair 27 64 q ^ 3 * jPair 28 64 q * jPair 29 64 q ^ 3 /
          (4 * q ^ 5 * jPair 2 64 q * jPair 14 64 q * jPair 16 64 q * jPair 18 64 q *
            jPair 30 64 q * jSeries 64 q ^ 48) = 0 := by
  have hM := congrArg (· * (qBracket (q ^ 3) (q ^ 16) ^ 3 * qBracket (q ^ 4) (q ^ 16) *
      qBracket (q ^ 5) (q ^ 16) ^ 3 * jSeries 8 q ^ 13 / (q ^ 6 * jSeries 16 q ^ 14)))
    (seriesR1_eq_f1_sub_q_mul_f3 h2 hq)
  rw [mul_comm (seriesR1 q), mul_comm (seriesF1 (q ^ 2) - q * seriesF3 (q ^ 2)),
    rf1_lhs_jPair h2 hq0 hq, rf1_rhs_jPair h2 hq0 hq] at hM
  linear_combination hM

end Rf1Identities

/-! ### Section 4: Identity `\eqref{rf2}` -/

section Rf2Identity

private lemma mod8_phi_pos_sq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    phiSeries q ^ 2 =
      qBracket (q ^ 2) (q ^ 8) ^ 6 * qBracket (q ^ 4) (q ^ 8) /
        (qBracket q (q ^ 8) ^ 4 * qBracket (q ^ 3) (q ^ 8) ^ 4) * jSeries 8 q ^ 2 := by
  have hj2 : jSeries 2 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 2) hq
  have hj8 : jSeries 8 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 8) hq
  obtain ⟨hb1, _, hb3, hb4⟩ := mod8_pos_ne_zero hq0 hq
  have hj1_4 : jSeries 1 q ^ 4 =
      qBracket q (q ^ 8) ^ 4 * qBracket (q ^ 3) (q ^ 8) ^ 4 * jSeries 2 q ^ 4 := by
    rw [mod8_jSeries1_eq hq0 hq]; ring
  have hj4_4 : jSeries 4 q ^ 4 = qBracket (q ^ 4) (q ^ 8) ^ 2 * jSeries 8 q ^ 4 := by
    calc jSeries 4 q ^ 4 = (jSeries 4 q ^ 2) ^ 2 := by ring
      _ = (qBracket (q ^ 4) (q ^ 8) * jSeries 8 q ^ 2) ^ 2 := by rw [mod8_jSeries4_sq hq0 hq]
      _ = _ := by ring
  have hj2_6 : jSeries 2 q ^ 6 =
      qBracket (q ^ 2) (q ^ 8) ^ 6 * qBracket (q ^ 4) (q ^ 8) ^ 3 * jSeries 8 q ^ 6 := by
    calc jSeries 2 q ^ 6 = (jSeries 2 q ^ 2) ^ 3 := by ring
      _ = (qBracket (q ^ 2) (q ^ 8) ^ 2 * qBracket (q ^ 4) (q ^ 8) * jSeries 8 q ^ 2) ^ 3 := by
          rw [mod8_jSeries2_sq hq0 hq]
      _ = _ := by ring
  rw [phiSeries_def, div_pow, mul_pow, show (jSeries 2 q ^ 5) ^ 2 = jSeries 2 q ^ 6 *
      jSeries 2 q ^ 4 by ring, show (jSeries 1 q ^ 2) ^ 2 = jSeries 1 q ^ 4 by ring,
    show (jSeries 4 q ^ 2) ^ 2 = jSeries 4 q ^ 4 by ring, hj1_4, hj4_4, hj2_6]
  field_simp [hj2, hj8, hb1, hb3, hb4]

private lemma mod8_b4_sq_eq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    2 * qBracket q (q ^ 8) ^ 4 * qBracket (q ^ 3) (q ^ 8) ^ 4 * qBracket (q ^ 4) (q ^ 8) ^ 2 =
      qBracket q (q ^ 8) ^ 8 * qBracket (q ^ 2) (q ^ 8) ^ 6 * qBracket (q ^ 3) (q ^ 8) ^ 8 +
        qBracket (q ^ 2) (q ^ 8) ^ 10 := by
  have hnq : 0 < (-q).orderTop := by rwa [orderTop_neg]
  have hadd : phiSeries q ^ 2 + phiSeries (-q) ^ 2 = 2 * phiSeries (q ^ 2) ^ 2 := by
    have hd1 := (phiSeries_sq_eq_four_dissect hq).1
    have hd2 := (phiSeries_sq_eq_four_dissect hnq).1
    rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring] at hd2
    rw [hd1, hd2]; ring
  rw [mod8_phi_pos_sq hq0 hq, mod8_phi_neg_sq hq0 hq, mod8_phi_q2_sq hq0 hq] at hadd
  obtain ⟨hb1, hb2, hb3, _⟩ := mod8_pos_ne_zero hq0 hq
  have hj8 : jSeries 8 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 8) hq
  have hmul := congrArg (· * (qBracket q (q ^ 8) ^ 4 * qBracket (q ^ 2) (q ^ 8) ^ 4 *
    qBracket (q ^ 3) (q ^ 8) ^ 4)) hadd
  field_simp [hb1, hb2, hb3] at hmul
  linear_combination -hmul

private lemma mod8_rf2_poly {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket (q ^ 2) (q ^ 8) ^ 5 *
        (qBracket (q ^ 3) (q ^ 8) ^ 2 - 3 * q * qBracket q (q ^ 8) ^ 2) =
      qBracket q (q ^ 8) ^ 4 * qBracket (q ^ 3) (q ^ 8) ^ 2 * qBracket (q ^ 4) (q ^ 8) *
        (qBracket q (q ^ 8) ^ 3 * qBracket (q ^ 2) (q ^ 8) ^ 4 *
          qBracket (q ^ 3) (q ^ 8) ^ 5 + 4 * q) := by
  obtain ⟨hb1, hb2, hb3, _⟩ := mod8_pos_ne_zero hq0 hq
  set B1 := qBracket q (q ^ 8); set B2 := qBracket (q ^ 2) (q ^ 8)
  set B3 := qBracket (q ^ 3) (q ^ 8); set B4 := qBracket (q ^ 4) (q ^ 8)
  have h1 := mod8_pos1 hq0 hq; have h2' := mod8_pos2 hq0 hq; have h3 := mod8_b4_sq_eq hq0 hq
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hb1 (pow_ne_zero 2 hb2)) hb3)
  linear_combination 2 * B1 * B2 ^ 5 * B3 * h2' - B2 ^ 7 * h1 -
    2 * B1 ^ 2 * B3 ^ 2 * B4 * (B2 ^ 2 * h1 - B1 * B3 * h2') + B4 * h3

private lemma rf2_lhs_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    seriesR2 q =
      -(qBracket (q ^ 2) (q ^ 8) ^ 5 *
          (qBracket (q ^ 3) (q ^ 8) ^ 2 - 3 * q * qBracket q (q ^ 8) ^ 2) * jSeries 8 q ^ 3 /
        (4 * qBracket q (q ^ 8) ^ 5 * qBracket (q ^ 3) (q ^ 8) ^ 4)) := by
  have h2q : (2 : K⸨X⸩) ≠ 0 := two_ne_zero_laurent' h2
  have h4q : (4 : K⸨X⸩) ≠ 0 := four_ne_zero_laurent' h2
  obtain ⟨hb1, hb2, hb3, hb4⟩ := mod8_pos_ne_zero hq0 hq
  obtain ⟨hbn0, hbn2, hbn4⟩ := mod8_neg_ne_zero h2 hq0 hq
  have hj8 : jSeries 8 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 8) hq
  set B1 := qBracket q (q ^ 8); set B2 := qBracket (q ^ 2) (q ^ 8)
  set B3 := qBracket (q ^ 3) (q ^ 8); set B4 := qBracket (q ^ 4) (q ^ 8)
  set BN0 := qBracket (-1) (q ^ 8); set BN1 := qBracket (-q) (q ^ 8)
  set BN2 := qBracket (-q ^ 2) (q ^ 8); set BN3 := qBracket (-q ^ 3) (q ^ 8)
  set BN4 := qBracket (-q ^ 4) (q ^ 8); set J8 := jSeries 8 q
  have hJ1sq : jSeries 1 q ^ 2 = B1 ^ 2 * B2 ^ 2 * B3 ^ 2 * B4 * J8 ^ 2 := by
    rw [mod8_jSeries1_eq hq0 hq, mul_pow, mul_pow, mod8_jSeries2_sq hq0 hq]; ring
  have hbn_prod : BN0 * BN4 * BN2 ^ 2 = 2 / B2 ^ 2 := by
    field_simp [hb2]; linear_combination mod8_bn0_bn4_bn2_sq hq0 hq
  set OddSum :=
    B2 * BN3 ^ 2 / (2 * BN0 * B1 ^ 3 * B3) - 3 * q * B2 * BN3 ^ 2 / (2 * BN0 * B1 * B3 ^ 3) -
      q ^ 2 * BN1 ^ 2 * B2 / (2 * B1 ^ 3 * B3 * BN4) +
      3 * q ^ 3 * BN1 ^ 2 * B2 / (2 * B1 * B3 ^ 3 * BN4)
  set EvenSum :=
    -(2 * BN3 ^ 2 * B4 / (BN0 ^ 2 * BN2 ^ 2 * BN4)) -
      2 * q ^ 2 * BN1 ^ 2 * B4 / (BN0 * BN2 ^ 2 * BN4 ^ 2)
  set Outer := B2 ^ 3 * J8 ^ 5 / (BN2 * B3 * jSeries 1 q ^ 2)
  have hSplit : seriesR2 q = (OddSum + EvenSum) * Outer := by
    rw [seriesR2_def]; dsimp [OddSum, EvenSum, Outer, B1, B2, B3, B4, BN0, BN1, BN2, BN3, BN4, J8]
    ring
  have hOuter : Outer = B2 * J8 ^ 3 / (BN2 * B1 ^ 2 * B3 ^ 3 * B4) := by
    dsimp [Outer]; rw [hJ1sq]; field_simp [hbn2, hb1, hb2, hb3, hb4, hj8]
  have hOdd : OddSum * Outer = B2 ^ 5 * (B3 ^ 2 - 3 * q * B1 ^ 2) * J8 ^ 3 /
      (4 * B1 ^ 5 * B3 ^ 4) := by
    have hO : OddSum = B2 * (B3 ^ 2 - 3 * q * B1 ^ 2) * (BN3 ^ 2 * BN4 - q ^ 2 * BN1 ^ 2 * BN0) /
        (2 * B1 ^ 3 * B3 ^ 3 * BN0 * BN4) := by
      dsimp [OddSum]; field_simp [h2q, hb1, hb3, hbn0, hbn4]; ring
    have hwm : BN3 ^ 2 * BN4 - q ^ 2 * BN1 ^ 2 * BN0 = B3 ^ 2 * B2 * B4 / BN2 := by
      field_simp [hbn2]; linear_combination mod8_wm hq0 hq
    rw [hO, hwm, hOuter]
    calc (B2 * (B3 ^ 2 - 3 * q * B1 ^ 2) * (B3 ^ 2 * B2 * B4 / BN2) /
            (2 * B1 ^ 3 * B3 ^ 3 * BN0 * BN4)) * (B2 * J8 ^ 3 / (BN2 * B1 ^ 2 * B3 ^ 3 * B4))
        = B2 ^ 3 * B3 ^ 2 * B4 * (B3 ^ 2 - 3 * q * B1 ^ 2) * J8 ^ 3 /
            (2 * (BN0 * BN4 * BN2 ^ 2) * B1 ^ 5 * B3 ^ 6 * B4) := by ring
      _ = _ := by rw [hbn_prod]; field_simp [h2q, h4q, hb1, hb2, hb3, hb4]; ring
  have hEven : EvenSum * Outer = -(B2 ^ 5 * (B3 ^ 2 - 3 * q * B1 ^ 2) * J8 ^ 3 /
      (2 * B1 ^ 5 * B3 ^ 4)) := by
    have hE : EvenSum = -(2 * B4 * (BN3 ^ 2 * BN4 + q ^ 2 * BN1 ^ 2 * BN0) /
        (BN0 ^ 2 * BN2 ^ 2 * BN4 ^ 2)) := by
      dsimp [EvenSum]; field_simp [hbn0, hbn2, hbn4]; ring
    have hwp : BN3 ^ 2 * BN4 + q ^ 2 * BN1 ^ 2 * BN0 =
        (B3 ^ 2 - 3 * q * B1 ^ 2) / (BN2 * B1 ^ 3 * B3) := by
      field_simp [hbn2, hb1, hb3]; linear_combination mod8_wp h2 hq0 hq
    have hbn_sq : BN0 ^ 2 * BN4 ^ 2 * BN2 ^ 4 = 4 / B2 ^ 4 := by
      rw [show BN0 ^ 2 * BN4 ^ 2 * BN2 ^ 4 = (BN0 * BN4 * BN2 ^ 2) ^ 2 by ring, hbn_prod]; ring
    rw [hE, hwp, hOuter]
    calc -(2 * B4 * ((B3 ^ 2 - 3 * q * B1 ^ 2) / (BN2 * B1 ^ 3 * B3)) /
            (BN0 ^ 2 * BN2 ^ 2 * BN4 ^ 2)) * (B2 * J8 ^ 3 / (BN2 * B1 ^ 2 * B3 ^ 3 * B4))
        = -(2 * B2 * B4 * (B3 ^ 2 - 3 * q * B1 ^ 2) * J8 ^ 3 /
            ((BN0 ^ 2 * BN4 ^ 2 * BN2 ^ 4) * B1 ^ 5 * B3 ^ 4 * B4)) := by ring
      _ = _ := by rw [hbn_sq]; field_simp [h2q, hb1, hb2, hb3, hb4]; ring
  rw [hSplit, add_mul, hOdd, hEven]; field_simp [h4q, hb1, hb3]; ring

private lemma rf2_rhs_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    seriesF2 (q ^ 2) - q * seriesF4 (q ^ 2) =
      -(qBracket (q ^ 4) (q ^ 8) *
          (qBracket q (q ^ 8) ^ 3 * qBracket (q ^ 2) (q ^ 8) ^ 4 *
            qBracket (q ^ 3) (q ^ 8) ^ 5 + 4 * q) * jSeries 8 q ^ 3 /
        (4 * qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) ^ 2)) := by
  have h4q : (4 : K⸨X⸩) ≠ 0 := four_ne_zero_laurent' h2
  have hnq : 0 < (-q).orderTop := by rwa [orderTop_neg]
  obtain ⟨hb1, hb2, hb3, hb4⟩ := mod8_pos_ne_zero hq0 hq
  have hj2 : jSeries 2 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 2) hq
  have hj8 : jSeries 8 q ≠ 0 := jSeries_ne_zero (by omega : 0 < 8) hq
  set B1 := qBracket q (q ^ 8); set B2 := qBracket (q ^ 2) (q ^ 8)
  set B3 := qBracket (q ^ 3) (q ^ 8); set B4 := qBracket (q ^ 4) (q ^ 8)
  set BN1 := qBracket (-q) (q ^ 8); set BN3 := qBracket (-q ^ 3) (q ^ 8); set J8 := jSeries 8 q
  have hj12 : jSeries 1 (q ^ 2) = jSeries 2 q := by rw [jSeries_def, jSeries_def, pow_one]
  have hphi_sub : -(1 / 4 * phiSeries (q ^ 2) ^ 2) + q * psiSeries (q ^ 4) ^ 2 =
      -(1 / 4 * phiSeries (-q) ^ 2) := by
    have hd := (phiSeries_sq_eq_four_dissect hnq).1
    rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 4 = q ^ 4 by ring] at hd
    field_simp [h4q]; linear_combination hd
  have hcomb : seriesF2 (q ^ 2) - q * seriesF4 (q ^ 2) =
      (seriesA0 (q ^ 2) + q * seriesA2 (q ^ 2)) / jSeries 2 q *
        ((seriesB0 (q ^ 2) + q * seriesB2 (q ^ 2)) *
            (-(1 / 4 * phiSeries (q ^ 2) ^ 2) + q * psiSeries (q ^ 4) ^ 2) -
          q * (seriesB1 (q ^ 2) + q ^ 3 * seriesB3 (q ^ 2)) * psiSeries (q ^ 2) ^ 2) := by
    rw [seriesF2_def, seriesF4_def, hj12, show (q ^ 2) ^ 2 = q ^ 4 by ring]; ring
  have hfac : seriesF2 (q ^ 2) - q * seriesF4 (q ^ 2) =
      (jSeries 1 (-q) / jSeries 2 q) *
        (-(1 / 4) * seriesA0 (-q) * phiSeries (-q) ^ 2 -
          q * seriesA2 (-q) * psiSeries (q ^ 2) ^ 2) := by
    rw [hcomb, jSeries_one_neg_eq_seriesA0_add_q_mul_seriesA2 hq,
      seriesB0_add_q_mul_seriesB2_eq_seriesA0_neg hq,
      seriesB1_add_q_pow3_mul_seriesB3_eq_seriesA2_neg hq, hphi_sub]; ring
  have hA0n : seriesA0 (-q) = J8 * B2 / B1 := by
    rw [seriesA0_eq_qBracket, jSeries_def 8 (-q), show (-q) ^ 8 = q ^ 8 by ring,
      ← jSeries_def 8 q, show (-q) ^ 2 = q ^ 2 by ring, neg_neg]
  have hA2n : seriesA2 (-q) = J8 * B2 / B3 := by
    rw [seriesA2_eq_qBracket, jSeries_def 8 (-q), show (-q) ^ 8 = q ^ 8 by ring,
      ← jSeries_def 8 q, show (-q) ^ 2 = q ^ 2 by ring, show -(-q) ^ 3 = q ^ 3 by ring]
  have hpsi2 : psiSeries (q ^ 2) ^ 2 = B4 / B2 ^ 2 * J8 ^ 2 := by
    rw [psiSeries_def, jSeries_def 2, jSeries_def 1, pow_one, show (q ^ 2) ^ 2 = q ^ 4 by ring,
      ← jSeries_def 4 q, ← jSeries_def 2 q, div_pow, show (jSeries 4 q ^ 2) ^ 2 =
        (B4 * J8 ^ 2) ^ 2 by rw [mod8_jSeries4_sq hq0 hq], mod8_jSeries2_sq hq0 hq]
    dsimp [B2, B4, J8]; field_simp [hj8, hb2, hb4]
  have hbn13 : BN1 * BN3 = B2 / (B1 * B3) := by
    field_simp [hb1, hb3]; linear_combination mod8_one_three_prod hq0 hq
  rw [hfac, mod8_jSeries1_neg_eq hq0 hq, hA0n, hA2n, mod8_phi_neg_sq hq0 hq, hpsi2]
  calc (BN1 * BN3 * jSeries 2 q / jSeries 2 q) *
        (-(1 / 4) * (J8 * B2 / B1) * (B1 ^ 4 * B2 ^ 2 * B3 ^ 4 * B4 * J8 ^ 2) -
          q * (J8 * B2 / B3) * (B4 / B2 ^ 2 * J8 ^ 2))
      = -((BN1 * BN3) * B4 * (B1 ^ 3 * B2 ^ 4 * B3 ^ 5 + 4 * q) * J8 ^ 3 / (4 * B2 * B3)) := by
        field_simp [h4q, hj2, hb1, hb2, hb3]; ring
    _ = _ := by rw [hbn13]; field_simp [h4q, hb1, hb2, hb3]

/-- **Matching identity `\eqref{rf2}`** (`main.tex` line 892):
$R_2(q) = f_2(q^2) - q f_4(q^2)$ for `(2 : K) ≠ 0` and `0 < q.orderTop`. -/
theorem seriesR2_eq_f2_sub_q_mul_f4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    seriesR2 q = seriesF2 (q ^ 2) - q * seriesF4 (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    obtain ⟨_, hr2, _, hf2⟩ := series_zero_evals h2
    rw [hr2, zero_pow (by decide : 2 ≠ 0), hf2, zero_mul, sub_zero]
  have h4q : (4 : K⸨X⸩) ≠ 0 := four_ne_zero_laurent' h2
  obtain ⟨hb1, _, hb3, _⟩ := mod8_pos_ne_zero hq0 hq
  have hp := mod8_rf2_poly hq0 hq
  rw [rf2_lhs_eq h2 hq0 hq, rf2_rhs_eq h2 hq0 hq]
  field_simp [h4q, hb1, hb3]
  linear_combination -jSeries 8 q ^ 3 * hp

end Rf2Identity

end Papers.arxiv_2307_09853
