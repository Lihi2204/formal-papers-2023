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

public import Papers.arxiv_2307_09853.RankModEightPrep

/-!
# Lemma 3.3: Negative-Denominator Identities (`\eqref{41}`–`\eqref{410}`)

Formalizes the four negative-denominator identities of Lemma 3.3 in `arXiv:2307.09853v1`
(`\eqref{41}`, `\eqref{42}`, `\eqref{49}`, and `\eqref{410}`), derived uniformly for
`k ∈ {0, -1, -2, 1}` from `mao_chan1`, `mao_chan0`, `qBracket_four_mul_j1_recip`, and
`rankMod4Family_symm`.

## Main declarations

* `Papers.arxiv_2307_09853.q_zpow_mul_bilatMod16SqFamily`:
  exponential shift `q ^ e * (bilatMod16SqFamily ... b₀ ...).hsum`.
* `Papers.arxiv_2307_09853.lemma_3_3_neg_eq_41`: Lemma 3.3 identity `\eqref{41}` (`a = 1`).
* `Papers.arxiv_2307_09853.lemma_3_3_neg_eq_42`: Lemma 3.3 identity `\eqref{42}` (`a = 2`).
* `Papers.arxiv_2307_09853.lemma_3_3_neg_eq_49`: Lemma 3.3 identity `\eqref{49}` (`a = 9`).
* `Papers.arxiv_2307_09853.lemma_3_3_neg_eq_410`: Lemma 3.3 identity `\eqref{410}` (`a = 10`).

## Source correspondence

`main.tex`: Lemma 3.3 (`\eqref{41}`–`\eqref{410}`, lines 629–662,
proof lines 707–774).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Exponential Shift and Mod-16 `qBracket` Helpers -/

section NegLemmaHelpers

/-- Multiplying `bilatMod16SqFamily` by `q ^ e` shifts `b₀` to `b₀ + e`. -/
theorem q_zpow_mul_bilatMod16SqFamily {K : Type*} [Field K] (alt sgn : K)
    (b₁ b₀ c e : ℤ) {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (halt : alt ≠ 0) :
    q ^ e * (bilatMod16SqFamily alt sgn b₁ b₀ c q).hsum =
      (bilatMod16SqFamily alt sgn b₁ (b₀ + e) c q).hsum := by
  rw [← HahnSeries.SummableFamily.hsum_smul]
  congr 1; ext n d; congr 1
  rw [HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul,
    bilatMod16SqFamily_apply alt sgn b₁ b₀ c hq hq0 halt n,
    bilatMod16SqFamily_apply alt sgn b₁ (b₀ + e) c hq hq0 halt n,
    mul_div_assoc', mul_left_comm, ← zpow_add₀ hq0,
    show e + (24 * n ^ 2 + b₁ * n + b₀) = 24 * n ^ 2 + b₁ * n + (b₀ + e) by ring]

private lemma q16_orderTop_pos {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) : 0 < (q ^ 16).orderTop :=
  (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 16)).trans_le (orderTop_pow_ge_nat hq0 hq 16)

private lemma two_ne_zero_k {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (2 : K⸨X⸩) ≠ 0 := by
  intro h0; apply h2
  have h0' : (HahnSeries.C (2 : K) : K⸨X⸩) = 0 := by simpa only [map_ofNat] using h0
  have hc := congrArg (fun x : K⸨X⸩ ↦ x.coeff 0) h0'
  simpa [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] using hc

private lemma neg_one_zpow_mul_neg {K : Type*} [Field K] (m : ℤ) :
    (-1 : K⸨X⸩) ^ m * (-1 : K⸨X⸩) ^ (-m) = 1 := by
  rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), add_neg_cancel, zpow_zero]

private lemma qBracket_pow16_shift {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {s : K⸨X⸩} (hs : s ≠ 0) (r m : ℤ) :
    qBracket (s * q ^ (r + 16 * m)) (q ^ 16) =
      (-1 : K⸨X⸩) ^ m * s ^ (-m) * q ^ (-8 * m ^ 2 + (8 - r) * m) *
        qBracket (s * q ^ r) (q ^ 16) := by
  have hq16 := q16_orderTop_pos hq0 hq
  have hq16_0 : q ^ 16 ≠ 0 := pow_ne_zero 16 hq0
  have hsr : s * q ^ r ≠ 0 := mul_ne_zero hs (zpow_ne_zero r hq0)
  have heq : s * q ^ (r + 16 * m) = (s * q ^ r) * (q ^ 16) ^ m := by
    rw [← zpow_natCast q 16, ← zpow_mul, Nat.cast_ofNat, zpow_add₀ hq0, mul_assoc]
  have htwo : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
    have hd : 2 ∣ m * (m - 1) := by
      rw [show m * (m - 1) = (m - 1) * ((m - 1) + 1) by ring]
      exact (Int.even_mul_succ_self (m - 1)).two_dvd
    exact Int.mul_ediv_cancel' hd
  have hpow : (s * q ^ r) ^ (-m) * (q ^ 16) ^ (-(m * (m - 1) / 2)) =
      s ^ (-m) * q ^ (-8 * m ^ 2 + (8 - r) * m) := by
    rw [mul_zpow, ← zpow_mul, ← zpow_natCast q 16, ← zpow_mul,
      mul_assoc (s ^ (-m)), ← zpow_add₀ hq0]
    congr 2; push_cast; linarith
  rw [heq, qBracket_mul_zpow hsr hq16_0 hq16 m, mul_assoc ((-1 : K⸨X⸩) ^ m), hpow]
  simp only [mul_assoc]

private lemma q_zpow_natCast {K : Type*} [Field K] (q : K⸨X⸩) (z : ℤ) (n : ℕ) (h : z = n) :
    q ^ z = q ^ n := by
  rw [h, zpow_natCast]

private lemma qBracket_pow16_symm {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0)
    {s : K⸨X⸩} (hs : s = 1 ∨ s = -1) (r : ℤ) :
    qBracket (s * q ^ (16 - r)) (q ^ 16) = qBracket (s * q ^ r) (q ^ 16) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hdiv : q ^ 16 / (s * q ^ r) = s * q ^ (16 - r) := by
    rw [div_eq_iff (mul_ne_zero hs0 (zpow_ne_zero r hq0)), mul_mul_mul_comm, hs2, one_mul,
      ← zpow_natCast q 16, ← zpow_add₀ hq0, Nat.cast_ofNat, sub_add_cancel]
  rw [← hdiv]
  exact qBracket_symm (mul_ne_zero hs0 (zpow_ne_zero r hq0)) (pow_ne_zero 16 hq0)

private lemma qBracket_pow16_div_inv {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {a : K⸨X⸩} (ha : a ≠ 0)
    (hqa : qBracket a (q ^ 16) ≠ 0) :
    qBracket a (q ^ 16) / qBracket a⁻¹ (q ^ 16) = -a := by
  rw [qBracket_inv ha (q16_orderTop_pos hq0 hq)]
  field_simp [ha, hqa]

private lemma qBracket_pow16_inv_div {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {a : K⸨X⸩} (ha : a ≠ 0)
    (hqa : qBracket a (q ^ 16) ≠ 0) :
    qBracket a⁻¹ (q ^ 16) / qBracket a (q ^ 16) = -a⁻¹ := by
  rw [qBracket_inv ha (q16_orderTop_pos hq0 hq)]
  field_simp [ha, hqa]

private lemma qBracket_neg_q22 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket (-q ^ 22) (q ^ 16) = q ^ (-6 : ℤ) * qBracket (-q ^ 6) (q ^ 16) := by
  have h := qBracket_pow16_shift hq0 hq (s := (-1 : K⸨X⸩)) (neg_ne_zero.mpr one_ne_zero) 6 1
  have h22 : (-q ^ 22 : K⸨X⸩) = (-1 : K⸨X⸩) * q ^ (6 + 16 * (1 : ℤ)) := by
    rw [show (6 + 16 * (1 : ℤ) : ℤ) = 22 by ring, q_zpow_natCast q 22 22 rfl, neg_one_mul]
  rw [h22, h, neg_one_zpow_mul_neg 1, one_mul, neg_one_mul, q_zpow_natCast q 6 6 rfl,
    show (-8 * (1 : ℤ) ^ 2 + (8 - 6) * 1 : ℤ) = -6 by ring]

end NegLemmaHelpers

/-! ### Section 2: Unified `k`-Parameterized Lemma 3.3 Identities -/

section UnifiedNeg

private lemma neg_s0_sub_s3_unified {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) (k : ℤ) :
    (rankMod4NegS0Family (1 - 4 * k) q).hsum -
        (bilatMod16SqFamily (1 : K) (-1) (42 - 16 * k) (18 - 12 * k) 12 q).hsum =
      (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) + (k : K⸨X⸩)) *
          (1 - (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) + (k : K⸨X⸩))) / 2 -
        ((bilatLinearMod16SqFamily (-1 : K) 12 q).hsum / 2 -
          (bilatLinearMod16SqFamily (1 : K) 22 q).hsum / 2) -
        (oneSidedSqFamily (q ^ 16)).hsum +
        (-1 : K⸨X⸩) ^ k * q ^ (32 - 22 * k) *
          (qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16)) *
          (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) 22 22 q).hsum := by
  have h2q := two_ne_zero_k h2
  have hq16 := q16_orderTop_pos hq0 hq
  have hq16_0 : q ^ 16 ≠ 0 := pow_ne_zero 16 hq0
  let b₁ : K⸨X⸩ := q ^ (12 + 16 * k)
  let b₂ : K⸨X⸩ := -q ^ 22
  have hb1 : b₁ ≠ 0 := zpow_ne_zero _ hq0
  have hb2 : b₂ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 22 hq0)
  have hbq1 : ∀ n : ℤ, b₁ ≠ (q ^ 16) ^ n := by
    simpa [b₁] using zpow_ne_zpow_of_not_dvd hq0 hq (k := 12 + 16 * k) (m := 16) (by omega)
  have hbq2 : ∀ n : ℤ, b₂ ≠ (q ^ 16) ^ n := by
    simpa [b₂] using neg_zpow_ne_zpow_self h2 hq0 hq (k := 22) (m := 16) (by omega)
  have h12_eq : b₂ / b₁ = -(q ^ (10 - 16 * k)) := by
    dsimp [b₁, b₂]; rw [← zpow_natCast q 22, neg_div, ← zpow_sub₀ hq0]
    congr 2; push_cast; ring
  have h12 : ∀ n : ℤ, b₂ / b₁ ≠ (q ^ 16) ^ n := by
    rw [h12_eq]; exact neg_zpow_ne_zpow_self h2 hq0 hq (by omega)
  have hqb1 : qBracket b₁ (q ^ 16) ≠ 0 := (qBracket_ne_zero_iff hb1 hq16_0 hq16).mpr hbq1
  have hqb2 : qBracket b₂ (q ^ 16) ≠ 0 := (qBracket_ne_zero_iff hb2 hq16_0 hq16).mpr hbq2
  have hqb1i : qBracket b₁⁻¹ (q ^ 16) ≠ 0 := by
    rw [qBracket_inv hb1 hq16]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb1)) hqb1
  have hqb2i : qBracket b₂⁻¹ (q ^ 16) ≠ 0 := by
    rw [qBracket_inv hb2 hq16]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb2)) hqb2
  have hqb12 : qBracket (b₂ / b₁) (q ^ 16) ≠ 0 :=
    (qBracket_ne_zero_iff (div_ne_zero hb2 hb1) hq16_0 hq16).mpr h12
  have hqb21 : qBracket (b₁ / b₂) (q ^ 16) ≠ 0 :=
    (qBracket_ne_zero_iff (div_ne_zero hb1 hb2) hq16_0 hq16).mpr (div_ne_zpow_swap h12)
  have hchan1 := congrArg (· * (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16)))
    (mao_chan1 h2 hq16 hq16_0 hb1 hb2 hbq1 hbq2 h12)
  have hLHS : 1 / (2 * qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16)) *
        ((maoChan1ZeroFamily (q ^ 16)).hsum +
          maoS1 b₁ b₂ (q ^ 16) * (2 - maoS1 b₁ b₂ (q ^ 16)) - maoS2 b₁ b₂ (q ^ 16)) *
        (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16)) =
      (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) + (k : K⸨X⸩)) *
          (1 - (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) + (k : K⸨X⸩))) / 2 -
        ((bilatLinearMod16SqFamily (-1 : K) 12 q).hsum / 2 -
          (bilatLinearMod16SqFamily (1 : K) 22 q).hsum / 2) -
        (oneSidedSqFamily (q ^ 16)).hsum := by
    have hX12 : Xlam b₁ (q ^ 16) = Xlam (q ^ 12) (q ^ 16) + (k : K⸨X⸩) := by
      have hq12_0 : (q ^ 12 : K⸨X⸩) ≠ 0 := pow_ne_zero 12 hq0
      have hq12_nd : ∀ n : ℤ, (q ^ 12 : K⸨X⸩) ≠ (q ^ 16) ^ n := by
        simpa using zpow_ne_zpow_of_not_dvd hq0 hq (k := 12) (m := 16) (by decide)
      have hb1_eq : b₁ = q ^ 12 * (q ^ 16) ^ k := by
        dsimp [b₁]; rw [← zpow_natCast q 12, ← zpow_natCast q 16, ← zpow_mul, ← zpow_add₀ hq0]
        congr 1
      rw [hb1_eq]; exact Xlam_mul_q_zpow hq16 hq16_0 hq12_0 hq12_nd k
    have hS1 : maoS1 b₁ b₂ (q ^ 16) =
        Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) + (k : K⸨X⸩) := by
      rw [maoS1_def, hX12]; dsimp [b₂]; ring
    have hS2 : maoS2 b₁ b₂ (q ^ 16) =
        maoS1 b₁ b₂ (q ^ 16) +
          ((bilatLinearMod16SqFamily (-1 : K) 12 q).hsum -
            (bilatLinearMod16SqFamily (1 : K) 22 q).hsum) := by
      have h := maoS2_pow16_eq (1 : K) (-1 : K) (by norm_num) (by norm_num) 12 22 k 0 hq hq0
      simp only [map_one, one_mul, map_neg, neg_one_mul, mul_zero, add_zero, neg_neg,
        q_zpow_natCast q 22 22 rfl] at h
      rw [maoS1_def]; dsimp [b₁, b₂]; rw [h]; ring
    rw [maoChan1ZeroFamily_hsum_eq_neg_two_mul_oneSidedSq hq16, hS2, hS1]
    field_simp [hqb1, hqb2, h2q]; ring
  have hC0 : (maoChan1Sum0Family b₁ b₂ (q ^ 16)).hsum /
        (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16)) *
        (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16)) =
      (rankMod4NegS0Family (1 - 4 * k) q).hsum := by
    rw [div_mul_cancel₀ _ (mul_ne_zero hqb1 hqb2)]
    dsimp [b₁, b₂]
    rw [maoChan1Sum0Family_pow16_eq_rankMod4NegS0 k hq hq0]
  have hqm6 : qBracket (-q ^ 6) (q ^ 16) ≠ 0 := by
    simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 6
  have hT1 : (maoTermFamily b₁ b₂ 1 (q ^ 16)).hsum /
        (qBracket (b₂ / b₁) (q ^ 16) * qBracket b₁⁻¹ (q ^ 16)) *
        (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16)) =
      -(bilatMod16SqFamily (1 : K) (-1) (42 - 16 * k) (18 - 12 * k) 12 q).hsum := by
    have hMT : (maoTermFamily b₁ b₂ 1 (q ^ 16)).hsum =
        (bilatMod16SqFamily (1 : K) (-1) (42 + 32 * k) (12 + 16 * k) (12 + 16 * k) q).hsum := by
      have h := maoTermFamily_pow16_eq_bilatMod16Sq (1 : K) (-1 : K) (1 : K)
        (by norm_num) (by norm_num) (by norm_num) (12 + 16 * k) 22 0 hq hq0
      simp only [map_one, one_mul, map_neg, neg_one_mul, zpow_zero, mul_one, neg_neg,
        q_zpow_natCast q 22 22 rfl] at h
      dsimp [b₁, b₂]
      rw [h, show (40 + 2 * (12 + 16 * k) - 22 - 0 : ℤ) = 42 + 32 * k by ring]
    have hshift := bilatMod16SqFamily_shift (1 : K) (-1 : K)
      (42 + 32 * k) (12 + 16 * k) (12 + 16 * k) (-k) hq hq0 one_ne_zero
    simp only [one_zpow, map_one, one_mul] at hshift
    have hb2_qb : qBracket b₂ (q ^ 16) = q ^ (-6 : ℤ) * qBracket (-q ^ 6) (q ^ 16) :=
      qBracket_neg_q22 hq0 hq
    have h21_qb : qBracket (b₂ / b₁) (q ^ 16) =
        q ^ (-8 * k ^ 2 + 2 * k) * qBracket (-q ^ 6) (q ^ 16) := by
      rw [h12_eq, show -(q ^ (10 - 16 * k)) = (-1 : K⸨X⸩) * q ^ (10 + 16 * (-k)) by
          rw [neg_one_mul]; congr 2; ring,
        qBracket_pow16_shift hq0 hq (neg_ne_zero.mpr one_ne_zero) 10 (-k),
        neg_one_zpow_mul_neg (-k), one_mul,
        show (-1 : K⸨X⸩) * q ^ (10 : ℤ) = (-1 : K⸨X⸩) * q ^ (16 - 6 : ℤ) by
          rw [show (10 : ℤ) = 16 - 6 by ring],
        qBracket_pow16_symm hq0 (Or.inr rfl) 6, neg_one_mul, q_zpow_natCast q 6 6 rfl]
      congr 2; ring
    have hrat : qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16) /
          (qBracket (b₂ / b₁) (q ^ 16) * qBracket b₁⁻¹ (q ^ 16)) =
        -q ^ (8 * k ^ 2 + 14 * k + 6) := by
      have hd1 := qBracket_pow16_div_inv hq0 hq hb1 hqb1
      rw [show qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16) /
            (qBracket (b₂ / b₁) (q ^ 16) * qBracket b₁⁻¹ (q ^ 16)) =
          (qBracket b₁ (q ^ 16) / qBracket b₁⁻¹ (q ^ 16)) *
            (qBracket b₂ (q ^ 16) / qBracket (b₂ / b₁) (q ^ 16)) by ring,
        hd1, hb2_qb, h21_qb]
      have hqz : q ^ (-8 * k ^ 2 + 2 * k) ≠ 0 := zpow_ne_zero _ hq0
      have heq : q ^ (-6 : ℤ) * qBracket (-q ^ 6) (q ^ 16) /
            (q ^ (-8 * k ^ 2 + 2 * k) * qBracket (-q ^ 6) (q ^ 16)) =
          q ^ (-6 : ℤ) * (q ^ (-8 * k ^ 2 + 2 * k))⁻¹ := by
        field_simp [hqm6, hqz]
      dsimp [b₁]
      rw [heq, ← zpow_neg, ← zpow_add₀ hq0, neg_mul, ← zpow_add₀ hq0]
      congr 2; ring
    rw [show (maoTermFamily b₁ b₂ 1 (q ^ 16)).hsum /
          (qBracket (b₂ / b₁) (q ^ 16) * qBracket b₁⁻¹ (q ^ 16)) *
          (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16)) =
        (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16) /
          (qBracket (b₂ / b₁) (q ^ 16) * qBracket b₁⁻¹ (q ^ 16))) *
          (maoTermFamily b₁ b₂ 1 (q ^ 16)).hsum by ring,
      hrat, hMT, hshift, neg_mul]
    congr 1
    rw [q_zpow_mul_bilatMod16SqFamily _ _ _ _ _ _ hq hq0 one_ne_zero,
      show (42 + 32 * k + 48 * -k : ℤ) = 42 - 16 * k by ring,
      show (24 * (-k) ^ 2 + (42 + 32 * k) * -k + (12 + 16 * k) + (8 * k ^ 2 + 14 * k + 6) : ℤ) =
        18 - 12 * k by ring,
      show (12 + 16 * k + 16 * -k : ℤ) = 12 by ring]
  have hT2 : (maoTermFamily b₂ b₁ 1 (q ^ 16)).hsum /
        (qBracket (b₁ / b₂) (q ^ 16) * qBracket b₂⁻¹ (q ^ 16)) *
        (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16)) =
      -((-1 : K⸨X⸩) ^ k * q ^ (32 - 22 * k) *
          (qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16)) *
          (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) 22 22 q).hsum) := by
    have hMT : (maoTermFamily b₂ b₁ 1 (q ^ 16)).hsum =
        -(bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) 22 22 q).hsum := by
      have h := maoTermFamily_pow16_eq_bilatMod16Sq (-1 : K) (1 : K) (1 : K)
        (by norm_num) (by norm_num) (by norm_num) 22 (12 + 16 * k) 0 hq hq0
      simp only [map_neg, map_one, neg_mul, one_mul, zpow_zero, neg_neg,
        q_zpow_natCast q 22 22 rfl] at h
      dsimp [b₁, b₂]
      rw [h, show (40 + 2 * 22 - (12 + 16 * k) - 0 : ℤ) = 72 - 16 * k by ring]
    have hb1_qb : qBracket b₁ (q ^ 16) =
        (-1 : K⸨X⸩) ^ k * q ^ (-8 * k ^ 2 - 4 * k) * qBracket (q ^ 4) (q ^ 16) := by
      have h := qBracket_pow16_shift hq0 hq (s := (1 : K⸨X⸩)) one_ne_zero 12 k
      simp only [one_mul, one_zpow, mul_one] at h
      dsimp [b₁]
      rw [h, show (q ^ (12 : ℤ) : K⸨X⸩) = (1 : K⸨X⸩) * q ^ (16 - 4 : ℤ) by
          rw [one_mul, show (12 : ℤ) = 16 - 4 by ring],
        qBracket_pow16_symm hq0 (Or.inl rfl) 4, one_mul, q_zpow_natCast q 4 4 rfl,
        show (-8 * k ^ 2 + (8 - 12) * k : ℤ) = -8 * k ^ 2 - 4 * k by ring]
    have h12_qb : qBracket (b₁ / b₂) (q ^ 16) =
        q ^ (-8 * k ^ 2 + 18 * k - 10) * qBracket (-q ^ 6) (q ^ 16) := by
      have h12' : b₁ / b₂ = (-1 : K⸨X⸩) * q ^ (6 + 16 * (k - 1)) := by
        dsimp [b₁, b₂]; rw [← q_zpow_natCast q 22 22 rfl, div_neg, ← zpow_sub₀ hq0, neg_one_mul]
        congr 2; ring
      rw [h12', qBracket_pow16_shift hq0 hq (neg_ne_zero.mpr one_ne_zero) 6 (k - 1),
        neg_one_mul, neg_one_zpow_mul_neg (k - 1), one_mul, q_zpow_natCast q 6 6 rfl]
      congr 2; ring
    have hrat : qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16) /
          (qBracket (b₁ / b₂) (q ^ 16) * qBracket b₂⁻¹ (q ^ 16)) =
        (-1 : K⸨X⸩) ^ k * q ^ (32 - 22 * k) *
          (qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16)) := by
      have hd2 := qBracket_pow16_div_inv hq0 hq hb2 hqb2
      rw [show qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16) /
            (qBracket (b₁ / b₂) (q ^ 16) * qBracket b₂⁻¹ (q ^ 16)) =
          (qBracket b₁ (q ^ 16) / qBracket (b₁ / b₂) (q ^ 16)) *
            (qBracket b₂ (q ^ 16) / qBracket b₂⁻¹ (q ^ 16)) by ring,
        hd2, hb1_qb, h12_qb]
      have hb2_neg : -b₂ = q ^ (22 : ℤ) := by
        dsimp [b₂]; rw [neg_neg, q_zpow_natCast q 22 22 rfl]
      rw [hb2_neg]
      have hqz : q ^ (-8 * k ^ 2 + 18 * k - 10) ≠ 0 := zpow_ne_zero _ hq0
      have hq4 : q ^ (-8 * k ^ 2 - 4 * k) * q ^ (22 : ℤ) *
            (q ^ (-8 * k ^ 2 + 18 * k - 10))⁻¹ = q ^ (32 - 22 * k) := by
        rw [← zpow_neg, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
      rw [show ((-1 : K⸨X⸩) ^ k * q ^ (-8 * k ^ 2 - 4 * k) * qBracket (q ^ 4) (q ^ 16)) /
            (q ^ (-8 * k ^ 2 + 18 * k - 10) * qBracket (-q ^ 6) (q ^ 16)) * q ^ (22 : ℤ) =
          (-1 : K⸨X⸩) ^ k *
            (q ^ (-8 * k ^ 2 - 4 * k) * q ^ (22 : ℤ) * (q ^ (-8 * k ^ 2 + 18 * k - 10))⁻¹) *
            (qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16)) by
          field_simp [hqm6, hqz], hq4]
    rw [show (maoTermFamily b₂ b₁ 1 (q ^ 16)).hsum /
          (qBracket (b₁ / b₂) (q ^ 16) * qBracket b₂⁻¹ (q ^ 16)) *
          (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16)) =
        (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16) /
          (qBracket (b₁ / b₂) (q ^ 16) * qBracket b₂⁻¹ (q ^ 16))) *
          (maoTermFamily b₂ b₁ 1 (q ^ 16)).hsum by ring,
      hrat, hMT, mul_neg]
  rw [add_mul, add_mul, hLHS, hC0, hT1, hT2] at hchan1
  linear_combination -hchan1

private lemma neg_s1_sub_s2_unified {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) (k : ℤ) :
    (bilatMod16SqFamily (1 : K) (-1) (18 - 16 * k) (3 - 4 * k) 4 q).hsum -
        (bilatMod16SqFamily (1 : K) (-1) (30 - 16 * k) (9 - 8 * k) 8 q).hsum =
      q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16)) *
          (Xlam (q ^ 4) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) + (k : K⸨X⸩)) +
        (-1 : K⸨X⸩) ^ k * q ^ (31 - 22 * k) *
          (qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16)) *
          (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) 22 22 q).hsum := by
  have hq16 := q16_orderTop_pos hq0 hq
  have hq16_0 : q ^ 16 ≠ 0 := pow_ne_zero 16 hq0
  let b₁ : K⸨X⸩ := q ^ (4 + 16 * k)
  let b₂ : K⸨X⸩ := q ^ 8
  let b₃ : K⸨X⸩ := -q ^ 22
  have hb1 : b₁ ≠ 0 := zpow_ne_zero _ hq0
  have hb2 : b₂ ≠ 0 := pow_ne_zero 8 hq0
  have hb3 : b₃ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 22 hq0)
  have hbq1 : ∀ n : ℤ, b₁ ≠ (q ^ 16) ^ n := by
    simpa [b₁] using zpow_ne_zpow_of_not_dvd hq0 hq (k := 4 + 16 * k) (m := 16) (by omega)
  have hbq2 : ∀ n : ℤ, b₂ ≠ (q ^ 16) ^ n := by
    simpa [b₂] using zpow_ne_zpow_of_not_dvd hq0 hq (k := 8) (m := 16) (by decide)
  have hbq3 : ∀ n : ℤ, b₃ ≠ (q ^ 16) ^ n := by
    simpa [b₃] using neg_zpow_ne_zpow_self h2 hq0 hq (k := 22) (m := 16) (by omega)
  have h12_eq : b₂ / b₁ = q ^ (4 - 16 * k) := by
    dsimp [b₁, b₂]; rw [← q_zpow_natCast q 8 8 rfl, ← zpow_sub₀ hq0]; congr 1; ring
  have h13_eq : b₃ / b₁ = -(q ^ (18 - 16 * k)) := by
    dsimp [b₁, b₃]; rw [← q_zpow_natCast q 22 22 rfl, neg_div, ← zpow_sub₀ hq0]; congr 2; ring
  have h23_eq : b₃ / b₂ = -(q ^ (14 : ℤ)) := by
    dsimp [b₂, b₃]
    rw [← q_zpow_natCast q 22 22 rfl, ← q_zpow_natCast q 8 8 rfl, neg_div, ← zpow_sub₀ hq0]
    congr 2
  have h12 : ∀ n : ℤ, b₂ / b₁ ≠ (q ^ 16) ^ n := by
    rw [h12_eq]; exact zpow_ne_zpow_of_not_dvd hq0 hq (by omega)
  have h13 : ∀ n : ℤ, b₃ / b₁ ≠ (q ^ 16) ^ n := by
    rw [h13_eq]; exact neg_zpow_ne_zpow_self h2 hq0 hq (by omega)
  have h23 : ∀ n : ℤ, b₃ / b₂ ≠ (q ^ 16) ^ n := by
    rw [h23_eq]; exact neg_zpow_ne_zpow_self h2 hq0 hq (by omega)
  have hqb1 : qBracket b₁ (q ^ 16) ≠ 0 := (qBracket_ne_zero_iff hb1 hq16_0 hq16).mpr hbq1
  have hqb2 : qBracket b₂ (q ^ 16) ≠ 0 := (qBracket_ne_zero_iff hb2 hq16_0 hq16).mpr hbq2
  have hqb3 : qBracket b₃ (q ^ 16) ≠ 0 := (qBracket_ne_zero_iff hb3 hq16_0 hq16).mpr hbq3
  have hqb12 : qBracket (b₂ / b₁) (q ^ 16) ≠ 0 :=
    (qBracket_ne_zero_iff (div_ne_zero hb2 hb1) hq16_0 hq16).mpr h12
  have hqb13 : qBracket (b₃ / b₁) (q ^ 16) ≠ 0 :=
    (qBracket_ne_zero_iff (div_ne_zero hb3 hb1) hq16_0 hq16).mpr h13
  have hqb23 : qBracket (b₃ / b₂) (q ^ 16) ≠ 0 :=
    (qBracket_ne_zero_iff (div_ne_zero hb3 hb2) hq16_0 hq16).mpr h23
  have hqb21 : qBracket (b₁ / b₂) (q ^ 16) ≠ 0 :=
    (qBracket_ne_zero_iff (div_ne_zero hb1 hb2) hq16_0 hq16).mpr (div_ne_zpow_swap h12)
  have hqb31 : qBracket (b₁ / b₃) (q ^ 16) ≠ 0 :=
    (qBracket_ne_zero_iff (div_ne_zero hb1 hb3) hq16_0 hq16).mpr (div_ne_zpow_swap h13)
  have hqb32 : qBracket (b₂ / b₃) (q ^ 16) ≠ 0 :=
    (qBracket_ne_zero_iff (div_ne_zero hb2 hb3) hq16_0 hq16).mpr (div_ne_zpow_swap h23)
  have hqm2 : qBracket (-q ^ 2) (q ^ 16) ≠ 0 := by
    simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 2
  have hqm6 : qBracket (-q ^ 6) (q ^ 16) ≠ 0 := by
    simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 6
  have hq4 : qBracket (q ^ 4) (q ^ 16) ≠ 0 := by
    simpa using qBracket_pm_zpow_ne_zero_of_not_dvd hq0 hq (Or.inl rfl)
      (by decide : ¬ (16 : ℤ) ∣ 4)
  have hq8 : qBracket (q ^ 8) (q ^ 16) ≠ 0 := by simpa [b₂] using hqb2
  let W : K⸨X⸩ := -(q ^ (1 - 8 * k)) * (qBracket (b₁ / b₂) (q ^ 16) * qBracket (b₃ / b₂) (q ^ 16))
  have hchan0 := congrArg (· * W)
    (mao_chan0 hq16 hq16_0 hb1 hb2 hb3 hbq1 hbq2 hbq3 h12 h13 h23)
  have hb1_qb : qBracket b₁ (q ^ 16) =
      (-1 : K⸨X⸩) ^ k * q ^ (-8 * k ^ 2 + 4 * k) * qBracket (q ^ 4) (q ^ 16) := by
    have h := qBracket_pow16_shift hq0 hq (s := (1 : K⸨X⸩)) one_ne_zero 4 k
    simp only [one_mul, one_zpow, mul_one] at h
    dsimp [b₁]; rw [h, q_zpow_natCast q 4 4 rfl, show (8 - 4 : ℤ) = 4 by norm_num]
  have hb3_qb : qBracket b₃ (q ^ 16) = q ^ (-6 : ℤ) * qBracket (-q ^ 6) (q ^ 16) :=
    qBracket_neg_q22 hq0 hq
  have h12'_qb : qBracket (b₁ / b₂) (q ^ 16) =
      -((-1 : K⸨X⸩) ^ k) * q ^ (-8 * k ^ 2 + 12 * k - 4) * qBracket (q ^ 4) (q ^ 16) := by
    have h12' : b₁ / b₂ = (1 : K⸨X⸩) * q ^ (-4 + 16 * k) := by
      dsimp [b₁, b₂]; rw [← q_zpow_natCast q 8 8 rfl, ← zpow_sub₀ hq0, one_mul]; congr 1; ring
    have hinv : qBracket (q ^ (-4 : ℤ)) (q ^ 16) =
        -q ^ (-4 : ℤ) * qBracket (q ^ 4) (q ^ 16) := by
      have hq4i : (q ^ (-4 : ℤ) : K⸨X⸩) = (q ^ 4)⁻¹ := by
        rw [zpow_neg, q_zpow_natCast q 4 4 rfl]
      rw [hq4i, qBracket_inv (pow_ne_zero 4 hq0) hq16, ← hq4i]
    rw [h12', qBracket_pow16_shift hq0 hq (s := (1 : K⸨X⸩)) one_ne_zero (-4) k,
      one_zpow, mul_one, one_mul, hinv, show (8 - (-4 : ℤ) : ℤ) = 12 by norm_num,
      show (-1 : K⸨X⸩) ^ k * q ^ (-8 * k ^ 2 + 12 * k) *
          (-q ^ (-4 : ℤ) * qBracket (q ^ 4) (q ^ 16)) =
        -((-1 : K⸨X⸩) ^ k) * (q ^ (-8 * k ^ 2 + 12 * k) * q ^ (-4 : ℤ)) *
          qBracket (q ^ 4) (q ^ 16) by ring,
      ← zpow_add₀ hq0,
      show (-8 * k ^ 2 + 12 * k + -4 : ℤ) = -8 * k ^ 2 + 12 * k - 4 by ring]
  have h23_qb : qBracket (b₃ / b₂) (q ^ 16) = qBracket (-q ^ 2) (q ^ 16) := by
    rw [h23_eq, show -(q ^ (14 : ℤ)) = (-1 : K⸨X⸩) * q ^ (16 - 2 : ℤ) by
        rw [neg_one_mul, show (14 : ℤ) = 16 - 2 by norm_num],
      qBracket_pow16_symm hq0 (Or.inr rfl) 2, neg_one_mul, q_zpow_natCast q 2 2 rfl]
  have h13_qb : qBracket (b₃ / b₁) (q ^ 16) =
      q ^ (-8 * k ^ 2 + 10 * k - 2) * qBracket (-q ^ 2) (q ^ 16) := by
    have h13' : b₃ / b₁ = (-1 : K⸨X⸩) * q ^ (2 + 16 * (1 - k)) := by
      rw [h13_eq, neg_one_mul]; congr 2; ring
    rw [h13', qBracket_pow16_shift hq0 hq (neg_ne_zero.mpr one_ne_zero) 2 (1 - k),
      neg_one_mul, neg_one_zpow_mul_neg (1 - k), one_mul, q_zpow_natCast q 2 2 rfl,
      show (-8 * (1 - k) ^ 2 + (8 - 2) * (1 - k) : ℤ) = -8 * k ^ 2 + 10 * k - 2 by ring]
  have h31_qb : qBracket (b₁ / b₃) (q ^ 16) =
      q ^ (-8 * k ^ 2 + 26 * k - 20) * qBracket (-q ^ 2) (q ^ 16) := by
    have h31' : b₁ / b₃ = (-1 : K⸨X⸩) * q ^ (14 + 16 * (k - 2)) := by
      dsimp [b₁, b₃]; rw [← q_zpow_natCast q 22 22 rfl, div_neg, ← zpow_sub₀ hq0, neg_one_mul]
      congr 2; ring
    rw [h31', qBracket_pow16_shift hq0 hq (neg_ne_zero.mpr one_ne_zero) 14 (k - 2),
      neg_one_mul, neg_one_zpow_mul_neg (k - 2), one_mul,
      show -q ^ (14 : ℤ) = (-1 : K⸨X⸩) * q ^ (16 - 2 : ℤ) by
        rw [neg_one_mul, show (14 : ℤ) = 16 - 2 by norm_num],
      qBracket_pow16_symm hq0 (Or.inr rfl) 2, neg_one_mul, q_zpow_natCast q 2 2 rfl,
      show (-8 * (k - 2) ^ 2 + (8 - 14) * (k - 2) : ℤ) = -8 * k ^ 2 + 26 * k - 20 by ring]
  have hLHS : jSeries 1 (q ^ 16) ^ 2 /
        (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16) * qBracket b₃ (q ^ 16)) *
        (Xlam b₁ (q ^ 16) + Xlam b₂ (q ^ 16) + Xlam b₃ (q ^ 16)) * W =
      q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16)) *
          (Xlam (q ^ 4) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) + (k : K⸨X⸩)) := by
    have hX4 : Xlam b₁ (q ^ 16) = Xlam (q ^ 4) (q ^ 16) + (k : K⸨X⸩) := by
      have hq4_0 : (q ^ 4 : K⸨X⸩) ≠ 0 := pow_ne_zero 4 hq0
      have hq4_nd : ∀ n : ℤ, (q ^ 4 : K⸨X⸩) ≠ (q ^ 16) ^ n := by
        simpa using zpow_ne_zpow_of_not_dvd hq0 hq (k := 4) (m := 16) (by decide)
      have hb1_eq : b₁ = q ^ 4 * (q ^ 16) ^ k := by
        dsimp [b₁]; rw [← zpow_natCast q 4, ← zpow_natCast q 16, ← zpow_mul, ← zpow_add₀ hq0]
        congr 1
      rw [hb1_eq]; exact Xlam_mul_q_zpow hq16 hq16_0 hq4_0 hq4_nd k
    have hX8 : Xlam b₂ (q ^ 16) = 0 := by
      simpa [b₂, show (q ^ 8) ^ 2 = q ^ 16 by ring] using
        Xlam_self_sq_eq_zero (pow_ne_zero 8 hq0)
          ((WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 8)).trans_le (orderTop_pow_ge_nat hq0 hq 8))
    have hj16 : jSeries 1 (q ^ 16) = jSeries 16 q := by simp [jSeries_def]
    have hW_rat : W / (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16) * qBracket b₃ (q ^ 16)) =
        q ^ 3 * qBracket (-q ^ 2) (q ^ 16) /
          (qBracket (-q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16)) := by
      dsimp [W]
      rw [hb1_qb, hb3_qb, h12'_qb, h23_qb]
      change -(q ^ (1 - 8 * k)) *
          ((-((-1 : K⸨X⸩) ^ k) * q ^ (-8 * k ^ 2 + 12 * k - 4) * qBracket (q ^ 4) (q ^ 16)) *
            qBracket (-q ^ 2) (q ^ 16)) /
          ((-1 : K⸨X⸩) ^ k * q ^ (-8 * k ^ 2 + 4 * k) * qBracket (q ^ 4) (q ^ 16) *
            qBracket (q ^ 8) (q ^ 16) * (q ^ (-6 : ℤ) * qBracket (-q ^ 6) (q ^ 16))) = _
      have hqm1 : (-1 : K⸨X⸩) ^ k ≠ 0 := zpow_ne_zero k (neg_ne_zero.mpr one_ne_zero)
      have hqz1 : q ^ (-8 * k ^ 2 + 4 * k) ≠ 0 := zpow_ne_zero _ hq0
      have hqz2 : q ^ (-6 : ℤ) ≠ 0 := zpow_ne_zero _ hq0
      have hq3 : q ^ (1 - 8 * k) * q ^ (-8 * k ^ 2 + 12 * k - 4) *
            (q ^ (-8 * k ^ 2 + 4 * k) * q ^ (-6 : ℤ))⁻¹ = q ^ (3 : ℤ) := by
        rw [mul_inv, ← zpow_neg, ← zpow_neg, mul_assoc, ← zpow_add₀ hq0, ← zpow_add₀ hq0,
          ← zpow_add₀ hq0]; congr 1; ring
      rw [show -(q ^ (1 - 8 * k)) *
            ((-((-1 : K⸨X⸩) ^ k) * q ^ (-8 * k ^ 2 + 12 * k - 4) * qBracket (q ^ 4) (q ^ 16)) *
              qBracket (-q ^ 2) (q ^ 16)) /
            ((-1 : K⸨X⸩) ^ k * q ^ (-8 * k ^ 2 + 4 * k) * qBracket (q ^ 4) (q ^ 16) *
              qBracket (q ^ 8) (q ^ 16) * (q ^ (-6 : ℤ) * qBracket (-q ^ 6) (q ^ 16))) =
          (q ^ (1 - 8 * k) * q ^ (-8 * k ^ 2 + 12 * k - 4) *
              (q ^ (-8 * k ^ 2 + 4 * k) * q ^ (-6 : ℤ))⁻¹) *
            qBracket (-q ^ 2) (q ^ 16) /
              (qBracket (-q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16)) by
          field_simp [hqm1, hqz1, hqz2, hq4, hq8, hqm6],
        hq3, q_zpow_natCast q 3 3 rfl]
    rw [show jSeries 1 (q ^ 16) ^ 2 /
          (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16) * qBracket b₃ (q ^ 16)) *
          (Xlam b₁ (q ^ 16) + Xlam b₂ (q ^ 16) + Xlam b₃ (q ^ 16)) * W =
        (W / (qBracket b₁ (q ^ 16) * qBracket b₂ (q ^ 16) * qBracket b₃ (q ^ 16))) *
          jSeries 1 (q ^ 16) ^ 2 *
          (Xlam b₁ (q ^ 16) + Xlam b₂ (q ^ 16) + Xlam b₃ (q ^ 16)) by ring,
      hW_rat, hj16, hX4, hX8]
    dsimp [b₃]; ring
  have hb1_c : b₁ = HahnSeries.C (1 : K) * q ^ (4 + 16 * k) := by
    dsimp [b₁]; rw [map_one, one_mul]
  have hb2_c : b₂ = HahnSeries.C (1 : K) * q ^ (8 : ℤ) := by
    dsimp [b₂]; rw [map_one, one_mul, q_zpow_natCast q 8 8 rfl]
  have hb3_c : b₃ = HahnSeries.C (-1 : K) * q ^ (22 : ℤ) := by
    dsimp [b₃]; rw [map_neg, map_one, neg_one_mul, q_zpow_natCast q 22 22 rfl]
  have hM1 : (maoTermFamily b₁ b₂ b₃ (q ^ 16)).hsum /
        (qBracket (b₂ / b₁) (q ^ 16) * qBracket (b₃ / b₁) (q ^ 16)) * W =
      (bilatMod16SqFamily (1 : K) (-1) (18 - 16 * k) (3 - 4 * k) 4 q).hsum := by
    have hMT : (maoTermFamily b₁ b₂ b₃ (q ^ 16)).hsum =
        (bilatMod16SqFamily (1 : K) (-1) (18 + 32 * k) (4 + 16 * k) (4 + 16 * k) q).hsum := by
      rw [hb1_c, hb2_c, hb3_c, maoTermFamily_pow16_eq_bilatMod16Sq (1 : K) (1 : K) (-1 : K)
        (by norm_num) (by norm_num) (by norm_num) (4 + 16 * k) 8 22 hq hq0]
      simp only [map_one, one_mul, neg_mul, neg_neg]
      rw [show (40 + 2 * (4 + 16 * k) - 8 - 22 : ℤ) = 18 + 32 * k by ring]
    have hshift := bilatMod16SqFamily_shift (1 : K) (-1 : K)
      (18 + 32 * k) (4 + 16 * k) (4 + 16 * k) (-k) hq hq0 one_ne_zero
    simp only [one_zpow, map_one, one_mul] at hshift
    have hrat : W / (qBracket (b₂ / b₁) (q ^ 16) * qBracket (b₃ / b₁) (q ^ 16)) =
        q ^ (8 * k ^ 2 - 2 * k - 1) := by
      have hinv12 : qBracket (b₁ / b₂) (q ^ 16) / qBracket (b₂ / b₁) (q ^ 16) =
          -q ^ (16 * k - 4) := by
        have h12i : b₁ / b₂ = (b₂ / b₁)⁻¹ := by field_simp [hb1, hb2]
        have hinv := qBracket_pow16_inv_div hq0 hq (div_ne_zero hb2 hb1) hqb12
        rw [← h12i] at hinv
        rw [hinv, h12i, h12_eq, ← zpow_neg]
        congr 2; ring
      dsimp [W]
      rw [show -(q ^ (1 - 8 * k)) * (qBracket (b₁ / b₂) (q ^ 16) * qBracket (b₃ / b₂) (q ^ 16)) /
            (qBracket (b₂ / b₁) (q ^ 16) * qBracket (b₃ / b₁) (q ^ 16)) =
          -(q ^ (1 - 8 * k)) * (qBracket (b₁ / b₂) (q ^ 16) / qBracket (b₂ / b₁) (q ^ 16)) *
            (qBracket (b₃ / b₂) (q ^ 16) / qBracket (b₃ / b₁) (q ^ 16)) by ring,
        hinv12, h23_qb, h13_qb]
      have hqz : q ^ (-8 * k ^ 2 + 10 * k - 2) ≠ 0 := zpow_ne_zero _ hq0
      rw [show qBracket (-q ^ 2) (q ^ 16) /
            (q ^ (-8 * k ^ 2 + 10 * k - 2) * qBracket (-q ^ 2) (q ^ 16)) =
          (q ^ (-8 * k ^ 2 + 10 * k - 2))⁻¹ by field_simp [hqm2, hqz],
        ← zpow_neg, neg_mul_neg, mul_assoc, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1; ring
    rw [show (maoTermFamily b₁ b₂ b₃ (q ^ 16)).hsum /
          (qBracket (b₂ / b₁) (q ^ 16) * qBracket (b₃ / b₁) (q ^ 16)) * W =
        (W / (qBracket (b₂ / b₁) (q ^ 16) * qBracket (b₃ / b₁) (q ^ 16))) *
          (maoTermFamily b₁ b₂ b₃ (q ^ 16)).hsum by ring,
      hrat, hMT, hshift, q_zpow_mul_bilatMod16SqFamily _ _ _ _ _ _ hq hq0 one_ne_zero,
      show (18 + 32 * k + 48 * -k : ℤ) = 18 - 16 * k by ring,
      show (24 * (-k) ^ 2 + (18 + 32 * k) * -k + (4 + 16 * k) + (8 * k ^ 2 - 2 * k - 1) : ℤ) =
        3 - 4 * k by ring,
      show (4 + 16 * k + 16 * -k : ℤ) = 4 by ring]
  have hM2 : (maoTermFamily b₂ b₃ b₁ (q ^ 16)).hsum /
        (qBracket (b₁ / b₂) (q ^ 16) * qBracket (b₃ / b₂) (q ^ 16)) * W =
      -(bilatMod16SqFamily (1 : K) (-1) (30 - 16 * k) (9 - 8 * k) 8 q).hsum := by
    have hMT : (maoTermFamily b₂ b₃ b₁ (q ^ 16)).hsum =
        (bilatMod16SqFamily (1 : K) (-1) (30 - 16 * k) 8 8 q).hsum := by
      rw [hb1_c, hb2_c, hb3_c, maoTermFamily_pow16_eq_bilatMod16Sq (1 : K) (-1 : K) (1 : K)
        (by norm_num) (by norm_num) (by norm_num) 8 22 (4 + 16 * k) hq hq0]
      simp only [neg_neg, mul_one, map_one, one_mul]
      rw [show (40 + 2 * 8 - 22 - (4 + 16 * k) : ℤ) = 30 - 16 * k by ring]
    have hrat : W / (qBracket (b₁ / b₂) (q ^ 16) * qBracket (b₃ / b₂) (q ^ 16)) =
        -(q ^ (1 - 8 * k)) := by
      dsimp [W]; exact mul_div_cancel_right₀ _ (mul_ne_zero hqb21 hqb23)
    rw [show (maoTermFamily b₂ b₃ b₁ (q ^ 16)).hsum /
          (qBracket (b₁ / b₂) (q ^ 16) * qBracket (b₃ / b₂) (q ^ 16)) * W =
        (W / (qBracket (b₁ / b₂) (q ^ 16) * qBracket (b₃ / b₂) (q ^ 16))) *
          (maoTermFamily b₂ b₃ b₁ (q ^ 16)).hsum by ring,
      hrat, hMT, neg_mul, q_zpow_mul_bilatMod16SqFamily _ _ _ _ _ _ hq hq0 one_ne_zero,
      show (8 + (1 - 8 * k) : ℤ) = 9 - 8 * k by ring]
  have hM3 : (maoTermFamily b₃ b₁ b₂ (q ^ 16)).hsum /
        (qBracket (b₁ / b₃) (q ^ 16) * qBracket (b₂ / b₃) (q ^ 16)) * W =
      -((-1 : K⸨X⸩) ^ k * q ^ (31 - 22 * k) *
          (qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16)) *
          (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) 22 22 q).hsum) := by
    have hMT : (maoTermFamily b₃ b₁ b₂ (q ^ 16)).hsum =
        -(bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) 22 22 q).hsum := by
      rw [hb1_c, hb2_c, hb3_c, maoTermFamily_pow16_eq_bilatMod16Sq (-1 : K) (1 : K) (1 : K)
        (by norm_num) (by norm_num) (by norm_num) 22 (4 + 16 * k) 8 hq hq0]
      simp only [map_neg, map_one, neg_mul, one_mul, neg_neg]
      rw [show (40 + 2 * 22 - (4 + 16 * k) - 8 : ℤ) = 72 - 16 * k by ring]
    have hrat : W / (qBracket (b₁ / b₃) (q ^ 16) * qBracket (b₂ / b₃) (q ^ 16)) =
        (-1 : K⸨X⸩) ^ k * q ^ (31 - 22 * k) *
          (qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16)) := by
      have hinv23 : qBracket (b₃ / b₂) (q ^ 16) / qBracket (b₂ / b₃) (q ^ 16) =
          -(b₃ / b₂) := by
        rw [show b₂ / b₃ = (b₃ / b₂)⁻¹ by field_simp [hb2, hb3]]
        exact (qBracket_pow16_div_inv hq0 hq (div_ne_zero hb3 hb2) hqb23)
      dsimp [W]
      rw [show -(q ^ (1 - 8 * k)) * (qBracket (b₁ / b₂) (q ^ 16) * qBracket (b₃ / b₂) (q ^ 16)) /
            (qBracket (b₁ / b₃) (q ^ 16) * qBracket (b₂ / b₃) (q ^ 16)) =
          -(q ^ (1 - 8 * k)) * (qBracket (b₁ / b₂) (q ^ 16) / qBracket (b₁ / b₃) (q ^ 16)) *
            (qBracket (b₃ / b₂) (q ^ 16) / qBracket (b₂ / b₃) (q ^ 16)) by ring,
        hinv23, h23_eq, neg_neg, h12'_qb, h31_qb]
      have hqz : q ^ (-8 * k ^ 2 + 26 * k - 20) ≠ 0 := zpow_ne_zero _ hq0
      have hq31 : q ^ (1 - 8 * k) * q ^ (-8 * k ^ 2 + 12 * k - 4) * q ^ (14 : ℤ) *
            (q ^ (-8 * k ^ 2 + 26 * k - 20))⁻¹ = q ^ (31 - 22 * k) := by
        rw [← zpow_neg, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
      rw [show -(q ^ (1 - 8 * k)) *
            ((-((-1 : K⸨X⸩) ^ k) * q ^ (-8 * k ^ 2 + 12 * k - 4) * qBracket (q ^ 4) (q ^ 16)) /
              (q ^ (-8 * k ^ 2 + 26 * k - 20) * qBracket (-q ^ 2) (q ^ 16))) *
            q ^ (14 : ℤ) =
          (-1 : K⸨X⸩) ^ k *
            (q ^ (1 - 8 * k) * q ^ (-8 * k ^ 2 + 12 * k - 4) * q ^ (14 : ℤ) *
              (q ^ (-8 * k ^ 2 + 26 * k - 20))⁻¹) *
            (qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16)) by
          field_simp [hqm2, hqz], hq31]
    rw [show (maoTermFamily b₃ b₁ b₂ (q ^ 16)).hsum /
          (qBracket (b₁ / b₃) (q ^ 16) * qBracket (b₂ / b₃) (q ^ 16)) * W =
        (W / (qBracket (b₁ / b₃) (q ^ 16) * qBracket (b₂ / b₃) (q ^ 16))) *
          (maoTermFamily b₃ b₁ b₂ (q ^ 16)).hsum by ring,
      hrat, hMT, mul_neg]
  rw [add_mul, add_mul, hLHS, hM1, hM2, hM3] at hchan0
  linear_combination -hchan0

private lemma rankMod4Neg_unified {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) (k : ℤ) :
    (rankMod4Family (-1 : K) (1 - 4 * k) q).hsum =
      -((-1 : K⸨X⸩) ^ k) * (jSeries 1 q / jSeries 16 q) *
          (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) (53 - 22 * k) 22 q).hsum +
        (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) + (k : K⸨X⸩)) *
            (1 - (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) + (k : K⸨X⸩))) / 2 -
          ((bilatLinearMod16SqFamily (-1 : K) 12 q).hsum / 2 -
            (bilatLinearMod16SqFamily (1 : K) 22 q).hsum / 2) -
          (oneSidedSqFamily (q ^ 16)).hsum -
          q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * jSeries 16 q ^ 2 /
            (qBracket (-q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16)) *
            (Xlam (q ^ 4) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) + (k : K⸨X⸩)) := by
  have hsplit := rankMod4Family_neg_mod4_split (1 - 4 * k) hq hq0
  rw [show (14 + 4 * (1 - 4 * k) : ℤ) = 18 - 16 * k by ring,
    show (2 + (1 - 4 * k) : ℤ) = 3 - 4 * k by ring,
    show (26 + 4 * (1 - 4 * k) : ℤ) = 30 - 16 * k by ring,
    show (7 + 2 * (1 - 4 * k) : ℤ) = 9 - 8 * k by ring,
    show (38 + 4 * (1 - 4 * k) : ℤ) = 42 - 16 * k by ring,
    show (15 + 3 * (1 - 4 * k) : ℤ) = 18 - 12 * k by ring] at hsplit
  have h03 := neg_s0_sub_s3_unified h2 hq0 hq k
  have h12 := neg_s1_sub_s2_unified h2 hq0 hq k
  have hj1 := qBracket_four_mul_j1_recip hq0 hq
  have hq32 : q ^ (32 - 22 * k) = q * q ^ (31 - 22 * k) := by
    nth_rw 2 [← zpow_one q]
    rw [← zpow_add₀ hq0]; congr 1; ring
  have hshift : q ^ (31 - 22 * k) *
        (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) 22 22 q).hsum =
      (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) (53 - 22 * k) 22 q).hsum := by
    rw [q_zpow_mul_bilatMod16SqFamily _ _ _ _ _ _ hq hq0 (neg_ne_zero.mpr one_ne_zero),
      show (22 + (31 - 22 * k) : ℤ) = 53 - 22 * k by ring]
  rw [hsplit, show (rankMod4NegS0Family (1 - 4 * k) q).hsum -
        (bilatMod16SqFamily (1 : K) (-1) (18 - 16 * k) (3 - 4 * k) 4 q).hsum +
        (bilatMod16SqFamily (1 : K) (-1) (30 - 16 * k) (9 - 8 * k) 8 q).hsum -
        (bilatMod16SqFamily (1 : K) (-1) (42 - 16 * k) (18 - 12 * k) 12 q).hsum =
      ((rankMod4NegS0Family (1 - 4 * k) q).hsum -
          (bilatMod16SqFamily (1 : K) (-1) (42 - 16 * k) (18 - 12 * k) 12 q).hsum) -
        ((bilatMod16SqFamily (1 : K) (-1) (18 - 16 * k) (3 - 4 * k) 4 q).hsum -
          (bilatMod16SqFamily (1 : K) (-1) (30 - 16 * k) (9 - 8 * k) 8 q).hsum) by ring,
    h03, h12]
  have hcomb : (-1 : K⸨X⸩) ^ k * q ^ (32 - 22 * k) *
        (qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16)) *
        (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) 22 22 q).hsum -
      (-1 : K⸨X⸩) ^ k * q ^ (31 - 22 * k) *
        (qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16)) *
        (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) 22 22 q).hsum =
      -((-1 : K⸨X⸩) ^ k) * (jSeries 1 q / jSeries 16 q) *
        (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) (53 - 22 * k) 22 q).hsum := by
    rw [hq32, show (-1 : K⸨X⸩) ^ k * (q * q ^ (31 - 22 * k)) *
          (qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16)) *
          (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) 22 22 q).hsum -
        (-1 : K⸨X⸩) ^ k * q ^ (31 - 22 * k) *
          (qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16)) *
          (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) 22 22 q).hsum =
      (-1 : K⸨X⸩) ^ k *
        (qBracket (q ^ 4) (q ^ 16) *
          (q / qBracket (-q ^ 6) (q ^ 16) - 1 / qBracket (-q ^ 2) (q ^ 16))) *
        (q ^ (31 - 22 * k) * (bilatMod16SqFamily (-1 : K) 1 (72 - 16 * k) 22 22 q).hsum) by ring,
      hj1, hshift]
    ring
  linear_combination hcomb

end UnifiedNeg

/-! ### Section 3: Lemma 3.3 Negative-Denominator Identities (`\eqref{41}`–`\eqref{410}`) -/

section Lemma33Neg

/-- Lemma 3.3 negative-denominator identity `\eqref{41}` (`a = 1`). -/
theorem lemma_3_3_neg_eq_41 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (rankMod4Family (-1 : K) 1 q).hsum =
      -(jSeries 1 q / jSeries 16 q) * (bilatMod16SqFamily (-1 : K) 1 72 53 22 q).hsum +
        (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16)) *
          (1 - Xlam (q ^ 12) (q ^ 16) - Xlam (-q ^ 22) (q ^ 16)) / 2 -
        ((bilatLinearMod16SqFamily (-1 : K) 12 q).hsum / 2 -
          (bilatLinearMod16SqFamily (1 : K) 22 q).hsum / 2) -
        (oneSidedSqFamily (q ^ 16)).hsum -
        q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16)) *
          (Xlam (q ^ 4) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16)) := by
  have h := rankMod4Neg_unified h2 hq0 hq 0
  simp only [mul_zero, sub_zero, zpow_zero, Int.cast_zero, add_zero] at h
  rw [h]; ring

/-- Lemma 3.3 negative-denominator identity `\eqref{42}` (`a = 2`). -/
theorem lemma_3_3_neg_eq_42 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (rankMod4Family (-1 : K) 2 q).hsum =
      (jSeries 1 q / jSeries 16 q) * (bilatMod16SqFamily (-1 : K) 1 88 75 22 q).hsum -
        (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) - 2) *
          (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) - 1) / 2 -
        ((bilatLinearMod16SqFamily (-1 : K) 12 q).hsum / 2 -
          (bilatLinearMod16SqFamily (1 : K) 22 q).hsum / 2) -
        (oneSidedSqFamily (q ^ 16)).hsum -
        q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16)) *
          (Xlam (-q ^ 22) (q ^ 16) + Xlam (q ^ 4) (q ^ 16) - 1) := by
  have h := rankMod4Neg_unified h2 hq0 hq (-1)
  have hsym := rankMod4Family_symm (-1 : K) 2 hq hq0 (by norm_num)
  rw [show (7 - 2 : ℤ) = 1 - 4 * (-1) by ring] at hsym
  rw [hsym, h]
  simp only [show (-1 : K⸨X⸩) ^ (-1 : ℤ) = -1 by simp,
    show (72 - 16 * (-1) : ℤ) = 88 by ring,
    show (53 - 22 * (-1) : ℤ) = 75 by ring,
    Int.cast_neg, Int.cast_one]
  ring

/-- Lemma 3.3 negative-denominator identity `\eqref{49}` (`a = 9`). -/
theorem lemma_3_3_neg_eq_49 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (rankMod4Family (-1 : K) 9 q).hsum =
      -(jSeries 1 q / jSeries 16 q) * (bilatMod16SqFamily (-1 : K) 1 104 97 22 q).hsum -
        (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) - 3) *
          (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) - 2) / 2 -
        ((bilatLinearMod16SqFamily (-1 : K) 12 q).hsum / 2 -
          (bilatLinearMod16SqFamily (1 : K) 22 q).hsum / 2) -
        (oneSidedSqFamily (q ^ 16)).hsum -
        q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16)) *
          (Xlam (-q ^ 22) (q ^ 16) + Xlam (q ^ 4) (q ^ 16) - 2) := by
  have h := rankMod4Neg_unified h2 hq0 hq (-2)
  rw [show (9 : ℤ) = 1 - 4 * (-2) by ring, h]
  simp only [show (-1 : K⸨X⸩) ^ (-2 : ℤ) = 1 by norm_num,
    show (72 - 16 * (-2) : ℤ) = 104 by ring,
    show (53 - 22 * (-2) : ℤ) = 97 by ring,
    Int.cast_neg, Int.cast_ofNat]
  ring

/-- Lemma 3.3 negative-denominator identity `\eqref{410}` (`a = 10`). -/
theorem lemma_3_3_neg_eq_410 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (rankMod4Family (-1 : K) 10 q).hsum =
      (jSeries 1 q / jSeries 16 q) * (bilatMod16SqFamily (-1 : K) 1 56 31 22 q).hsum -
        (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16)) *
          (Xlam (q ^ 12) (q ^ 16) + Xlam (-q ^ 22) (q ^ 16) + 1) / 2 -
        ((bilatLinearMod16SqFamily (-1 : K) 12 q).hsum / 2 -
          (bilatLinearMod16SqFamily (1 : K) 22 q).hsum / 2) -
        (oneSidedSqFamily (q ^ 16)).hsum -
        q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16)) *
          (Xlam (-q ^ 22) (q ^ 16) + Xlam (q ^ 4) (q ^ 16) + 1) := by
  have h := rankMod4Neg_unified h2 hq0 hq 1
  have hsym := rankMod4Family_symm (-1 : K) 10 hq hq0 (by norm_num)
  rw [show (7 - 10 : ℤ) = 1 - 4 * 1 by ring] at hsym
  rw [hsym, h]
  simp only [zpow_one, show (72 - 16 * 1 : ℤ) = 56 by ring,
    show (53 - 22 * 1 : ℤ) = 31 by ring, Int.cast_one]
  ring

end Lemma33Neg

end Papers.arxiv_2307_09853
