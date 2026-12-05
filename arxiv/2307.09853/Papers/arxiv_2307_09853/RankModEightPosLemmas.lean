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
# Positive-Denominator Lemma 3.3 Identities (`\eqref{411}`–`\eqref{41010}`)

Proves the four positive-denominator identities of Lemma 3.3 (`\eqref{411}`, `\eqref{422}`,
`\eqref{499}`, and `\eqref{41010}`) in `main.tex` under standard
Lean axioms, using `rankMod4PlusFullFamily_mod4_split`, two applications of `mao_chan0` at
$Q = q^{16}$ per identity, `Xlam` and `qBracket` integer-power shifts, and
`qBracket_four_mul_j1_recip`.

## Main declarations

* `Papers.arxiv_2307_09853.lemma_3_3_pos_eq_411`: Lemma 3.3 `\eqref{411}` (`a = 1`).
* `Papers.arxiv_2307_09853.lemma_3_3_pos_eq_422`: Lemma 3.3 `\eqref{422}` (`a = 2`).
* `Papers.arxiv_2307_09853.lemma_3_3_pos_eq_499`: Lemma 3.3 `\eqref{499}` (`a = 9`).
* `Papers.arxiv_2307_09853.lemma_3_3_pos_eq_41010`: Lemma 3.3 `\eqref{41010}` (`a = 10`).

## Source correspondence

`main.tex`: Lemma 3.3 (`\eqref{411}`–`\eqref{41010}`,
lines 663–700).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Bilateral Shift, `qBracket`, `Xlam`, and `mao_chan0` Helpers -/

section PosHelpers

private lemma q16_pos {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    0 < (q ^ 16).orderTop :=
  (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 16)).trans_le (orderTop_pow_ge_nat hq0 hq 16)

private lemma q8_pos {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    0 < (q ^ 8).orderTop :=
  (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 8)).trans_le (orderTop_pow_ge_nat hq0 hq 8)

private lemma jSeries_one_pow16 {K : Type*} [Field K] (q : K⸨X⸩) :
    jSeries 1 (q ^ 16) = jSeries 16 q := by
  simp only [jSeries_def, pow_one]

private lemma q_zpow_mul_bilatMod16SqFamily {K : Type*} [Field K] (alt sgn : K)
    (b₁ b₀ c k : ℤ) {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (halt : alt ≠ 0) :
    q ^ k * (bilatMod16SqFamily alt sgn b₁ b₀ c q).hsum =
      (bilatMod16SqFamily alt sgn b₁ (b₀ + k) c q).hsum := by
  rw [← HahnSeries.SummableFamily.hsum_smul]
  congr 1; ext n d; congr 1
  rw [HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul,
    bilatMod16SqFamily_apply alt sgn b₁ b₀ c hq hq0 halt n,
    bilatMod16SqFamily_apply alt sgn b₁ (b₀ + k) c hq hq0 halt n,
    mul_div_assoc', mul_left_comm (q ^ k), ← zpow_add₀ hq0]
  congr 3; ring

private lemma bilat_b0_add_nat {K : Type*} [Field K] (alt sgn : K) (b₁ b₀ b₀' c : ℤ)
    (k : ℕ) (hk : b₀ = b₀' + (k : ℤ)) {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0)
    (halt : alt ≠ 0) :
    (bilatMod16SqFamily alt sgn b₁ b₀ c q).hsum =
      q ^ k * (bilatMod16SqFamily alt sgn b₁ b₀' c q).hsum := by
  rw [← zpow_natCast, q_zpow_mul_bilatMod16SqFamily alt sgn b₁ b₀' c (k : ℤ) hq hq0 halt, ← hk]

private lemma bilat_b0_sub_nat {K : Type*} [Field K] (alt sgn : K) (b₁ b₀ b₀' c : ℤ)
    (k : ℕ) (hk : b₀ + (k : ℤ) = b₀') {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0)
    (halt : alt ≠ 0) :
    (bilatMod16SqFamily alt sgn b₁ b₀ c q).hsum =
      (q ^ k)⁻¹ * (bilatMod16SqFamily alt sgn b₁ b₀' c q).hsum := by
  have h := q_zpow_mul_bilatMod16SqFamily alt sgn b₁ b₀ c (k : ℤ) hq hq0 halt
  rw [hk, zpow_natCast] at h
  exact ((inv_mul_eq_iff_eq_mul₀ (pow_ne_zero k hq0)).mpr h.symm).symm

private lemma bilat_shift_one {K : Type*} [Field K] (sgn : K) (b₁ b₀ c k : ℤ)
    {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0) :
    (bilatMod16SqFamily (1 : K) sgn b₁ b₀ c q).hsum =
      (bilatMod16SqFamily (1 : K) sgn (b₁ + 48 * k) (24 * k ^ 2 + b₁ * k + b₀)
        (c + 16 * k) q).hsum := by
  simpa only [one_zpow, map_one, one_mul] using
    bilatMod16SqFamily_shift (1 : K) sgn b₁ b₀ c k hq hq0 one_ne_zero

private lemma qBracket_pos_add16 {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0)
    (hq : 0 < q.orderTop) (a b : ℕ) (hab : a = b + 16 := by norm_num) :
    qBracket (q ^ a) (q ^ 16) = -(q ^ b)⁻¹ * qBracket (q ^ b) (q ^ 16) := by
  subst hab
  have hq16 := q16_pos hq0 hq
  have hm := qBracket_mul_zpow (pow_ne_zero b hq0) (pow_ne_zero 16 hq0) hq16 1
  rw [zpow_one, ← pow_add] at hm
  rw [hm]; simp

private lemma qBracket_neg_add16 {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0)
    (hq : 0 < q.orderTop) (a b : ℕ) (hab : a = b + 16 := by norm_num) :
    qBracket (-q ^ a) (q ^ 16) = (q ^ b)⁻¹ * qBracket (-q ^ b) (q ^ 16) := by
  subst hab
  have hq16 := q16_pos hq0 hq
  have hm := qBracket_mul_zpow (neg_ne_zero.mpr (pow_ne_zero b hq0))
    (pow_ne_zero 16 hq0) hq16 1
  rw [zpow_one, neg_mul, ← pow_add] at hm
  rw [hm]; simp

private lemma qBracket_pos_inv {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0)
    (hq : 0 < q.orderTop) (z : ℤ) (r : ℕ) (hz : z = -(r : ℤ) := by norm_num) :
    qBracket (q ^ z) (q ^ 16) = -(q ^ r)⁻¹ * qBracket (q ^ r) (q ^ 16) := by
  subst hz; rw [zpow_neg, zpow_natCast]
  exact qBracket_inv (pow_ne_zero r hq0) (q16_pos hq0 hq)

private lemma qBracket_neg_inv {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0)
    (hq : 0 < q.orderTop) (z : ℤ) (r : ℕ) (hz : z = -(r : ℤ) := by norm_num) :
    qBracket (-q ^ z) (q ^ 16) = (q ^ r)⁻¹ * qBracket (-q ^ r) (q ^ 16) := by
  subst hz; rw [zpow_neg, zpow_natCast, ← inv_neg,
    qBracket_inv (neg_ne_zero.mpr (pow_ne_zero r hq0)) (q16_pos hq0 hq), inv_neg, neg_neg]

private lemma qBracket_pos_symm {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0)
    (a b : ℕ) (hab : a + b = 16 := by norm_num) :
    qBracket (q ^ a) (q ^ 16) = qBracket (q ^ b) (q ^ 16) := by
  have hdiv : q ^ 16 / q ^ b = q ^ a := by
    rw [div_eq_iff (pow_ne_zero b hq0), ← pow_add, hab]
  rw [← hdiv]
  exact qBracket_symm (pow_ne_zero b hq0) (pow_ne_zero 16 hq0)

private lemma qBracket_neg_symm {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0)
    (a b : ℕ) (hab : a + b = 16 := by norm_num) :
    qBracket (-q ^ a) (q ^ 16) = qBracket (-q ^ b) (q ^ 16) := by
  have hdiv : q ^ 16 / (-q ^ b) = -q ^ a := by
    rw [div_neg, show q ^ 16 / q ^ b = q ^ a by
      rw [div_eq_iff (pow_ne_zero b hq0), ← pow_add, hab]]
  rw [← hdiv]
  exact qBracket_symm (neg_ne_zero.mpr (pow_ne_zero b hq0)) (pow_ne_zero 16 hq0)

private lemma xlam_neg_q8 {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    Xlam (-q ^ 8) (q ^ 16) = 0 := by
  simpa [show (q ^ 8) ^ 2 = q ^ 16 by ring] using
    Xlam_neg_mid (pow_ne_zero 8 hq0) (q8_pos hq0 hq)

private lemma xlam_neg_q4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    Xlam (-q ^ 4) (q ^ 16) = -Xlam (-q ^ 12) (q ^ 16) := by
  have hq16 := q16_pos hq0 hq
  have hq16_0 : q ^ 16 ≠ 0 := pow_ne_zero 16 hq0
  have hne4 : (-q ^ 4 : K⸨X⸩) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 4 hq0)
  have h4ne1 : (-q ^ 4 : K⸨X⸩) ≠ 1 := by
    simpa using neg_zpow_ne_zpow_self h2 hq0 hq (by omega : 0 < 16) 0 (k := 4)
  have hinv := Xlam_inv hq16 hne4 h4ne1
  have hm4_ne1 : (-q ^ 4 : K⸨X⸩)⁻¹ ≠ 1 := fun h ↦ h4ne1 (inv_injective (by simpa using h))
  have hmul := Xlam_mul_q hq16 hq16_0 (inv_ne_zero hne4) hm4_ne1
  have heq : (-q ^ 4 : K⸨X⸩)⁻¹ * q ^ 16 = -q ^ 12 := by
    rw [inv_neg, neg_mul, mul_comm, ← div_eq_mul_inv,
      show q ^ 16 / q ^ 4 = q ^ 12 by rw [div_eq_iff (pow_ne_zero 4 hq0), ← pow_add]]
  rw [heq, hinv] at hmul
  linear_combination hmul

private lemma xlam_neg_q20 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    Xlam (-q ^ 20) (q ^ 16) = -Xlam (-q ^ 12) (q ^ 16) + 1 := by
  have hmul := Xlam_mul_q_zpow (q16_pos hq0 hq) (pow_ne_zero 16 hq0)
    (neg_ne_zero.mpr (pow_ne_zero 4 hq0))
    (fun n ↦ by simpa using neg_zpow_ne_zpow_self h2 hq0 hq (by omega : 0 < 16) n (k := 4)) 1
  rw [zpow_one, neg_mul, ← pow_add, Int.cast_one, xlam_neg_q4 h2 hq0 hq] at hmul
  exact hmul

private lemma xlam_neg_qm4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    Xlam (-q ^ (-4 : ℤ)) (q ^ 16) = Xlam (-q ^ 12) (q ^ 16) - 1 := by
  have hmul := Xlam_mul_q_zpow (q16_pos hq0 hq) (pow_ne_zero 16 hq0)
    (neg_ne_zero.mpr (pow_ne_zero 12 hq0))
    (fun n ↦ by simpa using neg_zpow_ne_zpow_self h2 hq0 hq (by omega : 0 < 16) n (k := 12))
    (-1)
  have heq : -q ^ 12 * (q ^ 16) ^ (-1 : ℤ) = -q ^ (-4 : ℤ) := by
    rw [← zpow_natCast q 12, ← zpow_natCast q 16, zpow_neg_one, neg_mul, ← zpow_neg,
      ← zpow_add₀ hq0]
    norm_num
  rw [heq, Int.cast_neg, Int.cast_one] at hmul
  linear_combination hmul

private lemma xlam_qm6 {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    Xlam (q ^ (-6 : ℤ)) (q ^ 16) = -Xlam (q ^ 22) (q ^ 16) := by
  have hq16 := q16_pos hq0 hq
  have hq16_0 : q ^ 16 ≠ 0 := pow_ne_zero 16 hq0
  have h6ne : ∀ n : ℤ, q ^ 6 ≠ (q ^ 16) ^ n := fun n ↦ by
    simpa using zpow_ne_zpow_of_not_dvd hq0 hq (by decide : ¬ (16 : ℤ) ∣ 6) n
  have hmul := Xlam_mul_q_zpow hq16 hq16_0 (pow_ne_zero 6 hq0) h6ne 1
  rw [zpow_one, ← pow_add, show (6 + 16 : ℕ) = 22 from rfl, Int.cast_one] at hmul
  have hinv := Xlam_inv hq16 (pow_ne_zero 6 hq0) (by simpa using h6ne 0)
  rw [show (q ^ 6)⁻¹ = q ^ (-6 : ℤ) by rw [zpow_neg, zpow_ofNat]] at hinv
  linear_combination hinv + hmul

private lemma xlam_q10 {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    Xlam (q ^ 10) (q ^ 16) = 1 - Xlam (q ^ 22) (q ^ 16) := by
  have hm6 : ∀ n : ℤ, q ^ (-6 : ℤ) ≠ (q ^ 16) ^ n :=
    zpow_ne_zpow_of_not_dvd hq0 hq (by decide : ¬ (16 : ℤ) ∣ (-6))
  have hmul := Xlam_mul_q_zpow (q16_pos hq0 hq) (pow_ne_zero 16 hq0)
    (zpow_ne_zero (-6) hq0) hm6 1
  have heq : q ^ (-6 : ℤ) * (q ^ 16) ^ (1 : ℤ) = q ^ 10 := by
    rw [zpow_one, ← zpow_natCast q 16, ← zpow_add₀ hq0]
    norm_num
  rw [heq, Int.cast_one, xlam_qm6 hq0 hq] at hmul
  linear_combination hmul

private lemma xlam_qm10 {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    Xlam (q ^ (-10 : ℤ)) (q ^ 16) = Xlam (q ^ 22) (q ^ 16) - 2 := by
  have h22 : ∀ n : ℤ, q ^ 22 ≠ (q ^ 16) ^ n := fun n ↦ by
    simpa using zpow_ne_zpow_of_not_dvd hq0 hq (by decide : ¬ (16 : ℤ) ∣ 22) n
  have hmul := Xlam_mul_q_zpow (q16_pos hq0 hq) (pow_ne_zero 16 hq0)
    (pow_ne_zero 22 hq0) h22 (-2)
  have heq : q ^ 22 * (q ^ 16) ^ (-2 : ℤ) = q ^ (-10 : ℤ) := by
    rw [← zpow_natCast q 22, ← zpow_natCast q 16, ← zpow_mul, ← zpow_add₀ hq0]
    norm_num
  rw [heq] at hmul
  push_cast at hmul
  linear_combination hmul

private lemma pos_nonzeros {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (2 : K⸨X⸩) ≠ 0 ∧ jSeries 16 q ≠ 0 ∧
      qBracket (q ^ 4) (q ^ 16) ≠ 0 ∧ qBracket (q ^ 6) (q ^ 16) ≠ 0 ∧
      qBracket (-1) (q ^ 16) ≠ 0 ∧ qBracket (-q ^ 2) (q ^ 16) ≠ 0 ∧
      qBracket (-q ^ 4) (q ^ 16) ≠ 0 ∧ qBracket (-q ^ 6) (q ^ 16) ≠ 0 ∧
      qBracket (-q ^ 8) (q ^ 16) ≠ 0 := by
  refine ⟨two_ne_zero_laurent h2, jSeries_ne_zero (by omega) hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using qBracket_pm_zpow_ne_zero_of_not_dvd hq0 hq (s := 1) (Or.inl rfl)
      (by decide : ¬ (16 : ℤ) ∣ 4)
  · simpa using qBracket_pm_zpow_ne_zero_of_not_dvd hq0 hq (s := 1) (Or.inl rfl)
      (by decide : ¬ (16 : ℤ) ∣ 6)
  · simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 0
  · simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 2
  · simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 4
  · simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 6
  · simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 8

private lemma pos_j1_coeff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    q * qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16) -
        qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16) =
      -(jSeries 1 q / jSeries 16 q) := by
  obtain ⟨_, hj16, _, _, _, hbm2, _, hbm6, _⟩ := pos_nonzeros h2 hq0 hq
  have hj1 := qBracket_four_mul_j1_recip hq0 hq
  field_simp [hj16, hbm2, hbm6] at hj1 ⊢
  linear_combination hj1

private lemma pos_combine {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {S X Y A B C : K⸨X⸩}
    (hS : S = X - Y)
    (hX : X = A + q * qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16) * B)
    (hY : Y = C + qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16) * B) :
    S = -(jSeries 1 q / jSeries 16 q) * B + A - C := by
  have hj := pos_j1_coeff h2 hq0 hq
  rw [hS, hX, hY]
  linear_combination B * hj

private lemma mao_chan0_neg_neg_pos {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) (d₁ d₂ d₃ : ℤ)
    (hnd3 : ¬ (16 : ℤ) ∣ d₃) (hnd12 : ¬ (16 : ℤ) ∣ (d₂ - d₁)) :
    jSeries 16 q ^ 2 /
        (qBracket (-q ^ d₁) (q ^ 16) * qBracket (-q ^ d₂) (q ^ 16) *
          qBracket (q ^ d₃) (q ^ 16)) *
        (Xlam (-q ^ d₁) (q ^ 16) + Xlam (-q ^ d₂) (q ^ 16) + Xlam (q ^ d₃) (q ^ 16)) =
      -(bilatMod16SqFamily (1 : K) 1 (40 + 2 * d₁ - d₂ - d₃) d₁ d₁ q).hsum /
          (qBracket (q ^ (d₂ - d₁)) (q ^ 16) * qBracket (-q ^ (d₃ - d₁)) (q ^ 16)) +
        -(bilatMod16SqFamily (1 : K) 1 (40 + 2 * d₂ - d₃ - d₁) d₂ d₂ q).hsum /
          (qBracket (q ^ (d₁ - d₂)) (q ^ 16) * qBracket (-q ^ (d₃ - d₂)) (q ^ 16)) +
        (bilatMod16SqFamily (-1 : K) (-1) (40 + 2 * d₃ - d₁ - d₂) d₃ d₃ q).hsum /
          (qBracket (-q ^ (d₁ - d₃)) (q ^ 16) * qBracket (-q ^ (d₂ - d₃)) (q ^ 16)) := by
  have hq16 := q16_pos hq0 hq
  have hq16_0 : q ^ 16 ≠ 0 := pow_ne_zero 16 hq0
  have hb1 : (-q ^ d₁ : K⸨X⸩) ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero d₁ hq0)
  have hb2 : (-q ^ d₂ : K⸨X⸩) ≠ 0 := neg_ne_zero.mpr (zpow_ne_zero d₂ hq0)
  have hb3 : (q ^ d₃ : K⸨X⸩) ≠ 0 := zpow_ne_zero d₃ hq0
  have hmc := mao_chan0 hq16 hq16_0 hb1 hb2 hb3
    (neg_zpow_ne_zpow_self h2 hq0 hq (by omega : 0 < 16))
    (neg_zpow_ne_zpow_self h2 hq0 hq (by omega : 0 < 16))
    (zpow_ne_zpow_of_not_dvd hq0 hq hnd3)
    (fun n ↦ by
      rw [neg_div_neg_eq, ← zpow_sub₀ hq0]
      exact zpow_ne_zpow_of_not_dvd hq0 hq hnd12 n)
    (fun n ↦ by
      rw [div_neg, ← zpow_sub₀ hq0]
      exact neg_zpow_ne_zpow_self h2 hq0 hq (by omega : 0 < 16) n)
    (fun n ↦ by
      rw [div_neg, ← zpow_sub₀ hq0]
      exact neg_zpow_ne_zpow_self h2 hq0 hq (by omega : 0 < 16) n)
  have hm1 := maoTermFamily_pow16_eq_bilatMod16Sq (-1 : K) (-1) 1
    (by ring) (by ring) (by ring) d₁ d₂ d₃ hq hq0
  have hm2 := maoTermFamily_pow16_eq_bilatMod16Sq (-1 : K) 1 (-1)
    (by ring) (by ring) (by ring) d₂ d₃ d₁ hq hq0
  have hm3 := maoTermFamily_pow16_eq_bilatMod16Sq (1 : K) (-1) (-1)
    (by ring) (by ring) (by ring) d₃ d₁ d₂ hq hq0
  simp only [map_neg, map_one, neg_one_mul, one_mul, neg_neg, mul_one, mul_neg] at hm1 hm2 hm3
  rw [jSeries_one_pow16, hm1, hm2, hm3] at hmc
  have hd21 : (-q ^ d₂) / (-q ^ d₁) = q ^ (d₂ - d₁) := by
    rw [neg_div_neg_eq, ← zpow_sub₀ hq0]
  have hd31 : q ^ d₃ / (-q ^ d₁) = -q ^ (d₃ - d₁) := by
    rw [div_neg, ← zpow_sub₀ hq0]
  have hd12 : (-q ^ d₁) / (-q ^ d₂) = q ^ (d₁ - d₂) := by
    rw [neg_div_neg_eq, ← zpow_sub₀ hq0]
  have hd32 : q ^ d₃ / (-q ^ d₂) = -q ^ (d₃ - d₂) := by
    rw [div_neg, ← zpow_sub₀ hq0]
  have hd13 : (-q ^ d₁) / q ^ d₃ = -q ^ (d₁ - d₃) := by
    rw [neg_div, ← zpow_sub₀ hq0]
  have hd23 : (-q ^ d₂) / q ^ d₃ = -q ^ (d₂ - d₃) := by
    rw [neg_div, ← zpow_sub₀ hq0]
  rwa [hd21, hd31, hd12, hd32, hd13, hd23] at hmc

end PosHelpers

/-! ### Section 2: Lemma 3.3 Positive-Denominator Identities (`\eqref{411}`–`\eqref{41010}`) -/

section Lemma33Pos

/-- **Lemma 3.3 `\eqref{411}`** (`main.tex` lines 663–669): positive-denominator identity for
$a = 1$ in `rankMod4PlusFullFamily`. -/
theorem lemma_3_3_pos_eq_411 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (rankMod4PlusFullFamily 1 q).hsum =
      -(jSeries 1 q / jSeries 16 q) * (bilatMod16SqFamily (-1 : K) (-1) 72 53 22 q).hsum +
        qBracket (q ^ 4) (q ^ 16) * qBracket (-q ^ 6) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-1) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16) * qBracket (q ^ 6) (q ^ 16)) *
          (Xlam (-q ^ 12) (q ^ 16) + Xlam (q ^ 22) (q ^ 16) - 1 / 2) +
        q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16)) *
          (Xlam (-q ^ 12) (q ^ 16) - Xlam (q ^ 22) (q ^ 16)) := by
  obtain ⟨h2q, _, hbq4, hbq6, hbm1, hbm2, hbm4, hbm6, hbm8⟩ := pos_nonzeros h2 hq0 hq
  have hsplit := rankMod4PlusFullFamily_mod4_split 1 hq hq0
  norm_num only at hsplit
  set S0 := (bilatMod16SqFamily (1 : K) 1 6 0 0 q).hsum
  set S1 := (bilatMod16SqFamily (1 : K) 1 18 3 4 q).hsum
  set S2 := (bilatMod16SqFamily (1 : K) 1 30 9 8 q).hsum
  set S3 := (bilatMod16SqFamily (1 : K) 1 42 18 12 q).hsum
  set B := (bilatMod16SqFamily (-1 : K) (-1) 72 53 22 q).hsum
  have hA := mao_chan0_neg_neg_pos h2 hq0 hq 0 12 22 (by decide) (by decide)
  norm_num only at hA
  simp only [zpow_ofNat, pow_zero] at hA
  rw [Xlam_neg_one h2 (pow_ne_zero 16 hq0) (q16_pos hq0 hq),
    qBracket_neg_symm hq0 12 4, qBracket_pos_add16 hq0 hq 22 6,
    qBracket_pos_symm hq0 12 4, qBracket_neg_add16 hq0 hq 22 6,
    qBracket_pos_inv hq0 hq (-12) 12, qBracket_pos_symm hq0 12 4,
    qBracket_neg_symm hq0 10 6, qBracket_neg_inv hq0 hq (-22) 22,
    qBracket_neg_add16 hq0 hq 22 6, qBracket_neg_inv hq0 hq (-10) 10,
    qBracket_neg_symm hq0 10 6,
    bilat_b0_sub_nat (1 : K) 1 42 12 18 12 6 (by norm_num) hq hq0 one_ne_zero,
    bilat_b0_sub_nat (-1 : K) (-1) 72 22 53 22 31 (by norm_num) hq hq0 (by norm_num)] at hA
  have hS03 : S0 - S3 =
      qBracket (q ^ 4) (q ^ 16) * qBracket (-q ^ 6) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-1) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16) * qBracket (q ^ 6) (q ^ 16)) *
          (Xlam (-q ^ 12) (q ^ 16) + Xlam (q ^ 22) (q ^ 16) - 1 / 2) +
        q * qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16) * B := by
    change _ = _ at hA
    field_simp [hq0, h2q, hbq4, hbq6, hbm1, hbm4, hbm6] at hA ⊢
    linear_combination hA
  have hB := mao_chan0_neg_neg_pos h2 hq0 hq 4 8 22 (by decide) (by decide)
  norm_num only at hB
  simp only [zpow_ofNat] at hB
  rw [xlam_neg_q8 hq0 hq, xlam_neg_q4 h2 hq0 hq,
    qBracket_pos_add16 hq0 hq 22 6, qBracket_neg_add16 hq0 hq 18 2,
    qBracket_pos_inv hq0 hq (-4) 4, qBracket_neg_symm hq0 14 2,
    qBracket_neg_inv hq0 hq (-18) 18, qBracket_neg_add16 hq0 hq 18 2,
    qBracket_neg_inv hq0 hq (-14) 14, qBracket_neg_symm hq0 14 2,
    bilat_b0_add_nat (1 : K) 1 18 4 3 4 1 (by norm_num) hq hq0 one_ne_zero,
    bilat_b0_sub_nat (1 : K) 1 30 8 9 8 1 (by norm_num) hq hq0 one_ne_zero,
    bilat_b0_sub_nat (-1 : K) (-1) 72 22 53 22 31 (by norm_num) hq hq0 (by norm_num)] at hB
  have hS12 : S1 - S2 =
      -(q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16) *
            qBracket (-q ^ 4) (q ^ 16)) *
          (Xlam (-q ^ 12) (q ^ 16) - Xlam (q ^ 22) (q ^ 16))) +
        qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16) * B := by
    change _ = _ at hB
    field_simp [hq0, hbq4, hbq6, hbm2, hbm4, hbm8] at hB ⊢
    linear_combination hB
  rw [hsplit, pos_combine h2 hq0 hq (S := S0 - S1 + S2 - S3) (by ring) hS03 hS12]
  ring

/-- **Lemma 3.3 `\eqref{422}`** (`main.tex` lines 671–677): positive-denominator identity for
$a = 2$ in `rankMod4PlusFullFamily`. -/
theorem lemma_3_3_pos_eq_422 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (rankMod4PlusFullFamily 2 q).hsum =
      (jSeries 1 q / jSeries 16 q) * (bilatMod16SqFamily (-1 : K) (-1) 40 15 10 q).hsum +
        qBracket (q ^ 4) (q ^ 16) * qBracket (-q ^ 6) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-1) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16)) *
          (3 / 2 - Xlam (-q ^ 12) (q ^ 16) - Xlam (q ^ 22) (q ^ 16)) -
        q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16)) *
          (Xlam (-q ^ 12) (q ^ 16) - Xlam (q ^ 22) (q ^ 16) + 1) := by
  obtain ⟨h2q, _, hbq4, hbq6, hbm1, hbm2, hbm4, hbm6, hbm8⟩ := pos_nonzeros h2 hq0 hq
  have hsplit := rankMod4PlusFullFamily_mod4_split 2 hq hq0
  norm_num only at hsplit
  set S0 := (bilatMod16SqFamily (1 : K) 1 10 0 0 q).hsum
  set S1 := (bilatMod16SqFamily (1 : K) 1 22 4 4 q).hsum
  set S2 := (bilatMod16SqFamily (1 : K) 1 34 11 8 q).hsum
  set S3 := (bilatMod16SqFamily (1 : K) 1 46 21 12 q).hsum
  set B := (bilatMod16SqFamily (-1 : K) (-1) 40 15 10 q).hsum
  have hA := mao_chan0_neg_neg_pos h2 hq0 hq 0 20 10 (by decide) (by decide)
  norm_num only at hA
  simp only [zpow_ofNat, pow_zero] at hA
  have hS1_shift : (bilatMod16SqFamily (1 : K) 1 70 20 20 q).hsum = (q ^ 30)⁻¹ * S1 := by
    rw [bilat_shift_one 1 70 20 20 (-1) hq hq0]
    norm_num only
    exact bilat_b0_sub_nat (1 : K) 1 22 (-26) 4 4 30 (by norm_num) hq hq0 one_ne_zero
  rw [Xlam_neg_one h2 (pow_ne_zero 16 hq0) (q16_pos hq0 hq), xlam_neg_q20 h2 hq0 hq,
    xlam_q10 hq0 hq, qBracket_neg_add16 hq0 hq 20 4, qBracket_pos_symm hq0 10 6,
    qBracket_pos_add16 hq0 hq 20 4, qBracket_neg_symm hq0 10 6,
    qBracket_pos_inv hq0 hq (-20) 20, qBracket_pos_add16 hq0 hq 20 4,
    qBracket_neg_inv hq0 hq (-10) 10, qBracket_neg_symm hq0 10 6,
    hS1_shift,
    bilat_b0_sub_nat (-1 : K) (-1) 40 10 15 10 5 (by norm_num) hq hq0 (by norm_num)] at hA
  have hS01 : S0 - S1 =
      qBracket (q ^ 4) (q ^ 16) * qBracket (-q ^ 6) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-1) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16)) *
          (3 / 2 - Xlam (-q ^ 12) (q ^ 16) - Xlam (q ^ 22) (q ^ 16)) -
        q * qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16) * B := by
    change _ = _ at hA
    field_simp [hq0, h2q, hbq4, hbq6, hbm1, hbm4, hbm6] at hA ⊢
    linear_combination -hA
  have hB := mao_chan0_neg_neg_pos h2 hq0 hq 12 8 10 (by decide) (by decide)
  norm_num only at hB
  simp only [zpow_ofNat] at hB
  rw [xlam_neg_q8 hq0 hq, xlam_q10 hq0 hq, qBracket_neg_symm hq0 12 4,
    qBracket_pos_symm hq0 10 6, qBracket_pos_inv hq0 hq (-4) 4,
    qBracket_neg_inv hq0 hq (-2) 2,
    bilat_b0_sub_nat (1 : K) 1 46 12 21 12 9 (by norm_num) hq hq0 one_ne_zero,
    bilat_b0_sub_nat (1 : K) 1 34 8 11 8 3 (by norm_num) hq hq0 one_ne_zero,
    bilat_b0_sub_nat (-1 : K) (-1) 40 10 15 10 5 (by norm_num) hq hq0 (by norm_num)] at hB
  have hS32 : S3 - S2 =
      q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16) *
            qBracket (-q ^ 4) (q ^ 16)) *
          (Xlam (-q ^ 12) (q ^ 16) - Xlam (q ^ 22) (q ^ 16) + 1) -
        qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16) * B := by
    change _ = _ at hB
    field_simp [hq0, hbq4, hbq6, hbm2, hbm4, hbm8] at hB ⊢
    linear_combination -hB
  have hB_eq := pos_j1_coeff h2 hq0 hq
  rw [hsplit]
  change S0 - S1 + S2 - S3 = _
  rw [show S0 - S1 + S2 - S3 = (S0 - S1) - (S3 - S2) by ring, hS01, hS32]
  linear_combination -B * hB_eq

/-- **Lemma 3.3 `\eqref{499}`** (`main.tex` lines 679–685): positive-denominator identity for
$a = 9$ in `rankMod4PlusFullFamily`. -/
theorem lemma_3_3_pos_eq_499 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (rankMod4PlusFullFamily 9 q).hsum =
      -(jSeries 1 q / jSeries 16 q) *
          (bilatMod16SqFamily (-1 : K) (-1) 8 (-15) (-10) q).hsum +
        qBracket (q ^ 4) (q ^ 16) * qBracket (-q ^ 6) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-1) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16)) *
          (Xlam (-q ^ 12) (q ^ 16) + Xlam (q ^ 22) (q ^ 16) - 5 / 2) -
        q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16)) *
          (-Xlam (-q ^ 12) (q ^ 16) + Xlam (q ^ 22) (q ^ 16) - 2) := by
  obtain ⟨h2q, _, hbq4, hbq6, hbm1, hbm2, hbm4, hbm6, hbm8⟩ := pos_nonzeros h2 hq0 hq
  have hsplit := rankMod4PlusFullFamily_mod4_split 9 hq hq0
  norm_num only at hsplit
  set S0 := (bilatMod16SqFamily (1 : K) 1 38 0 0 q).hsum
  set S1 := (bilatMod16SqFamily (1 : K) 1 50 11 4 q).hsum
  set S2 := (bilatMod16SqFamily (1 : K) 1 62 25 8 q).hsum
  set S3 := (bilatMod16SqFamily (1 : K) 1 74 42 12 q).hsum
  set B := (bilatMod16SqFamily (-1 : K) (-1) 8 (-15) (-10) q).hsum
  have hA := mao_chan0_neg_neg_pos h2 hq0 hq 0 12 (-10) (by decide) (by decide)
  norm_num only at hA
  simp only [zpow_ofNat, pow_zero] at hA
  rw [Xlam_neg_one h2 (pow_ne_zero 16 hq0) (q16_pos hq0 hq), xlam_qm10 hq0 hq,
    qBracket_neg_symm hq0 12 4, qBracket_pos_inv hq0 hq (-10) 10,
    qBracket_pos_symm hq0 10 6, qBracket_pos_symm hq0 12 4,
    qBracket_neg_inv hq0 hq (-10) 10, qBracket_neg_symm hq0 10 6,
    qBracket_pos_inv hq0 hq (-12) 12, qBracket_pos_symm hq0 12 4,
    qBracket_neg_inv hq0 hq (-22) 22, qBracket_neg_add16 hq0 hq 22 6,
    bilat_b0_sub_nat (1 : K) 1 74 12 42 12 30 (by norm_num) hq hq0 one_ne_zero,
    bilat_b0_add_nat (-1 : K) (-1) 8 (-10) (-15) (-10) 5 (by norm_num) hq hq0
      (by norm_num)] at hA
  have hS03 : S0 - S3 =
      qBracket (q ^ 4) (q ^ 16) * qBracket (-q ^ 6) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-1) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16)) *
          (Xlam (-q ^ 12) (q ^ 16) + Xlam (q ^ 22) (q ^ 16) - 5 / 2) +
        q * qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16) * B := by
    change _ = _ at hA
    field_simp [hq0, h2q, hbq4, hbq6, hbm1, hbm4, hbm6] at hA ⊢
    linear_combination hA
  have hB := mao_chan0_neg_neg_pos h2 hq0 hq 4 8 (-10) (by decide) (by decide)
  norm_num only at hB
  simp only [zpow_ofNat] at hB
  rw [xlam_neg_q8 hq0 hq, xlam_neg_q4 h2 hq0 hq, xlam_qm10 hq0 hq,
    qBracket_pos_inv hq0 hq (-10) 10, qBracket_pos_symm hq0 10 6,
    qBracket_neg_inv hq0 hq (-14) 14, qBracket_neg_symm hq0 14 2,
    qBracket_pos_inv hq0 hq (-4) 4, qBracket_neg_inv hq0 hq (-18) 18,
    qBracket_neg_add16 hq0 hq 18 2,
    bilat_b0_sub_nat (1 : K) 1 50 4 11 4 7 (by norm_num) hq hq0 one_ne_zero,
    bilat_b0_sub_nat (1 : K) 1 62 8 25 8 17 (by norm_num) hq hq0 one_ne_zero,
    bilat_b0_add_nat (-1 : K) (-1) 8 (-10) (-15) (-10) 5 (by norm_num) hq hq0
      (by norm_num)] at hB
  have hS12 : S1 - S2 =
      q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16) *
            qBracket (-q ^ 4) (q ^ 16)) *
          (-Xlam (-q ^ 12) (q ^ 16) + Xlam (q ^ 22) (q ^ 16) - 2) +
        qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16) * B := by
    change _ = _ at hB
    field_simp [hq0, hbq4, hbq6, hbm2, hbm4, hbm8] at hB ⊢
    linear_combination hB
  exact pos_combine h2 hq0 hq (by rw [hsplit]; ring) hS03 hS12

/-- **Lemma 3.3 `\eqref{41010}`** (`main.tex` lines 687–700): positive-denominator identity for
$a = 10$ in `rankMod4PlusFullFamily`. -/
theorem lemma_3_3_pos_eq_41010 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    (rankMod4PlusFullFamily 10 q).hsum =
      -(jSeries 1 q / jSeries 16 q) *
          (bilatMod16SqFamily (-1 : K) (-1) 24 (-13) (-6) q).hsum -
        qBracket (q ^ 4) (q ^ 16) * qBracket (-q ^ 6) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-1) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16)) *
          (Xlam (-q ^ 12) (q ^ 16) + Xlam (q ^ 22) (q ^ 16) + 1 / 2) -
        q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16)) *
          (Xlam (-q ^ 12) (q ^ 16) - Xlam (q ^ 22) (q ^ 16) - 1) := by
  obtain ⟨h2q, _, hbq4, hbq6, hbm1, hbm2, hbm4, hbm6, hbm8⟩ := pos_nonzeros h2 hq0 hq
  have hsplit := rankMod4PlusFullFamily_mod4_split 10 hq hq0
  norm_num only at hsplit
  set S0 := (bilatMod16SqFamily (1 : K) 1 42 0 0 q).hsum
  set S1 := (bilatMod16SqFamily (1 : K) 1 54 12 4 q).hsum
  set S2 := (bilatMod16SqFamily (1 : K) 1 66 27 8 q).hsum
  set S3 := (bilatMod16SqFamily (1 : K) 1 78 45 12 q).hsum
  set B := (bilatMod16SqFamily (-1 : K) (-1) 24 (-13) (-6) q).hsum
  have hA := mao_chan0_neg_neg_pos h2 hq0 hq 0 4 (-6) (by decide) (by decide)
  norm_num only at hA
  simp only [zpow_ofNat, pow_zero] at hA
  rw [Xlam_neg_one h2 (pow_ne_zero 16 hq0) (q16_pos hq0 hq), xlam_neg_q4 h2 hq0 hq,
    xlam_qm6 hq0 hq, qBracket_pos_inv hq0 hq (-6) 6, qBracket_neg_inv hq0 hq (-6) 6,
    qBracket_pos_inv hq0 hq (-4) 4, qBracket_neg_inv hq0 hq (-10) 10,
    qBracket_neg_symm hq0 10 6,
    bilat_b0_sub_nat (1 : K) 1 54 4 12 4 8 (by norm_num) hq hq0 one_ne_zero,
    bilat_b0_add_nat (-1 : K) (-1) 24 (-6) (-13) (-6) 7 (by norm_num) hq hq0
      (by norm_num)] at hA
  have hS01 : S0 - S1 =
      -(qBracket (q ^ 4) (q ^ 16) * qBracket (-q ^ 6) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-1) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16)) *
          (Xlam (-q ^ 12) (q ^ 16) + Xlam (q ^ 22) (q ^ 16) + 1 / 2)) +
        q * qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16) * B := by
    change _ = _ at hA
    field_simp [hq0, h2q, hbq4, hbq6, hbm1, hbm4, hbm6] at hA ⊢
    linear_combination hA
  have hB := mao_chan0_neg_neg_pos h2 hq0 hq (-4) 8 (-6) (by decide) (by decide)
  norm_num only at hB
  simp only [zpow_ofNat] at hB
  have hS3_shift : (bilatMod16SqFamily (1 : K) 1 30 (-4) (-4) q).hsum = q ^ 5 * S3 := by
    rw [bilat_shift_one 1 30 (-4) (-4) 1 hq hq0]
    norm_num only
    exact bilat_b0_add_nat (1 : K) 1 78 50 45 12 5 (by norm_num) hq hq0 one_ne_zero
  rw [xlam_neg_qm4 h2 hq0 hq, xlam_neg_q8 hq0 hq, xlam_qm6 hq0 hq,
    qBracket_neg_inv hq0 hq (-4) 4, qBracket_pos_inv hq0 hq (-6) 6,
    qBracket_neg_inv hq0 hq (-2) 2, qBracket_pos_inv hq0 hq (-12) 12,
    qBracket_pos_symm hq0 12 4, qBracket_neg_inv hq0 hq (-14) 14, qBracket_neg_symm hq0 14 2,
    hS3_shift,
    bilat_b0_sub_nat (1 : K) 1 66 8 27 8 19 (by norm_num) hq hq0 one_ne_zero,
    bilat_b0_add_nat (-1 : K) (-1) 24 (-6) (-13) (-6) 7 (by norm_num) hq hq0
      (by norm_num)] at hB
  have hS32 : S3 - S2 =
      q ^ 3 * qBracket (-q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16) *
            qBracket (-q ^ 4) (q ^ 16)) *
          (Xlam (-q ^ 12) (q ^ 16) - Xlam (q ^ 22) (q ^ 16) - 1) +
        qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16) * B := by
    change _ = _ at hB
    field_simp [hq0, hbq4, hbq6, hbm2, hbm4, hbm8] at hB ⊢
    linear_combination hB
  rw [hsplit, pos_combine h2 hq0 hq (S := S0 - S1 + S2 - S3) (by ring) hS01 hS32]
  ring

end Lemma33Pos

end Papers.arxiv_2307_09853
