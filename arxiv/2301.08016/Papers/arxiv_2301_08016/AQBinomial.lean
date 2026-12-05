module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhatnagar, Archna Kumari, Michael J.
   Schlosser, "A weighted extension of Fibonacci numbers", arXiv:2301.08016 (v1),
   https://arxiv.org/abs/2301.08016. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2301_08016.Defs
public import Papers.arxiv_2301_08016.EllipticWeights
public import Papers.arxiv_2301_08016.FaultAndBinomial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# $(a; q)$-Binomial Factorization

Formalization of Section 3 Remark 4 (`\eqref{qbin-aq}`, lines 484--491) of
Bhatnagar--Kumari--Schlosser, *A weighted extension of Fibonacci numbers* (`arXiv:2301.08016v1`),
together with a joint non-vacuity witness on `ℂ`. All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2301_08016.weightedQBinom_aqWeight`: factorization of `weightedQBinom` in the
  $(a; q)$-weight specialization (`\eqref{qbin-aq}`).
- `Papers.arxiv_2301_08016.exists_qbin_aq_witness`: joint non-vacuity witness for
  `weightedQBinom_aqWeight` on `ℂ`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2301.08016v1`):
  - Section 3, Remark 4 (`\eqref{qbin-aq}`, lines 484--491): `weightedQBinom_aqWeight`.
-/

public section

namespace Papers.arxiv_2301_08016

/-! ### Section 3 Remark 4: $(a; q)$-Specialization of Weighted $q$-Binomials -/

section AQBinomial

private lemma one_sub_mul_zpow_ne_zero {a q : ℂ} (hq : q ≠ 0) {t : ℤ} (h : a ≠ q ^ (-t)) :
    1 - a * q ^ t ≠ 0 := by
  intro h0
  apply h
  have hmul : a * q ^ t = 1 := (sub_eq_zero.mp h0).symm
  have hqt : q ^ t ≠ 0 := zpow_ne_zero t hq
  calc
    a = (a * q ^ t) * (q ^ t)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hqt, mul_one]
    _ = (q ^ t)⁻¹ := by rw [hmul, one_mul]
    _ = q ^ (-t) := (zpow_neg q t).symm

private lemma one_sub_zpow_div_ne_zero {a q : ℂ} (ha : a ≠ 0) {t : ℤ} (h : a ≠ q ^ t) :
    1 - q ^ t / a ≠ 0 := by
  intro h0
  apply h
  have hdiv : q ^ t / a = 1 := (sub_eq_zero.mp h0).symm
  exact ((div_eq_one_iff_eq ha).mp hdiv).symm

private lemma aqWeight_ne_zero {a q : ℂ} (hq : q ≠ 0) {m : ℕ}
    (hm1 : a ≠ q ^ (-1 : ℤ)) (hm2 : a ≠ q ^ (-2 : ℤ))
    (hm3 : a ≠ q ^ ((m : ℤ) - 1)) (hm4 : a ≠ q ^ ((m : ℤ) - 2)) :
    aqWeight a q m ≠ 0 := by
  rw [aqWeight_def]
  have hnum1 : 1 - a * q ≠ 0 := by
    simpa [zpow_one] using one_sub_mul_zpow_ne_zero hq (t := 1) hm1
  have hnum2 : 1 - a * q ^ 2 ≠ 0 := by
    simpa [zpow_ofNat] using one_sub_mul_zpow_ne_zero hq (t := 2) hm2
  have hden1 : 1 - a * q ^ (1 - (m : ℤ)) ≠ 0 :=
    one_sub_mul_zpow_ne_zero hq (by simpa [neg_sub] using hm3)
  have hden2 : 1 - a * q ^ (2 - (m : ℤ)) ≠ 0 :=
    one_sub_mul_zpow_ne_zero hq (by simpa [neg_sub] using hm4)
  exact mul_ne_zero
    (div_ne_zero (mul_ne_zero hnum1 hnum2) (mul_ne_zero hden1 hden2))
    (zpow_ne_zero (-(m : ℤ)) hq)

private lemma qPochhammer_zpow_div_ne_zero {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (m : ℤ) (r : ℕ) (h : ∀ j : ℕ, j < r → a ≠ q ^ (m + j)) :
    QAnalogue.qPochhammer (q ^ m / a) q r ≠ 0 := by
  rw [QAnalogue.qPochhammer_def, Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  have heq : (q ^ m / a) * q ^ j = q ^ (m + j) / a := by
    rw [div_mul_eq_mul_div, ← zpow_natCast q j, ← zpow_add₀ hq]
  rw [heq]
  exact one_sub_zpow_div_ne_zero ha (h j hj)

private lemma qPochhammer_zpow_succ_right {a q : ℂ} (hq : q ≠ 0) (m : ℤ) (r : ℕ) :
    QAnalogue.qPochhammer (q ^ m / a) q (r + 1) =
      QAnalogue.qPochhammer (q ^ m / a) q r * (1 - q ^ (m + r) / a) := by
  rw [QAnalogue.qPochhammer_succ_right, div_mul_eq_mul_div, ← zpow_natCast q r, ← zpow_add₀ hq]

private lemma qPochhammer_zpow_succ_left {a q : ℂ} (hq : q ≠ 0) (m : ℤ) (r : ℕ) :
    QAnalogue.qPochhammer (q ^ m / a) q (r + 1) =
      (1 - q ^ m / a) * QAnalogue.qPochhammer (q ^ (m + 1) / a) q r := by
  rw [QAnalogue.qPochhammer_succ_left, div_mul_eq_mul_div, ← zpow_add_one₀ hq]

private lemma qPochhammer_pred_eq_left {a q : ℂ} (hq : q ≠ 0) {m r : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) :
    QAnalogue.qPochhammer (q ^ (((m - 1 : ℕ) : ℤ) - 1) / a) q r =
      (1 - q ^ ((m : ℤ) - 2) / a) *
        QAnalogue.qPochhammer (q ^ ((m : ℤ) - 1) / a) q (r - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hm1 : (((m - 1 : ℕ) : ℤ) - 1) = (m : ℤ) - 2 := by omega
  have hm2 : ((m : ℤ) - 2) + 1 = (m : ℤ) - 1 := by ring
  rw [hm1, qPochhammer_zpow_succ_left hq, hm2, Nat.succ_sub_one]

private lemma qPochhammer_diag_rel {a q : ℂ} (hq : q ≠ 0) {m r : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (1 - q ^ ((m : ℤ) - 2) / a) * QAnalogue.qPochhammer (q ^ ((m : ℤ) - 1) / a) q r =
      QAnalogue.qPochhammer (q ^ (((m - 1 : ℕ) : ℤ) - 1) / a) q (r - 1) *
        (1 - q ^ ((m : ℤ) + r - 3) / a) * (1 - q ^ ((m : ℤ) + r - 2) / a) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h1 := qPochhammer_pred_eq_left (a := a) hq hm (Nat.succ_pos r')
  have h2 :
      QAnalogue.qPochhammer (q ^ (((m - 1 : ℕ) : ℤ) - 1) / a) q (r' + 1) =
        QAnalogue.qPochhammer (q ^ (((m - 1 : ℕ) : ℤ) - 1) / a) q r' *
          (1 - q ^ ((m : ℤ) + (r' + 1 : ℕ) - 3) / a) := by
    have hm1 : (((m - 1 : ℕ) : ℤ) - 1) + (r' : ℤ) = (m : ℤ) + (r' + 1 : ℕ) - 3 := by omega
    rw [qPochhammer_zpow_succ_right hq, hm1]
  have h3 :
      QAnalogue.qPochhammer (q ^ ((m : ℤ) - 1) / a) q (r' + 1) =
        QAnalogue.qPochhammer (q ^ ((m : ℤ) - 1) / a) q r' *
          (1 - q ^ ((m : ℤ) + (r' + 1 : ℕ) - 2) / a) := by
    have hm2 : ((m : ℤ) - 1) + (r' : ℤ) = (m : ℤ) + (r' + 1 : ℕ) - 2 := by omega
    rw [qPochhammer_zpow_succ_right hq, hm2]
  rw [Nat.succ_sub_one] at h1 ⊢
  rw [h3, ← mul_assoc, ← h1, h2]

private lemma aqWeight_eq_ratio_form {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    aqWeight a q m =
      ((1 - a * q) * (1 - a * q ^ 2) / a ^ 2) * q ^ ((m : ℤ) - 3) /
        ((1 - q ^ ((m : ℤ) - 1) / a) * (1 - q ^ ((m : ℤ) - 2) / a)) := by
  have hsub1 : 1 - a * q ^ (1 - (m : ℤ)) =
      -a * q ^ (1 - (m : ℤ)) * (1 - q ^ ((m : ℤ) - 1) / a) := by
    have hq1 : q ^ (1 - (m : ℤ)) * q ^ ((m : ℤ) - 1) = 1 := by
      rw [← zpow_add₀ hq, sub_add_sub_cancel, sub_self, zpow_zero]
    rw [mul_sub, mul_one]
    calc
      1 - a * q ^ (1 - (m : ℤ))
          = q ^ (1 - (m : ℤ)) * q ^ ((m : ℤ) - 1) - a * q ^ (1 - (m : ℤ)) := by rw [hq1]
      _ = -a * q ^ (1 - (m : ℤ)) - (-a * q ^ (1 - (m : ℤ)) * (q ^ ((m : ℤ) - 1) / a)) := by
          field_simp [ha]
          ring
  have hsub2 : 1 - a * q ^ (2 - (m : ℤ)) =
      -a * q ^ (2 - (m : ℤ)) * (1 - q ^ ((m : ℤ) - 2) / a) := by
    have hq2 : q ^ (2 - (m : ℤ)) * q ^ ((m : ℤ) - 2) = 1 := by
      rw [← zpow_add₀ hq, sub_add_sub_cancel, sub_self, zpow_zero]
    rw [mul_sub, mul_one]
    calc
      1 - a * q ^ (2 - (m : ℤ))
          = q ^ (2 - (m : ℤ)) * q ^ ((m : ℤ) - 2) - a * q ^ (2 - (m : ℤ)) := by rw [hq2]
      _ = -a * q ^ (2 - (m : ℤ)) - (-a * q ^ (2 - (m : ℤ)) * (q ^ ((m : ℤ) - 2) / a)) := by
          field_simp [ha]
          ring
  have hpowq : q ^ (-(m : ℤ)) / (q ^ (1 - (m : ℤ)) * q ^ (2 - (m : ℤ))) =
      q ^ ((m : ℤ) - 3) := by
    rw [← zpow_add₀ hq, ← zpow_sub₀ hq]
    congr 1
    ring
  rw [aqWeight_def, hsub1, hsub2]
  calc
    (1 - a * q) * (1 - a * q ^ 2) /
          ((-a * q ^ (1 - (m : ℤ)) * (1 - q ^ ((m : ℤ) - 1) / a)) *
            (-a * q ^ (2 - (m : ℤ)) * (1 - q ^ ((m : ℤ) - 2) / a))) *
        q ^ (-(m : ℤ))
      = ((1 - a * q) * (1 - a * q ^ 2) / a ^ 2) *
          (q ^ (-(m : ℤ)) / (q ^ (1 - (m : ℤ)) * q ^ (2 - (m : ℤ)))) /
          ((1 - q ^ ((m : ℤ) - 1) / a) * (1 - q ^ ((m : ℤ) - 2) / a)) := by
        field_simp [ha, zpow_ne_zero (1 - (m : ℤ)) hq, zpow_ne_zero (2 - (m : ℤ)) hq]
    _ = ((1 - a * q) * (1 - a * q ^ 2) / a ^ 2) * q ^ ((m : ℤ) - 3) /
          ((1 - q ^ ((m : ℤ) - 1) / a) * (1 - q ^ ((m : ℤ) - 2) / a)) := by
        rw [hpowq]

private lemma aqWeight_ratio_eq {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hpow : ∀ t : ℤ, -2 ≤ t → t ≤ (n + k : ℤ) - 2 → a ≠ q ^ t) :
    aqWeight a q ((n + k - 1 : ℕ) : ℤ) / aqWeight a q ((2 * k - 1 : ℕ) : ℤ) =
      q ^ (n - k) *
        ((1 - q ^ (2 * (k : ℤ) - 2) / a) * (1 - q ^ (2 * (k : ℤ) - 3) / a)) /
        ((1 - q ^ ((n : ℤ) + k - 2) / a) * (1 - q ^ ((n : ℤ) + k - 3) / a)) := by
  have h1 : 1 - a * q ≠ 0 := by
    simpa [zpow_one] using
      one_sub_mul_zpow_ne_zero hq (t := 1) (hpow (-1) (by omega) (by omega))
  have h2 : 1 - a * q ^ 2 ≠ 0 := by
    simpa [zpow_ofNat] using
      one_sub_mul_zpow_ne_zero hq (t := 2) (hpow (-2) (by omega) (by omega))
  have hd1 : 1 - q ^ ((n : ℤ) + k - 2) / a ≠ 0 :=
    one_sub_zpow_div_ne_zero ha (hpow ((n : ℤ) + k - 2) (by omega) (by omega))
  have hd2 : 1 - q ^ ((n : ℤ) + k - 3) / a ≠ 0 :=
    one_sub_zpow_div_ne_zero ha (hpow ((n : ℤ) + k - 3) (by omega) (by omega))
  have hn1 : 1 - q ^ (2 * (k : ℤ) - 2) / a ≠ 0 :=
    one_sub_zpow_div_ne_zero ha (hpow (2 * (k : ℤ) - 2) (by omega) (by omega))
  have hn2 : 1 - q ^ (2 * (k : ℤ) - 3) / a ≠ 0 :=
    one_sub_zpow_div_ne_zero ha (hpow (2 * (k : ℤ) - 3) (by omega) (by omega))
  have hm1 : ((n + k - 1 : ℕ) : ℤ) = (n : ℤ) + k - 1 := by omega
  have hm2 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
  rw [aqWeight_eq_ratio_form ha hq (n + k - 1), aqWeight_eq_ratio_form ha hq (2 * k - 1),
    hm1, hm2]
  have he1 : (n : ℤ) + k - 1 - 1 = (n : ℤ) + k - 2 := by ring
  have he2 : (n : ℤ) + k - 1 - 2 = (n : ℤ) + k - 3 := by ring
  have he3 : (n : ℤ) + k - 1 - 3 = (n : ℤ) + k - 4 := by ring
  have he4 : 2 * (k : ℤ) - 1 - 1 = 2 * (k : ℤ) - 2 := by ring
  have he5 : 2 * (k : ℤ) - 1 - 2 = 2 * (k : ℤ) - 3 := by ring
  have he6 : 2 * (k : ℤ) - 1 - 3 = 2 * (k : ℤ) - 4 := by ring
  rw [he1, he2, he3, he4, he5, he6]
  have hqpow : q ^ ((n : ℤ) + k - 4) / q ^ (2 * (k : ℤ) - 4) = q ^ (n - k) := by
    rw [← zpow_sub₀ hq, ← zpow_natCast q (n - k)]
    congr 1
    omega
  rw [← hqpow]
  field_simp [ha, h1, h2, hd1, hd2, hn1, hn2,
    zpow_ne_zero ((n : ℤ) + k - 4) hq, zpow_ne_zero (2 * (k : ℤ) - 4) hq]

private lemma one_sub_pow_mul_qBinom {A : Type*} [CommRing A] (q : A) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    (1 - q ^ k) * QAnalogue.qBinom q (n - 1) k =
      (1 - q ^ (n - k)) * QAnalogue.qBinom q (n - 1) (k - 1) := by
  have hn2 : 2 ≤ n := by omega
  let d := n - 2
  let r := k - 1
  have hd : d + 1 = n - 1 := by omega
  have hr : r + 1 = k := by omega
  have hdr : n - 1 - r = n - k := by omega
  have h1 := QAnalogue.qBinom_succ_mul_qInt q d r
  have h2 := QAnalogue.qBinom_mul_qInt_sub q d r
  rw [hd, hr] at h1
  rw [hd, hdr] at h2
  have hqint : QAnalogue.qBinom q (n - 1) k * QAnalogue.qInt q k =
      QAnalogue.qBinom q (n - 1) (k - 1) * QAnalogue.qInt q (n - k) := h1.trans h2.symm
  have hmul := congrArg ((1 - q) * ·) hqint
  calc
    (1 - q ^ k) * QAnalogue.qBinom q (n - 1) k
        = ((1 - q) * QAnalogue.qInt q k) * QAnalogue.qBinom q (n - 1) k := by
          rw [QAnalogue.one_sub_mul_qInt]
    _ = (1 - q) * (QAnalogue.qBinom q (n - 1) k * QAnalogue.qInt q k) := by ring
    _ = (1 - q) * (QAnalogue.qBinom q (n - 1) (k - 1) * QAnalogue.qInt q (n - k)) := hmul
    _ = ((1 - q) * QAnalogue.qInt q (n - k)) * QAnalogue.qBinom q (n - 1) (k - 1) := by ring
    _ = (1 - q ^ (n - k)) * QAnalogue.qBinom q (n - 1) (k - 1) := by
          rw [QAnalogue.one_sub_mul_qInt]

/-- In the $(a; q)$-weight specialization, the normalized weighted $q$-binomial coefficient factors
as
$$\begin{bmatrix} n \\ k \end{bmatrix}_{a;q} =
  \frac{(q^{k-1}/a; q)_k}{(q^{n-1}/a; q)_k} \begin{bmatrix} n \\ k \end{bmatrix}_q.$$ -/
theorem weightedQBinom_aqWeight {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (n k : ℕ)
    (hpow : ∀ t : ℤ, -2 ≤ t → t ≤ (n + k : ℤ) - 2 → a ≠ q ^ t) :
    weightedQBinom (fun m : ℕ ↦ aqWeight a q m) n k =
      (QAnalogue.qPochhammer (q ^ ((k : ℤ) - 1) / a) q k /
        QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q k) *
        QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [weightedQBinom_eq_zero_of_lt _ (Nat.succ_pos k),
        QAnalogue.qBinom_eq_zero_of_lt q (Nat.succ_pos k), mul_zero]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_trichotomy (k + 1) (n + 1) with hlt | heq | hgt
      · have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
        have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
        have hodd : ∀ j < k + 1, aqWeight a q (2 * j + 1) ≠ 0 := fun j hj ↦
          aqWeight_ne_zero hq
            (hpow (-1) (by omega) (by omega))
            (hpow (-2) (by omega) (by omega))
            (hpow (((2 * j + 1 : ℕ) : ℤ) - 1) (by omega) (by omega))
            (hpow (((2 * j + 1 : ℕ) : ℤ) - 2) (by omega) (by omega))
        have hrec := weightedQBinom_succ_succ (fun m : ℕ ↦ aqWeight a q m) hn1 hk1 hodd
        simp only [Nat.succ_sub_one] at hrec
        have ih1 := ih k (fun t ht1 ht2 ↦ hpow t ht1 (by omega))
        have ih2 := ih (k + 1) (fun t ht1 ht2 ↦ hpow t ht1 (by omega))
        have hqbin :
            QAnalogue.qBinom q (n + 1) (k + 1) =
              QAnalogue.qBinom q n (k + 1) +
                q ^ (n - k) * QAnalogue.qBinom q n k := by
          simpa [Nat.succ_sub_one] using QAnalogue.qBinom_succ_succ' q n k
        have hqb_rel :
            (1 - q ^ (k + 1)) * QAnalogue.qBinom q n (k + 1) =
              (1 - q ^ (n - k)) * QAnalogue.qBinom q n k := by
          simpa using one_sub_pow_mul_qBinom q hk1 hlt
        have hrat := aqWeight_ratio_eq ha hq hk1 hlt.le hpow
        have hPk := qPochhammer_diag_rel (a := a) hq hk1 hk1
        have hPn := qPochhammer_diag_rel (a := a) hq hn1 hk1
        have hPn' := qPochhammer_pred_eq_left (a := a) hq hn1 hk1
        have hPn_link :
            QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q (k + 1) *
                (1 - q ^ ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) / a) =
              (1 - q ^ ((n + 1 : ℕ) - 2 : ℤ) / a) *
                QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) := by
          have hm1 : (((n + 1 - 1 : ℕ) : ℤ) - 1) = (n : ℤ) - 1 := by omega
          have hm2 : ((n + 1 : ℕ) - 1 : ℤ) + (k : ℤ) = (n + 1 : ℕ) + (k + 1 : ℕ) - 2 := by
            omega
          rw [← hm1, hPn', Nat.succ_sub_one, mul_assoc]
          congr 1
          rw [← hm2, qPochhammer_zpow_succ_right hq]
        have hy1_ne : QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q k ≠ 0 :=
          qPochhammer_zpow_div_ne_zero ha hq _ _ fun j hj ↦
            hpow _ (by omega) (by omega)
        have hy2_ne : QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q (k + 1) ≠ 0 :=
          qPochhammer_zpow_div_ne_zero ha hq _ _ fun j hj ↦
            hpow _ (by omega) (by omega)
        have hy3_ne : QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) ≠ 0 :=
          qPochhammer_zpow_div_ne_zero ha hq _ _ fun j hj ↦
            hpow _ (by omega) (by omega)
        have hcn_ne : 1 - q ^ ((n + 1 : ℕ) - 2 : ℤ) / a ≠ 0 :=
          one_sub_zpow_div_ne_zero ha (hpow _ (by omega) (by omega))
        have hcnk1_ne : 1 - q ^ ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) / a ≠ 0 :=
          one_sub_zpow_div_ne_zero ha (hpow _ (by omega) (by omega))
        have hcnk2_ne : 1 - q ^ ((n + 1 : ℕ) + (k + 1 : ℕ) - 3 : ℤ) / a ≠ 0 :=
          one_sub_zpow_div_ne_zero ha (hpow _ (by omega) (by omega))
        let f : ℤ → ℂ := fun t ↦ 1 - q ^ t / a
        have hterm1 :
            (aqWeight a q ((n + 1 + (k + 1) - 1 : ℕ) : ℤ) /
                aqWeight a q ((2 * (k + 1) - 1 : ℕ) : ℤ)) *
                (QAnalogue.qPochhammer (q ^ ((k : ℤ) - 1) / a) q k /
                  QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q k) =
              (QAnalogue.qPochhammer (q ^ ((k + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) /
                  QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1)) *
                q ^ (n - k) *
                (f ((k + 1 : ℕ) - 2 : ℤ) / f ((n + 1 : ℕ) - 2 : ℤ)) := by
          have hratf :
              aqWeight a q ((n + 1 + (k + 1) - 1 : ℕ) : ℤ) /
                  aqWeight a q ((2 * (k + 1) - 1 : ℕ) : ℤ) =
                q ^ (n - k) *
                  (f (2 * ((k + 1 : ℕ) : ℤ) - 2) * f (2 * ((k + 1 : ℕ) : ℤ) - 3)) /
                  (f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) *
                    f ((n + 1 : ℕ) + (k + 1 : ℕ) - 3 : ℤ)) := by
            simpa [f, Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_one] using hrat
          have hPkf :
              f ((k + 1 : ℕ) - 2 : ℤ) *
                  QAnalogue.qPochhammer (q ^ ((k + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) =
                QAnalogue.qPochhammer (q ^ ((k : ℤ) - 1) / a) q k *
                  f (2 * ((k + 1 : ℕ) : ℤ) - 3) * f (2 * ((k + 1 : ℕ) : ℤ) - 2) := by
            simpa [f, Nat.succ_sub_one, two_mul] using hPk
          have hPnf :
              f ((n + 1 : ℕ) - 2 : ℤ) *
                  QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) =
                QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q k *
                  f ((n + 1 : ℕ) + (k + 1 : ℕ) - 3 : ℤ) *
                  f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) := by
            simpa [f, Nat.succ_sub_one] using hPn
          have hcn_ne' : f ((n + 1 : ℕ) - 2 : ℤ) ≠ 0 := hcn_ne
          have hcnk1_ne' : f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) ≠ 0 := hcnk1_ne
          have hcnk2_ne' : f ((n + 1 : ℕ) + (k + 1 : ℕ) - 3 : ℤ) ≠ 0 := hcnk2_ne
          have hratio_q :
              (f (2 * ((k + 1 : ℕ) : ℤ) - 2) * f (2 * ((k + 1 : ℕ) : ℤ) - 3)) /
                  (f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) *
                    f ((n + 1 : ℕ) + (k + 1 : ℕ) - 3 : ℤ)) *
                  (QAnalogue.qPochhammer (q ^ ((k : ℤ) - 1) / a) q k /
                    QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q k) =
                (QAnalogue.qPochhammer (q ^ ((k + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) /
                    QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1)) *
                  (f ((k + 1 : ℕ) - 2 : ℤ) / f ((n + 1 : ℕ) - 2 : ℤ)) := by
            field_simp [hy1_ne, hy3_ne, hcn_ne', hcnk1_ne', hcnk2_ne']
            calc
              f (2 * ((k + 1 : ℕ) : ℤ) - 2) * f (2 * ((k + 1 : ℕ) : ℤ) - 3) *
                    QAnalogue.qPochhammer (q ^ ((k : ℤ) - 1) / a) q k *
                    QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) *
                    f ((n + 1 : ℕ) - 2 : ℤ)
                = (QAnalogue.qPochhammer (q ^ ((k : ℤ) - 1) / a) q k *
                      f (2 * ((k + 1 : ℕ) : ℤ) - 3) * f (2 * ((k + 1 : ℕ) : ℤ) - 2)) *
                    (f ((n + 1 : ℕ) - 2 : ℤ) *
                      QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1)) := by
                    ring
              _ = (f ((k + 1 : ℕ) - 2 : ℤ) *
                      QAnalogue.qPochhammer (q ^ ((k + 1 : ℕ) - 1 : ℤ) / a) q (k + 1)) *
                    (QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q k *
                      f ((n + 1 : ℕ) + (k + 1 : ℕ) - 3 : ℤ) *
                      f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ)) := by rw [← hPkf, hPnf]
              _ = f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) *
                    f ((n + 1 : ℕ) + (k + 1 : ℕ) - 3 : ℤ) *
                    QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q k *
                    QAnalogue.qPochhammer (q ^ ((k + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) *
                    f ((k + 1 : ℕ) - 2 : ℤ) := by ring
          rw [hratf]
          calc
            q ^ (n - k) *
                  (f (2 * ((k + 1 : ℕ) : ℤ) - 2) * f (2 * ((k + 1 : ℕ) : ℤ) - 3)) /
                  (f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) *
                    f ((n + 1 : ℕ) + (k + 1 : ℕ) - 3 : ℤ)) *
                  (QAnalogue.qPochhammer (q ^ ((k : ℤ) - 1) / a) q k /
                    QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q k)
              = q ^ (n - k) *
                  ((f (2 * ((k + 1 : ℕ) : ℤ) - 2) * f (2 * ((k + 1 : ℕ) : ℤ) - 3)) /
                    (f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) *
                      f ((n + 1 : ℕ) + (k + 1 : ℕ) - 3 : ℤ)) *
                    (QAnalogue.qPochhammer (q ^ ((k : ℤ) - 1) / a) q k /
                      QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q k)) := by ring
            _ = q ^ (n - k) *
                  ((QAnalogue.qPochhammer (q ^ ((k + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) /
                      QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1)) *
                    (f ((k + 1 : ℕ) - 2 : ℤ) / f ((n + 1 : ℕ) - 2 : ℤ))) := by
                  rw [hratio_q]
            _ = _ := by ring
        have hterm2 :
            QAnalogue.qPochhammer (q ^ ((k + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) /
                QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q (k + 1) =
              (QAnalogue.qPochhammer (q ^ ((k + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) /
                  QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1)) *
                (f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) / f ((n + 1 : ℕ) - 2 : ℤ)) := by
          have hPn_linkf :
              QAnalogue.qPochhammer (q ^ ((n : ℤ) - 1) / a) q (k + 1) *
                  f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) =
                f ((n + 1 : ℕ) - 2 : ℤ) *
                  QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) := hPn_link
          have hcn_ne' : f ((n + 1 : ℕ) - 2 : ℤ) ≠ 0 := hcn_ne
          field_simp [hy2_ne, hy3_ne, hcn_ne']
          linear_combination
            -QAnalogue.qPochhammer (q ^ ((k + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) * hPn_linkf
        have hc1 : q ^ ((k + 1 : ℕ) - 2 : ℤ) * q ^ (n - k) = q ^ ((n + 1 : ℕ) - 2 : ℤ) := by
          rw [← zpow_natCast q (n - k), ← zpow_add₀ hq]
          congr 1
          omega
        have hc2 : q ^ ((n + 1 : ℕ) - 2 : ℤ) * q ^ (k + 1) =
            q ^ ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) := by
          rw [← zpow_natCast q (k + 1), ← zpow_add₀ hq]
          congr 1
          omega
        have hscalar :
            q ^ (n - k) * (f ((k + 1 : ℕ) - 2 : ℤ) / f ((n + 1 : ℕ) - 2 : ℤ)) *
                  QAnalogue.qBinom q n k +
                (f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) / f ((n + 1 : ℕ) - 2 : ℤ)) *
                  QAnalogue.qBinom q n (k + 1) =
              QAnalogue.qBinom q n (k + 1) + q ^ (n - k) * QAnalogue.qBinom q n k := by
          have hcn_ne' : f ((n + 1 : ℕ) - 2 : ℤ) ≠ 0 := hcn_ne
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hnum :
              q ^ (n - k) * f ((k + 1 : ℕ) - 2 : ℤ) * QAnalogue.qBinom q n k +
                  f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) * QAnalogue.qBinom q n (k + 1) =
                (QAnalogue.qBinom q n (k + 1) + q ^ (n - k) * QAnalogue.qBinom q n k) *
                  f ((n + 1 : ℕ) - 2 : ℤ) := by
            dsimp only [f]
            calc
              q ^ (n - k) * (1 - q ^ ((k + 1 : ℕ) - 2 : ℤ) / a) * QAnalogue.qBinom q n k +
                    (1 - q ^ ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) / a) *
                      QAnalogue.qBinom q n (k + 1)
                = q ^ (n - k) * QAnalogue.qBinom q n k + QAnalogue.qBinom q n (k + 1) -
                    (q ^ ((k + 1 : ℕ) - 2 : ℤ) * q ^ (n - k) / a) * QAnalogue.qBinom q n k -
                    (q ^ ((n + 1 : ℕ) - 2 : ℤ) * q ^ (k + 1) / a) *
                      QAnalogue.qBinom q n (k + 1) := by
                    rw [hc2]
                    ring
              _ = q ^ (n - k) * QAnalogue.qBinom q n k + QAnalogue.qBinom q n (k + 1) -
                    (q ^ ((n + 1 : ℕ) - 2 : ℤ) / a) *
                      (QAnalogue.qBinom q n k + q ^ (k + 1) * QAnalogue.qBinom q n (k + 1)) := by
                    rw [hc1]
                    ring
              _ = (QAnalogue.qBinom q n (k + 1) + q ^ (n - k) * QAnalogue.qBinom q n k) *
                    (1 - q ^ ((n + 1 : ℕ) - 2 : ℤ) / a) +
                    (q ^ ((n + 1 : ℕ) - 2 : ℤ) / a) *
                      ((1 - q ^ (k + 1)) * QAnalogue.qBinom q n (k + 1) -
                        (1 - q ^ (n - k)) * QAnalogue.qBinom q n k) := by ring
              _ = (QAnalogue.qBinom q n (k + 1) + q ^ (n - k) * QAnalogue.qBinom q n k) *
                    (1 - q ^ ((n + 1 : ℕ) - 2 : ℤ) / a) := by
                    rw [hqb_rel, sub_self, mul_zero, add_zero]
          calc
            q ^ (n - k) * (f ((k + 1 : ℕ) - 2 : ℤ) * (f ((n + 1 : ℕ) - 2 : ℤ))⁻¹) *
                  QAnalogue.qBinom q n k +
                f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) * (f ((n + 1 : ℕ) - 2 : ℤ))⁻¹ *
                  QAnalogue.qBinom q n (k + 1)
              = (q ^ (n - k) * f ((k + 1 : ℕ) - 2 : ℤ) * QAnalogue.qBinom q n k +
                    f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) * QAnalogue.qBinom q n (k + 1)) *
                  (f ((n + 1 : ℕ) - 2 : ℤ))⁻¹ := by ring
            _ = (QAnalogue.qBinom q n (k + 1) + q ^ (n - k) * QAnalogue.qBinom q n k) *
                  (f ((n + 1 : ℕ) - 2 : ℤ) * (f ((n + 1 : ℕ) - 2 : ℤ))⁻¹) := by
                  rw [hnum, mul_assoc]
            _ = QAnalogue.qBinom q n (k + 1) + q ^ (n - k) * QAnalogue.qBinom q n k := by
                  rw [mul_inv_cancel₀ hcn_ne', mul_one]
        rw [hrec, ih1, ih2, hqbin, ← mul_assoc _ (_ / _) _, hterm1, hterm2]
        calc
          QAnalogue.qPochhammer (q ^ ((k + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) /
                QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) *
              q ^ (n - k) *
              (f ((k + 1 : ℕ) - 2 : ℤ) / f ((n + 1 : ℕ) - 2 : ℤ)) *
              QAnalogue.qBinom q n k +
            QAnalogue.qPochhammer (q ^ ((k + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) /
              QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) *
              (f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) / f ((n + 1 : ℕ) - 2 : ℤ)) *
              QAnalogue.qBinom q n (k + 1)
            = (QAnalogue.qPochhammer (q ^ ((k + 1 : ℕ) - 1 : ℤ) / a) q (k + 1) /
                  QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (k + 1)) *
                (q ^ (n - k) *
                    (f ((k + 1 : ℕ) - 2 : ℤ) / f ((n + 1 : ℕ) - 2 : ℤ)) *
                    QAnalogue.qBinom q n k +
                  (f ((n + 1 : ℕ) + (k + 1 : ℕ) - 2 : ℤ) / f ((n + 1 : ℕ) - 2 : ℤ)) *
                    QAnalogue.qBinom q n (k + 1)) := by ring
          _ = _ := by rw [hscalar]
      · rw [heq]
        have hodd : ∀ j < n + 1, aqWeight a q (2 * j + 1) ≠ 0 := fun j hj ↦
          aqWeight_ne_zero hq
            (hpow (-1) (by omega) (by omega))
            (hpow (-2) (by omega) (by omega))
            (hpow (((2 * j + 1 : ℕ) : ℤ) - 1) (by omega) (by omega))
            (hpow (((2 * j + 1 : ℕ) : ℤ) - 2) (by omega) (by omega))
        have hPne : QAnalogue.qPochhammer (q ^ ((n + 1 : ℕ) - 1 : ℤ) / a) q (n + 1) ≠ 0 :=
          qPochhammer_zpow_div_ne_zero ha hq _ _ fun j hj ↦
            hpow _ (by omega) (by omega)
        rw [weightedQBinom_self _ hodd, QAnalogue.qBinom_self, div_self hPne, mul_one]
      · rw [weightedQBinom_eq_zero_of_lt _ hgt, QAnalogue.qBinom_eq_zero_of_lt q hgt, mul_zero]

end AQBinomial

/-! ### Joint Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity witness for `weightedQBinom_aqWeight` at $(a, q) = (1/3, 1/2)$ and
$(n, k) = (3, 2)$ over `ℂ`, verifying all hypotheses hold and the value is nonzero. -/
theorem exists_qbin_aq_witness :
    let a : ℂ := 1 / 3
    let q : ℂ := 1 / 2
    a ≠ 0 ∧ q ≠ 0 ∧
      (∀ t : ℤ, -2 ≤ t → t ≤ ((3 + 2 : ℕ) : ℤ) - 2 → a ≠ q ^ t) ∧
      weightedQBinom (fun m : ℕ ↦ aqWeight a q m) 3 2 ≠ 0 := by
  dsimp only
  have hpow : ∀ t : ℤ, -2 ≤ t → t ≤ ((3 + 2 : ℕ) : ℤ) - 2 → (1 / 3 : ℂ) ≠ (1 / 2 : ℂ) ^ t := by
    intro t ht1 ht2
    interval_cases t <;> norm_num
  have hval := weightedQBinom_aqWeight (a := (1 / 3 : ℂ)) (q := (1 / 2 : ℂ))
    (by norm_num) (by norm_num) 3 2 hpow
  have hne : weightedQBinom (fun m : ℕ ↦ aqWeight (1 / 3 : ℂ) (1 / 2 : ℂ) m) 3 2 ≠ 0 := by
    rw [hval]
    norm_num [QAnalogue.qPochhammer_def, Finset.prod_range_succ, QAnalogue.qBinom_succ_succ]
  exact ⟨by norm_num, by norm_num, hpow, hne⟩

end NonVacuity

end Papers.arxiv_2301_08016
