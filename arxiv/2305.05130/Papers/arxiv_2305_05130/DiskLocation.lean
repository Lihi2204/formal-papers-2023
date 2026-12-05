module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juhoon Chung, "Zero Distribution of
   Generated Taylor Polynomials", arXiv:2305.05130 (v1), https://arxiv.org/abs/2305.05130v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.RootLocation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2305_05130.ComplexAnalysis
public import Papers.arxiv_2305_05130.GeneratedPolynomials

import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Circle and Disk Location of Zeros (Section 4 of `arXiv:2305.05130v1`)

This module formalizes the circle and disk zero-localization theorems of Section 4 (and
Introduction Theorems 1–2) of Juhoon Chung's *Zero Distribution of Generated Taylor
Polynomials* (`arXiv:2305.05130v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `generated_quad_zeros_in_closedBall_of_ac_neg`: for `a c < 0` and `b ≠ 0`, all zeros of
  `Pₘ(z)` lie in `Metric.closedBall 0 (1 / ‖α‖)` (`\ref{c5.0}` / Intro Theorem 1).
* `generated_quad_zeros_outside_ball_of_ac_pos`: for `0 < a c` and `0 < b² - 4 a c`, no zero of
  `Pₘ(z)` lies in `Metric.ball 0 (1 / ‖α‖)` (`\ref{c5.1}`).
* `enestrom_kakeya_annulus`, `enestrom_kakeya_annulus_ratio`: Eneström–Kakeya annulus theorem
  for polynomials with positive real coefficients (`\ref{kakeya}`).
* `generated_quad_zeros_outside_closedBall_of_ac_pos`: for `0 < a c` and `0 < b² - 4 a c`, no
  zero of `Pₘ(z)` lies in `Metric.closedBall 0 (1 / ‖α‖)` where `α` is a smallest-modulus
  root (Intro Theorem 2).
* `generated_quad_zeros_outside_closedBall_larger_root`: for `a, b, c ≠ 0`, `0 < a c`, and
  `0 < b² - 4 a c`, no zero of `Pₘ(z)` lies in `Metric.closedBall 0 (1 / ‖β‖)` where `β` is a
  largest-modulus root (`\ref{c5.2}`).

## Source correspondence

* `Dr.Tran.tex`, lines 540–556 and 2260–2909:
  * Introduction Theorem 1 (lines 540–548) & `\ref{c5.0}` (lines 2290–2298):
    `generated_quad_zeros_in_closedBall_of_ac_neg`.
  * `\ref{c5.1}` (lines 2479–2487): `generated_quad_zeros_outside_ball_of_ac_pos`.
  * `\ref{kakeya}` (lines 2715–2720): `enestrom_kakeya_annulus`, `enestrom_kakeya_annulus_ratio`.
  * Introduction Theorem 2 (lines 549–556): `generated_quad_zeros_outside_closedBall_of_ac_pos`.
  * `\ref{c5.2}` (lines 2723–2731): `generated_quad_zeros_outside_closedBall_larger_root`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_05130

open Filter Finset
open scoped Polynomial Topology

/-! ### 1. Private Algebraic and Normalization Helpers -/

private lemma norm_smallest_root_eq_div {a b c : ℝ} (hac : a * c ≠ 0) {t₁ t₂ : ℝ}
    (hle : |t₁| ≤ |t₂|) (ht₁ : t₁ ≠ 0)
    (hfac : ∀ t : ℂ,
      ((a * c / |a * c| : ℝ) : ℂ) * t ^ 2 +
          ((b / Real.sqrt |a * c| : ℝ) : ℂ) * t + 1 =
        ((a * c / |a * c| : ℝ) : ℂ) * (t - t₁) * (t - t₂))
    {α : ℂ} (hα : (a : ℂ) * α ^ 2 + b * α + c = 0)
    (hα_min : ∀ t : ℂ, (a : ℂ) * t ^ 2 + b * t + c = 0 → ‖α‖ ≤ ‖t‖) :
    0 < ‖α‖ ∧ 1 / ‖α‖ = |Real.sqrt |a * c| / c| * (1 / |t₁|) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hac
  have hc : c ≠ 0 := right_ne_zero_of_mul hac
  have hsqrt_pos : 0 < Real.sqrt |a * c| := Real.sqrt_pos.mpr (abs_pos.mpr hac)
  set r : ℝ := Real.sqrt |a * c| / c
  have hr : r ≠ 0 := div_ne_zero hsqrt_pos.ne' hc
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsq : Real.sqrt |a * c| ^ 2 = |a * c| := Real.sq_sqrt (abs_nonneg _)
  have hcs_r2 : (c : ℝ) * (a * c / |a * c|) * r ^ 2 = a := by
    dsimp [r]
    rw [div_pow, hsq]
    field_simp [hc, abs_ne_zero.mpr hac]
  have hcb_r : (c : ℝ) * (b / Real.sqrt |a * c|) * r = b := by
    dsimp [r]
    field_simp [hc, hsqrt_pos.ne']
  have hfac_orig : ∀ t : ℂ,
      (a : ℂ) * t ^ 2 + b * t + c =
        a * (t - ((t₁ / r : ℝ) : ℂ)) * (t - ((t₂ / r : ℝ) : ℂ)) := by
    intro t
    have h1 := hfac ((r : ℂ) * t)
    have hc1 : (c : ℂ) * ((a * c / |a * c| : ℝ) : ℂ) * (r : ℂ) ^ 2 = (a : ℂ) := by
      exact_mod_cast hcs_r2
    have hc2 : (c : ℂ) * ((b / Real.sqrt |a * c| : ℝ) : ℂ) * (r : ℂ) = (b : ℂ) := by
      exact_mod_cast hcb_r
    have hmul :
        (a : ℂ) * t ^ 2 + b * t + c =
          (c : ℂ) * (((a * c / |a * c| : ℝ) : ℂ) * ((r : ℂ) * t) ^ 2 +
            ((b / Real.sqrt |a * c| : ℝ) : ℂ) * ((r : ℂ) * t) + 1) := by
      calc (a : ℂ) * t ^ 2 + b * t + c
          = ((c : ℂ) * ((a * c / |a * c| : ℝ) : ℂ) * (r : ℂ) ^ 2) * t ^ 2 +
              ((c : ℂ) * ((b / Real.sqrt |a * c| : ℝ) : ℂ) * (r : ℂ)) * t + c := by
            rw [hc1, hc2]
        _ = (c : ℂ) * (((a * c / |a * c| : ℝ) : ℂ) * ((r : ℂ) * t) ^ 2 +
              ((b / Real.sqrt |a * c| : ℝ) : ℂ) * ((r : ℂ) * t) + 1) := by ring
    rw [hmul, h1]
    calc (c : ℂ) * (((a * c / |a * c| : ℝ) : ℂ) * ((r : ℂ) * t - t₁) * ((r : ℂ) * t - t₂))
        = ((c : ℂ) * ((a * c / |a * c| : ℝ) : ℂ) * (r : ℂ) ^ 2) *
            (t - (t₁ : ℂ) / r) * (t - (t₂ : ℂ) / r) := by
          field_simp [hr']
      _ = (a : ℂ) * (t - ((t₁ / r : ℝ) : ℂ)) * (t - ((t₂ / r : ℝ) : ℂ)) := by
          rw [hc1]
          push_cast
          rfl
  have hle_orig : ‖((t₁ / r : ℝ) : ℂ)‖ ≤ ‖((t₂ / r : ℝ) : ℂ)‖ := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_div]
    exact div_le_div_of_nonneg_right hle (abs_nonneg r)
  have hnorm_eq : ‖α‖ = |t₁ / r| :=
    norm_smallest_root_eq ha hfac_orig hle_orig hα hα_min
  have hpos : 0 < ‖α‖ := by
    rw [hnorm_eq, abs_div]
    exact div_pos (abs_pos.mpr ht₁) (abs_pos.mpr hr)
  refine ⟨hpos, ?_⟩
  rw [hnorm_eq, abs_div]
  field_simp [abs_pos.mpr ht₁, abs_pos.mpr hr]

private lemma norm_sub_pow_of_mul_neg {t₁ t₂ : ℝ} (ht : t₁ * t₂ = -1) (hle : |t₁| ≤ |t₂|)
    (m : ℕ) :
    (Even m → |t₂ ^ (m + 1) - t₁ ^ (m + 1)| = |t₂| ^ (m + 1) + |t₁| ^ (m + 1) ∧
      |t₁ ^ (m + 2) - t₂ ^ (m + 2)| = |t₂| ^ (m + 2) - |t₁| ^ (m + 2)) ∧
    (Odd m → |t₂ ^ (m + 1) - t₁ ^ (m + 1)| = |t₂| ^ (m + 1) - |t₁| ^ (m + 1) ∧
      |t₁ ^ (m + 2) - t₂ ^ (m + 2)| = |t₂| ^ (m + 2) + |t₁| ^ (m + 2)) := by
  have hopp : (t₁ < 0 ∧ 0 < t₂) ∨ (0 < t₁ ∧ t₂ < 0) := by
    have hmul_neg : t₁ * t₂ < 0 := by linarith
    rcases mul_neg_iff.mp hmul_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  have abs_odd_opp : ∀ k : ℕ, Odd k → |t₂ ^ k - t₁ ^ k| = |t₂| ^ k + |t₁| ^ k := by
    intro k hk
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ht1_neg : t₁ ^ k < 0 := hk.pow_neg_iff.mpr h1
      have ht2_pos : 0 < t₂ ^ k := pow_pos h2 k
      rw [abs_of_pos (by linarith)]
      have h1pow : t₁ ^ k = -(|t₁| ^ k) := by
        rw [abs_of_neg h1]; simpa using hk.neg_pow (-t₁)
      have h2pow : t₂ ^ k = |t₂| ^ k := by rw [abs_of_pos h2]
      linarith
    · have ht1_pos : 0 < t₁ ^ k := pow_pos h1 k
      have ht2_neg : t₂ ^ k < 0 := hk.pow_neg_iff.mpr h2
      rw [abs_of_neg (by linarith)]
      have h2pow : t₂ ^ k = -(|t₂| ^ k) := by
        rw [abs_of_neg h2]; simpa using hk.neg_pow (-t₂)
      have h1pow : t₁ ^ k = |t₁| ^ k := by rw [abs_of_pos h1]
      linarith
  have abs_even_diff : ∀ k : ℕ, Even k → |t₂ ^ k - t₁ ^ k| = |t₂| ^ k - |t₁| ^ k := by
    intro k hk
    have hpow : |t₁| ^ k ≤ |t₂| ^ k := pow_le_pow_left₀ (abs_nonneg _) hle k
    have h1 : t₁ ^ k = |t₁| ^ k := (hk.pow_abs t₁).symm
    have h2 : t₂ ^ k = |t₂| ^ k := (hk.pow_abs t₂).symm
    rw [h1, h2, abs_of_nonneg (sub_nonneg.mpr hpow)]
  have even_two : Even 2 := ⟨1, rfl⟩
  refine ⟨fun hm ↦ ⟨abs_odd_opp (m + 1) hm.add_one, ?_⟩, fun hm ↦ ⟨?_, ?_⟩⟩
  · rw [abs_sub_comm]
    exact abs_even_diff (m + 2) (hm.add even_two)
  · exact abs_even_diff (m + 1) hm.add_one
  · rw [abs_sub_comm]
    exact abs_odd_opp (m + 2) (hm.add_even even_two)

private lemma abs_sub_eq_add_of_mul_neg {t₁ t₂ : ℝ} (ht : t₁ * t₂ = -1) :
    |t₂ - t₁| = |t₁| + |t₂| := by
  have hmul_neg : t₁ * t₂ < 0 := by linarith
  rcases mul_neg_iff.mp hmul_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_neg (by linarith), abs_of_pos h1, abs_of_neg h2]; ring
  · rw [abs_of_pos (by linarith), abs_of_neg h1, abs_of_pos h2]; ring

private lemma pow_add_lt_of_pos {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) (m : ℕ) :
    x ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) * ε < (x + ε) ^ (m + 2) := by
  induction m with
  | zero =>
    norm_num
    nlinarith [sq_pos_of_pos hε]
  | succ m ih =>
    have hmul : (x + ε) * (x ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) * ε) <
        (x + ε) * (x + ε) ^ (m + 2) := mul_lt_mul_of_pos_left ih (by linarith)
    have hexp : (x + ε) ^ (m + 3) = (x + ε) * (x + ε) ^ (m + 2) := by rw [pow_succ']
    have hrem : 0 < ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) * ε ^ 2 := by positivity
    have hid : x ^ (m + 3) + ((m + 3 : ℕ) : ℝ) * x ^ (m + 2) * ε +
        ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) * ε ^ 2 =
        (x + ε) * (x ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) * ε) := by
      push_cast
      rw [pow_succ x (m + 2), pow_succ x (m + 1)]
      ring
    linarith

private lemma neg_pow_eq_neg_one_mul_pow (x : ℝ) (n : ℕ) : (-x) ^ n = (-1 : ℝ) ^ n * x ^ n := by
  rw [neg_eq_neg_one_mul, mul_pow]

private lemma sub_pow_eq_abs_of_mul_pos {t₁ t₂ : ℝ} (ht : 0 < t₁ * t₂) (hlt : |t₁| < |t₂|)
    (n : ℕ) : |t₂ ^ n - t₁ ^ n| = |t₂| ^ n - |t₁| ^ n := by
  have hle : |t₁| ^ n ≤ |t₂| ^ n := pow_le_pow_left₀ (abs_nonneg _) hlt.le n
  rcases mul_pos_iff.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hlt_r : t₁ ≤ t₂ := by
      rw [abs_of_pos h1, abs_of_pos h2] at hlt
      exact hlt.le
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ h1.le hlt_r n)),
      abs_of_pos h1, abs_of_pos h2]
  · have h1abs : t₁ = -|t₁| := by rw [abs_of_neg h1]; ring
    have h2abs : t₂ = -|t₂| := by rw [abs_of_neg h2]; ring
    conv_lhs =>
      rw [h1abs, h2abs, neg_pow_eq_neg_one_mul_pow |t₂| n, neg_pow_eq_neg_one_mul_pow |t₁| n,
        ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (sub_nonneg.mpr hle)]

private lemma pow_sub_pow_eq_mul_sum (x y : ℝ) (n : ℕ) :
    x ^ (n + 1) - y ^ (n + 1) = (x - y) * ∑ k ∈ Finset.range (n + 1), x ^ (n - k) * y ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (∑ k ∈ Finset.range (n + 1), x ^ (n + 1 - k) * y ^ k) =
        x * ∑ k ∈ Finset.range (n + 1), x ^ (n - k) * y ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']
      ring
    calc x ^ (n + 1 + 1) - y ^ (n + 1 + 1)
        = x * (x ^ (n + 1) - y ^ (n + 1)) + (x - y) * y ^ (n + 1) := by
          rw [pow_succ' x (n + 1), pow_succ' y (n + 1)]
          ring
      _ = x * ((x - y) * ∑ k ∈ Finset.range (n + 1), x ^ (n - k) * y ^ k) +
            (x - y) * y ^ (n + 1) := by rw [ih]
      _ = (x - y) * ∑ k ∈ Finset.range (n + 1), x ^ (n + 1 - k) * y ^ k +
            (x - y) * (x ^ (n + 1 - (n + 1)) * y ^ (n + 1)) := by
          rw [h1, Nat.sub_self, pow_zero, one_mul]
          ring

private lemma sub_pow_add_two_split (x ε : ℝ) (m : ℕ) :
    (x - ε) ^ (m + 2) =
      x ^ (m + 2) - ε * ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) +
        ε ^ 2 * ∑ j ∈ Finset.range (m + 1),
          (-ε) ^ j * x ^ (m - j) * ((m + 2).choose (j + 2) : ℝ) := by
  have hadd := add_pow (-ε) x (m + 2)
  rw [show -ε + x = x - ε by ring] at hadd
  rw [hadd, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have h1 : (-ε) ^ (0 + 1) * x ^ (m + 2 - (0 + 1)) * ((m + 2).choose (0 + 1) : ℝ) =
      -ε * ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) := by
    rw [zero_add, pow_one, Nat.choose_one_right, show m + 2 - 1 = m + 1 by omega]
    ring
  have hsum :
      (∑ j ∈ Finset.range (m + 1),
          (-ε) ^ (j + 1 + 1) * x ^ (m + 2 - (j + 1 + 1)) * ((m + 2).choose (j + 1 + 1) : ℝ)) =
        ε ^ 2 * ∑ j ∈ Finset.range (m + 1),
          (-ε) ^ j * x ^ (m - j) * ((m + 2).choose (j + 2) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show j + 1 + 1 = j + 2 by omega,
      show m + 2 - (j + 2) = m - j by omega, pow_add]
    ring
  rw [h1, hsum]
  ring

private lemma sub_poly_rouche_algebra {m : ℕ} (t1 t2 ε R σ S_err S_geom : ℝ)
    (hR : R = t2 - ε)
    (hσ : σ = ((m + 2 : ℕ) : ℝ) * t2 ^ (m + 1) - S_geom)
    (hfac : t2 ^ (m + 2) - t1 ^ (m + 2) = (t2 - t1) * S_geom)
    (hpow1 : t1 ^ (m + 2) * t2 = t1 ^ (m + 1))
    (hpow2 : t1 * t2 ^ (m + 2) = t2 ^ (m + 1))
    (hsplit : R ^ (m + 2) =
      t2 ^ (m + 2) - ε * ((m + 2 : ℕ) : ℝ) * t2 ^ (m + 1) + ε ^ 2 * S_err) :
    (t2 ^ (m + 2) - t1 ^ (m + 2)) * R - (t2 - t1) * R ^ (m + 2) =
      t2 ^ (m + 1) - t1 ^ (m + 1) + ε * (t2 - t1) * (σ - ε * S_err) := by
  rw [hsplit, hR, hσ]
  linear_combination -ε * hfac - hpow1 + hpow2

private lemma coeff_comp_neg_X (p : ℝ[X]) (k : ℕ) :
    (p.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hf, hg, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp,
      show -Polynomial.X = Polynomial.C (-1 : ℝ) * Polynomial.X by simp, mul_pow,
      ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    rcases eq_or_ne n k with rfl | hnk
    · simp [mul_comm]
    · simp [hnk, Ne.symm]

private lemma isGeneratedBy_normalized_seq (s b' : ℝ) :
    let H := generatedSeq
      (fun t z ↦ 1 / (((s : ℂ) * t ^ 2 + (b' : ℂ) * t + 1) * (1 - t * z)))
    IsGeneratedBy H (fun t z ↦ 1 / (((s : ℂ) * t ^ 2 + (b' : ℂ) * t + 1) * (1 - t * z))) := by
  intro H
  refine isGeneratedBy_generatedSeq fun z ↦ ?_
  have hden : AnalyticAt ℂ
      (fun t : ℂ ↦ ((s : ℂ) * t ^ 2 + (b' : ℂ) * t + 1) * (1 - t * z)) 0 :=
    (((analyticAt_const.mul (analyticAt_id.pow 2)).add
      (analyticAt_const.mul analyticAt_id)).add analyticAt_const).mul
      (analyticAt_const.sub (analyticAt_id.mul analyticAt_const))
  exact analyticAt_const.div hden (by simp)

private lemma eval_normalized_pos {b' : ℝ} {t₁ t₂ : ℝ} (ht_prod : t₁ * t₂ = 1) (ht_ne : t₁ ≠ t₂)
    (hfac : ∀ t : ℂ, ((1 : ℝ) : ℂ) * t ^ 2 + b' * t + 1 = ((1 : ℝ) : ℂ) * (t - t₁) * (t - t₂))
    {H : ℕ → ℂ → ℂ}
    (hH : IsGeneratedBy H (fun t z ↦ 1 / ((((1 : ℝ) : ℂ) * t ^ 2 + b' * t + 1) * (1 - t * z))))
    (m : ℕ) (w : ℂ) :
    H m w = (1 / ((t₂ : ℂ) - t₁)) *
      ∑ k ∈ Finset.range (m + 1), ((t₂ : ℂ) ^ (m + 1 - k) - t₁ ^ (m + 1 - k)) * w ^ k := by
  have hexp := generated_quad_explicit (a := 1) (b := b') (c := 1) (mul_ne_zero one_ne_zero
    one_ne_zero) hfac (fun h ↦ ht_ne (Complex.ofReal_inj.mp h)) hH m w
  have hprod : (t₁ : ℂ) * t₂ = 1 := by exact_mod_cast ht_prod
  have hpow : (t₁ : ℂ) ^ (m + 1) * (t₂ : ℂ) ^ (m + 1) = 1 := by
    rw [← mul_pow, hprod, one_pow]
  rw [hexp]
  have hden : (1 : ℂ) * ((t₂ : ℂ) - t₁) * (t₁ : ℂ) ^ (m + 1) * (t₂ : ℂ) ^ (m + 1) =
      (t₂ : ℂ) - t₁ := by
    calc (1 : ℂ) * ((t₂ : ℂ) - t₁) * (t₁ : ℂ) ^ (m + 1) * (t₂ : ℂ) ^ (m + 1)
        = ((t₂ : ℂ) - t₁) * ((t₁ : ℂ) ^ (m + 1) * (t₂ : ℂ) ^ (m + 1)) := by ring
      _ = (t₂ : ℂ) - t₁ := by rw [hpow, mul_one]
  rw [Complex.ofReal_one, hden]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc ((t₂ : ℂ) ^ (m + 1 - k) - t₁ ^ (m + 1 - k)) * (t₁ : ℂ) ^ k * (t₂ : ℂ) ^ k * w ^ k
      = ((t₂ : ℂ) ^ (m + 1 - k) - t₁ ^ (m + 1 - k)) * (((t₁ : ℂ) * t₂) ^ k) * w ^ k := by
        rw [mul_pow]; ring
    _ = ((t₂ : ℂ) ^ (m + 1 - k) - t₁ ^ (m + 1 - k)) * w ^ k := by
        rw [hprod, one_pow, mul_one]

private lemma ordered_pos_roots_bounds {t₁ t₂ : ℝ} (ht_lt : |t₁| < |t₂|) (ht_prod : t₁ * t₂ = 1) :
    0 < |t₁| ∧ |t₁| < 1 ∧ 1 < |t₂| ∧ |t₁| * |t₂| = 1 := by
  have hmul : |t₁| * |t₂| = 1 := by rw [← abs_mul, ht_prod, abs_one]
  have ht₁_ne : |t₁| ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have ht₁_pos : 0 < |t₁| := lt_of_le_of_ne (abs_nonneg _) ht₁_ne.symm
  have hsq1 : |t₁| ^ 2 < 1 := by
    calc |t₁| ^ 2 = |t₁| * |t₁| := by ring
      _ < |t₁| * |t₂| := mul_lt_mul_of_pos_left ht_lt ht₁_pos
      _ = 1 := hmul
  have ht₁_lt1 : |t₁| < 1 := by nlinarith
  have ht₂_gt1 : 1 < |t₂| := by nlinarith
  exact ⟨ht₁_pos, ht₁_lt1, ht₂_gt1, hmul⟩

/-! ### 2. Closed-Disk Zero Bound for `a * c < 0` -/

private theorem normalized_quad_zeros_in_closedBall_of_ac_neg {b' : ℝ}
    {t₁ t₂ : ℝ} (ht_le : |t₁| ≤ |t₂|) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht_ne : t₁ ≠ t₂)
    (ht_prod : t₁ * t₂ = -1)
    (hfac : ∀ t : ℂ, ((-1 : ℝ) : ℂ) * t ^ 2 + b' * t + 1 = ((-1 : ℝ) : ℂ) * (t - t₁) * (t - t₂))
    {H : ℕ → ℂ → ℂ}
    (hH : IsGeneratedBy H (fun t z ↦ 1 / ((((-1 : ℝ) : ℂ) * t ^ 2 + b' * t + 1) * (1 - t * z))))
    (m : ℕ) (w : ℂ) (hw : H m w = 0) :
    ‖w‖ ≤ 1 / |t₁| := by
  classical
  have ht₁' : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁
  have ht₂' : (t₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₂
  have hdiff_ne : (t₂ : ℂ) - t₁ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ ht_ne (Complex.ofReal_inj.mp h).symm
  let c₂ : ℂ := ((t₂ : ℂ) - t₁) * (t₁ : ℂ) ^ (m + 1) * (t₂ : ℂ) ^ (m + 1)
  have hc₂ : c₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hdiff_ne (pow_ne_zero _ ht₁')) (pow_ne_zero _ ht₂')
  let p : ℂ[X] := Polynomial.C (-c₂) * Polynomial.X ^ (m + 2)
  let q : ℂ[X] :=
    Polynomial.C ((t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1)) +
      Polynomial.C ((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) * Polynomial.X +
      Polynomial.C c₂ * Polynomial.X ^ (m + 2)
  have hp_ne : p ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hc₂))
      (pow_ne_zero _ Polynomial.X_ne_zero)
  have hlow_deg : (Polynomial.C ((t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1)) +
      Polynomial.C ((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_C _ |>.trans_le (by omega))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hq_deg : q.natDegree = m + 2 := by
    have hcoeff_m2 : q.coeff (m + 2) = c₂ := by
      have h0 : (Polynomial.C ((t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1)) +
          Polynomial.C ((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) * Polynomial.X).coeff (m + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hlow_deg.trans_lt (by omega))
      simp only [q, Polynomial.coeff_add, h0, zero_add, Polynomial.coeff_C_mul_X_pow,
        ↓reduceIte]
    have habove : ∀ k > m + 2, q.coeff k = 0 := fun k hk ↦ by
      have h0 : (Polynomial.C ((t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1)) +
          Polynomial.C ((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) * Polynomial.X).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hlow_deg.trans_lt (by omega))
      simp only [q, Polynomial.coeff_add, h0, zero_add, Polynomial.coeff_C_mul_X_pow]
      simp [show k ≠ m + 2 by omega]
    exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr habove) (by rwa [hcoeff_m2])
  have hq_ne : q ≠ 0 := by
    intro h0
    have hc := congrArg (fun r : ℂ[X] ↦ r.coeff (m + 2)) h0
    have h0' : (Polynomial.C ((t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1)) +
        Polynomial.C ((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) * Polynomial.X).coeff (m + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hlow_deg.trans_lt (by omega))
    simp only [q, Polynomial.coeff_add, h0', zero_add, Polynomial.coeff_C_mul_X_pow, ↓reduceIte,
      Polynomial.coeff_zero] at hc
    exact hc₂ hc
  have hqw : q.eval w = 0 := by
    have hmul := generated_quad_mul_denom_eq (a := -1) (b := b') (c := 1)
      (mul_ne_zero (by norm_num) one_ne_zero) hfac (fun h ↦ ht_ne (Complex.ofReal_inj.mp h))
      hH m w
    rw [hw, mul_zero] at hmul
    have hq_eq : q.eval w =
        ((t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1)) + ((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) * w +
          ((t₂ : ℂ) - t₁) * (t₁ : ℂ) ^ (m + 1) * (t₂ : ℂ) ^ (m + 1) * w ^ (m + 2) := by
      simp only [q, c₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
    rw [hq_eq, ← hmul]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set R : ℝ := 1 / |t₁| + ε
  have ht₁_pos : 0 < |t₁| := abs_pos.mpr ht₁
  have hR_pos : 0 < R := add_pos (one_div_pos.mpr ht₁_pos) hε
  have hp_an : AnalyticOnNhd ℂ (fun z ↦ p.eval z) (Metric.closedBall 0 R) :=
    fun z _ ↦ (Polynomial.differentiable p).analyticAt z
  have hq_an : AnalyticOnNhd ℂ (fun z ↦ q.eval z) (Metric.closedBall 0 R) :=
    fun z _ ↦ (Polynomial.differentiable q).analyticAt z
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖p.eval z + q.eval z‖ < ‖p.eval z‖ := by
    intro z hz
    have hzR : ‖z‖ = 1 / |t₁| + ε := by simpa [Metric.mem_sphere, dist_zero_right, R] using hz
    have hsum_eq : p.eval z + q.eval z =
        ((t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1)) + ((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) * z := by
      simp only [p, q, c₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      ring
    have hsum_le : ‖p.eval z + q.eval z‖ ≤
        |t₂ ^ (m + 1) - t₁ ^ (m + 1)| + |t₁ ^ (m + 2) - t₂ ^ (m + 2)| * (1 / |t₁| + ε) := by
      rw [hsum_eq]
      calc ‖((t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1)) + ((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) * z‖
          ≤ ‖(t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1)‖ +
              ‖((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) * z‖ := norm_add_le _ _
        _ = |t₂ ^ (m + 1) - t₁ ^ (m + 1)| + |t₁ ^ (m + 2) - t₂ ^ (m + 2)| * (1 / |t₁| + ε) := by
            rw [norm_mul, hzR]
            norm_cast
    have hbound : ‖p.eval z + q.eval z‖ ≤
        |t₂| ^ (m + 1) + |t₂| ^ (m + 2) / |t₁| +
          (|t₂| ^ (m + 2) + |t₁| * |t₂| ^ (m + 1)) * ε := by
      rcases Nat.even_or_odd m with hm | hm
      · obtain ⟨h1, h2⟩ := (norm_sub_pow_of_mul_neg ht_prod ht_le m).1 hm
        rw [h1, h2] at hsum_le
        have hmul_id : (|t₂| ^ (m + 2) - |t₁| ^ (m + 2)) * (1 / |t₁|) =
            |t₂| ^ (m + 2) / |t₁| - |t₁| ^ (m + 1) := by
          rw [sub_mul, pow_succ' |t₁| (m + 1)]
          field_simp [ht₁_pos.ne']
        have h12 : (|t₂| ^ (m + 2) - |t₁| ^ (m + 2)) * ε ≤
            (|t₂| ^ (m + 2) + |t₁| * |t₂| ^ (m + 1)) * ε := by
          refine mul_le_mul_of_nonneg_right ?_ hε.le
          linarith [pow_nonneg (abs_nonneg t₁) (m + 2),
            mul_nonneg (abs_nonneg t₁) (pow_nonneg (abs_nonneg t₂) (m + 1))]
        have hstep : |t₂| ^ (m + 1) + |t₁| ^ (m + 1) +
              (|t₂| ^ (m + 2) - |t₁| ^ (m + 2)) * (1 / |t₁| + ε) ≤
            |t₂| ^ (m + 1) + |t₂| ^ (m + 2) / |t₁| +
              (|t₂| ^ (m + 2) + |t₁| * |t₂| ^ (m + 1)) * ε := by
          linarith [show |t₂| ^ (m + 1) + |t₁| ^ (m + 1) +
              (|t₂| ^ (m + 2) - |t₁| ^ (m + 2)) * (1 / |t₁| + ε) =
              |t₂| ^ (m + 1) + |t₂| ^ (m + 2) / |t₁| +
              (|t₂| ^ (m + 2) - |t₁| ^ (m + 2)) * ε by
            linear_combination hmul_id]
        exact hsum_le.trans hstep
      · obtain ⟨h1, h2⟩ := (norm_sub_pow_of_mul_neg ht_prod ht_le m).2 hm
        rw [h1, h2] at hsum_le
        have hmul_id : (|t₂| ^ (m + 2) + |t₁| ^ (m + 2)) * (1 / |t₁|) =
            |t₂| ^ (m + 2) / |t₁| + |t₁| ^ (m + 1) := by
          rw [add_mul, pow_succ' |t₁| (m + 1)]
          field_simp [ht₁_pos.ne']
        have hpow_le : |t₁| ^ (m + 2) ≤ |t₁| * |t₂| ^ (m + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) ht_le (m + 1)) (abs_nonneg _)
        have h12 : (|t₂| ^ (m + 2) + |t₁| ^ (m + 2)) * ε ≤
            (|t₂| ^ (m + 2) + |t₁| * |t₂| ^ (m + 1)) * ε :=
          mul_le_mul_of_nonneg_right (by linarith) hε.le
        have hstep : |t₂| ^ (m + 1) - |t₁| ^ (m + 1) +
              (|t₂| ^ (m + 2) + |t₁| ^ (m + 2)) * (1 / |t₁| + ε) ≤
            |t₂| ^ (m + 1) + |t₂| ^ (m + 2) / |t₁| +
              (|t₂| ^ (m + 2) + |t₁| * |t₂| ^ (m + 1)) * ε := by
          linarith [show |t₂| ^ (m + 1) - |t₁| ^ (m + 1) +
              (|t₂| ^ (m + 2) + |t₁| ^ (m + 2)) * (1 / |t₁| + ε) =
              |t₂| ^ (m + 1) + |t₂| ^ (m + 2) / |t₁| +
              (|t₂| ^ (m + 2) + |t₁| ^ (m + 2)) * ε by
            linear_combination hmul_id]
        exact hsum_le.trans hstep
    have hm2_ge : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
    have hstep2 : |t₂| ^ (m + 1) + |t₂| ^ (m + 2) / |t₁| +
          (|t₂| ^ (m + 2) + |t₁| * |t₂| ^ (m + 1)) * ε ≤
        |t₂| ^ (m + 1) + |t₂| ^ (m + 2) / |t₁| +
          (|t₂| ^ (m + 2) + |t₁| * |t₂| ^ (m + 1)) * (((m + 2 : ℕ) : ℝ) * ε) := by
      gcongr
      exact le_mul_of_one_le_left hε.le hm2_ge
    have hfac_eq : |t₂| ^ (m + 1) + |t₂| ^ (m + 2) / |t₁| +
          (|t₂| ^ (m + 2) + |t₁| * |t₂| ^ (m + 1)) * (((m + 2 : ℕ) : ℝ) * ε) =
        |t₁| ^ (m + 1) * |t₂| ^ (m + 1) * (|t₁| + |t₂|) *
          ((1 / |t₁|) ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * (1 / |t₁|) ^ (m + 1) * ε) := by
      rw [pow_succ' |t₂| (m + 1), div_pow, one_pow, div_pow, one_pow, pow_succ |t₁| (m + 1)]
      field_simp [ht₁_pos.ne']
      ring
    have hbin := pow_add_lt_of_pos (one_div_pos.mpr ht₁_pos) hε m
    have ht₂_pos : 0 < |t₂| := abs_pos.mpr ht₂
    have hcoeff_pos : 0 < |t₁| ^ (m + 1) * |t₂| ^ (m + 1) * (|t₁| + |t₂|) := by positivity
    have hlt_pow := mul_lt_mul_of_pos_left hbin hcoeff_pos
    have hp_norm : ‖p.eval z‖ =
        |t₁| ^ (m + 1) * |t₂| ^ (m + 1) * (|t₁| + |t₂|) * (1 / |t₁| + ε) ^ (m + 2) := by
      have hpe : p.eval z = -c₂ * z ^ (m + 2) := by
        simp [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hpe, norm_mul, norm_neg, norm_pow, hzR]
      have hc2_norm : ‖c₂‖ = |t₁| ^ (m + 1) * |t₂| ^ (m + 1) * |t₂ - t₁| := by
        dsimp [c₂]
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        have hsub_n : ‖(t₂ : ℂ) - t₁‖ = |t₂ - t₁| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have h1n : ‖(t₁ : ℂ)‖ = |t₁| := by rw [Complex.norm_real, Real.norm_eq_abs]
        have h2n : ‖(t₂ : ℂ)‖ = |t₂| := by rw [Complex.norm_real, Real.norm_eq_abs]
        rw [hsub_n, h1n, h2n]
        ring
      rw [hc2_norm, abs_sub_eq_add_of_mul_neg ht_prod]
    linarith [hbound, hstep2, hfac_eq, hlt_pow, hp_norm]
  have hcnt := rouche_disk_eq_zero_count hp_an hq_an hsphere
  rw [Polynomial.finsum_analyticOrderNatAt_eval_ball hp_ne 0 R,
    Polynomial.finsum_analyticOrderNatAt_eval_ball hq_ne 0 R] at hcnt
  have hp_roots : p.roots = (m + 2) • ({0} : Multiset ℂ) := by
    dsimp only [p]
    rw [map_neg, neg_mul, Polynomial.roots_neg, Polynomial.roots_C_mul _ hc₂,
      Polynomial.roots_X_pow]
  have hp_card : (p.roots.filter fun z ↦ dist z 0 < R).card = m + 2 := by
    rw [hp_roots]
    have hnsmul : ∀ k : ℕ, ((k • ({0} : Multiset ℂ)).filter fun z ↦ dist z 0 < R).card = k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, Multiset.filter_add, Multiset.card_add, ih]
        simp [Multiset.filter_singleton, hR_pos]
    exact hnsmul (m + 2)
  have hq_roots_card : q.roots.card = m + 2 :=
    (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits q)).trans hq_deg
  have hq_filt_card : (q.roots.filter fun z ↦ dist z 0 < R).card = q.roots.card := by
    rw [← hcnt, hp_card, hq_roots_card]
  have hq_filt : q.roots.filter (fun z ↦ dist z 0 < R) = q.roots :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hq_filt_card.ge
  have hw_mem : w ∈ q.roots := (Polynomial.mem_roots hq_ne).mpr hqw
  rw [← hq_filt] at hw_mem
  simpa [dist_zero_right, R] using (Multiset.mem_filter.mp hw_mem).2

/-- For real `a, b, c` with `a c < 0` and `b ≠ 0`, every complex zero of `Pₘ(z)` generated by
`1 / ((a t² + b t + c)(1 - t z))` lies in `Metric.closedBall (0 : ℂ) (1 / ‖α‖)`, where `α` is a
smallest-modulus root of `a t² + b t + c = 0`. -/
theorem generated_quad_zeros_in_closedBall_of_ac_neg {a b c : ℝ} (hac : a * c < 0) (hb : b ≠ 0)
    {P : ℕ → ℂ → ℂ}
    (hP : IsGeneratedBy P (fun t z ↦ 1 / (((a : ℂ) * t ^ 2 + b * t + c) * (1 - t * z))))
    {α : ℂ} (hα : (a : ℂ) * α ^ 2 + b * α + c = 0)
    (hα_min : ∀ t : ℂ, (a : ℂ) * t ^ 2 + b * t + c = 0 → ‖α‖ ≤ ‖t‖) :
    ∀ m : ℕ, ∀ z : ℂ, P m z = 0 → z ∈ Metric.closedBall (0 : ℂ) (1 / ‖α‖) := by
  have hac_ne : a * c ≠ 0 := hac.ne
  have hs_eq : a * c / |a * c| = -1 := by
    rw [abs_of_neg hac, div_neg, div_self hac_ne]
  have hsqrt_pos : 0 < Real.sqrt |a * c| := Real.sqrt_pos.mpr (abs_pos.mpr hac_ne)
  set b' : ℝ := b / Real.sqrt |a * c|
  have hb' : b' ≠ 0 := div_ne_zero hb hsqrt_pos.ne'
  have hdisc' : 0 < b' ^ 2 - 4 * (-1) * 1 := by nlinarith [sq_nonneg b']
  obtain ⟨t₁, t₂, _, ht_lt, ht₁0, ht₂0, ht_ne, hfac_neg, _, ht_prod⟩ :=
    exists_ordered_real_roots_of_pos_disc (by norm_num : (-1 : ℝ) ≠ 0) one_ne_zero hdisc'
  have ht_lt' : |t₁| < |t₂| := ht_lt hb'
  have ht_prod' : t₁ * t₂ = -1 := by linarith
  have hfac_norm : ∀ t : ℂ,
      ((a * c / |a * c| : ℝ) : ℂ) * t ^ 2 + ((b / Real.sqrt |a * c| : ℝ) : ℂ) * t + 1 =
        ((a * c / |a * c| : ℝ) : ℂ) * (t - t₁) * (t - t₂) := by
    intro t
    rw [hs_eq]
    exact hfac_neg t
  obtain ⟨_, hrad_eq⟩ := norm_smallest_root_eq_div hac_ne ht_lt'.le ht₁0 hfac_norm hα hα_min
  let H := generatedSeq
    (fun t z ↦ 1 / ((((-1 : ℝ) : ℂ) * t ^ 2 + (b' : ℂ) * t + 1) * (1 - t * z)))
  have hH : IsGeneratedBy H
      (fun t z ↦ 1 / ((((-1 : ℝ) : ℂ) * t ^ 2 + (b' : ℂ) * t + 1) * (1 - t * z))) :=
    isGeneratedBy_normalized_seq (-1) b'
  have hH_norm : IsGeneratedBy H (fun t z ↦
      1 / ((((a * c / |a * c| : ℝ) : ℂ) * t ^ 2 + ((b / Real.sqrt |a * c| : ℝ) : ℂ) * t + 1) *
        (1 - t * z))) := by
    convert hH using 3 with t z
    rw [hs_eq]
  intro m z hz
  have hz_norm := (generated_quad_normalize_zero_iff hac_ne hP hH_norm m z).mp hz
  have hw_bound := normalized_quad_zeros_in_closedBall_of_ac_neg ht_lt'.le ht₁0 ht₂0 ht_ne
    ht_prod' hfac_neg hH m _ hz_norm
  set r : ℝ := Real.sqrt |a * c| / c
  have hnorm_z : ‖z‖ = |r| * ‖z / (r : ℂ)‖ := by
    have hr : r ≠ 0 := div_ne_zero hsqrt_pos.ne' (right_ne_zero_of_mul hac_ne)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, mul_div_cancel₀ _ (abs_ne_zero.mpr hr)]
  rw [Metric.mem_closedBall, dist_zero_right, hnorm_z, hrad_eq]
  exact mul_le_mul_of_nonneg_left hw_bound (abs_nonneg r)

/-! ### 3. Open-Disk Zero-Freeness for `a * c > 0` -/

private theorem normalized_quad_zeros_outside_ball_of_ac_pos {b' : ℝ}
    {t₁ t₂ : ℝ} (ht_lt : |t₁| < |t₂|) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht_ne : t₁ ≠ t₂)
    (ht_prod : t₁ * t₂ = 1)
    (hfac : ∀ t : ℂ, ((1 : ℝ) : ℂ) * t ^ 2 + b' * t + 1 = ((1 : ℝ) : ℂ) * (t - t₁) * (t - t₂))
    {H : ℕ → ℂ → ℂ}
    (hH : IsGeneratedBy H (fun t z ↦ 1 / ((((1 : ℝ) : ℂ) * t ^ 2 + b' * t + 1) * (1 - t * z))))
    (m : ℕ) (β : ℂ) (hβ : H m β = 0) :
    1 / |t₁| ≤ ‖β‖ := by
  classical
  obtain ⟨ht₁_pos, _, ht₂_gt1, hmul_abs⟩ := ordered_pos_roots_bounds ht_lt ht_prod
  have hinv_eq : 1 / |t₁| = |t₂| := by
    rw [← hmul_abs]
    field_simp [ht₁_pos.ne']
  rw [hinv_eq]
  by_contra! hβ_lt
  have ht_pos : 0 < t₁ * t₂ := by linarith
  have hdiff_ne : (t₂ : ℂ) - t₁ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ ht_ne (Complex.ofReal_inj.mp h).symm
  have ht₁' : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁
  have ht₂' : (t₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₂
  let p : ℂ[X] :=
    Polynomial.C ((t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1)) +
      Polynomial.C ((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) * Polynomial.X +
      Polynomial.C ((t₂ : ℂ) - t₁) * Polynomial.X ^ (m + 2)
  let q : ℂ[X] :=
    -(Polynomial.C ((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) * Polynomial.X) -
      Polynomial.C ((t₂ : ℂ) - t₁) * Polynomial.X ^ (m + 2)
  let q₁ : ℂ[X] :=
    Polynomial.C ((t₂ : ℂ) ^ (m + 2) - t₁ ^ (m + 2)) -
      Polynomial.C ((t₂ : ℂ) - t₁) * Polynomial.X ^ (m + 1)
  have hq_fac : q = Polynomial.X * q₁ := by
    dsimp only [q, q₁]
    have hC : Polynomial.C ((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) =
        -Polynomial.C ((t₂ : ℂ) ^ (m + 2) - t₁ ^ (m + 2)) := by
      rw [← map_neg, neg_sub]
    rw [hC, pow_succ (Polynomial.X : ℂ[X]) (m + 1)]
    ring
  have hq1_c0 : (t₂ : ℂ) ^ (m + 2) - t₁ ^ (m + 2) ≠ 0 := by
    intro h0
    have hpow_lt : |t₁| ^ (m + 2) < |t₂| ^ (m + 2) := by gcongr
    have h1 : ‖(t₂ : ℂ) ^ (m + 2)‖ = |t₂| ^ (m + 2) := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(t₁ : ℂ) ^ (m + 2)‖ = |t₁| ^ (m + 2) := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hpow_eq : (t₂ : ℂ) ^ (m + 2) = (t₁ : ℂ) ^ (m + 2) := sub_eq_zero.mp h0
    rw [hpow_eq, h2] at h1
    linarith
  have hq1_ne : q₁ ≠ 0 := by
    intro h0
    apply hq1_c0
    simpa [q₁] using congrArg (fun r : ℂ[X] ↦ r.eval 0) h0
  have hq_ne : q ≠ 0 := hq_fac ▸ mul_ne_zero Polynomial.X_ne_zero hq1_ne
  let σ : ℝ := ((m + 2 : ℕ) : ℝ) * |t₂| ^ (m + 1) -
    ∑ k ∈ Finset.range (m + 2), |t₂| ^ (m + 1 - k) * |t₁| ^ k
  have hσ_pos : 0 < σ := by
    have hsum_const : ((m + 2 : ℕ) : ℝ) * |t₂| ^ (m + 1) =
        ∑ _k ∈ Finset.range (m + 2), |t₂| ^ (m + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_lt : (∑ k ∈ Finset.range (m + 2), |t₂| ^ (m + 1 - k) * |t₁| ^ k) <
        ∑ _k ∈ Finset.range (m + 2), |t₂| ^ (m + 1) := by
      refine Finset.sum_lt_sum ?_ ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
      · intro k hk
        have hk_le : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc |t₂| ^ (m + 1 - k) * |t₁| ^ k
            ≤ |t₂| ^ (m + 1 - k) * |t₂| ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht_lt.le k)
                (pow_nonneg (abs_nonneg _) _)
          _ = |t₂| ^ (m + 1) := by rw [← pow_add, Nat.sub_add_cancel hk_le]
      · simp only [pow_one]
        have hpow_pos : 0 < |t₂| ^ (m + 1 - 1) := pow_pos (by linarith) _
        calc |t₂| ^ (m + 1 - 1) * |t₁| < |t₂| ^ (m + 1 - 1) * |t₂| :=
              mul_lt_mul_of_pos_left ht_lt hpow_pos
          _ = |t₂| ^ (m + 1) := by
              rw [← pow_succ, show m + 1 - 1 + 1 = m + 1 by omega]
    linarith [hsum_const, hsum_lt]
  let D_denom : ℝ := ∑ j ∈ Finset.range (m + 1),
    |t₂| ^ (m - j) * ((m + 2).choose (j + 2) : ℝ)
  have hD_pos : 0 < D_denom := by
    have hge1 : 1 ≤ D_denom := by
      have hle := Finset.single_le_sum
        (f := fun j ↦ |t₂| ^ (m - j) * ((m + 2).choose (j + 2) : ℝ))
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one] at hle
      exact hle
    linarith
  let ζ : ℝ := σ / D_denom
  have hζ_pos : 0 < ζ := div_pos hσ_pos hD_pos
  let ε : ℝ := min 1 (min |t₂| (min (|t₂| - |t₁|) (min (|t₂| - ‖β‖) ζ))) / 2
  have hmin_pos : 0 < min 1 (min |t₂| (min (|t₂| - |t₁|) (min (|t₂| - ‖β‖) ζ))) :=
    lt_min one_pos (lt_min (by linarith) (lt_min (sub_pos.mpr ht_lt)
      (lt_min (sub_pos.mpr hβ_lt) hζ_pos)))
  have hε_pos : 0 < ε := half_pos hmin_pos
  have hε_lt_min : ε < min 1 (min |t₂| (min (|t₂| - |t₁|) (min (|t₂| - ‖β‖) ζ))) :=
    half_lt_self hmin_pos
  have hε_lt_1 : ε < 1 := hε_lt_min.trans_le (min_le_left _ _)
  have hε_lt_t2 : ε < |t₂| := (hε_lt_min.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hε_lt_diff : ε < |t₂| - |t₁| :=
    ((hε_lt_min.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
      (min_le_left _ _)
  have hε_lt_β : ε < |t₂| - ‖β‖ :=
    (((hε_lt_min.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
      (min_le_right _ _)).trans_le (min_le_left _ _)
  have hε_lt_ζ : ε < ζ :=
    (((hε_lt_min.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
      (min_le_right _ _)).trans_le (min_le_right _ _)
  set R : ℝ := |t₂| - ε
  have hR_pos : 0 < R := sub_pos.mpr hε_lt_t2
  have hR_lt : R < |t₂| := sub_lt_self |t₂| hε_pos
  have ht1_lt_R : |t₁| < R := by linarith
  have hβ_lt_R : ‖β‖ < R := by linarith
  have hq_an : AnalyticOnNhd ℂ (fun z ↦ q.eval z) (Metric.closedBall 0 R) :=
    fun z _ ↦ (Polynomial.differentiable q).analyticAt z
  have hp_an : AnalyticOnNhd ℂ (fun z ↦ p.eval z) (Metric.closedBall 0 R) :=
    fun z _ ↦ (Polynomial.differentiable p).analyticAt z
  have hsphere : ∀ z₀ ∈ Metric.sphere (0 : ℂ) R, ‖q.eval z₀ + p.eval z₀‖ < ‖q.eval z₀‖ := by
    intro z₀ hz₀
    have hz₀_norm : ‖z₀‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz₀
    have hsum_eq : q.eval z₀ + p.eval z₀ = (t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1) := by
      simp only [p, q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      ring
    have hsum_norm : ‖q.eval z₀ + p.eval z₀‖ = |t₂| ^ (m + 1) - |t₁| ^ (m + 1) := by
      rw [hsum_eq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sub_pow_eq_abs_of_mul_pos ht_pos ht_lt]
    have hq_sub : q.eval z₀ =
        ((t₂ : ℂ) ^ (m + 2) - t₁ ^ (m + 2)) * z₀ - ((t₂ : ℂ) - t₁) * z₀ ^ (m + 2) := by
      simp only [q, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
      ring
    have hq_low :
        (|t₂| ^ (m + 2) - |t₁| ^ (m + 2)) * R - (|t₂| - |t₁|) * R ^ (m + 2) ≤ ‖q.eval z₀‖ := by
      rw [hq_sub]
      have h1 : ‖((t₂ : ℂ) ^ (m + 2) - t₁ ^ (m + 2)) * z₀‖ =
          (|t₂| ^ (m + 2) - |t₁| ^ (m + 2)) * R := by
        rw [norm_mul, hz₀_norm, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, sub_pow_eq_abs_of_mul_pos ht_pos ht_lt]
      have hsub1 : |t₂ - t₁| = |t₂| - |t₁| := by
        simpa only [pow_one] using sub_pow_eq_abs_of_mul_pos ht_pos ht_lt 1
      have h2 : ‖((t₂ : ℂ) - t₁) * z₀ ^ (m + 2)‖ = (|t₂| - |t₁|) * R ^ (m + 2) := by
        rw [norm_mul, norm_pow, hz₀_norm, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, hsub1]
      linarith [norm_sub_norm_le (((t₂ : ℂ) ^ (m + 2) - t₁ ^ (m + 2)) * z₀)
        (((t₂ : ℂ) - t₁) * z₀ ^ (m + 2)), h1, h2]
    let S_err : ℝ := ∑ j ∈ Finset.range (m + 1),
      (-ε) ^ j * |t₂| ^ (m - j) * ((m + 2).choose (j + 2) : ℝ)
    have hS_abs : |S_err| ≤ D_denom := by
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hε_pos,
        abs_pow, abs_abs, Nat.abs_cast]
      have hpow_le : ε ^ j ≤ 1 := pow_le_one₀ hε_pos.le hε_lt_1.le
      have hle1 : ε ^ j * |t₂| ^ (m - j) ≤ |t₂| ^ (m - j) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hpow_le (pow_nonneg (abs_nonneg t₂) (m - j))
      exact mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg _)
    have hrem_pos : 0 < σ - ε * S_err := by
      have h1 : ε * S_err ≤ ε * D_denom :=
        mul_le_mul_of_nonneg_left ((le_abs_self S_err).trans hS_abs) hε_pos.le
      have h2 : ε * D_denom < σ := (lt_div_iff₀ hD_pos).mp hε_lt_ζ
      linarith
    have hfac_diff : |t₂| ^ (m + 2) - |t₁| ^ (m + 2) =
        (|t₂| - |t₁|) * ∑ k ∈ Finset.range (m + 2), |t₂| ^ (m + 1 - k) * |t₁| ^ k :=
      pow_sub_pow_eq_mul_sum |t₂| |t₁| (m + 1)
    have hpow_split : R ^ (m + 2) = |t₂| ^ (m + 2) - ε * ((m + 2 : ℕ) : ℝ) * |t₂| ^ (m + 1) +
        ε ^ 2 * S_err := sub_pow_add_two_split |t₂| ε m
    have ht1_t2_pow1 : |t₁| ^ (m + 2) * |t₂| = |t₁| ^ (m + 1) := by
      rw [pow_succ, mul_assoc, hmul_abs, mul_one]
    have ht1_t2_pow2 : |t₁| * |t₂| ^ (m + 2) = |t₂| ^ (m + 1) := by
      rw [pow_succ', ← mul_assoc, hmul_abs, one_mul]
    have hid :
        (|t₂| ^ (m + 2) - |t₁| ^ (m + 2)) * R - (|t₂| - |t₁|) * R ^ (m + 2) =
          |t₂| ^ (m + 1) - |t₁| ^ (m + 1) + ε * (|t₂| - |t₁|) * (σ - ε * S_err) :=
      sub_poly_rouche_algebra |t₁| |t₂| ε R σ S_err _ rfl rfl hfac_diff ht1_t2_pow1 ht1_t2_pow2
        hpow_split
    have hprod_pos : 0 < ε * (|t₂| - |t₁|) * (σ - ε * S_err) :=
      mul_pos (mul_pos hε_pos (sub_pos.mpr ht_lt)) hrem_pos
    linarith [hsum_norm, hq_low, hid, hprod_pos]
  have hcnt := rouche_disk_eq_zero_count hq_an hp_an hsphere
  have hq_filt_card : (q.roots.filter fun z ↦ dist z 0 < R).card = 1 := by
    have hq_roots : q.roots = ({0} : Multiset ℂ) + q₁.roots := by
      rw [hq_fac, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hq1_ne),
        Polynomial.roots_X]
    have hq1_empty : q₁.roots.filter (fun z ↦ dist z 0 < R) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro w hw hdist
      have hroot : q₁.eval w = 0 := (Polynomial.mem_roots hq1_ne).mp hw
      have hw_eq : ((t₂ : ℂ) - t₁) * w ^ (m + 1) = (t₂ : ℂ) ^ (m + 2) - t₁ ^ (m + 2) := by
        simp only [q₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at hroot
        exact hroot.symm
      have hsub1 : |t₂ - t₁| = |t₂| - |t₁| := by
        simpa only [pow_one] using sub_pow_eq_abs_of_mul_pos ht_pos ht_lt 1
      have hw_norm : (|t₂| - |t₁|) * ‖w‖ ^ (m + 1) = |t₂| ^ (m + 2) - |t₁| ^ (m + 2) := by
        have hn := congrArg norm hw_eq
        rw [norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          hsub1, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, sub_pow_eq_abs_of_mul_pos ht_pos ht_lt] at hn
        exact hn
      have hpow_gt : |t₂| ^ (m + 1) * (|t₂| - |t₁|) < |t₂| ^ (m + 2) - |t₁| ^ (m + 2) := by
        have ht1_lt1 : |t₁| ^ (m + 1) < 1 :=
          pow_lt_one₀ (abs_nonneg _) (ordered_pos_roots_bounds ht_lt ht_prod).2.1
            (Nat.succ_ne_zero m)
        have ht2_gt1 : 1 < |t₂| ^ (m + 1) := one_lt_pow₀ ht₂_gt1 (Nat.succ_ne_zero m)
        have hlt_mul : |t₁| ^ (m + 2) < |t₂| ^ (m + 1) * |t₁| := by
          rw [pow_succ]
          exact mul_lt_mul_of_pos_right (ht1_lt1.trans ht2_gt1) ht₁_pos
        rw [mul_sub, ← pow_succ]
        linarith
      have hdiff_pos : 0 < |t₂| - |t₁| := sub_pos.mpr ht_lt
      have hpow_w : |t₂| ^ (m + 1) < ‖w‖ ^ (m + 1) := by nlinarith
      have hw_lt : ‖w‖ < |t₂| := by
        simpa [dist_zero_right] using hdist.trans hR_lt
      have hle_pow : ‖w‖ ^ (m + 1) ≤ |t₂| ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hw_lt.le (m + 1)
      linarith
    rw [hq_roots, Multiset.filter_add, hq1_empty, add_zero, Multiset.filter_singleton]
    simp [hR_pos]
  let H_poly : ℂ[X] :=
    Polynomial.C (1 / ((t₂ : ℂ) - t₁)) *
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C ((t₂ : ℂ) ^ (m + 1 - k) - t₁ ^ (m + 1 - k)) * Polynomial.X ^ k
  have hH_eval : ∀ w : ℂ, H_poly.eval w = H m w := fun w ↦ by
    rw [eval_normalized_pos ht_prod ht_ne hfac hH m w]
    dsimp only [H_poly]
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom w, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hp_fac : p =
      Polynomial.C ((t₂ : ℂ) - t₁) * (Polynomial.C (t₁ : ℂ) * Polynomial.X - 1) *
        (Polynomial.C (t₂ : ℂ) * Polynomial.X - 1) * H_poly := by
    have hnum := generatedNumerator_poly_factorization (t₁ : ℂ) (t₂ : ℂ) m
    have hprod : (t₁ : ℂ) * t₂ = 1 := by exact_mod_cast ht_prod
    have hp_lhs :
        Polynomial.C ((t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1)) +
            Polynomial.C ((t₁ : ℂ) ^ (m + 2) - t₂ ^ (m + 2)) * Polynomial.X +
            Polynomial.C (((t₂ : ℂ) - t₁) * t₁ ^ (m + 1) * t₂ ^ (m + 1)) *
              Polynomial.X ^ (m + 2) = p := by
      have hpow1 : (t₁ : ℂ) ^ (m + 1) * (t₂ : ℂ) ^ (m + 1) = 1 := by
        rw [← mul_pow, hprod, one_pow]
      dsimp only [p]
      rw [mul_assoc ((t₂ : ℂ) - t₁), hpow1, mul_one]
    have hp_rhs :
        (∑ k ∈ Finset.range (m + 1),
            Polynomial.C (((t₂ : ℂ) ^ (m + 1 - k) - t₁ ^ (m + 1 - k)) * t₁ ^ k * t₂ ^ k) *
              Polynomial.X ^ k) =
          Polynomial.C ((t₂ : ℂ) - t₁) * H_poly := by
      dsimp only [H_poly]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_one_div_cancel hdiff_ne, map_one, one_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpowk : (t₁ : ℂ) ^ k * (t₂ : ℂ) ^ k = 1 := by rw [← mul_pow, hprod, one_pow]
      rw [mul_assoc _ ((t₁ : ℂ) ^ k), hpowk, mul_one]
    rw [← hp_lhs, hnum, hp_rhs]
    ring
  have hH_ne : H_poly ≠ 0 := by
    intro h0
    have h0' := congrArg (fun r : ℂ[X] ↦ r.eval 0) h0
    rw [Polynomial.eval_zero] at h0'
    dsimp only [H_poly] at h0'
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom 0, map_sum] at h0'
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero, one_div, inv_eq_zero,
      hdiff_ne, false_or] at h0'
    rw [Finset.sum_eq_single 0] at h0'
    · simp only [tsub_zero, pow_zero, mul_one] at h0'
      have hne0 : (t₂ : ℂ) ^ (m + 1) - t₁ ^ (m + 1) ≠ 0 := by
        intro heq
        have hn := congrArg norm heq
        rw [norm_zero, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, sub_pow_eq_abs_of_mul_pos ht_pos ht_lt] at hn
        have hlt_p : |t₁| ^ (m + 1) < |t₂| ^ (m + 1) := by gcongr
        linarith
      exact hne0 h0'
    · intro k _ hk0
      simp [zero_pow hk0]
    · simp
  have hlin1 : Polynomial.C (t₁ : ℂ) * Polynomial.X - 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun r : ℂ[X] ↦ r.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_one, Nat.one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
    exact ht₁' hc
  have hlin2 : Polynomial.C (t₂ : ℂ) * Polynomial.X - 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun r : ℂ[X] ↦ r.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_one, Nat.one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
    exact ht₂' hc
  have hp_ne : p ≠ 0 := by
    rw [hp_fac]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hdiff_ne) hlin1) hlin2)
      hH_ne
  have hp_roots :
      p.roots =
        (Polynomial.C (t₁ : ℂ) * Polynomial.X - 1).roots +
          (Polynomial.C (t₂ : ℂ) * Polynomial.X - 1).roots + H_poly.roots := by
    rw [hp_fac,
      Polynomial.roots_mul (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hdiff_ne) hlin1) hlin2) hH_ne),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hdiff_ne) hlin1)
        hlin2),
      Polynomial.roots_C_mul _ hdiff_ne]
  have ht1_mem : (t₁ : ℂ) ∈ (Polynomial.C (t₂ : ℂ) * Polynomial.X - 1).roots.filter
      (fun z ↦ dist z 0 < R) := by
    refine Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hlin2).mpr ?_, ?_⟩
    · simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      have hprod : (t₂ : ℂ) * t₁ = 1 := by exact_mod_cast (by linarith : t₂ * t₁ = 1)
      rw [hprod, sub_self]
    · simpa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht1_lt_R
  have hβ_mem : β ∈ H_poly.roots.filter (fun z ↦ dist z 0 < R) := by
    refine Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hH_ne).mpr ?_, ?_⟩
    · rw [Polynomial.IsRoot.def, hH_eval, hβ]
    · simpa [dist_zero_right] using hβ_lt_R
  have hp_ge2 : 2 ≤ (p.roots.filter fun z ↦ dist z 0 < R).card := by
    rw [hp_roots, Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add]
    have h1 : 1 ≤ ((Polynomial.C (t₂ : ℂ) * Polynomial.X - 1).roots.filter
        (fun z ↦ dist z 0 < R)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨_, ht1_mem⟩
    have h2 : 1 ≤ (H_poly.roots.filter (fun z ↦ dist z 0 < R)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨_, hβ_mem⟩
    omega
  rw [Polynomial.finsum_analyticOrderNatAt_eval_ball hq_ne 0 R,
    Polynomial.finsum_analyticOrderNatAt_eval_ball hp_ne 0 R, hq_filt_card] at hcnt
  omega

/-- For real `a, b, c` with `0 < a c` and `0 < b² - 4 a c`, no complex zero of `Pₘ(z)` generated
by `1 / ((a t² + b t + c)(1 - t z))` lies inside the open disk `Metric.ball (0 : ℂ) (1 / ‖α‖)`,
where `α` is a smallest-modulus root of `a t² + b t + c = 0`. -/
theorem generated_quad_zeros_outside_ball_of_ac_pos {a b c : ℝ} (hac : 0 < a * c)
    (hdisc : 0 < b ^ 2 - 4 * a * c) {P : ℕ → ℂ → ℂ}
    (hP : IsGeneratedBy P (fun t z ↦ 1 / (((a : ℂ) * t ^ 2 + b * t + c) * (1 - t * z))))
    {α : ℂ} (hα : (a : ℂ) * α ^ 2 + b * α + c = 0)
    (hα_min : ∀ t : ℂ, (a : ℂ) * t ^ 2 + b * t + c = 0 → ‖α‖ ≤ ‖t‖) :
    ∀ m : ℕ, ∀ z : ℂ, P m z = 0 → z ∉ Metric.ball (0 : ℂ) (1 / ‖α‖) := by
  have hac_ne : a * c ≠ 0 := hac.ne'
  have hs_eq : a * c / |a * c| = 1 := by
    rw [abs_of_pos hac, div_self hac_ne]
  have hsqrt_pos : 0 < Real.sqrt |a * c| := Real.sqrt_pos.mpr (abs_pos.mpr hac_ne)
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0] at hdisc
    linarith
  set b' : ℝ := b / Real.sqrt |a * c|
  have hb' : b' ≠ 0 := div_ne_zero hb hsqrt_pos.ne'
  have hdisc' : 0 < b' ^ 2 - 4 * 1 * 1 := by
    have hsq : Real.sqrt |a * c| ^ 2 = a * c := by
      rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hac]
    have hdiv : b' ^ 2 - 4 * 1 * 1 = (b ^ 2 - 4 * a * c) / (a * c) := by
      dsimp [b']
      rw [div_pow, hsq, mul_one, mul_one, mul_assoc 4 a c, sub_div, mul_div_cancel_right₀ _ hac_ne]
    rw [hdiv]
    exact div_pos hdisc hac
  obtain ⟨t₁, t₂, _, ht_lt, ht₁0, ht₂0, ht_ne, hfac_pos, _, ht_prod⟩ :=
    exists_ordered_real_roots_of_pos_disc one_ne_zero one_ne_zero hdisc'
  have ht_lt' : |t₁| < |t₂| := ht_lt hb'
  have ht_prod' : t₁ * t₂ = 1 := by linarith
  have hfac_norm : ∀ t : ℂ,
      ((a * c / |a * c| : ℝ) : ℂ) * t ^ 2 + ((b / Real.sqrt |a * c| : ℝ) : ℂ) * t + 1 =
        ((a * c / |a * c| : ℝ) : ℂ) * (t - t₁) * (t - t₂) := by
    intro t
    rw [hs_eq]
    exact hfac_pos t
  obtain ⟨_, hrad_eq⟩ := norm_smallest_root_eq_div hac_ne ht_lt'.le ht₁0 hfac_norm hα hα_min
  let H := generatedSeq
    (fun t z ↦ 1 / ((((1 : ℝ) : ℂ) * t ^ 2 + (b' : ℂ) * t + 1) * (1 - t * z)))
  have hH : IsGeneratedBy H
      (fun t z ↦ 1 / ((((1 : ℝ) : ℂ) * t ^ 2 + (b' : ℂ) * t + 1) * (1 - t * z))) :=
    isGeneratedBy_normalized_seq 1 b'
  have hH_norm : IsGeneratedBy H (fun t z ↦
      1 / ((((a * c / |a * c| : ℝ) : ℂ) * t ^ 2 + ((b / Real.sqrt |a * c| : ℝ) : ℂ) * t + 1) *
        (1 - t * z))) := by
    convert hH using 3 with t z
    rw [hs_eq]
  intro m z hz hmem
  have hz_norm := (generated_quad_normalize_zero_iff hac_ne hP hH_norm m z).mp hz
  have hw_bound := normalized_quad_zeros_outside_ball_of_ac_pos ht_lt' ht₁0 ht₂0 ht_ne
    ht_prod' hfac_pos hH m _ hz_norm
  set r : ℝ := Real.sqrt |a * c| / c
  have hnorm_z : ‖z‖ = |r| * ‖z / (r : ℂ)‖ := by
    have hr : r ≠ 0 := div_ne_zero hsqrt_pos.ne' (right_ne_zero_of_mul hac_ne)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, mul_div_cancel₀ _ (abs_ne_zero.mpr hr)]
  have hle_z : 1 / ‖α‖ ≤ ‖z‖ := by
    rw [hnorm_z, hrad_eq]
    exact mul_le_mul_of_nonneg_left hw_bound (abs_nonneg r)
  rw [Metric.mem_ball, dist_zero_right] at hmem
  linarith

/-! ### 4. Eneström–Kakeya Annulus Theorem -/

/-- Eneström–Kakeya annulus theorem: if `p ∈ ℝ[X]` has degree bound `m ≥ 1`, vanishes above `m`,
and has strictly positive coefficients `p.coeff k > 0` for `k ≤ m`, then every complex root `z`
of `p` satisfies `Polynomial.enestromLower m p ≤ ‖z‖ ∧ ‖z‖ ≤ Polynomial.enestromUpper m p`. -/
theorem enestrom_kakeya_annulus (p : ℝ[X]) (m : ℕ) (hm : 1 ≤ m)
    (hdeg : ∀ k > m, p.coeff k = 0) (hpos : ∀ k ≤ m, 0 < p.coeff k)
    {z : ℂ} (hz : Polynomial.aeval z p = 0) :
    Polynomial.enestromLower m p ≤ ‖z‖ ∧ ‖z‖ ≤ Polynomial.enestromUpper m p :=
  Polynomial.enestromLower_le_norm_and_norm_le_enestromUpper hm hdeg hpos hz

/-- Explicit ratio-extremum form of the Eneström–Kakeya annulus theorem using `Finset.inf'` and
`Finset.sup'` over `k ∈ Finset.range m`. -/
theorem enestrom_kakeya_annulus_ratio (p : ℝ[X]) (m : ℕ) (hm : 1 ≤ m)
    (hdeg : ∀ k > m, p.coeff k = 0) (hpos : ∀ k ≤ m, 0 < p.coeff k)
    {z : ℂ} (hz : Polynomial.aeval z p = 0) :
    (Finset.range m).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ p.coeff k / p.coeff (k + 1)) ≤ ‖z‖ ∧
      ‖z‖ ≤ (Finset.range m).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ p.coeff k / p.coeff (k + 1)) := by
  simpa only [Polynomial.enestromLower_def, Polynomial.enestromUpper_def, hm, ↓reduceDIte] using
    enestrom_kakeya_annulus p m hm hdeg hpos hz

/-! ### 5. Closed-Disk Zero-Freeness for `a * c > 0` via Eneström–Kakeya -/

private lemma ratio_strict_gt_inv_abs_t1 {t₁ t₂ : ℝ} (ht_prod : t₁ * t₂ = 1)
    (ht_lt : |t₁| < |t₂|) {m k : ℕ} (hk : k < m) :
    1 / |t₁| < |t₂ ^ (m + 1 - k) - t₁ ^ (m + 1 - k)| / |t₂ ^ (m - k) - t₁ ^ (m - k)| := by
  obtain ⟨ht₁_pos, ht₁_lt1, _, _⟩ := ordered_pos_roots_bounds ht_lt ht_prod
  have ht_pos : 0 < t₁ * t₂ := by linarith
  have ht_prod_comm : t₂ * t₁ = 1 := by linarith
  have hden_eq : |t₂ ^ (m - k) - t₁ ^ (m - k)| = |t₂| ^ (m - k) - |t₁| ^ (m - k) :=
    sub_pow_eq_abs_of_mul_pos ht_pos ht_lt (m - k)
  have hden_pos : 0 < |t₂ ^ (m - k) - t₁ ^ (m - k)| := by
    rw [hden_eq]
    exact sub_pos.mpr (pow_lt_pow_left₀ ht_lt (abs_nonneg _) (by omega))
  have hpow_lt2 : |t₁| ^ (m + 2 - k) < |t₁| ^ (m - k) := by
    rw [show m + 2 - k = (m - k) + 2 by omega, pow_add]
    have hsq : |t₁| ^ 2 < 1 := by nlinarith
    have hp : 0 < |t₁| ^ (m - k) := pow_pos ht₁_pos (m - k)
    nlinarith
  have hnum_abs : |t₂ ^ (m + 1 - k) - t₁ ^ (m + 1 - k)| * |t₁| =
      |t₂| ^ (m - k) - |t₁| ^ (m + 2 - k) := by
    rw [← abs_mul, sub_mul, show m + 1 - k = (m - k) + 1 by omega, pow_succ, mul_assoc,
      ht_prod_comm, mul_one, ← pow_succ, show m - k + 1 + 1 = m + 2 - k by omega]
    have hdiff_pos : 0 < |t₂| ^ (m - k) - |t₁| ^ (m + 2 - k) := by
      have hp2 : |t₁| ^ (m - k) < |t₂| ^ (m - k) := pow_lt_pow_left₀ ht_lt (abs_nonneg _) (by omega)
      linarith
    rcases mul_pos_iff.mp ht_pos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2] at hdiff_pos ⊢
      exact abs_of_pos hdiff_pos
    · have h1abs : t₁ = -|t₁| := by rw [abs_of_neg h1]; ring
      have h2abs : t₂ = -|t₂| := by rw [abs_of_neg h2]; ring
      conv_lhs =>
        rw [h1abs, h2abs, neg_pow_eq_neg_one_mul_pow |t₂| (m - k),
          neg_pow_eq_neg_one_mul_pow |t₁| (m + 2 - k),
          show m + 2 - k = (m - k) + 2 by omega, pow_add (-1 : ℝ) (m - k) 2,
          show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one, ← mul_sub,
          abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [show (m - k) + 2 = m + 2 - k by omega]
      exact abs_of_pos hdiff_pos
  have hgt_mul : |t₂ ^ (m - k) - t₁ ^ (m - k)| < |t₂ ^ (m + 1 - k) - t₁ ^ (m + 1 - k)| * |t₁| := by
    rw [hnum_abs, hden_eq]
    linarith
  rw [div_lt_div_iff₀ ht₁_pos hden_pos, one_mul]
  exact hgt_mul

private theorem normalized_quad_zeros_outside_closedBall_of_ac_pos {b' : ℝ}
    {t₁ t₂ : ℝ} (ht_lt : |t₁| < |t₂|) (ht_ne : t₁ ≠ t₂) (ht_prod : t₁ * t₂ = 1)
    (hfac : ∀ t : ℂ, ((1 : ℝ) : ℂ) * t ^ 2 + b' * t + 1 = ((1 : ℝ) : ℂ) * (t - t₁) * (t - t₂))
    {H : ℕ → ℂ → ℂ}
    (hH : IsGeneratedBy H (fun t z ↦ 1 / ((((1 : ℝ) : ℂ) * t ^ 2 + b' * t + 1) * (1 - t * z))))
    {m : ℕ} (hm : 1 ≤ m) (w : ℂ) (hw : H m w = 0) :
    1 / |t₁| < ‖w‖ := by
  obtain ⟨ht₁_pos, _, _, _⟩ := ordered_pos_roots_bounds ht_lt ht_prod
  have ht_pos : 0 < t₁ * t₂ := by linarith
  let H_real : ℝ[X] :=
    Polynomial.C (1 / (t₂ - t₁)) *
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (t₂ ^ (m + 1 - k) - t₁ ^ (m + 1 - k)) * Polynomial.X ^ k
  have hH_aeval : Polynomial.aeval w H_real = 0 := by
    have heval := eval_normalized_pos ht_prod ht_ne hfac hH m w
    rw [hw] at heval
    have ha : Polynomial.aeval w H_real =
        (1 / ((t₂ : ℂ) - t₁)) *
          ∑ k ∈ Finset.range (m + 1),
            ((t₂ : ℂ) ^ (m + 1 - k) - t₁ ^ (m + 1 - k)) * w ^ k := by
      simp only [H_real, map_mul, map_sum, map_pow, map_sub, map_div₀, map_one,
        Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
    rw [ha, ← heval]
  have hcoeff_le : ∀ k ≤ m, H_real.coeff k = (t₂ ^ (m + 1 - k) - t₁ ^ (m + 1 - k)) / (t₂ - t₁) := by
    intro k hk
    dsimp only [H_real]
    rw [Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]; ring
    · intro j _ hjk
      simp [hjk.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hcoeff_gt : ∀ k > m, H_real.coeff k = 0 := fun k hk ↦ by
    dsimp only [H_real]
    rw [Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero]
    · ring
    · intro j hj
      have hj_lt : j < k := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)
      simp [hj_lt.ne']
  have ht2_ne : t₂ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ht_prod
    exact zero_ne_one ht_prod
  rcases lt_or_gt_of_ne ht2_ne with ht2_neg | ht2_pos
  · have ht1_neg : t₁ < 0 := by nlinarith
    let p : ℝ[X] := ((-1 : ℝ) ^ m) • H_real.comp (-Polynomial.X)
    have hp_coeff_le : ∀ k ≤ m,
        p.coeff k = (|t₂| ^ (m + 1 - k) - |t₁| ^ (m + 1 - k)) / (|t₂| - |t₁|) := by
      intro k hk
      simp only [p, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_comp_neg_X,
        hcoeff_le k hk]
      have h1abs : t₁ = -|t₁| := by rw [abs_of_neg ht1_neg]; ring
      have h2abs : t₂ = -|t₂| := by rw [abs_of_neg ht2_neg]; ring
      have hsub_abs : t₂ - t₁ = -(|t₂| - |t₁|) := by
        rw [abs_of_neg ht1_neg, abs_of_neg ht2_neg]; ring
      have hpow_abs : t₂ ^ (m + 1 - k) - t₁ ^ (m + 1 - k) =
          (-1 : ℝ) ^ (m + 1 - k) * (|t₂| ^ (m + 1 - k) - |t₁| ^ (m + 1 - k)) := by
        conv_lhs =>
          rw [h1abs, h2abs, neg_pow_eq_neg_one_mul_pow |t₂| (m + 1 - k),
            neg_pow_eq_neg_one_mul_pow |t₁| (m + 1 - k), ← mul_sub]
      have hsign : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (m + 1 - k)) = -1 := by
        calc (-1 : ℝ) ^ m * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (m + 1 - k))
            = (-1 : ℝ) ^ m * (-1 : ℝ) ^ (k + (m + 1 - k)) := by rw [pow_add]
          _ = (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) := by
              rw [show k + (m + 1 - k) = m + 1 by omega]
          _ = (-1 : ℝ) ^ (2 * m + 1) := by
              rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
          _ = -1 := by rw [pow_add, pow_mul]; norm_num
      rw [hpow_abs, hsub_abs, div_neg]
      calc (-1 : ℝ) ^ m * ((-1 : ℝ) ^ k *
            -(((((-1 : ℝ) ^ (m + 1 - k) * (|t₂| ^ (m + 1 - k) - |t₁| ^ (m + 1 - k)))) /
              (|t₂| - |t₁|))))
          = -((-1 : ℝ) ^ m * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (m + 1 - k))) *
              ((|t₂| ^ (m + 1 - k) - |t₁| ^ (m + 1 - k)) / (|t₂| - |t₁|)) := by ring
        _ = (|t₂| ^ (m + 1 - k) - |t₁| ^ (m + 1 - k)) / (|t₂| - |t₁|) := by rw [hsign]; ring
    have hp_deg : ∀ k > m, p.coeff k = 0 := fun k hk ↦ by
      simp only [p, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_comp_neg_X,
        hcoeff_gt k hk, mul_zero]
    have hp_pos : ∀ k ≤ m, 0 < p.coeff k := fun k hk ↦ by
      rw [hp_coeff_le k hk]
      exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ ht_lt (abs_nonneg _) (by omega)))
        (sub_pos.mpr ht_lt)
    have hp_aeval : Polynomial.aeval (-w) p = 0 := by
      have ha : Polynomial.aeval (-w) p =
          (((-1 : ℝ) ^ m : ℝ) : ℂ) * Polynomial.aeval w H_real := by
        dsimp only [p]
        rw [map_smul, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, neg_neg,
          Complex.real_smul]
      rw [ha, hH_aeval, mul_zero]
    have hlow_lt : 1 / |t₁| < Polynomial.enestromLower m p := by
      simp only [Polynomial.enestromLower_def, hm, ↓reduceDIte, Finset.lt_inf'_iff,
        Finset.mem_range]
      intro k hk'
      rw [hp_coeff_le k hk'.le, hp_coeff_le (k + 1) hk',
        div_div_div_cancel_right₀ (sub_pos.mpr ht_lt).ne',
        show m + 1 - (k + 1) = m - k by omega,
        ← sub_pow_eq_abs_of_mul_pos ht_pos ht_lt (m + 1 - k),
        ← sub_pow_eq_abs_of_mul_pos ht_pos ht_lt (m - k)]
      exact ratio_strict_gt_inv_abs_t1 ht_prod ht_lt hk'
    have hle_norm := Polynomial.enestromLower_le_norm hm hp_deg hp_pos hp_aeval
    rw [norm_neg] at hle_norm
    exact hlow_lt.trans_le hle_norm
  · have ht1_pos : 0 < t₁ := by nlinarith
    have ht_lt_real : t₁ < t₂ := by
      rwa [abs_of_pos ht1_pos, abs_of_pos ht2_pos] at ht_lt
    have hpos : ∀ k ≤ m, 0 < H_real.coeff k := fun k hk ↦ by
      rw [hcoeff_le k hk]
      exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ ht_lt_real ht1_pos.le (by omega)))
        (sub_pos.mpr ht_lt_real)
    have hlow_lt : 1 / |t₁| < Polynomial.enestromLower m H_real := by
      simp only [Polynomial.enestromLower_def, hm, ↓reduceDIte, Finset.lt_inf'_iff,
        Finset.mem_range]
      intro k hk'
      rw [hcoeff_le k hk'.le, hcoeff_le (k + 1) hk',
        div_div_div_cancel_right₀ (sub_pos.mpr ht_lt_real).ne',
        show m + 1 - (k + 1) = m - k by omega]
      have h1 : t₂ ^ (m + 1 - k) - t₁ ^ (m + 1 - k) = |t₂ ^ (m + 1 - k) - t₁ ^ (m + 1 - k)| :=
        (abs_of_pos (sub_pos.mpr (pow_lt_pow_left₀ ht_lt_real ht1_pos.le (by omega)))).symm
      have h2 : t₂ ^ (m - k) - t₁ ^ (m - k) = |t₂ ^ (m - k) - t₁ ^ (m - k)| :=
        (abs_of_pos (sub_pos.mpr (pow_lt_pow_left₀ ht_lt_real ht1_pos.le (by omega)))).symm
      rw [h1, h2]
      exact ratio_strict_gt_inv_abs_t1 ht_prod ht_lt hk'
    exact hlow_lt.trans_le (Polynomial.enestromLower_le_norm hm hcoeff_gt hpos hH_aeval)

/-- For real `a, b, c` with `0 < a c` and `0 < b² - 4 a c`, no complex zero of `Pₘ(z)` generated
by `1 / ((a t² + b t + c)(1 - t z))` lies in the closed disk `Metric.closedBall (0 : ℂ) (1 / ‖α‖)`,
where `α` is a smallest-modulus root of `a t² + b t + c = 0`. -/
theorem generated_quad_zeros_outside_closedBall_of_ac_pos {a b c : ℝ} (hac : 0 < a * c)
    (hdisc : 0 < b ^ 2 - 4 * a * c) {P : ℕ → ℂ → ℂ}
    (hP : IsGeneratedBy P (fun t z ↦ 1 / (((a : ℂ) * t ^ 2 + b * t + c) * (1 - t * z))))
    {α : ℂ} (hα : (a : ℂ) * α ^ 2 + b * α + c = 0)
    (hα_min : ∀ t : ℂ, (a : ℂ) * t ^ 2 + b * t + c = 0 → ‖α‖ ≤ ‖t‖) :
    ∀ m : ℕ, ∀ z : ℂ, P m z = 0 → z ∉ Metric.closedBall (0 : ℂ) (1 / ‖α‖) := by
  have hac_ne : a * c ≠ 0 := hac.ne'
  have hc : c ≠ 0 := right_ne_zero_of_mul hac_ne
  have hs_eq : a * c / |a * c| = 1 := by
    rw [abs_of_pos hac, div_self hac_ne]
  have hsqrt_pos : 0 < Real.sqrt |a * c| := Real.sqrt_pos.mpr (abs_pos.mpr hac_ne)
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0] at hdisc
    linarith
  set b' : ℝ := b / Real.sqrt |a * c|
  have hb' : b' ≠ 0 := div_ne_zero hb hsqrt_pos.ne'
  have hdisc' : 0 < b' ^ 2 - 4 * 1 * 1 := by
    have hsq : Real.sqrt |a * c| ^ 2 = a * c := by
      rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hac]
    have hdiv : b' ^ 2 - 4 * 1 * 1 = (b ^ 2 - 4 * a * c) / (a * c) := by
      dsimp [b']
      rw [div_pow, hsq, mul_one, mul_one, mul_assoc 4 a c, sub_div, mul_div_cancel_right₀ _ hac_ne]
    rw [hdiv]
    exact div_pos hdisc hac
  obtain ⟨t₁, t₂, _, ht_lt, ht₁0, _, ht_ne, hfac_pos, _, ht_prod⟩ :=
    exists_ordered_real_roots_of_pos_disc one_ne_zero one_ne_zero hdisc'
  have ht_lt' : |t₁| < |t₂| := ht_lt hb'
  have ht_prod' : t₁ * t₂ = 1 := by linarith
  have hfac_norm : ∀ t : ℂ,
      ((a * c / |a * c| : ℝ) : ℂ) * t ^ 2 + ((b / Real.sqrt |a * c| : ℝ) : ℂ) * t + 1 =
        ((a * c / |a * c| : ℝ) : ℂ) * (t - t₁) * (t - t₂) := by
    intro t
    rw [hs_eq]
    exact hfac_pos t
  obtain ⟨_, hrad_eq⟩ := norm_smallest_root_eq_div hac_ne ht_lt'.le ht₁0 hfac_norm hα hα_min
  let H := generatedSeq
    (fun t z ↦ 1 / ((((1 : ℝ) : ℂ) * t ^ 2 + (b' : ℂ) * t + 1) * (1 - t * z)))
  have hH : IsGeneratedBy H
      (fun t z ↦ 1 / ((((1 : ℝ) : ℂ) * t ^ 2 + (b' : ℂ) * t + 1) * (1 - t * z))) :=
    isGeneratedBy_normalized_seq 1 b'
  have hH_norm : IsGeneratedBy H (fun t z ↦
      1 / ((((a * c / |a * c| : ℝ) : ℂ) * t ^ 2 + ((b / Real.sqrt |a * c| : ℝ) : ℂ) * t + 1) *
        (1 - t * z))) := by
    convert hH using 3 with t z
    rw [hs_eq]
  intro m z hz hmem
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hP0 := (generated_quad_recurrence hc hP).1 z
    rw [hP0, inv_eq_zero, Complex.ofReal_eq_zero] at hz
    exact hc hz
  · have hz_norm := (generated_quad_normalize_zero_iff hac_ne hP hH_norm m z).mp hz
    have hw_lt := normalized_quad_zeros_outside_closedBall_of_ac_pos ht_lt' ht_ne ht_prod'
      hfac_pos hH hm _ hz_norm
    set r : ℝ := Real.sqrt |a * c| / c
    have hr : r ≠ 0 := div_ne_zero hsqrt_pos.ne' hc
    have hnorm_z : ‖z‖ = |r| * ‖z / (r : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, mul_div_cancel₀ _ (abs_ne_zero.mpr hr)]
    have hlt_z : 1 / ‖α‖ < ‖z‖ := by
      rw [hnorm_z, hrad_eq]
      exact mul_lt_mul_of_pos_left hw_lt (abs_pos.mpr hr)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith

/-- For nonzero real `a, b, c` with `0 < b² - 4 a c` and `0 < a c`, no complex zero of `Pₘ(z)`
generated by `1 / ((a t² + b t + c)(1 - t z))` lies in the closed disk
`Metric.closedBall (0 : ℂ) (1 / ‖β‖)`, where `β` is a largest-modulus root of
`a t² + b t + c = 0`. -/
theorem generated_quad_zeros_outside_closedBall_larger_root {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hdisc : 0 < b ^ 2 - 4 * a * c) (hac : 0 < a * c) {P : ℕ → ℂ → ℂ}
    (hP : IsGeneratedBy P (fun t z ↦ 1 / (((a : ℂ) * t ^ 2 + b * t + c) * (1 - t * z))))
    {β : ℂ} (hβ : (a : ℂ) * β ^ 2 + b * β + c = 0)
    (hβ_max : ∀ t : ℂ, (a : ℂ) * t ^ 2 + b * t + c = 0 → ‖t‖ ≤ ‖β‖) :
    ∀ m : ℕ, ∀ z : ℂ, P m z = 0 → z ∉ Metric.closedBall (0 : ℂ) (1 / ‖β‖) := by
  obtain ⟨α₀, β₀, hle, hlt, hα₀, _, _, hfac, _, _⟩ :=
    exists_ordered_real_roots_of_pos_disc ha hc hdisc
  have hlt_abs : |α₀| < |β₀| := hlt hb
  have hα_root : (a : ℂ) * (α₀ : ℂ) ^ 2 + b * (α₀ : ℂ) + c = 0 := by rw [hfac]; simp
  have hβ_root : (a : ℂ) * (β₀ : ℂ) ^ 2 + b * (β₀ : ℂ) + c = 0 := by rw [hfac]; simp
  have hα_min : ∀ t : ℂ, (a : ℂ) * t ^ 2 + b * t + c = 0 → ‖(α₀ : ℂ)‖ ≤ ‖t‖ := by
    intro t ht
    rw [hfac t] at ht
    rcases mul_eq_zero.mp ht with h1 | ht2
    · rcases mul_eq_zero.mp h1 with ha0 | ht1
      · exact absurd ha0 (Complex.ofReal_ne_zero.mpr ha)
      · rw [sub_eq_zero.mp ht1]
    · rw [sub_eq_zero.mp ht2]
      exact hle
  have hβ_eq : ‖(β₀ : ℂ)‖ = ‖β‖ := by
    refine le_antisymm (hβ_max (β₀ : ℂ) hβ_root) ?_
    rw [hfac β] at hβ
    rcases mul_eq_zero.mp hβ with h1 | ht2
    · rcases mul_eq_zero.mp h1 with ha0 | ht1
      · exact absurd ha0 (Complex.ofReal_ne_zero.mpr ha)
      · rw [sub_eq_zero.mp ht1]
        exact hle
    · rw [sub_eq_zero.mp ht2]
  have hα_pos : 0 < ‖(α₀ : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_pos.mpr hα₀
  have hα_lt_β : ‖(α₀ : ℂ)‖ < ‖β‖ := by
    rw [← hβ_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hlt_abs
  have hinv_lt : 1 / ‖β‖ < 1 / ‖(α₀ : ℂ)‖ := one_div_lt_one_div_of_lt hα_pos hα_lt_β
  intro m z hz hmem
  have hnot := generated_quad_zeros_outside_closedBall_of_ac_pos hac hdisc hP hα_root hα_min m z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hmem hnot
  linarith

end Papers.arxiv_2305_05130
