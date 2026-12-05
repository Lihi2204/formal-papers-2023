module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews, Ken
   Ono, Ajit Singh, "Hook lengths in self-conjugate partitions", arXiv:2312.02933,
   https://arxiv.org/abs/2312.02933, DOI: https://doi.org/10.1090/bproc/220. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02933.QPochhammerSeries
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.NumberTheory.QSeries.Lebesgue

/-!
# George's Lemma and $q$-Series Identities for $F(A; q)$ and $G(A; q)$

This module formalizes the $q$-hypergeometric series `georgeF`, `georgeG`, `hStarSum1`, and
`hStarSum2` and proves George's lemma from Section 3 of
Amdeberhan–Andrews–Ono–Singh, *Hook lengths in self-conjugate partitions* (`arXiv:2312.02933`),
in characteristic-free ring form, field form, and real `Real.sqrt` / `tsum` / `tprod` form.

## Main declarations

- `Papers.arxiv_2312_02933.georgeFTerm`, `Papers.arxiv_2312_02933.georgeGTerm`,
  `Papers.arxiv_2312_02933.hStarSum1Term`, `Papers.arxiv_2312_02933.hStarSum2Term`,
  `Papers.arxiv_2312_02933.georgeF`, `Papers.arxiv_2312_02933.georgeG`,
  `Papers.arxiv_2312_02933.hStarSum1`, `Papers.arxiv_2312_02933.hStarSum2`: formal $q$-series
  $F(A; q)$, $G(A; q)$, and the two summand series of $H^\star(x; q)$,
  with `HasSum`, `tsum`, ring-homomorphism, and constant-coefficient APIs.
- `Papers.arxiv_2312_02933.georgeF_eq_qPochInf_mul_hStarSum2`,
  `Papers.arxiv_2312_02933.georgeG_eq_qPochInf_mul_hStarSum1`,
  `Papers.arxiv_2312_02933.qPochInf_neg_add_qPochInf_pos`,
  `Papers.arxiv_2312_02933.qPochInf_neg_sub_qPochInf_pos`,
  `Papers.arxiv_2312_02933.two_mul_georgeF_sq`,
  `Papers.arxiv_2312_02933.two_mul_C_mul_georgeG_sq`,
  `Papers.arxiv_2312_02933.georgeF_sq_eq`, `Papers.arxiv_2312_02933.georgeG_sq_eq`,
  `Papers.arxiv_2312_02933.georgeF_eq_real`, `Papers.arxiv_2312_02933.georgeF_tsum_eq_real`,
  `Papers.arxiv_2312_02933.georgeG_eq_real`, `Papers.arxiv_2312_02933.georgeG_tsum_eq_real`:
  George's lemma over commutative rings, fields, and $\mathbb{R}$.

## Source correspondence

Source file: `Self-ConjugatePartitions_revision.tex` (Section 3,
`arXiv:2312.02933`):

- Equation `\label{HstarFormula}`: `hStarSum1Term`, `hStarSum2Term`, `hStarSum1`, `hStarSum2`.
- Lemma `\label{George_Lm}`: `georgeF`, `georgeG`, `georgeF_eq_qPochInf_mul_hStarSum2`,
  `georgeG_eq_qPochInf_mul_hStarSum1`, `two_mul_georgeF_sq`, `two_mul_C_mul_georgeG_sq`,
  `georgeF_sq_eq`, `georgeG_sq_eq`, `georgeF_eq_real`, `georgeF_tsum_eq_real`, `georgeG_eq_real`,
  `georgeG_tsum_eq_real`.

## Formalization Notes

None. (In part (2) of `\label{George_Lm}`, dividing by $2\sqrt{A}$ requires $A \ne 0$, and over
$\mathbb{R}$ interpreting $\sqrt{A}$ requires $A \ge 0$ in part (1) and $A > 0$ in part (2); the
denominator-free forms `two_mul_georgeF_sq` and `two_mul_C_mul_georgeG_sq` hold over every
commutative ring for $A = s^2$, including at $s = 0$.)
-/

@[expose] public section

namespace Papers.arxiv_2312_02933

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

section Helpers

variable {R : Type*} [CommRing R]

private lemma coeff_eq_of_X_pow_dvd_sub' {f g : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have h0 : coeff n (f - g) = 0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

private lemma constantCoeff_qPochhammer_eq_one {a q : R⟦X⟧} (ha : constantCoeff a = 0) (k : ℕ) :
    constantCoeff (qPochhammer a q k) = 1 := by
  rw [qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp [ha]

private lemma map_invOfUnit {S : Type*} [CommRing S] (φ : R →+* S) {f : R⟦X⟧}
    (hf : constantCoeff f = 1) :
    map φ (invOfUnit f 1) = invOfUnit (map φ f) 1 := by
  have hmap : constantCoeff (map φ f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf,
      map_one]
  refine (isUnit_iff_constantCoeff.mpr (hmap ▸ isUnit_one)).mul_left_cancel ?_
  rw [← map_mul, mul_invOfUnit _ 1 hf, map_one, mul_invOfUnit _ 1 hmap]

private lemma invOfUnit_mul_invOfUnit {a b : R⟦X⟧}
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
    invOfUnit a 1 * invOfUnit b 1 = invOfUnit (a * b) 1 := by
  have hab : constantCoeff (a * b) = 1 := by rw [map_mul, ha, hb, mul_one]
  refine (isUnit_iff_constantCoeff.mpr (hab ▸ isUnit_one)).mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 hab, show a * b * (invOfUnit a 1 * invOfUnit b 1) =
    (a * invOfUnit a 1) * (b * invOfUnit b 1) by ring,
    mul_invOfUnit _ 1 ha, mul_invOfUnit _ 1 hb, mul_one]

private lemma invOfUnit_one : invOfUnit (1 : R⟦X⟧) 1 = 1 := by
  simpa using mul_invOfUnit (1 : R⟦X⟧) 1 (by simp)

private lemma X_pow_dvd_sub_of_coeff_eq' {f g : R⟦X⟧} {d : ℕ}
    (h : ∀ e ≤ d, coeff e f = coeff e g) : X ^ (d + 1) ∣ f - g := by
  rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero]; exact h e (Nat.lt_succ_iff.mp he)

private lemma hasSum_mk_sum_range_add_two [TopologicalSpace R] {t : ℕ → R⟦X⟧}
    (ht : ∀ d k, d + 1 ≤ k → X ^ (d + 1) ∣ t k) :
    HasSum t (mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2), t k)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [coeff_mk, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hle : d + 1 ≤ k := by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hk); omega
  exact X_pow_dvd_iff.mp (ht d k hle) d (Nat.lt_succ_self d)

private lemma map_mk_sum_range_add_two {S : Type*} [CommRing S] (φ : R →+* S) (t : ℕ → R⟦X⟧) :
    map φ (mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2), t k)) =
      mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2), map φ (t k)) := by
  ext d; rw [coeff_map, coeff_mk, coeff_mk, ← coeff_map, map_sum]

private lemma constantCoeff_mk_sum_range_add_two {t : ℕ → R⟦X⟧} (ht : ∀ k, 1 ≤ k → X ∣ t k) :
    constantCoeff (mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2), t k)) = constantCoeff (t 0) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, map_sum, Finset.sum_range_succ,
    Finset.sum_range_one, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    X_dvd_iff.mp (ht 1 le_rfl), add_zero]

private lemma X_pow_dvd_mk_sum_range_add_two_sub {t : ℕ → R⟦X⟧}
    (ht : ∀ d k, d + 1 ≤ k → X ^ (d + 1) ∣ t k) (d : ℕ) :
    X ^ (d + 1) ∣
      (mk fun n ↦ coeff n (∑ k ∈ Finset.range (n + 2), t k)) - ∑ k ∈ Finset.range (d + 2), t k := by
  refine X_pow_dvd_sub_of_coeff_eq' fun e he ↦ ?_
  rw [coeff_mk, map_sum, map_sum]
  refine Finset.sum_subset (Finset.range_mono (by omega : e + 2 ≤ d + 2)) fun k _ hk ↦ ?_
  have hle : e + 1 ≤ k := by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hk); omega
  exact X_pow_dvd_iff.mp (ht e k hle) e (Nat.lt_succ_self e)

private lemma two_mul_tri_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))

private lemma le_two_mul_sq_sub (k : ℕ) : k ≤ 2 * k ^ 2 - k := by
  cases k with
  | zero => simp
  | succ m =>
    have : 2 * (m + 1) ≤ 2 * (m + 1) ^ 2 := by nlinarith
    omega

end Helpers

section GeorgeSeries

variable {R : Type*} [CommRing R]

/-- The `n`-th summand `X ^ (n ^ 2) * (C A; X^2)_n / (X^2; X^2)_n` of `georgeF`. -/
noncomputable def georgeFTerm (A : R) (n : ℕ) : R⟦X⟧ :=
  X ^ (n ^ 2) * qPochhammer (C A) (X ^ 2) n * invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1

lemma georgeFTerm_def (A : R) (n : ℕ) :
    georgeFTerm A n =
      X ^ (n ^ 2) * qPochhammer (C A) (X ^ 2) n * invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 :=
  rfl

/-- The `n`-th summand `X ^ (n ^ 2 + 2 * n) * (C A; X^2)_n / (X^2; X^2)_n` of `georgeG`. -/
noncomputable def georgeGTerm (A : R) (n : ℕ) : R⟦X⟧ :=
  X ^ (n ^ 2 + 2 * n) * qPochhammer (C A) (X ^ 2) n * invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1

lemma georgeGTerm_def (A : R) (n : ℕ) :
    georgeGTerm A n =
      X ^ (n ^ 2 + 2 * n) * qPochhammer (C A) (X ^ 2) n *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 := rfl

/-- The `k`-th summand `(-A)^k * X ^ (2 * k^2 + k) / ((X^2; X^2)_k * (-X; X^2)_{k + 1})` of
`hStarSum1`. -/
noncomputable def hStarSum1Term (A : R) (k : ℕ) : R⟦X⟧ :=
  C (-A) ^ k * X ^ (2 * k ^ 2 + k) *
    invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) (k + 1)) 1

lemma hStarSum1Term_def (A : R) (k : ℕ) :
    hStarSum1Term A k =
      C (-A) ^ k * X ^ (2 * k ^ 2 + k) *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) (k + 1)) 1 := rfl

/-- The `k`-th summand `(-A)^k * X ^ (2 * k^2 - k) / ((X^2; X^2)_k * (-X; X^2)_k)` of
`hStarSum2`. -/
noncomputable def hStarSum2Term (A : R) (k : ℕ) : R⟦X⟧ :=
  C (-A) ^ k * X ^ (2 * k ^ 2 - k) *
    invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) k) 1

lemma hStarSum2Term_def (A : R) (k : ℕ) :
    hStarSum2Term A k =
      C (-A) ^ k * X ^ (2 * k ^ 2 - k) *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) k) 1 := rfl

/-- The formal $q$-series $F(A; q) = \sum_{n \ge 0} \frac{q^{n^2} (A; q^2)_n}{(q^2; q^2)_n}$
defined purely algebraically via finite cutoffs over any commutative ring `R`. -/
noncomputable def georgeF (A : R) : R⟦X⟧ :=
  mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2), georgeFTerm A k)

lemma georgeF_def (A : R) :
    georgeF A = mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2), georgeFTerm A k) := rfl

/-- The formal $q$-series $G(A; q) = \sum_{n \ge 0} \frac{q^{n^2 + 2n} (A; q^2)_n}{(q^2; q^2)_n}$
defined purely algebraically via finite cutoffs over any commutative ring `R`. -/
noncomputable def georgeG (A : R) : R⟦X⟧ :=
  mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2), georgeGTerm A k)

lemma georgeG_def (A : R) :
    georgeG A = mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2), georgeGTerm A k) := rfl

/-- The first $H^\star$ summand series
$\sum_{k \ge 0} \frac{(-A)^k q^{2 k^2 + k}}{(q^2; q^2)_k (-q; q^2)_{k + 1}}$ defined purely
algebraically via finite cutoffs over any commutative ring `R`. -/
noncomputable def hStarSum1 (A : R) : R⟦X⟧ :=
  mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2), hStarSum1Term A k)

lemma hStarSum1_def (A : R) :
    hStarSum1 A = mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2), hStarSum1Term A k) := rfl

/-- The second $H^\star$ summand series
$\sum_{k \ge 0} \frac{(-A)^k q^{2 k^2 - k}}{(q^2; q^2)_k (-q; q^2)_k}$ defined purely
algebraically via finite cutoffs over any commutative ring `R`. -/
noncomputable def hStarSum2 (A : R) : R⟦X⟧ :=
  mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2), hStarSum2Term A k)

lemma hStarSum2_def (A : R) :
    hStarSum2 A = mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2), hStarSum2Term A k) := rfl

private lemma X_pow_dvd_georgeFTerm (A : R) {d k : ℕ} (hk : d + 1 ≤ k) :
    X ^ (d + 1) ∣ georgeFTerm A k :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (pow_dvd_pow (X : R⟦X⟧) (le_trans hk (Nat.le_self_pow two_ne_zero k))) _) _

private lemma X_pow_dvd_georgeGTerm (A : R) {d k : ℕ} (hk : d + 1 ≤ k) :
    X ^ (d + 1) ∣ georgeGTerm A k :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _) _

private lemma X_pow_dvd_hStarSum1Term (A : R) {d k : ℕ} (hk : d + 1 ≤ k) :
    X ^ (d + 1) ∣ hStarSum1Term A k :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _) _

private lemma X_pow_dvd_hStarSum2Term (A : R) {d k : ℕ} (hk : d + 1 ≤ k) :
    X ^ (d + 1) ∣ hStarSum2Term A k :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (pow_dvd_pow (X : R⟦X⟧) (le_trans hk (le_two_mul_sq_sub k))) _) _

/-- Coefficientwise convergence `HasSum (georgeFTerm A) (georgeF A)`. -/
theorem hasSum_georgeF [TopologicalSpace R] (A : R) : HasSum (georgeFTerm A) (georgeF A) :=
  hasSum_mk_sum_range_add_two fun _ _ hk ↦ X_pow_dvd_georgeFTerm A hk

/-- Over a Hausdorff ring `R`, `georgeF A = ∑' n, georgeFTerm A n`. -/
theorem georgeF_eq_tsum [TopologicalSpace R] [T2Space R] (A : R) :
    georgeF A = ∑' n : ℕ, georgeFTerm A n := (hasSum_georgeF A).tsum_eq.symm

/-- Coefficientwise convergence `HasSum (georgeGTerm A) (georgeG A)`. -/
theorem hasSum_georgeG [TopologicalSpace R] (A : R) : HasSum (georgeGTerm A) (georgeG A) :=
  hasSum_mk_sum_range_add_two fun _ _ hk ↦ X_pow_dvd_georgeGTerm A hk

/-- Over a Hausdorff ring `R`, `georgeG A = ∑' n, georgeGTerm A n`. -/
theorem georgeG_eq_tsum [TopologicalSpace R] [T2Space R] (A : R) :
    georgeG A = ∑' n : ℕ, georgeGTerm A n := (hasSum_georgeG A).tsum_eq.symm

/-- Coefficientwise convergence `HasSum (hStarSum1Term A) (hStarSum1 A)`. -/
theorem hasSum_hStarSum1 [TopologicalSpace R] (A : R) : HasSum (hStarSum1Term A) (hStarSum1 A) :=
  hasSum_mk_sum_range_add_two fun _ _ hk ↦ X_pow_dvd_hStarSum1Term A hk

/-- Over a Hausdorff ring `R`, `hStarSum1 A = ∑' k, hStarSum1Term A k`. -/
theorem hStarSum1_eq_tsum [TopologicalSpace R] [T2Space R] (A : R) :
    hStarSum1 A = ∑' k : ℕ, hStarSum1Term A k := (hasSum_hStarSum1 A).tsum_eq.symm

/-- Coefficientwise convergence `HasSum (hStarSum2Term A) (hStarSum2 A)`. -/
theorem hasSum_hStarSum2 [TopologicalSpace R] (A : R) : HasSum (hStarSum2Term A) (hStarSum2 A) :=
  hasSum_mk_sum_range_add_two fun _ _ hk ↦ X_pow_dvd_hStarSum2Term A hk

/-- Over a Hausdorff ring `R`, `hStarSum2 A = ∑' k, hStarSum2Term A k`. -/
theorem hStarSum2_eq_tsum [TopologicalSpace R] [T2Space R] (A : R) :
    hStarSum2 A = ∑' k : ℕ, hStarSum2Term A k := (hasSum_hStarSum2 A).tsum_eq.symm

lemma map_georgeFTerm {S : Type*} [CommRing S] (φ : R →+* S) (A : R) (n : ℕ) :
    map φ (georgeFTerm A n) = georgeFTerm (φ A) n := by
  rw [georgeFTerm_def, georgeFTerm_def, map_mul, map_mul, map_pow, map_X,
    map_qPochhammer, map_C, map_pow, map_X,
    map_invOfUnit φ (constantCoeff_qPochhammer_eq_one (by simp) n), map_qPochhammer, map_pow, map_X]

lemma map_georgeGTerm {S : Type*} [CommRing S] (φ : R →+* S) (A : R) (n : ℕ) :
    map φ (georgeGTerm A n) = georgeGTerm (φ A) n := by
  rw [georgeGTerm_def, georgeGTerm_def, map_mul, map_mul, map_pow, map_X,
    map_qPochhammer, map_C, map_pow, map_X,
    map_invOfUnit φ (constantCoeff_qPochhammer_eq_one (by simp) n), map_qPochhammer, map_pow, map_X]

lemma map_hStarSum1Term {S : Type*} [CommRing S] (φ : R →+* S) (A : R) (k : ℕ) :
    map φ (hStarSum1Term A k) = hStarSum1Term (φ A) k := by
  have hcc : constantCoeff (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
      qPochhammer (-X) (X ^ 2) (k + 1)) = 1 := by
    rw [map_mul, constantCoeff_qPochhammer_eq_one (by simp),
      constantCoeff_qPochhammer_eq_one (by simp), mul_one]
  rw [hStarSum1Term_def, hStarSum1Term_def, map_mul, map_mul, map_invOfUnit φ hcc]
  simp only [map_mul, map_pow, map_C, map_neg, map_X, map_qPochhammer]

lemma map_hStarSum2Term {S : Type*} [CommRing S] (φ : R →+* S) (A : R) (k : ℕ) :
    map φ (hStarSum2Term A k) = hStarSum2Term (φ A) k := by
  have hcc : constantCoeff (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
      qPochhammer (-X) (X ^ 2) k) = 1 := by
    rw [map_mul, constantCoeff_qPochhammer_eq_one (by simp),
      constantCoeff_qPochhammer_eq_one (by simp), mul_one]
  rw [hStarSum2Term_def, hStarSum2Term_def, map_mul, map_mul, map_invOfUnit φ hcc]
  simp only [map_mul, map_pow, map_C, map_neg, map_X, map_qPochhammer]

/-- Every ring homomorphism `φ : R →+* S` commutes with `georgeF`. -/
theorem map_georgeF {S : Type*} [CommRing S] (φ : R →+* S) (A : R) :
    map φ (georgeF A) = georgeF (φ A) := by
  rw [georgeF_def, map_mk_sum_range_add_two]; simp_rw [map_georgeFTerm]; rfl

/-- Every ring homomorphism `φ : R →+* S` commutes with `georgeG`. -/
theorem map_georgeG {S : Type*} [CommRing S] (φ : R →+* S) (A : R) :
    map φ (georgeG A) = georgeG (φ A) := by
  rw [georgeG_def, map_mk_sum_range_add_two]; simp_rw [map_georgeGTerm]; rfl

/-- Every ring homomorphism `φ : R →+* S` commutes with `hStarSum1`. -/
theorem map_hStarSum1 {S : Type*} [CommRing S] (φ : R →+* S) (A : R) :
    map φ (hStarSum1 A) = hStarSum1 (φ A) := by
  rw [hStarSum1_def, map_mk_sum_range_add_two]; simp_rw [map_hStarSum1Term]; rfl

/-- Every ring homomorphism `φ : R →+* S` commutes with `hStarSum2`. -/
theorem map_hStarSum2 {S : Type*} [CommRing S] (φ : R →+* S) (A : R) :
    map φ (hStarSum2 A) = hStarSum2 (φ A) := by
  rw [hStarSum2_def, map_mk_sum_range_add_two]; simp_rw [map_hStarSum2Term]; rfl

@[simp, grind =] lemma constantCoeff_georgeF (A : R) : constantCoeff (georgeF A) = 1 := by
  rw [georgeF_def, constantCoeff_mk_sum_range_add_two fun k hk ↦ by
    simpa only [zero_add, pow_one] using X_pow_dvd_georgeFTerm A (d := 0) hk]
  simp [georgeFTerm_def, constantCoeff_invOfUnit]

@[simp, grind =] lemma constantCoeff_georgeG (A : R) : constantCoeff (georgeG A) = 1 := by
  rw [georgeG_def, constantCoeff_mk_sum_range_add_two fun k hk ↦ by
    simpa only [zero_add, pow_one] using X_pow_dvd_georgeGTerm A (d := 0) hk]
  simp [georgeGTerm_def, constantCoeff_invOfUnit]

@[simp, grind =] lemma constantCoeff_hStarSum1 (A : R) : constantCoeff (hStarSum1 A) = 1 := by
  rw [hStarSum1_def, constantCoeff_mk_sum_range_add_two fun k hk ↦ by
    simpa only [zero_add, pow_one] using X_pow_dvd_hStarSum1Term A (d := 0) hk]
  simp [hStarSum1Term_def, constantCoeff_invOfUnit]

@[simp, grind =] lemma constantCoeff_hStarSum2 (A : R) : constantCoeff (hStarSum2 A) = 1 := by
  rw [hStarSum2_def, constantCoeff_mk_sum_range_add_two fun k hk ↦ by
    simpa only [zero_add, pow_one] using X_pow_dvd_hStarSum2Term A (d := 0) hk]
  simp [hStarSum2Term_def, constantCoeff_invOfUnit]

@[simp, grind =] lemma hStarSum1_zero : hStarSum1 (0 : R) = invOfUnit (1 + (X : R⟦X⟧)) 1 := by
  ext d; rw [hStarSum1_def, coeff_mk, Finset.sum_eq_single 0]
  · simp [hStarSum1Term_def]
  · intro k _ hk; simp [hStarSum1Term_def, zero_pow hk]
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

@[simp, grind =] lemma hStarSum2_zero : hStarSum2 (0 : R) = 1 := by
  ext d; rw [hStarSum2_def, coeff_mk, Finset.sum_eq_single 0]
  · simp [hStarSum2Term_def, invOfUnit_one]
  · intro k _ hk; simp [hStarSum2Term_def, zero_pow hk]
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

private lemma qBinom_mul_invOfUnit_qPochhammer_sq {n k : ℕ} (hk : k ≤ n) :
    qBinom ((X : R⟦X⟧) ^ 2) n k * invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 =
      invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k) 1 *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (n - k)) 1 := by
  have hcc : ∀ m : ℕ, constantCoeff (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) m) = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp)
  have hu : IsUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
      qPochhammer (X ^ 2) (X ^ 2) (n - k)) := by
    rw [isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
  refine hu.mul_left_cancel ?_
  set P : ℕ → R⟦X⟧ := fun m ↦ qPochhammer (X ^ 2) (X ^ 2) m
  calc
    P k * P (n - k) * (qBinom (X ^ 2) n k * invOfUnit (P n) 1)
      = (qBinom (X ^ 2) n k * P k * P (n - k)) * invOfUnit (P n) 1 := by ring
    _ = 1 := by rw [qBinom_mul_qPochhammer_mul_qPochhammer (X ^ 2) hk, mul_invOfUnit _ 1 (hcc n)]
    _ = (P k * invOfUnit (P k) 1) * (P (n - k) * invOfUnit (P (n - k)) 1) := by
      rw [mul_invOfUnit _ 1 (hcc k), mul_invOfUnit _ 1 (hcc (n - k)), mul_one]
    _ = P k * P (n - k) * (invOfUnit (P k) 1 * invOfUnit (P (n - k)) 1) := by ring

private lemma george_exp_identity (c k m : ℕ) :
    (k + m) ^ 2 + 2 * c * (k + m) + 2 * (k * (k - 1) / 2) =
      (2 * k ^ 2 + 2 * c * k - k) + (2 * (k + c) + 1) * m + 2 * (m * (m - 1) / 2) := by
  rw [two_mul_tri_pred k, two_mul_tri_pred m]
  cases k with
  | zero =>
    cases m with
    | zero => simp
    | succ m' => simp only [Nat.add_sub_cancel, zero_add, mul_zero, Nat.zero_sub]; ring
  | succ k' =>
    have hsub : 2 * (k' + 1) ^ 2 + 2 * c * (k' + 1) - (k' + 1) =
        (k' + 1) * (2 * k' + 1 + 2 * c) := by
      have : 2 * (k' + 1) ^ 2 + 2 * c * (k' + 1) =
          (k' + 1) * (2 * k' + 1 + 2 * c) + (k' + 1) := by ring
      omega
    rw [hsub, Nat.add_sub_cancel]
    cases m with
    | zero => ring
    | succ m' => simp only [Nat.add_sub_cancel]; ring

private lemma george_term_expand (A : R) (c n : ℕ) :
    (X : R⟦X⟧) ^ (n ^ 2 + 2 * c * n) * qPochhammer (C A) (X ^ 2) n *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1 =
      ∑ k ∈ Finset.range (n + 1),
        C (-A) ^ k * X ^ (2 * k ^ 2 + 2 * c * k - k) *
          invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k) 1 *
          ((X ^ (2 * (k + c) + 1)) ^ (n - k) *
            ((X : R⟦X⟧) ^ 2) ^ ((n - k) * (n - k - 1) / 2) *
            invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (n - k)) 1) := by
  have hpoch : qPochhammer (C A) ((X : R⟦X⟧) ^ 2) n =
      ∏ i ∈ Finset.range n, (1 + C (-A) * (X ^ 2) ^ i) := by
    rw [qPochhammer_def]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [map_neg, neg_mul, sub_eq_add_neg]
  rw [hpoch, prod_one_add_mul_pow (X ^ 2) (C (-A)) n, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  set P2 : ℕ → R⟦X⟧ := fun m ↦ invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1
  have hexp : n ^ 2 + 2 * c * n + 2 * (k * (k - 1) / 2) =
      (2 * k ^ 2 + 2 * c * k - k) + (2 * (k + c) + 1) * (n - k) +
        2 * ((n - k) * (n - k - 1) / 2) := by
    have h := george_exp_identity c k (n - k); rwa [Nat.add_sub_of_le hkn] at h
  calc
    X ^ (n ^ 2 + 2 * c * n) *
        (qBinom (X ^ 2) n k * (X ^ 2) ^ (k * (k - 1) / 2) * C (-A) ^ k) * P2 n
      = C (-A) ^ k * (X ^ (n ^ 2 + 2 * c * n) * (X ^ 2) ^ (k * (k - 1) / 2)) *
          (qBinom (X ^ 2) n k * P2 n) := by ring
    _ = C (-A) ^ k * X ^ (n ^ 2 + 2 * c * n + 2 * (k * (k - 1) / 2)) *
          (P2 k * P2 (n - k)) := by
      rw [← pow_mul, ← pow_add, qBinom_mul_invOfUnit_qPochhammer_sq hkn]
    _ = C (-A) ^ k * X ^ (2 * k ^ 2 + 2 * c * k - k) * P2 k *
          ((X ^ (2 * (k + c) + 1)) ^ (n - k) * ((X : R⟦X⟧) ^ 2) ^ ((n - k) * (n - k - 1) / 2) *
            P2 (n - k)) := by rw [hexp, pow_add, pow_add, pow_mul, pow_mul]; ring

private lemma george_master_aux (A : R) (c : ℕ) :
    (mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 2),
        (X : R⟦X⟧) ^ (n ^ 2 + 2 * c * n) * qPochhammer (C A) (X ^ 2) n *
          invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1)) =
      qPochInf (-X) (X ^ 2) *
        mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2),
          C (-A) ^ k * X ^ (2 * k ^ 2 + 2 * c * k - k) *
            invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) (k + c)) 1) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  set P2 : ℕ → R⟦X⟧ := fun m ↦ invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1
  set Q : ℕ → R⟦X⟧ := fun m ↦ invOfUnit (qPochhammer (-X) (X ^ 2) m) 1
  set E : R⟦X⟧ := qPochInf (-X) (X ^ 2)
  set H : R⟦X⟧ := mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2),
    C (-A) ^ k * X ^ (2 * k ^ 2 + 2 * c * k - k) *
      invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) (k + c)) 1)
  ext d; rw [coeff_mk]; simp_rw [george_term_expand A c]
  let F : ℕ × ℕ → R⟦X⟧ := fun p ↦
    C (-A) ^ p.1 * X ^ (2 * p.1 ^ 2 + 2 * c * p.1 - p.1) * P2 p.1 *
      ((X ^ (2 * (p.1 + c) + 1)) ^ p.2 * ((X : R⟦X⟧) ^ 2) ^ (p.2 * (p.2 - 1) / 2) * P2 p.2)
  have hrect : X ^ (d + 1) ∣
      (∑ n ∈ Finset.range (d + 2), ∑ k ∈ Finset.range (n + 1), F (k, n - k)) -
      ∑ k ∈ Finset.range (d + 2), C (-A) ^ k * X ^ (2 * k ^ 2 + 2 * c * k - k) * P2 k *
        ∑ m ∈ Finset.range (d + 2),
          (X ^ (2 * (k + c) + 1)) ^ m * ((X : R⟦X⟧) ^ 2) ^ (m * (m - 1) / 2) * P2 m := by
    have htri : (∑ n ∈ Finset.range (d + 2), ∑ k ∈ Finset.range (n + 1), F (k, n - k)) =
        ∑ p ∈ (Finset.range (d + 2) ×ˢ Finset.range (d + 2)).filter
          (fun p ↦ p.1 + p.2 ≤ d + 1), F p := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij' (fun s ↦ (s.2, s.1 - s.2)) (fun p ↦ ⟨p.1 + p.2, p.1⟩)
        (fun s hs ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hs; simp; omega)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp; simp; omega)
        (fun s hs ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hs
          exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl))
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          exact Prod.ext rfl (by dsimp only; omega))
        (fun _ _ ↦ rfl)
    have hsq : (∑ k ∈ Finset.range (d + 2), C (-A) ^ k * X ^ (2 * k ^ 2 + 2 * c * k - k) * P2 k *
        ∑ m ∈ Finset.range (d + 2),
          (X ^ (2 * (k + c) + 1)) ^ m * ((X : R⟦X⟧) ^ 2) ^ (m * (m - 1) / 2) * P2 m) =
        ∑ p ∈ Finset.range (d + 2) ×ˢ Finset.range (d + 2), F p := by
      rw [Finset.sum_product]; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    rw [htri, hsq, ← Finset.sum_sdiff (Finset.filter_subset (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ d + 1)
      (Finset.range (d + 2) ×ˢ Finset.range (d + 2))), sub_add_cancel_right]
    refine dvd_neg.mpr (Finset.dvd_sum fun p hp ↦ ?_)
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hp1 : p.1 ≤ 2 * p.1 ^ 2 + 2 * c * p.1 - p.1 := by
      have := le_two_mul_sq_sub p.1; omega
    have hp2 : p.2 ≤ (2 * (p.1 + c) + 1) * p.2 := Nat.le_mul_of_pos_left p.2 (by omega)
    dsimp only [F]; rw [← pow_mul]
    have hX : (X : R⟦X⟧) ^ (d + 1) ∣ (X : R⟦X⟧) ^ (2 * p.1 ^ 2 + 2 * c * p.1 - p.1) *
        (X : R⟦X⟧) ^ ((2 * (p.1 + c) + 1) * p.2) := by
      rw [← pow_add]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)
    rw [show C (-A) ^ p.1 * X ^ (2 * p.1 ^ 2 + 2 * c * p.1 - p.1) * P2 p.1 *
        (X ^ ((2 * (p.1 + c) + 1) * p.2) * ((X : R⟦X⟧) ^ 2) ^ (p.2 * (p.2 - 1) / 2) * P2 p.2) =
      (X ^ (2 * p.1 ^ 2 + 2 * c * p.1 - p.1) * X ^ ((2 * (p.1 + c) + 1) * p.2)) *
        (C (-A) ^ p.1 * P2 p.1 * (((X : R⟦X⟧) ^ 2) ^ (p.2 * (p.2 - 1) / 2) * P2 p.2)) by ring]
    exact dvd_mul_of_dvd_left hX _
  have hmid : X ^ (d + 1) ∣
      (∑ k ∈ Finset.range (d + 2), C (-A) ^ k * X ^ (2 * k ^ 2 + 2 * c * k - k) * P2 k *
        ∑ m ∈ Finset.range (d + 2),
          (X ^ (2 * (k + c) + 1)) ^ m * ((X : R⟦X⟧) ^ 2) ^ (m * (m - 1) / 2) * P2 m) -
      E * ∑ k ∈ Finset.range (d + 2), C (-A) ^ k * X ^ (2 * k ^ 2 + 2 * c * k - k) *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) (k + c)) 1 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun k _ ↦ ?_
    have hP2Q : P2 k * Q (k + c) =
        invOfUnit (qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) k *
          qPochhammer (-X) (X ^ 2) (k + c)) 1 :=
      invOfUnit_mul_invOfUnit (constantCoeff_qPochhammer_eq_one (by simp) k)
        (constantCoeff_qPochhammer_eq_one (by simp) (k + c))
    have hshift : qPochInf (-(X : R⟦X⟧) ^ (2 * (k + c) + 1)) (X ^ 2) = Q (k + c) * E := by
      have hcc := constantCoeff_qPochhammer_eq_one (a := (-X : R⟦X⟧)) (q := X ^ 2) (by simp) (k + c)
      refine (isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
      rw [← mul_assoc, mul_invOfUnit _ 1 hcc, one_mul]
      have hfac := qPochInf_eq_qPochhammer_mul (-X : R⟦X⟧) (q := X ^ 2) (by simp) (k + c)
      rw [neg_mul, ← pow_mul, ← pow_succ'] at hfac; exact hfac.symm
    have heuler : HasSum (fun m : ℕ ↦
        (X ^ (2 * (k + c) + 1)) ^ m * ((X : R⟦X⟧) ^ 2) ^ (m * (m - 1) / 2) * P2 m)
        (Q (k + c) * E) := by
      have h := hasSum_euler_qExp_base (u := (X : R⟦X⟧) ^ (2 * (k + c) + 1)) (q := X ^ 2) (by simp)
      have hprod : (∏' j : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (k + c) + 1) * ((X : R⟦X⟧) ^ 2) ^ j)) =
          Q (k + c) * E := by
        rw [← hshift, qPochInf_eq_tprod _ (by simp)]
        congr 1; funext j; rw [neg_mul, sub_neg_eq_add]
      rw [hprod] at h
      exact h.congr_fun fun m ↦ by simp only [P2, qPochhammer_self_eq_prod_range]
    have htail : X ^ (d + 1) ∣
        (∑ m ∈ Finset.range (d + 2),
          (X ^ (2 * (k + c) + 1)) ^ m * ((X : R⟦X⟧) ^ 2) ^ (m * (m - 1) / 2) * P2 m) -
        Q (k + c) * E := by
      rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
      exact (hasSum_sum_of_ne_finset_zero fun m hm ↦ by
        have hmle : d + 2 ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm)
        have hdiv : X ^ (d + 1) ∣
            (X ^ (2 * (k + c) + 1)) ^ m * ((X : R⟦X⟧) ^ 2) ^ (m * (m - 1) / 2) * P2 m := by
          rw [← pow_mul]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _) _
        exact X_pow_dvd_iff.mp hdiv e he).unique
          ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp heuler e)
    rw [show E * (C (-A) ^ k * X ^ (2 * k ^ 2 + 2 * c * k - k) *
          invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) (k + c)) 1) =
        C (-A) ^ k * X ^ (2 * k ^ 2 + 2 * c * k - k) * P2 k * (Q (k + c) * E) by
      rw [← hP2Q]; ring, ← mul_sub]
    exact dvd_mul_of_dvd_right htail _
  have hlast : X ^ (d + 1) ∣
      E * (∑ k ∈ Finset.range (d + 2), C (-A) ^ k * X ^ (2 * k ^ 2 + 2 * c * k - k) *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) (k + c)) 1) -
      E * H := by
    rw [← mul_sub]; refine dvd_mul_of_dvd_right (dvd_neg.mp ?_) E; rw [neg_sub]
    exact X_pow_dvd_mk_sum_range_add_two_sub (fun _ k hk ↦
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow (X : R⟦X⟧) (by have := le_two_mul_sq_sub k; omega)) _) _) d
  exact coeff_eq_of_X_pow_dvd_sub' (by
    simpa only [sub_add_sub_cancel] using dvd_add (dvd_add hrect hmid) hlast)

/-- Master algebraic identity $F(A; q) = (-q; q^2)_\infty \cdot \mathrm{hStarSum2}(A)$ over any
commutative ring `R`. -/
theorem georgeF_eq_qPochInf_mul_hStarSum2 (A : R) :
    georgeF A = qPochInf (-X) (X ^ 2) * hStarSum2 A := by
  simpa only [georgeF_def, georgeFTerm_def, hStarSum2_def, hStarSum2Term_def,
    Nat.mul_zero, Nat.zero_mul, add_zero] using george_master_aux A 0

/-- Master algebraic identity $G(A; q) = (-q; q^2)_\infty \cdot \mathrm{hStarSum1}(A)$ over any
commutative ring `R`. -/
theorem georgeG_eq_qPochInf_mul_hStarSum1 (A : R) :
    georgeG A = qPochInf (-X) (X ^ 2) * hStarSum1 A := by
  have h := george_master_aux A 1
  have h1 : (mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 2),
      (X : R⟦X⟧) ^ (n ^ 2 + 2 * 1 * n) * qPochhammer (C A) (X ^ 2) n *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) n) 1)) = georgeG A := by
    rfl
  have h2 : (mk fun d ↦ coeff d (∑ k ∈ Finset.range (d + 2),
      C (-A) ^ k * X ^ (2 * k ^ 2 + 2 * 1 * k - k) *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) (k + 1)) 1)) =
      hStarSum1 A := by
    ext d; rw [hStarSum1_def, coeff_mk, coeff_mk]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hStarSum1Term_def, show 2 * k ^ 2 + 2 * 1 * k - k = 2 * k ^ 2 + k by omega]
  rwa [h1, h2] at h

private lemma prod_one_sub_neg_X_pow_two_mul (k : ℕ) :
    (∏ i ∈ Finset.range (2 * k), (1 - (-X : R⟦X⟧) ^ (i + 1))) =
      qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, qPochhammer_succ_right, qPochhammer_succ_right]
    have hodd : (-X : R⟦X⟧) ^ (2 * k + 1) = -X * (X ^ 2) ^ k := by
      rw [Odd.neg_pow ⟨k, rfl⟩, ← pow_mul, neg_mul, ← pow_succ']
    have heven : (-X : R⟦X⟧) ^ (2 * k + 1 + 1) = X ^ 2 * (X ^ 2) ^ k := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Even.neg_pow ⟨k + 1, by omega⟩,
        pow_mul, pow_succ']
    rw [hodd, heven]; ring

private lemma prod_one_sub_neg_X_pow_two_mul_add_one (k : ℕ) :
    (∏ i ∈ Finset.range (2 * k + 1), (1 - (-X : R⟦X⟧) ^ (i + 1))) =
      qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) (k + 1) := by
  rw [Finset.prod_range_succ, prod_one_sub_neg_X_pow_two_mul, qPochhammer_succ_right, mul_assoc]
  congr 2; rw [Odd.neg_pow ⟨k, rfl⟩, ← pow_mul, neg_mul, ← pow_succ']

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    (∑ m ∈ Finset.range (2 * N), f m) =
      (∑ k ∈ Finset.range N, f (2 * k)) + ∑ k ∈ Finset.range N, f (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]; abel

private lemma neg_one_pow_two_mul_sq_sub (k : ℕ) :
    (-1 : R⟦X⟧) ^ (2 * k ^ 2 - k) = (-1 : R⟦X⟧) ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    have hsum : 2 * (m + 1) ^ 2 - (m + 1) + (m + 1) = 2 * (m + 1) ^ 2 := by
      have : m + 1 ≤ 2 * (m + 1) ^ 2 := by nlinarith
      omega
    have hmul : (-1 : R⟦X⟧) ^ (2 * (m + 1) ^ 2 - (m + 1)) * (-1) ^ (m + 1) = 1 := by
      rw [← pow_add, hsum, Even.neg_one_pow ⟨(m + 1) ^ 2, by ring⟩]
    have hsq : (-1 : R⟦X⟧) ^ (m + 1) * (-1) ^ (m + 1) = 1 := by
      rw [← pow_add, Even.neg_one_pow ⟨m + 1, rfl⟩]
    calc
      (-1 : R⟦X⟧) ^ (2 * (m + 1) ^ 2 - (m + 1))
        = (-1 : R⟦X⟧) ^ (2 * (m + 1) ^ 2 - (m + 1)) * ((-1) ^ (m + 1) * (-1) ^ (m + 1)) := by
          rw [hsq, mul_one]
      _ = ((-1 : R⟦X⟧) ^ (2 * (m + 1) ^ 2 - (m + 1)) * (-1) ^ (m + 1)) * (-1) ^ (m + 1) := by ring
      _ = (-1 : R⟦X⟧) ^ (m + 1) := by rw [hmul, one_mul]

private lemma neg_one_pow_two_mul_sq_add (k : ℕ) :
    (-1 : R⟦X⟧) ^ (2 * k ^ 2 + k) = (-1 : R⟦X⟧) ^ k := by
  rw [pow_add, Even.neg_one_pow ⟨k ^ 2, by ring⟩, one_mul]

private lemma qPochInf_neg_eq_hStarSum2_add_C_mul_hStarSum1 (s : R) :
    qPochInf (-C s) (-X) = hStarSum2 (s ^ 2) + C s * hStarSum1 (s ^ 2) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  let f : ℕ → R⟦X⟧ := fun m ↦
    C s ^ m * (-X : R⟦X⟧) ^ (m * (m - 1) / 2) *
      invOfUnit (∏ i ∈ Finset.range m, (1 - (-X : R⟦X⟧) ^ (i + 1))) 1
  have heuler : HasSum f (qPochInf (-C s) (-X)) := by
    have h := hasSum_euler_qExp_base (u := C s) (q := (-X : R⟦X⟧)) (by simp)
    have hprod : (∏' n : ℕ, (1 + C s * (-X : R⟦X⟧) ^ n)) = qPochInf (-C s) (-X) := by
      rw [qPochInf_eq_tprod (-C s) (by simp)]; congr 1; funext n; rw [neg_mul, sub_neg_eq_add]
    rwa [hprod] at h
  have hcs : C s ^ 2 * (-1 : R⟦X⟧) = C (-(s ^ 2)) := by rw [map_neg, map_pow]; ring
  have heven : ∀ k : ℕ, f (2 * k) = hStarSum2Term (s ^ 2) k := fun k ↦ by
    have hexp : 2 * k * (2 * k - 1) / 2 = 2 * k ^ 2 - k := by
      cases k with
      | zero => rfl
      | succ m =>
        rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
          show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        have : (m + 1) * (2 * m + 1) + (m + 1) = 2 * (m + 1) ^ 2 := by ring
        omega
    simp only [f, hStarSum2Term_def, hexp, prod_one_sub_neg_X_pow_two_mul]
    rw [neg_pow, neg_one_pow_two_mul_sq_sub, pow_mul]
    calc
      (C s ^ 2) ^ k * ((-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2 - k)) *
          invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) k) 1
        = ((C s ^ 2) ^ k * (-1 : R⟦X⟧) ^ k) * X ^ (2 * k ^ 2 - k) *
            invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) k) 1 := by ring
      _ = _ := by rw [← mul_pow, hcs]
  have hodd : ∀ k : ℕ, f (2 * k + 1) = C s * hStarSum1Term (s ^ 2) k := fun k ↦ by
    have hexp : (2 * k + 1) * (2 * k + 1 - 1) / 2 = 2 * k ^ 2 + k := by
      rw [Nat.add_sub_cancel, Nat.mul_comm (2 * k + 1) (2 * k), mul_assoc,
        Nat.mul_div_cancel_left _ (by omega : 0 < 2)]; ring
    simp only [f, hStarSum1Term_def, hexp, prod_one_sub_neg_X_pow_two_mul_add_one]
    rw [neg_pow, neg_one_pow_two_mul_sq_add, pow_succ', pow_mul]
    calc
      C s * (C s ^ 2) ^ k * ((-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2 + k)) *
          invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) (k + 1)) 1
        = C s * (((C s ^ 2) ^ k * (-1 : R⟦X⟧) ^ k) * X ^ (2 * k ^ 2 + k) *
            invOfUnit (qPochhammer (X ^ 2) (X ^ 2) k * qPochhammer (-X) (X ^ 2) (k + 1)) 1) := by
          ring
      _ = _ := by rw [← mul_pow, hcs]
  ext d
  have hcoeff : coeff d (qPochInf (-C s) (-X)) =
      coeff d (∑ m ∈ Finset.range (2 * (d + 2)), f m) := by
    rw [map_sum]
    have hfin : HasSum (fun m ↦ coeff d (f m))
        (∑ m ∈ Finset.range (2 * (d + 2)), coeff d (f m)) := by
      refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
      have hmle : 2 * (d + 2) ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm)
      have hge : d + 1 ≤ m * (m - 1) / 2 := by
        have := two_mul_tri_pred m
        have : (2 * d + 4) * (2 * d + 3) ≤ m * (m - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith
      have hdvd : X ^ (d + 1) ∣ f m := by
        refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
        rw [neg_pow]; exact dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hge) _
      exact X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self d)
    exact ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp heuler d).unique hfin
  rw [hcoeff, sum_range_two_mul]
  simp_rw [heven, hodd, ← Finset.mul_sum]
  rw [map_add, coeff_C_mul, map_add, coeff_C_mul, hStarSum2_def, hStarSum1_def, coeff_mk, coeff_mk]

/-- Euler's $q$-exponential even splitting
`(-s; -q)_\infty + (s; -q)_\infty = 2 * hStarSum2 (s ^ 2)` over any commutative ring `R`. -/
theorem qPochInf_neg_add_qPochInf_pos (s : R) :
    qPochInf (-C s) (-X) + qPochInf (C s) (-X) = 2 * hStarSum2 (s ^ 2) := by
  have h1 := qPochInf_neg_eq_hStarSum2_add_C_mul_hStarSum1 s
  have h2 := qPochInf_neg_eq_hStarSum2_add_C_mul_hStarSum1 (-s)
  simp only [map_neg, neg_neg, neg_sq] at h2; rw [h1, h2]; ring

/-- Euler's $q$-exponential odd splitting
`(-s; -q)_\infty - (s; -q)_\infty = 2 * C s * hStarSum1 (s ^ 2)` over any commutative ring `R`. -/
theorem qPochInf_neg_sub_qPochInf_pos (s : R) :
    qPochInf (-C s) (-X) - qPochInf (C s) (-X) = 2 * C s * hStarSum1 (s ^ 2) := by
  have h1 := qPochInf_neg_eq_hStarSum2_add_C_mul_hStarSum1 s
  have h2 := qPochInf_neg_eq_hStarSum2_add_C_mul_hStarSum1 (-s)
  simp only [map_neg, neg_neg, neg_sq] at h2; rw [h1, h2]; ring

/-- Denominator-free algebraic form of George's identity (1) over any commutative ring `R`:
`2 * georgeF (s ^ 2) = (-q; q^2)_\infty * ((-s; -q)_\infty + (s; -q)_\infty)`. -/
theorem two_mul_georgeF_sq (s : R) :
    2 * georgeF (s ^ 2) = qPochInf (-X) (X ^ 2) * (qPochInf (-C s) (-X) + qPochInf (C s) (-X)) := by
  rw [georgeF_eq_qPochInf_mul_hStarSum2, qPochInf_neg_add_qPochInf_pos]; ring

/-- Denominator-free algebraic form of George's identity (2) over any commutative ring `R`:
`2 * C s * georgeG (s ^ 2) = (-q; q^2)_\infty * ((-s; -q)_\infty - (s; -q)_\infty)`. -/
theorem two_mul_C_mul_georgeG_sq (s : R) :
    2 * C s * georgeG (s ^ 2) =
      qPochInf (-X) (X ^ 2) * (qPochInf (-C s) (-X) - qPochInf (C s) (-X)) := by
  rw [georgeG_eq_qPochInf_mul_hStarSum1, qPochInf_neg_sub_qPochInf_pos]; ring

end GeorgeSeries

section GeorgeFieldAndReal

/-- Field form of George's identity (1) over any field `K` with `2 ≠ 0`. -/
theorem georgeF_sq_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (s : K) :
    georgeF (s ^ 2) =
      C (2 : K)⁻¹ * qPochInf (-X) (X ^ 2) * (qPochInf (-C s) (-X) + qPochInf (C s) (-X)) := by
  have h := congrArg (C (2 : K)⁻¹ * ·) (two_mul_georgeF_sq s)
  have hinv : C (2 : K)⁻¹ * (2 : K⟦X⟧) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
  simpa only [← mul_assoc, hinv, one_mul] using h

/-- Field form of George's identity (2) over any field `K` with `2 ≠ 0` and `s ≠ 0`. -/
theorem georgeG_sq_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {s : K} (hs : s ≠ 0) :
    georgeG (s ^ 2) =
      C (2 * s)⁻¹ * qPochInf (-X) (X ^ 2) * (qPochInf (-C s) (-X) - qPochInf (C s) (-X)) := by
  have h := congrArg (C (2 * s)⁻¹ * ·) (two_mul_C_mul_georgeG_sq s)
  have hinv : C (2 * s)⁻¹ * (2 * C s) = (1 : K⟦X⟧) := by
    rw [← map_ofNat C 2, ← map_mul, ← map_mul, inv_mul_cancel₀ (mul_ne_zero h2 hs), map_one]
  simpa only [← mul_assoc, hinv, one_mul] using h

/-- Real specialization of George's identity (1) for `0 ≤ A` using `qPochInf`. -/
theorem georgeF_eq_real {A : ℝ} (hA : 0 ≤ A) :
    georgeF A =
      C (2 : ℝ)⁻¹ * qPochInf (-X) (X ^ 2) *
        (qPochInf (-C (Real.sqrt A)) (-X) + qPochInf (C (Real.sqrt A)) (-X)) := by
  simpa only [Real.sq_sqrt hA] using georgeF_sq_eq (K := ℝ) two_ne_zero (Real.sqrt A)

/-- Real specialization of George's identity (1) for `0 ≤ A` in `tsum`/`tprod` form. -/
theorem georgeF_tsum_eq_real {A : ℝ} (hA : 0 ≤ A) :
    (∑' n : ℕ, (X : ℝ⟦X⟧) ^ (n ^ 2) * qPochhammer (C A) (X ^ 2) n *
        (qPochhammer ((X : ℝ⟦X⟧) ^ 2) (X ^ 2) n)⁻¹) =
      C (2 : ℝ)⁻¹ * (∏' k : ℕ, (1 + (X : ℝ⟦X⟧) ^ (2 * k + 1))) *
        ((∏' k : ℕ, (1 + C (Real.sqrt A) * (-X : ℝ⟦X⟧) ^ k)) +
          (∏' k : ℕ, (1 - C (Real.sqrt A) * (-X : ℝ⟦X⟧) ^ k))) := by
  have hL : (∑' n : ℕ, (X : ℝ⟦X⟧) ^ (n ^ 2) * qPochhammer (C A) (X ^ 2) n *
      (qPochhammer ((X : ℝ⟦X⟧) ^ 2) (X ^ 2) n)⁻¹) = georgeF A := by
    rw [georgeF_eq_tsum]; congr 1; funext n
    rw [georgeFTerm_def, invOfUnit_eq' _ 1 (constantCoeff_qPochhammer_eq_one (by simp) n)]
  have hP : qPochInf (-C (Real.sqrt A)) (-X : ℝ⟦X⟧) =
      ∏' k : ℕ, (1 + C (Real.sqrt A) * (-X : ℝ⟦X⟧) ^ k) := by
    rw [qPochInf_eq_tprod _ (by simp)]; congr 1; funext k; rw [neg_mul, sub_neg_eq_add]
  rw [hL, georgeF_eq_real hA, qPochInf_neg_X_sq_eq_tprod, hP,
    qPochInf_eq_tprod (C (Real.sqrt A)) (by simp)]

/-- Real specialization of George's identity (2) for `0 < A` using `qPochInf`. -/
theorem georgeG_eq_real {A : ℝ} (hA : 0 < A) :
    georgeG A =
      C (2 * Real.sqrt A)⁻¹ * qPochInf (-X) (X ^ 2) *
        (qPochInf (-C (Real.sqrt A)) (-X) - qPochInf (C (Real.sqrt A)) (-X)) := by
  simpa only [Real.sq_sqrt hA.le] using
    georgeG_sq_eq (K := ℝ) two_ne_zero (Real.sqrt_ne_zero'.mpr hA)

/-- Real specialization of George's identity (2) for `0 < A` in `tsum`/`tprod` form. -/
theorem georgeG_tsum_eq_real {A : ℝ} (hA : 0 < A) :
    (∑' n : ℕ, (X : ℝ⟦X⟧) ^ (n ^ 2 + 2 * n) * qPochhammer (C A) (X ^ 2) n *
        (qPochhammer ((X : ℝ⟦X⟧) ^ 2) (X ^ 2) n)⁻¹) =
      C (2 * Real.sqrt A)⁻¹ * (∏' k : ℕ, (1 + (X : ℝ⟦X⟧) ^ (2 * k + 1))) *
        ((∏' k : ℕ, (1 + C (Real.sqrt A) * (-X : ℝ⟦X⟧) ^ k)) -
          (∏' k : ℕ, (1 - C (Real.sqrt A) * (-X : ℝ⟦X⟧) ^ k))) := by
  have hL : (∑' n : ℕ, (X : ℝ⟦X⟧) ^ (n ^ 2 + 2 * n) * qPochhammer (C A) (X ^ 2) n *
      (qPochhammer ((X : ℝ⟦X⟧) ^ 2) (X ^ 2) n)⁻¹) = georgeG A := by
    rw [georgeG_eq_tsum]; congr 1; funext n
    rw [georgeGTerm_def, invOfUnit_eq' _ 1 (constantCoeff_qPochhammer_eq_one (by simp) n)]
  have hP : qPochInf (-C (Real.sqrt A)) (-X : ℝ⟦X⟧) =
      ∏' k : ℕ, (1 + C (Real.sqrt A) * (-X : ℝ⟦X⟧) ^ k) := by
    rw [qPochInf_eq_tprod _ (by simp)]; congr 1; funext k; rw [neg_mul, sub_neg_eq_add]
  rw [hL, georgeG_eq_real hA, qPochInf_neg_X_sq_eq_tprod, hP,
    qPochInf_eq_tprod (C (Real.sqrt A)) (by simp)]

end GeorgeFieldAndReal

end Papers.arxiv_2312_02933

end
