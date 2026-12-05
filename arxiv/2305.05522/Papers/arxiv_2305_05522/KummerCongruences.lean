module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Goodman, "On Power Sums and the
   Kummer Congruences", arXiv:2305.05522, https://arxiv.org/abs/2305.05522v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.Supercongruence.Wolstenholme

import Papers.arxiv_2305_05522.Preliminaries
import Papers.arxiv_2305_05522.ShiftEquivariance
import Papers.arxiv_2305_05522.PowerSumLinearity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Kummer, Voronoi, and Kubota–Leopoldt Congruences (`arXiv:2305.05522`)

Proof of the Voronoi / Kubota–Leopoldt generalized Kummer congruences and the classical Kummer
congruences from power-sum linearity, under standard Lean axioms, following Samuel Goodman,
*"On Power Sums and the Kummer Congruences"* (`arXiv:2305.05522`).

## Main declarations

* `Papers.arxiv_2305_05522.kummer_case_one_step`,
  `Papers.arxiv_2305_05522.kummer_case_one`:
  inductive Case 1 ($v_p(r) < a$) step and iteration modulo $p^{a+1}$, canceling the $r = 2$ and
  $a = 1$, $p - 1 \mid r - 2$ discrepancies of Lemma 1.
* `Papers.arxiv_2305_05522.kummer_case_two_base`,
  `Papers.arxiv_2305_05522.kummer_case_three_branch`,
  `Papers.arxiv_2305_05522.kummer_ge_a`:
  Case 2 ($v_p(r) = a$) reduction and Case 3 ($v_p(r) \ge a$) branching step via Theorem 2.
* `Papers.arxiv_2305_05522.voronoi_kubota_leopoldt_kummer_congruence`:
  full Voronoi / Kubota–Leopoldt congruence
  $(1 - p^{r-1}) B_r / r \equiv (1 - p^{s-1}) B_s / s \pmod{p^{a+1}}$.
* `Papers.arxiv_2305_05522.kummer_congruence_classical`:
  classical Kummer congruence $B_r / r \equiv B_s / s \pmod p$.

## Source correspondence

* `main.tex`:
  - Introduction & Section "The proof of the congruences", Case 1–Case 3:
    `kummer_case_one_step`, `kummer_case_one`, `kummer_case_two_base`,
    `kummer_case_three_branch`, `kummer_ge_a`, `voronoi_kubota_leopoldt_kummer_congruence`,
    `kummer_congruence_classical`.

## Formalization Notes

None (the $r = 2$ and $a = 1, p - 1 \mid r - 2$ discrepancies of Lemma 1 cancel identically in
Case 1, while Cases 2 and 3 use only the unconditional modulus $p^{2a + v_p(r)}$ of Lemma 1).
-/

public section

namespace Papers.arxiv_2305_05522

open Finset Nat

/-! ### Exact Lemma 1 Discrepancy, Binomial, and Valuation Helpers -/

private lemma sum_Icc_sq_eq (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℚ) ^ 2) - (N : ℚ) * bernoulli 2 =
      (1 / 2 : ℚ) * (N : ℚ) ^ 2 + (1 / 3 : ℚ) * (N : ℚ) ^ 3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    push_cast; rw [bernoulli_two] at ih ⊢; linear_combination ih

private lemma prime_dvd_choose {p i : ℕ} (hp : p.Prime) (hi0 : 0 < i) (hip : i < p) :
    p ∣ p.choose i := by
  have hmul : i * p.choose i = p * (p - 1).choose (i - 1) := by
    have hraw := Nat.add_one_mul_choose_eq (p - 1) (i - 1)
    rw [show p - 1 + 1 = p by omega, show i - 1 + 1 = i by omega] at hraw; linarith
  exact (hp.coprime_iff_not_dvd.mpr fun hpi ↦ absurd (Nat.le_of_dvd hi0 hpi)
    (by omega)).dvd_of_dvd_mul_left ⟨(p - 1).choose (i - 1), hmul⟩

private lemma sum_Icc_choose_alt_zero {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : Odd p) :
    ∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) = 0 := by
  have hpow : (1 + (-1 : ℤ)) ^ p = 0 := by rw [add_neg_cancel, zero_pow (by omega)]
  rw [add_pow, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < p + 1)),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩ :
        p ∈ (Finset.range (p + 1)).erase 0),
    show ((Finset.range (p + 1)).erase 0).erase p = Finset.Icc 1 (p - 1) by
      ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega] at hpow
  simp only [pow_zero, one_mul, Nat.sub_zero, hp_odd.neg_one_pow, Nat.choose_zero_right,
    Nat.cast_one, Nat.sub_self, Nat.choose_self, one_pow, mul_one] at hpow
  have hsum_eq :
      ∑ i ∈ Finset.Icc 1 (p - 1), (-1 : ℤ) ^ (p - i) * (p.choose i : ℤ) =
        ∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith [hpow, hsum_eq]

private lemma sum_Icc_choose_alt_mul {p : ℕ} (hp3 : 3 ≤ p) :
    ∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) * (i : ℤ) = -(p : ℤ) := by
  have hpow : (1 + (-1 : ℤ)) ^ (p - 1) = 0 := by rw [add_neg_cancel, zero_pow (by omega)]
  rw [add_pow, show p - 1 + 1 = p by omega,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : p - 1 < p))] at hpow
  have htop :
      (1 : ℤ) ^ (p - 1) * (-1 : ℤ) ^ (p - 1 - (p - 1)) * ((p - 1).choose (p - 1) : ℤ) = 1 := by
    simp
  have h1 :
      ∑ j ∈ (Finset.range p).erase (p - 1),
        (1 : ℤ) ^ j * (-1 : ℤ) ^ (p - 1 - j) * ((p - 1).choose j : ℤ) =
      ∑ j ∈ Finset.range (p - 1), ((p - 1).choose j : ℤ) * (-1 : ℤ) ^ (p - 1 - j) := by
    rw [show (Finset.range p).erase (p - 1) = Finset.range (p - 1) by
      ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hbij :
      ∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) * (i : ℤ) =
      (p : ℤ) * ∑ j ∈ Finset.range (p - 1),
        ((p - 1).choose j : ℤ) * (-1 : ℤ) ^ (p - 1 - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun i _ ↦ i - 1) (fun j _ ↦ j + 1)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun i hi ↦ by have := Finset.mem_Icc.mp hi; omega)
      (fun j hj ↦ by have := Finset.mem_range.mp hj; omega) fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hmul : i * p.choose i = p * (p - 1).choose (i - 1) := by
      have hraw := Nat.add_one_mul_choose_eq (p - 1) (i - 1)
      rw [show p - 1 + 1 = p by omega, show i - 1 + 1 = i by omega] at hraw; linarith
    have hmulZ : (p.choose i : ℤ) * (i : ℤ) = (p : ℤ) * ((p - 1).choose (i - 1) : ℤ) := by
      exact_mod_cast (by linarith : p.choose i * i = p * (p - 1).choose (i - 1))
    rw [show p - i = p - 1 - (i - 1) by omega]
    linear_combination (-1 : ℤ) ^ (p - 1 - (i - 1)) * hmulZ
  have hS :
      ∑ j ∈ Finset.range (p - 1), ((p - 1).choose j : ℤ) * (-1 : ℤ) ^ (p - 1 - j) = -1 := by
    linarith [hpow, htop, h1]
  rw [hbij, hS]; ring

private lemma sum_Icc_pow_mul_pow_sub_one_pow {R : Type*} [CommRing R] {p : ℕ}
    (hp3 : 3 ≤ p) (hp_odd : Odd p) (N B E : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : R) ^ B * ((n : R) ^ E - 1) ^ p) =
      -(∑ n ∈ Finset.Icc 1 N, (n : R) ^ B) +
        (∑ n ∈ Finset.Icc 1 N, (n : R) ^ (B + p * E)) +
        ∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : R) * (-1 : R) ^ (p - i) *
          ∑ n ∈ Finset.Icc 1 N, (n : R) ^ (B + i * E) := by
  have hterm : ∀ n ∈ Finset.Icc 1 N, (n : R) ^ B * ((n : R) ^ E - 1) ^ p =
      ∑ i ∈ Finset.range (p + 1), (p.choose i : R) * (-1 : R) ^ (p - i) *
        (n : R) ^ (B + i * E) := fun n _ ↦ by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm E i, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < p + 1)),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩ :
        p ∈ (Finset.range (p + 1)).erase 0),
    show ((Finset.range (p + 1)).erase 0).erase p = Finset.Icc 1 (p - 1) by
      ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, hp_odd.neg_one_pow, one_mul,
    zero_mul, add_zero, Nat.choose_self, Nat.sub_self, pow_zero, neg_one_mul]
  rw [Finset.sum_neg_distrib, Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm]
  ring

private lemma isModIntegral_bernoulli_of_not_dvd {p r : ℕ} (hp : p.Prime) (hr_pos : 0 < r)
    (hr_even : Even r) (hndvd : ¬ ((p - 1) ∣ r)) : Rat.IsModIntegral p (bernoulli r) := by
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
  rw [show bernoulli r = (r : ℚ) * (bernoulli r / (r : ℚ)) by field_simp [hr0]]
  exact (Rat.isModIntegral_natCast p r).mul (isModIntegral_bernoulli_div hp hr_pos hr_even hndvd)

private lemma isModIntegral_prime_mul_bernoulli'_local {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (m : ℕ) : Rat.IsModIntegral p ((p : ℚ) * bernoulli' m) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [bernoulli'_one, mul_one_div]
    exact (Rat.isModIntegral_natCast p p).div_natCast two_ne_zero
      ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
  · rw [← bernoulli_eq_bernoulli'_of_ne_one hm1]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
    · rw [show k + k = 2 * k by omega] at hk; subst hk
      obtain ⟨Z, hZ⟩ := Bernoulli.vonStaudt_clausen k
      set S : ℚ := ∑ q ∈ Finset.range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ) / q
      have hB : (p : ℚ) * bernoulli (2 * k) = ((p : ℤ) * Z : ℤ) - (p : ℚ) * S := by
        have hZ' : bernoulli (2 * k) + S = (Z : ℚ) := hZ.symm
        push_cast; linear_combination (p : ℚ) * hZ'
      rw [hB, Finset.mul_sum]
      refine Rat.IsModIntegral.sub (Rat.isModIntegral_intCast p _)
        (Rat.isModIntegral_sum _ _ fun q hq ↦ ?_)
      obtain ⟨_, hq_prime, _⟩ := Finset.mem_filter.mp hq
      rcases eq_or_ne q p with rfl | hqp
      · rw [mul_one_div, div_self (Nat.cast_ne_zero.mpr hp.ne_zero)]
        exact Rat.isModIntegral_one q
      · rw [mul_one_div]
        exact (Rat.isModIntegral_natCast p p).div_natCast hq_prime.ne_zero
          ((Nat.coprime_primes hq_prime hp).mpr hqp)
    · have hm_gt : 1 < m := by obtain ⟨k, rfl⟩ := hodd; omega
      rw [bernoulli_eq_zero_of_odd hodd hm_gt, mul_zero]; exact Rat.isModIntegral_zero p

private lemma qModEq_prime_mul_bernoulli_neg_one {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hdvd : (p - 1) ∣ 2 * m) : Rat.QModEq p ((p : ℚ) * bernoulli (2 * m)) (-1) := by
  obtain ⟨Z, hZ⟩ := Bernoulli.vonStaudt_clausen m
  set F := (Finset.range (2 * m + 2)).filter (fun q ↦ q.Prime ∧ (q - 1) ∣ 2 * m)
  have hp_mem : p ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd (by omega) hdvd; omega), hp, hdvd⟩
  set S' : ℚ := ∑ q ∈ F.erase p, (1 : ℚ) / q
  have hB : (p : ℚ) * bernoulli (2 * m) + 1 = (p : ℚ) * ((Z : ℚ) - S') := by
    have hZ' : bernoulli (2 * m) + ((1 : ℚ) / p + S') = (Z : ℚ) := by
      rw [Finset.add_sum_erase F (fun q ↦ (1 : ℚ) / q) hp_mem]; exact hZ.symm
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    calc (p : ℚ) * bernoulli (2 * m) + 1 = (p : ℚ) * (bernoulli (2 * m) + (1 : ℚ) / p) := by
          field_simp [hp0]
      _ = (p : ℚ) * ((Z : ℚ) - S') := by linear_combination (p : ℚ) * hZ'
  have hS'_int : Rat.IsModIntegral p S' := Rat.isModIntegral_sum _ _ fun q hq ↦ by
    rw [Finset.mem_erase, Finset.mem_filter] at hq
    exact (Rat.isModIntegral_one p).div_natCast hq.2.2.1.ne_zero
      ((Nat.coprime_primes hq.2.2.1 hp).mpr hq.1)
  have hq0 : Rat.QModEq (p ^ 1) ((p : ℚ) ^ 1 * ((Z : ℚ) - S')) 0 :=
    Rat.qModEq_mul_prime_pow_zero ((Rat.isModIntegral_intCast p Z).sub hS'_int) (le_refl 1)
  rw [pow_one, pow_one, ← hB] at hq0
  exact (hq0.add (Rat.QModEq.refl p (-1))).congr (by ring) (by ring)

private lemma faulhaber_coeff_id {r j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    ((r + 1).choose (r - j) : ℚ) / (r + 1 : ℚ) =
      (r : ℚ) * ((r - 1).choose (j - 1) : ℚ) / ((j : ℚ) * (j + 1 : ℚ)) := by
  have hsymm : (r + 1).choose (r - j) = (r + 1).choose (j + 1) := by
    rw [← Nat.choose_symm (by omega : r - j ≤ r + 1), show r + 1 - (r - j) = j + 1 by omega]
  have h1 := Nat.add_one_mul_choose_eq r j
  have h2 : r * (r - 1).choose (j - 1) = r.choose j * j := by
    have hraw := Nat.add_one_mul_choose_eq (r - 1) (j - 1)
    rwa [show r - 1 + 1 = r by omega, show j - 1 + 1 = j by omega] at hraw
  have hnat :
      (r + 1).choose (j + 1) * (j * (j + 1)) = (r * (r - 1).choose (j - 1)) * (r + 1) := by
    calc (r + 1).choose (j + 1) * (j * (j + 1))
        = ((r + 1).choose (j + 1) * (j + 1)) * j := by ring
      _ = ((r + 1) * r.choose j) * j := by rw [← h1]
      _ = (r.choose j * j) * (r + 1) := by ring
      _ = (r * (r - 1).choose (j - 1)) * (r + 1) := by rw [← h2]
  rw [hsymm, div_eq_div_iff (ne_of_gt (by positivity : (0 : ℚ) < r + 1))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (ne_of_gt (by positivity : (0 : ℚ) < j + 1)))]
  exact_mod_cast hnat

private lemma padicValNat_mul_succ_add_three_le {p j : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hj : 3 ≤ j) : 3 + padicValNat p (j * (j + 1)) ≤ j := by
  have hp4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
  have hp5 : 5 ≤ p := by omega
  rw [Nat.padicValNat_def, ← Nat.factorization_def (j * (j + 1)) hp,
    Nat.factorization_mul (by omega) (by omega), Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_def j hp, Nat.factorization_def (j + 1) hp]
  have hcop : Nat.Coprime j (j + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right j)
  have hzero : multiplicity p j = 0 ∨ multiplicity p (j + 1) = 0 := by
    by_contra h; push Not at h
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
      (by
        simpa using (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mpr
          (Nat.pos_of_ne_zero h.1))
      (by
        simpa using (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mpr
          (Nat.pos_of_ne_zero h.2)))
  have hlin4 : ∀ m : ℕ, 1 ≤ m → m + 4 ≤ 5 ^ m := fun m hm ↦ by
    induction m with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · omega
      · have := ih (by omega); have : 5 ≤ 5 ^ n := Nat.le_self_pow hn0 5
        calc (n + 1) + 4 = (n + 4) + 1 := by omega
          _ ≤ 5 ^ n + 5 ^ n := by omega
          _ ≤ 5 ^ n * 5 := by omega
          _ = 5 ^ (n + 1) := (pow_succ 5 n).symm
  have haux : ∀ x : ℕ, 0 < x → multiplicity p x = 0 ∨ 4 + multiplicity p x ≤ x := by
    intro x hx0
    rcases eq_or_ne (multiplicity p x) 0 with hm0 | hm0
    · exact Or.inl hm0
    · right
      have hle := Nat.le_of_dvd hx0 (pow_multiplicity_dvd p x)
      have h5 := Nat.pow_le_pow_left hp5 (multiplicity p x)
      have hlin := hlin4 _ (Nat.pos_of_ne_zero hm0); omega
  rcases hzero with h0 | h0
  · rw [h0, zero_add]; rcases haux (j + 1) (by omega) with hm0 | hle <;> omega
  · rw [h0, add_zero]; rcases haux j (by omega) with hm0 | hle <;> omega

private lemma sum_Icc_prime_pow_qModEq_a1 {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr2 : 2 < r) (hr_even : Even r) :
    Rat.QModEq (p ^ 3) (∑ n ∈ Finset.Icc 1 p, (n : ℚ) ^ r)
      ((p : ℚ) * bernoulli r -
        if (p - 1) ∣ (r - 2) then ((r * (r - 1) : ℕ) : ℚ) / 6 * (p : ℚ) ^ 2 else 0) := by
  by_cases hdvd : (p - 1) ∣ (r - 2)
  · simp only [hdvd, ↓reduceIte]
    rw [show (∑ n ∈ Finset.Icc 1 p, (n : ℚ) ^ r) =
        ∑ n ∈ Finset.Ico 1 (p + 1), (n : ℚ) ^ r from rfl,
      sum_Ico_pow]
    obtain ⟨k, hk⟩ := hr_even
    have hr1 : r ≠ 1 := by omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_self r))]
    have hmain : bernoulli' r * ((r + 1).choose r : ℚ) * (p : ℚ) ^ (r + 1 - r) / (r + 1 : ℚ) =
        (p : ℚ) * bernoulli r := by
      rw [show r + 1 - r = 1 by omega, pow_one, Nat.choose_succ_self_right,
        ← bernoulli_eq_bernoulli'_of_ne_one hr1]
      push_cast; field_simp [ne_of_gt (by positivity : (0 : ℚ) < r + 1)]
    have hbij :
        (∑ x ∈ (Finset.range (r + 1)).erase r,
          bernoulli' x * ((r + 1).choose x : ℚ) * (p : ℚ) ^ (r + 1 - x) / (r + 1 : ℚ)) =
        ∑ j ∈ Finset.Ico 1 (r + 1),
          bernoulli' (r - j) * ((r + 1).choose (r - j) : ℚ) *
            (p : ℚ) ^ (j + 1) / (r + 1 : ℚ) :=
      Finset.sum_bij' (fun x _ ↦ r - x) (fun j _ ↦ r - j)
        (fun x hx ↦ Finset.mem_Ico.mpr (by
          have := (Finset.mem_erase.mp hx).1
          have := Finset.mem_range.mp (Finset.mem_erase.mp hx).2; omega))
        (fun j hj ↦ Finset.mem_erase.mpr ⟨by have := Finset.mem_Ico.mp hj; omega,
          Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega)⟩)
        (fun x hx ↦ by
          have := (Finset.mem_erase.mp hx).1
          have := Finset.mem_range.mp (Finset.mem_erase.mp hx).2; omega)
        (fun j hj ↦ by have := Finset.mem_Ico.mp hj; omega)
        (fun x hx ↦ by
          have := (Finset.mem_erase.mp hx).1
          have := Finset.mem_range.mp (Finset.mem_erase.mp hx).2
          rw [show r + 1 - x = (r - x) + 1 by omega, show r - (r - x) = x by omega])
    rw [hmain, hbij,
      ← Finset.add_sum_erase _ _
        (Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩ : 1 ∈ Finset.Ico 1 (r + 1)),
      ← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩ :
          2 ∈ (Finset.Ico 1 (r + 1)).erase 1)]
    have hT1 : bernoulli' (r - 1) * ((r + 1).choose (r - 1) : ℚ) * (p : ℚ) ^ (1 + 1) /
        (r + 1 : ℚ) = 0 := by
      have hr_odd : Odd (r - 1) := by
        rw [hk]; exact Nat.Even.sub_odd (by omega) ⟨k, rfl⟩ odd_one
      rw [bernoulli'_eq_zero_of_odd hr_odd (by omega), zero_mul, zero_mul, zero_div]
    have hT2 : Rat.QModEq (p ^ 3)
        (bernoulli' (r - 2) * ((r + 1).choose (r - 2) : ℚ) * (p : ℚ) ^ (2 + 1) / (r + 1 : ℚ))
        (-(((r * (r - 1) : ℕ) : ℚ) / 6 * (p : ℚ) ^ 2)) := by
      have hcoeff := faulhaber_coeff_id (r := r) (j := 2) (by omega) (by omega)
      have hB2 : bernoulli' (r - 2) = bernoulli (r - 2) :=
        (bernoulli_eq_bernoulli'_of_ne_one (by omega)).symm
      have hm_eq : r - 2 = 2 * (k - 1) := by omega
      have hqB := qModEq_prime_mul_bernoulli_neg_one hp (by omega : 0 < k - 1) (hm_eq ▸ hdvd)
      rw [← hm_eq] at hqB
      have hcop6 : (6 : ℕ).Coprime p := by
        simpa [show 2 * 3 = 6 by rfl] using
          ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_left
            ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
      have hfrac_int :=
        (Rat.isModIntegral_natCast p (r * (r - 1))).div_natCast (by norm_num) hcop6
      have hqB1 : Rat.QModEq (p ^ 1) ((p : ℚ) * bernoulli (r - 2)) (-1) := by
        simpa only [pow_one] using hqB
      have hq_scaled := hqB1.mul_prime_pow_modulus (k := 2) (m := 1) (le_refl 1)
      refine (hq_scaled.mul_right (hfrac_int.pow_right 3)).congr ?_ (by ring)
      rw [show 2 - 1 = 1 by rfl] at hcoeff; norm_num at hcoeff
      calc (p : ℚ) ^ 2 * ((p : ℚ) * bernoulli (r - 2)) * (((r * (r - 1) : ℕ) : ℚ) / 6)
          = bernoulli (r - 2) * ((r : ℚ) * ((r - 1 : ℕ) : ℚ) / 6) * (p : ℚ) ^ 3 := by
              rw [Nat.cast_mul]; ring
        _ = bernoulli' (r - 2) * (((r + 1).choose (r - 2) : ℚ) / (r + 1 : ℚ)) * (p : ℚ) ^ 3 := by
              rw [hB2, ← hcoeff]
        _ = bernoulli' (r - 2) * ((r + 1).choose (r - 2) : ℚ) * (p : ℚ) ^ (2 + 1) /
              (r + 1 : ℚ) := by ring
    have hrem : Rat.QModEq (p ^ 3)
        (∑ j ∈ ((Finset.Ico 1 (r + 1)).erase 1).erase 2,
          bernoulli' (r - j) * ((r + 1).choose (r - j) : ℚ) * (p : ℚ) ^ (j + 1) / (r + 1 : ℚ))
        0 := by
      rw [show (0 : ℚ) = ∑ _ ∈ ((Finset.Ico 1 (r + 1)).erase 1).erase 2, (0 : ℚ) by simp]
      refine Rat.QModEq.sum _ fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_Ico] at hj
      have hj0 : j * (j + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      obtain ⟨hj_decomp, hm'_cop⟩ := pow_padicValNat_mul_div_and_coprime hp hj0
      set vj := padicValNat p (j * (j + 1))
      set m' := (j * (j + 1)) / p ^ vj
      have hm'_ne : m' ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hj_decomp
        exact Nat.mul_ne_zero (by omega) (by omega) hj_decomp.symm
      have hbound := padicValNat_mul_succ_add_three_le hp hp3 (by omega : 3 ≤ j)
      have hpow_split : (p : ℚ) ^ (j + 1) = (p : ℚ) ^ (j - vj) * (p : ℚ) * (p : ℚ) ^ vj := by
        rw [← pow_succ, ← pow_add, show j - vj + 1 + vj = j + 1 by omega]
      have hj_q : ((j : ℚ) * (j + 1 : ℚ)) = ((p ^ vj : ℕ) : ℚ) * (m' : ℚ) := by
        exact_mod_cast hj_decomp.symm
      have hterm_eq :
          bernoulli' (r - j) * ((r + 1).choose (r - j) : ℚ) * (p : ℚ) ^ (j + 1) / (r + 1 : ℚ) =
          (p : ℚ) ^ (j - vj) * (((p : ℚ) * bernoulli' (r - j)) * (r : ℚ) *
            (((r - 1).choose (j - 1) : ℚ) / (m' : ℚ))) := by
        rw [show bernoulli' (r - j) * ((r + 1).choose (r - j) : ℚ) * (p : ℚ) ^ (j + 1) /
            (r + 1 : ℚ) = bernoulli' (r - j) * (((r + 1).choose (r - j) : ℚ) / (r + 1 : ℚ)) *
            (p : ℚ) ^ (j + 1) by ring,
          faulhaber_coeff_id (r := r) (j := j) (by omega) (by omega), hj_q, hpow_split]
        push_cast
        field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, Nat.cast_ne_zero.mpr hm'_ne]
      rw [hterm_eq]
      exact Rat.qModEq_mul_prime_pow_zero
        (((isModIntegral_prime_mul_bernoulli'_local hp hp3 (r - j)).mul
          (Rat.isModIntegral_natCast p r)).mul
          ((Rat.isModIntegral_natCast p ((r - 1).choose (j - 1))).div_natCast hm'_ne hm'_cop))
        (by omega : 3 ≤ j - vj)
    rw [hT1, zero_add]
    exact (((Rat.QModEq.refl (p ^ 3) ((p : ℚ) * bernoulli r)).add hT2).add hrem).congr
      (by ring) (by ring)
  · simp only [hdvd, ↓reduceIte, sub_zero]
    have hsucc := sum_Icc_pow_qModEq_bernoulli_succ hp hp3 (a := 1) (by omega) hr2 hr_even
      (Or.inr (Or.inl hdvd))
    simpa only [pow_one] using hsucc.of_dvd
      (pow_dvd_pow p (by omega : 3 ≤ 2 * 1 + padicValNat p r + 1))

private lemma padicValNat_add_pow_mul_eq {p a r c : ℕ} (hp : p.Prime) (hr_pos : 0 < r)
    (hva : padicValNat p r < a) : padicValNat p (r + p ^ a * c) = padicValNat p r := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p r
  have hdv_r : p ^ v ∣ r := by
    dsimp only [v]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p r
  have hndv_r : ¬ p ^ (v + 1) ∣ r := fun h ↦ by
    have hle := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hr_pos.ne').mp h
    rw [← Nat.padicValNat_def] at hle; omega
  have hdv_sum : p ^ v ∣ r + p ^ a * c :=
    dvd_add hdv_r (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) c)
  have hndv_sum : ¬ p ^ (v + 1) ∣ r + p ^ a * c := fun h ↦
    hndv_r ((Nat.dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) c)).mp h)
  have hge : v ≤ padicValNat p (r + p ^ a * c) := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mp hdv_sum
  have hlt : padicValNat p (r + p ^ a * c) < v + 1 := by
    by_contra h; push Not at h
    have hle : v + 1 ≤ padicValNat p (r + p ^ a * c) := h
    rw [Nat.padicValNat_def] at hle
    exact hndv_sum ((Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mpr hle)
  omega

private lemma padicValNat_le_add_pow_mul {p a r c : ℕ} (hp : p.Prime) (hr_pos : 0 < r)
    (hva : padicValNat p r ≤ a) : padicValNat p r ≤ padicValNat p (r + p ^ a * c) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p r
  have hdv_r : p ^ v ∣ r := by
    dsimp only [v]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p r
  rw [Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mp
    (dvd_add hdv_r (dvd_mul_of_dvd_left (pow_dvd_pow p hva) c))

private lemma qModEq_cancel_natCast_of_padicValNat {p m u : ℕ} {X Y : ℚ} (hp : p.Prime)
    (hu : 0 < u) (hX : Rat.IsModIntegral p X) (hY : Rat.IsModIntegral p Y)
    (h : Rat.QModEq (p ^ (m + padicValNat p u)) ((u : ℚ) * X) ((u : ℚ) * Y)) :
    Rat.QModEq (p ^ m) X Y := by
  obtain ⟨hu_decomp, hu'_cop⟩ := pow_padicValNat_mul_div_and_coprime hp hu.ne'
  set v := padicValNat p u
  set u' := u / p ^ v
  have hu'_ne : u' ≠ 0 := by intro h0; rw [h0, mul_zero] at hu_decomp; omega
  have hu_q : (u : ℚ) = ((p ^ v : ℕ) : ℚ) * (u' : ℚ) := by exact_mod_cast hu_decomp.symm
  rw [hu_q, add_comm m v, pow_add] at h
  have h1 := (h.congr (by ring) (by ring)).cancel_natCast_modulus (pow_ne_zero v hp.ne_zero)
    (((Rat.isModIntegral_natCast p u').mul hX).pow_right m)
    (((Rat.isModIntegral_natCast p u').mul hY).pow_right m)
  have hinv := (Rat.isModIntegral_one (p ^ m)).div_natCast hu'_ne (hu'_cop.pow_right m)
  have hu'_q : (u' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu'_ne
  exact (h1.mul_left hinv).congr (by field_simp [hu'_q]) (by field_simp [hu'_q])

private lemma qModEq_one_sub_prime_pow_mul {p m r : ℕ} {X : ℚ} (hX : Rat.IsModIntegral p X)
    (hmr : m ≤ r - 1) : Rat.QModEq (p ^ m) ((1 - (p : ℚ) ^ (r - 1)) * X) X :=
  ((Rat.QModEq.refl (p ^ m) X).sub (Rat.qModEq_mul_prime_pow_zero hX hmr)).congr
    (by ring) (by ring)

/-! ### Case 1: Inductive Step when $v_p(r) < a$ -/

private lemma case_one_sum_step_mod {p a r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha : 1 ≤ a)
    (hr2 : 2 ≤ r) (_hr_even : Even r) (hva : padicValNat p r < a) :
    ((p : ℤ) ^ (2 * a + padicValNat p r + 1)) ∣
      (∑ n ∈ Finset.Icc 1 (p ^ a),
        (n : ℤ) ^ r * ((n : ℤ) ^ (p ^ (a - 1) * (p - 1)) - 1) ^ p) +
      (p : ℤ) ^ r * ∑ m ∈ Finset.Icc 1 (p ^ (a - 1)), (m : ℤ) ^ r := by
  have hp_odd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hp4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
  have hp5 : 5 ≤ p := by omega
  set vr := padicValNat p r
  set M := 2 * a + vr + 1
  set E := p ^ (a - 1) * (p - 1)
  have hM_le_3a : M ≤ 3 * a := by omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p ^ a)) (fun n ↦ p ∣ n)
    (f := fun n ↦ (n : ℤ) ^ r * ((n : ℤ) ^ E - 1) ^ p)
  have hndvd_sum : ((p : ℤ) ^ M) ∣
      ∑ n ∈ (Finset.Icc 1 (p ^ a)).filter (fun n ↦ ¬ p ∣ n),
        (n : ℤ) ^ r * ((n : ℤ) ^ E - 1) ^ p := by
    refine Finset.dvd_sum fun n hn ↦ ?_
    have hcop : n.Coprime p := (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hn).2).symm
    have hE_dvd : (p : ℤ) ^ a ∣ (n : ℤ) ^ E - 1 := by
      have hraw := zmod_pow_sub_pow_dvd (a := a - 1) (t := 0) hp hcop
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
      simpa [E, show a - 1 + 0 + 1 = a by omega] using hraw
    have hpow_p : (p : ℤ) ^ (a * p) ∣ ((n : ℤ) ^ E - 1) ^ p := by
      rw [pow_mul]; exact pow_dvd_pow_of_dvd hE_dvd p
    exact dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow (p : ℤ) (by nlinarith : M ≤ a * p)) hpow_p) _
  have hpa_eq : p * p ^ (a - 1) = p ^ a := by
    conv_rhs => rw [show a = 1 + (a - 1) by omega, pow_add, pow_one]
  have hbij :
      ∑ m ∈ Finset.Icc 1 (p ^ (a - 1)), (p * m : ℤ) ^ r * ((p * m : ℤ) ^ E - 1) ^ p =
      ∑ n ∈ (Finset.Icc 1 (p ^ a)).filter (fun n ↦ p ∣ n),
        (n : ℤ) ^ r * ((n : ℤ) ^ E - 1) ^ p := by
    refine Finset.sum_bij (fun m _ ↦ p * m) ?_ (fun _ _ _ _ h ↦ mul_left_cancel₀ hp.ne_zero h) ?_
      fun _ _ ↦ by push_cast; rfl
    · intro m hm; have := Finset.mem_Icc.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith [hp.pos], by nlinarith⟩,
        dvd_mul_right p m⟩
    · intro n hn; rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hna⟩, ⟨m, rfl⟩⟩ := hn
      exact ⟨m, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn1,
        by nlinarith [hp.pos]⟩, rfl⟩
  have hE_ge : M ≤ r + E := by
    have := three_pow_ge_two_mul_add_one (a - 1)
    have := Nat.pow_le_pow_left (by omega : 3 ≤ p) (a - 1)
    have := Nat.mul_le_mul_left (p ^ (a - 1)) (by omega : 4 ≤ p - 1)
    dsimp only [E, M]; omega
  have hdvd_sum : ((p : ℤ) ^ M) ∣
      ∑ m ∈ Finset.Icc 1 (p ^ (a - 1)),
        ((p * m : ℤ) ^ r * (((p * m : ℤ) ^ E - 1) ^ p + 1)) := by
    refine Finset.dvd_sum fun m _ ↦ ?_
    set X : ℤ := (p * m : ℤ) ^ E
    have hX_poly : X ∣ (X - 1) ^ p + 1 := by
      have hbin := add_pow X (-1 : ℤ) p
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < p + 1))] at hbin
      have hj0 : X ^ 0 * (-1 : ℤ) ^ (p - 0) * (p.choose 0 : ℤ) = -1 := by
        simp [hp_odd.neg_one_pow]
      rw [hj0] at hbin
      rw [show (X - 1) ^ p + 1 = ∑ j ∈ (Finset.range (p + 1)).erase 0,
          X ^ j * (-1 : ℤ) ^ (p - j) * (p.choose j : ℤ) by rw [sub_eq_add_neg, hbin]; ring]
      refine Finset.dvd_sum fun j hj ↦ ?_
      have : 1 ≤ j := by rw [Finset.mem_erase, Finset.mem_range] at hj; omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self X (by omega)) _) _
    have hpE : (p : ℤ) ^ E ∣ X := by dsimp only [X]; rw [mul_pow]; exact dvd_mul_right _ _
    have hpr : (p : ℤ) ^ r ∣ (p * m : ℤ) ^ r := by rw [mul_pow]; exact dvd_mul_right _ _
    have hprod := mul_dvd_mul hpr (dvd_trans hpE hX_poly)
    rw [← pow_add] at hprod
    exact dvd_trans (pow_dvd_pow (p : ℤ) hE_ge) hprod
  have heq :
      (∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℤ) ^ r * ((n : ℤ) ^ E - 1) ^ p) +
        (p : ℤ) ^ r * ∑ m ∈ Finset.Icc 1 (p ^ (a - 1)), (m : ℤ) ^ r =
      (∑ m ∈ Finset.Icc 1 (p ^ (a - 1)),
          ((p * m : ℤ) ^ r * (((p * m : ℤ) ^ E - 1) ^ p + 1))) +
        ∑ n ∈ (Finset.Icc 1 (p ^ a)).filter (fun n ↦ ¬ p ∣ n),
          (n : ℤ) ^ r * ((n : ℤ) ^ E - 1) ^ p := by
    have hsum_add : (∑ m ∈ Finset.Icc 1 (p ^ (a - 1)),
        ((p * m : ℤ) ^ r * (((p * m : ℤ) ^ E - 1) ^ p + 1))) =
        ∑ m ∈ Finset.Icc 1 (p ^ (a - 1)),
          ((p * m : ℤ) ^ r * ((p * m : ℤ) ^ E - 1) ^ p + (p : ℤ) ^ r * (m : ℤ) ^ r) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow]; ring
    rw [← hsplit, ← hbij, Finset.mul_sum, hsum_add, Finset.sum_add_distrib]; ring
  rw [heq]; exact dvd_add hdvd_sum hndvd_sum

private lemma case_one_boundary_cancel {p a r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha : 1 ≤ a)
    (hr2 : 2 ≤ r) (hr_even : Even r) (hndvd : ¬ ((p - 1) ∣ r)) (hva : padicValNat p r < a) :
    Rat.QModEq (p ^ (2 * a + padicValNat p r + 1))
      (-(∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ r) +
        (∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ (r + p ^ a * (p - 1))) +
        (p : ℚ) ^ r * ∑ m ∈ Finset.Icc 1 (p ^ (a - 1)), (m : ℚ) ^ r)
      (-((p ^ a : ℚ) * bernoulli r) + (p ^ a : ℚ) * bernoulli (r + p ^ a * (p - 1)) +
        (p : ℚ) ^ (r + a - 1) * bernoulli r) := by
  have hp4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
  have hp5 : 5 ≤ p := by omega
  set vr := padicValNat p r
  set M := 2 * a + vr + 1
  set s₁ := r + p ^ a * (p - 1)
  have hs₁_even : Even s₁ := hr_even.add (Even.mul_left (Nat.Prime.even_sub_one hp (by omega)) _)
  have hs₁_2 : 2 < s₁ := by
    have := Nat.mul_le_mul (Nat.le_self_pow (by omega : a ≠ 0) p) (by omega : 4 ≤ p - 1)
    dsimp only [s₁]; omega
  have hs₁_vr : padicValNat p s₁ = vr := padicValNat_add_pow_mul_eq hp (by omega) hva
  have hB_r_int := isModIntegral_bernoulli_of_not_dvd hp (by omega) hr_even hndvd
  have hcop3 : (3 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have hcop6 : (6 : ℕ).Coprime p := by
    simpa [show 2 * 3 = 6 by rfl] using
      ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).mul_left hcop3
  have h13_int : Rat.IsModIntegral p (1 / 3 : ℚ) :=
    (Rat.isModIntegral_one p).div_natCast (by norm_num) hcop3
  rcases eq_or_ne a 1 with rfl | ha1
  · have hvr0 : vr = 0 := by omega
    rw [show M = 3 by omega, show 1 - 1 = 0 by rfl, pow_zero, pow_one]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_pow, mul_one]
    rcases eq_or_ne r 2 with rfl | hr2'
    · have h2_eq : (∑ n ∈ Finset.Icc 1 p, (n : ℚ) ^ 2) =
          (p : ℚ) * bernoulli 2 + (1 / 2 : ℚ) * (p : ℚ) ^ 2 + (1 / 3 : ℚ) * (p : ℚ) ^ 3 := by
        linarith [sum_Icc_sq_eq p]
      have hs₁_dvd2 : (p - 1) ∣ (s₁ - 2) :=
        ⟨p, by dsimp only [s₁]; rw [pow_one, Nat.add_sub_cancel_left]; ring⟩
      have hsums1 := sum_Icc_prime_pow_qModEq_a1 hp hp3 hs₁_2 hs₁_even
      simp only [hs₁_dvd2, ↓reduceIte] at hsums1
      have hs1_mod : Rat.QModEq (p ^ 3)
          (((s₁ * (s₁ - 1) : ℕ) : ℚ) / 6 * (p : ℚ) ^ 2) ((1 / 3 : ℚ) * (p : ℚ) ^ 2) := by
        have hp_dvd : (p : ℤ) ∣ ((s₁ * (s₁ - 1) : ℕ) : ℤ) - 2 := by
          have hs1Z : (s₁ : ℤ) = 2 + (p : ℤ) * ((p : ℤ) - 1) := by
            dsimp only [s₁]; zify [hp.pos]; ring
          push_cast; rw [Nat.cast_sub (by omega : 1 ≤ s₁), hs1Z]
          exact ⟨((p : ℤ) - 1) * ((p : ℤ) * ((p : ℤ) - 1) + 3), by ring⟩
        obtain ⟨q, hq⟩ := hp_dvd
        have hqQ : ((s₁ * (s₁ - 1) : ℕ) : ℚ) - 2 = (p : ℚ) * (q : ℚ) := by exact_mod_cast hq
        have hz := Rat.qModEq_mul_prime_pow_zero
          ((Rat.isModIntegral_intCast p q).div_natCast (by norm_num) hcop6) (le_refl 3)
        rw [Rat.qModEq_iff, sub_zero] at hz
        rw [Rat.qModEq_iff, show ((s₁ * (s₁ - 1) : ℕ) : ℚ) / 6 * (p : ℚ) ^ 2 -
            (1 / 3 : ℚ) * (p : ℚ) ^ 2 = (p : ℚ) ^ 3 * ((q : ℚ) / 6) by
          linear_combination ((p : ℚ) ^ 2 / 6) * hqQ]
        exact hz
      have hsums1' :=
        hsums1.trans ((Rat.QModEq.refl (p ^ 3) ((p : ℚ) * bernoulli s₁)).sub hs1_mod)
      have h30 := Rat.qModEq_mul_prime_pow_zero h13_int (le_refl 3)
      have hfin := ((((Rat.QModEq.refl (p ^ 3) (-(∑ n ∈ Finset.Icc 1 p, (n : ℚ) ^ 2))).add
        hsums1').add (Rat.QModEq.refl (p ^ 3) ((p : ℚ) ^ 2))).congr rfl (by
          rw [h2_eq, show 2 + 1 - 1 = 2 by rfl, bernoulli_two]; ring)).trans
        ((Rat.QModEq.refl (p ^ 3) (-((p : ℚ) * bernoulli 2) + (p : ℚ) * bernoulli s₁ +
          (p : ℚ) ^ (2 + 1 - 1) * bernoulli 2)).sub h30)
      exact hfin.congr (by ring) (by ring)
    · obtain ⟨k, rfl⟩ := hr_even
      have hr4 : 4 ≤ k + k := by omega
      have hsum_r := sum_Icc_prime_pow_qModEq_a1 hp hp3 (by omega) ⟨k, rfl⟩
      have hsum_s1 := sum_Icc_prime_pow_qModEq_a1 hp hp3 hs₁_2 hs₁_even
      have hdvd_iff : (p - 1) ∣ (s₁ - 2) ↔ (p - 1) ∣ (k + k - 2) := by
        rw [show s₁ - 2 = (k + k - 2) + p * (p - 1) by dsimp only [s₁]; rw [pow_one]; omega]
        exact ⟨fun h ↦ (Nat.dvd_add_left (dvd_mul_left (p - 1) p)).mp h,
          fun h ↦ dvd_add h (dvd_mul_left (p - 1) p)⟩
      have hdisc_mod : Rat.QModEq (p ^ 3)
          (if (p - 1) ∣ (k + k - 2) then ((k + k) * (k + k - 1) : ℕ) / 6 * (p : ℚ) ^ 2 else 0)
          (if (p - 1) ∣ (s₁ - 2) then ((s₁ * (s₁ - 1) : ℕ) : ℚ) / 6 * (p : ℚ) ^ 2 else 0) := by
        by_cases hdv : (p - 1) ∣ (k + k - 2)
        · have hdv_s1 := hdvd_iff.mpr hdv
          simp only [hdv, hdv_s1, ↓reduceIte]
          have hp_dvd :
              (p : ℤ) ∣ ((s₁ * (s₁ - 1) : ℕ) : ℤ) - (((k + k) * (k + k - 1) : ℕ) : ℤ) := by
            have hs1Z : (s₁ : ℤ) = (k : ℤ) + (k : ℤ) + (p : ℤ) * ((p : ℤ) - 1) := by
              dsimp only [s₁]; rw [pow_one]; zify [hp.pos]
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s₁),
              Nat.cast_sub (by omega : 1 ≤ k + k), hs1Z]
            push_cast
            exact ⟨((p : ℤ) - 1) * (2 * ((k : ℤ) + k) + (p : ℤ) * ((p : ℤ) - 1) - 1), by ring⟩
          obtain ⟨q, hq⟩ := hp_dvd
          have hqQ : (((k + k) * (k + k - 1) : ℕ) : ℚ) - ((s₁ * (s₁ - 1) : ℕ) : ℚ) =
              -(p : ℚ) * (q : ℚ) := by
            have hqZ : (((k + k) * (k + k - 1) : ℕ) : ℤ) - ((s₁ * (s₁ - 1) : ℕ) : ℤ) =
                -(p : ℤ) * q := by linarith
            exact_mod_cast hqZ
          have hz := Rat.qModEq_mul_prime_pow_zero
            ((Rat.isModIntegral_intCast p (-q)).div_natCast (by norm_num) hcop6) (le_refl 3)
          rw [Rat.qModEq_iff, sub_zero] at hz
          rw [Rat.qModEq_iff, show (((k + k) * (k + k - 1) : ℕ) : ℚ) / 6 * (p : ℚ) ^ 2 -
              ((s₁ * (s₁ - 1) : ℕ) : ℚ) / 6 * (p : ℚ) ^ 2 = (p : ℚ) ^ 3 * (-(q : ℚ) / 6) by
            linear_combination ((p : ℚ) ^ 2 / 6) * hqQ]
          exact hz
        · have hndv_s1 : ¬ (p - 1) ∣ (s₁ - 2) := fun h ↦ hdv (hdvd_iff.mp h)
          simp only [hdv, hndv_s1, ↓reduceIte, Rat.QModEq.refl]
      have hpr_0 : Rat.QModEq (p ^ 3) ((p : ℚ) ^ (k + k)) 0 := by
        simpa using Rat.qModEq_mul_prime_pow_zero (Rat.isModIntegral_one p) (by omega : 3 ≤ k + k)
      have hprB_0 : Rat.QModEq (p ^ 3) ((p : ℚ) ^ (k + k + 1 - 1) * bernoulli (k + k)) 0 := by
        rw [show k + k + 1 - 1 = k + k by omega]
        exact Rat.qModEq_mul_prime_pow_zero hB_r_int (by omega : 3 ≤ k + k)
      have hsum_r' := hsum_r.trans
        ((Rat.QModEq.refl (p ^ 3) ((p : ℚ) * bernoulli (k + k))).sub hdisc_mod)
      exact (((hsum_r'.neg.add hsum_s1).add hpr_0).add hprB_0.symm).congr (by ring) (by ring)
  · have ha2 : 2 ≤ a := by omega
    have hs1_mod : Rat.QModEq (p ^ M)
        (∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ s₁) ((p ^ a : ℚ) * bernoulli s₁) := by
      have hraw := sum_Icc_pow_qModEq_bernoulli_succ hp hp3 ha hs₁_2 hs₁_even (Or.inl ha2)
      rwa [hs₁_vr] at hraw
    rcases eq_or_ne r 2 with rfl | hr2'
    · have hvr0 : vr = 0 := by
        dsimp only [vr]; rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd fun hd ↦ by
          have := Nat.le_of_dvd (by omega) hd; omega
      have hpa_eq : (∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ 2) =
          (p : ℚ) ^ a * bernoulli 2 + (1 / 2 : ℚ) * (p : ℚ) ^ (2 * a) +
            (1 / 3 : ℚ) * (p : ℚ) ^ (3 * a) := by
        have h0 := sum_Icc_sq_eq (p ^ a)
        push_cast at h0; rw [← pow_mul, ← pow_mul, mul_comm a 2, mul_comm a 3] at h0; linarith
      have hpa1_eq : (p : ℚ) ^ 2 * (∑ m ∈ Finset.Icc 1 (p ^ (a - 1)), (m : ℚ) ^ 2) =
          (p : ℚ) ^ (2 + a - 1) * bernoulli 2 + (1 / 2 : ℚ) * (p : ℚ) ^ (2 * a) +
            (1 / 3 : ℚ) * (p : ℚ) ^ (3 * a - 1) := by
        have h0 := sum_Icc_sq_eq (p ^ (a - 1))
        push_cast at h0; rw [← pow_mul, ← pow_mul] at h0
        have hp1 : (p : ℚ) ^ 2 * (p : ℚ) ^ (a - 1) = (p : ℚ) ^ (2 + a - 1) := by
          rw [← pow_add, show 2 + (a - 1) = 2 + a - 1 by omega]
        have hp2 : (p : ℚ) ^ 2 * (p : ℚ) ^ ((a - 1) * 2) = (p : ℚ) ^ (2 * a) := by
          rw [← pow_add, show 2 + (a - 1) * 2 = 2 * a by omega]
        have hp3' : (p : ℚ) ^ 2 * (p : ℚ) ^ ((a - 1) * 3) = (p : ℚ) ^ (3 * a - 1) := by
          rw [← pow_add, show 2 + (a - 1) * 3 = 3 * a - 1 by omega]
        linear_combination (p : ℚ) ^ 2 * h0 + bernoulli 2 * hp1 + (1 / 2 : ℚ) * hp2 +
          (1 / 3 : ℚ) * hp3'
      have h3a_0 := Rat.qModEq_mul_prime_pow_zero h13_int (by omega : M ≤ 3 * a)
      have h3a1_0 := Rat.qModEq_mul_prime_pow_zero h13_int (by omega : M ≤ 3 * a - 1)
      rw [hpa_eq, hpa1_eq]
      have hB2_refl := Rat.QModEq.refl (p ^ M)
        (-((p ^ a : ℚ) * bernoulli 2) + (p : ℚ) ^ (2 + a - 1) * bernoulli 2)
      exact (hB2_refl.add ((hs1_mod.add h3a1_0).sub h3a_0)).congr (by ring) (by ring)
    · obtain ⟨k, rfl⟩ := hr_even
      have hr4 : 4 ≤ k + k := by omega
      have hr_mod := sum_Icc_pow_qModEq_bernoulli_succ hp hp3 ha (by omega) ⟨k, rfl⟩ (Or.inl ha2)
      have hpa1_mod := (sum_Icc_pow_qModEq_bernoulli hp hp3 (by omega : 0 < a - 1) (by omega)
        ⟨k, rfl⟩).mul_prime_pow_modulus (k := k + k) (m := 2 * (a - 1) + vr) (by omega)
      have hpa1_mod' : Rat.QModEq (p ^ M)
          ((p : ℚ) ^ (k + k) * ∑ m ∈ Finset.Icc 1 (p ^ (a - 1)), (m : ℚ) ^ (k + k))
          ((p : ℚ) ^ (k + k + a - 1) * bernoulli (k + k)) := by
        refine (hpa1_mod.of_dvd (pow_dvd_pow p (by omega : M ≤ k + k + (2 * (a - 1) + vr)))).congr
          rfl ?_
        rw [← mul_assoc, ← pow_add, show k + k + (a - 1) = k + k + a - 1 by omega]
      exact ((hr_mod.neg.add hs1_mod).add hpa1_mod').congr (by ring) (by ring)

/-- **Case 1 Step**: Assuming the Voronoi / Kubota–Leopoldt congruence modulo $p^a$ ($a \ge 1$)
when $v_p(r) < a$, advancing $r$ by $p^a (p - 1)$ lifts the congruence to modulo $p^{a + 1}$. -/
theorem kummer_case_one_step {p a r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha : 1 ≤ a)
    (hr2 : 2 ≤ r) (hr_even : Even r) (hndvd : ¬ ((p - 1) ∣ r))
    (hva : padicValNat p r < a)
    (hIH : ∀ {r' s' : ℕ}, 0 < r' → 0 < s' → Even r' → Even s' → ¬ ((p - 1) ∣ r') →
      r' ≡ s' [MOD p ^ (a - 1) * (p - 1)] →
      Rat.QModEq (p ^ a)
        ((1 - (p : ℚ) ^ (r' - 1)) * (bernoulli r' / (r' : ℚ)))
        ((1 - (p : ℚ) ^ (s' - 1)) * (bernoulli s' / (s' : ℚ)))) :
    Rat.QModEq (p ^ (a + 1))
      ((1 - (p : ℚ) ^ (r + p ^ a * (p - 1) - 1)) *
        (bernoulli (r + p ^ a * (p - 1)) / ((r + p ^ a * (p - 1) : ℕ) : ℚ)))
      ((1 - (p : ℚ) ^ (r - 1)) * (bernoulli r / (r : ℚ))) := by
  have hp_odd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hp4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
  have hp5 : 5 ≤ p := by omega
  set vr := padicValNat p r
  set M := 2 * a + vr + 1
  set E := p ^ (a - 1) * (p - 1)
  have hE_even : Even E := Even.mul_left (Nat.Prime.even_sub_one hp (by omega)) _
  have hpE : p * E = p ^ a * (p - 1) := by
    dsimp only [E]
    calc p * (p ^ (a - 1) * (p - 1)) = (p * p ^ (a - 1)) * (p - 1) := by ring
      _ = p ^ a * (p - 1) := by rw [← _root_.pow_succ', show a - 1 + 1 = a by omega]
  set s₁ := r + p ^ a * (p - 1)
  have hs₁_eq : r + p * E = s₁ := by dsimp only [s₁]; rw [hpE]
  have hs₁_even : Even s₁ := hr_even.add (Even.mul_left (Nat.Prime.even_sub_one hp (by omega)) _)
  have hs₁_ndvd : ¬ ((p - 1) ∣ s₁) := fun hd ↦
    hndvd ((Nat.dvd_add_left (dvd_mul_left (p - 1) (p ^ a))).mp hd)
  have hS_q : Rat.QModEq (p ^ M)
      ((∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ r * ((n : ℚ) ^ E - 1) ^ p) +
        (p : ℚ) ^ r * ∑ m ∈ Finset.Icc 1 (p ^ (a - 1)), (m : ℚ) ^ r) 0 := by
    have hcast :
        (((∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℤ) ^ r * ((n : ℤ) ^ E - 1) ^ p) +
          (p : ℤ) ^ r * ∑ m ∈ Finset.Icc 1 (p ^ (a - 1)), (m : ℤ) ^ r : ℤ) : ℚ) =
        (∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ r * ((n : ℚ) ^ E - 1) ^ p) +
          (p : ℚ) ^ r * ∑ m ∈ Finset.Icc 1 (p ^ (a - 1)), (m : ℚ) ^ r := by push_cast; rfl
    rw [← hcast]
    exact Rat.qModEq_intCast_iff.mpr
      (Int.modEq_zero_iff_dvd.mpr (case_one_sum_step_mod hp hp3 ha hr2 hr_even hva))
  have hS_expand := sum_Icc_pow_mul_pow_sub_one_pow (R := ℚ) (by omega) hp_odd (p ^ a) r E
  rw [hs₁_eq] at hS_expand
  have hmid_mod : Rat.QModEq (p ^ M)
      (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) *
        ∑ n ∈ Finset.Icc 1 (p ^ a), (n : ℚ) ^ (r + i * E))
      (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) *
        ((p ^ a : ℚ) * bernoulli (r + i * E))) := by
    refine Rat.QModEq.sum _ fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    set ri := r + i * E
    have hL1 := sum_Icc_pow_qModEq_bernoulli hp hp3 ha (by omega : 0 < ri)
      (hr_even.add (Even.mul_left hE_even i))
    have hvr_le : vr ≤ padicValNat p ri := by
      rw [show ri = r + p ^ (a - 1) * (i * (p - 1)) by dsimp only [ri, E]; ring]
      exact padicValNat_le_add_pow_mul hp (by omega) (by omega)
    have hL1' := hL1.of_dvd (pow_dvd_pow p (by omega : 2 * a + vr ≤ 2 * a + padicValNat p ri))
    obtain ⟨c, hc⟩ := prime_dvd_choose hp hi.1 (by omega)
    have hmul := (hL1'.mul_prime_pow_modulus (k := 1) (m := 2 * a + vr) (by omega)).mul_left
      ((Rat.isModIntegral_natCast (p ^ (1 + (2 * a + vr))) c).mul
        ((Rat.isModIntegral_one _).neg.pow (p - i)))
    rw [show 1 + (2 * a + vr) = M by omega] at hmul
    refine hmul.congr ?_ ?_ <;> { rw [hc]; push_cast; ring }
  have hbound := case_one_boundary_cancel hp hp3 ha hr2 hr_even hndvd hva
  have hS_step : Rat.QModEq (p ^ M)
      ((p ^ a : ℚ) * bernoulli s₁ - (p ^ a : ℚ) * bernoulli r +
        (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) *
          ((p ^ a : ℚ) * bernoulli (r + i * E))) +
        (p : ℚ) ^ (r + a - 1) * bernoulli r) 0 := by
    have hcomb := (hbound.symm.add (by dsimp only [M, vr] at hmid_mod; exact hmid_mod.symm)).trans
      (by dsimp only [M, vr] at hS_q; exact hS_q.congr (by rw [hS_expand]; ring) rfl)
    exact hcomb.congr (by ring) rfl
  have hBr_int := isModIntegral_bernoulli_of_not_dvd hp (by omega) hr_even hndvd
  have hBs1_int := isModIntegral_bernoulli_of_not_dvd hp (by omega : 0 < s₁) hs₁_even hs₁_ndvd
  have hBsum_int : Rat.IsModIntegral p (∑ i ∈ Finset.Icc 1 (p - 1),
      (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) * bernoulli (r + i * E)) :=
    Rat.isModIntegral_sum _ _ fun i _ ↦
      ((Rat.isModIntegral_natCast p (p.choose i)).mul
        ((Rat.isModIntegral_one p).neg.pow (p - i))).mul
        (isModIntegral_bernoulli_of_not_dvd hp (by omega) (hr_even.add (Even.mul_left hE_even i))
          fun hd ↦ hndvd ((Nat.dvd_add_left
            (dvd_mul_of_dvd_right (dvd_mul_left (p - 1) (p ^ (a - 1))) i)).mp hd))
  have hcanc : Rat.QModEq (p ^ (a + vr + 1))
      (bernoulli s₁ - bernoulli r +
        (∑ i ∈ Finset.Icc 1 (p - 1),
          (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) * bernoulli (r + i * E)) +
        (p : ℚ) ^ (r - 1) * bernoulli r) 0 := by
    have hpow_pa : (p : ℚ) ^ (r + a - 1) = ((p ^ a : ℕ) : ℚ) * (p : ℚ) ^ (r - 1) := by
      push_cast; rw [← pow_add, show a + (r - 1) = r + a - 1 by omega]
    have hsum_fac :
        ((p ^ a : ℕ) : ℚ) * (∑ i ∈ Finset.Icc 1 (p - 1),
          (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) * bernoulli (r + i * E)) =
        ∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) *
          ((p ^ a : ℚ) * bernoulli (r + i * E)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    have hfac_eq :
        (p ^ a : ℚ) * bernoulli s₁ - (p ^ a : ℚ) * bernoulli r +
          (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) *
            ((p ^ a : ℚ) * bernoulli (r + i * E))) +
          (p : ℚ) ^ (r + a - 1) * bernoulli r =
        ((p ^ a : ℕ) : ℚ) * (bernoulli s₁ - bernoulli r +
          (∑ i ∈ Finset.Icc 1 (p - 1),
            (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) * bernoulli (r + i * E)) +
          (p : ℚ) ^ (r - 1) * bernoulli r) := by
      rw [hpow_pa, ← hsum_fac]; push_cast; ring
    rw [hfac_eq, show M = a + (a + vr + 1) by omega, pow_add] at hS_step
    exact (hS_step.congr rfl (by ring)).cancel_natCast_modulus (pow_ne_zero a hp.ne_zero)
      ((((hBs1_int.sub hBr_int).add hBsum_int).add
        (((Rat.isModIntegral_natCast p p).pow (r - 1)).mul hBr_int)).pow_right (a + vr + 1))
      (Rat.isModIntegral_zero _)
  set X : ℚ := (1 - (p : ℚ) ^ (r - 1)) * (bernoulli r / (r : ℚ))
  have hBsum_eval : Rat.QModEq (p ^ (a + vr + 1))
      (∑ i ∈ Finset.Icc 1 (p - 1),
        (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) * bernoulli (r + i * E))
      (-((p : ℚ) ^ a * ((p : ℚ) - 1)) * X) := by
    have hterm : ∀ i ∈ Finset.Icc 1 (p - 1),
        Rat.QModEq (p ^ (a + vr + 1))
          ((p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) * bernoulli (r + i * E))
          ((p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) * (((r + i * E : ℕ) : ℚ) * X)) := by
      intro i hi; rw [Finset.mem_Icc] at hi
      set ri := r + i * E
      have hri_even : Even ri := hr_even.add (Even.mul_left hE_even i)
      have hri_ndvd : ¬ ((p - 1) ∣ ri) := fun hd ↦ hndvd ((Nat.dvd_add_left
        (dvd_mul_of_dvd_right (dvd_mul_left (p - 1) (p ^ (a - 1))) i)).mp hd)
      have hih := hIH (by omega) (by omega) hri_even hr_even hri_ndvd
        ((Nat.modEq_iff_dvd).mpr ⟨-(i : ℤ), by dsimp only [ri]; push_cast; ring⟩)
      have hri_ge : a + 1 ≤ ri := by
        have := three_pow_ge_two_mul_add_one (a - 1)
        have := Nat.pow_le_pow_left (by omega : 3 ≤ p) (a - 1)
        have := Nat.mul_le_mul_left (p ^ (a - 1)) (by omega : 4 ≤ p - 1)
        have := Nat.le_mul_of_pos_left E hi.1; dsimp only [ri, E] at *; omega
      have hBri_div_int := isModIntegral_bernoulli_div hp (by omega : 0 < ri) hri_even hri_ndvd
      have hdiv_mod : Rat.QModEq (p ^ a) (bernoulli ri / (ri : ℚ)) X :=
        (qModEq_one_sub_prime_pow_mul hBri_div_int (by omega)).symm.trans hih
      have hvr_le : vr ≤ padicValNat p ri := by
        rw [show ri = r + p ^ (a - 1) * (i * (p - 1)) by dsimp only [ri, E]; ring]
        exact padicValNat_le_add_pow_mul hp (by omega) (by omega)
      have hdv_ri : p ^ vr ∣ ri := by
        have : Fact p.Prime := ⟨hp⟩
        exact dvd_trans (pow_dvd_pow p hvr_le)
          (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p ri)
      obtain ⟨mi, hmi⟩ := hdv_ri
      have hmul_vr := (hdiv_mod.mul_prime_pow_modulus (k := vr) (m := a) ha).mul_left
        (Rat.isModIntegral_natCast (p ^ (vr + a)) mi)
      have hri_q : (ri : ℚ) = (mi : ℚ) * (p : ℚ) ^ vr :=
        by exact_mod_cast hmi.trans (mul_comm _ _)
      have hri0 : (ri : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hBri_mod : Rat.QModEq (p ^ (a + vr)) (bernoulli ri) ((ri : ℚ) * X) := by
        rw [show vr + a = a + vr by omega] at hmul_vr
        refine hmul_vr.congr ?_ (by rw [hri_q]; ring)
        calc (mi : ℚ) * ((p : ℚ) ^ vr * (bernoulli ri / (ri : ℚ)))
            = (ri : ℚ) * (bernoulli ri / (ri : ℚ)) := by rw [← mul_assoc, ← hri_q]
          _ = bernoulli ri := by field_simp [hri0]
      obtain ⟨c, hc⟩ := prime_dvd_choose hp hi.1 (by omega)
      have hch_scaled :=
        (hBri_mod.mul_prime_pow_modulus (k := 1) (m := a + vr) (by omega)).mul_left
        ((Rat.isModIntegral_natCast (p ^ (1 + (a + vr))) c).mul
          ((Rat.isModIntegral_one _).neg.pow (p - i)))
      rw [show 1 + (a + vr) = a + vr + 1 by omega] at hch_scaled
      refine hch_scaled.congr ?_ ?_ <;> { rw [hc]; push_cast; ring }
    have hz0 : (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i)) = 0 := by
      exact_mod_cast sum_Icc_choose_alt_zero (by omega) hp_odd
    have hzm : (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) * (i : ℚ)) =
        -(p : ℚ) := by exact_mod_cast sum_Icc_choose_alt_mul (by omega)
    have hEp : (E : ℚ) * (-(p : ℚ)) = -((p : ℚ) ^ a * ((p : ℚ) - 1)) := by
      have hq : (E : ℚ) * (p : ℚ) = (p : ℚ) ^ a * ((p : ℚ) - 1) := by
        have := congrArg (Nat.cast : ℕ → ℚ) (show E * p = p ^ a * (p - 1) by rw [mul_comm, hpE])
        simpa [Nat.cast_sub hp.pos] using this
      linarith
    have hsum_eval :
        (∑ i ∈ Finset.Icc 1 (p - 1),
          (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) * (((r + i * E : ℕ) : ℚ) * X)) =
        -((p : ℚ) ^ a * ((p : ℚ) - 1)) * X := by
      have hsplit_sum :
          (∑ i ∈ Finset.Icc 1 (p - 1),
            (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) * (((r + i * E : ℕ) : ℚ) * X)) =
          ((r : ℚ) * (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i)) +
            (E : ℚ) * (∑ i ∈ Finset.Icc 1 (p - 1),
              (p.choose i : ℚ) * (-1 : ℚ) ^ (p - i) * (i : ℚ))) * X := by
        rw [add_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
      rw [hsplit_sum, hz0, hzm, mul_zero, zero_add, hEp]
    exact (Rat.QModEq.sum (Finset.Icc 1 (p - 1)) hterm).congr rfl hsum_eval
  have hBs1_mod : Rat.QModEq (p ^ (a + 1 + padicValNat p s₁))
      ((s₁ : ℚ) * (bernoulli s₁ / (s₁ : ℚ))) ((s₁ : ℚ) * X) := by
    have hdiff := (hcanc.sub hBsum_eval).add (Rat.QModEq.refl (p ^ (a + vr + 1))
      (bernoulli r - (p : ℚ) ^ (r - 1) * bernoulli r))
    have hs1_q : (s₁ : ℚ) = (r : ℚ) + (p : ℚ) ^ a * ((p : ℚ) - 1) := by
      dsimp only [s₁]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.pos, Nat.cast_one]
    have hs1_ne : (s₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [padicValNat_add_pow_mul_eq hp (by omega) hva, show a + 1 + vr = a + vr + 1 by omega]
    refine hdiff.congr ?_ ?_
    · rw [mul_div_cancel₀ _ hs1_ne]; ring
    · rw [hs1_q]; dsimp only [X]; field_simp [hr0]; ring
  set Y : ℚ := bernoulli s₁ / (s₁ : ℚ)
  have hY_int := isModIntegral_bernoulli_div hp (by omega : 0 < s₁) hs₁_even hs₁_ndvd
  have hX_int : Rat.IsModIntegral p X :=
    ((Rat.isModIntegral_one p).sub ((Rat.isModIntegral_natCast p p).pow (r - 1))).mul
      (isModIntegral_bernoulli_div hp (by omega) hr_even hndvd)
  have hYX := qModEq_cancel_natCast_of_padicValNat hp (by omega) hY_int hX_int hBs1_mod
  have hs1_ge : a + 2 ≤ s₁ := by
    have := three_pow_ge_two_mul_add_one a; have := Nat.pow_le_pow_left (by omega : 3 ≤ p) a
    have := Nat.le_mul_of_pos_right (p ^ a) (by omega : 0 < p - 1); omega
  exact (qModEq_one_sub_prime_pow_mul hY_int (by omega : a + 1 ≤ s₁ - 1)).trans hYX

/-- **Case 1 Iteration**: Assuming the Voronoi / Kubota–Leopoldt congruence modulo $p^a$
($a \ge 1$), if $v_p(r) < a$, $r \le s$, and $r \equiv s \pmod{p^a(p - 1)}$, then the congruence
holds modulo $p^{a+1}$. -/
theorem kummer_case_one {p a r s : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha : 1 ≤ a)
    (hr2 : 2 ≤ r) (hr_even : Even r) (hndvd : ¬ ((p - 1) ∣ r))
    (hva : padicValNat p r < a) (hrs : r ≤ s) (hmod : r ≡ s [MOD p ^ a * (p - 1)])
    (hIH : ∀ {r' s' : ℕ}, 0 < r' → 0 < s' → Even r' → Even s' → ¬ ((p - 1) ∣ r') →
      r' ≡ s' [MOD p ^ (a - 1) * (p - 1)] →
      Rat.QModEq (p ^ a)
        ((1 - (p : ℚ) ^ (r' - 1)) * (bernoulli r' / (r' : ℚ)))
        ((1 - (p : ℚ) ^ (s' - 1)) * (bernoulli s' / (s' : ℚ)))) :
    Rat.QModEq (p ^ (a + 1))
      ((1 - (p : ℚ) ^ (r - 1)) * (bernoulli r / (r : ℚ)))
      ((1 - (p : ℚ) ^ (s - 1)) * (bernoulli s / (s : ℚ))) := by
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hrs).mp hmod
  have hs_eq : s = r + m * (p ^ a * (p - 1)) := by
    rw [Nat.sub_eq_iff_eq_add hrs] at hm; linarith
  subst hs_eq; clear hrs hmod hm
  induction m with
  | zero => simp
  | succ m ih =>
    set s' := r + m * (p ^ a * (p - 1))
    rw [show r + (m + 1) * (p ^ a * (p - 1)) = s' + p ^ a * (p - 1) by dsimp only [s']; ring]
    have hs'_even : Even s' :=
      hr_even.add (Even.mul_left (Even.mul_left (Nat.Prime.even_sub_one hp (by omega)) _) m)
    have hs'_ndvd : ¬ ((p - 1) ∣ s') := fun hd ↦
      hndvd ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_left (p - 1) (p ^ a)) m)).mp hd)
    have hs'_va : padicValNat p s' < a := by
      rw [show s' = r + p ^ a * (m * (p - 1)) by dsimp only [s']; ring]
      rw [padicValNat_add_pow_mul_eq hp (by omega) hva]; exact hva
    exact ih.trans (kummer_case_one_step hp hp3 ha (by omega) hs'_even hs'_ndvd hs'_va hIH).symm

/-! ### Case 2 & Case 3: Reduction and Branching when $v_p(r) \ge a$ -/

private lemma padicValNat_mul_prime_pow {p R t : ℕ} (hp : p.Prime) (hR : 0 < R) :
    padicValNat p (R * p ^ t) = padicValNat p R + t := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def, ← Nat.factorization_def (R * p ^ t) hp,
    ← Nat.factorization_def R hp, Nat.factorization_mul hR.ne' (pow_ne_zero t hp.ne_zero),
    Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same]

private lemma padicValNat_add_pow_pred_eq {p a k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) :
    padicValNat p (k + p ^ a * (p - 1)) = a := by
  have : Fact p.Prime := ⟨hp⟩
  set C := k + p ^ a * (p - 1)
  have hdv_a : p ^ a ∣ C :=
    dvd_add (dvd_trans (pow_dvd_pow p (by omega)) hk_dvd) (dvd_mul_right _ _)
  have hndv_a1 : ¬ p ^ (a + 1) ∣ C := fun h ↦ by
    have hdv_pa : p ^ (a + 1) ∣ p ^ a * (p - 1) :=
      (Nat.dvd_add_right (dvd_trans (pow_dvd_pow p (by omega)) hk_dvd)).mp h
    rw [pow_succ] at hdv_pa
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) hdv_pa)
    omega
  have hge : a ≤ padicValNat p C := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mp hdv_a
  have hlt : padicValNat p C < a + 1 := by
    by_contra h; push Not at h
    rw [Nat.padicValNat_def] at h
    exact hndv_a1 ((Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mpr h)
  omega

/-- **Case 2 Base Reduction**: For $p > 3$ prime, $R > 0$ even with $v_p(R) = a$ and
$(p - 1) \nmid R$, and $k > 0$ with $2 p^{2a+1} \mid k$, $(p - 1) \nmid k$, and
$k \equiv R \pmod{p^a(p-1)}$, we have
$B_{R p^t}/(R p^t) \equiv B_{(k + p^a(p-1)) p^t}/((k + p^a(p-1)) p^t) \pmod{p^{a+1}}$. -/
theorem kummer_case_two_base {p a t R k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hR_pos : 0 < R) (hR_even : Even R) (hR_va : padicValNat p R = a)
    (hR_ndvd : ¬ ((p - 1) ∣ R)) (hk_pos : 0 < k)
    (hk_dvd : 2 * p ^ (2 * a + 1) ∣ k) (hk_ndvd : ¬ ((p - 1) ∣ k))
    (hk_mod : k ≡ R [MOD p ^ a * (p - 1)]) :
    Rat.QModEq (p ^ (a + 1))
      (bernoulli (R * p ^ t) / ((R * p ^ t : ℕ) : ℚ))
      (bernoulli ((k + p ^ a * (p - 1)) * p ^ t) /
        (((k + p ^ a * (p - 1)) * p ^ t : ℕ) : ℚ)) := by
  have hp_odd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have h2_k : 2 ∣ k := dvd_trans (dvd_mul_right 2 _) hk_dvd
  have hk_pa : p ^ (2 * a + 1) ∣ k := dvd_trans (dvd_mul_left _ 2) hk_dvd
  have hC_even : Even (k + p ^ a * (p - 1)) :=
    (even_iff_two_dvd.mpr h2_k).add (Even.mul_left (Nat.Prime.even_sub_one hp (by omega)) _)
  have hC_ndvd : ¬ ((p - 1) ∣ k + p ^ a * (p - 1)) := fun hd ↦
    hk_ndvd ((Nat.dvd_add_left (dvd_mul_left (p - 1) (p ^ a))).mp hd)
  set A := R * p ^ t
  set C := (k + p ^ a * (p - 1)) * p ^ t
  have hA_even : Even A := hR_even.mul_right (p ^ t)
  have hC_even' : Even C := hC_even.mul_right (p ^ t)
  have hA_ndvd : ¬ ((p - 1) ∣ A) := fun hd ↦
    hR_ndvd ((prime_pow_coprime_pred hp t).symm.dvd_of_dvd_mul_right hd)
  have hC_ndvd' : ¬ ((p - 1) ∣ C) := fun hd ↦
    hC_ndvd ((prime_pow_coprime_pred hp t).symm.dvd_of_dvd_mul_right hd)
  have hA_pos : 0 < A := Nat.mul_pos hR_pos (pow_pos hp.pos t)
  have hC_pos : 0 < C := Nat.mul_pos (by omega) (pow_pos hp.pos t)
  obtain ⟨mr, hmr⟩ := (Nat.modEq_iff_dvd).mp hk_mod
  have hR_Z : (R : ℤ) = (k : ℤ) + (p : ℤ) ^ a * ((p : ℤ) - 1) * mr := by
    have hD : ((p ^ a * (p - 1) : ℕ) : ℤ) = (p : ℤ) ^ a * ((p : ℤ) - 1) := by zify [hp.pos]
    rw [← hD]; linear_combination hmr
  have hr_posZ : 0 < (k : ℤ) + (p : ℤ) ^ a * ((p : ℤ) - 1) * mr := by
    rw [← hR_Z]; exact_mod_cast hR_pos
  have htoNat : ((k : ℤ) + (p : ℤ) ^ a * ((p : ℤ) - 1) * mr).toNat * p ^ t = A := by
    rw [← hR_Z, Int.toNat_natCast]
  have hthm2 := theorem2_linearity (t := t) hp hp_odd hk_pos hk_dvd hk_ndvd mr hr_posZ
  rw [htoNat] at hthm2
  have hM_le : 3 * a + t + 2 ≤ modulusExp a t (vParam p a t k) := by rw [modulusExp_def]; omega
  have hthm2' : Rat.QModEq (p ^ (3 * a + t + 2))
      (∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℚ) ^ A)
      ((mr : ℚ) * ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℚ) ^ C) := by
    have hZ := Rat.qModEq_intCast_iff.mpr (Int.modEq_zero_iff_dvd.mpr
      (dvd_trans (pow_dvd_pow (p : ℤ) hM_le) hthm2))
    push_cast at hZ
    exact (hZ.add (Rat.QModEq.refl (p ^ (3 * a + t + 2))
      ((mr : ℚ) * ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℚ) ^ C))).congr (by ring) (by ring)
  have hA_va : padicValNat p A = a + t := by
    rw [show A = R * p ^ t from rfl, padicValNat_mul_prime_pow hp hR_pos, hR_va]
  have hC_va : padicValNat p C = a + t := by
    rw [show C = (k + p ^ a * (p - 1)) * p ^ t from rfl,
      padicValNat_mul_prime_pow hp (by omega), padicValNat_add_pow_pred_eq hp hp3 hk_pos hk_pa]
  have hL1_A : Rat.QModEq (p ^ (3 * a + t + 2))
      (∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℚ) ^ A) ((p ^ (a + 1) : ℚ) * bernoulli A) := by
    have hraw := sum_Icc_pow_qModEq_bernoulli hp hp3 (Nat.succ_pos a) hA_pos hA_even
    rwa [hA_va, show 2 * (a + 1) + (a + t) = 3 * a + t + 2 by omega] at hraw
  have hL1_C : Rat.QModEq (p ^ (3 * a + t + 2))
      ((mr : ℚ) * ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℚ) ^ C)
      ((p ^ (a + 1) : ℚ) * ((mr : ℚ) * bernoulli C)) := by
    have hraw := sum_Icc_pow_qModEq_bernoulli hp hp3 (Nat.succ_pos a) hC_pos hC_even'
    rw [hC_va, Nat.succ_eq_add_one, show 2 * (a + 1) + (a + t) = 3 * a + t + 2 by omega] at hraw
    exact (hraw.mul_left (Rat.isModIntegral_intCast _ mr)).congr rfl (by ring)
  have hB_AC := hL1_A.symm.trans (hthm2'.trans hL1_C)
  have hBA_int := isModIntegral_bernoulli_of_not_dvd hp hA_pos hA_even hA_ndvd
  have hBC_int := isModIntegral_bernoulli_of_not_dvd hp hC_pos hC_even' hC_ndvd'
  have hcanc1 : Rat.QModEq (p ^ (2 * a + t + 1)) (bernoulli A) ((mr : ℚ) * bernoulli C) := by
    rw [show 3 * a + t + 2 = (a + 1) + (2 * a + t + 1) by omega, pow_add] at hB_AC
    exact (hB_AC.congr (by push_cast; rfl) (by push_cast; rfl)).cancel_natCast_modulus
      (pow_ne_zero (a + 1) hp.ne_zero) (hBA_int.pow_right _)
      (((Rat.isModIntegral_intCast p mr).mul hBC_int).pow_right _)
  have hmr_CA : Rat.QModEq (p ^ (2 * a + t + 1)) ((mr : ℚ) * (C : ℚ)) (A : ℚ) := by
    obtain ⟨qk, hqk⟩ := hk_pa
    have hdvdZ : (p : ℤ) ^ (2 * a + t + 1) ∣ mr * (C : ℤ) - (A : ℤ) := by
      have hC_Z : (C : ℤ) = ((k : ℤ) + (p : ℤ) ^ a * ((p : ℤ) - 1)) * (p : ℤ) ^ t := by
        dsimp only [C]; zify [hp.pos]
      have hA_Z : (A : ℤ) = (R : ℤ) * (p : ℤ) ^ t := by dsimp only [A]; push_cast; rfl
      rw [hC_Z, hA_Z, hR_Z]
      refine ⟨(qk : ℤ) * (mr - 1), ?_⟩
      rw [show 2 * a + t + 1 = (2 * a + 1) + t by omega, pow_add]
      have hqkZ : (k : ℤ) = (p : ℤ) ^ (2 * a + 1) * (qk : ℤ) := by exact_mod_cast hqk
      linear_combination (p : ℤ) ^ t * (mr - 1) * hqkZ
    have hq := Rat.qModEq_intCast_iff.mpr (Int.modEq_zero_iff_dvd.mpr hdvdZ)
    push_cast at hq
    exact (hq.add (Rat.QModEq.refl (p ^ (2 * a + t + 1)) (A : ℚ))).congr (by ring) (by ring)
  have hBC_div_int := isModIntegral_bernoulli_div hp hC_pos hC_even' hC_ndvd'
  have hC0 : (C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
  have hA0 : (A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
  have hmul_BC : Rat.QModEq (p ^ (2 * a + t + 1)) ((mr : ℚ) * bernoulli C)
      ((A : ℚ) * (bernoulli C / (C : ℚ))) :=
    (hmr_CA.mul_right (hBC_div_int.pow_right (2 * a + t + 1))).congr
      (by field_simp [hC0]) rfl
  have hfinal : Rat.QModEq (p ^ (2 * a + t + 1))
      ((A : ℚ) * (bernoulli A / (A : ℚ))) ((A : ℚ) * (bernoulli C / (C : ℚ))) :=
    (hcanc1.trans hmul_BC).congr (by field_simp [hA0]) rfl
  rw [show 2 * a + t + 1 = (a + 1) + (a + t) by omega, ← hA_va] at hfinal
  exact qModEq_cancel_natCast_of_padicValNat hp hA_pos
    (isModIntegral_bernoulli_div hp hA_pos hA_even hA_ndvd) hBC_div_int hfinal

/-- **Case 3 Branching Step**: For $p > 3$ prime, $t \ge 1$, $k > 0$ with $2 p^{2a+1} \mid k$ and
$(p - 1) \nmid k$, we have
$B_{(k + p^a(p-1)) p^t}/((k + p^a(p-1)) p^t) \equiv
B_{(k + p^a(p-1)) p^{t-1}}/((k + p^a(p-1)) p^{t-1}) \pmod{p^{a+1}}$. -/
theorem kummer_case_three_branch {p a t k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ht : 1 ≤ t)
    (hk_pos : 0 < k) (hk_dvd : 2 * p ^ (2 * a + 1) ∣ k) (hk_ndvd : ¬ ((p - 1) ∣ k)) :
    Rat.QModEq (p ^ (a + 1))
      (bernoulli ((k + p ^ a * (p - 1)) * p ^ t) /
        (((k + p ^ a * (p - 1)) * p ^ t : ℕ) : ℚ))
      (bernoulli ((k + p ^ a * (p - 1)) * p ^ (t - 1)) /
        (((k + p ^ a * (p - 1)) * p ^ (t - 1) : ℕ) : ℚ)) := by
  have hp_odd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hp4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
  have hp5 : 5 ≤ p := by omega
  have h2_k : 2 ∣ k := dvd_trans (dvd_mul_right 2 _) hk_dvd
  have hk_pa : p ^ (2 * a + 1) ∣ k := dvd_trans (dvd_mul_left _ 2) hk_dvd
  set M := 3 * a + t + 2
  set E := p ^ (a + t - 1) * (p - 1)
  have hkt_ge : M ≤ k * p ^ t := by
    have hk_ge := Nat.le_of_dvd hk_pos hk_dvd
    have hpow := le_trans (three_pow_ge_two_mul_add_one (2 * a + 1 + t))
      (Nat.pow_le_pow_left (by omega : 3 ≤ p) _)
    have hmul : 2 * p ^ (2 * a + 1 + t) ≤ k * p ^ t := by
      rw [pow_add, ← mul_assoc]; exact Nat.mul_le_mul_right (p ^ t) hk_ge
    dsimp only [M]; omega
  have hS_dvd : ((p : ℤ) ^ M) ∣
      ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ (k * p ^ t) * ((n : ℤ) ^ E - 1) ^ p := by
    refine Finset.dvd_sum fun n _ ↦ ?_
    by_cases hpn : p ∣ n
    · obtain ⟨m, rfl⟩ := hpn
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) hkt_ge)
        (by rw [Nat.cast_mul, mul_pow]; exact dvd_mul_right _ _)) _
    · have hcop : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hpn).symm
      have hE_dvd : (p : ℤ) ^ (a + t) ∣ (n : ℤ) ^ E - 1 := by
        have hraw := zmod_pow_sub_pow_dvd (a := a) (t := t - 1) hp hcop
          (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
        rw [show a + (t - 1) + 1 = a + t by omega,
          show a + (t - 1) = a + t - 1 by omega] at hraw
        exact hraw
      have hpow_p : (p : ℤ) ^ ((a + t) * p) ∣ ((n : ℤ) ^ E - 1) ^ p := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd hE_dvd p
      have hM_le : M ≤ (a + t) * p := by dsimp only [M]; nlinarith
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (p : ℤ) hM_le) hpow_p) _
  set C := k + p ^ a * (p - 1)
  set C1 := C * p ^ t
  set C0 := C * p ^ (t - 1)
  have hC_pos : 0 < C := Nat.add_pos_left hk_pos _
  have hC1_eq : k * p ^ t + p * E = C1 := by
    dsimp only [C1, C, E]
    have h1 : p * p ^ (a + t - 1) = p ^ a * p ^ t := by
      rw [← _root_.pow_succ', show a + t - 1 + 1 = a + t by omega, pow_add]
    linear_combination (p - 1) * h1
  have hS_expand := sum_Icc_pow_mul_pow_sub_one_pow (R := ℤ) (by omega) hp_odd (p ^ (a + 1))
    (k * p ^ t) E
  rw [hC1_eq] at hS_expand
  have hL2 : ((p : ℤ) ^ M) ∣ ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ (k * p ^ t) := by
    have hL2_nat := sum_Icc_pow_modEq_zero hp hp_odd (Nat.succ_pos a)
      (by dsimp only [M] at hkt_ge; omega : (2 * a + t + 1) + (a + 1) ≤ k * p ^ t)
      (by
        rw [show 2 * a + t + 1 = (2 * a + 1) + t by omega, pow_add]
        exact mul_dvd_mul hk_pa (dvd_refl _))
      (fun hd ↦ hk_ndvd ((prime_pow_coprime_pred hp t).symm.dvd_of_dvd_mul_right hd))
    rw [show (2 * a + t + 1) + (a + 1) = M by omega] at hL2_nat
    exact_mod_cast Int.natCast_dvd_natCast.mpr hL2_nat
  obtain ⟨qa, hqa⟩ := dvd_trans (pow_dvd_pow p (by omega : a ≤ 2 * a + 1)) hk_pa
  have hmid_dvd : ((p : ℤ) ^ M) ∣
      (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) *
        ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ (k * p ^ t + i * E)) +
      (p : ℤ) * ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ C0 := by
    have hterm : ∀ i ∈ Finset.Icc 1 (p - 1),
        ((p : ℤ) ^ M) ∣
          (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) *
            (∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ (k * p ^ t + i * E)) -
          (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) * ((qa : ℤ) + (i : ℤ)) *
            ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ C0 := by
      intro i hi; rw [Finset.mem_Icc] at hi
      have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by omega
      have hposZ_lt : 0 < (k : ℤ) + (p : ℤ) ^ a * ((p : ℤ) - 1) * ((qa : ℤ) + (i : ℤ)) := by
        positivity
      have hthm2 := theorem2_linearity (t := t - 1) hp hp_odd hk_pos hk_dvd hk_ndvd
        ((qa : ℤ) + (i : ℤ)) hposZ_lt
      have hexp : ((k : ℤ) + (p : ℤ) ^ a * ((p : ℤ) - 1) * ((qa : ℤ) + (i : ℤ))).toNat *
          p ^ (t - 1) = k * p ^ t + i * E := by
        have hEqZ : (((k : ℤ) + (p : ℤ) ^ a * ((p : ℤ) - 1) * ((qa : ℤ) + (i : ℤ))).toNat *
            p ^ (t - 1) : ℤ) = (k * p ^ t + i * E : ℤ) := by
          rw [Nat.cast_mul, Int.toNat_of_nonneg hposZ_lt.le]
          have hka : (k : ℤ) = (p : ℤ) ^ a * (qa : ℤ) := by exact_mod_cast hqa
          have hpt : (p : ℤ) ^ t = (p : ℤ) * (p : ℤ) ^ (t - 1) := by
            conv_lhs => rw [show t = 1 + (t - 1) by omega, pow_add, pow_one]
          have hEat : (p : ℤ) ^ (a + t - 1) * ((p : ℤ) - 1) =
              (p : ℤ) ^ a * (p : ℤ) ^ (t - 1) * ((p : ℤ) - 1) := by
            rw [← pow_add, show a + (t - 1) = a + t - 1 by omega]
          zify [hp.pos]; rw [hpt, hEat, hka]; ring
        exact_mod_cast hEqZ
      rw [hexp] at hthm2
      have hM1 : 3 * a + t + 1 ≤ modulusExp a (t - 1) (vParam p a (t - 1) k) := by
        rw [modulusExp_def]; omega
      obtain ⟨c, hc⟩ := prime_dvd_choose hp hi.1 (by omega)
      have hmul := mul_dvd_mul (show (p : ℤ) ∣ (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) from
        ⟨(c : ℤ) * (-1 : ℤ) ^ (p - i), by rw [hc]; push_cast; ring⟩)
        (dvd_trans (pow_dvd_pow (p : ℤ) hM1) hthm2)
      rw [← _root_.pow_succ', show 3 * a + t + 1 + 1 = M by omega] at hmul
      refine dvd_trans hmul ⟨1, ?_⟩
      dsimp only [C0, C]; ring
    have hcoeff : (∑ i ∈ Finset.Icc 1 (p - 1),
        (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) * ((qa : ℤ) + (i : ℤ))) = -(p : ℤ) := by
      have h1 : (∑ i ∈ Finset.Icc 1 (p - 1),
          (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) * ((qa : ℤ) + (i : ℤ))) =
          (qa : ℤ) * (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i)) +
          (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) * (i : ℤ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, sum_Icc_choose_alt_zero (by omega) hp_odd, sum_Icc_choose_alt_mul (by omega)]
      ring
    have hid :
        (∑ i ∈ Finset.Icc 1 (p - 1),
          ((p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) *
            (∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ (k * p ^ t + i * E)) -
          (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) * ((qa : ℤ) + (i : ℤ)) *
            ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ C0)) =
        (∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) *
          ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ (k * p ^ t + i * E)) +
        (p : ℤ) * ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ C0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcoeff]; ring
    rw [← hid]; exact Finset.dvd_sum hterm
  have hdiffZ : ((p : ℤ) ^ M) ∣
      (∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ C1) -
        (p : ℤ) * ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ C0 := by
    have hid :
        (∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ C1) -
          (p : ℤ) * ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ C0 =
        (∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ (k * p ^ t) * ((n : ℤ) ^ E - 1) ^ p) +
          (∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ (k * p ^ t)) -
          ((∑ i ∈ Finset.Icc 1 (p - 1), (p.choose i : ℤ) * (-1 : ℤ) ^ (p - i) *
            ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ (k * p ^ t + i * E)) +
          (p : ℤ) * ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℤ) ^ C0) := by
      rw [hS_expand]; ring
    rw [hid]; exact dvd_sub (dvd_add hS_dvd hL2) hmid_dvd
  have hsum_q : Rat.QModEq (p ^ M)
      (∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℚ) ^ C1)
      ((p : ℚ) * ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℚ) ^ C0) := by
    have hq := Rat.qModEq_intCast_iff.mpr (Int.modEq_zero_iff_dvd.mpr hdiffZ)
    push_cast at hq
    exact (hq.add (Rat.QModEq.refl (p ^ M)
      ((p : ℚ) * ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℚ) ^ C0))).congr (by ring) (by ring)
  have hC_even : Even C :=
    (even_iff_two_dvd.mpr h2_k).add (Even.mul_left (Nat.Prime.even_sub_one hp (by omega)) _)
  have hC_ndvd : ¬ ((p - 1) ∣ C) := fun hd ↦
    hk_ndvd ((Nat.dvd_add_left (dvd_mul_left (p - 1) (p ^ a))).mp hd)
  have hC1_even : Even C1 := hC_even.mul_right (p ^ t)
  have hC0_even : Even C0 := hC_even.mul_right (p ^ (t - 1))
  have hC1_ndvd : ¬ ((p - 1) ∣ C1) := fun hd ↦
    hC_ndvd ((prime_pow_coprime_pred hp t).symm.dvd_of_dvd_mul_right hd)
  have hC0_ndvd : ¬ ((p - 1) ∣ C0) := fun hd ↦
    hC_ndvd ((prime_pow_coprime_pred hp (t - 1)).symm.dvd_of_dvd_mul_right hd)
  have hC_va : padicValNat p C = a := padicValNat_add_pow_pred_eq hp hp3 hk_pos hk_pa
  have hC1_va : padicValNat p C1 = a + t := by
    rw [show C1 = C * p ^ t from rfl, padicValNat_mul_prime_pow hp hC_pos, hC_va]
  have hC0_va : padicValNat p C0 = a + (t - 1) := by
    rw [show C0 = C * p ^ (t - 1) from rfl, padicValNat_mul_prime_pow hp hC_pos, hC_va]
  have hC1_pos : 0 < C1 := Nat.mul_pos hC_pos (pow_pos hp.pos t)
  have hC0_pos : 0 < C0 := Nat.mul_pos hC_pos (pow_pos hp.pos (t - 1))
  have hL1_C1 : Rat.QModEq (p ^ M)
      (∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℚ) ^ C1) ((p ^ (a + 1) : ℚ) * bernoulli C1) := by
    have hraw := sum_Icc_pow_qModEq_bernoulli hp hp3 (Nat.succ_pos a) hC1_pos hC1_even
    rwa [hC1_va, show 2 * (a + 1) + (a + t) = M by omega] at hraw
  have hL1_C0 : Rat.QModEq (p ^ M)
      ((p : ℚ) * ∑ n ∈ Finset.Icc 1 (p ^ (a + 1)), (n : ℚ) ^ C0)
      ((p ^ (a + 1) : ℚ) * ((p : ℚ) * bernoulli C0)) := by
    have hraw := sum_Icc_pow_qModEq_bernoulli hp hp3 (Nat.succ_pos a) hC0_pos hC0_even
    rw [hC0_va, Nat.succ_eq_add_one] at hraw
    have hscaled := hraw.mul_prime_pow_modulus (k := 1) (m := 2 * (a + 1) + (a + (t - 1)))
      (by omega)
    rw [show 1 + (2 * (a + 1) + (a + (t - 1))) = M by omega] at hscaled
    exact hscaled.congr (by ring) (by ring)
  have hB_C10 := hL1_C1.symm.trans (hsum_q.trans hL1_C0)
  have hBC1_int := isModIntegral_bernoulli_of_not_dvd hp hC1_pos hC1_even hC1_ndvd
  have hBC0_int := isModIntegral_bernoulli_of_not_dvd hp hC0_pos hC0_even hC0_ndvd
  have hcanc1 : Rat.QModEq (p ^ (2 * a + t + 1)) (bernoulli C1) ((p : ℚ) * bernoulli C0) := by
    rw [show M = (a + 1) + (2 * a + t + 1) by omega, pow_add] at hB_C10
    exact (hB_C10.congr (by push_cast; rfl) (by push_cast; rfl)).cancel_natCast_modulus
      (pow_ne_zero (a + 1) hp.ne_zero) (hBC1_int.pow_right _)
      (((Rat.isModIntegral_natCast p p).mul hBC0_int).pow_right _)
  have hC1_mul : C1 = p * C0 := by
    dsimp only [C1, C0]
    rw [show p ^ t = p * p ^ (t - 1) by rw [← _root_.pow_succ', show t - 1 + 1 = t by omega]]
    ring
  have hC1_q : (C1 : ℚ) = (p : ℚ) * (C0 : ℚ) := by exact_mod_cast hC1_mul
  have hC10 : (C1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC1_pos.ne'
  have hC00 : (C0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC0_pos.ne'
  have hBC1_div_int := isModIntegral_bernoulli_div hp hC1_pos hC1_even hC1_ndvd
  have hBC0_div_int := isModIntegral_bernoulli_div hp hC0_pos hC0_even hC0_ndvd
  have hcanc2 : Rat.QModEq (p ^ ((a + 1) + padicValNat p C1))
      ((C1 : ℚ) * (bernoulli C1 / (C1 : ℚ))) ((C1 : ℚ) * (bernoulli C0 / (C0 : ℚ))) := by
    rw [hC1_va, show a + 1 + (a + t) = 2 * a + t + 1 by omega]
    exact hcanc1.congr (by field_simp [hC10]) (by rw [hC1_q]; field_simp [hC00])
  exact qModEq_cancel_natCast_of_padicValNat hp hC1_pos hBC1_div_int hBC0_div_int hcanc2

private lemma factor_prime_pow_padicVal_sub {p a r : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hr_pos : 0 < r) (hr_even : Even r) (hndvd : ¬ ((p - 1) ∣ r))
    (hva : a ≤ padicValNat p r) :
    ∃ R t : ℕ, R * p ^ t = r ∧ 0 < R ∧ Even R ∧ padicValNat p R = a ∧ ¬ ((p - 1) ∣ R) := by
  have : Fact p.Prime := ⟨hp⟩
  set t := padicValNat p r - a
  set R := r / p ^ t
  have hpt_dvd : p ^ t ∣ r := dvd_trans (pow_dvd_pow p (by omega : t ≤ padicValNat p r))
    (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p r)
  have hR_mul : R * p ^ t = r := Nat.div_mul_cancel hpt_dvd
  have hR_pos : 0 < R := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hR_mul; omega
  have hR_even : Even R := by
    rw [even_iff_two_dvd] at hr_even ⊢
    exact ((Nat.coprime_primes Nat.prime_two hp).mpr (by
      obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega)).pow_right t |>.dvd_of_dvd_mul_right
      (hR_mul.symm ▸ hr_even)
  have hR_va : padicValNat p R = a := by
    have h1 := padicValNat_mul_prime_pow (t := t) hp hR_pos
    rw [hR_mul] at h1; omega
  exact ⟨R, t, hR_mul, hR_pos, hR_even, hR_va,
    fun hd ↦ hndvd (hR_mul ▸ dvd_mul_of_dvd_left hd (p ^ t))⟩

/-- **Case 2 + Case 3 Combined**: For $p > 3$ prime, $a \ge 0$, and positive even integers $r, s$
with $(p - 1) \nmid r$, $v_p(r) \ge a$, and $r \equiv s \pmod{p^a(p-1)}$, we have
$(1 - p^{r-1}) B_r/r \equiv (1 - p^{s-1}) B_s/s \pmod{p^{a+1}}$. -/
theorem kummer_ge_a {p a r s : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr_pos : 0 < r) (hs_pos : 0 < s) (hr_even : Even r) (hs_even : Even s)
    (hndvd : ¬ ((p - 1) ∣ r)) (hmod : r ≡ s [MOD p ^ a * (p - 1)])
    (hva : a ≤ padicValNat p r) :
    Rat.QModEq (p ^ (a + 1))
      ((1 - (p : ℚ) ^ (r - 1)) * (bernoulli r / (r : ℚ)))
      ((1 - (p : ℚ) ^ (s - 1)) * (bernoulli s / (s : ℚ))) := by
  have hp_odd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hndvd_s : ¬ ((p - 1) ∣ s) := fun hd ↦ hndvd <|
    (Nat.ModEq.dvd_iff (hmod.of_dvd (dvd_mul_left (p - 1) (p ^ a))) (dvd_refl (p - 1))).mpr hd
  have hva_s : a ≤ padicValNat p s := by
    have : Fact p.Prime := ⟨hp⟩
    have hdv_r : p ^ a ∣ r := dvd_trans (pow_dvd_pow p hva)
      (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p r)
    have hdv_s := (Nat.ModEq.dvd_iff (hmod.of_dvd (dvd_mul_right (p ^ a) (p - 1)))
      (dvd_refl (p ^ a))).mp hdv_r
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hs_pos.ne').mp hdv_s
  obtain ⟨R, tr, hR_mul, hR_pos, hR_even, hR_va, hR_ndvd⟩ :=
    factor_prime_pow_padicVal_sub hp hp_odd hr_pos hr_even hndvd hva
  obtain ⟨S, ts, hS_mul, hS_pos, hS_even, hS_va, hS_ndvd⟩ :=
    factor_prime_pow_padicVal_sub hp hp_odd hs_pos hs_even hndvd_s hva_s
  have hp_mod1 : p ≡ 1 [MOD p - 1] := by
    rw [Nat.modEq_iff_dvd]; exact ⟨-1, by zify [hp.pos]; ring⟩
  have hRS_mod : R ≡ S [MOD p ^ a * (p - 1)] := by
    have : Fact p.Prime := ⟨hp⟩
    have hpa_R : p ^ a ∣ R := by rw [← hR_va, Nat.padicValNat_def]; exact pow_multiplicity_dvd p R
    have hpa_S : p ^ a ∣ S := by rw [← hS_va, Nat.padicValNat_def]; exact pow_multiplicity_dvd p S
    have hmod_pa : R ≡ S [MOD p ^ a] :=
      (Nat.modEq_zero_iff_dvd.mpr hpa_R).trans (Nat.modEq_zero_iff_dvd.mpr hpa_S).symm
    have h1 : R * 1 ≡ R * p ^ tr [MOD p - 1] :=
      Nat.ModEq.mul_left R (by simpa only [one_pow] using hp_mod1.symm.pow tr)
    have h2 : S * 1 ≡ S * p ^ ts [MOD p - 1] :=
      Nat.ModEq.mul_left S (by simpa only [one_pow] using hp_mod1.symm.pow ts)
    rw [mul_one, hR_mul] at h1; rw [mul_one, hS_mul] at h2
    have hmod_p1 : R ≡ S [MOD p - 1] :=
      h1.trans ((hmod.of_dvd (dvd_mul_left (p - 1) (p ^ a))).trans h2.symm)
    rw [Nat.modEq_iff_dvd] at hmod_pa hmod_p1 ⊢
    exact (prime_pow_coprime_pred hp a).isCoprime.mul_dvd hmod_pa hmod_p1
  set k := 2 * p ^ (2 * a + 1) * (R / 2 + (p - 1))
  have hk_pos : 0 < k := Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hp.pos _)) (by omega)
  have hk_dvd : 2 * p ^ (2 * a + 1) ∣ k := dvd_mul_right _ _
  have hk_mod_R : k ≡ R [MOD p ^ a * (p - 1)] := by
    have hpa_k := dvd_trans (pow_dvd_pow p (by omega : a ≤ 2 * a + 1))
      (dvd_trans (dvd_mul_left _ 2) hk_dvd)
    have : Fact p.Prime := ⟨hp⟩
    have hpa_R : p ^ a ∣ R := by rw [← hR_va, Nat.padicValNat_def]; exact pow_multiplicity_dvd p R
    have hmod_pa :=
      (Nat.modEq_zero_iff_dvd.mpr hpa_k).trans (Nat.modEq_zero_iff_dvd.mpr hpa_R).symm
    have h2R : 2 * (R / 2) = R := Nat.mul_div_cancel' (even_iff_two_dvd.mp hR_even)
    have hk_red : k ≡ 2 * 1 * (R / 2 + 0) [MOD p - 1] := by
      dsimp only [k]
      exact (Nat.ModEq.mul_left 2 (by simpa only [one_pow] using hp_mod1.pow (2 * a + 1))).mul
        (Nat.ModEq.add_left (R / 2) (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (p - 1))))
    have hmod_p1 : k ≡ R [MOD p - 1] := by simpa [add_zero, h2R] using hk_red
    rw [Nat.modEq_iff_dvd] at hmod_pa hmod_p1 ⊢
    exact (prime_pow_coprime_pred hp a).isCoprime.mul_dvd hmod_pa hmod_p1
  have hk_ndvd : ¬ ((p - 1) ∣ k) := fun hd ↦
    hR_ndvd ((Nat.ModEq.dvd_iff (hk_mod_R.of_dvd (dvd_mul_left (p - 1) (p ^ a)))
      (dvd_refl (p - 1))).mp hd)
  have hbranch : ∀ t : ℕ, Rat.QModEq (p ^ (a + 1))
      (bernoulli ((k + p ^ a * (p - 1)) * p ^ t) /
        (((k + p ^ a * (p - 1)) * p ^ t : ℕ) : ℚ))
      (bernoulli (k + p ^ a * (p - 1)) / ((k + p ^ a * (p - 1) : ℕ) : ℚ)) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      exact (kummer_case_three_branch hp hp3 (Nat.succ_pos t) hk_pos hk_dvd hk_ndvd).trans
        (by simpa using ih)
  have hR_red : Rat.QModEq (p ^ (a + 1)) (bernoulli r / (r : ℚ))
      (bernoulli (k + p ^ a * (p - 1)) / ((k + p ^ a * (p - 1) : ℕ) : ℚ)) := by
    rw [← hR_mul]
    exact (kummer_case_two_base hp hp3 hR_pos hR_even hR_va hR_ndvd hk_pos hk_dvd hk_ndvd
      hk_mod_R).trans (hbranch tr)
  have hS_red : Rat.QModEq (p ^ (a + 1)) (bernoulli s / (s : ℚ))
      (bernoulli (k + p ^ a * (p - 1)) / ((k + p ^ a * (p - 1) : ℕ) : ℚ)) := by
    rw [← hS_mul]
    exact (kummer_case_two_base hp hp3 hS_pos hS_even hS_va hS_ndvd hk_pos hk_dvd hk_ndvd
      (hk_mod_R.trans hRS_mod)).trans (hbranch ts)
  have hge_fn : ∀ u : ℕ, 0 < u → Even u → a ≤ padicValNat p u → a + 2 ≤ u := fun u hu he hva' ↦ by
    have : Fact p.Prime := ⟨hp⟩
    have hpa_u : p ^ a ∣ u := dvd_trans (pow_dvd_pow p hva')
      (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p u)
    have h2pa := Nat.le_of_dvd hu (((Nat.coprime_primes Nat.prime_two hp).mpr
      (by omega)).pow_right a |>.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp he) hpa_u)
    have := three_pow_ge_two_mul_add_one a
    have := Nat.pow_le_pow_left (by omega : 3 ≤ p) a; omega
  have hkill_r := qModEq_one_sub_prime_pow_mul (m := a + 1) (r := r)
    (isModIntegral_bernoulli_div hp hr_pos hr_even hndvd)
    (by have := hge_fn r hr_pos hr_even hva; omega)
  have hkill_s := qModEq_one_sub_prime_pow_mul (m := a + 1) (r := s)
    (isModIntegral_bernoulli_div hp hs_pos hs_even hndvd_s)
    (by have := hge_fn s hs_pos hs_even hva_s; omega)
  exact hkill_r.trans ((hR_red.trans hS_red.symm).trans hkill_s.symm)

/-! ### Main Theorems: Voronoi / Kubota–Leopoldt and Classical Kummer Congruences -/

private lemma prime_gt_three_of_even_not_dvd {p r : ℕ} (hp : p.Prime) (hr_even : Even r)
    (hndvd : ¬ ((p - 1) ∣ r)) : 3 < p := by
  have hp2 : p ≠ 2 := fun h2 ↦ hndvd (h2 ▸ one_dvd r)
  have hp3 : p ≠ 3 := fun h3 ↦ hndvd (h3 ▸ even_iff_two_dvd.mp hr_even)
  have := hp.two_le; omega

/-- **Voronoi / Kubota–Leopoldt Generalized Kummer Congruence**: For any prime $p$, nonnegative
integer $a$, and positive even integers $r, s$ with $(p - 1) \nmid r$ and
$r \equiv s \pmod{p^a (p - 1)}$,
$$(1 - p^{r-1}) \frac{B_r}{r} \equiv (1 - p^{s-1}) \frac{B_s}{s} \pmod{p^{a+1}}.$$ -/
theorem voronoi_kubota_leopoldt_kummer_congruence {p a r s : ℕ} (hp : p.Prime)
    (hr_pos : 0 < r) (hs_pos : 0 < s) (hr_even : Even r) (hs_even : Even s)
    (hndvd : ¬ ((p - 1) ∣ r)) (hmod : r ≡ s [MOD p ^ a * (p - 1)]) :
    Rat.QModEq (p ^ (a + 1))
      ((1 - (p : ℚ) ^ (r - 1)) * (bernoulli r / (r : ℚ)))
      ((1 - (p : ℚ) ^ (s - 1)) * (bernoulli s / (s : ℚ))) := by
  have hp3 := prime_gt_three_of_even_not_dvd hp hr_even hndvd
  induction a generalizing r s with
  | zero => exact kummer_ge_a hp hp3 hr_pos hs_pos hr_even hs_even hndvd hmod (Nat.zero_le _)
  | succ a ih =>
    by_cases hva : padicValNat p r < a + 1
    · have hIH : ∀ {r' s' : ℕ}, 0 < r' → 0 < s' → Even r' → Even s' → ¬ ((p - 1) ∣ r') →
          r' ≡ s' [MOD p ^ (a + 1 - 1) * (p - 1)] →
          Rat.QModEq (p ^ (a + 1))
            ((1 - (p : ℚ) ^ (r' - 1)) * (bernoulli r' / (r' : ℚ)))
            ((1 - (p : ℚ) ^ (s' - 1)) * (bernoulli s' / (s' : ℚ))) := by
        intro r' s' hr' hs' hre' hse' hnd' hmod'
        rw [Nat.add_sub_cancel] at hmod'
        exact ih hr' hs' hre' hse' hnd' hmod'
      rcases le_total r s with hrs | hsr
      · exact kummer_case_one hp hp3 (Nat.succ_pos a) (by obtain ⟨k, rfl⟩ := hr_even; omega)
          hr_even hndvd hva hrs hmod hIH
      · have hndvd_s : ¬ ((p - 1) ∣ s) := fun hd ↦ hndvd <|
          (Nat.ModEq.dvd_iff (hmod.of_dvd (dvd_mul_left (p - 1) (p ^ (a + 1))))
            (dvd_refl (p - 1))).mpr hd
        have hva_s : padicValNat p s < a + 1 := by
          by_contra hge; push Not at hge
          have : Fact p.Prime := ⟨hp⟩
          have hdv_s : p ^ (a + 1) ∣ s := dvd_trans (pow_dvd_pow p hge)
            (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p s)
          have hdv_r : p ^ (a + 1) ∣ r := (Nat.ModEq.dvd_iff
            (hmod.of_dvd (dvd_mul_right (p ^ (a + 1)) (p - 1))) (dvd_refl _)).mpr hdv_s
          have hge_r : a + 1 ≤ padicValNat p r := by
            rw [Nat.padicValNat_def]
            exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hr_pos.ne').mp hdv_r
          omega
        exact (kummer_case_one hp hp3 (Nat.succ_pos a) (by obtain ⟨k, rfl⟩ := hs_even; omega)
          hs_even hndvd_s hva_s hsr hmod.symm hIH).symm
    · push Not at hva
      exact kummer_ge_a hp hp3 hr_pos hs_pos hr_even hs_even hndvd hmod hva

/-- **Classical Kummer Congruence**: For any prime $p$ and positive even integers $r, s$ with
$(p - 1) \nmid r$ and $r \equiv s \pmod{p - 1}$,
$$\frac{B_r}{r} \equiv \frac{B_s}{s} \pmod p.$$ -/
theorem kummer_congruence_classical {p r s : ℕ} (hp : p.Prime)
    (hr_pos : 0 < r) (hs_pos : 0 < s) (hr_even : Even r) (hs_even : Even s)
    (hndvd : ¬ ((p - 1) ∣ r)) (hmod : r ≡ s [MOD p - 1]) :
    Rat.QModEq p (bernoulli r / (r : ℚ)) (bernoulli s / (s : ℚ)) := by
  have hndvd_s : ¬ ((p - 1) ∣ s) := fun hd ↦
    hndvd ((Nat.ModEq.dvd_iff hmod (dvd_refl (p - 1))).mpr hd)
  have hv := voronoi_kubota_leopoldt_kummer_congruence (a := 0) hp hr_pos hs_pos hr_even hs_even
    hndvd (by simpa using hmod)
  rw [zero_add, pow_one] at hv
  have hr2 : 2 ≤ r := by obtain ⟨k, rfl⟩ := hr_even; omega
  have hs2 : 2 ≤ s := by obtain ⟨k, rfl⟩ := hs_even; omega
  have hkill_r : Rat.QModEq p ((1 - (p : ℚ) ^ (r - 1)) * (bernoulli r / (r : ℚ)))
      (bernoulli r / (r : ℚ)) := by
    simpa [pow_one] using qModEq_one_sub_prime_pow_mul (m := 1)
      (isModIntegral_bernoulli_div hp hr_pos hr_even hndvd) (by omega : 1 ≤ r - 1)
  have hkill_s : Rat.QModEq p ((1 - (p : ℚ) ^ (s - 1)) * (bernoulli s / (s : ℚ)))
      (bernoulli s / (s : ℚ)) := by
    simpa [pow_one] using qModEq_one_sub_prime_pow_mul (m := 1)
      (isModIntegral_bernoulli_div hp hs_pos hs_even hndvd_s) (by omega : 1 ≤ s - 1)
  exact hkill_r.symm.trans (hv.trans hkill_s)

end Papers.arxiv_2305_05522
