module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "On the q-binomial
   identities involving the Legendre symbol modulo 3", arXiv:2302.06017,
   https://arxiv.org/abs/2302.06017, DOI: https://doi.org/10.1016/j.disc.2023.113824. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LegendreSymbol.Eisenstein
public import PaperLib.NumberTheory.QSeries.AsymmetricJacobi

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Modulo-3 Seed $q$-Binomial Identities

This module formalizes the six Section 2 finite $q$-binomial seed theorems (compiled Theorems
2.1--2.6,  and --) involving the Legendre symbol
modulo $3$ from Alexander Berkovich, *"On the $q$-binomial identities involving the Legendre
symbol modulo 3"* (`arXiv:2302.06017`), together with the polynomial seed underlying
and the intermediate squared-base form of compiled Theorem 2.1,
all proved over $\mathbb{C}$ under standard Lean axioms from
`QAnalogue.sum_Icc_zBinom_sq_mul_zpow_eq_qPochhammer`,
`QAnalogue.sum_Icc_zBinom_sq_mul_zpow_sub_eq_qPochhammer`, and Eisenstein's root-of-unity
formula `ZMod.legendreSym_three_eq_exp_sub_inv`.

## Main declarations

* `Papers.arxiv_2302_06017.theorem_1_5_sq`: squared-base ($q^2$) polynomial seed identity.
* `Papers.arxiv_2302_06017.theorem_1_5`: untwisted polynomial seed with exponent
  $\binom{j-1}{2}$ and even upper index $2L$.
* `Papers.arxiv_2302_06017.theorem_1_7`: untwisted polynomial seed with exponent
  $\binom{j-1}{2}$ and odd upper index $2L + 1$.
* `Papers.arxiv_2302_06017.theorem_1_8`: alternating squared-base seed with
  $\left(\frac{j+1}{3}\right)$ and upper index $2L + 1$, lower index $L + j$.
* `Papers.arxiv_2302_06017.theorem_1_9`: alternating squared-base seed with
  $\left(\frac{j+1}{3}\right)$ and upper index $2L$, lower index $L + j$.
* `Papers.arxiv_2302_06017.theorem_1_10`: alternating squared-base seed with
  $\left(\frac{j+1}{3}\right)$ and upper index $2L + 1$, lower index $L - j$ (Slater (124) seed).
* `Papers.arxiv_2302_06017.theorem_1_11`: alternating squared-base seed with
  $\left(\frac{j}{3}\right)$ and upper index $2L + 1$, lower index $L - j$ (Slater (125) seed).
* `Papers.arxiv_2302_06017.mclaughlin_sills_seed`: untwisted polynomial seed with
  $\left(\frac{j+1}{3}\right)$ and exponent $\binom{j+1}{2}$ underlying the McLaughlin--Sills
  hierarchy.

## Source correspondence

* `main.tex` lines 210--229: `theorem_1_5_sq`,
  `theorem_1_5`.
* `main.tex` lines 263--282: `theorem_1_7`.
* `main.tex` lines 151--154 and 309--329: `theorem_1_8`.
* `main.tex` lines 348--363: `theorem_1_9`.
* `main.tex` lines 388--419: `theorem_1_10`.
* `main.tex` lines 442--460: `theorem_1_11`.
* `main.tex` lines 300--305 ( seed): `mclaughlin_sills_seed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_06017

/-! ### Cube roots of unity, cyclotomic $q$-Pochhammer factorizations, and nonvanishing -/

section Helpers

private noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma omega_ne_zero : omega ≠ 0 := Complex.exp_ne_zero _

private lemma omega_pow_three : omega ^ 3 = 1 := by
  rw [omega, ← Complex.exp_nat_mul]
  simp [show (3 : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by ring]

private lemma omega_ne_one : omega ≠ 1 := by
  intro h
  rw [omega, Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : (1 / 3 : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi (by linear_combination hn)
  have hre := congrArg Complex.re hdiv
  simp only [Complex.div_ofNat_re, Complex.one_re, Complex.intCast_re] at hre
  have hint : (1 : ℤ) = 3 * n := by exact_mod_cast (by linarith : (1 : ℝ) = 3 * (n : ℝ))
  omega

private lemma omega_sq_add_add_one : omega ^ 2 + omega + 1 = 0 := by
  have hmul : (omega - 1) * (omega ^ 2 + omega + 1) = 0 := by
    linear_combination omega_pow_three
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr omega_ne_one)

private lemma omega_inv : omega⁻¹ = omega ^ 2 :=
  inv_eq_of_mul_eq_one_right (by linear_combination omega_pow_three)

private lemma omega_inv_sq_add_add_one : (omega⁻¹) ^ 2 + omega⁻¹ + 1 = 0 := by
  rw [omega_inv]
  linear_combination (omega ^ 2 - omega + 1) * omega_sq_add_add_one

private lemma omega_inv_pow_three : (omega⁻¹) ^ 3 = 1 := by
  rw [inv_pow, omega_pow_three, inv_one]

private lemma omega_sub_inv_ne_zero : omega - omega⁻¹ ≠ 0 := by
  intro h
  have hmul : omega * (omega - omega⁻¹) = 0 := by rw [h, mul_zero]
  rw [mul_sub, mul_inv_cancel₀ omega_ne_zero] at hmul
  have hsq : omega ^ 2 = 1 := by linear_combination hmul
  have homega : omega = -2 := by linear_combination omega_sq_add_add_one - hsq
  have hfour : (1 : ℂ) = 4 := by
    calc
      (1 : ℂ) = omega ^ 2 := hsq.symm
      _ = (-2 : ℂ) ^ 2 := by rw [homega]
      _ = 4 := by norm_num
  norm_num at hfour

private lemma cube_root_neg_inv_add_one {z : ℂ} (hz_cyc : z ^ 2 + z + 1 = 0)
    (hz3 : z ^ 3 = 1) : -(1 + z⁻¹) = z := by
  have hzinv : z⁻¹ = z ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hz3])
  rw [hzinv]
  linear_combination -hz_cyc

private lemma cube_root_neg_inv_mul_one_add {z : ℂ} (hz_cyc : z ^ 2 + z + 1 = 0)
    (hz3 : z ^ 3 = 1) : (-z⁻¹) * (1 + z) = z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz3
  have hzinv : z⁻¹ = z ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hz3])
  rw [neg_mul, mul_add, mul_one, inv_mul_cancel₀ hz0, hzinv]
  linear_combination -hz_cyc

private lemma legendreSym_three_eq_omega (j : ℤ) :
    (legendreSym 3 j : ℂ) = (omega ^ j - omega⁻¹ ^ j) / (omega - omega⁻¹) :=
  ZMod.legendreSym_three_eq_exp_sub_inv j

private lemma sum_legendreSym_three_split (s : Finset ℤ) (f : ℤ → ℂ) (F : ℂ → ℂ)
    (h0 : ∑ j ∈ s, omega ^ j * f j = F omega)
    (h1 : ∑ j ∈ s, omega⁻¹ ^ j * f j = F omega⁻¹) :
    ∑ j ∈ s, (legendreSym 3 j : ℂ) * f j = (F omega - F omega⁻¹) / (omega - omega⁻¹) := by
  have hsub : ∀ j : ℤ, (legendreSym 3 j : ℂ) * f j =
      (omega ^ j * f j - omega⁻¹ ^ j * f j) / (omega - omega⁻¹) := by
    intro j; rw [legendreSym_three_eq_omega]; ring
  simp_rw [hsub, ← Finset.sum_div, Finset.sum_sub_distrib, h0, h1]

private lemma sum_legendreSym_three_succ_split (s : Finset ℤ) (f : ℤ → ℂ) (F : ℂ → ℂ)
    (h0 : ∑ j ∈ s, omega ^ (j + 1) * f j = F omega)
    (h1 : ∑ j ∈ s, omega⁻¹ ^ (j + 1) * f j = F omega⁻¹) :
    ∑ j ∈ s, (legendreSym 3 (j + 1) : ℂ) * f j = (F omega - F omega⁻¹) / (omega - omega⁻¹) := by
  have hsub : ∀ j : ℤ, (legendreSym 3 (j + 1) : ℂ) * f j =
      (omega ^ (j + 1) * f j - omega⁻¹ ^ (j + 1) * f j) / (omega - omega⁻¹) := by
    intro j; rw [legendreSym_three_eq_omega]; ring
  simp_rw [hsub, ← Finset.sum_div, Finset.sum_sub_distrib, h0, h1]

private lemma qPochhammer_neg_omega_mul_neg_inv (b : ℂ) {k : ℕ}
    (hb : TauCeti.qPochhammer (-1) b k ≠ 0) :
    TauCeti.qPochhammer (-omega) b k * TauCeti.qPochhammer (-omega⁻¹) b k =
      TauCeti.qPochhammer (-1) (b ^ 3) k / TauCeti.qPochhammer (-1) b k := by
  rw [eq_div_iff hb, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
    TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpow : (b ^ i) ^ 3 = (b ^ 3) ^ i := by rw [← pow_mul, mul_comm i 3, pow_mul]
  rw [omega_inv]
  linear_combination (b ^ i + (b ^ i) ^ 2 * omega + (b ^ i) ^ 3 * (omega - 1)) *
      omega_sq_add_add_one + hpow

private lemma qPochhammer_pos_omega_mul_pos_inv (q : ℂ) {k : ℕ}
    (hq : TauCeti.qPochhammer q (q ^ 2) k ≠ 0) :
    TauCeti.qPochhammer (omega * q) (q ^ 2) k * TauCeti.qPochhammer (omega⁻¹ * q) (q ^ 2) k =
      TauCeti.qPochhammer (q ^ 3) (q ^ 6) k / TauCeti.qPochhammer q (q ^ 2) k := by
  rw [eq_div_iff hq, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
    TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpow : (q * (q ^ 2) ^ i) ^ 3 = q ^ 3 * (q ^ 6) ^ i := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (i * 3) = 6 * i by ring, pow_mul]
  rw [omega_inv]
  linear_combination (-q * (q ^ 2) ^ i + (q * (q ^ 2) ^ i) ^ 2 * omega -
      (q * (q ^ 2) ^ i) ^ 3 * (omega - 1)) * omega_sq_add_add_one - hpow

private lemma qPochhammer_mul_sq_succ (q z : ℂ) (L : ℕ) :
    TauCeti.qPochhammer (q * z) (q ^ 2) (L + 1) =
      TauCeti.qPochhammer (z * q) (q ^ 2) L * (1 - z * q ^ (1 + 2 * L)) := by
  rw [TauCeti.qPochhammer_succ, mul_comm q z, ← pow_mul, mul_assoc,
    show q * q ^ (2 * L) = q ^ (1 + 2 * L) by rw [add_comm, ← pow_succ']]

private lemma one_add_pow_ne_zero {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (m : ℕ) :
    1 + q ^ m ≠ 0 := by
  cases m with
  | zero => norm_num
  | succ m =>
    intro h
    apply hq (2 * m + 1)
    linear_combination (1 - q ^ (m + 1)) * h

private lemma qPochhammer_neg_one_ne_zero {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    (k : ℕ) : TauCeti.qPochhammer (-1) q k ≠ 0 := by
  rw [TauCeti.qPochhammer_def]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
    simpa [sub_neg_eq_add] using one_add_pow_ne_zero hq i

private lemma qPochhammer_odd_ne_zero {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (2 * m + 1) ≠ 0)
    (k : ℕ) : TauCeti.qPochhammer q (q ^ 2) k ≠ 0 := by
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  rw [← pow_mul, ← pow_succ']
  exact hq i

private lemma pow_sq_ne_one_of {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (2 * (m + 1)) ≠ 0) (m : ℕ) :
    1 - (q ^ 2) ^ (m + 1) ≠ 0 := by
  simpa [← pow_mul] using hq m

private lemma exists_sq_complex {q : ℂ} (hq : q ≠ 0) : ∃ t : ℂ, t ≠ 0 ∧ t ^ 2 = q := by
  refine ⟨Complex.exp (Complex.log q / 2), Complex.exp_ne_zero _, ?_⟩
  rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.log q / 2) = Complex.log q by
    push_cast; ring, Complex.exp_log hq]

private lemma two_mul_pred_mul_sub_two_div_two (j : ℤ) :
    2 * ((j - 1) * (j - 2) / 2) = j ^ 2 - 3 * j + 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self (j - 1)).two_dvd
  have hj : (j - 1) * (j - 2) = 2 * m := by linear_combination hm
  rw [hj, Int.mul_ediv_cancel_left _ (by norm_num)]
  linear_combination -hj

private lemma two_mul_mul_succ_div_two (j : ℤ) :
    2 * (j * (j + 1) / 2) = j ^ 2 + j := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self (j + 1)).two_dvd
  have hj : j * (j + 1) = 2 * m := by linear_combination hm
  rw [hj, Int.mul_ediv_cancel_left _ (by norm_num)]
  linear_combination -hj

private lemma sq_zpow_pred_mul_sub_two_div_two (t : ℂ) (j : ℤ) :
    (t ^ 2) ^ ((j - 1) * (j - 2) / 2) = t ^ (j ^ 2 - 3 * j + 2) := by
  by_cases ht : t = 0
  · subst ht
    have h2 := two_mul_pred_mul_sub_two_div_two j
    by_cases h0 : (j - 1) * (j - 2) / 2 = 0
    · rw [h0, show j ^ 2 - 3 * j + 2 = 0 by omega, zero_pow two_ne_zero, zpow_zero]
    · have hne : j ^ 2 - 3 * j + 2 ≠ 0 := by omega
      rw [zero_pow two_ne_zero, zero_zpow _ h0, zero_zpow _ hne]
  · rw [← zpow_natCast t 2, ← zpow_mul, Nat.cast_ofNat, two_mul_pred_mul_sub_two_div_two]

private lemma sq_zpow_mul_succ_div_two (t : ℂ) (j : ℤ) :
    (t ^ 2) ^ (j * (j + 1) / 2) = t ^ (j ^ 2 + j) := by
  by_cases ht : t = 0
  · subst ht
    have h2 := two_mul_mul_succ_div_two j
    by_cases h0 : j * (j + 1) / 2 = 0
    · rw [h0, show j ^ 2 + j = 0 by omega, zero_pow two_ne_zero, zpow_zero]
    · have hne : j ^ 2 + j ≠ 0 := by omega
      rw [zero_pow two_ne_zero, zero_zpow _ h0, zero_zpow _ hne]
  · rw [← zpow_natCast t 2, ← zpow_mul, Nat.cast_ofNat, two_mul_mul_succ_div_two]

end Helpers

/-! ### Theorems 1.5 and 1.7 (untwisted $\binom{j-1}{2}$ seeds) -/

section UntwistedSeeds

private lemma omega_three_tail_diff (q2 u : ℂ) :
    ((1 + omega * u) * (1 + omega * (q2 * u)) * (1 + omega * (q2 ^ 2 * u)) -
        (1 + omega⁻¹ * u) * (1 + omega⁻¹ * (q2 * u)) * (1 + omega⁻¹ * (q2 ^ 2 * u))) /
      (omega - omega⁻¹) = (1 + q2 + q2 ^ 2) * u * (1 - q2 * u) := by
  rw [div_eq_iff omega_sub_inv_ne_zero, omega_inv]
  linear_combination
    -((q2 + q2 ^ 2 + q2 ^ 3) * u ^ 2 * omega + q2 ^ 3 * u ^ 3 * omega ^ 3) * omega_pow_three

private lemma omega_two_tail_diff (q2 u : ℂ) :
    ((1 + omega * u) * (1 + omega * (q2 * u)) -
        (1 + omega⁻¹ * u) * (1 + omega⁻¹ * (q2 * u))) /
      (omega - omega⁻¹) = u * (1 + q2 - q2 * u) := by
  rw [div_eq_iff omega_sub_inv_ne_zero, omega_inv]
  linear_combination -q2 * u ^ 2 * omega * omega_pow_three

/-- Squared-base ($q^2$) polynomial seed identity with $\left(\frac{j}{3}\right)$ and exponent
$j^2 - 3j + 2$: for every $q \in \mathbb{C}$ with $1 - q^{2(m+1)} \ne 0$ for all
$m \in \mathbb{N}$ and every $L \in \mathbb{N}$,
$$\sum_{j = -L}^L \left(\frac{j}{3}\right) q^{j^2 - 3j + 2} \binom{2L}{L + j}_{q^2}
= \begin{cases}
\dfrac{(-1; q^6)_{L-1}}{(-1; q^2)_{L-1}} \dfrac{1 - q^6}{1 - q^2} q^{2(L - 1)} (1 - q^{2L}),
& L > 0,\\ 0, & L = 0. \end{cases}$$ -/
theorem theorem_1_5_sq {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (2 * (m + 1)) ≠ 0) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
        (legendreSym 3 j : ℂ) * q ^ (j ^ 2 - 3 * j + 2) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + j) =
      if 0 < L then
        (TauCeti.qPochhammer (-1) (q ^ 6) (L - 1) /
            TauCeti.qPochhammer (-1) (q ^ 2) (L - 1)) *
          ((1 - q ^ 6) / (1 - q ^ 2)) * q ^ (2 * (L - 1)) * (1 - q ^ (2 * L))
      else 0 := by
  by_cases hL0 : L = 0
  · subst hL0; simp [ZMod.legendreSym_three_eq_ite]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.pos_of_ne_zero hL0) h)]
  by_cases hq0 : q = 0
  · subst hq0
    rcases L with _ | k
    · exact absurd rfl hL0
    cases k with
    | zero =>
      have hset : Finset.Icc (-((0 + 1 : ℕ) : ℤ)) ((0 + 1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
      rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      simp [ZMod.legendreSym_three_eq_ite]
    | succ k =>
      have hsub : ({1, 2} : Finset ℤ) ⊆
          Finset.Icc (-((k + 1 + 1 : ℕ) : ℤ)) ((k + 1 + 1 : ℕ) : ℤ) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_Icc]; rcases hj with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by decide)]
        have h1 : (legendreSym 3 1 : ℂ) = 1 := by rw [ZMod.legendreSym_three_eq_ite]; norm_num
        have h2 : (legendreSym 3 2 : ℂ) = -1 := by rw [ZMod.legendreSym_three_eq_ite]; norm_num
        have hz1 : QAnalogue.zBinom ((0 : ℂ) ^ 2) (2 * ((k + 1 + 1 : ℕ) : ℤ))
            (((k + 1 + 1 : ℕ) : ℤ) + 1) = 1 := by
          rw [zero_pow two_ne_zero, QAnalogue.zBinom_zero_base,
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (0 : ℤ) ≤ _ ∧ _ ≤ _) h)]
        have hz2 : QAnalogue.zBinom ((0 : ℂ) ^ 2) (2 * ((k + 1 + 1 : ℕ) : ℤ))
            (((k + 1 + 1 : ℕ) : ℤ) + 2) = 1 := by
          rw [zero_pow two_ne_zero, QAnalogue.zBinom_zero_base,
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (0 : ℤ) ≤ _ ∧ _ ≤ _) h)]
        rw [h1, h2, hz1, hz2, show (1 : ℤ) ^ 2 - 3 * 1 + 2 = 0 by norm_num,
          show (2 : ℤ) ^ 2 - 3 * 2 + 2 = 0 by norm_num, zpow_zero]
        simp
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne : j ^ 2 - 3 * j + 2 ≠ 0 := by
          intro h
          rcases mul_eq_zero.mp (by linear_combination h : (j - 1) * (j - 2) = 0) with h1 | h2
          · exact hj.1 (by omega)
          · exact hj.2 (by omega)
        rw [zero_zpow _ hne, mul_zero, zero_mul]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, L = k + 1 := ⟨L - 1, by omega⟩
    have hq2 : ∀ m : ℕ, 1 - (q ^ 2) ^ (m + 1) ≠ 0 := pow_sq_ne_one_of hq
    have hneg_ne : TauCeti.qPochhammer (-1) (q ^ 2) k ≠ 0 :=
      qPochhammer_neg_one_ne_zero hq2 k
    have hden_ne : 1 - q ^ 2 ≠ 0 := by simpa using hq 0
    let F : ℂ → ℂ := fun z ↦
      q ^ 2 * (TauCeti.qPochhammer (-q ^ 4 * z⁻¹) (q ^ 2) (k + 1) *
        TauCeti.qPochhammer (-q ^ (-2 : ℤ) * z) (q ^ 2) (k + 1))
    have hsumF : ∀ z : ℂ, z ≠ 0 →
        (∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
          z ^ j * (q ^ (j ^ 2 - 3 * j + 2) *
            QAnalogue.zBinom (q ^ 2) (2 * ((k + 1 : ℕ) : ℤ)) (((k + 1 : ℕ) : ℤ) + j))) = F z := by
      intro z hz
      have hterm : ∀ j : ℤ,
          z ^ j * (q ^ (j ^ 2 - 3 * j + 2) *
            QAnalogue.zBinom (q ^ 2) (2 * ((k + 1 : ℕ) : ℤ)) (((k + 1 : ℕ) : ℤ) + j)) =
            q ^ 2 * (q ^ (j ^ 2) * (z * q ^ (-3 : ℤ)) ^ j *
              QAnalogue.zBinom (q ^ 2) (((k + 1 + (k + 1) : ℕ) : ℤ))
                (((k + 1 : ℕ) : ℤ) + j)) := by
        intro j
        have hqpow : q ^ (j ^ 2 - 3 * j + 2) = q ^ 2 * (q ^ (j ^ 2) * (q ^ (-3 : ℤ)) ^ j) := by
          rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
        rw [hqpow, mul_zpow, show (2 * ((k + 1 : ℕ) : ℤ)) = ((k + 1 + (k + 1) : ℕ) : ℤ) by
          push_cast; ring]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [QAnalogue.sum_Icc_zBinom_sq_mul_zpow_eq_qPochhammer q
        (mul_ne_zero hz (zpow_ne_zero _ hq0)) (k + 1) (k + 1) le_rfl le_rfl]
      have h1 : -q / (z * q ^ (-3 : ℤ)) = -q ^ 4 * z⁻¹ := by
        rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]; field_simp [hq0, hz]
      have h2 : -q * (z * q ^ (-3 : ℤ)) = -q ^ (-2 : ℤ) * z := by
        rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, show (-2 : ℤ) = -(2 : ℕ) from rfl,
          zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        field_simp [hq0]
      rw [h1, h2]
    have hsplit := sum_legendreSym_three_split (Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ))
      (fun j ↦ q ^ (j ^ 2 - 3 * j + 2) *
        QAnalogue.zBinom (q ^ 2) (2 * ((k + 1 : ℕ) : ℤ)) (((k + 1 : ℕ) : ℤ) + j)) F
      (hsumF omega omega_ne_zero) (hsumF omega⁻¹ (inv_ne_zero omega_ne_zero))
    have hF_eval : ∀ z : ℂ, z ^ 2 + z + 1 = 0 → z ^ 3 = 1 →
        F z = -(TauCeti.qPochhammer (-z) (q ^ 2) k * TauCeti.qPochhammer (-z⁻¹) (q ^ 2) k) *
          ((1 + z⁻¹ * q ^ (2 * k)) * (1 + z⁻¹ * (q ^ 2 * q ^ (2 * k))) *
            (1 + z⁻¹ * ((q ^ 2) ^ 2 * q ^ (2 * k)))) := by
      intro z hz_cyc hz3
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz3
      have hL1 : TauCeti.qPochhammer (-q ^ (-2 : ℤ) * z) (q ^ 2) (k + 1) =
          (1 + q ^ (-2 : ℤ) * z) * TauCeti.qPochhammer (-z) (q ^ 2) k := by
        rw [TauCeti.qPochhammer_succ_left]
        have hzarg : -q ^ (-2 : ℤ) * z * q ^ 2 = -z := by
          rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]
          field_simp [hq0]
        rw [hzarg]; ring
      have hq2_lead : q ^ 2 * (1 + q ^ (-2 : ℤ) * z) = -(1 + z⁻¹) * (1 + z⁻¹ * q ^ 2) := by
        have hqmul : q ^ 2 * q ^ (-2 : ℤ) = 1 := by
          rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]; field_simp [hq0]
        calc
          q ^ 2 * (1 + q ^ (-2 : ℤ) * z) = q ^ 2 + z := by
            rw [mul_add, mul_one, ← mul_assoc, hqmul, one_mul]
          _ = z * (1 + z⁻¹ * q ^ 2) := by
            rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul, add_comm]
          _ = -(1 + z⁻¹) * (1 + z⁻¹ * q ^ 2) := by rw [cube_root_neg_inv_add_one hz_cyc hz3]
      have hshift : (1 + z⁻¹) * (1 + z⁻¹ * q ^ 2) *
          TauCeti.qPochhammer (-q ^ 4 * z⁻¹) (q ^ 2) (k + 1) =
          TauCeti.qPochhammer (-z⁻¹) (q ^ 2) (k + 3) := by
        rw [TauCeti.qPochhammer_succ_left (-z⁻¹) (q ^ 2) (k + 2),
          TauCeti.qPochhammer_succ_left (-z⁻¹ * q ^ 2) (q ^ 2) (k + 1)]
        rw [show -z⁻¹ * q ^ 2 * q ^ 2 = -q ^ 4 * z⁻¹ by ring]; ring
      have hsplit3 : TauCeti.qPochhammer (-z⁻¹) (q ^ 2) (k + 3) =
          TauCeti.qPochhammer (-z⁻¹) (q ^ 2) k *
            (1 + z⁻¹ * q ^ (2 * k)) * (1 + z⁻¹ * (q ^ 2 * q ^ (2 * k))) *
            (1 + z⁻¹ * ((q ^ 2) ^ 2 * q ^ (2 * k))) := by
        rw [TauCeti.qPochhammer_succ (-z⁻¹) (q ^ 2) (k + 2),
          TauCeti.qPochhammer_succ (-z⁻¹) (q ^ 2) (k + 1),
          TauCeti.qPochhammer_succ (-z⁻¹) (q ^ 2) k, ← pow_mul,
          show (q ^ 2) ^ (k + 1) = q ^ 2 * q ^ (2 * k) by rw [pow_succ', ← pow_mul],
          show (q ^ 2) ^ (k + 2) = (q ^ 2) ^ 2 * q ^ (2 * k) by rw [pow_add, ← pow_mul, mul_comm]]
        ring
      dsimp only [F]
      rw [hL1, show q ^ 2 * (TauCeti.qPochhammer (-q ^ 4 * z⁻¹) (q ^ 2) (k + 1) *
          ((1 + q ^ (-2 : ℤ) * z) * TauCeti.qPochhammer (-z) (q ^ 2) k)) =
          (q ^ 2 * (1 + q ^ (-2 : ℤ) * z)) * TauCeti.qPochhammer (-q ^ 4 * z⁻¹) (q ^ 2) (k + 1) *
          TauCeti.qPochhammer (-z) (q ^ 2) k by ring,
        hq2_lead, show -(1 + z⁻¹) * (1 + z⁻¹ * q ^ 2) *
          TauCeti.qPochhammer (-q ^ 4 * z⁻¹) (q ^ 2) (k + 1) =
          -((1 + z⁻¹) * (1 + z⁻¹ * q ^ 2) *
            TauCeti.qPochhammer (-q ^ 4 * z⁻¹) (q ^ 2) (k + 1)) by ring,
        hshift, hsplit3]
      ring
    have hF1 := hF_eval omega omega_sq_add_add_one omega_pow_three
    have hF2 := hF_eval omega⁻¹ omega_inv_sq_add_add_one omega_inv_pow_three
    rw [inv_inv] at hF2
    simp_rw [mul_assoc] at hsplit ⊢
    rw [hsplit, hF1, hF2, show -(TauCeti.qPochhammer (-omega) (q ^ 2) k *
        TauCeti.qPochhammer (-omega⁻¹) (q ^ 2) k) * ((1 + omega⁻¹ * q ^ (2 * k)) *
        (1 + omega⁻¹ * (q ^ 2 * q ^ (2 * k))) * (1 + omega⁻¹ * ((q ^ 2) ^ 2 * q ^ (2 * k)))) -
        -(TauCeti.qPochhammer (-omega⁻¹) (q ^ 2) k *
        TauCeti.qPochhammer (-omega) (q ^ 2) k) * ((1 + omega * q ^ (2 * k)) *
        (1 + omega * (q ^ 2 * q ^ (2 * k))) * (1 + omega * ((q ^ 2) ^ 2 * q ^ (2 * k)))) =
        (TauCeti.qPochhammer (-omega) (q ^ 2) k * TauCeti.qPochhammer (-omega⁻¹) (q ^ 2) k) *
          ((1 + omega * q ^ (2 * k)) * (1 + omega * (q ^ 2 * q ^ (2 * k))) *
            (1 + omega * ((q ^ 2) ^ 2 * q ^ (2 * k))) -
          (1 + omega⁻¹ * q ^ (2 * k)) * (1 + omega⁻¹ * (q ^ 2 * q ^ (2 * k))) *
            (1 + omega⁻¹ * ((q ^ 2) ^ 2 * q ^ (2 * k)))) by ring,
      mul_div_assoc, omega_three_tail_diff, qPochhammer_neg_omega_mul_neg_inv (q ^ 2) hneg_ne,
      show (k + 1 - 1) = k by omega, show (q ^ 2) ^ 3 = q ^ 6 by ring,
      show 1 + q ^ 2 + (q ^ 2) ^ 2 = (1 - q ^ 6) / (1 - q ^ 2) by rw [eq_div_iff hden_ne]; ring,
      show q ^ 2 * q ^ (2 * k) = q ^ (2 * (k + 1)) by
        rw [← pow_add, show 2 + 2 * k = 2 * (k + 1) by ring]]
    ring

/-- Untwisted polynomial seed identity with $\left(\frac{j}{3}\right)$, exponent $\binom{j-1}{2}$,
and even upper index $2L$: for every $q \in \mathbb{C}$ with $1 - q^{m+1} \ne 0$ for all
$m \in \mathbb{N}$ and every $L \in \mathbb{N}$,
$$\sum_{j = -L}^L \left(\frac{j}{3}\right) q^{\binom{j-1}{2}} \binom{2L}{L + j}_q
= \begin{cases}
\dfrac{(-1; q^3)_{L-1}}{(-1; q)_{L-1}} q^{L-1} \dfrac{1 - q^3}{1 - q} (1 - q^L),
& L > 0,\\ 0, & L = 0. \end{cases}$$ -/
theorem theorem_1_5 {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
        (legendreSym 3 j : ℂ) * q ^ ((j - 1) * (j - 2) / 2) *
          QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) + j) =
      if 0 < L then
        (TauCeti.qPochhammer (-1) (q ^ 3) (L - 1) / TauCeti.qPochhammer (-1) q (L - 1)) *
          q ^ (L - 1) * ((1 - q ^ 3) / (1 - q)) * (1 - q ^ L)
      else 0 := by
  have hsq : ∀ t : ℂ, t ^ 2 = q → (∀ m : ℕ, 1 - t ^ (2 * (m + 1)) ≠ 0) →
      ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
          (legendreSym 3 j : ℂ) * q ^ ((j - 1) * (j - 2) / 2) *
            QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) + j) =
        if 0 < L then
          (TauCeti.qPochhammer (-1) (q ^ 3) (L - 1) / TauCeti.qPochhammer (-1) q (L - 1)) *
            q ^ (L - 1) * ((1 - q ^ 3) / (1 - q)) * (1 - q ^ L)
        else 0 := by
    intro t ht ht_ne
    have hmain := theorem_1_5_sq ht_ne L
    have hterm : ∀ j : ℤ, t ^ (j ^ 2 - 3 * j + 2) = q ^ ((j - 1) * (j - 2) / 2) := fun j ↦ by
      rw [← ht, sq_zpow_pred_mul_sub_two_div_two]
    simp_rw [hterm, ht, show t ^ 6 = q ^ 3 by rw [← ht]; ring,
      show t ^ (2 * (L - 1)) = q ^ (L - 1) by rw [← ht, pow_mul],
      show t ^ (2 * L) = q ^ L by rw [← ht, pow_mul]] at hmain
    rw [hmain]; split_ifs <;> ring
  by_cases hq0 : q = 0
  · subst hq0
    exact hsq 0 (zero_pow two_ne_zero) fun m ↦ by
      rw [zero_pow (by omega), sub_zero]; exact one_ne_zero
  · obtain ⟨t, _, ht⟩ := exists_sq_complex hq0
    exact hsq t ht fun m ↦ by
      rw [show t ^ (2 * (m + 1)) = q ^ (m + 1) by rw [← ht, pow_mul]]; exact hq m

/-- Untwisted polynomial seed identity with $\left(\frac{j}{3}\right)$, exponent $\binom{j-1}{2}$,
and odd upper index $2L + 1$: for every $q \in \mathbb{C}$ with $1 - q^{m+1} \ne 0$ for all
$m \in \mathbb{N}$ and every $L \in \mathbb{N}$,
$$\sum_{j = -L}^{L + 1} q^{\binom{j-1}{2}} \left(\frac{j}{3}\right) \binom{2L + 1}{L + j}_q
= q^L \frac{(-1; q^3)_L}{(-1; q)_L} (1 + q - q^{L + 1}).$$ -/
theorem theorem_1_7 {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + 1),
        q ^ ((j - 1) * (j - 2) / 2) * (legendreSym 3 j : ℂ) *
          QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) + j) =
      q ^ L * (TauCeti.qPochhammer (-1) (q ^ 3) L / TauCeti.qPochhammer (-1) q L) *
        (1 + q - q ^ (L + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    cases L with
    | zero =>
      have hset : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
      simp only [Nat.cast_zero, neg_zero, zero_add]
      rw [hset, Finset.sum_pair (by decide)]
      simp
    | succ k =>
      have hsub : ({1, 2} : Finset ℤ) ⊆ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) + 1) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_Icc]; rcases hj with rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by decide)]
        have h1 : (legendreSym 3 1 : ℂ) = 1 := by rw [ZMod.legendreSym_three_eq_ite]; norm_num
        have h2 : (legendreSym 3 2 : ℂ) = -1 := by rw [ZMod.legendreSym_three_eq_ite]; norm_num
        have hz1 : QAnalogue.zBinom (0 : ℂ) (2 * ((k + 1 : ℕ) : ℤ) + 1)
            (((k + 1 : ℕ) : ℤ) + 1) = 1 := by
          rw [QAnalogue.zBinom_zero_base,
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (0 : ℤ) ≤ _ ∧ _ ≤ _) h)]
        have hz2 : QAnalogue.zBinom (0 : ℂ) (2 * ((k + 1 : ℕ) : ℤ) + 1)
            (((k + 1 : ℕ) : ℤ) + 2) = 1 := by
          rw [QAnalogue.zBinom_zero_base,
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (0 : ℤ) ≤ _ ∧ _ ≤ _) h)]
        rw [h1, h2, hz1, hz2, show ((1 : ℤ) - 1) * (1 - 2) / 2 = 0 by norm_num,
          show ((2 : ℤ) - 1) * (2 - 2) / 2 = 0 by norm_num, zpow_zero, zero_pow (by omega)]
        norm_num
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne : (j - 1) * (j - 2) / 2 ≠ 0 := by
          have h2 := two_mul_pred_mul_sub_two_div_two j
          intro h0
          rcases mul_eq_zero.mp (by linear_combination -h2 + 2 * h0 : (j - 1) * (j - 2) = 0)
            with h1 | h2'
          · exact hj.1 (by omega)
          · exact hj.2 (by omega)
        rw [zero_zpow _ hne, zero_mul, zero_mul]
  · obtain ⟨t, ht0, ht⟩ := exists_sq_complex hq0
    have hneg_ne : TauCeti.qPochhammer (-1) q L ≠ 0 := qPochhammer_neg_one_ne_zero hq L
    let F : ℂ → ℂ := fun z ↦
      q * (TauCeti.qPochhammer (-q ^ 2 * z⁻¹) q L *
        TauCeti.qPochhammer (-q⁻¹ * z) q (L + 1))
    have hsumF : ∀ z : ℂ, z ≠ 0 →
        (∑ j ∈ Finset.Icc (-(L : ℤ)) (L + 1),
          z ^ j * (q ^ ((j - 1) * (j - 2) / 2) *
            QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) + j))) = F z := by
      intro z hz
      have hterm : ∀ j : ℤ,
          z ^ j * (q ^ ((j - 1) * (j - 2) / 2) *
            QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) + j)) =
            t ^ 2 * (t ^ (j ^ 2) * (z * t ^ (-3 : ℤ)) ^ j *
              QAnalogue.zBinom (t ^ 2) ((L + (L + 1) : ℕ) : ℤ) ((L : ℤ) + j)) := by
        intro j
        have hqpow : q ^ ((j - 1) * (j - 2) / 2) =
            t ^ 2 * (t ^ (j ^ 2) * (t ^ (-3 : ℤ)) ^ j) := by
          rw [← ht, sq_zpow_pred_mul_sub_two_div_two, ← zpow_natCast t 2, ← zpow_mul,
            ← zpow_add₀ ht0, ← zpow_add₀ ht0]; congr 1; ring
        rw [hqpow, ht, mul_zpow, show ((L + (L + 1) : ℕ) : ℤ) = 2 * (L : ℤ) + 1 by
          push_cast; ring]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [QAnalogue.sum_Icc_zBinom_sq_mul_zpow_eq_qPochhammer t
        (mul_ne_zero hz (zpow_ne_zero _ ht0)) L (L + 1) le_rfl (by push_cast; omega)]
      have h1 : -t / (z * t ^ (-3 : ℤ)) = -q ^ 2 * z⁻¹ := by
        rw [← ht, show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]; field_simp [ht0, hz]
      have h2 : -t * (z * t ^ (-3 : ℤ)) = -q⁻¹ * z := by
        rw [← ht, show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]; field_simp [ht0]
      rw [ht, h1, h2]
    have hsplit := sum_legendreSym_three_split (Finset.Icc (-(L : ℤ)) (L + 1))
      (fun j ↦ q ^ ((j - 1) * (j - 2) / 2) *
        QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) + j)) F
      (hsumF omega omega_ne_zero) (hsumF omega⁻¹ (inv_ne_zero omega_ne_zero))
    have hF_eval : ∀ z : ℂ, z ^ 2 + z + 1 = 0 → z ^ 3 = 1 →
        F z = -(TauCeti.qPochhammer (-z) q L * TauCeti.qPochhammer (-z⁻¹) q L) *
          ((1 + z⁻¹ * q ^ L) * (1 + z⁻¹ * (q * q ^ L))) := by
      intro z hz_cyc hz3
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz3
      have hL1 : TauCeti.qPochhammer (-q⁻¹ * z) q (L + 1) =
          (1 + q⁻¹ * z) * TauCeti.qPochhammer (-z) q L := by
        rw [TauCeti.qPochhammer_succ_left]
        have harg : -q⁻¹ * z * q = -z := by field_simp [hq0]
        rw [harg]; ring
      have hq_lead : q * (1 + q⁻¹ * z) = -(1 + z⁻¹) * (1 + z⁻¹ * q) := by
        calc
          q * (1 + q⁻¹ * z) = q + z := by
            rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
          _ = z * (1 + z⁻¹ * q) := by
            rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul, add_comm]
          _ = -(1 + z⁻¹) * (1 + z⁻¹ * q) := by rw [cube_root_neg_inv_add_one hz_cyc hz3]
      have hshift : (1 + z⁻¹) * (1 + z⁻¹ * q) * TauCeti.qPochhammer (-q ^ 2 * z⁻¹) q L =
          TauCeti.qPochhammer (-z⁻¹) q (L + 2) := by
        rw [TauCeti.qPochhammer_succ_left (-z⁻¹) q (L + 1),
          TauCeti.qPochhammer_succ_left (-z⁻¹ * q) q L]
        rw [show -z⁻¹ * q * q = -q ^ 2 * z⁻¹ by ring]; ring
      have hsplit2 : TauCeti.qPochhammer (-z⁻¹) q (L + 2) =
          TauCeti.qPochhammer (-z⁻¹) q L *
            (1 + z⁻¹ * q ^ L) * (1 + z⁻¹ * (q * q ^ L)) := by
        rw [TauCeti.qPochhammer_succ (-z⁻¹) q (L + 1),
          TauCeti.qPochhammer_succ (-z⁻¹) q L, pow_succ']
        ring
      dsimp only [F]
      rw [hL1, show q * (TauCeti.qPochhammer (-q ^ 2 * z⁻¹) q L *
          ((1 + q⁻¹ * z) * TauCeti.qPochhammer (-z) q L)) =
          (q * (1 + q⁻¹ * z)) * TauCeti.qPochhammer (-q ^ 2 * z⁻¹) q L *
          TauCeti.qPochhammer (-z) q L by ring,
        hq_lead, show -(1 + z⁻¹) * (1 + z⁻¹ * q) * TauCeti.qPochhammer (-q ^ 2 * z⁻¹) q L =
          -((1 + z⁻¹) * (1 + z⁻¹ * q) * TauCeti.qPochhammer (-q ^ 2 * z⁻¹) q L) by ring,
        hshift, hsplit2]
      ring
    have hF1 := hF_eval omega omega_sq_add_add_one omega_pow_three
    have hF2 := hF_eval omega⁻¹ omega_inv_sq_add_add_one omega_inv_pow_three
    rw [inv_inv] at hF2
    have hreord : ∀ j : ℤ, q ^ ((j - 1) * (j - 2) / 2) * (legendreSym 3 j : ℂ) *
        QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) + j) = (legendreSym 3 j : ℂ) *
        (q ^ ((j - 1) * (j - 2) / 2) * QAnalogue.zBinom q (2 * (L : ℤ) + 1) ((L : ℤ) + j)) :=
      fun _ ↦ by ring
    rw [Finset.sum_congr rfl fun j _ ↦ hreord j, hsplit, hF1, hF2,
      show -(TauCeti.qPochhammer (-omega) q L *
        TauCeti.qPochhammer (-omega⁻¹) q L) * ((1 + omega⁻¹ * q ^ L) *
        (1 + omega⁻¹ * (q * q ^ L))) -
        -(TauCeti.qPochhammer (-omega⁻¹) q L * TauCeti.qPochhammer (-omega) q L) *
        ((1 + omega * q ^ L) * (1 + omega * (q * q ^ L))) =
        (TauCeti.qPochhammer (-omega) q L * TauCeti.qPochhammer (-omega⁻¹) q L) *
          ((1 + omega * q ^ L) * (1 + omega * (q * q ^ L)) -
            (1 + omega⁻¹ * q ^ L) * (1 + omega⁻¹ * (q * q ^ L))) by ring,
      mul_div_assoc, omega_two_tail_diff, qPochhammer_neg_omega_mul_neg_inv q hneg_ne,
      ← pow_succ']
    ring

end UntwistedSeeds

/-! ### Alternating squared-base seeds -/

section AlternatingSquaredSeeds

/-- Alternating squared-base polynomial seed identity with $\left(\frac{j + 1}{3}\right)$, upper
index $2L + 1$, and lower index $L + j$: for every $q \in \mathbb{C}$ with $1 - q^{2m+1} \ne 0$
for all $m \in \mathbb{N}$ and every $L \in \mathbb{N}$,
$$\sum_{j = -L}^{L + 1} (-1)^j q^{j^2} \left(\frac{j + 1}{3}\right) \binom{2L + 1}{L + j}_{q^2}
= \frac{(q^3; q^6)_L}{(q; q^2)_{L + 1}} (1 - q^{2(1 + 2L)}).$$ -/
theorem theorem_1_8 {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (2 * m + 1) ≠ 0) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ)) (L + 1),
        (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) + j) =
      (TauCeti.qPochhammer (q ^ 3) (q ^ 6) L / TauCeti.qPochhammer q (q ^ 2) (L + 1)) *
        (1 - q ^ (2 * (1 + 2 * L))) := by
  have hodd_ne : TauCeti.qPochhammer q (q ^ 2) L ≠ 0 := qPochhammer_odd_ne_zero hq L
  have hfac_ne : 1 - q ^ (2 * L + 1) ≠ 0 := hq L
  let F : ℂ → ℂ := fun z ↦
    z * (TauCeti.qPochhammer (q * z⁻¹) (q ^ 2) L *
      TauCeti.qPochhammer (q * z) (q ^ 2) (L + 1))
  have hsumF : ∀ z : ℂ, z ≠ 0 →
      (∑ j ∈ Finset.Icc (-(L : ℤ)) (L + 1),
        z ^ (j + 1) * ((-1 : ℂ) ^ j * q ^ (j ^ 2) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) + j))) = F z := by
    intro z hz
    have hterm : ∀ j : ℤ,
        z ^ (j + 1) * ((-1 : ℂ) ^ j * q ^ (j ^ 2) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) + j)) =
          z * (q ^ (j ^ 2) * (-z) ^ j *
            QAnalogue.zBinom (q ^ 2) ((L + (L + 1) : ℕ) : ℤ) ((L : ℤ) + j)) := by
      intro j
      rw [zpow_add_one₀ hz, show (-z) = (-1 : ℂ) * z by ring, mul_zpow,
        show ((L + (L + 1) : ℕ) : ℤ) = 2 * (L : ℤ) + 1 by push_cast; ring]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [QAnalogue.sum_Icc_zBinom_sq_mul_zpow_eq_qPochhammer q (neg_ne_zero.mpr hz) L (L + 1)
      le_rfl (by push_cast; omega)]
    rw [show -q / (-z) = q * z⁻¹ by rw [div_eq_mul_inv]; ring,
      show -q * (-z) = q * z by ring]
  have hsplit := sum_legendreSym_three_succ_split (Finset.Icc (-(L : ℤ)) (L + 1))
    (fun j ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2) *
      QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) + j)) F
    (hsumF omega omega_ne_zero) (hsumF omega⁻¹ (inv_ne_zero omega_ne_zero))
  have hdiff : (F omega - F omega⁻¹) / (omega - omega⁻¹) =
      TauCeti.qPochhammer (omega * q) (q ^ 2) L * TauCeti.qPochhammer (omega⁻¹ * q) (q ^ 2) L *
        (1 + q ^ (2 * L + 1)) := by
    dsimp only [F]
    rw [inv_inv, qPochhammer_mul_sq_succ q omega L, qPochhammer_mul_sq_succ q omega⁻¹ L,
      show q * omega⁻¹ = omega⁻¹ * q by ring, show q * omega = omega * q by ring,
      show 1 + 2 * L = 2 * L + 1 by ring]
    rw [show omega * (TauCeti.qPochhammer (omega⁻¹ * q) (q ^ 2) L *
        (TauCeti.qPochhammer (omega * q) (q ^ 2) L * (1 - omega * q ^ (2 * L + 1)))) -
        omega⁻¹ * (TauCeti.qPochhammer (omega * q) (q ^ 2) L *
        (TauCeti.qPochhammer (omega⁻¹ * q) (q ^ 2) L * (1 - omega⁻¹ * q ^ (2 * L + 1)))) =
        (TauCeti.qPochhammer (omega * q) (q ^ 2) L *
          TauCeti.qPochhammer (omega⁻¹ * q) (q ^ 2) L) *
          (omega * (1 - omega * q ^ (2 * L + 1)) -
            omega⁻¹ * (1 - omega⁻¹ * q ^ (2 * L + 1))) by ring,
      mul_div_assoc]
    congr 1
    rw [div_eq_iff omega_sub_inv_ne_zero, omega_inv]
    linear_combination q ^ (2 * L + 1) * omega * (omega - 1) * omega_sq_add_add_one
  have hreord : ∀ j : ℤ,
      (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
        QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) + j) =
        (legendreSym 3 (j + 1) : ℂ) * ((-1 : ℂ) ^ j * q ^ (j ^ 2) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) + j)) := fun _ ↦ by ring
  rw [Finset.sum_congr rfl fun j _ ↦ hreord j, hsplit, hdiff,
    qPochhammer_pos_omega_mul_pos_inv q hodd_ne, TauCeti.qPochhammer_succ,
    ← pow_mul, show q * q ^ (2 * L) = q ^ (2 * L + 1) by rw [← pow_succ']]
  have hsq_diff : (1 + q ^ (2 * L + 1)) * (1 - q ^ (2 * L + 1)) = 1 - q ^ (2 * (1 + 2 * L)) := by
    rw [show 2 * (1 + 2 * L) = (2 * L + 1) + (2 * L + 1) by ring, pow_add]; ring
  field_simp [hodd_ne, hfac_ne]
  linear_combination TauCeti.qPochhammer (q ^ 3) (q ^ 6) L * hsq_diff

/-- Alternating squared-base polynomial seed identity with $\left(\frac{j + 1}{3}\right)$, even
upper index $2L$, and lower index $L + j$: for every $q \in \mathbb{C}$ with $1 - q^{2m+1} \ne 0$
for all $m \in \mathbb{N}$ and every $L \in \mathbb{N}$,
$$\sum_{j = -L}^L (-1)^j q^{j^2} \left(\frac{j + 1}{3}\right) \binom{2L}{L + j}_{q^2}
= \frac{(q^3; q^6)_L}{(q; q^2)_L}.$$ -/
theorem theorem_1_9 {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (2 * m + 1) ≠ 0) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
        (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + j) =
      TauCeti.qPochhammer (q ^ 3) (q ^ 6) L / TauCeti.qPochhammer q (q ^ 2) L := by
  have hodd_ne : TauCeti.qPochhammer q (q ^ 2) L ≠ 0 := qPochhammer_odd_ne_zero hq L
  let F : ℂ → ℂ := fun z ↦
    z * (TauCeti.qPochhammer (q * z⁻¹) (q ^ 2) L * TauCeti.qPochhammer (q * z) (q ^ 2) L)
  have hsumF : ∀ z : ℂ, z ≠ 0 →
      (∑ j ∈ Finset.Icc (-(L : ℤ)) L,
        z ^ (j + 1) * ((-1 : ℂ) ^ j * q ^ (j ^ 2) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + j))) = F z := by
    intro z hz
    have hterm : ∀ j : ℤ,
        z ^ (j + 1) * ((-1 : ℂ) ^ j * q ^ (j ^ 2) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + j)) =
          z * (q ^ (j ^ 2) * (-z) ^ j *
            QAnalogue.zBinom (q ^ 2) ((L + L : ℕ) : ℤ) ((L : ℤ) + j)) := by
      intro j
      rw [zpow_add_one₀ hz, show (-z) = (-1 : ℂ) * z by ring, mul_zpow,
        show ((L + L : ℕ) : ℤ) = 2 * (L : ℤ) by push_cast; ring]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [QAnalogue.sum_Icc_zBinom_sq_mul_zpow_eq_qPochhammer q (neg_ne_zero.mpr hz) L L le_rfl
      le_rfl]
    rw [show -q / (-z) = q * z⁻¹ by rw [div_eq_mul_inv]; ring,
      show -q * (-z) = q * z by ring]
  have hsplit := sum_legendreSym_three_succ_split (Finset.Icc (-(L : ℤ)) L)
    (fun j ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2) *
      QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + j)) F
    (hsumF omega omega_ne_zero) (hsumF omega⁻¹ (inv_ne_zero omega_ne_zero))
  have hreord : ∀ j : ℤ,
      (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
        QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + j) =
        (legendreSym 3 (j + 1) : ℂ) * ((-1 : ℂ) ^ j * q ^ (j ^ 2) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + j)) := fun _ ↦ by ring
  rw [Finset.sum_congr rfl fun j _ ↦ hreord j, hsplit]
  dsimp only [F]
  rw [inv_inv, show omega * (TauCeti.qPochhammer (q * omega⁻¹) (q ^ 2) L *
      TauCeti.qPochhammer (q * omega) (q ^ 2) L) -
      omega⁻¹ * (TauCeti.qPochhammer (q * omega) (q ^ 2) L *
      TauCeti.qPochhammer (q * omega⁻¹) (q ^ 2) L) =
      (omega - omega⁻¹) * (TauCeti.qPochhammer (omega * q) (q ^ 2) L *
        TauCeti.qPochhammer (omega⁻¹ * q) (q ^ 2) L) by
      simp only [mul_comm q omega, mul_comm q omega⁻¹]; ring,
    mul_div_cancel_left₀ _ omega_sub_inv_ne_zero,
    qPochhammer_pos_omega_mul_pos_inv q hodd_ne]

private lemma zpow_sq_mul_sq_pow_toNat (q : ℂ) (L : ℕ) {j : ℤ} (hj : -(L : ℤ) - 1 ≤ j) :
    q ^ (j ^ 2) * (q ^ 2) ^ ((L : ℤ) + 1 + j).toNat =
      q ^ (2 * L + 1) * q ^ ((j + 1) ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [zero_pow two_ne_zero, zero_pow (Nat.succ_ne_zero (2 * L)), zero_mul]
    by_cases hj0 : j = 0
    · subst hj0
      rw [show ((L : ℤ) + 1 + 0).toNat = L + 1 by omega, zero_pow (Nat.succ_ne_zero L), mul_zero]
    · rw [zero_zpow _ (pow_ne_zero 2 hj0), zero_mul]
  · have hto : (((L : ℤ) + 1 + j).toNat : ℤ) = (L : ℤ) + 1 + j := by omega
    rw [← zpow_natCast (q ^ 2), ← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat, hto,
      ← zpow_add₀ hq0, ← zpow_natCast q (2 * L + 1), ← zpow_add₀ hq0]
    congr 1; push_cast; ring

/-- Alternating squared-base polynomial seed identity with $\left(\frac{j + 1}{3}\right)$, odd
upper index $2L + 1$, and lower index $L - j$: for every $q \in \mathbb{C}$ with
$1 - q^{2m+1} \ne 0$ for all $m \in \mathbb{N}$ and every $L \in \mathbb{N}$,
$$\sum_{j = -L - 1}^L (-1)^j q^{j^2} \left(\frac{j + 1}{3}\right) \binom{2L + 1}{L - j}_{q^2}
= \frac{(q^3; q^6)_L}{(q; q^2)_L}.$$ -/
theorem theorem_1_10 {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (2 * m + 1) ≠ 0) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
        (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j) =
      TauCeti.qPochhammer (q ^ 3) (q ^ 6) L / TauCeti.qPochhammer q (q ^ 2) L := by
  have hsym : ∀ j : ℤ,
      QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j) =
        QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) + 1 + j) := fun j ↦ by
    have h := QAnalogue.zBinom_sub_self_symm (q ^ 2) (n := 2 * (L : ℤ) + 1) (by omega)
      ((L : ℤ) - j)
    rw [show 2 * (L : ℤ) + 1 - ((L : ℤ) - j) = (L : ℤ) + 1 + j by ring] at h
    exact h.symm
  have hrec : ∀ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
      (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
        QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j) =
        (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + j) +
        q ^ (2 * L + 1) * ((-1 : ℂ) ^ j * q ^ ((j + 1) ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + 1 + j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [hsym, QAnalogue.zBinom_succ_left (q ^ 2) (n := 2 * (L : ℤ)) (by omega)
      ((L : ℤ) + 1 + j), show (L : ℤ) + 1 + j - 1 = (L : ℤ) + j by ring, mul_add, add_comm]
    congr 1
    calc
      (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
          ((q ^ 2) ^ ((L : ℤ) + 1 + j).toNat *
            QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + 1 + j))
        = (-1 : ℂ) ^ j * (q ^ (j ^ 2) * (q ^ 2) ^ ((L : ℤ) + 1 + j).toNat) *
            (legendreSym 3 (j + 1) : ℂ) *
            QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + 1 + j) := by ring
      _ = q ^ (2 * L + 1) * ((-1 : ℂ) ^ j * q ^ ((j + 1) ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
            QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + 1 + j)) := by
          rw [zpow_sq_mul_sq_pow_toNat q L hj.1]; ring
  rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 :
      (∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
        (-1 : ℂ) ^ j * q ^ (j ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + j)) =
        TauCeti.qPochhammer (q ^ 3) (q ^ 6) L / TauCeti.qPochhammer q (q ^ 2) L := by
    rw [← theorem_1_9 hq L]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) fun j hj hnj ↦ ?_
    rw [Finset.mem_Icc] at hj hnj
    rw [QAnalogue.zBinom_of_neg_right _ _ (by omega), mul_zero]
  have hshift :
      (∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
        (-1 : ℂ) ^ j * q ^ ((j + 1) ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + 1 + j)) =
        -(∑ k ∈ Finset.Icc (-(L : ℤ)) L,
          (-1 : ℂ) ^ k * q ^ (k ^ 2) * (legendreSym 3 k : ℂ) *
            QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + k)) := by
    have hnb :
        (∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
          (-1 : ℂ) ^ j * q ^ ((j + 1) ^ 2) * (legendreSym 3 (j + 1) : ℂ) *
            QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + 1 + j)) =
          ∑ k ∈ Finset.Icc (-(L : ℤ)) (L + 1),
            -((-1 : ℂ) ^ k * q ^ (k ^ 2) * (legendreSym 3 k : ℂ) *
              QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + k)) := by
      refine Finset.sum_nbij' (fun j ↦ j + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro _ _; omega
      · intro _ _; omega
      · intro j _
        have hm1 : (-1 : ℂ) ^ (j + 1) = -((-1 : ℂ) ^ j) := by
          rw [zpow_add_one₀ (by norm_num)]; ring
        rw [hm1, show (L : ℤ) + 1 + j = (L : ℤ) + (j + 1) by ring]; ring
    rw [hnb, Finset.sum_neg_distrib]
    congr 1
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun k hk hnk ↦ ?_
    rw [Finset.mem_Icc] at hk hnk
    rw [QAnalogue.zBinom_eq_zero_of_lt _ (by omega), mul_zero]
  have hodd :
      (∑ k ∈ Finset.Icc (-(L : ℤ)) L,
        (-1 : ℂ) ^ k * q ^ (k ^ 2) * (legendreSym 3 k : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + k)) = 0 := by
    let S := ∑ k ∈ Finset.Icc (-(L : ℤ)) L,
      (-1 : ℂ) ^ k * q ^ (k ^ 2) * (legendreSym 3 k : ℂ) *
        QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + k)
    have hneg : S = -S := by
      dsimp only [S]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' Neg.neg Neg.neg ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro _ _; exact neg_neg _
      · intro _ _; exact neg_neg _
      · intro k _
        have hbin : QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + -k) =
            QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ)) ((L : ℤ) + k) := by
          have h := QAnalogue.zBinom_sub_self_symm (q ^ 2) (n := 2 * (L : ℤ)) (by omega)
            ((L : ℤ) + k)
          rwa [show 2 * (L : ℤ) - ((L : ℤ) + k) = (L : ℤ) + -k by ring] at h
        have hm1 : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
          rw [zpow_neg, show ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k by
            rw [← inv_zpow, inv_neg, inv_one]]
        rw [hm1, neg_sq, ZMod.legendreSym_three_neg, Int.cast_neg, hbin]; ring
    linear_combination (1 / 2 : ℂ) * hneg
  rw [h1, hshift, hodd, neg_zero, mul_zero, add_zero]

/-- Alternating squared-base polynomial seed identity with $\left(\frac{j}{3}\right)$, odd upper
index $2L + 1$, and lower index $L - j$: for every $q \in \mathbb{C}$ with $1 - q^{2m+1} \ne 0$
for all $m \in \mathbb{N}$ and every $L \in \mathbb{N}$,
$$\sum_{j = -L - 1}^L (-1)^j \left(\frac{j}{3}\right) \binom{2L + 1}{L - j}_{q^2} q^{j^2}
= q^{1 + 2L} \frac{(q^3; q^6)_L}{(q; q^2)_L}.$$ -/
theorem theorem_1_11 {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (2 * m + 1) ≠ 0) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
        (-1 : ℂ) ^ j * (legendreSym 3 j : ℂ) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j) * q ^ (j ^ 2) =
      q ^ (1 + 2 * L) *
        (TauCeti.qPochhammer (q ^ 3) (q ^ 6) L / TauCeti.qPochhammer q (q ^ 2) L) := by
  have hodd_ne : TauCeti.qPochhammer q (q ^ 2) L ≠ 0 := qPochhammer_odd_ne_zero hq L
  let F : ℂ → ℂ := fun z ↦
    TauCeti.qPochhammer (q * z) (q ^ 2) L * TauCeti.qPochhammer (q * z⁻¹) (q ^ 2) (L + 1)
  have hsumF : ∀ z : ℂ, z ≠ 0 →
      (∑ j ∈ Finset.Icc (-(L : ℤ) - 1) L,
        z ^ j * ((-1 : ℂ) ^ j * q ^ (j ^ 2) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j))) = F z := by
    intro z hz
    have hterm : ∀ j : ℤ,
        z ^ j * ((-1 : ℂ) ^ j * q ^ (j ^ 2) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j)) =
          q ^ (j ^ 2) * (-z) ^ j *
            QAnalogue.zBinom (q ^ 2) ((L + (L + 1) : ℕ) : ℤ) ((L : ℤ) - j) := by
      intro j
      rw [show (-z) = (-1 : ℂ) * z by ring, mul_zpow,
        show ((L + (L + 1) : ℕ) : ℤ) = 2 * (L : ℤ) + 1 by push_cast; ring]
      ring
    simp_rw [hterm]
    rw [QAnalogue.sum_Icc_zBinom_sq_mul_zpow_sub_eq_qPochhammer q (neg_ne_zero.mpr hz) L (L + 1)
      (by push_cast; omega) le_rfl]
    rw [show -q * (-z) = q * z by ring,
      show -q / (-z) = q * z⁻¹ by rw [div_eq_mul_inv]; ring]
  have hsplit := sum_legendreSym_three_split (Finset.Icc (-(L : ℤ) - 1) L)
    (fun j ↦ (-1 : ℂ) ^ j * q ^ (j ^ 2) *
      QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j)) F
    (hsumF omega omega_ne_zero) (hsumF omega⁻¹ (inv_ne_zero omega_ne_zero))
  have hreord : ∀ j : ℤ,
      (-1 : ℂ) ^ j * (legendreSym 3 j : ℂ) *
        QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j) * q ^ (j ^ 2) =
        (legendreSym 3 j : ℂ) * ((-1 : ℂ) ^ j * q ^ (j ^ 2) *
          QAnalogue.zBinom (q ^ 2) (2 * (L : ℤ) + 1) ((L : ℤ) - j)) := fun _ ↦ by ring
  rw [Finset.sum_congr rfl fun j _ ↦ hreord j, hsplit]
  dsimp only [F]
  rw [inv_inv, qPochhammer_mul_sq_succ q omega⁻¹ L, qPochhammer_mul_sq_succ q omega L,
    show q * omega = omega * q by ring, show q * omega⁻¹ = omega⁻¹ * q by ring,
    show TauCeti.qPochhammer (omega * q) (q ^ 2) L *
      (TauCeti.qPochhammer (omega⁻¹ * q) (q ^ 2) L * (1 - omega⁻¹ * q ^ (1 + 2 * L))) -
      TauCeti.qPochhammer (omega⁻¹ * q) (q ^ 2) L *
      (TauCeti.qPochhammer (omega * q) (q ^ 2) L * (1 - omega * q ^ (1 + 2 * L))) =
      (omega - omega⁻¹) * (q ^ (1 + 2 * L) *
        (TauCeti.qPochhammer (omega * q) (q ^ 2) L *
          TauCeti.qPochhammer (omega⁻¹ * q) (q ^ 2) L)) by ring,
    mul_div_cancel_left₀ _ omega_sub_inv_ne_zero,
    qPochhammer_pos_omega_mul_pos_inv q hodd_ne]

end AlternatingSquaredSeeds

/-! ### McLaughlin--Sills polynomial seed -/

section McLaughlinSillsSeed

/-- Polynomial seed identity underlying the McLaughlin--Sills hierarchy: for every
$q \in \mathbb{C}$ with $1 - q^{m+1} \ne 0$ for all $m \in \mathbb{N}$ and every $L \in \mathbb{N}$,
$$\sum_{j = -L}^L \left(\frac{j + 1}{3}\right) q^{\binom{j+1}{2}} \binom{2L}{L - j}_q
= \frac{(-1; q^3)_L}{(-1; q)_L}.$$ -/
theorem mclaughlin_sills_seed {q : ℂ} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (L : ℕ) :
    ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
        (legendreSym 3 (j + 1) : ℂ) * q ^ (j * (j + 1) / 2) *
          QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) - j) =
      TauCeti.qPochhammer (-1) (q ^ 3) L / TauCeti.qPochhammer (-1) q L := by
  have hneg_ne : TauCeti.qPochhammer (-1) q L ≠ 0 := qPochhammer_neg_one_ne_zero hq L
  by_cases hq0 : q = 0
  · subst hq0
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) L := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (0 : ℤ)]
    · have hleg : (legendreSym 3 1 : ℂ) = 1 := by rw [ZMod.legendreSym_three_eq_ite]; norm_num
      rw [show (0 : ℤ) * (0 + 1) / 2 = 0 by norm_num, zero_add, hleg, zpow_zero,
        QAnalogue.zBinom_zero_base,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (0 : ℤ) ≤ _ ∧ _ ≤ _) h),
        zero_pow (by norm_num), div_self hneg_ne]
      norm_num
    · intro j _ hj0
      by_cases hjm1 : j = -1
      · subst hjm1; simp
      · have hne : j * (j + 1) / 2 ≠ 0 := by
          have h2 := two_mul_mul_succ_div_two j
          intro h0
          rcases mul_eq_zero.mp (by linear_combination -h2 + 2 * h0 : j * (j + 1) = 0)
            with h1 | h2'
          · exact hj0 h1
          · exact hjm1 (by omega)
        rw [zero_zpow _ hne, mul_zero, zero_mul]
    · intro habs; exact absurd h0mem habs
  · obtain ⟨t, ht0, ht⟩ := exists_sq_complex hq0
    let F : ℂ → ℂ := fun z ↦
      z * (TauCeti.qPochhammer (-q * z) q L * TauCeti.qPochhammer (-z⁻¹) q L)
    have hsumF : ∀ z : ℂ, z ≠ 0 →
        (∑ j ∈ Finset.Icc (-(L : ℤ)) L,
          z ^ (j + 1) * (q ^ (j * (j + 1) / 2) *
            QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) - j))) = F z := by
      intro z hz
      have hterm : ∀ j : ℤ,
          z ^ (j + 1) * (q ^ (j * (j + 1) / 2) *
            QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) - j)) =
            z * (t ^ (j ^ 2) * (z * t) ^ j *
              QAnalogue.zBinom (t ^ 2) ((L + L : ℕ) : ℤ) ((L : ℤ) - j)) := by
        intro j
        have hqpow : q ^ (j * (j + 1) / 2) = t ^ (j ^ 2) * t ^ j := by
          rw [← ht, sq_zpow_mul_succ_div_two, ← zpow_add₀ ht0]
        rw [zpow_add_one₀ hz, hqpow, ht, mul_zpow,
          show ((L + L : ℕ) : ℤ) = 2 * (L : ℤ) by push_cast; ring]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [QAnalogue.sum_Icc_zBinom_sq_mul_zpow_sub_eq_qPochhammer t (mul_ne_zero hz ht0) L L
        le_rfl le_rfl]
      rw [ht, show -t * (z * t) = -q * z by rw [← ht]; ring,
        show -t / (z * t) = -z⁻¹ by rw [div_eq_mul_inv, mul_inv]; field_simp [ht0, hz]]
    have hsplit := sum_legendreSym_three_succ_split (Finset.Icc (-(L : ℤ)) L)
      (fun j ↦ q ^ (j * (j + 1) / 2) * QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) - j)) F
      (hsumF omega omega_ne_zero) (hsumF omega⁻¹ (inv_ne_zero omega_ne_zero))
    have hF_eval : ∀ z : ℂ, z ^ 2 + z + 1 = 0 → z ^ 3 = 1 →
        F z = (-q ^ L - z⁻¹) *
          (TauCeti.qPochhammer (-z) q L * TauCeti.qPochhammer (-z⁻¹) q L) := by
      intro z hz_cyc hz3
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz3
      have hL1 : z * TauCeti.qPochhammer (-q * z) q L =
          (-q ^ L - z⁻¹) * TauCeti.qPochhammer (-z) q L := by
        calc
          z * TauCeti.qPochhammer (-q * z) q L
            = (-z⁻¹) * (1 + z) * TauCeti.qPochhammer (-z * q) q L := by
              rw [cube_root_neg_inv_mul_one_add hz_cyc hz3, show -q * z = -z * q by ring]
          _ = (-z⁻¹) * TauCeti.qPochhammer (-z) q (L + 1) := by
              rw [mul_assoc, ← sub_neg_eq_add 1 z, ← TauCeti.qPochhammer_succ_left]
          _ = (-z⁻¹) * (TauCeti.qPochhammer (-z) q L * (1 + z * q ^ L)) := by
              rw [TauCeti.qPochhammer_succ, show 1 - -z * q ^ L = 1 + z * q ^ L by ring]
          _ = (-q ^ L - z⁻¹) * TauCeti.qPochhammer (-z) q L := by
              have hzin : (-z⁻¹) * (1 + z * q ^ L) = -q ^ L - z⁻¹ := by
                calc
                  (-z⁻¹) * (1 + z * q ^ L) = -z⁻¹ - (z⁻¹ * z) * q ^ L := by ring
                  _ = -q ^ L - z⁻¹ := by rw [inv_mul_cancel₀ hz0, one_mul]; ring
              rw [mul_comm (TauCeti.qPochhammer (-z) q L), ← mul_assoc, hzin]
      dsimp only [F]
      rw [← mul_assoc, hL1]; ring
    have hF1 := hF_eval omega omega_sq_add_add_one omega_pow_three
    have hF2 := hF_eval omega⁻¹ omega_inv_sq_add_add_one omega_inv_pow_three
    rw [inv_inv] at hF2
    simp_rw [mul_assoc] at hsplit ⊢
    rw [hsplit, hF1, hF2, mul_comm (TauCeti.qPochhammer (-omega⁻¹) q L), ← sub_mul,
      show ((-q ^ L - omega⁻¹) - (-q ^ L - omega)) = omega - omega⁻¹ by ring,
      mul_div_assoc, mul_div_cancel₀ _ omega_sub_inv_ne_zero,
      qPochhammer_neg_omega_mul_neg_inv q hneg_ne]

end McLaughlinSillsSeed

end Papers.arxiv_2302_06017
