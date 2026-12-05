module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.EulerProductGamma

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Absolute Convergence and Series-to-Product Estimates for $c_a(n)$ and $\gamma(a)$

Absolute convergence and lower bounds for the global mollified Euler product
$\gamma(a) = \prod_p \gamma_p(a)$, absolute convergence $\sum_n c_a(n) = \gamma(a)$, and the tail
truncation error bound (`Proposition 3.5` parts `(3)–(4)`) in Section 3.1 (`main.tex`, lines
1468--1556) of Victor Y. Wang, *Prime Hasse principles via Diophantine second moments*
(`arXiv:2304.08674v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_08674.summable_abs_eulerFactorGamma_sub_one`,
  `Papers.arxiv_2304_08674.multipliable_eulerFactorGamma`,
  `Papers.arxiv_2304_08674.eulerProductGamma_pos`,
  `Papers.arxiv_2304_08674.exists_pos_eulerProductGamma_ge`.
- `Papers.arxiv_2304_08674.summable_abs_mollifiedCoeff`,
  `Papers.arxiv_2304_08674.hasSum_mollifiedCoeff_eulerProductGamma`,
  `Papers.arxiv_2304_08674.exists_pos_abs_sum_mollifiedCoeff_sub_eulerProductGamma_le`,
  `Papers.arxiv_2304_08674.mollifiedCoeff_series_to_eulerProduct`.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`, lines 1468--1556):
  - `\label{PROP:c_a(n)-series-to-product}` parts `(3)–(4)` (`main.tex:1471`),
    `\label{INEQ:apply-c_a(n)-bound-pointwise-and-over-extend}` (`main.tex:1541`).

## Formalization Notes

None.
-/

public section

open Complex Diophantine Filter Finset Function
open scoped Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Absolute Convergence and Lower Bound for $\gamma(a) = \prod_p \gamma_p(a)$ -/

private lemma fiberPadicDensity_eq_one_add_of_not_dvd {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ ((p : ℤ) ∣ 3 * a)) :
    fiberPadicDensity p a = 1 + ((p : ℝ) ^ 3)⁻¹ * localExpSum a p := by
  rw [fiberPadicDensity_eq_tsum_localExpSum ha hp]
  have hsum : HasSum (fun l : ℕ ↦ (((p ^ l : ℕ) : ℝ) ^ 3)⁻¹ * localExpSum a (p ^ l))
      (∑ l ∈ range 2, (((p ^ l : ℕ) : ℝ) ^ 3)⁻¹ * localExpSum a (p ^ l)) := by
    refine hasSum_sum_of_ne_finset_zero fun l hl ↦ ?_
    have hl2 : 2 ≤ l := by rw [mem_range] at hl; omega
    have hndvd_l : ¬ ((p : ℤ) ^ (l - 1) ∣ 3 * a) := fun h ↦ by
      have hp1 : (p : ℤ) ∣ (p : ℤ) ^ (l - 1) := dvd_pow_self (p : ℤ) (by omega)
      exact hndvd (hp1.trans h)
    rw [localExpSum_prime_pow_eq_zero hp hl2 hndvd_l, mul_zero]
  rw [hsum.tsum_eq, sum_range_succ, sum_range_one]
  simp

private lemma eulerFactorGamma_sub_one_abs_le_of_not_dvd {a : ℤ} (ha : a ≠ 0) {p : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hndvd : ¬ ((p : ℤ) ∣ 3 * a)) :
    |eulerFactorGamma p a - 1| ≤ 64 / (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [eulerFactorGamma_eq_fiberPadicDensity_mul ha hp,
    fiberPadicDensity_eq_one_add_of_not_dvd ha hp hndvd]
  simp only [hp7, ↓reduceIte]
  have heq :
      (1 + ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) * (1 - ((p : ℝ) ^ 3)⁻¹ * localExpSum a p) - 1 =
        -(((p : ℝ) ^ 2)⁻¹ * (normedLocalExpSum a p) ^ 2) := by
    rw [normedLocalExpSum_def]; have hp0 := hp_pos.ne'; field_simp; ring
  rw [heq, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hp_pos)),
    abs_of_nonneg (sq_nonneg _)]
  have hweil := abs_normedLocalExpSum_prime_le_of_not_dvd hp hndvd
  have hp7_r : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  have hrpow : (p : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hnorm_le : |normedLocalExpSum a p| ≤ 8 := by linarith
  have hsq : (normedLocalExpSum a p) ^ 2 ≤ 64 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (normedLocalExpSum a p)]
  rw [div_eq_mul_inv, mul_comm 64 ((p : ℝ) ^ 2)⁻¹]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Absolute convergence $\sum_{p\text{ prime}} |\gamma_p(a) - 1| < \infty$ for $a \ne 0$. -/
theorem summable_abs_eulerFactorGamma_sub_one {a : ℤ} (ha : a ≠ 0) :
    Summable fun p : {p : ℕ // p.Prime} ↦ |eulerFactorGamma p.1 a - 1| := by
  have hp2 : Summable fun p : {p : ℕ // p.Prime} ↦ (64 : ℝ) / (p.1 : ℝ) ^ 2 := by
    have hsub : Summable fun n : ℕ ↦ (64 : ℝ) / (n : ℝ) ^ 2 := by
      simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left 64
    exact hsub.comp_injective Subtype.val_injective
  refine Summable.of_norm_bounded_eventually hp2 ?_
  have hfin : ({p : ℕ | p < 7 ∨ p ∈ (3 * a).natAbs.primeFactors}).Finite :=
    (Set.finite_lt_nat 7).union (3 * a).natAbs.primeFactors.finite_toSet
  have hfin_sub :
      ({p : {p : ℕ // p.Prime} | p.1 < 7 ∨ p.1 ∈ (3 * a).natAbs.primeFactors}).Finite :=
    hfin.preimage Subtype.val_injective.injOn
  rw [Filter.eventually_cofinite]
  refine hfin_sub.subset fun p hp_not ↦ ?_
  by_contra hp_good
  simp only [Set.mem_ofPred_eq, not_or, not_lt] at hp_good
  have hndvd : ¬ ((p.1 : ℤ) ∣ 3 * a) := fun hdiv ↦ by
    apply hp_good.2
    refine Nat.mem_primeFactors.mpr ⟨p.2, Int.natCast_dvd.mp hdiv, ?_⟩
    exact Int.natAbs_ne_zero.mpr (mul_ne_zero (by decide) ha)
  have hle := eulerFactorGamma_sub_one_abs_le_of_not_dvd ha p.2 hp_good.1 hndvd
  have hnorm : ‖|eulerFactorGamma p.1 a - 1|‖ = |eulerFactorGamma p.1 a - 1| :=
    Real.norm_of_nonneg (abs_nonneg _)
  exact hp_not (by simpa [hnorm] using hle)

/-- Multiplicability of the Euler product $\prod_p \gamma_p(a)$ for $a \ne 0$. -/
theorem multipliable_eulerFactorGamma {a : ℤ} (ha : a ≠ 0) :
    Multipliable fun p : {p : ℕ // p.Prime} ↦ eulerFactorGamma p.1 a := by
  have heq : (fun p : {p : ℕ // p.Prime} ↦ eulerFactorGamma p.1 a) =
      fun p : {p : ℕ // p.Prime} ↦ 1 + (eulerFactorGamma p.1 a - 1) := by
    ext p; ring
  rw [heq]
  exact multipliable_one_add_of_summable (summable_abs_eulerFactorGamma_sub_one ha)

/-- Positivity $0 < \gamma(a)$ for $a \ne 0$ with $a \not\equiv \pm 4 \pmod 9$. -/
theorem eulerProductGamma_pos {a : ℤ} (ha : a ≠ 0)
    (hmod : ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9])) :
    0 < eulerProductGamma a := by
  have hpos : ∀ p : {p : ℕ // p.Prime}, 0 < eulerFactorGamma p.1 a :=
    fun p ↦ eulerFactorGamma_pos ha hmod p.2
  have hne : eulerProductGamma a ≠ 0 := by
    rw [eulerProductGamma_def]
    have heq : (fun p : {p : ℕ // p.Prime} ↦ eulerFactorGamma p.1 a) =
        fun p : {p : ℕ // p.Prime} ↦ 1 + (eulerFactorGamma p.1 a - 1) := by
      ext p; ring
    rw [heq]
    exact tprod_one_add_ne_zero_of_summable
      (fun p ↦ by have h := (hpos p).ne'; intro h0; apply h; linarith)
      (summable_abs_eulerFactorGamma_sub_one ha)
  have hnonneg : 0 ≤ eulerProductGamma a := by
    rw [eulerProductGamma_def]
    exact tprod_nonneg fun p ↦ (hpos p).le
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma log_ge_neg_two_mul_of_le_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    -(2 * r) ≤ Real.log (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h1r
  have heq : 1 - (1 - r)⁻¹ = -(r * (1 - r)⁻¹) := by
    have h0 := h1r.ne'; field_simp; ring
  rw [heq] at h
  have hinv : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1r (by norm_num)]; linarith
  have hm : r * (1 - r)⁻¹ ≤ r * 2 := mul_le_mul_of_nonneg_left hinv hr0
  linarith

private lemma one_sub_sq_inv_pos (p : {p : ℕ // p.Prime}) : 0 < 1 - ((p.1 : ℝ) ^ 2)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
  have : ((p.1 : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  linarith

private lemma one_sub_inv_pos (p : {p : ℕ // p.Prime}) : 0 < 1 - (p.1 : ℝ)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
  have : (p.1 : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  linarith

private lemma summable_log_one_sub_sq_inv_rpow :
    Summable fun p : {p : ℕ // p.Prime} ↦ Real.log ((1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ)) := by
  have hlog_bound : Summable fun p : {p : ℕ // p.Prime} ↦ (4000 : ℝ) / (p.1 : ℝ) ^ 2 := by
    have hsub : Summable fun n : ℕ ↦ (4000 : ℝ) / (n : ℝ) ^ 2 := by
      simpa [div_eq_mul_inv] using
        (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left 4000
    exact hsub.comp_injective Subtype.val_injective
  have hneg : Summable fun p : {p : ℕ // p.Prime} ↦
      -Real.log ((1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) hlog_bound
    · have h1r := one_sub_sq_inv_pos p
      have hle1 : (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ) ≤ 1 :=
        Real.rpow_le_one h1r.le (by linarith [show 0 ≤ ((p.1 : ℝ) ^ 2)⁻¹ by positivity])
          (by norm_num)
      exact neg_nonneg.mpr (Real.log_nonpos (Real.rpow_pos_of_pos h1r _).le hle1)
    · have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
      have h1r := one_sub_sq_inv_pos p
      have hr1 : ((p.1 : ℝ) ^ 2)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      have hlog := log_ge_neg_two_mul_of_le_half (by positivity) hr1
      rw [Real.log_rpow h1r, div_eq_mul_inv]
      nlinarith
  simpa using hneg.neg

private lemma multipliable_one_sub_sq_inv_rpow :
    Multipliable fun p : {p : ℕ // p.Prime} ↦ (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ) :=
  Real.multipliable_of_summable_log
    (fun p ↦ Real.rpow_pos_of_pos (one_sub_sq_inv_pos p) _)
    summable_log_one_sub_sq_inv_rpow

private lemma tprod_one_sub_sq_inv_rpow_pos :
    0 < ∏' p : {p : ℕ // p.Prime}, (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ) := by
  rw [← Real.rexp_tsum_eq_tprod
    (fun p ↦ Real.rpow_pos_of_pos (one_sub_sq_inv_pos p) _)
    summable_log_one_sub_sq_inv_rpow]
  exact Real.exp_pos _

private lemma tprod_one_sub_sq_inv_rpow_le_compl (S : Finset {p : ℕ // p.Prime}) :
    ∏' p : {p : ℕ // p.Prime}, (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ) ≤
      ∏' p : {p : {p : ℕ // p.Prime} // p ∉ S}, (1 - ((p.1.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ) := by
  set f : {p : ℕ // p.Prime} → ℝ := fun p ↦ (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ)
  set T : Set {p : ℕ // p.Prime} := (S : Set {p : ℕ // p.Prime})ᶜ
  have hS_le_1 : ∏ p ∈ S, f p ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ ↦ Real.rpow_nonneg (one_sub_sq_inv_pos p).le _)
      fun p _ ↦ Real.rpow_le_one (one_sub_sq_inv_pos p).le
        (by linarith [show 0 ≤ ((p.1 : ℝ) ^ 2)⁻¹ by positivity]) (by norm_num)
  have hcompl_mult : Multipliable (fun p : T ↦ f p.1) :=
    Real.multipliable_of_summable_log
      (fun p ↦ Real.rpow_pos_of_pos (one_sub_sq_inv_pos p.1) _)
      (summable_log_one_sub_sq_inv_rpow.comp_injective Subtype.val_injective)
  have hprod_eq := ((S.hasProd f).mul_compl hcompl_mult.hasProd).tprod_eq
  have ht_nonneg : 0 ≤ ∏' p : T, f p.1 :=
    tprod_nonneg fun p ↦ Real.rpow_nonneg (one_sub_sq_inv_pos p.1).le _
  exact hprod_eq.symm ▸ (mul_le_mul_of_nonneg_right hS_le_1 ht_nonneg).trans_eq (one_mul _)

private lemma prod_subtype_primeFactorsInsertThree_ge (a : ℤ) (g : {p : ℕ // p.Prime} → ℝ)
    (hg_dvd : ∀ p : {p : ℕ // p.Prime},
      (p.1 : ℤ) ∣ 3 * a → (1 - (p.1 : ℝ)⁻¹) ^ (2000 : ℝ) ≤ g p) :
    (2 / 3 : ℝ) ^ (2000 : ℝ) * (∏ p ∈ a.natAbs.primeFactors, (1 - (p : ℝ)⁻¹) ^ (2000 : ℝ)) ≤
      ∏ p ∈ (insert 3 a.natAbs.primeFactors).subtype Nat.Prime, g p := by
  set S₀ : Finset {p : ℕ // p.Prime} := a.natAbs.primeFactors.subtype Nat.Prime
  set S : Finset {p : ℕ // p.Prime} := (insert 3 a.natAbs.primeFactors).subtype Nat.Prime
  have hS_eq : S = insert ⟨3, Nat.prime_three⟩ S₀ := by
    ext p; simp only [S, S₀, mem_subtype, mem_insert, Subtype.ext_iff]
  have hprod_S₀ :
      ∏ p ∈ S₀, (1 - (p.1 : ℝ)⁻¹) ^ (2000 : ℝ) =
        ∏ p ∈ a.natAbs.primeFactors, (1 - (p : ℝ)⁻¹) ^ (2000 : ℝ) := by
    refine Finset.prod_bij (fun p _ ↦ p.1) (fun p hp ↦ mem_subtype.mp hp)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩,
        mem_subtype.mpr hp, rfl⟩) fun _ _ ↦ rfl
  have hle_S₀ : ∏ p ∈ S₀, (1 - (p.1 : ℝ)⁻¹) ^ (2000 : ℝ) ≤ ∏ p ∈ S₀, g p := by
    refine Finset.prod_le_prod₀
      (fun p _ ↦ Real.rpow_nonneg (one_sub_inv_pos p).le _) fun p hp ↦ ?_
    have hdvd : (p.1 : ℤ) ∣ 3 * a :=
      dvd_mul_of_dvd_right
        (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors (mem_subtype.mp hp))) 3
    exact hg_dvd p hdvd
  have h3_ge : (2 / 3 : ℝ) ^ (2000 : ℝ) ≤ g ⟨3, Nat.prime_three⟩ := by
    have hdvd3 : ((3 : ℕ) : ℤ) ∣ 3 * a := dvd_mul_right 3 a
    have h := hg_dvd ⟨3, Nat.prime_three⟩ hdvd3
    have h3eq : (1 - ((⟨3, Nat.prime_three⟩ : {p : ℕ // p.Prime}).1 : ℝ)⁻¹) = 2 / 3 := by
      norm_num
    rwa [h3eq] at h
  have hS₀_nonneg : 0 ≤ ∏ p ∈ S₀, (1 - (p.1 : ℝ)⁻¹) ^ (2000 : ℝ) :=
    Finset.prod_nonneg fun p _ ↦ Real.rpow_nonneg (one_sub_inv_pos p).le _
  rw [← hprod_S₀]
  by_cases h3 : ⟨3, Nat.prime_three⟩ ∈ S₀
  · have hS_eq' : S = S₀ := by rw [hS_eq, insert_eq_of_mem h3]
    rw [hS_eq']
    have hle1 : (2 / 3 : ℝ) ^ (2000 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    calc (2 / 3 : ℝ) ^ (2000 : ℝ) * ∏ p ∈ S₀, (1 - (p.1 : ℝ)⁻¹) ^ (2000 : ℝ)
        ≤ 1 * ∏ p ∈ S₀, (1 - (p.1 : ℝ)⁻¹) ^ (2000 : ℝ) :=
          mul_le_mul_of_nonneg_right hle1 hS₀_nonneg
      _ = ∏ p ∈ S₀, (1 - (p.1 : ℝ)⁻¹) ^ (2000 : ℝ) := one_mul _
      _ ≤ ∏ p ∈ S₀, g p := hle_S₀
  · rw [hS_eq, prod_insert h3]
    have hg3_nonneg : 0 ≤ g ⟨3, Nat.prime_three⟩ :=
      le_trans (by positivity) h3_ge
    exact mul_le_mul h3_ge hle_S₀ hS₀_nonneg hg3_nonneg

/-- Global lower bound $\gamma(a) \gg \prod_{p \mid a} (1 - p^{-1})^{O(1)}$ for $a \ne 0$ and
$a \not\equiv \pm 4 \pmod 9$. -/
theorem exists_pos_eulerProductGamma_ge :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {a : ℤ}, a ≠ 0 → ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) →
        c * (∏ p ∈ a.natAbs.primeFactors, (1 - (p : ℝ)⁻¹) ^ C) ≤ eulerProductGamma a := by
  obtain ⟨c₂, hc₂_pos, hc₂_eq⟩ :
      ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ = ∏' p : {p : ℕ // p.Prime}, (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ) :=
    ⟨_, tprod_one_sub_sq_inv_rpow_pos, rfl⟩
  refine ⟨(2 / 3 : ℝ) ^ (2000 : ℝ) * c₂, (2000 : ℝ), by positivity, by norm_num,
    fun {a} ha hmod ↦ ?_⟩
  have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  let S : Finset {p : ℕ // p.Prime} := (insert 3 a.natAbs.primeFactors).subtype Nat.Prime
  let g : {p : ℕ // p.Prime} → ℝ := fun p ↦
    if (p.1 : ℤ) ∣ 3 * a then (1 - (p.1 : ℝ)⁻¹) ^ (2000 : ℝ)
    else (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ)
  have hg_pos : ∀ p : {p : ℕ // p.Prime}, 0 < g p := fun p ↦ by
    dsimp only [g]; split_ifs
    · exact Real.rpow_pos_of_pos (one_sub_inv_pos p) _
    · exact Real.rpow_pos_of_pos (one_sub_sq_inv_pos p) _
  have hg_le : ∀ p : {p : ℕ // p.Prime}, g p ≤ eulerFactorGamma p.1 a := fun p ↦ by
    dsimp only [g]; split_ifs with hdvd
    · exact eulerFactorGamma_ge_of_dvd ha hmod p.2 hdvd
    · exact eulerFactorGamma_ge_of_not_dvd ha hmod p.2 hdvd
  have hg_eq_outside : ∀ p ∉ S, g p = (1 - ((p.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ) := fun p hp ↦ by
    have hndvd : ¬ ((p.1 : ℤ) ∣ 3 * a) := fun hdiv ↦ by
      apply hp; rw [mem_subtype]
      have hnat : p.1 ∣ 3 * a.natAbs := by
        simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdiv
      rcases p.2.dvd_mul.mp hnat with h3 | ha_d
      · have hp3 : p.1 = 3 := (Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left p.2.ne_one
        rw [hp3]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨p.2, ha_d, ha0⟩)
    simp [g, hndvd]
  set T : Set {p : ℕ // p.Prime} := (S : Set {p : ℕ // p.Prime})ᶜ
  have hcompl_base : Multipliable fun p : T ↦ (1 - ((p.1.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ) :=
    Real.multipliable_of_summable_log
      (fun p ↦ Real.rpow_pos_of_pos (one_sub_sq_inv_pos p.1) _)
      (summable_log_one_sub_sq_inv_rpow.comp_injective Subtype.val_injective)
  have hcompl_g : Multipliable (fun p : T ↦ g p.1) :=
    hcompl_base.congr fun p ↦ (hg_eq_outside p.1 p.2).symm
  have hg_hasProd : HasProd g ((∏ p ∈ S, g p) * ∏' p : T, g p.1) :=
    (S.hasProd g).mul_compl hcompl_g.hasProd
  have hg_mult : Multipliable g := ⟨_, hg_hasProd⟩
  have htprod_le : ∏' p : {p : ℕ // p.Prime}, g p ≤ eulerProductGamma a := by
    rw [eulerProductGamma_def]
    exact le_of_tendsto_of_tendsto' hg_mult.hasProd (multipliable_eulerFactorGamma ha).hasProd
      fun s ↦ Finset.prod_le_prod₀ (fun p _ ↦ (hg_pos p).le) (fun p _ ↦ hg_le p)
  have hS_ge := prod_subtype_primeFactorsInsertThree_ge a g fun p hp ↦ by
    simp only [g, hp, ↓reduceIte, le_rfl]
  have hcompl_ge : c₂ ≤ ∏' p : T, g p.1 := by
    have hcongr : ∏' p : T, g p.1 = ∏' p : T, (1 - ((p.1.1 : ℝ) ^ 2)⁻¹) ^ (2000 : ℝ) :=
      tprod_congr fun p ↦ hg_eq_outside p.1 p.2
    rw [hc₂_eq, hcongr]
    exact tprod_one_sub_sq_inv_rpow_le_compl S
  calc (2 / 3 : ℝ) ^ (2000 : ℝ) * c₂ *
          ∏ p ∈ a.natAbs.primeFactors, (1 - (p : ℝ)⁻¹) ^ (2000 : ℝ)
      = ((2 / 3 : ℝ) ^ (2000 : ℝ) *
          ∏ p ∈ a.natAbs.primeFactors, (1 - (p : ℝ)⁻¹) ^ (2000 : ℝ)) * c₂ := by ring
    _ ≤ (∏ p ∈ S, g p) * ∏' p : T, g p.1 :=
        mul_le_mul hS_ge hcompl_ge hc₂_pos.le (Finset.prod_nonneg fun p _ ↦ (hg_pos p).le)
    _ = ∏' p : {p : ℕ // p.Prime}, g p := hg_hasProd.tprod_eq.symm
    _ ≤ eulerProductGamma a := htprod_le

/-! ### 2. Absolute Convergence of $\sum_{n \ge 1} c_a(n) = \gamma(a)$ and Tail Bound -/

private lemma abs_mollifiedCoeff_bound_with_D {a : ℤ} {D : ℕ}
    (haS : a ∈ nearlySquarefreeSet (D : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    let n₃ := cubefullPart n
    let m₂ := Nat.sqrt (squarefullPart (n / n₃))
    let n₁ := n / (m₂ ^ 2 * n₃)
    n = n₁ * m₂ ^ 2 * n₃ ∧ 1 ≤ n₁ ∧ 1 ≤ m₂ ∧ 1 ≤ n₃ ∧
      |mollifiedCoeff a n| ≤
        (162 : ℝ) ^ n.primeFactors.card * ((n₁ : ℝ) ^ 2)⁻¹ *
          ((m₂ : ℝ) ^ 2)⁻¹ * (Nat.gcd m₂ (3 * a).natAbs : ℝ) *
          ((n₃ : ℝ) ^ (-(1 : ℝ) / 2)) * (9 * (D : ℝ)) := by
  intro n₃ m₂ n₁
  obtain ⟨ha0, ha₂⟩ := mem_nearlySquarefreeSet_iff.mp haS
  have hn₂_sq : squarefullPart (n / n₃) = m₂ ^ 2 := by
    dsimp only [m₂]
    rw [squarefullPart_div_cubefullPart_eq_sq n, Nat.sqrt_eq']
  have hn₂_pos : 0 < m₂ ^ 2 := by rw [← hn₂_sq]; exact squarefullPart_pos _
  have hm₂_pos : 1 ≤ m₂ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn₂_pos
  have hn₃_pos : 1 ≤ n₃ := cubefullPart_pos n
  have hdvd_prod : m₂ ^ 2 * n₃ ∣ n := by
    rw [← hn₂_sq, mul_comm]
    exact Nat.mul_dvd_of_dvd_div (cubefullPart_dvd n) (squarefullPart_dvd (n / n₃))
  have hn_eq : n = n₁ * m₂ ^ 2 * n₃ := by rw [mul_assoc, Nat.div_mul_cancel hdvd_prod]
  have hn₁_pos : 1 ≤ n₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul, zero_mul] at hn_eq; omega
  refine ⟨hn_eq, hn₁_pos, hm₂_pos, hn₃_pos, ?_⟩
  have hle := abs_mollifiedCoeff_le ha0 hn
  dsimp only at hle
  set a₂ := squarefullPart a.natAbs
  set F := n₃.primeFactors.filter (fun p ↦ n₃.factorization p ≤ 2 * (9 * a₂).factorization p)
  have h9a₂_pos : 0 < 9 * a₂ := mul_pos (by decide) (squarefullPart_pos a.natAbs)
  have hprod_dvd : (∏ p ∈ F, p ^ (9 * a₂).factorization p) ∣ 9 * a₂ := by
    have hF_prime : ∀ p ∈ F, p.Prime := fun p hp ↦
      Nat.prime_of_mem_primeFactors (mem_of_mem_filter p hp)
    rw [← Nat.factorization_le_iff_dvd
      (prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hF_prime p hp).ne_zero) h9a₂_pos.ne']
    intro p
    rw [Nat.factorization_prod (fun q hq ↦ pow_ne_zero _ (hF_prime q hq).ne_zero),
      Finsupp.finsetSum_apply]
    have hq : ∀ q ∈ F, (q ^ (9 * a₂).factorization q).factorization p =
        if q = p then (9 * a₂).factorization q else 0 := fun q hq ↦ by
      rw [(hF_prime q hq).factorization_pow, Finsupp.single_apply]
    rw [sum_congr rfl hq, sum_ite_eq']
    split_ifs <;> simp
  have hprod_le_real : ∏ p ∈ F, (p : ℝ) ^ ((n₃.factorization p : ℝ) / 2) ≤ 9 * (D : ℝ) := by
    have hle1 :
        ∏ p ∈ F, (p : ℝ) ^ ((n₃.factorization p : ℝ) / 2) ≤
          ∏ p ∈ F, (p : ℝ) ^ (((9 * a₂).factorization p : ℕ) : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
      have hp_prime := Nat.prime_of_mem_primeFactors (mem_of_mem_filter p hp)
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp_prime.pos
      have hfac_r : (n₃.factorization p : ℝ) / 2 ≤ ((9 * a₂).factorization p : ℝ) := by
        have : (n₃.factorization p : ℝ) ≤ 2 * ((9 * a₂).factorization p : ℝ) := by
          exact_mod_cast (mem_filter.mp hp).2
        linarith
      exact Real.rpow_le_rpow_of_exponent_le hp1 hfac_r
    have hle2 : (∏ p ∈ F, p ^ (9 * a₂).factorization p : ℕ) ≤ 9 * a₂ :=
      Nat.le_of_dvd h9a₂_pos hprod_dvd
    have hle2_r : ∏ p ∈ F, (p : ℝ) ^ (((9 * a₂).factorization p : ℕ) : ℝ) ≤ 9 * (a₂ : ℝ) := by
      have heq : ∏ p ∈ F, (p : ℝ) ^ (((9 * a₂).factorization p : ℕ) : ℝ) =
          ((∏ p ∈ F, p ^ (9 * a₂).factorization p : ℕ) : ℝ) := by
        simp_rw [Real.rpow_natCast, Nat.cast_prod, Nat.cast_pow]
      rw [heq]; exact_mod_cast hle2
    exact hle1.trans (hle2_r.trans (by linarith))
  have hdiv_eq : n / (squarefullPart (n / n₃) * n₃) = n₁ := by dsimp [n₁]; rw [hn₂_sq]
  have hsq_m₂ : Nat.sqrt (squarefullPart (n / n₃)) = m₂ := rfl
  have hm₂_cast : (squarefullPart (n / n₃) : ℝ) = (m₂ : ℝ) ^ 2 := by
    rw [hn₂_sq]; push_cast; rfl
  have hprod_nonneg : 0 ≤ (162 : ℝ) ^ n.primeFactors.card * ((n₁ : ℝ) ^ 2)⁻¹ *
      ((m₂ : ℝ) ^ 2)⁻¹ * (Nat.gcd m₂ (3 * a).natAbs : ℝ) * (n₃ : ℝ) ^ (-(1 : ℝ) / 2) := by
    positivity
  calc |mollifiedCoeff a n|
      ≤ (162 : ℝ) ^ n.primeFactors.card * ((n₁ : ℝ) ^ 2)⁻¹ *
          ((m₂ : ℝ) ^ 2)⁻¹ * (Nat.gcd m₂ (3 * a).natAbs : ℝ) *
          ((n₃ : ℝ) ^ (-(1 : ℝ) / 2) *
            ∏ p ∈ F, (p : ℝ) ^ ((n₃.factorization p : ℝ) / 2)) := by
        rw [hdiv_eq, hsq_m₂, hm₂_cast] at hle
        exact hle.trans (le_of_eq (by ring))
    _ = ((162 : ℝ) ^ n.primeFactors.card * ((n₁ : ℝ) ^ 2)⁻¹ *
          ((m₂ : ℝ) ^ 2)⁻¹ * (Nat.gcd m₂ (3 * a).natAbs : ℝ) * (n₃ : ℝ) ^ (-(1 : ℝ) / 2)) *
          ∏ p ∈ F, (p : ℝ) ^ ((n₃.factorization p : ℝ) / 2) := by ring
    _ ≤ ((162 : ℝ) ^ n.primeFactors.card * ((n₁ : ℝ) ^ 2)⁻¹ *
          ((m₂ : ℝ) ^ 2)⁻¹ * (Nat.gcd m₂ (3 * a).natAbs : ℝ) * (n₃ : ℝ) ^ (-(1 : ℝ) / 2)) *
          (9 * (D : ℝ)) := mul_le_mul_of_nonneg_left hprod_le_real hprod_nonneg
    _ = _ := by ring

private lemma exists_pos_const_pow_primeFactors_le {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → B ^ n.primeFactors.card ≤ C * (n : ℝ) ^ η := by
  obtain ⟨k, hk0⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  set m := k + 1
  have hm_pos : 0 < m := Nat.succ_pos k
  have hm : B ≤ (2 : ℝ) ^ m := by
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ m := by
      rw [show m = k + 1 from rfl, pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    exact hk0.le.trans hpow
  have hε : 0 < η / (m : ℝ) := div_pos hη (Nat.cast_pos.mpr hm_pos)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  refine ⟨C₀ ^ m, pow_pos hC₀_pos m, fun n hn ↦ ?_⟩
  have h2_div : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors (by omega), ← prod_const 2]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    have hp1 : 1 ≤ n.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
    omega
  have hB_pow : B ^ n.primeFactors.card ≤ ((n.divisors.card : ℝ)) ^ m := by
    calc B ^ n.primeFactors.card
        ≤ ((2 : ℝ) ^ m) ^ n.primeFactors.card := pow_le_pow_left₀ hB.le hm _
      _ = ((2 ^ n.primeFactors.card : ℕ) : ℝ) ^ m := by
          rw [← pow_mul, mul_comm, pow_mul]; push_cast; rfl
      _ ≤ (n.divisors.card : ℝ) ^ m :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2_div) m
  have hC_rpow : (n.divisors.card : ℝ) ^ m ≤ C₀ ^ m * (n : ℝ) ^ η := by
    calc (n.divisors.card : ℝ) ^ m
        ≤ (C₀ * (n : ℝ) ^ (η / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) (hC₀ n) m
      _ = C₀ ^ m * ((n : ℝ) ^ (η / (m : ℝ))) ^ m := mul_pow _ _ _
      _ = C₀ ^ m * (n : ℝ) ^ η := by
          rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), div_mul_cancel₀ _
            (Nat.cast_ne_zero.mpr hm_pos.ne')]
  exact hB_pow.trans hC_rpow

private lemma cubefullPart_idem (n : ℕ) : cubefullPart (cubefullPart n) = cubefullPart n := by
  have h0 : cubefullPart n ≠ 0 := (cubefullPart_pos n).ne'
  apply Nat.eq_of_factorization_eq (cubefullPart_pos _).ne' h0
  intro p
  rw [factorization_cubefullPart, factorization_cubefullPart]
  split_ifs with h1 h2
  · rfl
  · rfl
  · rfl

private abbrev CubefullPos := {m : ℕ // 1 ≤ m ∧ cubefullPart m = m}

private lemma summable_cubefull_rpow {s : ℝ} (hs : 1 / 3 < s) :
    Summable fun n : CubefullPos ↦ (n.1 : ℝ) ^ (-s) := by
  have hdecomp : ∀ m : ℕ, 3 ≤ m → ∃ a b c : ℕ, 3 * a + 4 * b + 5 * c = m := fun m hm ↦ by
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h0 | h1 | h2
    · exact ⟨m / 3, 0, 0, by omega⟩
    · exact ⟨(m - 4) / 3, 1, 0, by omega⟩
    · exact ⟨(m - 5) / 3, 0, 1, by omega⟩
  choose a b c habc using hdecomp
  have hsurj : ∀ n : CubefullPos,
      ∃ uvw : ℕ × ℕ × ℕ, 1 ≤ uvw.1 ∧ 1 ≤ uvw.2.1 ∧ 1 ≤ uvw.2.2 ∧
        uvw.1 ^ 3 * uvw.2.1 ^ 4 * uvw.2.2 ^ 5 = n.1 := fun ⟨n, hn1, hcub⟩ ↦ by
    have hn0 : n ≠ 0 := by omega
    have h3 : ∀ p ∈ n.primeFactors, 3 ≤ n.factorization p := fun p hp ↦ by
      have hf := Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
      have hfac := congrArg (fun m ↦ Nat.factorization m p) hcub
      rw [factorization_cubefullPart] at hfac
      by_contra hlt; simp [hlt] at hfac; omega
    refine ⟨(∏ p ∈ n.primeFactors, p ^ (if h : 3 ≤ n.factorization p then a _ h else 0),
        ∏ p ∈ n.primeFactors, p ^ (if h : 3 ≤ n.factorization p then b _ h else 0),
        ∏ p ∈ n.primeFactors, p ^ (if h : 3 ≤ n.factorization p then c _ h else 0)),
      Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _,
      Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _,
      Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _, ?_⟩
    dsimp only
    rw [← prod_pow, ← prod_pow, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0,
      Nat.prod_factorization_eq_prod_primeFactors]
    refine prod_congr rfl fun p hp ↦ ?_
    have hp3 := h3 p hp
    simp only [hp3, ↓reduceDIte, ← pow_mul, ← pow_add]
    congr 1; have := habc (n.factorization p) hp3; omega
  have hsum3 : Summable fun u : ℕ ↦ (u : ℝ) ^ (-(3 * s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsum4 : Summable fun v : ℕ ↦ (v : ℝ) ^ (-(4 * s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsum5 : Summable fun w : ℕ ↦ (w : ℝ) ^ (-(5 * s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have h23 : Summable fun vw : ℕ × ℕ ↦ (vw.1 : ℝ) ^ (-(4 * s)) * (vw.2 : ℝ) ^ (-(5 * s)) :=
    Summable.mul_of_nonneg hsum4 hsum5 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have h123 : Summable fun uvw : ℕ × (ℕ × ℕ) ↦
      (uvw.1 : ℝ) ^ (-(3 * s)) * ((uvw.2.1 : ℝ) ^ (-(4 * s)) * (uvw.2.2 : ℝ) ^ (-(5 * s))) :=
    Summable.mul_of_nonneg hsum3 h23 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  choose φ _ _ _ hφ_eq using hsurj
  have hφ_inj : Function.Injective φ := fun x y h ↦ Subtype.ext <| by
    rw [← hφ_eq x, ← hφ_eq y, h]
  have hle_sum := h123.comp_injective hφ_inj
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hle_sum
  have hn_pos : (0 : ℝ) ≤ (φ n).1 := Nat.cast_nonneg _
  have hv_pos : (0 : ℝ) ≤ (φ n).2.1 := Nat.cast_nonneg _
  have hw_pos : (0 : ℝ) ≤ (φ n).2.2 := Nat.cast_nonneg _
  dsimp only [Function.comp_apply]
  rw [← hφ_eq n]
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast ((φ n).1 : ℝ), ← Real.rpow_natCast ((φ n).2.1 : ℝ),
    ← Real.rpow_natCast ((φ n).2.2 : ℝ),
    ← Real.rpow_mul hn_pos, ← Real.rpow_mul hv_pos, ← Real.rpow_mul hw_pos]
  refine le_of_eq ?_
  rw [show ((3 : ℕ) : ℝ) * -s = -(3 * s) by push_cast; ring,
    show ((4 : ℕ) : ℝ) * -s = -(4 * s) by push_cast; ring,
    show ((5 : ℕ) : ℝ) * -s = -(5 * s) by push_cast; ring, mul_assoc]

private lemma tail_pointwise_bound {η C₀ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 12)
    (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ n : ℕ, 1 ≤ n → (162 : ℝ) ^ n.primeFactors.card ≤ C₀ * (n : ℝ) ^ (η / 2))
    {a : ℤ} {D : ℕ} (haS : a ∈ nearlySquarefreeSet (D : ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    let n₃ := cubefullPart n
    let m₂ := Nat.sqrt (squarefullPart (n / n₃))
    let n₁ := n / (m₂ ^ 2 * n₃)
    let g := Nat.gcd m₂ (3 * a).natAbs
    let r := m₂ / g
    (n : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a n| ≤
      9 * C₀ * (D : ℝ) * ((n₁ : ℝ) ^ (-(11 / 6 + η / 2)) *
        ((if g ∈ (3 * a.natAbs).divisors then (1 : ℝ) else 0) *
          ((r : ℝ) ^ (-(5 / 3 + η)) * (n₃ : ℝ) ^ (-(1 / 3 + η / 2))))) := by
  intro n₃ m₂ n₁ g r
  have ha0 : a ≠ 0 := (mem_nearlySquarefreeSet_iff.mp haS).1
  have ha_abs0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
  obtain ⟨hn_eq, hn₁, hm₂, hn₃, hbound⟩ := abs_mollifiedCoeff_bound_with_D haS hn
  have h3a_eq : (3 * a).natAbs = 3 * a.natAbs := by rw [Int.natAbs_mul]; rfl
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hm₂
  have hm₂_eq : m₂ = g * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hm₂ (Nat.gcd_dvd_left _ _)) hg_pos
  have hg_mem : g ∈ (3 * a.natAbs).divisors :=
    Nat.mem_divisors.mpr ⟨h3a_eq ▸ Nat.gcd_dvd_right _ _, mul_ne_zero (by decide) ha_abs0⟩
  have h162 := hC₀ n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hg_rpos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
  have hr_rpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hn₃_rpos : (0 : ℝ) < n₃ := Nat.cast_pos.mpr hn₃
  have hn_rpow : (n : ℝ) ^ (1 / 6 - η + η / 2) =
      (n₁ : ℝ) ^ (1 / 6 - η / 2) * (g : ℝ) ^ (1 / 3 - η) *
        (r : ℝ) ^ (1 / 3 - η) * (n₃ : ℝ) ^ (1 / 6 - η / 2) := by
    have hcast : (n : ℝ) = (n₁ : ℝ) * ((g : ℝ) * (r : ℝ)) ^ 2 * (n₃ : ℝ) := by
      exact_mod_cast (by rw [← hm₂_eq]; exact hn_eq)
    rw [hcast, mul_pow]
    have hs1 := Real.mul_rpow (by positivity) (by positivity)
      (x := (n₁ : ℝ) * ((g : ℝ) ^ 2 * (r : ℝ) ^ 2)) (y := (n₃ : ℝ)) (z := 1 / 6 - η / 2)
    have hs2 := Real.mul_rpow (by positivity) (by positivity)
      (x := (n₁ : ℝ)) (y := (g : ℝ) ^ 2 * (r : ℝ) ^ 2) (z := 1 / 6 - η / 2)
    have hs3 := Real.mul_rpow (by positivity) (by positivity)
      (x := (g : ℝ) ^ 2) (y := (r : ℝ) ^ 2) (z := 1 / 6 - η / 2)
    rw [show 1 / 6 - η + η / 2 = 1 / 6 - η / 2 by ring, hs1, hs2, hs3,
      ← Real.rpow_natCast (g : ℝ) 2, ← Real.rpow_natCast (r : ℝ) 2,
      ← Real.rpow_mul hg_rpos.le, ← Real.rpow_mul hr_rpos.le]
    ring_nf
  have hg_le1 : (g : ℝ) ^ (-(2 / 3 + η)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hg_pos) (by linarith)
  have h1 : (n₁ : ℝ) ^ (1 / 6 - η / 2) * (n₁ : ℝ) ^ (-2 : ℝ) =
      (n₁ : ℝ) ^ (-(11 / 6 + η / 2)) := by rw [← Real.rpow_add hn₁_pos]; congr 1; ring
  have hg2 : (g : ℝ) ^ (1 / 3 - η) * (g : ℝ) ^ (-1 : ℝ) = (g : ℝ) ^ (-(2 / 3 + η)) := by
    rw [← Real.rpow_add hg_rpos]; congr 1; ring
  have hr2 : (r : ℝ) ^ (1 / 3 - η) * (r : ℝ) ^ (-2 : ℝ) = (r : ℝ) ^ (-(5 / 3 + η)) := by
    rw [← Real.rpow_add hr_rpos]; congr 1; ring
  have hn3_eq : (n₃ : ℝ) ^ (1 / 6 - η / 2) * (n₃ : ℝ) ^ (-(1 : ℝ) / 2) =
      (n₃ : ℝ) ^ (-(1 / 3 + η / 2)) := by rw [← Real.rpow_add hn₃_rpos]; congr 1; ring
  have hmul_id :
      (n₁ : ℝ) ^ (1 / 6 - η / 2) * (g : ℝ) ^ (1 / 3 - η) *
        (r : ℝ) ^ (1 / 3 - η) * (n₃ : ℝ) ^ (1 / 6 - η / 2) *
        ((n₁ : ℝ) ^ (-2 : ℝ) * ((g : ℝ) ^ (-1 : ℝ) * (r : ℝ) ^ (-2 : ℝ)) *
          (n₃ : ℝ) ^ (-(1 : ℝ) / 2)) =
      (n₁ : ℝ) ^ (-(11 / 6 + η / 2)) *
        ((g : ℝ) ^ (-(2 / 3 + η)) * ((r : ℝ) ^ (-(5 / 3 + η)) *
          (n₃ : ℝ) ^ (-(1 / 3 + η / 2)))) := by
    calc (n₁ : ℝ) ^ (1 / 6 - η / 2) * (g : ℝ) ^ (1 / 3 - η) *
          (r : ℝ) ^ (1 / 3 - η) * (n₃ : ℝ) ^ (1 / 6 - η / 2) *
          ((n₁ : ℝ) ^ (-2 : ℝ) * ((g : ℝ) ^ (-1 : ℝ) * (r : ℝ) ^ (-2 : ℝ)) *
            (n₃ : ℝ) ^ (-(1 : ℝ) / 2))
        = ((n₁ : ℝ) ^ (1 / 6 - η / 2) * (n₁ : ℝ) ^ (-2 : ℝ)) *
            (((g : ℝ) ^ (1 / 3 - η) * (g : ℝ) ^ (-1 : ℝ)) *
              (((r : ℝ) ^ (1 / 3 - η) * (r : ℝ) ^ (-2 : ℝ)) *
                ((n₃ : ℝ) ^ (1 / 6 - η / 2) * (n₃ : ℝ) ^ (-(1 : ℝ) / 2)))) := by ring
      _ = _ := by rw [h1, hg2, hr2, hn3_eq]
  have hrpow_n₁ : (n₁ : ℝ) ^ (-2 : ℝ) = ((n₁ : ℝ) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn₁_pos.le, Real.rpow_natCast]
  have hrpow_r : (r : ℝ) ^ (-2 : ℝ) = ((r : ℝ) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_rpos.le, Real.rpow_natCast]
  calc (n : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a n|
      ≤ (n : ℝ) ^ (1 / 6 - η) *
          ((C₀ * (n : ℝ) ^ (η / 2)) * ((n₁ : ℝ) ^ 2)⁻¹ * ((m₂ : ℝ) ^ 2)⁻¹ *
            (g : ℝ) * (n₃ : ℝ) ^ (-(1 : ℝ) / 2) * (9 * (D : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (hbound.trans ?_) (by positivity); gcongr
    _ = 9 * C₀ * (D : ℝ) * ((n : ℝ) ^ (1 / 6 - η + η / 2) *
          ((n₁ : ℝ) ^ (-2 : ℝ) * ((g : ℝ) ^ (-1 : ℝ) * (r : ℝ) ^ (-2 : ℝ)) *
            (n₃ : ℝ) ^ (-(1 : ℝ) / 2))) := by
        rw [Real.rpow_add hn_pos, hm₂_eq]; push_cast
        rw [Real.rpow_neg_one, hrpow_n₁, hrpow_r]
        have hg0 := hg_rpos.ne'; field_simp
    _ = 9 * C₀ * (D : ℝ) * ((n₁ : ℝ) ^ (-(11 / 6 + η / 2)) *
          ((g : ℝ) ^ (-(2 / 3 + η)) * ((r : ℝ) ^ (-(5 / 3 + η)) *
            (n₃ : ℝ) ^ (-(1 / 3 + η / 2))))) := by
        rw [hn_rpow, hmul_id]
    _ ≤ 9 * C₀ * (D : ℝ) * ((n₁ : ℝ) ^ (-(11 / 6 + η / 2)) *
          ((if g ∈ (3 * a.natAbs).divisors then (1 : ℝ) else 0) *
            ((r : ℝ) ^ (-(5 / 3 + η)) * (n₃ : ℝ) ^ (-(1 / 3 + η / 2))))) := by
        simp only [hg_mem, ↓reduceIte, one_mul]
        have hmid : (g : ℝ) ^ (-(2 / 3 + η)) *
              ((r : ℝ) ^ (-(5 / 3 + η)) * (n₃ : ℝ) ^ (-(1 / 3 + η / 2))) ≤
            (r : ℝ) ^ (-(5 / 3 + η)) * (n₃ : ℝ) ^ (-(1 / 3 + η / 2)) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hg_le1 (by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmid (by positivity)) (by positivity)

private def tailDecomp (a : ℤ) (x : {n : ℕ // 1 ≤ n}) : ℕ × (ℕ × (ℕ × CubefullPos)) :=
  let n := x.1
  let n₃ := cubefullPart n
  let m₂ := Nat.sqrt (squarefullPart (n / n₃))
  let n₁ := n / (m₂ ^ 2 * n₃)
  let g := Nat.gcd m₂ (3 * a).natAbs
  let r := m₂ / g
  (n₁, (g, (r, ⟨n₃, cubefullPart_pos n, cubefullPart_idem n⟩)))

private lemma tailDecomp_prod_eq {a : ℤ} {D : ℕ} (haS : a ∈ nearlySquarefreeSet (D : ℝ))
    (x : {n : ℕ // 1 ≤ n}) :
    (tailDecomp a x).1 * ((tailDecomp a x).2.1 * (tailDecomp a x).2.2.1) ^ 2 *
      (tailDecomp a x).2.2.2.1 = x.1 := by
  dsimp only [tailDecomp]
  obtain ⟨hn_eq, _, _, _, _⟩ := abs_mollifiedCoeff_bound_with_D haS x.2
  have hgr : Nat.gcd (Nat.sqrt (squarefullPart (x.1 / cubefullPart x.1))) (3 * a).natAbs *
      (Nat.sqrt (squarefullPart (x.1 / cubefullPart x.1)) /
        Nat.gcd (Nat.sqrt (squarefullPart (x.1 / cubefullPart x.1))) (3 * a).natAbs) =
      Nat.sqrt (squarefullPart (x.1 / cubefullPart x.1)) :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rw [hgr]
  exact hn_eq.symm

private lemma tailDecomp_injective {a : ℤ} {D : ℕ} (haS : a ∈ nearlySquarefreeSet (D : ℝ)) :
    Function.Injective (tailDecomp a) := by
  intro x y h
  exact Subtype.ext <| by rw [← tailDecomp_prod_eq haS x, ← tailDecomp_prod_eq haS y, h]

private noncomputable def tailWeight (η : ℝ) (a : ℤ)
    (q : ℕ × (ℕ × (ℕ × CubefullPos))) : ℝ :=
  (q.1 : ℝ) ^ (-(11 / 6 + η / 2)) *
    ((if q.2.1 ∈ (3 * a.natAbs).divisors then (1 : ℝ) else 0) *
      ((q.2.2.1 : ℝ) ^ (-(5 / 3 + η)) * (q.2.2.2.1 : ℝ) ^ (-(1 / 3 + η / 2))))

private lemma summable_tailN1 {η : ℝ} (hη0 : 0 < η) :
    Summable fun n₁ : ℕ ↦ (n₁ : ℝ) ^ (-(11 / 6 + η / 2)) :=
  Real.summable_nat_rpow.mpr (by linarith)

private lemma summable_tailR {η : ℝ} (hη0 : 0 < η) :
    Summable fun r : ℕ ↦ (r : ℝ) ^ (-(5 / 3 + η)) :=
  Real.summable_nat_rpow.mpr (by linarith)

private lemma summable_tailN3 {η : ℝ} (hη0 : 0 < η) :
    Summable fun n₃ : CubefullPos ↦ (n₃.1 : ℝ) ^ (-(1 / 3 + η / 2)) :=
  summable_cubefull_rpow (by linarith)

private lemma summable_tailG (a : ℤ) :
    Summable fun g : ℕ ↦ if g ∈ (3 * a.natAbs).divisors then (1 : ℝ) else 0 :=
  summable_of_ne_finset_zero (s := (3 * a.natAbs).divisors) fun _ hg ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hg

private lemma summable_tailWeight {η : ℝ} (hη0 : 0 < η) (a : ℤ) :
    Summable (tailWeight η a) := by
  unfold tailWeight
  have h1 := summable_tailN1 hη0
  have h2 := summable_tailG a
  have h3 := summable_tailR hη0
  have h4 := summable_tailN3 hη0
  have h34 := h3.mul_of_nonneg h4 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have h234 := h2.mul_of_nonneg h34
    (fun _ ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> positivity) (fun _ ↦ by positivity)
  exact h1.mul_of_nonneg h234 (fun _ ↦ by positivity)
    (fun _ ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> positivity)

private lemma tsum_tailWeight {η : ℝ} (hη0 : 0 < η) (a : ℤ) :
    ∑' q, tailWeight η a q =
      (∑' n₁ : ℕ, (n₁ : ℝ) ^ (-(11 / 6 + η / 2))) *
        (((3 * a.natAbs).divisors.card : ℝ) *
          ((∑' r : ℕ, (r : ℝ) ^ (-(5 / 3 + η))) *
            (∑' n₃ : CubefullPos, (n₃.1 : ℝ) ^ (-(1 / 3 + η / 2))))) := by
  unfold tailWeight
  have h1 := summable_tailN1 hη0
  have h2 := summable_tailG a
  have h3 := summable_tailR hη0
  have h4 := summable_tailN3 hη0
  have h34 := h3.mul_of_nonneg h4 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have h234 := h2.mul_of_nonneg h34
    (fun _ ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> positivity) (fun _ ↦ by positivity)
  have h1234 := h1.mul_of_nonneg h234 (fun _ ↦ by positivity)
    (fun _ ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> positivity)
  have hg_sum : (∑' g : ℕ, if g ∈ (3 * a.natAbs).divisors then (1 : ℝ) else 0) =
      ((3 * a.natAbs).divisors.card : ℝ) := by
    rw [tsum_eq_sum (s := (3 * a.natAbs).divisors) fun g hg ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hg]
    rw [sum_ite_mem, inter_self, sum_const, nsmul_eq_mul, mul_one]
  rw [← h1.tsum_mul_tsum h234 h1234, ← h2.tsum_mul_tsum h34 h234,
    ← h3.tsum_mul_tsum h4 h34, hg_sum]

private lemma exists_pos_tail_mollifiedCoeff_bound {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 12) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℤ} {D : ℕ}, 1 ≤ D → a ∈ nearlySquarefreeSet (D : ℝ) →
      Summable (fun n : ℕ ↦ (n : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a n|) ∧
      ∑' n : ℕ, (n : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a n| ≤
        C * ((3 * a.natAbs).divisors.card : ℝ) * (D : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pos_const_pow_primeFactors_le (B := 162) (η := η / 2)
    (by norm_num) (by linarith)
  have hsum_n1 := summable_tailN1 hη0
  have hsum_r := summable_tailR hη0
  have hsum_n3 := summable_tailN3 hη0
  obtain ⟨S₁, hS₁_pos, hS₁_eq⟩ :
      ∃ S₁ : ℝ, 0 < S₁ ∧ S₁ = ∑' n₁ : ℕ, (n₁ : ℝ) ^ (-(11 / 6 + η / 2)) :=
    ⟨_, hsum_n1.tsum_pos (fun _ ↦ by positivity) 1 (by norm_num), rfl⟩
  obtain ⟨S₂, hS₂_pos, hS₂_eq⟩ :
      ∃ S₂ : ℝ, 0 < S₂ ∧ S₂ = ∑' r : ℕ, (r : ℝ) ^ (-(5 / 3 + η)) :=
    ⟨_, hsum_r.tsum_pos (fun _ ↦ by positivity) 1 (by norm_num), rfl⟩
  obtain ⟨S₃, hS₃_pos, hS₃_eq⟩ :
      ∃ S₃ : ℝ, 0 < S₃ ∧ S₃ = ∑' n₃ : CubefullPos, (n₃.1 : ℝ) ^ (-(1 / 3 + η / 2)) :=
    ⟨_, hsum_n3.tsum_pos (fun _ ↦ by positivity) ⟨1, le_rfl, cubefullPart_one⟩ (by norm_num), rfl⟩
  refine ⟨9 * C₀ * S₁ * S₂ * S₃, by positivity, fun {a} {D} _ haS ↦ ?_⟩
  have hsum_w := summable_tailWeight hη0 a
  have hψ_inj := tailDecomp_injective haS
  have hpt : ∀ x : {n : ℕ // 1 ≤ n},
      (x.1 : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a x.1| ≤
        9 * C₀ * (D : ℝ) * tailWeight η a (tailDecomp a x) :=
    fun ⟨n, hn⟩ ↦ tail_pointwise_bound hη0 hη1 hC₀_pos hC₀ haS hn
  have hcomp := (hsum_w.comp_injective hψ_inj).mul_left (9 * C₀ * (D : ℝ))
  have hw_pos : Summable fun x : {n : ℕ // 1 ≤ n} ↦
      (x.1 : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a x.1| :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hcomp
  have hsum_nat : Summable fun n : ℕ ↦ (n : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a n| := by
    have hinj : Function.Injective (fun x : {n : ℕ // 1 ≤ n} ↦ x.1) := Subtype.val_injective
    have hiff := hinj.summable_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a n|)
      fun n hn ↦ by
        have hn0 : n = 0 := by
          simp only [Set.mem_range, Subtype.exists, not_exists] at hn
          by_contra hne; exact hn n (Nat.pos_of_ne_zero hne) rfl
        subst hn0; simp
    exact hiff.mp hw_pos
  refine ⟨hsum_nat, ?_⟩
  have htsum_eq : ∑' n : ℕ, (n : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a n| =
      ∑' x : {n : ℕ // 1 ≤ n}, (x.1 : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a x.1| := by
    refine (Subtype.val_injective.tsum_eq (f := fun n : ℕ ↦
      (n : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a n|) fun n hn ↦ ?_).symm
    rw [Function.mem_support] at hn
    have hne : n ≠ 0 := by rintro rfl; simp at hn
    exact ⟨⟨n, Nat.pos_of_ne_zero hne⟩, rfl⟩
  rw [htsum_eq]
  have hle_tsum :
      ∑' x : {n : ℕ // 1 ≤ n}, (x.1 : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a x.1| ≤
        9 * C₀ * (D : ℝ) * ∑' q, tailWeight η a q := by
    have hstep := hw_pos.tsum_le_tsum hpt hcomp
    refine hstep.trans ?_
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left
      ((hsum_w.comp_injective hψ_inj).tsum_le_tsum_of_inj (tailDecomp a) hψ_inj
        (fun _ _ ↦ by dsimp only [tailWeight]; split_ifs <;> positivity)
        (fun _ ↦ le_rfl) hsum_w)
      (by positivity)
  rw [tsum_tailWeight hη0 a, ← hS₁_eq, ← hS₂_eq, ← hS₃_eq] at hle_tsum
  exact hle_tsum.trans (le_of_eq (by ring))

/-- Absolute summability $\sum_{n=0}^\infty |c_a(n)| < \infty$ for $a \ne 0$. -/
theorem summable_abs_mollifiedCoeff {a : ℤ} (ha : a ≠ 0) :
    Summable fun n : ℕ ↦ |mollifiedCoeff a n| := by
  obtain ⟨C, _, h⟩ := exists_pos_tail_mollifiedCoeff_bound (η := 1 / 12) (by norm_num) le_rfl
  have haS : a ∈ nearlySquarefreeSet ((squarefullPart a.natAbs : ℕ) : ℝ) :=
    mem_nearlySquarefreeSet_iff.mpr ⟨ha, le_rfl⟩
  have hD : 1 ≤ squarefullPart a.natAbs := squarefullPart_pos a.natAbs
  have hsum := (h hD haS).1
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hsum
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hrpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 6 - (1 / 12 : ℝ)) :=
      Real.one_le_rpow hn1 (by norm_num)
    exact le_mul_of_one_le_left (abs_nonneg _) hrpow

/-- Absolute series-to-product identity $\sum_{n=0}^\infty c_a(n) = \gamma(a)$ for $a \ne 0$. -/
theorem hasSum_mollifiedCoeff_eulerProductGamma {a : ℤ} (ha : a ≠ 0) :
    HasSum (fun n : ℕ ↦ mollifiedCoeff a n) (eulerProductGamma a) := by
  have hsum_abs := summable_abs_mollifiedCoeff ha
  have hsum := hsum_abs.of_abs
  have heuler := EulerProduct.eulerProduct_hasProd (f := mollifiedCoeff a)
    (mollifiedCoeff_one a) (fun hcop ↦ mollifiedCoeff_mul_of_coprime a hcop)
    (by simpa [Real.norm_eq_abs] using hsum_abs) (mollifiedCoeff_zero a)
  simp_rw [← eulerFactorGamma_def] at heuler
  let e : Nat.Primes ≃ {p : ℕ // p.Prime} :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heuler' : HasProd (fun p : {p : ℕ // p.Prime} ↦ eulerFactorGamma p.1 a)
      (∑' n : ℕ, mollifiedCoeff a n) := by
    rw [← e.hasProd_iff]
    exact heuler
  have hprod_gamma : HasProd (fun p : {p : ℕ // p.Prime} ↦ eulerFactorGamma p.1 a)
      (eulerProductGamma a) := by
    rw [eulerProductGamma_def]
    exact (multipliable_eulerFactorGamma ha).hasProd
  have heq := heuler'.unique hprod_gamma
  rw [← heq]
  exact hsum.hasSum

/-- Truncation error bound
$\sum_{1 \le n \le K} c_a(n) = \gamma(a) + O_\varepsilon(|a|^\varepsilon K^{\varepsilon - 1/6} D)$
for $1 \le D, K$, $a \in \mathcal{S}(D)$, and $a \not\equiv \pm 4 \pmod 9$. -/
theorem exists_pos_abs_sum_mollifiedCoeff_sub_eulerProductGamma_le :
    ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ {a : ℤ} {D K : ℕ}, 1 ≤ D → 1 ≤ K →
        ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) → a ∈ nearlySquarefreeSet (D : ℝ) →
          |(∑ n ∈ Finset.Icc 1 K, mollifiedCoeff a n) - eulerProductGamma a| ≤
            C * (a.natAbs : ℝ) ^ ε * (K : ℝ) ^ (ε - (1 : ℝ) / 6) * (D : ℝ) := by
  intro ε hε
  set η : ℝ := min (ε / 2) (1 / 12)
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ 1 / 12 := min_le_right _ _
  have hηε : η ≤ ε := (min_le_left _ _).trans (by linarith)
  obtain ⟨C₁, hC₁_pos, htail⟩ := exists_pos_tail_mollifiedCoeff_bound hη0 hη1
  obtain ⟨C₂, hC₂_pos, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow (ε := ε) hε
  refine ⟨C₁ * C₂ * (3 : ℝ) ^ ε, by positivity, fun {a} {D K} hD hK hmod haS ↦ ?_⟩
  obtain ⟨ha0, _⟩ := mem_nearlySquarefreeSet_iff.mp haS
  obtain ⟨hsum_w, hw_le⟩ := htail hD haS
  have hhasSum := hasSum_mollifiedCoeff_eulerProductGamma ha0
  have hsub_eq : eulerProductGamma a - ∑ n ∈ Finset.Icc 1 K, mollifiedCoeff a n =
      ∑' n : ℕ, if K < n then mollifiedCoeff a n else 0 := by
    have hsplit := hhasSum.summable.sum_add_tsum_compl (s := Finset.Icc 0 K)
    have h0K : ∑ n ∈ Finset.Icc 0 K, mollifiedCoeff a n =
        ∑ n ∈ Finset.Icc 1 K, mollifiedCoeff a n := by
      have : Finset.Icc 0 K = insert 0 (Finset.Icc 1 K) := by
        ext n; simp only [mem_Icc, mem_insert]; omega
      rw [this, sum_insert (by simp), mollifiedCoeff_zero, zero_add]
    set T : Set ℕ := (Finset.Icc 0 K : Set ℕ)ᶜ
    have hcompl : (∑' x : T, mollifiedCoeff a x.1) =
        ∑' n : ℕ, if K < n then mollifiedCoeff a n else 0 := by
      rw [← (Subtype.val_injective (p := fun n ↦ n ∈ T)).tsum_eq
        (f := fun n : ℕ ↦ if K < n then mollifiedCoeff a n else 0)]
      · refine tsum_congr fun x ↦ ?_
        have hKlt : K < x.1 := by
          have hx := x.2
          simp only [T, Set.mem_compl_iff, Finset.mem_coe, mem_Icc, not_and, not_le] at hx
          omega
        simp only [hKlt, ↓reduceIte]
      · intro n hn
        rw [Function.mem_support] at hn
        have hKn : K < n := by
          by_contra hle
          simp only [not_lt] at hle
          simp [show ¬ K < n by omega] at hn
        refine ⟨⟨n, ?_⟩, rfl⟩
        simp only [T, Set.mem_compl_iff, Finset.mem_coe, mem_Icc, not_and, not_le]
        exact fun _ ↦ hKn
    rw [hhasSum.tsum_eq] at hsplit
    rw [← hsplit, h0K, hcompl]; ring
  have hbound_abs :
      |(∑ n ∈ Finset.Icc 1 K, mollifiedCoeff a n) - eulerProductGamma a| ≤
        ∑' n : ℕ, if K < n then |mollifiedCoeff a n| else 0 := by
    rw [abs_sub_comm, hsub_eq]
    have hsum_ite : Summable fun n : ℕ ↦ if K < n then |mollifiedCoeff a n| else 0 :=
      (summable_abs_mollifiedCoeff ha0).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        fun n ↦ by split_ifs <;> simp [abs_nonneg]
    have hnorm := norm_tsum_le_tsum_norm
      (f := fun n : ℕ ↦ if K < n then mollifiedCoeff a n else 0)
      (by simpa [Real.norm_eq_abs, apply_ite] using hsum_ite)
    simpa [Real.norm_eq_abs, apply_ite] using hnorm
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_tail : ∑' n : ℕ, (if K < n then |mollifiedCoeff a n| else 0) ≤
      (K : ℝ) ^ (η - 1 / 6) * ∑' n : ℕ, (n : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a n| := by
    rw [← Summable.tsum_mul_left _ hsum_w]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ (hsum_w.mul_left _)
    · split_ifs with hKn
      · have hle_n : (K : ℝ) ≤ n := by exact_mod_cast hKn.le
        have h1 : (K : ℝ) ^ (1 / 6 - η) ≤ (n : ℝ) ^ (1 / 6 - η) :=
          Real.rpow_le_rpow hK_pos.le hle_n (by linarith)
        have hKinv : (K : ℝ) ^ (η - 1 / 6) * (K : ℝ) ^ (1 / 6 - η) = 1 := by
          rw [← Real.rpow_add hK_pos, show (η - 1 / 6) + (1 / 6 - η) = 0 by ring, Real.rpow_zero]
        calc |mollifiedCoeff a n|
            = 1 * |mollifiedCoeff a n| := (one_mul _).symm
          _ = ((K : ℝ) ^ (η - 1 / 6) * (K : ℝ) ^ (1 / 6 - η)) * |mollifiedCoeff a n| := by
              rw [hKinv]
          _ ≤ ((K : ℝ) ^ (η - 1 / 6) * (n : ℝ) ^ (1 / 6 - η)) * |mollifiedCoeff a n| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hK_pos.le _)) (abs_nonneg _)
          _ = (K : ℝ) ^ (η - 1 / 6) * ((n : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a n|) := by ring
      · positivity
    · exact (summable_abs_mollifiedCoeff ha0).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity)
        fun n ↦ by split_ifs <;> simp [abs_nonneg]
  have hK_mono : (K : ℝ) ^ (η - 1 / 6) ≤ (K : ℝ) ^ (ε - 1 / 6) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have ha_div : ((3 * a.natAbs).divisors.card : ℝ) ≤ C₂ * (3 : ℝ) ^ ε * (a.natAbs : ℝ) ^ ε := by
    have h := hdiv (3 * a.natAbs)
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] at h
    exact h.trans (le_of_eq (by push_cast; ring))
  calc |(∑ n ∈ Finset.Icc 1 K, mollifiedCoeff a n) - eulerProductGamma a|
      ≤ ∑' n : ℕ, if K < n then |mollifiedCoeff a n| else 0 := hbound_abs
    _ ≤ (K : ℝ) ^ (η - 1 / 6) * ∑' n : ℕ, (n : ℝ) ^ (1 / 6 - η) * |mollifiedCoeff a n| := hK_tail
    _ ≤ (K : ℝ) ^ (ε - 1 / 6) * (C₁ * ((3 * a.natAbs).divisors.card : ℝ) * (D : ℝ)) :=
        mul_le_mul hK_mono hw_le (tsum_nonneg fun _ ↦ by positivity)
          (Real.rpow_nonneg hK_pos.le _)
    _ ≤ (K : ℝ) ^ (ε - 1 / 6) * (C₁ * (C₂ * (3 : ℝ) ^ ε * (a.natAbs : ℝ) ^ ε) * (D : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK_pos.le _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha_div hC₁_pos.le) (Nat.cast_nonneg D)
    _ = C₁ * C₂ * (3 : ℝ) ^ ε * (a.natAbs : ℝ) ^ ε * (K : ℝ) ^ (ε - 1 / 6) * (D : ℝ) := by ring

/-- Bundled statement combining convergence, positivity, uniform local and global lower bounds,
absolute Euler product convergence, and the series-to-product tail bound for $c_a(n)$ and
$\gamma(a)$. -/
theorem mollifiedCoeff_series_to_eulerProduct :
    (∀ {a : ℤ}, a ≠ 0 → ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) →
      ∀ {p : ℕ}, p.Prime →
        Summable (fun l : ℕ ↦ |mollifiedCoeff a (p ^ l)|) ∧ 0 < eulerFactorGamma p a) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ {a : ℤ}, a ≠ 0 → ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) →
        ∀ {p : ℕ}, p.Prime →
          ((¬ ((p : ℤ) ∣ 3 * a) → (1 - ((p : ℝ) ^ 2)⁻¹) ^ C ≤ eulerFactorGamma p a) ∧
            ((p : ℤ) ∣ 3 * a → (1 - (p : ℝ)⁻¹) ^ C ≤ eulerFactorGamma p a))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {a : ℤ}, a ≠ 0 → ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) →
        Multipliable (fun p : {p : ℕ // p.Prime} ↦ eulerFactorGamma p.1 a) ∧
          0 < eulerProductGamma a ∧
          c * (∏ p ∈ a.natAbs.primeFactors, (1 - (p : ℝ)⁻¹) ^ C) ≤ eulerProductGamma a) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ {a : ℤ} {D K : ℕ}, 1 ≤ D → 1 ≤ K →
        ¬ (a ≡ 4 [ZMOD 9] ∨ a ≡ -4 [ZMOD 9]) → a ∈ nearlySquarefreeSet (D : ℝ) →
          HasSum (fun n : ℕ ↦ mollifiedCoeff a n) (eulerProductGamma a) ∧
            |(∑ n ∈ Finset.Icc 1 K, mollifiedCoeff a n) - eulerProductGamma a| ≤
              C * (a.natAbs : ℝ) ^ ε * (K : ℝ) ^ (ε - (1 : ℝ) / 6) * (D : ℝ)) := by
  refine ⟨fun ha hmod p hp ↦
      ⟨summable_abs_mollifiedCoeff_prime_pow ha hp, eulerFactorGamma_pos ha hmod hp⟩,
    exists_pos_eulerFactorGamma_ge, ?_, ?_⟩
  · obtain ⟨c, C, hc, hC, h⟩ := exists_pos_eulerProductGamma_ge
    exact ⟨c, C, hc, hC, fun ha hmod ↦
      ⟨multipliable_eulerFactorGamma ha, eulerProductGamma_pos ha hmod, h ha hmod⟩⟩
  · intro ε hε
    obtain ⟨C, hC, h⟩ := exists_pos_abs_sum_mollifiedCoeff_sub_eulerProductGamma_le hε
    exact ⟨C, hC, fun {a D K} hD hK hmod haS ↦
      ⟨hasSum_mollifiedCoeff_eulerProductGamma (mem_nearlySquarefreeSet_iff.mp haS).1,
        h hD hK hmod haS⟩⟩

end Papers.arxiv_2304_08674
