module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikui Shang, "Value sets of
   non-permutation polynomials over the residue class rings of integers", arXiv:2310.20226,
   https://arxiv.org/abs/2310.20226. Original paper copyright (c) 2023 Shikui Shang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2310_20226.Defs

import Mathlib.Data.Nat.Factorization.PrimePow
import Papers.arxiv_2310_20226.PrimePowerBounds
import Papers.arxiv_2310_20226.ValueSetCRT

/-!
# Composite-Modulus Value-Set Bounds

This module formalizes the prime-factor value-set bound `Nat.primeFactorValueBound` ($m(p)$), the
Chinese Remainder Theorem reduction of `ZMod.maxNonPermValueSetCard m` ($M(m)$) to the maximum of
`Nat.primeFactorValueBound m p` over the prime factors $p$ of $m$, the composite-modulus
classification of $M(m)$ including the exceptional family $m = 2^r \cdot 3$ ($r \ge 2$), its
rational-form and explicit prime-power product versions, and concrete non-degenerate witnesses on
$\mathbb{Z}/m\mathbb{Z}$.

## Main declarations

- `Nat.primeFactorValueBound`, `Nat.primeFactorValueBound_def`,
  `Nat.primeFactorValueBound_of_notMem`, `Nat.primeFactorValueBound_of_factorization_eq_one`,
  `Nat.primeFactorValueBound_of_two_le_factorization`,
  `Nat.primeFactorValueBound_eq_mul_div_prime_pow`, `Nat.primeFactorValueBound_cast_rat`,
  `Nat.primeFactorValueBound_lt_self`, `Nat.primeFactorValueBound_lt_of_lt`: the prime-factor
  value bound $m(p)$ and its exact factorization, prime-power, rational, and monotonicity
  properties.
- `ZMod.maxNonPermValueSetCard_eq_sup_primeFactors`, `ZMod.maxNonPermValueSetCard_eq_sup_prod`:
  characterization of $M(m)$ as the maximum of `Nat.primeFactorValueBound m p` over the prime
  factors of $m$.
- `ZMod.maxNonPermValueSetCard_two_pow_mul_three`,
  `ZMod.maxNonPermValueSetCard_eq_primeFactorValueBound_max'`,
  `ZMod.maxNonPermValueSetCard_composite`, `ZMod.maxNonPermValueSetCard_composite_rat`,
  `ZMod.maxNonPermValueSetCard_prod_prime_pow`: evaluation of $M(m)$ at the largest prime factor of
  $m$, with the exceptional family $m = 2^r \cdot 3$ ($r \ge 2$) achieving $2^{r - 2} \cdot 3^2$.
- `ZMod.maxNonPermValueSetCard_four`, `ZMod.maxNonPermValueSetCard_six`,
  `ZMod.maxNonPermValueSetCard_eight`, `ZMod.maxNonPermValueSetCard_nine`,
  `ZMod.maxNonPermValueSetCard_twelve`, `ZMod.maxNonPermValueSetCard_fifteen`,
  `ZMod.maxNonPermValueSetCard_twentyFour`: concrete non-degenerate evaluations of $M(m)$ on
  $\mathbb{Z}/m\mathbb{Z}$ for $m \in \{4, 6, 8, 9, 12, 15, 24\}$.

## Source correspondence

Covers Section 4 (`lines 331–348`) of `main.tex`:
- Prime-factor value bound $m(p)$ (`lines 333–335`): `Nat.primeFactorValueBound`,
  `Nat.primeFactorValueBound_cast_rat`.
- Reduction to maximum over prime factors (`line 345`):
  `ZMod.maxNonPermValueSetCard_eq_sup_primeFactors`, `ZMod.maxNonPermValueSetCard_eq_sup_prod`.
- Composite-modulus classification `\label{thm:4.2}` (`lines 337–340`, proof on `lines 341–348`):
  `Nat.primeFactorValueBound_lt_of_lt`, `ZMod.maxNonPermValueSetCard_two_pow_mul_three`,
  `ZMod.maxNonPermValueSetCard_eq_primeFactorValueBound_max'`,
  `ZMod.maxNonPermValueSetCard_composite`, `ZMod.maxNonPermValueSetCard_composite_rat`,
  `ZMod.maxNonPermValueSetCard_prod_prime_pow`.
-/

@[expose] public section

open _root_.Polynomial

namespace Papers.arxiv_2310_20226

namespace Nat

open _root_.Nat

/-- The prime-factor value-set bound $m(p)$ associated to a natural number $m$ and a prime factor
$p$, equal to $(m / p)(p - 1)$ when $v_p(m) = 1$, $(m / p^2)(p^2 - p + 1)$ when $v_p(m) \ge 2$,
and $0$ otherwise. -/
def primeFactorValueBound (m p : ℕ) : ℕ :=
  if m.factorization p = 1 then (m / p) * (p - 1)
  else if 2 ≤ m.factorization p then (m / p ^ 2) * (p ^ 2 - p + 1)
  else 0

/-- Definitional unfolding of `Nat.primeFactorValueBound`. -/
theorem primeFactorValueBound_def (m p : ℕ) :
    primeFactorValueBound m p =
      if m.factorization p = 1 then (m / p) * (p - 1)
      else if 2 ≤ m.factorization p then (m / p ^ 2) * (p ^ 2 - p + 1)
      else 0 :=
  rfl

/-- Off the prime factors of `m`, `Nat.primeFactorValueBound m p` vanishes. -/
@[simp]
theorem primeFactorValueBound_of_notMem {m p : ℕ} (hp : p ∉ m.primeFactors) :
    primeFactorValueBound m p = 0 := by
  have h0 : m.factorization p = 0 := by
    rwa [← Finsupp.notMem_support_iff, support_factorization]
  simp [primeFactorValueBound_def, h0]

/-- Formula for `Nat.primeFactorValueBound m p` when `p` divides `m` to exact multiplicity `1`. -/
theorem primeFactorValueBound_of_factorization_eq_one {m p : ℕ} (hp : m.factorization p = 1) :
    primeFactorValueBound m p = (m / p) * (p - 1) := by
  simp [primeFactorValueBound_def, hp]

/-- Formula for `Nat.primeFactorValueBound m p` when `p ^ 2` divides `m`. -/
theorem primeFactorValueBound_of_two_le_factorization {m p : ℕ} (hp : 2 ≤ m.factorization p) :
    primeFactorValueBound m p = (m / p ^ 2) * (p ^ 2 - p + 1) := by
  have hne : m.factorization p ≠ 1 := by omega
  simp [primeFactorValueBound_def, hne, hp]

/-- For every prime factor `p` of `m`, `Nat.primeFactorValueBound m p` equals the complementary
part `m / p ^ m.factorization p` multiplied by the maximal non-permutation value-set size modulo
`p ^ m.factorization p`. -/
theorem primeFactorValueBound_eq_mul_div_prime_pow {m p : ℕ} (hp : p ∈ m.primeFactors) :
    primeFactorValueBound m p =
      (m / p ^ m.factorization p) * ZMod.maxNonPermValueSetCard (p ^ m.factorization p) := by
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hm0 : m ≠ 0 := (mem_primeFactors.mp hp).2.2
  have hr_pos : 1 ≤ m.factorization p :=
    hp_prime.factorization_pos_of_dvd hm0 (dvd_of_mem_primeFactors hp)
  rw [ZMod.maxNonPermValueSetCard_prime_pow hp_prime hr_pos]
  by_cases hr1 : m.factorization p = 1
  · simp only [hr1, ↓reduceIte, pow_one]
    exact primeFactorValueBound_of_factorization_eq_one hr1
  · have hr2 : 2 ≤ m.factorization p := by omega
    simp only [hr1, ↓reduceIte]
    rw [primeFactorValueBound_of_two_le_factorization hr2]
    have hdvd : p ^ m.factorization p ∣ m := ordProj_dvd m p
    have hpow_split : p ^ m.factorization p = p ^ (m.factorization p - 2) * p ^ 2 := by
      conv_lhs => rw [show m.factorization p = (m.factorization p - 2) + 2 by omega, pow_add]
    have hdiv_eq : m / p ^ 2 = (m / p ^ m.factorization p) * p ^ (m.factorization p - 2) := by
      calc m / p ^ 2
          = ((m / p ^ m.factorization p) * p ^ m.factorization p) / p ^ 2 := by
              rw [Nat.div_mul_cancel hdvd]
        _ = ((m / p ^ m.factorization p) * p ^ (m.factorization p - 2) * p ^ 2) / p ^ 2 := by
              rw [hpow_split, mul_assoc]
        _ = (m / p ^ m.factorization p) * p ^ (m.factorization p - 2) :=
              Nat.mul_div_cancel _ (pow_pos hp_prime.pos 2)
    rw [hdiv_eq, mul_assoc]

/-- Rational-number formula for `Nat.primeFactorValueBound m p` on prime factors `p` of `m`. -/
theorem primeFactorValueBound_cast_rat {m p : ℕ} (hp : p ∈ m.primeFactors) :
    (primeFactorValueBound m p : ℚ) =
      (m : ℚ) *
        if m.factorization p = 1 then (1 - 1 / (p : ℚ))
        else (1 - 1 / (p : ℚ) + 1 / (p : ℚ) ^ 2) := by
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hm0 : m ≠ 0 := (mem_primeFactors.mp hp).2.2
  have hp_dvd : p ∣ m := dvd_of_mem_primeFactors hp
  have hp_q_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hr_pos : 1 ≤ m.factorization p := hp_prime.factorization_pos_of_dvd hm0 hp_dvd
  by_cases hr1 : m.factorization p = 1
  · simp only [hr1, ↓reduceIte]
    rw [primeFactorValueBound_of_factorization_eq_one hr1, Nat.cast_mul,
      Nat.cast_div hp_dvd hp_q_ne, Nat.cast_sub hp_prime.one_le, Nat.cast_one]
    field_simp
  · have hr2 : 2 ≤ m.factorization p := by omega
    simp only [hr1, ↓reduceIte]
    rw [primeFactorValueBound_of_two_le_factorization hr2]
    have hp2_dvd : p ^ 2 ∣ m := (pow_dvd_pow p hr2).trans (ordProj_dvd m p)
    have hp2_q_ne : ((p ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 hp_prime.ne_zero)
    have hp_le_sq : p ≤ p ^ 2 := by nlinarith [hp_prime.two_le]
    rw [Nat.cast_mul, Nat.cast_div hp2_dvd hp2_q_ne, Nat.cast_add, Nat.cast_sub hp_le_sq,
      Nat.cast_pow, Nat.cast_one]
    field_simp

/-- Every prime factor `p` of `m` satisfies `Nat.primeFactorValueBound m p < m`. -/
theorem primeFactorValueBound_lt_self {m p : ℕ} (hp : p ∈ m.primeFactors) :
    primeFactorValueBound m p < m := by
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hm0 : m ≠ 0 := (mem_primeFactors.mp hp).2.2
  have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hp_two : (2 : ℚ) ≤ p := by exact_mod_cast hp_prime.two_le
  rw [← Nat.cast_lt (α := ℚ), primeFactorValueBound_cast_rat hp]
  have hlt1 :
      (if m.factorization p = 1 then (1 - 1 / (p : ℚ))
        else (1 - 1 / (p : ℚ) + 1 / (p : ℚ) ^ 2)) < 1 := by
    split_ifs
    · have hinv : (0 : ℚ) < 1 / (p : ℚ) := by positivity
      linarith
    · have hinv : 1 / (p : ℚ) ^ 2 < 1 / (p : ℚ) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  nlinarith

/-- Strict monotonicity of `Nat.primeFactorValueBound m` in prime factors `p' < p` of `m`,
except when `p' = 2`, `p = 3`, `2 ≤ m.factorization 2`, and `m.factorization 3 = 1`. -/
theorem primeFactorValueBound_lt_of_lt {m p' p : ℕ} (hp' : p' ∈ m.primeFactors)
    (hp : p ∈ m.primeFactors) (hlt : p' < p)
    (hne : ¬ (p' = 2 ∧ p = 3 ∧ 2 ≤ m.factorization 2 ∧ m.factorization 3 = 1)) :
    primeFactorValueBound m p' < primeFactorValueBound m p := by
  have hp'_prime : p'.Prime := prime_of_mem_primeFactors hp'
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hm0 : m ≠ 0 := (mem_primeFactors.mp hp).2.2
  have hr'_pos : 1 ≤ m.factorization p' :=
    hp'_prime.factorization_pos_of_dvd hm0 (dvd_of_mem_primeFactors hp')
  have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hp'_q_pos : (0 : ℚ) < p' := Nat.cast_pos.mpr hp'_prime.pos
  have hp_q_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hlt_q : (p' : ℚ) < p := Nat.cast_lt.mpr hlt
  rw [← Nat.cast_lt (α := ℚ), primeFactorValueBound_cast_rat hp', primeFactorValueBound_cast_rat hp]
  refine mul_lt_mul_of_pos_left ?_ hm_pos
  by_cases h1' : m.factorization p' = 1 <;> by_cases h1 : m.factorization p = 1
  · simp only [h1', h1, ↓reduceIte]
    have hinv : 1 / (p : ℚ) < 1 / (p' : ℚ) := by
      rw [div_lt_div_iff₀ hp_q_pos hp'_q_pos]
      linarith
    linarith
  · simp only [h1', h1, ↓reduceIte]
    have hinv : 1 / (p : ℚ) < 1 / (p' : ℚ) := by
      rw [div_lt_div_iff₀ hp_q_pos hp'_q_pos]
      linarith
    have hsq : (0 : ℚ) < 1 / (p : ℚ) ^ 2 := by positivity
    linarith
  · simp only [h1', h1, ↓reduceIte]
    have hr'2 : 2 ≤ m.factorization p' := by omega
    have hstep : (p' : ℚ) ^ 2 < (p : ℚ) * ((p' : ℚ) - 1) := by
      rcases hp'_prime.eq_two_or_odd with rfl | hp'_odd
      · have hp3 : p ≠ 3 := by
          rintro rfl
          exact hne ⟨rfl, rfl, hr'2, h1⟩
        have hp5 : 5 ≤ p := by
          have hp4 : p ≠ 4 := by
            rintro rfl
            exact absurd hp_prime (by decide)
          omega
        have hp5_q : (5 : ℚ) ≤ p := by exact_mod_cast hp5
        norm_num
        linarith
      · have hp'_two := hp'_prime.two_le
        have hp_ne2 : p ≠ 2 := by omega
        have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp_ne2
        have hp_ge : p' + 2 ≤ p := by omega
        have hp'_ge3 : (3 : ℚ) ≤ p' := by
          have : 3 ≤ p' := by omega
          exact_mod_cast this
        have hp_ge_q : (p' : ℚ) + 2 ≤ p := by exact_mod_cast hp_ge
        nlinarith
    rw [← sub_pos]
    have hident :
        (1 - 1 / (p : ℚ)) - (1 - 1 / (p' : ℚ) + 1 / (p' : ℚ) ^ 2) =
          ((p : ℚ) * ((p' : ℚ) - 1) - (p' : ℚ) ^ 2) / ((p : ℚ) * (p' : ℚ) ^ 2) := by
      field_simp
      ring
    rw [hident]
    have hnum : (0 : ℚ) < (p : ℚ) * ((p' : ℚ) - 1) - (p' : ℚ) ^ 2 := by linarith
    positivity
  · simp only [h1', h1, ↓reduceIte]
    have hp'_two : (2 : ℚ) ≤ p' := by exact_mod_cast hp'_prime.two_le
    have hp_three : (3 : ℚ) ≤ p := by
      have : 3 ≤ p := by
        have := hp'_prime.two_le
        omega
      exact_mod_cast this
    rw [← sub_pos]
    have hident :
        (1 - 1 / (p : ℚ) + 1 / (p : ℚ) ^ 2) - (1 - 1 / (p' : ℚ) + 1 / (p' : ℚ) ^ 2) =
          ((p : ℚ) - p') * (p * p' - (p + p')) / ((p : ℚ) ^ 2 * (p' : ℚ) ^ 2) := by
      field_simp
      ring
    rw [hident]
    have h1_pos : (0 : ℚ) < (p : ℚ) - p' := by linarith
    have h2_pos : (0 : ℚ) < (p : ℚ) * p' - (p + p') := by nlinarith
    positivity

end Nat

namespace ZMod

private lemma maxNonPermValueSetCard_eq_sup_of_coprime {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : ι → ℕ) (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) (hq : ∀ i, 2 ≤ q i) :
    maxNonPermValueSetCard (∏ i, q i) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ ((∏ j, q j) / q i) * maxNonPermValueSetCard (q i)) := by
  classical
  let M : ℕ := ∏ i, q i
  have hq_ne0 : ∀ i, q i ≠ 0 := fun i ↦ by have := hq i; omega
  have hM_ne0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq_ne0 i
  have hM_nz : NeZero M := ⟨hM_ne0⟩
  have hq_nz (i : ι) : NeZero (q i) := ⟨hq_ne0 i⟩
  have hM2 : 2 ≤ M := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hpos : 0 < ∏ j ∈ Finset.univ.erase i₀, q j :=
      Finset.prod_pos fun j _ ↦ by have := hq j; omega
    have hM_eq : M = q i₀ * ∏ j ∈ Finset.univ.erase i₀, q j :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)).symm
    calc 2 ≤ q i₀ := hq i₀
      _ ≤ q i₀ * ∏ j ∈ Finset.univ.erase i₀, q j := Nat.le_mul_of_pos_right _ hpos
      _ = M := hM_eq.symm
  refine le_antisymm ?_ ?_
  · refine maxNonPermValueSetCard_le_of_forall hM2 fun f hf ↦ ?_
    rw [Polynomial.isPermutation_zmod_prod_iff_of_coprime f q hcop hq_ne0, not_forall] at hf
    obtain ⟨i₀, hi₀⟩ := hf
    have hle_i₀ : Polynomial.valueSetCard f M ≤ (M / q i₀) * maxNonPermValueSetCard (q i₀) := by
      rw [Polynomial.valueSetCard_prod_of_coprime f q hcop hq_ne0,
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ Polynomial.valueSetCard f (q i)) (Finset.mem_univ i₀)]
      have hcard_i₀ : Polynomial.valueSetCard f (q i₀) ≤ maxNonPermValueSetCard (q i₀) :=
        valueSetCard_le_maxNonPermValueSetCard hi₀
      have hprod_le :
          ∏ i ∈ Finset.univ.erase i₀, Polynomial.valueSetCard f (q i) ≤
            ∏ i ∈ Finset.univ.erase i₀, q i :=
        Finset.prod_le_prod fun i _ ↦ Polynomial.valueSetCard_le f (q i)
      have hdiv_eq : ∏ i ∈ Finset.univ.erase i₀, q i = M / q i₀ := by
        have hM_eq : M = q i₀ * ∏ i ∈ Finset.univ.erase i₀, q i :=
          (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)).symm
        rw [hM_eq, Nat.mul_div_cancel_left _ (by have := hq i₀; omega)]
      calc Polynomial.valueSetCard f (q i₀) *
              ∏ i ∈ Finset.univ.erase i₀, Polynomial.valueSetCard f (q i)
          ≤ maxNonPermValueSetCard (q i₀) * ∏ i ∈ Finset.univ.erase i₀, q i :=
            Nat.mul_le_mul hcard_i₀ hprod_le
        _ = (M / q i₀) * maxNonPermValueSetCard (q i₀) := by rw [hdiv_eq, mul_comm]
    exact hle_i₀.trans (Finset.le_sup' (fun i ↦ (M / q i) * maxNonPermValueSetCard (q i))
      (Finset.mem_univ i₀))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i₀ _ ↦ ?_
    obtain ⟨fp, _, hfp_card⟩ := maxNonPermValueSetCard_mem (hq i₀)
    let fFam : ι → ℤ[X] := fun i ↦ if i = i₀ then fp else Polynomial.X
    obtain ⟨f, hf_card⟩ := Polynomial.exists_valueSetCard_eq_prod_of_coprime q hcop hq_ne0 fFam
    have hf_prod :
        Polynomial.valueSetCard f M = (M / q i₀) * maxNonPermValueSetCard (q i₀) := by
      rw [hf_card, ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ Polynomial.valueSetCard (fFam i) (q i)) (Finset.mem_univ i₀)]
      have hfam_i₀ :
          Polynomial.valueSetCard (fFam i₀) (q i₀) = maxNonPermValueSetCard (q i₀) := by
        simp [fFam, hfp_card]
      have hfam_erase :
          ∏ i ∈ Finset.univ.erase i₀, Polynomial.valueSetCard (fFam i) (q i) =
            ∏ i ∈ Finset.univ.erase i₀, q i := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hX : (Polynomial.X.map (Int.castRingHom (ZMod (q i)))).IsPermutation := by
          rw [Polynomial.map_X]
          exact Polynomial.isPermutation_X
        simpa [fFam, hne] using
          (Polynomial.isPermutation_map_zmod_iff_valueSetCard_eq Polynomial.X (q i)).mp hX
      have hdiv_eq : ∏ i ∈ Finset.univ.erase i₀, q i = M / q i₀ := by
        have hM_eq : M = q i₀ * ∏ i ∈ Finset.univ.erase i₀, q i :=
          (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)).symm
        rw [hM_eq, Nat.mul_div_cancel_left _ (by have := hq i₀; omega)]
      rw [hfam_i₀, hfam_erase, hdiv_eq, mul_comm]
    have hf_lt : Polynomial.valueSetCard f M < M := by
      have hlt_i₀ : maxNonPermValueSetCard (q i₀) < q i₀ := maxNonPermValueSetCard_lt (hq i₀)
      have hdiv_pos : 0 < M / q i₀ := by
        have hM_eq : M = q i₀ * ∏ i ∈ Finset.univ.erase i₀, q i :=
          (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)).symm
        rw [hM_eq, Nat.mul_div_cancel_left _ (by have := hq i₀; omega)]
        exact Finset.prod_pos fun j _ ↦ by have := hq j; omega
      have hM_mul : (M / q i₀) * q i₀ = M := by
        have hM_eq : M = q i₀ * ∏ i ∈ Finset.univ.erase i₀, q i :=
          (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i₀)).symm
        rw [hM_eq, Nat.mul_div_cancel_left _ (by have := hq i₀; omega), mul_comm]
      calc Polynomial.valueSetCard f M
          = (M / q i₀) * maxNonPermValueSetCard (q i₀) := hf_prod
        _ < (M / q i₀) * q i₀ := (Nat.mul_lt_mul_left hdiv_pos).mpr hlt_i₀
        _ = M := hM_mul
    have hf_not : ¬ (f.map (Int.castRingHom (ZMod M))).IsPermutation := by
      rw [Polynomial.isPermutation_map_zmod_iff_valueSetCard_eq f M]
      exact hf_lt.ne
    exact le_maxNonPermValueSetCard hf_not hf_prod.ge

/-- For every `m ≥ 2`, `ZMod.maxNonPermValueSetCard m` equals the maximum of
`Nat.primeFactorValueBound m p` over `p ∈ m.primeFactors`. -/
theorem maxNonPermValueSetCard_eq_sup_primeFactors {m : ℕ} (hm : 2 ≤ m) :
    maxNonPermValueSetCard m =
      m.primeFactors.sup' (Nat.nonempty_primeFactors.mpr (by omega))
        (Nat.primeFactorValueBound m) := by
  have hm0 : m ≠ 0 := by omega
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have : Nonempty m.primeFactors := hne.to_subtype
  let q : m.primeFactors → ℕ := fun p ↦ (p : ℕ) ^ m.factorization p
  have hcop : Pairwise (fun p₁ p₂ : m.primeFactors ↦ (q p₁).Coprime (q p₂)) := by
    intro p₁ p₂ hne_p
    have h1 : (p₁ : ℕ).Prime := Nat.prime_of_mem_primeFactors p₁.2
    have h2 : (p₂ : ℕ).Prime := Nat.prime_of_mem_primeFactors p₂.2
    have hne_nat : (p₁ : ℕ) ≠ p₂ := fun h ↦ hne_p (Subtype.ext h)
    exact ((Nat.coprime_primes h1 h2).mpr hne_nat).pow _ _
  have hq : ∀ p : m.primeFactors, 2 ≤ q p := by
    intro p
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have hr : 1 ≤ m.factorization p :=
      hp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors p.2)
    exact hp.two_le.trans (Nat.le_self_pow (by omega) _)
  have hprod_eq : ∏ p : m.primeFactors, q p = m := by
    rw [Finset.prod_coe_sort m.primeFactors (fun p ↦ p ^ m.factorization p)]
    exact (Nat.prod_primeFactors_pow_factorization hm0).symm
  have hsup := maxNonPermValueSetCard_eq_sup_of_coprime q hcop hq
  rw [hprod_eq] at hsup
  rw [hsup]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    rw [← Nat.primeFactorValueBound_eq_mul_div_prime_pow p.2]
    exact Finset.le_sup' (Nat.primeFactorValueBound m) p.2
  · refine Finset.sup'_le hne _ fun p hp ↦ ?_
    have hle := Finset.le_sup'
      (fun r : m.primeFactors ↦ (m / q r) * maxNonPermValueSetCard (q r))
      (Finset.mem_univ ⟨p, hp⟩)
    rwa [← Nat.primeFactorValueBound_eq_mul_div_prime_pow hp] at hle

/-- For a product `∏ i, p i ^ r i` of powers of pairwise distinct primes with exponents `1 ≤ r i`,
`ZMod.maxNonPermValueSetCard` equals the maximum of `Nat.primeFactorValueBound (∏ j, p j ^ r j)`
over `p i`. -/
theorem maxNonPermValueSetCard_eq_sup_prod {ι : Type*} [Fintype ι] [Nonempty ι] (p r : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) (hr : ∀ i, 1 ≤ r i) :
    maxNonPermValueSetCard (∏ i, p i ^ r i) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ Nat.primeFactorValueBound (∏ j, p j ^ r j) (p i)) := by
  let q : ι → ℕ := fun i ↦ p i ^ r i
  let M : ℕ := ∏ i, q i
  have hcop : Pairwise (fun i j ↦ (q i).Coprime (q j)) := fun i j hij ↦
    ((Nat.coprime_primes (hp i) (hp j)).mpr (hpinj.ne hij)).pow _ _
  have hq : ∀ i, 2 ≤ q i := fun i ↦
    (hp i).two_le.trans (Nat.le_self_pow (by have := hr i; omega) _)
  have hM_ne0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by have := hq i; omega
  have hfac : ∀ i, M.factorization (p i) = r i := by
    intro i
    rw [Nat.factorization_prod_apply (fun j _ ↦ by have := hq j; omega)]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact Nat.factorization_pow_self (hp i)
    · intro j _ hji
      have hne : p j ≠ p i := hpinj.ne hji
      rw [(hp j).factorization_pow, Finsupp.single_eq_of_ne hne.symm]
  have hmem : ∀ i, p i ∈ M.primeFactors := by
    intro i
    exact Nat.mem_primeFactors.mpr
      ⟨hp i, dvd_trans (dvd_pow_self _ (by have := hr i; omega))
        (Finset.dvd_prod_of_mem q (Finset.mem_univ i)), hM_ne0⟩
  rw [maxNonPermValueSetCard_eq_sup_of_coprime q hcop hq]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  have hbound := Nat.primeFactorValueBound_eq_mul_div_prime_pow (hmem i)
  rw [hfac i] at hbound
  exact hbound.symm

private lemma primeFactors_two_pow_mul_three {r : ℕ} (hr : 1 ≤ r) :
    (2 ^ r * 3).primeFactors = {2, 3} := by
  rw [Nat.primeFactors_mul (pow_ne_zero r (by decide)) (by decide),
    Nat.primeFactors_pow 2 (by omega), Nat.Prime.primeFactors Nat.prime_two,
    Nat.Prime.primeFactors Nat.prime_three]
  rfl

private lemma factorization_two_pow_mul_three_two {r : ℕ} :
    (2 ^ r * 3).factorization 2 = r := by
  rw [Nat.factorization_mul (pow_ne_zero r (by decide)) (by decide), Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization Nat.prime_three]
  simp

private lemma factorization_two_pow_mul_three_three {r : ℕ} :
    (2 ^ r * 3).factorization 3 = 1 := by
  rw [Nat.factorization_mul (pow_ne_zero r (by decide)) (by decide), Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization Nat.prime_three]
  simp

/-- For `r ≥ 2`, `ZMod.maxNonPermValueSetCard (2 ^ r * 3) = 2 ^ (r - 2) * 3 ^ 2`. -/
theorem maxNonPermValueSetCard_two_pow_mul_three {r : ℕ} (hr : 2 ≤ r) :
    maxNonPermValueSetCard (2 ^ r * 3) = 2 ^ (r - 2) * 3 ^ 2 := by
  have hm2 : 2 ≤ 2 ^ r * 3 := by
    have : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
    omega
  rw [maxNonPermValueSetCard_eq_sup_primeFactors hm2]
  have hpf : (2 ^ r * 3).primeFactors = {2, 3} := primeFactors_two_pow_mul_three (by omega)
  have h2 : Nat.primeFactorValueBound (2 ^ r * 3) 2 = 2 ^ (r - 2) * 3 ^ 2 := by
    rw [Nat.primeFactorValueBound_of_two_le_factorization
      (by rw [factorization_two_pow_mul_three_two]; exact hr)]
    have hsplit : 2 ^ r * 3 = (2 ^ (r - 2) * 3) * 2 ^ 2 := by
      conv_lhs => rw [show r = (r - 2) + 2 by omega, pow_add]
      ring
    rw [hsplit, Nat.mul_div_cancel _ (by decide)]
    norm_num
    ring
  have h3 : Nat.primeFactorValueBound (2 ^ r * 3) 3 = 2 ^ (r - 2) * 8 := by
    rw [Nat.primeFactorValueBound_of_factorization_eq_one factorization_two_pow_mul_three_three,
      Nat.mul_div_cancel _ (by decide)]
    conv_lhs => rw [show r = (r - 2) + 2 by omega, pow_add]
    ring
  have hle : Nat.primeFactorValueBound (2 ^ r * 3) 3 ≤
      Nat.primeFactorValueBound (2 ^ r * 3) 2 := by
    rw [h2, h3]
    exact Nat.mul_le_mul_left _ (by decide)
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun p hp ↦ ?_
    rw [hpf] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h2.le
    · exact hle.trans h2.le
  · have hmem : 2 ∈ (2 ^ r * 3).primeFactors := by rw [hpf]; simp
    exact h2.symm.le.trans (Finset.le_sup' (Nat.primeFactorValueBound (2 ^ r * 3)) hmem)

private lemma eq_two_pow_mul_three_of_prime_le_three {m : ℕ} (hm : 2 ≤ m)
    (h2 : 2 ∈ m.primeFactors) (h3 : 3 ∈ m.primeFactors) (h2r : 2 ≤ m.factorization 2)
    (h31 : m.factorization 3 = 1) (hle : ∀ q ∈ m.primeFactors, q ≤ 3) :
    ∃ r ≥ 2, m = 2 ^ r * 3 := by
  refine ⟨m.factorization 2, h2r, ?_⟩
  have hm0 : m ≠ 0 := by omega
  have hpf : m.primeFactors = {2, 3} := by
    ext q
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hq ↦ ?_, ?_⟩
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hq3 := hle q hq
      have hq2 := hqp.two_le
      omega
    · rintro (rfl | rfl) <;> assumption
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm0, hpf]
  rw [Finset.prod_pair (by decide), h31, pow_one]

/-- Away from the exceptional family `m = 2 ^ r * 3` (`r ≥ 2`), `ZMod.maxNonPermValueSetCard m`
equals `Nat.primeFactorValueBound m p`, where `p` is the largest prime factor of `m`. -/
theorem maxNonPermValueSetCard_eq_primeFactorValueBound_max' {m : ℕ} (hm : 2 ≤ m)
    (hnot : ¬ ∃ r ≥ 2, m = 2 ^ r * 3) :
    maxNonPermValueSetCard m =
      Nat.primeFactorValueBound m
        (m.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega))) := by
  let hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  let pmax : ℕ := m.primeFactors.max' hne
  have hpmax : pmax ∈ m.primeFactors := Finset.max'_mem _ hne
  rw [maxNonPermValueSetCard_eq_sup_primeFactors hm]
  refine le_antisymm ?_ (Finset.le_sup' (Nat.primeFactorValueBound m) hpmax)
  refine Finset.sup'_le hne _ fun p hp ↦ ?_
  rcases eq_or_lt_of_le (Finset.le_max' m.primeFactors p hp) with hpeq | hplt
  · exact hpeq ▸ le_rfl
  · refine (Nat.primeFactorValueBound_lt_of_lt hp hpmax hplt ?_).le
    rintro ⟨rfl, hp3, h2r, h31⟩
    exact hnot (eq_two_pow_mul_three_of_prime_le_three hm hp (hp3 ▸ hpmax) h2r h31
      fun q hq ↦ hp3 ▸ Finset.le_max' m.primeFactors q hq)

/-- Complete composite-modulus classification of `ZMod.maxNonPermValueSetCard m` for every
`m ≥ 2`: it equals `Nat.primeFactorValueBound m pmax` at the maximal prime factor `pmax` of `m`,
except when `m = 2 ^ r * 3` with `r ≥ 2`, where it equals `2 ^ (r - 2) * 3 ^ 2`. -/
theorem maxNonPermValueSetCard_composite {m : ℕ} (hm : 2 ≤ m) :
    maxNonPermValueSetCard m =
      if m = 2 ^ m.factorization 2 * 3 ∧ 2 ≤ m.factorization 2 then
        2 ^ (m.factorization 2 - 2) * 3 ^ 2
      else
        Nat.primeFactorValueBound m
          (m.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega))) := by
  split_ifs with hcond
  · conv_lhs => rw [hcond.1]
    exact maxNonPermValueSetCard_two_pow_mul_three hcond.2
  · have hnot : ¬ ∃ r ≥ 2, m = 2 ^ r * 3 := by
      rintro ⟨r, hr, rfl⟩
      rw [factorization_two_pow_mul_three_two] at hcond
      exact hcond ⟨rfl, hr⟩
    exact maxNonPermValueSetCard_eq_primeFactorValueBound_max' hm hnot

/-- Rational-number form of the composite-modulus classification of `ZMod.maxNonPermValueSetCard m`
for every `m ≥ 2`. -/
theorem maxNonPermValueSetCard_composite_rat {m : ℕ} (hm : 2 ≤ m) :
    (maxNonPermValueSetCard m : ℚ) =
      if m = 2 ^ m.factorization 2 * 3 ∧ 2 ≤ m.factorization 2 then
        (2 : ℚ) ^ (m.factorization 2 - 2) * 3 ^ 2
      else
        (m : ℚ) *
          if m.factorization
              (m.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega))) = 1 then
            1 - 1 / (m.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) : ℚ)
          else
            1 - 1 / (m.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) : ℚ) +
              1 / (m.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) : ℚ) ^ 2 := by
  have hpmax : m.primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) ∈ m.primeFactors :=
    Finset.max'_mem _ _
  rw [maxNonPermValueSetCard_composite hm]
  by_cases hcond : m = 2 ^ m.factorization 2 * 3 ∧ 2 ≤ m.factorization 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    push_cast
    rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
    exact Nat.primeFactorValueBound_cast_rat hpmax

/-- Explicit prime-power product form of the composite-modulus classification of
`ZMod.maxNonPermValueSetCard` for `m = ∏ i, p i ^ r i` with pairwise distinct primes `p i` and
exponents `1 ≤ r i`. -/
theorem maxNonPermValueSetCard_prod_prime_pow {ι : Type*} [Fintype ι] [Nonempty ι] (p r : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hpinj : Function.Injective p) (hr : ∀ i, 1 ≤ r i) :
    maxNonPermValueSetCard (∏ i, p i ^ r i) =
      if (∏ i, p i ^ r i) = 2 ^ (∏ i, p i ^ r i).factorization 2 * 3 ∧
          2 ≤ (∏ i, p i ^ r i).factorization 2 then
        2 ^ ((∏ i, p i ^ r i).factorization 2 - 2) * 3 ^ 2
      else
        Nat.primeFactorValueBound (∏ i, p i ^ r i)
          ((Finset.univ.image p).max' (Finset.univ_nonempty.image p)) := by
  classical
  let m : ℕ := ∏ i, p i ^ r i
  let pmax : ℕ := (Finset.univ.image p).max' (Finset.univ_nonempty.image p)
  have hm_ne0 : m ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp i).ne_zero
  have hm2 : 2 ≤ m := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hpos : 0 < ∏ j ∈ Finset.univ.erase i₀, p j ^ r j :=
      Finset.prod_pos fun j _ ↦ pow_pos (hp j).pos _
    have hm_eq : m = p i₀ ^ r i₀ * ∏ j ∈ Finset.univ.erase i₀, p j ^ r j :=
      (Finset.mul_prod_erase Finset.univ (fun i ↦ p i ^ r i) (Finset.mem_univ i₀)).symm
    calc 2 ≤ p i₀ := (hp i₀).two_le
      _ ≤ p i₀ ^ r i₀ := Nat.le_self_pow (by have := hr i₀; omega) _
      _ ≤ p i₀ ^ r i₀ * ∏ j ∈ Finset.univ.erase i₀, p j ^ r j := Nat.le_mul_of_pos_right _ hpos
      _ = m := hm_eq.symm
  have hm_pf : m.primeFactors = Finset.univ.image p := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hq ↦ ?_, ?_⟩
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hdvd := Nat.dvd_of_mem_primeFactors hq
      obtain ⟨i, _, hi⟩ := (_root_.Prime.dvd_finsetProd_iff hqp.prime _).mp hdvd
      exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hqp (hp i)).mp (hqp.dvd_of_dvd_pow hi)).symm⟩
    · rintro ⟨i, rfl⟩
      exact Nat.mem_primeFactors.mpr
        ⟨hp i, dvd_trans (dvd_pow_self _ (by have := hr i; omega))
          (Finset.dvd_prod_of_mem (fun j ↦ p j ^ r j) (Finset.mem_univ i)), hm_ne0⟩
  split_ifs with hcond
  · conv_lhs => rw [hcond.1]
    exact maxNonPermValueSetCard_two_pow_mul_three hcond.2
  · rw [maxNonPermValueSetCard_eq_sup_prod p r hp hpinj hr]
    have hpmax_mem : pmax ∈ Finset.univ.image p := Finset.max'_mem _ _
    obtain ⟨iMax, hiMax⟩ := Finset.mem_image.mp hpmax_mem
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      have hi_mem : p i ∈ Finset.univ.image p := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rcases eq_or_lt_of_le (Finset.le_max' (Finset.univ.image p) (p i) hi_mem) with hpeq | hplt
      · exact hpeq ▸ le_rfl
      · have hpi_pf : p i ∈ m.primeFactors := hm_pf ▸ hi_mem
        have hpmax_pf : pmax ∈ m.primeFactors := hm_pf ▸ hpmax_mem
        refine (Nat.primeFactorValueBound_lt_of_lt hpi_pf hpmax_pf hplt ?_).le
        rintro ⟨hp2, hp3, h2r, h31⟩
        have hlex : ∀ q ∈ m.primeFactors, q ≤ 3 := by
          intro q hq
          rw [hm_pf] at hq
          exact hp3 ▸ Finset.le_max' (Finset.univ.image p) q hq
        obtain ⟨r₂, hr₂, hm_eq⟩ := eq_two_pow_mul_three_of_prime_le_three hm2
          (hp2 ▸ hpi_pf) (hp3 ▸ hpmax_pf) h2r h31 hlex
        have hm_eq' : (∏ i, p i ^ r i) = 2 ^ r₂ * 3 := hm_eq
        rw [hm_eq', factorization_two_pow_mul_three_two] at hcond
        exact hcond ⟨rfl, hr₂⟩
    · change Nat.primeFactorValueBound m pmax ≤ _
      rw [← hiMax.2]
      exact Finset.le_sup' (fun i ↦ Nat.primeFactorValueBound m (p i)) (Finset.mem_univ iMax)

/-- Non-degenerate prime-power witness on `ZMod 4`: `M(4) = 3`. -/
theorem maxNonPermValueSetCard_four : maxNonPermValueSetCard 4 = 3 := by
  simpa using maxNonPermValueSetCard_prime_pow (p := 2) (r := 2) Nat.prime_two (by decide)

private lemma maxNonPermValueSetCard_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) : maxNonPermValueSetCard (p * q) = p * (q - 1) := by
  have hm2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have hm0 : p * q ≠ 0 := by omega
  have hpf : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    rfl
  have hq_mem : q ∈ (p * q).primeFactors := by rw [hpf]; simp
  have hq_max : (p * q).primeFactors.max' (Nat.nonempty_primeFactors.mpr (by omega)) = q := by
    refine le_antisymm ?_ (Finset.le_max' _ q hq_mem)
    refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rw [hpf] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega
  have hnot : ¬ ∃ r ≥ 2, p * q = 2 ^ r * 3 := by
    rintro ⟨r, hr, h⟩
    have h4 : 4 ∣ p * q := by
      rw [h]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hr) 3
    have h4' : 2 ^ 2 ∣ p * q := by simpa using h4
    have hle : 2 ≤ (p * q).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp h4'
    have hfac2 : (p * q).factorization 2 ≤ 1 := by
      rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.coe_add, Pi.add_apply,
        hp.factorization, hq.factorization]
      simp only [Finsupp.single_apply]
      have hne : p ≠ q := hlt.ne
      split_ifs <;> omega
    omega
  rw [maxNonPermValueSetCard_eq_primeFactorValueBound_max' hm2 hnot, hq_max]
  have hq_fac : (p * q).factorization q = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.coe_add, Pi.add_apply,
      hp.factorization, hq.factorization]
    simp [hlt.ne]
  rw [Nat.primeFactorValueBound_of_factorization_eq_one hq_fac, Nat.mul_div_cancel _ hq.pos]

/-- Non-degenerate squarefree composite witness on `ZMod 6`: `M(6) = 4`. -/
theorem maxNonPermValueSetCard_six : maxNonPermValueSetCard 6 = 4 := by
  simpa using maxNonPermValueSetCard_prime_mul_prime Nat.prime_two Nat.prime_three (by decide)

/-- Non-degenerate prime-power witness on `ZMod 8`: `M(8) = 6`. -/
theorem maxNonPermValueSetCard_eight : maxNonPermValueSetCard 8 = 6 := by
  simpa using maxNonPermValueSetCard_prime_pow (p := 2) (r := 3) Nat.prime_two (by decide)

/-- Non-degenerate odd prime-power witness on `ZMod 9`: `M(9) = 7`. -/
theorem maxNonPermValueSetCard_nine : maxNonPermValueSetCard 9 = 7 := by
  simpa using maxNonPermValueSetCard_prime_pow (p := 3) (r := 2) Nat.prime_three (by decide)

/-- Non-degenerate exceptional composite witness on `ZMod 12` (`12 = 2 ^ 2 * 3`): `M(12) = 9`. -/
theorem maxNonPermValueSetCard_twelve : maxNonPermValueSetCard 12 = 9 := by
  simpa using maxNonPermValueSetCard_two_pow_mul_three (r := 2) (by decide)

/-- Non-degenerate odd composite witness on `ZMod 15`: `M(15) = 12`. -/
theorem maxNonPermValueSetCard_fifteen : maxNonPermValueSetCard 15 = 12 := by
  simpa using
    maxNonPermValueSetCard_prime_mul_prime (q := 5) Nat.prime_three (by decide) (by decide)

/-- Non-degenerate exceptional composite witness on `ZMod 24` (`24 = 2 ^ 3 * 3`):
`M(24) = 18`. -/
theorem maxNonPermValueSetCard_twentyFour : maxNonPermValueSetCard 24 = 18 := by
  simpa using maxNonPermValueSetCard_two_pow_mul_three (r := 3) (by decide)

end ZMod

end Papers.arxiv_2310_20226
