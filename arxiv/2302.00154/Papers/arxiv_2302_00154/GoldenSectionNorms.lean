module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armengol Gasull, Florian Luca, Juan L.
   Varona, "Three essays on Machin's type formulas", arXiv:2302.00154 (v2),
   https://arxiv.org/abs/2302.00154, DOI: https://doi.org/10.1016/j.indag.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.NumberTheory.LehmerSequence.CarmichaelFibonacci
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# Biquadratic Golden-Section Norms, Prime Ideals, and Single-Term Irrationality

This module formalizes the algebraic number-theoretic reduction in Section 4 (`\label{sec:phi}`)
of Gasull, Luca, and Varona, *Three essays on Machin's type formulas* (`arXiv:2302.00154v2`),
under standard Lean axioms. Working in $\mathbb{Z}[i][\phi]$ (`BiquadInt`) inside
$\mathbb{K} = \mathbb{Q}(i, \sqrt{5})$, where $\phi = (1 + \sqrt{5}) / 2$ (`Real.goldenRatio`),
we compute $N_{\mathbb{K}/\mathbb{Q}}(1 + i \phi^k) = 5 F_k^2$ (odd $k$) or $L_k^2$ (even $k$)
(`fibBiquadNorm`), apply Carmichael's primitive divisor theorem to separate odd prime factors for
$1 \le \ell < \kappa$ with $\kappa \ge 13$, construct maximal ideals separating $1 + i \phi^k$
from $1 - i \phi^k$ above odd prime factors of `fibBiquadNorm k`, prove irrationality of
$\arctan(\phi^k) / \pi$ for $k \ne 0$, and show that equal sets of odd prime divisors across
$1 \le \ell < \kappa$ occur exclusively at $(3, 1)$, $(5, 1)$, $(5, 3)$, and $(6, 2)$.

## Main declarations

* `fibBiquadNorm`, `fibBiquadNorm_def`, `fibBiquadNorm_of_odd`, `fibBiquadNorm_of_even`,
  `fibBiquadNorm_pos`, `exists_odd_prime_dvd_fibBiquadNorm`, `fibBiquadNorm_ne_two_pow`,
  `exists_prime_gt_five_dvd_fibBiquadNorm_not_dvd`, `forall_odd_prime_dvd_fibBiquadNorm_iff`.
* `GaussInt`, `BiquadInt`, `biquadI`, `biquadPhi`, `biquadPsi`, `biquadNorm`,
  `biquadNorm_one_add_biquadI_mul_pow`, `biquadNorm_one_sub_biquadI_mul_pow`,
  `exists_maximal_ideal_biquadInt_of_odd_prime_dvd`,
  `prime_dvd_fibBiquadNorm_of_biquadInt_pow_eq`.
* `one_add_I_mul_goldenRatio_zpow_four_mul_eq`, `exists_biquadInt_pow_eq_of_rat_arctan_combo`,
  `arctan_goldenRatio_zpow_add_neg`, `goldenRatio_zpow_ne_rat_mul_pi`,
  `arctan_goldenRatio_zpow_ne_rat_mul_pi`, `irrational_arctan_goldenRatio_zpow_div_pi`,
  `odd_prime_dvd_fibBiquadNorm_iff_of_rat_combo`, `eq_small_pair_of_rat_arctan_combo`.

## Source correspondence

`Machin-three-issues-final.tex` (`arXiv:2302.00154v2`, Section 4
`\label{sec:phi}`):
* Reciprocal identity $\arctan(x) + \arctan(1/x) = \pi / 2$ at $\phi^k$:
  `arctan_goldenRatio_zpow_add_neg`.
* Multiplicative formula `\label{eq:phiuv}`: `one_add_I_mul_goldenRatio_zpow_four_mul_eq`,
  `exists_biquadInt_pow_eq_of_rat_arctan_combo`.
* Biquadratic norm, non-power-of-$2$ property, and prime-ideal separation: `fibBiquadNorm`,
  `biquadNorm_one_add_biquadI_mul_pow`, `fibBiquadNorm_ne_two_pow`,
  `exists_maximal_ideal_biquadInt_of_odd_prime_dvd`, `irrational_arctan_goldenRatio_zpow_div_pi`.
* Primitive Divisor Theorem bound $\kappa \le 12$ and odd-prime-factor equality criterion:
  `exists_prime_gt_five_dvd_fibBiquadNorm_not_dvd`, `forall_odd_prime_dvd_fibBiquadNorm_iff`,
  `odd_prime_dvd_fibBiquadNorm_iff_of_rat_combo`, `eq_small_pair_of_rat_arctan_combo`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00154

open Real
open scoped goldenRatio

/-! ### Biquadratic norm sequence and Carmichael primitive-divisor separation -/

/-- The norm sequence $M(m) = N_{\mathbb{Q}(i, \sqrt{5})/\mathbb{Q}}(1 + i \phi^m)$, equal to
$5 F_m^2$ when $m$ is odd and $L_m^2$ when $m$ is even, where $F_m = \mathrm{Nat.fib}\, m$ and
$L_m = \mathrm{Nat.lucas}\, m$. -/
def fibBiquadNorm (m : ℕ) : ℕ :=
  if Odd m then 5 * (Nat.fib m) ^ 2 else (Nat.lucas m) ^ 2

/-- Definitional unfolding of `fibBiquadNorm`. -/
theorem fibBiquadNorm_def (m : ℕ) :
    fibBiquadNorm m = if Odd m then 5 * (Nat.fib m) ^ 2 else (Nat.lucas m) ^ 2 := rfl

@[simp, grind =]
theorem fibBiquadNorm_of_odd {m : ℕ} (hm : Odd m) : fibBiquadNorm m = 5 * (Nat.fib m) ^ 2 := by
  simp [fibBiquadNorm, hm]

@[simp, grind =]
theorem fibBiquadNorm_of_even {m : ℕ} (hm : Even m) : fibBiquadNorm m = (Nat.lucas m) ^ 2 := by
  simp [fibBiquadNorm, Nat.not_odd_iff_even.mpr hm]

/-- At `m = 0`, `fibBiquadNorm 0 = 4`. -/
@[grind =]
theorem fibBiquadNorm_zero : fibBiquadNorm 0 = 4 := by simp

/-- At `m = 1`, `fibBiquadNorm 1 = 5`. -/
@[grind =]
theorem fibBiquadNorm_one : fibBiquadNorm 1 = 5 := by simp

/-- For every `m : ℕ`, the biquadratic norm `fibBiquadNorm m` is strictly positive. -/
theorem fibBiquadNorm_pos (m : ℕ) : 0 < fibBiquadNorm m := by
  rcases Nat.even_or_odd m with hm | ⟨k, rfl⟩
  · rw [fibBiquadNorm_of_even hm]; exact pow_pos (Nat.lucas_pos m) 2
  · rw [fibBiquadNorm_of_odd ⟨k, rfl⟩]
    exact Nat.mul_pos (by decide) (pow_pos (Nat.fib_pos.mpr (by omega)) 2)

private lemma prime_dvd_fib_iff_lehmerRank_dvd {p : ℕ} (hp : p.Prime) (m : ℕ) :
    p ∣ Nat.fib m ↔ lehmerRank 1 (-1) p ∣ m := by
  have hpQ : ¬ (p : ℤ) ∣ (-1 : ℤ) := fun h ↦
    hp.not_dvd_one (Int.natCast_dvd_natCast.mp (dvd_neg.mp h))
  rw [← Int.natCast_dvd_natCast, ← Nat.lucasSeqInt_one_neg_one,
    IsLucasPair.dvd_lucasSeqInt_iff fibLehmerZeta fibLehmerEta hp hpQ m,
    Nat.lucasRank_one_neg_one]

/-- Carmichael primitive-divisor separation for `fibBiquadNorm`: whenever `1 ≤ ℓ`, `ℓ < κ`, and
`13 ≤ κ`, there exists a prime `p > 5` dividing `fibBiquadNorm κ` that does not divide
`fibBiquadNorm ℓ`. -/
theorem exists_prime_gt_five_dvd_fibBiquadNorm_not_dvd {ℓ κ : ℕ}
    (hℓ : 1 ≤ ℓ) (hlt : ℓ < κ) (hκ : 13 ≤ κ) :
    ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p ∣ fibBiquadNorm κ ∧ ¬ p ∣ fibBiquadNorm ℓ := by
  rcases Nat.even_or_odd κ with hκ_even | hκ_odd
  · obtain ⟨p, hp, hp5, hr, hdvd, hmin⟩ :=
      Nat.exists_odd_prime_dvd_lucas_of_seven_le (n := κ) (by omega)
    refine ⟨p, hp, hp5, fibBiquadNorm_of_even hκ_even ▸ dvd_pow hdvd two_ne_zero, fun hdvd_ℓ ↦ ?_⟩
    rcases Nat.even_or_odd ℓ with hℓ_even | hℓ_odd
    · rw [fibBiquadNorm_of_even hℓ_even] at hdvd_ℓ
      exact hmin ℓ hlt (hp.dvd_of_dvd_pow hdvd_ℓ)
    · rw [fibBiquadNorm_of_odd hℓ_odd] at hdvd_ℓ
      have hp_not5 : ¬ p ∣ 5 := fun h5 ↦ by have := Nat.le_of_dvd (by decide) h5; omega
      have hp_fib : p ∣ Nat.fib ℓ :=
        hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hdvd_ℓ).resolve_left hp_not5)
      have hle : 2 * κ ≤ ℓ := Nat.le_of_dvd (by omega)
        (hr ▸ (prime_dvd_fib_iff_lehmerRank_dvd hp ℓ).mp hp_fib)
      omega
  · obtain ⟨p, hprim, hp5, hr⟩ := Nat.exists_isLucasPrimitiveDivisor_fib_of_thirteen_le hκ
    have hp : p.Prime := hprim.1
    have hp_fib_κ : p ∣ Nat.fib κ := (prime_dvd_fib_iff_lehmerRank_dvd hp κ).mpr (hr ▸ dvd_rfl)
    refine ⟨p, hp, hp5,
      fibBiquadNorm_of_odd hκ_odd ▸ dvd_mul_of_dvd_right (dvd_pow hp_fib_κ two_ne_zero) 5,
      fun hdvd_ℓ ↦ ?_⟩
    rcases Nat.even_or_odd ℓ with hℓ_even | hℓ_odd
    · rw [fibBiquadNorm_of_even hℓ_even] at hdvd_ℓ
      have hp_fib2 : p ∣ Nat.fib (2 * ℓ) :=
        Nat.fib_two_mul_eq_fib_mul_lucas ℓ ▸ dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hdvd_ℓ) _
      have hdvd_2ℓ : κ ∣ 2 * ℓ := hr ▸ (prime_dvd_fib_iff_lehmerRank_dvd hp (2 * ℓ)).mp hp_fib2
      have h2κ : ¬ 2 ∣ κ := by obtain ⟨m, rfl⟩ := hκ_odd; omega
      have hcop : IsCoprime (κ : ℤ) (2 : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr h2κ).symm
      have hdvd_ℓ' : κ ∣ ℓ := Int.natCast_dvd_natCast.mp
        (hcop.dvd_of_dvd_mul_left (by exact_mod_cast hdvd_2ℓ))
      exact absurd (Nat.le_of_dvd hℓ hdvd_ℓ') (by omega)
    · rw [fibBiquadNorm_of_odd hℓ_odd] at hdvd_ℓ
      have hp_not5 : ¬ p ∣ 5 := fun h5 ↦ by have := Nat.le_of_dvd (by decide) h5; omega
      have hp_fib : p ∣ Nat.fib ℓ :=
        hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hdvd_ℓ).resolve_left hp_not5)
      have hle : κ ≤ ℓ := Nat.le_of_dvd hℓ
        (hr ▸ (prime_dvd_fib_iff_lehmerRank_dvd hp ℓ).mp hp_fib)
      omega

private def fibBiquadNormEval (m : ℕ) : ℕ :=
  if Odd m then 5 * (Nat.fib m) ^ 2 else (lehmerCompanionInt 1 (-1) m).natAbs ^ 2

private lemma fibBiquadNorm_eq_eval (m : ℕ) : fibBiquadNorm m = fibBiquadNormEval m := by
  simp [fibBiquadNorm, fibBiquadNormEval, Nat.lehmerCompanionInt_one_neg_one]

private def smallOddPrimeFactor : ℕ → ℕ
  | 1 | 3 | 5 => 5 | 2 | 6 => 3 | 4 => 7 | 7 => 13 | 8 => 47
  | 9 => 17 | 10 => 41 | 11 => 89 | 12 => 23 | _ => 0

private lemma smallOddPrimeFactor_spec :
    ∀ k ∈ Finset.Icc 1 12,
      (smallOddPrimeFactor k).Prime ∧ 2 < smallOddPrimeFactor k ∧
        smallOddPrimeFactor k ∣ fibBiquadNorm k := by
  simp only [fibBiquadNorm_eq_eval]; decide

private lemma fibBiquadNorm_small_pairs :
    ∀ k ∈ Finset.Icc 1 12, ∀ l ∈ Finset.Icc 1 (k - 1),
      (smallOddPrimeFactor k ∣ fibBiquadNorm l ∧ smallOddPrimeFactor l ∣ fibBiquadNorm k) →
        (k, l) ∈ ({(3, 1), (5, 1), (5, 3), (6, 2)} : Finset (ℕ × ℕ)) := by
  simp only [fibBiquadNorm_eq_eval]; decide

/-- For every integer `k ≥ 1`, `fibBiquadNorm k` admits an odd prime factor `p > 2`. -/
theorem exists_odd_prime_dvd_fibBiquadNorm {k : ℕ} (hk : 1 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ fibBiquadNorm k := by
  by_cases hk12 : k ≤ 12
  · obtain ⟨hp, hp2, hpk⟩ := smallOddPrimeFactor_spec k (Finset.mem_Icc.mpr ⟨hk, hk12⟩)
    exact ⟨smallOddPrimeFactor k, hp, hp2, hpk⟩
  · obtain ⟨p, hp, hp5, hpk, _⟩ :=
      exists_prime_gt_five_dvd_fibBiquadNorm_not_dvd (ℓ := 1) (κ := k) le_rfl (by omega)
        (by omega)
    exact ⟨p, hp, by omega, hpk⟩

/-- For every integer `k ≥ 1` and every `e : ℕ`, `fibBiquadNorm k` is never equal to `2 ^ e`. -/
theorem fibBiquadNorm_ne_two_pow {k : ℕ} (hk : 1 ≤ k) (e : ℕ) :
    fibBiquadNorm k ≠ 2 ^ e := by
  intro heq
  obtain ⟨p, hp, hp2, hpk⟩ := exists_odd_prime_dvd_fibBiquadNorm hk
  have hp_le2 : p ≤ 2 := Nat.le_of_dvd zero_lt_two (hp.dvd_of_dvd_pow (heq ▸ hpk))
  omega

private lemma odd_prime_dvd_four_mul_iff {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    p ∣ 4 * m ↔ p ∣ m := by
  refine ⟨fun h ↦ (hp.dvd_mul.mp h).resolve_left fun h4 ↦ ?_, fun h ↦ dvd_mul_of_dvd_right h 4⟩
  have hp_le2 : p ≤ 2 := Nat.le_of_dvd zero_lt_two (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4))
  omega

private lemma prime_dvd_pow_succ_iff {p q n : ℕ} (hp : p.Prime) :
    p ∣ q ^ (n + 1) ↔ p ∣ q :=
  ⟨hp.dvd_of_dvd_pow, fun h ↦ dvd_pow h (Nat.succ_ne_zero n)⟩

/-- For positive integers `1 ≤ ℓ < κ`, `fibBiquadNorm κ` and `fibBiquadNorm ℓ` have the exact same
set of odd prime divisors if and only if `(κ, ℓ)` is `(3, 1)`, `(5, 1)`, `(5, 3)`, or `(6, 2)`. -/
theorem forall_odd_prime_dvd_fibBiquadNorm_iff {κ ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hlt : ℓ < κ) :
    (∀ p : ℕ, p.Prime → 2 < p → (p ∣ fibBiquadNorm κ ↔ p ∣ fibBiquadNorm ℓ)) ↔
      (κ = 3 ∧ ℓ = 1) ∨ (κ = 5 ∧ ℓ = 1) ∨ (κ = 5 ∧ ℓ = 3) ∨ (κ = 6 ∧ ℓ = 2) := by
  constructor
  · intro hiff
    have hκ12 : κ ≤ 12 := by
      by_contra! hκ13
      obtain ⟨p, hp, hp5, hpk, hpnl⟩ := exists_prime_gt_five_dvd_fibBiquadNorm_not_dvd hℓ hlt hκ13
      exact hpnl ((hiff p hp (by omega)).mp hpk)
    obtain ⟨hp_k, hp2_k, hdvd_k⟩ :=
      smallOddPrimeFactor_spec κ (Finset.mem_Icc.mpr ⟨by omega, hκ12⟩)
    obtain ⟨hp_l, hp2_l, hdvd_l⟩ := smallOddPrimeFactor_spec ℓ (Finset.mem_Icc.mpr ⟨hℓ, by omega⟩)
    have hmem := fibBiquadNorm_small_pairs κ (Finset.mem_Icc.mpr ⟨by omega, hκ12⟩)
      ℓ (Finset.mem_Icc.mpr ⟨hℓ, by omega⟩)
      ⟨(hiff _ hp_k hp2_k).mp hdvd_k, (hiff _ hp_l hp2_l).mpr hdvd_l⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using hmem
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) p hp hp2
    · rw [fibBiquadNorm_eq_eval 3, show fibBiquadNormEval 3 = 4 * 5 by decide, fibBiquadNorm_one]
      exact odd_prime_dvd_four_mul_iff hp hp2
    · rw [fibBiquadNorm_eq_eval 5, show fibBiquadNormEval 5 = 5 ^ (2 + 1) by decide,
        fibBiquadNorm_one]
      exact prime_dvd_pow_succ_iff hp
    · rw [fibBiquadNorm_eq_eval 5, fibBiquadNorm_eq_eval 3,
        show fibBiquadNormEval 5 = 5 ^ (2 + 1) by decide,
        show fibBiquadNormEval 3 = 4 * 5 by decide,
        prime_dvd_pow_succ_iff hp, odd_prime_dvd_four_mul_iff hp hp2]
    · rw [fibBiquadNorm_eq_eval 6, fibBiquadNorm_eq_eval 2,
        show fibBiquadNormEval 6 = 4 * 3 ^ (3 + 1) by decide,
        show fibBiquadNormEval 2 = 3 ^ (1 + 1) by decide,
        odd_prime_dvd_four_mul_iff hp hp2, prime_dvd_pow_succ_iff hp, prime_dvd_pow_succ_iff hp]

/-! ### Biquadratic integer ring `ℤ[i][φ]`, norm identity, and maximal-ideal separation -/

/-- The Gaussian integer ring $\mathbb{Z}[i]$, realized as `QuadraticAlgebra ℤ (-1) 0`. -/
abbrev GaussInt : Type := QuadraticAlgebra ℤ (-1) 0

/-- The biquadratic integer subring $\mathbb{Z}[i][\phi] \subset \mathbb{Q}(i, \sqrt{5})$,
realized as `QuadraticAlgebra GaussInt 1 1` where $\omega^2 = 1 + \omega$. -/
abbrev BiquadInt : Type := QuadraticAlgebra GaussInt 1 1

/-- The imaginary unit $i \in \mathbb{Z}[i][\phi]$. -/
def biquadI : BiquadInt := algebraMap GaussInt BiquadInt QuadraticAlgebra.omega

/-- Definitional unfolding of `biquadI`. -/
theorem biquadI_def : biquadI = algebraMap GaussInt BiquadInt QuadraticAlgebra.omega := rfl

/-- The golden-section generator $\phi \in \mathbb{Z}[i][\phi]$ satisfying $\phi^2 = \phi + 1$. -/
def biquadPhi : BiquadInt := QuadraticAlgebra.omega

/-- Definitional unfolding of `biquadPhi`. -/
theorem biquadPhi_def : biquadPhi = QuadraticAlgebra.omega := rfl

/-- The Galois conjugate $\psi = 1 - \phi \in \mathbb{Z}[i][\phi]$ over $\mathbb{Z}[i]$. -/
def biquadPsi : BiquadInt := star biquadPhi

/-- Definitional unfolding of `biquadPsi`. -/
theorem biquadPsi_def : biquadPsi = star biquadPhi := rfl

/-- The absolute norm
$N_{\mathbb{Q}(i, \sqrt{5})/\mathbb{Q}} : \mathbb{Z}[i][\phi] \to \mathbb{Z}$ obtained by
composing the relative norms over $\mathbb{Z}[i]$ and $\mathbb{Z}$. -/
def biquadNorm (z : BiquadInt) : ℤ := (QuadraticAlgebra.norm z).norm

/-- Definitional unfolding of `biquadNorm`. -/
theorem biquadNorm_def (z : BiquadInt) : biquadNorm z = (QuadraticAlgebra.norm z).norm := rfl

@[simp, grind =]
theorem biquadNorm_one : biquadNorm 1 = 1 := by simp [biquadNorm]

/-- Multiplicativity of the biquadratic norm `biquadNorm`. -/
theorem biquadNorm_mul (x y : BiquadInt) : biquadNorm (x * y) = biquadNorm x * biquadNorm y := by
  simp [biquadNorm, map_mul]

private lemma gaussInt_omega_sq : (QuadraticAlgebra.omega : GaussInt) ^ 2 = -1 := by
  ext <;> simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- In `BiquadInt`, `biquadI ^ 2 = -1`. -/
theorem biquadI_sq : biquadI ^ 2 = -1 := by
  rw [biquadI, ← map_pow, gaussInt_omega_sq, map_neg, map_one]

/-- In `BiquadInt`, `biquadPhi ^ 2 = biquadPhi + 1`. -/
theorem biquadPhi_sq : biquadPhi ^ 2 = biquadPhi + 1 := by
  ext <;> simp [biquadPhi, sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Trace relation `biquadPhi + biquadPsi = 1` in `BiquadInt`. -/
theorem biquadPhi_add_biquadPsi : biquadPhi + biquadPsi = 1 := by
  ext <;> simp [biquadPhi, biquadPsi, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Norm relation `biquadPhi * biquadPsi = -1` in `BiquadInt`. -/
theorem biquadPhi_mul_biquadPsi : biquadPhi * biquadPsi = -1 := by
  ext <;> simp [biquadPhi, biquadPsi, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private lemma star_biquadI : star biquadI = biquadI := by ext <;> simp [biquadI]

private lemma dvd_cast_biquadNorm (z : BiquadInt) : z ∣ ((biquadNorm z : ℤ) : BiquadInt) := by
  have h1 := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
  have h2 := QuadraticAlgebra.algebraMap_norm_eq_mul_star (QuadraticAlgebra.norm z)
  have h3 : ((biquadNorm z : ℤ) : BiquadInt) =
      algebraMap GaussInt BiquadInt (algebraMap ℤ GaussInt (biquadNorm z)) := by simp
  refine ⟨star z * algebraMap GaussInt BiquadInt (star (QuadraticAlgebra.norm z)), ?_⟩
  rw [h3, biquadNorm, h2, map_mul, h1, mul_assoc]

private lemma biquadPhi_pow_add_biquadPsi_pow (k : ℕ) :
    biquadPhi ^ k + biquadPsi ^ k = (Nat.lucas k : BiquadInt) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Nat.lucas_zero]; norm_num
  | one => simpa [Nat.lucas_one] using biquadPhi_add_biquadPsi
  | more m ih0 ih1 =>
    rw [Nat.lucas_add_two]
    calc biquadPhi ^ (m + 2) + biquadPsi ^ (m + 2)
        = (biquadPhi + biquadPsi) * (biquadPhi ^ (m + 1) + biquadPsi ^ (m + 1)) -
            (biquadPhi * biquadPsi) * (biquadPhi ^ m + biquadPsi ^ m) := by ring
      _ = ((Nat.lucas m + Nat.lucas (m + 1) : ℕ) : BiquadInt) := by
          rw [biquadPhi_add_biquadPsi, biquadPhi_mul_biquadPsi, ih1, ih0]; push_cast; ring

private lemma relNorm_one_add_sign_biquadI_mul_pow (ε : ℤ) (k : ℕ) :
    QuadraticAlgebra.norm (1 + (ε : BiquadInt) * biquadI * biquadPhi ^ k) =
      ⟨1 + ε ^ 2 * (-1) * (-1 : ℤ) ^ k, ε * (Nat.lucas k : ℤ)⟩ := by
  apply QuadraticAlgebra.algebraMap_injective (R := GaussInt) (a := 1) (b := 1)
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  have hstar : star (1 + (ε : BiquadInt) * biquadI * biquadPhi ^ k) =
      1 + (ε : BiquadInt) * biquadI * biquadPsi ^ k := by simp [star_biquadI, biquadPsi]
  rw [hstar]
  have hid : (1 + (ε : BiquadInt) * biquadI * biquadPhi ^ k) *
        (1 + (ε : BiquadInt) * biquadI * biquadPsi ^ k) =
      1 + (ε : BiquadInt) * biquadI * (biquadPhi ^ k + biquadPsi ^ k) +
        (ε : BiquadInt) ^ 2 * biquadI ^ 2 * (biquadPhi * biquadPsi) ^ k := by ring
  have hneg1 : (-1 : BiquadInt) ^ k = (((-1 : ℤ) ^ k : ℤ) : BiquadInt) := by norm_cast
  rw [hid, biquadI_sq, biquadPhi_mul_biquadPsi, biquadPhi_pow_add_biquadPsi_pow, hneg1]
  ext <;> simp [-Int.cast_pow, biquadI, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, sq]

/-- Norm formula in $\mathbb{Z}[i][\phi]$: for every $k \in \mathbb{N}$,
`biquadNorm (1 + biquadI * biquadPhi ^ k) = fibBiquadNorm k` ($5 F_k^2$ for odd $k$, $L_k^2$ for
even $k$). -/
theorem biquadNorm_one_add_biquadI_mul_pow (k : ℕ) :
    biquadNorm (1 + biquadI * biquadPhi ^ k) = (fibBiquadNorm k : ℤ) := by
  have hrel := relNorm_one_add_sign_biquadI_mul_pow 1 k
  simp only [Int.cast_one, one_mul, one_pow, neg_mul] at hrel
  rw [biquadNorm, hrel, QuadraticAlgebra.norm_def]
  simp only [zero_mul, neg_mul, one_mul, sub_neg_eq_add]
  rcases Nat.even_or_odd k with hk | hk
  · rw [fibBiquadNorm_of_even hk, Nat.cast_pow, hk.neg_one_pow]; ring
  · rw [fibBiquadNorm_of_odd hk, hk.neg_one_pow]
    have hnorm := Nat.lucas_sq_sub_five_mul_fib_sq k
    rw [hk.neg_one_pow] at hnorm; push_cast; linear_combination hnorm

/-- Norm formula for the conjugate factor: for every $k \in \mathbb{N}$,
`biquadNorm (1 - biquadI * biquadPhi ^ k) = fibBiquadNorm k`. -/
theorem biquadNorm_one_sub_biquadI_mul_pow (k : ℕ) :
    biquadNorm (1 - biquadI * biquadPhi ^ k) = (fibBiquadNorm k : ℤ) := by
  have hrel1 := relNorm_one_add_sign_biquadI_mul_pow (-1) k
  have hrel2 := relNorm_one_add_sign_biquadI_mul_pow 1 k
  have heq : biquadNorm (1 - biquadI * biquadPhi ^ k) =
      biquadNorm (1 + biquadI * biquadPhi ^ k) := by
    rw [show 1 - biquadI * biquadPhi ^ k = 1 + ((-1 : ℤ) : BiquadInt) * biquadI * biquadPhi ^ k
        by simp [sub_eq_add_neg],
      show 1 + biquadI * biquadPhi ^ k = 1 + ((1 : ℤ) : BiquadInt) * biquadI * biquadPhi ^ k
        by simp,
      biquadNorm, hrel1, biquadNorm, hrel2]
    simp [QuadraticAlgebra.norm_def]
  exact heq.trans (biquadNorm_one_add_biquadI_mul_pow k)

private lemma biquadNorm_one_sub_natCast_mul_mod (p : ℕ) (a : BiquadInt) :
    ((biquadNorm (1 - (p : BiquadInt) * a) : ℤ) : ZMod p) = 1 := by
  let f₀ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let f₁ : GaussInt →+* QuadraticAlgebra (ZMod p) (f₀ (-1)) (f₀ 0) :=
    QuadraticAlgebra.mapRingHom f₀ (-1) 0
  let f₂ : BiquadInt →+*
      QuadraticAlgebra (QuadraticAlgebra (ZMod p) (f₀ (-1)) (f₀ 0)) (f₁ 1) (f₁ 1) :=
    QuadraticAlgebra.mapRingHom f₁ 1 1
  have hcast : ((biquadNorm (1 - (p : BiquadInt) * a) : ℤ) : ZMod p) =
      (QuadraticAlgebra.norm (f₂ (1 - (p : BiquadInt) * a))).norm := by
    rw [biquadNorm, QuadraticAlgebra.norm_mapRingHom, QuadraticAlgebra.norm_mapRingHom]; rfl
  have hp0 : f₂ (p : BiquadInt) = 0 := by
    rw [map_natCast]
    ext <;> simp [f₁, f₀, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
  rw [hcast]
  simp only [map_sub, map_one, map_mul, hp0, zero_mul, sub_zero]

/-- Maximal-ideal separation in $\mathbb{Z}[i][\phi]$: for every odd prime `p > 2` dividing
`fibBiquadNorm k`, there exists a maximal (hence prime) ideal `P` of `BiquadInt` containing `p`
and `1 + biquadI * biquadPhi ^ k` while excluding `1 - biquadI * biquadPhi ^ k`. -/
theorem exists_maximal_ideal_biquadInt_of_odd_prime_dvd {p k : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hpk : p ∣ fibBiquadNorm k) :
    ∃ P : Ideal BiquadInt, P.IsMaximal ∧ (p : BiquadInt) ∈ P ∧
      (1 + biquadI * biquadPhi ^ k) ∈ P ∧ (1 - biquadI * biquadPhi ^ k) ∉ P := by
  let I : Ideal BiquadInt := Ideal.span {(p : BiquadInt), 1 + biquadI * biquadPhi ^ k}
  have hI_ne : I ≠ ⊤ := by
    intro htop
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (htop ▸ Submodule.mem_top : (1 : BiquadInt) ∈ I)
    have hnorm := congrArg biquadNorm (show 1 - (p : BiquadInt) * a =
      (1 + biquadI * biquadPhi ^ k) * b by linear_combination -hab)
    rw [biquadNorm_mul, biquadNorm_one_add_biquadI_mul_pow] at hnorm
    have hmod := congrArg (Int.cast (R := ZMod p)) hnorm
    rw [biquadNorm_one_sub_natCast_mul_mod, Int.cast_mul, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff (fibBiquadNorm k) p).mpr hpk, zero_mul] at hmod
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero hmod
  obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I hI_ne
  have hpP : (p : BiquadInt) ∈ P := hIP (Ideal.subset_span (by simp))
  have hpos : (1 + biquadI * biquadPhi ^ k) ∈ P := hIP (Ideal.subset_span (by simp))
  refine ⟨P, hPmax, hpP, hpos, fun hneg ↦ ?_⟩
  have h2 : (2 : BiquadInt) ∈ P := by
    simpa only [show (1 + biquadI * biquadPhi ^ k) + (1 - biquadI * biquadPhi ^ k) =
      (2 : BiquadInt) by ring] using P.add_mem hpos hneg
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      have := ((Nat.dvd_prime hp).mp h).resolve_left (by omega); omega)
  obtain ⟨r, s, hrs⟩ := hcop
  have h1 : (1 : BiquadInt) = (r : BiquadInt) * 2 + (s : BiquadInt) * (p : BiquadInt) := by
    exact_mod_cast hrs.symm
  exact hPmax.ne_top ((Ideal.eq_top_iff_one P).mpr
    (h1 ▸ P.add_mem (P.mul_mem_left _ h2) (P.mul_mem_left _ hpP)))

/-- Prime-divisibility transfer across multiplicative power equations in `BiquadInt`: if
`(1 + i φ^k)^e₁ * A = (1 - i φ^k)^e₁ * B` with `e₁ ≥ 1` and `B = (1 ± i φ^l)^e₂`, then every odd
prime `p > 2` dividing `fibBiquadNorm k` forces `e₂ ≠ 0` and `p ∣ fibBiquadNorm l`. -/
theorem prime_dvd_fibBiquadNorm_of_biquadInt_pow_eq {k l e₁ e₂ : ℕ} (he₁ : 1 ≤ e₁)
    {A B : BiquadInt}
    (heq : (1 + biquadI * biquadPhi ^ k) ^ e₁ * A = (1 - biquadI * biquadPhi ^ k) ^ e₁ * B)
    (hB : B = (1 + biquadI * biquadPhi ^ l) ^ e₂ ∨ B = (1 - biquadI * biquadPhi ^ l) ^ e₂)
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpk : p ∣ fibBiquadNorm k) :
    e₂ ≠ 0 ∧ p ∣ fibBiquadNorm l := by
  obtain ⟨P, hPmax, hpP, hposP, hnegP⟩ :=
    exists_maximal_ideal_biquadInt_of_odd_prime_dvd hp hp2 hpk
  have hPprime : P.IsPrime := hPmax.isPrime
  have hrhsP : (1 - biquadI * biquadPhi ^ k) ^ e₁ * B ∈ P :=
    heq ▸ P.mul_mem_right A (P.pow_mem_of_mem hposP e₁ (by omega))
  have hBP : B ∈ P := (hPprime.mem_or_mem hrhsP).resolve_left fun hpow_neg ↦
    hnegP (hPprime.mem_of_pow_mem e₁ hpow_neg)
  have he₂ : e₂ ≠ 0 := by
    rintro rfl
    rcases hB with rfl | rfl <;>
      exact hPmax.ne_top ((Ideal.eq_top_iff_one P).mpr (by simpa using hBP))
  have hM_mem : ((fibBiquadNorm l : ℕ) : BiquadInt) ∈ P := by
    rcases hB with rfl | rfl
    · obtain ⟨q, hq⟩ := dvd_cast_biquadNorm (1 + biquadI * biquadPhi ^ l)
      rw [biquadNorm_one_add_biquadI_mul_pow, Int.cast_natCast] at hq
      exact hq ▸ P.mul_mem_right q (hPprime.mem_of_pow_mem e₂ hBP)
    · obtain ⟨q, hq⟩ := dvd_cast_biquadNorm (1 - biquadI * biquadPhi ^ l)
      rw [biquadNorm_one_sub_biquadI_mul_pow, Int.cast_natCast] at hq
      exact hq ▸ P.mul_mem_right q (hPprime.mem_of_pow_mem e₂ hBP)
  refine ⟨he₂, ?_⟩
  by_contra hndvd
  have hcop : IsCoprime (p : ℤ) (fibBiquadNorm l : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (hp.coprime_iff_not_dvd.mpr hndvd)
  obtain ⟨r, s, hrs⟩ := hcop
  have h1 : (1 : BiquadInt) = (r : BiquadInt) * (p : BiquadInt) +
      (s : BiquadInt) * ((fibBiquadNorm l : ℕ) : BiquadInt) := by exact_mod_cast hrs.symm
  exact hPmax.ne_top ((Ideal.eq_top_iff_one P).mpr
    (h1 ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hM_mem)))

/-! ### Complex embedding, equation `\eqref{eq:phiuv}`, and single-term irrationality -/

private def gaussToComplex : GaussInt →+* ℂ where
  toFun r := (r.re : ℂ) + (r.im : ℂ) * Complex.I
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul,
      Int.cast_neg, zero_mul, add_zero]
    linear_combination -((x.im : ℂ) * (y.im : ℂ)) * Complex.I_sq
  map_zero' := by simp
  map_add' x y := by simp; ring

private noncomputable def biquadToComplex : BiquadInt →+* ℂ where
  toFun z := gaussToComplex z.re + gaussToComplex z.im * (φ : ℂ)
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, one_mul]
    have hφ2 : (φ : ℂ) * (φ : ℂ) = (φ : ℂ) + 1 := by
      exact_mod_cast (by rw [← sq, goldenRatio_sq] : φ * φ = φ + 1)
    linear_combination -(gaussToComplex x.im * gaussToComplex y.im) * hφ2
  map_zero' := by simp
  map_add' x y := by simp; ring

private lemma int_add_int_mul_goldenRatio_eq_zero {x y : ℤ}
    (h : (x : ℝ) + (y : ℝ) * φ = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hy0
    have hyR : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy0
    have hrat : φ = (((-x : ℚ) / (y : ℚ) : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff hyR]
      linarith
    exact goldenRatio_irrational.ne_rat (-x / y) hrat
  subst hy
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
  exact ⟨h, rfl⟩

private lemma biquadToComplex_injective : Function.Injective biquadToComplex := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨h1, h2⟩ := int_add_int_mul_goldenRatio_eq_zero
    (by simpa [biquadToComplex, gaussToComplex] using congrArg Complex.re hz)
  obtain ⟨h3, h4⟩ := int_add_int_mul_goldenRatio_eq_zero
    (by simpa [biquadToComplex, gaussToComplex] using congrArg Complex.im hz)
  ext <;> simp [h1, h2, h3, h4]

@[simp]
private lemma biquadToComplex_biquadI : biquadToComplex biquadI = Complex.I := by
  simp [biquadToComplex, gaussToComplex, biquadI]

@[simp]
private lemma biquadToComplex_biquadPhi : biquadToComplex biquadPhi = (φ : ℂ) := by
  simp [biquadToComplex, gaussToComplex, biquadPhi, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one]

private lemma one_add_I_mul_ofReal_ne_zero (x : ℝ) : 1 + Complex.I * (x : ℂ) ≠ 0 := fun h ↦
  one_ne_zero (α := ℝ) (by simpa using congrArg Complex.re h)

private lemma one_sub_I_mul_ofReal_ne_zero (x : ℝ) : 1 - Complex.I * (x : ℂ) ≠ 0 := fun h ↦
  one_ne_zero (α := ℝ) (by simpa using congrArg Complex.re h)

private lemma exp_two_mul_I_mul_arctan (x : ℝ) :
    Complex.exp (2 * Complex.I * (arctan x : ℂ)) =
      (1 + Complex.I * (x : ℂ)) / (1 - Complex.I * (x : ℂ)) := by
  have h1x : 1 + Complex.I * (x : ℂ) ≠ 0 := one_add_I_mul_ofReal_ne_zero x
  have h1mx : 1 - Complex.I * (x : ℂ) ≠ 0 := one_sub_I_mul_ofReal_ne_zero x
  have hexp1 : Complex.exp ((arctan x : ℂ) * Complex.I) =
      (1 + Complex.I * (x : ℂ)) / (√(1 + x ^ 2) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_arctan, sin_arctan]
    apply Complex.ext <;> simp [div_eq_mul_inv]
  rw [show 2 * Complex.I * (arctan x : ℂ) =
      ((arctan x : ℂ) * Complex.I) + ((arctan x : ℂ) * Complex.I) by ring,
    Complex.exp_add, ← sq, hexp1, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
    ← show (1 + Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ)) = ((1 + x ^ 2 : ℝ) : ℂ) by
      push_cast; linear_combination -(x : ℂ) ^ 2 * Complex.I_sq]
  field_simp [h1x, h1mx]

private lemma complex_div_zpow_eq_one_of_int_combo (x y : ℝ) {m n C : ℤ}
    (hlin : (m : ℝ) * (2 * arctan x) + (n : ℝ) * (2 * arctan y) = (C : ℝ) * (2 * π)) :
    ((1 + Complex.I * (x : ℂ)) / (1 - Complex.I * (x : ℂ))) ^ m *
      ((1 + Complex.I * (y : ℂ)) / (1 - Complex.I * (y : ℂ))) ^ n = 1 := by
  rw [← exp_two_mul_I_mul_arctan, ← exp_two_mul_I_mul_arctan, ← Complex.exp_int_mul,
    ← Complex.exp_int_mul, ← Complex.exp_add]
  have hC : (m : ℂ) * (2 * (arctan x : ℂ)) + (n : ℂ) * (2 * (arctan y : ℂ)) =
      (C : ℂ) * (2 * (π : ℂ)) := by exact_mod_cast hlin
  rw [show (m : ℂ) * (2 * Complex.I * (arctan x : ℂ)) +
      (n : ℂ) * (2 * Complex.I * (arctan y : ℂ)) = (C : ℂ) * (2 * π * Complex.I) by
    linear_combination Complex.I * hC,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-- Multiplicative identity `(1 + i φ^κ)^(4 u) (1 + i φ^ℓ)^(4 v) =
(1 - i φ^κ)^(4 u) (1 - i φ^ℓ)^(4 v)` in `ℂ` whenever `(u / w) * arctan (φ ^ κ) +
(v / w) * arctan (φ ^ ℓ) = π / 4` with `u, v : ℤ` and `w ≥ 1`. -/
theorem one_add_I_mul_goldenRatio_zpow_four_mul_eq {κ ℓ u v : ℤ} {w : ℕ} (hw : 1 ≤ w)
    (heq : (((u : ℚ) / (w : ℚ) : ℚ) : ℝ) * arctan (φ ^ κ) +
      (((v : ℚ) / (w : ℚ) : ℚ) : ℝ) * arctan (φ ^ ℓ) = π / 4) :
    (1 + Complex.I * ((φ ^ κ : ℝ) : ℂ)) ^ (4 * u) *
        (1 + Complex.I * ((φ ^ ℓ : ℝ) : ℂ)) ^ (4 * v) =
      (1 - Complex.I * ((φ ^ κ : ℝ) : ℂ)) ^ (4 * u) *
        (1 - Complex.I * ((φ ^ ℓ : ℝ) : ℂ)) ^ (4 * v) := by
  have hwR : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp := complex_div_zpow_eq_one_of_int_combo (φ ^ κ) (φ ^ ℓ) (m := 4 * u) (n := 4 * v)
    (C := w) (by push_cast at heq ⊢; field_simp [hwR] at heq; linarith)
  have h1mκ : 1 - Complex.I * ((φ ^ κ : ℝ) : ℂ) ≠ 0 := one_sub_I_mul_ofReal_ne_zero (φ ^ κ)
  have h1mℓ : 1 - Complex.I * ((φ ^ ℓ : ℝ) : ℂ) ≠ 0 := one_sub_I_mul_ofReal_ne_zero (φ ^ ℓ)
  rw [div_zpow (1 + Complex.I * ((φ ^ κ : ℝ) : ℂ)),
    div_zpow (1 + Complex.I * ((φ ^ ℓ : ℝ) : ℂ)), div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (zpow_ne_zero _ h1mκ) (zpow_ne_zero _ h1mℓ))] at hexp
  exact hexp

private lemma complex_clear_zpow_pos (x y : ℝ) (e₁ : ℕ) (n' : ℤ) (hn' : 0 ≤ n')
    (hpow : ((1 + Complex.I * (x : ℂ)) / (1 - Complex.I * (x : ℂ))) ^ (e₁ : ℤ) *
      ((1 + Complex.I * (y : ℂ)) / (1 - Complex.I * (y : ℂ))) ^ n' = 1) :
    (1 + Complex.I * (x : ℂ)) ^ e₁ * (1 + Complex.I * (y : ℂ)) ^ n'.natAbs =
      (1 - Complex.I * (x : ℂ)) ^ e₁ * (1 - Complex.I * (y : ℂ)) ^ n'.natAbs := by
  rw [← Int.natAbs_of_nonneg hn', zpow_natCast, zpow_natCast, div_pow, div_pow, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ (one_sub_I_mul_ofReal_ne_zero x))
      (pow_ne_zero _ (one_sub_I_mul_ofReal_ne_zero y)))] at hpow
  exact hpow

private lemma complex_clear_zpow_neg (x y : ℝ) (e₁ : ℕ) (n' : ℤ) (hn' : n' < 0)
    (hpow : ((1 + Complex.I * (x : ℂ)) / (1 - Complex.I * (x : ℂ))) ^ (e₁ : ℤ) *
      ((1 + Complex.I * (y : ℂ)) / (1 - Complex.I * (y : ℂ))) ^ n' = 1) :
    (1 + Complex.I * (x : ℂ)) ^ e₁ * (1 - Complex.I * (y : ℂ)) ^ n'.natAbs =
      (1 - Complex.I * (x : ℂ)) ^ e₁ * (1 + Complex.I * (y : ℂ)) ^ n'.natAbs := by
  rw [← show -(n'.natAbs : ℤ) = n' by omega, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow,
    inv_div, div_pow, div_pow, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ (one_sub_I_mul_ofReal_ne_zero x))
      (pow_ne_zero _ (one_add_I_mul_ofReal_ne_zero y)))] at hpow
  exact hpow

/-- Clearing denominators and signs from a rational combination
`u₀ * arctan (φ ^ k) + v₀ * arctan (φ ^ l) = c₀ * (π / 4)` (`u₀ ≠ 0`) produces a positive-exponent
multiplicative identity in `BiquadInt` covering both same-sign and opposite-sign coefficients. -/
theorem exists_biquadInt_pow_eq_of_rat_arctan_combo {k l : ℕ} {u₀ v₀ c₀ : ℚ}
    (hu₀ : u₀ ≠ 0)
    (heq : (u₀ : ℝ) * arctan (φ ^ k) + (v₀ : ℝ) * arctan (φ ^ l) = (c₀ : ℝ) * (π / 4)) :
    ∃ (e₁ e₂ : ℕ), 1 ≤ e₁ ∧ (v₀ = 0 → e₂ = 0) ∧ (v₀ ≠ 0 → 1 ≤ e₂) ∧
      ((1 + biquadI * biquadPhi ^ k) ^ e₁ * (1 + biquadI * biquadPhi ^ l) ^ e₂ =
        (1 - biquadI * biquadPhi ^ k) ^ e₁ * (1 - biquadI * biquadPhi ^ l) ^ e₂ ∨
       (1 + biquadI * biquadPhi ^ k) ^ e₁ * (1 - biquadI * biquadPhi ^ l) ^ e₂ =
        (1 - biquadI * biquadPhi ^ k) ^ e₁ * (1 + biquadI * biquadPhi ^ l) ^ e₂) := by
  let W : ℕ := u₀.den * v₀.den * c₀.den
  have hW_pos : 0 < W := Nat.mul_pos (Nat.mul_pos u₀.pos v₀.pos) c₀.pos
  let m : ℤ := 4 * (u₀.num * (v₀.den : ℤ) * (c₀.den : ℤ))
  let n : ℤ := 4 * (v₀.num * (u₀.den : ℤ) * (c₀.den : ℤ))
  let C : ℤ := c₀.num * (u₀.den : ℤ) * (v₀.den : ℤ)
  have hm_eq : (m : ℝ) = 4 * (W : ℝ) * (u₀ : ℝ) := by
    have huR : (u₀ : ℝ) * (u₀.den : ℝ) = (u₀.num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num u₀
    dsimp [m, W]; push_cast; linear_combination 4 * (v₀.den : ℝ) * (c₀.den : ℝ) * huR.symm
  have hn_eq : (n : ℝ) = 4 * (W : ℝ) * (v₀ : ℝ) := by
    have hvR : (v₀ : ℝ) * (v₀.den : ℝ) = (v₀.num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num v₀
    dsimp [n, W]; push_cast; linear_combination 4 * (u₀.den : ℝ) * (c₀.den : ℝ) * hvR.symm
  have hC_eq : (C : ℝ) = (W : ℝ) * (c₀ : ℝ) := by
    have hcR : (c₀ : ℝ) * (c₀.den : ℝ) = (c₀.num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num c₀
    dsimp [C, W]; push_cast; linear_combination (u₀.den : ℝ) * (v₀.den : ℝ) * hcR.symm
  have hexp_eq := complex_div_zpow_eq_one_of_int_combo (φ ^ k) (φ ^ l) (m := m) (n := n) (C := C)
    (by linear_combination 8 * (W : ℝ) * heq + 2 * arctan (φ ^ k) * hm_eq +
          2 * arctan (φ ^ l) * hn_eq - (2 * π) * hC_eq)
  have h4W : (0 : ℝ) < 4 * (W : ℝ) := by positivity
  have hm_ne : m ≠ 0 := fun hm0 ↦ hu₀ <| Rat.cast_eq_zero.mp <|
    (mul_eq_zero.mp (by simpa [hm0] using hm_eq.symm)).resolve_left h4W.ne'
  have hv_iff : v₀ = 0 ↔ n = 0 := ⟨fun hv0 ↦ by subst hv0; simp [n], fun hn0 ↦
    Rat.cast_eq_zero.mp ((mul_eq_zero.mp (by simpa [hn0] using hn_eq.symm)).resolve_left h4W.ne')⟩
  have horient : ∃ (e₁ : ℕ) (n' : ℤ), 1 ≤ e₁ ∧ (v₀ = 0 → n' = 0) ∧ (v₀ ≠ 0 → n' ≠ 0) ∧
      ((1 + Complex.I * ((φ ^ k : ℝ) : ℂ)) / (1 - Complex.I * ((φ ^ k : ℝ) : ℂ))) ^ (e₁ : ℤ) *
        ((1 + Complex.I * ((φ ^ l : ℝ) : ℂ)) /
          (1 - Complex.I * ((φ ^ l : ℝ) : ℂ))) ^ n' = 1 := by
    rcases Int.lt_trichotomy m 0 with hm_lt | hm_zero | hm_gt
    · refine ⟨(-m).toNat, -n, by omega, fun hv0 ↦ by simp [hv_iff.mp hv0],
        fun hvne ↦ neg_ne_zero.mpr (mt hv_iff.mpr hvne), ?_⟩
      rw [Int.toNat_of_nonneg (by omega), zpow_neg, zpow_neg, ← mul_inv, inv_eq_one]
      exact hexp_eq
    · exact absurd hm_zero hm_ne
    · refine ⟨m.toNat, n, by omega, hv_iff.mp, mt hv_iff.mpr, ?_⟩
      rwa [Int.toNat_of_nonneg hm_gt.le]
  obtain ⟨e₁, n', he₁, hn'0, hn'ne, hpow_eq⟩ := horient
  refine ⟨e₁, n'.natAbs, he₁, fun hv0 ↦ by simp [hn'0 hv0],
    fun hvne ↦ Int.natAbs_pos.mpr (hn'ne hvne), ?_⟩
  rcases le_or_gt 0 n' with hn'_nonneg | hn'_neg
  · left; apply biquadToComplex_injective
    simpa [biquadToComplex_biquadI, biquadToComplex_biquadPhi] using
      complex_clear_zpow_pos (φ ^ k) (φ ^ l) e₁ n' hn'_nonneg hpow_eq
  · right; apply biquadToComplex_injective
    simpa [biquadToComplex_biquadI, biquadToComplex_biquadPhi] using
      complex_clear_zpow_neg (φ ^ k) (φ ^ l) e₁ n' hn'_neg hpow_eq

/-- Reciprocal arctangent identity for powers of the golden ratio:
`arctan (φ ^ k) + arctan (φ ^ (-k)) = π / 2` for every `k : ℤ`. -/
theorem arctan_goldenRatio_zpow_add_neg (k : ℤ) :
    arctan (φ ^ k) + arctan (φ ^ (-k)) = π / 2 := by
  rw [zpow_neg, arctan_inv_of_pos (zpow_pos goldenRatio_pos k)]
  ring

/-- For every nonzero integer `k ≠ 0` and every rational `r : ℚ`,
`r * arctan (φ ^ k) ≠ π / 4`. -/
theorem goldenRatio_zpow_ne_rat_mul_pi (k : ℤ) (hk : k ≠ 0) (r : ℚ) :
    (r : ℝ) * arctan (φ ^ k) ≠ π / 4 := by
  intro heq
  have hr : r ≠ 0 := by rintro rfl; simp only [Rat.cast_zero, zero_mul] at heq; linarith [pi_pos]
  let n : ℕ := k.natAbs
  have hn : 1 ≤ n := Int.natAbs_pos.mpr hk
  have hex : ∃ u₀ c₀ : ℚ, u₀ ≠ 0 ∧
      (u₀ : ℝ) * arctan (φ ^ n) + ((0 : ℚ) : ℝ) * arctan (φ ^ (1 : ℕ)) =
        (c₀ : ℝ) * (π / 4) := by
    rcases Int.lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
    · have hrec : arctan (φ ^ k) = π / 2 - arctan (φ ^ n) := by
        rw [show k = -(n : ℤ) by omega, ← zpow_natCast]
        linarith [arctan_goldenRatio_zpow_add_neg n]
      refine ⟨-r, 1 - 2 * r, neg_ne_zero.mpr hr, ?_⟩
      rw [hrec] at heq; push_cast; linarith
    · exact absurd hk_zero hk
    · refine ⟨r, 1, hr, ?_⟩
      rw [show k = (n : ℤ) by omega, zpow_natCast] at heq; push_cast; linarith
  obtain ⟨u₀, c₀, hu₀, hcombo⟩ := hex
  obtain ⟨e₁, e₂, he₁, he₂0, _, hpow⟩ := exists_biquadInt_pow_eq_of_rat_arctan_combo hu₀ hcombo
  obtain ⟨p, hp, hp2, hpn⟩ := exists_odd_prime_dvd_fibBiquadNorm hn
  have hres : e₂ ≠ 0 ∧ p ∣ fibBiquadNorm 1 := by
    rcases hpow with hL | hR
    · exact prime_dvd_fibBiquadNorm_of_biquadInt_pow_eq he₁ hL (Or.inr rfl) hp hp2 hpn
    · exact prime_dvd_fibBiquadNorm_of_biquadInt_pow_eq he₁ hR (Or.inl rfl) hp hp2 hpn
  exact hres.1 (he₂0 rfl)

/-- For every nonzero integer `k ≠ 0` and every rational `r : ℚ`, `arctan (φ ^ k) ≠ r * π`. -/
theorem arctan_goldenRatio_zpow_ne_rat_mul_pi (k : ℤ) (hk : k ≠ 0) (r : ℚ) :
    arctan (φ ^ k) ≠ (r : ℝ) * π := by
  intro heq
  rcases eq_or_ne r 0 with rfl | hr0
  · exact (zpow_pos goldenRatio_pos k).ne' (by simpa using heq)
  · have hrR : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr0
    exact goldenRatio_zpow_ne_rat_mul_pi k hk (1 / (4 * r))
      (by push_cast; rw [heq]; field_simp [hrR])

/-- For every nonzero integer `k ≠ 0`, the normalized angle `arctan (φ ^ k) / π` is irrational. -/
theorem irrational_arctan_goldenRatio_zpow_div_pi {k : ℤ} (hk : k ≠ 0) :
    Irrational (arctan (φ ^ k) / π) := fun ⟨r, hr⟩ ↦
  arctan_goldenRatio_zpow_ne_rat_mul_pi k hk r (by rw [hr, div_mul_cancel₀ _ pi_ne_zero])

private lemma odd_prime_dvd_fibBiquadNorm_of_rat_combo {k l p : ℕ} {u₀ v₀ c₀ : ℚ}
    (hu₀ : u₀ ≠ 0)
    (heq : (u₀ : ℝ) * arctan (φ ^ k) + (v₀ : ℝ) * arctan (φ ^ l) = (c₀ : ℝ) * (π / 4))
    (hp : p.Prime) (hp2 : 2 < p) (hpk : p ∣ fibBiquadNorm k) : p ∣ fibBiquadNorm l := by
  obtain ⟨e₁, _, he₁, _, _, hL | hR⟩ := exists_biquadInt_pow_eq_of_rat_arctan_combo hu₀ heq
  · exact (prime_dvd_fibBiquadNorm_of_biquadInt_pow_eq he₁ hL (Or.inr rfl) hp hp2 hpk).2
  · exact (prime_dvd_fibBiquadNorm_of_biquadInt_pow_eq he₁ hR (Or.inl rfl) hp hp2 hpk).2

/-- Any rational relation `u₀ * arctan (φ ^ k) + v₀ * arctan (φ ^ l) = c₀ * (π / 4)` with nonzero
coefficients `u₀, v₀ ≠ 0` forces `fibBiquadNorm k` and `fibBiquadNorm l` to have the exact same
odd prime divisors. -/
theorem odd_prime_dvd_fibBiquadNorm_iff_of_rat_combo {k l : ℕ} {u₀ v₀ c₀ : ℚ}
    (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (heq : (u₀ : ℝ) * arctan (φ ^ k) + (v₀ : ℝ) * arctan (φ ^ l) = (c₀ : ℝ) * (π / 4)) :
    ∀ p : ℕ, p.Prime → 2 < p → (p ∣ fibBiquadNorm k ↔ p ∣ fibBiquadNorm l) := fun _ hp hp2 ↦
  ⟨odd_prime_dvd_fibBiquadNorm_of_rat_combo hu₀ heq hp hp2,
   odd_prime_dvd_fibBiquadNorm_of_rat_combo (v₀ := u₀) (c₀ := c₀) hv₀ (by linarith) hp hp2⟩

/-- For `1 ≤ ℓ < κ`, any rational relation
`u₀ * arctan (φ ^ κ) + v₀ * arctan (φ ^ ℓ) = c₀ * (π / 4)` with `u₀ ≠ 0` and `v₀ ≠ 0` restricts
`(κ, ℓ)` to `(3, 1)`, `(5, 1)`, `(5, 3)`, or `(6, 2)`. -/
theorem eq_small_pair_of_rat_arctan_combo {κ ℓ : ℕ} {u₀ v₀ c₀ : ℚ}
    (hℓ : 1 ≤ ℓ) (hlt : ℓ < κ) (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (heq : (u₀ : ℝ) * arctan (φ ^ κ) + (v₀ : ℝ) * arctan (φ ^ ℓ) = (c₀ : ℝ) * (π / 4)) :
    (κ = 3 ∧ ℓ = 1) ∨ (κ = 5 ∧ ℓ = 1) ∨ (κ = 5 ∧ ℓ = 3) ∨ (κ = 6 ∧ ℓ = 2) :=
  (forall_odd_prime_dvd_fibBiquadNorm_iff hℓ hlt).mp
    (odd_prime_dvd_fibBiquadNorm_iff_of_rat_combo hu₀ hv₀ heq)

end Papers.arxiv_2302_00154
