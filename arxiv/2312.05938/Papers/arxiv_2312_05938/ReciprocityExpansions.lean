module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K Vishnu Namboothiri, Vinod Sivadasan, "A
   reciprocity theorem for the Cohen-Ramanujan sums and its application to Cohen-Ramanujan
   expansions in the second variable", arXiv:2312.05938, https://arxiv.org/abs/2312.05938.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05938.Reciprocity

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Equivalence Between $CR$- and $CR'$-Series Expansions

This module formalizes `\label{th:CR-exp-in-other-var}` (`main.tex:282-284`) from Section 3 of
`arXiv:2312.05938`:

1. Disproof of the literal statement of `\label{th:CR-exp-in-other-var}` (`main.tex:282-284`)
   using `HasCRPrimeSeriesLiteral` (which uses $\xi_{n^*}(k)$ instead of $\mathbf{1}_{n^* \mid k}$,
   `exists_crSeries_not_crPrimeSeriesLiteral` and
   `exists_crSeries_not_crPrimeSeriesLiteral_squarefree`).
2. Uniform divisor bound `norm_cohenRamanujanSum_pow_le_sum_divisors`:
   $\|c_k^{(s)}(n^s)\| \le \sum_{d \mid n} d^s$ independent of $k$.
3. Both directions and the full equivalence for the repaired $CR'$-series predicate
   `HasCRPrimeSeries` (`crPrimeSeries_of_crSeries`, `crSeries_of_crPrimeSeries`,
   `crSeries_iff_crPrimeSeries`, `crSeries_iff_crPrimeSeries_squarefree`).

## Main declarations

- `exists_crSeries_not_crPrimeSeriesLiteral`, `exists_crSeries_not_crPrimeSeriesLiteral_squarefree`.
- `norm_cohenRamanujanSum_pow_le_sum_divisors`.
- `crPrimeSeries_of_crSeries`, `crSeries_of_crPrimeSeries`, `crSeries_iff_crPrimeSeries`,
  `crSeries_iff_crPrimeSeries_squarefree`.

## Source correspondence (`main.tex`)

- `\label{th:CR-exp-in-other-var}` (`main.tex:282-284`):
  `exists_crSeries_not_crPrimeSeriesLiteral`, `crSeries_iff_crPrimeSeries`,
  `crSeries_iff_crPrimeSeries_squarefree`.

## Formalization Notes

- `\label{th:CR-exp-in-other-var}` (`main.tex:282-284`) uses $\xi_{n^*}(k)$ (which returns $n^*$
  on multiples of $n^*$) instead of $\mathbf{1}_{n^* \mid k}$;
  `exists_crSeries_not_crPrimeSeriesLiteral` refutes the literal claim, and
  `crSeries_iff_crPrimeSeries` proves the repaired equivalence with `divIndicator`.
-/

public section

namespace Papers.arxiv_2312_05938

open PaperLib
open scoped ArithmeticFunction.Moebius

private lemma moebius_cast_sq_of_squarefree' {d : ℕ} (hd : Squarefree d) :
    (μ d : ℂ) * (μ d : ℂ) = 1 := by
  have h : μ d * μ d = 1 := by
    simpa only [sq] using ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd
  exact_mod_cast h

/-! ### Equivalence of $CR$- and $CR'$-Series -/

section CRPrimeEquivalence

/-- **Disproof of the literal `th:CR-exp-in-other-var` (`main.tex:282-284`)**: using
`xiIndicator (starPart n) (k + 1)` (`= starPart n` on multiples of `starPart n`), the constant
function `f ≡ 1` has a trivial $CR$-series expansion (`a 1 = 1`), yet admits no literal
$CR'$-series expansion for any $s \ge 1$. -/
theorem exists_crSeries_not_crPrimeSeriesLiteral {s : ℕ} (hs : 1 ≤ s) :
    ∃ (f a : ℕ → ℂ), HasCRSeries s f a ∧ ¬ ∃ b : ℕ → ℂ, HasCRPrimeSeriesLiteral s f b := by
  let f : ℕ → ℂ := fun _ ↦ 1
  let a : ℕ → ℂ := fun k ↦ if k = 1 then 1 else 0
  refine ⟨f, a, ⟨fun k hk _ ↦ ?_, fun n hn ↦ ?_⟩, ?_⟩
  · by_cases h1 : k = 1
    · exfalso; subst h1; exact ‹¬ Squarefree 1› squarefree_one
    · simp [a, h1]
  · have heq : (fun k : ℕ ↦ ‖a (k + 1) * Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ)‖) =
        fun k ↦ if k = 0 then (1 : ℝ) else 0 := by
      ext k
      rcases k with _ | k
      · simp [a, Complex.cohenRamanujanSum_one_middle hs]
      · simp [a]
    refine ⟨(hasSum_ite_eq 0 (1 : ℝ)).summable.congr (fun k ↦ (congrFun heq k).symm), ?_⟩
    have htsum : ∑' k : ℕ, a (k + 1) * Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ) =
        1 := by
      have hfun : (fun k : ℕ ↦
          a (k + 1) * Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ)) =
          fun k ↦ if k = 0 then (1 : ℂ) else 0 := by
        ext k
        rcases k with _ | k
        · simp [a, Complex.cohenRamanujanSum_one_middle hs]
        · simp [a]
      rw [hfun, tsum_ite_eq 0 (fun _ ↦ (1 : ℂ))]
    exact htsum.symm
  · rintro ⟨b, hb⟩
    have h2 := hb 2 (by decide)
    have h4 := hb 4 (by decide)
    have hcore2 : core 2 = 2 := core_eq_self_of_squarefree (Nat.prime_two.squarefree)
    have hstar2 : starPart 2 = 1 := starPart_of_squarefree (Nat.prime_two.squarefree)
    have hcore4 : core 4 = 2 := by
      have : (4 : ℕ) = 2 ^ 2 := by decide
      rw [this, core_prime_pow Nat.prime_two (by decide)]
    have hstar4 : starPart 4 = 2 := by
      have : (4 : ℕ) = 2 ^ 2 := by decide
      rw [this, starPart_prime_pow Nat.prime_two (by decide)]
      decide
    have hmu2 : (μ 2 : ℂ) = -1 := by
      norm_cast
      exact ArithmeticFunction.moebius_apply_prime Nat.prime_two
    have hf2 : (1 : ℂ) = - ∑' m : ℕ, b (m + 1) *
        Complex.cohenRamanujanSum s 2 (((m + 1) ^ s : ℕ) : ℤ) := by
      have h := h2.2
      simp only [f, hcore2, hstar2, hmu2, Nat.cast_one, one_pow, div_one, xiIndicator_apply,
        one_dvd, ↓reduceIte, one_mul, Nat.div_one] at h
      simpa [neg_mul] using h
    have h4_eq : ∑' k : ℕ, xiIndicator 2 (k + 1) * b ((k + 1) / 2) *
          Complex.cohenRamanujanSum s 4 (((k + 1) ^ s : ℕ) : ℤ) =
        2 * ((2 : ℂ) ^ s) * ∑' m : ℕ, b (m + 1) *
          Complex.cohenRamanujanSum s 2 (((m + 1) ^ s : ℕ) : ℤ) := by
      let φ : ℕ → ℕ := fun m ↦ 2 * (m + 1) - 1
      have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦ by dsimp only [φ] at h; omega
      have hsupp : Function.support (fun k : ℕ ↦ xiIndicator 2 (k + 1) * b ((k + 1) / 2) *
          Complex.cohenRamanujanSum s 4 (((k + 1) ^ s : ℕ) : ℤ)) ⊆ Set.range φ := by
        intro k hk
        rw [Function.mem_support, ne_eq] at hk
        by_contra hnot
        apply hk
        have hndvd : ¬ 2 ∣ k + 1 := by
          intro ⟨m, hm⟩
          have hm1 : 1 ≤ m := by omega
          exact hnot ⟨m - 1, by dsimp only [φ]; omega⟩
        simp [xiIndicator_apply, hndvd]
      rw [← hφ_inj.tsum_eq hsupp, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      dsimp only [φ]
      have hpos : 1 ≤ 2 * (m + 1) := by omega
      rw [Nat.sub_add_cancel hpos, xiIndicator_apply, ite_eq_left (dvd_mul_right 2 (m + 1)),
        Nat.mul_div_right (m + 1) (by decide), mul_comm 2 (m + 1), mul_pow, Nat.cast_mul,
        ← hstar4, cohenRamanujanSum_mul_starPart_pow hs (by decide : 1 ≤ 4)
          (((m + 1) ^ s : ℕ) : ℤ), hcore4, hstar4]
      push_cast
      ring
    have hf4 : (1 : ℂ) = 2 * (1 : ℂ) := by
      have h := h4.2
      dsimp only [f] at h
      rw [hcore4, hstar4, hmu2, h4_eq] at h
      simp only [Nat.cast_ofNat] at h
      have h2s0 : ((2 : ℂ) ^ s) ≠ 0 := pow_ne_zero s (by norm_num)
      calc
        (1 : ℂ) = (-1 : ℂ) / ((2 : ℂ) ^ s) * (2 * ((2 : ℂ) ^ s) *
              ∑' m : ℕ, b (m + 1) * Complex.cohenRamanujanSum s 2 (((m + 1) ^ s : ℕ) : ℤ)) := h
        _ = 2 * (((2 : ℂ) ^ s) / ((2 : ℂ) ^ s)) *
              (- ∑' m : ℕ, b (m + 1) * Complex.cohenRamanujanSum s 2 (((m + 1) ^ s : ℕ) : ℤ)) := by
            ring
        _ = 2 * (1 : ℂ) := by rw [div_self h2s0, mul_one, ← hf2]; ring
    norm_num at hf4

/-- Disproof of the literal `th:CR-exp-in-other-var` (`main.tex:282-284`) even when `b` is
restricted to vanish on non-squarefree positive integers. -/
theorem exists_crSeries_not_crPrimeSeriesLiteral_squarefree {s : ℕ} (hs : 1 ≤ s) :
    ∃ (f a : ℕ → ℂ), HasCRSeries s f a ∧
      ¬ ∃ b : ℕ → ℂ, (∀ m : ℕ, 1 ≤ m → ¬ Squarefree m → b m = 0) ∧
        HasCRPrimeSeriesLiteral s f b := by
  obtain ⟨f, a, hcr, hno⟩ := exists_crSeries_not_crPrimeSeriesLiteral hs
  exact ⟨f, a, hcr, fun ⟨b, _, hb⟩ ↦ hno ⟨b, hb⟩⟩

/-- Uniform bound on $c_k^{(s)}(n^s)$ independent of $k$: for $1 \le s$ and $1 \le n$,
$\|c_k^{(s)}(n^s)\| \le \sum_{d \mid n} d^s$. -/
theorem norm_cohenRamanujanSum_pow_le_sum_divisors {s : ℕ} (hs : 1 ≤ s) (k : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.cohenRamanujanSum s k ((n ^ s : ℕ) : ℤ)‖ ≤
      ∑ d ∈ n.divisors, (d ^ s : ℝ) := by
  rw [Complex.cohenRamanujanSum_eq_int, Complex.norm_intCast, Nat.cast_pow,
    Int.cohenRamanujanSum_pow_right hs]
  have hn0 : n ≠ 0 := by omega
  rw [Int.cast_sum]
  simp only [Int.cast_mul, Int.cast_natCast]
  simp only [Nat.cast_pow]
  calc
    |∑ d ∈ k.divisors.filter (· ∣ n), (μ (k / d) : ℝ) * (d ^ s : ℝ)|
      ≤ ∑ d ∈ k.divisors.filter (· ∣ n), |(μ (k / d) : ℝ) * (d ^ s : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ k.divisors.filter (· ∣ n), (d ^ s : ℝ) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (a := (d ^ s : ℝ)) (pow_nonneg (Nat.cast_nonneg d) s)]
        have hmu : |(μ (k / d) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        calc
          |(μ (k / d) : ℝ)| * (d ^ s : ℝ) ≤ 1 * (d ^ s : ℝ) :=
              mul_le_mul_of_nonneg_right hmu (pow_nonneg (Nat.cast_nonneg d) s)
          _ = (d ^ s : ℝ) := one_mul _
    _ ≤ ∑ d ∈ n.divisors, (d ^ s : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ pow_nonneg (Nat.cast_nonneg _) s
        intro d hd
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hn0⟩

/-- Forward implication of repaired `\label{th:CR-exp-in-other-var}` (`main.tex:282-284`):
if $f$ has an absolutely convergent $CR$-series with coefficient $a$, then setting
$b(k) = \mu(k) a(k)$ yields a squarefree-supported $CR'$-series expansion for $f$. -/
theorem crPrimeSeries_of_crSeries {s : ℕ} (hs : 1 ≤ s) {f a : ℕ → ℂ} (hcr : HasCRSeries s f a) :
    let b : ℕ → ℂ := fun k ↦ (μ k : ℂ) * a k
    (∀ m : ℕ, 1 ≤ m → ¬ Squarefree m → b m = 0) ∧ HasCRPrimeSeries s f b := by
  intro b
  refine ⟨fun m _ hm ↦ by simp [b, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hm], ?_⟩
  intro n hn
  have hstar_pos : 1 ≤ starPart n := starPart_pos hn
  have ha_abs := (hcr.2 n hn).1
  have ha_eq := (hcr.2 n hn).2
  have hb_term : ∀ m : ℕ,
      b (m + 1) * ((μ (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
        Complex.cohenRamanujanSum s n ((((m + 1) * starPart n) ^ s : ℕ) : ℤ)) =
      a (m + 1) * Complex.cohenRamanujanSum s (m + 1) ((n ^ s : ℕ) : ℤ) := by
    intro m
    by_cases hsq : Squarefree (m + 1)
    · have hm_core : core (m + 1) = m + 1 := core_eq_self_of_squarefree hsq
      have hm_star : starPart (m + 1) = 1 := starPart_of_squarefree hsq
      have hrec := cohenRamanujanSum_reciprocity hs (by omega : 1 ≤ m + 1) hn
      rw [hm_core, hm_star, one_pow, mul_one, Nat.cast_one, one_pow, div_one, ← mul_pow] at hrec
      dsimp only [b]
      rw [← hrec]
      calc
        (μ (m + 1) : ℂ) * a (m + 1) *
            ((μ (m + 1) : ℂ) * Complex.cohenRamanujanSum s (m + 1) ((n ^ s : ℕ) : ℤ))
          = ((μ (m + 1) : ℂ) * (μ (m + 1) : ℂ)) *
              (a (m + 1) * Complex.cohenRamanujanSum s (m + 1) ((n ^ s : ℕ) : ℤ)) := by ring
        _ = a (m + 1) * Complex.cohenRamanujanSum s (m + 1) ((n ^ s : ℕ) : ℤ) := by
            rw [moebius_cast_sq_of_squarefree' hsq, one_mul]
    · simp [b, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq,
        hcr.1 (m + 1) (by omega) hsq]
  have hmult_abs : Summable (fun m : ℕ ↦
      ‖b (m + 1) * ((μ (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
        Complex.cohenRamanujanSum s n ((((m + 1) * starPart n) ^ s : ℕ) : ℤ))‖) := by
    refine ha_abs.congr fun m ↦ ?_
    rw [hb_term m]
  let pre := (μ (core n) : ℂ) / ((starPart n : ℂ) ^ s)
  have hpre0 : pre ≠ 0 := by
    have hmu0 : (μ (core n) : ℂ) ≠ 0 := by
      intro h0
      have h1 := moebius_cast_sq_of_squarefree' (squarefree_core n)
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have hsp0 : ((starPart n : ℂ) ^ s) ≠ 0 :=
      pow_ne_zero s (Nat.cast_ne_zero.mpr (starPart_ne_zero hn))
    exact div_ne_zero hmu0 hsp0
  have hb_no_pre_abs : Summable (fun m : ℕ ↦
      ‖b (m + 1) * Complex.cohenRamanujanSum s n ((((m + 1) * starPart n) ^ s : ℕ) : ℤ)‖) := by
    have hscaled := hmult_abs.mul_left (‖pre‖⁻¹)
    refine hscaled.congr fun m ↦ ?_
    rw [← norm_inv, ← norm_mul]
    congr 1
    calc
      pre⁻¹ * (b (m + 1) * (pre *
          Complex.cohenRamanujanSum s n ((((m + 1) * starPart n) ^ s : ℕ) : ℤ)))
        = (pre⁻¹ * pre) * (b (m + 1) *
            Complex.cohenRamanujanSum s n ((((m + 1) * starPart n) ^ s : ℕ) : ℤ)) := by ring
      _ = b (m + 1) * Complex.cohenRamanujanSum s n ((((m + 1) * starPart n) ^ s : ℕ) : ℤ) := by
          rw [inv_mul_cancel₀ hpre0, one_mul]
  let φ : ℕ → ℕ := fun m ↦ (m + 1) * starPart n - 1
  have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦ by
    have h1 : 1 ≤ (m₁ + 1) * starPart n := Nat.mul_pos (by omega) hstar_pos
    have h2 : 1 ≤ (m₂ + 1) * starPart n := Nat.mul_pos (by omega) hstar_pos
    dsimp only [φ] at h
    have hm : (m₁ + 1) * starPart n = (m₂ + 1) * starPart n := by omega
    exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_right hstar_pos hm)
  have habs_norm : Summable (fun k : ℕ ↦
      ‖divIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
        Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)‖) := by
    have hnot_range : ∀ k : ℕ, k ∉ Set.range φ →
        ‖divIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
          Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)‖ = 0 := by
      intro k hnot
      have hndvd : ¬ starPart n ∣ k + 1 := by
        intro ⟨m, hm⟩
        have hm1 : 1 ≤ m := by
          rcases eq_or_ne m 0 with rfl | hm0
          · simp at hm
          · exact Nat.pos_of_ne_zero hm0
        exact hnot ⟨m - 1, by dsimp only [φ]; rw [Nat.sub_add_cancel hm1, mul_comm, ← hm]; omega⟩
      simp [divIndicator_apply, hndvd]
    rw [← hφ_inj.summable_iff hnot_range]
    refine hb_no_pre_abs.congr fun m ↦ ?_
    dsimp only [φ, Function.comp_def]
    have hge : 1 ≤ (m + 1) * starPart n := Nat.mul_pos (by omega) hstar_pos
    rw [Nat.sub_add_cancel hge, divIndicator_apply, ite_eq_left (dvd_mul_left (starPart n) (m + 1)),
      one_mul, Nat.mul_div_cancel (m + 1) hstar_pos]
  refine ⟨habs_norm, ?_⟩
  have hsupp_c : Function.support (fun k : ℕ ↦
      divIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
        Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)) ⊆ Set.range φ := by
    intro k hk
    rw [Function.mem_support, ne_eq] at hk
    by_contra hnot
    apply hk
    have hndvd : ¬ starPart n ∣ k + 1 := by
      intro ⟨m, hm⟩
      have hm1 : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hm
        · exact Nat.pos_of_ne_zero hm0
      exact hnot ⟨m - 1, by dsimp only [φ]; rw [Nat.sub_add_cancel hm1, mul_comm, ← hm]; omega⟩
    simp [divIndicator_apply, hndvd]
  rw [ha_eq, ← hφ_inj.tsum_eq hsupp_c, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  dsimp only [φ]
  have hge : 1 ≤ (m + 1) * starPart n := Nat.mul_pos (by omega) hstar_pos
  rw [Nat.sub_add_cancel hge, divIndicator_apply, ite_eq_left (dvd_mul_left (starPart n) (m + 1)),
    one_mul, Nat.mul_div_cancel (m + 1) hstar_pos]
  calc
    a (m + 1) * Complex.cohenRamanujanSum s (m + 1) ((n ^ s : ℕ) : ℤ)
      = b (m + 1) * ((μ (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
          Complex.cohenRamanujanSum s n ((((m + 1) * starPart n) ^ s : ℕ) : ℤ)) :=
        (hb_term m).symm
    _ = (μ (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
          (b (m + 1) * Complex.cohenRamanujanSum s n ((((m + 1) * starPart n) ^ s : ℕ) : ℤ)) := by
        ring

/-- Backward implication of repaired `\label{th:CR-exp-in-other-var}` (`main.tex:282-284`):
if $f$ has an absolutely convergent repaired $CR'$-series with arbitrary coefficient $b$, then
$a(k) = \mu(k) \sum_{\overline{m} = k} b(m)$ (for squarefree $k$) yields an absolutely convergent
$CR$-series expansion for $f$. -/
theorem crSeries_of_crPrimeSeries {s : ℕ} (hs : 1 ≤ s) {f b : ℕ → ℂ}
    (hcr : HasCRPrimeSeries s f b) :
    let a : ℕ → ℂ := fun k ↦
      if Squarefree k then (μ k : ℂ) * ∑' m : {m : ℕ // core (m + 1) = k}, b (m + 1) else 0
    HasCRSeries s f a := by
  intro a
  have h1 := hcr 1 le_rfl
  have hb_abs : Summable (fun m : ℕ ↦ ‖b (m + 1)‖) := by
    refine h1.1.congr fun m ↦ ?_
    simp [starPart_one, divIndicator_apply, Complex.cohenRamanujanSum_one_middle hs]
  refine ⟨fun k _ hnsq ↦ by simp [a, hnsq], fun n hn ↦ ?_⟩
  let C : ℝ := ∑ d ∈ n.divisors, (d ^ s : ℝ)
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) s
  let fiber : ℕ → ℕ := fun m ↦ core (m + 1) - 1
  have hfib_iff : ∀ m k : ℕ, fiber m = k ↔ core (m + 1) = k + 1 := fun m k ↦ by
    have hc := core_pos (m + 1)
    dsimp only [fiber]
    omega
  have hfib_norm : Summable (fun k : ℕ ↦ ∑' m : fiber ⁻¹' {k}, ‖b (m + 1)‖) :=
    (hb_abs.hasSum.tsum_fiberwise fiber).summable
  have ha_abs : Summable (fun k : ℕ ↦
      ‖a (k + 1) * Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ)‖) := by
    refine (hfib_norm.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    by_cases hsq : Squarefree (k + 1)
    · have ha_bound : ‖a (k + 1)‖ ≤ ∑' m : fiber ⁻¹' {k}, ‖b (m + 1)‖ := by
        dsimp only [a]
        rw [ite_eq_left hsq, norm_mul, Complex.norm_intCast]
        have hmu1 : |(μ (k + 1) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        let e : {m : ℕ // core (m + 1) = k + 1} ≃ (fiber ⁻¹' {k}) :=
          { toFun := fun x ↦ ⟨x.1, (hfib_iff x.1 k).mpr x.2⟩
            invFun := fun x ↦ ⟨x.1, (hfib_iff x.1 k).mp x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have htsum_b : (∑' m : {m : ℕ // core (m + 1) = k + 1}, b (m.1 + 1)) =
            ∑' m : fiber ⁻¹' {k}, b (m.1 + 1) :=
          e.tsum_eq (fun m : fiber ⁻¹' {k} ↦ b (m.1 + 1))
        rw [htsum_b]
        have hsub_abs : Summable (fun m : fiber ⁻¹' {k} ↦ ‖b (m.1 + 1)‖) :=
          hb_abs.comp_injective Subtype.coe_injective
        calc
          |(μ (k + 1) : ℝ)| * ‖∑' m : fiber ⁻¹' {k}, b (m.1 + 1)‖
            ≤ 1 * ‖∑' m : fiber ⁻¹' {k}, b (m.1 + 1)‖ :=
              mul_le_mul_of_nonneg_right hmu1 (norm_nonneg _)
          _ = ‖∑' m : fiber ⁻¹' {k}, b (m.1 + 1)‖ := one_mul _
          _ ≤ ∑' m : fiber ⁻¹' {k}, ‖b (m.1 + 1)‖ := norm_tsum_le_tsum_norm hsub_abs
      have hc_bound := norm_cohenRamanujanSum_pow_le_sum_divisors hs (k + 1) hn
      rw [norm_mul, mul_comm C]
      exact mul_le_mul ha_bound hc_bound (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
    · simp only [a, ite_eq_right hsq, zero_mul, norm_zero]
      exact mul_nonneg hC_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)
  refine ⟨ha_abs, ?_⟩
  let g : ℕ → ℂ := fun m ↦ b (m + 1) *
    ((μ (core (m + 1)) : ℂ) * Complex.cohenRamanujanSum s (core (m + 1)) ((n ^ s : ℕ) : ℤ))
  have hg_abs : Summable (fun m : ℕ ↦ ‖g m‖) := by
    refine (hb_abs.mul_right C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    dsimp only [g]
    rw [norm_mul, norm_mul, Complex.norm_intCast]
    have hmu1 : |(μ (core (m + 1)) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hc_bound := norm_cohenRamanujanSum_pow_le_sum_divisors hs (core (m + 1)) hn
    calc
      ‖b (m + 1)‖ * (|(μ (core (m + 1)) : ℝ)| *
          ‖Complex.cohenRamanujanSum s (core (m + 1)) ((n ^ s : ℕ) : ℤ)‖)
        ≤ ‖b (m + 1)‖ * (1 * C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hmu1 hc_bound (norm_nonneg _) (by positivity))
            (norm_nonneg _)
      _ = ‖b (m + 1)‖ * C := by rw [one_mul]
  have hg_sum : Summable g := hg_abs.of_norm
  have hfib_g : ∑' m : ℕ, g m =
      ∑' k : ℕ, a (k + 1) * Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ) := by
    rw [← (hg_sum.hasSum.tsum_fiberwise fiber).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    by_cases hsq : Squarefree (k + 1)
    · let e : {m : ℕ // core (m + 1) = k + 1} ≃ (fiber ⁻¹' {k}) :=
        { toFun := fun x ↦ ⟨x.1, (hfib_iff x.1 k).mpr x.2⟩
          invFun := fun x ↦ ⟨x.1, (hfib_iff x.1 k).mp x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have htsum_g : (∑' m : fiber ⁻¹' {k}, g m.1) =
          ∑' x : {m : ℕ // core (m + 1) = k + 1}, g x.1 :=
        (e.tsum_eq (fun m : fiber ⁻¹' {k} ↦ g m.1)).symm
      have hcongr : ∑' x : {m : ℕ // core (m + 1) = k + 1}, g x.1 =
          ∑' x : {m : ℕ // core (m + 1) = k + 1},
            b (x.1 + 1) * ((μ (k + 1) : ℂ) *
              Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ)) :=
        tsum_congr fun x ↦ by dsimp only [g]; rw [x.2]
      rw [htsum_g, hcongr, tsum_mul_right]
      dsimp only [a]
      rw [ite_eq_left hsq]
      ring
    · have hempty : IsEmpty (fiber ⁻¹' {k}) := ⟨fun ⟨m, hm⟩ ↦ by
        have hcore := (hfib_iff m k).mp hm
        exact hsq (hcore ▸ squarefree_core (m + 1))⟩
      simp [a, hsq]
  rw [← hfib_g]
  have hg_recip : ∀ m : ℕ, g m =
      (μ (core n) : ℂ) / ((starPart n : ℂ) ^ s) *
        (b (m + 1) * Complex.cohenRamanujanSum s n ((((m + 1) * starPart n) ^ s : ℕ) : ℤ)) := by
    intro m
    dsimp only [g]
    have hstar_m : (starPart (m + 1) : ℂ) ^ s ≠ 0 :=
      pow_ne_zero s (Nat.cast_ne_zero.mpr (starPart_ne_zero (by omega : 1 ≤ m + 1)))
    have hrec := cohenRamanujanSum_reciprocity hs (by omega : 1 ≤ m + 1) hn
    rw [Nat.cast_mul, cohenRamanujanSum_mul_starPart_pow hs (by omega : 1 ≤ m + 1)
      ((n ^ s : ℕ) : ℤ), Nat.cast_pow, ← mul_assoc, div_mul_cancel₀ _ hstar_m, ← mul_pow] at hrec
    rw [hrec]
    ring
  have hstar_pos : 1 ≤ starPart n := starPart_pos hn
  let φ : ℕ → ℕ := fun m ↦ (m + 1) * starPart n - 1
  have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦ by
    have h1 : 1 ≤ (m₁ + 1) * starPart n := Nat.mul_pos (by omega) hstar_pos
    have h2 : 1 ≤ (m₂ + 1) * starPart n := Nat.mul_pos (by omega) hstar_pos
    dsimp only [φ] at h
    have hm : (m₁ + 1) * starPart n = (m₂ + 1) * starPart n := by omega
    exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_right hstar_pos hm)
  have hsupp : Function.support (fun k : ℕ ↦
      divIndicator (starPart n) (k + 1) * b ((k + 1) / starPart n) *
        Complex.cohenRamanujanSum s n (((k + 1) ^ s : ℕ) : ℤ)) ⊆ Set.range φ := by
    intro k hk
    rw [Function.mem_support, ne_eq] at hk
    by_contra hnot
    apply hk
    have hndvd : ¬ starPart n ∣ k + 1 := by
      intro ⟨m, hm⟩
      have hm1 : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hm
        · exact Nat.pos_of_ne_zero hm0
      exact hnot ⟨m - 1, by dsimp only [φ]; rw [Nat.sub_add_cancel hm1, mul_comm, ← hm]; omega⟩
    simp [divIndicator_apply, hndvd]
  have hfn := (hcr n hn).2
  rw [hfn, ← hφ_inj.tsum_eq hsupp, ← tsum_mul_left]
  symm
  refine tsum_congr fun m ↦ ?_
  dsimp only [φ]
  have hge : 1 ≤ (m + 1) * starPart n := Nat.mul_pos (by omega) hstar_pos
  rw [Nat.sub_add_cancel hge, divIndicator_apply, ite_eq_left (dvd_mul_left (starPart n) (m + 1)),
    one_mul, Nat.mul_div_cancel (m + 1) hstar_pos, hg_recip m]

/-- **Repaired equivalence theorem (`main.tex:282-284`)**:
an arithmetical function $f$ admits an absolutely convergent $CR$-series expansion in the first
variable if and only if it admits an absolutely convergent repaired $CR'$-series expansion in the
second variable (using `divIndicator`). -/
theorem crSeries_iff_crPrimeSeries {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℂ) :
    (∃ a : ℕ → ℂ, HasCRSeries s f a) ↔ ∃ b : ℕ → ℂ, HasCRPrimeSeries s f b :=
  ⟨fun ⟨_, ha⟩ ↦ ⟨_, (crPrimeSeries_of_crSeries hs ha).2⟩,
    fun ⟨_, hb⟩ ↦ ⟨_, crSeries_of_crPrimeSeries hs hb⟩⟩

/-- Squarefree-supported variant of `\label{th:CR-exp-in-other-var}`: $f$ admits an absolutely
convergent $CR$-series expansion if and only if it admits an absolutely convergent repaired
$CR'$-series expansion whose coefficients $b(m)$ vanish on non-squarefree positive integers. -/
theorem crSeries_iff_crPrimeSeries_squarefree {s : ℕ} (hs : 1 ≤ s) (f : ℕ → ℂ) :
    (∃ a : ℕ → ℂ, HasCRSeries s f a) ↔
      ∃ b : ℕ → ℂ, (∀ m : ℕ, 1 ≤ m → ¬ Squarefree m → b m = 0) ∧
        HasCRPrimeSeries s f b :=
  ⟨fun ⟨_, ha⟩ ↦ ⟨_, crPrimeSeries_of_crSeries hs ha⟩,
    fun ⟨_, _, hb⟩ ↦ ⟨_, crSeries_of_crPrimeSeries hs hb⟩⟩

end CRPrimeEquivalence

end Papers.arxiv_2312_05938
