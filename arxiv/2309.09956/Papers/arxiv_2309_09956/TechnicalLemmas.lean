module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, Mehdi Mhalla, Simon
   Perdrix, "Small k-pairable states", arXiv:2309.09956, https://arxiv.org/abs/2309.09956.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Technical Analytic, Combinatorial, and Union-Bound Lemmas

This module formalizes the union bound (Lemma 1 / `lemma:unionbound`) and appendix technical lemmas
(Lemma 3 / `lemma:technical1` and Lemma 4 / `lemma:technical2`), together with the elementary
factorial and binary-entropy binomial bounds used in Propositions 4 and 8 of Nathan Claudet,
Mehdi Mhalla, and Simon Perdrix, *Small $k$-pairable states* (`arXiv:2309.09956`).

## Main results

* `Papers.arxiv_2309_09956.unionBound_compl_pos`: Lemma 1 (`lemma:unionbound`, `main.tex:310-317`)
  — if `d` bad events each have probability at most `p` and `d * p < 1`, their joint complement has
  strictly positive probability.
* `Papers.arxiv_2309_09956.technical1_maximizer` & `technical1_unique_maximizer`:
  `x = 2 / (c + 2)` uniquely maximizes `x ↦ x ^ 2 * (1 - x) ^ c` on `[0, 1]` for every `c > 0`
  (`lemma:technical1`, `main.tex:642-648`).
* `Papers.arxiv_2309_09956.technical1_lower_bound`: sharp repaired inequality
  `4 * exp (-2) / (c + 2) ^ 2 < (2 / (c + 2)) ^ 2 * (1 - 2 / (c + 2)) ^ c` for `c > 0`.
* `Papers.arxiv_2309_09956.technical1_literal_false`: disproof of the reversed `≤` sign printed
  in `lemma:technical1` (`main.tex:643`), for every `c > 0`.
* `Papers.arxiv_2309_09956.choose_mul_choose_two_le_choose_succ`: Lemma 4 (`lemma:technical2`,
  `main.tex:650-667`).
* `Papers.arxiv_2309_09956.choose_le_exp_mul_binEntropy`: standard binary-entropy upper bound on
  binomial coefficients (`main.tex:572`).
* `Papers.arxiv_2309_09956.factorial_ge_pow_div_exp`: Stirling-type lower bound
  `k ^ k / exp (k - 1) ≤ k!` (`main.tex:446`).
-/

public section

namespace Papers.arxiv_2309_09956

open MeasureTheory Finset

section UnionBound

/-- **Lemma 1 (`lemma:unionbound`, `main.tex:310-317`)**: In any probability space, if finitely
many measurable bad events `A i` (`i ∈ s`) each satisfy `μ.real (A i) ≤ p` and `s.card * p < 1`,
then the event that none of the bad events occur has strictly positive probability. -/
theorem unionBound_compl_pos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) (A : ι → Set Ω)
    (hmeas : ∀ i ∈ s, MeasurableSet (A i)) {p : ℝ} (hp : ∀ i ∈ s, μ.real (A i) ≤ p)
    (hdp : (s.card : ℝ) * p < 1) :
    0 < μ.real (⋂ i ∈ s, (A i)ᶜ) := by
  have hcompl : (⋂ i ∈ s, (A i)ᶜ) = (⋃ i ∈ s, A i)ᶜ := by
    ext ω; simp
  rw [hcompl, probReal_compl_eq_one_sub (Finset.measurableSet_biUnion s hmeas)]
  have hunion : μ.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ.real (A i) :=
    measureReal_biUnion_finset_le s A
  have hsum : ∑ i ∈ s, μ.real (A i) ≤ (s.card : ℝ) * p := by
    calc ∑ i ∈ s, μ.real (A i)
        ≤ ∑ _i ∈ s, p := Finset.sum_le_sum fun i hi => hp i hi
      _ = (s.card : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Existence corollary of Lemma 1 (`lemma:unionbound`): under the union-bound hypotheses, there
exists an outcome avoiding all bad events `A i` (`i ∈ s`). -/
theorem exists_not_mem_of_unionBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) (A : ι → Set Ω)
    (hmeas : ∀ i ∈ s, MeasurableSet (A i)) {p : ℝ} (hp : ∀ i ∈ s, μ.real (A i) ≤ p)
    (hdp : (s.card : ℝ) * p < 1) :
    ∃ ω : Ω, ∀ i ∈ s, ω ∉ A i := by
  have hpos := unionBound_compl_pos μ s A hmeas hp hdp
  have hne : (⋂ i ∈ s, (A i)ᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨ω, hω⟩ := hne
  exact ⟨ω, by simpa using hω⟩

end UnionBound

section TechnicalLemma1

/-- First part of **Lemma 3 (`lemma:technical1`, `main.tex:642-648`)**: for `c > 0`, the point
`x = 2 / (c + 2)` strictly maximizes `x ↦ x ^ 2 * (1 - x) ^ c` on `[0, 1]`. -/
theorem technical1_unique_maximizer {c : ℝ} (hc : 0 < c) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hne : x ≠ 2 / (c + 2)) :
    x ^ 2 * (1 - x) ^ c < (2 / (c + 2)) ^ 2 * (1 - 2 / (c + 2)) ^ c := by
  set x₀ : ℝ := 2 / (c + 2)
  have hc2 : 0 < c + 2 := by linarith
  have hx₀_pos : 0 < x₀ := by positivity
  have h1mx₀_eq : 1 - x₀ = c / (c + 2) := by
    dsimp only [x₀]; field_simp; ring
  have h1mx₀_pos : 0 < 1 - x₀ := by rw [h1mx₀_eq]; positivity
  have hrhs_pos : 0 < x₀ ^ 2 * (1 - x₀) ^ c := by positivity
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp [hrhs_pos]
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt1
  · simp [Real.zero_rpow (ne_of_gt hc), hrhs_pos]
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
  have hlhs_pos : 0 < x ^ 2 * (1 - x) ^ c := by positivity
  rw [← Real.log_lt_log_iff hlhs_pos hrhs_pos]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_rpow h1mx_pos, Real.log_rpow h1mx₀_pos]
  have h1 : Real.log (x / x₀) < x / x₀ - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hx_pos hx₀_pos)
      (fun h => hne ((div_eq_one_iff_eq (ne_of_gt hx₀_pos)).mp h))
  have h2 : Real.log ((1 - x) / (1 - x₀)) ≤ (1 - x) / (1 - x₀) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1mx_pos h1mx₀_pos)
  rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt hx₀_pos)] at h1
  rw [Real.log_div (ne_of_gt h1mx_pos) (ne_of_gt h1mx₀_pos)] at h2
  have hlin : 2 * (x / x₀ - 1) + c * ((1 - x) / (1 - x₀) - 1) = 0 := by
    rw [h1mx₀_eq]; dsimp only [x₀]; field_simp; ring
  have hcomb : 2 * (Real.log x - Real.log x₀) +
      c * (Real.log (1 - x) - Real.log (1 - x₀)) < 0 := by
    nlinarith
  push_cast
  linarith

/-- Non-strict maximizer claim in Lemma 3 (`lemma:technical1`, `main.tex:642-648`). -/
theorem technical1_maximizer {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ^ 2 * (1 - x) ^ c ≤ (2 / (c + 2)) ^ 2 * (1 - 2 / (c + 2)) ^ c := by
  by_cases hEq : x = 2 / (c + 2)
  · rw [hEq]
  · exact le_of_lt (technical1_unique_maximizer hc hx hEq)

/-- Sharp repaired second part of **Lemma 3 (`lemma:technical1`, `main.tex:642-648`)**:
for every `c > 0`, `4 * exp (-2) / (c + 2) ^ 2 < (2 / (c + 2)) ^ 2 * (1 - 2 / (c + 2)) ^ c`.
(This is the direction used in Propositions 3 and 7, `main.tex:454, 568`.) -/
theorem technical1_lower_bound {c : ℝ} (hc : 0 < c) :
    4 * Real.exp (-2) / (c + 2) ^ 2 < (2 / (c + 2)) ^ 2 * (1 - 2 / (c + 2)) ^ c := by
  have hc2 : 0 < c + 2 := by linarith
  have h1m : 1 - 2 / (c + 2) = c / (c + 2) := by field_simp; ring
  rw [h1m]
  have hrat_eq : (c + 2) / c = 1 + 2 / c := by field_simp
  have hlog : Real.log ((c + 2) / c) < 2 / c := by
    rw [hrat_eq]
    have hlt := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 / c)
      (ne_of_gt (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hc]))
    linarith
  have hexp_lt : Real.exp (-2) < (c / (c + 2)) ^ c := by
    rw [Real.rpow_def_of_pos (div_pos hc hc2)]
    apply Real.exp_lt_exp.mpr
    have hinv : Real.log (c / (c + 2)) = -Real.log ((c + 2) / c) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have hmul : c * Real.log ((c + 2) / c) < 2 := by
      calc c * Real.log ((c + 2) / c) < c * (2 / c) :=
            mul_lt_mul_of_pos_left hlog hc
        _ = 2 := by field_simp
    linarith
  have hcoef : 0 < (2 / (c + 2)) ^ 2 := by positivity
  calc 4 * Real.exp (-2) / (c + 2) ^ 2
      = (2 / (c + 2)) ^ 2 * Real.exp (-2) := by field_simp; ring
    _ < (2 / (c + 2)) ^ 2 * (c / (c + 2)) ^ c := mul_lt_mul_of_pos_left hexp_lt hcoef

/-- **Disproof of the literal inequality printed in Lemma 3 (`lemma:technical1`, `main.tex:643`)**:
the printed `f (2 / (c + 2)) ≤ 4 * exp (-2) / (c + 2) ^ 2` is false for every `c > 0`, since the
true inequality is strictly reversed (`technical1_lower_bound`). -/
theorem technical1_literal_false {c : ℝ} (hc : 0 < c) :
    ¬ ((2 / (c + 2)) ^ 2 * (1 - 2 / (c + 2)) ^ c ≤ 4 * Real.exp (-2) / (c + 2) ^ 2) :=
  not_le.mpr (technical1_lower_bound hc)

/-- Concrete ground witness for `technical1_literal_false` at `c = 2`. -/
theorem technical1_literal_false_at_two :
    ¬ ((2 / ((2 : ℝ) + 2)) ^ 2 * (1 - 2 / ((2 : ℝ) + 2)) ^ (2 : ℝ) ≤
        4 * Real.exp (-2) / ((2 : ℝ) + 2) ^ 2) :=
  technical1_literal_false (by norm_num)

/-- Integer-exponent corollary of `technical1_lower_bound` used directly in Propositions 3 and 7:
for `n ≥ 3`, `4 * exp (-2) / n ^ 2 < (2 / n) ^ 2 * (1 - 2 / n) ^ (n - 2)`. -/
theorem technical1_nat_lower_bound {n : ℕ} (hn : 3 ≤ n) :
    4 * Real.exp (-2) / (n : ℝ) ^ 2 <
      (2 / (n : ℝ)) ^ 2 * (1 - 2 / (n : ℝ)) ^ (n - 2) := by
  have hc : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
    have : 0 < n - 2 := by omega
    exact_mod_cast this
  have hadd : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by
    have : (n - 2) + 2 = n := by omega
    exact_mod_cast this
  have h := technical1_lower_bound hc
  rw [hadd, Real.rpow_natCast] at h
  exact h

end TechnicalLemma1

section TechnicalLemma2

/-- **Lemma 4 (`lemma:technical2`, `main.tex:650-667`)**: for any `k` and `m > k.choose 2`,
`(m * (k + 1)).choose k * k.choose 2 ≤ (m * (k + 1)).choose (k + 1)`.
(In particular this holds for all `k > 1`, `m > k.choose 2` as stated in `main.tex:652`.) -/
theorem choose_mul_choose_two_le_choose_succ {k m : ℕ} (hm : k.choose 2 < m) :
    (m * (k + 1)).choose k * k.choose 2 ≤ (m * (k + 1)).choose (k + 1) := by
  have hk1 : 0 < k + 1 := Nat.succ_pos k
  refine Nat.le_of_mul_le_mul_right ?_ hk1
  rw [Nat.choose_succ_right_eq, mul_assoc]
  apply Nat.mul_le_mul_left
  have h1 : (k.choose 2 + 1) * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right _ hm
  have h2 : k.choose 2 * (k + 1) + (k + 1) ≤ m * (k + 1) := by
    simpa [Nat.add_mul, one_mul] using h1
  omega

end TechnicalLemma2

section CombinatorialBounds

/-- Standard binary-entropy upper bound on binomial coefficients (`main.tex:572`):
for `0 < N` and `r ≤ N`, `N.choose r ≤ exp (N * binEntropy (r / N))`. -/
theorem choose_le_exp_mul_binEntropy {N r : ℕ} (hN : 0 < N) (hrN : r ≤ N) :
    (N.choose r : ℝ) ≤ Real.exp ((N : ℝ) * Real.binEntropy ((r : ℝ) / (N : ℝ))) := by
  rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr0
  · simp [Real.binEntropy_zero]
  rcases eq_or_lt_of_le hrN with rfl | hrlt
  · have hr_ne : (r : ℝ) ≠ 0 := by positivity
    simp [div_self hr_ne, Real.binEntropy_one]
  set p : ℝ := (r : ℝ) / (N : ℝ)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := (div_lt_one (by positivity : (0 : ℝ) < N)).mpr (by exact_mod_cast hrlt)
  have h1mp0 : 0 < 1 - p := sub_pos.mpr hp1
  have hbinom : (N.choose r : ℝ) * p ^ r * (1 - p) ^ (N - r) ≤ 1 := by
    have hsum := add_pow p (1 - p) N
    rw [add_sub_cancel, one_pow] at hsum
    have hmem : r ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hrN)
    have hle := Finset.single_le_sum (s := Finset.range (N + 1))
      (f := fun m => p ^ m * (1 - p) ^ (N - m) * (N.choose m : ℝ))
      (fun m _ => by positivity) hmem
    linarith
  have hexp_eq : p ^ r * (1 - p) ^ (N - r) = Real.exp (-((N : ℝ) * Real.binEntropy p)) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hNr : ((N - r : ℕ) : ℝ) = (N : ℝ) - (r : ℝ) := Nat.cast_sub hrN
    have hcalc : -((N : ℝ) * (-(p * Real.log p) + -((1 - p) * Real.log (1 - p)))) =
        Real.log p * (r : ℝ) + Real.log (1 - p) * ((N - r : ℕ) : ℝ) := by
      rw [hNr]; dsimp only [p]; field_simp; ring
    rw [show -((N : ℝ) * (-p * Real.log p + -(1 - p) * Real.log (1 - p))) =
        Real.log p * (r : ℝ) + Real.log (1 - p) * ((N - r : ℕ) : ℝ) by linarith [hcalc],
      Real.exp_add, ← Real.rpow_def_of_pos hp0, ← Real.rpow_def_of_pos h1mp0,
      Real.rpow_natCast, Real.rpow_natCast]
  have hprod_le : (N.choose r : ℝ) * Real.exp (-((N : ℝ) * Real.binEntropy p)) ≤ 1 := by
    rw [← hexp_eq]; linarith
  have hexp_pos : 0 < Real.exp ((N : ℝ) * Real.binEntropy p) := Real.exp_pos _
  calc (N.choose r : ℝ)
      = (N.choose r : ℝ) * Real.exp (-((N : ℝ) * Real.binEntropy p)) *
          Real.exp ((N : ℝ) * Real.binEntropy p) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp ((N : ℝ) * Real.binEntropy p) :=
        mul_le_mul_of_nonneg_right hprod_le (le_of_lt hexp_pos)
    _ = Real.exp ((N : ℝ) * Real.binEntropy p) := one_mul _

/-- Elementary upper bound `m * binEntropy (1 / m) ≤ log m + 1` for every `m ≥ 2`
(used in Proposition 7, `main.tex:577`). -/
theorem mul_binEntropy_inv_le_log_add_one {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) * Real.binEntropy ((m : ℝ)⁻¹) ≤ Real.log (m : ℝ) + 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  have h1 : (m : ℝ) * (-(m : ℝ)⁻¹ * Real.log ((m : ℝ)⁻¹)) = Real.log (m : ℝ) := by
    rw [Real.log_inv]; field_simp
  have h2 : (m : ℝ) * (-(1 - (m : ℝ)⁻¹) * Real.log (1 - (m : ℝ)⁻¹)) ≤ 1 := by
    have h1m_eq : 1 - (m : ℝ)⁻¹ = ((m : ℝ) - 1) / (m : ℝ) := by field_simp
    have h1m_pos : 0 < 1 - (m : ℝ)⁻¹ := by rw [h1m_eq]; positivity
    have hlog_le : -Real.log (1 - (m : ℝ)⁻¹) ≤ 1 / ((m : ℝ) - 1) := by
      have hinv_eq : (1 - (m : ℝ)⁻¹)⁻¹ = 1 + 1 / ((m : ℝ) - 1) := by
        rw [h1m_eq, inv_div]; field_simp; ring
      rw [← Real.log_inv, hinv_eq]
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((m : ℝ) - 1))
      linarith
    have hcoef_eq : (m : ℝ) * (1 - (m : ℝ)⁻¹) = (m : ℝ) - 1 := by field_simp
    calc (m : ℝ) * (-(1 - (m : ℝ)⁻¹) * Real.log (1 - (m : ℝ)⁻¹))
        = ((m : ℝ) * (1 - (m : ℝ)⁻¹)) * (-Real.log (1 - (m : ℝ)⁻¹)) := by ring
      _ = ((m : ℝ) - 1) * (-Real.log (1 - (m : ℝ)⁻¹)) := by rw [hcoef_eq]
      _ ≤ ((m : ℝ) - 1) * (1 / ((m : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hlog_le (le_of_lt hm1_pos)
      _ = 1 := by field_simp
  rw [mul_add, h1]
  linarith

/-- Elementary Stirling-type lower bound `k ^ k / exp (k - 1) ≤ k!` for all `k ≥ 1`
(`main.tex:446`). -/
theorem factorial_ge_pow_div_exp {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ k / Real.exp ((k : ℝ) - 1) ≤ (k.factorial : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hstep : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n ≤ Real.exp 1 := by
      have h1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
        push_cast; field_simp
      rw [h1]
      have hle : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
        have := Real.add_one_le_exp (1 / (n : ℝ)); linarith
      calc (1 + 1 / (n : ℝ)) ^ n
          ≤ (Real.exp (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hle n
        _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp 1 := by congr 1; field_simp
    have hpow : ((n + 1 : ℕ) : ℝ) ^ (n + 1) ≤
        ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ n * Real.exp 1 := by
      rw [pow_succ']
      have hdiv : ((n + 1 : ℕ) : ℝ) ^ n = (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n * (n : ℝ) ^ n := by
        rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      rw [hdiv]
      calc ((n + 1 : ℕ) : ℝ) * ((((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n * (n : ℝ) ^ n)
          ≤ ((n + 1 : ℕ) : ℝ) * (Real.exp 1 * (n : ℝ) ^ n) := by
            gcongr
        _ = ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ n * Real.exp 1 := by ring
    have hexp : Real.exp (((n + 1 : ℕ) : ℝ) - 1) = Real.exp ((n : ℝ) - 1) * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp, Nat.factorial_succ, Nat.cast_mul]
    rw [div_le_iff₀ (by positivity)]
    calc ((n + 1 : ℕ) : ℝ) ^ (n + 1)
        ≤ ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ n * Real.exp 1 := hpow
      _ = ((n + 1 : ℕ) : ℝ) * ((n : ℝ) ^ n / Real.exp ((n : ℝ) - 1)) *
            (Real.exp ((n : ℝ) - 1) * Real.exp 1) := by
          have : Real.exp ((n : ℝ) - 1) ≠ 0 := ne_of_gt (Real.exp_pos _)
          field_simp
      _ ≤ ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) *
            (Real.exp ((n : ℝ) - 1) * Real.exp 1) := by gcongr

end CombinatorialBounds

end Papers.arxiv_2309_09956

end
