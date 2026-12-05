module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Multinomial and Binomial Moments for the Prelimit Wright--Fisher Generator

This module formalizes the multinomial raw and centered moment identities, binomial fourth central
moment bounds, and binomial small-cell tail estimate from Anton Braverman and Han L. Gan,
*Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
comparison approach of Stein's method* (`arXiv:2312.10831v1`).

## Main declarations

* `integral_prod_distinct_multinomialMeasure`: general `m`-th order mixed product moment
  `𝔼[∏ r, k (idx r)] = N.descFactorial m * ∏ r, p (idx r)` for injective `idx`.
* `integral_prod_distinct_multinomialMeasure_le`: upper bound
  `𝔼[∏ r, k (idx r)] ≤ N ^ m * ∏ r, p (idx r)`.
* `integral_eval_multinomialMeasure`, `integral_sq_eval_multinomialMeasure`,
  `integral_mul_eval_multinomialMeasure_of_ne`, `integral_mul_three_eval_multinomialMeasure`,
  `integral_sq_mul_eval_multinomialMeasure_of_ne`, `integral_cube_eval_multinomialMeasure`:
  all six raw multinomial moment identities up to order `3`.
* `errataWitnessSimplex` and `multinomial_cube_moment_ne_paper_formula`: concrete three-category
  witness at `N = 1000` refuting the `- 2 N p_i` sign in the third-moment formula as printed.
* `abs_integral_centered_three_multinomialMeasure_le`: `1 / N ^ 2` bound on all centered third
  moments of the normalized multinomial vector `k / N - p`.
* `integral_sub_mean_pow_four_binomial` and `integral_sub_mean_pow_four_binomial_le`: exact fourth
  central moment of the binomial distribution `Bin(n, p)` and its `4 n ^ 2` bound.
* `binomial_le_div_prob_le`: polynomial-exponential upper bound on the lower binomial tail
  `Bin(N, q) {j | j / N ≤ M / N}`.

## Source correspondence

Corresponds to `Prelimit_WF.tex` (`arXiv:2312.10831v1`):

* `\label{lem:multimoments}` (lines 1418--1429): `integral_eval_multinomialMeasure`,
  `integral_sq_eval_multinomialMeasure`, `integral_mul_eval_multinomialMeasure_of_ne`,
  `integral_mul_three_eval_multinomialMeasure`,
  `integral_sq_mul_eval_multinomialMeasure_of_ne`, `integral_cube_eval_multinomialMeasure`.
* `\label{lem:moments}` (lines 1144--1155, 1430--1590):
  `abs_integral_centered_three_multinomialMeasure_le`,
  `integral_sub_mean_pow_four_binomial`, `integral_sub_mean_pow_four_binomial_le`.
* `\label{lem:binomialprob}` (lines 1228--1247): `binomial_le_div_prob_le`.

## Formalization notes

* In Lemma B.4 (`Prelimit_WF.tex`, line 1427), the third raw moment of a
  multinomial coordinate `X_i` is stated with final term `- 2 N p_i` in place of `+ N p_i` (the
  corresponding `- 2 / N ^ 2` term also appears on line 1472). Because
  `X_i ^ 3 = X_i (X_i - 1) (X_i - 2) + 3 X_i (X_i - 1) + X_i`, the exact coefficient of `N p_i` is
  `+ 1` (`+ N p_i`), proved in `integral_cube_eval_multinomialMeasure`. The witness
  `errataWitnessSimplex` (with `K = 3`, `N = 1000`, `β = (1, 1, 12)`, and initial state
  `u = (0, 0)`, satisfying `N > 100 K ^ 2`, `β_i > 0`, and `β_3 / 2 ≥ 6`) establishes
  `multinomial_cube_moment_ne_paper_formula`.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_10831

section Helpers

private lemma cast_descFactorial_eq_prod (n k : ℕ) :
    (n.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - i) := by
  by_cases hkn : k ≤ n
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := (Finset.mem_range.mp hi).le.trans hkn
    rw [Nat.cast_sub hi_le]
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    rw [Nat.descFactorial_of_lt hnk, Nat.cast_zero]
    symm
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hnk) ?_
    simp

private lemma cast_descFactorial_three (N : ℕ) :
    (N.descFactorial 3 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
  rw [cast_descFactorial_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one]
  push_cast
  ring

private lemma cast_descFactorial_four (N : ℕ) :
    (N.descFactorial 4 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) := by
  rw [cast_descFactorial_eq_prod, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one]
  push_cast
  ring

private lemma integral_prod_categorical_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (N : ℕ) (p : StdSimplex ℝ≥0 ι)
    {m : ℕ} (idx : Fin m → ι) :
    ∫ k, (∏ r : Fin m, (k (idx r) : ℝ)) ∂multinomialMeasure N p =
      ∑ f : Fin m → Fin N,
        ∫ ω, (∏ r : Fin m, if ω (f r) = idx r then (1 : ℝ) else 0)
          ∂Measure.pi (fun _ : Fin N ↦ categoricalMeasure p) := by
  let μ : Fin N → Measure ι := fun _ ↦ categoricalMeasure p
  let P : Measure (Fin N → ι) := Measure.pi μ
  have hind : iIndepFun (fun (t : Fin N) (ω : Fin N → ι) ↦ ω t) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hX : ∀ t : Fin N, HasLaw (fun ω : Fin N → ι ↦ ω t) (categoricalMeasure p) P :=
    fun t ↦ (measurePreserving_eval μ t).hasLaw
  have hlaw : HasLaw
      (fun (ω : Fin N → ι) (i : ι) ↦ (Finset.univ.filter fun t : Fin N ↦ ω t = i).card)
      (multinomialMeasure N p) P := by
    have hlaw' := hind.hasLaw_card_filter_multinomialMeasure hX Finset.univ
    rwa [Finset.card_univ, Fintype.card_fin] at hlaw'
  rw [← hlaw.map_eq, integral_map hlaw.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  have hexp (ω : Fin N → ι) :
      (∏ r : Fin m, (((Finset.univ.filter fun t : Fin N ↦ ω t = idx r).card : ℕ) : ℝ)) =
        ∑ f : Fin m → Fin N, ∏ r : Fin m, if ω (f r) = idx r then (1 : ℝ) else 0 := by
    calc
      (∏ r : Fin m, (((Finset.univ.filter fun t : Fin N ↦ ω t = idx r).card : ℕ) : ℝ)) =
          ∏ r : Fin m, ∑ t : Fin N, if ω t = idx r then (1 : ℝ) else 0 := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> simp
      _ = ∑ f : Fin m → Fin N, ∏ r : Fin m, if ω (f r) = idx r then (1 : ℝ) else 0 :=
        Fintype.prod_sum _
  simp_rw [hexp]
  exact integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite

private lemma integral_prod_indicator_pi_of_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (N : ℕ) (p : StdSimplex ℝ≥0 ι)
    {m : ℕ} (idx : Fin m → ι) {f : Fin m → Fin N} (hf : Function.Injective f) :
    ∫ ω, (∏ r : Fin m, if ω (f r) = idx r then (1 : ℝ) else 0)
        ∂Measure.pi (fun _ : Fin N ↦ categoricalMeasure p) =
      ∏ r : Fin m, (p.weights (idx r) : ℝ) := by
  let μ : Fin N → Measure ι := fun _ ↦ categoricalMeasure p
  let P : Measure (Fin N → ι) := Measure.pi μ
  have hind : iIndepFun (fun (t : Fin N) (ω : Fin N → ι) ↦ ω t) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hX : ∀ t : Fin N, HasLaw (fun ω : Fin N → ι ↦ ω t) (categoricalMeasure p) P :=
    fun t ↦ (measurePreserving_eval μ t).hasLaw
  have hf_ind : iIndepFun (fun (r : Fin m) (ω : Fin N → ι) ↦ ω (f r)) P := hind.precomp hf
  let ind (r : Fin m) (x : ι) : ℝ := if x = idx r then 1 else 0
  have hm : ∀ r : Fin m, AEMeasurable (fun ω : Fin N → ι ↦ ω (f r)) P :=
    fun r ↦ (hX (f r)).aemeasurable
  have hind_m : ∀ r : Fin m,
      AEStronglyMeasurable (ind r) (P.map (fun ω : Fin N → ι ↦ ω (f r))) :=
    fun r ↦ (measurable_of_countable _).aestronglyMeasurable
  rw [iIndepFun.integral_fun_prod_comp hf_ind hm hind_m]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← integral_map (hm r) (measurable_of_countable _).aestronglyMeasurable, (hX (f r)).map_eq,
    integral_categoricalMeasure, Finset.sum_eq_single (idx r)]
  · simp [ind]
  · intro x _ hne
    simp [ind, hne]
  · simp

private lemma choose_mul_descFactorial_eq (n k r : ℕ) (hrk : r ≤ k) (hkn : k ≤ n) :
    n.choose k * k.descFactorial r = n.descFactorial r * (n - r).choose (k - r) := by
  have hpos : 0 < Nat.factorial (k - r) * Nat.factorial (n - k) :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.mul_right_cancel hpos
  have hrn : r ≤ n := hrk.trans hkn
  have hsub : n - r - (k - r) = n - k := by omega
  calc
    n.choose k * k.descFactorial r * (Nat.factorial (k - r) * Nat.factorial (n - k))
        = n.choose k * Nat.factorial k * Nat.factorial (n - k) := by
          rw [← Nat.factorial_mul_descFactorial hrk]
          ring
    _ = Nat.factorial n := Nat.choose_mul_factorial_mul_factorial hkn
    _ = n.descFactorial r * Nat.factorial (n - r) := by
          rw [mul_comm, Nat.factorial_mul_descFactorial hrn]
    _ = n.descFactorial r *
          ((n - r).choose (k - r) * Nat.factorial (k - r) * Nat.factorial (n - r - (k - r))) := by
          rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = n.descFactorial r * (n - r).choose (k - r) *
          (Nat.factorial (k - r) * Nat.factorial (n - k)) := by
          rw [hsub]
          ring

private lemma integral_descFactorial_binomial (n r : ℕ) (p : unitInterval) :
    ∫ y : ℕ, (y.descFactorial r : ℝ) ∂ProbabilityTheory.binomial n p =
      (n.descFactorial r : ℝ) * (p : ℝ) ^ r := by
  rw [integral_binomial]
  simp only [smul_eq_mul]
  by_cases hrn : n < r
  · rw [Nat.descFactorial_of_lt hrn, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkr : k < r := lt_of_le_of_lt (Finset.mem_Iic.mp hk) hrn
    simp [Nat.descFactorial_of_lt hkr]
  · have hrn' : r ≤ n := not_lt.mp hrn
    rw [← Nat.range_succ_eq_Iic]
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (k.descFactorial r : ℝ) =
        ∑ m ∈ Finset.range (n - r + 1),
          (n.descFactorial r : ℝ) * (p : ℝ) ^ r *
            (((n - r).choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ ((n - r) - m)) := by
      have hdrop : ∑ k ∈ Finset.range r,
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) * (k.descFactorial r : ℝ) =
          0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp [Nat.descFactorial_of_lt (Finset.mem_range.mp hk)]
      have hrle : r ≤ n + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hrle, hdrop, zero_add]
      refine Finset.sum_bij (fun k _ ↦ k - r) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_Ico] at hk₁ hk₂
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        exact ⟨m + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hrk : r ≤ k := hk.1
        have hkn : k ≤ n := by omega
        have hfac : (n.choose k : ℝ) * (k.descFactorial r : ℝ) =
            (n.descFactorial r : ℝ) * ((n - r).choose (k - r) : ℝ) := by
          exact_mod_cast choose_mul_descFactorial_eq n k r hrk hkn
        have hpow : (p : ℝ) ^ k = (p : ℝ) ^ r * (p : ℝ) ^ (k - r) := by
          rw [← pow_add, Nat.add_sub_of_le hrk]
        have hsub : n - k = (n - r) - (k - r) := by omega
        rw [hsub, hpow]
        calc
          (n.choose k : ℝ) * ((p : ℝ) ^ r * (p : ℝ) ^ (k - r)) *
                (1 - (p : ℝ)) ^ (n - r - (k - r)) * (k.descFactorial r : ℝ)
              = ((n.choose k : ℝ) * (k.descFactorial r : ℝ)) *
                  ((p : ℝ) ^ r * (p : ℝ) ^ (k - r) * (1 - (p : ℝ)) ^ (n - r - (k - r))) := by
                ring
          _ = ((n.descFactorial r : ℝ) * ((n - r).choose (k - r) : ℝ)) *
                  ((p : ℝ) ^ r * (p : ℝ) ^ (k - r) * (1 - (p : ℝ)) ^ (n - r - (k - r))) := by
                rw [hfac]
          _ = (n.descFactorial r : ℝ) * (p : ℝ) ^ r *
                  (((n - r).choose (k - r) : ℝ) * (p : ℝ) ^ (k - r) *
                    (1 - (p : ℝ)) ^ (n - r - (k - r))) := by
                ring
    rw [hsplit, ← Finset.mul_sum]
    have hbin : ∑ m ∈ Finset.range (n - r + 1),
        ((n - r).choose m : ℝ) * (p : ℝ) ^ m * (1 - (p : ℝ)) ^ ((n - r) - m) =
        ((p : ℝ) + (1 - (p : ℝ))) ^ (n - r) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hbin, add_sub_cancel, one_pow, mul_one]

private lemma integral_pow_one_binomial (n : ℕ) (p : unitInterval) :
    ∫ y : ℕ, (y : ℝ) ∂ProbabilityTheory.binomial n p = (n : ℝ) * (p : ℝ) := by
  simpa using integral_descFactorial_binomial n 1 p

private lemma integral_pow_two_binomial (n : ℕ) (p : unitInterval) :
    ∫ y : ℕ, (y : ℝ) ^ 2 ∂ProbabilityTheory.binomial n p =
      (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 + (n : ℝ) * (p : ℝ) := by
  have hexp (y : ℕ) : (y : ℝ) ^ 2 = (y.descFactorial 2 : ℝ) + (y.descFactorial 1 : ℝ) := by
    rw [Nat.cast_descFactorial_two, Nat.descFactorial_one]
    ring
  simp_rw [hexp]
  rw [integral_add (integrable_binomial _) (integrable_binomial _),
    integral_descFactorial_binomial, integral_descFactorial_binomial, Nat.cast_descFactorial_two,
    Nat.descFactorial_one, pow_one]

private lemma integral_pow_three_binomial (n : ℕ) (p : unitInterval) :
    ∫ y : ℕ, (y : ℝ) ^ 3 ∂ProbabilityTheory.binomial n p =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 3 +
        3 * (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 + (n : ℝ) * (p : ℝ) := by
  have hexp (y : ℕ) : (y : ℝ) ^ 3 =
      (y.descFactorial 3 : ℝ) + 3 * (y.descFactorial 2 : ℝ) + (y.descFactorial 1 : ℝ) := by
    rw [cast_descFactorial_three, Nat.cast_descFactorial_two, Nat.descFactorial_one]
    ring
  simp_rw [hexp]
  rw [integral_add (integrable_binomial _) (integrable_binomial _),
    integral_add (integrable_binomial _) (integrable_binomial _),
    integral_const_mul, integral_descFactorial_binomial, integral_descFactorial_binomial,
    integral_descFactorial_binomial, cast_descFactorial_three, Nat.cast_descFactorial_two,
    Nat.descFactorial_one, pow_one]
  ring

private lemma integral_pow_four_binomial (n : ℕ) (p : unitInterval) :
    ∫ y : ℕ, (y : ℝ) ^ 4 ∂ProbabilityTheory.binomial n p =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (p : ℝ) ^ 4 +
        6 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (p : ℝ) ^ 3 +
        7 * (n : ℝ) * ((n : ℝ) - 1) * (p : ℝ) ^ 2 + (n : ℝ) * (p : ℝ) := by
  have hexp (y : ℕ) : (y : ℝ) ^ 4 =
      (y.descFactorial 4 : ℝ) + 6 * (y.descFactorial 3 : ℝ) +
        7 * (y.descFactorial 2 : ℝ) + (y.descFactorial 1 : ℝ) := by
    rw [cast_descFactorial_four, cast_descFactorial_three, Nat.cast_descFactorial_two,
      Nat.descFactorial_one]
    ring
  simp_rw [hexp]
  rw [integral_add (integrable_binomial _) (integrable_binomial _),
    integral_add (integrable_binomial _) (integrable_binomial _),
    integral_add (integrable_binomial _) (integrable_binomial _),
    integral_const_mul, integral_const_mul, integral_descFactorial_binomial,
    integral_descFactorial_binomial, integral_descFactorial_binomial,
    integral_descFactorial_binomial, cast_descFactorial_four, cast_descFactorial_three,
    Nat.cast_descFactorial_two, Nat.descFactorial_one, pow_one]
  ring

end Helpers

/-! ### General distinct-category mixed product moments -/

section DistinctMoments

/-- **General distinct-category mixed product moment of the multinomial distribution**: for any
order `m` and injective index tuple `idx : Fin m → ι`, the expectation of `∏ r, k (idx r)` under
`multinomialMeasure N p` equals `N.descFactorial m * ∏ r, p.weights (idx r)`. -/
theorem integral_prod_distinct_multinomialMeasure
    {ι : Type*} [Fintype ι] (N : ℕ) (p : StdSimplex ℝ≥0 ι)
    {m : ℕ} (idx : Fin m → ι) (hidx : Function.Injective idx) :
    ∫ k, (∏ r : Fin m, (k (idx r) : ℝ)) ∂multinomialMeasure N p =
      (Nat.descFactorial N m : ℝ) * ∏ r : Fin m, (p.weights (idx r) : ℝ) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  rw [integral_prod_categorical_pi N p idx]
  have hterm (f : Fin m → Fin N) :
      ∫ ω, (∏ r : Fin m, if ω (f r) = idx r then (1 : ℝ) else 0)
          ∂Measure.pi (fun _ : Fin N ↦ categoricalMeasure p) =
        if Function.Injective f then ∏ r : Fin m, (p.weights (idx r) : ℝ) else 0 := by
    by_cases hf : Function.Injective f
    · rw [ite_eq_left hf]
      exact integral_prod_indicator_pi_of_injective N p idx hf
    · rw [ite_eq_right hf]
      have hzero (ω : Fin N → ι) :
          (∏ r : Fin m, if ω (f r) = idx r then (1 : ℝ) else 0) = 0 := by
        obtain ⟨r₁, r₂, hfeq, hrne⟩ := Function.not_injective_iff.mp hf
        have hidx_ne : idx r₁ ≠ idx r₂ := hidx.ne hrne
        by_cases h1 : ω (f r₁) = idx r₁
        · refine Finset.prod_eq_zero (Finset.mem_univ r₂) ?_
          have h2 : ω (f r₂) ≠ idx r₂ := fun h2 ↦ hidx_ne (by rw [← h1, hfeq, h2])
          simp [h2]
        · refine Finset.prod_eq_zero (Finset.mem_univ r₁) ?_
          simp [h1]
      simp [hzero]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have heq : {f : Fin m → Fin N | Function.Injective f} =
      Set.range (fun e : Fin m ↪ Fin N ↦ (e : Fin m → Fin N)) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun hf ↦ ⟨⟨f, hf⟩, rfl⟩, fun ⟨e, he⟩ ↦ he ▸ e.injective⟩
  have hcard : (Finset.univ.filter fun f : Fin m → Fin N ↦ Function.Injective f).card =
      Fintype.card (Fin m ↪ Fin N) := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun f ↦ ⟨f.1, f.2⟩
        invFun := fun e ↦ ⟨e, e.injective⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- **Upper bound on distinct-category mixed product moments**: for any injective index tuple
`idx : Fin m → ι`, `𝔼[∏ r, k (idx r)] ≤ N ^ m * ∏ r, p.weights (idx r)`. -/
theorem integral_prod_distinct_multinomialMeasure_le
    {ι : Type*} [Fintype ι] (N : ℕ) (p : StdSimplex ℝ≥0 ι)
    {m : ℕ} (idx : Fin m → ι) (hidx : Function.Injective idx) :
    ∫ k, (∏ r : Fin m, (k (idx r) : ℝ)) ∂multinomialMeasure N p ≤
      (N : ℝ) ^ m * ∏ r : Fin m, (p.weights (idx r) : ℝ) := by
  rw [integral_prod_distinct_multinomialMeasure N p idx hidx]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun r _ ↦ (p.weights (idx r)).coe_nonneg)
  exact_mod_cast Nat.descFactorial_le_pow N m

end DistinctMoments

/-! ### Raw multinomial moments up to order 3 -/

section RawMoments

/-- **First raw moment of a multinomial coordinate**: `𝔼[k_i] = N p_i`. -/
theorem integral_eval_multinomialMeasure
    {ι : Type*} [Fintype ι] (N : ℕ) (p : StdSimplex ℝ≥0 ι) (i : ι) :
    ∫ k, (k i : ℝ) ∂multinomialMeasure N p = (N : ℝ) * p.weights i :=
  TauCeti.Probability.integral_cast_apply_multinomialMeasure N p i

/-- **Second raw moment of a multinomial coordinate**: `𝔼[k_i ^ 2] = N (N - 1) p_i ^ 2 + N p_i`. -/
theorem integral_sq_eval_multinomialMeasure
    {ι : Type*} [Fintype ι] (N : ℕ) (p : StdSimplex ℝ≥0 ι) (i : ι) :
    ∫ k, (k i : ℝ) ^ 2 ∂multinomialMeasure N p =
      (N : ℝ) * ((N : ℝ) - 1) * (p.weights i : ℝ) ^ 2 + (N : ℝ) * p.weights i := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have hmap := map_eval_multinomialMeasure N p i
  have hcast :
      ∫ k : ι → ℕ, (k i : ℝ) ^ 2 ∂multinomialMeasure N p =
        ∫ m : ℕ, (m : ℝ) ^ 2 ∂ProbabilityTheory.binomial N (p.multinomialCellProbability i) := by
    rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [hcast, integral_pow_two_binomial, StdSimplex.coe_multinomialCellProbability]

/-- **Pairwise mixed second moment of distinct multinomial coordinates**: for `i ≠ j`,
`𝔼[k_i k_j] = N (N - 1) p_i p_j`. -/
theorem integral_mul_eval_multinomialMeasure_of_ne
    {ι : Type*} [Fintype ι] (N : ℕ) (p : StdSimplex ℝ≥0 ι) {i j : ι} (hij : i ≠ j) :
    ∫ k, (k i : ℝ) * (k j : ℝ) ∂multinomialMeasure N p =
      (N : ℝ) * ((N : ℝ) - 1) * p.weights i * p.weights j := by
  have hidx : Function.Injective ![i, j] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  have h := integral_prod_distinct_multinomialMeasure N p ![i, j] hidx
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_descFactorial_two] at h
  rw [h]
  ring

/-- **Three-way mixed third moment of pairwise distinct multinomial coordinates**: for pairwise
distinct `i, j, l`, `𝔼[k_i k_j k_l] = N (N - 1) (N - 2) p_i p_j p_l`. -/
theorem integral_mul_three_eval_multinomialMeasure
    {ι : Type*} [Fintype ι] (N : ℕ) (p : StdSimplex ℝ≥0 ι)
    {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∫ k, (k i : ℝ) * (k j : ℝ) * (k l : ℝ) ∂multinomialMeasure N p =
      (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p.weights i * p.weights j * p.weights l := by
  have hidx : Function.Injective ![i, j, l] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]
  have h := integral_prod_distinct_multinomialMeasure N p ![i, j, l] hidx
  have hpi : (∏ r : Fin 3, (p.weights (![i, j, l] r) : ℝ)) =
      (p.weights i : ℝ) * (p.weights j : ℝ) * (p.weights l : ℝ) := by
    rw [Fin.prod_univ_three]
    rfl
  have hmul : (fun k : ι → ℕ ↦ (k i : ℝ) * (k j : ℝ) * (k l : ℝ)) =
      fun k ↦ ∏ r : Fin 3, (k (![i, j, l] r) : ℝ) := by
    ext k
    rw [Fin.prod_univ_three]
    rfl
  rw [hmul, h, hpi, cast_descFactorial_three]
  ring

/-- **Mixed `(2, 1)` third moment of distinct multinomial coordinates**: for `i ≠ j`,
`𝔼[k_i ^ 2 k_j] = N (N - 1) (N - 2) p_i ^ 2 p_j + N (N - 1) p_i p_j`. -/
theorem integral_sq_mul_eval_multinomialMeasure_of_ne
    {ι : Type*} [Fintype ι] (N : ℕ) (p : StdSimplex ℝ≥0 ι) {i j : ι} (hij : i ≠ j) :
    ∫ k, (k i : ℝ) ^ 2 * (k j : ℝ) ∂multinomialMeasure N p =
      (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * (p.weights i : ℝ) ^ 2 * p.weights j +
        (N : ℝ) * ((N : ℝ) - 1) * p.weights i * p.weights j := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let idx : Fin 3 → ι := ![i, i, j]
  have heq : (fun k : ι → ℕ ↦ (k i : ℝ) ^ 2 * (k j : ℝ)) =
      fun k : ι → ℕ ↦ ∏ r : Fin 3, (k (idx r) : ℝ) := by
    ext k
    rw [Fin.prod_univ_three]
    change (k i : ℝ) ^ 2 * (k j : ℝ) = (k i : ℝ) * (k i : ℝ) * (k j : ℝ)
    ring
  rw [heq, integral_prod_categorical_pi N p idx]
  set P : Measure (Fin N → ι) := Measure.pi fun _ : Fin N ↦ categoricalMeasure p
  have hterm (f : Fin 3 → Fin N) :
      ∫ ω, (∏ r : Fin 3, if ω (f r) = idx r then (1 : ℝ) else 0) ∂P =
        (if Function.Injective f then (p.weights i : ℝ) ^ 2 * p.weights j else 0) +
          (if f 0 = f 1 ∧ f 0 ≠ f 2 then (p.weights i : ℝ) * p.weights j else 0) := by
    by_cases hf : Function.Injective f
    · have hf01 : f 0 ≠ f 1 := hf.ne (by decide)
      have hprod := integral_prod_indicator_pi_of_injective N p idx hf
      rw [Fin.prod_univ_three] at hprod
      have hprod' : (∏ r : Fin 3, (p.weights (idx r) : ℝ)) =
          (p.weights i : ℝ) ^ 2 * p.weights j := by
        rw [Fin.prod_univ_three]
        change (p.weights i : ℝ) * (p.weights i : ℝ) * p.weights j = _
        ring
      rw [ite_eq_left hf, ite_eq_right (fun h ↦ hf01 h.1), add_zero, ← hprod']
      exact integral_prod_indicator_pi_of_injective N p idx hf
    · rw [ite_eq_right hf, zero_add]
      by_cases hpair : f 0 = f 1 ∧ f 0 ≠ f 2
      · rw [ite_eq_left hpair]
        let g : Fin 2 → Fin N := ![f 0, f 2]
        have hg : Function.Injective g := by
          intro a b h
          fin_cases a <;> fin_cases b <;> simp_all [g, Ne.symm]
        have hind_eq (ω : Fin N → ι) :
            (∏ r : Fin 3, if ω (f r) = idx r then (1 : ℝ) else 0) =
              ∏ r : Fin 2, if ω (g r) = ![i, j] r then (1 : ℝ) else 0 := by
          rw [Fin.prod_univ_three, Fin.prod_univ_two]
          change (if ω (f 0) = i then (1 : ℝ) else 0) * (if ω (f 1) = i then (1 : ℝ) else 0) *
              (if ω (f 2) = j then (1 : ℝ) else 0) =
            (if ω (f 0) = i then (1 : ℝ) else 0) * (if ω (f 2) = j then (1 : ℝ) else 0)
          rw [hpair.1]
          by_cases h1 : ω (f 1) = i <;> by_cases h2 : ω (f 2) = j <;> simp [h1, h2]
        simp_rw [hind_eq]
        have hres := integral_prod_indicator_pi_of_injective N p ![i, j] hg
        rw [Fin.prod_univ_two] at hres
        exact hres
      · rw [ite_eq_right hpair]
        have hzero (ω : Fin N → ι) :
            (∏ r : Fin 3, if ω (f r) = idx r then (1 : ℝ) else 0) = 0 := by
          have hdisj : f 0 = f 2 ∨ f 1 = f 2 := by
            by_contra hnot
            push Not at hnot
            apply hf
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp_all
          rw [Fin.prod_univ_three]
          change (if ω (f 0) = i then (1 : ℝ) else 0) * (if ω (f 1) = i then (1 : ℝ) else 0) *
              (if ω (f 2) = j then (1 : ℝ) else 0) = 0
          rcases hdisj with h02 | h12
          · rw [h02]
            by_cases h1 : ω (f 2) = i <;> by_cases h2 : ω (f 2) = j <;> simp_all [hij.symm]
          · rw [h12]
            by_cases h1 : ω (f 2) = i <;> by_cases h2 : ω (f 2) = j <;> simp_all [hij.symm]
        simp_rw [hzero]
        simp
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard3 : (Finset.univ.filter fun f : Fin 3 → Fin N ↦ Function.Injective f).card =
      N.descFactorial 3 := by
    rw [← Fintype.card_subtype]
    trans Fintype.card (Fin 3 ↪ Fin N)
    · exact Fintype.card_congr
        { toFun := fun f ↦ ⟨f.1, f.2⟩
          invFun := fun e ↦ ⟨e, e.injective⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    · rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hcard2 : (Finset.univ.filter fun f : Fin 3 → Fin N ↦ f 0 = f 1 ∧ f 0 ≠ f 2).card =
      N.descFactorial 2 := by
    rw [← Fintype.card_subtype]
    trans Fintype.card (Fin 2 ↪ Fin N)
    · exact Fintype.card_congr
        { toFun := fun f ↦ ⟨![f.1 0, f.1 2], by
            intro a b h
            fin_cases a <;> fin_cases b <;> simp_all [f.2.2, f.2.2.symm]⟩
          invFun := fun e ↦ ⟨![e 0, e 0, e 1], rfl, e.injective.ne (by decide)⟩
          left_inv := fun f ↦ by
            ext r
            fin_cases r <;> simp [f.2.1]
          right_inv := fun e ↦ by
            ext r
            fin_cases r <;> rfl }
    · rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hcard3, hcard2, cast_descFactorial_three, Nat.cast_descFactorial_two]
  ring

/-- **Third raw moment of a multinomial coordinate**:
`𝔼[k_i ^ 3] = N (N - 1) (N - 2) p_i ^ 3 + 3 N (N - 1) p_i ^ 2 + N p_i`. -/
theorem integral_cube_eval_multinomialMeasure
    {ι : Type*} [Fintype ι] (N : ℕ) (p : StdSimplex ℝ≥0 ι) (i : ι) :
    ∫ k, (k i : ℝ) ^ 3 ∂multinomialMeasure N p =
      (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * (p.weights i : ℝ) ^ 3 +
        3 * (N : ℝ) * ((N : ℝ) - 1) * (p.weights i : ℝ) ^ 2 + (N : ℝ) * p.weights i := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have hmap := map_eval_multinomialMeasure N p i
  have hcast :
      ∫ k : ι → ℕ, (k i : ℝ) ^ 3 ∂multinomialMeasure N p =
        ∫ m : ℕ, (m : ℝ) ^ 3 ∂ProbabilityTheory.binomial N (p.multinomialCellProbability i) := by
    rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [hcast, integral_pow_three_binomial, StdSimplex.coe_multinomialCellProbability]

end RawMoments

/-! ### Source discrepancy counterexample for the third-moment formula -/

section ErrataWitness

/-- Concrete three-category probability vector `(1 / 2000, 1 / 2000, 1998 / 2000)` on `Fin 3`,
representing the one-step transition weights at `K = 3`, `N = 1000`, `β = (1, 1, 12)`,
`p_m = β_m / (2 N)`, and initial state `u = (0, 0)` (with `u_full = (0, 0, 1)`). -/
def errataWitnessSimplex : StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1 / 2000, 1 / 2000, 1998 / 2000]
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_three]
    norm_num

/-- Evaluation formula for the weights of `errataWitnessSimplex`. -/
@[simp, grind =]
theorem errataWitnessSimplex_weights (i : Fin 3) :
    errataWitnessSimplex.weights i = ![1 / 2000, 1 / 2000, 1998 / 2000] i := by rfl

/-- **Refutation of the printed third-moment sign**: at `N = 1000` and `errataWitnessSimplex`,
the true third raw moment `𝔼[k_0 ^ 3]` differs from the expression with final term `- 2 N p_0`. -/
theorem multinomial_cube_moment_ne_paper_formula :
    ∫ k, (k 0 : ℝ) ^ 3 ∂multinomialMeasure 1000 errataWitnessSimplex ≠
      (1000 : ℝ) * (1000 - 1) * (1000 - 2) * (errataWitnessSimplex.weights 0 : ℝ) ^ 3 +
        3 * (1000 : ℝ) * (1000 - 1) * (errataWitnessSimplex.weights 0 : ℝ) ^ 2 -
        2 * (1000 : ℝ) * (errataWitnessSimplex.weights 0 : ℝ) := by
  rw [integral_cube_eval_multinomialMeasure]
  simp only [errataWitnessSimplex_weights, Matrix.cons_val_zero]
  push_cast
  norm_num

end ErrataWitness

/-! ### Centered third moments and binomial fourth-moment / tail helpers -/

section CenteredAndBinomial

private lemma integral_centered_three_expand {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (p : StdSimplex ℝ≥0 ι) (i j l : ι) :
    ∫ k, (((k i : ℝ) / N - p.weights i) * ((k j : ℝ) / N - p.weights j) *
        ((k l : ℝ) / N - p.weights l)) ∂multinomialMeasure N p =
      ((∫ k, (k i : ℝ) * (k j : ℝ) * (k l : ℝ) ∂multinomialMeasure N p) -
        (N : ℝ) * p.weights l * (∫ k, (k i : ℝ) * (k j : ℝ) ∂multinomialMeasure N p) -
        (N : ℝ) * p.weights j * (∫ k, (k i : ℝ) * (k l : ℝ) ∂multinomialMeasure N p) -
        (N : ℝ) * p.weights i * (∫ k, (k j : ℝ) * (k l : ℝ) ∂multinomialMeasure N p) +
        (N : ℝ) ^ 2 * p.weights j * p.weights l * (∫ k, (k i : ℝ) ∂multinomialMeasure N p) +
        (N : ℝ) ^ 2 * p.weights i * p.weights l * (∫ k, (k j : ℝ) ∂multinomialMeasure N p) +
        (N : ℝ) ^ 2 * p.weights i * p.weights j * (∫ k, (k l : ℝ) ∂multinomialMeasure N p) -
        (N : ℝ) ^ 3 * p.weights i * p.weights j * p.weights l) / (N : ℝ) ^ 3 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hexp (k : ι → ℕ) :
      ((k i : ℝ) / N - p.weights i) * ((k j : ℝ) / N - p.weights j) *
          ((k l : ℝ) / N - p.weights l) =
        ((k i : ℝ) * (k j : ℝ) * (k l : ℝ) -
          (N : ℝ) * p.weights l * ((k i : ℝ) * (k j : ℝ)) -
          (N : ℝ) * p.weights j * ((k i : ℝ) * (k l : ℝ)) -
          (N : ℝ) * p.weights i * ((k j : ℝ) * (k l : ℝ)) +
          (N : ℝ) ^ 2 * p.weights j * p.weights l * (k i : ℝ) +
          (N : ℝ) ^ 2 * p.weights i * p.weights l * (k j : ℝ) +
          (N : ℝ) ^ 2 * p.weights i * p.weights j * (k l : ℝ) -
          (N : ℝ) ^ 3 * p.weights i * p.weights j * p.weights l) / (N : ℝ) ^ 3 := by
    field_simp [hNne]
    ring
  simp_rw [hexp]
  rw [integral_div]
  congr 1
  let _ := isProbabilityMeasure_multinomialMeasure N p
  rw [integral_sub (integrable_multinomialMeasure _ N p) (integrable_multinomialMeasure _ N p),
    integral_add (integrable_multinomialMeasure _ N p) (integrable_multinomialMeasure _ N p),
    integral_add (integrable_multinomialMeasure _ N p) (integrable_multinomialMeasure _ N p),
    integral_add (integrable_multinomialMeasure _ N p) (integrable_multinomialMeasure _ N p),
    integral_sub (integrable_multinomialMeasure _ N p) (integrable_multinomialMeasure _ N p),
    integral_sub (integrable_multinomialMeasure _ N p) (integrable_multinomialMeasure _ N p),
    integral_sub (integrable_multinomialMeasure _ N p) (integrable_multinomialMeasure _ N p)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma abs_integral_centered_three_same_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (p : StdSimplex ℝ≥0 ι) (i : ι) :
    |∫ k, (((k i : ℝ) / N - p.weights i) ^ 3) ∂multinomialMeasure N p| ≤ 1 / (N : ℝ) ^ 2 := by
  have h1 : (fun k : ι → ℕ ↦ ((k i : ℝ) / N - p.weights i) ^ 3) =
      fun k ↦ ((k i : ℝ) / N - p.weights i) * ((k i : ℝ) / N - p.weights i) *
        ((k i : ℝ) / N - p.weights i) := by ext k; ring
  have h2 : (fun k : ι → ℕ ↦ (k i : ℝ) * (k i : ℝ) * (k i : ℝ)) = fun k ↦ (k i : ℝ) ^ 3 := by
    ext k; ring
  have h3 : (fun k : ι → ℕ ↦ (k i : ℝ) * (k i : ℝ)) = fun k ↦ (k i : ℝ) ^ 2 := by ext k; ring
  rw [h1, integral_centered_three_expand hN p i i i, h2, h3,
    integral_cube_eval_multinomialMeasure, integral_sq_eval_multinomialMeasure,
    integral_eval_multinomialMeasure]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsimp :
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * (p.weights i : ℝ) ^ 3 +
          3 * (N : ℝ) * ((N : ℝ) - 1) * (p.weights i : ℝ) ^ 2 + (N : ℝ) * p.weights i -
        (N : ℝ) * p.weights i * ((N : ℝ) * ((N : ℝ) - 1) * (p.weights i : ℝ) ^ 2 +
          (N : ℝ) * p.weights i) -
        (N : ℝ) * p.weights i * ((N : ℝ) * ((N : ℝ) - 1) * (p.weights i : ℝ) ^ 2 +
          (N : ℝ) * p.weights i) -
        (N : ℝ) * p.weights i * ((N : ℝ) * ((N : ℝ) - 1) * (p.weights i : ℝ) ^ 2 +
          (N : ℝ) * p.weights i) +
        (N : ℝ) ^ 2 * p.weights i * p.weights i * ((N : ℝ) * p.weights i) +
        (N : ℝ) ^ 2 * p.weights i * p.weights i * ((N : ℝ) * p.weights i) +
        (N : ℝ) ^ 2 * p.weights i * p.weights i * ((N : ℝ) * p.weights i) -
        (N : ℝ) ^ 3 * p.weights i * p.weights i * p.weights i) / (N : ℝ) ^ 3 =
      ((p.weights i : ℝ) * (1 - (p.weights i : ℝ)) * (1 - 2 * (p.weights i : ℝ))) /
        (N : ℝ) ^ 2 := by
    field_simp [hNne]
    ring
  rw [hsimp, abs_div, abs_of_pos (sq_pos_of_pos hNpos)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hp0 : (0 : ℝ) ≤ p.weights i := (p.weights i).coe_nonneg
  have hp1 : (p.weights i : ℝ) ≤ 1 := by exact_mod_cast p.weights_apply_le_one i
  have hp1_nonneg : 0 ≤ 1 - (p.weights i : ℝ) := sub_nonneg.mpr hp1
  have hprod : |(p.weights i : ℝ) * (1 - (p.weights i : ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hp0 hp1_nonneg)]
    nlinarith
  have hdiff : |1 - 2 * (p.weights i : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc
    |(p.weights i : ℝ) * (1 - (p.weights i : ℝ)) * (1 - 2 * (p.weights i : ℝ))| =
        |(p.weights i : ℝ) * (1 - (p.weights i : ℝ))| * |1 - 2 * (p.weights i : ℝ)| :=
      abs_mul _ _
    _ ≤ 1 * 1 := mul_le_mul hprod hdiff (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma abs_integral_centered_three_sq_mul_le {ι : Type*} [Fintype ι] {N : ℕ}
    (hN : 0 < N) (p : StdSimplex ℝ≥0 ι) {i l : ι} (hil : i ≠ l) :
    |∫ k, (((k i : ℝ) / N - p.weights i) ^ 2 * ((k l : ℝ) / N - p.weights l))
        ∂multinomialMeasure N p| ≤ 1 / (N : ℝ) ^ 2 := by
  have h1 : (fun k : ι → ℕ ↦ ((k i : ℝ) / N - p.weights i) ^ 2 * ((k l : ℝ) / N - p.weights l)) =
      fun k ↦ ((k i : ℝ) / N - p.weights i) * ((k i : ℝ) / N - p.weights i) *
        ((k l : ℝ) / N - p.weights l) := by ext k; ring
  have h2 : (fun k : ι → ℕ ↦ (k i : ℝ) * (k i : ℝ) * (k l : ℝ)) =
      fun k ↦ (k i : ℝ) ^ 2 * (k l : ℝ) := by ext k; ring
  have h3 : (fun k : ι → ℕ ↦ (k i : ℝ) * (k i : ℝ)) = fun k ↦ (k i : ℝ) ^ 2 := by ext k; ring
  rw [h1, integral_centered_three_expand hN p i i l, h2, h3,
    integral_sq_mul_eval_multinomialMeasure_of_ne N p hil,
    integral_sq_eval_multinomialMeasure, integral_mul_eval_multinomialMeasure_of_ne N p hil,
    integral_eval_multinomialMeasure, integral_eval_multinomialMeasure]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsimp :
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * (p.weights i : ℝ) ^ 2 * p.weights l +
          (N : ℝ) * ((N : ℝ) - 1) * p.weights i * p.weights l -
        (N : ℝ) * p.weights l * ((N : ℝ) * ((N : ℝ) - 1) * (p.weights i : ℝ) ^ 2 +
          (N : ℝ) * p.weights i) -
        (N : ℝ) * p.weights i * ((N : ℝ) * ((N : ℝ) - 1) * p.weights i * p.weights l) -
        (N : ℝ) * p.weights i * ((N : ℝ) * ((N : ℝ) - 1) * p.weights i * p.weights l) +
        (N : ℝ) ^ 2 * p.weights i * p.weights l * ((N : ℝ) * p.weights i) +
        (N : ℝ) ^ 2 * p.weights i * p.weights l * ((N : ℝ) * p.weights i) +
        (N : ℝ) ^ 2 * p.weights i * p.weights i * ((N : ℝ) * p.weights l) -
        (N : ℝ) ^ 3 * p.weights i * p.weights i * p.weights l) / (N : ℝ) ^ 3 =
      ((p.weights i : ℝ) * p.weights l * (2 * (p.weights i : ℝ) - 1)) / (N : ℝ) ^ 2 := by
    field_simp [hNne]
    ring
  rw [hsimp, abs_div, abs_of_pos (sq_pos_of_pos hNpos)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hpi0 : (0 : ℝ) ≤ p.weights i := (p.weights i).coe_nonneg
  have hpi1 : (p.weights i : ℝ) ≤ 1 := by exact_mod_cast p.weights_apply_le_one i
  have hpl0 : (0 : ℝ) ≤ p.weights l := (p.weights l).coe_nonneg
  have hpl1 : (p.weights l : ℝ) ≤ 1 := by exact_mod_cast p.weights_apply_le_one l
  have hprod : |(p.weights i : ℝ) * p.weights l| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hpi0 hpl0)]
    nlinarith
  have hdiff : |2 * (p.weights i : ℝ) - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc
    |(p.weights i : ℝ) * p.weights l * (2 * (p.weights i : ℝ) - 1)| =
        |(p.weights i : ℝ) * p.weights l| * |2 * (p.weights i : ℝ) - 1| := abs_mul _ _
    _ ≤ 1 * 1 := mul_le_mul hprod hdiff (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma abs_integral_centered_three_distinct_le {ι : Type*} [Fintype ι] {N : ℕ}
    (hN : 0 < N) (p : StdSimplex ℝ≥0 ι) {i j l : ι} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    |∫ k, (((k i : ℝ) / N - p.weights i) * ((k j : ℝ) / N - p.weights j) *
        ((k l : ℝ) / N - p.weights l)) ∂multinomialMeasure N p| ≤ 1 / (N : ℝ) ^ 2 := by
  rw [integral_centered_three_expand hN p i j l,
    integral_mul_three_eval_multinomialMeasure N p hij hil hjl,
    integral_mul_eval_multinomialMeasure_of_ne N p hij,
    integral_mul_eval_multinomialMeasure_of_ne N p hil,
    integral_mul_eval_multinomialMeasure_of_ne N p hjl,
    integral_eval_multinomialMeasure, integral_eval_multinomialMeasure,
    integral_eval_multinomialMeasure]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsimp :
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * p.weights i * p.weights j * p.weights l -
        (N : ℝ) * p.weights l * ((N : ℝ) * ((N : ℝ) - 1) * p.weights i * p.weights j) -
        (N : ℝ) * p.weights j * ((N : ℝ) * ((N : ℝ) - 1) * p.weights i * p.weights l) -
        (N : ℝ) * p.weights i * ((N : ℝ) * ((N : ℝ) - 1) * p.weights j * p.weights l) +
        (N : ℝ) ^ 2 * p.weights j * p.weights l * ((N : ℝ) * p.weights i) +
        (N : ℝ) ^ 2 * p.weights i * p.weights l * ((N : ℝ) * p.weights j) +
        (N : ℝ) ^ 2 * p.weights i * p.weights j * ((N : ℝ) * p.weights l) -
        (N : ℝ) ^ 3 * p.weights i * p.weights j * p.weights l) / (N : ℝ) ^ 3 =
      (2 * (p.weights i : ℝ) * p.weights j * p.weights l) / (N : ℝ) ^ 2 := by
    field_simp [hNne]
    ring
  rw [hsimp, abs_div, abs_of_pos (sq_pos_of_pos hNpos)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hpi0 : (0 : ℝ) ≤ p.weights i := (p.weights i).coe_nonneg
  have hpi1 : (p.weights i : ℝ) ≤ 1 := by exact_mod_cast p.weights_apply_le_one i
  have hpj0 : (0 : ℝ) ≤ p.weights j := (p.weights j).coe_nonneg
  have hpl0 : (0 : ℝ) ≤ p.weights l := (p.weights l).coe_nonneg
  have hjl_sum : (p.weights j : ℝ) + p.weights l ≤ 1 := by
    classical
    have hsub : ({j, l} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun a _ _ ↦ (p.weights a).coe_nonneg)
    have htotal : ∑ a : ι, (p.weights a : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
    rw [Finset.sum_pair hjl, htotal] at hsum
    exact hsum
  have hprod_jl : 4 * ((p.weights j : ℝ) * p.weights l) ≤ 1 := by
    nlinarith [sq_nonneg ((p.weights j : ℝ) - p.weights l)]
  rw [abs_of_nonneg (by positivity)]
  nlinarith

/-- **Centered third-moment bound for normalized multinomial counts**: for any positive sample size
`N` and any three coordinates `i, j, l`,
`|𝔼[(k_i / N - p_i)(k_j / N - p_j)(k_l / N - p_l)]| ≤ 1 / N ^ 2`. -/
theorem abs_integral_centered_three_multinomialMeasure_le
    {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N) (p : StdSimplex ℝ≥0 ι) (i j l : ι) :
    |∫ k, (((k i : ℝ) / N - p.weights i) * ((k j : ℝ) / N - p.weights j) *
      ((k l : ℝ) / N - p.weights l)) ∂multinomialMeasure N p| ≤ 1 / (N : ℝ) ^ 2 := by
  classical
  by_cases hij : i = j
  · subst hij
    by_cases hil : i = l
    · subst hil
      have hexp : (fun k : ι → ℕ ↦ ((k i : ℝ) / N - p.weights i) *
          ((k i : ℝ) / N - p.weights i) * ((k i : ℝ) / N - p.weights i)) =
          fun k ↦ ((k i : ℝ) / N - p.weights i) ^ 3 := by
        ext k
        ring
      rw [hexp]
      exact abs_integral_centered_three_same_le hN p i
    · have hexp : (fun k : ι → ℕ ↦ ((k i : ℝ) / N - p.weights i) *
          ((k i : ℝ) / N - p.weights i) * ((k l : ℝ) / N - p.weights l)) =
          fun k ↦ ((k i : ℝ) / N - p.weights i) ^ 2 * ((k l : ℝ) / N - p.weights l) := by
        ext k
        ring
      rw [hexp]
      exact abs_integral_centered_three_sq_mul_le hN p hil
  · by_cases hil : i = l
    · subst hil
      have hexp : (fun k : ι → ℕ ↦ ((k i : ℝ) / N - p.weights i) *
          ((k j : ℝ) / N - p.weights j) * ((k i : ℝ) / N - p.weights i)) =
          fun k ↦ ((k i : ℝ) / N - p.weights i) ^ 2 * ((k j : ℝ) / N - p.weights j) := by
        ext k
        ring
      rw [hexp]
      exact abs_integral_centered_three_sq_mul_le hN p hij
    · by_cases hjl : j = l
      · subst hjl
        have hexp : (fun k : ι → ℕ ↦ ((k i : ℝ) / N - p.weights i) *
            ((k j : ℝ) / N - p.weights j) * ((k j : ℝ) / N - p.weights j)) =
            fun k ↦ ((k j : ℝ) / N - p.weights j) ^ 2 * ((k i : ℝ) / N - p.weights i) := by
          ext k
          ring
        rw [hexp]
        exact abs_integral_centered_three_sq_mul_le hN p (Ne.symm hij)
      · exact abs_integral_centered_three_distinct_le hN p hij hil hjl

/-- **Exact fourth central moment of the binomial distribution**: for `Y ~ Bin(n, p)`,
`𝔼[(Y - n p) ^ 4] = 3 (n p (1 - p)) ^ 2 + n p (1 - p) (1 - 6 p (1 - p))`. -/
theorem integral_sub_mean_pow_four_binomial (n : ℕ) (p : unitInterval) :
    ∫ y : ℕ, ((y : ℝ) - (n : ℝ) * (p : ℝ)) ^ 4 ∂ProbabilityTheory.binomial n p =
      3 * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ^ 2 +
        (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * (1 - 6 * (p : ℝ) * (1 - (p : ℝ))) := by
  have hexp (y : ℕ) : ((y : ℝ) - (n : ℝ) * (p : ℝ)) ^ 4 =
      (y : ℝ) ^ 4 - 4 * ((n : ℝ) * (p : ℝ)) * (y : ℝ) ^ 3 +
        6 * ((n : ℝ) * (p : ℝ)) ^ 2 * (y : ℝ) ^ 2 -
        4 * ((n : ℝ) * (p : ℝ)) ^ 3 * (y : ℝ) + ((n : ℝ) * (p : ℝ)) ^ 4 := by
    ring
  simp_rw [hexp]
  let _ := isProbabilityMeasure_binomial (n := n) (p := p)
  rw [integral_add (integrable_binomial _) (integrable_binomial _),
    integral_sub (integrable_binomial _) (integrable_binomial _),
    integral_add (integrable_binomial _) (integrable_binomial _),
    integral_sub (integrable_binomial _) (integrable_binomial _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [integral_pow_four_binomial, integral_pow_three_binomial, integral_pow_two_binomial,
    integral_pow_one_binomial]
  ring

/-- **Upper bound on the fourth central moment of the binomial distribution**: for `Y ~ Bin(n, p)`,
`𝔼[(Y - n p) ^ 4] ≤ 4 n ^ 2`. -/
theorem integral_sub_mean_pow_four_binomial_le (n : ℕ) (p : unitInterval) :
    ∫ y : ℕ, ((y : ℝ) - (n : ℝ) * (p : ℝ)) ^ 4 ∂ProbabilityTheory.binomial n p ≤
      4 * (n : ℝ) ^ 2 := by
  rw [integral_sub_mean_pow_four_binomial]
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
  set q : ℝ := (p : ℝ) * (1 - (p : ℝ))
  have hq0 : 0 ≤ q := mul_nonneg hp0 h1p0
  have hq1 : q ≤ 1 := by nlinarith
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    cases n with
    | zero => simp
    | succ k =>
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hterm1 : 3 * ((n : ℝ) * q) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by
    have hq_sq : q ^ 2 ≤ 1 := by nlinarith
    have hre : 3 * ((n : ℝ) * q) ^ 2 = 3 * (n : ℝ) ^ 2 * q ^ 2 := by ring
    rw [hre]
    nlinarith [sq_nonneg (n : ℝ)]
  have hterm2 : (n : ℝ) * q * (1 - 6 * q) ≤ (n : ℝ) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h16 : 1 - 6 * q ≤ 1 := by linarith
    have hnq : (n : ℝ) * q * (1 - 6 * q) ≤ (n : ℝ) * q := by
      simpa using mul_le_mul_of_nonneg_left h16 (mul_nonneg hn0 hq0)
    have hnq' : (n : ℝ) * q ≤ (n : ℝ) := by nlinarith
    linarith
  have hre : 3 * ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ^ 2 +
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * (1 - 6 * (p : ℝ) * (1 - (p : ℝ))) =
      3 * ((n : ℝ) * q) ^ 2 + (n : ℝ) * q * (1 - 6 * q) := by
    simp only [q]
    ring
  rw [hre]
  linarith

/-- **Lower binomial tail bound for small-cell probability**: if `0 < N`,
`q = u_K (1 - sigma) + p_K` in `[0, 1]` with `0 ≤ u_K ≤ 1`, `0 ≤ p_K`, `0 < sigma - p_K`, and
`sigma ≤ 1`, then
`Bin(N, q) {j | j / N ≤ M / N} ≤ ((M + 1) N ^ M / (sigma - p_K) ^ M) (1 - u_K (1 - sigma)) ^ N`. -/
theorem binomial_le_div_prob_le {N : ℕ} (hN : 0 < N) (M : ℕ) {uK sigma pK : ℝ}
    (huK0 : 0 ≤ uK) (huK1 : uK ≤ 1) (hpK0 : 0 ≤ pK) (hSigmapK : 0 < sigma - pK)
    (hSigma1 : sigma ≤ 1) (q : unitInterval) (hq : (q : ℝ) = uK * (1 - sigma) + pK) :
    (ProbabilityTheory.binomial N q {j : ℕ | (j : ℝ) / (N : ℝ) ≤ (M : ℝ) / (N : ℝ)}).toReal ≤
      ((M + 1 : ℝ) * (N : ℝ) ^ M / (sigma - pK) ^ M) * (1 - uK * (1 - sigma)) ^ N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hset : {j : ℕ | (j : ℝ) / (N : ℝ) ≤ (M : ℝ) / (N : ℝ)} =
      ⋃ j ∈ Finset.Iic M, ({j} : Set ℕ) := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Iic, Set.mem_singleton_iff]
    refine ⟨fun hj ↦ ⟨j, by exact_mod_cast (div_le_div_iff_of_pos_right hNpos).mp hj, rfl⟩,
      ?_⟩
    rintro ⟨k, hk, rfl⟩
    exact (div_le_div_iff_of_pos_right hNpos).mpr (by exact_mod_cast hk)
  rw [hset, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun _ _ ↦ .of_discrete), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have h1Sigma : 0 ≤ 1 - sigma := sub_nonneg.mpr hSigma1
  have hq_nonneg : 0 ≤ (q : ℝ) := by
    rw [hq]
    exact add_nonneg (mul_nonneg huK0 h1Sigma) hpK0
  have h1q_ge : sigma - pK ≤ 1 - (q : ℝ) := by rw [hq]; nlinarith
  have h1q_pos : 0 < 1 - (q : ℝ) := lt_of_lt_of_le hSigmapK h1q_ge
  have h1q_le : 1 - (q : ℝ) ≤ 1 - uK * (1 - sigma) := by rw [hq]; linarith
  have h1u_nonneg : 0 ≤ 1 - uK * (1 - sigma) := le_trans h1q_pos.le h1q_le
  have hSigmapK_le1 : sigma - pK ≤ 1 := by linarith
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hterm (j : ℕ) (hj : j ∈ Finset.Iic M) :
      (ProbabilityTheory.binomial N q {j}).toReal ≤
        ((N : ℝ) ^ M / (sigma - pK) ^ M) * (1 - uK * (1 - sigma)) ^ N := by
    have hjM : j ≤ M := Finset.mem_Iic.mp hj
    rw [← measureReal_def, binomial_real_singleton]
    by_cases hjN : j ≤ N
    · have hchoose : (N.choose j : ℝ) ≤ (N : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow N j
      have hqpow : (q : ℝ) ^ j ≤ 1 := pow_le_one₀ hq_nonneg (unitInterval.le_one q)
      have h1q_pow : (1 - (q : ℝ)) ^ (N - j) =
          (1 - (q : ℝ)) ^ N / (1 - (q : ℝ)) ^ j := by
        rw [eq_div_iff (pow_ne_zero j h1q_pos.ne'), ← pow_add, Nat.sub_add_cancel hjN]
      have hpow_N : (1 - (q : ℝ)) ^ N ≤ (1 - uK * (1 - sigma)) ^ N :=
        pow_le_pow_left₀ h1q_pos.le h1q_le N
      have hpow_j : (sigma - pK) ^ j ≤ (1 - (q : ℝ)) ^ j :=
        pow_le_pow_left₀ hSigmapK.le h1q_ge j
      have hNM : (N : ℝ) ^ j ≤ (N : ℝ) ^ M := pow_le_pow_right₀ hNge1 hjM
      have hden : (sigma - pK) ^ M ≤ (sigma - pK) ^ j :=
        pow_le_pow_of_le_one hSigmapK.le hSigmapK_le1 hjM
      have h1 : (N.choose j : ℝ) * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ (N - j) ≤
          (N : ℝ) ^ j * 1 * ((1 - (q : ℝ)) ^ N / (1 - (q : ℝ)) ^ j) := by
        rw [← h1q_pow]
        refine mul_le_mul (mul_le_mul hchoose hqpow (pow_nonneg hq_nonneg j)
          (by positivity)) le_rfl (pow_nonneg h1q_pos.le _) (by positivity)
      have h2 : (N : ℝ) ^ j * 1 * ((1 - (q : ℝ)) ^ N / (1 - (q : ℝ)) ^ j) ≤
          ((N : ℝ) ^ j / (sigma - pK) ^ j) * (1 - uK * (1 - sigma)) ^ N := by
        have hdiv : (1 - (q : ℝ)) ^ N / (1 - (q : ℝ)) ^ j ≤
            (1 - uK * (1 - sigma)) ^ N / (sigma - pK) ^ j :=
          div_le_div₀ (pow_nonneg h1u_nonneg N) hpow_N (pow_pos hSigmapK j) hpow_j
        calc
          (N : ℝ) ^ j * 1 * ((1 - (q : ℝ)) ^ N / (1 - (q : ℝ)) ^ j) =
              (N : ℝ) ^ j * ((1 - (q : ℝ)) ^ N / (1 - (q : ℝ)) ^ j) := by ring
          _ ≤ (N : ℝ) ^ j * ((1 - uK * (1 - sigma)) ^ N / (sigma - pK) ^ j) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = ((N : ℝ) ^ j / (sigma - pK) ^ j) * (1 - uK * (1 - sigma)) ^ N := by ring
      have h3 : (N : ℝ) ^ j / (sigma - pK) ^ j ≤ (N : ℝ) ^ M / (sigma - pK) ^ M :=
        div_le_div₀ (by positivity) hNM (pow_pos hSigmapK M) hden
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg h1u_nonneg N)))
    · have hjN' : N < j := Nat.lt_of_not_ge hjN
      rw [Nat.choose_eq_zero_of_lt hjN', Nat.cast_zero, zero_mul, zero_mul]
      exact mul_nonneg (div_nonneg (by positivity) (pow_nonneg hSigmapK.le M))
        (pow_nonneg h1u_nonneg N)
  calc
    ∑ j ∈ Finset.Iic M, (ProbabilityTheory.binomial N q {j}).toReal ≤
        ∑ _j ∈ Finset.Iic M, ((N : ℝ) ^ M / (sigma - pK) ^ M) * (1 - uK * (1 - sigma)) ^ N :=
      Finset.sum_le_sum hterm
    _ = ((M + 1 : ℝ) * (N : ℝ) ^ M / (sigma - pK) ^ M) * (1 - uK * (1 - sigma)) ^ N := by
      rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

end CenteredAndBinomial

end Papers.arxiv_2312_10831
