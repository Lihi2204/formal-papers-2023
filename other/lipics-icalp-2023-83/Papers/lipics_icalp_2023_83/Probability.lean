module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer and Michael Whitmeyer,
   "Searching for Regularity in Bounded Functions", lipics-icalp-2023-83, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.83. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Probability Preliminaries (Fact 6 and Definition 7)

This module formalizes the probability preliminaries from Section 2 of Iyer and Whitmeyer:

- **Fact 6** (`hoeffding_ineq`, repaired with `(b - a)^2` in the denominator and explicit
  independence via `Cslib.Probability.PMF.pi`; paired with `fact6_literal_counterexample` for the
  un-squared `|b - a|` denominator in the published text);
- **Definition 7** (`statDist_eq_half_l1`, `abs_finset_prob_sub_le_dist`, and
  `exists_finset_prob_sub_eq_dist` relating total-variation / statistical distance to both the
  maximum event difference and the `ℓ₁` formula).
-/

public section

namespace Papers.lipics_icalp_2023_83

open Finset
open scoped BigOperators
open scoped Cslib.Probability.PMF

/-! ### Fact 6: Hoeffding's inequality and literal counterexample -/

section ProbabilityPrelims

/-- **Fact 6 (repaired)**: Two-sided Hoeffding inequality for independent bounded random variables
`X_i ∈ [a, b]`. -/
theorem hoeffding_ineq {n : ℕ} (hn : 0 < n) {α : Type*} [Fintype α]
    (p : Fin n → PMF α) (X : Fin n → α → ℝ) {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t)
    (hX : ∀ i y, y ∈ (p i).support → X i y ∈ Set.Icc a b) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | t ≤
      |(∑ i, X i (ω i)) / n - (∑ i, ∑ y, (p i y).toReal * X i y) / n|}).toReal ≤
      2 * Real.exp (-2 * t ^ 2 * n / (b - a) ^ 2) := by
  classical
  let score : Fin n → α → ℝ := fun i y => X i y - a
  have hbound : 0 ≤ b - a := sub_nonneg.mpr hab
  have hscore : ∀ i y, y ∈ (p i).support → score i y ∈ Set.Icc 0 (b - a) := fun i y hy =>
    ⟨sub_nonneg.mpr (hX i y hy).1, sub_le_sub_right (hX i y hy).2 a⟩
  have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge p score hbound hscore
    (ε := (n : ℝ) * t) (by positivity)
  have hsum_pi (i : Fin n) : ∑ y, (p i y).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← (p i).tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun y _ => (p i).apply_ne_top y]
  have hevent : {ω : Fin n → α | t ≤
      |(∑ i, X i (ω i)) / n - (∑ i, ∑ y, (p i y).toReal * X i y) / n|} =
      {ω : Fin n → α | (n : ℝ) * t ≤
      |(∑ i, score i (ω i)) - ∑ i, ∑ y, (p i y).toReal * score i y|} := by
    ext ω
    have h1 : ∑ i : Fin n, score i (ω i) = (∑ i, X i (ω i)) - n * a := by
      simp [score, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have h2 : ∑ i : Fin n, ∑ y, (p i y).toReal * score i y =
        (∑ i, ∑ y, (p i y).toReal * X i y) - n * a := by
      have hi (i : Fin n) : ∑ y, (p i y).toReal * score i y =
          (∑ y, (p i y).toReal * X i y) - a := by
        simp [score, mul_sub, sum_sub_distrib, ← sum_mul, hsum_pi i]
      simp [hi, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hdiff : |(∑ i, score i (ω i)) - ∑ i, ∑ y, (p i y).toReal * score i y| =
        (n : ℝ) * |(∑ i, X i (ω i)) / n - (∑ i, ∑ y, (p i y).toReal * X i y) / n| := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [h1, h2]
      have harith : (∑ i, X i (ω i)) - (n : ℝ) * a -
          ((∑ i, ∑ y, (p i y).toReal * X i y) - (n : ℝ) * a) =
          (n : ℝ) * ((∑ i, X i (ω i)) / n - (∑ i, ∑ y, (p i y).toReal * X i y) / n) := by
        field_simp
        ring
      rw [harith, abs_mul, abs_of_pos hpos]
    simp only [Set.mem_ofPred_eq, hdiff]
    exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn)).symm
  rw [hevent]
  refine hhoeff.trans_eq ?_
  rcases eq_or_ne (b - a) 0 with hba | hba
  · simp [hba, mul_zero, div_zero]
  · congr 2
    simp only [Fintype.card_fin]
    field_simp

/-- Counterexample to the literal inequality printed in Fact 6 (`|b - a|` instead of
`(b - a)^2` in the denominator): for `n = 1`, `X₁ ~ Uniform({0, 10})`, and `t = 5`, the
deviation probability is `1`, while `2 * exp(-2 * 25 * 1 / 10) = 2 * exp(-5) < 1`. -/
theorem fact6_literal_counterexample :
    ∃ (n : ℕ) (_hn : 0 < n) (p : Fin n → PMF Bool) (X : Fin n → Bool → ℝ) (a b t : ℝ),
      a ≤ b ∧ 0 ≤ t ∧ (∀ i y, y ∈ (p i).support → X i y ∈ Set.Icc a b) ∧
      2 * Real.exp (-2 * t ^ 2 * n / |b - a|) <
        ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | t ≤
          |(∑ i, X i (ω i)) / n - (∑ i, ∑ y, (p i y).toReal * X i y) / n|}).toReal := by
  let p : Fin 1 → PMF Bool := fun _ =>
    ⟨fun _ => (2⁻¹ : ENNReal), by
      have h := hasSum_fintype (fun _ : Bool => (2⁻¹ : ENNReal))
      rwa [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_two,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)] at h⟩
  let X : Fin 1 → Bool → ℝ := fun _ y => if y then 10 else 0
  refine ⟨1, one_pos, p, X, 0, 10, 5, by norm_num, by norm_num, ?_, ?_⟩
  · intro i y _
    cases y <;> simp [X]
  · have hmean : (∑ i : Fin 1, ∑ y : Bool, (p i y).toReal * X i y) / (1 : ℕ) = 5 := by
      simp only [univ_unique, Fin.default_eq_zero, Fin.isValue, Fintype.univ_bool, mem_singleton,
        Bool.true_eq_false, not_false_eq_true, sum_insert, sum_singleton, Nat.cast_one, div_one]
      change ((2⁻¹ : ENNReal).toReal * 10 + (2⁻¹ : ENNReal).toReal * 0) = 5
      norm_num
    have hev : {ω : Fin 1 → Bool | (5 : ℝ) ≤
        |(∑ i, X i (ω i)) / (1 : ℕ) - (∑ i, ∑ y, (p i y).toReal * X i y) / (1 : ℕ)|} =
        Set.univ := by
      ext ω
      rw [hmean]
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Nat.cast_one, div_one,
        Fin.sum_univ_one]
      cases ω 0 <;> norm_num [X]
    rw [hev]
    have hprob :
        ((Cslib.Probability.PMF.pi p).toOuterMeasure
          (Set.univ : Set (Fin 1 → Bool))).toReal = 1 := by
      rw [PMF.toOuterMeasure_apply, Set.indicator_univ, (Cslib.Probability.PMF.pi p).tsum_coe,
        ENNReal.toReal_one]
    rw [hprob]
    have hexp : 2 * Real.exp (-2 * (5 : ℝ) ^ 2 * (1 : ℕ) / |(10 : ℝ) - 0|) =
        2 * Real.exp (-5) := by
      congr 1
      norm_num
    rw [hexp]
    have hexp_lt : Real.exp (-5 : ℝ) < 1 / 4 := by
      have h1 : (5 : ℝ) ≤ Real.exp 5 := by
        have := Real.add_one_le_exp (5 : ℝ)
        linarith
      rw [Real.exp_neg]
      have hpos : (0 : ℝ) < Real.exp 5 := Real.exp_pos 5
      rw [inv_lt_comm₀ hpos (by norm_num)]
      linarith
    linarith

/-! ### Definition 7: Statistical Distance -/

theorem statDist_eq_half_l1 {α : Type*} [Fintype α] (p q : PMF α) :
    dist p q = (∑ a, |(p a).toReal - (q a).toReal|) / 2 :=
  Cslib.Probability.PMF.dist_eq p q

theorem abs_finset_prob_sub_le_dist {α : Type*} [Fintype α] (p q : PMF α) (T : Finset α) :
    |∑ s ∈ T, ((p s).toReal - (q s).toReal)| ≤ dist p q := by
  classical
  have htot : ∑ s : α, ((p s).toReal - (q s).toReal) = 0 := by
    rw [sum_sub_distrib]
    have hp : ∑ s, (p s).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← p.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun s _ => p.apply_ne_top s]
    have hq : ∑ s, (q s).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← q.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun s _ => q.apply_ne_top s]
    linarith
  have hsplit : (∑ s ∈ T, ((p s).toReal - (q s).toReal)) +
      (∑ s ∈ Tᶜ, ((p s).toReal - (q s).toReal)) = 0 := by
    rw [Finset.sum_add_sum_compl]
    exact htot
  have h2 : 2 * |∑ s ∈ T, ((p s).toReal - (q s).toReal)| =
      |∑ s ∈ T, ((p s).toReal - (q s).toReal)| +
        |∑ s ∈ Tᶜ, ((p s).toReal - (q s).toReal)| := by
    have heq : ∑ s ∈ Tᶜ, ((p s).toReal - (q s).toReal) =
        -(∑ s ∈ T, ((p s).toReal - (q s).toReal)) := by linarith
    rw [heq, abs_neg, two_mul]
  have hle1 : |∑ s ∈ T, ((p s).toReal - (q s).toReal)| ≤
      ∑ s ∈ T, |(p s).toReal - (q s).toReal| := Finset.abs_sum_le_sum_abs _ _
  have hle2 : |∑ s ∈ Tᶜ, ((p s).toReal - (q s).toReal)| ≤
      ∑ s ∈ Tᶜ, |(p s).toReal - (q s).toReal| := Finset.abs_sum_le_sum_abs _ _
  have hsum_abs : (∑ s ∈ T, |(p s).toReal - (q s).toReal|) +
      (∑ s ∈ Tᶜ, |(p s).toReal - (q s).toReal|) =
      ∑ s : α, |(p s).toReal - (q s).toReal| :=
    Finset.sum_add_sum_compl _ _
  rw [statDist_eq_half_l1]
  linarith

theorem exists_finset_prob_sub_eq_dist {α : Type*} [Fintype α]
    (p q : PMF α) :
    ∃ T : Finset α, |∑ s ∈ T, ((p s).toReal - (q s).toReal)| = dist p q := by
  classical
  let T : Finset α := Finset.univ.filter fun s => (q s).toReal < (p s).toReal
  refine ⟨T, ?_⟩
  have hnn : 0 ≤ ∑ s ∈ T, ((p s).toReal - (q s).toReal) :=
    Finset.sum_nonneg fun s hs => sub_nonneg.mpr ((Finset.mem_filter.mp hs).2.le)
  rw [abs_of_nonneg hnn, ← Cslib.Probability.PMF.dist_eq_sum_filter_lt p q]

end ProbabilityPrelims

end Papers.lipics_icalp_2023_83
