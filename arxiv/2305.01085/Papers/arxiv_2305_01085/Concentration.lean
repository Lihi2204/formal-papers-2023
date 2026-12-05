module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean McGuinness, "Serial Exchanges in
   Random Bases", arXiv:2305.01085 (v1), https://arxiv.org/abs/2305.01085v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Chernoff Concentration and Sequential Binomial Domination

This module formalizes under standard Lean axioms the probabilistic concentration inequalities,
sequential binomial stochastic domination arguments, and asymptotic intersection-count lower bounds
for sums of dependent `{0, 1}` indicator random variables in Sean McGuinness, *Serial Exchanges in
Random Bases* (`arXiv:2305.01085v1`, Subsection 3.1):

- **Independent `{0, 1}` sums and two-sided Chernoff bound**: Bernoulli law of `{0, 1}` variables,
  `Bin(n, p)` law of independent `{0, 1}` sums, and strict concentration
  `P(|Z - n * p| > t) < 2 * exp (-t ^ 2 / (3 * (n * p)))` for all `0 ≤ t ≤ n * p`.
- **Strict lower-tail binomial concentration**: unconditional strict inequality
  `P(Z > (1 - ε) * (n * p)) > 1 - 2 * exp (-ε ^ 2 * (n * p) / 3)` for `Z ~ Bin(n, p)` and `0 ≤ ε`.
- **Sequential binomial domination and concentration**: induction over binary prefix cylinder atoms
  proving that `{0, 1}` variables `W : Fin ℓ → Ω → ℕ` with stepwise conditional probability `≥ q`
  dominate `Bin(ℓ, q)` on every upper tail `{m | a ≤ m}`, fiberwise conditioning bridges,
  monotonicity in `q`, strict exponential lower-tail concentration, and convergence to `1` when
  `ℓ = n / k n` with `1 ≤ k n` and `k n ≤ log n`.
- **Joint indicator concentration and linear growth**: pointwise bound `∑ X_i + ∑ Y_i - ℓ ≤ ∑ Z_i`,
  union bound `P(Z ≥ (2 * (1 - ε) * α - 1) * ℓ) > 1 - 4 * exp (-ε ^ 2 * (ℓ * α) / 3)`, `α > 5 / 9`
  (`q > 2`) specialization, asymptotic convergence `P(Z ≥ c * ℓ) → 1` (`c > 0`) for `α > 1 / 2`,
  and a dependent non-vacuity witness on `Bool × Bool`.

## Main declarations (in `namespace Papers.arxiv_2305_01085`)

- `hasLaw_bernoulliMeasure_of_ae_zero_or_one`, `hasLaw_sum_binomial_of_iIndepFun_zero_or_one`,
  `binomial_real_abs_sub_gt_lt_two_mul_exp`,
  `measureReal_abs_sub_gt_lt_two_mul_exp_of_hasLaw_binomial`,
  `measureReal_abs_sum_sub_gt_lt_two_mul_exp_of_iIndepFun`.
- `binomial_real_gt_one_sub_mul_gt_one_sub_two_mul_exp`,
  `measureReal_gt_one_sub_mul_gt_one_sub_two_mul_exp_of_hasLaw_binomial`.
- `mul_measureReal_le_of_cond_ge`, `mul_measureReal_le_of_fiber_le`, `prefix_cond_of_fiber`,
  `binomial_real_ge_succ`, `binomial_real_ge_mono_prob`, `binomial_real_ge_le_measureReal_sum_ge`,
  `binomial_real_ge_le_measureReal_sum_ge_of_lt_cond`,
  `measureReal_sum_ge_one_sub_mul_gt_one_sub_two_mul_exp`,
  `measureReal_sum_ge_one_sub_mul_gt_one_sub_two_mul_exp_of_le_prob`.
- `tendsto_nat_div_atTop_of_le_log`, `tendsto_measureReal_sum_ge_one_sub_mul_eq_one`,
  `five_ninths_le_one_sub_inv_sub_inv_sq`, `sum_add_sum_sub_le_sum_of_inter_indicator`,
  `measureReal_sum_inter_ge_two_mul_one_sub_sub_one_gt`,
  `measureReal_sum_inter_ge_one_ninth_sub_gt`,
  `tendsto_measureReal_ge_const_mul_eq_one_of_exp_bound`,
  `exists_pos_tendsto_measureReal_sum_inter_ge_mul_div_eq_one`,
  `exists_dependent_sequential_domination_witness`.

## Source correspondence

- `main.tex`, Subsection 3.1 (lines 483–554):
  - Theorem (, lines 485–491):
    `Papers.arxiv_2305_01085.hasLaw_sum_binomial_of_iIndepFun_zero_or_one`,
    `Papers.arxiv_2305_01085.binomial_real_abs_sub_gt_lt_two_mul_exp`,
    `Papers.arxiv_2305_01085.measureReal_abs_sub_gt_lt_two_mul_exp_of_hasLaw_binomial`,
    `Papers.arxiv_2305_01085.measureReal_abs_sum_sub_gt_lt_two_mul_exp_of_iIndepFun`.
  - Lemma 3.6 (, lines 494–496):
    `Papers.arxiv_2305_01085.binomial_real_gt_one_sub_mul_gt_one_sub_two_mul_exp` and
    `Papers.arxiv_2305_01085.measureReal_gt_one_sub_mul_gt_one_sub_two_mul_exp_of_hasLaw_binomial`
  - Sequential domination and Lemma 3.7 (, lines 498–505):
    `Papers.arxiv_2305_01085.binomial_real_ge_le_measureReal_sum_ge`,
    `Papers.arxiv_2305_01085.binomial_real_ge_le_measureReal_sum_ge_of_lt_cond`,
    `Papers.arxiv_2305_01085.measureReal_sum_ge_one_sub_mul_gt_one_sub_two_mul_exp`,
    `Papers.arxiv_2305_01085.measureReal_sum_ge_one_sub_mul_gt_one_sub_two_mul_exp_of_le_prob`,
    `Papers.arxiv_2305_01085.tendsto_nat_div_atTop_of_le_log`,
    `Papers.arxiv_2305_01085.tendsto_measureReal_sum_ge_one_sub_mul_eq_one`.
  - Observation 3.8 (, lines 534–553):
    `Papers.arxiv_2305_01085.measureReal_sum_inter_ge_two_mul_one_sub_sub_one_gt`,
    `Papers.arxiv_2305_01085.measureReal_sum_inter_ge_one_ninth_sub_gt`,
    `Papers.arxiv_2305_01085.five_ninths_le_one_sub_inv_sub_inv_sq`,
    `Papers.arxiv_2305_01085.tendsto_measureReal_ge_const_mul_eq_one_of_exp_bound`,
    `Papers.arxiv_2305_01085.exists_pos_tendsto_measureReal_sum_inter_ge_mul_div_eq_one`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval ENNReal NNReal

namespace Papers.arxiv_2305_01085

/-! ### Independent `{0, 1}` sums and the strict two-sided Chernoff bound -/

section TwoSidedChernoff

/-- **Strict two-sided multiplicative Chernoff bound on `Bin(n, p)`**: for all `n : ℕ`,
`p : unitInterval`, and `t : ℝ` with `0 ≤ t ≤ n * p`,
`Bin(n, p).real {k | |k - n * p| > t} < 2 * exp (-t ^ 2 / (3 * (n * p)))`.
When `n * p = 0`, `0 ≤ t ≤ 0` forces `t = 0` so the right-hand side equals `2`; when `0 < t`,
`0 < n * p` automatically holds so the denominator `3 * (n * p)` is strictly positive. -/
theorem binomial_real_abs_sub_gt_lt_two_mul_exp (n : ℕ) (p : unitInterval) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ (n : ℝ) * (p : ℝ)) :
    Bin(n, p).real {k : ℕ | |(k : ℝ) - (n : ℝ) * (p : ℝ)| > t} <
      2 * Real.exp (-t ^ 2 / (3 * ((n : ℝ) * (p : ℝ)))) := by
  set m : ℝ := (n : ℝ) * (p : ℝ)
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact lt_of_le_of_lt measureReal_le_one one_lt_two
  · have hm_pos : 0 < m := lt_of_lt_of_le ht_pos ht1
    have hpn : (p : ℝ) * (n : ℝ) = m := mul_comm (p : ℝ) (n : ℝ)
    set δ : ℝ := t / m
    have hδ0 : 0 ≤ δ := (div_pos ht_pos hm_pos).le
    have hδ1 : δ ≤ 1 := (div_le_one hm_pos).mpr ht1
    have hup_eq : (1 + δ) * ((p : ℝ) * (n : ℝ)) = m + t := by
      rw [hpn]; dsimp only [δ]; field_simp [hm_pos.ne']
    have hlo_eq : (1 - δ) * ((p : ℝ) * (n : ℝ)) = m - t := by
      rw [hpn]; dsimp only [δ]; field_simp [hm_pos.ne']
    have hsub : {k : ℕ | |(k : ℝ) - m| > t} ⊆
        {k : ℕ | (1 + δ) * ((p : ℝ) * (n : ℝ)) ≤ (k : ℝ)} ∪
          {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * (n : ℝ))} := fun k hk ↦ by
      simp only [Set.mem_ofPred_eq, gt_iff_lt, lt_abs] at hk
      simp only [Set.mem_union, Set.mem_ofPred_eq, hup_eq, hlo_eq]
      rcases hk with hk_hi | hk_lo <;> [left; right] <;> linarith
    have hmono := (measureReal_mono (μ := Bin(n, p)) hsub).trans (measureReal_union_le _ _)
    have hup := binomial_real_ge_one_add_mul_le_exp_div_three n p hδ0 hδ1
    have hlo := binomial_real_le_one_sub_mul_le_exp n p hδ0
    have hexp_up : -((p : ℝ) * (n : ℝ)) * δ ^ 2 / 3 = -t ^ 2 / (3 * m) := by
      rw [hpn]; dsimp only [δ]; field_simp [hm_pos.ne']
    have hexp_lo : -((p : ℝ) * (n : ℝ)) * δ ^ 2 / 2 = -t ^ 2 / (2 * m) := by
      rw [hpn]; dsimp only [δ]; field_simp [hm_pos.ne']
    rw [hexp_up] at hup; rw [hexp_lo] at hlo
    have hstrict : Real.exp (-t ^ 2 / (2 * m)) < Real.exp (-t ^ 2 / (3 * m)) := by
      refine Real.exp_lt_exp.mpr ?_
      have hdiv : t ^ 2 / (3 * m) < t ^ 2 / (2 * m) :=
        div_lt_div_of_pos_left (sq_pos_of_pos ht_pos) (by positivity) (by linarith)
      have hneg1 : -t ^ 2 / (2 * m) = -(t ^ 2 / (2 * m)) := by ring
      have hneg2 : -t ^ 2 / (3 * m) = -(t ^ 2 / (3 * m)) := by ring
      linarith
    linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Any a.e.-measurable `{0, 1}`-valued random variable `W : Ω → ℕ` on a probability space `(Ω, P)`
with `P.real {ω | W ω = 1} = p` has native Bernoulli law `Ber((1 : ℕ), 0, p)`. -/
theorem hasLaw_bernoulliMeasure_of_ae_zero_or_one [IsProbabilityMeasure P] {W : Ω → ℕ}
    {p : unitInterval} (hW : AEMeasurable W P) (h01 : ∀ᵐ ω ∂P, W ω = 0 ∨ W ω = 1)
    (hp : P.real {ω | W ω = 1} = (p : ℝ)) :
    HasLaw W Ber((1 : ℕ), 0, p) P := by
  refine ⟨hW, ?_⟩
  let μ : Measure ℕ := P.map W
  have hprob : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hW).mpr inferInstance
  have hcompl_zero : μ ({0, 1} : Set ℕ)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hW MeasurableSet.of_discrete]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp h01)
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hω
    exact hω
  have hpair_one : μ.real ({0, 1} : Set ℕ) = 1 := by
    have h := probReal_compl_eq_one_sub (μ := μ) (s := ({0, 1} : Set ℕ)) MeasurableSet.of_discrete
    have hc : μ.real ({0, 1} : Set ℕ)ᶜ = 0 := by simp [Measure.real, hcompl_zero]
    linarith
  have h1 : μ.real {1} = (p : ℝ) := by
    dsimp only [μ, Measure.real]
    rwa [Measure.map_apply_of_aemeasurable hW (measurableSet_singleton 1)]
  have h0 : μ.real {0} = 1 - (p : ℝ) := by
    have hunion : ({0, 1} : Set ℕ) = ({0} : Set ℕ) ∪ {1} := by
      ext k; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    have hadd : μ.real ({0} ∪ {1}) = μ.real {0} + μ.real {1} :=
      measureReal_union (by simp) (measurableSet_singleton 1)
    rw [← hunion, hpair_one, h1] at hadd; linarith
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  match k with
  | 0 =>
    rw [h0]
    exact (bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0)
      (by simp) rfl).symm
  | 1 =>
    rw [h1]
    exact (bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1)
      rfl (by simp)).symm
  | k + 2 =>
    have hsub : ({k + 2} : Set ℕ) ⊆ ({0, 1} : Set ℕ)ᶜ := by
      intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; simp
    have hk0 : μ.real {k + 2} = 0 := by simp [Measure.real, measure_mono_null hsub hcompl_zero]
    rw [hk0]
    exact (bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton (k + 2))
      (by simp) (by simp)).symm

/-- The sum of `n` mutually independent a.e.-`{0, 1}`-valued random variables `Z : Fin n → Ω → ℕ`
each taking value `1` with probability `p` has the binomial distribution `Bin(n, p)`. -/
theorem hasLaw_sum_binomial_of_iIndepFun_zero_or_one [IsProbabilityMeasure P] {n : ℕ}
    {p : unitInterval} {Z : Fin n → Ω → ℕ} (hindep : iIndepFun Z P)
    (hmeas : ∀ i, AEMeasurable (Z i) P) (h01 : ∀ i, ∀ᵐ ω ∂P, Z i ω = 0 ∨ Z i ω = 1)
    (hp : ∀ i, P.real {ω | Z i ω = 1} = (p : ℝ)) :
    HasLaw (fun ω ↦ ∑ i : Fin n, Z i ω) Bin(n, p) P := by
  simpa only [Fintype.card_fin] using
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep fun i ↦
      hasLaw_bernoulliMeasure_of_ae_zero_or_one (hmeas i) (h01 i) (hp i)

/-- **Strict two-sided multiplicative Chernoff bound for binomial random variables**: if `Z` has
law `Bin(n, p)` under `P`, then for all `0 ≤ t ≤ n * p`,
`P.real {ω | |(Z ω : ℝ) - n * p| > t} < 2 * exp (-t ^ 2 / (3 * (n * p)))`. -/
theorem measureReal_abs_sub_gt_lt_two_mul_exp_of_hasLaw_binomial {Z : Ω → ℕ} {n : ℕ}
    {p : unitInterval} {t : ℝ} (hZ : HasLaw Z Bin(n, p) P) (ht0 : 0 ≤ t)
    (ht1 : t ≤ (n : ℝ) * (p : ℝ)) :
    P.real {ω | |(Z ω : ℝ) - (n : ℝ) * (p : ℝ)| > t} <
      2 * Real.exp (-t ^ 2 / (3 * ((n : ℝ) * (p : ℝ)))) := by
  rw [hZ.measureReal_eq (p := fun k : ℕ ↦ |(k : ℝ) - (n : ℝ) * (p : ℝ)| > t)
    MeasurableSet.of_discrete]
  exact binomial_real_abs_sub_gt_lt_two_mul_exp n p ht0 ht1

/-- **Strict two-sided multiplicative Chernoff bound for independent `{0, 1}` sums**: if
`Z : Fin n → Ω → ℕ` is a family of mutually independent a.e.-`{0, 1}`-valued random variables on a
probability space `(Ω, P)` with `P.real {ω | Z i ω = 1} = p` for every `i`, then for all
`0 ≤ t ≤ n * p`,
`P.real {ω | |((∑ i, Z i ω : ℕ) : ℝ) - n * p| > t} < 2 * exp (-t ^ 2 / (3 * (n * p)))`. -/
theorem measureReal_abs_sum_sub_gt_lt_two_mul_exp_of_iIndepFun [IsProbabilityMeasure P] {n : ℕ}
    {p : unitInterval} {Z : Fin n → Ω → ℕ} {t : ℝ} (hindep : iIndepFun Z P)
    (hmeas : ∀ i, AEMeasurable (Z i) P) (h01 : ∀ i, ∀ᵐ ω ∂P, Z i ω = 0 ∨ Z i ω = 1)
    (hp : ∀ i, P.real {ω | Z i ω = 1} = (p : ℝ)) (ht0 : 0 ≤ t) (ht1 : t ≤ (n : ℝ) * (p : ℝ)) :
    P.real {ω | |((∑ i : Fin n, Z i ω : ℕ) : ℝ) - (n : ℝ) * (p : ℝ)| > t} <
      2 * Real.exp (-t ^ 2 / (3 * ((n : ℝ) * (p : ℝ)))) :=
  measureReal_abs_sub_gt_lt_two_mul_exp_of_hasLaw_binomial
    (hasLaw_sum_binomial_of_iIndepFun_zero_or_one hindep hmeas h01 hp) ht0 ht1

end TwoSidedChernoff

/-! ### Strict lower-tail binomial concentration -/

section LowerTailChernoff

/-- **Strict lower-tail Chernoff inequality on `Bin(n, p)`**: for all `n : ℕ`, `p : unitInterval`,
and `0 ≤ ε`,
`Bin(n, p).real {k : ℕ | (k : ℝ) > (1 - ε) * (n * p)} > 1 - 2 * exp (-ε ^ 2 * (n * p) / 3)`. -/
theorem binomial_real_gt_one_sub_mul_gt_one_sub_two_mul_exp (n : ℕ) (p : unitInterval) {ε : ℝ}
    (hε : 0 ≤ ε) :
    Bin(n, p).real {k : ℕ | (k : ℝ) > (1 - ε) * ((n : ℝ) * (p : ℝ))} >
      1 - 2 * Real.exp (-ε ^ 2 * ((n : ℝ) * (p : ℝ)) / 3) := by
  set m : ℝ := (n : ℝ) * (p : ℝ)
  have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg n) (unitInterval.nonneg p)
  have hpn : (p : ℝ) * (n : ℝ) = m := mul_comm (p : ℝ) (n : ℝ)
  have hcompl_eq :
      {k : ℕ | (k : ℝ) > (1 - ε) * m} = {k : ℕ | (k : ℝ) ≤ (1 - ε) * ((p : ℝ) * (n : ℝ))}ᶜ := by
    ext k; simp [hpn]
  rw [hcompl_eq, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hlo := binomial_real_le_one_sub_mul_le_exp n p hε
  have hexp_le :
      Real.exp (-((p : ℝ) * (n : ℝ)) * ε ^ 2 / 2) ≤ Real.exp (-ε ^ 2 * m / 3) := by
    rw [hpn]; refine Real.exp_le_exp.mpr ?_
    have hdiv : ε ^ 2 * m / 3 ≤ m * ε ^ 2 / 2 := by
      rw [mul_comm (ε ^ 2) m]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    linarith
  linarith [Real.exp_pos (-ε ^ 2 * m / 3)]

/-- **Strict lower-tail Chernoff inequality for binomial random variables**: if `Z` has law
`Bin(n, p)` under `P`, then for every `0 ≤ ε`,
`P.real {ω | (Z ω : ℝ) > (1 - ε) * (n * p)} > 1 - 2 * exp (-ε ^ 2 * (n * p) / 3)`. -/
theorem measureReal_gt_one_sub_mul_gt_one_sub_two_mul_exp_of_hasLaw_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : Ω → ℕ} {n : ℕ} {p : unitInterval} {ε : ℝ}
    (hZ : HasLaw Z Bin(n, p) P) (hε : 0 ≤ ε) :
    P.real {ω | (Z ω : ℝ) > (1 - ε) * ((n : ℝ) * (p : ℝ))} >
      1 - 2 * Real.exp (-ε ^ 2 * ((n : ℝ) * (p : ℝ)) / 3) := by
  rw [hZ.measureReal_eq (p := fun k : ℕ ↦ (k : ℝ) > (1 - ε) * ((n : ℝ) * (p : ℝ)))
    MeasurableSet.of_discrete]
  exact binomial_real_gt_one_sub_mul_gt_one_sub_two_mul_exp n p hε

end LowerTailChernoff

/-! ### Conditioning helpers and sequential binomial stochastic domination -/

section SequentialBinomialDomination

/-- **One-step upper-tail recursion for `Bin(ℓ + 1, q)`**: for every `ℓ : ℕ`, `q : unitInterval`,
and real threshold `a : ℝ`,
`Bin(ℓ + 1, q).real {m | a ≤ m} =
  (1 - q) * Bin(ℓ, q).real {m | a ≤ m} + q * Bin(ℓ, q).real {m | a - 1 ≤ m}`. -/
theorem binomial_real_ge_succ (ℓ : ℕ) (q : unitInterval) (a : ℝ) :
    Bin(ℓ + 1, q).real {m : ℕ | a ≤ (m : ℝ)} =
      (1 - (q : ℝ)) * Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)} +
        (q : ℝ) * Bin(ℓ, q).real {m : ℕ | a - 1 ≤ (m : ℝ)} := by
  let Q : Measure (ℕ × ℕ) := Bin(ℓ, q).prod Bin(1, q)
  have hfst : HasLaw Prod.fst Bin(ℓ, q) Q := measurePreserving_fst.hasLaw
  have hsnd : HasLaw Prod.snd Bin(1, q) Q := measurePreserving_snd.hasLaw
  have hsum : HasLaw (fun z : ℕ × ℕ ↦ z.1 + z.2) Bin(ℓ + 1, q) Q := by
    simpa only [TauCeti.Probability.binomial_conv_binomial] using
      ((indepFun_iff_hasLaw_prodMk_prod hfst hsnd).2 HasLaw.id).hasLaw_fun_add hfst hsnd
  rw [← hsum.measureReal_eq (p := fun m : ℕ ↦ a ≤ (m : ℝ)) MeasurableSet.of_discrete]
  let S0 : Set (ℕ × ℕ) := {m : ℕ | a ≤ (m : ℝ)} ×ˢ ({0} : Set ℕ)
  let S1 : Set (ℕ × ℕ) := {m : ℕ | a - 1 ≤ (m : ℝ)} ×ˢ ({1} : Set ℕ)
  let Sbad : Set (ℕ × ℕ) := {z : ℕ × ℕ | a ≤ ((z.1 + z.2 : ℕ) : ℝ) ∧ z.2 ≠ 0 ∧ z.2 ≠ 1}
  have hdecomp : {z : ℕ × ℕ | a ≤ ((z.1 + z.2 : ℕ) : ℝ)} = (S0 ∪ S1) ∪ Sbad := by
    ext ⟨m, b⟩
    simp only [S0, S1, Sbad, Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Nat.cast_add]
    match b with
    | 0 => simp
    | 1 =>
      simp only [Nat.cast_one, one_ne_zero, and_false, false_or, ne_eq, not_true_eq_false,
        or_false, and_true]
      constructor <;> intro h <;> linarith
    | b + 2 =>
      have hb1 : b + 2 ≠ 1 := by omega
      simp [hb1]
  have hbad_null : Q Sbad = 0 := by
    have hsub : Sbad ⊆ Set.univ ×ˢ ({0, 1} : Set ℕ)ᶜ := fun ⟨_, b⟩ ⟨_, hb0, hb1⟩ ↦
      ⟨trivial, by simp [hb0, hb1]⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, binomial_one_eq_bernoulliMeasure]
    have hc : Ber((1 : ℕ), 0, q) ({0, 1} : Set ℕ)ᶜ = 0 :=
      bernoulliMeasure_apply_of_notMem_of_notMem q MeasurableSet.of_discrete (by simp) (by simp)
    simp [hc]
  have hdisj_bad : Disjoint (S0 ∪ S1) Sbad :=
    Set.disjoint_left.mpr fun ⟨_, _⟩ h01 ⟨_, hb0, hb1⟩ ↦ by
      rcases h01 with ⟨_, h⟩ | ⟨_, h⟩
      · exact hb0 (Set.mem_singleton_iff.mp h)
      · exact hb1 (Set.mem_singleton_iff.mp h)
  have hdisj_01 : Disjoint S0 S1 := Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, h0⟩ ⟨_, h1⟩ ↦
    zero_ne_one ((Set.mem_singleton_iff.mp h0).symm.trans (Set.mem_singleton_iff.mp h1))
  have hQ0 : Q.real S0 = (1 - (q : ℝ)) * Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)} := by
    dsimp only [Q, S0, Measure.real]
    rw [Measure.prod_prod, ENNReal.toReal_mul]
    have h0 : (Bin(1, q) {0}).toReal = 1 - (q : ℝ) := by
      simpa only [Measure.real, pow_one] using binomial_real_zero 1 q
    rw [h0, mul_comm]
  have hQ1 : Q.real S1 = (q : ℝ) * Bin(ℓ, q).real {m : ℕ | a - 1 ≤ (m : ℝ)} := by
    dsimp only [Q, S1, Measure.real]
    rw [Measure.prod_prod, ENNReal.toReal_mul]
    have h1 : (Bin(1, q) {1}).toReal = (q : ℝ) := by
      simpa only [Measure.real, pow_one] using binomial_real_self 1 q
    rw [h1, mul_comm]
  rw [hdecomp, measureReal_union hdisj_bad MeasurableSet.of_discrete,
    measureReal_union hdisj_01 MeasurableSet.of_discrete]
  have hQbad : Q.real Sbad = 0 := by simp [Measure.real, hbad_null]
  rw [hQbad, add_zero, hQ0, hQ1]

/-- **Upper-tail monotonicity of `Bin(ℓ, q)` in the success probability**: for `p ≤ q` in
`unitInterval` and every `a : ℝ`,
`Bin(ℓ, p).real {m | a ≤ m} ≤ Bin(ℓ, q).real {m | a ≤ m}`. -/
theorem binomial_real_ge_mono_prob (ℓ : ℕ) {p q : unitInterval} (hpq : p ≤ q) (a : ℝ) :
    Bin(ℓ, p).real {m : ℕ | a ≤ (m : ℝ)} ≤ Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)} := by
  induction ℓ generalizing a with
  | zero => simp [binomial_zero]
  | succ ℓ ih =>
    rw [binomial_real_ge_succ ℓ p a, binomial_real_ge_succ ℓ q a]
    have hAB :
        Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)} ≤ Bin(ℓ, q).real {m : ℕ | a - 1 ≤ (m : ℝ)} :=
      measureReal_mono fun m hm ↦ by simp only [Set.mem_ofPred_eq] at hm ⊢; linarith
    have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
    have hpq' : (p : ℝ) ≤ (q : ℝ) := hpq
    calc
      (1 - (p : ℝ)) * Bin(ℓ, p).real {m : ℕ | a ≤ (m : ℝ)} +
          (p : ℝ) * Bin(ℓ, p).real {m : ℕ | a - 1 ≤ (m : ℝ)}
        ≤ (1 - (p : ℝ)) * Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)} +
            (p : ℝ) * Bin(ℓ, q).real {m : ℕ | a - 1 ≤ (m : ℝ)} :=
          add_le_add (mul_le_mul_of_nonneg_left (ih a) hp1)
            (mul_le_mul_of_nonneg_left (ih (a - 1)) hp0)
      _ = Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)} +
            (p : ℝ) * (Bin(ℓ, q).real {m : ℕ | a - 1 ≤ (m : ℝ)} -
              Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)}) := by ring
      _ ≤ Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)} +
            (q : ℝ) * (Bin(ℓ, q).real {m : ℕ | a - 1 ≤ (m : ℝ)} -
              Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)}) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hpq' (sub_nonneg.mpr hAB)) _
      _ = (1 - (q : ℝ)) * Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)} +
            (q : ℝ) * Bin(ℓ, q).real {m : ℕ | a - 1 ≤ (m : ℝ)} := by ring

private def prefixAtom {Ω : Type*} {ℓ : ℕ} (W : Fin (ℓ + 1) → Ω → ℕ)
    (b : Fin ℓ → Bool) : Set Ω :=
  {ω | ∀ j : Fin ℓ, W j.castSucc ω = if b j then 1 else 0}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- On any finite measure space, a lower bound `r ≤ (P[|C]).real E` holding whenever `P C ≠ 0`
implies the unconditional product inequality `r * P.real C ≤ P.real (C ∩ E)`. -/
theorem mul_measureReal_le_of_cond_ge [IsFiniteMeasure P] {C E : Set Ω} {r : ℝ}
    (hC : MeasurableSet C) (hcond : P C ≠ 0 → r ≤ (P[|C]).real E) :
    r * P.real C ≤ P.real (C ∩ E) := by
  by_cases hPC : P C = 0
  · simp [Measure.real, hPC, measure_mono_null Set.inter_subset_left hPC]
  · have hmul_real : (P[|C]).real E * P.real C = P.real (C ∩ E) := by
      dsimp only [Measure.real]
      rw [← ENNReal.toReal_mul, cond_mul_eq_inter hC E P]
    rw [← hmul_real]
    exact mul_le_mul_of_nonneg_right (hcond hPC) measureReal_nonneg

/-- **Finite-fiber conditioning aggregation**: if `ξ : Ω → α` takes values in a finite measurable
singleton type `α` and `r * P.real {ω | ξ ω = x} ≤ P.real ({ω | ξ ω = x} ∩ E)` holds for every
`x ∈ S`, then `r * P.real {ω | ξ ω ∈ S} ≤ P.real ({ω | ξ ω ∈ S} ∩ E)`. -/
theorem mul_measureReal_le_of_fiber_le {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [IsFiniteMeasure P] {ξ : Ω → α} (hξ : Measurable ξ) (S : Set α)
    {E : Set Ω} (hE : MeasurableSet E) {r : ℝ}
    (hfiber : ∀ x ∈ S, r * P.real {ω | ξ ω = x} ≤ P.real ({ω | ξ ω = x} ∩ E)) :
    r * P.real {ω | ξ ω ∈ S} ≤ P.real ({ω | ξ ω ∈ S} ∩ E) := by
  classical
  cases nonempty_fintype α
  let F : Finset α := Finset.univ.filter (· ∈ S)
  have hL_set : {ω | ξ ω ∈ S} = ⋃ x ∈ F, {ω | ξ ω = x} := by ext ω; simp [F]
  have hR_set : {ω | ξ ω ∈ S} ∩ E = ⋃ x ∈ F, ({ω | ξ ω = x} ∩ E) := by ext ω; simp [F]
  have hdisj_L : (↑F : Set α).PairwiseDisjoint (fun x : α ↦ {ω | ξ ω = x}) :=
    fun x _ y _ hne ↦ Set.disjoint_left.mpr fun ω hx hy ↦ hne (hx.symm.trans hy)
  have hdisj_R : (↑F : Set α).PairwiseDisjoint (fun x : α ↦ {ω | ξ ω = x} ∩ E) :=
    fun x _ y _ hne ↦ Set.disjoint_left.mpr fun ω hx hy ↦ hne (hx.1.symm.trans hy.1)
  rw [hR_set, hL_set,
    measureReal_biUnion_finset hdisj_L (fun x _ ↦ hξ (measurableSet_singleton x)),
    measureReal_biUnion_finset hdisj_R (fun x _ ↦ (hξ (measurableSet_singleton x)).inter hE),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx ↦ hfiber x (Finset.mem_filter.mp hx).2

/-- If at step `i : Fin ℓ` the prefix variables `W 0, ..., W (i - 1)` factor through a finite
random element `ξ : Ω → α` on whose fibers `W i = 1` has conditional probability at least `r`, then
every prefix cylinder atom satisfies the sequential lower bound `r * P(atom) ≤ P(atom ∩ {W_i = 1})`.
-/
theorem prefix_cond_of_fiber {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [IsFiniteMeasure P] {ℓ : ℕ} {W : Fin ℓ → Ω → ℕ} {i : Fin ℓ}
    {ξ : Ω → α} (hWi : Measurable (W i)) (hξ : Measurable ξ) {f : Fin i.val → α → ℕ}
    (hfactor : ∀ (j : Fin i.val) (ω : Ω), W (j.castLT (j.isLt.trans i.isLt)) ω = f j (ξ ω))
    {r : ℝ} (hfiber : ∀ x : α, r * P.real {ω | ξ ω = x} ≤ P.real {ω | ξ ω = x ∧ W i ω = 1})
    (v : Fin i.val → ℕ) :
    r * P.real {ω | ∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
      P.real {ω |
        (∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ W i ω = 1} := by
  let S : Set α := {x | ∀ j : Fin i.val, f j x = v j}
  have hS :
      {ω | ∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j} = {ω | ξ ω ∈ S} := by
    ext ω; simp [S, hfactor]
  have hSE :
      {ω | (∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ W i ω = 1} =
        {ω | ξ ω ∈ S} ∩ {ω | W i ω = 1} := by
    ext ω; simp [S, hfactor]
  rw [hS, hSE]
  exact mul_measureReal_le_of_fiber_le hξ S (hWi (measurableSet_singleton 1)) fun x _ ↦ hfiber x

private lemma measureReal_eq_sum_prefixAtoms [IsFiniteMeasure P] {ℓ : ℕ}
    {W : Fin (ℓ + 1) → Ω → ℕ} (hmeas : ∀ i, Measurable (W i))
    (h01 : ∀ i, ∀ᵐ ω ∂P, W i ω = 0 ∨ W i ω = 1) {E : Set Ω} (hE : MeasurableSet E) :
    P.real E = ∑ b : Fin ℓ → Bool, P.real (prefixAtom W b ∩ E) := by
  have hatom_meas : ∀ b : Fin ℓ → Bool, MeasurableSet (prefixAtom W b) := fun b ↦ by
    have heq : prefixAtom W b = ⋂ j : Fin ℓ, (W j.castSucc) ⁻¹' {if b j then 1 else 0} := by
      ext ω; simp [prefixAtom]
    rw [heq]; exact MeasurableSet.iInter fun j ↦ hmeas j.castSucc (measurableSet_singleton _)
  let Good : Set Ω := {ω | ∀ j : Fin ℓ, W j.castSucc ω = 0 ∨ W j.castSucc ω = 1}
  have hgood_compl : P Goodᶜ = 0 :=
    ae_iff.mp (Filter.eventually_all.mpr fun j : Fin ℓ ↦ h01 j.castSucc)
  have hunion_good : (⋃ b : Fin ℓ → Bool, prefixAtom W b) = Good := by
    ext ω; simp only [Set.mem_iUnion, prefixAtom, Good, Set.mem_ofPred_eq]
    refine ⟨fun ⟨b, hb⟩ j ↦ by rw [hb j]; cases b j <;> simp, fun hω ↦ ?_⟩
    refine ⟨fun j ↦ decide (W j.castSucc ω = 1), fun j ↦ ?_⟩
    rcases hω j with h0 | h1
    · simp [h0]
    · simp [h1]
  have hdisj : (Set.univ : Set (Fin ℓ → Bool)).PairwiseDisjoint (fun b ↦ prefixAtom W b ∩ E) := by
    intro b₁ _ b₂ _ hne; refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
    ext j; have hj := (h1.1 j).symm.trans (h2.1 j)
    cases h₁ : b₁ j <;> cases h₂ : b₂ j <;> simp_all
  have hsum : ∑ b : Fin ℓ → Bool, P.real (prefixAtom W b ∩ E) = P.real (Good ∩ E) := by
    have hbiUnion :
        (⋃ b ∈ (Finset.univ : Finset (Fin ℓ → Bool)), prefixAtom W b ∩ E) = Good ∩ E := by
      rw [← hunion_good]; ext ω; simp
    rw [← hbiUnion, measureReal_biUnion_finset
      (fun b₁ _ b₂ _ hne ↦ hdisj trivial trivial hne) (fun b _ ↦ (hatom_meas b).inter hE)]
  rw [hsum]
  have hdiff : E = (Good ∩ E) ∪ (Goodᶜ ∩ E) := by ext ω; by_cases hω : ω ∈ Good <;> simp [hω]
  have hG_meas : MeasurableSet Good := by
    have heq : Good = ⋂ j : Fin ℓ, (W j.castSucc) ⁻¹' ({0, 1} : Set ℕ) := by ext ω; simp [Good]
    rw [heq]; exact MeasurableSet.iInter fun j ↦ hmeas j.castSucc MeasurableSet.of_discrete
  have hdisj_G : Disjoint (Good ∩ E) (Goodᶜ ∩ E) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
  have hnull_c : P.real (Goodᶜ ∩ E) = 0 := by
    simp [Measure.real, measure_mono_null Set.inter_subset_left hgood_compl]
  conv_lhs => rw [hdiff]
  rw [measureReal_union hdisj_G (hG_meas.compl.inter hE), hnull_c, add_zero]

/-- **Sequential binomial upper-tail stochastic domination**: if `W : Fin ℓ → Ω → ℕ` is a sequence
of measurable a.e.-`{0, 1}`-valued random variables on `(Ω, P)` such that at each step `i : Fin ℓ`
and on every prefix cylinder atom `A_v = {ω | ∀ j < i, W j ω = v j}`,
`q * P.real A_v ≤ P.real (A_v ∩ {ω | W i ω = 1})`, then for every real threshold `a : ℝ`,
`Bin(ℓ, q).real {m | a ≤ m} ≤ P.real {ω | a ≤ ∑ i : Fin ℓ, (W i ω : ℝ)}`. -/
theorem binomial_real_ge_le_measureReal_sum_ge [IsProbabilityMeasure P] {ℓ : ℕ} {q : unitInterval}
    {W : Fin ℓ → Ω → ℕ} (hmeas : ∀ i, Measurable (W i))
    (h01 : ∀ i, ∀ᵐ ω ∂P, W i ω = 0 ∨ W i ω = 1)
    (hcond : ∀ (i : Fin ℓ) (v : Fin i.val → ℕ),
      (q : ℝ) * P.real {ω | ∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
        P.real {ω |
          (∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ W i ω = 1})
    (a : ℝ) :
    Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)} ≤ P.real {ω | a ≤ ∑ i : Fin ℓ, (W i ω : ℝ)} := by
  induction ℓ generalizing a with
  | zero => by_cases ha : a ≤ 0 <;> simp [binomial_zero, ha]
  | succ ℓ ih =>
    let W' : Fin ℓ → Ω → ℕ := fun j ↦ W j.castSucc
    have hIH_a := ih (W := W') (fun j ↦ hmeas j.castSucc) (fun j ↦ h01 j.castSucc)
      (fun i v ↦ hcond i.castSucc v) a
    have hIH_a1 := ih (W := W') (fun j ↦ hmeas j.castSucc) (fun j ↦ h01 j.castSucc)
      (fun i v ↦ hcond i.castSucc v) (a - 1)
    have hE_tot : MeasurableSet {ω | a ≤ ∑ i : Fin (ℓ + 1), (W i ω : ℝ)} :=
      measurableSet_le measurable_const
        (Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.of_discrete.comp (hmeas i))
    have hE_pref : ∀ c : ℝ, MeasurableSet {ω | c ≤ ∑ j : Fin ℓ, (W' j ω : ℝ)} := fun _ ↦
      measurableSet_le measurable_const
        (Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.of_discrete.comp (hmeas j.castSucc))
    have hstep_atom : ∀ b : Fin ℓ → Bool,
        (1 - (q : ℝ)) * P.real (prefixAtom W b ∩ {ω | a ≤ ∑ j : Fin ℓ, (W' j ω : ℝ)}) +
          (q : ℝ) * P.real (prefixAtom W b ∩ {ω | a - 1 ≤ ∑ j : Fin ℓ, (W' j ω : ℝ)}) ≤
        P.real (prefixAtom W b ∩ {ω | a ≤ ∑ i : Fin (ℓ + 1), (W i ω : ℝ)}) := by
      intro b
      let s_b : ℝ := ∑ j : Fin ℓ, ((if b j then (1 : ℕ) else 0 : ℕ) : ℝ)
      have hsum_on_atom : ∀ ω ∈ prefixAtom W b, ∑ j : Fin ℓ, (W' j ω : ℝ) = s_b :=
        fun ω hω ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp only [W']; rw [hω j]
      have hpref_eq : ∀ {c : ℝ}, c ≤ s_b →
          prefixAtom W b ∩ {ω | c ≤ ∑ j : Fin ℓ, (W' j ω : ℝ)} = prefixAtom W b := fun hc ↦
        Set.inter_eq_left.mpr fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, hsum_on_atom ω hω]; exact hc
      have hpref_empty : ∀ {c : ℝ}, ¬ c ≤ s_b →
          prefixAtom W b ∩ {ω | c ≤ ∑ j : Fin ℓ, (W' j ω : ℝ)} = ∅ := fun hc ↦ by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]; intro hω; rw [hsum_on_atom ω hω]; exact hc
      by_cases ha_le : a ≤ s_b
      · have h3 : prefixAtom W b ∩ {ω | a ≤ ∑ i : Fin (ℓ + 1), (W i ω : ℝ)} = prefixAtom W b :=
          Set.inter_eq_left.mpr fun ω hω ↦ by
            simp only [Set.mem_ofPred_eq, Fin.sum_univ_castSucc]
            change a ≤ (∑ j : Fin ℓ, (W' j ω : ℝ)) + (W (Fin.last ℓ) ω : ℝ)
            rw [hsum_on_atom ω hω]; linarith [Nat.cast_nonneg (α := ℝ) (W (Fin.last ℓ) ω)]
        rw [hpref_eq ha_le, hpref_eq (by linarith : a - 1 ≤ s_b), h3]; linarith
      · by_cases ha1_le : a - 1 ≤ s_b
        · rw [hpref_empty ha_le, hpref_eq ha1_le, measureReal_empty, mul_zero, zero_add]
          have hlast := hcond (Fin.last ℓ) (fun j ↦ if b j then 1 else 0)
          have hatom_eq :
              {ω | ∀ j : Fin (Fin.last ℓ).val,
                W (j.castLT (j.isLt.trans (Fin.last ℓ).isLt)) ω = if b j then 1 else 0} =
              prefixAtom W b := rfl
          rw [hatom_eq] at hlast
          refine hlast.trans (measureReal_mono fun ω ⟨hω, hW1⟩ ↦ ⟨hω, ?_⟩)
          simp only [Set.mem_ofPred_eq, Fin.sum_univ_castSucc]
          change a ≤ (∑ j : Fin ℓ, (W' j ω : ℝ)) + (W (Fin.last ℓ) ω : ℝ)
          rw [hsum_on_atom ω hω, hW1, Nat.cast_one]; linarith
        · simp only [hpref_empty ha_le, hpref_empty ha1_le, measureReal_empty, mul_zero, add_zero]
          exact measureReal_nonneg
    have hq0 : 0 ≤ (q : ℝ) := unitInterval.nonneg q
    have hq1 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr (unitInterval.le_one q)
    rw [binomial_real_ge_succ ℓ q a]
    calc
      (1 - (q : ℝ)) * Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)} +
          (q : ℝ) * Bin(ℓ, q).real {m : ℕ | a - 1 ≤ (m : ℝ)}
        ≤ (1 - (q : ℝ)) * P.real {ω | a ≤ ∑ j : Fin ℓ, (W' j ω : ℝ)} +
            (q : ℝ) * P.real {ω | a - 1 ≤ ∑ j : Fin ℓ, (W' j ω : ℝ)} :=
          add_le_add (mul_le_mul_of_nonneg_left hIH_a hq1) (mul_le_mul_of_nonneg_left hIH_a1 hq0)
      _ = ∑ b : Fin ℓ → Bool,
            ((1 - (q : ℝ)) * P.real (prefixAtom W b ∩ {ω | a ≤ ∑ j : Fin ℓ, (W' j ω : ℝ)}) +
              (q : ℝ) * P.real (prefixAtom W b ∩ {ω | a - 1 ≤ ∑ j : Fin ℓ, (W' j ω : ℝ)})) := by
          rw [measureReal_eq_sum_prefixAtoms hmeas h01 (hE_pref a),
            measureReal_eq_sum_prefixAtoms hmeas h01 (hE_pref (a - 1)),
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ ∑ b : Fin ℓ → Bool,
            P.real (prefixAtom W b ∩ {ω | a ≤ ∑ i : Fin (ℓ + 1), (W i ω : ℝ)}) :=
          Finset.sum_le_sum fun b _ ↦ hstep_atom b
      _ = P.real {ω | a ≤ ∑ i : Fin (ℓ + 1), (W i ω : ℝ)} :=
          (measureReal_eq_sum_prefixAtoms hmeas h01 hE_tot).symm

/-- Variant of `binomial_real_ge_le_measureReal_sum_ge` phrasing the prefix cylinder condition via
`∀ j : Fin ℓ, j < i → W j ω = v j` without `Fin.castLT`. -/
theorem binomial_real_ge_le_measureReal_sum_ge_of_lt_cond [IsProbabilityMeasure P] {ℓ : ℕ}
    {q : unitInterval} {W : Fin ℓ → Ω → ℕ} (hmeas : ∀ i, Measurable (W i))
    (h01 : ∀ i, ∀ᵐ ω ∂P, W i ω = 0 ∨ W i ω = 1)
    (hcond : ∀ (i : Fin ℓ) (v : Fin ℓ → ℕ),
      (q : ℝ) * P.real {ω | ∀ j : Fin ℓ, j < i → W j ω = v j} ≤
        P.real {ω | (∀ j : Fin ℓ, j < i → W j ω = v j) ∧ W i ω = 1})
    (a : ℝ) :
    Bin(ℓ, q).real {m : ℕ | a ≤ (m : ℝ)} ≤ P.real {ω | a ≤ ∑ i : Fin ℓ, (W i ω : ℝ)} := by
  refine binomial_real_ge_le_measureReal_sum_ge hmeas h01 (fun i v ↦ ?_) a
  let v' : Fin ℓ → ℕ := fun j ↦ if h : j.val < i.val then v ⟨j.val, h⟩ else 0
  have heq : ∀ ω : Ω,
      (∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j) ↔
        (∀ j : Fin ℓ, j < i → W j ω = v' j) := by
    intro ω; constructor
    · intro h j hj
      have hj' : j.val < i.val := hj
      dsimp only [v']; split_ifs; exact h ⟨j.val, hj'⟩
    · intro h j
      have hj' : j.castLT (j.isLt.trans i.isLt) < i := j.isLt
      have hv := h (j.castLT (j.isLt.trans i.isLt)) hj'
      dsimp only [v'] at hv
      split_ifs at hv with hlt
      · exact hv
      · exact (hlt j.isLt).elim
  simpa only [heq] using hcond i v'

/-- **Sequential binomial tail domination at any lower parameter `p ≤ q`**: if `W` satisfies the
sequential conditional lower bound with parameter `q` and `p ≤ q`, then `W` stochastically dominates
`Bin(ℓ, p)` on every upper tail `{m | a ≤ m}`. -/
theorem binomial_real_ge_le_measureReal_sum_ge_of_le_prob [IsProbabilityMeasure P] {ℓ : ℕ}
    {p q : unitInterval} (hpq : p ≤ q) {W : Fin ℓ → Ω → ℕ} (hmeas : ∀ i, Measurable (W i))
    (h01 : ∀ i, ∀ᵐ ω ∂P, W i ω = 0 ∨ W i ω = 1)
    (hcond : ∀ (i : Fin ℓ) (v : Fin i.val → ℕ),
      (q : ℝ) * P.real {ω | ∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
        P.real {ω |
          (∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ W i ω = 1})
    (a : ℝ) :
    Bin(ℓ, p).real {m : ℕ | a ≤ (m : ℝ)} ≤ P.real {ω | a ≤ ∑ i : Fin ℓ, (W i ω : ℝ)} :=
  (binomial_real_ge_mono_prob ℓ hpq a).trans
    (binomial_real_ge_le_measureReal_sum_ge hmeas h01 hcond a)

/-- **Strict lower-tail concentration for sequential `{0, 1}` variables at a lower parameter
`p ≤ q`**: if `W : Fin ℓ → Ω → ℕ` satisfies the sequential conditional lower bound with parameter
`q` and `p ≤ q`, then for every `0 ≤ ε`,
`P.real {ω | (1 - ε) * ℓ * p ≤ ∑ i, (W i ω : ℝ)} > 1 - 2 * exp (-ε ^ 2 * (ℓ * p) / 3)`. -/
theorem measureReal_sum_ge_one_sub_mul_gt_one_sub_two_mul_exp_of_le_prob [IsProbabilityMeasure P]
    {ℓ : ℕ} {p q : unitInterval} (hpq : p ≤ q) {W : Fin ℓ → Ω → ℕ} {ε : ℝ}
    (hmeas : ∀ i, Measurable (W i)) (h01 : ∀ i, ∀ᵐ ω ∂P, W i ω = 0 ∨ W i ω = 1)
    (hcond : ∀ (i : Fin ℓ) (v : Fin i.val → ℕ),
      (q : ℝ) * P.real {ω | ∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
        P.real {ω |
          (∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ W i ω = 1})
    (hε : 0 ≤ ε) :
    P.real {ω | (1 - ε) * (ℓ : ℝ) * (p : ℝ) ≤ ∑ i : Fin ℓ, (W i ω : ℝ)} >
      1 - 2 * Real.exp (-ε ^ 2 * ((ℓ : ℝ) * (p : ℝ)) / 3) := by
  have hdom := binomial_real_ge_le_measureReal_sum_ge_of_le_prob hpq hmeas h01 hcond
    ((1 - ε) * (ℓ : ℝ) * (p : ℝ))
  have hsub :
      Bin(ℓ, p).real {m : ℕ | (m : ℝ) > (1 - ε) * ((ℓ : ℝ) * (p : ℝ))} ≤
        Bin(ℓ, p).real {m : ℕ | (1 - ε) * (ℓ : ℝ) * (p : ℝ) ≤ (m : ℝ)} :=
    measureReal_mono fun m hm ↦ by simp only [Set.mem_ofPred_eq, gt_iff_lt] at hm ⊢; linarith
  exact lt_of_lt_of_le (binomial_real_gt_one_sub_mul_gt_one_sub_two_mul_exp ℓ p hε)
    (hsub.trans hdom)

/-- **Strict lower-tail concentration for sequential `{0, 1}` variables**: if `W : Fin ℓ → Ω → ℕ`
satisfies the sequential conditional lower bound with parameter `q`, then for every `0 ≤ ε`,
`P.real {ω | (1 - ε) * ℓ * q ≤ ∑ i, (W i ω : ℝ)} > 1 - 2 * exp (-ε ^ 2 * (ℓ * q) / 3)`. -/
theorem measureReal_sum_ge_one_sub_mul_gt_one_sub_two_mul_exp [IsProbabilityMeasure P] {ℓ : ℕ}
    {q : unitInterval} {W : Fin ℓ → Ω → ℕ} {ε : ℝ} (hmeas : ∀ i, Measurable (W i))
    (h01 : ∀ i, ∀ᵐ ω ∂P, W i ω = 0 ∨ W i ω = 1)
    (hcond : ∀ (i : Fin ℓ) (v : Fin i.val → ℕ),
      (q : ℝ) * P.real {ω | ∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
        P.real {ω |
          (∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ W i ω = 1})
    (hε : 0 ≤ ε) :
    P.real {ω | (1 - ε) * (ℓ : ℝ) * (q : ℝ) ≤ ∑ i : Fin ℓ, (W i ω : ℝ)} >
      1 - 2 * Real.exp (-ε ^ 2 * ((ℓ : ℝ) * (q : ℝ)) / 3) :=
  measureReal_sum_ge_one_sub_mul_gt_one_sub_two_mul_exp_of_le_prob le_rfl hmeas h01 hcond hε

end SequentialBinomialDomination

/-! ### Logarithmic block-count divergence and sequential sum asymptotics -/

section LogarithmicBlockAsymptotics

/-- If `k : ℕ → ℕ` satisfies `1 ≤ k n` and `(k n : ℝ) ≤ Real.log n` eventually as `n → ∞`, then the
integer quotient `n / k n` diverges to `+∞` as `n → ∞`. Note that `1 ≤ k n` together with
`(k n : ℝ) ≤ Real.log n` automatically forces `Real.log n ≥ 1 > 0` and hence `n ≥ 3 > 0`. -/
theorem tendsto_nat_div_atTop_of_le_log {k : ℕ → ℕ}
    (hk : ∀ᶠ n in Filter.atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ Real.log (n : ℝ)) :
    Filter.Tendsto (fun n ↦ n / k n) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M
  have hreal : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog_div := hreal.comp tendsto_natCast_atTop_atTop
  filter_upwards [hk, Filter.eventually_gt_atTop 0,
    hlog_div.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((M : ℝ) + 1)))] with
    n ⟨hk1, hklog⟩ hn_pos hlt
  have hn_real : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hk_div : (k n : ℝ) / (n : ℝ) < 1 / ((M : ℝ) + 1) :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right hklog hn_real.le) hlt
  have hmul_lt : (k n : ℝ) * ((M : ℝ) + 1) < (n : ℝ) :=
    (div_lt_div_iff₀ hn_real (by positivity)).mp hk_div |>.trans_eq (one_mul (n : ℝ))
  have hk_one : (1 : ℝ) ≤ (k n : ℝ) := Nat.one_le_cast.mpr hk1
  have hMk_lt : ((M * k n : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
  exact (Nat.le_div_iff_mul_le hk1).mpr (Nat.cast_lt.mp hMk_lt).le

private lemma tendsto_one_sub_const_mul_exp_neg_atTop {ℓ : ℕ → ℕ}
    (hℓ : Filter.Tendsto ℓ Filter.atTop Filter.atTop) {C r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun n ↦ 1 - C * Real.exp (-r * (ℓ n : ℝ))) Filter.atTop (nhds 1) := by
  have hpos := Filter.Tendsto.const_mul_atTop hr (tendsto_natCast_atTop_atTop.comp hℓ)
  have hneg : Filter.Tendsto (fun n ↦ -r * (ℓ n : ℝ)) Filter.atTop Filter.atBot := by
    simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp hpos
  simpa using tendsto_const_nhds.sub ((Real.tendsto_exp_atBot.comp hneg).const_mul C)

/-- **Asymptotic convergence to `1` for sequential `{0, 1}` sums**: if `ℓ n → ∞`, `0 < ε`, the
stepwise lower-bound parameters `q n` are eventually bounded below by `α₀ : unitInterval` with
`0 < α₀`, and `W n : Fin (ℓ n) → Ω n → ℕ` satisfies the sequential conditional lower bound with
parameter `q n` eventually, then
`(P n).real {ω | (1 - ε) * ℓ n * q n ≤ ∑ i, (W n i ω : ℝ)} → 1` as `n → ∞`. -/
theorem tendsto_measureReal_sum_ge_one_sub_mul_eq_one {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℓ : ℕ → ℕ} (hℓ : Filter.Tendsto ℓ Filter.atTop Filter.atTop)
    {q : ℕ → unitInterval} {α₀ : unitInterval} (hα₀ : 0 < (α₀ : ℝ))
    (hq_ge : ∀ᶠ n in Filter.atTop, α₀ ≤ q n) {ε : ℝ} (hε : 0 < ε) {W : ∀ n, Fin (ℓ n) → Ω n → ℕ}
    (hW : ∀ᶠ n in Filter.atTop,
      (∀ i, Measurable (W n i)) ∧ (∀ i, ∀ᵐ ω ∂(P n), W n i ω = 0 ∨ W n i ω = 1) ∧
      (∀ (i : Fin (ℓ n)) (v : Fin i.val → ℕ),
        (q n : ℝ) * (P n).real
            {ω | ∀ j : Fin i.val, W n (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
          (P n).real {ω |
            (∀ j : Fin i.val, W n (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ W n i ω = 1})) :
    Filter.Tendsto
      (fun n ↦ (P n).real {ω | (1 - ε) * (ℓ n : ℝ) * (q n : ℝ) ≤
        ∑ i : Fin (ℓ n), (W n i ω : ℝ)})
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_one_sub_const_mul_exp_neg_atTop hℓ (C := 2) (by positivity : 0 < ε ^ 2 * (α₀ : ℝ) / 3))
    tendsto_const_nhds ?_ (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hq_ge, hW] with n hqn ⟨hmeas, h01, hcond⟩
  have hconc := measureReal_sum_ge_one_sub_mul_gt_one_sub_two_mul_exp hmeas h01 hcond hε.le
  have hqn' : (α₀ : ℝ) ≤ (q n : ℝ) := hqn
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hqn' (sq_nonneg ε)) (Nat.cast_nonneg (ℓ n))
  have hexp_le : Real.exp (-ε ^ 2 * ((ℓ n : ℝ) * (q n : ℝ)) / 3) ≤
      Real.exp (-(ε ^ 2 * (α₀ : ℝ) / 3) * (ℓ n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  linarith

end LogarithmicBlockAsymptotics

/-! ### Bilateral exchange indicator concentration and linear growth -/

section BilateralIndicatorConcentration

/-- For any integer field order `q : ℕ` with `2 < q` (so `3 ≤ q`), Euler's pentagonal lower bound
satisfies `5 / 9 ≤ 1 - 1 / q - 1 / q ^ 2`. -/
theorem five_ninths_le_one_sub_inv_sub_inv_sq {q : ℕ} (hq : 2 < q) :
    (5 / 9 : ℝ) ≤ 1 - 1 / (q : ℝ) - 1 / (q : ℝ) ^ 2 := by
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
  have h1 : 1 / (q : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq3
  have h2 : 1 / (q : ℝ) ^ 2 ≤ 1 / 9 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith : (9 : ℝ) ≤ (q : ℝ) ^ 2)
  linarith

/-- **Pointwise bilateral indicator inequality**: if `X_ind i ω, Y_ind i ω ∈ {0, 1}` and
`X_ind i ω = 1 ∧ Y_ind i ω = 1 → 1 ≤ Z_ind i ω` for every `i : Fin ℓ`, then
`(∑ i, X_ind i ω) + (∑ i, Y_ind i ω) - ℓ ≤ ∑ i, Z_ind i ω`. -/
theorem sum_add_sum_sub_le_sum_of_inter_indicator {Ω : Type*} {ℓ : ℕ}
    {X_ind Y_ind Z_ind : Fin ℓ → Ω → ℕ} {ω : Ω}
    (hX : ∀ i, X_ind i ω = 0 ∨ X_ind i ω = 1) (hY : ∀ i, Y_ind i ω = 0 ∨ Y_ind i ω = 1)
    (hZ : ∀ i, X_ind i ω = 1 ∧ Y_ind i ω = 1 → 1 ≤ Z_ind i ω) :
    (∑ i : Fin ℓ, (X_ind i ω : ℝ)) + (∑ i : Fin ℓ, (Y_ind i ω : ℝ)) - (ℓ : ℝ) ≤
      ∑ i : Fin ℓ, (Z_ind i ω : ℝ) := by
  have hcard : (ℓ : ℝ) = ∑ _i : Fin ℓ, (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnn : (0 : ℝ) ≤ (Z_ind i ω : ℝ) := Nat.cast_nonneg (Z_ind i ω)
  rcases hX i with hXi0 | hXi1 <;> rcases hY i with hYi0 | hYi1
  · rw [hXi0, hYi0]; push_cast; linarith
  · rw [hXi0, hYi1]; push_cast; linarith
  · rw [hXi1, hYi0]; push_cast; linarith
  · have hZi : (1 : ℝ) ≤ (Z_ind i ω : ℝ) := Nat.one_le_cast.mpr (hZ i ⟨hXi1, hYi1⟩)
    rw [hXi1, hYi1]; push_cast; linarith

/-- **Bilateral intersection indicator concentration**: if `X_ind` and `Y_ind` satisfy sequential
conditional lower bounds `≥ α_X` and `≥ α_Y` with `α ≤ α_X` and `α ≤ α_Y`, and `1 ≤ Z_ind i ω`
a.e. whenever `X_ind i ω = 1 ∧ Y_ind i ω = 1`, then for every `0 ≤ ε`,
`P.real {ω | (2 * (1 - ε) * α - 1) * ℓ ≤ ∑ i, (Z_ind i ω : ℝ)} >
  1 - 4 * exp (-ε ^ 2 * (ℓ * α) / 3)`. -/
theorem measureReal_sum_inter_ge_two_mul_one_sub_sub_one_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℓ : ℕ} {α α_X α_Y : unitInterval}
    (hαX : α ≤ α_X) (hαY : α ≤ α_Y) {X_ind Y_ind Z_ind : Fin ℓ → Ω → ℕ} {ε : ℝ}
    (hmeasX : ∀ i, Measurable (X_ind i)) (hmeasY : ∀ i, Measurable (Y_ind i))
    (h01X : ∀ i, ∀ᵐ ω ∂P, X_ind i ω = 0 ∨ X_ind i ω = 1)
    (h01Y : ∀ i, ∀ᵐ ω ∂P, Y_ind i ω = 0 ∨ Y_ind i ω = 1)
    (hZ : ∀ i, ∀ᵐ ω ∂P, X_ind i ω = 1 ∧ Y_ind i ω = 1 → 1 ≤ Z_ind i ω)
    (hcondX : ∀ (i : Fin ℓ) (v : Fin i.val → ℕ),
      (α_X : ℝ) * P.real
          {ω | ∀ j : Fin i.val, X_ind (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
        P.real {ω |
          (∀ j : Fin i.val, X_ind (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ X_ind i ω = 1})
    (hcondY : ∀ (i : Fin ℓ) (v : Fin i.val → ℕ),
      (α_Y : ℝ) * P.real
          {ω | ∀ j : Fin i.val, Y_ind (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
        P.real {ω |
          (∀ j : Fin i.val, Y_ind (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ Y_ind i ω = 1})
    (hε : 0 ≤ ε) :
    P.real {ω | (2 * (1 - ε) * (α : ℝ) - 1) * (ℓ : ℝ) ≤ ∑ i : Fin ℓ, (Z_ind i ω : ℝ)} >
      1 - 4 * Real.exp (-ε ^ 2 * ((ℓ : ℝ) * (α : ℝ)) / 3) := by
  let EX : Set Ω := {ω | (1 - ε) * (ℓ : ℝ) * (α : ℝ) ≤ ∑ i : Fin ℓ, (X_ind i ω : ℝ)}
  let EY : Set Ω := {ω | (1 - ε) * (ℓ : ℝ) * (α : ℝ) ≤ ∑ i : Fin ℓ, (Y_ind i ω : ℝ)}
  let EZ : Set Ω := {ω | (2 * (1 - ε) * (α : ℝ) - 1) * (ℓ : ℝ) ≤ ∑ i : Fin ℓ, (Z_ind i ω : ℝ)}
  have hEX_meas : MeasurableSet EX :=
    measurableSet_le measurable_const
      (Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.of_discrete.comp (hmeasX i))
  have hEY_meas : MeasurableSet EY :=
    measurableSet_le measurable_const
      (Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.of_discrete.comp (hmeasY i))
  have hPX := measureReal_sum_ge_one_sub_mul_gt_one_sub_two_mul_exp_of_le_prob hαX
    hmeasX h01X hcondX hε
  have hPY := measureReal_sum_ge_one_sub_mul_gt_one_sub_two_mul_exp_of_le_prob hαY
    hmeasY h01Y hcondY hε
  have hPXY : P.real (EX ∩ EY) > 1 - 4 * Real.exp (-ε ^ 2 * ((ℓ : ℝ) * (α : ℝ)) / 3) := by
    have h := probReal_compl_eq_one_sub (μ := P) (hEX_meas.inter hEY_meas)
    rw [Set.compl_inter EX EY] at h
    linarith [probReal_compl_eq_one_sub (μ := P) hEX_meas,
      probReal_compl_eq_one_sub (μ := P) hEY_meas, measureReal_union_le (μ := P) EXᶜ EYᶜ]
  have hae : ∀ᵐ ω ∂P, ω ∈ EX ∩ EY → ω ∈ EZ := by
    filter_upwards [Filter.eventually_all.mpr h01X, Filter.eventually_all.mpr h01Y,
      Filter.eventually_all.mpr hZ] with ω hωX hωY hωZ ⟨hEXω, hEYω⟩
    have hpt := sum_add_sum_sub_le_sum_of_inter_indicator hωX hωY hωZ
    simp only [EX, EY, EZ, Set.mem_ofPred_eq] at hEXω hEYω ⊢; linarith
  exact lt_of_lt_of_le hPXY (ENNReal.toReal_mono (measure_ne_top P EZ) (measure_mono_ae hae))

/-- Specialization of `measureReal_sum_inter_ge_two_mul_one_sub_sub_one_gt` when `5 / 9 < α`
(which holds whenever `q > 2` in the finite-field setting) and `0 ≤ ε ≤ 1`:
`P.real {ω | (1 / 9 - 10 / 9 * ε) * ℓ ≤ ∑ i, (Z_ind i ω : ℝ)} >
  1 - 4 * exp (-ε ^ 2 * (ℓ * α) / 3)`. -/
theorem measureReal_sum_inter_ge_one_ninth_sub_gt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℓ : ℕ} {α α_X α_Y : unitInterval}
    (hα59 : (5 / 9 : ℝ) < (α : ℝ)) (hαX : α ≤ α_X) (hαY : α ≤ α_Y)
    {X_ind Y_ind Z_ind : Fin ℓ → Ω → ℕ} {ε : ℝ}
    (hmeasX : ∀ i, Measurable (X_ind i)) (hmeasY : ∀ i, Measurable (Y_ind i))
    (h01X : ∀ i, ∀ᵐ ω ∂P, X_ind i ω = 0 ∨ X_ind i ω = 1)
    (h01Y : ∀ i, ∀ᵐ ω ∂P, Y_ind i ω = 0 ∨ Y_ind i ω = 1)
    (hZ : ∀ i, ∀ᵐ ω ∂P, X_ind i ω = 1 ∧ Y_ind i ω = 1 → 1 ≤ Z_ind i ω)
    (hcondX : ∀ (i : Fin ℓ) (v : Fin i.val → ℕ),
      (α_X : ℝ) * P.real
          {ω | ∀ j : Fin i.val, X_ind (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
        P.real {ω |
          (∀ j : Fin i.val, X_ind (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ X_ind i ω = 1})
    (hcondY : ∀ (i : Fin ℓ) (v : Fin i.val → ℕ),
      (α_Y : ℝ) * P.real
          {ω | ∀ j : Fin i.val, Y_ind (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
        P.real {ω |
          (∀ j : Fin i.val, Y_ind (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ Y_ind i ω = 1})
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    P.real {ω | (1 / 9 - 10 / 9 * ε) * (ℓ : ℝ) ≤ ∑ i : Fin ℓ, (Z_ind i ω : ℝ)} >
      1 - 4 * Real.exp (-ε ^ 2 * ((ℓ : ℝ) * (α : ℝ)) / 3) := by
  refine lt_of_lt_of_le (measureReal_sum_inter_ge_two_mul_one_sub_sub_one_gt hαX hαY hmeasX hmeasY
    h01X h01Y hZ hcondX hcondY hε0) (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg ℓ)).trans hω

/-- **Asymptotic linear lower bound from exponential bilateral concentration**: if `ℓ n → ∞`,
`1 / 2 < α`, and for `ε = (2 * α - 1) / (4 * α) > 0` the random variables `Z_sum n` eventually
satisfy `(P n).real {ω | (2 * (1 - ε) * α - 1) * ℓ n ≤ Z_sum n ω} ≥
  1 - 4 * exp (-ε ^ 2 * (ℓ n * α) / 3)`, then at `c = α - 1 / 2 > 0` we have
`(P n).real {ω | c * ℓ n ≤ Z_sum n ω} → 1` as `n → ∞`. -/
theorem tendsto_measureReal_ge_const_mul_eq_one_of_exp_bound {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℓ : ℕ → ℕ} (hℓ : Filter.Tendsto ℓ Filter.atTop Filter.atTop)
    {α : unitInterval} (hα : (1 / 2 : ℝ) < (α : ℝ)) {Z_sum : ∀ n, Ω n → ℝ}
    (hbound : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n in Filter.atTop,
      1 - 4 * Real.exp (-ε ^ 2 * ((ℓ n : ℝ) * (α : ℝ)) / 3) ≤
        (P n).real {ω | (2 * (1 - ε) * (α : ℝ) - 1) * (ℓ n : ℝ) ≤ Z_sum n ω}) :
    Filter.Tendsto
      (fun n ↦ (P n).real {ω | ((α : ℝ) - 1 / 2) * (ℓ n : ℝ) ≤ Z_sum n ω})
      Filter.atTop (nhds 1) := by
  have hα_pos : 0 < (α : ℝ) := by linarith
  let ε : ℝ := (2 * (α : ℝ) - 1) / (4 * (α : ℝ))
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have hcoeff : 2 * (1 - ε) * (α : ℝ) - 1 = (α : ℝ) - 1 / 2 := by
    dsimp only [ε]; field_simp [hα_pos.ne']; ring
  have hr : 0 < ε ^ 2 * (α : ℝ) / 3 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_one_sub_const_mul_exp_neg_atTop hℓ (C := 4) hr) tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hbound hε_pos] with n hn
  rw [← hcoeff]
  have hexp_eq :
      Real.exp (-(ε ^ 2 * (α : ℝ) / 3) * (ℓ n : ℝ)) =
        Real.exp (-ε ^ 2 * ((ℓ n : ℝ) * (α : ℝ)) / 3) := by congr 1; ring
  rwa [hexp_eq]

/-- **End-to-end asymptotic linear lower bound for bilateral indicators with `ℓ n = n / k n`**:
suppose `1 ≤ k n` and `(k n : ℝ) ≤ Real.log n` eventually, `1 / 2 < α` (which holds in particular
whenever `2 < q` for `q : ℕ` and `1 - 1 / q - 1 / q ^ 2 < α`), and `X_ind n, Y_ind n, Z_ind n`
satisfy the sequential and bilateral indicator hypotheses on `Fin (n / k n)` eventually. Then there
exists `c > 0` such that `(P n).real {ω | c * (n / k n) ≤ ∑ i, (Z_ind n i ω : ℝ)} → 1` as
`n → ∞`. -/
theorem exists_pos_tendsto_measureReal_sum_inter_ge_mul_div_eq_one {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} (hk : ∀ᶠ n in Filter.atTop, 1 ≤ k n ∧ (k n : ℝ) ≤ Real.log (n : ℝ))
    {α : unitInterval} (hα : (1 / 2 : ℝ) < (α : ℝ))
    {α_X α_Y : ℕ → unitInterval} {X_ind Y_ind Z_ind : ∀ n, Fin (n / k n) → Ω n → ℕ}
    (hseq : ∀ᶠ n in Filter.atTop,
      α ≤ α_X n ∧ α ≤ α_Y n ∧
      (∀ i, Measurable (X_ind n i)) ∧ (∀ i, Measurable (Y_ind n i)) ∧
      (∀ i, ∀ᵐ ω ∂(P n), X_ind n i ω = 0 ∨ X_ind n i ω = 1) ∧
      (∀ i, ∀ᵐ ω ∂(P n), Y_ind n i ω = 0 ∨ Y_ind n i ω = 1) ∧
      (∀ i, ∀ᵐ ω ∂(P n), X_ind n i ω = 1 ∧ Y_ind n i ω = 1 → 1 ≤ Z_ind n i ω) ∧
      (∀ (i : Fin (n / k n)) (v : Fin i.val → ℕ),
        (α_X n : ℝ) * (P n).real
            {ω | ∀ j : Fin i.val, X_ind n (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
          (P n).real {ω |
            (∀ j : Fin i.val, X_ind n (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧
              X_ind n i ω = 1}) ∧
      (∀ (i : Fin (n / k n)) (v : Fin i.val → ℕ),
        (α_Y n : ℝ) * (P n).real
            {ω | ∀ j : Fin i.val, Y_ind n (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
          (P n).real {ω |
            (∀ j : Fin i.val, Y_ind n (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧
              Y_ind n i ω = 1})) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n ↦ (P n).real
          {ω | c * ((n / k n : ℕ) : ℝ) ≤ ∑ i : Fin (n / k n), (Z_ind n i ω : ℝ)})
        Filter.atTop (nhds 1) := by
  refine ⟨(α : ℝ) - 1 / 2, by linarith,
    tendsto_measureReal_ge_const_mul_eq_one_of_exp_bound (tendsto_nat_div_atTop_of_le_log hk) hα
      fun {ε} hε ↦ ?_⟩
  filter_upwards [hseq] with n ⟨hαXn, hαYn, hmX, hmY, h01X, h01Y, hZn, hcX, hcY⟩
  exact (measureReal_sum_inter_ge_two_mul_one_sub_sub_one_gt hαXn hαYn hmX hmY
    h01X h01Y hZn hcX hcY hε.le).le

end BilateralIndicatorConcentration

/-! ### Dependent sequential domination non-vacuity witness -/

section NonVacuityWitness

private noncomputable def witnessWeight : Bool × Bool → ℝ
  | (false, false) => 1 / 10
  | (false, true) => 3 / 10
  | (true, false) => 1 / 10
  | (true, true) => 5 / 10

private lemma witnessWeight_nonneg (ω : Bool × Bool) : 0 ≤ witnessWeight ω := by
  rcases ω with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> norm_num [witnessWeight]

/-- **Concrete dependent non-vacuity witness**: on `Bool × Bool` equipped with a genuinely
non-product probability measure `P` (`W 0` and `W 1` are *not* independent), the `{0, 1}` variables
`W : Fin 2 → Bool × Bool → ℕ` satisfy the sequential conditional lower bound with parameter
`3 / 5 > 5 / 9 > 1 / 2`, stochastically dominate `Bin(2, 3 / 5)` on every upper tail, and satisfy
the bilateral concentration inequality. -/
theorem exists_dependent_sequential_domination_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (q : unitInterval) (W : Fin 2 → Ω → ℕ),
      (5 / 9 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 ∧ ¬ IndepFun (W 0) (W 1) P ∧
      (∀ i, Measurable (W i)) ∧ (∀ i, ∀ᵐ ω ∂P, W i ω = 0 ∨ W i ω = 1) ∧
      (∀ (i : Fin 2) (v : Fin i.val → ℕ),
        (q : ℝ) * P.real {ω | ∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
          P.real {ω |
            (∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ W i ω = 1}) ∧
      (∀ a : ℝ, Bin(2, q).real {m : ℕ | a ≤ (m : ℝ)} ≤
        P.real {ω | a ≤ ∑ i : Fin 2, (W i ω : ℝ)}) := by
  classical
  let P : Measure (Bool × Bool) :=
    ∑ ω : Bool × Bool, ENNReal.ofReal (witnessWeight ω) • Measure.dirac ω
  have hP_apply : ∀ S : Set (Bool × Bool),
      P S = ENNReal.ofReal (∑ ω : Bool × Bool, if ω ∈ S then witnessWeight ω else 0) := by
    intro S
    simp only [P, sum_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      smul_eq_mul]
    rw [ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ by
      split_ifs <;> [exact witnessWeight_nonneg ω; norm_num]]
    refine Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ S <;> simp [hω]
  have hP_univ : P Set.univ = 1 := by
    rw [hP_apply, Fintype.sum_prod_type]
    simp only [Set.mem_univ, ↓reduceIte, Fintype.sum_bool, witnessWeight]; norm_num
  let hprob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hP_eval : ∀ S : Set (Bool × Bool), P.real S =
      (if (false, false) ∈ S then (1 / 10 : ℝ) else 0) +
      (if (false, true) ∈ S then (3 / 10 : ℝ) else 0) +
      (if (true, false) ∈ S then (1 / 10 : ℝ) else 0) +
      (if (true, true) ∈ S then (5 / 10 : ℝ) else 0) := fun S ↦ by
    dsimp only [Measure.real]
    rw [hP_apply, ENNReal.toReal_ofReal (Finset.sum_nonneg fun ω _ ↦ by
      split_ifs <;> [exact witnessWeight_nonneg ω; norm_num]), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, witnessWeight]; ring
  let q : unitInterval := ⟨3 / 5, by norm_num, by norm_num⟩
  let W : Fin 2 → Bool × Bool → ℕ := fun i ω ↦ if (if i = 0 then ω.1 else ω.2) then 1 else 0
  have hmeas : ∀ i, Measurable (W i) := fun _ ↦ Measurable.of_discrete
  have h01 : ∀ i, ∀ᵐ ω ∂P, W i ω = 0 ∨ W i ω = 1 := fun _ ↦
    ae_of_all P fun _ ↦ by dsimp only [W]; split_ifs <;> simp
  have hnot_indep : ¬ IndepFun (W 0) (W 1) P := fun hind ↦ by
    have hmul : P.real (W 0 ⁻¹' {1} ∩ W 1 ⁻¹' {1}) =
        P.real (W 0 ⁻¹' {1}) * P.real (W 1 ⁻¹' {1}) := by
      dsimp only [Measure.real]
      rw [hind.measure_inter_preimage_eq_mul {1} {1} (measurableSet_singleton 1)
        (measurableSet_singleton 1), ENNReal.toReal_mul]
    rw [(by rw [hP_eval]; simp [W] : P.real (W 0 ⁻¹' {1} ∩ W 1 ⁻¹' {1}) = 5 / 10),
      (by rw [hP_eval]; simp [W]; norm_num : P.real (W 0 ⁻¹' {1}) = 6 / 10),
      (by rw [hP_eval]; simp [W]; norm_num : P.real (W 1 ⁻¹' {1}) = 8 / 10)] at hmul
    norm_num at hmul
  have hcond : ∀ (i : Fin 2) (v : Fin i.val → ℕ),
      (q : ℝ) * P.real {ω | ∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j} ≤
        P.real {ω |
          (∀ j : Fin i.val, W (j.castLT (j.isLt.trans i.isLt)) ω = v j) ∧ W i ω = 1} := by
    intro i; fin_cases i
    · intro v; rw [hP_eval, hP_eval]; simp [q, W]; norm_num
    · change ∀ v : Fin 1 → ℕ,
        (q : ℝ) * P.real {ω | ∀ j : Fin 1, W (j.castLT (j.isLt.trans (1 : Fin 2).isLt)) ω = v j} ≤
          P.real {ω |
            (∀ j : Fin 1, W (j.castLT (j.isLt.trans (1 : Fin 2).isLt)) ω = v j) ∧ W 1 ω = 1}
      intro v
      rcases (by omega : v 0 = 0 ∨ v 0 = 1 ∨ (v 0 ≠ 0 ∧ v 0 ≠ 1)) with hv0 | hv1 | ⟨hne0, hne1⟩
      · rw [hP_eval, hP_eval]; simp [hv0, q, W]; norm_num
      · rw [hP_eval, hP_eval]; simp [hv1, q, W]; norm_num
      · rw [hP_eval, hP_eval]; simp [hne0.symm, hne1.symm, q, W]
  exact ⟨Bool × Bool, inferInstance, P, hprob, q, W, by norm_num [q], by norm_num [q],
    hnot_indep, hmeas, h01, hcond, binomial_real_ge_le_measureReal_sum_ge hmeas h01 hcond⟩

end NonVacuityWitness

end Papers.arxiv_2305_01085
