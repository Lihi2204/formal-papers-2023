module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "How many
   Dice Rolls Would It Take to Reach Your Favorite Kind of Number?", arXiv:2302.00143
   (arXiv:2302.00143v1), https://arxiv.org/abs/2302.00143v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.MarkovChain.RandomWalk

import Mathlib.Tactic.NormNum.Prime
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Dice Random Walks, Hitting Rounds, and Dynamic Programming (`arXiv:2302.00143v1`)

Foundational definitions, Markov-chain setup, dynamic-programming recurrence, and preface exact
calculations for hitting-time games on natural-number additive random walks driven by finite
supported dice distributions, following Lucy Martinez and Doron Zeilberger,
*"How many Dice Rolls Would It Take to Reach Your Favorite Kind of Number?"* (compiled TeX title:
*"How Many Dice Rolls Would It Take to Hit Your Favorite Kind of Number?"*, `arXiv:2302.00143v1`,
Preface and *Numerical Dynamical Programming*).

## Main definitions

- `Papers.arxiv_2302_00143.loadedDiePMF`, `fairDiePMF`, `standardDiePMF`: probability mass
  functions on `ℕ` supported on `{1, ..., n}` (and `{1, ..., 6}`).
- `Papers.arxiv_2302_00143.diceWalkLaw`: canonical Markov-chain path law on `ℕ → ℕ` started at
  `init` with increment law `w.toMeasure.additiveWalk`.
- `Papers.arxiv_2302_00143.hittingRound`: first round `k ≥ 1` at which the walk enters
  `{m | P m}` (or `⊤`).
- `Papers.arxiv_2302_00143.surviveProb`, `hitProb`, `roundSurviveProb`, `dpTruncExpectation`,
  `dpRecurrence`: pathwise survival/hitting probabilities, truncated expected duration, and the
  finite-step dynamic-programming recurrence.

## Main results

- `loadedDiePMF_mean_eq`, `loadedDiePMF_mean_pos`, `setGcd_support_loadedDiePMF_eq_one`,
  `fairDiePMF_mean_eq`, `standardDiePMF_mean_eq`: support gcd and mean formulas for loaded and
  fair dice.
- `diceWalkLaw_ae_strictMono`, `diceWalkLaw_ae_le_add_mul`, `hasLaw_partialSums_diceWalkLaw`:
  pathwise monotonicity, linear growth bounds, and partial-sum law identification.
- `dpRecurrence_eq_surviveProb`, `dpTruncExpectation_eq_sum_hitProb_add`: exact agreement of the
  dynamic-programming recurrence with `surviveProb` and decomposition of truncated expectation
  into hitting probabilities plus a tail survival term.
- `prob_hit_one_standard_prime`, `prob_hit_two_standard_prime`,
  `prob_survive_two_standard_prime`, `survive_standard_prime_lower_bound`,
  `pos_survive_standard_prime`: exact round-1 and round-2 prime-hitting probabilities and positive
  survival lower bounds at every finite horizon.

## Source correspondence

- `main.tex` (`arXiv:2302.00143v1`), Preface (`lines 49–93`):
  `standardDiePMF`, `prob_hit_one_standard_prime`, `prob_first_one_hit_two_standard_prime`,
  `prob_first_four_hit_two_standard_prime`, `prob_first_six_hit_two_standard_prime`,
  `prob_hit_two_standard_prime`, `prob_survive_two_standard_prime`,
  `survive_standard_prime_lower_bound`, `pos_survive_standard_prime`.
- `main.tex` (`arXiv:2302.00143v1`), Numerical Dynamical Programming
  (`lines 94–147`): `loadedDiePMF`, `fairDiePMF`, `diceWalkLaw`, `hittingRound`, `surviveProb`,
  `hitProb`, `roundSurviveProb`, `dpTruncExpectation`, `dpRecurrence`,
  `dpRecurrence_eq_surviveProb`, `roundSurviveProb_succ_eq_sum_surviveProb`,
  `dpTruncExpectation_eq_sum_hitProb_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00143

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section DiePMFs

/-- Probability mass function of an `n`-sided loaded die on `ℕ` supported on `{1, ..., n}` with
nonnegative weights `w` summing to `1`. -/
def loadedDiePMF (n : ℕ) (w : ℕ → ℝ) (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1) : PMF ℕ :=
  PMF.ofFinset (fun i ↦ if i ∈ Finset.Icc 1 n then ENNReal.ofReal (w i) else 0)
    (Finset.Icc 1 n)
    (by
      have hcongr : ∑ i ∈ Finset.Icc 1 n,
          (if i ∈ Finset.Icc 1 n then ENNReal.ofReal (w i) else 0) =
          ∑ i ∈ Finset.Icc 1 n, ENNReal.ofReal (w i) :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
      rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg hw_nonneg, hw_sum, ENNReal.ofReal_one])
    (fun _ hi ↦ ite_eq_right hi)

/-- Defining equation of `loadedDiePMF`. -/
theorem loadedDiePMF_def (n : ℕ) (w : ℕ → ℝ) (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1) :
    loadedDiePMF n w hw_nonneg hw_sum =
      PMF.ofFinset (fun i ↦ if i ∈ Finset.Icc 1 n then ENNReal.ofReal (w i) else 0)
        (Finset.Icc 1 n)
        (by
          have hcongr : ∑ i ∈ Finset.Icc 1 n,
              (if i ∈ Finset.Icc 1 n then ENNReal.ofReal (w i) else 0) =
              ∑ i ∈ Finset.Icc 1 n, ENNReal.ofReal (w i) :=
            Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
          rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg hw_nonneg, hw_sum, ENNReal.ofReal_one])
        (fun _ hi ↦ ite_eq_right hi) := rfl

/-- Pointwise mass of `loadedDiePMF`. -/
@[simp]
theorem loadedDiePMF_apply (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1) (i : ℕ) :
    loadedDiePMF n w hw_nonneg hw_sum i =
      if 1 ≤ i ∧ i ≤ n then ENNReal.ofReal (w i) else 0 := by
  simp [loadedDiePMF]

/-- A loaded die puts zero probability mass on `0`. -/
theorem loadedDiePMF_zero (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1) :
    loadedDiePMF n w hw_nonneg hw_sum 0 = 0 := by
  simp

/-- Real-valued pointwise mass of `loadedDiePMF`. -/
theorem loadedDiePMF_toReal_apply (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1) (i : ℕ) :
    (loadedDiePMF n w hw_nonneg hw_sum i).toReal =
      if 1 ≤ i ∧ i ≤ n then w i else 0 := by
  rw [loadedDiePMF_apply]
  split_ifs with hi
  · exact ENNReal.toReal_ofReal (hw_nonneg i (Finset.mem_Icc.mpr hi))
  · exact ENNReal.toReal_zero

/-- The support of a loaded die is contained in `Finset.Icc 1 n`. -/
theorem support_loadedDiePMF_subset (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1) :
    (loadedDiePMF n w hw_nonneg hw_sum).support ⊆ (Finset.Icc 1 n : Set ℕ) := by
  intro i hi
  rw [PMF.mem_support_iff, loadedDiePMF_apply] at hi
  by_contra hnot
  rw [Finset.mem_coe, Finset.mem_Icc] at hnot
  exact hi (ite_eq_right hnot)

/-- Exact characterization of the support of `loadedDiePMF`. -/
theorem support_loadedDiePMF (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1) :
    (loadedDiePMF n w hw_nonneg hw_sum).support = {i | i ∈ Finset.Icc 1 n ∧ 0 < w i} := by
  ext i
  simp only [PMF.mem_support_iff, loadedDiePMF_apply, Set.mem_ofPred_eq, Finset.mem_Icc]
  constructor
  · intro hi
    by_cases hIcc : 1 ≤ i ∧ i ≤ n
    · rw [ite_eq_left hIcc] at hi
      exact ⟨hIcc, ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hi)⟩
    · rw [ite_eq_right hIcc] at hi
      exact (hi rfl).elim
  · rintro ⟨hIcc, hpos⟩
    rw [ite_eq_left hIcc]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'

/-- Expected face value of a loaded die. -/
theorem loadedDiePMF_mean_eq (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1) :
    ∑' i, (loadedDiePMF n w hw_nonneg hw_sum i).toReal * (i : ℝ) =
      ∑ i ∈ Finset.Icc 1 n, w i * (i : ℝ) := by
  rw [tsum_eq_sum (s := Finset.Icc 1 n)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [loadedDiePMF_toReal_apply, ite_eq_left (Finset.mem_Icc.mp hi)]
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [loadedDiePMF_toReal_apply, ite_eq_right hi, zero_mul]

/-- The mean of any loaded die is strictly positive (in fact at least `1`). -/
theorem loadedDiePMF_mean_pos (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1) :
    0 < ∑' i, (loadedDiePMF n w hw_nonneg hw_sum i).toReal * (i : ℝ) := by
  rw [loadedDiePMF_mean_eq]
  calc
    (0 : ℝ) < 1 := zero_lt_one
    _ = ∑ i ∈ Finset.Icc 1 n, w i := hw_sum.symm
    _ ≤ ∑ i ∈ Finset.Icc 1 n, w i * (i : ℝ) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      exact le_mul_of_one_le_right (hw_nonneg i hi) hi1

/-- If the positive weights of a loaded die have set-gcd `1`, then its support has gcd `1`. -/
theorem setGcd_support_loadedDiePMF_eq_one (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (hgcd : Nat.setGcd {i | i ∈ Finset.Icc 1 n ∧ 0 < w i} = 1) :
    Nat.setGcd (loadedDiePMF n w hw_nonneg hw_sum).support = 1 := by
  rwa [support_loadedDiePMF]

/-- If `1 ≤ n` and the face `1` carries positive probability, the loaded die support has gcd `1`. -/
theorem setGcd_support_loadedDiePMF_eq_one_of_pos_one (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (hn : 1 ≤ n) (hw1 : 0 < w 1) :
    Nat.setGcd (loadedDiePMF n w hw_nonneg hw_sum).support = 1 := by
  have h1 : 1 ∈ (loadedDiePMF n w hw_nonneg hw_sum).support := by
    rw [support_loadedDiePMF]
    exact ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, hw1⟩
  exact Nat.dvd_one.mp (Nat.setGcd_dvd_of_mem h1)

/-- Fair `n`-sided die uniform on `{1, ..., n}` for `1 ≤ n`. -/
def fairDiePMF (n : ℕ) (hn : 1 ≤ n) : PMF ℕ :=
  loadedDiePMF n (fun _ ↦ (n : ℝ)⁻¹)
    (fun _ _ ↦ by positivity)
    (by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [Finset.sum_const, Nat.card_Icc, hn0])

/-- Defining equation of `fairDiePMF` in terms of `loadedDiePMF`. -/
theorem fairDiePMF_def (n : ℕ) (hn : 1 ≤ n) :
    fairDiePMF n hn = loadedDiePMF n (fun _ ↦ (n : ℝ)⁻¹)
      (fun _ _ ↦ by positivity)
      (by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp [Finset.sum_const, Nat.card_Icc, hn0]) := rfl

/-- Pointwise mass of `fairDiePMF`. -/
@[simp]
theorem fairDiePMF_apply (n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    fairDiePMF n hn i = if 1 ≤ i ∧ i ≤ n then (n : ℝ≥0∞)⁻¹ else 0 := by
  rw [fairDiePMF_def, loadedDiePMF_apply]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp [ENNReal.ofReal_inv_of_pos hn0]

/-- Real-valued pointwise mass of `fairDiePMF`. -/
theorem fairDiePMF_toReal_apply (n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    (fairDiePMF n hn i).toReal = if 1 ≤ i ∧ i ≤ n then (n : ℝ)⁻¹ else 0 := by
  rw [fairDiePMF_def, loadedDiePMF_toReal_apply]

/-- A fair die puts zero probability mass on `0`. -/
theorem fairDiePMF_zero (n : ℕ) (hn : 1 ≤ n) : fairDiePMF n hn 0 = 0 := by
  simp

/-- Every face in `{1, ..., n}` has positive probability under `fairDiePMF n hn`. -/
theorem fairDiePMF_pos_of_mem {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    0 < fairDiePMF n hn i := by
  rw [fairDiePMF_apply, ite_eq_left (Finset.mem_Icc.mp hi)]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)

/-- The support of a fair `n`-sided die has gcd `1`. -/
theorem setGcd_support_fairDiePMF_eq_one (n : ℕ) (hn : 1 ≤ n) :
    Nat.setGcd (fairDiePMF n hn).support = 1 :=
  setGcd_support_loadedDiePMF_eq_one_of_pos_one n (fun _ ↦ (n : ℝ)⁻¹)
    (fun _ _ ↦ by positivity) _ hn (inv_pos.mpr (Nat.cast_pos.mpr hn))

/-- Expected value of a fair `n`-sided die is `(n + 1) / 2`. -/
theorem fairDiePMF_mean_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑' i, (fairDiePMF n hn i).toReal * (i : ℝ) = (n + 1 : ℝ) / 2 := by
  rw [fairDiePMF_def, loadedDiePMF_mean_eq, ← Finset.mul_sum]
  have hsum_nat : 2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
    induction n with
    | zero => simp at hn
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k' =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih (by omega)]
        ring
  have hsum_real : (∑ i ∈ Finset.Icc 1 n, (i : ℝ)) = (n : ℝ) * (n + 1) / 2 := by
    have hcast : ((2 * ∑ i ∈ Finset.Icc 1 n, i : ℕ) : ℝ) = ((n * (n + 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hsum_nat
    push_cast at hcast
    linarith
  rw [hsum_real]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Standard fair six-sided die on `{1, ..., 6}`. -/
def standardDiePMF : PMF ℕ := fairDiePMF 6 (by decide)

/-- Defining equation of `standardDiePMF`. -/
theorem standardDiePMF_def : standardDiePMF = fairDiePMF 6 (by decide) := rfl

/-- Pointwise mass of `standardDiePMF`. -/
@[simp]
theorem standardDiePMF_apply (i : ℕ) :
    standardDiePMF i = if 1 ≤ i ∧ i ≤ 6 then (6 : ℝ≥0∞)⁻¹ else 0 := by
  rw [standardDiePMF_def, fairDiePMF_apply]
  norm_num

/-- Real-valued pointwise mass of `standardDiePMF`. -/
theorem standardDiePMF_toReal_apply (i : ℕ) :
    (standardDiePMF i).toReal = if 1 ≤ i ∧ i ≤ 6 then (6 : ℝ)⁻¹ else 0 := by
  rw [standardDiePMF_def, fairDiePMF_toReal_apply]
  norm_num

/-- Expected value of the standard six-sided die is `7 / 2`. -/
theorem standardDiePMF_mean_eq :
    ∑' i, (standardDiePMF i).toReal * (i : ℝ) = 7 / 2 := by
  rw [standardDiePMF_def, fairDiePMF_mean_eq]
  norm_num

end DiePMFs

section WalkAndHitting

/-- Canonical Markov-chain path law on `ℕ → ℕ` started at `init` with i.i.d. increments from
`w`. -/
def diceWalkLaw (w : PMF ℕ) (init : ℕ) : Measure (ℕ → ℕ) :=
  TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac init) w.toMeasure.additiveWalk

/-- Defining equation of `diceWalkLaw`. -/
theorem diceWalkLaw_def (w : PMF ℕ) (init : ℕ) :
    diceWalkLaw w init =
      TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac init)
        w.toMeasure.additiveWalk := rfl

/-- The path law `diceWalkLaw w init` is a probability measure. -/
instance instIsProbabilityMeasure_diceWalkLaw (w : PMF ℕ) (init : ℕ) :
    IsProbabilityMeasure (diceWalkLaw w init) := by
  rw [diceWalkLaw_def]
  infer_instance

/-- Almost every path under `diceWalkLaw w init` starts at `init`. -/
theorem diceWalkLaw_ae_zero (w : PMF ℕ) (init : ℕ) :
    ∀ᵐ ω ∂diceWalkLaw w init, ω 0 = init :=
  TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero w.toMeasure.additiveWalk init

private lemma diceWalkLaw_ae_pair_rel (w : PMF ℕ) (init : ℕ) {R : ℕ → ℕ → Prop}
    (hR : ∀ y, ∀ᵐ b ∂w.toMeasure, R y (y + b)) :
    ∀ᵐ ω ∂diceWalkLaw w init, ∀ k, R (ω k) (ω (k + 1)) := by
  refine ae_all_iff.2 fun k ↦ ?_
  have hS : MeasurableSet {p : ℕ × ℕ | R p.1 p.2} := (Set.to_countable _).measurableSet
  refine (ae_map_iff (μ := diceWalkLaw w init) (f := fun ω : ℕ → ℕ ↦ (ω k, ω (k + 1)))
    (by fun_prop) hS).1 ?_
  rw [diceWalkLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.ae_compProd_iff hS]
  refine ae_of_all _ fun y ↦ ?_
  rw [Measure.additiveWalk_apply]
  have hmap : ∀ᵐ b ∂w.toMeasure.map (fun b ↦ y + b), R y b := by
    have hRy : MeasurableSet {b : ℕ | R y b} := (Set.to_countable _).measurableSet
    exact (ae_map_iff (f := fun b ↦ y + b) Measurable.of_discrete.aemeasurable hRy).2 (hR y)
  exact hmap

/-- If the die assigns zero mass to `0`, almost every path of `diceWalkLaw w init` is strictly
increasing. -/
theorem diceWalkLaw_ae_strictMono (w : PMF ℕ) (init : ℕ) (hw0 : w 0 = 0) :
    ∀ᵐ ω ∂diceWalkLaw w init, StrictMono ω := by
  have hpos : ∀ᵐ b ∂w.toMeasure, 0 < b := by
    rw [ae_iff]
    have hset : {b : ℕ | ¬ (0 < b)} = {0} := by ext b; simp
    rw [hset, PMF.toMeasure_apply_singleton w 0 (measurableSet_singleton 0), hw0]
  have hstep : ∀ᵐ ω ∂diceWalkLaw w init, ∀ k, ω k < ω (k + 1) :=
    diceWalkLaw_ae_pair_rel (R := fun a b ↦ a < b) w init fun y ↦ by
      filter_upwards [hpos] with b hb
      omega
  filter_upwards [hstep] with ω hω
  exact strictMono_nat_of_lt_succ hω

/-- If `w 0 = 0` and every supported increment is at most `n`, then almost every path satisfies
`init + k ≤ ω k ≤ init + n * k` for all `k`. -/
theorem diceWalkLaw_ae_le_add_mul (w : PMF ℕ) (init n : ℕ) (hw0 : w 0 = 0)
    (hw_le : ∀ i, w i ≠ 0 → i ≤ n) :
    ∀ᵐ ω ∂diceWalkLaw w init, ∀ k, init + k ≤ ω k ∧ ω k ≤ init + n * k := by
  have hinc : ∀ᵐ b ∂w.toMeasure, 1 ≤ b ∧ b ≤ n := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff w (Set.to_countable _).measurableSet,
      Set.disjoint_left]
    intro b hb
    rw [PMF.mem_support_iff] at hb
    simp only [Set.mem_ofPred_eq, not_not]
    refine ⟨?_, hw_le b hb⟩
    by_contra h0
    have hb0 : b = 0 := by omega
    exact hb (hb0 ▸ hw0)
  have hstep : ∀ᵐ ω ∂diceWalkLaw w init,
      ∀ k, ω k + 1 ≤ ω (k + 1) ∧ ω (k + 1) ≤ ω k + n :=
    diceWalkLaw_ae_pair_rel (R := fun a b ↦ a + 1 ≤ b ∧ b ≤ a + n) w init fun y ↦ by
      filter_upwards [hinc] with b hb
      exact ⟨by omega, by omega⟩
  filter_upwards [diceWalkLaw_ae_zero w init, hstep] with ω h0 hω k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hk := hω k
    constructor
    · omega
    · calc
        ω (k + 1) ≤ ω k + n := hk.2
        _ ≤ (init + n * k) + n := Nat.add_le_add_right ih.2 n
        _ = init + n * (k + 1) := by ring

/-- Partial sums of i.i.d. increments with law `w` starting at `init` have law `diceWalkLaw`. -/
theorem hasLaw_partialSums_diceWalkLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : ℕ → Ω → ℕ} {w : PMF ℕ} (hU : ∀ n, Measurable (U n))
    (hindep : iIndepFun U P) (hlaw : ∀ n, HasLaw (U n) w.toMeasure P) (init : ℕ) :
    HasLaw (fun ω n ↦ init + ∑ j ∈ Finset.range n, U j ω) (diceWalkLaw w init) P :=
  TauCeti.Probability.hasLaw_markovChainLaw_partialSums hU hindep hlaw init

/-- First round `k ≥ 1` at which the walk enters `{m | P m}` (or `⊤` if it never enters). -/
def hittingRound (P : ℕ → Prop) : (ℕ → ℕ) → WithTop ℕ :=
  MeasureTheory.hittingAfter (fun k (ω : ℕ → ℕ) ↦ ω k) {m | P m} 1

/-- Defining equation of `hittingRound`. -/
theorem hittingRound_def (P : ℕ → Prop) :
    hittingRound P = MeasureTheory.hittingAfter (fun k (ω : ℕ → ℕ) ↦ ω k) {m | P m} 1 := rfl

/-- `hittingRound P` is a stopping time with respect to the coordinate natural filtration `piLE`. -/
theorem isStoppingTime_hittingRound (P : ℕ → Prop) :
    MeasureTheory.IsStoppingTime (MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ))
      (hittingRound P) :=
  MeasureTheory.Filtration.adapted_piLE.isStoppingTime_hittingAfter
    (Set.to_countable _).measurableSet

/-- `hittingRound P` is measurable on path space. -/
theorem measurable_hittingRound (P : ℕ → Prop) : Measurable (hittingRound P) :=
  (isStoppingTime_hittingRound P).measurable'

/-- Every hitting round is at least `1`. -/
theorem one_le_hittingRound (P : ℕ → Prop) (ω : ℕ → ℕ) : 1 ≤ hittingRound P ω :=
  MeasureTheory.le_hittingAfter ω

/-- `hittingRound P ω = ⊤` iff `P (ω j)` fails for every round `j ≥ 1`. -/
theorem hittingRound_eq_top_iff (P : ℕ → Prop) (ω : ℕ → ℕ) :
    hittingRound P ω = ⊤ ↔ ∀ j, 1 ≤ j → ¬ P (ω j) :=
  MeasureTheory.hittingAfter_eq_top_iff

/-- `hittingRound P ω ≤ k` iff `P (ω j)` holds for some `j ∈ Set.Icc 1 k`. -/
theorem hittingRound_le_iff (P : ℕ → Prop) (ω : ℕ → ℕ) (k : ℕ) :
    hittingRound P ω ≤ k ↔ ∃ j ∈ Set.Icc 1 k, P (ω j) :=
  MeasureTheory.hittingAfter_le_iff

/-- `(k : WithTop ℕ) < hittingRound P ω` iff `P (ω j)` fails for all `j ∈ Set.Icc 1 k`. -/
theorem coe_lt_hittingRound_iff (P : ℕ → Prop) (ω : ℕ → ℕ) (k : ℕ) :
    (k : WithTop ℕ) < hittingRound P ω ↔ ∀ j ∈ Set.Icc 1 k, ¬ P (ω j) := by
  rw [← not_le, hittingRound_le_iff]
  simp

/-- `hittingRound P ω = k` iff `1 ≤ k`, `P (ω j)` fails for `1 ≤ j < k`, and `P (ω k)` holds. -/
theorem hittingRound_eq_coe_iff (P : ℕ → Prop) (ω : ℕ → ℕ) (k : ℕ) :
    hittingRound P ω = k ↔ 1 ≤ k ∧ (∀ j ∈ Set.Ico 1 k, ¬ P (ω j)) ∧ P (ω k) := by
  constructor
  · intro hk
    have hk1 : 1 ≤ k := by
      have h1 : (1 : WithTop ℕ) ≤ k := hk ▸ one_le_hittingRound P ω
      exact WithTop.coe_le_coe.mp h1
    have hlt : ¬ hittingRound P ω < (k : WithTop ℕ) := by rw [hk]; exact lt_irrefl _
    have hlt' : ¬ ∃ j ∈ Set.Ico 1 k, P (ω j) := by
      rwa [hittingRound_def, ← WithTop.coe_natCast, MeasureTheory.hittingAfter_lt_iff] at hlt
    have hle : hittingRound P ω ≤ k := hk.le
    rw [hittingRound_le_iff] at hle
    simp only [Set.mem_Ico, Set.mem_Icc, not_exists, not_and] at hlt' hle
    refine ⟨hk1, ?_, ?_⟩
    · intro j hj
      exact hlt' j hj
    · obtain ⟨j, ⟨hj1, hjk⟩, hPj⟩ := hle
      rcases eq_or_lt_of_le hjk with rfl | hjlt
      · exact hPj
      · exact (hlt' j ⟨hj1, hjlt⟩ hPj).elim
  · rintro ⟨hk1, hbefore, hk⟩
    refine le_antisymm (MeasureTheory.hittingAfter_le_of_mem hk1 hk) ?_
    refine le_of_not_gt fun hlt ↦ ?_
    rw [hittingRound_def, ← WithTop.coe_natCast, MeasureTheory.hittingAfter_lt_iff] at hlt
    obtain ⟨j, hj, hPj⟩ := hlt
    exact hbefore j hj hPj

/-- `hittingRound P ω = k + 1` iff `(k : WithTop ℕ) < hittingRound P ω` and `P (ω (k + 1))`. -/
theorem hittingRound_eq_coe_succ_iff (P : ℕ → Prop) (ω : ℕ → ℕ) (k : ℕ) :
    hittingRound P ω = ((k + 1 : ℕ) : WithTop ℕ) ↔
      (k : WithTop ℕ) < hittingRound P ω ∧ P (ω (k + 1)) := by
  rw [hittingRound_eq_coe_iff, coe_lt_hittingRound_iff]
  simp

end WalkAndHitting

section DynamicProgramming

/-- Probability of surviving strictly past round `k` and occupying state `m` at round `k`. -/
def surviveProb (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (k m : ℕ) : ℝ :=
  (diceWalkLaw w init).real {ω | (k : WithTop ℕ) < hittingRound P ω ∧ ω k = m}

/-- Defining equation of `surviveProb`. -/
theorem surviveProb_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (k m : ℕ) :
    surviveProb w init P k m =
      (diceWalkLaw w init).real {ω | (k : WithTop ℕ) < hittingRound P ω ∧ ω k = m} := rfl

/-- Probability of first hitting `{m | P m}` at round `k` in state `m`. -/
def hitProb (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (k m : ℕ) : ℝ :=
  (diceWalkLaw w init).real {ω | hittingRound P ω = k ∧ ω k = m}

/-- Defining equation of `hitProb`. -/
theorem hitProb_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (k m : ℕ) :
    hitProb w init P k m =
      (diceWalkLaw w init).real {ω | hittingRound P ω = k ∧ ω k = m} := rfl

/-- Probability that the hitting round is at least `k`. -/
def roundSurviveProb (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (k : ℕ) : ℝ :=
  (diceWalkLaw w init).real {ω | (k : WithTop ℕ) ≤ hittingRound P ω}

/-- Defining equation of `roundSurviveProb`. -/
theorem roundSurviveProb_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (k : ℕ) :
    roundSurviveProb w init P k =
      (diceWalkLaw w init).real {ω | (k : WithTop ℕ) ≤ hittingRound P ω} := rfl

/-- Truncated expected hitting round `∑ k ∈ Icc 1 K, ℙ(k ≤ hittingRound P)`. -/
def dpTruncExpectation (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, roundSurviveProb w init P k

/-- Defining equation of `dpTruncExpectation`. -/
theorem dpTruncExpectation_def (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (K : ℕ) :
    dpTruncExpectation w init P K =
      ∑ k ∈ Finset.Icc 1 K, roundSurviveProb w init P k := rfl

/-- Finite-step dynamic-programming recurrence for survival probabilities with `n`-face weights `w`
started at `init`. -/
def dpRecurrence (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ℕ → ℕ → ℝ
  | 0, m => if m = init then 1 else 0
  | k + 1, m =>
      if P m then 0
      else ∑ i ∈ Finset.Icc 1 n,
        if i ≤ m ∧ (k = 0 ∨ ¬ P (m - i)) then w i * dpRecurrence n w init P k (m - i) else 0

/-- Base step `k = 0` of `dpRecurrence`. -/
@[simp]
theorem dpRecurrence_zero (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (m : ℕ) :
    dpRecurrence n w init P 0 m = if m = init then 1 else 0 := rfl

/-- Inductive step `k + 1` of `dpRecurrence`. -/
theorem dpRecurrence_succ (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (k m : ℕ) :
    dpRecurrence n w init P (k + 1) m =
      if P m then 0
      else ∑ i ∈ Finset.Icc 1 n,
        if i ≤ m ∧ (k = 0 ∨ ¬ P (m - i)) then w i * dpRecurrence n w init P k (m - i) else 0 :=
  rfl

/-- When `¬ P init`, `dpRecurrence` satisfies the simplified recurrence without the `k = 0` guard,
matching the classical Alon--Malinovsky recurrence. -/
theorem dpRecurrence_succ_of_not (n : ℕ) (w : ℕ → ℝ) (init : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hinit : ¬ P init) (k m : ℕ) :
    dpRecurrence n w init P (k + 1) m =
      if P m then 0
      else ∑ i ∈ Finset.Icc 1 n,
        if i ≤ m ∧ ¬ P (m - i) then w i * dpRecurrence n w init P k (m - i) else 0 := by
  rw [dpRecurrence_succ]
  split_ifs with hm
  · rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases k with
    | zero =>
      by_cases him : i ≤ m
      · by_cases hP : P (m - i)
        · have hne : m - i ≠ init := fun h ↦ hinit (h ▸ hP)
          simp [him, hP, hne]
        · simp [him, hP]
      · simp [him]
    | succ k' =>
      simp


/-- At round `0`, `surviveProb` is `1` at `init` and `0` elsewhere. -/
theorem surviveProb_zero (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (m : ℕ) :
    surviveProb w init P 0 m = if m = init then 1 else 0 := by
  rw [surviveProb_def]
  have hset : {ω : ℕ → ℕ | ((0 : ℕ) : WithTop ℕ) < hittingRound P ω ∧ ω 0 = m} =
      {ω : ℕ → ℕ | ω 0 = m} := by
    ext ω
    have h0 : (0 : WithTop ℕ) < hittingRound P ω :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr zero_lt_one) (one_le_hittingRound P ω)
    simp only [Nat.cast_zero, Set.mem_ofPred_eq, h0, true_and]
  rw [hset]
  split_ifs with hm
  · subst hm
    have huniv : {ω : ℕ → ℕ | ω 0 = m} =ᵐ[diceWalkLaw w m] Set.univ := by
      filter_upwards [diceWalkLaw_ae_zero w m] with ω hω
      simp [hω]
    rw [measureReal_congr huniv]
    simp [measureReal_def]
  · have hempty : {ω : ℕ → ℕ | ω 0 = m} =ᵐ[diceWalkLaw w init] (∅ : Set (ℕ → ℕ)) := by
      filter_upwards [diceWalkLaw_ae_zero w init] with ω hω
      simp [hω, Ne.symm hm]
    rw [measureReal_congr hempty, measureReal_empty]

private lemma real_survive_step_eq (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (k m : ℕ) :
    (diceWalkLaw w init).real {ω | (k : WithTop ℕ) < hittingRound P ω ∧ ω (k + 1) = m} =
      ∑ i ∈ Finset.Iic m, (w i).toReal * surviveProb w init P k (m - i) := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
  let B : Set (ℕ → ℕ) := {ω | (k : WithTop ℕ) < hittingRound P ω}
  have hB : MeasurableSet[ℱ k] B := by
    have hcomp : B = {ω | hittingRound P ω ≤ k}ᶜ := by
      ext ω
      simp [B, not_le]
    rw [hcomp]
    exact (isStoppingTime_hittingRound P k).compl
  have hBpi : MeasurableSet B := ℱ.le k B hB
  have hset : {ω : ℕ → ℕ | (k : WithTop ℕ) < hittingRound P ω ∧ ω (k + 1) = m} =
      B ∩ (fun ω : ℕ → ℕ ↦ ω (k + 1)) ⁻¹' {m} := rfl
  have hm := MeasureTheory.Measure.markovChainLaw_inter_preimage_eval_succ
    (MeasureTheory.Measure.dirac init) w.toMeasure.additiveWalk k hB (measurableSet_singleton m)
  rw [← diceWalkLaw_def] at hm
  have hpt : ∀ ω, w.toMeasure.additiveWalk (ω k) {m} =
      ∑ i ∈ Finset.Iic m, ((fun ω' : ℕ → ℕ ↦ ω' k) ⁻¹' {m - i}).indicator (fun _ ↦ w i) ω := by
    intro ω
    rw [MeasureTheory.Measure.additiveWalk_apply_singleton,
      PMF.toMeasure_apply_singleton w _ (measurableSet_singleton _)]
    by_cases hle : ω k ≤ m
    · rw [ite_eq_left hle, Finset.sum_eq_single (m - ω k)]
      · have hsub : m - (m - ω k) = ω k := Nat.sub_sub_self hle
        simp [hsub]
      · intro i hi hne
        have him : i ≤ m := Finset.mem_Iic.mp hi
        have hne' : ω k ≠ m - i := by omega
        simp [hne']
      · intro hnot
        exfalso
        exact hnot (Finset.mem_Iic.mpr (Nat.sub_le m (ω k)))
    · rw [ite_eq_right hle]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : ω k ≠ m - i := by omega
      simp [hne]
  have hmeas : ∀ i ∈ Finset.Iic m,
      Measurable (((fun ω' : ℕ → ℕ ↦ ω' k) ⁻¹' {m - i}).indicator (fun _ ↦ w i)) := by
    intro i _
    exact measurable_const.indicator ((measurableSet_singleton (m - i)).preimage
      (measurable_pi_apply k))
  have hlin : (∫⁻ ω in B, w.toMeasure.additiveWalk (ω k) {m} ∂diceWalkLaw w init) =
      ∑ i ∈ Finset.Iic m, w i * diceWalkLaw w init {ω | (k : WithTop ℕ) < hittingRound P ω ∧
        ω k = m - i} := by
    calc
      (∫⁻ ω in B, w.toMeasure.additiveWalk (ω k) {m} ∂diceWalkLaw w init)
          = ∫⁻ ω in B, ∑ i ∈ Finset.Iic m,
              ((fun ω' : ℕ → ℕ ↦ ω' k) ⁻¹' {m - i}).indicator (fun _ ↦ w i) ω
              ∂diceWalkLaw w init := by
            refine setLIntegral_congr_fun hBpi fun ω _ ↦ hpt ω
      _ = ∑ i ∈ Finset.Iic m, ∫⁻ ω in B,
              ((fun ω' : ℕ → ℕ ↦ ω' k) ⁻¹' {m - i}).indicator (fun _ ↦ w i) ω
              ∂diceWalkLaw w init :=
            lintegral_finsetSum _ fun i hi ↦ hmeas i hi
      _ = ∑ i ∈ Finset.Iic m, w i * diceWalkLaw w init
              {ω | (k : WithTop ℕ) < hittingRound P ω ∧ ω k = m - i} := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hmi : MeasurableSet ((fun ω' : ℕ → ℕ ↦ ω' k) ⁻¹' {m - i}) :=
              (measurableSet_singleton (m - i)).preimage (measurable_pi_apply k)
            rw [lintegral_indicator hmi, Measure.restrict_restrict hmi, setLIntegral_const]
            have hinter : (fun ω' : ℕ → ℕ ↦ ω' k) ⁻¹' {m - i} ∩ B =
                {ω | (k : WithTop ℕ) < hittingRound P ω ∧ ω k = m - i} := by
              ext ω
              simp [B, and_comm]
            rw [hinter]
  rw [measureReal_def, hset, hm, hlin, ENNReal.toReal_sum
    (fun i _ ↦ ENNReal.mul_ne_top (w.apply_ne_top i) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, surviveProb_def, measureReal_def]

/-- One-step recurrence for `surviveProb`. -/
theorem surviveProb_succ (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (k m : ℕ) :
    surviveProb w init P (k + 1) m =
      if P m then 0 else ∑ i ∈ Finset.Iic m, (w i).toReal * surviveProb w init P k (m - i) := by
  rw [surviveProb_def]
  split_ifs with hm
  · have hempty : {ω : ℕ → ℕ | ((k + 1 : ℕ) : WithTop ℕ) < hittingRound P ω ∧ ω (k + 1) = m} =
        ∅ := by
      ext ω
      simp only [coe_lt_hittingRound_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hlt hval
      exact hlt (k + 1) ⟨by omega, le_rfl⟩ (hval ▸ hm)
    rw [hempty, measureReal_empty]
  · have hset : {ω : ℕ → ℕ | ((k + 1 : ℕ) : WithTop ℕ) < hittingRound P ω ∧ ω (k + 1) = m} =
        {ω : ℕ → ℕ | (k : WithTop ℕ) < hittingRound P ω ∧ ω (k + 1) = m} := by
      ext ω
      simp only [coe_lt_hittingRound_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hlt, hval⟩
        exact ⟨fun j ⟨hj1, hjk⟩ ↦ hlt j ⟨hj1, Nat.le_succ_of_le hjk⟩, hval⟩
      · rintro ⟨hlt, hval⟩
        refine ⟨fun j ⟨hj1, hjk⟩ ↦ ?_, hval⟩
        rcases eq_or_lt_of_le hjk with rfl | hjlt
        · exact hval ▸ hm
        · exact hlt j ⟨hj1, Nat.lt_succ_iff.mp hjlt⟩
    rw [hset, real_survive_step_eq]

/-- At round `0`, `hitProb` is `0`. -/
theorem hitProb_zero (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (m : ℕ) :
    hitProb w init P 0 m = 0 := by
  rw [hitProb_def]
  have hempty : {ω : ℕ → ℕ | hittingRound P ω = ((0 : ℕ) : WithTop ℕ) ∧ ω 0 = m} = ∅ := by
    ext ω
    simp only [Nat.cast_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h0 _
    have h1 : (1 : WithTop ℕ) ≤ 0 := h0 ▸ one_le_hittingRound P ω
    exact absurd h1 (by decide)
  rw [hempty, measureReal_empty]

/-- One-step formula for `hitProb` at round `k + 1`. -/
theorem hitProb_succ (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (k m : ℕ) :
    hitProb w init P (k + 1) m =
      if P m then ∑ i ∈ Finset.Iic m, (w i).toReal * surviveProb w init P k (m - i) else 0 := by
  rw [hitProb_def]
  split_ifs with hm
  · have hset : {ω : ℕ → ℕ | hittingRound P ω = ((k + 1 : ℕ) : WithTop ℕ) ∧ ω (k + 1) = m} =
        {ω : ℕ → ℕ | (k : WithTop ℕ) < hittingRound P ω ∧ ω (k + 1) = m} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hittingRound_eq_coe_succ_iff]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hm⟩, h.2⟩⟩
    rw [hset, real_survive_step_eq]
  · have hempty : {ω : ℕ → ℕ | hittingRound P ω = ((k + 1 : ℕ) : WithTop ℕ) ∧ ω (k + 1) = m} =
        ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, hittingRound_eq_coe_succ_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h hval
      exact hm (hval ▸ h.2)
    rw [hempty, measureReal_empty]

/-- `dpRecurrence` coincides with `surviveProb` for any loaded die. -/
theorem dpRecurrence_eq_surviveProb (n : ℕ) (w : ℕ → ℝ)
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 n, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 n, w i = 1)
    (init : ℕ) (P : ℕ → Prop) [DecidablePred P] (k m : ℕ) :
    dpRecurrence n w init P k m = surviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P k m := by
  induction k generalizing m with
  | zero =>
    rw [dpRecurrence_zero, surviveProb_zero]
  | succ k ih =>
    rw [dpRecurrence_succ, surviveProb_succ]
    split_ifs with hm
    · rfl
    · have hleft : ∑ i ∈ Finset.Icc 1 n,
          (if i ≤ m ∧ (k = 0 ∨ ¬ P (m - i)) then
            w i * dpRecurrence n w init P k (m - i) else 0) =
          ∑ i ∈ Finset.Icc 1 n,
            (if i ≤ m then (loadedDiePMF n w hw_nonneg hw_sum i).toReal *
              surviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P k (m - i) else 0) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiIcc : 1 ≤ i ∧ i ≤ n := Finset.mem_Icc.mp hi
        rw [loadedDiePMF_toReal_apply, ite_eq_left hiIcc]
        by_cases him : i ≤ m
        · cases k with
          | zero => simp [him, ih (m - i)]
          | succ k' =>
            by_cases hP : P (m - i)
            · have hzero : surviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P (k' + 1)
                  (m - i) = 0 := by
                rw [surviveProb_succ, ite_eq_left hP]
              rw [ih (m - i), hzero, mul_zero]
              simp [him, hP]
            · simp [him, hP, ih (m - i)]
        · simp [him]
      have hright : ∑ i ∈ Finset.Iic m,
          (loadedDiePMF n w hw_nonneg hw_sum i).toReal *
            surviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P k (m - i) =
          ∑ i ∈ Finset.Icc 1 n,
            (if i ≤ m then (loadedDiePMF n w hw_nonneg hw_sum i).toReal *
              surviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P k (m - i) else 0) := by
        let f : ℕ → ℝ := fun i =>
          (loadedDiePMF n w hw_nonneg hw_sum i).toReal *
            surviveProb (loadedDiePMF n w hw_nonneg hw_sum) init P k (m - i)
        change ∑ i ∈ Finset.Iic m, f i = ∑ i ∈ Finset.Icc 1 n, if i ≤ m then f i else 0
        have hL : ∑ i ∈ Finset.Iic m, f i = ∑ i ∈ Finset.Iic m ∩ Finset.Icc 1 n, f i := by
          have hsub : Finset.Iic m ∩ Finset.Icc 1 n =
              (Finset.Iic m).filter (fun i ↦ i ∈ Finset.Icc 1 n) := by
            ext i; simp [Finset.mem_inter]
          rw [hsub, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hi
          · rfl
          · simp only [f]
            rw [loadedDiePMF_toReal_apply, ite_eq_right (Finset.mem_Icc.not.mp hi), zero_mul]
        have hR : ∑ i ∈ Finset.Icc 1 n, (if i ≤ m then f i else 0) =
            ∑ i ∈ Finset.Iic m ∩ Finset.Icc 1 n, f i := by
          rw [Finset.inter_comm]
          have hsub : Finset.Icc 1 n ∩ Finset.Iic m =
              (Finset.Icc 1 n).filter (fun i ↦ i ≤ m) := by
            ext i; simp [Finset.mem_inter, Finset.mem_Iic]
          rw [hsub, Finset.sum_filter]
        exact hL.trans hR.symm
      exact hleft.trans hright.symm

private lemma real_eq_zero_of_not_mem_Icc (w : PMF ℕ) (init n : ℕ)
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n) {k m : ℕ}
    (hm : m ∉ Finset.Icc (init + k) (init + n * k)) (A : Set (ℕ → ℕ))
    (hA : A ⊆ {ω | ω k = m}) :
    (diceWalkLaw w init).real A = 0 := by
  have hempty : A =ᵐ[diceWalkLaw w init] (∅ : Set (ℕ → ℕ)) := by
    filter_upwards [diceWalkLaw_ae_le_add_mul w init n hw0 hw_le] with ω hω
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hωA
    have hmk : ω k = m := hA hωA
    exact hm (Finset.mem_Icc.mpr (hmk ▸ hω k))
  rw [measureReal_congr hempty, measureReal_empty]

/-- If `w 0 = 0` and `w` is supported in `{1, ..., n}`, then `surviveProb` vanishes outside
`[init + k, init + n * k]`. -/
theorem surviveProb_eq_zero_of_not_mem_Icc (w : PMF ℕ) (init n : ℕ) (P : ℕ → Prop)
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n) {k m : ℕ}
    (hm : m ∉ Finset.Icc (init + k) (init + n * k)) :
    surviveProb w init P k m = 0 :=
  real_eq_zero_of_not_mem_Icc w init n hw0 hw_le hm _ fun _ h ↦ h.2

/-- If `w 0 = 0` and `w` is supported in `{1, ..., n}`, then `hitProb` vanishes outside
`[init + k, init + n * k]`. -/
theorem hitProb_eq_zero_of_not_mem_Icc (w : PMF ℕ) (init n : ℕ) (P : ℕ → Prop)
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n) {k m : ℕ}
    (hm : m ∉ Finset.Icc (init + k) (init + n * k)) :
    hitProb w init P k m = 0 :=
  real_eq_zero_of_not_mem_Icc w init n hw0 hw_le hm _ fun _ h ↦ h.2

/-- No multiple of `6` is prime. -/
theorem not_prime_six_mul (k : ℕ) : ¬ Nat.Prime (6 * k) := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 6 (dvd_mul_right 6 k) with h1 | hself
  · omega
  · have hk1 : k = 1 := by omega
    subst hk1
    exact absurd hp (by decide)

/-- For the standard die starting at `0` and hitting primes, `hitProb` vanishes outside the
half-open interval `[k, 6 * k)`. -/
theorem hitProb_standard_prime_eq_zero_of_not_mem_Ico {k m : ℕ}
    (hm : m ∉ Finset.Ico k (6 * k)) :
    hitProb standardDiePMF 0 Nat.Prime k m = 0 := by
  cases k with
  | zero => exact hitProb_zero standardDiePMF 0 Nat.Prime m
  | succ k' =>
    by_cases htop : m = 6 * (k' + 1)
    · rw [htop, hitProb_succ, ite_eq_right (not_prime_six_mul (k' + 1))]
    · have hmIcc : m ∉ Finset.Icc (0 + (k' + 1)) (0 + 6 * (k' + 1)) := by
        intro hmem
        rw [Finset.mem_Icc] at hmem
        apply hm
        rw [Finset.mem_Ico]
        omega
      refine hitProb_eq_zero_of_not_mem_Icc standardDiePMF 0 6 Nat.Prime ?_ ?_ hmIcc
      · simp
      · intro i hi
        by_contra hlt
        rw [standardDiePMF_apply, ite_eq_right (by omega)] at hi
        exact hi rfl

/-- At round `0`, the survival probability `roundSurviveProb` equals `1`. -/
@[simp]
theorem roundSurviveProb_zero (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    roundSurviveProb w init P 0 = 1 := by
  rw [roundSurviveProb_def]
  have huniv : {ω : ℕ → ℕ | ((0 : ℕ) : WithTop ℕ) ≤ hittingRound P ω} = Set.univ := by
    ext ω
    simp
  rw [huniv]
  simp [measureReal_def]

/-- At round `1`, `roundSurviveProb` equals `1` since hitting occurs at round `≥ 1`. -/
@[simp]
theorem roundSurviveProb_one (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    roundSurviveProb w init P 1 = 1 := by
  rw [roundSurviveProb_def]
  have huniv : {ω : ℕ → ℕ | ((1 : ℕ) : WithTop ℕ) ≤ hittingRound P ω} = Set.univ := by
    ext ω
    simp [one_le_hittingRound]
  rw [huniv]
  simp [measureReal_def]

/-- Survival at least `k + 1` rounds is survival strictly past `k` rounds. -/
theorem roundSurviveProb_succ_eq_real_lt (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (k : ℕ) :
    roundSurviveProb w init P (k + 1) =
      (diceWalkLaw w init).real {ω | (k : WithTop ℕ) < hittingRound P ω} := by
  rw [roundSurviveProb_def]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  induction h : hittingRound P ω using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    rw [← WithTop.coe_natCast (k + 1), ← WithTop.coe_natCast k, WithTop.coe_le_coe,
      WithTop.coe_lt_coe, Nat.cast_id, Nat.cast_id]
    omega

private lemma real_event_eq_sum_eval (w : PMF ℕ) (init n : ℕ)
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n)
    (k : ℕ) (E : Set (ℕ → ℕ)) (hE : MeasurableSet E) :
    (diceWalkLaw w init).real E =
      ∑ m ∈ Finset.Icc (init + k) (init + n * k),
        (diceWalkLaw w init).real {ω | ω ∈ E ∧ ω k = m} := by
  let S := Finset.Icc (init + k) (init + n * k)
  have hae : E =ᵐ[diceWalkLaw w init] ⋃ m ∈ S, {ω | ω ∈ E ∧ ω k = m} := by
    filter_upwards [diceWalkLaw_ae_le_add_mul w init n hw0 hw_le] with ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hωE
      exact ⟨ω k, Finset.mem_Icc.mpr (hω k), hωE, rfl⟩
    · rintro ⟨_, _, hωE, _⟩
      exact hωE
  have hmeas : ∀ m ∈ S, MeasurableSet {ω : ℕ → ℕ | ω ∈ E ∧ ω k = m} := fun m _ =>
    hE.inter ((measurableSet_singleton m).preimage (measurable_pi_apply k))
  have hdisj : (S : Set ℕ).PairwiseDisjoint fun m ↦ {ω : ℕ → ℕ | ω ∈ E ∧ ω k = m} := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [measureReal_congr hae, measureReal_biUnion_finset hdisj hmeas]

/-- Survival probability at round `k + 1` is the sum of `surviveProb w init P k m` over
`m ∈ [init + k, init + n * k]`. -/
theorem roundSurviveProb_succ_eq_sum_surviveProb (w : PMF ℕ) (init n : ℕ) (P : ℕ → Prop)
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n) (k : ℕ) :
    roundSurviveProb w init P (k + 1) =
      ∑ m ∈ Finset.Icc (init + k) (init + n * k), surviveProb w init P k m := by
  rw [roundSurviveProb_succ_eq_real_lt]
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
  have hE : MeasurableSet {ω : ℕ → ℕ | (k : WithTop ℕ) < hittingRound P ω} := by
    have hcomp : {ω : ℕ → ℕ | (k : WithTop ℕ) < hittingRound P ω} =
        {ω : ℕ → ℕ | hittingRound P ω ≤ k}ᶜ := by
      ext ω; simp [not_le]
    rw [hcomp]
    exact (ℱ.le k _ (isStoppingTime_hittingRound P k)).compl
  have hsum := real_event_eq_sum_eval w init n hw0 hw_le k _ hE
  simpa only [surviveProb_def, Set.mem_ofPred_eq] using hsum

/-- Summing `hitProb w init P k m` over `m ∈ [init + k, init + n * k]` gives the exact
probability of hitting at round `k`. -/
theorem sum_hitProb_eq_prob_hittingRound (w : PMF ℕ) (init n : ℕ) (P : ℕ → Prop)
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n) (k : ℕ) :
    ∑ m ∈ Finset.Icc (init + k) (init + n * k), hitProb w init P k m =
      (diceWalkLaw w init).real {ω | hittingRound P ω = k} := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
  have hE : MeasurableSet {ω : ℕ → ℕ | hittingRound P ω = (k : WithTop ℕ)} :=
    ℱ.le k _ ((isStoppingTime_hittingRound P).measurableSet_eq k)
  have hsum := real_event_eq_sum_eval w init n hw0 hw_le k _ hE
  simpa only [hitProb_def, Set.mem_ofPred_eq] using hsum.symm

/-- Reindexing `dpTruncExpectation` as `∑ k < K, ℙ(k < hittingRound P)`. -/
theorem dpTruncExpectation_eq_sum_lt (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) (K : ℕ) :
    dpTruncExpectation w init P K =
      ∑ k ∈ Finset.range K, (diceWalkLaw w init).real {ω | (k : WithTop ℕ) < hittingRound P ω} := by
  rw [dpTruncExpectation_def, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one, Nat.add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm 1 k, roundSurviveProb_succ_eq_real_lt]

/-- `dpTruncExpectation` is monotone nondecreasing in the truncation horizon `K`. -/
theorem dpTruncExpectation_mono (w : PMF ℕ) (init : ℕ) (P : ℕ → Prop) :
    Monotone (dpTruncExpectation w init P) := by
  intro K₁ K₂ hK
  rw [dpTruncExpectation_def, dpTruncExpectation_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hK)
    fun _ _ _ ↦ measureReal_nonneg

/-- Truncated expectation decomposes into the truncated weighted sum of hitting probabilities plus
`K` times the tail survival probability `roundSurviveProb w init P (K + 1)`. -/
theorem dpTruncExpectation_eq_sum_hitProb_add (w : PMF ℕ) (init n : ℕ) (P : ℕ → Prop)
    (hw0 : w 0 = 0) (hw_le : ∀ i, w i ≠ 0 → i ≤ n) (K : ℕ) :
    dpTruncExpectation w init P K =
      (∑ k ∈ Finset.Icc 1 K,
        (k : ℝ) * ∑ m ∈ Finset.Icc (init + k) (init + n * k), hitProb w init P k m) +
        (K : ℝ) * roundSurviveProb w init P (K + 1) := by
  induction K with
  | zero =>
    simp [dpTruncExpectation_def]
  | succ K ih =>
    rw [dpTruncExpectation_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 K),
      ← dpTruncExpectation_def, ih]
    have hsplit : roundSurviveProb w init P (K + 1) =
        (diceWalkLaw w init).real {ω | hittingRound P ω = ((K + 1 : ℕ) : WithTop ℕ)} +
          roundSurviveProb w init P (K + 2) := by
      rw [roundSurviveProb_def, roundSurviveProb_def]
      have hU : {ω : ℕ → ℕ | ((K + 1 : ℕ) : WithTop ℕ) ≤ hittingRound P ω} =
          {ω : ℕ → ℕ | hittingRound P ω = ((K + 1 : ℕ) : WithTop ℕ)} ∪
            {ω : ℕ → ℕ | ((K + 2 : ℕ) : WithTop ℕ) ≤ hittingRound P ω} := by
        ext ω
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        induction h : hittingRound P ω using WithTop.recTopCoe with
        | top => simp
        | coe a =>
          rw [← WithTop.coe_natCast (K + 1), ← WithTop.coe_natCast (K + 2), WithTop.coe_le_coe,
            WithTop.coe_eq_coe, WithTop.coe_le_coe, Nat.cast_id, Nat.cast_id]
          omega
      have hdisj : Disjoint
          {ω : ℕ → ℕ | hittingRound P ω = ((K + 1 : ℕ) : WithTop ℕ)}
          {ω : ℕ → ℕ | ((K + 2 : ℕ) : WithTop ℕ) ≤ hittingRound P ω} := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        simp only [Set.mem_ofPred_eq] at h1 h2
        rw [h1, ← WithTop.coe_natCast (K + 2), ← WithTop.coe_natCast (K + 1),
          WithTop.coe_le_coe, Nat.cast_id, Nat.cast_id] at h2
        omega
      let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
      have h2m : MeasurableSet {ω : ℕ → ℕ | ((K + 2 : ℕ) : WithTop ℕ) ≤ hittingRound P ω} := by
        have hcomp : {ω : ℕ → ℕ | ((K + 2 : ℕ) : WithTop ℕ) ≤ hittingRound P ω} =
            {ω : ℕ → ℕ | hittingRound P ω ≤ ((K + 1 : ℕ) : WithTop ℕ)}ᶜ := by
          ext ω
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
          induction h : hittingRound P ω using WithTop.recTopCoe with
          | top => simp
          | coe a =>
            rw [← WithTop.coe_natCast (K + 2), ← WithTop.coe_natCast (K + 1),
              WithTop.coe_le_coe, WithTop.coe_lt_coe, Nat.cast_id, Nat.cast_id]
            omega
        rw [hcomp]
        exact (ℱ.le (K + 1) _ (isStoppingTime_hittingRound P (K + 1))).compl
      rw [hU, measureReal_union hdisj h2m]
    rw [← sum_hitProb_eq_prob_hittingRound w init n P hw0 hw_le (K + 1)] at hsplit
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 K), show K + 1 + 1 = K + 2 from rfl]
    rw [hsplit]
    push_cast
    ring

end DynamicProgramming

section PrefaceCalculations

private lemma standardDiePMF_le (i : ℕ) (hi : standardDiePMF i ≠ 0) : i ≤ 6 := by
  by_contra hgt
  rw [standardDiePMF_apply, ite_eq_right (by omega)] at hi
  exact hi rfl

private lemma standardDiePMF_zero : standardDiePMF 0 = 0 := by
  simp

/-- Probability that the first roll of a standard die is prime (`2`, `3`, or `5`) is `1 / 2`. -/
theorem prob_hit_one_standard_prime :
    (diceWalkLaw standardDiePMF 0).real {ω | hittingRound Nat.Prime ω = 1} = 1 / 2 := by
  have h1 : (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) := rfl
  rw [h1, ← sum_hitProb_eq_prob_hittingRound standardDiePMF 0 6 Nat.Prime
    standardDiePMF_zero standardDiePMF_le 1]
  have hIcc : Finset.Icc (0 + 1) (0 + 6 * 1) = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  have hterm : ∀ m ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
      hitProb standardDiePMF 0 Nat.Prime 1 m = if Nat.Prime m then (6 : ℝ)⁻¹ else 0 := by
    intro m hm
    rw [hitProb_succ]
    split_ifs with hp
    · have hm1 : 1 ≤ m := by
        fin_cases hm <;> omega
      have hm6 : m ≤ 6 := by
        fin_cases hm <;> omega
      rw [Finset.sum_eq_single (a := m)]
      · simp [surviveProb_zero, hm1, hm6]
      · intro i _ hne
        have hsub : m - i ≠ 0 := by
          intro h0
          have hi_ge : m ≤ i := Nat.sub_eq_zero_iff_le.mp h0
          have hi_le : i ≤ m := Finset.mem_Iic.mp ‹_›
          exact hne (le_antisymm hi_le hi_ge)
        simp [surviveProb_zero, hsub]
      · intro hnot
        exact absurd (Finset.mem_Iic.mpr le_rfl) hnot
    · rfl
  rw [Finset.sum_congr rfl hterm]
  norm_num

private lemma prob_first_eq_hit_two_standard_prime (a : ℕ) (ha1 : 1 ≤ a) (ha6 : a ≤ 6)
    (ha : ¬ Nat.Prime a) :
    (diceWalkLaw standardDiePMF 0).real {ω | ω 1 = a ∧ hittingRound Nat.Prime ω = 2} =
      (6 : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 6, if Nat.Prime (a + i) then (6 : ℝ)⁻¹ else 0 := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
  let B : Set (ℕ → ℕ) := {ω | ω 1 = a}
  have hB : MeasurableSet[ℱ 1] B := by
    have h1 := MeasureTheory.Filtration.adapted_piLE (ι := ℕ) (X := fun _ : ℕ ↦ ℕ) 1
    exact h1 (measurableSet_singleton a)
  have hBpi : MeasurableSet B := ℱ.le 1 B hB
  have hset : {ω : ℕ → ℕ | ω 1 = a ∧ hittingRound Nat.Prime ω = 2} =
      B ∩ (fun ω : ℕ → ℕ ↦ ω 2) ⁻¹' {m | Nat.Prime m} := by
    ext ω
    simp only [B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : hittingRound Nat.Prime ω = ((2 : ℕ) : WithTop ℕ) := h2
      rw [hittingRound_eq_coe_iff] at h2'
      exact ⟨h1, h2'.2.2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      change hittingRound Nat.Prime ω = ((2 : ℕ) : WithTop ℕ)
      rw [hittingRound_eq_coe_iff]
      refine ⟨by omega, ?_, h2⟩
      intro j hj
      have hj1 : j = 1 := by
        rw [Set.mem_Ico] at hj
        omega
      simpa [hj1, h1] using ha
  have hm := MeasureTheory.Measure.markovChainLaw_inter_preimage_eval_succ
    (MeasureTheory.Measure.dirac 0) standardDiePMF.toMeasure.additiveWalk 1 hB
    (C := {m | Nat.Prime m}) (Set.to_countable _).measurableSet
  rw [← diceWalkLaw_def] at hm
  have hcongr : (∫⁻ ω in B, standardDiePMF.toMeasure.additiveWalk (ω 1) {m | Nat.Prime m}
      ∂diceWalkLaw standardDiePMF 0) =
      standardDiePMF.toMeasure.additiveWalk a {m | Nat.Prime m} *
        diceWalkLaw standardDiePMF 0 B := by
    rw [setLIntegral_congr_fun hBpi (fun ω (hω : ω 1 = a) ↦ by rw [hω]),
      setLIntegral_const]
  have hBprob : diceWalkLaw standardDiePMF 0 B = (6 : ℝ≥0∞)⁻¹ := by
    rw [diceWalkLaw_def, MeasureTheory.Measure.markovChainLaw_setOf_apply_eq_comp, pow_one]
    rw [Measure.dirac_bind (ProbabilityTheory.Kernel.measurable _),
      MeasureTheory.Measure.additiveWalk_apply_singleton]
    simp [PMF.toMeasure_apply_singleton, ha1, ha6]
  have hstep : standardDiePMF.toMeasure.additiveWalk a {m | Nat.Prime m} =
      ∑ i ∈ Finset.Icc 1 6, if Nat.Prime (a + i) then (6 : ℝ≥0∞)⁻¹ else 0 := by
    rw [MeasureTheory.Measure.additiveWalk_apply' _ _ (Set.to_countable _).measurableSet,
      PMF.toMeasure_apply _ (MeasurableSet.of_discrete)]
    rw [tsum_eq_sum (s := Finset.Icc 1 6)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_Icc.mp hi
      by_cases hp : Nat.Prime (a + i)
      · simp [Set.indicator_of_mem, hp, hi']
      · simp [Set.indicator_of_notMem, hp]
    · intro i hi
      rw [Finset.mem_Icc] at hi
      simp [Set.indicator_apply, standardDiePMF_apply, hi]
  rw [hset, measureReal_def, hm, hcongr, hBprob, hstep, ENNReal.toReal_mul, ENNReal.toReal_sum]
  · rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  · intro i _
    split_ifs <;> simp

/-- Probability of rolling `1` first and hitting a prime on round `2` is `1 / 9`. -/
theorem prob_first_one_hit_two_standard_prime :
    (diceWalkLaw standardDiePMF 0).real {ω | ω 1 = 1 ∧ hittingRound Nat.Prime ω = 2} = 1 / 9 := by
  rw [prob_first_eq_hit_two_standard_prime 1 (by decide) (by decide) (by decide)]
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  norm_num

/-- Probability of rolling `4` first and hitting a prime on round `2` is `1 / 18`. -/
theorem prob_first_four_hit_two_standard_prime :
    (diceWalkLaw standardDiePMF 0).real {ω | ω 1 = 4 ∧ hittingRound Nat.Prime ω = 2} = 1 / 18 := by
  rw [prob_first_eq_hit_two_standard_prime 4 (by decide) (by decide) (by decide)]
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  norm_num

/-- Probability of rolling `6` first and hitting a prime on round `2` is `1 / 18`. -/
theorem prob_first_six_hit_two_standard_prime :
    (diceWalkLaw standardDiePMF 0).real {ω | ω 1 = 6 ∧ hittingRound Nat.Prime ω = 2} = 1 / 18 := by
  rw [prob_first_eq_hit_two_standard_prime 6 (by decide) (by decide) (by decide)]
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  norm_num

/-- Probability that the game lasts exactly two rounds is `2 / 9`. -/
theorem prob_hit_two_standard_prime :
    (diceWalkLaw standardDiePMF 0).real {ω | hittingRound Nat.Prime ω = 2} = 2 / 9 := by
  let S : Finset ℕ := {1, 4, 6}
  have hae : {ω : ℕ → ℕ | hittingRound Nat.Prime ω = 2} =ᵐ[diceWalkLaw standardDiePMF 0]
      ⋃ a ∈ S, {ω : ℕ → ℕ | ω 1 = a ∧ hittingRound Nat.Prime ω = 2} := by
    filter_upwards [diceWalkLaw_ae_le_add_mul standardDiePMF 0 6
      standardDiePMF_zero standardDiePMF_le] with ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h2
      have h1 := hω 1
      have h2' : hittingRound Nat.Prime ω = ((2 : ℕ) : WithTop ℕ) := h2
      rw [hittingRound_eq_coe_iff] at h2'
      have hnp : ¬ Nat.Prime (ω 1) := h2'.2.1 1 ⟨le_rfl, by decide⟩
      have hmem : ω 1 ∈ S := by
        have hbounds : 1 ≤ ω 1 ∧ ω 1 ≤ 6 := by omega
        rcases hbounds with ⟨hlo, hhi⟩
        interval_cases hval : ω 1
        · decide
        · exact absurd (by decide : Nat.Prime 2) hnp
        · exact absurd (by decide : Nat.Prime 3) hnp
        · decide
        · exact absurd (by decide : Nat.Prime 5) hnp
        · decide
      exact ⟨ω 1, hmem, rfl, h2⟩
    · rintro ⟨_, _, _, h2⟩
      exact h2
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
  have h2m : MeasurableSet {ω : ℕ → ℕ | hittingRound Nat.Prime ω = ((2 : ℕ) : WithTop ℕ)} :=
    ℱ.le 2 _ ((isStoppingTime_hittingRound Nat.Prime).measurableSet_eq 2)
  have hmeas : ∀ a ∈ S, MeasurableSet {ω : ℕ → ℕ | ω 1 = a ∧ hittingRound Nat.Prime ω = 2} :=
    fun a _ ↦ ((measurableSet_singleton a).preimage (measurable_pi_apply 1)).inter h2m
  have hdisj : (S : Set ℕ).PairwiseDisjoint
      fun a ↦ {ω : ℕ → ℕ | ω 1 = a ∧ hittingRound Nat.Prime ω = 2} := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.1.symm.trans h2.1)
  rw [measureReal_congr hae, measureReal_biUnion_finset hdisj hmeas]
  simp only [S]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    prob_first_one_hit_two_standard_prime, prob_first_four_hit_two_standard_prime,
    prob_first_six_hit_two_standard_prime]
  norm_num

/-- Probability of surviving past round `2` (`5 / 18`). -/
theorem prob_survive_two_standard_prime :
    (diceWalkLaw standardDiePMF 0).real {ω | (2 : WithTop ℕ) < hittingRound Nat.Prime ω} =
      5 / 18 := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
  let A : Set (ℕ → ℕ) := {ω | hittingRound Nat.Prime ω = 1}
  let B : Set (ℕ → ℕ) := {ω | hittingRound Nat.Prime ω = 2}
  let C : Set (ℕ → ℕ) := {ω | (2 : WithTop ℕ) < hittingRound Nat.Prime ω}
  have hB : MeasurableSet B := ℱ.le 2 _ ((isStoppingTime_hittingRound Nat.Prime).measurableSet_eq 2)
  have hC : MeasurableSet C := by
    have hcomp : C = {ω | hittingRound Nat.Prime ω ≤ ((2 : ℕ) : WithTop ℕ)}ᶜ := by
      ext ω; simp [C, not_le]
    rw [hcomp]
    exact (ℱ.le 2 _ (isStoppingTime_hittingRound Nat.Prime 2)).compl
  have huniv : A ∪ B ∪ C = Set.univ := by
    ext ω
    simp only [A, B, C, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have h1 : (1 : WithTop ℕ) ≤ hittingRound Nat.Prime ω := one_le_hittingRound Nat.Prime ω
    induction h : hittingRound Nat.Prime ω using WithTop.recTopCoe with
    | top =>
      right
      rw [← WithTop.coe_ofNat 2]
      exact WithTop.coe_lt_top 2
    | coe a =>
      have ha1 : 1 ≤ a := by
        rw [h, ← WithTop.coe_one, WithTop.coe_le_coe] at h1
        exact h1
      rcases lt_trichotomy a 2 with ha | rfl | ha
      · have ha' : a = 1 := by omega
        left; left; subst ha'; rfl
      · left; right; rfl
      · right
        rw [← WithTop.coe_ofNat 2]
        exact WithTop.coe_lt_coe.mpr ha
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    dsimp only [A, B, Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hABC : Disjoint (A ∪ B) C := by
    rw [Set.disjoint_left]
    rintro ω (h1 | h2) h3
    · dsimp only [A, C, Set.mem_ofPred_eq] at h1 h3
      rw [h1] at h3; exact absurd h3 (by decide)
    · dsimp only [B, C, Set.mem_ofPred_eq] at h2 h3
      rw [h2] at h3; exact absurd h3 (by decide)
  have htot : (diceWalkLaw standardDiePMF 0).real A + (diceWalkLaw standardDiePMF 0).real B +
      (diceWalkLaw standardDiePMF 0).real C = 1 := by
    rw [← measureReal_union hAB hB, ← measureReal_union hABC hC, huniv]
    simp [measureReal_def]
  rw [prob_hit_one_standard_prime, prob_hit_two_standard_prime] at htot
  linarith

private def evenTailEvent (K : ℕ) : Set (ℕ → ℕ) :=
  {ω | ω 0 = 0 ∧ ω 1 = 1 ∧ ω 2 = 4 ∧ ∀ j ∈ Finset.Icc 2 K, 4 ≤ ω j ∧ Even (ω j)}

private lemma evenTailEvent_measurableSet (K : ℕ) (hK : 2 ≤ K) :
    MeasurableSet[MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ) K]
      (evenTailEvent K) := by
  let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
  have hcoord : ∀ j ≤ K, Measurable[ℱ K] (fun ω : ℕ → ℕ ↦ ω j) := fun j hj =>
    (MeasureTheory.Filtration.adapted_piLE j).mono (ℱ.mono hj) le_rfl
  have h0 : MeasurableSet[ℱ K] {ω : ℕ → ℕ | ω 0 = 0} :=
    (hcoord 0 (by omega)) (measurableSet_singleton 0)
  have h1 : MeasurableSet[ℱ K] {ω : ℕ → ℕ | ω 1 = 1} :=
    (hcoord 1 (by omega)) (measurableSet_singleton 1)
  have h2 : MeasurableSet[ℱ K] {ω : ℕ → ℕ | ω 2 = 4} :=
    (hcoord 2 hK) (measurableSet_singleton 4)
  have hj : MeasurableSet[ℱ K]
      (⋂ j ∈ Finset.Icc 2 K, {ω : ℕ → ℕ | 4 ≤ ω j ∧ Even (ω j)}) := by
    refine MeasurableSet.biInter (Finset.Icc 2 K).countable_toSet fun j hjmem ↦ ?_
    have hjK : j ≤ K := (Finset.mem_Icc.mp hjmem).2
    exact (hcoord j hjK) (Set.to_countable ({y : ℕ | 4 ≤ y ∧ Even y})).measurableSet
  have heq : evenTailEvent K =
      {ω : ℕ → ℕ | ω 0 = 0} ∩ ({ω : ℕ → ℕ | ω 1 = 1} ∩ ({ω : ℕ → ℕ | ω 2 = 4} ∩
        ⋂ j ∈ Finset.Icc 2 K, {ω : ℕ → ℕ | 4 ≤ ω j ∧ Even (ω j)})) := by
    ext ω
    simp [evenTailEvent]
  rw [heq]
  exact h0.inter (h1.inter (h2.inter hj))

private lemma evenTailEvent_subset_hitting (K : ℕ) :
    evenTailEvent K ⊆ {ω | (K : WithTop ℕ) < hittingRound Nat.Prime ω} := by
  intro ω hω
  rw [Set.mem_ofPred_eq, coe_lt_hittingRound_iff]
  intro j hj
  rw [Set.mem_Icc] at hj
  rcases eq_or_lt_of_le hj.1 with rfl | hj2
  · rw [hω.2.1]
    decide
  · have hjIcc : j ∈ Finset.Icc 2 K := Finset.mem_Icc.mpr ⟨hj2, hj.2⟩
    obtain ⟨h4, heven⟩ := hω.2.2.2 j hjIcc
    intro hp
    have hdvd : 2 ∣ ω j := even_iff_two_dvd.mp heven
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega

private lemma evenTailEvent_two_measure :
    diceWalkLaw standardDiePMF 0 (evenTailEvent 2) = (36 : ℝ≥0∞)⁻¹ := by
  let w0 : Fin 3 → ℕ := ![0, 1, 4]
  have heq : evenTailEvent 2 = (fun (ω : ℕ → ℕ) (i : Fin 3) ↦ ω i.1) ⁻¹' {w0} := by
    ext ω
    simp only [evenTailEvent, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Fin.forall_fin_succ, Fin.isValue, Fin.val_zero, Fin.val_succ]
    constructor
    · rintro ⟨h0, h1, h2, _⟩
      refine ⟨h0, h1, h2, fun i ↦ Fin.elim0 i⟩
    · rintro ⟨h0, h1, h2, _⟩
      refine ⟨h0, h1, h2, fun j hj ↦ ?_⟩
      have hj2 : j = 2 := by rw [Finset.mem_Icc] at hj; omega
      subst hj2
      rw [h2]
      exact ⟨le_rfl, by decide⟩
  rw [heq, ← Measure.map_apply (by fun_prop) (measurableSet_singleton w0), diceWalkLaw_def,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  simp only [Measure.dirac_apply' _ (measurableSet_singleton _), w0, Fin.prod_univ_two,
    Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Measure.additiveWalk_apply_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  norm_num [standardDiePMF_apply]
  rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  norm_num

private lemma evenTailEvent_measure (m : ℕ) :
    diceWalkLaw standardDiePMF 0 (evenTailEvent (m + 2)) =
      (36 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ m := by
  induction m with
  | zero =>
    simpa using evenTailEvent_two_measure
  | succ m ih =>
    have hsplit : evenTailEvent (m + 1 + 2) =
        evenTailEvent (m + 2) ∩ (fun ω : ℕ → ℕ ↦ ω (m + 3)) ⁻¹' {y | 4 ≤ y ∧ Even y} := by
      ext ω
      simp only [evenTailEvent, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        Finset.mem_Icc]
      constructor
      · rintro ⟨h0, h1, h2, hall⟩
        exact ⟨⟨h0, h1, h2, fun j hj ↦ hall j ⟨hj.1, by omega⟩⟩, hall (m + 3) ⟨by omega, by omega⟩⟩
      · rintro ⟨⟨h0, h1, h2, hall⟩, hlast⟩
        refine ⟨h0, h1, h2, fun j hj ↦ ?_⟩
        rcases eq_or_lt_of_le hj.2 with rfl | hjlt
        · exact hlast
        · exact hall j ⟨hj.1, by omega⟩
    have hm := MeasureTheory.Measure.markovChainLaw_inter_preimage_eval_succ
      (MeasureTheory.Measure.dirac 0) standardDiePMF.toMeasure.additiveWalk (m + 2)
      (evenTailEvent_measurableSet (m + 2) (by omega))
      (C := {y | 4 ≤ y ∧ Even y}) (Set.to_countable _).measurableSet
    rw [← diceWalkLaw_def, ← hsplit] at hm
    have hstep : ∀ y, 4 ≤ y → Even y →
        standardDiePMF.toMeasure.additiveWalk y {z | 4 ≤ z ∧ Even z} = (2 : ℝ≥0∞)⁻¹ := by
      intro y hy4 hyEven
      rw [Measure.additiveWalk_apply' _ _ (Set.to_countable _).measurableSet,
        PMF.toMeasure_apply _ (Set.to_countable _).measurableSet, tsum_eq_sum (s := Finset.Icc 1 6)]
      · have hterm : ∀ i ∈ Finset.Icc 1 6,
            ((fun b ↦ y + b) ⁻¹' {z | 4 ≤ z ∧ Even z}).indicator standardDiePMF i =
              if Even i then (6 : ℝ≥0∞)⁻¹ else 0 := by
          intro i hi
          have hi' := Finset.mem_Icc.mp hi
          have hge : 4 ≤ y + i := by omega
          have heven_iff : Even (y + i) ↔ Even i := by
            rw [Nat.even_add]
            exact iff_of_eq (eq_true hyEven ▸ true_iff _)
          by_cases he : Even i
          · simp [Set.indicator_of_mem, hge, heven_iff.mpr he, standardDiePMF_apply, hi', he]
          · simp [Set.indicator_of_notMem, heven_iff.not.mpr he, he]
        rw [Finset.sum_congr rfl hterm]
        have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
        have hfin : ∀ x ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
            (if Even x then (6 : ℝ≥0∞)⁻¹ else 0) ≠ ∞ := fun x _ ↦ by
          split_ifs <;> simp
        rw [hIcc, ← ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr hfin) (by simp),
          ENNReal.toReal_sum hfin]
        have hsum_real : (∑ x ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
            (if Even x then (6 : ℝ≥0∞)⁻¹ else 0).toReal) =
            ∑ x ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), if x % 2 = 0 then (6 : ℝ)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : Even x
          · simp [hx, Nat.even_iff.mp hx]
          · simp [hx, (Nat.even_iff.not.mp hx)]
        rw [hsum_real, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        norm_num
      · intro i hi
        rw [Finset.mem_Icc] at hi
        simp [Set.indicator_apply, standardDiePMF_apply, hi]
    let ℱ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ ℕ)
    have hcongr : (∫⁻ ω in evenTailEvent (m + 2),
        standardDiePMF.toMeasure.additiveWalk (ω (m + 2)) {z | 4 ≤ z ∧ Even z}
        ∂diceWalkLaw standardDiePMF 0) =
        (2 : ℝ≥0∞)⁻¹ * diceWalkLaw standardDiePMF 0 (evenTailEvent (m + 2)) := by
      rw [setLIntegral_congr_fun (ℱ.le (m + 2) _ (evenTailEvent_measurableSet (m + 2) (by omega)))]
      · rw [setLIntegral_const]
      · intro ω hω
        have hlast := hω.2.2.2 (m + 2) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        exact hstep (ω (m + 2)) hlast.1 hlast.2
    rw [hm, hcongr, ih]
    rw [pow_succ']
    ring

/-- Explicit geometric survival lower bound for the prime-hitting game with a standard fair die
(`(1/6)^2 * (1/2)^(K - 2)` for `K ≥ 2`), obtained from paths starting `1, 3` followed by even
rolls. -/
theorem survive_standard_prime_lower_bound {K : ℕ} (hK : 2 ≤ K) :
    (1 / 6 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K - 2) ≤
      (diceWalkLaw standardDiePMF 0).real {ω | (K : WithTop ℕ) < hittingRound Nat.Prime ω} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hsub := evenTailEvent_subset_hitting (m + 2)
  have hle : (diceWalkLaw standardDiePMF 0).real (evenTailEvent (m + 2)) ≤
      (diceWalkLaw standardDiePMF 0).real
        {ω | ((m + 2 : ℕ) : WithTop ℕ) < hittingRound Nat.Prime ω} :=
    measureReal_mono hsub
  have heq : (diceWalkLaw standardDiePMF 0).real (evenTailEvent (m + 2)) =
      (1 / 6 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m + 2 - 2) := by
    rw [measureReal_def, evenTailEvent_measure m, ENNReal.toReal_mul, ENNReal.toReal_pow]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, Nat.add_sub_cancel]
    norm_num
  exact heq ▸ hle

/-- At every finite horizon `K`, the prime-hitting game with a standard fair die survives past round
`K` with strictly positive probability. -/
theorem pos_survive_standard_prime (K : ℕ) :
    0 < (diceWalkLaw standardDiePMF 0).real {ω | (K : WithTop ℕ) < hittingRound Nat.Prime ω} := by
  rcases le_or_gt 2 K with hK | hK
  · exact lt_of_lt_of_le (by positivity) (survive_standard_prime_lower_bound hK)
  · have hsub : {ω : ℕ → ℕ | (2 : WithTop ℕ) < hittingRound Nat.Prime ω} ⊆
        {ω : ℕ → ℕ | (K : WithTop ℕ) < hittingRound Nat.Prime ω} := by
      intro ω hω
      exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hK.le) hω
    have h2 : (0 : ℝ) < (1 / 6 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (2 - 2) := by positivity
    exact lt_of_lt_of_le h2
      ((survive_standard_prime_lower_bound le_rfl).trans (measureReal_mono hsub))

end PrefaceCalculations

end

end Papers.arxiv_2302_00143
