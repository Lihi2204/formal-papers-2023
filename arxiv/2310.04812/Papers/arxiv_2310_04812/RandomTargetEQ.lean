module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Chase, James Freitag, Lev Reyzin,
   "Applications of Littlestone dimension to query learning and to compression",
   arXiv:2310.04812 (v1), https://arxiv.org/abs/2310.04812v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2310_04812.MeasureThicket

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Random Equivalence Queries with Random Targets (Section 3)

This module formalizes Section 3 (`\label{learningmore}`, lines 250–283) of Chase, Freitag, and
Reyzin, *Applications of Littlestone dimension to query learning and to compression*
(`arXiv:2310.04812v1`).

## Main declarations

- `Papers.arxiv_2310_04812.unitSubinterval`, `Papers.arxiv_2310_04812.intervalConceptClass`,
  `Papers.arxiv_2310_04812.unitIntervalLebesgue`,
  `Papers.arxiv_2310_04812.unitSubinterval_disjoint`,
  `Papers.arxiv_2310_04812.littlestoneDim_intervalConceptClass`,
  `Papers.arxiv_2310_04812.guessedIntervalCounterexampleProb`,
  `Papers.arxiv_2310_04812.exists_threshold_guessedIntervalCounterexampleProb_gt`,
  `Papers.arxiv_2310_04812.survivingProbENN`,
  `Papers.arxiv_2310_04812.survivingNegProbENN`,
  `Papers.arxiv_2310_04812.intervalExpectedWrongQueries`,
  `Papers.arxiv_2310_04812.exists_target_intervalExpectedWrongQueries_gt`: Section 3 disjoint
  subinterval class of Littlestone dimension $1$ on $((0, 1), \mathrm{Lebesgue})$ showing that for
  every measurable adaptive proper learner there is no target-uniform expected query bound.
- `Papers.arxiv_2310_04812.stageEpsilon`, `Papers.arxiv_2310_04812.tsum_stageEpsilon_succ`,
  `Papers.arxiv_2310_04812.half_mul_tsum_stageEpsilon_succ_lt_one`,
  `Papers.arxiv_2310_04812.one_sub_stageEpsilon_one_mul_tsum_lt_one`,
  `Papers.arxiv_2310_04812.exists_prefix_prob_ge`,
  `Papers.arxiv_2310_04812.sum_choose_half_pow_le`,
  `Papers.arxiv_2310_04812.pow_div_two_pow_lt_of_log_lt`: Section 3 stage thresholds, prefix
  truncation, display (3.1), and logarithmic tail bound.
- `Papers.arxiv_2310_04812.prefixClass`, `Papers.arxiv_2310_04812.measStageReachProb`,
  `Papers.arxiv_2310_04812.measMultiStageExpectedQueries`,
  `Papers.arxiv_2310_04812.exists_multiStage_expectedQueries_le`,
  `Papers.arxiv_2310_04812.exists_multiStage_expectedQueries_le_of_countable`,
  `Papers.arxiv_2310_04812.exists_countable_randomTarget_witness`: sequential multi-stage
  thicket max-min algorithm and Theorem 3.1 ($O(d)$ expected queries over random targets $\tau$ and
  random counterexamples $\mu$ on general measurable spaces, both for enumerated and un-enumerated
  countable classes with `PMF C`, plus an infinite countable witness on $\mathbb{N}$).
-/

public section

namespace Papers.arxiv_2310_04812

open ProbabilityTheory MeasureTheory
open scoped ENNReal

/-! ### Disjoint Subinterval Class and Arbitrarily Skewed Counterexamples -/

/-- Indicator concept of the open unit subinterval
$I_n = \left(\frac{1}{n+2}, \frac{1}{n+1}\right) \subseteq (0, 1)$ for $n \in \mathbb{N}$
(representing $\left(\frac{1}{m+1}, \frac{1}{m}\right)$ for $m = n + 1 \ge 1$ in line 252). -/
noncomputable def unitSubinterval (n : ℕ) : ℝ → Bool :=
  fun x ↦ by classical exact decide ((1 : ℝ) / ((n : ℝ) + 2) < x ∧ x < (1 : ℝ) / ((n : ℝ) + 1))

/-- Unfolding formula for `unitSubinterval`. -/
lemma unitSubinterval_def (n : ℕ) :
    unitSubinterval n = fun x ↦ by
      classical exact decide ((1 : ℝ) / ((n : ℝ) + 2) < x ∧ x < (1 : ℝ) / ((n : ℝ) + 1)) := by
  unfold unitSubinterval; rfl

/-- Characterization of `unitSubinterval n x = true`. -/
@[simp]
lemma unitSubinterval_eq_true_iff {n : ℕ} {x : ℝ} :
    unitSubinterval n x = true ↔ (1 : ℝ) / ((n : ℝ) + 2) < x ∧ x < (1 : ℝ) / ((n : ℝ) + 1) := by
  classical simp [unitSubinterval]

/-- Countable concept class $\mathcal{C} = \{(1/(n+2), 1/(n+1)) \mid n \in \mathbb{N}\}$ of disjoint
open subintervals of $(0, 1)$ (Section 3, line 252). -/
noncomputable def intervalConceptClass : Set (ℝ → Bool) := Set.range unitSubinterval

/-- Unfolding formula for `intervalConceptClass`. -/
lemma intervalConceptClass_def :
    intervalConceptClass = Set.range unitSubinterval := by
  unfold intervalConceptClass; rfl

/-- Every open subinterval `unitSubinterval n` contains its midpoint. -/
lemma exists_unitSubinterval_eq_true (n : ℕ) : ∃ x : ℝ, unitSubinterval n x = true := by
  refine ⟨((1 : ℝ) / ((n : ℝ) + 2) + (1 : ℝ) / ((n : ℝ) + 1)) / 2, ?_⟩
  rw [unitSubinterval_eq_true_iff]
  have hlt : (1 : ℝ) / ((n : ℝ) + 2) < (1 : ℝ) / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  constructor <;> linarith

/-- Distinct subintervals `unitSubinterval m` and `unitSubinterval n` ($m \neq n$) are disjoint
(Section 3, line 252). -/
theorem unitSubinterval_disjoint {m n : ℕ} (hmn : m ≠ n) (x : ℝ) :
    ¬ (unitSubinterval m x = true ∧ unitSubinterval n x = true) := by
  rintro ⟨hm, hn⟩; rw [unitSubinterval_eq_true_iff] at hm hn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : m + 2 ≤ n + 1)
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 2) hle]
  · have hle : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : n + 2 ≤ m + 1)
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 2) hle]

/-- The concept class `intervalConceptClass` of disjoint subintervals of $(0, 1)$ has Littlestone
dimension $1$ (Section 3, line 252). -/
theorem littlestoneDim_intervalConceptClass : littlestoneDim intervalConceptClass = 1 := by
  have hge1 : HasLittlestoneDimGe intervalConceptClass 1 := by
    obtain ⟨x₀, hx₀⟩ := exists_unitSubinterval_eq_true 0
    have hx₁ : unitSubinterval 1 x₀ = false := by
      cases h1 : unitSubinterval 1 x₀
      · rfl
      · exact (unitSubinterval_disjoint (by decide : 0 ≠ 1) x₀ ⟨hx₀, h1⟩).elim
    exact hasLittlestoneDimGe_succ_iff.mpr ⟨x₀,
      hasLittlestoneDimGe_zero_iff.mpr ⟨unitSubinterval 1, ⟨1, rfl⟩, hx₁⟩,
      hasLittlestoneDimGe_zero_iff.mpr ⟨unitSubinterval 0, ⟨0, rfl⟩, hx₀⟩⟩
  have hnot2 : ¬ HasLittlestoneDimGe intervalConceptClass 2 := by
    rw [hasLittlestoneDimGe_succ_iff]; rintro ⟨x, _, hT⟩
    obtain ⟨y, hTF, hTT⟩ := hasLittlestoneDimGe_succ_iff.mp hT
    obtain ⟨_, ⟨⟨m, rfl⟩, hmx⟩, hmy⟩ := hasLittlestoneDimGe_zero_iff.mp hTF
    obtain ⟨_, ⟨⟨n, rfl⟩, hnx⟩, hny⟩ := hasLittlestoneDimGe_zero_iff.mp hTT
    by_cases hmn : m = n
    · subst hmn; rw [hmy] at hny; cases hny
    · exact unitSubinterval_disjoint hmn x ⟨hmx, hnx⟩
  have hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe intervalConceptClass k} :=
    ⟨1, fun k hk ↦ by by_contra! hgt; exact hnot2 (hk.anti_depth hgt)⟩
  have hne : intervalConceptClass.Nonempty := ⟨unitSubinterval 0, 0, rfl⟩
  exact le_antisymm ((littlestoneDim_le_iff hbdd).mpr hnot2)
    ((le_littlestoneDim_iff hne hbdd).mpr hge1)

/-- Lebesgue length $\mu(I_n) = \frac{1}{n+1} - \frac{1}{n+2}$ of $I_n$. -/
noncomputable def intervalMeasure (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)

/-- Unfolding formula for `intervalMeasure`. -/
lemma intervalMeasure_def (n : ℕ) :
    intervalMeasure n = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
  unfold intervalMeasure; rfl

/-- Closed-form product-denominator identity for `intervalMeasure n`. -/
lemma intervalMeasure_eq (n : ℕ) :
    intervalMeasure n = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  dsimp only [intervalMeasure]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

/-- Every subinterval $I_n$ has strictly positive Lebesgue measure. -/
lemma intervalMeasure_pos (n : ℕ) : 0 < intervalMeasure n := by
  rw [intervalMeasure_eq]; positivity

/-- `intervalMeasure n` is strictly bounded above by $\frac{1}{n+1}$. -/
lemma intervalMeasure_lt_one_div (n : ℕ) : intervalMeasure n < 1 / ((n : ℝ) + 1) := by
  dsimp only [intervalMeasure]
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]

/-- Lebesgue probability measure on the open unit interval $(0, 1) \subseteq \mathbb{R}$. -/
noncomputable def unitIntervalLebesgue : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Unfolding formula for `unitIntervalLebesgue`. -/
lemma unitIntervalLebesgue_def :
    unitIntervalLebesgue = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  unfold unitIntervalLebesgue; rfl

/-- `unitIntervalLebesgue` is a probability measure on $\mathbb{R}$ supported on $(0, 1)$. -/
theorem unitIntervalLebesgue_isProbability : IsProbabilityMeasure unitIntervalLebesgue := by
  refine ⟨?_⟩
  rw [unitIntervalLebesgue_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo]
  norm_num

/-- The true-set of `unitSubinterval n` is the open interval $(1/(n+2), 1/(n+1))$. -/
lemma unitSubinterval_preimage_true (n : ℕ) :
    {x : ℝ | unitSubinterval n x = true} =
      Set.Ioo ((1 : ℝ) / ((n : ℝ) + 2)) ((1 : ℝ) / ((n : ℝ) + 1)) := by
  ext x; simp [unitSubinterval_eq_true_iff, Set.mem_Ioo]

/-- Every subinterval concept `unitSubinterval n` is measurable. -/
lemma measurable_unitSubinterval (n : ℕ) : Measurable (unitSubinterval n) := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hmem : ∀ b : Bool, b ∈ s := Bool.rec hf ht
    have : unitSubinterval n ⁻¹' s = Set.univ := by ext x; simp [hmem]
    rw [this]; exact MeasurableSet.univ
  · have hiff : ∀ b : Bool, b ∈ s ↔ b = true :=
      Bool.rec (iff_of_false hf Bool.false_ne_true) (iff_of_true ht rfl)
    have : unitSubinterval n ⁻¹' s = {x : ℝ | unitSubinterval n x = true} := by
      ext x; exact hiff (unitSubinterval n x)
    rw [this, unitSubinterval_preimage_true]; exact measurableSet_Ioo
  · have hiff : ∀ b : Bool, b ∈ s ↔ ¬ b = true :=
      Bool.rec (iff_of_true hf Bool.false_ne_true) (iff_of_false ht (not_not.mpr rfl))
    have : unitSubinterval n ⁻¹' s = ({x : ℝ | unitSubinterval n x = true})ᶜ := by
      ext x; exact hiff (unitSubinterval n x)
    rw [this, unitSubinterval_preimage_true]; exact measurableSet_Ioo.compl
  · have hnot : ∀ b : Bool, b ∉ s := Bool.rec hf ht
    have : unitSubinterval n ⁻¹' s = ∅ := by ext x; simp [hnot]
    rw [this]; exact MeasurableSet.empty

private lemma unitSubinterval_subset_Ioo (n : ℕ) :
    {x : ℝ | unitSubinterval n x = true} ⊆ Set.Ioo (0 : ℝ) 1 := by
  rw [unitSubinterval_preimage_true]
  exact Set.Ioo_subset_Ioo (by positivity) (div_le_self zero_le_one (by linarith))

/-- Under `unitIntervalLebesgue`, the subinterval `unitSubinterval n` has measure
`ENNReal.ofReal (intervalMeasure n)`. -/
theorem unitIntervalLebesgue_unitSubinterval (n : ℕ) :
    unitIntervalLebesgue {x : ℝ | unitSubinterval n x = true} =
      ENNReal.ofReal (intervalMeasure n) := by
  rw [unitIntervalLebesgue_def,
    Measure.restrict_apply (by rw [unitSubinterval_preimage_true]; exact measurableSet_Ioo),
    Set.inter_eq_left.mpr (unitSubinterval_subset_Ioo n),
    unitSubinterval_preimage_true, Real.volume_Ioo, intervalMeasure_def]

/-- Under `unitIntervalLebesgue`, the real measure of `unitSubinterval n` equals
`intervalMeasure n`. -/
theorem unitIntervalLebesgue_real_unitSubinterval (n : ℕ) :
    unitIntervalLebesgue.real {x : ℝ | unitSubinterval n x = true} = intervalMeasure n := by
  rw [Measure.real, unitIntervalLebesgue_unitSubinterval,
    ENNReal.toReal_ofReal (intervalMeasure_pos n).le]

/-- For distinct $m \neq n$, the symmetric difference $\Delta(I_m, I_n)$ is the disjoint union of
the two intervals $I_m$ and $I_n$. -/
lemma conceptSymmDiff_unitSubinterval_eq {m n : ℕ} (hmn : m ≠ n) :
    conceptSymmDiff (unitSubinterval m) (unitSubinterval n) =
      {x : ℝ | unitSubinterval m x = true} ∪ {x : ℝ | unitSubinterval n x = true} := by
  ext x
  rw [mem_conceptSymmDiff_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  cases hm : unitSubinterval m x <;> cases hn : unitSubinterval n x
  · decide
  · decide
  · decide
  · exact (unitSubinterval_disjoint hmn x ⟨hm, hn⟩).elim

/-- Under `unitIntervalLebesgue`, the symmetric difference $\Delta(I_m, I_n)$ ($m \neq n$) has
measure `ENNReal.ofReal (intervalMeasure m + intervalMeasure n)`. -/
theorem unitIntervalLebesgue_symmDiff_unitSubinterval {m n : ℕ} (hmn : m ≠ n) :
    unitIntervalLebesgue (conceptSymmDiff (unitSubinterval m) (unitSubinterval n)) =
      ENNReal.ofReal (intervalMeasure m + intervalMeasure n) := by
  have hdisj :
      Disjoint {x : ℝ | unitSubinterval m x = true} {x : ℝ | unitSubinterval n x = true} := by
    rw [Set.disjoint_left]; intro x hm hn
    exact unitSubinterval_disjoint hmn x ⟨hm, hn⟩
  have hn_meas : MeasurableSet {x : ℝ | unitSubinterval n x = true} := by
    rw [unitSubinterval_preimage_true]; exact measurableSet_Ioo
  rw [conceptSymmDiff_unitSubinterval_eq hmn, measure_union hdisj hn_meas,
    unitIntervalLebesgue_unitSubinterval m, unitIntervalLebesgue_unitSubinterval n,
    ← ENNReal.ofReal_add (intervalMeasure_pos m).le (intervalMeasure_pos n).le]

/-- Under `unitIntervalLebesgue`, the real measure of $\Delta(I_m, I_n)$ ($m \neq n$) equals
`intervalMeasure m + intervalMeasure n`. -/
theorem unitIntervalLebesgue_real_symmDiff_unitSubinterval {m n : ℕ} (hmn : m ≠ n) :
    unitIntervalLebesgue.real (conceptSymmDiff (unitSubinterval m) (unitSubinterval n)) =
      intervalMeasure m + intervalMeasure n := by
  rw [Measure.real, unitIntervalLebesgue_symmDiff_unitSubinterval hmn,
    ENNReal.toReal_ofReal (add_pos (intervalMeasure_pos m) (intervalMeasure_pos n)).le]

/-- Probability $\frac{\mu(I_n)}{\mu(I_n) + \mu(I_m)}$ that a random counterexample from
$\Delta(I_n, I_m)$ ($n \neq m$) falls in the learner's guessed interval $I_n$. -/
noncomputable def guessedIntervalCounterexampleProb (n m : ℕ) : ℝ :=
  intervalMeasure n / (intervalMeasure n + intervalMeasure m)

/-- Unfolding formula for `guessedIntervalCounterexampleProb`. -/
lemma guessedIntervalCounterexampleProb_def (n m : ℕ) :
    guessedIntervalCounterexampleProb n m =
      intervalMeasure n / (intervalMeasure n + intervalMeasure m) := by
  unfold guessedIntervalCounterexampleProb; rfl

/-- `guessedIntervalCounterexampleProb n m` equals the conditional `unitIntervalLebesgue`
measure ratio $\frac{\mu(\Delta(I_n, I_m) \cap I_n)}{\mu(\Delta(I_n, I_m))}$ for $n \neq m$. -/
theorem guessedIntervalCounterexampleProb_eq_measure_div {n m : ℕ} (hnm : n ≠ m) :
    unitIntervalLebesgue.real
        (conceptSymmDiff (unitSubinterval n) (unitSubinterval m) ∩
          {x : ℝ | unitSubinterval n x = true}) /
      unitIntervalLebesgue.real (conceptSymmDiff (unitSubinterval n) (unitSubinterval m)) =
      guessedIntervalCounterexampleProb n m := by
  have hinter : conceptSymmDiff (unitSubinterval n) (unitSubinterval m) ∩
      {x : ℝ | unitSubinterval n x = true} = {x : ℝ | unitSubinterval n x = true} := by
    rw [conceptSymmDiff_unitSubinterval_eq hnm]
    exact Set.inter_eq_right.mpr Set.subset_union_left
  rw [hinter, unitIntervalLebesgue_real_unitSubinterval n,
    unitIntervalLebesgue_real_symmDiff_unitSubinterval hnm, guessedIntervalCounterexampleProb_def]

/-- **Arbitrarily skewed counterexample probability on disjoint intervals** (Section 3,
lines 254–255): if the learner guesses interval $I_n$, then for every $\varepsilon > 0$ there exists
$N \in \mathbb{N}$ such that for all $m \ge N$, the counterexample falls in $I_n$ with probability
greater than $1 - \varepsilon$. -/
theorem exists_threshold_guessedIntervalCounterexampleProb_gt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 1 - ε < guessedIntervalCounterexampleProb n m := by
  have han : 0 < intervalMeasure n := intervalMeasure_pos n
  refine ⟨Nat.ceil (1 / (ε * intervalMeasure n)), fun m hm ↦ ?_⟩
  have ham : 0 < intervalMeasure m := intervalMeasure_pos m
  have hm_real : 1 / (ε * intervalMeasure n) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hrecip_lt : 1 / ((m : ℝ) + 1) < ε * intervalMeasure n :=
    (div_lt_iff₀ (by positivity)).mpr
      ((div_lt_iff₀ (mul_pos hε han)).mp (by linarith : 1 / (ε * intervalMeasure n) < (m : ℝ) + 1)
        |> fun h ↦ by linarith)
  have ham_lt : intervalMeasure m < ε * intervalMeasure n :=
    (intervalMeasure_lt_one_div m).trans hrecip_lt
  rw [guessedIntervalCounterexampleProb_def, lt_div_iff₀ (by positivity)]; nlinarith

/-- Probability under `unitIntervalLebesgue` that a measurable adaptive proper learner
`algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ` (querying interval `unitSubinterval (algo k hist)` after $k$
counterexamples `hist : Fin k → ℝ`) makes at least $r$ further wrong equivalence queries against
target `unitSubinterval m`, starting from history `(k, hist)`. -/
noncomputable def survivingProbENN (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ) (m : ℕ) :
    ℕ → ∀ (k : ℕ), (Fin k → ℝ) → ℝ≥0∞
  | 0, _, _ => 1
  | r + 1, k, hist => by
    classical
    let n := algo k hist
    exact if n = m then 0
    else
      (∫⁻ x : ℝ,
        (if x ∈ conceptSymmDiff (unitSubinterval n) (unitSubinterval m) then
          survivingProbENN algo m r (k + 1) (Fin.snoc hist x)
        else 0) ∂unitIntervalLebesgue) /
        ENNReal.ofReal (intervalMeasure n + intervalMeasure m)

/-- Base equation `survivingProbENN algo m 0 k hist = 1`. -/
lemma survivingProbENN_zero (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ) (m k : ℕ)
    (hist : Fin k → ℝ) :
    survivingProbENN algo m 0 k hist = 1 := by
  unfold survivingProbENN; rfl

/-- Recursive step equation for `survivingProbENN`. -/
lemma survivingProbENN_succ (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ) (m r k : ℕ)
    (hist : Fin k → ℝ) :
    survivingProbENN algo m (r + 1) k hist = by
      classical
      let n := algo k hist
      exact if n = m then 0
      else
        (∫⁻ x : ℝ,
          (if x ∈ conceptSymmDiff (unitSubinterval n) (unitSubinterval m) then
            survivingProbENN algo m r (k + 1) (Fin.snoc hist x)
          else 0) ∂unitIntervalLebesgue) /
          ENNReal.ofReal (intervalMeasure n + intervalMeasure m) := by
  conv_lhs => unfold survivingProbENN

/-- Probability under `unitIntervalLebesgue` that `algo` survives $r$ further rounds against
target `unitSubinterval m` while receiving strictly negative counterexamples (i.e. $x \in I_n$, so
$I_m(x) = \mathrm{false}$) at every round, starting from history `(k, hist)`. -/
noncomputable def survivingNegProbENN (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ) (m : ℕ) :
    ℕ → ∀ (k : ℕ), (Fin k → ℝ) → ℝ≥0∞
  | 0, _, _ => 1
  | r + 1, k, hist => by
    classical
    let n := algo k hist
    exact if n = m then 0
    else
      (∫⁻ x : ℝ,
        (if unitSubinterval n x = true then
          survivingNegProbENN algo m r (k + 1) (Fin.snoc hist x)
        else 0) ∂unitIntervalLebesgue) /
        ENNReal.ofReal (intervalMeasure n + intervalMeasure m)

/-- Base equation `survivingNegProbENN algo m 0 k hist = 1`. -/
lemma survivingNegProbENN_zero (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ) (m k : ℕ)
    (hist : Fin k → ℝ) :
    survivingNegProbENN algo m 0 k hist = 1 := by
  unfold survivingNegProbENN; rfl

/-- Recursive step equation for `survivingNegProbENN`. -/
lemma survivingNegProbENN_succ (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ) (m r k : ℕ)
    (hist : Fin k → ℝ) :
    survivingNegProbENN algo m (r + 1) k hist = by
      classical
      let n := algo k hist
      exact if n = m then 0
      else
        (∫⁻ x : ℝ,
          (if unitSubinterval n x = true then
            survivingNegProbENN algo m r (k + 1) (Fin.snoc hist x)
          else 0) ∂unitIntervalLebesgue) /
          ENNReal.ofReal (intervalMeasure n + intervalMeasure m) := by
  conv_lhs => unfold survivingNegProbENN

/-- Expected number of wrong equivalence queries (in `ℝ≥0∞`) made by adaptive proper learner
`algo` against target `unitSubinterval m` under `unitIntervalLebesgue`. -/
noncomputable def intervalExpectedWrongQueries (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ)
    (m : ℕ) : ℝ≥0∞ :=
  ∑' r : ℕ, survivingProbENN algo m (r + 1) 0 Fin.elim0

/-- Unfolding formula for `intervalExpectedWrongQueries`. -/
lemma intervalExpectedWrongQueries_def (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ) (m : ℕ) :
    intervalExpectedWrongQueries algo m =
      ∑' r : ℕ, survivingProbENN algo m (r + 1) 0 Fin.elim0 := by
  unfold intervalExpectedWrongQueries; rfl

/-- Restricting to purely negative counterexample histories lower-bounds the full survival
probability `survivingProbENN`. -/
theorem survivingNegProbENN_le_survivingProbENN (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ)
    (m r k : ℕ) (hist : Fin k → ℝ) :
    survivingNegProbENN algo m r k hist ≤ survivingProbENN algo m r k hist := by
  induction r generalizing k with
  | zero => rw [survivingNegProbENN_zero, survivingProbENN_zero]
  | succ r ih =>
    rw [survivingNegProbENN_succ, survivingProbENN_succ]
    dsimp only
    split_ifs with hnm
    · exact le_rfl
    · refine ENNReal.div_le_div_right (lintegral_mono fun x ↦ ?_) _
      split_ifs with hnx hΔ
      · exact ih (k + 1) (Fin.snoc hist x)
      · exfalso; apply hΔ
        rw [conceptSymmDiff_unitSubinterval_eq hnm]
        exact Or.inl hnx
      · exact zero_le
      · exact le_rfl

private lemma survivingNegProbENN_le_one (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ)
    (m r k : ℕ) (hist : Fin k → ℝ) :
    survivingNegProbENN algo m r k hist ≤ 1 := by
  induction r generalizing k with
  | zero => rw [survivingNegProbENN_zero]
  | succ r ih =>
    rw [survivingNegProbENN_succ]
    dsimp only
    split_ifs with hnm
    · exact zero_le_one
    · set n := algo k hist
      have hint_le :
          (∫⁻ x : ℝ,
            (if unitSubinterval n x = true then
              survivingNegProbENN algo m r (k + 1) (Fin.snoc hist x)
            else 0) ∂unitIntervalLebesgue) ≤
            ENNReal.ofReal (intervalMeasure n) := by
        calc
          (∫⁻ x : ℝ,
            (if unitSubinterval n x = true then
              survivingNegProbENN algo m r (k + 1) (Fin.snoc hist x)
            else 0) ∂unitIntervalLebesgue)
            ≤ ∫⁻ x : ℝ, ({y : ℝ | unitSubinterval n y = true}).indicator (fun _ ↦ 1) x
                ∂unitIntervalLebesgue := by
              refine lintegral_mono fun x ↦ ?_
              by_cases hnx : unitSubinterval n x = true
              · have hmem : x ∈ ({y : ℝ | unitSubinterval n y = true} : Set ℝ) := hnx
                simp only [hnx, ↓reduceIte, Set.indicator_of_mem hmem]
                exact ih (k + 1) (Fin.snoc hist x)
              · simp [hnx]
          _ = ENNReal.ofReal (intervalMeasure n) := by
              rw [lintegral_indicator_const
                (by rw [unitSubinterval_preimage_true]; exact measurableSet_Ioo),
                one_mul, unitIntervalLebesgue_unitSubinterval]
      have hden_le : ENNReal.ofReal (intervalMeasure n) ≤
          ENNReal.ofReal (intervalMeasure n + intervalMeasure m) :=
        ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (intervalMeasure_pos m).le)
      exact (ENNReal.div_le_div_right (hint_le.trans hden_le) _).trans ENNReal.div_self_le_one

private lemma measurable_snoc_pair {Y : Type*} [MeasurableSpace Y] (k : ℕ) :
    Measurable (fun p : (Fin k → Y) × Y ↦ (Fin.snoc p.1 p.2 : Fin (k + 1) → Y)) := by
  rw [measurable_pi_iff]
  intro i
  induction i using Fin.lastCases with
  | last => simpa [Fin.snoc_last] using measurable_snd
  | cast j =>
    have h : ∀ p : (Fin k → Y) × Y,
        (Fin.snoc p.1 p.2 : Fin (k + 1) → Y) j.castSucc = p.1 j := fun p ↦ by simp
    simp_rw [h]
    exact (measurable_pi_apply j).comp measurable_fst

private lemma survivingNegProbENN_measurable (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ)
    (halgo : ∀ k : ℕ, Measurable (algo k)) (m r k : ℕ) :
    Measurable (survivingNegProbENN algo m r k) := by
  have : IsProbabilityMeasure unitIntervalLebesgue := unitIntervalLebesgue_isProbability
  induction r generalizing k with
  | zero =>
    have hconst : survivingNegProbENN algo m 0 k = fun _ ↦ 1 := by
      ext hist; rw [survivingNegProbENN_zero]
    rw [hconst]; exact measurable_const
  | succ r ih =>
    have hS : MeasurableSet
        {p : (Fin k → ℝ) × ℝ | unitSubinterval (algo k p.1) p.2 = true} := by
      have heq :
          {p : (Fin k → ℝ) × ℝ | unitSubinterval (algo k p.1) p.2 = true} =
            ⋃ n : ℕ,
              ((fun p : (Fin k → ℝ) × ℝ ↦ algo k p.1) ⁻¹' {n}) ∩
                (Prod.snd ⁻¹' {x : ℝ | unitSubinterval n x = true}) := by
        ext ⟨hist, x⟩; simp
      rw [heq]
      refine MeasurableSet.iUnion fun n ↦ MeasurableSet.inter ?_ ?_
      · exact ((halgo k).comp measurable_fst) (measurableSet_singleton n)
      · exact measurable_snd (by rw [unitSubinterval_preimage_true]; exact measurableSet_Ioo)
    have hunc :
        Measurable (Function.uncurry fun (hist : Fin k → ℝ) (x : ℝ) ↦
          if unitSubinterval (algo k hist) x = true then
            survivingNegProbENN algo m r (k + 1) (Fin.snoc hist x)
          else 0) :=
      Measurable.ite hS ((ih (k + 1)).comp (measurable_snoc_pair k)) measurable_const
    have hg : Measurable (fun hist : Fin k → ℝ ↦
        ∫⁻ x : ℝ,
          (if unitSubinterval (algo k hist) x = true then
            survivingNegProbENN algo m r (k + 1) (Fin.snoc hist x)
          else 0) ∂unitIntervalLebesgue) :=
      hunc.lintegral_prod_right
    have htot :
        survivingNegProbENN algo m (r + 1) k = fun hist ↦
          if algo k hist = m then 0
          else
            (∫⁻ x : ℝ,
              (if unitSubinterval (algo k hist) x = true then
                survivingNegProbENN algo m r (k + 1) (Fin.snoc hist x)
              else 0) ∂unitIntervalLebesgue) *
              (ENNReal.ofReal (intervalMeasure (algo k hist) + intervalMeasure m))⁻¹ := by
      ext hist; rw [survivingNegProbENN_succ]; dsimp only; rw [div_eq_mul_inv]
    rw [htot]
    exact Measurable.ite (halgo k (measurableSet_singleton m)) measurable_const
      (hg.mul ((measurable_of_countable
        (fun n : ℕ ↦ (ENNReal.ofReal (intervalMeasure n + intervalMeasure m))⁻¹)).comp
        (halgo k)))

private lemma tendsto_intervalMeasure_zero :
    Filter.Tendsto intervalMeasure Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have heq : (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) =
        (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) ∘ (· + 1) := by
      ext m; simp; ring
    rw [heq]
    exact h1.comp (Filter.tendsto_add_atTop_nat 1)
  have heq : intervalMeasure = fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
    ext m; rw [intervalMeasure_def]
  rw [heq, ← sub_zero (0 : ℝ)]
  exact h1.sub h2

/-- **Multi-round survival on purely negative counterexamples**: for every measurable adaptive
proper learner `algo` and every round horizon $r \in \mathbb{N}$ starting at any history
`(k, hist)`, `survivingNegProbENN algo m r k hist → 1` as $m \to \infty$. -/
theorem tendsto_survivingNegProbENN (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ)
    (halgo : ∀ k : ℕ, Measurable (algo k)) (r k : ℕ) (hist : Fin k → ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ survivingNegProbENN algo m r k hist) Filter.atTop (nhds 1) := by
  have : IsProbabilityMeasure unitIntervalLebesgue := unitIntervalLebesgue_isProbability
  induction r generalizing k with
  | zero =>
    simp_rw [survivingNegProbENN_zero]
    exact tendsto_const_nhds
  | succ r ih =>
    let n := algo k hist
    let F : ℕ → ℝ → ℝ≥0∞ := fun m x ↦
      if unitSubinterval n x = true then
        survivingNegProbENN algo m r (k + 1) (Fin.snoc hist x)
      else 0
    let f : ℝ → ℝ≥0∞ := fun x ↦ if unitSubinterval n x = true then 1 else 0
    have hF_meas : ∀ m : ℕ, Measurable (F m) := fun m ↦ by
      have hset : MeasurableSet {x : ℝ | unitSubinterval n x = true} := by
        rw [unitSubinterval_preimage_true]; exact measurableSet_Ioo
      have harg : Measurable (fun x : ℝ ↦
          survivingNegProbENN algo m r (k + 1) (Fin.snoc hist x)) :=
        (survivingNegProbENN_measurable algo halgo m r (k + 1)).comp
          ((measurable_snoc_pair k).comp (measurable_const.prodMk measurable_id))
      exact Measurable.ite hset harg measurable_const
    have h_bound : ∀ m : ℕ, F m ≤ᵐ[unitIntervalLebesgue] fun _ ↦ (1 : ℝ≥0∞) := fun m ↦
      Filter.Eventually.of_forall fun x ↦ by
        dsimp only [F]
        split_ifs
        · exact survivingNegProbENN_le_one algo m r (k + 1) (Fin.snoc hist x)
        · exact zero_le_one
    have h_fin : (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂unitIntervalLebesgue) ≠ ∞ := by
      rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.one_ne_top
    have h_lim : ∀ᵐ x ∂unitIntervalLebesgue,
        Filter.Tendsto (fun m : ℕ ↦ F m x) Filter.atTop (nhds (f x)) :=
      Filter.Eventually.of_forall fun x ↦ by
        dsimp only [F, f]
        by_cases hnx : unitSubinterval n x = true
        · simp only [hnx, ↓reduceIte]; exact ih (k + 1) (Fin.snoc hist x)
        · simp only [hnx]; exact tendsto_const_nhds
    have hnum : Filter.Tendsto (fun m : ℕ ↦ ∫⁻ x : ℝ, F m x ∂unitIntervalLebesgue)
        Filter.atTop (nhds (ENNReal.ofReal (intervalMeasure n))) := by
      have hlim := tendsto_lintegral_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞))
        hF_meas h_bound h_fin h_lim
      have hf_eq : (∫⁻ x : ℝ, f x ∂unitIntervalLebesgue) = ENNReal.ofReal (intervalMeasure n) := by
        have hind : f = ({x : ℝ | unitSubinterval n x = true}).indicator (fun _ ↦ 1) := by
          ext x; simp only [f, Set.indicator_apply, Set.mem_ofPred_eq]
        rw [hind, lintegral_indicator_const
          (by rw [unitSubinterval_preimage_true]; exact measurableSet_Ioo),
          one_mul, unitIntervalLebesgue_unitSubinterval]
      rwa [hf_eq] at hlim
    have hden : Filter.Tendsto
        (fun m : ℕ ↦ ENNReal.ofReal (intervalMeasure n + intervalMeasure m))
        Filter.atTop (nhds (ENNReal.ofReal (intervalMeasure n))) := by
      have hadd := (tendsto_const_nhds (x := intervalMeasure n)).add tendsto_intervalMeasure_zero
      rw [add_zero] at hadd
      exact ENNReal.tendsto_ofReal hadd
    have hpos_an : ENNReal.ofReal (intervalMeasure n) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (intervalMeasure_pos n)).ne'
    have hdiv := ENNReal.Tendsto.div hnum (Or.inl hpos_an) hden (Or.inr ENNReal.ofReal_ne_top)
    rw [ENNReal.div_self hpos_an ENNReal.ofReal_ne_top] at hdiv
    refine hdiv.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨n + 1, fun m hm ↦ ?_⟩
    have hnm : algo k hist ≠ m := by change n ≠ m; omega
    rw [survivingNegProbENN_succ]
    simp [n, hnm, F]

/-- **Multi-round survival threshold for adaptive learners on disjoint intervals**
(Section 3, lines 254–255): for any measurable adaptive proper learner `algo`, horizon $r \in
\mathbb{N}$, and $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that for all $m \ge N$,
the learner survives $r$ rounds receiving strictly negative counterexamples with probability greater
than $1 - \varepsilon$. -/
theorem exists_threshold_intervalSurvivingNegProb_gt (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ)
    (halgo : ∀ k : ℕ, Measurable (algo k)) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      1 - ε < (survivingNegProbENN algo m r 0 Fin.elim0).toReal := by
  have ht := tendsto_survivingNegProbENN algo halgo r 0 Fin.elim0
  by_cases h1 : ε ≤ 1
  · have hlt : ENNReal.ofReal (1 - ε) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)
    have hev := (ht.eventually (Ioi_mem_nhds hlt))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun m hm ↦ ?_⟩
    have hfin : survivingNegProbENN algo m r 0 Fin.elim0 ≠ ∞ :=
      ((survivingNegProbENN_le_one algo m r 0 Fin.elim0).trans_lt ENNReal.one_lt_top).ne
    have hto := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mpr (hN m hm)
    rwa [ENNReal.toReal_ofReal (by linarith)] at hto
  · refine ⟨0, fun m _ ↦ ?_⟩
    have hnonneg : 0 ≤ (survivingNegProbENN algo m r 0 Fin.elim0).toReal := ENNReal.toReal_nonneg
    linarith

/-- **No target-uniform expected query bound on `intervalConceptClass`** (Section 3,
lines 252–255): for every measurable adaptive proper learner `algo` on `intervalConceptClass`
under `unitIntervalLebesgue` and every real bound $B \in \mathbb{R}$, there exists a target
interval $I_m \in \mathcal{C}$ whose expected number of wrong equivalence queries strictly exceeds
$B$ (i.e. `ENNReal.ofReal B < intervalExpectedWrongQueries algo m`). -/
theorem exists_target_intervalExpectedWrongQueries_gt (algo : ∀ k : ℕ, (Fin k → ℝ) → ℕ)
    (halgo : ∀ k : ℕ, Measurable (algo k)) (B : ℝ) :
    ∃ m : ℕ, ENNReal.ofReal B < intervalExpectedWrongQueries algo m := by
  let K : ℕ := Nat.ceil (max B 0) + 1
  let R : ℕ := 2 * K
  have hhalf : (1 / 2 : ℝ≥0∞) < 1 := by norm_num
  have hreach : ∀ r ∈ Finset.range R, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (1 / 2 : ℝ≥0∞) < survivingNegProbENN algo m (r + 1) 0 Fin.elim0 := fun r _ ↦ by
    have hev := (tendsto_survivingNegProbENN algo halgo (r + 1) 0 Fin.elim0).eventually
      (Ioi_mem_nhds hhalf)
    rwa [Filter.eventually_atTop] at hev
  choose Nr hNr using hreach
  let m : ℕ := (Finset.range R).sup (fun r ↦ if hr : r ∈ Finset.range R then Nr r hr else 0)
  refine ⟨m, ?_⟩
  have hm_ge : ∀ r (hr : r ∈ Finset.range R),
      (1 / 2 : ℝ≥0∞) < survivingProbENN algo m (r + 1) 0 Fin.elim0 := fun r hr ↦ by
    have hle_m : Nr r hr ≤ m := by
      have hle := Finset.le_sup (f := fun r ↦ if hr : r ∈ Finset.range R then Nr r hr else 0) hr
      change (if hr : r ∈ Finset.range R then Nr r hr else 0) ≤ m at hle
      rwa [dite_eq_left hr] at hle
    exact (hNr r hr m hle_m).trans_le
      (survivingNegProbENN_le_survivingProbENN algo m (r + 1) 0 Fin.elim0)
  have hsum_R : ENNReal.ofReal B < ∑ r ∈ Finset.range R, (1 / 2 : ℝ≥0∞) := by
    have hB_lt : B < (K : ℝ) := by
      have hceil : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
      have : (B : ℝ) ≤ max B 0 := le_max_left _ _
      dsimp only [K]; push_cast; linarith
    have hK_eq : ∑ _r ∈ Finset.range R, (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hR_real :
          ((R : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = ENNReal.ofReal ((R : ℝ) * (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg R), ENNReal.ofReal_natCast]
        congr 1
        rw [one_div, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]
      rw [hR_real]
      congr 1
      dsimp only [R]; push_cast; ring
    rw [hK_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hB_lt
  have hsum_lt :
      ∑ r ∈ Finset.range R, (1 / 2 : ℝ≥0∞) <
        ∑ r ∈ Finset.range R, survivingProbENN algo m (r + 1) 0 Fin.elim0 := by
    have h0 : 0 ∈ Finset.range R := Finset.mem_range.mpr (by dsimp only [R, K]; omega)
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
    refine ENNReal.add_lt_add_of_lt_of_le (by simp [ENNReal.mul_eq_top]) (hm_ge 0 h0) ?_
    exact Finset.sum_le_sum fun r hr ↦ (hm_ge r (Finset.mem_of_mem_erase hr)).le
  exact hsum_R.trans (hsum_lt.trans_le (by
    rw [intervalExpectedWrongQueries_def]
    exact sum_le_tsum (Finset.range R)))

/-! ### Stage Thresholds, Prefix Truncation, and Display (3.1) -/

/-- Stage threshold sequence $\epsilon_k = \frac{1}{2^{k+1}}$ in the proof of Theorem 3.1
(line 263). -/
noncomputable def stageEpsilon (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

/-- Unfolding formula for `stageEpsilon`. -/
lemma stageEpsilon_def (k : ℕ) : stageEpsilon k = (1 / 2 : ℝ) ^ (k + 1) := by
  unfold stageEpsilon; rfl

/-- Each stage threshold $\epsilon_k = 2^{-(k+1)}$ is strictly positive. -/
lemma stageEpsilon_pos (k : ℕ) : 0 < stageEpsilon k := by
  dsimp only [stageEpsilon]; positivity

/-- Closed-form geometric series sum $\sum_{k=1}^\infty \epsilon_k = \sum_{k=0}^\infty 2^{-(k+2)} =
1 / 2$. -/
theorem tsum_stageEpsilon_succ : (∑' k : ℕ, stageEpsilon (k + 1)) = 1 / 2 := by
  have h : (fun k : ℕ ↦ stageEpsilon (k + 1)) = fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; dsimp only [stageEpsilon]; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- Display inequality in the proof of Theorem 3.1 (line 280):
$\frac{1}{2} \sum_{k=1}^\infty \frac{1}{2^{k+1}} = \frac{1}{4} < 1$. -/
theorem half_mul_tsum_stageEpsilon_succ_lt_one :
    (1 / 2 : ℝ) * (∑' k : ℕ, stageEpsilon (k + 1)) < 1 := by
  rw [tsum_stageEpsilon_succ]; norm_num

/-- Companion display inequality in the proof of Theorem 3.1 (line 280):
$(1 - \epsilon_1) \sum_{k=1}^\infty \epsilon_k = \frac{3}{8} < 1$. -/
theorem one_sub_stageEpsilon_one_mul_tsum_lt_one :
    (1 - stageEpsilon 1) * (∑' k : ℕ, stageEpsilon (k + 1)) < 1 := by
  rw [tsum_stageEpsilon_succ]; norm_num [stageEpsilon]

/-- **Prefix probability mass truncation** (Theorem 3.1 proof, line 266): for any countable
probability mass distribution $p : \mathbb{N} \to \mathbb{R}$ with $\sum_{i=0}^\infty p(i) = 1$
and any $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that
$\sum_{i < N} p(i) \ge 1 - \varepsilon$. -/
theorem exists_prefix_prob_ge {p : ℕ → ℝ} (hp_sum : HasSum p 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 - ε ≤ ∑ i ∈ Finset.range N, p i := by
  have hev := hp_sum.tendsto_sum_nat.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev; exact ⟨N, (hN N le_rfl).le⟩

private lemma choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      Nat.choose n (k + 1) ≤ Nat.choose n (k + 1) * (k + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      _ = Nat.choose n k * (n - k) := Nat.choose_succ_right_eq n k
      _ ≤ n ^ k * n := Nat.mul_le_mul ih (Nat.sub_le n k)
      _ = n ^ (k + 1) := by rw [pow_succ]

/-- **Binomial tail upper bound (Display 3.1)** (Theorem 3.1 proof, lines 274–275): for all
$d \ge 1$ and $n \ge d$,
$\sum_{k=0}^{d-1} \binom{n}{k} (1/2)^n \le n^d / 2^n$. -/
theorem sum_choose_half_pow_le {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (∑ k ∈ Finset.range d, (Nat.choose n k : ℝ)) * (1 / 2 : ℝ) ^ n ≤
      (n : ℝ) ^ d / (2 : ℝ) ^ n := by
  have hn_pos : 1 ≤ n := hd.trans hdn
  have hsum_nat : ∑ k ∈ Finset.range d, Nat.choose n k ≤ n ^ d := by
    calc
      ∑ k ∈ Finset.range d, Nat.choose n k
        ≤ ∑ _k ∈ Finset.range d, n ^ (d - 1) := Finset.sum_le_sum fun k hk ↦
          (choose_le_pow n k).trans
            (Nat.pow_le_pow_right hn_pos (by have := Finset.mem_range.mp hk; omega))
      _ = d * n ^ (d - 1) := by simp
      _ ≤ n * n ^ (d - 1) := Nat.mul_le_mul_right _ hdn
      _ = n ^ d := by conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hsum_nat) (by positivity)

/-- Logarithmic sufficient condition in the proof of Theorem 3.1 (line 277): whenever
$n \log 2 - d \log n > \log(1 / \varepsilon)$ for $n \ge 1$ and $\varepsilon > 0$, one has
$n^d / 2^n < \varepsilon$. -/
theorem pow_div_two_pow_lt_of_log_lt {d n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hlog : Real.log (1 / ε) < (n : ℝ) * Real.log 2 - (d : ℝ) * Real.log (n : ℝ)) :
    (n : ℝ) ^ d / (2 : ℝ) ^ n < ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
  rw [← Real.log_pow, ← Real.log_pow, ← Real.log_div h2_pos.ne' hnd_pos.ne'] at hlog
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log (div_pos zero_lt_one hε), Real.exp_log (div_pos h2_pos hnd_pos)] at hexp
  have hinv : (n : ℝ) ^ d / (2 : ℝ) ^ n = 1 / ((2 : ℝ) ^ n / (n : ℝ) ^ d) := by field_simp
  rw [hinv]
  exact (div_lt_iff₀ (div_pos h2_pos hnd_pos)).mpr
    ((div_lt_iff₀ hε).mp hexp |> fun h ↦ by linarith)

/-! ### Section 3: Theorem 3.1 and the Sequential Multi-Stage Algorithm -/

/-- Finite stage-$N$ prefix concept class $\mathcal{C}_{< N} = \{C_0, \ldots, C_{N-1}\}$ of an
enumerated countable concept class $C_{\mathrm{enum}} : \mathbb{N} \to (X \to \mathrm{Bool})$
(Theorem 3.1 proof, line 266). -/
def prefixClass {X : Type*} (C_enum : ℕ → (X → Bool)) (N : ℕ) : Set (X → Bool) :=
  C_enum '' (Finset.range N : Set ℕ)

/-- Unfolding formula for `prefixClass`. -/
lemma prefixClass_def {X : Type*} (C_enum : ℕ → (X → Bool)) (N : ℕ) :
    prefixClass C_enum N = C_enum '' (Finset.range N : Set ℕ) := by
  unfold prefixClass; rfl

/-- Every prefix class `prefixClass C_enum N` is finite. -/
lemma prefixClass_finite {X : Type*} (C_enum : ℕ → (X → Bool)) (N : ℕ) :
    (prefixClass C_enum N).Finite :=
  (Finset.finite_toSet (Finset.range N)).image C_enum

/-- Every prefix class `prefixClass C_enum N` is contained in `Set.range C_enum`. -/
lemma prefixClass_subset_range {X : Type*} (C_enum : ℕ → (X → Bool)) (N : ℕ) :
    prefixClass C_enum N ⊆ Set.range C_enum := Set.image_subset_range C_enum _

/-- For $i < N$, the $i$-th concept $C_{\mathrm{enum}}(i)$ belongs to `prefixClass C_enum N`. -/
lemma mem_prefixClass_of_lt {X : Type*} (C_enum : ℕ → (X → Bool)) {i N : ℕ} (hi : i < N) :
    C_enum i ∈ prefixClass C_enum N := ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr hi), rfl⟩

/-- The Littlestone dimension of `prefixClass C_enum N` is at most that of `Set.range C_enum`
whenever `Set.range C_enum` has bounded shatterable depth. -/
theorem littlestoneDim_prefixClass_le {X : Type*} (C_enum : ℕ → (X → Bool))
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe (Set.range C_enum) k}) (N : ℕ) :
    littlestoneDim (prefixClass C_enum N) ≤ littlestoneDim (Set.range C_enum) :=
  littlestoneDim_mono_set (prefixClass_subset_range C_enum N) hbdd

/-- Probability that the sequential multi-stage learner reaches stage $k \in \mathbb{N}$ without
having identified target $C_{\mathrm{enum}}(i)$ in stages $0, \ldots, k - 1$. -/
noncomputable def measStageReachProb {X : Type*} [MeasurableSpace X] (N : ℕ → ℕ) (B : ℕ)
    (C_enum : ℕ → (X → Bool)) (μ : Measure X) (k i : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k,
    measTruncatedThicketFailProb B (prefixClass C_enum (N j)) μ (C_enum i)

/-- Unfolding formula for `measStageReachProb`. -/
lemma measStageReachProb_def {X : Type*} [MeasurableSpace X] (N : ℕ → ℕ) (B : ℕ)
    (C_enum : ℕ → (X → Bool)) (μ : Measure X) (k i : ℕ) :
    measStageReachProb N B C_enum μ k i =
      ∏ j ∈ Finset.range k,
        measTruncatedThicketFailProb B (prefixClass C_enum (N j)) μ (C_enum i) := by
  unfold measStageReachProb; rfl

/-- Expected total number of counterexample queries made by the sequential multi-stage thicket
max-min algorithm across all stages $k = 0, 1, 2, \ldots$ on target $C_{\mathrm{enum}}(i)$. -/
noncomputable def measMultiStageExpectedQueries {X : Type*} [MeasurableSpace X] (N : ℕ → ℕ)
    (B : ℕ) (C_enum : ℕ → (X → Bool)) (μ : Measure X) (i : ℕ) : ℝ :=
  ∑' k : ℕ,
    measStageReachProb N B C_enum μ k i *
      measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ (C_enum i)

/-- Unfolding formula for `measMultiStageExpectedQueries`. -/
lemma measMultiStageExpectedQueries_def {X : Type*} [MeasurableSpace X] (N : ℕ → ℕ)
    (B : ℕ) (C_enum : ℕ → (X → Bool)) (μ : Measure X) (i : ℕ) :
    measMultiStageExpectedQueries N B C_enum μ i =
      ∑' k : ℕ,
        measStageReachProb N B C_enum μ k i *
          measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ (C_enum i) := by
  unfold measMultiStageExpectedQueries; rfl

/-- Expected number of counterexample queries made by the sequential multi-stage thicket max-min
algorithm across all stages $k = 0, 1, 2, \ldots$ against an arbitrary target concept
`target : X → Bool`. -/
noncomputable def measMultiStageTargetQueries {X : Type*} [MeasurableSpace X] (N : ℕ → ℕ)
    (B : ℕ) (C_enum : ℕ → (X → Bool)) (μ : Measure X) (target : X → Bool) : ℝ :=
  ∑' k : ℕ,
    (∏ j ∈ Finset.range k,
      measTruncatedThicketFailProb B (prefixClass C_enum (N j)) μ target) *
      measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ target

/-- Unfolding formula for `measMultiStageTargetQueries`. -/
lemma measMultiStageTargetQueries_def {X : Type*} [MeasurableSpace X] (N : ℕ → ℕ)
    (B : ℕ) (C_enum : ℕ → (X → Bool)) (μ : Measure X) (target : X → Bool) :
    measMultiStageTargetQueries N B C_enum μ target =
      ∑' k : ℕ,
        (∏ j ∈ Finset.range k,
          measTruncatedThicketFailProb B (prefixClass C_enum (N j)) μ target) *
          measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ target := by
  unfold measMultiStageTargetQueries; rfl

/-- On enumerated targets $C_{\mathrm{enum}}(i)$, `measMultiStageTargetQueries` coincides with
`measMultiStageExpectedQueries`. -/
lemma measMultiStageTargetQueries_apply {X : Type*} [MeasurableSpace X] (N : ℕ → ℕ)
    (B : ℕ) (C_enum : ℕ → (X → Bool)) (μ : Measure X) (i : ℕ) :
    measMultiStageTargetQueries N B C_enum μ (C_enum i) =
      measMultiStageExpectedQueries N B C_enum μ i := by
  rw [measMultiStageTargetQueries_def, measMultiStageExpectedQueries_def]
  simp_rw [measStageReachProb_def]

private lemma prod_le_of_nonneg_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := h1 a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma measStageReachProb_nonneg {X : Type*} [MeasurableSpace X] (N : ℕ → ℕ) (B : ℕ)
    (C_enum : ℕ → (X → Bool)) (μ : Measure X) (k i : ℕ) :
    0 ≤ measStageReachProb N B C_enum μ k i :=
  Finset.prod_nonneg fun _ _ ↦ measTruncatedThicketFailProb_nonneg B _ μ _

private lemma measStageReachProb_le_half_pow_of_lt {X : Type*} [MeasurableSpace X]
    (C_enum : ℕ → (X → Bool)) (hC_meas : ∀ i : ℕ, Measurable (C_enum i)) {d : ℕ}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe (Set.range C_enum) k})
    (hd : littlestoneDim (Set.range C_enum) ≤ d) {μ : Measure X} [IsFiniteMeasure μ]
    (hμ_pos : ∀ A ∈ Set.range C_enum, ∀ B ∈ Set.range C_enum, A ≠ B →
      0 < μ.real (conceptSymmDiff A B))
    (N : ℕ → ℕ) {k i m : ℕ} (hm_le : m ≤ k) (hi : ∀ j, m ≤ j → j < k → i < N j) :
    measStageReachProb N (4 * d + 1) C_enum μ k i ≤ (1 / 2 : ℝ) ^ (k - m) := by
  classical
  have hprefix_meas : ∀ j : ℕ, ∀ g ∈ prefixClass C_enum (N j), Measurable g := by
    rintro j _ ⟨n, _, rfl⟩; exact hC_meas n
  have hsplit :
      measStageReachProb N (4 * d + 1) C_enum μ k i =
        (∏ j ∈ Finset.range m,
          measTruncatedThicketFailProb (4 * d + 1) (prefixClass C_enum (N j)) μ (C_enum i)) *
        (∏ j ∈ Finset.Ico m k,
          measTruncatedThicketFailProb (4 * d + 1) (prefixClass C_enum (N j)) μ (C_enum i)) := by
    unfold measStageReachProb
    rw [← Finset.prod_range_mul_prod_Ico _ hm_le]
  rw [hsplit]
  have hp1_nonneg : 0 ≤ ∏ j ∈ Finset.range m,
      measTruncatedThicketFailProb (4 * d + 1) (prefixClass C_enum (N j)) μ (C_enum i) :=
    Finset.prod_nonneg fun _ _ ↦ measTruncatedThicketFailProb_nonneg _ _ μ _
  have hp1_le : ∏ j ∈ Finset.range m,
      measTruncatedThicketFailProb (4 * d + 1) (prefixClass C_enum (N j)) μ (C_enum i) ≤ 1 := by
    simpa using prod_le_of_nonneg_le (Finset.range m)
      (fun j ↦ measTruncatedThicketFailProb (4 * d + 1) (prefixClass C_enum (N j)) μ (C_enum i))
      (fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ measTruncatedThicketFailProb_nonneg _ _ μ _)
      (fun j _ ↦ measTruncatedThicketFailProb_le_one _ (prefixClass_finite C_enum (N j))
        (hprefix_meas j) (hC_meas i))
  have hp2_le : ∏ j ∈ Finset.Ico m k,
      measTruncatedThicketFailProb (4 * d + 1) (prefixClass C_enum (N j)) μ (C_enum i) ≤
        (1 / 2 : ℝ) ^ (k - m) := by
    calc
      ∏ j ∈ Finset.Ico m k,
          measTruncatedThicketFailProb (4 * d + 1) (prefixClass C_enum (N j)) μ (C_enum i)
        ≤ ∏ _j ∈ Finset.Ico m k, (1 / 2 : ℝ) := by
          refine prod_le_of_nonneg_le (Finset.Ico m k)
            (fun j ↦ measTruncatedThicketFailProb (4 * d + 1)
              (prefixClass C_enum (N j)) μ (C_enum i))
            (fun _ ↦ (1 / 2 : ℝ))
            (fun _ _ ↦ measTruncatedThicketFailProb_nonneg _ _ μ _) ?_
          intro j hj
          rw [Finset.mem_Ico] at hj
          exact measTruncatedThicketFailProb_le_half (prefixClass_finite C_enum (N j))
            (hprefix_meas j) ((littlestoneDim_prefixClass_le C_enum hbdd (N j)).trans hd)
            (fun A hA B hB hAB ↦ hμ_pos A (prefixClass_subset_range C_enum (N j) hA)
              B (prefixClass_subset_range C_enum (N j) hB) hAB)
            (mem_prefixClass_of_lt C_enum (hi j hj.1 hj.2))
      _ = (1 / 2 : ℝ) ^ (k - m) := by simp [Nat.card_Ico]
  have hp2_nonneg : 0 ≤ ∏ j ∈ Finset.Ico m k,
      measTruncatedThicketFailProb (4 * d + 1) (prefixClass C_enum (N j)) μ (C_enum i) :=
    Finset.prod_nonneg fun _ _ ↦ measTruncatedThicketFailProb_nonneg _ _ μ _
  nlinarith

private lemma measStageReachProb_pointwise_bound {X : Type*} [MeasurableSpace X]
    (C_enum : ℕ → (X → Bool)) (hC_meas : ∀ i : ℕ, Measurable (C_enum i)) {d : ℕ}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe (Set.range C_enum) k})
    (hd : littlestoneDim (Set.range C_enum) ≤ d) {μ : Measure X} [IsFiniteMeasure μ]
    (hμ_pos : ∀ A ∈ Set.range C_enum, ∀ B ∈ Set.range C_enum, A ≠ B →
      0 < μ.real (conceptSymmDiff A B))
    (N : ℕ → ℕ) (k i : ℕ) :
    measStageReachProb N (4 * d + 1) C_enum μ k i ≤
      (1 / 2 : ℝ) ^ k +
        ∑ m ∈ Finset.range k, if N m ≤ i then (1 / 2 : ℝ) ^ (k - (m + 1)) else 0 := by
  by_cases hlt0 : ∀ j ∈ Finset.range k, i < N j
  · have hle := measStageReachProb_le_half_pow_of_lt C_enum hC_meas hbdd hd hμ_pos N
      (Nat.zero_le k) (fun j _ hjk ↦ hlt0 j (Finset.mem_range.mpr hjk))
    rw [Nat.sub_zero] at hle
    have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range k,
        if N m ≤ i then (1 / 2 : ℝ) ^ (k - (m + 1)) else 0 :=
      Finset.sum_nonneg fun m _ ↦ by split_ifs <;> positivity
    linarith
  · push Not at hlt0
    let S := (Finset.range k).filter (fun j ↦ N j ≤ i)
    have hS_ne : S.Nonempty := by
      obtain ⟨j, hj, hle⟩ := hlt0
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hle⟩⟩
    let m := S.max' hS_ne
    have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
    have hm_range : m ∈ Finset.range k := (Finset.mem_filter.mp hm_mem).1
    have hm_le_i : N m ≤ i := (Finset.mem_filter.mp hm_mem).2
    have hm_lt_k : m < k := Finset.mem_range.mp hm_range
    have hhi : ∀ j, m + 1 ≤ j → j < k → i < N j := by
      intro j hj1 hjk
      by_contra! hle_j
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hle_j⟩
      have := Finset.le_max' S j hjS
      omega
    have hle := measStageReachProb_le_half_pow_of_lt C_enum hC_meas hbdd hd hμ_pos N hm_lt_k hhi
    have hterm_le :
        (1 / 2 : ℝ) ^ (k - (m + 1)) ≤
          ∑ r ∈ Finset.range k, if N r ≤ i then (1 / 2 : ℝ) ^ (k - (r + 1)) else 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun r ↦ if N r ≤ i then (1 / 2 : ℝ) ^ (k - (r + 1)) else 0)
        (fun r _ ↦ by split_ifs <;> positivity) hm_range
      simpa [hm_le_i] using hsingle
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]

private lemma sum_measStageReachProb_le {X : Type*} [MeasurableSpace X]
    (C_enum : ℕ → (X → Bool)) (hC_meas : ∀ i : ℕ, Measurable (C_enum i)) {d : ℕ}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe (Set.range C_enum) k})
    (hd : littlestoneDim (Set.range C_enum) ≤ d) {μ : Measure X} [IsFiniteMeasure μ]
    (hμ_pos : ∀ A ∈ Set.range C_enum, ∀ B ∈ Set.range C_enum, A ≠ B →
      0 < μ.real (conceptSymmDiff A B))
    {τ : ℕ → ℝ} (hτ_nonneg : ∀ i : ℕ, 0 ≤ τ i) (hτ_sum : HasSum τ 1)
    {N : ℕ → ℕ} (hN_cov : ∀ m : ℕ, 1 - stageEpsilon m ≤ ∑ i ∈ Finset.range (N m), τ i)
    (k M : ℕ) :
    ∑ i ∈ Finset.range M, τ i * measStageReachProb N (4 * d + 1) C_enum μ k i ≤
      ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
  calc
    ∑ i ∈ Finset.range M, τ i * measStageReachProb N (4 * d + 1) C_enum μ k i
      ≤ ∑ i ∈ Finset.range M,
          τ i * ((1 / 2 : ℝ) ^ k +
            ∑ m ∈ Finset.range k, if N m ≤ i then (1 / 2 : ℝ) ^ (k - (m + 1)) else 0) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (measStageReachProb_pointwise_bound C_enum hC_meas hbdd hd hμ_pos N k i) (hτ_nonneg i)
    _ = (∑ i ∈ Finset.range M, τ i) * (1 / 2 : ℝ) ^ k +
          ∑ m ∈ Finset.range k,
            (∑ i ∈ Finset.range M, if N m ≤ i then τ i else 0) * (1 / 2 : ℝ) ^ (k - (m + 1)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ k +
          ∑ m ∈ Finset.range k, stageEpsilon m * (1 / 2 : ℝ) ^ (k - (m + 1)) := by
        have htot : ∑ i ∈ Finset.range M, τ i ≤ 1 :=
          sum_le_hasSum (Finset.range M) (fun i _ ↦ hτ_nonneg i) hτ_sum
        refine add_le_add (mul_le_mul_of_nonneg_right htot (by positivity))
          (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity))
        by_cases hNM : N m ≤ M
        · have hsub : Finset.range (N m) ⊆ Finset.range M := Finset.range_mono hNM
          have hsplit : ∑ i ∈ Finset.range M, τ i =
              (∑ i ∈ Finset.range (N m), τ i) +
                ∑ i ∈ Finset.range M, if N m ≤ i then τ i else 0 := by
            rw [← Finset.sum_sdiff hsub, add_comm]
            congr 1
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext i; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter]; omega
          have hM1 : ∑ i ∈ Finset.range M, τ i ≤ 1 :=
            sum_le_hasSum (Finset.range M) (fun i _ ↦ hτ_nonneg i) hτ_sum
          linarith [hN_cov m]
        · have hzero : (∑ i ∈ Finset.range M, if N m ≤ i then τ i else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦
              ite_eq_right (fun h ↦ absurd h (by rw [Finset.mem_range] at hi; omega))
          rw [hzero]; exact (stageEpsilon_pos m).le
    _ = ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
        have hterm : ∀ m ∈ Finset.range k,
            stageEpsilon m * (1 / 2 : ℝ) ^ (k - (m + 1)) = (1 / 2 : ℝ) ^ k := fun m hm ↦ by
          rw [Finset.mem_range] at hm
          dsimp only [stageEpsilon]
          rw [← pow_add, show m + 1 + (k - (m + 1)) = k by omega]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

private lemma sum_nat_succ_mul_half_pow_le (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ 4 := by
  suffices h : ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k +
      2 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K = 4 by
    have hrem : 0 ≤ 2 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K := by positivity
    linarith
  induction K with
  | zero => simp; norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    push_cast at ih ⊢
    linarith [show ((K : ℝ) + 1) * (1 / 2 : ℝ) ^ K +
        2 * ((K : ℝ) + 1 + 2) * ((1 / 2 : ℝ) ^ K * (1 / 2 : ℝ)) =
        2 * ((K : ℝ) + 2) * (1 / 2 : ℝ) ^ K by ring]

private theorem exists_multiStage_expectedQueries_prefix_le {X : Type*} [MeasurableSpace X]
    (C_enum : ℕ → (X → Bool)) (hC_meas : ∀ i : ℕ, Measurable (C_enum i)) {d : ℕ}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe (Set.range C_enum) k})
    (hd : littlestoneDim (Set.range C_enum) ≤ d)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_pos : ∀ A ∈ Set.range C_enum, ∀ B ∈ Set.range C_enum, A ≠ B →
      0 < μ.real (conceptSymmDiff A B))
    {τ : ℕ → ℝ} (hτ_nonneg : ∀ i : ℕ, 0 ≤ τ i) (hτ_sum : HasSum τ 1) :
    ∃ N : ℕ → ℕ, ∀ M : ℕ,
      ∑ i ∈ Finset.range M, τ i * measMultiStageExpectedQueries N (4 * d + 1) C_enum μ i ≤
        16 * (d : ℝ) + 4 := by
  choose N₀ hN₀ using fun k : ℕ ↦ exists_prefix_prob_ge hτ_sum (stageEpsilon_pos k)
  let N : ℕ → ℕ := Nat.rec (N₀ 0) (fun k prev ↦ max prev (N₀ (k + 1)))
  have hN_cov : ∀ k : ℕ, 1 - stageEpsilon k ≤ ∑ i ∈ Finset.range (N k), τ i := by
    intro k; cases k with
    | zero => exact hN₀ 0
    | succ k =>
      refine (hN₀ (k + 1)).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_max_right _ _)) (fun i _ _ ↦ hτ_nonneg i))
  have hprefix_meas : ∀ j : ℕ, ∀ g ∈ prefixClass C_enum (N j), Measurable g := by
    rintro j _ ⟨n, _, rfl⟩; exact hC_meas n
  let B := 4 * d + 1
  have hB_real : (B : ℝ) = 4 * (d : ℝ) + 1 := by dsimp only [B]; push_cast; ring
  have hstage_nonneg : ∀ k i : ℕ,
      0 ≤ τ i * (measStageReachProb N B C_enum μ k i *
        measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ (C_enum i)) := fun k i ↦
    mul_nonneg (hτ_nonneg i) (mul_nonneg (measStageReachProb_nonneg N B C_enum μ k i)
      (measTruncatedThicketQueries_nonneg B _ μ _))
  have hstage_sum_le : ∀ k M : ℕ,
      ∑ i ∈ Finset.range M,
        τ i * (measStageReachProb N B C_enum μ k i *
          measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ (C_enum i)) ≤
        (B : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) := fun k M ↦ by
    calc
      ∑ i ∈ Finset.range M,
          τ i * (measStageReachProb N B C_enum μ k i *
            measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ (C_enum i))
        ≤ ∑ i ∈ Finset.range M, (B : ℝ) * (τ i * measStageReachProb N B C_enum μ k i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hq := measTruncatedThicketQueries_le_budget B (prefixClass_finite C_enum (N k))
            (hprefix_meas k) (hC_meas i) (μ := μ)
          have hr := measStageReachProb_nonneg N B C_enum μ k i
          have ht := hτ_nonneg i
          calc
            τ i * (measStageReachProb N B C_enum μ k i *
                measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ (C_enum i))
              ≤ τ i * (measStageReachProb N B C_enum μ k i * (B : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hr) ht
            _ = (B : ℝ) * (τ i * measStageReachProb N B C_enum μ k i) := by ring
      _ = (B : ℝ) * ∑ i ∈ Finset.range M, τ i * measStageReachProb N B C_enum μ k i := by
          rw [← Finset.mul_sum]
      _ ≤ (B : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left
            (sum_measStageReachProb_le C_enum hC_meas hbdd hd hμ_pos hτ_nonneg hτ_sum hN_cov k M)
            (by positivity)
  have hfin_le : ∀ M K : ℕ,
      ∑ i ∈ Finset.range M,
        ∑ k ∈ Finset.range K,
          τ i * (measStageReachProb N B C_enum μ k i *
            measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ (C_enum i)) ≤
        16 * (d : ℝ) + 4 := fun M K ↦ by
    rw [Finset.sum_comm]
    calc
      ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range M,
          τ i * (measStageReachProb N B C_enum μ k i *
            measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ (C_enum i))
        ≤ ∑ k ∈ Finset.range K, (B : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) :=
          Finset.sum_le_sum fun k _ ↦ hstage_sum_le k M
      _ = (B : ℝ) * ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ (B : ℝ) * 4 :=
          mul_le_mul_of_nonneg_left (sum_nat_succ_mul_half_pow_le K) (by positivity)
      _ = 16 * (d : ℝ) + 4 := by rw [hB_real]; ring
  have hsummable_k : ∀ i : ℕ, Summable fun k : ℕ ↦
      τ i * (measStageReachProb N B C_enum μ k i *
        measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ (C_enum i)) := fun i ↦
    summable_of_sum_range_le (fun k ↦ hstage_nonneg k i) fun K ↦ by
      have hsingle := Finset.single_le_sum
        (f := fun j ↦ ∑ k ∈ Finset.range K,
          τ j * (measStageReachProb N B C_enum μ k j *
            measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ (C_enum j)))
        (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hstage_nonneg k j)
        (Finset.mem_range.mpr (Nat.lt_succ_self i))
      exact hsingle.trans (hfin_le (i + 1) K)
  have hi_eq : ∀ i : ℕ,
      τ i * measMultiStageExpectedQueries N B C_enum μ i =
        ∑' k : ℕ,
          τ i * (measStageReachProb N B C_enum μ k i *
            measTruncatedThicketQueries B (prefixClass C_enum (N k)) μ (C_enum i)) := fun i ↦ by
    rw [measMultiStageExpectedQueries_def, ← tsum_mul_left]
  refine ⟨N, fun M ↦ ?_⟩
  change ∑ i ∈ Finset.range M, τ i * measMultiStageExpectedQueries N B C_enum μ i ≤
    16 * (d : ℝ) + 4
  simp_rw [hi_eq]
  rw [← Summable.tsum_finsetSum (fun i _ ↦ hsummable_k i)]
  exact Real.tsum_le_of_sum_range_le
    (fun k ↦ Finset.sum_nonneg fun i _ ↦ hstage_nonneg k i)
    fun K ↦ by rw [Finset.sum_comm]; exact hfin_le M K

/-- **Theorem 3.1** (Section 3, lines 259–283): for any enumerated countable concept class
$C_{\mathrm{enum}} : \mathbb{N} \to (X \to \mathrm{Bool})$ of measurable concepts on a measurable
space $(X, \mu)$ with probability measure $\mu$, bounded shatterable depth, and Littlestone
dimension at most $d$, and any target probability distribution $\tau$ on $\mathbb{N}$
($\sum_{i=0}^\infty \tau(i) = 1$), there exists a stage truncation schedule $N : \mathbb{N} \to
\mathbb{N}$ such that the expected number of counterexample queries made by the sequential
multi-stage thicket max-min algorithm over both $\tau$ and $\mu$ is at most
$16 d + 4 = O(d)$. -/
theorem exists_multiStage_expectedQueries_le {X : Type*} [MeasurableSpace X]
    (C_enum : ℕ → (X → Bool)) (hC_meas : ∀ i : ℕ, Measurable (C_enum i)) {d : ℕ}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe (Set.range C_enum) k})
    (hd : littlestoneDim (Set.range C_enum) ≤ d)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_pos : ∀ A ∈ Set.range C_enum, ∀ B ∈ Set.range C_enum, A ≠ B →
      0 < μ.real (conceptSymmDiff A B))
    {τ : ℕ → ℝ} (hτ_nonneg : ∀ i : ℕ, 0 ≤ τ i) (hτ_sum : HasSum τ 1) :
    ∃ N : ℕ → ℕ,
      (∑' i : ℕ, τ i * measMultiStageExpectedQueries N (4 * d + 1) C_enum μ i) ≤
        16 * (d : ℝ) + 4 := by
  obtain ⟨N, hprefix_le⟩ := exists_multiStage_expectedQueries_prefix_le C_enum hC_meas hbdd hd
    hμ_pos hτ_nonneg hτ_sum
  refine ⟨N, ?_⟩
  exact Real.tsum_le_of_sum_range_le
    (fun i ↦ mul_nonneg (hτ_nonneg i) (by
      rw [measMultiStageExpectedQueries_def]
      exact tsum_nonneg fun k ↦ mul_nonneg (measStageReachProb_nonneg N (4 * d + 1) C_enum μ k i)
        (measTruncatedThicketQueries_nonneg (4 * d + 1) _ μ _)))
    hprefix_le

/-- Concrete infinite-class non-vacuity witness for Theorem 3.1
(`exists_multiStage_expectedQueries_le`): on the infinite domain $\mathbb{N}$, the infinite
countable singleton concept class $C_{\mathrm{enum}}(n) = \mathbf{1}_{\{n\}}$ has Littlestone
dimension $1$, and with geometric counterexample probability measure $\mu(\{n\}) = 2^{-(n+1)}$ and
target distribution $\tau(i) = 2^{-(i+1)}$, all hypotheses hold jointly and there exists a
stage schedule with total expected query count at most $20$. -/
theorem exists_countable_randomTarget_witness :
    ∃ (C_enum : ℕ → (ℕ → Bool)) (μ : Measure ℕ) (τ : ℕ → ℝ) (N : ℕ → ℕ),
      (Set.range C_enum).Infinite ∧
      littlestoneDim (Set.range C_enum) = 1 ∧
      IsProbabilityMeasure μ ∧
      (∀ A ∈ Set.range C_enum, ∀ B ∈ Set.range C_enum, A ≠ B →
        0 < μ.real (conceptSymmDiff A B)) ∧
      (∀ i : ℕ, 0 < τ i) ∧ HasSum τ 1 ∧
      (∑' i : ℕ, τ i * measMultiStageExpectedQueries N 5 C_enum μ i) ≤ 20 := by
  let C_enum : ℕ → (ℕ → Bool) := fun n x ↦ decide (x = n)
  let τ : ℕ → ℝ := stageEpsilon
  let μ : Measure ℕ :=
    Measure.sum fun n : ℕ ↦ ENNReal.ofReal (stageEpsilon n) • Measure.dirac n
  have hτ_sum : HasSum τ 1 := by
    have h : τ = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; dsimp only [τ, stageEpsilon]; ring
    rw [h]
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 2 : ℝ)
    norm_num
  have hinj : Function.Injective C_enum := fun m n hmn ↦ by
    have hm : C_enum m m = C_enum n m := congrFun hmn m
    simpa [C_enum] using hm
  have hinf : (Set.range C_enum).Infinite := Set.infinite_range_of_injective hinj
  have hnot2 : ¬ HasLittlestoneDimGe (Set.range C_enum) 2 := by
    rw [hasLittlestoneDimGe_succ_iff]; rintro ⟨x, _, hT⟩
    obtain ⟨y, hTF, hTT⟩ := hasLittlestoneDimGe_succ_iff.mp hT
    obtain ⟨_, ⟨⟨m, rfl⟩, hmx⟩, hmy⟩ := hasLittlestoneDimGe_zero_iff.mp hTF
    obtain ⟨_, ⟨⟨n, rfl⟩, hnx⟩, hny⟩ := hasLittlestoneDimGe_zero_iff.mp hTT
    simp only [C_enum, decide_eq_true_eq] at hmx hnx
    subst hmx; subst hnx; rw [hmy] at hny; cases hny
  have hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe (Set.range C_enum) k} :=
    ⟨1, fun k hk ↦ by by_contra! hgt; exact hnot2 (hk.anti_depth hgt)⟩
  have hdim1 : littlestoneDim (Set.range C_enum) = 1 := by
    have hge1 : HasLittlestoneDimGe (Set.range C_enum) 1 :=
      hasLittlestoneDimGe_succ_iff.mpr ⟨0,
        hasLittlestoneDimGe_zero_iff.mpr ⟨C_enum 1, ⟨1, rfl⟩, by simp [C_enum]⟩,
        hasLittlestoneDimGe_zero_iff.mpr ⟨C_enum 0, ⟨0, rfl⟩, by simp [C_enum]⟩⟩
    have hne : (Set.range C_enum).Nonempty := ⟨C_enum 0, 0, rfl⟩
    exact le_antisymm ((littlestoneDim_le_iff hbdd).mpr hnot2)
      ((le_littlestoneDim_iff hne hbdd).mpr hge1)
  have hμ_univ : μ Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : (fun n : ℕ ↦ (ENNReal.ofReal (stageEpsilon n) • Measure.dirac n) Set.univ) =
        fun n : ℕ ↦ ENNReal.ofReal (stageEpsilon n) := by ext n; simp
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (stageEpsilon_pos n).le) hτ_sum.summable,
      hτ_sum.tsum_eq, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_pos : ∀ A ∈ Set.range C_enum, ∀ B ∈ Set.range C_enum, A ≠ B →
      0 < μ.real (conceptSymmDiff A B) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hmn
    have hne : m ≠ n := fun h ↦ hmn (congrArg C_enum h)
    have hsub : ({m} : Set ℕ) ⊆ conceptSymmDiff (C_enum m) (C_enum n) := by
      intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
      simp [C_enum, hne]
    have hsingle : μ {m} = ENNReal.ofReal (stageEpsilon m) := by
      rw [Measure.sum_apply _ (measurableSet_singleton m)]
      rw [tsum_eq_single m]
      · simp
      · intro k hk; simp [Ne.symm hk]
    have hreal : μ.real {m} = stageEpsilon m := by
      simp [Measure.real, hsingle, (stageEpsilon_pos m).le]
    exact lt_of_lt_of_le (stageEpsilon_pos m) (hreal ▸ measureReal_mono hsub)
  obtain ⟨N, hN⟩ := exists_multiStage_expectedQueries_le C_enum
    (fun _ ↦ measurable_of_countable _) (d := 1) hbdd hdim1.le (μ := μ) hμ_pos
    (τ := τ) (fun i ↦ (stageEpsilon_pos i).le) hτ_sum
  exact ⟨C_enum, μ, τ, N, hinf, hdim1, hprob, hμ_pos, stageEpsilon_pos, hτ_sum, by
    dsimp only [τ]; linarith [show (16 * ((1 : ℕ) : ℝ) + 4 : ℝ) = 20 by norm_num]⟩

/-- **Theorem 3.1 (un-enumerated countable class with `PMF` target distribution)** (Section 3,
lines 259–283): for any countable nonempty concept class $\mathcal{C}$ of measurable concepts on
a measurable space $(X, \mu)$ with probability measure $\mu$, bounded shatterable depth, and
$\mathrm{Ldim}(\mathcal{C}) \le d$, and any probability distribution $\tau$ on $\mathcal{C}$
(`PMF C`), there exist an enumeration $C_{\mathrm{enum}} : \mathbb{N} \to (X \to \mathrm{Bool})$
of $\mathcal{C}$ and a stage schedule $N : \mathbb{N} \to \mathbb{N}$ such that the expected
number of counterexample queries over $\tau$ and $\mu$ is at most $16 d + 4$ (and total
equivalence queries including the final confirming query is at most $16 d + 5$). -/
theorem exists_multiStage_expectedQueries_le_of_countable {X : Type*} [MeasurableSpace X]
    {C : Set (X → Bool)} (hC_count : C.Countable) (hC_ne : C.Nonempty)
    (hC_meas : ∀ g ∈ C, Measurable g) {d : ℕ}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k})
    (hd : littlestoneDim C ≤ d)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ_pos : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → 0 < μ.real (conceptSymmDiff A B))
    (τ : PMF C) :
    ∃ (C_enum : ℕ → (X → Bool)) (N : ℕ → ℕ),
      Set.range C_enum = C ∧
      (∑' c : C, (τ c).toReal * measMultiStageTargetQueries N (4 * d + 1) C_enum μ c.1) ≤
        16 * (d : ℝ) + 4 ∧
      (∑' c : C, (τ c).toReal * (1 + measMultiStageTargetQueries N (4 * d + 1) C_enum μ c.1)) ≤
        16 * (d : ℝ) + 5 := by
  classical
  have : Countable C := hC_count.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat C
  obtain ⟨c₀, hc₀⟩ := hC_ne
  let C_enum : ℕ → (X → Bool) := fun n ↦ if h : ∃ c : C, e c = n then (Classical.choose h).1 else c₀
  let τ_nat : ℕ → ℝ := fun n ↦ if h : ∃ c : C, e c = n then (τ (Classical.choose h)).toReal else 0
  have hchoose : ∀ c : C, Classical.choose (⟨c, rfl⟩ : ∃ c' : C, e c' = e c) = c := fun c ↦
    he (Classical.choose_spec (⟨c, rfl⟩ : ∃ c' : C, e c' = e c))
  have hC_enum_ec : ∀ c : C, C_enum (e c) = c.1 := fun c ↦ by
    dsimp only [C_enum]
    have hex : ∃ c' : C, e c' = e c := ⟨c, rfl⟩
    simp only [hex, ↓reduceDIte, hchoose c]
  have hτ_nat_ec : ∀ c : C, τ_nat (e c) = (τ c).toReal := fun c ↦ by
    dsimp only [τ_nat]
    have hex : ∃ c' : C, e c' = e c := ⟨c, rfl⟩
    simp only [hex, ↓reduceDIte, hchoose c]
  have hrange : Set.range C_enum = C := by
    ext g; refine ⟨?_, fun hg ↦ ⟨e ⟨g, hg⟩, hC_enum_ec ⟨g, hg⟩⟩⟩
    rintro ⟨n, rfl⟩
    dsimp only [C_enum]
    split_ifs with h
    · exact (Classical.choose h).2
    · exact hc₀
  have hC_enum_meas : ∀ i : ℕ, Measurable (C_enum i) := fun i ↦
    hC_meas (C_enum i) (hrange ▸ ⟨i, rfl⟩)
  have hτ_lt_top : ∀ c : C, τ c ≠ ∞ := fun c ↦
    ((le_tsum (f := τ) c).trans τ.tsum_coe.le |>.trans_lt ENNReal.one_lt_top).ne
  have hτ_C_sum_le : ∀ u : Finset C, ∑ c ∈ u, (τ c).toReal ≤ 1 := fun u ↦ by
    rw [← ENNReal.toReal_sum (fun c _ ↦ hτ_lt_top c), ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((sum_le_tsum u).trans τ.tsum_coe.le)
  have hτ_C_summable : Summable (fun c : C ↦ (τ c).toReal) :=
    summable_of_sum_le (fun _ ↦ ENNReal.toReal_nonneg) hτ_C_sum_le
  have hτ_C_tsum : ∑' c : C, (τ c).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq hτ_lt_top, τ.tsum_coe, ENNReal.toReal_one]
  have hτ_nat_nonneg : ∀ i : ℕ, 0 ≤ τ_nat i := fun i ↦ by
    dsimp only [τ_nat]; split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hτ_nat_sum_le : ∀ s : Finset ℕ, ∑ i ∈ s, τ_nat i ≤ 1 := fun s ↦ by
    have hsplit : ∑ i ∈ s, τ_nat i =
        ∑ c ∈ s.preimage e (he.injOn), (τ c).toReal := by
      rw [← Finset.sum_filter_of_ne (p := fun i ↦ ∃ c : C, e c = i)]
      · have hbi : ∀ c ∈ s.preimage e (he.injOn), e c ∈ s.filter (fun i ↦ ∃ c : C, e c = i) := by
          intro c hc
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_preimage.mp hc, c, rfl⟩
        symm
        refine Finset.sum_bij (fun c _ ↦ e c) hbi (fun c₁ _ c₂ _ h ↦ he h) (fun i hi ↦ ?_) ?_
        · obtain ⟨c, rfl⟩ := (Finset.mem_filter.mp hi).2
          exact ⟨c, Finset.mem_preimage.mpr (Finset.mem_filter.mp hi).1, rfl⟩
        · intro c _; rw [hτ_nat_ec]
      · intro i _ hne
        by_contra hnot
        exact hne (dite_eq_right hnot)
    rw [hsplit]
    exact hτ_C_sum_le _
  have hτ_nat_summable : Summable τ_nat := summable_of_sum_le hτ_nat_nonneg hτ_nat_sum_le
  have hτ_nat_hasSum : HasSum τ_nat 1 := by
    have hle1 : ∑' i : ℕ, τ_nat i ≤ 1 := Real.tsum_le_of_sum_le hτ_nat_nonneg hτ_nat_sum_le
    have hge1 : 1 ≤ ∑' i : ℕ, τ_nat i := by
      rw [← hτ_C_tsum]
      refine Real.tsum_le_of_sum_le (fun _ ↦ ENNReal.toReal_nonneg) fun u ↦ ?_
      have heq : ∑ c ∈ u, (τ c).toReal = ∑ i ∈ u.image e, τ_nat i := by
        rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ he h)]
        refine Finset.sum_congr rfl fun c _ ↦ (hτ_nat_ec c).symm
      rw [heq]
      exact hτ_nat_summable.sum_le_tsum (u.image e) (fun i _ ↦ hτ_nat_nonneg i)
    rw [← le_antisymm hle1 hge1]
    exact hτ_nat_summable.hasSum
  obtain ⟨N, hprefix_le⟩ := exists_multiStage_expectedQueries_prefix_le C_enum hC_enum_meas
    (hrange ▸ hbdd) (hrange ▸ hd) (hrange ▸ hμ_pos) hτ_nat_nonneg hτ_nat_hasSum
  have hterm_nonneg : ∀ c : C,
      0 ≤ (τ c).toReal * measMultiStageTargetQueries N (4 * d + 1) C_enum μ c.1 := fun c ↦ by
    refine mul_nonneg ENNReal.toReal_nonneg ?_
    rw [measMultiStageTargetQueries_def]
    exact tsum_nonneg fun k ↦ mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ measTruncatedThicketFailProb_nonneg _ _ μ _)
      (measTruncatedThicketQueries_nonneg _ _ μ _)
  have hfin_C_le : ∀ u : Finset C,
      ∑ c ∈ u, (τ c).toReal * measMultiStageTargetQueries N (4 * d + 1) C_enum μ c.1 ≤
        16 * (d : ℝ) + 4 := fun u ↦ by
    have heq :
        ∑ c ∈ u, (τ c).toReal * measMultiStageTargetQueries N (4 * d + 1) C_enum μ c.1 =
          ∑ i ∈ u.image e, τ_nat i * measMultiStageExpectedQueries N (4 * d + 1) C_enum μ i := by
      rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ he h)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hτ_nat_ec, ← hC_enum_ec c, measMultiStageTargetQueries_apply]
    let M : ℕ := (u.image e).sup id + 1
    have hsub : u.image e ⊆ Finset.range M := fun i hi ↦ by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    rw [heq]
    calc
      ∑ i ∈ u.image e, τ_nat i * measMultiStageExpectedQueries N (4 * d + 1) C_enum μ i
        ≤ ∑ i ∈ Finset.range M,
            τ_nat i * measMultiStageExpectedQueries N (4 * d + 1) C_enum μ i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
            mul_nonneg (hτ_nat_nonneg i) (by
              rw [measMultiStageExpectedQueries_def]
              exact tsum_nonneg fun k ↦ mul_nonneg
                (measStageReachProb_nonneg N (4 * d + 1) C_enum μ k i)
                (measTruncatedThicketQueries_nonneg (4 * d + 1) _ μ _))
      _ ≤ 16 * (d : ℝ) + 4 := hprefix_le M
  have hbound1 :
      (∑' c : C, (τ c).toReal * measMultiStageTargetQueries N (4 * d + 1) C_enum μ c.1) ≤
        16 * (d : ℝ) + 4 :=
    Real.tsum_le_of_sum_le hterm_nonneg hfin_C_le
  have hsumm1 : Summable fun c : C ↦
      (τ c).toReal * measMultiStageTargetQueries N (4 * d + 1) C_enum μ c.1 :=
    summable_of_sum_le hterm_nonneg hfin_C_le
  have hbound2 :
      (∑' c : C, (τ c).toReal * (1 + measMultiStageTargetQueries N (4 * d + 1) C_enum μ c.1)) ≤
        16 * (d : ℝ) + 5 := by
    have hsplit :
        (fun c : C ↦
          (τ c).toReal * (1 + measMultiStageTargetQueries N (4 * d + 1) C_enum μ c.1)) =
          fun c : C ↦
            (τ c).toReal +
              (τ c).toReal * measMultiStageTargetQueries N (4 * d + 1) C_enum μ c.1 := by
      ext c; ring
    rw [hsplit, hτ_C_summable.tsum_add hsumm1, hτ_C_tsum]
    linarith
  exact ⟨C_enum, N, hrange, hbound1, hbound2⟩

end Papers.arxiv_2310_04812
