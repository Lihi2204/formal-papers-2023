module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, and Aaditya Ramdas,
"Risk-limiting Financial Audits via Weighted Sampling without Replacement", arXiv:2305.06884 (v1),
https://arxiv.org/abs/2305.06884. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Statistics.Sequential.Ville
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# Financial Audit Populations, Confidence Sequences, RLFA Stopping, and ApproxKelly Betting

This module formalizes the foundational mathematical model and sequential audit framework of
Section 1, Section 2.1, and Appendix A.2 of `arXiv:2305.06884v1`:

- **Financial audit population, transaction weights `π(i)`, and true misstated fraction `m*`**:
  reported monetary values `M : Fin N → ℝ`, per-transaction misstated fractions `f : Fin N → ℝ`
  with `f(i) = |M*(i) - M(i)| / M(i) ∈ [0, 1]`, normalized transaction weights
  `π(i) = M(i) / ∑ j, M(j)`, the weight simplex predicate `IsWeightDist`, the true misstated
  monetary fraction `m* = ∑ i, π(i) f(i) ∈ [0, 1]`, the `AuditPopulation` structure, and a
  concrete 3-transaction benchmark population `benchmarkAuditPop3` with `m* = 16 / 25`.
- **Interval width, finite-horizon stopping times, confidence sequences, and `(ε, δ)`-RLFA**:
  `setWidth` via `Metric.diam`, exact width formulas on `Set.Icc a b` and `Set.Ioo a b`,
  finite-horizon stopping times `IsFiniteHorizonStoppingTime` taking values in `Finset.Icc 1 N`,
  time-uniform confidence sequences `IsAuditConfidenceSeq`, the Ramdas et al. (2020) stopping-time
  equivalence between uniform stopping-time miscoverage and the existential union miscoverage event,
  the audit stopping time `τ(ε, δ) = min {t ≥ 1 : |C_t| ≤ ε}`, and the `(ε, δ)`-risk-limiting
  financial audit guarantee `IsRLFA` for `C_τ`.
- **Ville's inequality for nonnegative supermartingales**: real-measure division and level-`1 / α`
  infinite- and finite-horizon maximal inequalities specialized from
  `PaperLib.Statistics.Sequential.Ville`.
- **One-step growth rate, quadratic lower bound, and `ApproxKelly` betting**:
  the Kelly one-step logarithmic growth rate `D_t(m, λ) = log(1 + λ d_t)`, its quadratic surrogate
  `B_t(m, λ) = λ d_t - λ^2 d_t^2`, the calculus proof of `x - x^2 ≤ log(1 + x)` on `[-1/2, 1/2]`,
  exact unconstrained and box-clamped retrospective maximizers `λ*_n`, and the predictable
  `ApproxKelly` betting strategy `λ_t(m) = c_t A_{t-1} / V_{t-1}`.

## Main declarations

- `misstatedFractionFromTrue`, `totalMonetaryValue`,
  `Papers.arxiv_2305_06884.txWeight`, `Papers.arxiv_2305_06884.IsWeightDist`,
  `Papers.arxiv_2305_06884.trueMisstatedFrac`, `Papers.arxiv_2305_06884.AuditPopulation`,
  `benchmarkAuditPop3`: financial audit population and true misstated monetary
  fraction `m*`.
- `Papers.arxiv_2305_06884.setWidth`, `Papers.arxiv_2305_06884.IsFiniteHorizonStoppingTime`,
  `IsAuditConfidenceSeq`, `firstMiscoverageTime`,
  `Papers.arxiv_2305_06884.forall_stoppingTime_prob_notMem_le_iff_exists_notMem_le`,
  `iSup_stoppingTime_prob_notMem_eq_exists_notMem`: confidence sequences and
  stopping-time equivalence.
- `Papers.arxiv_2305_06884.IsRLFA`, `Papers.arxiv_2305_06884.auditStoppingTime`,
  `isRLFA_stopped_of_isAuditConfidenceSeq`: `(ε, δ)`-risk-limiting financial
  audit procedure via confidence sequences.
- `Papers.arxiv_2305_06884.ville_inequality`, `Papers.arxiv_2305_06884.ville_inequality_div`,
  `Papers.arxiv_2305_06884.ville_inequality_of_integral_le_one`,
  `Papers.arxiv_2305_06884.ville_inequality_Icc`,
  `Papers.arxiv_2305_06884.counterexample_fact_ville`: Ville's maximal inequality and
  threshold-`1 / α` counterexample.
- `Papers.arxiv_2305_06884.oneStepGrowthRate`, `Papers.arxiv_2305_06884.quadGrowthBound`,
  `Papers.arxiv_2305_06884.sub_sq_le_log_one_add`,
  `Papers.arxiv_2305_06884.quadGrowthBound_le_oneStepGrowthRate`,
  `Papers.arxiv_2305_06884.unconstrainedKellyBet`, `Papers.arxiv_2305_06884.clampedKellyBet`,
  `quad_obj_le_at_clampedKellyBet`, `approxKellyRatio`,
  `approxKellyBet`: Kelly logarithmic growth rate, quadratic lower bound, and
  `ApproxKelly` betting strategy.

## Source correspondence

From `tex/main_arxiv.tex` and
`tex/appendix.tex`:

- Section 1 (`Problem setup and notation`, lines 58–69): `misstatedFractionFromTrue`,
  `misstatedFractionFromTrue_mem_Icc`, `totalMonetaryValue`, `txWeight`, `sum_txWeight_eq_one`,
  `IsWeightDist`, `isWeightDist_txWeight`, `trueMisstatedFrac`, `trueMisstatedFrac_mem_Icc`,
  `AuditPopulation`, `AuditPopulation.weight`, `AuditPopulation.mStar`,
  `AuditPopulation.mStar_mem_Icc`, `benchmarkAuditPop3`, `benchmarkAuditPop3_mStar`.
- `\label{eq:conf-seq}` (Section 1, lines 110–115): `IsFiniteHorizonStoppingTime`,
  `IsAuditConfidenceSeq`, `firstMiscoverageTime`,
  `isFiniteHorizonStoppingTime_firstMiscoverageTime`, `stopped_firstMiscoverageTime_notMem_iff`,
  `forall_stoppingTime_prob_notMem_le_iff_exists_notMem_le`,
  `iSup_stoppingTime_prob_notMem_eq_exists_notMem`.
- `\label{eq:TauDef}` (Section 1, lines 107–124): `setWidth`, `setWidth_Icc`, `setWidth_Ioo`,
  `IsRLFA`, `auditStoppingTime`, `isFiniteHorizonStoppingTime_auditStoppingTime`,
  `setWidth_stopped_auditStoppingTime_le`, `lt_setWidth_of_lt_auditStoppingTime`,
  `isRLFA_stopped_of_isAuditConfidenceSeq`.
- `\label{fact:ville}` (Appendix A.2, lines 28–34): `ville_inequality`, `ville_inequality_div`,
  `ville_inequality_of_integral_le_one`, `ville_inequality_Icc`, `counterexample_fact_ville`.
- `\label{sec:powerful-bet-strat}`,
  `\label{eq:approx-kelly}` (Section 2.1, lines 266–297): `oneStepGrowthRate`, `quadGrowthBound`,
  `sub_sq_le_log_one_add`, `quadGrowthBound_le_oneStepGrowthRate`, `sum_quadGrowthBound_eq`,
  `unconstrainedKellyBet`, `clampedKellyBet`, `quad_obj_le_at_unconstrainedKellyBet`,
  `unconstrainedKellyBet_obj_eq`, `clampedKellyBet_mem_Icc`, `quad_obj_le_at_clampedKellyBet`,
  `approxKellyRatio`, `approxKellyBet`, `one_add_approxKellyBet_mul_pos` (noting that line 59
  prints lowercase `n` for population size `N` in `∑_{i=1}^n π(i) = 1`, and line 286 writes
  `λ*_n ∝ A_n / V_n` where the exact unconstrained quadratic maximizer over `ℝ` is
  `A_n / (2 V_n)` in `unconstrainedKellyBet`, with the factor `1 / 2` absorbed into `c_t`).

## Formalization Notes

- In Appendix A.2 (`\label{fact:ville}`, line 32), the display writes
  `P(∃ t ≥ 0 : M_t ≥ 1 / α) ≤ E[M_0] / α`, which mixes the threshold-`1 / α` event
  (`≤ α * E[M_0]`, formalized in `ville_inequality`) with the threshold-`α` right-hand side
  (`P(∃ t ≥ 0 : M_t ≥ α) ≤ E[M_0] / α`, formalized in `ville_inequality_div`), and is refuted at
  `α = 2` on the constant unit supermartingale in `counterexample_fact_ville`. For test
  supermartingales with `E[M_0] ≤ 1`, the threshold-`1 / α` bound yields `≤ α`
  (`ville_inequality_of_integral_le_one`, `ville_inequality_Icc`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_06884

noncomputable section

/-! ### 1. Financial audit population, transaction weights, and true misstated fraction -/

/-- For a population of `N` transactions with reported monetary values `M` and true monetary
values `M_star`, the misstated fraction of transaction `i` is `|M_star i - M i| / M i`. -/
def misstatedFractionFromTrue {N : ℕ} (M M_star : Fin N → ℝ) (i : Fin N) : ℝ :=
  |M_star i - M i| / M i

/-- Definitional equality for `misstatedFractionFromTrue`. -/
@[grind =]
lemma misstatedFractionFromTrue_def {N : ℕ} (M M_star : Fin N → ℝ) (i : Fin N) :
    misstatedFractionFromTrue M M_star i = |M_star i - M i| / M i :=
  rfl

/-- When the reported value `M i` is positive, `misstatedFractionFromTrue M M_star i` is
nonnegative. -/
theorem misstatedFractionFromTrue_nonneg {N : ℕ} {M M_star : Fin N → ℝ} {i : Fin N}
    (hM : 0 < M i) :
    0 ≤ misstatedFractionFromTrue M M_star i :=
  div_nonneg (abs_nonneg _) hM.le

/-- When `0 < M i` and `M_star i ∈ Set.Icc 0 (2 * M i)`, the misstated fraction
`misstatedFractionFromTrue M M_star i` is at most `1`. -/
theorem misstatedFractionFromTrue_le_one {N : ℕ} {M M_star : Fin N → ℝ} {i : Fin N}
    (hM : 0 < M i) (hMs : M_star i ∈ Set.Icc 0 (2 * M i)) :
    misstatedFractionFromTrue M M_star i ≤ 1 := by
  rw [misstatedFractionFromTrue_def, div_le_one hM, abs_le]
  exact ⟨by linarith [hMs.1], by linarith [hMs.2]⟩

/-- When `0 < M i` and `M_star i ∈ Set.Icc 0 (2 * M i)`, the misstated fraction
`misstatedFractionFromTrue M M_star i` lies in `Set.Icc 0 1`. -/
theorem misstatedFractionFromTrue_mem_Icc {N : ℕ} {M M_star : Fin N → ℝ} {i : Fin N}
    (hM : 0 < M i) (hMs : M_star i ∈ Set.Icc 0 (2 * M i)) :
    misstatedFractionFromTrue M M_star i ∈ Set.Icc 0 1 :=
  ⟨misstatedFractionFromTrue_nonneg hM, misstatedFractionFromTrue_le_one hM hMs⟩

/-- The total reported monetary value `∑ i : Fin N, M i` across all `N` transactions. -/
def totalMonetaryValue {N : ℕ} (M : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, M i

/-- Definitional equality for `totalMonetaryValue`. -/
@[grind =]
lemma totalMonetaryValue_def {N : ℕ} (M : Fin N → ℝ) :
    totalMonetaryValue M = ∑ i : Fin N, M i :=
  rfl

/-- For a nonempty population of `N` transactions with strictly positive reported values `M i > 0`,
the total monetary value `totalMonetaryValue M` is strictly positive. -/
theorem totalMonetaryValue_pos {N : ℕ} [NeZero N] {M : Fin N → ℝ} (hM : ∀ i, 0 < M i) :
    0 < totalMonetaryValue M :=
  Finset.sum_pos (fun i _ ↦ hM i) Finset.univ_nonempty

/-- The normalized monetary weight `π(i) = M(i) / ∑ j, M(j)` of transaction `i`. -/
def txWeight {N : ℕ} (M : Fin N → ℝ) (i : Fin N) : ℝ :=
  M i / totalMonetaryValue M

/-- Definitional equality for `txWeight`. -/
@[grind =]
lemma txWeight_def {N : ℕ} (M : Fin N → ℝ) (i : Fin N) :
    txWeight M i = M i / totalMonetaryValue M :=
  rfl

/-- Each transaction weight `txWeight M i` is strictly positive when all reported values are
strictly positive. -/
theorem txWeight_pos {N : ℕ} [NeZero N] {M : Fin N → ℝ} (hM : ∀ i, 0 < M i) (i : Fin N) :
    0 < txWeight M i :=
  div_pos (hM i) (totalMonetaryValue_pos hM)

/-- Each transaction weight `txWeight M i` is nonnegative when all reported values are strictly
positive. -/
theorem txWeight_nonneg {N : ℕ} [NeZero N] {M : Fin N → ℝ} (hM : ∀ i, 0 < M i) (i : Fin N) :
    0 ≤ txWeight M i :=
  (txWeight_pos hM i).le

/-- Each transaction weight `txWeight M i` is at most `1` when all reported values are strictly
positive. -/
theorem txWeight_le_one {N : ℕ} [NeZero N] {M : Fin N → ℝ} (hM : ∀ i, 0 < M i) (i : Fin N) :
    txWeight M i ≤ 1 := by
  rw [txWeight_def, div_le_one (totalMonetaryValue_pos hM), totalMonetaryValue_def]
  exact Finset.single_le_sum (fun j _ ↦ (hM j).le) (Finset.mem_univ i)

/-- The normalized transaction weights `txWeight M` sum to `1` across all `i : Fin N`. -/
theorem sum_txWeight_eq_one {N : ℕ} [NeZero N] {M : Fin N → ℝ} (hM : ∀ i, 0 < M i) :
    ∑ i : Fin N, txWeight M i = 1 := by
  simp_rw [txWeight_def, ← Finset.sum_div, ← totalMonetaryValue_def]
  exact div_self (totalMonetaryValue_pos hM).ne'

/-- A vector `π : Fin N → ℝ` is a weight distribution on `Fin N` if its entries are nonnegative
and sum to `1`. -/
def IsWeightDist {N : ℕ} (π : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ ∑ i : Fin N, π i = 1

/-- Definitional equality for `IsWeightDist`. -/
lemma isWeightDist_def {N : ℕ} (π : Fin N → ℝ) :
    IsWeightDist π = ((∀ i, 0 ≤ π i) ∧ ∑ i : Fin N, π i = 1) :=
  rfl

@[simp, grind =]
lemma isWeightDist_iff {N : ℕ} (π : Fin N → ℝ) :
    IsWeightDist π ↔ (∀ i, 0 ≤ π i) ∧ ∑ i : Fin N, π i = 1 :=
  Iff.rfl

/-- Every coordinate of a weight distribution `π` is nonnegative. -/
theorem IsWeightDist.nonneg {N : ℕ} {π : Fin N → ℝ} (hπ : IsWeightDist π) (i : Fin N) :
    0 ≤ π i :=
  hπ.1 i

/-- The coordinates of a weight distribution `π` sum to `1`. -/
theorem IsWeightDist.sum_eq_one {N : ℕ} {π : Fin N → ℝ} (hπ : IsWeightDist π) :
    ∑ i : Fin N, π i = 1 :=
  hπ.2

/-- Every coordinate of a weight distribution `π` is at most `1`. -/
theorem IsWeightDist.le_one {N : ℕ} {π : Fin N → ℝ} (hπ : IsWeightDist π) (i : Fin N) :
    π i ≤ 1 := by
  calc π i ≤ ∑ j : Fin N, π j := Finset.single_le_sum (fun j _ ↦ hπ.1 j) (Finset.mem_univ i)
    _ = 1 := hπ.2

/-- For strictly positive reported transaction values `M`, `txWeight M` forms a weight distribution
on `Fin N`. -/
theorem isWeightDist_txWeight {N : ℕ} [NeZero N] {M : Fin N → ℝ} (hM : ∀ i, 0 < M i) :
    IsWeightDist (txWeight M) :=
  ⟨txWeight_nonneg hM, sum_txWeight_eq_one hM⟩

/-- The true misstated monetary fraction `m* = ∑ i : Fin N, π i * f i` of a population with
transaction weights `π` and per-transaction misstated fractions `f`. -/
def trueMisstatedFrac {N : ℕ} (π f : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, π i * f i

/-- Definitional equality for `trueMisstatedFrac`. -/
@[grind =]
lemma trueMisstatedFrac_def {N : ℕ} (π f : Fin N → ℝ) :
    trueMisstatedFrac π f = ∑ i : Fin N, π i * f i :=
  rfl

@[simp, grind =]
lemma trueMisstatedFrac_zero_right {N : ℕ} (π : Fin N → ℝ) :
    trueMisstatedFrac π 0 = 0 := by
  simp [trueMisstatedFrac]

@[simp, grind =]
lemma trueMisstatedFrac_zero_left {N : ℕ} (f : Fin N → ℝ) :
    trueMisstatedFrac 0 f = 0 := by
  simp [trueMisstatedFrac]

/-- When `π` and `f` are entrywise nonnegative, `trueMisstatedFrac π f` is nonnegative. -/
theorem trueMisstatedFrac_nonneg {N : ℕ} {π f : Fin N → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ trueMisstatedFrac π f :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ i) (hf i)

/-- For a weight distribution `π` and misstated fractions `f i ∈ Set.Icc 0 1`, the true misstated
monetary fraction `trueMisstatedFrac π f` is at most `1`. -/
theorem trueMisstatedFrac_le_one {N : ℕ} {π f : Fin N → ℝ}
    (hπ : IsWeightDist π) (hf : ∀ i, f i ∈ Set.Icc 0 1) :
    trueMisstatedFrac π f ≤ 1 := by
  calc trueMisstatedFrac π f = ∑ i : Fin N, π i * f i := rfl
    _ ≤ ∑ i : Fin N, π i * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hf i).2 (hπ.nonneg i)
    _ = 1 := by simp [hπ.sum_eq_one]

/-- For a weight distribution `π` and misstated fractions `f i ∈ Set.Icc 0 1`, the true misstated
monetary fraction `trueMisstatedFrac π f` lies in `Set.Icc 0 1`. -/
theorem trueMisstatedFrac_mem_Icc {N : ℕ} {π f : Fin N → ℝ}
    (hπ : IsWeightDist π) (hf : ∀ i, f i ∈ Set.Icc 0 1) :
    trueMisstatedFrac π f ∈ Set.Icc 0 1 :=
  ⟨trueMisstatedFrac_nonneg hπ.nonneg (fun i ↦ (hf i).1), trueMisstatedFrac_le_one hπ hf⟩

/-- For a weight distribution `π` and a constant misstated fraction `c`, `trueMisstatedFrac π`
evaluates to `c`. -/
theorem trueMisstatedFrac_const {N : ℕ} {π : Fin N → ℝ} (hπ : IsWeightDist π) (c : ℝ) :
    trueMisstatedFrac π (fun _ ↦ c) = c := by
  rw [trueMisstatedFrac_def, ← Finset.sum_mul, hπ.sum_eq_one, one_mul]

/-- A financial audit population of `N` transactions with positive reported monetary values `M`
and per-transaction misstated fractions `f` in `[0, 1]`. -/
@[ext]
structure AuditPopulation (N : ℕ) where
  /-- Reported monetary value `M(i)` of transaction `i`. -/
  M : Fin N → ℝ
  /-- Unknown misstated monetary fraction `f(i) ∈ [0, 1]` of transaction `i`. -/
  f : Fin N → ℝ
  /-- Every reported monetary value `M(i)` is strictly positive. -/
  m_pos : ∀ i, 0 < M i
  /-- Every per-transaction misstated fraction `f(i)` lies in `[0, 1]`. -/
  f_mem : ∀ i, f i ∈ Set.Icc 0 1

/-- The normalized monetary weight vector `π = txWeight pop.M` of an `AuditPopulation`. -/
def AuditPopulation.weight {N : ℕ} (pop : AuditPopulation N) : Fin N → ℝ :=
  txWeight pop.M

/-- Definitional equality for `AuditPopulation.weight`. -/
@[grind =]
lemma AuditPopulation.weight_def {N : ℕ} (pop : AuditPopulation N) :
    pop.weight = txWeight pop.M :=
  rfl

/-- For a nonempty `AuditPopulation`, `pop.weight` is a valid weight distribution on `Fin N`. -/
theorem AuditPopulation.isWeightDist {N : ℕ} [NeZero N] (pop : AuditPopulation N) :
    IsWeightDist pop.weight :=
  isWeightDist_txWeight pop.m_pos

/-- The true misstated monetary fraction `m* = ∑ i, π(i) f(i)` of an `AuditPopulation`. -/
def AuditPopulation.mStar {N : ℕ} (pop : AuditPopulation N) : ℝ :=
  trueMisstatedFrac pop.weight pop.f

/-- Definitional equality for `AuditPopulation.mStar`. -/
@[grind =]
lemma AuditPopulation.mStar_def {N : ℕ} (pop : AuditPopulation N) :
    pop.mStar = trueMisstatedFrac pop.weight pop.f :=
  rfl

/-- For a nonempty `AuditPopulation`, the true misstated monetary fraction `pop.mStar` lies in
`Set.Icc 0 1`. -/
theorem AuditPopulation.mStar_mem_Icc {N : ℕ} [NeZero N] (pop : AuditPopulation N) :
    pop.mStar ∈ Set.Icc 0 1 :=
  trueMisstatedFrac_mem_Icc pop.isWeightDist pop.f_mem

/-- Concrete 3-transaction benchmark financial audit population with reported monetary values
`M = ![100, 300, 600]` and per-transaction misstated fractions `f = ![1/10, 1/2, 4/5]`. -/
def benchmarkAuditPop3 : AuditPopulation 3 where
  M := ![100, 300, 600]
  f := ![1 / 10, 1 / 2, 4 / 5]
  m_pos i := by fin_cases i <;> norm_num
  f_mem i := by fin_cases i <;> simp <;> norm_num

/-- The true misstated monetary fraction `m*` of `benchmarkAuditPop3` is `16 / 25`. -/
@[simp, grind =]
theorem benchmarkAuditPop3_mStar :
    benchmarkAuditPop3.mStar = 16 / 25 := by
  simp [AuditPopulation.mStar, AuditPopulation.weight, trueMisstatedFrac, txWeight,
    totalMonetaryValue, benchmarkAuditPop3, Fin.sum_univ_three]
  norm_num

/-! ### 2. Interval width, stopping times, confidence sequences, and `(ε, δ)`-RLFA -/

/-- The width `|S|` of a confidence set `S : Set ℝ`, defined as its metric diameter
`Metric.diam S`. -/
def setWidth (S : Set ℝ) : ℝ :=
  Metric.diam S

/-- Definitional equality for `setWidth`. -/
@[grind =]
lemma setWidth_def (S : Set ℝ) :
    setWidth S = Metric.diam S :=
  rfl

@[simp, grind =]
lemma setWidth_empty :
    setWidth ∅ = 0 :=
  Metric.diam_empty

@[simp, grind =]
lemma setWidth_singleton (x : ℝ) :
    setWidth {x} = 0 :=
  Metric.diam_singleton

/-- The width `setWidth S` of any subset `S : Set ℝ` is nonnegative. -/
theorem setWidth_nonneg (S : Set ℝ) :
    0 ≤ setWidth S :=
  Metric.diam_nonneg

/-- For `a ≤ b`, the width of the closed interval `Set.Icc a b` is `b - a`. -/
theorem setWidth_Icc {a b : ℝ} (hab : a ≤ b) :
    setWidth (Set.Icc a b) = b - a := by
  rw [setWidth_def]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hab) fun x hx y hy ↦ ?_
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    calc b - a = |a - b| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      _ = dist a b := (Real.dist_eq a b).symm
      _ ≤ Metric.diam (Set.Icc a b) :=
          Metric.dist_le_diam_of_mem (Metric.isBounded_Icc a b) ha hb

/-- For `a ≤ b`, the width of the open interval `Set.Ioo a b` is `b - a`. -/
theorem setWidth_Ioo {a b : ℝ} (hab : a ≤ b) :
    setWidth (Set.Ioo a b) = b - a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · rw [setWidth_def, ← Metric.diam_closure, closure_Ioo hlt.ne, ← setWidth_def, setWidth_Icc hab]

/-- Monotonicity of `setWidth` on subsets of a bounded closed interval `Set.Icc a b`: if `S ⊆ T`
and `T ⊆ Set.Icc a b`, then `setWidth S ≤ setWidth T` and (when `a ≤ b`) `setWidth S ≤ b - a`. -/
theorem setWidth_mono_of_subset_Icc {S T : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hST : S ⊆ T) (hT : T ⊆ Set.Icc a b) :
    setWidth S ≤ setWidth T ∧ setWidth S ≤ b - a := by
  have hmono : setWidth S ≤ setWidth T :=
    Metric.diam_mono hST ((Metric.isBounded_Icc a b).subset hT)
  have hTle : setWidth T ≤ b - a :=
    (Metric.diam_mono hT (Metric.isBounded_Icc a b)).trans_eq (setWidth_Icc hab)
  exact ⟨hmono, hmono.trans hTle⟩

/-- A random time `T : Ω → ℕ` is a finite-horizon stopping time on `Finset.Icc 1 N` with respect
to a discrete filtration `ℱ : Filtration ℕ mΩ` if `{ω | T ω ≤ t}` is `ℱ t`-measurable for every
`t : ℕ` and `T ω ∈ Finset.Icc 1 N` for every `ω : Ω`. -/
def IsFiniteHorizonStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (N : ℕ) (T : Ω → ℕ) : Prop :=
  (∀ t, MeasurableSet[ℱ t] {ω | T ω ≤ t}) ∧ ∀ ω, T ω ∈ Finset.Icc 1 N

/-- Definitional equality for `IsFiniteHorizonStoppingTime`. -/
lemma isFiniteHorizonStoppingTime_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (N : ℕ) (T : Ω → ℕ) :
    IsFiniteHorizonStoppingTime ℱ N T =
      ((∀ t, MeasurableSet[ℱ t] {ω | T ω ≤ t}) ∧ ∀ ω, T ω ∈ Finset.Icc 1 N) :=
  rfl

@[simp, grind =]
lemma isFiniteHorizonStoppingTime_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (N : ℕ) (T : Ω → ℕ) :
    IsFiniteHorizonStoppingTime ℱ N T ↔
      (∀ t, MeasurableSet[ℱ t] {ω | T ω ≤ t}) ∧ ∀ ω, T ω ∈ Finset.Icc 1 N :=
  Iff.rfl

section StoppingTimes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {N : ℕ} {T : Ω → ℕ}

/-- A finite-horizon stopping time `T` has `ℱ t`-measurable level sets `{ω | T ω ≤ t}`. -/
theorem IsFiniteHorizonStoppingTime.measurableSet_le
    (hT : IsFiniteHorizonStoppingTime ℱ N T) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | T ω ≤ t} :=
  hT.1 t

/-- A finite-horizon stopping time `T` takes values in `Finset.Icc 1 N`. -/
theorem IsFiniteHorizonStoppingTime.mem_Icc
    (hT : IsFiniteHorizonStoppingTime ℱ N T) (ω : Ω) :
    T ω ∈ Finset.Icc 1 N :=
  hT.2 ω

/-- Coercing a finite-horizon stopping time `T : Ω → ℕ` to `WithTop ℕ` yields an `IsStoppingTime`.
-/
theorem IsFiniteHorizonStoppingTime.isStoppingTime_coe
    (hT : IsFiniteHorizonStoppingTime ℱ N T) :
    IsStoppingTime ℱ (fun ω ↦ (T ω : WithTop ℕ)) := by
  intro t
  have hset : {ω | (T ω : WithTop ℕ) ≤ (t : WithTop ℕ)} = {ω | T ω ≤ t} := by
    ext ω
    exact WithTop.coe_le_coe
  change MeasurableSet[ℱ t] {ω | (T ω : WithTop ℕ) ≤ (t : WithTop ℕ)}
  rw [hset]
  exact hT.1 t

/-- A finite-horizon stopping time `T` has `ℱ t`-measurable point events `{ω | T ω = t}`. -/
theorem IsFiniteHorizonStoppingTime.measurableSet_eq
    (hT : IsFiniteHorizonStoppingTime ℱ N T) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | T ω = t} := by
  have hset : {ω | T ω = t} = {ω | (T ω : WithTop ℕ) = (t : WithTop ℕ)} := by
    ext ω
    exact WithTop.coe_inj.symm
  rw [hset]
  exact hT.isStoppingTime_coe.measurableSet_eq t

/-- Every constant time `t₀ ∈ Finset.Icc 1 N` is a finite-horizon stopping time. -/
theorem isFiniteHorizonStoppingTime_const {t₀ : ℕ} (ht₀ : t₀ ∈ Finset.Icc 1 N) :
    IsFiniteHorizonStoppingTime ℱ N (fun _ ↦ t₀) :=
  ⟨fun t ↦ by by_cases h : t₀ ≤ t <;> simp [h], fun _ ↦ ht₀⟩

private lemma isFiniteHorizonStoppingTime_natFind_or_horizon
    (hN : 1 ≤ N) {Q : ℕ → Ω → Prop} {τ : Ω → ℕ}
    (hτ : ∀ ω, τ ω = by classical exact if h : ∃ t ∈ Finset.Icc 1 N, Q t ω then Nat.find h else N)
    (hQ : ∀ t ∈ Finset.Icc 1 N, MeasurableSet[ℱ t] {ω | Q t ω}) :
    IsFiniteHorizonStoppingTime ℱ N τ := by
  classical
  have hmem (ω : Ω) : τ ω ∈ Finset.Icc 1 N := by
    rw [hτ ω]
    split_ifs with h
    · exact (Nat.find_spec h).1
    · exact Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  refine ⟨fun t ↦ ?_, hmem⟩
  by_cases ht : N ≤ t
  · have huniv : {ω | τ ω ≤ t} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ (Finset.mem_Icc.mp (hmem ω)).2.trans ht
    rw [huniv]
    exact MeasurableSet.univ
  · push Not at ht
    have hset : {ω | τ ω ≤ t} = ⋃ s ∈ Finset.Icc 1 t, {ω | Q s ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop, hτ ω]
      split_ifs with h
      · rw [Nat.find_le_iff]
        refine ⟨fun ⟨s, hst, hsN, hQs⟩ ↦
            ⟨s, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hsN).1, hst⟩, hQs⟩,
          fun ⟨s, hs, hQs⟩ ↦ ?_⟩
        rcases Finset.mem_Icc.mp hs with ⟨hs1, hst⟩
        exact ⟨s, hst, Finset.mem_Icc.mpr ⟨hs1, hst.trans ht.le⟩, hQs⟩
      · refine ⟨fun hle ↦ (ht.not_ge hle).elim, fun ⟨s, hs, hQs⟩ ↦ ?_⟩
        rcases Finset.mem_Icc.mp hs with ⟨hs1, hst⟩
        exact (h ⟨s, Finset.mem_Icc.mpr ⟨hs1, hst.trans ht.le⟩, hQs⟩).elim
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun s hs ↦ ?_
    rcases Finset.mem_Icc.mp hs with ⟨hs1, hst⟩
    exact ℱ.mono hst _ (hQ s (Finset.mem_Icc.mpr ⟨hs1, hst.trans ht.le⟩))

end StoppingTimes

/-- A sequence of random sets `C : ℕ → Ω → Set ℝ` is a `(1 - δ)`-confidence sequence for
`m_star : ℝ` over horizon `1 ≤ t ≤ N` with respect to `(ℱ, P)` if each coverage event
`{ω | m_star ∈ C t ω}` is `ℱ t`-measurable and the time-uniform miscoverage probability
`P.real {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω}` is at most `δ`. -/
def IsAuditConfidenceSeq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (N : ℕ) (C : ℕ → Ω → Set ℝ) (m_star δ : ℝ) : Prop :=
  (∀ t ∈ Finset.Icc 1 N, MeasurableSet[ℱ t] {ω | m_star ∈ C t ω}) ∧
    P.real {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} ≤ δ

/-- Definitional equality for `IsAuditConfidenceSeq`. -/
lemma isAuditConfidenceSeq_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (N : ℕ) (C : ℕ → Ω → Set ℝ) (m_star δ : ℝ) :
    IsAuditConfidenceSeq ℱ P N C m_star δ =
      ((∀ t ∈ Finset.Icc 1 N, MeasurableSet[ℱ t] {ω | m_star ∈ C t ω}) ∧
        P.real {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} ≤ δ) :=
  rfl

@[simp, grind =]
lemma isAuditConfidenceSeq_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (N : ℕ) (C : ℕ → Ω → Set ℝ) (m_star δ : ℝ) :
    IsAuditConfidenceSeq ℱ P N C m_star δ ↔
      (∀ t ∈ Finset.Icc 1 N, MeasurableSet[ℱ t] {ω | m_star ∈ C t ω}) ∧
        P.real {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} ≤ δ :=
  Iff.rfl

section ConfidenceSeqEquivalence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  {N : ℕ} {C : ℕ → Ω → Set ℝ} {m_star δ : ℝ}

/-- Every coverage event `{ω | m_star ∈ C t ω}` of an `IsAuditConfidenceSeq` is `ℱ t`-measurable
for `t ∈ Finset.Icc 1 N`. -/
theorem IsAuditConfidenceSeq.measurableSet_mem
    (hCS : IsAuditConfidenceSeq ℱ P N C m_star δ) {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    MeasurableSet[ℱ t] {ω | m_star ∈ C t ω} :=
  hCS.1 t ht

/-- Every miscoverage event `{ω | m_star ∉ C t ω}` of an `IsAuditConfidenceSeq` is
`ℱ t`-measurable for `t ∈ Finset.Icc 1 N`. -/
theorem IsAuditConfidenceSeq.measurableSet_notMem
    (hCS : IsAuditConfidenceSeq ℱ P N C m_star δ) {t : ℕ} (ht : t ∈ Finset.Icc 1 N) :
    MeasurableSet[ℱ t] {ω | m_star ∉ C t ω} :=
  (hCS.measurableSet_mem ht).compl

/-- The time-uniform miscoverage probability of an `IsAuditConfidenceSeq` is at most `δ`. -/
theorem IsAuditConfidenceSeq.measureReal_exists_notMem_le
    (hCS : IsAuditConfidenceSeq ℱ P N C m_star δ) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} ≤ δ :=
  hCS.2

/-- The first miscoverage time in `Finset.Icc 1 N`: the smallest `t ∈ Finset.Icc 1 N` such that
`m_star ∉ C t ω`, or `N` if `m_star ∈ C t ω` for all `t ∈ Finset.Icc 1 N`. -/
def firstMiscoverageTime (N : ℕ) (C : ℕ → Ω → Set ℝ) (m_star : ℝ) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω then Nat.find h else N

/-- When `1 ≤ N` and each coverage event `{ω | m_star ∈ C t ω}` is `ℱ t`-measurable,
`firstMiscoverageTime N C m_star` is a finite-horizon stopping time. -/
theorem isFiniteHorizonStoppingTime_firstMiscoverageTime (hN : 1 ≤ N)
    (hC : ∀ t ∈ Finset.Icc 1 N, MeasurableSet[ℱ t] {ω | m_star ∈ C t ω}) :
    IsFiniteHorizonStoppingTime ℱ N (firstMiscoverageTime N C m_star) :=
  isFiniteHorizonStoppingTime_natFind_or_horizon (Q := fun t ω ↦ m_star ∉ C t ω) hN
    (fun ω ↦ by classical dsimp only [firstMiscoverageTime]; split_ifs <;> congr!)
    fun t ht ↦ (hC t ht).compl

/-- At `firstMiscoverageTime N C m_star ω`, miscoverage occurs if and only if miscoverage occurs
at some time `t ∈ Finset.Icc 1 N`. -/
theorem stopped_firstMiscoverageTime_notMem_iff (hN : 1 ≤ N) (ω : Ω) :
    m_star ∉ C (firstMiscoverageTime N C m_star ω) ω ↔
      ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω := by
  classical
  refine ⟨fun hnot ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨firstMiscoverageTime N C m_star ω, ?_, hnot⟩
    dsimp only [firstMiscoverageTime]
    split_ifs with hex
    · exact (Nat.find_spec hex).1
    · exact Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  · dsimp only [firstMiscoverageTime]
    split_ifs
    exact (Nat.find_spec h).2

/-- **Stopping-time equivalence for confidence sequences**: for `1 ≤ N` and adapted coverage
events, controlling the miscoverage probability `P.real {ω | m_star ∉ C (T ω) ω} ≤ δ` at all
finite-horizon stopping times `T` is equivalent to controlling the time-uniform miscoverage
probability `P.real {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} ≤ δ`. -/
theorem forall_stoppingTime_prob_notMem_le_iff_exists_notMem_le [IsFiniteMeasure P] (hN : 1 ≤ N)
    (hC : ∀ t ∈ Finset.Icc 1 N, MeasurableSet[ℱ t] {ω | m_star ∈ C t ω}) :
    (∀ T : Ω → ℕ, IsFiniteHorizonStoppingTime ℱ N T →
      P.real {ω | m_star ∉ C (T ω) ω} ≤ δ) ↔
      P.real {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} ≤ δ := by
  refine ⟨fun hall ↦ ?_, fun hex T hT ↦ ?_⟩
  · have hT₀ := hall (firstMiscoverageTime N C m_star)
      (isFiniteHorizonStoppingTime_firstMiscoverageTime hN hC)
    have hset : {ω | m_star ∉ C (firstMiscoverageTime N C m_star ω) ω} =
        {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} :=
      Set.ext fun ω ↦ stopped_firstMiscoverageTime_notMem_iff hN ω
    rwa [hset] at hT₀
  · have hsub : {ω | m_star ∉ C (T ω) ω} ⊆ {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} :=
      fun ω hω ↦ ⟨T ω, hT.mem_Icc ω, hω⟩
    exact (measureReal_mono hsub).trans hex

/-- **Supremum stopping-time identity for confidence sequences**: for `1 ≤ N` and adapted coverage
events, the supremum of `P.real {ω | m_star ∉ C (T ω) ω}` over all finite-horizon stopping times
`T` equals the time-uniform miscoverage probability
`P.real {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω}`. -/
theorem iSup_stoppingTime_prob_notMem_eq_exists_notMem [IsFiniteMeasure P] (hN : 1 ≤ N)
    (hC : ∀ t ∈ Finset.Icc 1 N, MeasurableSet[ℱ t] {ω | m_star ∈ C t ω}) :
    (⨆ T : {T : Ω → ℕ // IsFiniteHorizonStoppingTime ℱ N T},
      P.real {ω | m_star ∉ C (T.1 ω) ω}) =
      P.real {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} := by
  let T₀ : {T : Ω → ℕ // IsFiniteHorizonStoppingTime ℱ N T} :=
    ⟨firstMiscoverageTime N C m_star, isFiniteHorizonStoppingTime_firstMiscoverageTime hN hC⟩
  have hne : Nonempty {T : Ω → ℕ // IsFiniteHorizonStoppingTime ℱ N T} := ⟨T₀⟩
  have hle (T : {T : Ω → ℕ // IsFiniteHorizonStoppingTime ℱ N T}) :
      P.real {ω | m_star ∉ C (T.1 ω) ω} ≤
        P.real {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} := by
    have hsub : {ω | m_star ∉ C (T.1 ω) ω} ⊆ {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} :=
      fun ω hω ↦ ⟨T.1 ω, T.2.mem_Icc ω, hω⟩
    exact measureReal_mono hsub
  have hT₀_eq : P.real {ω | m_star ∉ C (T₀.1 ω) ω} =
      P.real {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} := by
    congr 1
    exact Set.ext fun ω ↦ stopped_firstMiscoverageTime_notMem_iff hN ω
  refine le_antisymm (ciSup_le hle) ?_
  rw [← hT₀_eq]
  exact le_ciSup ⟨P.real {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω},
    Set.forall_mem_range.mpr hle⟩ T₀

end ConfidenceSeqEquivalence

/-- A random confidence set `C : Ω → Set ℝ` is an `(ε, δ)`-risk-limiting financial audit
(`(ε, δ)`-RLFA) for `m_star : ℝ` under `P` if `setWidth (C ω) ≤ ε` for every outcome `ω` and
`P.real {ω | m_star ∉ C ω} ≤ δ`. -/
def IsRLFA {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (C : Ω → Set ℝ) (m_star ε δ : ℝ) : Prop :=
  (∀ ω, setWidth (C ω) ≤ ε) ∧ P.real {ω | m_star ∉ C ω} ≤ δ

/-- Definitional equality for `IsRLFA`. -/
lemma isRLFA_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (C : Ω → Set ℝ) (m_star ε δ : ℝ) :
    IsRLFA P C m_star ε δ = ((∀ ω, setWidth (C ω) ≤ ε) ∧ P.real {ω | m_star ∉ C ω} ≤ δ) :=
  rfl

@[simp, grind =]
lemma isRLFA_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (C : Ω → Set ℝ) (m_star ε δ : ℝ) :
    IsRLFA P C m_star ε δ ↔ (∀ ω, setWidth (C ω) ≤ ε) ∧ P.real {ω | m_star ∉ C ω} ≤ δ :=
  Iff.rfl

/-- The audit stopping time `τ = min {t ∈ [1, N] : |C_t| ≤ ε}` (defaulting to `N` if no `t ≤ N`
satisfies `setWidth (C t ω) ≤ ε`). -/
def auditStoppingTime {Ω : Type*} (N : ℕ) (C : ℕ → Ω → Set ℝ) (ε : ℝ) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ t ∈ Finset.Icc 1 N, setWidth (C t ω) ≤ ε then Nat.find h else N

section AuditStopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  {N : ℕ} {C : ℕ → Ω → Set ℝ} {m_star ε δ : ℝ}

/-- When `1 ≤ N`, `auditStoppingTime N C ε ω` always lies in `Finset.Icc 1 N`. -/
theorem auditStoppingTime_mem_Icc (hN : 1 ≤ N) (ω : Ω) :
    auditStoppingTime N C ε ω ∈ Finset.Icc 1 N := by
  classical
  dsimp only [auditStoppingTime]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Finset.mem_Icc.mpr ⟨hN, le_rfl⟩

/-- When `1 ≤ N` and each width event `{ω | setWidth (C t ω) ≤ ε}` is `ℱ t`-measurable,
`auditStoppingTime N C ε` is a finite-horizon stopping time. -/
theorem isFiniteHorizonStoppingTime_auditStoppingTime (hN : 1 ≤ N)
    (hC : ∀ t ∈ Finset.Icc 1 N, MeasurableSet[ℱ t] {ω | setWidth (C t ω) ≤ ε}) :
    IsFiniteHorizonStoppingTime ℱ N (auditStoppingTime N C ε) :=
  isFiniteHorizonStoppingTime_natFind_or_horizon (Q := fun t ω ↦ setWidth (C t ω) ≤ ε) hN
    (fun ω ↦ by classical simp only [auditStoppingTime]) hC

/-- When the confidence sequence reaches width at most `ε` by time `N`, the stopped confidence set
at `auditStoppingTime N C ε ω` has width at most `ε`. -/
theorem setWidth_stopped_auditStoppingTime_le {ω : Ω}
    (h : ∃ t ∈ Finset.Icc 1 N, setWidth (C t ω) ≤ ε) :
    setWidth (C (auditStoppingTime N C ε ω) ω) ≤ ε := by
  classical
  dsimp only [auditStoppingTime]
  split_ifs
  exact (Nat.find_spec h).2

/-- Minimality of `auditStoppingTime`: at every time `1 ≤ s < auditStoppingTime N C ε ω`, the
confidence set `C s ω` has width strictly larger than `ε`. -/
theorem lt_setWidth_of_lt_auditStoppingTime {s : ℕ} {ω : Ω}
    (hs1 : 1 ≤ s) (hlt : s < auditStoppingTime N C ε ω) :
    ε < setWidth (C s ω) := by
  classical
  dsimp only [auditStoppingTime] at hlt
  split_ifs at hlt with h
  · have hmin := Nat.find_min h hlt
    have hsN : s ≤ N := hlt.le.trans (Finset.mem_Icc.mp (Nat.find_spec h).1).2
    have hnot : ¬ setWidth (C s ω) ≤ ε := fun hle ↦ hmin ⟨Finset.mem_Icc.mpr ⟨hs1, hsN⟩, hle⟩
    exact lt_of_not_ge hnot
  · push Not at h
    exact h s (Finset.mem_Icc.mpr ⟨hs1, hlt.le⟩)

/-- Stopping an `IsAuditConfidenceSeq` at `auditStoppingTime N C ε` yields an `(ε, δ)`-RLFA
whenever the confidence sequence reaches width at most `ε` by time `N`. -/
theorem isRLFA_stopped_of_isAuditConfidenceSeq [IsFiniteMeasure P]
    (hCS : IsAuditConfidenceSeq ℱ P N C m_star δ)
    (hterm : ∀ ω, ∃ t ∈ Finset.Icc 1 N, setWidth (C t ω) ≤ ε) :
    IsRLFA P (fun ω ↦ C (auditStoppingTime N C ε ω) ω) m_star ε δ := by
  refine ⟨fun ω ↦ setWidth_stopped_auditStoppingTime_le (hterm ω), ?_⟩
  have hsub : {ω | m_star ∉ C (auditStoppingTime N C ε ω) ω} ⊆
      {ω | ∃ t ∈ Finset.Icc 1 N, m_star ∉ C t ω} := by
    intro ω hω
    obtain ⟨t, ht, _⟩ := hterm ω
    have hN : 1 ≤ N := (Finset.mem_Icc.mp ht).1.trans (Finset.mem_Icc.mp ht).2
    exact ⟨auditStoppingTime N C ε ω, auditStoppingTime_mem_Icc hN ω, hω⟩
  exact (measureReal_mono hsub).trans hCS.measureReal_exists_notMem_le

end AuditStopping

/-! ### 3. Ville's maximal inequality for nonnegative supermartingales -/

section Ville

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}

/-- **Ville's inequality (threshold `1 / α`)**: for a nonnegative discrete-time supermartingale
`M : ℕ → Ω → ℝ` on a finite measure space and any parameter `0 < α`,
`P.real {ω | ∃ t : ℕ, 1 / α ≤ M t ω} ≤ α * (∫ ω, M 0 ω ∂P)`. -/
theorem ville_inequality
    (hM : Supermartingale M ℱ P) (hnonneg : ∀ t, 0 ≤ᵐ[P] M t) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ t : ℕ, 1 / α ≤ M t ω} ≤ α * (∫ ω, M 0 ω ∂P) := by
  refine (hM.measureReal_exists_ge_le_div hnonneg (one_div_pos.mpr hα)).trans_eq ?_
  rw [div_div_eq_mul_div, div_one, mul_comm]

/-- **Ville's inequality (threshold `α`)**: for a nonnegative discrete-time supermartingale
`M : ℕ → Ω → ℝ` on a finite measure space and any threshold `0 < α`,
`P.real {ω | ∃ t : ℕ, α ≤ M t ω} ≤ (∫ ω, M 0 ω ∂P) / α`. -/
theorem ville_inequality_div
    (hM : Supermartingale M ℱ P) (hnonneg : ∀ t, 0 ≤ᵐ[P] M t) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ t : ℕ, α ≤ M t ω} ≤ (∫ ω, M 0 ω ∂P) / α :=
  hM.measureReal_exists_ge_le_div hnonneg hα

/-- **Ville's inequality for test supermartingales**: if `M` is a nonnegative supermartingale on
a finite measure space with `∫ ω, M 0 ω ∂P ≤ 1`, then for any `0 < α`,
`P.real {ω | ∃ t : ℕ, 1 / α ≤ M t ω} ≤ α`. -/
theorem ville_inequality_of_integral_le_one
    (hM : Supermartingale M ℱ P) (hnonneg : ∀ t, 0 ≤ᵐ[P] M t)
    (hinit : ∫ ω, M 0 ω ∂P ≤ 1) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ t : ℕ, 1 / α ≤ M t ω} ≤ α :=
  hM.measureReal_exists_one_div_le_le hnonneg hinit hα

/-- **Finite-horizon Ville inequality on `Finset.Icc 1 N`**: if `M` is a nonnegative
supermartingale on a finite measure space with `∫ ω, M 0 ω ∂P ≤ 1`, then for any `N : ℕ` and
`0 < α`, `P.real {ω | ∃ t ∈ Finset.Icc 1 N, 1 / α ≤ M t ω} ≤ α`. -/
theorem ville_inequality_Icc
    (hM : Supermartingale M ℱ P) (hnonneg : ∀ t, 0 ≤ᵐ[P] M t)
    (hinit : ∫ ω, M 0 ω ∂P ≤ 1) (N : ℕ) {α : ℝ} (hα : 0 < α) :
    P.real {ω | ∃ t ∈ Finset.Icc 1 N, 1 / α ≤ M t ω} ≤ α := by
  have hsub : {ω | ∃ t ∈ Finset.Icc 1 N, 1 / α ≤ M t ω} ⊆ {ω | ∃ t : ℕ, 1 / α ≤ M t ω} :=
    fun _ ⟨t, _, ht⟩ ↦ ⟨t, ht⟩
  exact (measureReal_mono hsub).trans (ville_inequality_of_integral_le_one hM hnonneg hinit hα)

/-- **Counterexample to the threshold-`1 / α` formula with right-hand side `E[M_0] / α`**: on
the constant unit supermartingale `M_t ≡ 1` over any probability space (`E[M_0] = 1`) with
`α = 2 > 0`, `M` is nonnegative with `1 / α = 1 / 2 ≤ 1 = M_t` everywhere, so
`(∫ ω, M 0 ω ∂P) / α = 1 / 2 < 1 = P.real {ω | ∃ t : ℕ, 1 / α ≤ M t ω}`. -/
theorem counterexample_fact_ville (P : Measure Bool) [IsProbabilityMeasure P] :
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) := ⊤
    let M : ℕ → Bool → ℝ := fun _ _ ↦ 1
    let α : ℝ := 2
    Supermartingale M ℱ P ∧ (∀ t, 0 ≤ᵐ[P] M t) ∧ 0 < α ∧
      (∫ ω, M 0 ω ∂P) / α < P.real {ω | ∃ t : ℕ, 1 / α ≤ M t ω} := by
  refine ⟨(martingale_const ⊤ P (1 : ℝ)).supermartingale,
    fun _ ↦ Eventually.of_forall fun _ ↦ zero_le_one, by norm_num, ?_⟩
  have huniv : {ω : Bool | ∃ t : ℕ, (1 : ℝ) / 2 ≤ (1 : ℝ)} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ ⟨0, by norm_num⟩
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, huniv]
  norm_num

end Ville

/-! ### 4. One-step growth rate, quadratic lower bound, and `ApproxKelly` betting -/

/-- The Kelly one-step logarithmic growth rate `D_t(m, λ) = log(1 + λ d)` for payoff deviation
`d = Z_t - μ_t(m)` and bet `lam = λ`. -/
def oneStepGrowthRate (d lam : ℝ) : ℝ :=
  Real.log (1 + lam * d)

/-- Definitional equality for `oneStepGrowthRate`. -/
@[grind =]
lemma oneStepGrowthRate_def (d lam : ℝ) :
    oneStepGrowthRate d lam = Real.log (1 + lam * d) :=
  rfl

@[simp, grind =]
lemma oneStepGrowthRate_zero_right (d : ℝ) :
    oneStepGrowthRate d 0 = 0 := by
  simp [oneStepGrowthRate]

@[simp, grind =]
lemma oneStepGrowthRate_zero_left (lam : ℝ) :
    oneStepGrowthRate 0 lam = 0 := by
  simp [oneStepGrowthRate]

/-- The quadratic surrogate growth rate `B_t(m, λ) = λ d - λ^2 d^2` for payoff deviation
`d = Z_t - μ_t(m)` and bet `lam = λ`. -/
def quadGrowthBound (d lam : ℝ) : ℝ :=
  lam * d - lam ^ 2 * d ^ 2

/-- Definitional equality for `quadGrowthBound`. -/
@[grind =]
lemma quadGrowthBound_def (d lam : ℝ) :
    quadGrowthBound d lam = lam * d - lam ^ 2 * d ^ 2 :=
  rfl

@[simp, grind =]
lemma quadGrowthBound_zero_right (d : ℝ) :
    quadGrowthBound d 0 = 0 := by
  simp [quadGrowthBound]

@[simp, grind =]
lemma quadGrowthBound_zero_left (lam : ℝ) :
    quadGrowthBound 0 lam = 0 := by
  simp [quadGrowthBound]

private lemma hasDerivAt_log_sub_quad {u : ℝ} (hu : 1 + u ≠ 0) :
    HasDerivAt (fun x ↦ Real.log (1 + x) - (x - x ^ 2))
      (u * (2 * u + 1) / (1 + u)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := (hasDerivAt_id u).const_add 1
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u := h1.log hu
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 u
  have hquad : HasDerivAt (fun x : ℝ ↦ x - x ^ 2) (1 - 2 * u) u :=
    (hasDerivAt_id u).sub hpow
  convert hlog.sub hquad using 1
  field_simp [hu]
  ring

/-- **Quadratic lower bound for `log(1 + x)` on `[-1/2, 1/2]`**: for every `x : ℝ` with
`|x| ≤ 1 / 2`, `x - x ^ 2 ≤ Real.log (1 + x)`. -/
theorem sub_sq_le_log_one_add {x : ℝ} (hx : |x| ≤ 1 / 2) :
    x - x ^ 2 ≤ Real.log (1 + x) := by
  rw [abs_le] at hx
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hcont : ContinuousOn g (Set.Icc (-1 / 2) (1 / 2)) := by
    refine ContinuousOn.sub ?_ (continuousOn_id.sub (continuousOn_pow 2))
    refine ContinuousOn.log (continuousOn_const.add continuousOn_id) fun u hu ↦ ?_
    linarith [hu.1]
  suffices h0 : 0 ≤ g x from sub_nonneg.mp h0
  rw [← hg0]
  rcases le_total x 0 with hx0 | hx0
  · have hanti : AntitoneOn g (Set.Icc (-1 / 2) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0)
        (hcont.mono (Icc_subset_Icc_right (by norm_num))) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · have hu' := interior_subset hu
        have hne : 1 + u ≠ 0 := by linarith [hu'.1]
        exact (hasDerivAt_log_sub_quad hne).differentiableAt.differentiableWithinAt
      · have hu' := interior_subset hu
        have hne : 1 + u ≠ 0 := by linarith [hu'.1]
        rw [(hasDerivAt_log_sub_quad hne).deriv]
        have hnum : u * (2 * u + 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hu'.2 (by linarith [hu'.1])
        exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith [hu'.1])
    exact hanti ⟨by linarith [hx.1], hx0⟩ ⟨by norm_num, le_rfl⟩ hx0
  · have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (hcont.mono (Icc_subset_Icc_left (by norm_num))) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · have hu' := interior_subset hu
        have hne : 1 + u ≠ 0 := by linarith [hu'.1]
        exact (hasDerivAt_log_sub_quad hne).differentiableAt.differentiableWithinAt
      · have hu' := interior_subset hu
        have hne : 1 + u ≠ 0 := by linarith [hu'.1]
        rw [(hasDerivAt_log_sub_quad hne).deriv]
        have hnum : 0 ≤ u * (2 * u + 1) :=
          mul_nonneg hu'.1 (by linarith [hu'.1])
        exact div_nonneg hnum (by linarith [hu'.1])
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx.2⟩ hx0

/-- Whenever `|lam * d| ≤ 1 / 2`, the quadratic growth bound `quadGrowthBound d lam` lower-bounds
the one-step logarithmic growth rate `oneStepGrowthRate d lam`. -/
theorem quadGrowthBound_le_oneStepGrowthRate {d lam : ℝ} (h : |lam * d| ≤ 1 / 2) :
    quadGrowthBound d lam ≤ oneStepGrowthRate d lam := by
  simpa only [quadGrowthBound_def, oneStepGrowthRate_def, mul_pow] using sub_sq_le_log_one_add h

/-- The cumulative quadratic growth bound over `t ∈ Finset.Icc 1 n` factors as
`lam * A_n - lam ^ 2 * V_n`, where `A_n = ∑ t, d t` and `V_n = ∑ t, (d t) ^ 2`. -/
theorem sum_quadGrowthBound_eq (d : ℕ → ℝ) (n : ℕ) (lam : ℝ) :
    (∑ t ∈ Finset.Icc 1 n, quadGrowthBound (d t) lam) =
      lam * (∑ t ∈ Finset.Icc 1 n, d t) - lam ^ 2 * (∑ t ∈ Finset.Icc 1 n, (d t) ^ 2) := by
  simp_rw [quadGrowthBound_def, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The unconstrained retrospective quadratic Kelly bet `A / (2 * V)` maximizing
`lam ↦ lam * A - lam ^ 2 * V`. -/
def unconstrainedKellyBet (A V : ℝ) : ℝ :=
  A / (2 * V)

/-- Definitional equality for `unconstrainedKellyBet`. -/
@[grind =]
lemma unconstrainedKellyBet_def (A V : ℝ) :
    unconstrainedKellyBet A V = A / (2 * V) :=
  rfl

/-- The box-clamped retrospective Kelly bet
`max (-1 / (2 * c)) (min (1 / (2 * c)) (A / (2 * V)))` maximizing `lam * A - lam ^ 2 * V` over
`lam ∈ Set.Icc (-1 / (2 * c)) (1 / (2 * c))`. -/
def clampedKellyBet (c A V : ℝ) : ℝ :=
  max (-1 / (2 * c)) (min (1 / (2 * c)) (A / (2 * V)))

/-- Definitional equality for `clampedKellyBet`. -/
@[grind =]
lemma clampedKellyBet_def (c A V : ℝ) :
    clampedKellyBet c A V = max (-1 / (2 * c)) (min (1 / (2 * c)) (A / (2 * V))) :=
  rfl

/-- At `unconstrainedKellyBet A V`, the quadratic objective evaluates to `A ^ 2 / (4 * V)` when
`V ≠ 0`. -/
theorem unconstrainedKellyBet_obj_eq {A V : ℝ} (hV : V ≠ 0) :
    unconstrainedKellyBet A V * A - (unconstrainedKellyBet A V) ^ 2 * V = A ^ 2 / (4 * V) := by
  rw [unconstrainedKellyBet_def]
  field_simp [hV]
  ring

/-- For `0 < V`, `unconstrainedKellyBet A V` globally maximizes `lam ↦ lam * A - lam ^ 2 * V`
over all `lam : ℝ`. -/
theorem quad_obj_le_at_unconstrainedKellyBet {A V : ℝ} (hV : 0 < V) (lam : ℝ) :
    lam * A - lam ^ 2 * V ≤
      unconstrainedKellyBet A V * A - (unconstrainedKellyBet A V) ^ 2 * V := by
  have hsq : 0 ≤ V * (lam - A / (2 * V)) ^ 2 := mul_nonneg hV.le (sq_nonneg _)
  have hid : (unconstrainedKellyBet A V * A - (unconstrainedKellyBet A V) ^ 2 * V) -
      (lam * A - lam ^ 2 * V) = V * (lam - A / (2 * V)) ^ 2 := by
    rw [unconstrainedKellyBet_def]
    field_simp [hV.ne']
    ring
  linarith

/-- For `0 < c`, `clampedKellyBet c A V` lies in `Set.Icc (-1 / (2 * c)) (1 / (2 * c))`. -/
theorem clampedKellyBet_mem_Icc {c : ℝ} (hc : 0 < c) (A V : ℝ) :
    clampedKellyBet c A V ∈ Set.Icc (-1 / (2 * c)) (1 / (2 * c)) := by
  rw [clampedKellyBet_def]
  have hneg : -1 / (2 * c) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hpos : 0 < 1 / (2 * c) := by positivity
  exact ⟨le_max_left _ _, max_le (hneg.le.trans hpos.le) (min_le_left _ _)⟩

/-- For `0 < c` and `0 < V`, `clampedKellyBet c A V` maximizes the quadratic objective
`lam ↦ lam * A - lam ^ 2 * V` over `lam ∈ Set.Icc (-1 / (2 * c)) (1 / (2 * c))`. -/
theorem quad_obj_le_at_clampedKellyBet {c A V : ℝ} (hc : 0 < c) (hV : 0 < V) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (-1 / (2 * c)) (1 / (2 * c))) :
    lam * A - lam ^ 2 * V ≤
      clampedKellyBet c A V * A - (clampedKellyBet c A V) ^ 2 * V := by
  let L : ℝ := -1 / (2 * c)
  let U : ℝ := 1 / (2 * c)
  let x₀ : ℝ := A / (2 * V)
  let x_star : ℝ := clampedKellyBet c A V
  have hLU : L ≤ U := by
    have hneg : L < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hpos : 0 < U := by positivity
    exact hneg.le.trans hpos.le
  have hdist : (x_star - x₀) ^ 2 ≤ (lam - x₀) ^ 2 := by
    change (max L (min U x₀) - x₀) ^ 2 ≤ (lam - x₀) ^ 2
    rcases lt_trichotomy x₀ L with hltL | heqL | hgtL
    · rw [min_eq_right (hltL.le.trans hLU), max_eq_left hltL.le]
      nlinarith [hlam.1]
    · rw [heqL, min_eq_right hLU, max_self]
      nlinarith
    · rcases le_or_gt x₀ U with hleU | hgtU
      · rw [min_eq_right hleU, max_eq_right hgtL.le]
        nlinarith
      · rw [min_eq_left hgtU.le, max_eq_right hLU]
        nlinarith [hlam.2]
  have hid : (x_star * A - x_star ^ 2 * V) - (lam * A - lam ^ 2 * V) =
      V * ((lam - x₀) ^ 2 - (x_star - x₀) ^ 2) := by
    dsimp only [x₀]
    field_simp [hV.ne']
    ring
  have hdiff : 0 ≤ V * ((lam - x₀) ^ 2 - (x_star - x₀) ^ 2) :=
    mul_nonneg hV.le (sub_nonneg.mpr hdist)
  linarith

/-- The predictable empirical Kelly ratio `A_{t-1} / V_{t-1}` at round `t`, where
`A_{t-1} = ∑ j ∈ Finset.Ico 1 t, d j` and `V_{t-1} = ∑ j ∈ Finset.Ico 1 t, (d j) ^ 2`. -/
def approxKellyRatio (d : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 t, d j) / (∑ j ∈ Finset.Ico 1 t, (d j) ^ 2)

/-- Definitional equality for `approxKellyRatio`. -/
@[grind =]
lemma approxKellyRatio_def (d : ℕ → ℝ) (t : ℕ) :
    approxKellyRatio d t = (∑ j ∈ Finset.Ico 1 t, d j) / (∑ j ∈ Finset.Ico 1 t, (d j) ^ 2) :=
  rfl

@[simp, grind =]
lemma approxKellyRatio_one (d : ℕ → ℝ) :
    approxKellyRatio d 1 = 0 := by
  simp [approxKellyRatio]

/-- The predictable `ApproxKelly` bet `λ_t(m) = c_t * (A_{t-1} / V_{t-1})` at round `t`. -/
def approxKellyBet (c d : ℕ → ℝ) (t : ℕ) : ℝ :=
  c t * approxKellyRatio d t

/-- Definitional equality for `approxKellyBet`. -/
@[grind =]
lemma approxKellyBet_def (c d : ℕ → ℝ) (t : ℕ) :
    approxKellyBet c d t = c t * approxKellyRatio d t :=
  rfl

@[simp, grind =]
lemma approxKellyBet_one (c d : ℕ → ℝ) :
    approxKellyBet c d 1 = 0 := by
  simp [approxKellyBet]

/-- When the scaling factor `c t` is chosen so that `-1 < approxKellyBet c d t * d t`, the
one-step wealth multiplier `1 + approxKellyBet c d t * d t` is strictly positive. -/
theorem one_add_approxKellyBet_mul_pos {c d : ℕ → ℝ} {t : ℕ}
    (h : -1 < approxKellyBet c d t * d t) :
    0 < 1 + approxKellyBet c d t * d t := by
  linarith

end

end Papers.arxiv_2305_06884
