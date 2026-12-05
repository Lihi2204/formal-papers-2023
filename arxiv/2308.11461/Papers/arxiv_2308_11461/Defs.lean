module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puck te Rietmole, Marc Uetz, "Sequencing
   Stochastic Jobs with a Single Sample", arXiv:2308.11461 (v1),
   https://arxiv.org/abs/2308.11461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Scheduling.WeightedCompletion
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Density

/-!
# Core Definitions for Single-Sample Stochastic Single-Machine Scheduling

This module defines the shared mathematical objects and basic APIs for Puck te Rietmole and Marc
Uetz, *Sequencing Stochastic Jobs with a Single Sample* (`arXiv:2308.11461v1`), inside
`namespace Papers.«arxiv-2308.11461»`.

## Main declarations

* `Papers.«arxiv-2308.11461».completionTime`, `Papers.«arxiv-2308.11461».scheduleCost`:
  deterministic completion times $C_j^\sigma(p)$ and total weighted completion time
  $\sum_j w_j C_j^\sigma(p)$ backed by `Scheduling.prefixProcSum` and
  `Scheduling.singleMachineCost`.
* `Papers.«arxiv-2308.11461».wsptPerm`, `Papers.«arxiv-2308.11461».wsptCost`,
  `Papers.«arxiv-2308.11461».maxScheduleCost`: Smith's WSPT permutation sorting jobs in
  non-decreasing order of $p_j / w_j$, together with the optimal cost $\mathrm{WSPT}(p)$ and
  worst-case reverse WSPT cost.
* `Papers.«arxiv-2308.11461».Instance`, `Papers.«arxiv-2308.11461».Instance.jointMeasure`,
  `Papers.«arxiv-2308.11461».Instance.expectedProcTime`, `Papers.«arxiv-2308.11461».HasDensity`,
  `Papers.«arxiv-2308.11461».twoPointMeasure`: general stochastic single-machine scheduling
  instances $I = (w, P)$ with independent nonnegative probability measures $P_j$ (supporting both
  discrete and continuous laws), product law $\bigotimes_j P_j$, expected processing times
  $\mathbb{E}[P_j]$, and Lebesgue density predicate `HasDensity`.
* `Papers.«arxiv-2308.11461».Algorithm`, `Papers.«arxiv-2308.11461».Algorithm.probOrder`,
  `Papers.«arxiv-2308.11461».cost`, `Papers.«arxiv-2308.11461».optCost`,
  `Papers.«arxiv-2308.11461».maxCost`, `Papers.«arxiv-2308.11461».expectedRegret`,
  `Papers.«arxiv-2308.11461».offlineOptCost`: static randomized list scheduling policies modeled as
  `PMF (Equiv.Perm (Fin n))` distributions, pairwise ordering probabilities
  $\mathbb{P}[\Pi : j \to k]$, expected cost $\mathrm{cost}_I(\Pi)$, WSEPT extremes $L_I, H_I$,
  expected regret, and offline optimum $\mathbb{E}[\mathrm{WSPT}(p)]$.
* `Papers.«arxiv-2308.11461».RND`, `Papers.«arxiv-2308.11461».samPerm`,
  `Papers.«arxiv-2308.11461».SAM`, `Papers.«arxiv-2308.11461».AlgLe`,
  `Papers.«arxiv-2308.11461».rog`, `Papers.«arxiv-2308.11461».rogSet`: the uniform random
  adversary $\mathrm{RND}$, the single-sample WSPT algorithm $\mathrm{SAM}$, dominance preorder
  $\Pi \le_{\mathcal{I}} \Pi'$, and relative optimality gap $\mathrm{rog}_I(\Pi)$ and
  $\mathrm{rog}_{\mathcal{I}}(\Pi)$.

## Source correspondence

* Sections 1–3 (`OneSample.tex`, lines 110–230): single-machine weighted completion time, Smith's
  WSPT order, stochastic instances, static list scheduling policies, expected cost and regret,
  `SAM` (Definition 2.1), `RND` (Definition 2.3), and algorithm dominance `AlgLe` (Definition 2.4).
* Section 4 (`OneSample.tex`, lines 237–250): optimal/maximal expected costs $L_I, H_I$ and
  relative optimality gap $\mathrm{rog}_I(\Pi)$, $\mathrm{rog}_{\mathcal{I}}(\Pi)$ (Definition 4.1).
* Section 5 (`OneSample.tex`, line 322): continuous probability density assumption.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2308_11461

/-! ### Part 1: Deterministic Single-Machine Scheduling and Smith's WSPT Rule -/

/-- Completion time $C_j^\sigma(p)$ of job $j$ under schedule permutation $\sigma$ and processing
times $p$, where $\sigma(r)$ denotes the job at position $r$. -/
def completionTime {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  Scheduling.prefixProcSum (p ∘ σ) (σ.symm j)

theorem completionTime_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) (j : Fin n) :
    completionTime σ p j = Scheduling.prefixProcSum (p ∘ σ) (σ.symm j) := by
  rfl

@[simp, grind =]
theorem completionTime_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) (j : Fin n) :
    completionTime σ p j = ∑ k ∈ Finset.univ.filter (fun k ↦ σ.symm k ≤ σ.symm j), p k := by
  rw [completionTime_def, Scheduling.prefixProcSum_apply, Finset.sum_filter, Finset.sum_filter]
  rw [← Equiv.sum_comp σ (fun k ↦ if σ.symm k ≤ σ.symm j then p k else 0)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp

/-- Total weighted completion time $\sum_{j=1}^n w_j C_j^\sigma(p)$ under schedule permutation
$\sigma$, realized via `Scheduling.singleMachineCost`. -/
def scheduleCost {n : ℕ} (w p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  Scheduling.singleMachineCost (p ∘ σ) (w ∘ σ)

theorem scheduleCost_def {n : ℕ} (w p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    scheduleCost w p σ = Scheduling.singleMachineCost (p ∘ σ) (w ∘ σ) := by
  rfl

@[simp, grind =]
theorem scheduleCost_apply {n : ℕ} (w p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    scheduleCost w p σ = ∑ j : Fin n, w j * completionTime σ p j := by
  rw [scheduleCost_def, Scheduling.singleMachineCost_apply]
  rw [← Equiv.sum_comp σ (fun j ↦ w j * completionTime σ p j)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [completionTime]

/-- Pairwise decomposition of total weighted completion time into diagonal terms $w_j p_j$ and
unordered pairs $j < k$. -/
theorem scheduleCost_eq_diag_add_offDiag {n : ℕ} (w p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    scheduleCost w p σ = (∑ j : Fin n, w j * p j) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
        if σ.symm j < σ.symm k then w k * p j else w j * p k := by
  rw [scheduleCost_def, Scheduling.singleMachineCost_comp_perm_eq]
  simp only [Scheduling.diagWeightedCompletion_apply, Finset.sum_filter]
  congr 1
  rw [Finset.sum_comm]

/-- Schedule cost of the identity permutation $1$, which schedules jobs in index order
$0, 1, \dots, n - 1$. -/
theorem scheduleCost_one {n : ℕ} (w p : Fin n → ℝ) :
    scheduleCost w p 1 = (∑ j : Fin n, w j * p j) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k), w k * p j := by
  rw [scheduleCost_eq_diag_add_offDiag]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hjk : (1 : Equiv.Perm (Fin n)).symm j < (1 : Equiv.Perm (Fin n)).symm k :=
    (Finset.mem_filter.mp hk).2
  exact ite_eq_left_iff.mpr fun h ↦ (h hjk).elim

/-- Schedule cost of the reverse permutation `Fin.revPerm`, scheduling jobs in reverse index order
$n - 1, \dots, 0$. -/
theorem scheduleCost_revPerm {n : ℕ} (w p : Fin n → ℝ) :
    scheduleCost w p Fin.revPerm = (∑ j : Fin n, w j * p j) +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k), w j * p k := by
  rw [scheduleCost_eq_diag_add_offDiag]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hnot : ¬(Fin.revPerm.symm j < Fin.revPerm.symm k) := by
    simp [not_lt_of_gt (Finset.mem_filter.mp hk).2]
  exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim

/-- Reindexing jobs by a permutation $\tau$ transforms the schedule cost according to
$\sigma \mapsto \tau \sigma$. -/
theorem scheduleCost_comp_perm {n : ℕ} (w p : Fin n → ℝ) (τ σ : Equiv.Perm (Fin n)) :
    scheduleCost (w ∘ τ) (p ∘ τ) σ = scheduleCost w p (τ * σ) := by
  rw [scheduleCost_def, scheduleCost_def]
  have hp : (p ∘ τ) ∘ σ = p ∘ ⇑(τ * σ) := by ext x; rfl
  have hw : (w ∘ τ) ∘ σ = w ∘ ⇑(τ * σ) := by ext x; rfl
  rw [hp, hw]

/-- Weighted Shortest Processing Time (WSPT) schedule permutation sorting jobs in non-decreasing
order of $p_j / w_j$ (equivalently non-increasing $w_j / p_j$, placing zero-time jobs first). -/
noncomputable def wsptPerm {n : ℕ} (w p : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun j ↦ p j / w j)

theorem wsptPerm_def {n : ℕ} (w p : Fin n → ℝ) :
    wsptPerm w p = Tuple.sort (fun j ↦ p j / w j) := by
  rfl

/-- Offline minimum total weighted completion time $\mathrm{WSPT}(p)$ achieved by the WSPT
schedule. -/
noncomputable def wsptCost {n : ℕ} (w p : Fin n → ℝ) : ℝ :=
  scheduleCost w p (wsptPerm w p)

theorem wsptCost_def {n : ℕ} (w p : Fin n → ℝ) :
    wsptCost w p = scheduleCost w p (wsptPerm w p) := by
  rfl

/-- Maximum total weighted completion time achieved by reversing the WSPT schedule. -/
noncomputable def maxScheduleCost {n : ℕ} (w p : Fin n → ℝ) : ℝ :=
  scheduleCost w p (wsptPerm w p * Fin.revPerm)

theorem maxScheduleCost_def {n : ℕ} (w p : Fin n → ℝ) :
    maxScheduleCost w p = scheduleCost w p (wsptPerm w p * Fin.revPerm) := by
  rfl

/-- Sorting by `wsptPerm w p` places `(p, w)` in `Scheduling.IsWSPT` order whenever weights are
strictly positive (for any processing times `p`, including `p j = 0`). -/
theorem isWSPT_wsptPerm {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (p : Fin n → ℝ) :
    Scheduling.IsWSPT (p ∘ wsptPerm w p) (w ∘ wsptPerm w p) :=
  (Scheduling.isWSPT_iff_div_le (fun j ↦ hw (wsptPerm w p j))).mpr fun _ _ hij ↦ by
    simpa [wsptPerm] using Tuple.monotone_sort (fun j ↦ p j / w j) hij

/-- Smith's rule: for positive weights, the WSPT schedule minimizes total weighted completion
time over all schedules $\sigma$ (even when some $p_j = 0$). -/
theorem wsptCost_le_scheduleCost {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (p : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : wsptCost w p ≤ scheduleCost w p σ := by
  let τ := wsptPerm w p
  have hp : (p ∘ τ) ∘ ⇑(τ⁻¹ * σ) = p ∘ σ := by ext x; simp
  have hw' : (w ∘ τ) ∘ ⇑(τ⁻¹ * σ) = w ∘ σ := by ext x; simp
  calc
    wsptCost w p = Scheduling.singleMachineCost (p ∘ τ) (w ∘ τ) := by
      rw [wsptCost_def, scheduleCost_def]
    _ ≤ Scheduling.singleMachineCost ((p ∘ τ) ∘ ⇑(τ⁻¹ * σ)) ((w ∘ τ) ∘ ⇑(τ⁻¹ * σ)) :=
      Scheduling.smith_rule (isWSPT_wsptPerm hw p) (τ⁻¹ * σ)
    _ = scheduleCost w p σ := by rw [hp, hw', scheduleCost_def]

/-- The reverse WSPT schedule maximizes total weighted completion time over all schedules
$\sigma$ whenever weights are strictly positive. -/
theorem scheduleCost_le_maxScheduleCost {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : scheduleCost w p σ ≤ maxScheduleCost w p := by
  let τ := wsptPerm w p
  have hwspt := isWSPT_wsptPerm hw p
  have h1 : scheduleCost w p σ = scheduleCost (w ∘ τ) (p ∘ τ) (τ⁻¹ * σ) := by
    rw [scheduleCost_comp_perm, mul_inv_cancel_left]
  have h2 : maxScheduleCost w p = scheduleCost (w ∘ τ) (p ∘ τ) Fin.revPerm := by
    rw [maxScheduleCost_def, scheduleCost_comp_perm]
  rw [h1, h2, scheduleCost_eq_diag_add_offDiag, scheduleCost_revPerm]
  gcongr with j _ k hk
  split_ifs
  · exact (Scheduling.isWSPT_iff _ _).mp hwspt j k (Finset.mem_filter.mp hk).2.le
  · exact le_rfl

/-- When ratios $w_j / p_j$ are non-increasing with $p_j > 0$, `scheduleCost w p 1` minimizes
schedule cost. -/
theorem wsptCost_eq_scheduleCost_one_of_antitone_ratio {n : ℕ} {w p : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hp : ∀ j, 0 < p j) (h_wspt : Antitone (fun j ↦ w j / p j)) :
    wsptCost w p = scheduleCost w p 1 := by
  refine le_antisymm (wsptCost_le_scheduleCost hw p 1) ?_
  have h1 : Scheduling.IsWSPT p w := by
    rw [Scheduling.isWSPT_iff_div_le hw]
    intro a b hab
    have hmul := (div_le_div_iff₀ (hp b) (hp a)).mp (h_wspt hab)
    exact (div_le_div_iff₀ (hw a) (hw b)).mpr (by linarith)
  simpa [wsptCost, scheduleCost] using Scheduling.smith_rule h1 (wsptPerm w p)

/-- When ratios $w_j / p_j$ are non-increasing with $p_j > 0$, `scheduleCost w p Fin.revPerm`
maximizes schedule cost. -/
theorem maxScheduleCost_eq_scheduleCost_revPerm_of_antitone_ratio {n : ℕ} {w p : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hp : ∀ j, 0 < p j) (h_wspt : Antitone (fun j ↦ w j / p j)) :
    maxScheduleCost w p = scheduleCost w p Fin.revPerm := by
  refine le_antisymm ?_ (scheduleCost_le_maxScheduleCost hw p Fin.revPerm)
  rw [maxScheduleCost_def, scheduleCost_eq_diag_add_offDiag, scheduleCost_revPerm]
  gcongr with j _ k hk
  split_ifs
  · have hle := (div_le_div_iff₀ (hp k) (hp j)).mp (h_wspt (Finset.mem_filter.mp hk).2.le)
    linarith
  · exact le_rfl

/-! ### Part 2: Stochastic Scheduling Instances, Product Law, and Densities -/

/-- A stochastic single-machine scheduling instance $I = (w, P)$ on $n$ jobs with strictly positive
weights $w_j > 0$ and independent nonnegative processing time probability measures $P_j$ having
finite, strictly positive expected processing times $\mathbb{E}[P_j] > 0$. -/
@[ext]
structure Instance (n : ℕ) where
  /-- Job weights `w_j`. -/
  w : Fin n → ℝ
  /-- Marginal processing time probability measures `P_j` on `ℝ`. -/
  P : Fin n → Measure ℝ
  /-- All job weights are strictly positive. -/
  w_pos : ∀ j, 0 < w j
  /-- Each processing time distribution `P_j` is a probability measure. -/
  isProb : ∀ j, IsProbabilityMeasure (P j)
  /-- Processing times are nonnegative, so `(-∞, 0)` has `P_j`-measure zero. -/
  P_nonneg : ∀ j, P j (Set.Iio (0 : ℝ)) = 0
  /-- Each processing time has finite first moment. -/
  mean_integrable : ∀ j, Integrable (fun x : ℝ ↦ x) (P j)
  /-- Each job has a strictly positive expected processing time `E[P_j] > 0`. -/
  mean_pos : ∀ j, 0 < ∫ x : ℝ, x ∂(P j)

/-- Joint product processing time distribution $\bigotimes_{j=1}^n P_j$ on $\mathbb{R}^n$. -/
noncomputable def Instance.jointMeasure {n : ℕ} (I : Instance n) : Measure (Fin n → ℝ) :=
  Measure.pi I.P

theorem Instance.jointMeasure_def {n : ℕ} (I : Instance n) :
    I.jointMeasure = Measure.pi I.P := by
  rfl

theorem isProbabilityMeasure_jointMeasure {n : ℕ} (I : Instance n) :
    IsProbabilityMeasure I.jointMeasure := by
  have := I.isProb
  rw [Instance.jointMeasure_def]
  infer_instance

/-- Expected processing time $\mathbb{E}[P_j] = \int_{\mathbb{R}} x \, dP_j(x)$ of job $j$ in
instance $I$. -/
noncomputable def Instance.expectedProcTime {n : ℕ} (I : Instance n) (j : Fin n) : ℝ :=
  ∫ x : ℝ, x ∂(I.P j)

theorem Instance.expectedProcTime_def {n : ℕ} (I : Instance n) (j : Fin n) :
    I.expectedProcTime j = ∫ x : ℝ, x ∂(I.P j) := by
  rfl

@[simp, grind =]
theorem Instance.expectedProcTime_apply {n : ℕ} (I : Instance n) (j : Fin n) :
    I.expectedProcTime j = ∫ x : ℝ, x ∂(I.P j) := by
  rfl

/-- Every job in an `Instance` has strictly positive expected processing time
$\mathbb{E}[P_j] > 0$. -/
theorem Instance.expectedProcTime_pos {n : ℕ} (I : Instance n) (j : Fin n) :
    0 < I.expectedProcTime j := I.mean_pos j

/-- Reindex the jobs of an instance $I$ along a permutation $\tau$. -/
def Instance.reindex {n : ℕ} (I : Instance n) (τ : Equiv.Perm (Fin n)) : Instance n where
  w := I.w ∘ τ
  P := I.P ∘ τ
  w_pos j := I.w_pos (τ j)
  isProb j := I.isProb (τ j)
  P_nonneg j := I.P_nonneg (τ j)
  mean_integrable j := I.mean_integrable (τ j)
  mean_pos j := I.mean_pos (τ j)

@[simp]
theorem Instance.reindex_w {n : ℕ} (I : Instance n) (τ : Equiv.Perm (Fin n)) :
    (I.reindex τ).w = I.w ∘ τ := by
  rfl

@[simp]
theorem Instance.reindex_P {n : ℕ} (I : Instance n) (τ : Equiv.Perm (Fin n)) :
    (I.reindex τ).P = I.P ∘ τ := by
  rfl

@[simp]
theorem Instance.expectedProcTime_reindex {n : ℕ} (I : Instance n) (τ : Equiv.Perm (Fin n)) :
    (I.reindex τ).expectedProcTime = I.expectedProcTime ∘ τ := by
  rfl

theorem Instance.expectedProcTime_reindex_apply {n : ℕ} (I : Instance n) (τ : Equiv.Perm (Fin n))
    (j : Fin n) : (I.reindex τ).expectedProcTime j = I.expectedProcTime (τ j) := by
  rfl

/-- Predicate expressing that the processing time distributions of instance $I$ admit Lebesgue
probability densities $f_j \ge 0$ supported on $[0, \infty)$. -/
structure HasDensity {n : ℕ} (I : Instance n) (f : Fin n → ℝ → ℝ) : Prop where
  /-- Each density is pointwise nonnegative. -/
  nonneg : ∀ j x, 0 ≤ f j x
  /-- Each density vanishes on `(-∞, 0)`. -/
  neg : ∀ j x, x < 0 → f j x = 0
  /-- Each density is almost-everywhere measurable against Lebesgue measure. -/
  aemeasurable : ∀ j, AEMeasurable (f j) volume
  /-- Each marginal distribution `P j` is Lebesgue measure weighted by `f j`. -/
  eq_withDensity : ∀ j, I.P j = volume.withDensity (fun x ↦ ENNReal.ofReal (f j x))

@[simp, grind =]
theorem hasDensity_iff {n : ℕ} (I : Instance n) (f : Fin n → ℝ → ℝ) :
    HasDensity I f ↔
      (∀ j x, 0 ≤ f j x) ∧ (∀ j x, x < 0 → f j x = 0) ∧
        (∀ j, AEMeasurable (f j) volume) ∧
        (∀ j, I.P j = volume.withDensity (fun x ↦ ENNReal.ofReal (f j x))) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- For any function vanishing on $(-\infty, 0)$, its integral over $(0, \infty)$ equals its
full-line integral over $\mathbb{R}$. -/
private theorem setIntegral_Ioi_zero_eq_integral {g : ℝ → ℝ} (h_neg : ∀ x < 0, g x = 0) :
    (∫ x in Set.Ioi (0 : ℝ), g x) = ∫ x : ℝ, g x := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
  refine MeasureTheory.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬x ≠ 0} = ({0} : Set ℝ) := by ext x; simp
    rw [hset, measure_singleton]
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [Set.indicator_of_notMem (not_lt.mpr hlt.le), h_neg x hlt]
  · exact Set.indicator_of_mem hgt g

theorem HasDensity.integrable {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) (j : Fin n) : Integrable (f j) volume := by
  have := I.isProb j
  exact TauCeti.Probability.integrable_of_eq_withDensity (hf.eq_withDensity j)
    (hf.aemeasurable j) (ae_of_all _ (hf.nonneg j))

theorem HasDensity.integral_eq_one {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) (j : Fin n) : ∫ x : ℝ, f j x = 1 := by
  have := I.isProb j
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂(I.P j) = 1 := by simp
  rw [hf.eq_withDensity j,
    TauCeti.Probability.integral_withDensity_ofReal (hf.aemeasurable j)
      (ae_of_all _ (hf.nonneg j))] at h1
  simpa using h1

theorem HasDensity.integral_Ioi_eq_one {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) (j : Fin n) : ∫ x in Set.Ioi (0 : ℝ), f j x = 1 := by
  rw [setIntegral_Ioi_zero_eq_integral (hf.neg j), hf.integral_eq_one j]

theorem HasDensity.mean_integrable {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) (j : Fin n) : Integrable (fun x : ℝ ↦ x * f j x) volume := by
  have hint := I.mean_integrable j
  rw [hf.eq_withDensity j,
    TauCeti.Probability.integrable_withDensity_ofReal_iff (hf.aemeasurable j)
      (ae_of_all _ (hf.nonneg j))] at hint
  simpa [mul_comm] using hint

theorem HasDensity.expectedProcTime_eq_integral {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) (j : Fin n) : I.expectedProcTime j = ∫ x : ℝ, x * f j x := by
  rw [Instance.expectedProcTime_apply, hf.eq_withDensity j,
    TauCeti.Probability.integral_withDensity_ofReal (hf.aemeasurable j)
      (ae_of_all _ (hf.nonneg j))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [mul_comm]

theorem HasDensity.expectedProcTime_eq_integral_Ioi {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) (j : Fin n) :
    I.expectedProcTime j = ∫ x in Set.Ioi (0 : ℝ), x * f j x := by
  rw [hf.expectedProcTime_eq_integral j,
    ← setIntegral_Ioi_zero_eq_integral (fun x hx ↦ by simp [hf.neg j x hx])]

theorem HasDensity.reindex {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) (τ : Equiv.Perm (Fin n)) : HasDensity (I.reindex τ) (f ∘ τ) where
  nonneg j := hf.nonneg (τ j)
  neg j := hf.neg (τ j)
  aemeasurable j := hf.aemeasurable (τ j)
  eq_withDensity j := hf.eq_withDensity (τ j)

/-- Construct a stochastic scheduling instance from nonnegative Lebesgue probability densities
`f_j` supported on `[0, ∞)` with positive finite expected values. -/
noncomputable def Instance.ofDensity {n : ℕ} (w : Fin n → ℝ) (f : Fin n → ℝ → ℝ)
    (hw : ∀ j, 0 < w j) (hf_nonneg : ∀ j x, 0 ≤ f j x) (hf_neg : ∀ j x, x < 0 → f j x = 0)
    (hf_int : ∀ j, Integrable (f j) volume)
    (hf_one : ∀ j, ∫ x in Set.Ioi (0 : ℝ), f j x = 1)
    (hmean_int : ∀ j, Integrable (fun x : ℝ ↦ x * f j x) volume)
    (hmean_pos : ∀ j, 0 < ∫ x in Set.Ioi (0 : ℝ), x * f j x) : Instance n where
  w := w
  P j := volume.withDensity (fun x ↦ ENNReal.ofReal (f j x))
  w_pos := hw
  isProb j := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf_int j) (ae_of_all _ (hf_nonneg j)),
      ← setIntegral_Ioi_zero_eq_integral (hf_neg j), hf_one j, ENNReal.ofReal_one]
  P_nonneg j := by
    rw [withDensity_apply _ measurableSet_Iio]
    have h0 : (fun x : ℝ ↦ ENNReal.ofReal (f j x)) =ᵐ[volume.restrict (Set.Iio (0 : ℝ))]
        fun _ ↦ 0 :=
      (ae_restrict_iff' measurableSet_Iio).mpr
        (ae_of_all _ fun x hx ↦ by simp [hf_neg j x hx])
    rw [lintegral_congr_ae h0, lintegral_zero]
  mean_integrable j := by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff (hf_int j).aemeasurable
      (ae_of_all _ (hf_nonneg j))]
    simpa [mul_comm] using hmean_int j
  mean_pos j := by
    rw [TauCeti.Probability.integral_withDensity_ofReal (hf_int j).aemeasurable
      (ae_of_all _ (hf_nonneg j))]
    have hrew : (∫ x : ℝ, f j x • x) = ∫ x in Set.Ioi (0 : ℝ), x * f j x := by
      rw [← setIntegral_Ioi_zero_eq_integral (fun x hx ↦ by simp [hf_neg j x hx])]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [mul_comm]
    rw [hrew]
    exact hmean_pos j

@[simp]
theorem Instance.ofDensity_w {n : ℕ} (w : Fin n → ℝ) (f : Fin n → ℝ → ℝ)
    (hw : ∀ j, 0 < w j) (hf_nonneg : ∀ j x, 0 ≤ f j x) (hf_neg : ∀ j x, x < 0 → f j x = 0)
    (hf_int : ∀ j, Integrable (f j) volume)
    (hf_one : ∀ j, ∫ x in Set.Ioi (0 : ℝ), f j x = 1)
    (hmean_int : ∀ j, Integrable (fun x : ℝ ↦ x * f j x) volume)
    (hmean_pos : ∀ j, 0 < ∫ x in Set.Ioi (0 : ℝ), x * f j x) :
    (Instance.ofDensity w f hw hf_nonneg hf_neg hf_int hf_one hmean_int hmean_pos).w = w := by
  rfl

theorem hasDensity_ofDensity {n : ℕ} (w : Fin n → ℝ) (f : Fin n → ℝ → ℝ)
    (hw : ∀ j, 0 < w j) (hf_nonneg : ∀ j x, 0 ≤ f j x) (hf_neg : ∀ j x, x < 0 → f j x = 0)
    (hf_int : ∀ j, Integrable (f j) volume)
    (hf_one : ∀ j, ∫ x in Set.Ioi (0 : ℝ), f j x = 1)
    (hmean_int : ∀ j, Integrable (fun x : ℝ ↦ x * f j x) volume)
    (hmean_pos : ∀ j, 0 < ∫ x in Set.Ioi (0 : ℝ), x * f j x) :
    HasDensity (Instance.ofDensity w f hw hf_nonneg hf_neg hf_int hf_one hmean_int hmean_pos) f :=
  ⟨hf_nonneg, hf_neg, fun j ↦ (hf_int j).aemeasurable, fun _ ↦ by rfl⟩

/-- Two-point probability measure placing mass `1 - p` at `a` and mass `p` at `b`. -/
noncomputable def twoPointMeasure (p a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b

theorem twoPointMeasure_def (p a b : ℝ) :
    twoPointMeasure p a b =
      ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b := by
  rfl

theorem twoPointMeasure_apply (p a b : ℝ) (s : Set ℝ) :
    twoPointMeasure p a b s =
      ENNReal.ofReal (1 - p) * Measure.dirac a s + ENNReal.ofReal p * Measure.dirac b s := by
  simp [twoPointMeasure]

theorem isProbabilityMeasure_twoPointMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    IsProbabilityMeasure (twoPointMeasure p a b) := by
  refine ⟨?_⟩
  rw [twoPointMeasure_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
  simp

theorem integrable_twoPointMeasure (p a b : ℝ) (g : ℝ → ℝ) :
    Integrable g (twoPointMeasure p a b) := by
  rw [twoPointMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)

theorem integral_twoPointMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) (g : ℝ → ℝ) :
    ∫ x : ℝ, g x ∂twoPointMeasure p a b = (1 - p) * g a + p * g b := by
  rw [twoPointMeasure_def,
    integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0]

/-! ### Part 3: Static Scheduling Policies, `RND`, `SAM`, Dominance, and `rog` -/

/-- A non-anticipatory randomized static list scheduling policy $\Pi$ on $n$ jobs, assigning to
each instance $I$ a probability distribution (`PMF`) over job permutations $\sigma \in S_n$. -/
@[ext]
structure Algorithm (n : ℕ) where
  /-- Probability mass function over permutations `σ : Equiv.Perm (Fin n)` for instance `I`. -/
  dist : Instance n → PMF (Equiv.Perm (Fin n))

/-- Pairwise ordering probability $\mathbb{P}[\Pi : j \to k]$ that algorithm $\Pi$ schedules job
$j$ before job $k$ on instance $I$. Returns `0` when $j = k$. -/
noncomputable def Algorithm.probOrder {n : ℕ} (A : Algorithm n) (I : Instance n)
    (j k : Fin n) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm j < σ.symm k),
    (A.dist I σ).toReal

theorem Algorithm.probOrder_def {n : ℕ} (A : Algorithm n) (I : Instance n) (j k : Fin n) :
    A.probOrder I j k =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm j < σ.symm k),
        (A.dist I σ).toReal := by
  rfl

@[simp, grind =]
theorem Algorithm.probOrder_self {n : ℕ} (A : Algorithm n) (I : Instance n) (j : Fin n) :
    A.probOrder I j j = 0 := by
  simp [Algorithm.probOrder_def]

theorem Algorithm.sum_toReal_dist_eq_one {n : ℕ} (A : Algorithm n) (I : Instance n) :
    ∑ σ : Equiv.Perm (Fin n), (A.dist I σ).toReal = 1 := by
  have htsum : ∑ σ : Equiv.Perm (Fin n), A.dist I σ = 1 := by
    simpa [tsum_fintype] using (A.dist I).tsum_coe
  have hfin : ∀ σ : Equiv.Perm (Fin n), A.dist I σ ≠ ⊤ := fun σ ↦
    ((A.dist I).coe_le_one σ).trans_lt ENNReal.one_lt_top |>.ne
  rw [← ENNReal.toReal_sum (fun σ _ ↦ hfin σ), htsum, ENNReal.toReal_one]

theorem Algorithm.probOrder_nonneg {n : ℕ} (A : Algorithm n) (I : Instance n) (j k : Fin n) :
    0 ≤ A.probOrder I j k :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem Algorithm.probOrder_le_one {n : ℕ} (A : Algorithm n) (I : Instance n) (j k : Fin n) :
    A.probOrder I j k ≤ 1 := by
  rw [Algorithm.probOrder_def, ← A.sum_toReal_dist_eq_one I]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg

theorem Algorithm.probOrder_add_probOrder_eq_one {n : ℕ} (A : Algorithm n) (I : Instance n)
    {j k : Fin n} (hjk : j ≠ k) : A.probOrder I j k + A.probOrder I k j = 1 := by
  rw [Algorithm.probOrder_def, Algorithm.probOrder_def]
  have hunion : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm j < σ.symm k) ∪
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm k < σ.symm j) = Finset.univ := by
    ext σ; simp [lt_or_gt_of_ne (σ.symm.injective.ne hjk)]
  have hdisj : Disjoint (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm j < σ.symm k))
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.symm k < σ.symm j)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  rw [← Finset.sum_union hdisj, hunion, A.sum_toReal_dist_eq_one I]

/-- Expected total weighted completion time
$\mathrm{cost}_I(\Pi) = \mathbb{E}_{\sigma \sim \Pi(I)} \mathbb{E}_{p \sim P}
[\sum_j w_j C_j^\sigma(p)]$. -/
noncomputable def cost {n : ℕ} (I : Instance n) (A : Algorithm n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n),
    (A.dist I σ).toReal * ∫ p : Fin n → ℝ, scheduleCost I.w p σ ∂I.jointMeasure

theorem cost_def {n : ℕ} (I : Instance n) (A : Algorithm n) :
    cost I A = ∑ σ : Equiv.Perm (Fin n),
      (A.dist I σ).toReal * ∫ p : Fin n → ℝ, scheduleCost I.w p σ ∂I.jointMeasure := by
  rfl

/-- Minimum possible expected total weighted completion time $L_I$, achieved by Rothkopf's WSEPT
order (non-increasing ratios $w_j / \mathbb{E}[P_j]$). -/
noncomputable def optCost {n : ℕ} (I : Instance n) : ℝ := wsptCost I.w I.expectedProcTime

theorem optCost_def {n : ℕ} (I : Instance n) :
    optCost I = wsptCost I.w I.expectedProcTime := by
  rfl

/-- Maximum possible expected total weighted completion time $H_I$, achieved by reverse WSEPT
order. -/
noncomputable def maxCost {n : ℕ} (I : Instance n) : ℝ :=
  maxScheduleCost I.w I.expectedProcTime

theorem maxCost_def {n : ℕ} (I : Instance n) :
    maxCost I = maxScheduleCost I.w I.expectedProcTime := by
  rfl

/-- Expected regret $\mathrm{cost}_I(\Pi) - L_I$ of algorithm $\Pi$ relative to the optimal
non-anticipatory policy $L_I$. -/
noncomputable def expectedRegret {n : ℕ} (I : Instance n) (A : Algorithm n) : ℝ :=
  cost I A - optCost I

theorem expectedRegret_def {n : ℕ} (I : Instance n) (A : Algorithm n) :
    expectedRegret I A = cost I A - optCost I := by
  rfl

/-- Offline optimal expected cost $\mathbb{E}_{p \sim P}[\mathrm{WSPT}(p)]$. -/
noncomputable def offlineOptCost {n : ℕ} (I : Instance n) : ℝ :=
  ∫ p : Fin n → ℝ, wsptCost I.w p ∂I.jointMeasure

theorem offlineOptCost_def {n : ℕ} (I : Instance n) :
    offlineOptCost I = ∫ p : Fin n → ℝ, wsptCost I.w p ∂I.jointMeasure := by
  rfl

/-- The uniform random schedule algorithm $\mathrm{RND}$ picking each of the $n!$ permutations with
probability $1 / n!$. -/
noncomputable def RND {n : ℕ} : Algorithm n where
  dist _ := PMF.ofFintype (fun _ : Equiv.Perm (Fin n) ↦
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h0 : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _))

theorem RND_dist_apply {n : ℕ} (I : Instance n) (σ : Equiv.Perm (Fin n)) :
    RND.dist I σ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ := by
  rw [RND]
  dsimp only
  rw [PMF.ofFintype_apply]

/-- Deterministic single-sample schedule `samPerm w p'` ordering jobs by WSPT on sample `p'`. -/
noncomputable def samPerm {n : ℕ} (w p' : Fin n → ℝ) : Equiv.Perm (Fin n) := wsptPerm w p'

theorem samPerm_def {n : ℕ} (w p' : Fin n → ℝ) : samPerm w p' = wsptPerm w p' := by
  rfl

/-- Measurability of the region `{p' | wsptPerm w p' = σ}` via `Tuple.eq_sort_iff`. -/
theorem measurableSet_wsptPerm_eq {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {p' : Fin n → ℝ | wsptPerm w p' = σ} := by
  have heq : {p' : Fin n → ℝ | wsptPerm w p' = σ} =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j),
        {p' : Fin n → ℝ | p' (σ i) / w (σ i) ≤ p' (σ j) / w (σ j)}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j ∧ ¬ σ i ≤ σ j),
        {p' : Fin n → ℝ | p' (σ i) / w (σ i) ≠ p' (σ j) / w (σ j)}) := by
    ext p'
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq_comm, wsptPerm_def, Tuple.eq_sort_iff]
    constructor
    · rintro ⟨hmono, hstab⟩
      refine ⟨fun i j hij ↦ hmono hij, fun i j ⟨hij, hn⟩ heq' ↦ hn (hstab hij heq')⟩
    · rintro ⟨hmono, hne⟩
      refine ⟨fun _ _ hij ↦ hmono _ _ hij, fun _ _ hij heq' ↦ ?_⟩
      by_contra hnot
      exact hne _ _ ⟨hij, hnot⟩ heq'
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le ((measurable_pi_apply (σ i)).div_const _)
      ((measurable_pi_apply (σ j)).div_const _)
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (measurableSet_eq_fun ((measurable_pi_apply (σ i)).div_const _)
      ((measurable_pi_apply (σ j)).div_const _)).compl

/-- The single-sample WSPT scheduling algorithm $\mathrm{SAM}$, which draws one sample
$p' \sim \prod_j P_j$ and schedules jobs in WSPT order `samPerm I.w p'`. -/
noncomputable def SAM {n : ℕ} : Algorithm n where
  dist I := PMF.ofFintype (fun σ : Equiv.Perm (Fin n) ↦
    I.jointMeasure {p' : Fin n → ℝ | samPerm I.w p' = σ}) (by
    have hprob := isProbabilityMeasure_jointMeasure I
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Equiv.Perm (Fin n)))
        (fun σ ↦ {p' : Fin n → ℝ | samPerm I.w p' = σ}) := by
      intro σ _ τ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro p' h1 h2
      exact hne (h1.symm.trans h2)
    have hmeas : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        MeasurableSet {p' : Fin n → ℝ | samPerm I.w p' = σ} :=
      fun σ _ ↦ measurableSet_wsptPerm_eq I.w σ
    rw [← measure_biUnion_finset hdisj hmeas]
    have hunion : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        {p' : Fin n → ℝ | samPerm I.w p' = σ}) = Set.univ := by
      ext p'; simp
    rw [hunion, measure_univ])

theorem SAM_dist_apply {n : ℕ} (I : Instance n) (σ : Equiv.Perm (Fin n)) :
    SAM.dist I σ = I.jointMeasure {p' : Fin n → ℝ | samPerm I.w p' = σ} := by
  rw [SAM]
  dsimp only
  rw [PMF.ofFintype_apply]

/-- Dominance preorder $\Pi \le_{\mathcal{I}} \Pi'$ on scheduling algorithms over a family of
problem instances $\mathcal{I}$: $\mathrm{cost}_I(\Pi) \le \mathrm{cost}_I(\Pi')$ for all
$I \in \mathcal{I}$. -/
def AlgLe {n : ℕ} (ℐ : Set (Instance n)) (A A' : Algorithm n) : Prop :=
  ∀ I ∈ ℐ, cost I A ≤ cost I A'

theorem algLe_def {n : ℕ} (ℐ : Set (Instance n)) (A A' : Algorithm n) :
    AlgLe ℐ A A' = (∀ I ∈ ℐ, cost I A ≤ cost I A') := by
  rfl

@[simp, grind =]
theorem algLe_iff {n : ℕ} (ℐ : Set (Instance n)) (A A' : Algorithm n) :
    AlgLe ℐ A A' ↔ ∀ I ∈ ℐ, cost I A ≤ cost I A' := by
  rfl

@[refl]
theorem AlgLe.refl {n : ℕ} (ℐ : Set (Instance n)) (A : Algorithm n) : AlgLe ℐ A A :=
  fun _ _ ↦ le_rfl

theorem AlgLe.trans {n : ℕ} {ℐ : Set (Instance n)} {A₁ A₂ A₃ : Algorithm n}
    (h12 : AlgLe ℐ A₁ A₂) (h23 : AlgLe ℐ A₂ A₃) : AlgLe ℐ A₁ A₃ :=
  fun I hI ↦ le_trans (h12 I hI) (h23 I hI)

/-- Relative optimality gap $\mathrm{rog}_I(\Pi) = (\mathrm{cost}_I(\Pi) - L_I) / (H_I - L_I)$
on instance $I$. When $L_I = H_I$, division by zero evaluates to `0`. -/
noncomputable def rog {n : ℕ} (I : Instance n) (A : Algorithm n) : ℝ :=
  (cost I A - optCost I) / (maxCost I - optCost I)

theorem rog_def {n : ℕ} (I : Instance n) (A : Algorithm n) :
    rog I A = (cost I A - optCost I) / (maxCost I - optCost I) := by
  rfl

@[simp, grind =]
theorem rog_apply {n : ℕ} (I : Instance n) (A : Algorithm n) :
    rog I A = (cost I A - optCost I) / (maxCost I - optCost I) := by
  rfl

/-- Worst-case relative optimality gap
$\mathrm{rog}_{\mathcal{I}}(\Pi) = \sup_{I \in \mathcal{I}} \mathrm{rog}_I(\Pi)$ over an
instance family $\mathcal{I}$. -/
noncomputable def rogSet {n : ℕ} (ℐ : Set (Instance n)) (A : Algorithm n) : ℝ :=
  sSup ((fun I ↦ rog I A) '' ℐ)

theorem rogSet_def {n : ℕ} (ℐ : Set (Instance n)) (A : Algorithm n) :
    rogSet ℐ A = sSup ((fun I ↦ rog I A) '' ℐ) := by
  rfl

@[simp, grind =]
theorem rogSet_apply {n : ℕ} (ℐ : Set (Instance n)) (A : Algorithm n) :
    rogSet ℐ A = sSup ((fun I ↦ rog I A) '' ℐ) := by
  rfl

end Papers.arxiv_2308_11461
