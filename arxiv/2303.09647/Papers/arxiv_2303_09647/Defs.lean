module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Ubl, Benjamin D. Robinson, Matthew
   T. Hale, "Anomaly Search Over Many Sequences With Switching Costs", arXiv:2303.09647 (v1),
   https://arxiv.org/abs/2303.09647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Process.HittingTime
public import PaperLib.Statistics.Sequential.WaldIdentity

/-!
# Definitions for Anomaly Search Over Many Sequences With Switching Costs

Core sequential-analysis, multi-stream switching-cost, algorithmic, and Brownian-motion
approximate-cost definitions on canonical `MeasureTheory.Measure`, `MeasureTheory.llr`, and
`InformationTheory.klDiv` carriers for Matthew Ubl, Benjamin D. Robinson, and Matthew T. Hale,
*Anomaly Search Over Many Sequences With Switching Costs* (`arXiv:2303.09647v1`).

## Main declarations

* `Papers.«arxiv-2303.09647».priorExpectation`: prior-weighted expectation
  `π * e₁ + (1 - π) * e₀` under nominal hypothesis `H₀` and target hypothesis `H₁`.
* `Papers.«arxiv-2303.09647».stageStatistic`, `stageStoppingTime`, `stageTargetEvent`,
  `stageNominalEvent`, `stageFPR`, `stageFNR`: single-stage cumulative log-likelihood-ratio
  statistic, exit time from `[γL, γU)`, decision events, and stage-wise error probabilities `α, β`.
* `Papers.«arxiv-2303.09647».firstTargetIdx`, `streamsVisited`, `totalObservationsENNReal`,
  `totalObservations`, `totalSwitchingCost`, `falseAlarmEvent`, `streamMixtureMeasure`:
  multi-sequence search stopping stream `k_τ`, observation count `τ`, cumulative switching cost
  `s`, false-alarm event `{H^{k_τ} = H₀}`, and single-stream Bayesian mixture law for Problem 1.
* `Papers.«arxiv-2303.09647».AlgState`, `algInitState`, `algHalted`, `algStep`: state transition
  model of Algorithm 1 (`Quickest Search Algorithm with Switching Costs`).
* `Papers.«arxiv-2303.09647».bmAlpha`, `bmBeta`, `bmStageStoppingTimeApprox`,
  `expectedStreamsFromRates`, `falseAlarmFromRates`, `costTerm1`, `costTerm2`, `costTerm3`,
  `costApprox`, `measureCostApprox`, `deltaUStar`, `gammaUStar`, `strongConvexityModulus`,
  `deltaLStationaryLHS`: Brownian-motion approximate cost `C(δL, δU)` and Problem 2 quantities.

## Source correspondence

* Preliminaries & Problem Setup: `main.tex` lines 197–218
  (`[label=sec:prelim]`).
* Problem 1 & stage-wise sequential model: `main.tex` lines 220–286
  (`[label=sec:probstate]`, `[label=prob1]`, `[label=eqn:optprob]`, `[label=eqn:constraint]`,
  `[label=eqn:alphagamma]`).
* Brownian-motion cost & Problem 2: `main.tex` lines 287–356
  (`[label=eqn:switchesalphabeta]`, `[label=eqn:cost]`, `[label=approxprob]`, `[label=prop1]`,
  `[label=prop2]`).
* Algorithm 1: `main.tex` lines 362–382 (`[label=alg1]`).

## Formalization notes

See `Papers/arxiv-2303.09647/README.md` (`## Formalization Notes`) for Proposition 2 boundary
and proof-limit notes.
-/

public section

namespace Papers.arxiv_2303_09647

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

/-! ### Prior-weighted expectation and KL divergence helpers -/

/-- Prior-weighted combination `π * e₁ + (1 - π) * e₀` corresponding to
`E_{π̂}[·] = π̂ E₁[·] + (1 - π̂) E₀[·]` in Section II-A. -/
def priorExpectation (π e₀ e₁ : ℝ) : ℝ :=
  π * e₁ + (1 - π) * e₀

theorem priorExpectation_def (π e₀ e₁ : ℝ) :
    priorExpectation π e₀ e₁ = π * e₁ + (1 - π) * e₀ := by rfl

@[simp]
theorem priorExpectation_zero (e₀ e₁ : ℝ) :
    priorExpectation 0 e₀ e₁ = e₀ := by
  simp [priorExpectation]

@[simp]
theorem priorExpectation_one (e₀ e₁ : ℝ) :
    priorExpectation 1 e₀ e₁ = e₁ := by
  simp [priorExpectation]

@[simp]
theorem priorExpectation_self (π e : ℝ) :
    priorExpectation π e e = e := by
  rw [priorExpectation_def]
  ring

/-! ### Single-stage sequential log-likelihood-ratio test -/

section SingleStage

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳]

/-- Per-observation log-likelihood ratio `log (dμ₁ / dμ₀)(X n ω)` for a single stream. -/
noncomputable def stageIncrement (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) : ℝ :=
  llr μ₁ μ₀ (X n ω)

theorem stageIncrement_def (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    stageIncrement μ₀ μ₁ X n ω = llr μ₁ μ₀ (X n ω) := by rfl

theorem stageIncrement_apply (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    stageIncrement μ₀ μ₁ X n ω = llr μ₁ μ₀ (X n ω) := by rfl

/-- Cumulative log-likelihood-ratio statistic `Λ_t = ∑_{j < t} log (dμ₁ / dμ₀)(X_j)` of a single
stage, initialized at `Λ_0 = 0`. -/
noncomputable def stageStatistic (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) : ℝ :=
  partialSumProcess (stageIncrement μ₀ μ₁ X) n ω

theorem stageStatistic_def (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    stageStatistic μ₀ μ₁ X n ω = partialSumProcess (stageIncrement μ₀ μ₁ X) n ω := by rfl

@[simp]
theorem stageStatistic_zero (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (ω : Ω) :
    stageStatistic μ₀ μ₁ X 0 ω = 0 :=
  partialSumProcess_zero _ ω

@[simp]
theorem stageStatistic_succ (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    stageStatistic μ₀ μ₁ X (n + 1) ω = stageStatistic μ₀ μ₁ X n ω + llr μ₁ μ₀ (X n ω) :=
  partialSumProcess_succ _ n ω

theorem stageStatistic_eq_sum_range (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω) :
    stageStatistic μ₀ μ₁ X n ω = ∑ j ∈ Finset.range n, llr μ₁ μ₀ (X j ω) := by
  rw [stageStatistic, partialSumProcess_def]
  rfl

/-- Stage-wise stopping time `t̂ = inf {n ∈ ℕ | Λ_n ∉ [γL, γU)}` in `WithTop ℕ` at which the
observer exits the continuation interval `[γL, γU)`. -/
noncomputable def stageStoppingTime (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | stageStatistic μ₀ μ₁ X n ω ∉ Set.Ico γL γU})

theorem stageStoppingTime_def (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) :
    stageStoppingTime μ₀ μ₁ X γL γU ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {n : ℕ | stageStatistic μ₀ μ₁ X n ω ∉ Set.Ico γL γU}) := by rfl

/-- Identification of `stageStoppingTime` with `MeasureTheory.hittingAfter` for `(Ico γL γU)ᶜ`. -/
theorem stageStoppingTime_eq_hittingAfter (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (γL γU : ℝ) :
    stageStoppingTime μ₀ μ₁ X γL γU =
      hittingAfter (stageStatistic μ₀ μ₁ X) (Set.Ico γL γU)ᶜ 0 := by
  classical
  ext ω
  rw [stageStoppingTime, hittingAfter_def]
  simp only [Nat.zero_le, true_and, mem_compl_iff]
  split_ifs with hex
  · refine le_antisymm (sInf_le ⟨_, Nat.sInf_mem hex, rfl⟩) (le_sInf ?_)
    rintro _ ⟨m, hm, rfl⟩
    exact WithTop.coe_le_coe.mpr (Nat.sInf_le hm)
  · have hemp : {n : ℕ | stageStatistic μ₀ μ₁ X n ω ∉ Set.Ico γL γU} = ∅ :=
      Set.eq_empty_of_forall_notMem fun n hn ↦ hex ⟨n, hn⟩
    rw [hemp, image_empty, sInf_empty]

/-- Stage event `{t̂ < ∞ ∧ γU ≤ Λ_{t̂}}` on which the current stream is declared a target. -/
noncomputable def stageTargetEvent (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (γL γU : ℝ) : Set Ω :=
  {ω | stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤ ∧
    γU ≤ stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω}

theorem stageTargetEvent_def (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (γL γU : ℝ) :
    stageTargetEvent μ₀ μ₁ X γL γU =
      {ω | stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤ ∧
        γU ≤ stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω} := by rfl

theorem mem_stageTargetEvent_iff {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} {γL γU : ℝ} {ω : Ω} :
    ω ∈ stageTargetEvent μ₀ μ₁ X γL γU ↔
      stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤ ∧
        γU ≤ stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω := by rfl

/-- Stage event `{t̂ < ∞ ∧ Λ_{t̂} < γL}` on which the current stream is declared nominal and the
observer switches to the next stream. -/
noncomputable def stageNominalEvent (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (γL γU : ℝ) : Set Ω :=
  {ω | stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤ ∧
    stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω < γL}

theorem stageNominalEvent_def (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (γL γU : ℝ) :
    stageNominalEvent μ₀ μ₁ X γL γU =
      {ω | stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤ ∧
        stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω < γL} := by rfl

theorem mem_stageNominalEvent_iff {μ₀ μ₁ : Measure 𝒳} {X : ℕ → Ω → 𝒳} {γL γU : ℝ} {ω : Ω} :
    ω ∈ stageNominalEvent μ₀ μ₁ X γL γU ↔
      stageStoppingTime μ₀ μ₁ X γL γU ω ≠ ⊤ ∧
        stoppedValue (stageStatistic μ₀ μ₁ X) (stageStoppingTime μ₀ μ₁ X γL γU) ω < γL := by rfl

/-- Stage-wise false-positive rate `α = P₀(Λ_{t̂} ≥ γU)` under the nominal law `P₀`. -/
noncomputable def stageFPR {mΩ : MeasurableSpace Ω} (P₀ : Measure Ω)
    (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (γL γU : ℝ) : ℝ :=
  P₀.real (stageTargetEvent μ₀ μ₁ X γL γU)

theorem stageFPR_def {mΩ : MeasurableSpace Ω} (P₀ : Measure Ω)
    (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (γL γU : ℝ) :
    stageFPR P₀ μ₀ μ₁ X γL γU = P₀.real (stageTargetEvent μ₀ μ₁ X γL γU) := by rfl

/-- Stage-wise false-negative rate `β = P₁(Λ_{t̂} < γL)` under the target law `P₁`. -/
noncomputable def stageFNR {mΩ : MeasurableSpace Ω} (P₁ : Measure Ω)
    (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (γL γU : ℝ) : ℝ :=
  P₁.real (stageNominalEvent μ₀ μ₁ X γL γU)

theorem stageFNR_def {mΩ : MeasurableSpace Ω} (P₁ : Measure Ω)
    (μ₀ μ₁ : Measure 𝒳) (X : ℕ → Ω → 𝒳) (γL γU : ℝ) :
    stageFNR P₁ μ₀ μ₁ X γL γU = P₁.real (stageNominalEvent μ₀ μ₁ X γL γU) := by rfl

end SingleStage

/-! ### Multi-sequence anomaly search with switching costs and Algorithm 1 -/

section MultiStream

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳]

/-- Zero-based index `inf {k ∈ ℕ | stream k is declared a target}` in `WithTop ℕ`. When finite,
this equals the number of stream switches `k_τ - 1` incurred before termination. -/
noncomputable def firstTargetIdx (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | ω ∈ stageTargetEvent μ₀ μ₁ (X k) γL γU})

theorem firstTargetIdx_def (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) :
    firstTargetIdx μ₀ μ₁ X γL γU ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) ''
        {k : ℕ | ω ∈ stageTargetEvent μ₀ μ₁ (X k) γL γU}) := by rfl

/-- One-based count `k_τ = firstTargetIdx + 1` in `WithTop ℕ` of streams visited up to and
including the declared target stream. -/
noncomputable def streamsVisited (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) : WithTop ℕ :=
  firstTargetIdx μ₀ μ₁ X γL γU ω + 1

theorem streamsVisited_def (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) :
    streamsVisited μ₀ μ₁ X γL γU ω = firstTargetIdx μ₀ μ₁ X γL γU ω + 1 := by rfl

/-- Extended-nonnegative total observation count `τ = ∑_{k ≤ firstTargetIdx} t̂_k` in `ℝ≥0∞`
across all stages visited up to termination. -/
noncomputable def totalObservationsENNReal (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, {ω' : Ω | (k : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω'}.indicator
    (fun ω' ↦ ENat.toENNReal (stageStoppingTime μ₀ μ₁ (X k) γL γU ω')) ω

theorem totalObservationsENNReal_def (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) :
    totalObservationsENNReal μ₀ μ₁ X γL γU ω =
      ∑' k : ℕ, {ω' : Ω | (k : WithTop ℕ) ≤ firstTargetIdx μ₀ μ₁ X γL γU ω'}.indicator
        (fun ω' ↦ ENat.toENNReal (stageStoppingTime μ₀ μ₁ (X k) γL γU ω')) ω := by rfl

/-- Real-valued total observation count `τ = ∑_{k = 0}^{k_τ - 1} t̂_k` on terminating trajectories
where `firstTargetIdx` and all visited stage stopping times are finite. -/
noncomputable def totalObservations (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range ((firstTargetIdx μ₀ μ₁ X γL γU ω).untopA + 1),
    (((stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA : ℕ) : ℝ)

theorem totalObservations_def (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) :
    totalObservations μ₀ μ₁ X γL γU ω =
      ∑ k ∈ Finset.range ((firstTargetIdx μ₀ μ₁ X γL γU ω).untopA + 1),
        (((stageStoppingTime μ₀ μ₁ (X k) γL γU ω).untopA : ℕ) : ℝ) := by rfl

/-- Total switching cost `s = ∑_{k < k_τ - 1} λ_k` incurred before the search terminates on a
declared target stream (Problem 1). -/
noncomputable def totalSwitchingCost (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (switchCost : ℕ → Ω → ℝ) (γL γU : ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (firstTargetIdx μ₀ μ₁ X γL γU ω).untopA, switchCost k ω

theorem totalSwitchingCost_def (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (switchCost : ℕ → Ω → ℝ) (γL γU : ℝ) (ω : Ω) :
    totalSwitchingCost μ₀ μ₁ X switchCost γL γU ω =
      ∑ k ∈ Finset.range (firstTargetIdx μ₀ μ₁ X γL γU ω).untopA, switchCost k ω := by rfl

/-- Overall false-alarm event `{H^{k_τ} = H₀}` on which the search terminates at a stream `k`
whose true hypothesis is nominal (`H k ω = false`) and every earlier stream `j < k` exited below
`γL` (declared nominal) rather than failing to terminate. -/
noncomputable def falseAlarmEvent (μ₀ μ₁ : Measure 𝒳) (H : ℕ → Ω → Bool)
    (X : ℕ → ℕ → Ω → 𝒳) (γL γU : ℝ) : Set Ω :=
  {ω | ∃ k : ℕ, (∀ j < k, ω ∈ stageNominalEvent μ₀ μ₁ (X j) γL γU) ∧
    ω ∈ stageTargetEvent μ₀ μ₁ (X k) γL γU ∧ H k ω = false}

theorem falseAlarmEvent_def (μ₀ μ₁ : Measure 𝒳) (H : ℕ → Ω → Bool)
    (X : ℕ → ℕ → Ω → 𝒳) (γL γU : ℝ) :
    falseAlarmEvent μ₀ μ₁ H X γL γU =
      {ω | ∃ k : ℕ, (∀ j < k, ω ∈ stageNominalEvent μ₀ μ₁ (X j) γL γU) ∧
        ω ∈ stageTargetEvent μ₀ μ₁ (X k) γL γU ∧ H k ω = false} := by rfl

theorem mem_falseAlarmEvent_iff {μ₀ μ₁ : Measure 𝒳} {H : ℕ → Ω → Bool}
    {X : ℕ → ℕ → Ω → 𝒳} {γL γU : ℝ} {ω : Ω} :
    ω ∈ falseAlarmEvent μ₀ μ₁ H X γL γU ↔
      ∃ k : ℕ, (∀ j < k, ω ∈ stageNominalEvent μ₀ μ₁ (X j) γL γU) ∧
        ω ∈ stageTargetEvent μ₀ μ₁ (X k) γL γU ∧ H k ω = false := by rfl

/-- Canonical Bayesian joint law on `Bool × (ℕ → 𝒳)` of a single data stream's hypothesis flag
(`false` for nominal `H₀` with probability `1 - π`, `true` for target `H₁` with probability `π`)
and its i.i.d. observation sequence (`Measure.infinitePi (fun _ ↦ μ₀)` under `H₀`,
`Measure.infinitePi (fun _ ↦ μ₁)` under `H₁`). -/
noncomputable def streamMixtureMeasure (μ₀ μ₁ : Measure 𝒳) (π : ℝ) :
    Measure (Bool × (ℕ → 𝒳)) :=
  ENNReal.ofReal (1 - π) • (Measure.dirac false).prod (Measure.infinitePi fun _ : ℕ ↦ μ₀) +
    ENNReal.ofReal π • (Measure.dirac true).prod (Measure.infinitePi fun _ : ℕ ↦ μ₁)

theorem streamMixtureMeasure_def (μ₀ μ₁ : Measure 𝒳) (π : ℝ) :
    streamMixtureMeasure μ₀ μ₁ π =
      ENNReal.ofReal (1 - π) • (Measure.dirac false).prod (Measure.infinitePi fun _ : ℕ ↦ μ₀) +
        ENNReal.ofReal π • (Measure.dirac true).prod (Measure.infinitePi fun _ : ℕ ↦ μ₁) := by rfl

/-- Execution state `(streamIdx, stageObs, totalObs, stat)` of Algorithm 1 (`alg1`), tracking the
zero-based stream index `k - 1`, observations taken in the current stream, total observations `t`,
and current cumulative log-likelihood ratio `Λ^k_t`. -/
@[ext]
structure AlgState where
  /-- Zero-based index `k - 1` of the currently sampled data stream. -/
  streamIdx : ℕ
  /-- Number of observations already taken from the current stream `streamIdx`. -/
  stageObs : ℕ
  /-- Total number of observations `t` taken across all streams so far. -/
  totalObs : ℕ
  /-- Current stage log-likelihood-ratio statistic `Λ^k_t`. -/
  stat : ℝ

/-- Initial state `t = 0, Λ¹_0 = 0, k = 1` (`streamIdx = 0`) of Algorithm 1
(`main.tex` line 369). -/
def algInitState : AlgState :=
  { streamIdx := 0, stageObs := 0, totalObs := 0, stat := 0 }

theorem algInitState_def :
    algInitState = { streamIdx := 0, stageObs := 0, totalObs := 0, stat := 0 } := by rfl

@[simp] theorem algInitState_streamIdx : algInitState.streamIdx = 0 := by rfl
@[simp] theorem algInitState_stageObs : algInitState.stageObs = 0 := by rfl
@[simp] theorem algInitState_totalObs : algInitState.totalObs = 0 := by rfl
@[simp] theorem algInitState_stat : algInitState.stat = 0 := by rfl

/-- Termination predicate `γU ≤ st.stat` of the `while Λ^k_t < γU` loop in Algorithm 1. -/
def algHalted (γU : ℝ) (st : AlgState) : Prop :=
  γU ≤ st.stat

@[simp]
theorem algHalted_iff (γU : ℝ) (st : AlgState) :
    algHalted γU st ↔ γU ≤ st.stat := by rfl

/-- Single loop transition of Algorithm 1 (`main.tex` lines 370–379): halts as a fixed point once
`γU ≤ stat`; if `γL ≤ stat < γU`, observes `X streamIdx stageObs` and updates `stat` and
`totalObs`; if `stat < γL`, increments `streamIdx` and resets `stageObs` and `stat` to `0`. -/
noncomputable def algStep (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) (st : AlgState) : AlgState :=
  if γU ≤ st.stat then
    st
  else if γL ≤ st.stat then
    { streamIdx := st.streamIdx
      stageObs := st.stageObs + 1
      totalObs := st.totalObs + 1
      stat := st.stat + llr μ₁ μ₀ (X st.streamIdx st.stageObs ω) }
  else
    { streamIdx := st.streamIdx + 1
      stageObs := 0
      totalObs := st.totalObs
      stat := 0 }

theorem algStep_def (μ₀ μ₁ : Measure 𝒳) (X : ℕ → ℕ → Ω → 𝒳)
    (γL γU : ℝ) (ω : Ω) (st : AlgState) :
    algStep μ₀ μ₁ X γL γU ω st =
      if γU ≤ st.stat then st
      else if γL ≤ st.stat then
        { streamIdx := st.streamIdx
          stageObs := st.stageObs + 1
          totalObs := st.totalObs + 1
          stat := st.stat + llr μ₁ μ₀ (X st.streamIdx st.stageObs ω) }
      else
        { streamIdx := st.streamIdx + 1, stageObs := 0,
          totalObs := st.totalObs, stat := 0 } := by rfl

@[simp]
theorem algStep_of_halted {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳}
    {γL γU : ℝ} {ω : Ω} {st : AlgState} (h : γU ≤ st.stat) :
    algStep μ₀ μ₁ X γL γU ω st = st := by
  simp [algStep, h]

theorem algStep_of_mem_Ico {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳}
    {γL γU : ℝ} {ω : Ω} {st : AlgState} (hL : γL ≤ st.stat) (hU : st.stat < γU) :
    algStep μ₀ μ₁ X γL γU ω st =
      { streamIdx := st.streamIdx
        stageObs := st.stageObs + 1
        totalObs := st.totalObs + 1
        stat := st.stat + llr μ₁ μ₀ (X st.streamIdx st.stageObs ω) } := by
  rw [algStep_def]
  have hnotU : ¬ γU ≤ st.stat := not_le.mpr hU
  simp [hnotU, hL]

theorem algStep_of_lt {μ₀ μ₁ : Measure 𝒳} {X : ℕ → ℕ → Ω → 𝒳}
    {γL γU : ℝ} {ω : Ω} {st : AlgState} (hL : st.stat < γL) (hLU : γL ≤ γU) :
    algStep μ₀ μ₁ X γL γU ω st =
      { streamIdx := st.streamIdx + 1, stageObs := 0, totalObs := st.totalObs, stat := 0 } := by
  rw [algStep_def]
  have hnotU : ¬ γU ≤ st.stat := not_le.mpr (lt_of_lt_of_le hL hLU)
  have hnotL : ¬ γL ≤ st.stat := not_le.mpr hL
  simp [hnotU, hnotL]

end MultiStream

/-! ### Brownian-motion approximate cost and Problem 2 quantities -/

/-- Brownian-motion / zero-overshoot approximation to `E_{π̂}[t̂]` (`eqn:alphagamma`, Eq. (8)). -/
noncomputable def bmStageStoppingTimeApprox (π D₀ D₁ α β γL γU : ℝ) : ℝ :=
  (1 - π) * ((α * γU + (1 - α) * γL) / (-D₀)) + π * (((1 - β) * γU + β * γL) / D₁)

theorem bmStageStoppingTimeApprox_def (π D₀ D₁ α β γL γU : ℝ) :
    bmStageStoppingTimeApprox π D₀ D₁ α β γL γU =
      (1 - π) * ((α * γU + (1 - α) * γL) / (-D₀)) +
        π * (((1 - β) * γU + β * γL) / D₁) := by rfl

/-- Expected number of streams visited `1 / ((1 - π̂) α + π̂ (1 - β))` as a function of stage error
rates `α, β` (`eqn:switchesalphabeta`, Eq. (9)). -/
noncomputable def expectedStreamsFromRates (π α β : ℝ) : ℝ :=
  1 / ((1 - π) * α + π * (1 - β))

theorem expectedStreamsFromRates_def (π α β : ℝ) :
    expectedStreamsFromRates π α β = 1 / ((1 - π) * α + π * (1 - β)) := by rfl

/-- Overall false-alarm probability `(1 - π̂) α / ((1 - π̂) α + π̂ (1 - β))` as a function of stage
error rates `α, β` (`main.tex` line 317). -/
noncomputable def falseAlarmFromRates (π α β : ℝ) : ℝ :=
  (1 - π) * α / ((1 - π) * α + π * (1 - β))

theorem falseAlarmFromRates_def (π α β : ℝ) :
    falseAlarmFromRates π α β = (1 - π) * α / ((1 - π) * α + π * (1 - β)) := by rfl

/-- Brownian-motion approximate stage false-positive rate `α ≈ (1 - δL) / (δU - δL)` obtained by
inverting `δL = β / (1 - α)` and `δU = (1 - β) / α` (`main.tex` line 299). -/
noncomputable def bmAlpha (δL δU : ℝ) : ℝ :=
  (1 - δL) / (δU - δL)

theorem bmAlpha_def (δL δU : ℝ) :
    bmAlpha δL δU = (1 - δL) / (δU - δL) := by rfl

/-- Brownian-motion approximate stage false-negative rate `β ≈ δL * (δU - 1) / (δU - δL)`
(`main.tex` line 299). -/
noncomputable def bmBeta (δL δU : ℝ) : ℝ :=
  δL * ((δU - 1) / (δU - δL))

theorem bmBeta_def (δL δU : ℝ) :
    bmBeta δL δU = δL * ((δU - 1) / (δU - δL)) := by rfl

/-- Nominal-stream observation-cost term `C₁(δL, δU)` of Eq. (10) (`main.tex` lines 304, 349). -/
noncomputable def costTerm1 (π D₀ δL δU : ℝ) : ℝ :=
  ((1 - π) / (-D₀)) *
    ((Real.log δU + ((δU - 1) / (1 - δL)) * Real.log δL) / (1 + π * (δU - 1)))

theorem costTerm1_def (π D₀ δL δU : ℝ) :
    costTerm1 π D₀ δL δU =
      ((1 - π) / (-D₀)) *
        ((Real.log δU + ((δU - 1) / (1 - δL)) * Real.log δL) / (1 + π * (δU - 1))) := by rfl

/-- Target-stream observation-cost term `C₂(δL, δU)` of Eq. (10) (`main.tex` lines 304, 349). -/
noncomputable def costTerm2 (π D₁ δL δU : ℝ) : ℝ :=
  (π / D₁) *
    ((δU * Real.log δU + δL * ((δU - 1) / (1 - δL)) * Real.log δL) / (1 + π * (δU - 1)))

theorem costTerm2_def (π D₁ δL δU : ℝ) :
    costTerm2 π D₁ δL δU =
      (π / D₁) *
        ((δU * Real.log δU + δL * ((δU - 1) / (1 - δL)) * Real.log δL) /
          (1 + π * (δU - 1))) := by rfl

/-- Switching-cost term `C₃(δL, δU)` of Eq. (10) (`main.tex` lines 305, 349). -/
noncomputable def costTerm3 (π bl δL δU : ℝ) : ℝ :=
  (bl * ((δU - δL) / (1 - δL))) / (1 + π * (δU - 1))

theorem costTerm3_def (π bl δL δU : ℝ) :
    costTerm3 π bl δL δU = (bl * ((δU - δL) / (1 - δL))) / (1 + π * (δU - 1)) := by rfl

/-- Combined Brownian-motion approximate cost `C(δL, δU) = C₁(δL, δU) + C₂(δL, δU) + C₃(δL, δU)`
of Eq. (10) (`[label=eqn:cost]`, `main.tex` lines 304–305). -/
noncomputable def costApprox (π D₀ D₁ bl δL δU : ℝ) : ℝ :=
  costTerm1 π D₀ δL δU + costTerm2 π D₁ δL δU + costTerm3 π bl δL δU

theorem costApprox_def (π D₀ D₁ bl δL δU : ℝ) :
    costApprox π D₀ D₁ bl δL δU =
      costTerm1 π D₀ δL δU + costTerm2 π D₁ δL δU + costTerm3 π bl δL δU := by rfl

/-- Combined approximate cost `C(δL, δU)` evaluated directly on canonical probability measures
`μ₀, μ₁ : Measure 𝒳` via `(klDiv μ₀ μ₁).toReal` and `(klDiv μ₁ μ₀).toReal`. -/
noncomputable def measureCostApprox {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ₀ μ₁ : Measure 𝒳) (π bl δL δU : ℝ) : ℝ :=
  costApprox π (klDiv μ₀ μ₁).toReal (klDiv μ₁ μ₀).toReal bl δL δU

theorem measureCostApprox_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ₀ μ₁ : Measure 𝒳) (π bl δL δU : ℝ) :
    measureCostApprox μ₀ μ₁ π bl δL δU =
      costApprox π (klDiv μ₀ μ₁).toReal (klDiv μ₁ μ₀).toReal bl δL δU := by rfl

/-- Optimal exponentiated upper threshold `δU^* = ((1 - π̂) / π̂) * ((1 - ε) / ε)` in Problem 2 and
Proposition 1 (`main.tex` lines 317, 326, 333). -/
noncomputable def deltaUStar (π ε : ℝ) : ℝ :=
  ((1 - π) / π) * ((1 - ε) / ε)

theorem deltaUStar_def (π ε : ℝ) :
    deltaUStar π ε = ((1 - π) / π) * ((1 - ε) / ε) := by rfl

/-- Optimal log-scale upper threshold `γU^* = log (((1 - ε) / ε) * ((1 - π̂) / π̂))` used in
Algorithm 1 (`main.tex` line 367). -/
noncomputable def gammaUStar (π ε : ℝ) : ℝ :=
  Real.log (deltaUStar π ε)

theorem gammaUStar_def (π ε : ℝ) :
    gammaUStar π ε = Real.log (deltaUStar π ε) := by rfl

/-- Strong-convexity modulus
`((δ̂U - 1) / (1 + π̂ (δ̂U - 1))) * ((2/3) (1 - π̂) / D₀ + (1/3) π̂ / D₁ + λ̄)` established in the
proof of Proposition 2 (`main.tex` line 352). -/
noncomputable def strongConvexityModulus (π D₀ D₁ bl δU : ℝ) : ℝ :=
  ((δU - 1) / (1 + π * (δU - 1))) * ((2 / 3) * ((1 - π) / D₀) + (1 / 3) * (π / D₁) + bl)

theorem strongConvexityModulus_def (π D₀ D₁ bl δU : ℝ) :
    strongConvexityModulus π D₀ D₁ bl δU =
      ((δU - 1) / (1 + π * (δU - 1))) *
        ((2 / 3) * ((1 - π) / D₀) + (1 / 3) * (π / D₁) + bl) := by rfl

/-- Auxiliary monotone decreasing function
`Φ(δL) = ((1 - π̂) / D₀) * (1 / δL - 1 + log δL) + (π̂ / D₁) * (δL - 1 - log δL)` on `(0, 1]`
characterizing the stationary equation `∂C / ∂δL = 0 ↔ Φ(δL) = λ̄`. -/
noncomputable def deltaLStationaryLHS (π D₀ D₁ δL : ℝ) : ℝ :=
  ((1 - π) / D₀) * (1 / δL - 1 + Real.log δL) + (π / D₁) * (δL - 1 - Real.log δL)

theorem deltaLStationaryLHS_def (π D₀ D₁ δL : ℝ) :
    deltaLStationaryLHS π D₀ D₁ δL =
      ((1 - π) / D₀) * (1 / δL - 1 + Real.log δL) + (π / D₁) * (δL - 1 - Real.log δL) := by rfl

@[simp]
theorem deltaLStationaryLHS_one (π D₀ D₁ : ℝ) :
    deltaLStationaryLHS π D₀ D₁ 1 = 0 := by
  simp [deltaLStationaryLHS]

end Papers.arxiv_2303_09647
