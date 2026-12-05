module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Shuo Xing, Victoria G.
   Crawford, "A Threshold Greedy Algorithm for Noisy Submodular Maximization", arXiv:2312.00155,
   https://arxiv.org/abs/2312.00155. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2312_00155.Concentration
public import Papers.arxiv_2312_00155.ConfidentSample
public import Papers.arxiv_2312_00155.ThresholdGreedy
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Confident Threshold Greedy (`CTG`) and `EPS-AP`

Formalization of the main algorithm `Confident Threshold Greedy` (`CTG`), the fixed-size baseline
`EPS-AP` (`main.tex:219`), and the high-probability approximation and instance-dependent /
worst-case sample complexity theorems for *A Threshold Greedy Algorithm for Noisy Submodular
Maximization* (`arXiv:2312.00155`, `main.tex`).

Because the staged single-file `main.tex` omits the body of Section 3 (`\ref{sec:prelim}`,
`\ref{sect:alg}`, `\ref{sect:analysis}`, `Theorem \ref{mainthm}`), `CS`, `CTG`, and the main
theorem are reconstructed faithfully from the explicit definitions, formulas (`N₂`, `h(α)`, `d`,
per-call sample complexity at `main.tex:322`, stopping comparisons at `main.tex:348`, `(2ε, δ)`-PAC
`(1 - 1/e - α)`-approximation guarantee at `main.tex:356`), and Appendix proofs
(`main.tex:370–452`).

## Main definitions

* `Papers.arxiv_2312_00155.NoisyMarginalProcess`: genuine adaptive noisy marginal-gain sampling
  process on a probability space `(Ω, μ)` with independent `[0, R]`-bounded samples of unbiased
  expectations `f {u}` and `marginalGain f S u`.
* `Papers.arxiv_2312_00155.ctgOutput`, `ctgTotalSamples`, `ctgSlotSamples`: solution set, total
  sample count, and per-slot sample count of `Confident Threshold Greedy` (`CTG`).
* `Papers.arxiv_2312_00155.epsApOutput`, `epsApTotalSamples`: fixed-size baseline `EPS-AP`
  (`main.tex:219`).

## Main results

* `Papers.arxiv_2312_00155.ctg_main_theorem`: with probability at least `1 - δ`, `CTG` returns a
  feasible set `S` achieving `(1 - exp (-1) - α) * optValue f U κ - 2 * κ * ε ≤ f S` while every
  queried call to `CS` uses at most `min (instSampleBound R δ M (|Δf - w| / 2)) N₂` samples.
* `Papers.arxiv_2312_00155.ctg_isPACApprox`: `CTG` is `(2 * ε, δ)`-PAC with a
  `(1 - exp (-1) - α)`-approximation guarantee (`main.tex:356`).
* `Papers.arxiv_2312_00155.ctg_totalSamples_le_worst_case`: deterministic worst-case sample
  bound `n * N₁ + L * n * N₂` (`main.tex:146`).
* `Papers.arxiv_2312_00155.epsAp_isPACApprox`: `EPS-AP` (`main.tex:219`) is
  `(2 * ε, 2 * δ / 3)`-PAC with the same `(1 - 1/e - α)` approximation ratio.
-/

public section

namespace Papers.arxiv_2312_00155

open MeasureTheory ProbabilityTheory Cslib.Algorithms.Lean.Submodular

/-! ## Adaptive noisy marginal-gain sampling process, `CTG`, and `EPS-AP` -/

/-- Flat index type for all independent scalar noisy queries drawn during `CTG` or `EPS-AP`:
`Sum.inl (j, t)` indexes the `t`-th singleton query for `elems[j]`, and
`Sum.inr (k, S, t)` indexes the `t`-th fresh marginal-gain query at call slot `k` for set `S`. -/
abbrev SamplerIndex {α : Type*} [DecidableEq α] (elems : List α) (L N₁ N₂ : ℕ) : Type _ :=
  (Fin elems.length × Fin N₁) ⊕
    (Fin (L * elems.length) × {S : Finset α // S ∈ elems.toFinset.powerset} × Fin N₂)

/-- A genuine stochastic noisy marginal-gain sampling process (`main.tex:139, 146, 370–409`)
supporting adaptive execution of `CTG` and `EPS-AP` on a probability space `(Ω, μ)`. -/
structure NoisyMarginalProcess {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Finset α → ℝ) (elems : List α) (hn : 0 < elems.length)
    (κ : ℕ) (R αp ε δ : ℝ) : Type _ where
  /-- Number of independent singleton samples `N₁` per element in `elems`. -/
  nInit : ℕ
  /-- Maximum number of independent samples `N₂` per marginal-gain evaluation slot. -/
  nMax : ℕ
  /-- `N₁ ≥ 1`. -/
  nInit_pos : 0 < nInit
  /-- `N₂ ≥ 1`. -/
  nMax_pos : 0 < nMax
  /-- `N₁` satisfies the singleton Hoeffding sample threshold `R^2 log(6 n / δ) / (2 ε^2)`. -/
  nInit_ge : R ^ 2 * Real.log (6 * (elems.length : ℝ) / δ) / (2 * ε ^ 2) ≤ (nInit : ℝ)
  /-- `N₂` satisfies the fixed-size Hoeffding sample threshold `R^2 log(6 n L / δ) / (2 ε^2)`. -/
  nMax_ge :
    R ^ 2 * Real.log (6 * ((thresholdRounds κ αp * elems.length : ℕ) : ℝ) / δ) / (2 * ε ^ 2) ≤
      (nMax : ℝ)
  /-- Independent noisy scalar sample indexed by initial singleton slots and call-slot tables. -/
  sample : SamplerIndex elems (thresholdRounds κ αp) nInit nMax → Ω → ℝ
  /-- All oracle samples are mutually independent random variables under `μ`. -/
  indep : iIndepFun sample μ
  /-- Every oracle sample is measurable. -/
  meas : ∀ idx, Measurable (sample idx)
  /-- Every oracle sample lies a.e. in `[0, R]`. -/
  mem_Icc : ∀ idx, ∀ᵐ ω ∂μ, sample idx ω ∈ Set.Icc 0 R
  /-- Initial singleton samples for element `j` have expectation `f {elems[j]}`. -/
  mean_init : ∀ (j : Fin elems.length) (t : Fin nInit),
    ∫ ω, sample (Sum.inl (j, t)) ω ∂μ = f {elems[j.1]'j.2}
  /-- Marginal-gain samples at slot `k` (`r = k / n`, `j = k % n`) and subset `S` have
  expectation `marginalGain f S.1 elems[j]`. -/
  mean_slot : ∀ (k : Fin (thresholdRounds κ αp * elems.length))
    (S : {S : Finset α // S ∈ elems.toFinset.powerset}) (t : Fin nMax),
    ∫ ω, sample (Sum.inr (k, S, t)) ω ∂μ =
      marginalGain f S.1 (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))

section Algorithms

variable {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
  {μ : Measure Ω} {f : Finset α → ℝ} {elems : List α} {hn : 0 < elems.length}
  {κ : ℕ} {R αp ε δ : ℝ}

/-- History-level singleton maximum estimate `d` from a sample realization `hist`. -/
noncomputable def singletonMaxFromHist {L N₁ N₂ : ℕ} (hn : 0 < elems.length)
    (hist : SamplerIndex elems L N₁ N₂ → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j : Fin elems.length ↦
    streamPrefixMean (fun t : Fin N₁ ↦ hist (Sum.inl (j, t))) N₁ le_rfl

/-- History-level marginal-gain sample stream at slot `k` and set `S`. -/
def slotStreamFromHist {L N₁ N₂ : ℕ} (hist : SamplerIndex elems L N₁ N₂ → ℝ)
    (k : Fin (L * elems.length)) (S : Finset α) : Fin N₂ → ℝ :=
  if hS : S ∈ elems.toFinset.powerset then
    fun t : Fin N₂ ↦ hist (Sum.inr (k, ⟨S, hS⟩, t))
  else fun _ ↦ 0

/-- History-level `CTG` threshold decision at round `r`, element index `j`, current set `S`. -/
noncomputable def ctgDecideFromHist (hn : 0 < elems.length) (κ : ℕ) (R αp δ : ℝ) {N₁ N₂ : ℕ}
    (hist : SamplerIndex elems (thresholdRounds κ αp) N₁ N₂ → ℝ)
    (r j : ℕ) (S : Finset α) : Bool :=
  if hk : r * elems.length + j < thresholdRounds κ αp * elems.length then
    (confidentSample (slotStreamFromHist hist ⟨r * elems.length + j, hk⟩ S)
      (thresholdAt (singletonMaxFromHist hn hist) αp r)
      (anytimeConfidenceRadius R δ (thresholdRounds κ αp * elems.length))).1
  else false

/-- History-level `EPS-AP` fixed-size threshold decision (`main.tex:219`). -/
noncomputable def epsApDecideFromHist (hn : 0 < elems.length) (κ : ℕ) (αp : ℝ) {N₁ N₂ : ℕ}
    (hist : SamplerIndex elems (thresholdRounds κ αp) N₁ N₂ → ℝ)
    (r j : ℕ) (S : Finset α) : Bool :=
  if hk : r * elems.length + j < thresholdRounds κ αp * elems.length then
    decide (thresholdAt (singletonMaxFromHist hn hist) αp r ≤
      streamPrefixMean (slotStreamFromHist hist ⟨r * elems.length + j, hk⟩ S) N₂ le_rfl)
  else false

/-- Estimated singleton maximum `d(ω)` computed in Step 1 of `CTG` and `EPS-AP`. -/
noncomputable def ctgSingletonMax (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (ω : Ω) : ℝ :=
  singletonMaxFromHist hn (fun idx ↦ proc.sample idx ω)

/-- Solution set maintained by `CTG` before call slot `k`. -/
noncomputable def ctgState (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (ω : Ω) (k : ℕ) : Finset α :=
  tgState elems hn κ (ctgDecideFromHist hn κ R αp δ (fun idx ↦ proc.sample idx ω)) k

/-- Final solution set returned by **`Confident Threshold Greedy` (`CTG`)**. -/
noncomputable def ctgOutput (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (ω : Ω) : Finset α :=
  noisyThresholdGreedy elems hn κ (thresholdRounds κ αp)
    (ctgDecideFromHist hn κ R αp δ (fun idx ↦ proc.sample idx ω))

/-- Number of noisy samples drawn by `CS` at call slot `k` during `CTG` (`0` if skipped because
the budget is full or the element is already in `S`). -/
noncomputable def ctgSlotSamples (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (ω : Ω) (k : Fin (thresholdRounds κ αp * elems.length)) : ℕ :=
  let S := ctgState proc ω k.1
  let r := k.1 / elems.length
  let u := elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn)
  if S.card < κ ∧ u ∉ S then
    (confidentSample (slotStreamFromHist (fun idx ↦ proc.sample idx ω) k S)
      (thresholdAt (ctgSingletonMax proc ω) αp r)
      (anytimeConfidenceRadius R δ (thresholdRounds κ αp * elems.length))).2
  else 0

/-- Total number of noisy samples drawn by `CTG` (singleton estimation plus all `CS` calls). -/
noncomputable def ctgTotalSamples (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (ω : Ω) : ℕ :=
  elems.length * proc.nInit +
    ∑ k : Fin (thresholdRounds κ αp * elems.length), ctgSlotSamples proc ω k

/-- Solution set maintained by `EPS-AP` before call slot `k`. -/
noncomputable def epsApState (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (ω : Ω) (k : ℕ) : Finset α :=
  tgState elems hn κ (epsApDecideFromHist hn κ αp (fun idx ↦ proc.sample idx ω)) k

/-- Final solution set returned by **`EPS-AP`** (`main.tex:219`). -/
noncomputable def epsApOutput (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (ω : Ω) : Finset α :=
  noisyThresholdGreedy elems hn κ (thresholdRounds κ αp)
    (epsApDecideFromHist hn κ αp (fun idx ↦ proc.sample idx ω))

/-- Total number of noisy samples drawn by `EPS-AP` (`main.tex:219`). -/
noncomputable def epsApTotalSamples (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (ω : Ω) : ℕ :=
  elems.length * proc.nInit +
    ∑ k : Fin (thresholdRounds κ αp * elems.length),
      if (epsApState proc ω k.1).card < κ ∧
          elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn) ∉ epsApState proc ω k.1 then
        proc.nMax
      else 0

/-- **Deterministic worst-case sample complexity of `CTG` (`main.tex:146`)**:
For every sample path `ω`, `CTG` uses at most `n * N₁ + L * n * N₂` noisy samples. -/
theorem ctg_totalSamples_le_worst_case (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (ω : Ω) :
    ctgTotalSamples proc ω ≤
      elems.length * proc.nInit + thresholdRounds κ αp * elems.length * proc.nMax := by
  simp only [ctgTotalSamples]
  refine Nat.add_le_add_left ?_ _
  calc
    ∑ k : Fin (thresholdRounds κ αp * elems.length), ctgSlotSamples proc ω k
        ≤ ∑ _k : Fin (thresholdRounds κ αp * elems.length), proc.nMax := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simp only [ctgSlotSamples]
          split_ifs
          · exact confidentSample_samples_le _ _ _
          · exact Nat.zero_le _
    _ = thresholdRounds κ αp * elems.length * proc.nMax := by
          simp [Finset.sum_const, smul_eq_mul]

/-- `ctgOutput` always returns a feasible subset of `elems.toFinset` of cardinality at most `κ`. -/
theorem ctgOutput_feasible (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ) (ω : Ω) :
    ctgOutput proc ω ⊆ elems.toFinset ∧ (ctgOutput proc ω).card ≤ κ :=
  ⟨noisyThresholdGreedy_subset elems hn κ _ _, card_noisyThresholdGreedy_le elems hn κ _ _⟩

/-- `epsApOutput` always returns a feasible subset of `elems.toFinset` of size at most `κ`. -/
theorem epsApOutput_feasible (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ) (ω : Ω) :
    epsApOutput proc ω ⊆ elems.toFinset ∧ (epsApOutput proc ω).card ≤ κ :=
  ⟨noisyThresholdGreedy_subset elems hn κ _ _, card_noisyThresholdGreedy_le elems hn κ _ _⟩

/-! ## Adaptive chronological-slot independence and union bound -/

private def isPriorIdx {L N₁ N₂ : ℕ} (k : ℕ) : SamplerIndex elems L N₁ N₂ → Bool
  | Sum.inl _ => true
  | Sum.inr (k', _, _) => decide (k'.1 < k)

private def priorFinset {L N₁ N₂ : ℕ} (k : ℕ) : Finset (SamplerIndex elems L N₁ N₂) :=
  Finset.univ.filter fun idx ↦ isPriorIdx k idx = true

private def slotFinset {L N₁ N₂ : ℕ} (k : Fin (L * elems.length))
    (S : {S : Finset α // S ∈ elems.toFinset.powerset}) :
    Finset (SamplerIndex elems L N₁ N₂) :=
  Finset.univ.image fun t : Fin N₂ ↦ Sum.inr (k, S, t)

private lemma disjoint_priorFinset_slotFinset {L N₁ N₂ : ℕ} (k : Fin (L * elems.length))
    (S : {S : Finset α // S ∈ elems.toFinset.powerset}) :
    Disjoint (priorFinset (elems := elems) (L := L) (N₁ := N₁) (N₂ := N₂) k.1)
      (slotFinset k S) := by
  rw [Finset.disjoint_left]
  intro idx h1 h2
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h2
  have hmem := (Finset.mem_filter.mp h1).2
  change decide (k.1 < k.1) = true at hmem
  exact lt_irrefl _ (of_decide_eq_true hmem)

private def restrictPrior {L N₁ N₂ : ℕ} (k : ℕ)
    (h : priorFinset (elems := elems) (L := L) (N₁ := N₁) (N₂ := N₂) k → ℝ) :
    SamplerIndex elems L N₁ N₂ → ℝ :=
  fun idx ↦ if hmem : idx ∈ priorFinset k then h ⟨idx, hmem⟩ else 0

private lemma measurable_restrictPrior {L N₁ N₂ : ℕ} (k : ℕ) :
    Measurable (restrictPrior (elems := elems) (L := L) (N₁ := N₁) (N₂ := N₂) k) := by
  refine measurable_pi_iff.mpr fun idx ↦ ?_
  by_cases hmem : idx ∈ priorFinset k
  · simp only [restrictPrior, hmem, ↓reduceDIte]
    exact measurable_pi_apply (⟨idx, hmem⟩ : priorFinset k)
  · simp only [restrictPrior, hmem, ↓reduceDIte]
    exact measurable_const

private lemma measurable_singletonMaxFromHist {L N₁ N₂ : ℕ} (hn : 0 < elems.length) :
    Measurable (singletonMaxFromHist (elems := elems) (L := L) (N₁ := N₁) (N₂ := N₂) hn) := by
  classical
  have hcoord : ∀ j : Fin elems.length,
      Measurable (fun hist : SamplerIndex elems L N₁ N₂ → ℝ ↦
        streamPrefixMean (fun t : Fin N₁ ↦ hist (Sum.inl (j, t))) N₁ le_rfl) := fun j ↦
    measurable_streamPrefixMean (fun t ↦ measurable_pi_apply (Sum.inl (j, t))) N₁ le_rfl
  suffices h : ∀ (s : Finset (Fin elems.length)) (hs : s.Nonempty),
      Measurable (fun hist : SamplerIndex elems L N₁ N₂ → ℝ ↦
        s.sup' hs fun j ↦ streamPrefixMean (fun t : Fin N₁ ↦ hist (Sum.inl (j, t))) N₁ le_rfl) from
    h Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  intro s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    simpa using hcoord j
  | cons j s' hjs hs' ih =>
    have hfun : (fun hist : SamplerIndex elems L N₁ N₂ → ℝ ↦
        (Finset.cons j s' hjs).sup' (Finset.cons_nonempty hjs) fun x ↦
          streamPrefixMean (fun t : Fin N₁ ↦ hist (Sum.inl (x, t))) N₁ le_rfl) =
      fun hist ↦ max (streamPrefixMean (fun t : Fin N₁ ↦ hist (Sum.inl (j, t))) N₁ le_rfl)
        (s'.sup' hs' fun x ↦
          streamPrefixMean (fun t : Fin N₁ ↦ hist (Sum.inl (x, t))) N₁ le_rfl) := by
      funext hist
      exact Finset.sup'_cons hs' _
    rw [hfun]
    exact (hcoord j).max ih

private lemma measurableSet_tgState_eq_of_dec {L N₁ N₂ : ℕ}
    (dec : (SamplerIndex elems L N₁ N₂ → ℝ) → ℕ → ℕ → Finset α → Bool)
    (hdec : ∀ (r j : ℕ) (S : Finset α),
      S ∈ elems.toFinset.powerset →
      MeasurableSet {hist | dec hist r j S = true}) :
    ∀ (k : ℕ) (T : Finset α),
      MeasurableSet {hist | tgState elems hn κ (dec hist) k = T} := by
  intro k
  induction k with
  | zero =>
    intro T
    by_cases hT : ∅ = T
    · subst hT
      simp only [tgState_zero]
      exact MeasurableSet.univ
    · have hE : {hist | tgState elems hn κ (dec hist) 0 = T} = ∅ := by
        ext hist; simp [tgState_zero, hT]
      rw [hE]
      exact MeasurableSet.empty
  | succ k ih =>
    intro T
    let r := k / elems.length
    let j := k % elems.length
    let u := elems[j]'(Nat.mod_lt k hn)
    let branchSet (S : Finset α) : Set (SamplerIndex elems L N₁ N₂ → ℝ) :=
      if S.card < κ ∧ u ∉ S then
        (if insert u S = T then {hist | dec hist r j S = true} else ∅) ∪
        (if S = T then {hist | dec hist r j S = false} else ∅)
      else if S = T then Set.univ else ∅
    have hEq :
        {hist | tgState elems hn κ (dec hist) (k + 1) = T} =
          ⋃ S ∈ elems.toFinset.powerset,
            {hist | tgState elems hn κ (dec hist) k = S} ∩ branchSet S := by
      ext hist
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hstep
        set S := tgState elems hn κ (dec hist) k
        refine ⟨S, Finset.mem_powerset.mpr (tgState_subset_toFinset elems hn κ (dec hist) k),
          rfl, ?_⟩
        rw [tgState_succ] at hstep
        change (if S.card < κ ∧ u ∉ S ∧ dec hist r j S = true then insert u S else S) = T at hstep
        dsimp only [branchSet]
        by_cases hcu : S.card < κ ∧ u ∉ S
        · rw [ite_eq_left hcu]
          cases hd : dec hist r j S
          · rw [hd] at hstep
            have hfalse : ¬ (S.card < κ ∧ u ∉ S ∧ false = true) := by simp
            rw [ite_eq_right hfalse] at hstep
            right
            rw [ite_eq_left hstep]
            exact hd
          · rw [hd] at hstep
            have htrue : S.card < κ ∧ u ∉ S ∧ true = true := ⟨hcu.1, hcu.2, rfl⟩
            rw [ite_eq_left htrue] at hstep
            left
            rw [ite_eq_left hstep]
            exact hd
        · rw [ite_eq_right hcu]
          have hfalse : ¬ (S.card < κ ∧ u ∉ S ∧ dec hist r j S = true) :=
            fun h ↦ hcu ⟨h.1, h.2.1⟩
          rw [ite_eq_right hfalse] at hstep
          rw [ite_eq_left hstep]
          trivial
      · rintro ⟨S, _, hS, hbranch⟩
        rw [tgState_succ, hS]
        change (if S.card < κ ∧ u ∉ S ∧ dec hist r j S = true then insert u S else S) = T
        dsimp only [branchSet] at hbranch
        by_cases hcu : S.card < κ ∧ u ∉ S
        · rw [ite_eq_left hcu] at hbranch
          rcases hbranch with hL | hR
          · by_cases hT : insert u S = T
            · rw [ite_eq_left hT] at hL
              have htrue : S.card < κ ∧ u ∉ S ∧ dec hist r j S = true := ⟨hcu.1, hcu.2, hL⟩
              rw [ite_eq_left htrue]
              exact hT
            · rw [ite_eq_right hT] at hL
              exact (Set.notMem_empty _ hL).elim
          · by_cases hT : S = T
            · rw [ite_eq_left hT] at hR
              have hfalse : ¬ (S.card < κ ∧ u ∉ S ∧ dec hist r j S = true) := by
                intro h
                have : false = true := hR.symm.trans h.2.2
                cases this
              rw [ite_eq_right hfalse]
              exact hT
            · rw [ite_eq_right hT] at hR
              exact (Set.notMem_empty _ hR).elim
        · rw [ite_eq_right hcu] at hbranch
          by_cases hT : S = T
          · have hfalse : ¬ (S.card < κ ∧ u ∉ S ∧ dec hist r j S = true) :=
              fun h ↦ hcu ⟨h.1, h.2.1⟩
            rw [ite_eq_right hfalse]
            exact hT
          · rw [ite_eq_right hT] at hbranch
            exact (Set.notMem_empty _ hbranch).elim
    rw [hEq]
    refine Finset.measurableSet_biUnion _ fun S hS ↦ (ih S).inter ?_
    dsimp only [branchSet]
    by_cases hcu : S.card < κ ∧ u ∉ S
    · rw [ite_eq_left hcu]
      refine MeasurableSet.union ?_ ?_
      · by_cases hT : insert u S = T
        · rw [ite_eq_left hT]; exact hdec r j S hS
        · rw [ite_eq_right hT]; exact MeasurableSet.empty
      · by_cases hT : S = T
        · rw [ite_eq_left hT]
          have hcompl : {hist | dec hist r j S = false} = {hist | dec hist r j S = true}ᶜ := by
            ext hist; cases dec hist r j S <;> simp
          rw [hcompl]
          exact (hdec r j S hS).compl
        · rw [ite_eq_right hT]; exact MeasurableSet.empty
    · rw [ite_eq_right hcu]
      by_cases hT : S = T
      · rw [ite_eq_left hT]; exact MeasurableSet.univ
      · rw [ite_eq_right hT]; exact MeasurableSet.empty

private lemma tgState_congr_prior {L N₁ N₂ : ℕ}
    (dec : (SamplerIndex elems L N₁ N₂ → ℝ) → ℕ → ℕ → Finset α → Bool)
    (hcausal : ∀ (h₁ h₂ : SamplerIndex elems L N₁ N₂ → ℝ) (k m : ℕ) (S : Finset α),
      m < k →
      (∀ idx ∈ priorFinset (elems := elems) (L := L) (N₁ := N₁) (N₂ := N₂) k, h₁ idx = h₂ idx) →
      dec h₁ (m / elems.length) (m % elems.length) S =
        dec h₂ (m / elems.length) (m % elems.length) S)
    {h₁ h₂ : SamplerIndex elems L N₁ N₂ → ℝ} {k : ℕ}
    (heq : ∀ idx ∈ priorFinset (elems := elems) (L := L) (N₁ := N₁) (N₂ := N₂) k,
      h₁ idx = h₂ idx) :
    ∀ m ≤ k, tgState elems hn κ (dec h₁) m = tgState elems hn κ (dec h₂) m := by
  intro m
  induction m with
  | zero => intro _; simp [tgState_zero]
  | succ m ih =>
    intro hmk
    have hm_lt : m < k := hmk
    have ih' := ih (Nat.le_of_lt hm_lt)
    rw [tgState_succ, tgState_succ, ih', hcausal h₁ h₂ k m _ hm_lt heq]

/-- **Adaptive slot union bound**: for any causal measurable threshold-greedy decision rule `dec`
and any measurable per-slot bad event `slotBad k S` whose probability under the fresh tape at slot
`k` is at most `p_slot`, the probability that the adaptive state `S_k(ω)` hits `slotBad k S_k(ω)`
at any slot `k : Fin (L * n)` is at most `(L * n) * p_slot`. -/
private lemma prob_adaptive_slot_bad_le [IsProbabilityMeasure μ]
    (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (dec : (SamplerIndex elems (thresholdRounds κ αp) proc.nInit proc.nMax → ℝ) →
      ℕ → ℕ → Finset α → Bool)
    (hdec_meas : ∀ (r j : ℕ) (S : Finset α),
      S ∈ elems.toFinset.powerset →
      MeasurableSet {hist | dec hist r j S = true})
    (hcausal : ∀ (h₁ h₂ : SamplerIndex elems (thresholdRounds κ αp) proc.nInit proc.nMax → ℝ)
      (k m : ℕ) (S : Finset α),
      m < k →
      (∀ idx ∈ priorFinset (elems := elems) (L := thresholdRounds κ αp)
        (N₁ := proc.nInit) (N₂ := proc.nMax) k, h₁ idx = h₂ idx) →
      dec h₁ (m / elems.length) (m % elems.length) S =
        dec h₂ (m / elems.length) (m % elems.length) S)
    (slotBad : (k : Fin (thresholdRounds κ αp * elems.length)) →
      (S : {S : Finset α // S ∈ elems.toFinset.powerset}) → Set (Fin proc.nMax → ℝ))
    (hbad_meas : ∀ k S, MeasurableSet (slotBad k S))
    {pSlot : ℝ} (hpSlot : 0 ≤ pSlot)
    (hbad_prob : ∀ k S,
      μ.real {ω | (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, S, t)) ω) ∈ slotBad k S} ≤
        pSlot) :
    μ.real {ω | ∃ k : Fin (thresholdRounds κ αp * elems.length),
      ∃ hS : tgState elems hn κ (dec (fun idx ↦ proc.sample idx ω)) k.1 ∈
          elems.toFinset.powerset,
        (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω) ∈
          slotBad k ⟨_, hS⟩} ≤
      ((thresholdRounds κ αp * elems.length : ℕ) : ℝ) * pSlot := by
  let L := thresholdRounds κ αp
  let M := L * elems.length
  let fullHist : Ω → SamplerIndex elems L proc.nInit proc.nMax → ℝ :=
    fun ω idx ↦ proc.sample idx ω
  have hslot_le : ∀ k : Fin M,
      μ.real {ω | ∃ hS : tgState elems hn κ (dec (fullHist ω)) k.1 ∈ elems.toFinset.powerset,
        (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω) ∈
          slotBad k ⟨_, hS⟩} ≤ pSlot := by
    intro k
    let A : {S : Finset α // S ∈ elems.toFinset.powerset} → Set Ω :=
      fun S ↦ {ω | tgState elems hn κ (dec (fullHist ω)) k.1 = S.1}
    let B : {S : Finset α // S ∈ elems.toFinset.powerset} → Set Ω :=
      fun S ↦ {ω | (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, S, t)) ω) ∈ slotBad k S}
    have hpart :
        {ω | ∃ hS : tgState elems hn κ (dec (fullHist ω)) k.1 ∈ elems.toFinset.powerset,
          (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω) ∈
            slotBad k ⟨_, hS⟩} ⊆
        ⋃ S ∈ (Finset.univ : Finset {S : Finset α // S ∈ elems.toFinset.powerset}),
          (A S ∩ B S) := by
      intro ω ⟨hS, hmem⟩
      exact Set.mem_biUnion (Finset.mem_univ ⟨_, hS⟩) ⟨rfl, hmem⟩
    have hA_meas : ∀ S, MeasurableSet (A S) := fun S ↦ by
      have hfull_meas : Measurable fullHist := measurable_pi_iff.mpr proc.meas
      exact (measurableSet_tgState_eq_of_dec dec hdec_meas k.1 S.1).preimage hfull_meas
    have hAB_mul : ∀ S, μ.real (A S ∩ B S) = μ.real (A S) * μ.real (B S) := by
      intro S
      let P := priorFinset (elems := elems) (L := L) (N₁ := proc.nInit) (N₂ := proc.nMax) k.1
      let Q := slotFinset (elems := elems) (L := L) (N₁ := proc.nInit) (N₂ := proc.nMax) k S
      have hindep := proc.indep.indepFun_finset P Q (disjoint_priorFinset_slotFinset k S) proc.meas
      let priorMap : Ω → (P → ℝ) := fun ω i ↦ proc.sample i.1 ω
      let slotMap : Ω → (Q → ℝ) := fun ω i ↦ proc.sample i.1 ω
      let preA : Set (P → ℝ) :=
        restrictPrior (L := L) (N₁ := proc.nInit) (N₂ := proc.nMax) k.1 ⁻¹'
          {hist | tgState elems hn κ (dec hist) k.1 = S.1}
      let extractSlot : (Q → ℝ) → (Fin proc.nMax → ℝ) :=
        fun f t ↦ f ⟨Sum.inr (k, S, t), Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
      let preB : Set (Q → ℝ) := extractSlot ⁻¹' slotBad k S
      have hpreA_meas : MeasurableSet preA :=
        (measurableSet_tgState_eq_of_dec dec hdec_meas k.1 S.1).preimage
          (measurable_restrictPrior k.1)
      have hpreB_meas : MeasurableSet preB := by
        have hextract_meas : Measurable extractSlot :=
          measurable_pi_iff.mpr fun t ↦ measurable_pi_apply _
        exact (hbad_meas k S).preimage hextract_meas
      have hA_eq : A S = priorMap ⁻¹' preA := by
        ext ω
        simp only [A, preA, Set.mem_ofPred_eq, Set.mem_preimage]
        have hcongr : tgState elems hn κ (dec (restrictPrior k.1 (priorMap ω))) k.1 =
            tgState elems hn κ (dec (fullHist ω)) k.1 := by
          refine tgState_congr_prior dec hcausal (fun idx hidx ↦ ?_) k.1 le_rfl
          simp only [restrictPrior, hidx, ↓reduceDIte, priorMap, fullHist]
        rw [hcongr]
      have hB_eq : B S = slotMap ⁻¹' preB := by
        ext ω
        rfl
      have hmul := (indepFun_iff_measure_inter_preimage_eq_mul.mp hindep)
        preA preB hpreA_meas hpreB_meas
      rw [hA_eq, hB_eq, Measure.real, hmul, ENNReal.toReal_mul]
      rfl
    have hdisjA :
        Set.PairwiseDisjoint
          ((Finset.univ : Finset {S : Finset α // S ∈ elems.toFinset.powerset}) :
            Set {S : Finset α // S ∈ elems.toFinset.powerset}) A := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      simp only [A, Set.mem_ofPred_eq] at h1 h2
      exact hne (Subtype.ext (h1.symm.trans h2))
    have hsumA_le : ∑ S : {S : Finset α // S ∈ elems.toFinset.powerset}, μ.real (A S) ≤ 1 := by
      have hbi := measureReal_biUnion_finset (μ := μ)
        (s := (Finset.univ : Finset {S : Finset α // S ∈ elems.toFinset.powerset}))
        (f := A) hdisjA (fun S _ ↦ hA_meas S)
      rw [← hbi]
      exact measureReal_le_one
    calc
      μ.real {ω | ∃ hS : tgState elems hn κ (dec (fullHist ω)) k.1 ∈ elems.toFinset.powerset,
          (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω) ∈
            slotBad k ⟨_, hS⟩}
          ≤ μ.real (⋃ S ∈ (Finset.univ : Finset {S : Finset α // S ∈ elems.toFinset.powerset}),
              (A S ∩ B S)) :=
            measureReal_mono hpart (measure_ne_top μ _)
      _ ≤ ∑ S : {S : Finset α // S ∈ elems.toFinset.powerset}, μ.real (A S ∩ B S) :=
            measureReal_biUnion_finset_le _ _
      _ = ∑ S : {S : Finset α // S ∈ elems.toFinset.powerset}, μ.real (A S) * μ.real (B S) := by
            refine Finset.sum_congr rfl fun S _ ↦ hAB_mul S
      _ ≤ ∑ S : {S : Finset α // S ∈ elems.toFinset.powerset}, μ.real (A S) * pSlot := by
            refine Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (hbad_prob k S)
              ENNReal.toReal_nonneg
      _ = (∑ S : {S : Finset α // S ∈ elems.toFinset.powerset}, μ.real (A S)) * pSlot := by
            rw [← Finset.sum_mul]
      _ ≤ 1 * pSlot := mul_le_mul_of_nonneg_right hsumA_le hpSlot
      _ = pSlot := one_mul pSlot
  have hunion :
      {ω | ∃ k : Fin M, ∃ hS : tgState elems hn κ (dec (fullHist ω)) k.1 ∈ elems.toFinset.powerset,
        (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω) ∈
          slotBad k ⟨_, hS⟩} ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin M)),
        {ω | ∃ hS : tgState elems hn κ (dec (fullHist ω)) k.1 ∈ elems.toFinset.powerset,
          (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω) ∈
            slotBad k ⟨_, hS⟩} := by
    intro ω ⟨k, hS, hmem⟩
    exact Set.mem_biUnion (Finset.mem_univ k) ⟨hS, hmem⟩
  change μ.real {ω | ∃ k : Fin M,
      ∃ hS : tgState elems hn κ (dec (fullHist ω)) k.1 ∈ elems.toFinset.powerset,
        (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω) ∈
          slotBad k ⟨_, hS⟩} ≤ (M : ℝ) * pSlot
  calc
    μ.real {ω | ∃ k : Fin M,
        ∃ hS : tgState elems hn κ (dec (fullHist ω)) k.1 ∈ elems.toFinset.powerset,
          (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω) ∈
            slotBad k ⟨_, hS⟩}
        ≤ μ.real (⋃ k ∈ (Finset.univ : Finset (Fin M)),
            {ω | ∃ hS : tgState elems hn κ (dec (fullHist ω)) k.1 ∈ elems.toFinset.powerset,
              (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω) ∈
                slotBad k ⟨_, hS⟩}) :=
          measureReal_mono hunion (measure_ne_top μ _)
    _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin M)),
          μ.real {ω | ∃ hS : tgState elems hn κ (dec (fullHist ω)) k.1 ∈ elems.toFinset.powerset,
            (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω) ∈
              slotBad k ⟨_, hS⟩} :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin M)), pSlot :=
          Finset.sum_le_sum fun k _ ↦ hslot_le k
    _ = (M : ℝ) * pSlot := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Measurability & causality of `ctgDecideFromHist` and `epsApDecideFromHist` -/

private lemma measurableSet_ctgDecideFromHist (κ : ℕ) (R αp δ : ℝ) {N₁ N₂ : ℕ}
    (r j : ℕ) (S : Finset α) (hS : S ∈ elems.toFinset.powerset) :
    MeasurableSet {hist : SamplerIndex elems (thresholdRounds κ αp) N₁ N₂ → ℝ |
      ctgDecideFromHist hn κ R αp δ hist r j S = true} := by
  by_cases hk : r * elems.length + j < thresholdRounds κ αp * elems.length
  · simp only [ctgDecideFromHist, hk, ↓reduceDIte]
    have hstream : ∀ i : Fin N₂, Measurable
        (fun hist : SamplerIndex elems (thresholdRounds κ αp) N₁ N₂ → ℝ ↦
          slotStreamFromHist hist ⟨r * elems.length + j, hk⟩ S i) := fun i ↦ by
      simp only [slotStreamFromHist, hS, ↓reduceDIte]
      exact measurable_pi_apply _
    have hw : Measurable (fun hist : SamplerIndex elems (thresholdRounds κ αp) N₁ N₂ → ℝ ↦
        thresholdAt (singletonMaxFromHist hn hist) αp r) :=
      measurable_thresholdAt (measurable_singletonMaxFromHist hn) αp r
    exact measurableSet_confidentSample_true hstream hw _
  · simp only [ctgDecideFromHist, hk, ↓reduceDIte, Bool.false_eq_true]
    exact MeasurableSet.empty

private lemma ctgDecideFromHist_causal (κ : ℕ) (R αp δ : ℝ) {N₁ N₂ : ℕ}
    (h₁ h₂ : SamplerIndex elems (thresholdRounds κ αp) N₁ N₂ → ℝ)
    (k m : ℕ) (S : Finset α) (hmk : m < k)
    (heq : ∀ idx ∈ priorFinset (elems := elems) (L := thresholdRounds κ αp) (N₁ := N₁) (N₂ := N₂) k,
      h₁ idx = h₂ idx) :
    ctgDecideFromHist hn κ R αp δ h₁ (m / elems.length) (m % elems.length) S =
      ctgDecideFromHist hn κ R αp δ h₂ (m / elems.length) (m % elems.length) S := by
  have hm_eq : m / elems.length * elems.length + m % elems.length = m := by
    rw [mul_comm]; exact Nat.div_add_mod m elems.length
  have hd_eq : singletonMaxFromHist hn h₁ = singletonMaxFromHist hn h₂ := by
    simp only [singletonMaxFromHist]
    congr 1
    funext j
    congr 1
    funext t
    exact heq (Sum.inl (j, t)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  simp only [ctgDecideFromHist, hm_eq]
  split_ifs with hlt
  · have hst : slotStreamFromHist h₁ ⟨m, hlt⟩ S = slotStreamFromHist h₂ ⟨m, hlt⟩ S := by
      simp only [slotStreamFromHist]
      split_ifs with hS
      · funext t
        exact heq (Sum.inr (⟨m, hlt⟩, ⟨S, hS⟩, t))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hmk⟩)
      · rfl
    rw [hst, hd_eq]
  · rfl

private lemma measurableSet_epsApDecideFromHist (κ : ℕ) (αp : ℝ) {N₁ N₂ : ℕ}
    (r j : ℕ) (S : Finset α) (hS : S ∈ elems.toFinset.powerset) :
    MeasurableSet {hist : SamplerIndex elems (thresholdRounds κ αp) N₁ N₂ → ℝ |
      epsApDecideFromHist hn κ αp hist r j S = true} := by
  by_cases hk : r * elems.length + j < thresholdRounds κ αp * elems.length
  · simp only [epsApDecideFromHist, hk, ↓reduceDIte, decide_eq_true_eq]
    have hstream : ∀ i : Fin N₂, Measurable
        (fun hist : SamplerIndex elems (thresholdRounds κ αp) N₁ N₂ → ℝ ↦
          slotStreamFromHist hist ⟨r * elems.length + j, hk⟩ S i) := fun i ↦ by
      simp only [slotStreamFromHist, hS, ↓reduceDIte]
      exact measurable_pi_apply _
    have hw : Measurable (fun hist : SamplerIndex elems (thresholdRounds κ αp) N₁ N₂ → ℝ ↦
        thresholdAt (singletonMaxFromHist hn hist) αp r) :=
      measurable_thresholdAt (measurable_singletonMaxFromHist hn) αp r
    exact measurableSet_le hw (measurable_streamPrefixMean hstream N₂ le_rfl)
  · simp only [epsApDecideFromHist, hk, ↓reduceDIte, Bool.false_eq_true]
    exact MeasurableSet.empty

private lemma epsApDecideFromHist_causal (κ : ℕ) (αp : ℝ) {N₁ N₂ : ℕ}
    (h₁ h₂ : SamplerIndex elems (thresholdRounds κ αp) N₁ N₂ → ℝ)
    (k m : ℕ) (S : Finset α) (hmk : m < k)
    (heq : ∀ idx ∈ priorFinset (elems := elems) (L := thresholdRounds κ αp) (N₁ := N₁) (N₂ := N₂) k,
      h₁ idx = h₂ idx) :
    epsApDecideFromHist hn κ αp h₁ (m / elems.length) (m % elems.length) S =
      epsApDecideFromHist hn κ αp h₂ (m / elems.length) (m % elems.length) S := by
  have hm_eq : m / elems.length * elems.length + m % elems.length = m := by
    rw [mul_comm]; exact Nat.div_add_mod m elems.length
  have hd_eq : singletonMaxFromHist hn h₁ = singletonMaxFromHist hn h₂ := by
    simp only [singletonMaxFromHist]
    congr 1
    funext j
    congr 1
    funext t
    exact heq (Sum.inl (j, t)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  simp only [epsApDecideFromHist, hm_eq]
  split_ifs with hlt
  · have hst : slotStreamFromHist h₁ ⟨m, hlt⟩ S = slotStreamFromHist h₂ ⟨m, hlt⟩ S := by
      simp only [slotStreamFromHist]
      split_ifs with hS
      · funext t
        exact heq (Sum.inr (⟨m, hlt⟩, ⟨S, hS⟩, t))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hmk⟩)
      · rfl
    rw [hst, hd_eq]
  · rfl

/-! ## The three clean events (`≤ δ/3` each) -/

/-- Bad Event 1 (singleton max estimation failure, Lemma `\ref{lem:approx_max_singleton}`):
`ctgSingletonMax` misses `max_{s ∈ U} f {s}` by more than `ε`, probability `≤ δ / 3`. -/
private lemma prob_singleton_bad_le [IsProbabilityMeasure μ]
    (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (hR : 0 < R) (hε : 0 < ε) (hδ : 0 < δ) :
    μ.real {ω | ¬ (elems.toFinset.sup' (toFinset_nonempty_of_length_pos hn) (fun s ↦ f {s}) - ε ≤
        ctgSingletonMax proc ω ∧
        ctgSingletonMax proc ω ≤
        elems.toFinset.sup' (toFinset_nonempty_of_length_pos hn) (fun s ↦ f {s}) + ε)} ≤
      δ / 3 := by
  have hU_ne : elems.toFinset.Nonempty := toFinset_nonempty_of_length_pos hn
  have hsup_eq :
      elems.toFinset.sup' hU_ne (fun s ↦ f {s}) =
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun j : Fin elems.length ↦ f {elems[j.1]'j.2}) := by
    apply le_antisymm
    · refine Finset.sup'_le hU_ne _ fun s hs ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hs)
      exact Finset.le_sup' (f := fun j : Fin elems.length ↦ f {elems[j.1]'j.2})
        (Finset.mem_univ ⟨j, hj⟩)
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      exact Finset.le_sup' (f := fun s ↦ f {s}) (List.mem_toFinset.mpr (List.getElem_mem j.2))
  have hbad_sub :
      {ω | ¬ (elems.toFinset.sup' hU_ne (fun s ↦ f {s}) - ε ≤ ctgSingletonMax proc ω ∧
          ctgSingletonMax proc ω ≤ elems.toFinset.sup' hU_ne (fun s ↦ f {s}) + ε)} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin elems.length)),
        {ω | ε ≤ |empiricalMean (fun t ω' ↦ proc.sample (Sum.inl (j, t)) ω') ω -
          f {elems[j.1]'j.2}|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have h_all : ∀ j : Fin elems.length,
        f {elems[j.1]'j.2} - ε ≤
          streamPrefixMean (fun t ↦ proc.sample (Sum.inl (j, t)) ω) proc.nInit le_rfl ∧
        streamPrefixMean (fun t ↦ proc.sample (Sum.inl (j, t)) ω) proc.nInit le_rfl ≤
          f {elems[j.1]'j.2} + ε := fun j ↦ by
      have habs : |streamPrefixMean (fun t ↦ proc.sample (Sum.inl (j, t)) ω) proc.nInit le_rfl -
          f {elems[j.1]'j.2}| ≤ ε := by
        rw [← empiricalMean_eq_streamPrefixMean]
        exact (hnot j (Finset.mem_univ j)).le
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    have hlow : elems.toFinset.sup' hU_ne (fun s ↦ f {s}) - ε ≤ ctgSingletonMax proc ω := by
      rw [hsup_eq, sub_le_iff_le_add]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have h1 := (h_all j).1
      have h2 := Finset.le_sup' (f := fun j : Fin elems.length ↦
        streamPrefixMean (fun t ↦ proc.sample (Sum.inl (j, t)) ω) proc.nInit le_rfl)
        (Finset.mem_univ j)
      change f {elems[j.1]'j.2} ≤ _
      simp only [ctgSingletonMax, singletonMaxFromHist]
      linarith
    have hhigh : ctgSingletonMax proc ω ≤ elems.toFinset.sup' hU_ne (fun s ↦ f {s}) + ε := by
      rw [hsup_eq]
      simp only [ctgSingletonMax, singletonMaxFromHist]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have h1 := (h_all j).2
      have h2 := Finset.le_sup' (f := fun j : Fin elems.length ↦ f {elems[j.1]'j.2})
        (Finset.mem_univ j)
      linarith
    exact hω ⟨hlow, hhigh⟩
  have hsingle : ∀ j : Fin elems.length,
      μ.real {ω | ε ≤ |empiricalMean (fun t ω' ↦ proc.sample (Sum.inl (j, t)) ω') ω -
        f {elems[j.1]'j.2}|} ≤ δ / (3 * (elems.length : ℝ)) := by
    intro j
    have hinj : Function.Injective (fun t : Fin proc.nInit ↦
        (Sum.inl (j, t) : SamplerIndex elems (thresholdRounds κ αp) proc.nInit proc.nMax)) := by
      intro a b hab
      exact (Prod.mk.inj (Sum.inl.inj hab)).2
    have hdiv_eq : 2 / (δ / (3 * (elems.length : ℝ))) = 6 * (elems.length : ℝ) / δ := by
      have hnR : (0 : ℝ) < (elems.length : ℝ) := Nat.cast_pos.mpr hn
      field_simp
      ring
    refine hoeffding_sample_complexity_sharp proc.nInit_pos hR hε (by positivity)
      (proc.indep.precomp hinj) (fun t ↦ (proc.meas _).aemeasurable)
      (fun t ↦ proc.mem_Icc _) (fun t ↦ proc.mean_init j t) ?_
    rw [hdiv_eq]
    exact proc.nInit_ge
  have hnR : (0 : ℝ) < (elems.length : ℝ) := Nat.cast_pos.mpr hn
  calc
    μ.real {ω | ¬ (elems.toFinset.sup' hU_ne (fun s ↦ f {s}) - ε ≤ ctgSingletonMax proc ω ∧
        ctgSingletonMax proc ω ≤ elems.toFinset.sup' hU_ne (fun s ↦ f {s}) + ε)}
        ≤ μ.real (⋃ j ∈ (Finset.univ : Finset (Fin elems.length)),
            {ω | ε ≤ |empiricalMean (fun t ω' ↦ proc.sample (Sum.inl (j, t)) ω') ω -
              f {elems[j.1]'j.2}|}) :=
          measureReal_mono hbad_sub (measure_ne_top μ _)
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin elems.length)),
          μ.real {ω | ε ≤ |empiricalMean (fun t ω' ↦ proc.sample (Sum.inl (j, t)) ω') ω -
            f {elems[j.1]'j.2}|} :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin elems.length)), (δ / (3 * (elems.length : ℝ))) :=
          Finset.sum_le_sum fun j _ ↦ hsingle j
    _ = (elems.length : ℝ) * (δ / (3 * (elems.length : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = δ / 3 := by field_simp

/-- Bad Event 2 (adaptive fixed-size `N₂` failure for any causal measurable `dec`,
Lemma `\ref{lem:clean_event_fixed_size}`): probability `≤ δ / 3`. -/
private lemma prob_fixed_size_bad_le [IsProbabilityMeasure μ]
    (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (hκ : 0 < κ) (hR : 0 < R) (hα0 : 0 < αp) (hα1 : αp < 1) (hε : 0 < ε) (hδ : 0 < δ)
    (dec : (SamplerIndex elems (thresholdRounds κ αp) proc.nInit proc.nMax → ℝ) →
      ℕ → ℕ → Finset α → Bool)
    (hdec_meas : ∀ (r j : ℕ) (S : Finset α),
      S ∈ elems.toFinset.powerset →
      MeasurableSet {hist | dec hist r j S = true})
    (hcausal : ∀ (h₁ h₂ : SamplerIndex elems (thresholdRounds κ αp) proc.nInit proc.nMax → ℝ)
      (k m : ℕ) (S : Finset α),
      m < k →
      (∀ idx ∈ priorFinset (elems := elems) (L := thresholdRounds κ αp)
        (N₁ := proc.nInit) (N₂ := proc.nMax) k, h₁ idx = h₂ idx) →
      dec h₁ (m / elems.length) (m % elems.length) S =
        dec h₂ (m / elems.length) (m % elems.length) S) :
    μ.real {ω | ∃ k : Fin (thresholdRounds κ αp * elems.length),
      ∃ hS : tgState elems hn κ (dec (fun idx ↦ proc.sample idx ω)) k.1 ∈
          elems.toFinset.powerset,
        ε < |streamPrefixMean (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω)
            proc.nMax le_rfl -
          marginalGain f (tgState elems hn κ (dec (fun idx ↦ proc.sample idx ω)) k.1)
            (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))|} ≤ δ / 3 := by
  let M := thresholdRounds κ αp * elems.length
  have hL_pos : 0 < thresholdRounds κ αp := one_le_thresholdRounds hκ hα0 hα1
  have hM_pos : 0 < M := Nat.mul_pos hL_pos hn
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let slotBad : (k : Fin M) → (S : {S : Finset α // S ∈ elems.toFinset.powerset}) →
      Set (Fin proc.nMax → ℝ) :=
    fun k S ↦ {s | ε < |streamPrefixMean s proc.nMax le_rfl -
      marginalGain f S.1 (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))|}
  have hbad_meas : ∀ k S, MeasurableSet (slotBad k S) := fun k S ↦ by
    have hm : Measurable (fun s : Fin proc.nMax → ℝ ↦
        |streamPrefixMean s proc.nMax le_rfl -
          marginalGain f S.1 (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))|) :=
      continuous_abs.measurable.comp
        ((measurable_streamPrefixMean (fun i ↦ measurable_pi_apply i) proc.nMax le_rfl).sub
          measurable_const)
    exact measurableSet_lt measurable_const hm
  have hbad_prob : ∀ k S,
      μ.real {ω | (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, S, t)) ω) ∈ slotBad k S} ≤
        δ / (3 * (M : ℝ)) := by
    intro k S
    have hinj : Function.Injective (fun t : Fin proc.nMax ↦
        (Sum.inr (k, S, t) : SamplerIndex elems (thresholdRounds κ αp) proc.nInit proc.nMax)) := by
      intro a b hab
      exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hab)).2).2
    have hdiv_eq : 2 / (δ / (3 * (M : ℝ))) = 6 * (M : ℝ) / δ := by
      field_simp
      ring
    have hsub :
        {ω | (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, S, t)) ω) ∈ slotBad k S} ⊆
        {ω | ε ≤ |empiricalMean (fun t ω' ↦ proc.sample (Sum.inr (k, S, t)) ω') ω -
          marginalGain f S.1 (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))|} := by
      intro ω hω
      simp only [slotBad, Set.mem_ofPred_eq] at hω ⊢
      rw [empiricalMean_eq_streamPrefixMean]
      exact hω.le
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans ?_
    refine hoeffding_sample_complexity_sharp proc.nMax_pos hR hε (by positivity)
      (proc.indep.precomp hinj) (fun t ↦ (proc.meas _).aemeasurable)
      (fun t ↦ proc.mem_Icc _) (fun t ↦ proc.mean_slot k S t) ?_
    rw [hdiv_eq]
    exact proc.nMax_ge
  have h := prob_adaptive_slot_bad_le proc dec hdec_meas hcausal slotBad hbad_meas
    (by positivity) hbad_prob
  refine h.trans_eq ?_
  dsimp only [M]
  field_simp

/-- Bad Event 3 (adaptive anytime failure for `CTG`, Lemma `\ref{lem:clean_event_all_time}`):
probability `≤ δ / 3`. -/
private lemma prob_ctg_anytime_bad_le [IsProbabilityMeasure μ]
    (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ)
    (hκ : 0 < κ) (hR : 0 < R) (hα0 : 0 < αp) (hα1 : αp < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | ∃ k : Fin (thresholdRounds κ αp * elems.length),
      ∃ hS : ctgState proc ω k.1 ∈ elems.toFinset.powerset,
        ∃ (t : ℕ) (_ : 0 < t) (htN : t ≤ proc.nMax),
          anytimeConfidenceRadius R δ (thresholdRounds κ αp * elems.length) t <
            |streamPrefixMean (fun i : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, i)) ω)
                t htN -
              marginalGain f (ctgState proc ω k.1)
                (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))|} ≤ δ / 3 := by
  let M := thresholdRounds κ αp * elems.length
  have hL_pos : 0 < thresholdRounds κ αp := one_le_thresholdRounds hκ hα0 hα1
  have hM_pos : 0 < M := Nat.mul_pos hL_pos hn
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let slotBad : (k : Fin M) → (S : {S : Finset α // S ∈ elems.toFinset.powerset}) →
      Set (Fin proc.nMax → ℝ) :=
    fun k S ↦ {s | ∃ (t : ℕ) (_ : 0 < t) (htN : t ≤ proc.nMax),
      anytimeConfidenceRadius R δ M t <
        |streamPrefixMean s t htN -
          marginalGain f S.1 (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))|}
  have hbad_meas : ∀ k S, MeasurableSet (slotBad k S) := fun k S ↦ by
    let term : ℕ → Set (Fin proc.nMax → ℝ) := fun t ↦
      if htN : t ≤ proc.nMax then
        {s | anytimeConfidenceRadius R δ M t <
          |streamPrefixMean s t htN -
            marginalGain f S.1 (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))|}
      else ∅
    have hEq : slotBad k S = ⋃ t ∈ Finset.Icc 1 proc.nMax, term t := by
      ext s
      simp only [slotBad, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨t, ht0, htN, hlt⟩
        exact ⟨t, ⟨ht0, htN⟩, by simp [term, htN, hlt]⟩
      · rintro ⟨t, ⟨ht0, htN⟩, hmem⟩
        simp only [term, htN, ↓reduceDIte, Set.mem_ofPred_eq] at hmem
        exact ⟨t, ht0, htN, hmem⟩
    rw [hEq]
    refine Finset.measurableSet_biUnion _ fun t _ ↦ ?_
    by_cases htN : t ≤ proc.nMax
    · simp only [term, htN, ↓reduceDIte]
      have hm : Measurable (fun s : Fin proc.nMax → ℝ ↦
          |streamPrefixMean s t htN -
            marginalGain f S.1 (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))|) :=
        continuous_abs.measurable.comp
          ((measurable_streamPrefixMean (fun i ↦ measurable_pi_apply i) t htN).sub
            measurable_const)
      exact measurableSet_lt measurable_const hm
    · simp only [term, htN, ↓reduceDIte]
      exact MeasurableSet.empty
  have hbad_prob : ∀ k S,
      μ.real {ω | (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, S, t)) ω) ∈ slotBad k S} ≤
        δ / (3 * (M : ℝ)) := by
    intro k S
    have hinj : Function.Injective (fun t : Fin proc.nMax ↦
        (Sum.inr (k, S, t) : SamplerIndex elems (thresholdRounds κ αp) proc.nInit proc.nMax)) := by
      intro a b hab
      exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hab)).2).2
    have hsub :
        {ω | (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, S, t)) ω) ∈ slotBad k S} ⊆
        {ω | ∃ (t : ℕ) (_ : 0 < t) (htN : t ≤ proc.nMax),
          anytimeConfidenceRadius R δ M t ≤
            |prefixMean (fun i ω' ↦ proc.sample (Sum.inr (k, S, i)) ω') t htN ω -
              marginalGain f S.1 (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))|} := by
      intro ω ⟨t, ht0, htN, hlt⟩
      refine ⟨t, ht0, htN, ?_⟩
      rw [prefixMean_eq_streamPrefixMean]
      exact hlt.le
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans ?_
    exact hoeffding_anytime_slot_prob hM_pos hR hδ hδ1 (proc.indep.precomp hinj)
      (fun t ↦ (proc.meas _).aemeasurable) (fun t ↦ proc.mem_Icc _) (fun t ↦ proc.mean_slot k S t)
  have h := prob_adaptive_slot_bad_le proc (ctgDecideFromHist hn κ R αp δ)
    (measurableSet_ctgDecideFromHist κ R αp δ) (ctgDecideFromHist_causal κ R αp δ)
    slotBad hbad_meas (by positivity) hbad_prob
  refine h.trans_eq ?_
  dsimp only [M]
  field_simp

/-! ## Main Theorem (`CTG`), PAC Corollary, and `EPS-AP` Guarantee -/

/-- **Main Theorem for `Confident Threshold Greedy` (`CTG`, reconstructing Theorem `\ref{mainthm}`
and `main.tex:146, 322, 356`)**:
For any monotone nonnegative submodular set function `f : Finset α → ℝ`, nonempty ground list
`elems`, cardinality budget `κ ≥ 1`, accuracy `α ∈ (0, 1)`, additive error `ε > 0`, failure
probability `δ ∈ (0, 1]`, and `NoisyMarginalProcess` with `[0, R]`-bounded independent samples:
with probability at least `1 - δ`, the output `S = ctgOutput proc ω` simultaneously satisfies:
1. **Feasibility**: `S ⊆ elems.toFinset` and `S.card ≤ κ`;
2. **Approximation guarantee**:
   `(1 - Real.exp (-1) - α) * optValue f elems.toFinset κ - 2 * κ * ε ≤ f S`;
3. **Instance-dependent per-call sample complexity (`main.tex:322`)**: at every queried call slot
   `k = r * n + j` where `Δf(S_k, u) ≠ w_r`, `Confident Sample` uses at most
   `min (instSampleBound R δ (L * n) (|Δf(S_k, u) - w_r| / 2)) N₂` samples. -/
theorem ctg_main_theorem [IsProbabilityMeasure μ]
    (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    (hκ : 0 < κ) (hR : 0 < R) (hα0 : 0 < αp) (hα1 : αp < 1)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ) :
    1 - δ ≤ μ.real {ω |
      ctgOutput proc ω ⊆ elems.toFinset ∧
      (ctgOutput proc ω).card ≤ κ ∧
      (1 - Real.exp (-1) - αp) * optValue f elems.toFinset κ - 2 * (κ : ℝ) * ε ≤
        f (ctgOutput proc ω) ∧
      ∀ k : Fin (thresholdRounds κ αp * elems.length),
        let S := ctgState proc ω k.1
        let r := k.1 / elems.length
        let u := elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn)
        let w := thresholdAt (ctgSingletonMax proc ω) αp r
        S.card < κ → u ∉ S → marginalGain f S u ≠ w →
        ctgSlotSamples proc ω k ≤
          min (instSampleBound R δ (thresholdRounds κ αp * elems.length)
            (|marginalGain f S u - w| / 2)) proc.nMax} := by
  let L := thresholdRounds κ αp
  let M := L * elems.length
  have hL_pos : 0 < L := one_le_thresholdRounds hκ hα0 hα1
  have hM_pos : 0 < M := Nat.mul_pos hL_pos hn
  have hU_ne : elems.toFinset.Nonempty := toFinset_nonempty_of_length_pos hn
  let E1 : Set Ω := {ω | ¬ (elems.toFinset.sup' hU_ne (fun s ↦ f {s}) - ε ≤ ctgSingletonMax proc ω ∧
      ctgSingletonMax proc ω ≤ elems.toFinset.sup' hU_ne (fun s ↦ f {s}) + ε)}
  let E2 : Set Ω := {ω | ∃ k : Fin M,
      ∃ hS : ctgState proc ω k.1 ∈ elems.toFinset.powerset,
        ε < |streamPrefixMean (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω)
            proc.nMax le_rfl -
          marginalGain f (ctgState proc ω k.1) (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))|}
  let E3 : Set Ω := {ω | ∃ k : Fin M,
      ∃ hS : ctgState proc ω k.1 ∈ elems.toFinset.powerset,
        ∃ (t : ℕ) (_ : 0 < t) (htN : t ≤ proc.nMax),
          anytimeConfidenceRadius R δ M t <
            |streamPrefixMean (fun i : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, i)) ω)
                t htN -
              marginalGain f (ctgState proc ω k.1)
                (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))|}
  let Bad : Set Ω := E1 ∪ E2 ∪ E3
  have hBad_le : μ.real Bad ≤ δ := by
    have h1 : μ.real E1 ≤ δ / 3 := prob_singleton_bad_le proc hR hε hδ
    have h2 : μ.real E2 ≤ δ / 3 :=
      prob_fixed_size_bad_le proc hκ hR hα0 hα1 hε hδ (ctgDecideFromHist hn κ R αp δ)
        (measurableSet_ctgDecideFromHist κ R αp δ) (ctgDecideFromHist_causal κ R αp δ)
    have h3 : μ.real E3 ≤ δ / 3 := prob_ctg_anytime_bad_le proc hκ hR hα0 hα1 hδ hδ1
    calc
      μ.real Bad ≤ μ.real (E1 ∪ E2) + μ.real E3 := measureReal_union_le _ _
      _ ≤ (μ.real E1 + μ.real E2) + μ.real E3 := add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (δ / 3 + δ / 3) + δ / 3 := by linarith
      _ = δ := by ring
  have hGood_sub : Badᶜ ⊆ {ω |
      ctgOutput proc ω ⊆ elems.toFinset ∧
      (ctgOutput proc ω).card ≤ κ ∧
      (1 - Real.exp (-1) - αp) * optValue f elems.toFinset κ - 2 * (κ : ℝ) * ε ≤
        f (ctgOutput proc ω) ∧
      ∀ k : Fin M,
        let S := ctgState proc ω k.1
        let r := k.1 / elems.length
        let u := elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn)
        let w := thresholdAt (ctgSingletonMax proc ω) αp r
        S.card < κ → u ∉ S → marginalGain f S u ≠ w →
        ctgSlotSamples proc ω k ≤
          min (instSampleBound R δ M (|marginalGain f S u - w| / 2)) proc.nMax} := by
    intro ω hω
    have hnE1 : ω ∉ E1 := fun h ↦ hω (Or.inl (Or.inl h))
    have hnE2 : ω ∉ E2 := fun h ↦ hω (Or.inl (Or.inr h))
    have hnE3 : ω ∉ E3 := fun h ↦ hω (Or.inr h)
    have hd_clean : elems.toFinset.sup' hU_ne (fun s ↦ f {s}) - ε ≤ ctgSingletonMax proc ω ∧
        ctgSingletonMax proc ω ≤ elems.toFinset.sup' hU_ne (fun s ↦ f {s}) + ε := by
      by_contra h; exact hnE1 h
    have hfix_clean : ∀ (k : Fin M) (hS : ctgState proc ω k.1 ∈ elems.toFinset.powerset),
        |streamPrefixMean (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω)
            proc.nMax le_rfl -
          marginalGain f (ctgState proc ω k.1)
            (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))| ≤ ε := by
      intro k hS
      by_contra hgt
      push Not at hgt
      exact hnE2 ⟨k, hS, hgt⟩
    have hany_clean : ∀ (k : Fin M) (hS : ctgState proc ω k.1 ∈ elems.toFinset.powerset)
        (t : ℕ) (_ : 0 < t) (htN : t ≤ proc.nMax),
        |streamPrefixMean (fun i : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, i)) ω)
            t htN -
          marginalGain f (ctgState proc ω k.1)
            (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))| ≤
          anytimeConfidenceRadius R δ M t := by
      intro k hS t ht0 htN
      by_contra hgt
      push Not at hgt
      exact hnE3 ⟨k, hS, t, ht0, htN, hgt⟩
    refine ⟨(ctgOutput_feasible proc ω).1, (ctgOutput_feasible proc ω).2, ?_, ?_⟩
    · refine noisyThresholdGreedy_approx (d := ctgSingletonMax proc ω) hf hmono hf0 hn hκ hα0 hα1
        hε.le ?_ hd_clean.2 ?_ ?_
      · intro x hx
        have hx_le := Finset.le_sup' (f := fun s ↦ f {s}) hx
        linarith [hd_clean.1]
      · intro r hr j hj
        dsimp only
        intro _ _ hdec
        have hlt : r * elems.length + j < thresholdRounds κ αp * elems.length := by
          have : r * elems.length + j < r * elems.length + elems.length := Nat.add_lt_add_left hj _
          have : r * elems.length + elems.length = (r + 1) * elems.length := by ring
          have : (r + 1) * elems.length ≤ thresholdRounds κ αp * elems.length :=
            Nat.mul_le_mul_right _ hr
          omega
        let k : Fin M := ⟨r * elems.length + j, hlt⟩
        have hk_mod : k.1 % elems.length = j := by
          change (r * elems.length + j) % elems.length = j
          rw [mul_comm r elems.length, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hS_pow : ctgState proc ω k.1 ∈ elems.toFinset.powerset :=
          Finset.mem_powerset.mpr (tgState_subset_toFinset elems hn κ _ _)
        simp only [ctgDecideFromHist, hlt, ↓reduceDIte] at hdec
        have hst_eq : slotStreamFromHist (fun idx ↦ proc.sample idx ω) k (ctgState proc ω k.1) =
            fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS_pow⟩, t)) ω := by
          simp only [slotStreamFromHist, hS_pow, ↓reduceDIte]
        change (confidentSample (slotStreamFromHist (fun idx ↦ proc.sample idx ω) k
            (ctgState proc ω k.1)) (thresholdAt (ctgSingletonMax proc ω) αp r)
            (anytimeConfidenceRadius R δ M)).1 = true at hdec
        rw [hst_eq] at hdec
        have hsound := confidentSample_sound_true hε.le (hany_clean k hS_pow) (hfix_clean k hS_pow)
          hdec
        simpa only [ctgState, hk_mod] using hsound
      · intro r hr j hj
        dsimp only
        intro _ _ hdec
        have hlt : r * elems.length + j < thresholdRounds κ αp * elems.length := by
          have : r * elems.length + j < r * elems.length + elems.length := Nat.add_lt_add_left hj _
          have : r * elems.length + elems.length = (r + 1) * elems.length := by ring
          have : (r + 1) * elems.length ≤ thresholdRounds κ αp * elems.length :=
            Nat.mul_le_mul_right _ hr
          omega
        let k : Fin M := ⟨r * elems.length + j, hlt⟩
        have hk_mod : k.1 % elems.length = j := by
          change (r * elems.length + j) % elems.length = j
          rw [mul_comm r elems.length, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hS_pow : ctgState proc ω k.1 ∈ elems.toFinset.powerset :=
          Finset.mem_powerset.mpr (tgState_subset_toFinset elems hn κ _ _)
        simp only [ctgDecideFromHist, hlt, ↓reduceDIte] at hdec
        have hst_eq : slotStreamFromHist (fun idx ↦ proc.sample idx ω) k (ctgState proc ω k.1) =
            fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS_pow⟩, t)) ω := by
          simp only [slotStreamFromHist, hS_pow, ↓reduceDIte]
        change (confidentSample (slotStreamFromHist (fun idx ↦ proc.sample idx ω) k
            (ctgState proc ω k.1)) (thresholdAt (ctgSingletonMax proc ω) αp r)
            (anytimeConfidenceRadius R δ M)).1 = false at hdec
        rw [hst_eq] at hdec
        have hsound := confidentSample_sound_false hε.le (hany_clean k hS_pow) (hfix_clean k hS_pow)
          hdec
        simpa only [ctgState, hk_mod] using hsound
    · intro k
      dsimp only
      intro hcard huS hne
      have hS_pow : ctgState proc ω k.1 ∈ elems.toFinset.powerset :=
        Finset.mem_powerset.mpr (tgState_subset_toFinset elems hn κ _ _)
      have hst_eq : slotStreamFromHist (fun idx ↦ proc.sample idx ω) k (ctgState proc ω k.1) =
          fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS_pow⟩, t)) ω := by
        simp only [slotStreamFromHist, hS_pow, ↓reduceDIte]
      have hcond : (ctgState proc ω k.1).card < κ ∧
          elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn) ∉ ctgState proc ω k.1 := ⟨hcard, huS⟩
      have hslot_eq : ctgSlotSamples proc ω k =
          (confidentSample (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS_pow⟩, t)) ω)
            (thresholdAt (ctgSingletonMax proc ω) αp (k.1 / elems.length))
            (anytimeConfidenceRadius R δ M)).2 := by
        dsimp only [ctgSlotSamples]
        rw [ite_eq_left hcond, hst_eq]
      rw [hslot_eq]
      exact confidentSample_samples_le_instBound hR hδ hδ1 hM_pos hne (hany_clean k hS_pow)
  have hcompl_ge : 1 - δ ≤ μ.real Badᶜ := by
    have huniv : (1 : ℝ) ≤ μ.real Bad + μ.real Badᶜ := by
      have h1 : (Set.univ : Set Ω) = Bad ∪ Badᶜ := (Set.union_compl_self Bad).symm
      calc
        (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
        _ = μ.real (Bad ∪ Badᶜ) := by rw [h1]
        _ ≤ μ.real Bad + μ.real Badᶜ := measureReal_union_le _ _
    linarith
  exact hcompl_ge.trans (measureReal_mono hGood_sub (measure_ne_top μ _))

/-- **Section 6 PAC Corollary (`main.tex:356`)**:
`Confident Threshold Greedy` (`CTG`) is `(2 * ε, δ)`-PAC with a
`(1 - Real.exp (-1) - α)`-approximation guarantee. -/
theorem ctg_isPACApprox [IsProbabilityMeasure μ]
    (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    (hκ : 0 < κ) (hR : 0 < R) (hα0 : 0 < αp) (hα1 : αp < 1)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ) :
    IsPACApprox μ f elems.toFinset κ (ctgOutput proc) (1 - Real.exp (-1) - αp) (2 * ε) δ := by
  rw [isPACApprox_iff]
  refine ⟨ctgOutput_feasible proc, ?_⟩
  refine (ctg_main_theorem hf hmono hf0 hκ hR hα0 hα1 hε hδ hδ1 proc).trans
    (measureReal_mono ?_ (measure_ne_top μ _))
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [hω.2.2.1]

/-- **Fixed-size baseline `EPS-AP` PAC Guarantee (`main.tex:219`)**:
`EPS-AP` (taking `N₂` samples per marginal-gain evaluation) is `(2 * ε, 2 * δ / 3)`-PAC with a
`(1 - Real.exp (-1) - α)`-approximation guarantee. -/
theorem epsAp_isPACApprox [IsProbabilityMeasure μ]
    (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    (hκ : 0 < κ) (hR : 0 < R) (hα0 : 0 < αp) (hα1 : αp < 1)
    (hε : 0 < ε) (hδ : 0 < δ)
    (proc : NoisyMarginalProcess μ f elems hn κ R αp ε δ) :
    IsPACApprox μ f elems.toFinset κ (epsApOutput proc)
      (1 - Real.exp (-1) - αp) (2 * ε) (2 * δ / 3) := by
  let L := thresholdRounds κ αp
  let M := L * elems.length
  have hU_ne : elems.toFinset.Nonempty := toFinset_nonempty_of_length_pos hn
  let E1 : Set Ω := {ω | ¬ (elems.toFinset.sup' hU_ne (fun s ↦ f {s}) - ε ≤ ctgSingletonMax proc ω ∧
      ctgSingletonMax proc ω ≤ elems.toFinset.sup' hU_ne (fun s ↦ f {s}) + ε)}
  let E2 : Set Ω := {ω | ∃ k : Fin M,
      ∃ hS : epsApState proc ω k.1 ∈ elems.toFinset.powerset,
        ε < |streamPrefixMean (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω)
            proc.nMax le_rfl -
          marginalGain f (epsApState proc ω k.1) (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))|}
  let Bad : Set Ω := E1 ∪ E2
  have hBad_le : μ.real Bad ≤ 2 * δ / 3 := by
    have h1 : μ.real E1 ≤ δ / 3 := prob_singleton_bad_le proc hR hε hδ
    have h2 : μ.real E2 ≤ δ / 3 :=
      prob_fixed_size_bad_le proc hκ hR hα0 hα1 hε hδ (epsApDecideFromHist hn κ αp)
        (measurableSet_epsApDecideFromHist κ αp) (epsApDecideFromHist_causal κ αp)
    exact (measureReal_union_le E1 E2).trans (by linarith)
  have hGood_sub : Badᶜ ⊆ {ω |
      (1 - Real.exp (-1) - αp) * optValue f elems.toFinset κ - (κ : ℝ) * (2 * ε) ≤
        f (epsApOutput proc ω)} := by
    intro ω hω
    have hnE1 : ω ∉ E1 := fun h ↦ hω (Or.inl h)
    have hnE2 : ω ∉ E2 := fun h ↦ hω (Or.inr h)
    have hd_clean : elems.toFinset.sup' hU_ne (fun s ↦ f {s}) - ε ≤ ctgSingletonMax proc ω ∧
        ctgSingletonMax proc ω ≤ elems.toFinset.sup' hU_ne (fun s ↦ f {s}) + ε := by
      by_contra h; exact hnE1 h
    have hfix_clean : ∀ (k : Fin M) (hS : epsApState proc ω k.1 ∈ elems.toFinset.powerset),
        |streamPrefixMean (fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS⟩, t)) ω)
            proc.nMax le_rfl -
          marginalGain f (epsApState proc ω k.1)
            (elems[k.1 % elems.length]'(Nat.mod_lt k.1 hn))| ≤ ε := by
      intro k hS
      by_contra hgt
      push Not at hgt
      exact hnE2 ⟨k, hS, hgt⟩
    have happrox := noisyThresholdGreedy_approx (d := ctgSingletonMax proc ω)
      (decide := epsApDecideFromHist hn κ αp (fun idx ↦ proc.sample idx ω))
      hf hmono hf0 hn hκ hα0 hα1 hε.le
      (fun x hx ↦ by
        have hx_le := Finset.le_sup' (f := fun s ↦ f {s}) hx
        linarith [hd_clean.1])
      hd_clean.2
      (fun r hr j hj ↦ by
        dsimp only
        intro _ _ hdec
        have hlt : r * elems.length + j < thresholdRounds κ αp * elems.length := by
          have : r * elems.length + j < r * elems.length + elems.length := Nat.add_lt_add_left hj _
          have : r * elems.length + elems.length = (r + 1) * elems.length := by ring
          have : (r + 1) * elems.length ≤ thresholdRounds κ αp * elems.length :=
            Nat.mul_le_mul_right _ hr
          omega
        let k : Fin M := ⟨r * elems.length + j, hlt⟩
        have hk_mod : k.1 % elems.length = j := by
          change (r * elems.length + j) % elems.length = j
          rw [mul_comm r elems.length, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hS_pow : epsApState proc ω k.1 ∈ elems.toFinset.powerset :=
          Finset.mem_powerset.mpr (tgState_subset_toFinset elems hn κ _ _)
        simp only [epsApDecideFromHist, hlt, ↓reduceDIte, decide_eq_true_eq] at hdec
        have hst_eq : slotStreamFromHist (fun idx ↦ proc.sample idx ω) k (epsApState proc ω k.1) =
            fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS_pow⟩, t)) ω := by
          simp only [slotStreamFromHist, hS_pow, ↓reduceDIte]
        change thresholdAt (ctgSingletonMax proc ω) αp r ≤
          streamPrefixMean (slotStreamFromHist (fun idx ↦ proc.sample idx ω) k
            (epsApState proc ω k.1)) proc.nMax le_rfl at hdec
        rw [hst_eq] at hdec
        have habs := (abs_le.mp (hfix_clean k hS_pow)).2
        simp only [hk_mod] at habs
        change thresholdAt (ctgSingletonMax proc ω) αp r - ε ≤
          marginalGain f (epsApState proc ω k.1) (elems[j]'hj)
        linarith)
      (fun r hr j hj ↦ by
        dsimp only
        intro _ _ hdec
        have hlt : r * elems.length + j < thresholdRounds κ αp * elems.length := by
          have : r * elems.length + j < r * elems.length + elems.length := Nat.add_lt_add_left hj _
          have : r * elems.length + elems.length = (r + 1) * elems.length := by ring
          have : (r + 1) * elems.length ≤ thresholdRounds κ αp * elems.length :=
            Nat.mul_le_mul_right _ hr
          omega
        let k : Fin M := ⟨r * elems.length + j, hlt⟩
        have hk_mod : k.1 % elems.length = j := by
          change (r * elems.length + j) % elems.length = j
          rw [mul_comm r elems.length, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        have hS_pow : epsApState proc ω k.1 ∈ elems.toFinset.powerset :=
          Finset.mem_powerset.mpr (tgState_subset_toFinset elems hn κ _ _)
        simp only [epsApDecideFromHist, hlt, ↓reduceDIte, decide_eq_false_iff_not, not_le] at hdec
        have hst_eq : slotStreamFromHist (fun idx ↦ proc.sample idx ω) k (epsApState proc ω k.1) =
            fun t : Fin proc.nMax ↦ proc.sample (Sum.inr (k, ⟨_, hS_pow⟩, t)) ω := by
          simp only [slotStreamFromHist, hS_pow, ↓reduceDIte]
        change streamPrefixMean (slotStreamFromHist (fun idx ↦ proc.sample idx ω) k
            (epsApState proc ω k.1)) proc.nMax le_rfl <
          thresholdAt (ctgSingletonMax proc ω) αp r at hdec
        rw [hst_eq] at hdec
        have habs := (abs_le.mp (hfix_clean k hS_pow)).1
        simp only [hk_mod] at habs
        change marginalGain f (epsApState proc ω k.1) (elems[j]'hj) ≤
          thresholdAt (ctgSingletonMax proc ω) αp r + ε
        linarith)
    simp only [Set.mem_ofPred_eq]
    change (1 - Real.exp (-1) - αp) * optValue f elems.toFinset κ - (κ : ℝ) * (2 * ε) ≤
      f (noisyThresholdGreedy elems hn κ L
        (epsApDecideFromHist hn κ αp (fun idx ↦ proc.sample idx ω)))
    linarith
  rw [isPACApprox_iff]
  refine ⟨epsApOutput_feasible proc, ?_⟩
  have hcompl_ge : 1 - 2 * δ / 3 ≤ μ.real Badᶜ := by
    have huniv : (1 : ℝ) ≤ μ.real Bad + μ.real Badᶜ := by
      have h1 : (Set.univ : Set Ω) = Bad ∪ Badᶜ := (Set.union_compl_self Bad).symm
      calc
        (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
        _ = μ.real (Bad ∪ Badᶜ) := by rw [h1]
        _ ≤ μ.real Bad + μ.real Badᶜ := measureReal_union_le _ _
    linarith
  exact hcompl_ge.trans (measureReal_mono hGood_sub (measure_ne_top μ _))

end Algorithms

end Papers.arxiv_2312_00155
