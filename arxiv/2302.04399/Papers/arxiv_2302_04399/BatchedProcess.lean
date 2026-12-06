module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v1), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2302_04399.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Canonical Stochastic Process for Weighted Batched Balanced Allocations

This module constructs the canonical probability space, natural filtration, inverse-CDF bin
sampling, binomial bin-count laws, adaptive per-batch allocation policies, load trajectories, and
the random tie-breaking specialization for Dimitrios Los and Thomas Sauerwald, *Balanced
Allocations in Batches: The Tower of Two Choices* (`arXiv:2302.04399`, Sections 2.1, 2.4,
Remark 3.5, and the adaptive batch framework of Sections 3–5).

Fubini disintegration, conditional expectation bridges, single-batch exponential moment
identities, and exponential integrability of batched loads are proved in
`Papers.«arxiv-2302.04399».BatchedDisintegration`.

## Main declarations

* `Papers.«arxiv-2302.04399».BatchStepSpace`, `Papers.«arxiv-2302.04399».AllocTraj`,
  `Papers.«arxiv-2302.04399».allocStepMeasure`, `Papers.«arxiv-2302.04399».allocMeasure`,
  `Papers.«arxiv-2302.04399».batchMeasure`, `Papers.«arxiv-2302.04399».allocFiltration`,
  `Papers.«arxiv-2302.04399».stepUniform`, `Papers.«arxiv-2302.04399».stepWeight`,
  `Papers.«arxiv-2302.04399».windowDraw`, `Papers.«arxiv-2302.04399».batchDraw`: canonical
  infinite product probability space over `ℕ → ℝ × ℝ`, coordinate projections, and natural
  filtration `ℱ^t` revealing steps `< t` (Section 2.1 and Section 2.4).
* `Papers.«arxiv-2302.04399».prefixProb`, `Papers.«arxiv-2302.04399».sampleBin`,
  `Papers.«arxiv-2302.04399».uniformMeasure_real_sampleBin_eq`,
  `Papers.«arxiv-2302.04399».integral_sampleBin`,
  `Papers.«arxiv-2302.04399».exists_coupled_sampleBin`,
  `Papers.«arxiv-2302.04399».hasLaw_batchBinCount`: inverse-CDF sampling of `[n]` from
  `Uniform(0, 1)` along a probability vector `p`, monotone bin coupling, and binomial bin-count
  laws (Section 2.4 and Section 5).
* `Papers.«arxiv-2302.04399».IsAdaptiveBatchPolicy`,
  `Papers.«arxiv-2302.04399».constBatchPolicy`,
  `Papers.«arxiv-2302.04399».batchSortedLoad`,
  `Papers.«arxiv-2302.04399».stepRawLoad`,
  `Papers.«arxiv-2302.04399».stepSortedLoad`,
  `Papers.«arxiv-2302.04399».stepGap`,
  `Papers.«arxiv-2302.04399».mkMarkovPolicy`,
  `Papers.«arxiv-2302.04399».tieBrokenPolicy`: adaptive and Markov per-batch allocation processes
  and the random tie-breaking specialization (Section 2.4, Remark 3.5, Sections 3–5).
-/

public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2302_04399

/-! ### 1. Canonical Probability Space and Natural Filtration -/

/-- The single-step outcome space `ℝ × ℝ`, pairing a uniform bin-selection draw `u_t` with a ball
weight `w_t` (Section 2.4). -/
abbrev BatchStepSpace : Type := ℝ × ℝ

/-- The canonical sample space `ℕ → ℝ × ℝ` of infinite sequences of `(u_t, w_t)` pairs
(Section 2.1 and Section 2.4). -/
abbrev AllocTraj : Type := ℕ → BatchStepSpace

/-- The single-step product measure `(uniformMeasure 0 1).prod μ` on `ℝ × ℝ` for a ball weight
distribution `μ` (Section 2.4). -/
@[expose] def allocStepMeasure (μ : Measure ℝ) : Measure BatchStepSpace :=
  (TauCeti.Probability.uniformMeasure 0 1).prod μ

theorem allocStepMeasure_def (μ : Measure ℝ) :
    allocStepMeasure μ = (TauCeti.Probability.uniformMeasure 0 1).prod μ :=
  rfl

instance isProbabilityMeasure_allocStepMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (allocStepMeasure μ) := by
  rw [allocStepMeasure_def]
  infer_instance

/-- The canonical product probability measure on `AllocTraj` with i.i.d. marginals
`allocStepMeasure μ` (Section 2.4). -/
@[expose] def allocMeasure (μ : Measure ℝ) : Measure AllocTraj :=
  Measure.infinitePi (fun _ : ℕ ↦ allocStepMeasure μ)

theorem allocMeasure_def (μ : Measure ℝ) :
    allocMeasure μ = Measure.infinitePi (fun _ : ℕ ↦ allocStepMeasure μ) :=
  rfl

instance isProbabilityMeasure_allocMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (allocMeasure μ) := by
  rw [allocMeasure_def]
  infer_instance

/-- The product measure on a block of `r` independent step draws `Fin r → ℝ × ℝ`
(Section 2.4). -/
@[expose] def batchMeasure (r : ℕ) (μ : Measure ℝ) : Measure (Fin r → BatchStepSpace) :=
  Measure.pi (fun _ : Fin r ↦ allocStepMeasure μ)

theorem batchMeasure_def (r : ℕ) (μ : Measure ℝ) :
    batchMeasure r μ = Measure.pi (fun _ : Fin r ↦ allocStepMeasure μ) :=
  rfl

instance isProbabilityMeasure_batchMeasure (r : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (batchMeasure r μ) := by
  rw [batchMeasure_def]
  infer_instance

/-- The natural filtration `ℱ^t` on `AllocTraj`, revealing coordinates `< t`
(Section 2.1, line 192). -/
@[expose] def allocFiltration : Filtration ℕ (inferInstance : MeasurableSpace AllocTraj) where
  seq t := Filtration.piFinset (X := fun _ : ℕ ↦ BatchStepSpace) (Finset.range t)
  mono' _ _ hij :=
    Filtration.piFinset.mono (Finset.range_mono hij)
  le' t :=
    (Filtration.piFinset (X := fun _ : ℕ ↦ BatchStepSpace)).le (Finset.range t)

theorem allocFiltration_zero :
    allocFiltration 0 = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro s hs
  rcases hs with ⟨S, _, rfl⟩
  have hsub : Subsingleton (↥(Finset.range 0) → BatchStepSpace) := by
    refine ⟨fun a b ↦ funext fun x ↦ ?_⟩
    have hx := x.2
    simp at hx
  rcases (Set.subsingleton_of_subsingleton (s := S)).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · rw [Set.preimage_empty]
    exact @MeasurableSet.empty _ ⊥
  · have huniv : ({x} : Set (↥(Finset.range 0) → BatchStepSpace)) = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x
    rw [huniv, Set.preimage_univ]
    exact @MeasurableSet.univ _ ⊥

theorem allocFiltration_succ (t : ℕ) :
    allocFiltration (t + 1) = Filtration.piLE (X := fun _ : ℕ ↦ BatchStepSpace) t := by
  change Filtration.piFinset (Finset.range (t + 1)) = Filtration.piLE t
  rw [Nat.range_succ_eq_Iic, Filtration.piLE_eq_comap_frestrictLe]
  rfl

/-- The uniform `[0, 1]` random variable `(ω s).1` driving bin selection at step `s`. -/
@[expose] def stepUniform (s : ℕ) (ω : AllocTraj) : ℝ :=
  (ω s).1

theorem stepUniform_def (s : ℕ) :
    stepUniform s = fun ω ↦ (ω s).1 :=
  rfl

@[simp, grind =]
theorem stepUniform_apply (s : ℕ) (ω : AllocTraj) :
    stepUniform s ω = (ω s).1 :=
  rfl

/-- The ball weight `(ω s).2` at step `s` (0-indexed: `s = 0` is the first ball `w^1`). -/
@[expose] def stepWeight (s : ℕ) (ω : AllocTraj) : ℝ :=
  (ω s).2

theorem stepWeight_def (s : ℕ) :
    stepWeight s = fun ω ↦ (ω s).2 :=
  rfl

@[simp, grind =]
theorem stepWeight_apply (s : ℕ) (ω : AllocTraj) :
    stepWeight s ω = (ω s).2 :=
  rfl

theorem measurable_stepUniform_filtration {s t : ℕ} (hst : s < t) :
    Measurable[allocFiltration t] (stepUniform s) := by
  have hst' : s ∈ Finset.range t := Finset.mem_range.mpr hst
  have hcomp : stepUniform s =
      (fun f : ↥(Finset.range t) → BatchStepSpace ↦ (f ⟨s, hst'⟩).1) ∘
        (Finset.range t).restrict := rfl
  rw [hcomp]
  exact (measurable_fst.comp
    (measurable_pi_apply (⟨s, hst'⟩ : ↥(Finset.range t)))).comp (comap_measurable _)

theorem measurable_stepWeight_filtration {s t : ℕ} (hst : s < t) :
    Measurable[allocFiltration t] (stepWeight s) := by
  have hst' : s ∈ Finset.range t := Finset.mem_range.mpr hst
  have hcomp : stepWeight s =
      (fun f : ↥(Finset.range t) → BatchStepSpace ↦ (f ⟨s, hst'⟩).2) ∘
        (Finset.range t).restrict := rfl
  rw [hcomp]
  exact (measurable_snd.comp
    (measurable_pi_apply (⟨s, hst'⟩ : ↥(Finset.range t)))).comp (comap_measurable _)

theorem hasLaw_stepUniform (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℕ) :
    HasLaw (stepUniform s) (TauCeti.Probability.uniformMeasure 0 1) (allocMeasure μ) := by
  have hmp1 : MeasurePreserving (fun ω : AllocTraj ↦ ω s)
      (allocMeasure μ) (allocStepMeasure μ) := by
    rw [allocMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ allocStepMeasure μ) s
  have hmp2 : MeasurePreserving Prod.fst (allocStepMeasure μ)
      (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [allocStepMeasure_def]
    exact measurePreserving_fst
  exact (hmp2.comp hmp1).hasLaw

theorem hasLaw_stepWeight (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℕ) :
    HasLaw (stepWeight s) μ (allocMeasure μ) := by
  have hmp1 : MeasurePreserving (fun ω : AllocTraj ↦ ω s)
      (allocMeasure μ) (allocStepMeasure μ) := by
    rw [allocMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ allocStepMeasure μ) s
  have hmp2 : MeasurePreserving Prod.snd (allocStepMeasure μ) μ := by
    rw [allocStepMeasure_def]
    exact measurePreserving_snd
  exact (hmp2.comp hmp1).hasLaw

theorem iIndepFun_stepUniform (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun stepUniform (allocMeasure μ) := by
  rw [allocMeasure_def]
  exact iIndepFun_infinitePi (fun _ ↦ measurable_fst)

theorem iIndepFun_stepWeight (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun stepWeight (allocMeasure μ) := by
  rw [allocMeasure_def]
  exact iIndepFun_infinitePi (fun _ ↦ measurable_snd)

/-- The block of `r` consecutive step draws `j ↦ ω (t + j)` starting at step `t`. -/
@[expose] def windowDraw (r t : ℕ) (ω : AllocTraj) : Fin r → BatchStepSpace :=
  fun j ↦ ω (t + j.val)

theorem windowDraw_def (r t : ℕ) :
    windowDraw r t = fun ω j ↦ ω (t + j.val) :=
  rfl

@[simp, grind =]
theorem windowDraw_apply (r t : ℕ) (ω : AllocTraj) (j : Fin r) :
    windowDraw r t ω j = ω (t + j.val) :=
  rfl

theorem measurable_windowDraw (r t : ℕ) :
    Measurable (windowDraw r t) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (t + j.val)

/-- The block of `b` step draws `j ↦ ω (k * b + j)` for batch `k` (Section 2.4). -/
@[expose] def batchDraw (b k : ℕ) (ω : AllocTraj) : Fin b → BatchStepSpace :=
  windowDraw b (k * b) ω

theorem batchDraw_def (b k : ℕ) :
    batchDraw b k = fun ω j ↦ ω (k * b + j.val) :=
  rfl

@[simp, grind =]
theorem batchDraw_apply (b k : ℕ) (ω : AllocTraj) (j : Fin b) :
    batchDraw b k ω j = ω (k * b + j.val) :=
  rfl

theorem measurable_batchDraw (b k : ℕ) :
    Measurable (batchDraw b k) :=
  measurable_windowDraw b (k * b)

/-! ### 2. Inverse-CDF Bin Sampling and Binomial Counts -/

/-- Cumulative prefix probability `∑_{i < k} p_i` of a vector `p : Fin n → ℝ`. -/
@[expose] def prefixProb {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), p i

theorem prefixProb_def {n : ℕ} (p : Fin n → ℝ) (k : ℕ) :
    prefixProb p k = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), p i :=
  rfl

@[simp, grind =]
theorem prefixProb_zero {n : ℕ} (p : Fin n → ℝ) :
    prefixProb p 0 = 0 := by
  simp [prefixProb]

theorem prefixProb_succ {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    prefixProb p (i.val + 1) = prefixProb p i.val + p i := by
  simp only [prefixProb]
  have hfil : Finset.univ.filter (fun j : Fin n ↦ j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hi_not_mem : i ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val) := by
    simp
  rw [hfil, Finset.sum_insert hi_not_mem, add_comm]

theorem prefixProb_eq_sum_univ {n : ℕ} (p : Fin n → ℝ) :
    prefixProb p n = ∑ i : Fin n, p i := by
  simp only [prefixProb]
  have hfil : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
    ext j
    simp
  rw [hfil]

theorem monotone_prefixProb {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i : Fin n, 0 ≤ p i) :
    Monotone (prefixProb p) := by
  intro a b hab
  simp only [prefixProb]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ hp i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

/-- Inverse-CDF bin sampler mapping `u ∈ ℝ` and a probability vector `p : Fin n → ℝ` (`0 < n`)
to a bin `i : Fin n` (Section 2.4). -/
@[expose] def sampleBin {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) (u : ℝ) : Fin n :=
  if h : ∃ i : Fin n, prefixProb p i.val < u ∧ u ≤ prefixProb p (i.val + 1) then
    Fin.find (fun i : Fin n ↦ prefixProb p i.val < u ∧ u ≤ prefixProb p (i.val + 1)) h
  else
    ⟨0, hn⟩

theorem sampleBin_def {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) (u : ℝ) :
    sampleBin hn p u =
      if h : ∃ i : Fin n, prefixProb p i.val < u ∧ u ≤ prefixProb p (i.val + 1) then
        Fin.find (fun i : Fin n ↦ prefixProb p i.val < u ∧ u ≤ prefixProb p (i.val + 1)) h
      else
        ⟨0, hn⟩ :=
  rfl

private lemma exists_prefixProb_interval_of_mem_Ioc {n : ℕ} {p : Fin n → ℝ}
    {k : ℕ} (hk : k ≤ n) {u : ℝ} (hu0 : 0 < u) (huk : u ≤ prefixProb p k) :
    ∃ i : Fin n, i.val < k ∧ prefixProb p i.val < u ∧ u ≤ prefixProb p (i.val + 1) := by
  induction k with
  | zero =>
    rw [prefixProb_zero] at huk
    linarith
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    by_cases huk' : u ≤ prefixProb p k
    · rcases ih hkn.le huk' with ⟨i, hik, h1, h2⟩
      exact ⟨i, Nat.lt_succ_of_lt hik, h1, h2⟩
    · exact ⟨⟨k, hkn⟩, Nat.lt_succ_self k, not_le.mp huk', huk⟩

theorem sampleBin_eq_iff_of_mem_Ioc {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ} (hp : IsProbVec p)
    {u : ℝ} (hu : u ∈ Set.Ioc 0 1) (i : Fin n) :
    sampleBin hn p u = i ↔ prefixProb p i.val < u ∧ u ≤ prefixProb p (i.val + 1) := by
  have hmono := monotone_prefixProb hp.nonneg
  have hu1 : u ≤ prefixProb p n := by
    rw [prefixProb_eq_sum_univ, hp.sum_eq_one]
    exact hu.2
  rcases exists_prefixProb_interval_of_mem_Ioc le_rfl hu.1 hu1 with ⟨j, _, hj1, hj2⟩
  have hex : ∃ a : Fin n, prefixProb p a.val < u ∧ u ≤ prefixProb p (a.val + 1) := ⟨j, hj1, hj2⟩
  rw [sampleBin_def, dite_eq_left_of_eq_true (eq_true hex), Fin.find_eq_iff hex]
  constructor
  · exact fun h' ↦ h'.1
  · intro hi
    refine ⟨hi, fun k hki hk ↦ ?_⟩
    linarith [hmono (Nat.succ_le_of_lt hki)]

private lemma measurable_prefixProb {n : ℕ} (k : ℕ) :
    Measurable (fun p : Fin n → ℝ ↦ prefixProb p k) := by
  simp only [prefixProb]
  exact Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

theorem measurable_uncurry_sampleBin {n : ℕ} (hn : 0 < n) :
    Measurable (fun q : (Fin n → ℝ) × ℝ ↦ sampleBin hn q.1 q.2) := by
  classical
  have hsingle : ∀ i : Fin n,
      MeasurableSet ((fun q : (Fin n → ℝ) × ℝ ↦ sampleBin hn q.1 q.2) ⁻¹' {i}) := by
    intro i
    let intervalSet : Fin n → Set ((Fin n → ℝ) × ℝ) := fun j ↦
      {q | prefixProb q.1 j.val < q.2 ∧ q.2 ≤ prefixProb q.1 (j.val + 1)}
    have hinterval_meas : ∀ j : Fin n, MeasurableSet (intervalSet j) := fun j ↦
      (measurableSet_lt ((measurable_prefixProb j.val).comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd ((measurable_prefixProb (j.val + 1)).comp measurable_fst))
    have hpre : (fun q : (Fin n → ℝ) × ℝ ↦ sampleBin hn q.1 q.2) ⁻¹' {i} =
        (intervalSet i ∩ ⋂ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), (intervalSet j)ᶜ) ∪
        (if i = ⟨0, hn⟩ then ⋂ j : Fin n, (intervalSet j)ᶜ else ∅) := by
      ext q
      split_ifs with hi0
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
          Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff]
        by_cases hex : ∃ a : Fin n, prefixProb q.1 a.val < q.2 ∧ q.2 ≤ prefixProb q.1 (a.val + 1)
        · rw [sampleBin_def, dite_eq_left_of_eq_true (eq_true hex), Fin.find_eq_iff hex]
          rcases hex with ⟨a, ha⟩
          exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun hnone ↦ False.elim (hnone a ha)⟩
        · rw [sampleBin_def, dite_eq_right_of_eq_false (eq_false hex)]
          have hnot : ∀ j : Fin n, q ∉ intervalSet j := fun j hj ↦ hex ⟨j, hj⟩
          exact ⟨fun _ ↦ Or.inr hnot, fun _ ↦ hi0.symm⟩
      · simp only [Set.union_empty, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff]
        by_cases hex : ∃ a : Fin n, prefixProb q.1 a.val < q.2 ∧ q.2 ≤ prefixProb q.1 (a.val + 1)
        · rw [sampleBin_def, dite_eq_left_of_eq_true (eq_true hex), Fin.find_eq_iff hex]
          rfl
        · rw [sampleBin_def, dite_eq_right_of_eq_false (eq_false hex)]
          have hnot : ∀ j : Fin n, q ∉ intervalSet j := fun j hj ↦ hex ⟨j, hj⟩
          exact ⟨fun h0 ↦ False.elim (hi0 h0.symm), fun ⟨hi, _⟩ ↦ False.elim (hnot i hi)⟩
    rw [hpre]
    refine MeasurableSet.union ((hinterval_meas i).inter (Finset.measurableSet_biInter _
      fun j _ ↦ (hinterval_meas j).compl)) ?_
    split_ifs
    · exact MeasurableSet.iInter fun j ↦ (hinterval_meas j).compl
    · exact MeasurableSet.empty
  intro s _
  have hs_eq : (fun q : (Fin n → ℝ) × ℝ ↦ sampleBin hn q.1 q.2) ⁻¹' s =
      ⋃ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ s),
        (fun q : (Fin n → ℝ) × ℝ ↦ sampleBin hn q.1 q.2) ⁻¹' {i} := by
    ext q
    simp
  rw [hs_eq]
  exact Finset.measurableSet_biUnion _ fun i _ ↦ hsingle i

theorem measurable_sampleBin {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) :
    Measurable (sampleBin hn p) :=
  (measurable_uncurry_sampleBin hn).comp ((measurable_const (a := p)).prodMk measurable_id)

theorem uniformMeasure_sampleBin_eq {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ} (hp : IsProbVec p)
    (i : Fin n) :
    TauCeti.Probability.uniformMeasure 0 1 {u | sampleBin hn p u = i} = ENNReal.ofReal (p i) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hsub1 : 0 ≤ prefixProb p i.val := by
    rw [← prefixProb_zero p]
    exact monotone_prefixProb hp.nonneg (Nat.zero_le _)
  have hsub2 : prefixProb p (i.val + 1) ≤ 1 := by
    rw [← hp.sum_eq_one, ← prefixProb_eq_sum_univ]
    exact monotone_prefixProb hp.nonneg (Nat.succ_le_of_lt i.isLt)
  have hinter : {u | sampleBin hn p u = i} ∩ Set.Ioc 0 1 =
      Set.Ioc (prefixProb p i.val) (prefixProb p (i.val + 1)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨heq, hu⟩
      exact (sampleBin_eq_iff_of_mem_Ioc hn hp hu i).mp heq
    · rintro ⟨h1, h2⟩
      have hu : u ∈ Set.Ioc 0 1 := ⟨lt_of_le_of_lt hsub1 h1, h2.trans hsub2⟩
      exact ⟨(sampleBin_eq_iff_of_mem_Ioc hn hp hu i).mpr ⟨h1, h2⟩, hu⟩
  rw [hinter, Real.volume_Ioc, prefixProb_succ, add_sub_cancel_left]
  simp

theorem uniformMeasure_real_sampleBin_eq {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ} (hp : IsProbVec p)
    (i : Fin n) :
    (TauCeti.Probability.uniformMeasure 0 1).real {u | sampleBin hn p u = i} = p i := by
  simp [Measure.real, uniformMeasure_sampleBin_eq hn hp i, ENNReal.toReal_ofReal (hp.nonneg i)]

theorem integral_sampleBin {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ} (hp : IsProbVec p)
    (f : Fin n → ℝ) :
    (∫ u, f (sampleBin hn p u) ∂TauCeti.Probability.uniformMeasure 0 1) =
      ∑ i : Fin n, p i * f i := by
  have hdecomp : ∀ u, f (sampleBin hn p u) =
      ∑ i : Fin n, {v | sampleBin hn p v = i}.indicator (fun _ ↦ f i) u := by
    intro u
    rw [Finset.sum_eq_single (sampleBin hn p u)]
    · simp
    · intro j _ hji
      simp [Set.indicator_of_notMem, Ne.symm hji]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [hdecomp]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : MeasurableSet {v | sampleBin hn p v = i} :=
      (measurable_sampleBin hn p) (measurableSet_singleton i)
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul,
      uniformMeasure_real_sampleBin_eq hn hp i]
  · have hm : MeasurableSet {v | sampleBin hn p v = i} :=
      (measurable_sampleBin hn p) (measurableSet_singleton i)
    exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hm

private lemma exists_swap_disjoint_Ioc {x₁ x₂ δ : ℝ}
    (hx₁0 : 0 ≤ x₁) (hx₁1 : x₁ + δ ≤ 1) (hx₂0 : 0 ≤ x₂) (hx₂1 : x₂ + δ ≤ 1)
    (hdisj : Disjoint (Set.Ioc x₁ (x₁ + δ)) (Set.Ioc x₂ (x₂ + δ))) :
    ∃ τ : ℝ → ℝ, Measurable τ ∧
      MeasurePreserving τ (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 1) ∧
      (∀ u, τ (τ u) = u) ∧
      (∀ u ∈ Set.Ioc 0 1, τ u ∈ Set.Ioc 0 1) ∧
      (∀ v ∈ Set.Ioc x₂ (x₂ + δ), τ v ∈ Set.Ioc x₁ (x₁ + δ)) ∧
      (∀ v, v ∉ Set.Ioc x₁ (x₁ + δ) → v ∉ Set.Ioc x₂ (x₂ + δ) → τ v = v) := by
  let U := Set.Ioc x₁ (x₁ + δ)
  let V := Set.Ioc x₂ (x₂ + δ)
  let τ : ℝ → ℝ := fun u ↦ if u ∈ U then u - x₁ + x₂ else if u ∈ V then u - x₂ + x₁ else u
  have hU_sub : U ⊆ Set.Ioc 0 1 := fun u hu ↦ ⟨lt_of_le_of_lt hx₁0 hu.1, hu.2.trans hx₁1⟩
  have hV_sub : V ⊆ Set.Ioc 0 1 := fun u hu ↦ ⟨lt_of_le_of_lt hx₂0 hu.1, hu.2.trans hx₂1⟩
  have hτU : ∀ x ∈ U, τ x = x - x₁ + x₂ := fun x hx ↦ by
    dsimp only [τ]; split_ifs; rfl
  have hτV : ∀ x ∈ V, τ x = x - x₂ + x₁ := fun x hx ↦ by
    have hxU : x ∉ U := Set.disjoint_right.mp hdisj hx
    dsimp only [τ]; split_ifs; rfl
  have hτO : ∀ x, x ∉ U → x ∉ V → τ x = x := fun x hxU hxV ↦ by
    dsimp only [τ]; split_ifs; rfl
  have hUV : ∀ x ∈ U, τ x ∈ V := fun x hx ↦ by
    rw [hτU x hx]
    simp only [U, V, Set.mem_Ioc] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  have hVU : ∀ x ∈ V, τ x ∈ U := fun x hx ↦ by
    rw [hτV x hx]
    simp only [U, V, Set.mem_Ioc] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  have hτ_meas : Measurable τ :=
    Measurable.ite measurableSet_Ioc ((measurable_id.sub measurable_const).add measurable_const)
      (Measurable.ite measurableSet_Ioc
        ((measurable_id.sub measurable_const).add measurable_const) measurable_id)
  have hτ_inv : ∀ u, τ (τ u) = u := by
    intro u
    by_cases huU : u ∈ U
    · rw [hτV (τ u) (hUV u huU), hτU u huU]; ring
    · by_cases huV : u ∈ V
      · rw [hτU (τ u) (hVU u huV), hτV u huV]; ring
      · rw [hτO u huU huV, hτO u huU huV]
  have hτ_mem : ∀ u ∈ Set.Ioc 0 1, τ u ∈ Set.Ioc 0 1 := by
    intro u hu
    by_cases huU : u ∈ U
    · exact hV_sub (hUV u huU)
    · by_cases huV : u ∈ V
      · exact hU_sub (hVU u huV)
      · rwa [hτO u huU huV]
  have hτ_mp : MeasurePreserving τ (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 0 1) := by
    refine ⟨hτ_meas, ?_⟩
    ext S hS
    rw [Measure.map_apply hτ_meas hS, TauCeti.Probability.uniformMeasure_apply,
      TauCeti.Probability.uniformMeasure_apply]
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
    have hdecomp_pre : (τ ⁻¹' S) ∩ Set.Ioc 0 1 =
        ((τ ⁻¹' S) ∩ U) ∪ (((τ ⁻¹' S) ∩ V) ∪ ((τ ⁻¹' S) ∩ (Set.Ioc 0 1 \ (U ∪ V)))) := by
      ext u
      have h1 := @hU_sub u
      have h2 := @hV_sub u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_sdiff]
      tauto
    have hdecomp_img : S ∩ Set.Ioc 0 1 =
        (S ∩ V) ∪ ((S ∩ U) ∪ (S ∩ (Set.Ioc 0 1 \ (U ∪ V)))) := by
      ext u
      have h1 := @hU_sub u
      have h2 := @hV_sub u
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
      tauto
    have h1 : volume ((τ ⁻¹' S) ∩ U) = volume (S ∩ V) := by
      have hpre : (τ ⁻¹' S) ∩ U = (fun u ↦ u + (x₂ - x₁)) ⁻¹' (S ∩ V) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨huS, huU⟩
          rw [hτU u huU] at huS
          refine ⟨by convert huS using 1; ring, ?_⟩
          simp only [U, V, Set.mem_Ioc] at huU ⊢
          constructor <;> linarith [huU.1, huU.2]
        · rintro ⟨huS, huV⟩
          have huU : u ∈ U := by
            simp only [U, V, Set.mem_Ioc] at huV ⊢
            constructor <;> linarith [huV.1, huV.2]
          refine ⟨?_, huU⟩
          rw [hτU u huU]
          convert huS using 1; ring
      rw [hpre, measure_preimage_add_right]
    have h2 : volume ((τ ⁻¹' S) ∩ V) = volume (S ∩ U) := by
      have hpre : (τ ⁻¹' S) ∩ V = (fun u ↦ u + (x₁ - x₂)) ⁻¹' (S ∩ U) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨huS, huV⟩
          rw [hτV u huV] at huS
          refine ⟨by convert huS using 1; ring, ?_⟩
          simp only [U, V, Set.mem_Ioc] at huV ⊢
          constructor <;> linarith [huV.1, huV.2]
        · rintro ⟨huS, huU⟩
          have huV : u ∈ V := by
            simp only [U, V, Set.mem_Ioc] at huU ⊢
            constructor <;> linarith [huU.1, huU.2]
          refine ⟨?_, huV⟩
          rw [hτV u huV]
          convert huS using 1; ring
      rw [hpre, measure_preimage_add_right]
    have h3 : (τ ⁻¹' S) ∩ (Set.Ioc 0 1 \ (U ∪ V)) = S ∩ (Set.Ioc 0 1 \ (U ∪ V)) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, Set.mem_union]
      constructor
      · rintro ⟨huS, hu01, huUV⟩
        rw [hτO u (fun h ↦ huUV (Or.inl h)) (fun h ↦ huUV (Or.inr h))] at huS
        exact ⟨huS, hu01, huUV⟩
      · rintro ⟨huS, hu01, huUV⟩
        rw [hτO u (fun h ↦ huUV (Or.inl h)) (fun h ↦ huUV (Or.inr h))]
        exact ⟨huS, hu01, huUV⟩
    have hd_pre1 : Disjoint ((τ ⁻¹' S) ∩ U)
        (((τ ⁻¹' S) ∩ V) ∪ ((τ ⁻¹' S) ∩ (Set.Ioc 0 1 \ (U ∪ V)))) := by
      rw [Set.disjoint_left]; intro u hu1 hu2
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff] at hu1 hu2
      rcases hu2 with ⟨_, huV⟩ | ⟨_, _, hnotUV⟩
      · exact Set.disjoint_left.mp hdisj hu1.2 huV
      · exact hnotUV (Or.inl hu1.2)
    have hd_pre2 : Disjoint ((τ ⁻¹' S) ∩ V) ((τ ⁻¹' S) ∩ (Set.Ioc 0 1 \ (U ∪ V))) := by
      rw [Set.disjoint_left]; intro u hu1 hu2
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union] at hu1 hu2
      exact hu2.2.2 (Or.inr hu1.2)
    have hd_img1 : Disjoint (S ∩ V) ((S ∩ U) ∪ (S ∩ (Set.Ioc 0 1 \ (U ∪ V)))) := by
      rw [Set.disjoint_left]; intro u hu1 hu2
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff] at hu1 hu2
      rcases hu2 with ⟨_, huU⟩ | ⟨_, _, hnotUV⟩
      · exact Set.disjoint_right.mp hdisj hu1.2 huU
      · exact hnotUV (Or.inr hu1.2)
    have hd_img2 : Disjoint (S ∩ U) (S ∩ (Set.Ioc 0 1 \ (U ∪ V))) := by
      rw [Set.disjoint_left]; intro u hu1 hu2
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union] at hu1 hu2
      exact hu2.2.2 (Or.inl hu1.2)
    have hm_pre2 : MeasurableSet ((τ ⁻¹' S) ∩ V) := (hτ_meas hS).inter measurableSet_Ioc
    have hm_pre3 : MeasurableSet ((τ ⁻¹' S) ∩ (Set.Ioc 0 1 \ (U ∪ V))) :=
      (hτ_meas hS).inter (measurableSet_Ioc.diff (measurableSet_Ioc.union measurableSet_Ioc))
    have hm_img2 : MeasurableSet (S ∩ U) := hS.inter measurableSet_Ioc
    have hm_img3 : MeasurableSet (S ∩ (Set.Ioc 0 1 \ (U ∪ V))) :=
      hS.inter (measurableSet_Ioc.diff (measurableSet_Ioc.union measurableSet_Ioc))
    rw [hdecomp_pre, measure_union hd_pre1 (hm_pre2.union hm_pre3),
      measure_union hd_pre2 hm_pre3, h1, h2, h3,
      hdecomp_img, measure_union hd_img1 (hm_img2.union hm_img3),
      measure_union hd_img2 hm_img3]
  exact ⟨τ, hτ_meas, hτ_mp, hτ_inv, hτ_mem, hVU, hτO⟩

/-- Monotone coupling of two probability vectors `p` and `p̃` on `Uniform(0, 1)`: on any bin `j`
where `p̃ j ≤ p j`, there is a measurable map `τ : ℝ → ℝ` preserving `uniformMeasure 0 1` such
that `sampleBin hn p̃ (τ u) = j` implies `sampleBin hn p u = j` for `u ∈ Set.Ioc 0 1`
(used in Theorem 5.2, lines 1213–1215). -/
theorem exists_coupled_sampleBin {n : ℕ} (hn : 0 < n) {p p' : Fin n → ℝ}
    (hp : IsProbVec p) (hp' : IsProbVec p') (j : Fin n) (hjp : p' j ≤ p j) :
    ∃ τ : ℝ → ℝ, Measurable τ ∧
      MeasurePreserving τ (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 0 1) ∧
      ∀ u ∈ Set.Ioc 0 1, sampleBin hn p' (τ u) = j → sampleBin hn p u = j := by
  let a := prefixProb p j.val
  let b := prefixProb p (j.val + 1)
  let c := prefixProb p' j.val
  let d := prefixProb p' (j.val + 1)
  let L := p' j
  have ha0 : 0 ≤ a := by
    rw [← prefixProb_zero p]
    exact monotone_prefixProb hp.nonneg (Nat.zero_le _)
  have hb1 : b ≤ 1 := by
    rw [← hp.sum_eq_one, ← prefixProb_eq_sum_univ]
    exact monotone_prefixProb hp.nonneg (Nat.succ_le_of_lt j.isLt)
  have hc0 : 0 ≤ c := by
    rw [← prefixProb_zero p']
    exact monotone_prefixProb hp'.nonneg (Nat.zero_le _)
  have hd1 : d ≤ 1 := by
    rw [← hp'.sum_eq_one, ← prefixProb_eq_sum_univ]
    exact monotone_prefixProb hp'.nonneg (Nat.succ_le_of_lt j.isLt)
  have hba : b - a = p j := by simp [a, b, prefixProb_succ]
  have hdc : d = c + L := by simp [c, d, L, prefixProb_succ]
  have hL0 : 0 ≤ L := hp'.nonneg j
  let Ia := Set.Ioc a (a + L)
  let Jc := Set.Ioc c (c + L)
  have hex_intervals : ∃ x₁ x₂ δ : ℝ,
      0 ≤ δ ∧ 0 ≤ x₁ ∧ x₁ + δ ≤ 1 ∧ 0 ≤ x₂ ∧ x₂ + δ ≤ 1 ∧
      Disjoint (Set.Ioc x₁ (x₁ + δ)) (Set.Ioc x₂ (x₂ + δ)) ∧
      Set.Ioc x₁ (x₁ + δ) = Ia \ Jc ∧ Set.Ioc x₂ (x₂ + δ) = Jc \ Ia := by
    rcases le_total a c with hac | hca
    · by_cases hLc : L ≤ c - a
      · refine ⟨a, c, L, hL0, ha0, by linarith, hc0, by linarith, ?_, ?_, ?_⟩
        · rw [Set.disjoint_left]; intro u hu1 hu2
          simp only [Set.mem_Ioc] at hu1 hu2; linarith
        · ext u; simp only [Ia, Jc, Set.mem_sdiff, Set.mem_Ioc]
          exact ⟨fun h ↦ ⟨h, fun h' ↦ by linarith⟩, fun h ↦ h.1⟩
        · ext u; simp only [Ia, Jc, Set.mem_sdiff, Set.mem_Ioc]
          exact ⟨fun h ↦ ⟨h, fun h' ↦ by linarith⟩, fun h ↦ h.1⟩
      · refine ⟨a, a + L, c - a, by linarith, ha0, by linarith, by linarith, by linarith,
          ?_, ?_, ?_⟩
        · rw [Set.disjoint_left]; intro u hu1 hu2
          simp only [Set.mem_Ioc] at hu1 hu2; linarith
        · ext u; simp only [Ia, Jc, Set.mem_sdiff, Set.mem_Ioc]
          constructor
          · rintro ⟨hu1, hu2⟩
            exact ⟨⟨hu1, by linarith⟩, fun h' ↦ by linarith⟩
          · rintro ⟨⟨hu1, hu2⟩, hnot⟩
            refine ⟨hu1, ?_⟩
            by_contra hgt
            exact hnot ⟨by linarith, by linarith⟩
        · ext u; simp only [Ia, Jc, Set.mem_sdiff, Set.mem_Ioc]
          constructor
          · rintro ⟨hu1, hu2⟩
            exact ⟨⟨by linarith, by linarith⟩, fun h' ↦ by linarith⟩
          · rintro ⟨⟨hu1, hu2⟩, hnot⟩
            refine ⟨?_, by linarith⟩
            by_contra hle
            exact hnot ⟨by linarith, by linarith⟩
    · by_cases hLa : L ≤ a - c
      · refine ⟨a, c, L, hL0, ha0, by linarith, hc0, by linarith, ?_, ?_, ?_⟩
        · rw [Set.disjoint_left]; intro u hu1 hu2
          simp only [Set.mem_Ioc] at hu1 hu2; linarith
        · ext u; simp only [Ia, Jc, Set.mem_sdiff, Set.mem_Ioc]
          exact ⟨fun h ↦ ⟨h, fun h' ↦ by linarith⟩, fun h ↦ h.1⟩
        · ext u; simp only [Ia, Jc, Set.mem_sdiff, Set.mem_Ioc]
          exact ⟨fun h ↦ ⟨h, fun h' ↦ by linarith⟩, fun h ↦ h.1⟩
      · refine ⟨c + L, c, a - c, by linarith, by linarith, by linarith, hc0, by linarith,
          ?_, ?_, ?_⟩
        · rw [Set.disjoint_left]; intro u hu1 hu2
          simp only [Set.mem_Ioc] at hu1 hu2; linarith
        · ext u; simp only [Ia, Jc, Set.mem_sdiff, Set.mem_Ioc]
          constructor
          · rintro ⟨hu1, hu2⟩
            exact ⟨⟨by linarith, by linarith⟩, fun h' ↦ by linarith⟩
          · rintro ⟨⟨hu1, hu2⟩, hnot⟩
            refine ⟨?_, by linarith⟩
            by_contra hle
            exact hnot ⟨by linarith, by linarith⟩
        · ext u; simp only [Ia, Jc, Set.mem_sdiff, Set.mem_Ioc]
          constructor
          · rintro ⟨hu1, hu2⟩
            exact ⟨⟨hu1, by linarith⟩, fun h' ↦ by linarith⟩
          · rintro ⟨⟨hu1, hu2⟩, hnot⟩
            refine ⟨hu1, ?_⟩
            by_contra hgt
            exact hnot ⟨by linarith, by linarith⟩
  rcases hex_intervals with ⟨x₁, x₂, δ, _, hx₁0, hx₁1, hx₂0, hx₂1, hdisj, hU_eq, hV_eq⟩
  rcases exists_swap_disjoint_Ioc hx₁0 hx₁1 hx₂0 hx₂1 hdisj with
    ⟨τ, hτ_meas, hτ_mp, hτ_inv, hτ_mem, hVU, hτO⟩
  refine ⟨τ, hτ_meas, hτ_mp, fun u hu hsample ↦ ?_⟩
  have hτuJ : τ u ∈ Jc := by
    have h := (sampleBin_eq_iff_of_mem_Ioc hn hp' (hτ_mem u hu) j).mp hsample
    simpa [Jc, ← hdc] using h
  have huI : u ∈ Ia := by
    rw [← hτ_inv u]
    by_cases hτuI : τ u ∈ Ia
    · have hnotU : τ u ∉ Set.Ioc x₁ (x₁ + δ) := by rw [hU_eq]; exact fun h ↦ h.2 hτuJ
      have hnotV : τ u ∉ Set.Ioc x₂ (x₂ + δ) := by rw [hV_eq]; exact fun h ↦ h.2 hτuI
      rwa [hτO (τ u) hnotU hnotV]
    · have hmemV : τ u ∈ Set.Ioc x₂ (x₂ + δ) := by rw [hV_eq]; exact ⟨hτuJ, hτuI⟩
      have hmemU : τ (τ u) ∈ Ia \ Jc := hU_eq ▸ hVU (τ u) hmemV
      exact hmemU.1
  exact (sampleBin_eq_iff_of_mem_Ioc hn hp hu j).mpr ⟨huI.1, by linarith [huI.2]⟩

/-- Under `batchMeasure b μ`, the number of balls in a batch of size `b` landing in bin `i` has
distribution `Bin(b, p i)` (Section 2.4 and Section 5). -/
theorem hasLaw_batchBinCount {n : ℕ} (hn : 0 < n) (b : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : Fin n → ℝ} (hp : IsProbVec p) (i : Fin n) :
    HasLaw
      (fun z : Fin b → BatchStepSpace ↦
        (Finset.univ.filter (fun j : Fin b ↦ sampleBin hn p (z j).1 = i)).card)
      Bin(b, ⟨p i, hp.nonneg i, hp.le_one i⟩)
      (batchMeasure b μ) := by
  let q : unitInterval := ⟨p i, hp.nonneg i, hp.le_one i⟩
  let X : Fin b → (Fin b → BatchStepSpace) → ℕ :=
    fun j z ↦ if sampleBin hn p (z j).1 = i then 1 else 0
  have hcount : (fun z : Fin b → BatchStepSpace ↦
      (Finset.univ.filter (fun j : Fin b ↦ sampleBin hn p (z j).1 = i)).card) =
      fun z ↦ ∑ j : Fin b, X j z := by
    ext z
    simp only [X, Finset.card_filter]
  rw [hcount, batchMeasure_def, ← Measure.infinitePi_eq_pi]
  have hindep : iIndepFun X (Measure.infinitePi (fun _ : Fin b ↦ allocStepMeasure μ)) :=
    iIndepFun_infinitePi fun _ ↦
      Measurable.ite (((measurable_sampleBin hn p).comp measurable_fst) (measurableSet_singleton i))
        measurable_const measurable_const
  have hlaw : ∀ j : Fin b, HasLaw (X j) Ber((1 : ℕ), 0, q)
      (Measure.infinitePi (fun _ : Fin b ↦ allocStepMeasure μ)) := by
    intro j
    have hmp1 : MeasurePreserving (fun z : Fin b → BatchStepSpace ↦ z j)
        (Measure.infinitePi (fun _ : Fin b ↦ allocStepMeasure μ)) (allocStepMeasure μ) :=
      measurePreserving_eval_infinitePi (fun _ : Fin b ↦ allocStepMeasure μ) j
    have hmp2 : MeasurePreserving Prod.fst (allocStepMeasure μ)
        (TauCeti.Probability.uniformMeasure 0 1) := by
      rw [allocStepMeasure_def]
      exact measurePreserving_fst
    have hmp3 : MeasurePreserving (fun u : ℝ ↦ if sampleBin hn p u = i then (1 : ℕ) else 0)
        (TauCeti.Probability.uniformMeasure 0 1) Ber((1 : ℕ), 0, q) := by
      have hm : Measurable (fun u : ℝ ↦ if sampleBin hn p u = i then (1 : ℕ) else 0) :=
        Measurable.ite ((measurable_sampleBin hn p) (measurableSet_singleton i))
          measurable_const measurable_const
      refine ⟨hm, ?_⟩
      refine eq_bernoulliMeasure (fun s hs h1 h0 ↦ ?_) (fun s hs h1 h0 ↦ ?_)
        (fun s hs h1 h0 ↦ ?_) (fun s hs h1 h0 ↦ ?_)
      · rw [Measure.map_apply hm hs]
        have huniv :
            (fun u : ℝ ↦ if sampleBin hn p u = i then (1 : ℕ) else 0) ⁻¹' s = Set.univ := by
          ext u; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; split_ifs <;> assumption
        rw [huniv, measure_univ]
      · rw [Measure.map_apply hm hs]
        have hpre : (fun u : ℝ ↦ if sampleBin hn p u = i then (1 : ℕ) else 0) ⁻¹' s =
            {u | sampleBin hn p u = i} := by
          ext u; simp only [Set.mem_preimage]; split_ifs with hu <;> simp [hu, h1, h0]
        rw [hpre, uniformMeasure_sampleBin_eq hn hp i, ENNReal.ofReal_eq_coe_nnreal (hp.nonneg i)]
        rfl
      · rw [Measure.map_apply hm hs]
        have hpre : (fun u : ℝ ↦ if sampleBin hn p u = i then (1 : ℕ) else 0) ⁻¹' s =
            {u | sampleBin hn p u = i}ᶜ := by
          ext u
          simp only [Set.mem_preimage, Set.mem_compl_iff]
          split_ifs with hu <;> simp [hu, h1, h0]
        have hm_set : MeasurableSet {u | sampleBin hn p u = i} :=
          (measurable_sampleBin hn p) (measurableSet_singleton i)
        rw [hpre, prob_compl_eq_one_sub hm_set, uniformMeasure_sampleBin_eq hn hp i,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (hp.nonneg i),
          ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (hp.le_one i))]
        rfl
      · rw [Measure.map_apply hm hs]
        have hemp : (fun u : ℝ ↦ if sampleBin hn p u = i then (1 : ℕ) else 0) ⁻¹' s = ∅ := by
          ext u; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          split_ifs <;> assumption
        rw [hemp, measure_empty]
    exact ((hmp3.comp hmp2).comp hmp1).hasLaw
  simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hlaw

/-! ### 3. Adaptive Per-Batch Allocation Processes and Tie-Breaking -/

/-- An adaptive per-batch allocation policy `policy : ℕ → AllocTraj → Fin n → ℝ` chooses at the
start of batch `k` (step `k * b`) a probability allocation vector measurably with respect to
`allocFiltration (k * b)` (Section 2.4 and Section 5, Theorem 5.2). -/
@[expose] def IsAdaptiveBatchPolicy {n : ℕ} (b : ℕ) (policy : ℕ → AllocTraj → Fin n → ℝ) : Prop :=
  (∀ k : ℕ, Measurable[allocFiltration (k * b)] (policy k)) ∧
  (∀ k : ℕ, ∀ ω : AllocTraj, IsProbVec (policy k ω))

@[simp, grind =]
theorem isAdaptiveBatchPolicy_iff {n : ℕ} (b : ℕ) (policy : ℕ → AllocTraj → Fin n → ℝ) :
    IsAdaptiveBatchPolicy b policy ↔
      (∀ k : ℕ, Measurable[allocFiltration (k * b)] (policy k)) ∧
      (∀ k : ℕ, ∀ ω : AllocTraj, IsProbVec (policy k ω)) :=
  Iff.rfl

/-- A time-invariant probability allocation vector `p : Fin n → ℝ` viewed as an adaptive batch
policy (Section 2.4). -/
@[expose] def constBatchPolicy {n : ℕ} (p : Fin n → ℝ) : ℕ → AllocTraj → Fin n → ℝ :=
  fun _ _ ↦ p

theorem constBatchPolicy_def {n : ℕ} (p : Fin n → ℝ) :
    constBatchPolicy p = fun _ _ ↦ p :=
  rfl

@[simp, grind =]
theorem constBatchPolicy_apply {n : ℕ} (p : Fin n → ℝ) (k : ℕ) (ω : AllocTraj) :
    constBatchPolicy p k ω = p :=
  rfl

theorem isAdaptiveBatchPolicy_constBatchPolicy {n : ℕ} (b : ℕ) {p : Fin n → ℝ}
    (hp : IsProbVec p) :
    IsAdaptiveBatchPolicy b (constBatchPolicy p) :=
  ⟨fun _ ↦ measurable_const, fun _ _ ↦ hp⟩

/-- The decreasingly sorted normalized load vector `y^{k * b}` at the start of batch `k`
under batch size `b` and adaptive policy `policy` (Section 2.4, lines 385–394). -/
@[expose] def batchSortedLoad {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) : ℕ → AllocTraj → Fin n → ℝ
  | 0, _ => 0
  | k + 1, ω =>
      batchSortedUpdate
        (batchSortedLoad hn b policy k ω)
        (fun j : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω j).1)
        (fun j : Fin b ↦ (batchDraw b k ω j).2)
        b

@[simp, grind =]
theorem batchSortedLoad_zero {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (ω : AllocTraj) :
    batchSortedLoad hn b policy 0 ω = 0 :=
  rfl

@[simp, grind =]
theorem batchSortedLoad_succ {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (k : ℕ) (ω : AllocTraj) :
    batchSortedLoad hn b policy (k + 1) ω =
      batchSortedUpdate
        (batchSortedLoad hn b policy k ω)
        (fun j : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω j).1)
        (fun j : Fin b ↦ (batchDraw b k ω j).2)
        b :=
  rfl

/-- The raw (pre-sorting) normalized load vector `z^t` at step `t = (t / b) * b + (t % b)`
(Section 2.4 and Section 4.1). -/
@[expose] def stepRawLoad {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (t : ℕ) (ω : AllocTraj) : Fin n → ℝ :=
  batchRawUpdate
    (batchSortedLoad hn b policy (t / b) ω)
    (fun j : Fin b ↦ sampleBin hn (policy (t / b) ω) (batchDraw b (t / b) ω j).1)
    (fun j : Fin b ↦ (batchDraw b (t / b) ω j).2)
    (t % b)

theorem stepRawLoad_def {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (t : ℕ) (ω : AllocTraj) :
    stepRawLoad hn b policy t ω =
      batchRawUpdate
        (batchSortedLoad hn b policy (t / b) ω)
        (fun j : Fin b ↦ sampleBin hn (policy (t / b) ω) (batchDraw b (t / b) ω j).1)
        (fun j : Fin b ↦ (batchDraw b (t / b) ω j).2)
        (t % b) :=
  rfl

/-- The decreasingly sorted normalized load vector `y^t` at step `t` (Section 2.1 and
Section 2.4). -/
@[expose] def stepSortedLoad {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (t : ℕ) (ω : AllocTraj) : Fin n → ℝ :=
  sortDesc (stepRawLoad hn b policy t ω)

theorem stepSortedLoad_def {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (t : ℕ) (ω : AllocTraj) :
    stepSortedLoad hn b policy t ω = sortDesc (stepRawLoad hn b policy t ω) :=
  rfl

/-- The normalized load gap `Gap(t) = y_1^t` at step `t` (Section 2.1, line 186). -/
@[expose] def stepGap {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (t : ℕ) (ω : AllocTraj) : ℝ :=
  gap (stepSortedLoad hn b policy t ω)

theorem stepGap_def {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (t : ℕ) (ω : AllocTraj) :
    stepGap hn b policy t ω = gap (stepSortedLoad hn b policy t ω) :=
  rfl

private lemma eq_sortDesc_of_antitone_of_card_filter_eq {n : ℕ} {u x : Fin n → ℝ}
    (hu : Antitone u)
    (hcard : ∀ t : ℝ, (Finset.univ.filter (fun i : Fin n ↦ t ≤ u i)).card =
      (Finset.univ.filter (fun i : Fin n ↦ t ≤ x i)).card) :
    u = sortDesc x := by
  have hcount_ge : ∀ (z : Fin n → ℝ), Antitone z → ∀ (k : Fin n) (t : ℝ), t ≤ z k →
      k.val + 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ t ≤ z i)).card := by
    intro z hz k t htk
    have hsub : Finset.univ.filter (fun i : Fin n ↦ i.val ≤ k.val) ⊆
        Finset.univ.filter (fun i : Fin n ↦ t ≤ z i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact htk.trans (hz (Fin.le_iff_val_le_val.mpr hi))
    have hmap : Finset.map ⟨Fin.val, Fin.val_injective⟩
        (Finset.univ.filter (fun i : Fin n ↦ i.val ≤ k.val)) = Finset.range (k.val + 1) := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ Nat.lt_succ_of_le hi,
        fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm (Nat.succ_le_of_lt k.isLt)⟩, Nat.le_of_lt_succ hm, rfl⟩⟩
    calc
      k.val + 1 = (Finset.univ.filter (fun i : Fin n ↦ i.val ≤ k.val)).card := by
        rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Finset.card_range]
      _ ≤ (Finset.univ.filter (fun i : Fin n ↦ t ≤ z i)).card := Finset.card_le_card hsub
  have hcount_lt : ∀ (z : Fin n → ℝ), Antitone z → ∀ (k : Fin n) (t : ℝ), z k < t →
      (Finset.univ.filter (fun i : Fin n ↦ t ≤ z i)).card ≤ k.val := by
    intro z hz k t hkt
    have hsub : Finset.univ.filter (fun i : Fin n ↦ t ≤ z i) ⊆
        Finset.univ.filter (fun i : Fin n ↦ i.val < k.val) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hnot
      linarith [hz (Fin.le_iff_val_le_val.mpr (not_lt.mp hnot))]
    have hmap : Finset.map ⟨Fin.val, Fin.val_injective⟩
        (Finset.univ.filter (fun i : Fin n ↦ i.val < k.val)) = Finset.range k.val := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun hm ↦ ⟨⟨m, lt_trans hm k.isLt⟩, hm, rfl⟩⟩
    calc
      (Finset.univ.filter (fun i : Fin n ↦ t ≤ z i)).card
        ≤ (Finset.univ.filter (fun i : Fin n ↦ i.val < k.val)).card := Finset.card_le_card hsub
      _ = k.val := by
        rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Finset.card_range]
  have hsort_count : ∀ t : ℝ,
      (Finset.univ.filter (fun i : Fin n ↦ t ≤ sortDesc x i)).card =
        (Finset.univ.filter (fun i : Fin n ↦ t ≤ x i)).card := fun t ↦ by
    simp only [Finset.card_filter]
    exact sum_comp_sortDesc (fun r : ℝ ↦ if t ≤ r then (1 : ℕ) else 0) x
  ext k
  apply le_antisymm
  · by_contra hgt
    have c1 := hcount_ge u hu k (u k) le_rfl
    have c2 := hcount_lt (sortDesc x) (antitone_sortDesc x) k (u k) (not_le.mp hgt)
    rw [hcard (u k), ← hsort_count (u k)] at c1
    omega
  · by_contra hgt
    have c1 := hcount_ge (sortDesc x) (antitone_sortDesc x) k (sortDesc x k) le_rfl
    have c2 := hcount_lt u hu k (sortDesc x k) (not_le.mp hgt)
    rw [hsort_count (sortDesc x k), ← hcard (sortDesc x k)] at c1
    omega

/-- Any antitone vector is fixed by `sortDesc`. -/
theorem sortDesc_of_antitone {n : ℕ} {y : Fin n → ℝ} (hy : Antitone y) :
    sortDesc y = y :=
  (eq_sortDesc_of_antitone_of_card_filter_eq hy fun _ ↦ rfl).symm

/-- Sorting in descending order is idempotent. -/
@[simp]
theorem sortDesc_idem {n : ℕ} (y : Fin n → ℝ) :
    sortDesc (sortDesc y) = sortDesc y :=
  sortDesc_of_antitone (antitone_sortDesc y)

/-- Subtracting a constant commutes with `sortDesc`. -/
theorem sortDesc_sub_const {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    sortDesc (fun i ↦ x i - c) = fun i ↦ sortDesc x i - c := by
  symm
  refine eq_sortDesc_of_antitone_of_card_filter_eq
    (fun i j hij ↦ sub_le_sub_right (antitone_sortDesc x hij) c) fun t ↦ ?_
  have hfil : ∀ u : Fin n → ℝ,
      Finset.univ.filter (fun i : Fin n ↦ t ≤ u i - c) =
        Finset.univ.filter (fun i : Fin n ↦ t + c ≤ u i) := by
    intro u
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_sub_iff_add_le
  rw [hfil, hfil]
  simp only [Finset.card_filter]
  exact sum_comp_sortDesc (fun r : ℝ ↦ if t + c ≤ r then (1 : ℕ) else 0) x

/-- For a zero-sum vector `y`, `sortedNormalizedLoad y` equals `sortDesc y`. -/
theorem sortedNormalizedLoad_of_sum_eq_zero {n : ℕ} {y : Fin n → ℝ}
    (hy : (∑ i : Fin n, y i) = 0) :
    sortedNormalizedLoad y = sortDesc y := by
  have hnorm : normalizedLoad y = y := by
    ext i
    simp [normalizedLoad_apply, totalWeight_def, hy]
  rw [sortedNormalizedLoad_def, hnorm]

/-- For a sorted normalized vector `y`, `gap y` equals `y 0`. -/
theorem gap_eq_apply_zero_of_isSortedNormalized {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ}
    (hy : IsSortedNormalized y) :
    gap y = y ⟨0, hn⟩ := by
  rw [gap_eq_sortedNormalizedLoad_zero hn, sortedNormalizedLoad_of_sum_eq_zero hy.2,
    sortDesc_of_antitone hy.1]

/-- For any zero-sum vector `z`, `gap (sortDesc z) = gap z`. -/
theorem gap_sortDesc_of_sum_eq_zero {n : ℕ} {z : Fin n → ℝ}
    (hz : (∑ i : Fin n, z i) = 0) :
    gap (sortDesc z) = gap z := by
  by_cases hn : 0 < n
  · rw [gap_eq_sortedNormalizedLoad_zero hn (sortDesc z),
      gap_eq_sortedNormalizedLoad_zero hn z,
      sortedNormalizedLoad_of_sum_eq_zero (by rw [sum_sortDesc_eq, hz]),
      sortedNormalizedLoad_of_sum_eq_zero hz, sortDesc_idem]
  · simp [gap_def, hn]

theorem isSortedNormalized_batchSortedLoad {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (k : ℕ) (ω : AllocTraj) :
    IsSortedNormalized (batchSortedLoad hn b policy k ω) := by
  induction k with
  | zero =>
    rw [batchSortedLoad_zero]
    exact ⟨fun _ _ _ ↦ le_rfl, by simp⟩
  | succ k ih =>
    rw [batchSortedLoad_succ]
    exact isSortedNormalized_batchSortedUpdate hn ih.2 _ _ b

theorem sum_stepRawLoad_eq_zero {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (t : ℕ) (ω : AllocTraj) :
    (∑ i : Fin n, stepRawLoad hn b policy t ω i) = 0 := by
  rw [stepRawLoad_def, sum_batchRawUpdate_eq hn,
    (isSortedNormalized_batchSortedLoad hn b policy (t / b) ω).2]

theorem isSortedNormalized_stepSortedLoad {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (t : ℕ) (ω : AllocTraj) :
    IsSortedNormalized (stepSortedLoad hn b policy t ω) :=
  isSortedNormalized_sortDesc_of_sum_eq_zero (sum_stepRawLoad_eq_zero hn b policy t ω)

@[simp]
theorem stepRawLoad_zero {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (ω : AllocTraj) :
    stepRawLoad hn b policy 0 ω = 0 := by
  simp [stepRawLoad_def]

@[simp]
theorem stepSortedLoad_zero {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (ω : AllocTraj) :
    stepSortedLoad hn b policy 0 ω = 0 := by
  simp [stepSortedLoad_def]

theorem stepRawLoad_mul_right {n : ℕ} (hn : 0 < n) {b : ℕ} (hb : 0 < b)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (k : ℕ) (ω : AllocTraj) :
    stepRawLoad hn b policy (k * b) ω = batchSortedLoad hn b policy k ω := by
  simp [stepRawLoad_def, Nat.mul_div_cancel k hb]

theorem stepSortedLoad_mul_right {n : ℕ} (hn : 0 < n) {b : ℕ} (hb : 0 < b)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (k : ℕ) (ω : AllocTraj) :
    stepSortedLoad hn b policy (k * b) ω = batchSortedLoad hn b policy k ω := by
  rw [stepSortedLoad_def, stepRawLoad_mul_right hn hb]
  exact sortDesc_of_antitone (isSortedNormalized_batchSortedLoad hn b policy k ω).1

private lemma batchSortedLoad_zero_batch {n : ℕ} (hn : 0 < n)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (k : ℕ) (ω : AllocTraj) :
    batchSortedLoad hn 0 policy k ω = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [batchSortedLoad_succ, batchSortedUpdate_def, ih]

theorem stepSortedLoad_mul_add_le {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (k : ℕ) {r : ℕ} (hr : r ≤ b) (ω : AllocTraj) :
    stepSortedLoad hn b policy (k * b + r) ω =
      batchSortedUpdate
        (batchSortedLoad hn b policy k ω)
        (fun j : Fin b ↦ sampleBin hn (policy k ω) (batchDraw b k ω j).1)
        (fun j : Fin b ↦ (batchDraw b k ω j).2)
        r := by
  rcases eq_or_lt_of_le hr with hrb | hlt
  · rw [hrb]
    by_cases hb : b = 0
    · subst hb
      simp [stepSortedLoad_def, stepRawLoad_def, batchSortedUpdate_def,
        batchSortedLoad_zero_batch]
    · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
      have hmul : k * b + b = (k + 1) * b := by ring
      rw [hmul, stepSortedLoad_mul_right hn hb_pos, batchSortedLoad_succ]
  · have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le r) hlt
    have hdiv : (k * b + r) / b = k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb_pos, Nat.div_eq_of_lt hlt, zero_add]
    have hmod : (k * b + r) % b = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    simp [stepSortedLoad_def, stepRawLoad_def, batchSortedUpdate_def, hdiv, hmod]

theorem stepRawLoad_mul_add_succ {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (k : ℕ) (r : Fin b) (hr : r.val + 1 < b)
    (ω : AllocTraj) (i : Fin n) :
    stepRawLoad hn b policy (k * b + (r.val + 1)) ω i =
      stepRawLoad hn b policy (k * b + r.val) ω i +
        ((if sampleBin hn (policy k ω) (batchDraw b k ω r).1 = i
            then (batchDraw b k ω r).2 else 0) -
          (batchDraw b k ω r).2 / (n : ℝ)) := by
  have hb_pos : 0 < b := r.pos
  have hlt1 : r.val < b := r.isLt
  have hdiv1 : (k * b + r.val) / b = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb_pos, Nat.div_eq_of_lt hlt1, zero_add]
  have hmod1 : (k * b + r.val) % b = r.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1]
  have hdiv2 : (k * b + (r.val + 1)) / b = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb_pos, Nat.div_eq_of_lt hr, zero_add]
  have hmod2 : (k * b + (r.val + 1)) % b = r.val + 1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  simp only [stepRawLoad_def, hdiv1, hmod1, hdiv2, hmod2]
  exact batchRawUpdate_succ _ _ _ r i

theorem stepGap_eq_stepSortedLoad_zero {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (t : ℕ) (ω : AllocTraj) :
    stepGap hn b policy t ω = stepSortedLoad hn b policy t ω ⟨0, hn⟩ :=
  gap_eq_apply_zero_of_isSortedNormalized hn (isSortedNormalized_stepSortedLoad hn b policy t ω)

theorem stepGap_eq_gap_stepRawLoad {n : ℕ} (hn : 0 < n) (b : ℕ)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (t : ℕ) (ω : AllocTraj) :
    stepGap hn b policy t ω = gap (stepRawLoad hn b policy t ω) := by
  rw [stepGap_def, stepSortedLoad_def]
  exact gap_sortDesc_of_sum_eq_zero (sum_stepRawLoad_eq_zero hn b policy t ω)

theorem stepGap_mul_right {n : ℕ} (hn : 0 < n) {b : ℕ} (hb : 0 < b)
    (policy : ℕ → AllocTraj → Fin n → ℝ) (k : ℕ) (ω : AllocTraj) :
    stepGap hn b policy (k * b) ω = batchSortedLoad hn b policy k ω ⟨0, hn⟩ := by
  rw [stepGap_eq_stepSortedLoad_zero, stepSortedLoad_mul_right hn hb]

/-! #### Continuity and Measurability of `sortDesc` and `tieBrokenProbVec` -/

private lemma abs_sortDesc_sub_le_aux {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    sortDesc x i ≤ sortDesc y i + ‖x - y‖ := by
  by_contra hgt
  have hlt : sortDesc y i + ‖x - y‖ < sortDesc x i := not_le.mp hgt
  have hsub : Finset.univ.filter (fun j : Fin n ↦ sortDesc x i ≤ x j) ⊆
      Finset.univ.filter (fun j : Fin n ↦ sortDesc y i < y j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hjnorm : x j - y j ≤ ‖x - y‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - y) j))
    linarith
  have hcard1 : i.val + 1 ≤ (Finset.univ.filter (fun j : Fin n ↦ sortDesc x i ≤ x j)).card := by
    have hsort : (Finset.univ.filter (fun j : Fin n ↦ sortDesc x i ≤ x j)).card =
        (Finset.univ.filter (fun j : Fin n ↦ sortDesc x i ≤ sortDesc x j)).card := by
      simp only [Finset.card_filter]
      exact (sum_comp_sortDesc (fun r : ℝ ↦ if sortDesc x i ≤ r then (1 : ℕ) else 0) x).symm
    rw [hsort]
    have hsub' : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val) ⊆
        Finset.univ.filter (fun j : Fin n ↦ sortDesc x i ≤ sortDesc x j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact antitone_sortDesc x (Fin.le_iff_val_le_val.mpr hj)
    have hmap : Finset.map ⟨Fin.val, Fin.val_injective⟩
        (Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val)) = Finset.range (i.val + 1) := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ Nat.lt_succ_of_le hj,
        fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm (Nat.succ_le_of_lt i.isLt)⟩, Nat.le_of_lt_succ hm, rfl⟩⟩
    calc
      i.val + 1 = (Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val)).card := by
        rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Finset.card_range]
      _ ≤ (Finset.univ.filter (fun j : Fin n ↦ sortDesc x i ≤ sortDesc x j)).card :=
        Finset.card_le_card hsub'
  have hcard2 : (Finset.univ.filter (fun j : Fin n ↦ sortDesc y i < y j)).card ≤
      i.val := by
    have hsort : (Finset.univ.filter (fun j : Fin n ↦ sortDesc y i < y j)).card =
        (Finset.univ.filter (fun j : Fin n ↦ sortDesc y i < sortDesc y j)).card := by
      simp only [Finset.card_filter]
      exact (sum_comp_sortDesc (fun r : ℝ ↦ if sortDesc y i < r then (1 : ℕ) else 0) y).symm
    rw [hsort]
    have hsub' : Finset.univ.filter (fun j : Fin n ↦ sortDesc y i < sortDesc y j) ⊆
        Finset.univ.filter (fun j : Fin n ↦ j.val < i.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hnot
      linarith [antitone_sortDesc y (Fin.le_iff_val_le_val.mpr (not_lt.mp hnot))]
    have hmap : Finset.map ⟨Fin.val, Fin.val_injective⟩
        (Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)) = Finset.range i.val := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hm ↦ ⟨⟨m, lt_trans hm i.isLt⟩, hm, rfl⟩⟩
    calc
      (Finset.univ.filter (fun j : Fin n ↦ sortDesc y i < sortDesc y j)).card
        ≤ (Finset.univ.filter (fun j : Fin n ↦ j.val < i.val)).card := Finset.card_le_card hsub'
      _ = i.val := by
        rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Finset.card_range]
  have h12 := Finset.card_le_card hsub
  omega

theorem lipschitzWith_sortDesc (n : ℕ) :
    LipschitzWith 1 (sortDesc : (Fin n → ℝ) → Fin n → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  rw [Real.dist_eq, abs_le]
  constructor
  · have h := abs_sortDesc_sub_le_aux y x i
    rw [norm_sub_rev] at h
    linarith [dist_eq_norm x y]
  · have h := abs_sortDesc_sub_le_aux x y i
    linarith [dist_eq_norm x y]

theorem continuous_sortDesc (n : ℕ) :
    Continuous (sortDesc : (Fin n → ℝ) → Fin n → ℝ) :=
  (lipschitzWith_sortDesc n).continuous

theorem measurable_sortDesc (n : ℕ) :
    Measurable (sortDesc : (Fin n → ℝ) → Fin n → ℝ) :=
  (continuous_sortDesc n).measurable

theorem measurable_uncurry_tieBrokenProbVec (n : ℕ) :
    Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ tieBrokenProbVec q.1 q.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  have h_eq : (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ tieBrokenProbVec q.1 q.2 i) =
      fun q ↦ (∑ j : Fin n, if q.2 j = q.2 i then q.1 j else 0) /
        (∑ j : Fin n, if q.2 j = q.2 i then (1 : ℝ) else 0) := by
    ext ⟨p, y⟩
    simp [tieBrokenProbVec_apply, Finset.sum_filter, Finset.sum_boole]
  rw [h_eq]
  refine Measurable.div ?_ ?_
  · refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hm : MeasurableSet {q : (Fin n → ℝ) × (Fin n → ℝ) | q.2 j = q.2 i} :=
      measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd)
        ((measurable_pi_apply i).comp measurable_snd)
    exact Measurable.ite hm ((measurable_pi_apply j).comp measurable_fst) measurable_const
  · refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hm : MeasurableSet {q : (Fin n → ℝ) × (Fin n → ℝ) | q.2 j = q.2 i} :=
      measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd)
        ((measurable_pi_apply i).comp measurable_snd)
    exact Measurable.ite hm measurable_const measurable_const

theorem measurable_tieBrokenProbVec {n : ℕ} (p : Fin n → ℝ) :
    Measurable (tieBrokenProbVec p) :=
  (measurable_uncurry_tieBrokenProbVec n).comp ((measurable_const (a := p)).prodMk measurable_id)

/-! #### Markov Policies and Random Tie-Breaking -/

private def mkMarkovPair {n : ℕ} (hn : 0 < n) (b : ℕ)
    (stepRule : ℕ → (Fin n → ℝ) → Fin n → ℝ) :
    ℕ → AllocTraj → (Fin n → ℝ) × (Fin n → ℝ)
  | 0, _ => (stepRule 0 0, 0)
  | k + 1, ω =>
      let prev := mkMarkovPair hn b stepRule k ω
      let yNext := batchSortedUpdate prev.2
        (fun j : Fin b ↦ sampleBin hn prev.1 (batchDraw b k ω j).1)
        (fun j : Fin b ↦ (batchDraw b k ω j).2) b
      (stepRule (k + 1) yNext, yNext)

/-- State-dependent (Markov) batch allocation policy constructed from a sequence of state rules
`stepRule : ℕ → (Fin n → ℝ) → Fin n → ℝ` (Section 2.4). -/
def mkMarkovPolicy {n : ℕ} (hn : 0 < n) (b : ℕ)
    (stepRule : ℕ → (Fin n → ℝ) → Fin n → ℝ) (k : ℕ) (ω : AllocTraj) : Fin n → ℝ :=
  (mkMarkovPair hn b stepRule k ω).1

private lemma mkMarkovPair_snd_eq {n : ℕ} (hn : 0 < n) (b : ℕ)
    (stepRule : ℕ → (Fin n → ℝ) → Fin n → ℝ) (k : ℕ) (ω : AllocTraj) :
    (mkMarkovPair hn b stepRule k ω).2 =
      batchSortedLoad hn b (mkMarkovPolicy hn b stepRule) k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change batchSortedUpdate (mkMarkovPair hn b stepRule k ω).2
        (fun j : Fin b ↦ sampleBin hn (mkMarkovPolicy hn b stepRule k ω) (batchDraw b k ω j).1)
        (fun j : Fin b ↦ (batchDraw b k ω j).2) b =
      batchSortedLoad hn b (mkMarkovPolicy hn b stepRule) (k + 1) ω
    rw [ih, batchSortedLoad_succ]

@[simp]
theorem mkMarkovPolicy_zero {n : ℕ} (hn : 0 < n) (b : ℕ)
    (stepRule : ℕ → (Fin n → ℝ) → Fin n → ℝ) (ω : AllocTraj) :
    mkMarkovPolicy hn b stepRule 0 ω = stepRule 0 0 := by
  rfl

@[simp]
theorem mkMarkovPolicy_succ {n : ℕ} (hn : 0 < n) (b : ℕ)
    (stepRule : ℕ → (Fin n → ℝ) → Fin n → ℝ) (k : ℕ) (ω : AllocTraj) :
    mkMarkovPolicy hn b stepRule (k + 1) ω =
      stepRule (k + 1) (batchSortedLoad hn b (mkMarkovPolicy hn b stepRule) (k + 1) ω) := by
  change stepRule (k + 1) (mkMarkovPair hn b stepRule (k + 1) ω).2 = _
  rw [mkMarkovPair_snd_eq]

theorem mkMarkovPolicy_eq {n : ℕ} (hn : 0 < n) (b : ℕ)
    (stepRule : ℕ → (Fin n → ℝ) → Fin n → ℝ) (k : ℕ) (ω : AllocTraj) :
    mkMarkovPolicy hn b stepRule k ω =
      stepRule k (batchSortedLoad hn b (mkMarkovPolicy hn b stepRule) k ω) := by
  cases k with
  | zero => rfl
  | succ k => exact mkMarkovPolicy_succ hn b stepRule k ω

/-- The adaptive batch policy corresponding to random tie-breaking `p̃(y^{k*b})` applied to a fixed
base allocation vector `p` (Section 2.4, equation (1), lines 398–421). -/
@[expose] def tieBrokenPolicy {n : ℕ} (hn : 0 < n) (b : ℕ) (p : Fin n → ℝ) :
    ℕ → AllocTraj → Fin n → ℝ :=
  mkMarkovPolicy hn b (fun _ y ↦ tieBrokenProbVec p y)

theorem tieBrokenPolicy_def {n : ℕ} (hn : 0 < n) (b : ℕ) (p : Fin n → ℝ) :
    tieBrokenPolicy hn b p = mkMarkovPolicy hn b (fun _ y ↦ tieBrokenProbVec p y) :=
  rfl

theorem tieBrokenPolicy_eq {n : ℕ} (hn : 0 < n) (b : ℕ) (p : Fin n → ℝ)
    (k : ℕ) (ω : AllocTraj) :
    tieBrokenPolicy hn b p k ω =
      tieBrokenProbVec p (batchSortedLoad hn b (tieBrokenPolicy hn b p) k ω) :=
  mkMarkovPolicy_eq hn b (fun _ y ↦ tieBrokenProbVec p y) k ω

theorem tieBrokenPolicy_zero {n : ℕ} (hn : 0 < n) (b : ℕ) {p : Fin n → ℝ} (hp : IsProbVec p)
    (ω : AllocTraj) :
    tieBrokenPolicy hn b p 0 ω = oneChoiceVec n := by
  rw [tieBrokenPolicy_eq, batchSortedLoad_zero]
  exact tieBrokenProbVec_const hp (fun _ _ ↦ rfl)

theorem batchSortedLoad_tieBrokenPolicy_one {n : ℕ} (hn : 0 < n) (b : ℕ) {p : Fin n → ℝ}
    (hp : IsProbVec p) (ω : AllocTraj) :
    batchSortedLoad hn b (tieBrokenPolicy hn b p) 1 ω =
      batchSortedLoad hn b (constBatchPolicy (oneChoiceVec n)) 1 ω := by
  simp [batchSortedLoad_succ, tieBrokenPolicy_zero hn b hp]

theorem satisfiesC3_tieBrokenPolicy {n : ℕ} (hn : 0 < n) (b : ℕ) {p : Fin n → ℝ} {C : ℝ}
    (hp : SatisfiesC3 p C) (k : ℕ) (ω : AllocTraj) :
    SatisfiesC3 (tieBrokenPolicy hn b p k ω) C := by
  rw [tieBrokenPolicy_eq]
  exact satisfiesC3_tieBrokenProbVec hp _

theorem sum_mul_tieBrokenPolicy_eq {n : ℕ} (hn : 0 < n) (b : ℕ) (p : Fin n → ℝ)
    (k : ℕ) (ω : AllocTraj) (f : Fin n → ℝ)
    (hf : ∀ i j : Fin n,
      batchSortedLoad hn b (tieBrokenPolicy hn b p) k ω i =
        batchSortedLoad hn b (tieBrokenPolicy hn b p) k ω j → f i = f j) :
    (∑ i : Fin n, f i * tieBrokenPolicy hn b p k ω i) = ∑ i : Fin n, f i * p i := by
  rw [tieBrokenPolicy_eq]
  exact sum_mul_tieBrokenProbVec_eq p _ f hf

end Papers.arxiv_2302_04399
