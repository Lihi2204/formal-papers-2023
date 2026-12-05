module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Kernel.Matrix.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Discrete-Time Markov Chains and Path Measure Semantics

This module formalizes finite discrete-time Markov chains (DTMCs), their canonical cylinder
probability measure on infinite paths via `TauCeti.Probability.markovChainLaw`, the four
omega-regular path events (`Safe`, `CoBuchi`, `Buchi`, `Reach`), bottom strongly connected
components (BSCCs), and the exact reduction of `Safe`, `CoBuchi`, and `Buchi` probabilities
to reachability linear systems.
-/

public section

namespace Papers.arxiv_2306_05806

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

/-- A finite discrete-time Markov chain (DTMC) `M = (S, s_I, δ, ℓ)` over finite state space `S`
and atomic proposition type `AP` (Section 2.1). -/
@[ext]
structure DTMC (S AP : Type*) [Fintype S] [DecidableEq S] where
  /-- Initial state `s_I`. -/
  init : S
  /-- Transition probability function `δ : S × S → [0, 1]`. -/
  trans : S → S → ℝ
  /-- Every transition probability is nonnegative. -/
  trans_nonneg : ∀ s s', 0 ≤ trans s s'
  /-- Transition probabilities out of every state sum to `1`. -/
  trans_sum_one : ∀ s, ∑ s' : S, trans s s' = 1
  /-- State labeling function `ℓ : S → 2^AP`. -/
  label : S → Set AP

namespace DTMC

/-! ### Path-Space Operations and Omega-Regular Events -/

section PathSpace

variable {S : Type*}

/-- Cylinder set `C_ρ` of infinite sequences extending a nonempty finite prefix
`ρ : Fin (n + 1) → S`. -/
@[expose] def Cylinder {n : ℕ} (ρ : Fin (n + 1) → S) : Set (ℕ → S) :=
  {π | ∀ i : Fin (n + 1), π i.1 = ρ i}

theorem mem_cylinder_iff {n : ℕ} {ρ : Fin (n + 1) → S} {π : ℕ → S} :
    π ∈ Cylinder ρ ↔ ∀ i : Fin (n + 1), π i.1 = ρ i := Iff.rfl

/-- Cylinder sets are measurable. -/
theorem measurableSet_cylinder [MeasurableSpace S] [DiscreteMeasurableSpace S]
    {n : ℕ} (ρ : Fin (n + 1) → S) : MeasurableSet (Cylinder ρ) := by
  have h : Cylinder ρ = ⋂ i : Fin (n + 1), (fun π : ℕ → S => π i.1) ⁻¹' {ρ i} := by
    ext π; simp [Cylinder]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply i.1) MeasurableSet.of_discrete

/-- One-step shift of a path: `shiftPath π n = π (n + 1)`. -/
@[expose] def shiftPath (π : ℕ → S) : ℕ → S := fun n => π (n + 1)

/-- Suffix of a path starting at position `k`: `suffixPath π k n = π (k + n)`. -/
@[expose] def suffixPath (π : ℕ → S) (k : ℕ) : ℕ → S := fun n => π (k + n)

theorem shiftPath_apply (π : ℕ → S) (n : ℕ) : shiftPath π n = π (n + 1) := rfl

theorem suffixPath_apply (π : ℕ → S) (k n : ℕ) : suffixPath π k n = π (k + n) := rfl

@[simp] theorem suffixPath_zero (π : ℕ → S) : suffixPath π 0 = π := by
  ext n; exact congrArg π (Nat.zero_add n)

theorem suffixPath_suffixPath (π : ℕ → S) (k m : ℕ) :
    suffixPath (suffixPath π k) m = suffixPath π (k + m) := by
  ext n; exact congrArg π (Nat.add_assoc k m n).symm

theorem shiftPath_suffixPath (π : ℕ → S) (k : ℕ) :
    shiftPath (suffixPath π k) = suffixPath π (k + 1) := by
  ext n; exact congrArg π (by omega)

theorem suffixPath_shiftPath (π : ℕ → S) (k : ℕ) :
    suffixPath (shiftPath π) k = suffixPath π (k + 1) := by
  ext n; exact congrArg π (by omega)

theorem shiftPath_eq_suffixPath_one (π : ℕ → S) :
    shiftPath π = suffixPath π 1 := by
  ext n; simp [shiftPath, suffixPath, Nat.add_comm]

theorem measurable_shiftPath [MeasurableSpace S] : Measurable (shiftPath (S := S)) :=
  measurable_pi_iff.2 fun n => measurable_pi_apply (n + 1)

theorem measurable_suffixPath [MeasurableSpace S] (k : ℕ) :
    Measurable (fun π : ℕ → S => suffixPath π k) :=
  measurable_pi_iff.2 fun n => measurable_pi_apply (k + n)

/-- Safety event: every position of `π` lies in `A`. -/
@[expose] def SafeEvent (A : Set S) : Set (ℕ → S) := {π | ∀ n, π n ∈ A}

/-- Co-Büchi event: all but finitely many positions of `π` lie in `A`. -/
@[expose] def CoBuchiEvent (A : Set S) : Set (ℕ → S) := {π | ∃ m, ∀ n ≥ m, π n ∈ A}

/-- Büchi event: infinitely many positions of `π` lie in `A`. -/
@[expose] def BuchiEvent (A : Set S) : Set (ℕ → S) := {π | ∀ m, ∃ n ≥ m, π n ∈ A}

/-- Reachability event: some position of `π` lies in `A`. -/
@[expose] def ReachEvent (A : Set S) : Set (ℕ → S) := {π | ∃ n, π n ∈ A}

/-- Bounded reachability event: some position `n ≤ k` of `π` lies in `A`. -/
@[expose] def ReachWithin (A : Set S) (k : ℕ) : Set (ℕ → S) := {π | ∃ n ≤ k, π n ∈ A}

theorem mem_safeEvent_iff {A : Set S} {π : ℕ → S} : π ∈ SafeEvent A ↔ ∀ n, π n ∈ A := Iff.rfl

theorem mem_coBuchiEvent_iff {A : Set S} {π : ℕ → S} :
    π ∈ CoBuchiEvent A ↔ ∃ m, ∀ n ≥ m, π n ∈ A := Iff.rfl

theorem mem_buchiEvent_iff {A : Set S} {π : ℕ → S} :
    π ∈ BuchiEvent A ↔ ∀ m, ∃ n ≥ m, π n ∈ A := Iff.rfl

theorem mem_reachEvent_iff {A : Set S} {π : ℕ → S} : π ∈ ReachEvent A ↔ ∃ n, π n ∈ A := Iff.rfl

@[simp] theorem safeEvent_univ : SafeEvent (Set.univ : Set S) = Set.univ := by
  ext π; simp [SafeEvent]

theorem measurableSet_safeEvent [MeasurableSpace S] [DiscreteMeasurableSpace S] (A : Set S) :
    MeasurableSet (SafeEvent A) := by
  have h : SafeEvent A = ⋂ n : ℕ, (fun π : ℕ → S => π n) ⁻¹' A := by ext π; simp [SafeEvent]
  rw [h]
  exact MeasurableSet.iInter fun n => (measurable_pi_apply n) MeasurableSet.of_discrete

theorem measurableSet_reachEvent [MeasurableSpace S] [DiscreteMeasurableSpace S] (A : Set S) :
    MeasurableSet (ReachEvent A) := by
  have h : ReachEvent A = ⋃ n : ℕ, (fun π : ℕ → S => π n) ⁻¹' A := by ext π; simp [ReachEvent]
  rw [h]
  exact MeasurableSet.iUnion fun n => (measurable_pi_apply n) MeasurableSet.of_discrete

theorem measurableSet_coBuchiEvent [MeasurableSpace S] [DiscreteMeasurableSpace S] (A : Set S) :
    MeasurableSet (CoBuchiEvent A) := by
  have h : CoBuchiEvent A = ⋃ m : ℕ, ⋂ n : ℕ, (fun π : ℕ → S => π (m + n)) ⁻¹' A := by
    ext π
    simp only [CoBuchiEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m, fun n => hm (m + n) (Nat.le_add_right m n)⟩
    · rintro ⟨m, hm⟩; exact ⟨m, fun n hn => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact hm k⟩
  rw [h]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n =>
    (measurable_pi_apply (m + n)) MeasurableSet.of_discrete

theorem measurableSet_buchiEvent [MeasurableSpace S] [DiscreteMeasurableSpace S] (A : Set S) :
    MeasurableSet (BuchiEvent A) := by
  have h : BuchiEvent A = ⋂ m : ℕ, ⋃ n : ℕ, (fun π : ℕ → S => π (m + n)) ⁻¹' A := by
    ext π
    simp only [BuchiEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · intro h m
      obtain ⟨n, hn, hA⟩ := h m
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact ⟨k, hA⟩
    · intro h m
      obtain ⟨k, hA⟩ := h m
      exact ⟨m + k, Nat.le_add_right m k, hA⟩
  rw [h]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    (measurable_pi_apply (m + n)) MeasurableSet.of_discrete

theorem measurableSet_reachWithin [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (A : Set S) (k : ℕ) : MeasurableSet (ReachWithin A k) := by
  have h : ReachWithin A k = ⋃ n : Fin (k + 1), (fun π : ℕ → S => π n.1) ⁻¹' A := by
    ext π
    simp only [ReachWithin, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    exact ⟨fun ⟨n, hnk, hn⟩ => ⟨⟨n, Nat.lt_succ_of_le hnk⟩, hn⟩,
      fun ⟨n, hn⟩ => ⟨n.1, Nat.lt_succ_iff.mp n.2, hn⟩⟩
  rw [h]
  exact MeasurableSet.iUnion fun n => (measurable_pi_apply n.1) MeasurableSet.of_discrete

theorem safeEvent_subset_coBuchiEvent (A : Set S) : SafeEvent A ⊆ CoBuchiEvent A :=
  fun _ h => ⟨0, fun n _ => h n⟩

theorem coBuchiEvent_subset_buchiEvent (A : Set S) : CoBuchiEvent A ⊆ BuchiEvent A :=
  fun _ ⟨m, hm⟩ k => ⟨max m k, le_max_right m k, hm _ (le_max_left m k)⟩

theorem buchiEvent_subset_reachEvent (A : Set S) : BuchiEvent A ⊆ ReachEvent A :=
  fun _ h => let ⟨n, _, hn⟩ := h 0; ⟨n, hn⟩

/-- Safety is the complement of reachability of the complement. -/
theorem safeEvent_eq_compl_reachEvent (A : Set S) : SafeEvent A = (ReachEvent Aᶜ)ᶜ := by
  ext π; simp [SafeEvent, ReachEvent]

private theorem shift_iterate_apply (m k : ℕ) (π : ℕ → S) :
    ((TauCeti.Probability.shift S)^[m] π) k = π (k + m) := by
  induction m generalizing π with
  | zero => simp
  | succ m ihm =>
    rw [Function.iterate_succ_apply, ihm]
    simp [TauCeti.Probability.shift, Nat.add_assoc]

end PathSpace

/-! ### Path Measure and Markov Properties -/

variable {S AP : Type*} [Fintype S] [DecidableEq S]

/-- Every transition probability is at most `1`. -/
theorem trans_le_one (M : DTMC S AP) (s s' : S) : M.trans s s' ≤ 1 := by
  have hle : M.trans s s' ≤ ∑ t : S, M.trans s t :=
    Finset.single_le_sum (fun t _ => M.trans_nonneg s t) (Finset.mem_univ s')
  linarith [M.trans_sum_one s]

/-- The nonnegative row-stochastic transition matrix of `M`. -/
noncomputable def stochasticMatrix (M : DTMC S AP) : Matrix.rowStochastic ℝ≥0 S :=
  ⟨fun s s' => NNReal.mk (M.trans s s') (M.trans_nonneg s s'), by
    refine ⟨fun _ _ => zero_le, funext fun s => ?_⟩
    apply NNReal.eq
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, NNReal.coe_sum, NNReal.coe_mk,
      NNReal.coe_one]
    exact M.trans_sum_one s⟩

/-- The Markov transition kernel associated to `M`. -/
noncomputable def stepKernel [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) : Kernel S S :=
  Matrix.rowStochastic.toKernel M.stochasticMatrix

/-- `M.stepKernel` is a Markov kernel. -/
instance instIsMarkovKernel_stepKernel [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) : IsMarkovKernel M.stepKernel := by
  unfold stepKernel
  infer_instance

/-- Single-step kernel weight equals the transition probability. -/
theorem stepKernel_apply_singleton [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s s' : S) :
    M.stepKernel s {s'} = ENNReal.ofReal (M.trans s s') := by
  rw [stepKernel, Matrix.rowStochastic.toKernel_apply_singleton]
  simp only [stochasticMatrix, ENNReal.ofReal]
  congr 1
  exact (Real.toNNReal_of_nonneg (M.trans_nonneg s s')).symm

/-- Canonical probability measure `μ_s` on `ℕ → S` starting at `s` (Section 2.1). -/
noncomputable def pathMeasure [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) : Measure (ℕ → S) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac s) M.stepKernel

/-- `M.pathMeasure s` is a probability measure. -/
instance instIsProbabilityMeasure_pathMeasure [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) : IsProbabilityMeasure (M.pathMeasure s) := by
  unfold pathMeasure
  infer_instance

/-- The set `Π(M, s)` of infinite paths of `M` starting at `s` with positive step probabilities. -/
@[expose] def ValidPaths (M : DTMC S AP) (s : S) : Set (ℕ → S) :=
  {π | π 0 = s ∧ ∀ n, 0 < M.trans (π n) (π (n + 1))}

theorem mem_validPaths_iff (M : DTMC S AP) (s : S) {π : ℕ → S} :
    π ∈ M.ValidPaths s ↔ π 0 = s ∧ ∀ n, 0 < M.trans (π n) (π (n + 1)) := Iff.rfl

/-- The cylinder probability formula (Section 2.1):
`μ_s(C_ρ) = ∏_{j=0}^{n-1} δ(ρ(j), ρ(j+1))` when `ρ 0 = s`, and `0` otherwise. -/
theorem pathMeasure_cylinder [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) {n : ℕ} (ρ : Fin (n + 1) → S) :
    M.pathMeasure s (Cylinder ρ) =
      if ρ 0 = s then ∏ j : Fin n, ENNReal.ofReal (M.trans (ρ j.castSucc) (ρ j.succ)) else 0 := by
  have hpre : Cylinder ρ = (fun π (i : Fin (n + 1)) => π i.1) ⁻¹' {ρ} := by
    ext π
    simp [Cylinder, funext_iff]
  have hm : Measurable (fun π : ℕ → S => fun i : Fin (n + 1) => π i.1) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.1
  rw [hpre, ← Measure.map_apply hm MeasurableSet.of_discrete, pathMeasure,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  simp only [Measure.dirac_apply' _ MeasurableSet.of_discrete, stepKernel_apply_singleton]
  split_ifs with h
  · rw [eq_comm.mp h, Set.indicator_of_mem rfl, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem (Ne.symm h), zero_mul]

/-- The valid-path set `ValidPaths M s` is measurable. -/
theorem measurableSet_validPaths [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) : MeasurableSet (M.ValidPaths s) := by
  have h : M.ValidPaths s = ((fun π : ℕ → S => π 0) ⁻¹' {s}) ∩
      ⋂ n : ℕ, (fun π : ℕ → S => (π n, π (n + 1))) ⁻¹' {p : S × S | 0 < M.trans p.1 p.2} := by
    ext π; simp [ValidPaths]
  rw [h]
  exact ((measurable_pi_apply 0) MeasurableSet.of_discrete).inter
    (MeasurableSet.iInter fun n =>
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) MeasurableSet.of_discrete)

/-- Invalid transitions have measure zero, so `M.pathMeasure s` is concentrated on `ValidPaths`. -/
theorem pathMeasure_validPaths [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) : M.pathMeasure s (M.ValidPaths s) = 1 := by
  have hcompl : (M.ValidPaths s)ᶜ =
      {π | π 0 ≠ s} ∪ ⋃ n : ℕ, ⋃ a : S, ⋃ b : S,
        if M.trans a b = 0 then {π | π n = a ∧ π (n + 1) = b} else ∅ := by
    ext π
    simp only [ValidPaths, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall,
      Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (h0 | ⟨n, hn⟩)
      · exact Or.inl h0
      · right
        refine ⟨n, π n, π (n + 1), ?_⟩
        have hzero : M.trans (π n) (π (n + 1)) = 0 :=
          le_antisymm (not_lt.mp hn) (M.trans_nonneg _ _)
        simp [hzero]
    · rintro (h0 | ⟨n, a, b, hmem⟩)
      · exact Or.inl h0
      · right
        split_ifs at hmem with hzero
        · refine ⟨n, ?_⟩
          rcases hmem with ⟨ha, hb⟩
          rw [ha, hb, hzero]
          exact lt_irrefl 0
        · exact False.elim hmem
  have hzero_compl : M.pathMeasure s (M.ValidPaths s)ᶜ = 0 := by
    rw [hcompl]
    refine le_antisymm (le_trans (measure_union_le _ _) ?_) zero_le
    have h0 : M.pathMeasure s {π | π 0 ≠ s} = 0 := by
      have hae := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
        (κ := M.stepKernel) s
      exact ae_iff.mp hae
    have h1 : M.pathMeasure s (⋃ n : ℕ, ⋃ a : S, ⋃ b : S,
        if M.trans a b = 0 then {π | π n = a ∧ π (n + 1) = b} else ∅) = 0 := by
      refine measure_iUnion_null fun n => measure_iUnion_null fun a =>
        measure_iUnion_null fun b => ?_
      split_ifs with htrans
      · have hpair : {π : ℕ → S | π n = a ∧ π (n + 1) = b} =
            (fun π : ℕ → S => (π n, π (n + 1))) ⁻¹' {(a, b)} := by
          ext π; simp [Prod.ext_iff]
        rw [hpair, ← Measure.map_apply
          ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
          MeasurableSet.of_discrete, pathMeasure,
          TauCeti.Probability.markovChainLaw_map_pair_succ]
        rw [Measure.compProd_apply MeasurableSet.of_discrete]
        have hsec : ∀ x : S, M.stepKernel x (Prod.mk x ⁻¹' {(a, b)}) = 0 := by
          intro x
          by_cases hxa : x = a
          · subst hxa
            have hset : Prod.mk x ⁻¹' {(x, b)} = {b} := by ext y; simp
            rw [hset, stepKernel_apply_singleton, htrans, ENNReal.ofReal_zero]
          · have hset : Prod.mk x ⁻¹' {(a, b)} = ∅ := by ext y; simp [hxa]
            rw [hset, measure_empty]
        simp [hsec]
      · exact measure_empty
    rw [h0, h1, add_zero]
  have hadd := measure_add_measure_compl (μ := M.pathMeasure s) (M.measurableSet_validPaths s)
  rw [hzero_compl, add_zero, measure_univ] at hadd
  exact hadd

/-- Intersecting any path event with `ValidPaths M s` preserves its measure. -/
theorem pathMeasure_inter_validPaths [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (E : Set (ℕ → S)) :
    M.pathMeasure s (E ∩ M.ValidPaths s) = M.pathMeasure s E := by
  have hcompl : M.pathMeasure s (M.ValidPaths s)ᶜ = 0 := by
    have h := measure_add_measure_compl (μ := M.pathMeasure s) (M.measurableSet_validPaths s)
    rw [M.pathMeasure_validPaths s, measure_univ] at h
    exact ENNReal.add_left_inj ENNReal.one_ne_top |>.mp (by simpa using h)
  have hsplit := measure_inter_add_sdiff (μ := M.pathMeasure s) E (M.measurableSet_validPaths s)
  have hdiff : M.pathMeasure s (E \ M.ValidPaths s) = 0 :=
    measure_mono_null (fun _ hx => hx.2) hcompl
  rw [hdiff, add_zero] at hsplit
  exact hsplit

/-- The real-valued path probability `μ_s(E) ∈ [0, 1]` of a path event `E`. -/
noncomputable def prob [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (E : Set (ℕ → S)) : ℝ :=
  (M.pathMeasure s E).toReal

theorem prob_eq_toReal [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (E : Set (ℕ → S)) :
    M.prob s E = (M.pathMeasure s E).toReal := by rfl

/-- Markov property on cylinder prefixes: the measure of `Cylinder ρ ∩ (suffixPath · m)⁻¹' E`
factors as `μ_s(Cylinder ρ) · μ_{ρ(m)}(E)`. -/
theorem pathMeasure_cylinder_inter_suffixPath [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) {m : ℕ} (ρ : Fin (m + 1) → S) {E : Set (ℕ → S)} (hE : MeasurableSet E) :
    M.pathMeasure s (Cylinder ρ ∩ ((fun π => suffixPath π m) ⁻¹' E)) =
      M.pathMeasure s (Cylinder ρ) * M.pathMeasure (ρ (Fin.last m)) E := by
  have hsuf : (fun π : ℕ → S => suffixPath π m) = (TauCeti.Probability.shift S)^[m] := by
    funext π r
    rw [shift_iterate_apply]
    simp [suffixPath, Nat.add_comm]
  have hcyl_pre : Cylinder ρ = (fun π (i : Fin (m + 1)) => π i.1) ⁻¹' {ρ} := by
    ext π; simp [Cylinder, funext_iff]
  have hrestr :
      M.pathMeasure s (Cylinder ρ ∩ ((TauCeti.Probability.shift S)^[m] ⁻¹' E)) =
        (((M.pathMeasure s).restrict (Cylinder ρ)).map (TauCeti.Probability.shift S)^[m]) E := by
    rw [Measure.map_apply (TauCeti.Probability.measurable_shift.iterate _) hE,
      Measure.restrict_apply ((TauCeti.Probability.measurable_shift.iterate _) hE), Set.inter_comm]
  rw [hsuf, hrestr, hcyl_pre, pathMeasure,
    Measure.markovChainLaw_restrict_map_shift_iterate
      (ν := Measure.dirac s) (κ := M.stepKernel) m MeasurableSet.of_discrete,
    Measure.markovChainLaw_eq_comp, Measure.bind_apply hE (Kernel.aemeasurable _),
    lintegral_map Measurable.of_discrete (measurable_pi_apply m)]
  have hcongr : ∀ᵐ π ∂(M.pathMeasure s).restrict (Cylinder ρ),
      M.stepKernel.markovChainKernel (π m) E = M.pathMeasure (ρ (Fin.last m)) E := by
    filter_upwards [ae_restrict_mem (measurableSet_cylinder ρ)] with π hπ
    have hπm : π m = ρ (Fin.last m) := hπ (Fin.last m)
    rw [hπm, Kernel.markovChainKernel_apply]
    rfl
  rw [← hcyl_pre, ← pathMeasure, lintegral_congr_ae hcongr, lintegral_const,
    Measure.restrict_apply_univ, mul_comm]

theorem prob_nonneg [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (E : Set (ℕ → S)) : 0 ≤ M.prob s E :=
  ENNReal.toReal_nonneg

theorem prob_le_one [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (E : Set (ℕ → S)) : M.prob s E ≤ 1 := by
  unfold prob
  calc (M.pathMeasure s E).toReal
      ≤ (M.pathMeasure s Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ E))
    _ = 1 := by simp

theorem prob_mono [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) {E₁ E₂ : Set (ℕ → S)} (h : E₁ ⊆ E₂) :
    M.prob s E₁ ≤ M.prob s E₂ :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

theorem prob_inter_validPaths [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (E : Set (ℕ → S)) :
    M.prob s (E ∩ M.ValidPaths s) = M.prob s E := by
  unfold prob
  rw [M.pathMeasure_inter_validPaths s E]

theorem prob_empty [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) : M.prob s ∅ = 0 := by
  simp [prob]

theorem prob_univ [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) : M.prob s Set.univ = 1 := by
  simp [prob]

theorem prob_validPaths [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) : M.prob s (M.ValidPaths s) = 1 := by
  rw [prob, M.pathMeasure_validPaths s, ENNReal.toReal_one]

theorem prob_cylinder [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) {n : ℕ} (ρ : Fin (n + 1) → S) :
    M.prob s (Cylinder ρ) =
      if ρ 0 = s then ∏ j : Fin n, M.trans (ρ j.castSucc) (ρ j.succ) else 0 := by
  rw [prob, M.pathMeasure_cylinder s ρ]
  split_ifs with h
  · rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ => ENNReal.toReal_ofReal (M.trans_nonneg _ _)
  · simp

/-- One-step Markov decomposition for any measurable path event `E`:
`μ_s(shift⁻¹ E) = ∑_{s'} δ(s, s') · μ_{s'}(E)`. -/
theorem pathMeasure_preimage_shift [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) {E : Set (ℕ → S)} (hE : MeasurableSet E) :
    M.pathMeasure s (shiftPath ⁻¹' E) =
      ∑ s' : S, ENNReal.ofReal (M.trans s s') * M.pathMeasure s' E := by
  rw [← Measure.map_apply measurable_shiftPath hE, pathMeasure]
  have hshift : shiftPath (S := S) = (TauCeti.Probability.shift S)^[1] := rfl
  rw [hshift, Measure.markovChainLaw_map_shift_iterate]
  simp only [pow_one]
  have hcomp : M.stepKernel ∘ₘ Measure.dirac s = M.stepKernel s :=
    Measure.dirac_bind M.stepKernel.measurable s
  rw [hcomp, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hE (Kernel.aemeasurable _), lintegral_fintype]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Kernel.markovChainKernel_apply, stepKernel_apply_singleton, mul_comm]
  rfl

/-- Real-valued one-step Markov decomposition. -/
theorem prob_preimage_shift [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) {E : Set (ℕ → S)} (hE : MeasurableSet E) :
    M.prob s (shiftPath ⁻¹' E) = ∑ s' : S, M.trans s s' * M.prob s' E := by
  unfold prob
  rw [M.pathMeasure_preimage_shift s hE,
    ENNReal.toReal_sum (fun s' _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.trans_nonneg s s')]

/-- Probability of landing in a state set `A` at step 1 equals `∑_{s' ∈ A} δ(s, s')`. -/
theorem prob_step_one [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (A : Set S) [DecidablePred (· ∈ A)] :
    M.prob s {π | π 1 ∈ A} = ∑ s' ∈ Finset.univ.filter (· ∈ A), M.trans s s' := by
  have hset : {π : ℕ → S | π 1 ∈ A} = shiftPath ⁻¹' {π | π 0 ∈ A} := rfl
  have hm0 : MeasurableSet ({π : ℕ → S | π 0 ∈ A}) :=
    (measurable_pi_apply 0) MeasurableSet.of_discrete
  rw [hset, M.prob_preimage_shift s hm0, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have h0 : M.prob s' {π | π 0 ∈ A} = if s' ∈ A then 1 else 0 := by
    unfold prob pathMeasure
    have hpre : {π : ℕ → S | π 0 ∈ A} = (fun π : ℕ → S => π 0) ⁻¹' A := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
      TauCeti.Probability.markovChainLaw_map_eval_zero,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    split_ifs with hs'
    · simp [Set.indicator_of_mem hs']
    · simp [Set.indicator_of_notMem hs']
  rw [h0]
  split_ifs <;> ring

/-- `prob s (SafeEvent A) = 1 - prob s (ReachEvent Aᶜ)`. -/
theorem prob_safeEvent_eq_one_sub_reach [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (A : Set S) :
    M.prob s (SafeEvent A) = 1 - M.prob s (ReachEvent Aᶜ) := by
  have hle : M.pathMeasure s (ReachEvent Aᶜ) ≤ 1 := by
    simpa using measure_mono (μ := M.pathMeasure s) (Set.subset_univ (ReachEvent Aᶜ))
  rw [safeEvent_eq_compl_reachEvent, prob, prob,
    measure_compl (measurableSet_reachEvent Aᶜ) (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one]

/-! ### Graph Reachability and BSCCs in a Finite DTMC -/

/-- One-step positive transition relation in `M`. -/
@[expose] def StepRel (M : DTMC S AP) (u v : S) : Prop := 0 < M.trans u v

theorem stepRel_iff (M : DTMC S AP) (u v : S) : M.StepRel u v ↔ 0 < M.trans u v := Iff.rfl

/-- Graph reachability `u →* v` in `M`. -/
@[expose] def GraphReach (M : DTMC S AP) (u v : S) : Prop :=
  Relation.ReflTransGen M.StepRel u v

/-- Reachability within `k` steps in `M`. -/
@[expose] def GraphReachWithin (M : DTMC S AP) : ℕ → S → S → Prop
  | 0, u, v => u = v
  | k + 1, u, v => u = v ∨ ∃ w, M.StepRel u w ∧ GraphReachWithin M k w v

@[simp] theorem graphReachWithin_zero (M : DTMC S AP) (u v : S) :
    M.GraphReachWithin 0 u v ↔ u = v := Iff.rfl

theorem graphReachWithin_succ (M : DTMC S AP) (k : ℕ) (u v : S) :
    M.GraphReachWithin (k + 1) u v ↔ u = v ∨ ∃ w, M.StepRel u w ∧ M.GraphReachWithin k w v :=
  Iff.rfl

theorem graphReachWithin_mono {M : DTMC S AP} {k : ℕ} {u v : S}
    (h : M.GraphReachWithin k u v) : M.GraphReachWithin (k + 1) u v := by
  induction k generalizing u with
  | zero => exact Or.inl h
  | succ k ih =>
    rcases h with rfl | ⟨w, huw, hwv⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨w, huw, ih hwv⟩

theorem graphReachWithin_le {M : DTMC S AP} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {u v : S}
    (h : M.GraphReachWithin k₁ u v) : M.GraphReachWithin k₂ u v := by
  induction hk with
  | refl => exact h
  | step _ ih => exact graphReachWithin_mono ih

private theorem graphReachWithin_tail {M : DTMC S AP} {k : ℕ} {u b c : S}
    (hk : M.GraphReachWithin k u b) (hbc : M.StepRel b c) :
    M.GraphReachWithin (k + 1) u c := by
  induction k generalizing u with
  | zero =>
    subst hk
    exact Or.inr ⟨c, hbc, rfl⟩
  | succ k ihk =>
    rcases hk with rfl | ⟨w, huw, hwb⟩
    · exact Or.inr ⟨c, hbc, graphReachWithin_le (Nat.zero_le (k + 1)) rfl⟩
    · exact Or.inr ⟨w, huw, ihk hwb⟩

theorem graphReach_iff_exists_within (M : DTMC S AP) (u v : S) :
    M.GraphReach u v ↔ ∃ k, M.GraphReachWithin k u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, graphReachWithin_tail hk hbc⟩
  · rintro ⟨k, hk⟩
    induction k generalizing u with
    | zero =>
      subst hk
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      rcases hk with rfl | ⟨w, huw, hwv⟩
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head huw (ih w hwv)

/-- Shortest-path bound: in a finite DTMC on `S`, reachability holds within `|S|` steps. -/
theorem graphReach_iff_within_card (M : DTMC S AP) (u v : S) :
    M.GraphReach u v ↔ M.GraphReachWithin (Fintype.card S) u v := by
  constructor
  · intro h
    classical
    obtain ⟨k, hk⟩ := (M.graphReach_iff_exists_within u v).mp h
    let k₀ := Nat.find (⟨k, hk⟩ : ∃ m, M.GraphReachWithin m u v)
    have hk₀ : M.GraphReachWithin k₀ u v := Nat.find_spec (⟨k, hk⟩ : ∃ m, M.GraphReachWithin m u v)
    have hmin : ∀ m < k₀, ¬ M.GraphReachWithin m u v := fun m hm => Nat.find_min _ hm
    suffices hle : k₀ ≤ Fintype.card S from graphReachWithin_le hle hk₀
    by_contra hgt
    push Not at hgt
    have hex : ∀ m (a b : S), M.GraphReachWithin m a b →
        (∀ j < m, ¬ M.GraphReachWithin j a b) →
        ∃ f : Fin (m + 1) → S, f 0 = a ∧ f (Fin.last m) = b ∧
          ∀ i : Fin m, M.StepRel (f i.castSucc) (f i.succ) := by
      intro m
      induction m with
      | zero =>
        intro a b hab _
        exact ⟨fun _ => a, rfl, hab, fun i => Fin.elim0 i⟩
      | succ m ihm =>
        intro a b hab hmmin
        rcases hab with rfl | ⟨w, haw, hwb⟩
        · exact False.elim (hmmin 0 (Nat.succ_pos m) rfl)
        · have hwmin : ∀ j < m, ¬ M.GraphReachWithin j w b := by
            intro j hj hjb
            exact hmmin (j + 1) (Nat.succ_lt_succ hj) (Or.inr ⟨w, haw, hjb⟩)
          obtain ⟨g, hg0, hgl, hgst⟩ := ihm w b hwb hwmin
          refine ⟨Fin.cons a g, rfl, ?_, fun i => ?_⟩
          · rw [← Fin.succ_last, Fin.cons_succ, hgl]
          · refine Fin.cases ?_ (fun j => ?_) i
            · simpa [hg0] using haw
            · simpa using hgst j
    obtain ⟨f, hf0, hfl, hfst⟩ := hex k₀ u v hk₀ hmin
    have hcard : Fintype.card S < Fintype.card (Fin (k₀ + 1)) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hfeq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
    have hreach_seg : ∀ (d : ℕ) (p : Fin (k₀ + 1)) (hp : p.1 + d ≤ k₀),
        M.GraphReachWithin d (f p) (f ⟨p.1 + d, Nat.lt_succ_of_le hp⟩) := by
      intro d
      induction d with
      | zero => intro p _; simp [GraphReachWithin]
      | succ d ihd =>
        intro p hp
        have hp1 : p.1 + 1 ≤ k₀ := by omega
        refine Or.inr ⟨f ⟨p.1 + 1, Nat.lt_succ_of_le hp1⟩, ?_, ?_⟩
        · have hst := hfst ⟨p.1, by omega⟩
          simpa using hst
        · have hsub := ihd ⟨p.1 + 1, Nat.lt_succ_of_le hp1⟩ (by dsimp; omega)
          convert hsub using 2
          ext; dsimp; omega
    have h1 : M.GraphReachWithin i.1 u (f i) := by
      have hi_le : i.1 ≤ k₀ := Nat.lt_succ_iff.mp i.2
      have hseg := hreach_seg i.1 0 (by simpa using hi_le)
      convert hseg using 1
      · exact hf0.symm
      · congr 1; ext; simp
    have h2 : M.GraphReachWithin (k₀ - j.1) (f j) v := by
      have hj_le : j.1 ≤ k₀ := Nat.lt_succ_iff.mp j.2
      have hseg := hreach_seg (k₀ - j.1) j (by omega)
      convert hseg using 1
      exact hfl.symm.trans (congrArg f (Fin.ext (by dsimp; omega)))
    have hcomp : ∀ (d₁ d₂ : ℕ) (a b c : S),
        M.GraphReachWithin d₁ a b → M.GraphReachWithin d₂ b c →
        M.GraphReachWithin (d₁ + d₂) a c := by
      intro d₁
      induction d₁ with
      | zero => intro d₂ a b c h1 h2; rw [Nat.zero_add]; subst h1; exact h2
      | succ d₁ ih1 =>
        intro d₂ a b c h1 h2
        rw [Nat.succ_add]
        rcases h1 with rfl | ⟨w, haw, hwb⟩
        · exact graphReachWithin_le (by omega) h2
        · exact Or.inr ⟨w, haw, ih1 d₂ w b c hwb h2⟩
    have hshort : M.GraphReachWithin (i.1 + (k₀ - j.1)) u v :=
      hcomp i.1 (k₀ - j.1) u (f i) v h1 (hfeq ▸ h2)
    exact hmin (i.1 + (k₀ - j.1)) (by have := i.2; have := j.2; omega) hshort
  · intro h
    exact (M.graphReach_iff_exists_within u v).mpr ⟨Fintype.card S, h⟩

/-- A state `u` lies in a bottom strongly connected component (BSCC) iff every state reachable
from `u` can reach `u` back. -/
@[expose] def InBSCC (M : DTMC S AP) (u : S) : Prop :=
  ∀ v, M.GraphReach u v → M.GraphReach v u

theorem inBSCC_iff (M : DTMC S AP) (u : S) :
    M.InBSCC u ↔ ∀ v, M.GraphReach u v → M.GraphReach v u := Iff.rfl

/-- BSCC states whose entire BSCC is contained in `A` (Co-Büchi accepting BSCCs). -/
@[expose] def BSCCSub (M : DTMC S AP) (A : Set S) : Set S :=
  {u | M.InBSCC u ∧ ∀ v, M.GraphReach u v → v ∈ A}

theorem mem_bsccSub_iff (M : DTMC S AP) (A : Set S) {u : S} :
    u ∈ M.BSCCSub A ↔ M.InBSCC u ∧ ∀ v, M.GraphReach u v → v ∈ A := Iff.rfl

/-- BSCC states whose BSCC intersects `A` (Büchi accepting BSCCs). -/
@[expose] def BSCCInter (M : DTMC S AP) (A : Set S) : Set S :=
  {u | M.InBSCC u ∧ ∃ v, M.GraphReach u v ∧ v ∈ A}

theorem mem_bsccInter_iff (M : DTMC S AP) (A : Set S) {u : S} :
    u ∈ M.BSCCInter A ↔ M.InBSCC u ∧ ∃ v, M.GraphReach u v ∧ v ∈ A := Iff.rfl

/-- Every state in a finite DTMC can reach some BSCC state. -/
theorem exists_graphReach_inBSCC (M : DTMC S AP) (s : S) :
    ∃ u, M.GraphReach s u ∧ M.InBSCC u := by
  classical
  let reachFin : S → Finset S := fun x => Finset.univ.filter fun y => M.GraphReach x y
  have hmem (x y : S) : y ∈ reachFin x ↔ M.GraphReach x y := by simp [reachFin]
  obtain ⟨u, hu, hmin⟩ :=
    Finset.exists_min_image (reachFin s) (fun x => (reachFin x).card)
      ⟨s, (hmem s s).mpr Relation.ReflTransGen.refl⟩
  refine ⟨u, (hmem s u).mp hu, fun v huv => ?_⟩
  have hv_s : v ∈ reachFin s := (hmem s v).mpr (((hmem s u).mp hu).trans huv)
  have hsub : reachFin v ⊆ reachFin u := fun w hw =>
    (hmem u w).mpr (huv.trans ((hmem v w).mp hw))
  have heq : reachFin v = reachFin u := Finset.eq_of_subset_of_card_le hsub (hmin v hv_s)
  have hu_v : u ∈ reachFin v := by rw [heq]; exact (hmem u u).mpr Relation.ReflTransGen.refl
  exact (hmem v u).mp hu_v

/-- `InBSCC` is forward-closed under `GraphReach`. -/
theorem InBSCC.closed {M : DTMC S AP} {u v : S} (hu : M.InBSCC u) (huv : M.GraphReach u v) :
    M.InBSCC v := fun w hvw => (hu w (huv.trans hvw)).trans huv

/-! ### Reachability Linear System and Uniqueness -/

/-- Reachability probability satisfies `p(s) = 1` for `s ∈ T`. -/
theorem prob_reachEvent_eq_one_of_mem [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) {T : Set S} {s : S} (hs : s ∈ T) :
    M.prob s (ReachEvent T) = 1 := by
  have hsub : {π : ℕ → S | π 0 = s} ⊆ ReachEvent T := fun π h0 => ⟨0, h0 ▸ hs⟩
  have h1 : M.pathMeasure s {π | π 0 = s} = 1 := by
    have hpre : {π : ℕ → S | π 0 = s} = (fun π : ℕ → S => π 0) ⁻¹' {s} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
      pathMeasure, TauCeti.Probability.markovChainLaw_map_eval_zero]
    simp
  unfold prob
  have hge : 1 ≤ M.pathMeasure s (ReachEvent T) := h1 ▸ measure_mono hsub
  have hle : M.pathMeasure s (ReachEvent T) ≤ 1 := by
    simpa using measure_mono (μ := M.pathMeasure s) (Set.subset_univ (ReachEvent T))
  rw [le_antisymm hle hge, ENNReal.toReal_one]

/-- If `s ∉ T`, reachability from `s` satisfies `p(s) = ∑_{s'} δ(s, s') p(s')`. -/
theorem prob_reachEvent_eq_sum_of_notMem [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) {T : Set S} {s : S} (hs : s ∉ T) :
    M.prob s (ReachEvent T) = ∑ s' : S, M.trans s s' * M.prob s' (ReachEvent T) := by
  have heq : ReachEvent T ∩ M.ValidPaths s =
      (shiftPath ⁻¹' ReachEvent T) ∩ M.ValidPaths s := by
    ext π
    simp only [Set.mem_inter_iff, ReachEvent, Set.mem_ofPred_eq, Set.mem_preimage, shiftPath]
    constructor
    · rintro ⟨⟨n, hn⟩, hval⟩
      cases n with
      | zero => exact False.elim (hs (hval.1 ▸ hn))
      | succ k => exact ⟨⟨k, hn⟩, hval⟩
    · rintro ⟨⟨k, hk⟩, hval⟩
      exact ⟨⟨k + 1, hk⟩, hval⟩
  rw [← M.prob_inter_validPaths s (ReachEvent T), heq,
    M.prob_inter_validPaths s (shiftPath ⁻¹' ReachEvent T),
    M.prob_preimage_shift s (measurableSet_reachEvent T)]

/-- If `s` cannot reach any state in `T`, then `prob s (ReachEvent T) = 0`. -/
theorem prob_reachEvent_eq_zero_of_not_reach [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) {T : Set S} {s : S} (hno : ∀ t ∈ T, ¬ M.GraphReach s t) :
    M.prob s (ReachEvent T) = 0 := by
  have hdisj : ReachEvent T ∩ M.ValidPaths s = ∅ := by
    ext π
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨n, hn⟩ ⟨h0, hsteps⟩
    have hreach : ∀ k, M.GraphReach s (π k) := by
      intro k
      induction k with
      | zero => rw [h0]; exact Relation.ReflTransGen.refl
      | succ k ih => exact ih.tail (hsteps k)
    exact hno (π n) hn (hreach n)
  rw [← M.prob_inter_validPaths s (ReachEvent T), hdisj, prob, measure_empty,
    ENNReal.toReal_zero]

/-- Uniqueness of the reachability linear system (Section 3.2):
if `x : S → ℝ` satisfies `x s = 1` on `T`, `x s = 0` when `s` cannot reach `T`, and
`x s = ∑ s', δ(s, s') x s'` otherwise, then `x s = M.prob s (ReachEvent T)` for all `s`. -/
theorem reachProb_unique [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (T : Set S) (x : S → ℝ)
    (hT : ∀ s ∈ T, x s = 1)
    (h0 : ∀ s, (∀ t ∈ T, ¬ M.GraphReach s t) → x s = 0)
    (hmid : ∀ s, s ∉ T → (∃ t ∈ T, M.GraphReach s t) →
      x s = ∑ s' : S, M.trans s s' * x s') :
    ∀ s, x s = M.prob s (ReachEvent T) := by
  classical
  let d : S → ℝ := fun s => x s - M.prob s (ReachEvent T)
  have hd_T : ∀ s ∈ T, d s = 0 := fun s hs => by
    simp [d, hT s hs, M.prob_reachEvent_eq_one_of_mem hs]
  have hd_0 : ∀ s, (∀ t ∈ T, ¬ M.GraphReach s t) → d s = 0 := fun s hs => by
    simp [d, h0 s hs, M.prob_reachEvent_eq_zero_of_not_reach hs]
  have hd_mid : ∀ s, s ∉ T → (∃ t ∈ T, M.GraphReach s t) →
      d s = ∑ s' : S, M.trans s s' * d s' := fun s hs hreach => by
    simp only [d, hmid s hs hreach, M.prob_reachEvent_eq_sum_of_notMem hs, mul_sub,
      Finset.sum_sub_distrib]
  suffices hall : ∀ s, d s = 0 by
    intro s; linarith [hall s]
  by_contra hne
  push Not at hne
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨m, _, hm_max⟩ :=
    Finset.exists_max_image Finset.univ (fun s => |d s|) ⟨s₀, Finset.mem_univ _⟩
  have hMpos : 0 < |d m| := lt_of_lt_of_le (abs_pos.mpr hs₀) (hm_max s₀ (Finset.mem_univ _))
  have hstep_max : ∀ u v, |d u| = |d m| → M.StepRel u v → |d v| = |d m| := by
    intro u v hu huv
    have hu_notT : u ∉ T := by
      intro huT; rw [hd_T u huT, abs_zero] at hu; linarith
    have hu_reach : ∃ t ∈ T, M.GraphReach u t := by
      by_contra hno; push Not at hno
      rw [hd_0 u hno, abs_zero] at hu; linarith
    have hsum_eq : ∑ s' : S, M.trans u s' * (|d m| - |d s'|) = 0 := by
      have hnonneg : ∀ s' : S, 0 ≤ M.trans u s' * (|d m| - |d s'|) := fun s' =>
        mul_nonneg (M.trans_nonneg u s') (sub_nonneg.mpr (hm_max s' (Finset.mem_univ _)))
      have hle_sum : |d u| ≤ ∑ s' : S, M.trans u s' * |d s'| := by
        rw [hd_mid u hu_notT hu_reach]
        calc |∑ s' : S, M.trans u s' * d s'|
            ≤ ∑ s' : S, |M.trans u s' * d s'| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ s' : S, M.trans u s' * |d s'| := by
              refine Finset.sum_congr rfl fun s' _ => ?_
              rw [abs_mul, abs_of_nonneg (M.trans_nonneg u s')]
      have htot : ∑ s' : S, M.trans u s' * |d m| = |d m| := by
        rw [← Finset.sum_mul, M.trans_sum_one u, one_mul]
      have hle0 : ∑ s' : S, M.trans u s' * (|d m| - |d s'|) ≤ 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, htot]
        linarith
      exact le_antisymm hle0 (Finset.sum_nonneg fun s' _ => hnonneg s')
    have hterm : M.trans u v * (|d m| - |d v|) = 0 := by
      have hnonneg : ∀ s' ∈ (Finset.univ : Finset S), 0 ≤ M.trans u s' * (|d m| - |d s'|) :=
        fun s' _ => mul_nonneg (M.trans_nonneg u s')
          (sub_nonneg.mpr (hm_max s' (Finset.mem_univ _)))
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq v (Finset.mem_univ v)
    rcases mul_eq_zero.mp hterm with htr | hsub
    · exact False.elim (ne_of_gt huv htr)
    · linarith
  have hreach_max : ∀ u v, |d u| = |d m| → M.GraphReach u v → |d v| = |d m| := by
    intro u v hu hreach
    induction hreach with
    | refl => exact hu
    | tail _ hstep ih => exact hstep_max _ _ ih hstep
  have hm_reach : ∃ t ∈ T, M.GraphReach m t := by
    by_contra hno; push Not at hno
    rw [hd_0 m hno, abs_zero] at hMpos; exact lt_irrefl 0 hMpos
  obtain ⟨t, htT, hmt⟩ := hm_reach
  have ht_max := hreach_max m t rfl hmt
  rw [hd_T t htT, abs_zero] at ht_max
  linarith

/-! ### Finite DTMC Almost-Sure BSCC Convergence -/

private theorem exists_min_step_pos (M : DTMC S AP) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v, M.StepRel u v → ε ≤ M.trans u v := by
  classical
  let posEdges : Finset (S × S) := Finset.univ.filter fun p => M.StepRel p.1 p.2
  by_cases hne : posEdges.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image posEdges (fun p => M.trans p.1 p.2) hne
    refine ⟨M.trans p₀.1 p₀.2, (Finset.mem_filter.mp hp₀).2, fun u v huv => ?_⟩
    exact hmin (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  · refine ⟨1, zero_lt_one, fun u v huv => ?_⟩
    exact False.elim (hne ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩)

private theorem prob_reachWithin_singleton_ge [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hε : ∀ u v, M.StepRel u v → ε ≤ M.trans u v)
    (k : ℕ) (u v : S) (h : M.GraphReachWithin k u v) :
    ε ^ k ≤ M.prob u (ReachWithin {v} k) := by
  induction k generalizing u with
  | zero =>
    subst h
    have hsub : {π : ℕ → S | π 0 = u} ⊆ ReachWithin {u} 0 := fun π h0 => ⟨0, le_rfl, h0⟩
    have h1 : M.prob u {π | π 0 = u} = 1 := by
      unfold prob pathMeasure
      have hpre : {π : ℕ → S | π 0 = u} = (fun π : ℕ → S => π 0) ⁻¹' {u} := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
        TauCeti.Probability.markovChainLaw_map_eval_zero]
      simp
    simpa [pow_zero, h1] using M.prob_mono u hsub
  | succ k ih =>
    rcases h with rfl | ⟨w, huw, hwv⟩
    · have hsub : {π : ℕ → S | π 0 = u} ⊆ ReachWithin {u} (k + 1) :=
        fun π h0 => ⟨0, Nat.zero_le _, h0⟩
      have h1 : M.prob u {π | π 0 = u} = 1 := by
        unfold prob pathMeasure
        have hpre : {π : ℕ → S | π 0 = u} = (fun π : ℕ → S => π 0) ⁻¹' {u} := rfl
        rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
          TauCeti.Probability.markovChainLaw_map_eval_zero]
        simp
      have hle : ε ^ (k + 1) ≤ 1 := pow_le_one₀ hε0.le hε1
      exact hle.trans (h1 ▸ M.prob_mono u hsub)
    · have hsub : shiftPath ⁻¹' ReachWithin {v} k ⊆ ReachWithin {v} (k + 1) := by
        rintro π ⟨n, hnk, hnv⟩
        exact ⟨n + 1, Nat.succ_le_succ hnk, hnv⟩
      have hmono := M.prob_mono u hsub
      rw [M.prob_preimage_shift u (measurableSet_reachWithin {v} k)] at hmono
      have hterm : M.trans u w * M.prob w (ReachWithin {v} k) ≤
          ∑ s' : S, M.trans u s' * M.prob s' (ReachWithin {v} k) :=
        Finset.single_le_sum
          (f := fun s' => M.trans u s' * M.prob s' (ReachWithin {v} k))
          (fun s' _ => mul_nonneg (M.trans_nonneg u s') (M.prob_nonneg s' _))
          (Finset.mem_univ w)
      have hmul : ε ^ (k + 1) ≤ M.trans u w * M.prob w (ReachWithin {v} k) := by
        rw [pow_succ']
        exact mul_le_mul (hε u w huw) (ih w hwv) (pow_nonneg hε0.le k) (M.trans_nonneg u w)
      linarith

private theorem prob_avoid_geom [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (R T : Set S) (N : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hR_closed : ∀ u ∈ R, ∀ v, M.StepRel u v → v ∈ R)
    (hhit : ∀ u ∈ R, δ ≤ M.prob u (ReachWithin T N)) :
    ∀ k : ℕ, ∀ u ∈ R, M.prob u {π | ∀ j < k * (N + 1), π j ∉ T} ≤ (1 - δ) ^ k := by
  intro k
  induction k with
  | zero =>
    intro u _
    simpa [pow_zero] using M.prob_le_one u _
  | succ k ih =>
    intro u hu
    let A : Set (Fin (N + 2) → S) := {w | ∀ i : Fin (N + 1), w i.castSucc ∉ T}
    let E1 : Set (ℕ → S) := (fun π (i : Fin (N + 2)) => π i.1) ⁻¹' A
    let E2 : Set (ℕ → S) := {π | ∀ j < k * (N + 1), π j ∉ T}
    have hE2_meas : MeasurableSet E2 := by
      have h : E2 = ⋂ j : Fin (k * (N + 1)), (fun π : ℕ → S => π j.1) ⁻¹' Tᶜ := by
        ext π
        simp only [E2, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
        exact ⟨fun h j => h j.1 j.2, fun h j hj => h ⟨j, hj⟩⟩
      rw [h]
      exact MeasurableSet.iInter fun j => (measurable_pi_apply j.1) MeasurableSet.of_discrete
    have hsub : {π : ℕ → S | ∀ j < (k + 1) * (N + 1), π j ∉ T} ⊆
        E1 ∩ ((TauCeti.Probability.shift S)^[N + 1] ⁻¹' E2) := by
      intro π hπ
      constructor
      · intro i
        exact hπ i.1 (by have := i.2; nlinarith)
      · intro j hj
        rw [shift_iterate_apply]
        exact hπ (j + (N + 1)) (by nlinarith)
    have hrestr : M.pathMeasure u (E1 ∩ ((TauCeti.Probability.shift S)^[N + 1] ⁻¹' E2)) =
        (((M.pathMeasure u).restrict E1).map (TauCeti.Probability.shift S)^[N + 1]) E2 := by
      rw [Measure.map_apply (TauCeti.Probability.measurable_shift.iterate _) hE2_meas,
        Measure.restrict_apply ((TauCeti.Probability.measurable_shift.iterate _) hE2_meas),
        Set.inter_comm]
    have hE1_eq : M.pathMeasure u E1 ≤ ENNReal.ofReal (1 - δ) := by
      have hcompl : E1 = (ReachWithin T N)ᶜ := by
        ext π
        simp only [E1, A, Set.mem_preimage, Set.mem_ofPred_eq, ReachWithin, Set.mem_compl_iff,
          not_exists, not_and]
        constructor
        · intro h n hn; exact h ⟨n, Nat.lt_succ_of_le hn⟩
        · intro h i; exact h i.1 (Nat.lt_succ_iff.mp i.2)
      rw [hcompl, measure_compl (measurableSet_reachWithin T N) (measure_ne_top _ _), measure_univ]
      have hge : ENNReal.ofReal δ ≤ M.pathMeasure u (ReachWithin T N) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (M.pathMeasure u) (ReachWithin T N))]
        exact ENNReal.ofReal_le_ofReal (hhit u hu)
      calc 1 - M.pathMeasure u (ReachWithin T N)
          ≤ 1 - ENNReal.ofReal δ := tsub_le_tsub_left hge 1
        _ = ENNReal.ofReal (1 - δ) := by
            rw [ENNReal.ofReal_sub 1 hδ0, ENNReal.ofReal_one]
    have hmap : (((M.pathMeasure u).restrict E1).map (TauCeti.Probability.shift S)^[N + 1]) E2 =
        ∫⁻ s', M.pathMeasure s' E2 ∂(((M.pathMeasure u).restrict E1).map fun π => π (N + 1)) := by
      rw [pathMeasure, Measure.markovChainLaw_restrict_map_shift_iterate
        (ν := Measure.dirac u) (κ := M.stepKernel) (N + 1) MeasurableSet.of_discrete,
        Measure.markovChainLaw_eq_comp, Measure.bind_apply hE2_meas (Kernel.aemeasurable _)]
      refine lintegral_congr fun s' => ?_
      rw [Kernel.markovChainKernel_apply]
      rfl
    have hvalid_inR : ∀ π ∈ M.ValidPaths u, ∀ n, π n ∈ R := by
      intro π ⟨h0, hst⟩ n
      induction n with
      | zero => exact h0 ▸ hu
      | succ m ihm => exact hR_closed (π m) ihm (π (m + 1)) (hst m)
    have hbd_lint : ∫⁻ s', M.pathMeasure s' E2
        ∂(((M.pathMeasure u).restrict E1).map fun π => π (N + 1)) ≤
        M.pathMeasure u E1 * ENNReal.ofReal ((1 - δ) ^ k) := by
      rw [lintegral_map Measurable.of_discrete (measurable_pi_apply (N + 1))]
      have hae : ∀ᵐ π ∂(M.pathMeasure u).restrict E1,
          M.pathMeasure (π (N + 1)) E2 ≤ ENNReal.ofReal ((1 - δ) ^ k) := by
        have hval : ∀ᵐ π ∂M.pathMeasure u, π ∈ M.ValidPaths u := by
          rw [ae_iff]
          have h := measure_add_measure_compl (μ := M.pathMeasure u) (M.measurableSet_validPaths u)
          rw [M.pathMeasure_validPaths u, measure_univ] at h
          exact ENNReal.add_left_inj ENNReal.one_ne_top |>.mp (by simpa [Set.compl_def] using h)
        filter_upwards [ae_restrict_of_ae hval] with π hπ
        have hmemR : π (N + 1) ∈ R := hvalid_inR π hπ (N + 1)
        have hle := ih (π (N + 1)) hmemR
        rw [← ENNReal.ofReal_toReal (measure_ne_top (M.pathMeasure (π (N + 1))) E2)]
        exact ENNReal.ofReal_le_ofReal hle
      calc ∫⁻ π, M.pathMeasure (π (N + 1)) E2 ∂(M.pathMeasure u).restrict E1
          ≤ ∫⁻ _, ENNReal.ofReal ((1 - δ) ^ k) ∂(M.pathMeasure u).restrict E1 :=
            lintegral_mono_ae hae
        _ = ENNReal.ofReal ((1 - δ) ^ k) * ((M.pathMeasure u).restrict E1 Set.univ) := by
            simp
        _ = M.pathMeasure u E1 * ENNReal.ofReal ((1 - δ) ^ k) := by
            rw [Measure.restrict_apply_univ, mul_comm]
    have htotal : M.pathMeasure u {π | ∀ j < (k + 1) * (N + 1), π j ∉ T} ≤
        ENNReal.ofReal ((1 - δ) ^ (k + 1)) := by
      calc M.pathMeasure u {π | ∀ j < (k + 1) * (N + 1), π j ∉ T}
          ≤ M.pathMeasure u (E1 ∩ ((TauCeti.Probability.shift S)^[N + 1] ⁻¹' E2)) :=
            measure_mono hsub
        _ = ∫⁻ s', M.pathMeasure s' E2
              ∂(((M.pathMeasure u).restrict E1).map fun π => π (N + 1)) := by
            rw [hrestr, hmap]
        _ ≤ M.pathMeasure u E1 * ENNReal.ofReal ((1 - δ) ^ k) := hbd_lint
        _ ≤ ENNReal.ofReal (1 - δ) * ENNReal.ofReal ((1 - δ) ^ k) := by gcongr
        _ = ENNReal.ofReal ((1 - δ) ^ (k + 1)) := by
            rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1), pow_succ']
    unfold prob
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal
    rwa [ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hδ1) _)] at hto

/-- Every path in a finite DTMC enters some BSCC almost surely. -/
theorem pathMeasure_reach_inBSCC [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) :
    M.pathMeasure s (ReachEvent {u | M.InBSCC u}) = 1 := by
  classical
  obtain ⟨ε, hε0, hε⟩ := M.exists_min_step_pos
  let ε' := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hε'_le : ∀ u v, M.StepRel u v → ε' ≤ M.trans u v := fun u v h =>
    (min_le_left _ _).trans (hε u v h)
  let N := Fintype.card S
  let δ := ε' ^ N
  have hδ0 : 0 < δ := pow_pos hε'0 N
  have hδ1 : δ ≤ 1 := pow_le_one₀ hε'0.le hε'1
  have hhit : ∀ u ∈ (Set.univ : Set S), δ ≤ M.prob u (ReachWithin {v | M.InBSCC v} N) := by
    intro u _
    obtain ⟨v, huv, hv⟩ := M.exists_graphReach_inBSCC u
    have hwithin := (M.graphReach_iff_within_card u v).mp huv
    have hsing := M.prob_reachWithin_singleton_ge hε'0 hε'1 hε'_le N u v hwithin
    exact hsing.trans (M.prob_mono u fun π ⟨n, hnk, hnv⟩ => ⟨n, hnk, hnv ▸ hv⟩)
  have hcompl_zero : M.prob s (ReachEvent {u | M.InBSCC u})ᶜ = 0 := by
    refine le_antisymm ?_ (M.prob_nonneg s _)
    have hbound : ∀ k : ℕ, M.prob s (ReachEvent {u | M.InBSCC u})ᶜ ≤ (1 - δ) ^ k := by
      intro k
      have hsub : (ReachEvent {u | M.InBSCC u})ᶜ ⊆
          {π | ∀ j < k * (N + 1), π j ∉ {u | M.InBSCC u}} := by
        intro π hπ j _ hj
        exact hπ ⟨j, hj⟩
      exact (M.prob_mono s hsub).trans
        (M.prob_avoid_geom Set.univ {u | M.InBSCC u} N hδ0.le hδ1 (fun _ _ _ _ => trivial)
          hhit k s trivial)
    have htend : Filter.Tendsto (fun k : ℕ => (1 - δ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ1) (by linarith)
    exact ge_of_tendsto' htend hbound
  have hcompl_enn : M.pathMeasure s (ReachEvent {u | M.InBSCC u})ᶜ = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hcompl_zero |>.resolve_right (measure_ne_top _ _)
  have hadd := measure_add_measure_compl (μ := M.pathMeasure s)
    (measurableSet_reachEvent {u | M.InBSCC u})
  rw [hcompl_enn, add_zero, measure_univ] at hadd
  exact hadd

/-- Almost surely in a finite DTMC, a path eventually enters a BSCC and visits every state
of that BSCC infinitely often. -/
theorem ae_eventually_bscc_buchi [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) :
    ∀ᵐ π ∂M.pathMeasure s,
      π ∈ M.ValidPaths s ∧
      ∃ m : ℕ, M.InBSCC (π m) ∧
        (∀ n ≥ m, M.GraphReach (π m) (π n)) ∧
        (∀ v, M.GraphReach (π m) v → ∀ k, ∃ n ≥ k, π n = v) := by
  classical
  have hval : ∀ᵐ π ∂M.pathMeasure s, π ∈ M.ValidPaths s := by
    rw [ae_iff]
    have h := measure_add_measure_compl (μ := M.pathMeasure s) (M.measurableSet_validPaths s)
    rw [M.pathMeasure_validPaths s, measure_univ] at h
    exact ENNReal.add_left_inj ENNReal.one_ne_top |>.mp (by simpa [Set.compl_def] using h)
  have hreach : ∀ᵐ π ∂M.pathMeasure s, π ∈ ReachEvent {u | M.InBSCC u} := by
    rw [ae_iff]
    have h := measure_add_measure_compl (μ := M.pathMeasure s)
      (measurableSet_reachEvent {u | M.InBSCC u})
    rw [M.pathMeasure_reach_inBSCC s, measure_univ] at h
    exact ENNReal.add_left_inj ENNReal.one_ne_top |>.mp (by simpa [Set.compl_def] using h)
  obtain ⟨ε, hε0, hε⟩ := M.exists_min_step_pos
  let ε' := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hε'_le : ∀ a b, M.StepRel a b → ε' ≤ M.trans a b := fun a b h =>
    (min_le_left _ _).trans (hε a b h)
  let N := Fintype.card S
  let δ := ε' ^ N
  have hδ0 : 0 < δ := pow_pos hε'0 N
  have hδ1 : δ ≤ 1 := pow_le_one₀ hε'0.le hε'1
  have hvisit_from : ∀ (u v : S), M.InBSCC u → M.GraphReach u v →
      M.pathMeasure u (ReachEvent {v})ᶜ = 0 := by
    intro u v hu huv
    let R : Set S := {w | M.GraphReach u w}
    have hR_closed : ∀ a ∈ R, ∀ b, M.StepRel a b → b ∈ R := fun a ha b hab =>
      ha.tail hab
    have hhit : ∀ a ∈ R, δ ≤ M.prob a (ReachWithin {v} N) := fun a ha => by
      have hav : M.GraphReach a v := (hu a ha).trans huv
      exact M.prob_reachWithin_singleton_ge hε'0 hε'1 hε'_le N a v
        ((M.graphReach_iff_within_card a v).mp hav)
    have h0 : M.prob u (ReachEvent {v})ᶜ = 0 := by
      refine le_antisymm ?_ (M.prob_nonneg u _)
      have hbound : ∀ k : ℕ, M.prob u (ReachEvent {v})ᶜ ≤ (1 - δ) ^ k := fun k => by
        have hsub : (ReachEvent {v})ᶜ ⊆ {π | ∀ j < k * (N + 1), π j ∉ ({v} : Set S)} :=
          fun π hπ j _ hj => hπ ⟨j, hj⟩
        exact (M.prob_mono u hsub).trans
          (M.prob_avoid_geom R {v} N hδ0.le hδ1 hR_closed hhit k u Relation.ReflTransGen.refl)
      exact ge_of_tendsto'
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ1) (by linarith)) hbound
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  have hvisit_all : ∀ᵐ π ∂M.pathMeasure s,
      ∀ (t : ℕ) (u v : S), M.InBSCC u → M.GraphReach u v → π t = u → ∃ n ≥ t, π n = v := by
    rw [ae_all_iff]
    intro t
    rw [ae_all_iff]
    intro u
    rw [ae_all_iff]
    intro v
    by_cases huv : M.InBSCC u ∧ M.GraphReach u v
    · rcases huv with ⟨hu, hreach_uv⟩
      rw [ae_iff]
      let Ebad : Set (ℕ → S) := {π | π t = u ∧ ∀ n ≥ t, π n ≠ v}
      have hsub : {π | ¬ (M.InBSCC u → M.GraphReach u v → π t = u → ∃ n ≥ t, π n = v)} ⊆
          Ebad := by
        intro π hπ
        push Not at hπ
        exact ⟨hπ.2.2.1, hπ.2.2.2⟩
      refine measure_mono_null hsub ?_
      let A : Set (Fin (t + 1) → S) := {w | w (Fin.last t) = u}
      let E1 : Set (ℕ → S) := (fun π (i : Fin (t + 1)) => π i.1) ⁻¹' A
      have hEbad : Ebad ⊆ E1 ∩ ((TauCeti.Probability.shift S)^[t] ⁻¹' (ReachEvent {v})ᶜ) := by
        rintro π ⟨ht, hno⟩
        refine ⟨ht, ?_⟩
        rintro ⟨k, hk⟩
        rw [shift_iterate_apply] at hk
        exact hno (k + t) (Nat.le_add_left t k) hk
      refine measure_mono_null hEbad ?_
      have hm2 : MeasurableSet (ReachEvent {v})ᶜ := (measurableSet_reachEvent {v}).compl
      have hrestr :
          M.pathMeasure s (E1 ∩ ((TauCeti.Probability.shift S)^[t] ⁻¹' (ReachEvent {v})ᶜ)) =
          (((M.pathMeasure s).restrict E1).map (TauCeti.Probability.shift S)^[t])
            (ReachEvent {v})ᶜ := by
        rw [Measure.map_apply (TauCeti.Probability.measurable_shift.iterate _) hm2,
          Measure.restrict_apply ((TauCeti.Probability.measurable_shift.iterate _) hm2),
          Set.inter_comm]
      rw [hrestr, pathMeasure,
        Measure.markovChainLaw_restrict_map_shift_iterate
          (ν := Measure.dirac s) (κ := M.stepKernel) t MeasurableSet.of_discrete,
        Measure.markovChainLaw_eq_comp, Measure.bind_apply hm2 (Kernel.aemeasurable _),
        lintegral_map Measurable.of_discrete (measurable_pi_apply t)]
      have hmeas_fn : Measurable (fun π : ℕ → S =>
          M.stepKernel.markovChainKernel (π t) (ReachEvent {v})ᶜ) :=
        (Measurable.of_discrete (f := fun s' : S =>
          M.stepKernel.markovChainKernel s' (ReachEvent {v})ᶜ)).comp (measurable_pi_apply t)
      refine (lintegral_eq_zero_iff hmeas_fn).mpr ?_
      filter_upwards [ae_restrict_mem ((measurable_pi_iff.2 fun i : Fin (t + 1) =>
        measurable_pi_apply i.1) MeasurableSet.of_discrete)] with π hπ
      have hπt : π t = u := hπ
      rw [hπt, Kernel.markovChainKernel_apply]
      exact hvisit_from u v hu hreach_uv
    · filter_upwards with π hu hreach_uv
      exact False.elim (huv ⟨hu, hreach_uv⟩)
  filter_upwards [hval, hreach, hvisit_all] with π hπval ⟨m, hm⟩ hπvis
  have hstay : ∀ n ≥ m, M.GraphReach (π m) (π n) := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction d with
    | zero => exact Relation.ReflTransGen.refl
    | succ d ihd => exact ihd.tail (hπval.2 (m + d))
  refine ⟨hπval, m, hm, hstay, ?_⟩
  intro v hmv k
  let t := max m k
  have hmt : M.GraphReach (π m) (π t) := hstay t (le_max_left m k)
  have ht_bscc : M.InBSCC (π t) := hm.closed hmt
  have htv : M.GraphReach (π t) v := (hm (π t) hmt).trans hmv
  obtain ⟨n, hnt, hnv⟩ := hπvis t (π t) v ht_bscc htv rfl
  exact ⟨n, (le_max_right m k).trans hnt, hnv⟩

/-- Co-Büchi probability equals reachability probability of `BSCCSub M A`. -/
theorem prob_coBuchiEvent_eq_reach [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (A : Set S) :
    M.prob s (CoBuchiEvent A) = M.prob s (ReachEvent (M.BSCCSub A)) := by
  unfold prob
  congr 1
  refine measure_congr ?_
  filter_upwards [M.ae_eventually_bscc_buchi s] with π ⟨hval, m, hm_bscc, _, hm_inf⟩
  constructor
  · rintro ⟨m₀, hm₀⟩
    refine ⟨m, hm_bscc, fun v hmv => ?_⟩
    obtain ⟨n, hn, rfl⟩ := hm_inf v hmv m₀
    exact hm₀ n hn
  · rintro ⟨k, _, hk_sub⟩
    refine ⟨k, fun n hn => ?_⟩
    have hkn : M.GraphReach (π k) (π n) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      clear hn
      induction d with
      | zero => exact Relation.ReflTransGen.refl
      | succ d ihd => exact ihd.tail (hval.2 (k + d))
    exact hk_sub (π n) hkn

/-- Büchi probability equals reachability probability of `BSCCInter M A`. -/
theorem prob_buchiEvent_eq_reach [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (M : DTMC S AP) (s : S) (A : Set S) :
    M.prob s (BuchiEvent A) = M.prob s (ReachEvent (M.BSCCInter A)) := by
  unfold prob
  congr 1
  refine measure_congr ?_
  filter_upwards [M.ae_eventually_bscc_buchi s] with π ⟨hval, m, hm_bscc, hm_stay, hm_inf⟩
  constructor
  · intro hbuchi
    obtain ⟨n, hnm, hnA⟩ := hbuchi m
    exact ⟨m, hm_bscc, π n, hm_stay n hnm, hnA⟩
  · rintro ⟨k, hk_bscc, v, hkv, hvA⟩ t
    let r := max m k
    have hmr : M.GraphReach (π m) (π r) := hm_stay r (le_max_left m k)
    have hkr : M.GraphReach (π k) (π r) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right m k)
      change M.GraphReach (π k) (π (max m k))
      rw [hd]
      clear hd
      induction d with
      | zero => exact Relation.ReflTransGen.refl
      | succ d ihd => exact ihd.tail (hval.2 (k + d))
    have hmv : M.GraphReach (π m) v := (hmr.trans (hk_bscc (π r) hkr)).trans hkv
    obtain ⟨n, hnt, rfl⟩ := hm_inf v hmv t
    exact ⟨n, hnt, hvA⟩

end DTMC

/-! ### Finite Rational DTMCs for Algorithmic Complexity -/

/-- A concrete finite rational DTMC representation suitable for polynomial-time and
polynomial-space complexity encodings (Section 2.1). -/
@[ext]
structure RatDTMC where
  /-- Number of states `|S|`. -/
  numStates : ℕ
  /-- Initial state index `s_I < numStates`. -/
  init : ℕ
  /-- Transition matrix rows `δ(i, j) ∈ ℚ`. -/
  trans : List (List ℚ)
  /-- Number of atomic propositions `|AP|`. -/
  numAP : ℕ
  /-- State labeling matrix `ℓ(i, p) ∈ Bool`. -/
  label : List (List Bool)
  deriving DecidableEq, Repr

namespace RatDTMC

/-- Entry `(i, j)` of the transition matrix, defaulting to `0` out of bounds. -/
@[expose] def transEntry (M : RatDTMC) (i j : ℕ) : ℚ :=
  (M.trans.getD i []).getD j 0

theorem transEntry_eq_getD (M : RatDTMC) (i j : ℕ) :
    M.transEntry i j = (M.trans.getD i []).getD j 0 := rfl

/-- Labeling bit `(i, p)`, defaulting to `false` out of bounds. -/
@[expose] def labelAt (M : RatDTMC) (i p : ℕ) : Bool :=
  (M.label.getD i []).getD p false

theorem labelAt_eq_getD (M : RatDTMC) (i p : ℕ) :
    M.labelAt i p = (M.label.getD i []).getD p false := rfl

/-- Well-formedness of a `RatDTMC`: positive state count, valid initial state, square
row-stochastic rational transition matrix, and rectangular labeling matrix. -/
@[expose] def Valid (M : RatDTMC) : Prop :=
  0 < M.numStates ∧
  M.init < M.numStates ∧
  M.trans.length = M.numStates ∧
  (∀ r ∈ M.trans, r.length = M.numStates) ∧
  (∀ i < M.numStates, ∀ j < M.numStates, 0 ≤ M.transEntry i j) ∧
  (∀ i < M.numStates, (∑ j : Fin M.numStates, M.transEntry i j.1) = 1) ∧
  M.label.length = M.numStates ∧
  (∀ r ∈ M.label, r.length = M.numAP)

theorem valid_iff (M : RatDTMC) :
    M.Valid ↔
      0 < M.numStates ∧
      M.init < M.numStates ∧
      M.trans.length = M.numStates ∧
      (∀ r ∈ M.trans, r.length = M.numStates) ∧
      (∀ i < M.numStates, ∀ j < M.numStates, 0 ≤ M.transEntry i j) ∧
      (∀ i < M.numStates, (∑ j : Fin M.numStates, M.transEntry i j.1) = 1) ∧
      M.label.length = M.numStates ∧
      (∀ r ∈ M.label, r.length = M.numAP) := Iff.rfl

/-- Convert a valid `RatDTMC` into a semantic `DTMC (Fin M.numStates) (Fin M.numAP)`. -/
def toDTMC (M : RatDTMC) (hM : M.Valid) : DTMC (Fin M.numStates) (Fin M.numAP) where
  init := ⟨M.init, hM.2.1⟩
  trans i j := (M.transEntry i.1 j.1 : ℝ)
  trans_nonneg i j := Rat.cast_nonneg.mpr (hM.2.2.2.2.1 i.1 i.2 j.1 j.2)
  trans_sum_one i := by
    have hsum := hM.2.2.2.2.2.1 i.1 i.2
    exact_mod_cast hsum
  label i := {p : Fin M.numAP | M.labelAt i.1 p.1 = true}

end RatDTMC

end Papers.arxiv_2306_05806
