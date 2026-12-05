module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Jäger, Philipp Warode, "Simple
   Approximation Algorithms for Minimizing the Total Weighted Completion Time of
   Precedence-Constrained Jobs", arXiv:2309.12031, https://arxiv.org/abs/2309.12031. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Chain
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Precedence-Constrained Scheduling Foundations

Foundational definitions and structural lemmas for precedence-constrained scheduling to minimize
total weighted completion time (`arXiv:2309.12031`, Section 2, `preliminaries`):

* `SchedulingInstance`: finite job set with nonnegative processing times, nonnegative weights,
  and an acyclic precedence relation.
* `FeasibleSchedule`: general preemptive schedule defined via interval-integrable processing rate
  functions `R_j : ℝ → ℝ` with elapsed processing time `Y_j(t) = ∫ s in 0..t, R_j(s) ds`.
* `SingleMachineSchedule`, `ParallelMachineSchedule`, `FastSingleMachineSchedule`: the single
  machine, `m` identical parallel machines, and `m`-speed single machine models.
* `IsTopoOrder`, `topoCompletion`, `optFastSingle`: topological orderings, list-schedule
  completion times, and the reduction of any feasible preemptive schedule on an `m`-speed single
  machine to a non-preemptive topological ordering (establishing Inequality (1),
  `ineq:fast_single`).
* `PiecewiseSchedule` and `PiecewiseSchedule.toFeasibleSchedule`: piecewise-constant schedules
  realized as genuine `FeasibleSchedule` objects.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset MeasureTheory

/-! ### Scheduling instances and precedence notation -/

/-- A precedence-constrained scheduling instance on a job type `J` with nonnegative processing
times `p`, nonnegative weights `w`, and an acyclic precedence digraph `prec`
(`arXiv:2309.12031`, Section 2). -/
@[ext]
structure SchedulingInstance (J : Type*) where
  /-- Processing time `p_j ≥ 0` of each job `j`. -/
  p : J → ℝ
  /-- Weight `w_j ≥ 0` of each job `j`. -/
  w : J → ℝ
  /-- Direct precedence relation `(k, j) ∈ A`. -/
  prec : J → J → Prop
  /-- Processing times are nonnegative. -/
  p_nonneg : ∀ j, 0 ≤ p j
  /-- Weights are nonnegative. -/
  w_nonneg : ∀ j, 0 ≤ w j
  /-- The precedence digraph `(J, prec)` is acyclic. -/
  acyclic : ∀ j, ¬ Relation.TransGen prec j j

namespace SchedulingInstance

variable {J : Type*} (I : SchedulingInstance J)

/-- Reachability `j ∈ S(i)` in the precedence digraph (reflexive-transitive closure of `I.prec`). -/
def Reachable (i j : J) : Prop :=
  Relation.ReflTransGen I.prec i j

theorem reachable_iff {i j : J} : I.Reachable i j ↔ Relation.ReflTransGen I.prec i j := by
  rfl

/-- Strict precedence reachability (transitive closure of `I.prec`). -/
def StrictReachable (i j : J) : Prop :=
  Relation.TransGen I.prec i j

theorem reachable_refl (j : J) : I.Reachable j j :=
  Relation.ReflTransGen.refl

theorem reachable_trans {i j k : J} (hij : I.Reachable i j) (hjk : I.Reachable j k) :
    I.Reachable i k :=
  hij.trans hjk

theorem reachable_of_prec {i j : J} (h : I.prec i j) : I.Reachable i j :=
  Relation.ReflTransGen.single h

theorem reachable_antisymm {i j : J} (hij : I.Reachable i j) (hji : I.Reachable j i) : i = j := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hij with rfl | h1
  · rfl
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hji with rfl | h2
    · rfl
    · exact absurd (h1.trans h2) (I.acyclic i)

theorem prec_irrefl (j : J) : ¬ I.prec j j :=
  fun h => I.acyclic j (Relation.TransGen.single h)

theorem wellFounded_prec [Finite J] : WellFounded I.prec := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  refine Subrelation.wf (r := InvImage (· < ·) fun x : J =>
      (Finset.univ.filter fun k : J => Relation.TransGen I.prec k x).card) ?_
    (InvImage.wf _ Nat.lt_wfRel.wf)
  intro a b hab
  change (Finset.univ.filter fun k : J => Relation.TransGen I.prec k a).card <
    (Finset.univ.filter fun k : J => Relation.TransGen I.prec k b).card
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.tail hab
  · have ha : a ∈ Finset.univ.filter fun k : J => Relation.TransGen I.prec k b := by
      simp [Relation.TransGen.single hab]
    have := hsub ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact I.acyclic a this

/-- The set `S(i)` of job `i` together with all its successors in the precedence graph. -/
noncomputable def successors [Fintype J] (i : J) : Finset J := by
  classical exact Finset.univ.filter fun j => I.Reachable i j

theorem mem_successors [Fintype J] {i j : J} : j ∈ I.successors i ↔ I.Reachable i j := by
  classical simp [successors]

theorem self_mem_successors [Fintype J] (i : J) : i ∈ I.successors i :=
  I.mem_successors.mpr (I.reachable_refl i)

/-- The set `F(U)` of available jobs in an unfinished job set `U`: jobs in `U` with no
predecessor remaining in `U`. -/
noncomputable def available (U : Finset J) : Finset J := by
  classical exact U.filter fun j => ∀ k ∈ U, ¬ I.prec k j

theorem mem_available {U : Finset J} {j : J} :
    j ∈ I.available U ↔ j ∈ U ∧ ∀ k ∈ U, ¬ I.prec k j := by
  classical simp [available]

theorem available_subset (U : Finset J) : I.available U ⊆ U := by
  intro j hj
  exact (I.mem_available.mp hj).1

/-- Every job in a finite nonempty unfinished set `U` has an available ancestor in `U`. -/
theorem exists_available_reachable [Finite J] {U : Finset J} {j : J} (hj : j ∈ U) :
    ∃ i ∈ I.available U, I.Reachable i j := by
  induction j using I.wellFounded_prec.induction with
  | h x ih =>
    by_cases hpred : ∃ k ∈ U, I.prec k x
    · obtain ⟨k, hkU, hkx⟩ := hpred
      obtain ⟨i, hiF, hik⟩ := ih k hkx hkU
      exact ⟨i, hiF, hik.trans (I.reachable_of_prec hkx)⟩
    · push Not at hpred
      exact ⟨x, I.mem_available.mpr ⟨hj, hpred⟩, I.reachable_refl x⟩

theorem available_nonempty [Finite J] {U : Finset J} (hU : U.Nonempty) :
    (I.available U).Nonempty := by
  obtain ⟨j, hj⟩ := hU
  obtain ⟨i, hi, _⟩ := I.exists_available_reachable hj
  exact ⟨i, hi⟩

/-- The set `F⁺(U)` of available jobs in `U` that can reach at least one positive-weight job
in `U`. When all weights are strictly positive, `F⁺(U) = F(U)`. -/
noncomputable def posAvailable (U : Finset J) : Finset J := by
  classical exact (I.available U).filter fun i => ∃ j ∈ U, I.Reachable i j ∧ 0 < I.w j

theorem mem_posAvailable {U : Finset J} {i : J} :
    i ∈ I.posAvailable U ↔ i ∈ I.available U ∧ ∃ j ∈ U, I.Reachable i j ∧ 0 < I.w j := by
  classical simp [posAvailable]

theorem posAvailable_subset_available (U : Finset J) : I.posAvailable U ⊆ I.available U := by
  intro i hi
  exact (I.mem_posAvailable.mp hi).1

theorem posAvailable_eq_available_of_pos {U : Finset J} (hw : ∀ j ∈ U, 0 < I.w j) :
    I.posAvailable U = I.available U := by
  ext i
  simp only [mem_posAvailable, and_iff_left_iff_imp]
  intro hi
  exact ⟨i, (I.mem_available.mp hi).1, I.reachable_refl i, hw i (I.mem_available.mp hi).1⟩

/-- Total weight `w(S) = ∑ j ∈ S, w_j` of a subset of jobs `S`. -/
def subsetWeight (S : Finset J) : ℝ :=
  ∑ j ∈ S, I.w j

theorem subsetWeight_eq_sum (S : Finset J) : I.subsetWeight S = ∑ j ∈ S, I.w j := by
  rfl

theorem subsetWeight_singleton (j : J) : I.subsetWeight {j} = I.w j := by
  simp [subsetWeight]

theorem subsetWeight_biUnion {ι : Type*} [DecidableEq J] {S : Finset ι} {f : ι → Finset J}
    (hdisj : (S : Set ι).PairwiseDisjoint f) :
    I.subsetWeight (S.biUnion f) = ∑ i ∈ S, I.subsetWeight (f i) := by
  simp only [subsetWeight, Finset.sum_biUnion hdisj]

theorem subsetWeight_nonneg (S : Finset J) : 0 ≤ I.subsetWeight S :=
  Finset.sum_nonneg fun j _ => I.w_nonneg j

theorem subsetWeight_mono {S T : Finset J} (hST : S ⊆ T) :
    I.subsetWeight S ≤ I.subsetWeight T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ => I.w_nonneg j

theorem subsetWeight_empty : I.subsetWeight ∅ = 0 := by
  simp [subsetWeight]

theorem subsetWeight_insert [DecidableEq J] {S : Finset J} {j : J} (hj : j ∉ S) :
    I.subsetWeight (insert j S) = I.w j + I.subsetWeight S := by
  simp [subsetWeight, hj]

theorem subsetWeight_erase [DecidableEq J] {S : Finset J} {j : J} (hj : j ∈ S) :
    I.subsetWeight (S.erase j) = I.subsetWeight S - I.w j := by
  have h := Finset.add_sum_erase S I.w hj
  unfold subsetWeight
  linarith

/-- Total weighted completion time `∑ j, w_j C_j` for completion times `C : J → ℝ`. -/
def weightedCompletionTime [Fintype J] (C : J → ℝ) : ℝ :=
  ∑ j : J, I.w j * C j

theorem weightedCompletionTime_eq_sum [Fintype J] (C : J → ℝ) :
    I.weightedCompletionTime C = ∑ j : J, I.w j * C j := by
  rfl

/-- A set `U` of unfinished jobs is upward-closed under `I.prec` when completed jobs are removed
only after all their predecessors have finished. -/
def IsUpwardClosed (U : Finset J) : Prop :=
  ∀ ⦃u v : J⦄, u ∈ U → I.prec u v → v ∈ U

theorem isUpwardClosed_iff {U : Finset J} :
    I.IsUpwardClosed U ↔ ∀ ⦃u v : J⦄, u ∈ U → I.prec u v → v ∈ U := by
  rfl

theorem IsUpwardClosed.mem_of_reachable {U : Finset J} (hU : I.IsUpwardClosed U)
    {u v : J} (hu : u ∈ U) (huv : I.Reachable u v) : v ∈ U := by
  induction huv with
  | refl => exact hu
  | tail _ hstep ih => exact hU ih hstep

theorem isUpwardClosed_univ [Fintype J] : I.IsUpwardClosed Finset.univ :=
  fun _ _ _ _ => Finset.mem_univ _

theorem isUpwardClosed_erase [DecidableEq J] {U : Finset J} (hU : I.IsUpwardClosed U)
    {j : J} (hj : j ∈ I.available U) : I.IsUpwardClosed (U.erase j) := by
  intro u v hu huv
  have huU : u ∈ U := Finset.mem_of_mem_erase hu
  have hvU : v ∈ U := hU huU huv
  refine Finset.mem_erase.mpr ⟨?_, hvU⟩
  intro hvj
  subst hvj
  exact (I.mem_available.mp hj).2 u huU huv

end SchedulingInstance

/-! ### General preemptive schedules via interval integrals -/

/-- A general preemptive schedule for instance `I` with total processing rate bound `totalCap`
and per-job processing rate bound `jobCap` (`arXiv:2309.12031`, Section 2).

The elapsed processing time of job `j` before time `t` is `∫ s in 0..t, rate j s`, and each job
completes at `completion j` while respecting precedence constraints. -/
@[ext]
structure FeasibleSchedule {J : Type*} [Fintype J] (I : SchedulingInstance J)
    (totalCap jobCap : ℝ) where
  /-- Processing rate `R_j(t)` assigned to job `j` at time `t`. -/
  rate : J → ℝ → ℝ
  /-- Completion time `C_j ≥ 0` of job `j`. -/
  completion : J → ℝ
  /-- Every rate function is interval-integrable on `[0, T]` for `T ≥ 0`. -/
  integrable : ∀ j T, 0 ≤ T → IntervalIntegrable (rate j) volume 0 T
  /-- Processing rates are nonnegative. -/
  rate_nonneg : ∀ j t, 0 ≤ rate j t
  /-- Per-job processing rate bound `R_j(t) ≤ jobCap`. -/
  rate_le_cap : ∀ j t, rate j t ≤ jobCap
  /-- Total processing rate bound `∑ j, R_j(t) ≤ totalCap`. -/
  sum_rate_le : ∀ t, ∑ j : J, rate j t ≤ totalCap
  /-- Completion times are nonnegative. -/
  completion_nonneg : ∀ j, 0 ≤ completion j
  /-- Precedence order on completion times: `(k, j) ∈ A` implies `C_k ≤ C_j`. -/
  prec_completion : ∀ k j, I.prec k j → completion k ≤ completion j
  /-- A job cannot be processed before all its predecessors complete. -/
  rate_zero_of_lt_pred : ∀ k j t, I.prec k j → t < completion k → rate j t = 0
  /-- Every job reaches its required processing time by `completion j`. -/
  completed : ∀ j, I.p j ≤ ∫ s in (0 : ℝ)..completion j, rate j s

/-- A feasible preemptive schedule on a single machine (`totalCap = 1`, `jobCap = 1`). -/
abbrev SingleMachineSchedule {J : Type*} [Fintype J] (I : SchedulingInstance J) :=
  FeasibleSchedule I 1 1

/-- A feasible preemptive schedule on `m` identical parallel machines
(`totalCap = m`, `jobCap = 1`). -/
abbrev ParallelMachineSchedule {J : Type*} [Fintype J] (I : SchedulingInstance J) (m : ℕ) :=
  FeasibleSchedule I m 1

/-- A feasible preemptive schedule on a single machine of speed `m`
(`totalCap = m`, `jobCap = m`; the relaxation `I_1` of Section 4). -/
abbrev FastSingleMachineSchedule {J : Type*} [Fintype J] (I : SchedulingInstance J) (m : ℕ) :=
  FeasibleSchedule I m m

private theorem intervalIntegrable_indicator_const {s : Set ℝ} (hs : MeasurableSet s)
    (c a b : ℝ) : IntervalIntegrable (s.indicator (fun _ : ℝ => c)) volume a b := by
  exact ⟨(integrable_const c).indicator hs, (integrable_const c).indicator hs⟩

section ScheduleAPI

variable {J : Type*} [Fintype J] {I : SchedulingInstance J} {totalCap jobCap : ℝ}

/-- Elapsed processing time `Y_j^S(t) = ∫ s in 0..t, R_j^S(s) ds`. -/
noncomputable def FeasibleSchedule.elapsed (S : FeasibleSchedule I totalCap jobCap)
    (j : J) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, S.rate j s

/-- Total weighted completion time `∑ j, w_j C_j^S` of a feasible schedule `S`. -/
def FeasibleSchedule.objective (S : FeasibleSchedule I totalCap jobCap) : ℝ :=
  I.weightedCompletionTime S.completion

theorem FeasibleSchedule.objective_eq_sum (S : FeasibleSchedule I totalCap jobCap) :
    S.objective = ∑ j : J, I.w j * S.completion j := by
  rfl

/-- Relaxing `m` identical parallel machines to a single `m`-speed machine preserves feasibility. -/
def ParallelMachineSchedule.toFastSingle {m : ℕ} (hm : 1 ≤ m)
    (S : ParallelMachineSchedule I m) : FastSingleMachineSchedule I m where
  rate := S.rate
  completion := S.completion
  integrable := S.integrable
  rate_nonneg := S.rate_nonneg
  rate_le_cap := fun j t => (S.rate_le_cap j t).trans (by exact_mod_cast hm)
  sum_rate_le := S.sum_rate_le
  completion_nonneg := S.completion_nonneg
  prec_completion := S.prec_completion
  rate_zero_of_lt_pred := S.rate_zero_of_lt_pred
  completed := S.completed

theorem FeasibleSchedule.reachable_completion_le (S : FeasibleSchedule I totalCap jobCap)
    {i j : J} (hij : I.Reachable i j) : S.completion i ≤ S.completion j := by
  induction hij with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (S.prec_completion _ _ hstep)

theorem FeasibleSchedule.elapsed_mono (S : FeasibleSchedule I totalCap jobCap) (j : J)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) : S.elapsed j t₁ ≤ S.elapsed j t₂ := by
  unfold FeasibleSchedule.elapsed
  have ht₂ : 0 ≤ t₂ := ht₁.trans hle
  have h1 : IntervalIntegrable (S.rate j) volume 0 t₁ := S.integrable j t₁ ht₁
  have h2 : IntervalIntegrable (S.rate j) volume t₁ t₂ :=
    (S.integrable j t₂ ht₂).mono_set (by
      rw [Set.uIcc_of_le hle, Set.uIcc_of_le ht₂]
      exact Set.Icc_subset_Icc_left ht₁)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hnn : 0 ≤ ∫ s in t₁..t₂, S.rate j s :=
    intervalIntegral.integral_nonneg hle fun s _ => S.rate_nonneg j s
  linarith

/-- On a parallel-machine schedule (`jobCap = 1`), if `(k, j) ∈ A` then `C_k + p_j ≤ C_j`. -/
theorem FeasibleSchedule.prec_add_p_le_completion (S : FeasibleSchedule I totalCap 1)
    {k j : J} (hkj : I.prec k j) : S.completion k + I.p j ≤ S.completion j := by
  have hk0 : 0 ≤ S.completion k := S.completion_nonneg k
  have hkjC : S.completion k ≤ S.completion j := S.prec_completion k j hkj
  have hj0 : 0 ≤ S.completion j := hk0.trans hkjC
  have hint1 : IntervalIntegrable (S.rate j) volume 0 (S.completion k) := S.integrable j _ hk0
  have hint2 : IntervalIntegrable (S.rate j) volume (S.completion k) (S.completion j) :=
    (S.integrable j _ hj0).mono_set (by
      rw [Set.uIcc_of_le hkjC, Set.uIcc_of_le hj0]
      exact Set.Icc_subset_Icc_left hk0)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hzero : ∫ s in (0 : ℝ)..S.completion k, S.rate j s = 0 := by
    rw [intervalIntegral.integral_of_le hk0]
    have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 (S.completion k))), S.rate j s = 0 := by
      have hne : ∀ᵐ s ∂volume, s ≠ S.completion k := by
        rw [ae_iff]
        simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hne'
      exact S.rate_zero_of_lt_pred k j s hkj (lt_of_le_of_ne hs.2 hne')
    rw [integral_congr_ae hae, integral_zero]
  have hbound : ∫ s in S.completion k..S.completion j, S.rate j s ≤
      S.completion j - S.completion k := by
    calc ∫ s in S.completion k..S.completion j, S.rate j s
        ≤ ∫ _ in S.completion k..S.completion j, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hkjC hint2 intervalIntegrable_const
            fun s _ => S.rate_le_cap j s
      _ = S.completion j - S.completion k := by simp
  have hcomp := S.completed j
  linarith

/-- On a parallel-machine schedule (`jobCap = 1`), `p_j ≤ C_j` for every job `j`. -/
theorem FeasibleSchedule.p_le_completion (S : FeasibleSchedule I totalCap 1) (j : J) :
    I.p j ≤ S.completion j := by
  have hj0 : 0 ≤ S.completion j := S.completion_nonneg j
  calc I.p j ≤ ∫ s in (0 : ℝ)..S.completion j, S.rate j s := S.completed j
    _ ≤ ∫ _ in (0 : ℝ)..S.completion j, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hj0 (S.integrable j _ hj0) intervalIntegrable_const
        fun s _ => S.rate_le_cap j s
    _ = S.completion j := by simp

/-- On a parallel-machine schedule (`jobCap = 1`), the total processing time of any precedence
chain ending in `j` is a lower bound on `C_j^S` (`arXiv:2309.12031`, Section 4). -/
theorem FeasibleSchedule.chain_sum_le_completion (S : FeasibleSchedule I totalCap 1)
    {c : List J} (hc : c.IsChain I.prec) {j : J} (hlast : c.getLast? = some j) :
    (c.map I.p).sum ≤ S.completion j := by
  suffices h : ∀ (l : List J) (x : J),
      (l ++ [x]).IsChain I.prec → ((l ++ [x]).map I.p).sum ≤ S.completion x by
    have hne : c ≠ [] := fun hnil => by simp [hnil] at hlast
    have hgl : c.getLast hne = j := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact Option.some.inj hlast
    have hdrop : c.dropLast ++ [j] = c := by
      simpa [hgl] using List.dropLast_append_getLast hne
    rw [← hdrop]
    exact h c.dropLast j (hdrop.symm ▸ hc)
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro x _
    simpa using S.p_le_completion x
  | append_singleton l y ihl =>
    intro x hch
    have hch1 : (l ++ [y]).IsChain I.prec := by
      rw [List.append_assoc] at hch
      exact hch.prefix ⟨[x], by simp⟩
    have hyx : I.prec y x := by
      rw [List.append_assoc] at hch
      have hsuf : [y, x].IsChain I.prec := hch.suffix ⟨l, by simp⟩
      exact (List.isChain_cons_cons.mp hsuf).1
    have hprev := ihl y hch1
    have hstep := S.prec_add_p_le_completion hyx
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      at hprev ⊢
    linarith

end ScheduleAPI

/-! ### Topological orderings and non-preemptive list schedules -/

namespace SchedulingInstance

variable {J : Type*} [Fintype J] (I : SchedulingInstance J)

/-- A bijection `σ : Fin (Fintype.card J) ≃ J` is a topological ordering of `I` if every
precedence edge `(u, v) ∈ A` satisfies `σ⁻¹(u) < σ⁻¹(v)`. -/
def IsTopoOrder (σ : Fin (Fintype.card J) ≃ J) : Prop :=
  ∀ ⦃u v : J⦄, I.prec u v → σ.symm u < σ.symm v

theorem isTopoOrder_iff {σ : Fin (Fintype.card J) ≃ J} :
    I.IsTopoOrder σ ↔ ∀ ⦃u v : J⦄, I.prec u v → σ.symm u < σ.symm v := by
  rfl

theorem IsTopoOrder.prec_lt {σ : Fin (Fintype.card J) ≃ J} (hσ : I.IsTopoOrder σ)
    {u v : J} (huv : I.prec u v) : σ.symm u < σ.symm v := by
  exact hσ huv

theorem IsTopoOrder.reachable_le {σ : Fin (Fintype.card J) ≃ J} (hσ : I.IsTopoOrder σ)
    {u v : J} (huv : I.Reachable u v) : σ.symm u ≤ σ.symm v := by
  induction huv with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (hσ hstep).le

/-- Completion time of job `j` under non-preemptive list scheduling in order `σ` on a machine
of speed `speed`: `(1 / speed) * ∑_{a ≤ σ⁻¹(j)} p(σ a)`. -/
noncomputable def topoCompletion (speed : ℝ) (σ : Fin (Fintype.card J) ≃ J) (j : J) : ℝ :=
  (∑ a : Fin (Fintype.card J) with a ≤ σ.symm j, I.p (σ a)) / speed

theorem topoCompletion_eq_div (speed : ℝ) (σ : Fin (Fintype.card J) ≃ J) (j : J) :
    I.topoCompletion speed σ j =
      (∑ a : Fin (Fintype.card J) with a ≤ σ.symm j, I.p (σ a)) / speed := by
  rfl

theorem topoCompletion_nonneg {speed : ℝ} (hs : 0 < speed) (σ : Fin (Fintype.card J) ≃ J)
    (j : J) : 0 ≤ I.topoCompletion speed σ j :=
  div_nonneg (Finset.sum_nonneg fun a _ => I.p_nonneg (σ a)) hs.le

theorem topoCompletion_mono {speed : ℝ} (hs : 0 < speed) (σ : Fin (Fintype.card J) ≃ J)
    {u v : J} (huv : σ.symm u ≤ σ.symm v) :
    I.topoCompletion speed σ u ≤ I.topoCompletion speed σ v := by
  unfold topoCompletion
  refine div_le_div_of_nonneg_right ?_ hs.le
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => I.p_nonneg (σ a)
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact ha.trans huv

/-- Every finite DAG admits a topological ordering compatible with any precedence-monotone
key function `C : J → ℝ`. -/
theorem exists_topoOrder_compatible (C : J → ℝ) (hC : ∀ k j, I.prec k j → C k ≤ C j) :
    ∃ σ : Fin (Fintype.card J) ≃ J,
      I.IsTopoOrder σ ∧ ∀ a b : Fin (Fintype.card J), a ≤ b → C (σ a) ≤ C (σ b) := by
  classical
  suffices h : ∀ (n : ℕ) (U : Finset J), U.card = n →
      ∃ σ : Fin n ≃ {j // j ∈ U},
        (∀ u v : {j // j ∈ U}, I.prec u.1 v.1 → σ.symm u < σ.symm v) ∧
        (∀ a b : Fin n, a ≤ b → C (σ a).1 ≤ C (σ b).1) by
    obtain ⟨σ₀, hprec₀, hC₀⟩ := h (Fintype.card J) Finset.univ Finset.card_univ
    let eUniv : {j // j ∈ (Finset.univ : Finset J)} ≃ J := Equiv.subtypeUnivEquiv Finset.mem_univ
    refine ⟨σ₀.trans eUniv, ?_, ?_⟩
    · intro u v huv
      exact hprec₀ ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv
    · intro a b hab
      exact hC₀ a b hab
  intro n
  induction n with
  | zero =>
    intro U hU
    have hEmpty : IsEmpty {j // j ∈ U} := by
      refine ⟨fun ⟨j, hj⟩ => ?_⟩
      have := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    exact ⟨Equiv.equivOfIsEmpty _ _, fun u => (hEmpty.false u).elim, fun a => a.elim0⟩
  | succ n ih =>
    intro U hU
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hFne : (I.available U).Nonempty := I.available_nonempty hUne
    obtain ⟨j₀, hj₀F, hj₀min⟩ := Finset.exists_min_image (I.available U) C hFne
    have hj₀U : j₀ ∈ U := (I.mem_available.mp hj₀F).1
    have hCmin : ∀ x ∈ U, C j₀ ≤ C x := by
      intro x hxU
      obtain ⟨i, hiF, hix⟩ := I.exists_available_reachable hxU
      have hCi : ∀ {a b : J}, I.Reachable a b → C a ≤ C b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | tail _ hstep ih' => exact le_trans ih' (hC _ _ hstep)
      exact le_trans (hj₀min i hiF) (hCi hix)
    let U' := U.erase j₀
    have hU'card : U'.card = n := by
      rw [Finset.card_erase_of_mem hj₀U, hU]
      omega
    obtain ⟨σ', hprec', hC'⟩ := ih U' hU'card
    let σ : Fin (n + 1) ≃ {j // j ∈ U} :=
      { toFun := Fin.cases ⟨j₀, hj₀U⟩ (fun k => ⟨(σ' k).1, Finset.mem_of_mem_erase (σ' k).2⟩)
        invFun := fun x =>
          if hx : x.1 = j₀ then 0
          else (σ'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).succ
        left_inv := fun k => by
          refine Fin.cases ?_ (fun i => ?_) k
          · simp
          · have hne : (σ' i).1 ≠ j₀ := (Finset.mem_erase.mp (σ' i).2).1
            simp [hne]
        right_inv := fun x => by
          by_cases hx : x.1 = j₀
          · ext
            simp [hx]
          · ext
            simp [hx] }
    refine ⟨σ, ?_, ?_⟩
    · intro u v huv
      by_cases hu : u.1 = j₀
      · have hv : v.1 ≠ j₀ := fun hv => by
          rw [hu, hv] at huv
          exact I.prec_irrefl j₀ huv
        change (if h : u.1 = j₀ then (0 : Fin (n + 1)) else _) <
             (if h : v.1 = j₀ then (0 : Fin (n + 1)) else _)
        simp only [hu, ↓reduceDIte, hv]
        exact Fin.succ_pos _
      · have hv : v.1 ≠ j₀ := fun hv => by
          rw [hv] at huv
          exact (I.mem_available.mp hj₀F).2 u.1 u.2 huv
        change (if h : u.1 = j₀ then (0 : Fin (n + 1)) else _) <
             (if h : v.1 = j₀ then (0 : Fin (n + 1)) else _)
        simp only [hu, hv, ↓reduceDIte]
        exact Fin.succ_lt_succ_iff.mpr
          (hprec' ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩ ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩ huv)
    · intro a b
      refine Fin.cases ?_ (fun a' => ?_) a
      · intro _
        exact hCmin (σ b).1 (σ b).2
      · refine Fin.cases ?_ (fun b' => ?_) b
        · intro h0
          exact absurd h0 (not_le_of_gt (Fin.succ_pos a'))
        · intro hle
          exact hC' a' b' (Fin.succ_le_succ_iff.mp hle)

/-- Every feasible preemptive schedule on a machine of total capacity `speed > 0` is pointwise
dominated by the non-preemptive list schedule of a compatible topological ordering
(`arXiv:2309.12031`, proofs of Theorem 3.1, Lemma 4.2, and Corollary 5.1). -/
theorem exists_topoOrder_completion_le {speed jobCap : ℝ} (hs : 0 < speed)
    (S : FeasibleSchedule I speed jobCap) :
    ∃ σ : Fin (Fintype.card J) ≃ J,
      I.IsTopoOrder σ ∧ ∀ j : J, I.topoCompletion speed σ j ≤ S.completion j := by
  obtain ⟨σ, htopo, hC⟩ := I.exists_topoOrder_compatible S.completion S.prec_completion
  refine ⟨σ, htopo, fun j => ?_⟩
  unfold topoCompletion
  rw [div_le_iff₀ hs]
  set b := σ.symm j
  have hCj0 : 0 ≤ S.completion j := S.completion_nonneg j
  have hle : ∀ a : Fin (Fintype.card J), a ≤ b →
      I.p (σ a) ≤ ∫ s in (0 : ℝ)..S.completion j, S.rate (σ a) s := by
    intro a hab
    have hCa : S.completion (σ a) ≤ S.completion j := by
      have := hC a b hab
      simpa [b] using this
    exact (S.completed (σ a)).trans (S.elapsed_mono (σ a) (S.completion_nonneg _) hCa)
  have hsum_int :
      ∑ a : Fin (Fintype.card J) with a ≤ b, ∫ s in (0 : ℝ)..S.completion j, S.rate (σ a) s =
      ∫ s in (0 : ℝ)..S.completion j,
        (∑ a : Fin (Fintype.card J) with a ≤ b, S.rate (σ a) s) := by
    simp only [intervalIntegral.integral_of_le hCj0]
    symm
    exact MeasureTheory.integral_finsetSum _ fun a _ => (S.integrable (σ a) _ hCj0).1
  have hsum_integrable :
      IntervalIntegrable (fun s => ∑ a : Fin (Fintype.card J) with a ≤ b, S.rate (σ a) s)
        volume 0 (S.completion j) := by
    have hpi := IntervalIntegrable.sum
      (Finset.univ.filter fun a : Fin (Fintype.card J) => a ≤ b)
      fun a _ => S.integrable (σ a) _ hCj0
    have hfun : (fun s => ∑ a : Fin (Fintype.card J) with a ≤ b, S.rate (σ a) s) =
        ∑ a : Fin (Fintype.card J) with a ≤ b, S.rate (σ a) := by
      ext s
      simp
    rw [hfun]
    exact hpi
  calc ∑ a : Fin (Fintype.card J) with a ≤ b, I.p (σ a)
      ≤ ∑ a : Fin (Fintype.card J) with a ≤ b, ∫ s in (0 : ℝ)..S.completion j, S.rate (σ a) s :=
        Finset.sum_le_sum fun a ha => hle a (Finset.mem_filter.mp ha).2
    _ = ∫ s in (0 : ℝ)..S.completion j,
          (∑ a : Fin (Fintype.card J) with a ≤ b, S.rate (σ a) s) := hsum_int
    _ ≤ ∫ _ in (0 : ℝ)..S.completion j, speed := by
        refine intervalIntegral.integral_mono_on hCj0 hsum_integrable
          intervalIntegrable_const fun s _ => ?_
        calc ∑ a : Fin (Fintype.card J) with a ≤ b, S.rate (σ a) s
            ≤ ∑ a : Fin (Fintype.card J), S.rate (σ a) s :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun a _ _ => S.rate_nonneg (σ a) s
          _ = ∑ x : J, S.rate x s := Equiv.sum_comp σ (fun x => S.rate x s)
          _ ≤ speed := S.sum_rate_le s
    _ = S.completion j * speed := by
        simp [mul_comm]

/-- A non-preemptive list schedule in topological order `σ` on a machine of speed `speed > 0`
is a genuine `FeasibleSchedule I speed speed` (and for `speed = 1`, a `SingleMachineSchedule`). -/
noncomputable def topoOrderToSchedule {speed : ℝ} (hs : 0 < speed)
    (σ : Fin (Fintype.card J) ≃ J) (hσ : I.IsTopoOrder σ) :
    FeasibleSchedule I speed speed := by
  classical
  let start : J → ℝ := fun j =>
    (∑ a : Fin (Fintype.card J) with a < σ.symm j, I.p (σ a)) / speed
  let comp : J → ℝ := I.topoCompletion speed σ
  have hstart_le : ∀ j, start j ≤ comp j := fun j => by
    refine div_le_div_of_nonneg_right ?_ hs.le
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => I.p_nonneg (σ a)
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.le
  have hdiff : ∀ j, comp j - start j = I.p j / speed := fun j => by
    have hsplit : (∑ a : Fin (Fintype.card J) with a ≤ σ.symm j, I.p (σ a)) =
        (∑ a : Fin (Fintype.card J) with a < σ.symm j, I.p (σ a)) + I.p j := by
      have hset : (Finset.univ.filter fun a : Fin (Fintype.card J) => a ≤ σ.symm j) =
          insert (σ.symm j) (Finset.univ.filter fun a : Fin (Fintype.card J) => a < σ.symm j) := by
        ext a
        simp [le_iff_eq_or_lt]
      rw [hset, Finset.sum_insert (by simp)]
      simp [add_comm]
    dsimp only [comp, start, topoCompletion]
    rw [hsplit, add_div, add_sub_cancel_left]
  have hstart_nonneg : ∀ j, 0 ≤ start j := fun j =>
    div_nonneg (Finset.sum_nonneg fun a _ => I.p_nonneg (σ a)) hs.le
  have hdisj : ∀ j₁ j₂ t, j₁ ≠ j₂ → start j₁ ≤ t → t < comp j₁ →
      ¬ (start j₂ ≤ t ∧ t < comp j₂) := by
    intro j₁ j₂ t hne h1a h1b ⟨h2a, h2b⟩
    have hne' : σ.symm j₁ ≠ σ.symm j₂ := fun h => hne (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hle : comp j₁ ≤ start j₂ := by
        refine div_le_div_of_nonneg_right ?_ hs.le
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => I.p_nonneg (σ a)
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact lt_of_le_of_lt ha hlt
      linarith
    · have hle : comp j₂ ≤ start j₁ := by
        refine div_le_div_of_nonneg_right ?_ hs.le
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => I.p_nonneg (σ a)
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact lt_of_le_of_lt ha hgt
      linarith
  refine
    { rate := fun j t => if start j ≤ t ∧ t < comp j then speed else 0
      completion := comp
      integrable := fun j T _ => by
        have heq : (fun t => if start j ≤ t ∧ t < comp j then speed else 0) =
            (Set.Ico (start j) (comp j)).indicator (fun _ => speed) := by
          ext t
          simp [Set.indicator, Set.mem_Ico]
        rw [heq]
        exact intervalIntegrable_indicator_const measurableSet_Ico speed 0 T
      rate_nonneg := fun j t => by
        split_ifs
        · exact hs.le
        · exact le_rfl
      rate_le_cap := fun j t => by
        split_ifs
        · exact le_rfl
        · exact hs.le
      sum_rate_le := fun t => by
        by_cases hex : ∃ j, start j ≤ t ∧ t < comp j
        · obtain ⟨j₀, hj₀⟩ := hex
          rw [Finset.sum_eq_single j₀]
          · simp [hj₀]
          · intro j _ hjne
            have hnot := hdisj j₀ j t hjne.symm hj₀.1 hj₀.2
            simp [hnot]
          · intro h
            exact absurd (Finset.mem_univ j₀) h
        · push Not at hex
          have hzero : ∑ j : J, (if start j ≤ t ∧ t < comp j then speed else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              have : ¬ (start j ≤ t ∧ t < comp j) := fun h => not_lt.mpr (hex j h.1) h.2
              simp [this]
          linarith
      completion_nonneg := fun j => I.topoCompletion_nonneg hs σ j
      prec_completion := fun k j hkj => I.topoCompletion_mono hs σ (hσ hkj).le
      rate_zero_of_lt_pred := fun k j t hkj htk => by
        have hle : comp k ≤ start j := by
          refine div_le_div_of_nonneg_right ?_ hs.le
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => I.p_nonneg (σ a)
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact lt_of_le_of_lt ha (hσ hkj)
        have hnot : ¬ (start j ≤ t ∧ t < comp j) := fun h => by linarith
        simp [hnot]
      completed := fun j => by
        have h0s : 0 ≤ start j := hstart_nonneg j
        have hsc : start j ≤ comp j := hstart_le j
        have heq : (fun t => if start j ≤ t ∧ t < comp j then speed else 0) =
            (Set.Ico (start j) (comp j)).indicator (fun _ => speed) := by
          ext t
          simp [Set.indicator, Set.mem_Ico]
        rw [heq]
        have hint : IntervalIntegrable
            ((Set.Ico (start j) (comp j)).indicator (fun _ => speed)) volume 0 (comp j) :=
          intervalIntegrable_indicator_const measurableSet_Ico speed 0 (comp j)
        have hint1 : IntervalIntegrable
            ((Set.Ico (start j) (comp j)).indicator (fun _ => speed)) volume 0 (start j) :=
          hint.mono_set (by
            rw [Set.uIcc_of_le h0s, Set.uIcc_of_le (h0s.trans hsc)]
            exact Set.Icc_subset_Icc_right hsc)
        have hint2 : IntervalIntegrable
            ((Set.Ico (start j) (comp j)).indicator (fun _ => speed)) volume (start j) (comp j) :=
          hint.mono_set (by
            rw [Set.uIcc_of_le hsc, Set.uIcc_of_le (h0s.trans hsc)]
            exact Set.Icc_subset_Icc_left h0s)
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        have h1 : ∫ s in (0 : ℝ)..start j,
            (Set.Ico (start j) (comp j)).indicator (fun _ => speed) s = 0 := by
          rw [intervalIntegral.integral_of_le h0s]
          have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 (start j))),
              (Set.Ico (start j) (comp j)).indicator (fun _ => speed) s = 0 := by
            have hne : ∀ᵐ s ∂volume, s ≠ start j := by rw [ae_iff]; simp
            filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hne'
            have hlt : s < start j := lt_of_le_of_ne hs.2 hne'
            simp [Set.indicator, Set.mem_Ico, not_le.mpr hlt]
          rw [integral_congr_ae hae, integral_zero]
        have h2 : ∫ s in start j..comp j,
            (Set.Ico (start j) (comp j)).indicator (fun _ => speed) s =
            (comp j - start j) * speed := by
          rw [intervalIntegral.integral_of_le hsc]
          have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (start j) (comp j))),
              (Set.Ico (start j) (comp j)).indicator (fun _ => speed) s = speed := by
            have hne : ∀ᵐ s ∂volume, s ≠ comp j := by rw [ae_iff]; simp
            filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with s hs hne'
            have hlt : s < comp j := lt_of_le_of_ne hs.2 hne'
            simp [Set.indicator, Set.mem_Ico, hs.1.le, hlt]
          rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Ioc_of_le hsc, smul_eq_mul]
        rw [h1, h2, zero_add, hdiff j, div_mul_cancel₀ _ hs.ne'] }

theorem topoOrderToSchedule_completion {speed : ℝ} (hs : 0 < speed)
    (σ : Fin (Fintype.card J) ≃ J) (hσ : I.IsTopoOrder σ) :
    (I.topoOrderToSchedule hs σ hσ).completion = I.topoCompletion speed σ := by
  unfold topoOrderToSchedule
  rfl

/-- The optimal objective value `∑ w_j C_j^{OPT(I_1)}` on a single machine of speed `speed > 0`,
attained as the minimum over the finite nonempty set of topological orderings. -/
noncomputable def optFastSingle (speed : ℝ) : ℝ := by
  classical
  let topoOrders : Finset (Fin (Fintype.card J) ≃ J) :=
    Finset.univ.filter fun σ => I.IsTopoOrder σ
  have hne : topoOrders.Nonempty := by
    obtain ⟨σ, hσ, _⟩ := I.exists_topoOrder_compatible (fun _ => 0) (fun _ _ _ => le_rfl)
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩⟩
  exact (topoOrders.image fun σ => I.weightedCompletionTime (I.topoCompletion speed σ)).min'
    (hne.image _)

theorem optFastSingle_le_topoOrder (speed : ℝ) {σ : Fin (Fintype.card J) ≃ J}
    (hσ : I.IsTopoOrder σ) :
    I.optFastSingle speed ≤ I.weightedCompletionTime (I.topoCompletion speed σ) := by
  classical
  unfold optFastSingle
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩, rfl⟩)

theorem exists_topoOrder_eq_optFastSingle (speed : ℝ) :
    ∃ σ : Fin (Fintype.card J) ≃ J,
      I.IsTopoOrder σ ∧ I.weightedCompletionTime (I.topoCompletion speed σ) =
        I.optFastSingle speed := by
  classical
  unfold optFastSingle
  set topoOrders : Finset (Fin (Fintype.card J) ≃ J) :=
    Finset.univ.filter fun σ => I.IsTopoOrder σ
  have hne : topoOrders.Nonempty := by
    obtain ⟨σ, hσ, _⟩ := I.exists_topoOrder_compatible (fun _ => 0) (fun _ _ _ => le_rfl)
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩⟩
  have hmem := Finset.min'_mem
    (topoOrders.image fun σ => I.weightedCompletionTime (I.topoCompletion speed σ)) (hne.image _)
  obtain ⟨σ, hσmem, hσeq⟩ := Finset.mem_image.mp hmem
  exact ⟨σ, (Finset.mem_filter.mp hσmem).2, hσeq⟩

/-- **Inequality (1)** (`ineq:fast_single`, `arXiv:2309.12031`, Section 4): the optimal objective on
the `m`-speed single machine `I_1` is at most the objective of every feasible schedule on `m`
identical parallel machines (and every feasible `m`-speed schedule). -/
theorem optFastSingle_le_objective {speed jobCap : ℝ} (hs : 0 < speed)
    (S : FeasibleSchedule I speed jobCap) :
    I.optFastSingle speed ≤ S.objective := by
  obtain ⟨σ, htopo, hle⟩ := I.exists_topoOrder_completion_le hs S
  calc I.optFastSingle speed
      ≤ I.weightedCompletionTime (I.topoCompletion speed σ) :=
        I.optFastSingle_le_topoOrder speed htopo
    _ ≤ S.objective :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (I.w_nonneg j)

end SchedulingInstance

/-! ### Piecewise-constant schedules -/

/-- A single phase (time interval `[startTime, startTime + duration)`) of a piecewise-constant
schedule. -/
@[ext]
structure SchedulePhase (J : Type*) where
  /-- Start time of the phase. -/
  startTime : ℝ
  /-- Duration `≥ 0` of the phase. -/
  duration : ℝ
  /-- Nonnegativity of duration. -/
  duration_nonneg : 0 ≤ duration
  /-- Constant processing rate assigned to each job during this phase. -/
  rate : J → ℝ

/-- Processing amount accumulated by job `j` during phase `ph` up to time `T`. -/
def SchedulePhase.workBefore {J : Type*} (ph : SchedulePhase J) (j : J) (T : ℝ) : ℝ :=
  ph.rate j * max 0 (min (ph.startTime + ph.duration) T - ph.startTime)

theorem SchedulePhase.workBefore_eq {J : Type*} (ph : SchedulePhase J) (j : J) (T : ℝ) :
    ph.workBefore j T = ph.rate j * max 0 (min (ph.startTime + ph.duration) T - ph.startTime) := by
  rfl

theorem SchedulePhase.workBefore_nonneg {J : Type*} (ph : SchedulePhase J) {j : J}
    (hr : 0 ≤ ph.rate j) (T : ℝ) : 0 ≤ ph.workBefore j T :=
  mul_nonneg hr (le_max_left _ _)

theorem SchedulePhase.workBefore_of_le {J : Type*} (ph : SchedulePhase J) (j : J) {T : ℝ}
    (hT : ph.startTime + ph.duration ≤ T) : ph.workBefore j T = ph.rate j * ph.duration := by
  unfold workBefore
  rw [min_eq_left hT, add_sub_cancel_left, max_eq_right ph.duration_nonneg]

/-- A piecewise-constant schedule given by a finite list of contiguous phases starting at `0`,
together with recorded completion times. -/
@[ext]
structure PiecewiseSchedule {J : Type*} [Fintype J] (I : SchedulingInstance J)
    (totalCap jobCap : ℝ) where
  /-- Contiguous phases starting from time `0`. -/
  phases : List (SchedulePhase J)
  /-- Completion time of each job. -/
  completion : J → ℝ
  /-- Phases are contiguous starting at `0`. -/
  contiguous : ∀ (k : ℕ) (hk : k < phases.length),
    (phases[k]).startTime = ((phases.take k).map SchedulePhase.duration).sum
  /-- Phase rates are nonnegative. -/
  rate_nonneg : ∀ ph ∈ phases, ∀ j, 0 ≤ ph.rate j
  /-- Phase rates obey the per-job cap. -/
  rate_le_cap : ∀ ph ∈ phases, ∀ j, ph.rate j ≤ jobCap
  /-- Phase rates obey the total capacity bound. -/
  sum_rate_le : ∀ ph ∈ phases, ∑ j : J, ph.rate j ≤ totalCap
  /-- Completion times are nonnegative. -/
  completion_nonneg : ∀ j, 0 ≤ completion j
  /-- Precedence order on completion times. -/
  prec_completion : ∀ k j, I.prec k j → completion k ≤ completion j
  /-- No job receives positive rate in a phase starting before a predecessor completes. -/
  prec_phase : ∀ ph ∈ phases, ∀ k j, I.prec k j →
    ph.startTime < completion k → ph.rate j = 0
  /-- Every job receives at least `p_j` processing before `completion j`. -/
  completed : ∀ j, I.p j ≤ (phases.map fun ph => ph.workBefore j (completion j)).sum

/-- Rate function at time `t` of a list of contiguous phases. -/
noncomputable def phasesRate {J : Type*} (phases : List (SchedulePhase J)) (j : J) (t : ℝ) : ℝ := by
  classical
  exact (phases.map fun ph =>
    if ph.startTime ≤ t ∧ t < ph.startTime + ph.duration then ph.rate j else 0).sum

private theorem phasesRate_eq_sum_indicator {J : Type*} (phases : List (SchedulePhase J))
    (j : J) (t : ℝ) :
    phasesRate phases j t =
      (phases.map fun ph =>
        (Set.Ico ph.startTime (ph.startTime + ph.duration)).indicator
          (fun _ => ph.rate j) t).sum := by
  classical
  unfold phasesRate
  congr 1
  refine List.map_congr_left fun ph _ => ?_
  simp [Set.indicator, Set.mem_Ico]

private theorem integral_indicator_Ico_const {a b c T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, (Set.Ico a b).indicator (fun _ => c) s =
      c * max 0 (min b T - a) := by
  rw [intervalIntegral.integral_of_le hT,
    setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  have hsub1 : Set.Ioo a (min b T) ⊆ Set.Ioc 0 T ∩ Set.Ico a b := by
    intro x hx
    exact ⟨⟨lt_of_le_of_lt ha hx.1, (hx.2.trans_le (min_le_right b T)).le⟩,
      ⟨hx.1.le, hx.2.trans_le (min_le_left b T)⟩⟩
  have hsub2 : Set.Ioc 0 T ∩ Set.Ico a b ⊆ Set.Icc a (min b T) := by
    intro x hx
    exact ⟨hx.2.1, le_min hx.2.2.le hx.1.2⟩
  have hvol : volume (Set.Ioc 0 T ∩ Set.Ico a b) = ENNReal.ofReal (min b T - a) := by
    apply le_antisymm
    · exact (measure_mono hsub2).trans_eq Real.volume_Icc
    · exact Real.volume_Ioo.symm.trans_le (measure_mono hsub1)
  rw [Measure.real, hvol, ENNReal.toReal_ofReal']
  exact max_comm _ _

/-- Any `PiecewiseSchedule` induces a genuine `FeasibleSchedule` with identical completion times. -/
noncomputable def PiecewiseSchedule.toFeasibleSchedule {J : Type*} [Fintype J]
    {I : SchedulingInstance J} {totalCap jobCap : ℝ}
    (hcap : 0 ≤ jobCap) (htot : 0 ≤ totalCap)
    (P : PiecewiseSchedule I totalCap jobCap) :
    FeasibleSchedule I totalCap jobCap := by
  classical
  have hstart_nonneg : ∀ k (hk : k < P.phases.length), 0 ≤ (P.phases[k]).startTime := by
    intro k hk
    rw [P.contiguous k hk]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨ph, _, rfl⟩ := List.mem_map.mp hx
      exact ph.duration_nonneg
  have hmono : ∀ a b (ha : a < P.phases.length) (hb : b < P.phases.length), a < b →
      (P.phases[a]).startTime + (P.phases[a]).duration ≤ (P.phases[b]).startTime := by
    intro a b ha hb hab
    rw [P.contiguous a ha, P.contiguous b hb]
    have htake : P.phases.take (a + 1) = P.phases.take a ++ [P.phases[a]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ha]
      simp
    have hprefix : List.take (a + 1) P.phases <+: List.take b P.phases := by
      rw [List.prefix_iff_eq_take, List.take_take]
      congr 1
      simp only [List.length_take]
      omega
    obtain ⟨rest, hrest⟩ := hprefix
    have hsum : ((P.phases.take b).map SchedulePhase.duration).sum =
        ((P.phases.take a).map SchedulePhase.duration).sum + (P.phases[a]).duration +
          (rest.map SchedulePhase.duration).sum := by
      rw [← hrest, htake, List.map_append, List.sum_append, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    have hrest_nn : 0 ≤ (rest.map SchedulePhase.duration).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨ph, _, rfl⟩ := List.mem_map.mp hx
        exact ph.duration_nonneg
    linarith
  have hdisj : ∀ k₁ k₂ (hk₁ : k₁ < P.phases.length) (hk₂ : k₂ < P.phases.length) (t : ℝ),
      k₁ ≠ k₂ →
      (P.phases[k₁]).startTime ≤ t → t < (P.phases[k₁]).startTime + (P.phases[k₁]).duration →
      ¬ ((P.phases[k₂]).startTime ≤ t ∧
          t < (P.phases[k₂]).startTime + (P.phases[k₂]).duration) := by
    intro k₁ k₂ hk₁ hk₂ t hne h1a h1b ⟨h2a, h2b⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hmono k₁ k₂ hk₁ hk₂ hlt]
    · linarith [hmono k₂ k₁ hk₂ hk₁ hgt]
  have hsum_single : ∀ (f : SchedulePhase J → ℝ) (t : ℝ),
      (P.phases.map fun ph =>
        if ph.startTime ≤ t ∧ t < ph.startTime + ph.duration then f ph else 0).sum =
      (if h : ∃ k : Fin P.phases.length,
          (P.phases[k.1]).startTime ≤ t ∧
            t < (P.phases[k.1]).startTime + (P.phases[k.1]).duration
        then f (P.phases[h.choose.1]) else 0) := by
    intro f t
    have hlist : (P.phases.map fun ph =>
        if ph.startTime ≤ t ∧ t < ph.startTime + ph.duration then f ph else 0).sum =
        ∑ k : Fin P.phases.length,
          if (P.phases[k.1]).startTime ≤ t ∧
              t < (P.phases[k.1]).startTime + (P.phases[k.1]).duration
          then f (P.phases[k.1]) else 0 := by
      have hgen : ∀ (l : List (SchedulePhase J)) (g : SchedulePhase J → ℝ),
          (l.map g).sum = ∑ k : Fin l.length, g l[k.1] := by
        intro l g
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
            Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
      exact hgen P.phases _
    rw [hlist]
    split_ifs with h
    · set k₀ : Fin P.phases.length := h.choose
      have hk₀ := h.choose_spec
      rw [Finset.sum_eq_single k₀]
      · exact ite_eq_left ⟨hk₀.1, hk₀.2⟩
      · intro k _ hkne
        have hnot := hdisj k₀.1 k.1 k₀.2 k.2 t (fun heq => hkne (Fin.ext heq.symm)) hk₀.1 hk₀.2
        exact ite_eq_right hnot
      · intro hm
        exact absurd (Finset.mem_univ k₀) hm
    · push Not at h
      refine Finset.sum_eq_zero fun k _ => ?_
      have hnot : ¬ ((P.phases[k.1]).startTime ≤ t ∧
          t < (P.phases[k.1]).startTime + (P.phases[k.1]).duration) :=
        fun hc => not_lt.mpr (h k hc.1) hc.2
      simp [hnot]
  refine
    { rate := phasesRate P.phases
      completion := P.completion
      integrable := fun j T _ => by
        have hfun : phasesRate P.phases j = fun t =>
            (P.phases.map fun ph =>
              (Set.Ico ph.startTime (ph.startTime + ph.duration)).indicator
                (fun _ => ph.rate j) t).sum := by
          ext t
          exact phasesRate_eq_sum_indicator P.phases j t
        rw [hfun]
        have hlist_int : ∀ (l : List (SchedulePhase J)),
            IntervalIntegrable (fun t => (l.map fun ph =>
              (Set.Ico ph.startTime (ph.startTime + ph.duration)).indicator
                (fun _ => ph.rate j) t).sum) volume 0 T := by
          intro l
          induction l with
          | nil =>
            exact intervalIntegrable_const
          | cons ph rest ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (intervalIntegrable_indicator_const measurableSet_Ico _ 0 T).add ih
        exact hlist_int P.phases
      rate_nonneg := fun j t => by
        unfold phasesRate
        exact List.sum_nonneg fun x hx => by
          obtain ⟨ph, hph, rfl⟩ := List.mem_map.mp hx
          split_ifs
          · exact P.rate_nonneg ph hph j
          · exact le_rfl
      rate_le_cap := fun j t => by
        unfold phasesRate
        rw [hsum_single (fun ph => ph.rate j) t]
        split_ifs with h
        · exact P.rate_le_cap _ (List.getElem_mem h.choose.2) j
        · exact hcap
      sum_rate_le := fun t => by
        have hswap : ∑ j : J, phasesRate P.phases j t =
            (P.phases.map fun ph =>
              if ph.startTime ≤ t ∧ t < ph.startTime + ph.duration then
                ∑ j : J, ph.rate j else 0).sum := by
          unfold phasesRate
          have hgen : ∀ (l : List (SchedulePhase J)),
              ∑ j : J, (l.map fun ph =>
                if ph.startTime ≤ t ∧ t < ph.startTime + ph.duration then ph.rate j else 0).sum =
              (l.map fun ph =>
                if ph.startTime ≤ t ∧ t < ph.startTime + ph.duration then
                  ∑ j : J, ph.rate j else 0).sum := by
            intro l
            induction l with
            | nil => simp
            | cons ph rest ih =>
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
              congr 1
              split_ifs <;> simp
          exact hgen P.phases
        rw [hswap, hsum_single (fun ph => ∑ j : J, ph.rate j) t]
        split_ifs with h
        · exact P.sum_rate_le _ (List.getElem_mem h.choose.2)
        · exact htot
      completion_nonneg := P.completion_nonneg
      prec_completion := P.prec_completion
      rate_zero_of_lt_pred := fun k j t hkj htk => by
        unfold phasesRate
        rw [hsum_single (fun ph => ph.rate j) t]
        split_ifs with h
        · have hph := List.getElem_mem h.choose.2
          have hlt : (P.phases[h.choose.1]).startTime < P.completion k :=
            lt_of_le_of_lt h.choose_spec.1 htk
          exact P.prec_phase _ hph k j hkj hlt
        · rfl
      completed := fun j => by
        have hfun : phasesRate P.phases j = fun t =>
            (P.phases.map fun ph =>
              (Set.Ico ph.startTime (ph.startTime + ph.duration)).indicator
                (fun _ => ph.rate j) t).sum := by
          ext t
          exact phasesRate_eq_sum_indicator P.phases j t
        rw [hfun]
        have hint_sum : ∀ (l : List (SchedulePhase J)),
            (∀ ph ∈ l, 0 ≤ ph.startTime) →
            ∫ s in (0 : ℝ)..P.completion j,
              (l.map fun ph =>
                (Set.Ico ph.startTime (ph.startTime + ph.duration)).indicator
                  (fun _ => ph.rate j) s).sum =
            (l.map fun ph => ph.workBefore j (P.completion j)).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons ph rest ih =>
            simp only [List.map_cons, List.sum_cons]
            have h1 : IntervalIntegrable
                ((Set.Ico ph.startTime (ph.startTime + ph.duration)).indicator
                  (fun _ => ph.rate j)) volume 0 (P.completion j) :=
              intervalIntegrable_indicator_const measurableSet_Ico _ 0 (P.completion j)
            have h2 : IntervalIntegrable
                (fun s => (rest.map fun ph' =>
                  (Set.Ico ph'.startTime (ph'.startTime + ph'.duration)).indicator
                    (fun _ => ph'.rate j) s).sum) volume 0 (P.completion j) := by
              clear ih hl h1
              induction rest with
              | nil =>
                exact intervalIntegrable_const
              | cons q qs ihq =>
                simp only [List.map_cons, List.sum_cons]
                exact (intervalIntegrable_indicator_const measurableSet_Ico _ 0 _).add ihq
            rw [intervalIntegral.integral_add h1 h2,
              integral_indicator_Ico_const (hl ph (by simp)) (P.completion_nonneg j),
              ih fun q hq => hl q (by simp [hq])]
            rfl
        have hnn_all : ∀ ph ∈ P.phases, 0 ≤ ph.startTime := by
          intro ph hph
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hph
          exact hstart_nonneg k hk
        rw [hint_sum P.phases hnn_all]
        exact P.completed j }

theorem PiecewiseSchedule.toFeasibleSchedule_completion {J : Type*} [Fintype J]
    {I : SchedulingInstance J} {totalCap jobCap : ℝ}
    (hcap : 0 ≤ jobCap) (htot : 0 ≤ totalCap)
    (P : PiecewiseSchedule I totalCap jobCap) :
    (P.toFeasibleSchedule hcap htot).completion = P.completion := by
  unfold toFeasibleSchedule
  rfl

end Papers.arxiv_2309_12031
