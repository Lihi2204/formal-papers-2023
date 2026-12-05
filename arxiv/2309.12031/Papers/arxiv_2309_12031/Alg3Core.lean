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

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2309_12031.SingleMachine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repaired Algorithm 3 Core Implementation and `O(n²)` Running Time (Section 5)

Core `TimeM ℕ` implementation and `O(n²)` complexity analysis of the repaired single-machine
clairvoyant algorithm (`arXiv:2309.12031`, Section 5, lines 447–498):

* `popUntilMem`, `popUntilMem_spec`: monotone in-neighbor scanning charging `1` tick per pop.
* `kahnStep`, `kahnTopoSort`, `kahnTopoSort_time`, `kahnTopoSort_spec`: `O(n²)` topological sort.
* `Alg3State`, `Alg3ForestInv`, `computeForestWeightsAux`, `updateForestAux`: dynamic
  predecessor-forest maintenance in `O(n)` per iteration plus `O(n²)` amortized scan work.
* `alg3Step`, `alg3Loop`, `Alg3Output`, `listScheduleOrder`, `alg3InitState`, `alg3`:
  complete repaired Algorithm 3.
* `alg3_time_bound`: **Corollary 5.1 (Running time bound)**, `(alg3 I).time ≤ 10 * (n + 1)²`.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset Cslib.Algorithms.Lean

section Alg3Core

/-! ### Monotone in-neighbor scanning and Kahn topological sort -/

/-- Advance an in-neighbor list until finding a predecessor still in `U`, charging `1` tick per
popped element in `TimeM ℕ`. -/
def popUntilMem {n : ℕ} (U : Finset (Fin n)) :
    List (Fin n) → TimeM ℕ (Option (Fin n) × List (Fin n))
  | [] => pure (none, [])
  | u :: rest => do
    TimeM.tick 1
    if u ∈ U then pure (some u, rest)
    else popUntilMem U rest

theorem popUntilMem_spec {n : ℕ} (U : Finset (Fin n)) (L : List (Fin n)) :
    let r := popUntilMem U L
    r.time + r.ret.2.length = L.length ∧
    (∀ u, r.ret.1 = some u → u ∈ U ∧ u ∈ L) ∧
    (∀ u ∈ r.ret.2, u ∈ L) ∧
    (∀ u ∈ L, u ∈ U → r.ret.1 = some u ∨ u ∈ r.ret.2) ∧
    (r.ret.1 = none → ∀ u ∈ L, u ∉ U) := by
  induction L with
  | nil =>
    simp [popUntilMem]
  | cons a rest ih =>
    simp only [popUntilMem, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    by_cases ha : a ∈ U
    · simp only [ha, ↓reduceIte, TimeM.time_pure, TimeM.ret_pure, List.length_cons]
      refine ⟨by omega, fun u hu => ?_, fun u hu => List.mem_cons_of_mem a hu, fun u hu huU => ?_,
        fun h => by simp at h⟩
      · cases hu; exact ⟨ha, List.mem_cons_self⟩
      · rcases List.mem_cons.mp hu with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr hrest
    · simp only [ha, ↓reduceIte, List.length_cons]
      refine ⟨by omega, fun u hu => ?_, fun u hu => List.mem_cons_of_mem a (ih.2.2.1 u hu),
        fun u hu huU => ?_, fun h u hu => ?_⟩
      · exact ⟨(ih.2.1 u hu).1, List.mem_cons_of_mem a (ih.2.1 u hu).2⟩
      · rcases List.mem_cons.mp hu with rfl | hrest
        · exact absurd huU ha
        · exact ih.2.2.2.1 u hrest huU
      · rcases List.mem_cons.mp hu with rfl | hrest
        · exact ha
        · exact ih.2.2.2.2 h u hrest

/-- Compute a topological ordering of `(Fin n, I.prec)` via `n`-round Kahn's algorithm in
`O(n²)` operations (`TimeM ℕ`). -/
def kahnStep {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec]
    (rem : Finset (Fin n)) (inDeg : Fin n → ℕ) (acc : List (Fin n)) :
    ℕ → TimeM ℕ (List (Fin n))
  | 0 => pure acc.reverse
  | k + 1 => do
    TimeM.tick (2 * n)
    match (List.finRange n).find? fun v => decide (v ∈ rem ∧ inDeg v = 0) with
    | none => pure acc.reverse
    | some v =>
      let rem' := rem.erase v
      let inDeg' : Fin n → ℕ := fun w => if I.prec v w then inDeg w - 1 else inDeg w
      kahnStep I rem' inDeg' (v :: acc) k

/-- Full Kahn topological sort of `(Fin n, I.prec)` running in `≤ 3 * n²` ticks. -/
def kahnTopoSort {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    TimeM ℕ (List (Fin n)) := do
  TimeM.tick (n * n)
  let inDeg0 : Fin n → ℕ := fun v => (Finset.univ.filter fun u => I.prec u v).card
  kahnStep I Finset.univ inDeg0 [] n

theorem kahnTopoSort_time {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    (kahnTopoSort I).time ≤ 3 * n * n := by
  have hstep : ∀ (k : ℕ) (rem : Finset (Fin n)) (inDeg : Fin n → ℕ) (acc : List (Fin n)),
      (kahnStep I rem inDeg acc k).time ≤ k * (2 * n) := by
    intro k
    induction k with
    | zero => intro _ _ _; simp [kahnStep]
    | succ k ih =>
      intro rem inDeg acc
      simp only [kahnStep, TimeM.time_bind, TimeM.time_tick]
      have hmul : (k + 1) * (2 * n) = 2 * n + k * (2 * n) := by ring
      cases (List.finRange n).find? fun v => decide (v ∈ rem ∧ inDeg v = 0) with
      | none => simp only [TimeM.time_pure]; omega
      | some v =>
        dsimp only
        have h := ih (rem.erase v) (fun w => if I.prec v w then inDeg w - 1 else inDeg w) (v :: acc)
        omega
  simp only [kahnTopoSort, TimeM.time_bind, TimeM.time_tick]
  have h := hstep n Finset.univ (fun v => (Finset.univ.filter fun u => I.prec u v).card) []
  have hmul : 3 * n * n = n * n + n * (2 * n) := by ring
  omega

theorem kahnTopoSort_spec {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    let L := (kahnTopoSort I).ret
    L.Nodup ∧ L.length = n ∧ (∀ v : Fin n, v ∈ L) ∧
      ∀ a b (ha : a < L.length) (hb : b < L.length), I.prec L[a] L[b] → a < b := by
  have hstep : ∀ (k : ℕ) (rem : Finset (Fin n)) (inDeg : Fin n → ℕ) (acc : List (Fin n)),
      rem.card = k →
      I.IsUpwardClosed rem →
      (∀ v ∈ rem, inDeg v = (rem.filter fun u => I.prec u v).card) →
      acc.Nodup →
      (∀ v, v ∈ acc ↔ v ∉ rem) →
      (∀ a b (ha : a < acc.length) (hb : b < acc.length), I.prec acc[a] acc[b] → b < a) →
      let L := (kahnStep I rem inDeg acc k).ret
      L.Nodup ∧ L.length = n ∧ (∀ v : Fin n, v ∈ L) ∧
        ∀ a b (ha : a < L.length) (hb : b < L.length), I.prec L[a] L[b] → a < b := by
    intro k
    induction k with
    | zero =>
      intro rem _ acc hcard _ _ hnd hmem hord
      have hrem0 : rem = ∅ := Finset.card_eq_zero.mp hcard
      subst hrem0
      have hall : ∀ v : Fin n, v ∈ acc := fun v => (hmem v).mpr (Finset.notMem_empty v)
      have hlen : acc.length = n := by
        have hto : acc.toFinset = Finset.univ := by ext v; simp [hall v]
        rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_univ, Fintype.card_fin]
      simp only [kahnStep, TimeM.ret_pure]
      refine ⟨List.nodup_reverse.mpr hnd, by simp [hlen],
        fun v => List.mem_reverse.mpr (hall v), ?_⟩
      intro a b ha hb hprec
      rw [List.length_reverse] at ha hb
      rw [List.getElem_reverse, List.getElem_reverse] at hprec
      have hlt := hord (acc.length - 1 - a) (acc.length - 1 - b) (by omega) (by omega) hprec
      omega
    | succ k ih =>
      intro rem inDeg acc hcard hup hind hnd hmem hord
      have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v₀, hv₀F⟩ := I.available_nonempty hne
      have hv₀_rem : v₀ ∈ rem := (I.mem_available.mp hv₀F).1
      have hv₀_deg : inDeg v₀ = 0 := by
        rw [hind v₀ hv₀_rem, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun u hu => (I.mem_available.mp hv₀F).2 u hu
      have hfind_isSome :
          ((List.finRange n).find? fun v => decide (v ∈ rem ∧ inDeg v = 0)).isSome :=
        List.find?_isSome.mpr ⟨v₀, List.mem_finRange v₀, by simp [hv₀_rem, hv₀_deg]⟩
      obtain ⟨v, hvfind⟩ := Option.isSome_iff_exists.mp hfind_isSome
      have hvpred := List.find?_some hvfind
      simp only [decide_eq_true_eq] at hvpred
      obtain ⟨hv_rem, hv_deg⟩ := hvpred
      have hvF : v ∈ I.available rem := by
        refine I.mem_available.mpr ⟨hv_rem, fun u hu huv => ?_⟩
        rw [hind v hv_rem, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hv_deg
        exact hv_deg hu huv
      simp only [kahnStep, TimeM.ret_bind, hvfind]
      refine ih (rem.erase v) (fun w => if I.prec v w then inDeg w - 1 else inDeg w) (v :: acc)
        (by rw [Finset.card_erase_of_mem hv_rem, hcard]; omega)
        (I.isUpwardClosed_erase hup hvF)
        (fun w hw => ?_)
        (List.nodup_cons.mpr ⟨fun hv_in => (hmem v).mp hv_in hv_rem, hnd⟩)
        (fun w => by
          simp only [List.mem_cons, Finset.mem_erase, not_and_or, not_not, hmem w])
        (fun a b ha hb hprec => ?_)
      · have hw_rem : w ∈ rem := Finset.mem_of_mem_erase hw
        rw [hind w hw_rem]
        by_cases hvw : I.prec v w
        · simp only [hvw, ↓reduceIte]
          have hfilt : (rem.erase v).filter (fun u => I.prec u w) =
              (rem.filter fun u => I.prec u w).erase v := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_erase]
            tauto
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv_rem, hvw⟩)]
        · simp only [hvw, ↓reduceIte]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hu, huw⟩; exact ⟨⟨fun huv => hvw (huv ▸ huw), hu⟩, huw⟩
          · rintro ⟨⟨_, hu⟩, huw⟩; exact ⟨hu, huw⟩
      · cases a with
        | zero =>
          cases b with
          | zero => exact absurd hprec (I.prec_irrefl v)
          | succ b' =>
            exfalso
            have hb' : b' < acc.length := Nat.lt_of_succ_lt_succ hb
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hprec
            have hb_not : acc[b']'hb' ∉ rem := (hmem _).mp (List.getElem_mem hb')
            exact hb_not ((I.isUpwardClosed_iff.mp hup) hv_rem hprec)
        | succ a' =>
          cases b with
          | zero => exact Nat.zero_lt_succ a'
          | succ b' =>
            simp only [List.getElem_cons_succ] at hprec
            exact Nat.succ_lt_succ (hord a' b' (Nat.lt_of_succ_lt_succ ha)
              (Nat.lt_of_succ_lt_succ hb) hprec)
  simp only [kahnTopoSort, TimeM.ret_bind]
  exact hstep n Finset.univ (fun v => (Finset.univ.filter fun u => I.prec u v).card) []
    (by simp) I.isUpwardClosed_univ (fun _ _ => rfl) List.nodup_nil (fun _ => by simp)
    (fun _ _ ha => by simp at ha)

/-! ### Dynamic predecessor-forest state, weight pass, and update pass -/

/-- Dynamic predecessor-forest state maintained by repaired Algorithm 3. -/
structure Alg3State (n : ℕ) where
  /-- Current unfinished job set `U`. -/
  U : Finset (Fin n)
  /-- Current clock time `t`. -/
  t : ℝ
  /-- Current total weight `W = w(U)`. -/
  W : ℝ
  /-- Current elapsed processing time `Y_j` for each job. -/
  Y : Fin n → ℝ
  /-- Virtual completion time `C'_j` recorded when job `j` completes. -/
  virtComp : Fin n → ℝ
  /-- Emitted completion order (stored in reverse during the loop). -/
  revOrder : List (Fin n)
  /-- Number of unfinished predecessors in `U` of each job. -/
  inDeg : Fin n → ℕ
  /-- Unscanned incoming predecessors for monotone amortized scan. -/
  inList : Fin n → List (Fin n)
  /-- Current parent pointer in the unfinished forest (`none` iff available). -/
  par : Fin n → Option (Fin n)

/-- State invariant for the dynamic predecessor forest in repaired Algorithm 3. -/
structure Alg3ForestInv {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec]
    (st : Alg3State n) : Prop where
  /-- `U` is upward-closed. -/
  upward : I.IsUpwardClosed st.U
  /-- `W = w(U)`. -/
  W_eq : st.W = I.subsetWeight st.U
  /-- `0 ≤ t`. -/
  t_nonneg : 0 ≤ st.t
  /-- Remaining processing time `p_j - Y_j` is nonnegative for every `j ∈ U`. -/
  Y_le : ∀ j ∈ st.U, st.Y j ≤ I.p j
  /-- `0 ≤ Y j` for all `j ∈ U`. -/
  Y_nonneg : ∀ j ∈ st.U, 0 ≤ st.Y j
  /-- `inDeg v` equals the number of unfinished predecessors of `v`. -/
  inDeg_eq : ∀ v ∈ st.U, st.inDeg v = (st.U.filter fun u => I.prec u v).card
  /-- `par v = none` iff `inDeg v = 0` (i.e., `v` is available). -/
  par_none_iff : ∀ v ∈ st.U, st.par v = none ↔ st.inDeg v = 0
  /-- Every parent pointer points to an unfinished predecessor. -/
  par_some : ∀ v ∈ st.U, ∀ u, st.par v = some u → u ∈ st.U ∧ I.prec u v
  /-- Every element in `inList v` is a predecessor of `v`. -/
  inList_prec : ∀ v ∈ st.U, ∀ u ∈ st.inList v, I.prec u v
  /-- Every unfinished predecessor of `v` is either `par v` or still in `inList v`. -/
  inList_cover : ∀ v ∈ st.U, ∀ u ∈ st.U, I.prec u v → st.par v = some u ∨ u ∈ st.inList v
  /-- `revOrder` contains no duplicates. -/
  revOrder_nodup : st.revOrder.Nodup
  /-- Membership characterization of `revOrder`. -/
  revOrder_mem : ∀ v, v ∈ st.revOrder ↔ v ∉ st.U
  /-- Precedence edges respect reverse order in `revOrder`. -/
  revOrder_prec : ∀ a b (ha : a < st.revOrder.length) (hb : b < st.revOrder.length),
    I.prec st.revOrder[a] st.revOrder[b] → b < a
  /-- Total work done across all jobs up to time `t` is bounded by `t`. -/
  total_work_le_t :
    (∑ j ∈ Finset.univ \ st.U, I.p j) + (∑ j ∈ st.U, st.Y j) ≤ st.t
  /-- For every finished job at position `k` of `revOrder`, the suffix processing sum is bounded by
  its virtual completion time. -/
  prefix_p_le_virtComp : ∀ k (hk : k < st.revOrder.length),
    ((st.revOrder.drop k).map I.p).sum ≤ st.virtComp st.revOrder[k]

/-- Forward pass over topological order `topo` computing `root : Fin n → Fin n` and
`rootW : Fin n → ℝ` in `n` ticks (`O(n)` per iteration). -/
def computeForestWeightsAux {n : ℕ} (I : SchedulingInstance (Fin n)) (U : Finset (Fin n))
    (par : Fin n → Option (Fin n)) :
    List (Fin n) → (Fin n → Fin n) → (Fin n → ℝ) → TimeM ℕ ((Fin n → Fin n) × (Fin n → ℝ))
  | [], root, rootW => pure (root, rootW)
  | v :: rest, root, rootW => do
    TimeM.tick 1
    if v ∈ U then
      let r := match par v with
        | none => v
        | some u => root u
      let root' := Function.update root v r
      let rootW' := Function.update rootW r (rootW r + I.w v)
      computeForestWeightsAux I U par rest root' rootW'
    else
      computeForestWeightsAux I U par rest root rootW

theorem computeForestWeightsAux_time {n : ℕ} (I : SchedulingInstance (Fin n)) (U : Finset (Fin n))
    (par : Fin n → Option (Fin n)) (L : List (Fin n)) (root : Fin n → Fin n) (rootW : Fin n → ℝ) :
    (computeForestWeightsAux I U par L root rootW).time = L.length := by
  induction L generalizing root rootW with
  | nil => simp [computeForestWeightsAux]
  | cons v rest ih =>
    simp only [computeForestWeightsAux, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> rw [ih] <;> omega

/-- Correctness of the `O(n)` topological-order forest weight pass: produces a valid
`IsPredecessorPartition` `T(i) = {v ∈ U | root v = i}` with `rootW i = w(T(i))` for `i ∈ F(U)`. -/
theorem computeForestWeightsAux_spec {n : ℕ} (I : SchedulingInstance (Fin n))
    {U : Finset (Fin n)} {par : Fin n → Option (Fin n)}
    (hpar_none : ∀ v ∈ U, par v = none ↔ v ∈ I.available U)
    (hpar_some : ∀ v ∈ U, ∀ u, par v = some u → u ∈ U ∧ I.prec u v)
    (topo : List (Fin n)) (hnd : topo.Nodup) (hall : ∀ v : Fin n, v ∈ topo)
    (htopo : ∀ a b (ha : a < topo.length) (hb : b < topo.length),
      I.prec topo[a] topo[b] → a < b) :
    let res := (computeForestWeightsAux I U par topo id (fun _ => 0)).ret
    let T : Fin n → Finset (Fin n) := fun i => U.filter fun v => res.1 v = i
    IsPredecessorPartition I U T ∧ ∀ i ∈ I.available U, res.2 i = I.subsetWeight (T i) := by
  have hinv : ∀ (rest done : List (Fin n)) (root : Fin n → Fin n) (rootW : Fin n → ℝ),
      done ++ rest = topo →
      (∀ v ∈ done, v ∈ U → root v ∈ I.available U ∧ I.Reachable (root v) v) →
      (∀ i ∈ I.available U,
        rootW i = ∑ v ∈ U.filter (fun x => x ∈ done ∧ root x = i), I.w v) →
      let res := (computeForestWeightsAux I U par rest root rootW).ret
      (∀ v ∈ done, res.1 v = root v) ∧
      (∀ v ∈ U, res.1 v ∈ I.available U ∧ I.Reachable (res.1 v) v) ∧
      (∀ i ∈ I.available U, res.2 i = ∑ v ∈ U.filter (fun x => res.1 x = i), I.w v) := by
    intro rest
    induction rest with
    | nil =>
      intro done root rootW hcat hroot hW
      rw [List.append_nil] at hcat
      have hdone_all : ∀ v : Fin n, v ∈ done := fun v => hcat ▸ hall v
      dsimp only [computeForestWeightsAux]
      rw [TimeM.ret_pure]
      dsimp only
      refine ⟨fun _ _ => rfl, fun v hvU => hroot v (hdone_all v) hvU, fun i hiF => ?_⟩
      rw [hW i hiF]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x
      simp [hdone_all x]
    | cons v rest ih =>
      intro done root rootW hcat hroot hW
      have hv_not_done : v ∉ done := by
        have hnd' := hnd
        rw [← hcat, List.nodup_append] at hnd'
        intro hv
        exact hnd'.2.2 v hv v List.mem_cons_self rfl
      have hcat' : (done ++ [v]) ++ rest = topo := by simpa [List.append_assoc] using hcat
      simp only [computeForestWeightsAux, TimeM.ret_bind]
      by_cases hvU : v ∈ U
      · simp only [hvU, ↓reduceIte]
        set r : Fin n := match par v with | none => v | some u => root u
        have hr_spec : r ∈ I.available U ∧ I.Reachable r v := by
          cases hpv : par v with
          | none =>
            have hvF : v ∈ I.available U := (hpar_none v hvU).mp hpv
            simpa [r, hpv] using ⟨hvF, I.reachable_refl v⟩
          | some u =>
            obtain ⟨huU, huv⟩ := hpar_some v hvU u hpv
            have hu_done : u ∈ done := by
              obtain ⟨au, hau, hget_u⟩ := List.getElem_of_mem (hall u)
              have hv_idx : done.length < topo.length := by
                rw [← hcat, List.length_append, List.length_cons]; omega
              have hget_v : topo[done.length] = v := by
                simp only [← hcat, List.getElem_append_right (le_refl done.length),
                  Nat.sub_self, List.getElem_cons_zero]
              have hlt : au < done.length :=
                htopo au done.length hau hv_idx (by rwa [hget_u, hget_v])
              have hget_done : done[au] = u := by
                have := congrArg (fun l => l[au]?) hcat
                simp only [List.getElem?_append_left hlt, List.getElem?_eq_getElem hau,
                  List.getElem?_eq_getElem (by omega : au < done.length)] at this
                exact Option.some.inj (this.trans (congrArg some hget_u))
              exact hget_done ▸ List.getElem_mem (by omega)
            obtain ⟨hruF, hru_reach⟩ := hroot u hu_done huU
            simpa [r, hpv] using ⟨hruF, I.reachable_trans hru_reach (I.reachable_of_prec huv)⟩
        set root' := Function.update root v r
        set rootW' := Function.update rootW r (rootW r + I.w v)
        have hroot' : ∀ x ∈ done ++ [v], x ∈ U →
            root' x ∈ I.available U ∧ I.Reachable (root' x) x := by
          intro x hx hxU
          rcases List.mem_append.mp hx with hxd | hxv
          · have hne : x ≠ v := fun h => hv_not_done (h ▸ hxd)
            simp only [root', Function.update_of_ne hne]
            exact hroot x hxd hxU
          · rw [List.mem_singleton.mp hxv]
            simp only [root', Function.update_self]
            exact hr_spec
        have hW' : ∀ i ∈ I.available U,
            rootW' i = ∑ x ∈ U.filter (fun x => x ∈ done ++ [v] ∧ root' x = i), I.w x := by
          intro i hiF
          by_cases hir : i = r
          · rw [hir]
            have hrF : r ∈ I.available U := hir ▸ hiF
            simp only [rootW', Function.update_self, hW r hrF]
            have hset : U.filter (fun x => x ∈ done ++ [v] ∧ root' x = r) =
                insert v (U.filter fun x => x ∈ done ∧ root x = r) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_insert, List.mem_append, List.mem_singleton]
              by_cases hxv : x = v
              · subst hxv
                simp [hvU, root', hv_not_done]
              · simp [hxv, root']
            rw [hset, Finset.sum_insert (by simp [hv_not_done]), add_comm]
          · simp only [rootW', Function.update_of_ne hir, hW i hiF]
            congr 1
            ext x
            simp only [Finset.mem_filter, List.mem_append, List.mem_singleton]
            by_cases hxv : x = v
            · subst hxv
              simp [root', hv_not_done, Ne.symm hir]
            · simp [hxv, root']
        have hsub := ih (done ++ [v]) root' rootW' hcat' hroot' hW'
        refine ⟨fun x hx => ?_, hsub.2.1, hsub.2.2⟩
        have hne : x ≠ v := fun h => hv_not_done (h ▸ hx)
        rw [hsub.1 x (List.mem_append_left _ hx)]
        simp [root', hne]
      · simp only [hvU, ↓reduceIte]
        have hroot' : ∀ x ∈ done ++ [v], x ∈ U →
            root x ∈ I.available U ∧ I.Reachable (root x) x := by
          intro x hx hxU
          rcases List.mem_append.mp hx with hxd | hxv
          · exact hroot x hxd hxU
          · exact absurd (List.mem_singleton.mp hxv ▸ hxU) hvU
        have hW' : ∀ i ∈ I.available U,
            rootW i = ∑ x ∈ U.filter (fun x => x ∈ done ++ [v] ∧ root x = i), I.w x := by
          intro i hiF
          rw [hW i hiF]
          congr 1
          ext x
          simp only [Finset.mem_filter, List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨hxU, hxd, hrx⟩; exact ⟨hxU, Or.inl hxd, hrx⟩
          · rintro ⟨hxU, hxd | rfl, hrx⟩
            · exact ⟨hxU, hxd, hrx⟩
            · exact absurd hxU hvU
        have hsub := ih (done ++ [v]) root rootW hcat' hroot' hW'
        exact ⟨fun x hx => hsub.1 x (List.mem_append_left _ hx), hsub.2.1, hsub.2.2⟩
  have hmain := hinv topo [] id (fun _ => 0) rfl (by simp) (by simp)
  set res := (computeForestWeightsAux I U par topo id (fun _ => 0)).ret
  refine ⟨?_, fun i hiF => by rw [I.subsetWeight_eq_sum]; exact hmain.2.2 i hiF⟩
  refine
    { subset_U := fun _ _ => Finset.filter_subset _ _
      reachable := fun i _ j hj => by
        have hjf := Finset.mem_filter.mp hj
        exact hjf.2 ▸ (hmain.2.1 j hjf.1).2
      pairwiseDisjoint := fun i₁ _ i₂ _ hne => Finset.disjoint_left.mpr fun j h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      biUnion_eq := ?_ }
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hjU, _⟩; exact hjU
  · intro hjU; exact ⟨res.1 j, (hmain.2.1 j hjU).1, hjU, rfl⟩

/-- Update the dynamic predecessor forest when available job `j` completes, scanning `v ∈ Fin n`
and advancing `inList v` only when `par v = some j`. -/
def updateForestAux {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec]
    (U' : Finset (Fin n)) (j : Fin n) :
    List (Fin n) → (Fin n → ℕ) → (Fin n → List (Fin n)) → (Fin n → Option (Fin n)) →
      TimeM ℕ ((Fin n → ℕ) × (Fin n → List (Fin n)) × (Fin n → Option (Fin n)))
  | [], inDeg, inList, par => pure (inDeg, inList, par)
  | v :: rest, inDeg, inList, par => do
    TimeM.tick 1
    if v ∈ U' ∧ I.prec j v then
      let d := inDeg v - 1
      let inDeg' := Function.update inDeg v d
      if d = 0 then
        let par' := Function.update par v none
        updateForestAux I U' j rest inDeg' inList par'
      else if par v = some j then
        let popped ← popUntilMem U' (inList v)
        let inList' := Function.update inList v popped.2
        let par' := Function.update par v popped.1
        updateForestAux I U' j rest inDeg' inList' par'
      else
        updateForestAux I U' j rest inDeg' inList par
    else
      updateForestAux I U' j rest inDeg inList par

/-- Potential accounting for `updateForestAux`:
`time + ∑ (inList' v).length ≤ L.length + ∑ (inList v).length`. -/
theorem updateForestAux_time_potential {n : ℕ} (I : SchedulingInstance (Fin n))
    [DecidableRel I.prec]
    (U' : Finset (Fin n)) (j : Fin n) (L : List (Fin n)) (hnd : L.Nodup)
    (inDeg : Fin n → ℕ) (inList : Fin n → List (Fin n)) (par : Fin n → Option (Fin n)) :
    let res := updateForestAux I U' j L inDeg inList par
    res.time + ∑ v : Fin n, (res.ret.2.1 v).length ≤ L.length + ∑ v : Fin n, (inList v).length := by
  induction L generalizing inDeg inList par with
  | nil => simp [updateForestAux]
  | cons v rest ih =>
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    simp only [updateForestAux, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick, List.length_cons]
    by_cases hv : v ∈ U' ∧ I.prec j v
    · simp only [hv, and_self, ↓reduceIte]
      by_cases hd0 : inDeg v - 1 = 0
      · simp only [hd0, ↓reduceIte]
        have hsub := ih hnd_rest (Function.update inDeg v 0) inList
          (Function.update par v none)
        omega
      · simp only [hd0, ↓reduceIte]
        by_cases hpar : par v = some j
        · simp only [hpar, ↓reduceIte, TimeM.time_bind, TimeM.ret_bind]
          have hpop := (popUntilMem_spec U' (inList v)).1
          have hsub := ih hnd_rest (Function.update inDeg v (inDeg v - 1))
            (Function.update inList v (popUntilMem U' (inList v)).ret.2)
            (Function.update par v (popUntilMem U' (inList v)).ret.1)
          have hsum_upd :
              ∑ x : Fin n, ((Function.update inList v (popUntilMem U' (inList v)).ret.2) x).length +
                (popUntilMem U' (inList v)).time =
              ∑ x : Fin n, (inList x).length := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
              ← Finset.add_sum_erase Finset.univ (fun x => (inList x).length) (Finset.mem_univ v)]
            simp only [Function.update_self]
            have hrest_eq : ∑ x ∈ Finset.univ.erase v,
                ((Function.update inList v (popUntilMem U' (inList v)).ret.2) x).length =
                ∑ x ∈ Finset.univ.erase v, (inList x).length :=
              Finset.sum_congr rfl fun x hx => by
                simp [Function.update_of_ne (Finset.mem_erase.mp hx).1]
            rw [hrest_eq]
            omega
          omega
        · simp only [hpar, ↓reduceIte]
          have hsub := ih hnd_rest (Function.update inDeg v (inDeg v - 1)) inList par
          omega
    · simp only [hv, ↓reduceIte]
      have hsub := ih hnd_rest inDeg inList par
      omega

theorem updateForestAux_pointwise {n : ℕ} (I : SchedulingInstance (Fin n))
    [DecidableRel I.prec] (U' : Finset (Fin n)) (j : Fin n) (L : List (Fin n)) (hnd : L.Nodup)
    (inDeg : Fin n → ℕ) (inList : Fin n → List (Fin n)) (par : Fin n → Option (Fin n))
    (v : Fin n) :
    let res := (updateForestAux I U' j L inDeg inList par).ret
    if v ∈ L ∧ v ∈ U' ∧ I.prec j v then
      res.1 v = inDeg v - 1 ∧
      (if inDeg v - 1 = 0 then res.2.1 v = inList v ∧ res.2.2 v = none
       else if par v = some j then
         res.2.1 v = (popUntilMem U' (inList v)).ret.2 ∧
         res.2.2 v = (popUntilMem U' (inList v)).ret.1
       else res.2.1 v = inList v ∧ res.2.2 v = par v)
    else
      res.1 v = inDeg v ∧ res.2.1 v = inList v ∧ res.2.2 v = par v := by
  induction L generalizing inDeg inList par with
  | nil => simp [updateForestAux]
  | cons x rest ih =>
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hx_not_rest : x ∉ rest := (List.nodup_cons.mp hnd).1
    dsimp only
    simp only [updateForestAux, TimeM.ret_bind]
    by_cases hvx : v = x
    · subst hvx
      by_cases hx : v ∈ U' ∧ I.prec j v
      · simp only [hx, and_self, ↓reduceIte, List.mem_cons, true_or]
        by_cases hd0 : inDeg v - 1 = 0
        · simp only [hd0, ↓reduceIte]
          have hsub := ih hnd_rest (Function.update inDeg v 0) inList
            (Function.update par v none)
          simp only [hx_not_rest, false_and, ↓reduceIte, Function.update_self] at hsub
          exact hsub
        · simp only [hd0, ↓reduceIte]
          by_cases hpar : par v = some j
          · simp only [hpar, ↓reduceIte, TimeM.ret_bind]
            have hsub := ih hnd_rest (Function.update inDeg v (inDeg v - 1))
              (Function.update inList v (popUntilMem U' (inList v)).ret.2)
              (Function.update par v (popUntilMem U' (inList v)).ret.1)
            simp only [hx_not_rest, false_and, ↓reduceIte, Function.update_self] at hsub
            exact hsub
          · simp only [hpar, ↓reduceIte]
            have hsub := ih hnd_rest (Function.update inDeg v (inDeg v - 1)) inList par
            simp only [hx_not_rest, false_and, ↓reduceIte, Function.update_self] at hsub
            exact hsub
      · simp only [hx, ↓reduceIte, and_false]
        have hsub := ih hnd_rest inDeg inList par
        simp only [hx_not_rest, false_and, ↓reduceIte] at hsub
        exact hsub
    · have hmem : v ∈ x :: rest ↔ v ∈ rest := by simp [hvx]
      by_cases hx : x ∈ U' ∧ I.prec j x
      · simp only [hx, and_self, ↓reduceIte]
        by_cases hd0 : inDeg x - 1 = 0
        · simp only [hd0, ↓reduceIte]
          have hsub := ih hnd_rest (Function.update inDeg x 0) inList
            (Function.update par x none)
          simp only [Function.update_of_ne hvx] at hsub
          simpa only [hmem] using hsub
        · simp only [hd0, ↓reduceIte]
          by_cases hpar : par x = some j
          · simp only [hpar, ↓reduceIte, TimeM.ret_bind]
            have hsub := ih hnd_rest (Function.update inDeg x (inDeg x - 1))
              (Function.update inList x (popUntilMem U' (inList x)).ret.2)
              (Function.update par x (popUntilMem U' (inList x)).ret.1)
            simp only [Function.update_of_ne hvx] at hsub
            simpa only [hmem] using hsub
          · simp only [hpar, ↓reduceIte]
            have hsub := ih hnd_rest (Function.update inDeg x (inDeg x - 1)) inList par
            simp only [Function.update_of_ne hvx] at hsub
            simpa only [hmem] using hsub
      · simp only [hx, ↓reduceIte]
        have hsub := ih hnd_rest inDeg inList par
        simpa only [hmem] using hsub

/-! ### Repaired Algorithm 3 definition and `O(n²)` running time -/

/-- One iteration of the repaired Algorithm 3 `while` loop (`main.tex:457–467`) with dynamic
predecessor-forest maintenance, running in `TimeM ℕ`. -/
@[expose] noncomputable def alg3Step {n : ℕ} (I : SchedulingInstance (Fin n))
    [DecidableRel I.prec]
    (topo : List (Fin n)) (st : Alg3State n) : TimeM ℕ (Alg3State n) := do
  let fw ← computeForestWeightsAux I st.U st.par topo id (fun _ => 0)
  TimeM.tick (3 * n)
  let rootW := fw.2
  if hne : st.U.Nonempty then
    let r : Fin n → ℝ :=
      if 0 < st.W then
        fun i => if i ∈ I.available st.U then rootW i / st.W else 0
      else if hF : (I.available st.U).Nonempty then
        fun i => if i = hF.choose then 1 else 0
      else fun _ => 0
    let jΔ : Fin n × ℝ :=
      if hpos : ∃ i ∈ I.available st.U, 0 < r i then
        nextEvent I st.U (fun i => I.p i - st.Y i) r hpos
      else
        ((I.available_nonempty hne).choose, 0)
    let j := jΔ.1
    let Δ := max 0 jΔ.2
    let U' := st.U.erase j
    let Y' : Fin n → ℝ := fun i => if i ∈ I.available st.U then st.Y i + r i * Δ else st.Y i
    let t' := st.t + Δ
    let W' := st.W - I.w j
    let virtComp' := Function.update st.virtComp j t'
    let upd ← updateForestAux I U' j (List.finRange n) st.inDeg st.inList st.par
    pure
      { U := U'
        t := t'
        W := W'
        Y := Y'
        virtComp := virtComp'
        revOrder := j :: st.revOrder
        inDeg := upd.1
        inList := upd.2.1
        par := upd.2.2 }
  else
    pure st

/-- `k`-iteration loop of repaired Algorithm 3. -/
@[expose] noncomputable def alg3Loop {n : ℕ} (I : SchedulingInstance (Fin n))
    [DecidableRel I.prec]
    (topo : List (Fin n)) : ℕ → Alg3State n → TimeM ℕ (Alg3State n)
  | 0, st => pure st
  | k + 1, st => do
    let st' ← alg3Step I topo st
    alg3Loop I topo k st'

/-- Output of repaired **Algorithm 3**: the completion order `order`, virtual completion times `C'`,
and non-preemptive list-schedule completion times `C`. -/
structure Alg3Output (n : ℕ) where
  /-- Non-preemptive job order (sorted by virtual completion times `C'`). -/
  order : List (Fin n)
  /-- Virtual completion times `C'_j` computed by the `while` loop. -/
  virtualCompletion : Fin n → ℝ
  /-- Actual non-preemptive list-schedule completion times `C_j`. -/
  completion : Fin n → ℝ

/-- Compute non-preemptive list-schedule completion times along `order` in `n` ticks (`O(n)`). -/
@[expose] def listScheduleOrder {n : ℕ} (p : Fin n → ℝ) :
    List (Fin n) → ℝ → (Fin n → ℝ) → TimeM ℕ (Fin n → ℝ)
  | [], _, C => pure C
  | j :: rest, t, C => do
    TimeM.tick 1
    let t' := t + p j
    listScheduleOrder p rest t' (Function.update C j t')

theorem listScheduleOrder_nil {n : ℕ} (p : Fin n → ℝ) (t : ℝ) (C : Fin n → ℝ) :
    listScheduleOrder p [] t C = pure C := rfl

theorem listScheduleOrder_cons {n : ℕ} (p : Fin n → ℝ) (j : Fin n) (rest : List (Fin n))
    (t : ℝ) (C : Fin n → ℝ) :
    listScheduleOrder p (j :: rest) t C =
      (TimeM.tick 1 >>= fun _ =>
        listScheduleOrder p rest (t + p j) (Function.update C j (t + p j))) :=
  rfl

theorem alg3Step_ret_of_nonempty {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec]
    (topo : List (Fin n)) (st : Alg3State n) (hne : st.U.Nonempty) :
    (alg3Step I topo st).ret =
      let rootW := (computeForestWeightsAux I st.U st.par topo id (fun _ => 0)).ret.2
      let r : Fin n → ℝ :=
        if 0 < st.W then
          fun i => if i ∈ I.available st.U then rootW i / st.W else 0
        else if hF : (I.available st.U).Nonempty then
          fun i => if i = hF.choose then 1 else 0
        else fun _ => 0
      let jΔ : Fin n × ℝ :=
        if hpos : ∃ i ∈ I.available st.U, 0 < r i then
          nextEvent I st.U (fun i => I.p i - st.Y i) r hpos
        else
          ((I.available_nonempty hne).choose, 0)
      let j := jΔ.1
      let Δ := max 0 jΔ.2
      let U' := st.U.erase j
      let Y' : Fin n → ℝ := fun i => if i ∈ I.available st.U then st.Y i + r i * Δ else st.Y i
      let t' := st.t + Δ
      let W' := st.W - I.w j
      let virtComp' := Function.update st.virtComp j t'
      let upd := (updateForestAux I U' j (List.finRange n) st.inDeg st.inList st.par).ret
      { U := U'
        t := t'
        W := W'
        Y := Y'
        virtComp := virtComp'
        revOrder := j :: st.revOrder
        inDeg := upd.1
        inList := upd.2.1
        par := upd.2.2 } := by
  classical
  dsimp only [alg3Step]
  simp only [hne, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure]

/-- Initial state of repaired Algorithm 3 before the `while` loop. -/
@[expose] def alg3InitState {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    Alg3State n where
  U := Finset.univ
  t := 0
  W := I.subsetWeight Finset.univ
  Y := fun _ => 0
  virtComp := fun _ => 0
  revOrder := []
  inDeg := fun v => ((List.finRange n).filter fun u => decide (I.prec u v)).length
  inList := fun v => ((List.finRange n).filter fun u => decide (I.prec u v)).tail
  par := fun v => ((List.finRange n).filter fun u => decide (I.prec u v)).head?

theorem alg3InitState_U {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    (alg3InitState I).U = Finset.univ := rfl

theorem alg3InitState_t {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    (alg3InitState I).t = 0 := rfl

theorem alg3InitState_W {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    (alg3InitState I).W = I.subsetWeight Finset.univ := rfl

theorem alg3InitState_Y {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    (alg3InitState I).Y = fun _ => 0 := rfl

theorem alg3InitState_virtComp {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    (alg3InitState I).virtComp = fun _ => 0 := rfl

theorem alg3InitState_revOrder {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    (alg3InitState I).revOrder = [] := rfl

theorem alg3InitState_inDeg {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec]
    (v : Fin n) :
    (alg3InitState I).inDeg v =
      ((List.finRange n).filter fun u => decide (I.prec u v)).length := rfl

theorem alg3InitState_inList {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec]
    (v : Fin n) :
    (alg3InitState I).inList v =
      ((List.finRange n).filter fun u => decide (I.prec u v)).tail := rfl

theorem alg3InitState_par {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec]
    (v : Fin n) :
    (alg3InitState I).par v =
      ((List.finRange n).filter fun u => decide (I.prec u v)).head? := rfl

theorem alg3Loop_zero {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec]
    (topo : List (Fin n)) (st : Alg3State n) :
    alg3Loop I topo 0 st = pure st := rfl

theorem alg3Loop_succ {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec]
    (topo : List (Fin n)) (k : ℕ) (st : Alg3State n) :
    alg3Loop I topo (k + 1) st = (alg3Step I topo st >>= fun st' => alg3Loop I topo k st') := rfl

/-- **Repaired Algorithm 3** (`alg3`, `arXiv:2309.12031`, Section 5):
Precomputes a topological order (`O(n²)`), maintains a dynamic unfinished predecessor forest
(`O(n²)` total across all `n` iterations), simulates the virtual weighted round-robin schedule,
and performs list scheduling in order of virtual completion times `C'_j` (`O(n)`). -/
@[expose] noncomputable def alg3 {n : ℕ} (I : SchedulingInstance (Fin n))
    [DecidableRel I.prec] :
    TimeM ℕ (Alg3Output n) := do
  let topo ← kahnTopoSort I
  TimeM.tick (n * n)
  let finalState ← alg3Loop I topo n (alg3InitState I)
  let ord := finalState.revOrder.reverse
  let comp ← listScheduleOrder I.p ord 0 (fun _ => 0)
  pure ⟨ord, finalState.virtComp, comp⟩

theorem alg3_ret {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    (alg3 I).ret =
      let finalState := (alg3Loop I (kahnTopoSort I).ret n (alg3InitState I)).ret
      let ord := finalState.revOrder.reverse
      ⟨ord, finalState.virtComp, (listScheduleOrder I.p ord 0 (fun _ => 0)).ret⟩ := by
  dsimp only [alg3]
  simp only [TimeM.ret_bind, TimeM.ret_pure]

/-- **Corollary 5.1 (Running time bound)** (`arXiv:2309.12031`, Section 5, line 489):
Repaired Algorithm 3 executes in `O(n²)` elementary operations (`≤ 10 * (n + 1)²` ticks). -/
theorem alg3_time_bound {n : ℕ} (I : SchedulingInstance (Fin n)) [DecidableRel I.prec] :
    (alg3 I).time ≤ 10 * (n + 1) ^ 2 := by
  have hlist_time : ∀ (L : List (Fin n)) (t : ℝ) (C : Fin n → ℝ),
      (listScheduleOrder I.p L t C).time = L.length := by
    intro L
    induction L with
    | nil => intro _ _; simp [listScheduleOrder]
    | cons j rest ih =>
      intro t C
      simp only [listScheduleOrder, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      rw [ih]; omega
  have hstep_pot : ∀ (topo : List (Fin n)) (st : Alg3State n),
      topo.length = n →
      let res := alg3Step I topo st
      res.time + ∑ v : Fin n, (res.ret.inList v).length ≤
        5 * n + ∑ v : Fin n, (st.inList v).length ∧
      res.ret.revOrder.length ≤ st.revOrder.length + 1 := by
    intro topo st hlen
    dsimp only
    simp only [alg3Step, TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    rw [computeForestWeightsAux_time, hlen]
    by_cases hne : st.U.Nonempty
    · simp only [hne, ↓reduceDIte, TimeM.time_bind, TimeM.ret_bind, TimeM.time_pure, TimeM.ret_pure,
        List.length_cons]
      let rootW := (computeForestWeightsAux I st.U st.par topo id (fun _ => 0)).ret.2
      let r : Fin n → ℝ :=
        if 0 < st.W then fun i => if i ∈ I.available st.U then rootW i / st.W else 0
        else if hF : (I.available st.U).Nonempty then fun i => if i = hF.choose then 1 else 0
        else fun _ => 0
      let jΔ : Fin n × ℝ :=
        if hpos : ∃ i ∈ I.available st.U, 0 < r i then
          nextEvent I st.U (fun i => I.p i - st.Y i) r hpos
        else ((I.available_nonempty hne).choose, 0)
      have hupd := updateForestAux_time_potential I (st.U.erase jΔ.1) jΔ.1 (List.finRange n)
        (List.nodup_finRange n) st.inDeg st.inList st.par
      rw [List.length_finRange] at hupd
      dsimp only [rootW, r, jΔ] at hupd
      exact ⟨by omega, le_rfl⟩
    · simp only [hne, ↓reduceDIte, TimeM.time_pure, TimeM.ret_pure]
      omega
  have hloop_pot : ∀ (topo : List (Fin n)) (k : ℕ) (st : Alg3State n),
      topo.length = n →
      let res := alg3Loop I topo k st
      res.time + ∑ v : Fin n, (res.ret.inList v).length ≤
        k * (5 * n) + ∑ v : Fin n, (st.inList v).length ∧
      res.ret.revOrder.length ≤ st.revOrder.length + k := by
    intro topo k
    induction k with
    | zero => intro st _; simp [alg3Loop]
    | succ k ih =>
      intro st hlen
      dsimp only
      simp only [alg3Loop, TimeM.time_bind, TimeM.ret_bind]
      have h1 := hstep_pot topo st hlen
      have h2 := ih (alg3Step I topo st).ret hlen
      have hmul : (k + 1) * (5 * n) = 5 * n + k * (5 * n) := by ring
      omega
  have htopo_len : (kahnTopoSort I).ret.length = n := (kahnTopoSort_spec I).2.1
  have hkahn := kahnTopoSort_time I
  simp only [alg3, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  have hloop := hloop_pot (kahnTopoSort I).ret n (alg3InitState I) htopo_len
  have hinit_pot : ∑ v : Fin n, ((alg3InitState I).inList v).length ≤ n * n := by
    calc ∑ v : Fin n, ((alg3InitState I).inList v).length
        ≤ ∑ _ : Fin n, n := Finset.sum_le_sum fun v _ => by
          dsimp only [alg3InitState]
          rw [List.length_tail]
          have h2 : ((List.finRange n).filter fun u => decide (I.prec u v)).length ≤
              (List.finRange n).length := List.length_filter_le _ _
          rw [List.length_finRange] at h2
          omega
      _ = n * n := by simp
  rw [hlist_time, List.length_reverse]
  have hloop_time : (alg3Loop I (kahnTopoSort I).ret n (alg3InitState I)).time ≤
      6 * (n * n) := by
    have h5n : n * (5 * n) = 5 * (n * n) := by ring
    omega
  have hkahn' : (kahnTopoSort I).time ≤ 3 * (n * n) := by
    have h3 : 3 * n * n = 3 * (n * n) := by ring
    omega
  have hrev_len :
      (alg3Loop I (kahnTopoSort I).ret n (alg3InitState I)).ret.revOrder.length ≤ n := by
    simpa [alg3InitState] using hloop.2
  have hexpand : 10 * (n + 1) ^ 2 = 10 * (n * n) + 20 * n + 10 := by ring
  omega

end Alg3Core

end Papers.arxiv_2309_12031
