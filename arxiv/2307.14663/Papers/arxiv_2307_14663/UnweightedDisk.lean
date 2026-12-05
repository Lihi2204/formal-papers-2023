module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Kaplan, Matthew J. Katz, Rachel Saban,
   Micha Sharir, "The Unweighted and Weighted Reverse Shortest Path Problem for Disk Graphs",
   arXiv:2307.14663, https://arxiv.org/abs/2307.14663. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.CostHoare
public import Papers.arxiv_2307_14663.Defs
import CslibFrontier.DataStructure.StateTransition.TotalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unweighted disk graph BFS decision procedure (`arXiv:2307.14663`, Section 3.1)

This module formalizes the BFS-based decision procedure for unweighted disk intersection and
proximity graphs (`main.tex:300-330`, Theorem `thm:dec-gen2`).

The algorithm maintains the unreached disk set `U` in a dynamic additively-weighted Voronoi diagram
`Vor(U)` where disk `D'` carries additive weight `-ρ_{D'}`. We model `Vor(U)` as a concrete
deterministic `Cslib.DataStructure.StateTransitionSpec` (`dynAWNNSpec`) supporting deletions from
`U` and additively-weighted nearest-neighbor queries, and implement the level-by-level BFS as an
adaptive client `unweightedDiskBFS`.

## Main definitions

* `Papers.arxiv_2307_14663.DynAWNNOp`, `dynAWNNStep`, `dynAWNNSpec`: dynamic additively-weighted
  nearest-neighbor specification on `D : Fin n → Disk`.
* `Papers.arxiv_2307_14663.expandDisk`, `expandLevel`, `bfsLoop`, `unweightedDiskBFS`: the BFS
  decision client (`main.tex:302-317`).

## Main results

* `Papers.arxiv_2307_14663.unweightedDiskBFS_correct`: `unweightedDiskBFS D r s t k` returns
  `true` iff `(proximityGraph D r).edist s t ≤ k`.
* `Papers.arxiv_2307_14663.unweightedDiskBFS_ops_le`: the BFS issues at most `n` deletions and
  at most `2 * n` nearest-neighbor queries (at most `3 * n` operations total).
* `Papers.arxiv_2307_14663.dec_gen2`: Theorem `thm:dec-gen2` (`main.tex:327-330`), establishing
  correctness and an `O(n log^4 n)` `CostHoare` bound when each dynamic additively-weighted
  Voronoi operation has (amortized) charge `O(log^4 n)` (as in Liu [Liu]).
-/

public section

namespace Papers.arxiv_2307_14663

open Cslib.DataStructure Filter Asymptotics

/-! ### Dynamic additively-weighted nearest-neighbor specification -/

/-- Operations supported by the dynamic additively-weighted Voronoi diagram `Vor(U)` on `n` disks:
deleting a disk from `U` or querying the nearest neighbor of a planar point `c` under weight
`-ρ_{D'}`. -/
inductive DynAWNNOp (n : ℕ) where
  /-- Delete disk `i` from the active set `U`. -/
  | delete (i : Fin n)
  /-- Query the nearest neighbor of `c` in `U` minimizing `‖c - c_{D'}‖ - ρ_{D'}`. -/
  | query (c : Point2D)

/-- Return type of each `DynAWNNOp` operation. -/
@[expose] def DynAWNNOp.Result {n : ℕ} : DynAWNNOp n → Type
  | .delete _ => Unit
  | .query _ => Option (Fin n)

/-- Predicate testing whether a `DynAWNNOp` is a deletion. -/
def DynAWNNOp.isDelete {n : ℕ} : DynAWNNOp n → Bool
  | .delete _ => true
  | .query _ => false

/-- Predicate testing whether a `DynAWNNOp` is a nearest-neighbor query. -/
def DynAWNNOp.isQuery {n : ℕ} : DynAWNNOp n → Bool
  | .delete _ => false
  | .query _ => true

/-- Pure transition function for `Vor(U)`: deletions erase from `U` and queries return a minimizer
in `U` of `dist c (D j).center - (D j).radius`. -/
noncomputable def dynAWNNStep {n : ℕ} (D : Fin n → Disk) (U : Finset (Fin n)) :
    (o : DynAWNNOp n) → Finset (Fin n) × o.Result
  | .delete i => (U.erase i, ())
  | .query c => (U, minByFinset U (fun j => dist c (D j).center - (D j).radius))

/-- Dynamic additively-weighted nearest-neighbor `StateTransitionSpec` for `D : Fin n → Disk`. -/
noncomputable abbrev dynAWNNSpec {n : ℕ} (D : Fin n → Disk) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (dynAWNNStep D)

/-- Functional-transition instance for `dynAWNNSpec D`. -/
noncomputable instance instHasStepFnDynAWNNSpec {n : ℕ} (D : Fin n → Disk) :
    (dynAWNNSpec D).HasStepFn (dynAWNNStep D) :=
  StateTransitionSpec.instHasStepFnOfFn (dynAWNNStep D) _

/-- Issue a deletion operation to `dynAWNNSpec D`. -/
noncomputable abbrev dynDelete {n : ℕ} {D : Fin n → Disk} (i : Fin n) :
    (dynAWNNSpec D).Client Unit :=
  PFunctor.FreeM.lift (P := (dynAWNNSpec D).signature) (.delete i)

/-- Issue an additively-weighted nearest-neighbor query to `dynAWNNSpec D`. -/
noncomputable abbrev dynQuery {n : ℕ} {D : Fin n → Disk} (c : Point2D) :
    (dynAWNNSpec D).Client (Option (Fin n)) :=
  PFunctor.FreeM.lift (P := (dynAWNNSpec D).signature) (.query c)

/-! ### Level-by-level BFS decision client (`main.tex:302-317`) -/

/-- Repeatedly query `Vor(U)` with disk `u` and delete every neighbor `v ∈ U` satisfying
`‖c_u - c_v‖ - ρ_v ≤ ρ_u + r` (i.e. `dist(D_u, D_v) ≤ r`), stopping as soon as the nearest
neighbor exceeds the threshold or `U` is empty (`main.tex:309-315`). -/
noncomputable def expandDisk {n : ℕ} (D : Fin n → Disk) (r : ℝ) (u : Fin n) :
    ℕ → (dynAWNNSpec D).Client (List (Fin n))
  | 0 => .pure []
  | fuel + 1 =>
    .liftBind (.query (D u).center) fun ans =>
      match ans with
      | none => .pure []
      | some v =>
        @ite _ (dist (D u).center (D v).center - (D v).radius ≤ (D u).radius + r)
          (Classical.propDecidable _)
          (.liftBind (.delete v) fun _ =>
            (expandDisk D r u fuel).bind fun rest => .pure (v :: rest))
          (.pure [])

/-- Expand one BFS level by processing every disk in `frontier` in turn (`main.tex:303-317`). -/
noncomputable def expandLevel {n : ℕ} (D : Fin n → Disk) (r : ℝ) :
    List (Fin n) → (dynAWNNSpec D).Client (List (Fin n))
  | [] => .pure []
  | u :: us =>
    (expandDisk D r u n).bind fun found =>
      (expandLevel D r us).bind fun rest => .pure (found ++ rest)

/-- Run `rem` BFS levels from the current `frontier` and `visited` set (`main.tex:302-317`). -/
noncomputable def bfsLoop {n : ℕ} (D : Fin n → Disk) (r : ℝ) :
    ℕ → List (Fin n) → Finset (Fin n) → (dynAWNNSpec D).Client (Finset (Fin n))
  | 0, _, visited => .pure visited
  | _ + 1, [], visited => .pure visited
  | rem + 1, frontier, visited =>
    (expandLevel D r frontier).bind fun next =>
      bfsLoop D r rem next (visited ∪ next.toFinset)

/-- The unweighted disk-graph BFS decision client (`main.tex:302-330`): determines whether there is
a path of at most `k` edges from `s` to `t` in `proximityGraph D r` (taking `r = 0` for the
intersection graph `G^×`). -/
noncomputable def unweightedDiskBFS {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s t : Fin n) (k : ℕ) :
    (dynAWNNSpec D).Client Bool :=
  .liftBind (.delete s) fun _ =>
    (bfsLoop D r k [s] {s}).bind fun visited => .pure (decide (t ∈ visited))

/-! ### Correctness and exact operation counts -/

private theorem runClient_bind_pure {D : StateTransitionSpec} {f} [D.HasStepFn f]
    {α β : Type} (s : D.State) (p : D.Client α) (g : α → β) :
    D.runClient s (p.bind fun a => .pure (g a)) =
      (g (D.clientResult s p), D.clientState s p, D.clientHistory s p) := by
  have h := D.runClient_bind p (fun a => PFunctor.FreeM.pure (g a)) s
  simp only [StateTransitionSpec.runClient, List.append_nil] at h
  exact h

/-- Specification of `expandDisk`: when `U.card ≤ fuel` and `u ∉ U`, it finds exactly the
unreached `proximityGraph D r`-neighbors of `u`, deletes them from `U`, and uses exactly
`discovered.length` deletions and at most `discovered.length + 1` queries. -/
theorem expandDisk_spec {n : ℕ} (D : Fin n → Disk) (r : ℝ) (u : Fin n) :
    ∀ (fuel : ℕ) (U : Finset (Fin n)),
      U.card ≤ fuel → u ∉ U →
      let res := (dynAWNNSpec D).clientResult U (expandDisk D r u fuel)
      let U' := (dynAWNNSpec D).clientState U (expandDisk D r u fuel)
      let hist := (dynAWNNSpec D).clientHistory U (expandDisk D r u fuel)
      res.Nodup ∧
      (∀ x : Fin n, x ∈ res ↔ x ∈ U ∧ (proximityGraph D r).Adj u x) ∧
      U' = U \ res.toFinset ∧
      hist.countP DynAWNNOp.isDelete = res.length ∧
      hist.countP DynAWNNOp.isQuery ≤ res.length + 1 ∧
      hist.length ≤ 2 * res.length + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro U hcard _
    have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hU
    simp [expandDisk, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.clientHistory]
  | succ fuel ih =>
    intro U hcard hu
    classical
    cases hmin : minByFinset U (fun j => dist (D u).center (D j).center - (D j).radius) with
    | none =>
      have hU : U = ∅ := (minByFinset_eq_none_iff _ _).mp hmin
      subst hU
      have hrun : (dynAWNNSpec D).runClient ∅ (expandDisk D r u (fuel + 1)) =
          ([], ∅, [.query (D u).center]) := by
        simp only [expandDisk, StateTransitionSpec.runClient, dynAWNNStep, hmin]
      have hres : (dynAWNNSpec D).clientResult ∅ (expandDisk D r u (fuel + 1)) = [] := by
        simp only [StateTransitionSpec.clientResult, hrun]
      have hst : (dynAWNNSpec D).clientState ∅ (expandDisk D r u (fuel + 1)) = ∅ := by
        simp only [StateTransitionSpec.clientState, hrun]
      have hhist : (dynAWNNSpec D).clientHistory ∅ (expandDisk D r u (fuel + 1)) =
          [.query (D u).center] := by
        simp only [StateTransitionSpec.clientHistory, hrun]
      rw [hres, hst, hhist]
      refine ⟨List.nodup_nil, by simp, by simp, ?_, ?_, ?_⟩
      · simp [DynAWNNOp.isDelete]
      · simp [DynAWNNOp.isQuery]
      · simp
    | some v =>
      have hv_mem : v ∈ U := minByFinset_mem hmin
      have huv_ne : u ≠ v := fun h => hu (h ▸ hv_mem)
      by_cases hadj : dist (D u).center (D v).center - (D v).radius ≤ (D u).radius + r
      · have hv_adj : (proximityGraph D r).Adj u v := by
          rw [proximityGraph_adj_iff, Disk.diskDist_eq_dist]
          exact ⟨huv_ne, by linarith⟩
        have hcard' : (U.erase v).card ≤ fuel := by
          have := Finset.card_erase_of_mem hv_mem
          omega
        have hu' : u ∉ U.erase v := fun h => hu (Finset.mem_of_mem_erase h)
        have hih := ih (U.erase v) hcard' hu'
        rcases hih with ⟨hnd, hmem, hstate, hdel, hqry, hlen⟩
        have hv_not_rest :
            v ∉ (dynAWNNSpec D).clientResult (U.erase v) (expandDisk D r u fuel) := by
          intro h
          exact (Finset.notMem_erase v U) ((hmem v).mp h).1
        have hrun : (dynAWNNSpec D).runClient U (expandDisk D r u (fuel + 1)) =
            (v :: (dynAWNNSpec D).clientResult (U.erase v) (expandDisk D r u fuel),
             (dynAWNNSpec D).clientState (U.erase v) (expandDisk D r u fuel),
             .query (D u).center :: .delete v ::
               (dynAWNNSpec D).clientHistory (U.erase v) (expandDisk D r u fuel)) := by
          simp only [expandDisk, StateTransitionSpec.runClient, dynAWNNStep, hmin, hadj,
            ↓reduceIte, runClient_bind_pure]
        have hres : (dynAWNNSpec D).clientResult U (expandDisk D r u (fuel + 1)) =
            v :: (dynAWNNSpec D).clientResult (U.erase v) (expandDisk D r u fuel) := by
          simp only [StateTransitionSpec.clientResult, hrun]
        have hst : (dynAWNNSpec D).clientState U (expandDisk D r u (fuel + 1)) =
            (dynAWNNSpec D).clientState (U.erase v) (expandDisk D r u fuel) := by
          simp only [StateTransitionSpec.clientState, hrun]
        have hhist : (dynAWNNSpec D).clientHistory U (expandDisk D r u (fuel + 1)) =
            .query (D u).center :: .delete v ::
              (dynAWNNSpec D).clientHistory (U.erase v) (expandDisk D r u fuel) := by
          simp only [StateTransitionSpec.clientHistory, hrun]
        rw [hres, hst, hhist]
        refine ⟨List.nodup_cons.mpr ⟨hv_not_rest, hnd⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro x
          rw [List.mem_cons, hmem]
          constructor
          · rintro (rfl | ⟨hxU, hxadj⟩)
            · exact ⟨hv_mem, hv_adj⟩
            · exact ⟨Finset.mem_of_mem_erase hxU, hxadj⟩
          · rintro ⟨hxU, hxadj⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨Finset.mem_erase.mpr ⟨hxv, hxU⟩, hxadj⟩
        · rw [hstate]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
          tauto
        · simp only [List.countP_cons, DynAWNNOp.isDelete, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          omega
        · simp only [List.countP_cons, DynAWNNOp.isQuery, ↓reduceIte, Bool.false_eq_true,
            List.length_cons]
          omega
        · simp only [List.length_cons]
          omega
      · push Not at hadj
        have hnone_adj : ∀ x ∈ U, ¬ (proximityGraph D r).Adj u x := by
          intro x hxU hxadj
          rw [proximityGraph_adj_iff, Disk.diskDist_eq_dist] at hxadj
          have hle := minByFinset_le hmin hxU
          linarith [hxadj.2]
        have hrun : (dynAWNNSpec D).runClient U (expandDisk D r u (fuel + 1)) =
            ([], U, [.query (D u).center]) := by
          simp only [expandDisk, StateTransitionSpec.runClient, dynAWNNStep, hmin,
            not_le.mpr hadj, ↓reduceIte]
        have hres : (dynAWNNSpec D).clientResult U (expandDisk D r u (fuel + 1)) = [] := by
          simp only [StateTransitionSpec.clientResult, hrun]
        have hst : (dynAWNNSpec D).clientState U (expandDisk D r u (fuel + 1)) = U := by
          simp only [StateTransitionSpec.clientState, hrun]
        have hhist : (dynAWNNSpec D).clientHistory U (expandDisk D r u (fuel + 1)) =
            [.query (D u).center] := by
          simp only [StateTransitionSpec.clientHistory, hrun]
        rw [hres, hst, hhist]
        refine ⟨List.nodup_nil, ?_, by simp, ?_, ?_, ?_⟩
        · intro x
          simp only [List.not_mem_nil, false_iff, not_and]
          exact hnone_adj x
        · simp [DynAWNNOp.isDelete]
        · simp [DynAWNNOp.isQuery]
        · simp

/-- Specification of `expandLevel`: expanding a duplicate-free `frontier` disjoint from `U`
discovers exactly all vertices in `U` adjacent to `frontier`, deletes them from `U`, and uses
`next.length` deletions and at most `next.length + frontier.length` queries. -/
theorem expandLevel_spec {n : ℕ} (D : Fin n → Disk) (r : ℝ) :
    ∀ (frontier : List (Fin n)) (U : Finset (Fin n)),
      Disjoint frontier.toFinset U →
      let next := (dynAWNNSpec D).clientResult U (expandLevel D r frontier)
      let U' := (dynAWNNSpec D).clientState U (expandLevel D r frontier)
      let hist := (dynAWNNSpec D).clientHistory U (expandLevel D r frontier)
      next.Nodup ∧
      (∀ x : Fin n, x ∈ next ↔ x ∈ U ∧ ∃ u ∈ frontier, (proximityGraph D r).Adj u x) ∧
      U' = U \ next.toFinset ∧
      hist.countP DynAWNNOp.isDelete = next.length ∧
      hist.countP DynAWNNOp.isQuery ≤ next.length + frontier.length ∧
      hist.length ≤ 2 * next.length + frontier.length := by
  intro frontier
  induction frontier with
  | nil =>
    intro U _
    simp [expandLevel, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.clientHistory]
  | cons u us ih =>
    intro U hdisj
    classical
    have huU : u ∉ U := by
      intro hmem
      exact Finset.disjoint_left.mp hdisj (by simp) hmem
    have hcardU : U.card ≤ n := by
      simpa using Finset.card_le_univ U
    have hexp := expandDisk_spec D r u n U hcardU huU
    rcases hexp with ⟨hnd1, hmem1, hstate1, hdel1, hqry1, hlen1⟩
    set found := (dynAWNNSpec D).clientResult U (expandDisk D r u n)
    set U₁ := (dynAWNNSpec D).clientState U (expandDisk D r u n)
    set hist₁ := (dynAWNNSpec D).clientHistory U (expandDisk D r u n)
    have hdisj₁ : Disjoint us.toFinset U₁ := by
      rw [hstate1]
      refine Finset.disjoint_left.mpr fun x hxus hxU₁ => ?_
      have hxU : x ∈ U := (Finset.mem_sdiff.mp hxU₁).1
      exact Finset.disjoint_left.mp hdisj (by simp [hxus]) hxU
    have hih := ih U₁ hdisj₁
    rcases hih with ⟨hnd2, hmem2, hstate2, hdel2, hqry2, hlen2⟩
    set rest := (dynAWNNSpec D).clientResult U₁ (expandLevel D r us)
    set U₂ := (dynAWNNSpec D).clientState U₁ (expandLevel D r us)
    set hist₂ := (dynAWNNSpec D).clientHistory U₁ (expandLevel D r us)
    have hrun : (dynAWNNSpec D).runClient U (expandLevel D r (u :: us)) =
        (found ++ rest, U₂, hist₁ ++ hist₂) := by
      simp only [expandLevel, StateTransitionSpec.runClient_bind, StateTransitionSpec.runClient,
        List.append_nil]
      rfl
    have hres : (dynAWNNSpec D).clientResult U (expandLevel D r (u :: us)) = found ++ rest := by
      simp only [StateTransitionSpec.clientResult, hrun]
    have hst : (dynAWNNSpec D).clientState U (expandLevel D r (u :: us)) = U₂ := by
      simp only [StateTransitionSpec.clientState, hrun]
    have hhist : (dynAWNNSpec D).clientHistory U (expandLevel D r (u :: us)) = hist₁ ++ hist₂ := by
      simp only [StateTransitionSpec.clientHistory, hrun]
    rw [hres, hst, hhist]
    have hdisj_fr : ∀ x ∈ found, x ∉ rest := by
      intro x hxf hxr
      have hxU₁ : x ∈ U₁ := ((hmem2 x).mp hxr).1
      rw [hstate1] at hxU₁
      exact (Finset.mem_sdiff.mp hxU₁).2 (List.mem_toFinset.mpr hxf)
    refine ⟨List.nodup_append.mpr ⟨hnd1, hnd2, fun a ha b hb hab => hdisj_fr a ha (hab ▸ hb)⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [List.mem_append, hmem1, hmem2, hstate1, Finset.mem_sdiff, List.mem_toFinset]
      constructor
      · rintro (⟨hxU, hxadj⟩ | ⟨⟨hxU, _⟩, ⟨w, hwu, hxadj⟩⟩)
        · exact ⟨hxU, u, List.mem_cons_self, hxadj⟩
        · exact ⟨hxU, w, List.mem_cons_of_mem u hwu, hxadj⟩
      · rintro ⟨hxU, w, hw, hxadj⟩
        by_cases hxf : x ∈ found
        · exact Or.inl ((hmem1 x).mp hxf)
        · refine Or.inr ⟨⟨hxU, hxf⟩, ?_⟩
          rcases List.mem_cons.mp hw with rfl | hwu
          · exact absurd ((hmem1 x).mpr ⟨hxU, hxadj⟩) hxf
          · exact ⟨w, hwu, hxadj⟩
    · rw [hstate2, hstate1]
      ext x
      simp only [Finset.mem_sdiff, List.toFinset_append, Finset.mem_union]
      tauto
    · rw [List.countP_append, hdel1, hdel2, List.length_append]
    · rw [List.countP_append, List.length_append, List.length_cons]
      omega
    · rw [List.length_append, List.length_append, List.length_cons]
      omega

/-- Helper lemma: in any graph `G`, `G.edist s x = d + 1` iff `¬ (G.edist s x ≤ d)` and `x` has a
neighbor `u` with `G.edist s u = d`. -/
private theorem edist_eq_succ_iff {V : Type*} (G : SimpleGraph V) (s x : V) (d : ℕ) :
    G.edist s x = ((d + 1 : ℕ) : ℕ∞) ↔
      ¬ (G.edist s x ≤ (d : ℕ∞)) ∧ ∃ u : V, G.edist s u = (d : ℕ∞) ∧ G.Adj u x := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h]
      exact not_le_of_gt (by exact_mod_cast Nat.lt_succ_self d)
    · obtain ⟨p, hp⟩ := G.exists_walk_of_edist_eq_coe h
      cases hrev : p.reverse with
      | nil =>
        have : p.reverse.length = 0 := by rw [hrev]; rfl
        rw [SimpleGraph.Walk.length_reverse] at this
        omega
      | @cons _ u _ hxu q =>
        have hux : G.Adj u x := hxu.symm
        have hq_len : q.length = d := by
          have h1 : p.reverse.length = d + 1 := by rw [SimpleGraph.Walk.length_reverse, hp]
          rw [hrev, SimpleGraph.Walk.length_cons] at h1
          omega
        have hu_le : G.edist s u ≤ (d : ℕ∞) := by
          have := G.edist_le q.reverse
          rwa [SimpleGraph.Walk.length_reverse, hq_len] at this
        have hu_ge : (d : ℕ∞) ≤ G.edist s u := by
          have htri : G.edist s x ≤ G.edist s u + G.edist u x := G.edist_triangle
          have hadj1 : G.edist u x = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hux
          rw [h, hadj1] at htri
          cases hdu : G.edist s u with
          | top => exact le_top
          | coe m =>
            rw [hdu] at htri
            exact_mod_cast (show d ≤ m by
              have hle : d + 1 ≤ m + 1 := by exact_mod_cast htri
              omega)
        exact ⟨u, le_antisymm hu_le hu_ge, hux⟩
  · rintro ⟨hgt, u, hu, hux⟩
    have hle : G.edist s x ≤ ((d + 1 : ℕ) : ℕ∞) := by
      have htri : G.edist s x ≤ G.edist s u + G.edist u x := G.edist_triangle
      rw [hu, SimpleGraph.edist_eq_one_iff_adj.mpr hux] at htri
      simpa [Nat.cast_add] using htri
    have hge : ((d + 1 : ℕ) : ℕ∞) ≤ G.edist s x := by
      cases hdx : G.edist s x with
      | top => exact le_top
      | coe m =>
        rw [hdx] at hgt
        have hlt : d < m := by
          by_contra hle'
          exact hgt (by exact_mod_cast not_lt.mp hle')
        exact_mod_cast hlt
    exact le_antisymm hle hge

/-- Helper: the `d`-th vertex along a walk `p : G.Walk u v` has graph distance at most `d` from
`u`. -/
private theorem edist_getVert_le {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (d : ℕ) : G.edist u (p.getVert d) ≤ (d : ℕ∞) := by
  induction p generalizing d with
  | nil => simp
  | @cons a b c hab q ih =>
    cases d with
    | zero => simp
    | succ d' =>
      have htri : G.edist a (q.getVert d') ≤ G.edist a b + G.edist b (q.getVert d') :=
        SimpleGraph.edist_triangle
      have hadj : G.edist a b = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hab
      have hq := ih d'
      simp only [SimpleGraph.Walk.getVert_cons_succ, Nat.cast_add, Nat.cast_one]
      calc G.edist a (q.getVert d')
          ≤ 1 + G.edist b (q.getVert d') := hadj ▸ htri
        _ ≤ 1 + (d' : ℕ∞) := add_le_add le_rfl hq
        _ = (d' : ℕ∞) + 1 := add_comm _ _

/-- Helper: the distance from `p.getVert d` to the endpoint `v` of `p` is at most `p.length - d`. -/
private theorem edist_getVert_right_le {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (d : ℕ) : G.edist (p.getVert d) v ≤ ((p.length - d : ℕ) : ℕ∞) := by
  induction p generalizing d with
  | nil => simp
  | @cons a b c hab q ih =>
    cases d with
    | zero =>
      simp only [SimpleGraph.Walk.getVert_zero, Nat.sub_zero]
      exact G.edist_le (.cons hab q)
    | succ d' =>
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.length_cons,
        Nat.add_sub_add_right]
      exact ih d'

/-- Full invariant for `bfsLoop`: starting from level `d` with exact frontier, visited set, and
unreached set `U = univ \ visited`, after `rem` more levels `visited'` contains exactly all disks
at graph distance `≤ d + rem`, and the operation counts telescope to the newly reached disks plus
expanded frontiers. -/
theorem bfsLoop_spec {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s : Fin n) :
    ∀ (rem d : ℕ) (frontier : List (Fin n)) (visited U : Finset (Fin n)),
      frontier.Nodup →
      (∀ x : Fin n, x ∈ frontier ↔ (proximityGraph D r).edist s x = (d : ℕ∞)) →
      (∀ x : Fin n, x ∈ visited ↔ (proximityGraph D r).edist s x ≤ (d : ℕ∞)) →
      U = Finset.univ \ visited →
      let visited' := (dynAWNNSpec D).clientResult U (bfsLoop D r rem frontier visited)
      let U' := (dynAWNNSpec D).clientState U (bfsLoop D r rem frontier visited)
      let hist := (dynAWNNSpec D).clientHistory U (bfsLoop D r rem frontier visited)
      (∀ x : Fin n, x ∈ visited' ↔ (proximityGraph D r).edist s x ≤ ((d + rem : ℕ) : ℕ∞)) ∧
      U' = Finset.univ \ visited' ∧
      hist.countP DynAWNNOp.isDelete = U.card - U'.card ∧
      hist.countP DynAWNNOp.isQuery ≤ (U.card - U'.card) + (U.card - U'.card + frontier.length) ∧
      hist.length ≤ 3 * (U.card - U'.card) + frontier.length := by
  intro rem
  induction rem with
  | zero =>
    intro d frontier visited U _ _ hvis hU
    simp [bfsLoop, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.clientHistory, hvis, hU]
  | succ rem ih =>
    intro d frontier visited U hnd hfr hvis hU
    cases frontier with
    | nil =>
      -- Empty frontier at level `d` implies no vertex has distance `> d` and `< ⊤`.
      have hno : ∀ x : Fin n, (proximityGraph D r).edist s x ≤ ((d + (rem + 1) : ℕ) : ℕ∞) ↔
          (proximityGraph D r).edist s x ≤ (d : ℕ∞) := by
        intro x
        constructor
        · intro hle
          by_contra hgt
          have hne : (proximityGraph D r).edist s x ≠ ⊤ :=
            ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
          obtain ⟨p, hp⟩ := (proximityGraph D r).exists_walk_of_edist_ne_top hne
          have hlen_gt : d < p.length := by
            by_contra hle'
            have : (proximityGraph D r).edist s x ≤ (d : ℕ∞) := by
              rw [← hp]; exact_mod_cast not_lt.mp hle'
            exact hgt this
          let w := p.getVert d
          have hw_le : (proximityGraph D r).edist s w ≤ (d : ℕ∞) := edist_getVert_le p d
          have hw_ge : (d : ℕ∞) ≤ (proximityGraph D r).edist s w := by
            have htri : (proximityGraph D r).edist s x ≤
                (proximityGraph D r).edist s w + (proximityGraph D r).edist w x :=
              SimpleGraph.edist_triangle
            have hrem_le : (proximityGraph D r).edist w x ≤ ((p.length - d : ℕ) : ℕ∞) :=
              edist_getVert_right_le p d
            rw [← hp] at htri
            cases hdw : (proximityGraph D r).edist s w with
            | top => exact le_top
            | coe m =>
              rw [hdw] at htri
              have hsum : (p.length : ℕ∞) ≤ ((m + (p.length - d) : ℕ) : ℕ∞) := by
                have h1 := htri.trans (add_le_add le_rfl hrem_le)
                simpa [Nat.cast_add] using h1
              have hnat : p.length ≤ m + (p.length - d) := Nat.cast_le.mp hsum
              exact_mod_cast (show d ≤ m by omega)
          have hweq : (proximityGraph D r).edist s w = (d : ℕ∞) := le_antisymm hw_le hw_ge
          have hw_mem : w ∈ ([] : List (Fin n)) := (hfr w).mpr hweq
          cases hw_mem
        · intro hle
          exact hle.trans (by exact_mod_cast Nat.le_add_right d (rem + 1))
      refine ⟨fun x => (hvis x).trans (hno x).symm, hU, ?_, ?_, ?_⟩
      · simp [bfsLoop, StateTransitionSpec.clientState, StateTransitionSpec.clientHistory]
      · simp [bfsLoop, StateTransitionSpec.clientState, StateTransitionSpec.clientHistory]
      · simp [bfsLoop, StateTransitionSpec.clientState, StateTransitionSpec.clientHistory]
    | cons u us =>
      have hdisj : Disjoint (u :: us).toFinset U := by
        rw [hU]
        refine Finset.disjoint_left.mpr fun x hxf hxU => ?_
        have hxeq : (proximityGraph D r).edist s x = (d : ℕ∞) :=
          (hfr x).mp (List.mem_toFinset.mp hxf)
        have hxvis : x ∈ visited := (hvis x).mpr (le_of_eq hxeq)
        exact (Finset.mem_sdiff.mp hxU).2 hxvis
      have hexp := expandLevel_spec D r (u :: us) U hdisj
      rcases hexp with ⟨hnd1, hmem1, hstate1, hdel1, hqry1, hlen1⟩
      set next := (dynAWNNSpec D).clientResult U (expandLevel D r (u :: us))
      set U₁ := (dynAWNNSpec D).clientState U (expandLevel D r (u :: us))
      set hist₁ := (dynAWNNSpec D).clientHistory U (expandLevel D r (u :: us))
      have hnext_edist :
          ∀ x : Fin n, x ∈ next ↔ (proximityGraph D r).edist s x = ((d + 1 : ℕ) : ℕ∞) := by
        intro x
        rw [hmem1, hU, Finset.mem_sdiff, edist_eq_succ_iff]
        constructor
        · rintro ⟨⟨_, hxnotvis⟩, ⟨w, hwfr, hwx⟩⟩
          exact ⟨fun hle => hxnotvis ((hvis x).mpr hle), w, (hfr w).mp hwfr, hwx⟩
        · rintro ⟨hxgt, w, hweq, hwx⟩
          exact ⟨⟨Finset.mem_univ x, fun hxv => hxgt ((hvis x).mp hxv)⟩, w, (hfr w).mpr hweq, hwx⟩
      have hvis₁ : ∀ x : Fin n, x ∈ visited ∪ next.toFinset ↔
          (proximityGraph D r).edist s x ≤ ((d + 1 : ℕ) : ℕ∞) := by
        intro x
        rw [Finset.mem_union, hvis, List.mem_toFinset, hnext_edist]
        constructor
        · rintro (hle | heq)
          · exact hle.trans (by exact_mod_cast Nat.le_succ d)
          · exact le_of_eq heq
        · intro hle
          by_cases hle' : (proximityGraph D r).edist s x ≤ (d : ℕ∞)
          · exact Or.inl hle'
          · refine Or.inr (le_antisymm hle ?_)
            cases hdx : (proximityGraph D r).edist s x with
            | top => exact le_top
            | coe m =>
              rw [hdx] at hle'
              have : d < m := by
                by_contra h
                exact hle' (by exact_mod_cast not_lt.mp h)
              exact_mod_cast this
      have hU₁ : U₁ = Finset.univ \ (visited ∪ next.toFinset) := by
        rw [hstate1, hU]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      have hih := ih (d + 1) next (visited ∪ next.toFinset) U₁ hnd1 hnext_edist hvis₁ hU₁
      rcases hih with ⟨hvis2, hU2, hdel2, hqry2, hlen2⟩
      set visited₂ :=
        (dynAWNNSpec D).clientResult U₁ (bfsLoop D r rem next (visited ∪ next.toFinset))
      set U₂ := (dynAWNNSpec D).clientState U₁ (bfsLoop D r rem next (visited ∪ next.toFinset))
      set hist₂ := (dynAWNNSpec D).clientHistory U₁ (bfsLoop D r rem next (visited ∪ next.toFinset))
      have hrun : (dynAWNNSpec D).runClient U (bfsLoop D r (rem + 1) (u :: us) visited) =
          (visited₂, U₂, hist₁ ++ hist₂) := by
        simp only [bfsLoop, StateTransitionSpec.runClient_bind, next, U₁, visited₂, U₂, hist₁,
          hist₂]
      have hres : (dynAWNNSpec D).clientResult U (bfsLoop D r (rem + 1) (u :: us) visited) =
          visited₂ := by
        simp only [StateTransitionSpec.clientResult, hrun]
      have hst : (dynAWNNSpec D).clientState U (bfsLoop D r (rem + 1) (u :: us) visited) = U₂ := by
        simp only [StateTransitionSpec.clientState, hrun]
      have hhist : (dynAWNNSpec D).clientHistory U (bfsLoop D r (rem + 1) (u :: us) visited) =
          hist₁ ++ hist₂ := by
        simp only [StateTransitionSpec.clientHistory, hrun]
      rw [hres, hst, hhist]
      have hsub1 : next.toFinset ⊆ U := by
        intro x hx
        exact ((hmem1 x).mp (List.mem_toFinset.mp hx)).1
      have hcard1 : U₁.card + next.length = U.card := by
        rw [hstate1, ← List.toFinset_card_of_nodup hnd1, Finset.card_sdiff_add_card_eq_card hsub1]
      have hsub2 : U₂ ⊆ U₁ := by
        rw [hU2, hU₁]
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        intro hxv
        exact hx ((hvis2 x).mpr (((hvis₁ x).mp hxv).trans (by exact_mod_cast Nat.le_add_right _ _)))
      have hcard2_le : U₂.card ≤ U₁.card := Finset.card_le_card hsub2
      refine ⟨?_, hU2, ?_, ?_, ?_⟩
      · intro x
        rw [hvis2, show d + 1 + rem = d + (rem + 1) by omega]
      · rw [List.countP_append, hdel1, hdel2]
        omega
      · rw [List.countP_append]
        omega
      · rw [List.length_append]
        omega

/-- Exact correctness and operation-count theorem for `unweightedDiskBFS`: starting from
`U = Finset.univ`, the client returns `true` iff `(proximityGraph D r).edist s t ≤ k`, using at
most `n` deletions, at most `2 * n` nearest-neighbor queries, and at most `3 * n` total
operations. -/
theorem unweightedDiskBFS_spec {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s t : Fin n) (k : ℕ) :
    ((dynAWNNSpec D).clientResult Finset.univ (unweightedDiskBFS D r s t k) = true ↔
      (proximityGraph D r).edist s t ≤ (k : ℕ∞)) ∧
    ((dynAWNNSpec D).clientHistory Finset.univ (unweightedDiskBFS D r s t k)).countP
      DynAWNNOp.isDelete ≤ n ∧
    ((dynAWNNSpec D).clientHistory Finset.univ (unweightedDiskBFS D r s t k)).countP
      DynAWNNOp.isQuery ≤ 2 * n ∧
    ((dynAWNNSpec D).clientHistory Finset.univ (unweightedDiskBFS D r s t k)).length ≤ 3 * n := by
  have hU₀ : (Finset.univ : Finset (Fin n)).erase s = Finset.univ \ {s} := by
    ext x; simp [and_comm]
  have hfr₀ : ∀ x : Fin n, x ∈ ([s] : List (Fin n)) ↔
      (proximityGraph D r).edist s x = ((0 : ℕ) : ℕ∞) := by
    intro x
    simp only [List.mem_singleton, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff]
    exact eq_comm
  have hvis₀ : ∀ x : Fin n, x ∈ ({s} : Finset (Fin n)) ↔
      (proximityGraph D r).edist s x ≤ ((0 : ℕ) : ℕ∞) := by
    intro x
    simp only [Finset.mem_singleton, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff]
    exact eq_comm
  have hloop := bfsLoop_spec D r s k 0 [s] {s} (Finset.univ.erase s)
    (List.nodup_singleton s) hfr₀ hvis₀ hU₀
  rcases hloop with ⟨hvis, _, hdel, hqry, hlen⟩
  set U₀ : Finset (Fin n) := Finset.univ.erase s
  set vis := (dynAWNNSpec D).clientResult U₀ (bfsLoop D r k [s] {s})
  set U' := (dynAWNNSpec D).clientState U₀ (bfsLoop D r k [s] {s})
  set hist := (dynAWNNSpec D).clientHistory U₀ (bfsLoop D r k [s] {s})
  have hrun : (dynAWNNSpec D).runClient Finset.univ (unweightedDiskBFS D r s t k) =
      (decide (t ∈ vis), U', .delete s :: hist) := by
    simp only [unweightedDiskBFS, StateTransitionSpec.runClient, dynAWNNStep, runClient_bind_pure,
      U₀, vis, U', hist]
  have hres : (dynAWNNSpec D).clientResult Finset.univ (unweightedDiskBFS D r s t k) =
      decide (t ∈ vis) := by
    simp only [StateTransitionSpec.clientResult, hrun]
  have hhist : (dynAWNNSpec D).clientHistory Finset.univ (unweightedDiskBFS D r s t k) =
      .delete s :: hist := by
    simp only [StateTransitionSpec.clientHistory, hrun]
  have hcard₀ : U₀.card + 1 = n := by
    have := Finset.card_erase_add_one (Finset.mem_univ s)
    simpa [U₀] using this
  rw [hres, hhist]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [decide_eq_true_eq, hvis, zero_add]
  · simp only [List.countP_cons, DynAWNNOp.isDelete, ↓reduceIte]
    omega
  · simp only [List.countP_cons, DynAWNNOp.isQuery, Bool.false_eq_true, ↓reduceIte]
    simp only [List.length_singleton] at hqry
    omega
  · simp only [List.length_cons]
    simp only [List.length_singleton] at hlen
    omega

/-- Correctness of `unweightedDiskBFS` for the intersection graph `G^×` (`r = 0`). -/
theorem unweightedDiskBFS_intersection_correct {n : ℕ} (D : Fin n → Disk) (s t : Fin n) (k : ℕ) :
    (dynAWNNSpec D).clientResult Finset.univ (unweightedDiskBFS D 0 s t k) = true ↔
      (intersectionGraph D).edist s t ≤ (k : ℕ∞) := by
  rw [intersectionGraph_eq_proximityGraph_zero]
  exact (unweightedDiskBFS_spec D 0 s t k).1

/-- `CostHoare` triple for `unweightedDiskBFS` against any charge model on `dynAWNNSpec D` with
per-operation charge at most `T`. -/
theorem costHoare_unweightedDiskBFS {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s t : Fin n) (k : ℕ)
    (charge : Finset (Fin n) → DynAWNNOp n → ℕ) {T : ℕ}
    (hT : ∀ U o, charge U o ≤ T) :
    (dynAWNNSpec D).CostHoare charge (· = Finset.univ) (unweightedDiskBFS D r s t k)
      (fun b _ => b = true ↔ (proximityGraph D r).edist s t ≤ (k : ℕ∞))
      (fun _ => 3 * n * T) := by
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  have hspec := unweightedDiskBFS_spec D r s t k
  refine ⟨fun U hU => ?_, fun U hU => ?_⟩
  · subst hU
    exact ⟨(dynAWNNSpec D).validHistory_of_forall_valid (fun _ _ => trivial) _ _, hspec.1⟩
  · subst hU
    have hvalid := (dynAWNNSpec D).validHistory_of_forall_valid
      (fun _ _ => trivial) Finset.univ
      ((dynAWNNSpec D).clientHistory Finset.univ (unweightedDiskBFS D r s t k))
    have hcost := (dynAWNNSpec D).totalCost_le_length_mul charge T
      (fun s o _ => hT s o) hvalid
    exact hcost.trans (Nat.mul_le_mul_right T hspec.2.2.2)

/-- **Theorem 1 (`thm:dec-gen2`, `main.tex:327-330`)**: Given `n` disks `D`, source `D_s`, target
`D_t`, and hop threshold `k`, `unweightedDiskBFS D 0 s t k` determines whether there exists a path
of at most `k` edges from `D_s` to `D_t` in the intersection graph `G^×` associated with `D`.
Whenever each operation of the dynamic additively-weighted Voronoi diagram `Vor(U)` has (amortized)
charge at most `C · (⌊log₂ n⌋ + 1)^4` (as in Liu [Liu]), the total cost is bounded by a monotone
function `f(n) = O(n · log^4 n)`. -/
theorem dec_gen2 (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) * (Nat.log 2 n : ℝ) ^ 4) ∧
      ∀ (n : ℕ) (D : Fin n → Disk) (s t : Fin n) (k : ℕ)
        (charge : Finset (Fin n) → DynAWNNOp n → ℕ),
        (∀ U o, charge U o ≤ C * (Nat.log 2 n + 1) ^ 4) →
        (dynAWNNSpec D).CostHoare charge (· = Finset.univ) (unweightedDiskBFS D 0 s t k)
          (fun b _ => b = true ↔ (intersectionGraph D).edist s t ≤ (k : ℕ∞))
          (fun _ => f n) := by
  let f : ℕ → ℕ := fun n => 3 * n * (C * (Nat.log 2 n + 1) ^ 4)
  refine ⟨f, ?_, ?_, fun n D s t k charge hcharge => ?_⟩
  · intro a b hab
    have hlog : Nat.log 2 a + 1 ≤ Nat.log 2 b + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right hab) 1
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 hab)
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlog 4))
  · refine IsBigO.of_bound (48 * (C : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hL2 : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n := by omega
    have hpow : (Nat.log 2 n + 1) ^ 4 ≤ 16 * (Nat.log 2 n) ^ 4 := by
      calc (Nat.log 2 n + 1) ^ 4
          ≤ (2 * Nat.log 2 n) ^ 4 := Nat.pow_le_pow_left hL2 4
        _ = 16 * (Nat.log 2 n) ^ 4 := by ring
    have hnat : f n ≤ 48 * C * (n * (Nat.log 2 n) ^ 4) := by
      simp only [f]
      calc 3 * n * (C * (Nat.log 2 n + 1) ^ 4)
          ≤ 3 * n * (C * (16 * (Nat.log 2 n) ^ 4)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
        _ = 48 * C * (n * (Nat.log 2 n) ^ 4) := by ring
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hreal : (f n : ℝ) ≤ (48 * (C : ℝ)) * ((n : ℝ) * (Nat.log 2 n : ℝ) ^ 4) := by
      exact_mod_cast hnat
    exact hreal
  · rw [intersectionGraph_eq_proximityGraph_zero]
    exact costHoare_unweightedDiskBFS D 0 s t k charge hcharge

end Papers.arxiv_2307_14663
