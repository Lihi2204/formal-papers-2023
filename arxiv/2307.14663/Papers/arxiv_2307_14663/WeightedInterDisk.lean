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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted disk proximity graph Dijkstra under inter-disk weights (`arXiv:2307.14663`, §4.1(a))

This module formalizes Section 4.1(a) of `arXiv:2307.14663` (`main.tex:615-701`):
1. **Lemma 1** (`lem6`, `main.tex:641-643`) and its unit-disk inter-center variant
   (`main.tex:654`).
2. A general Dijkstra cut-edge optimality lemma `exists_cut_edge_from_source` reused across
   weighted algorithms.
3. The dynamic bichromatic closest-pair specification `dynBCPSpec` (`StateTransitionSpec.ofFn`)
   and the concrete shortest-path-tree Dijkstra client `dijkstraInterDisk` (`main.tex:624-663`).
4. **Theorem 3** (`thm:weight1`, `main.tex:697-700`): `weight1`, proving exact shortest-path tree
   construction and `O(n log^4 n)` `CostHoare` complexity for pairwise disjoint disks under Liu's
   `O(log^4 n)` dynamic BCP charge model.
5. A concrete 3-disk counterexample `interDisk_counterexample_nonDisjoint` showing that when disks
   are allowed to overlap while edge weights are clamped to `max(dist(D, D'), 0)`
   (`main.tex:594, 598`), the unclamped Eq. (2) relaxation (`main.tex:633, 658`) assigns an
   incorrect distance label.

## Main definitions

* `Papers.arxiv_2307_14663.DynBCPState`, `DynBCPOp`, `dynBCPStep`, `dynBCPSpec`: dynamic
  bichromatic closest-pair specification on `R × U`.
* `Papers.arxiv_2307_14663.SPTResult`: shortest-path tree output record (`reached`, `dist`,
  `prev`).
* `Papers.arxiv_2307_14663.dijkstraInterDisk`: concrete Dijkstra client using dynamic BCP.

## Main results

* `Papers.arxiv_2307_14663.lem6`, `lem6_unitDisk`: Lemma 1 (`main.tex:641-654`).
* `Papers.arxiv_2307_14663.exists_cut_edge_from_source`: Dijkstra cut-edge optimality lemma.
* `Papers.arxiv_2307_14663.dijkstraInterDisk_spec`: exact reachability, distances, acyclic
  predecessor tree, and `≤ 6 * n + 2` operation bound for pairwise disjoint disks.
* `Papers.arxiv_2307_14663.weight1`: Theorem 3 (`thm:weight1`, `main.tex:697-700`).
* `Papers.arxiv_2307_14663.interDisk_counterexample_nonDisjoint`: concrete non-disjoint
  counterexample to unclamped Eq. (2).
-/

public section

namespace Papers.arxiv_2307_14663

open Cslib.DataStructure Filter Asymptotics
open scoped NNReal ENNReal

/-! ### Lemma 1 (`lem6`, `main.tex:641-654`) and Dijkstra cut-edge optimality -/

/-- **Lemma 1** (`lem6`, `main.tex:641-643`): If `(D_i, D_j) ∈ R × U` minimizes
`δ(D) + dist(D, D')` over `R × U` and satisfies `dist(D_i, D_j) > r`, then `dist(D_i, D'') > r`
for every disk `D'' ∈ U`, so `D_i` has no outgoing edges in `G_r` to `U`. -/
theorem lem6 {n : ℕ} (D : Fin n → Disk) (δ : Fin n → ℝ) (R U : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ R)
    (hmin : ∀ u ∈ R, ∀ v ∈ U,
      δ i + Disk.diskDist (D i) (D j) ≤ δ u + Disk.diskDist (D u) (D v))
    {r : ℝ} (hgt : r < Disk.diskDist (D i) (D j)) :
    ∀ j' ∈ U, r < Disk.diskDist (D i) (D j') := by
  intro j' hj'
  linarith [hmin i hi j' hj']

/-- Unit-disk inter-center variant of Lemma 1 (`main.tex:654`): if `(p_i, p_j) ∈ R × U` minimizes
`δ(p) + ‖p - p'‖` over `R × U` and satisfies `‖p_i - p_j‖ > r`, then `‖p_i - p''‖ > r` for every
`p'' ∈ U`. -/
theorem lem6_unitDisk {n : ℕ} (P : Fin n → Point2D) (δ : Fin n → ℝ) (R U : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ R)
    (hmin : ∀ u ∈ R, ∀ v ∈ U, δ i + dist (P i) (P j) ≤ δ u + dist (P u) (P v))
    {r : ℝ} (hgt : r < dist (P i) (P j)) :
    ∀ j' ∈ U, r < dist (P i) (P j') := by
  intro j' hj'
  linarith [hmin i hi j' hj']

/-- General cut-edge lemma for weighted walks: any walk starting inside `S` and ending outside `S`
contains an edge `(a, b)` with `a ∈ S`, `b ∉ S` such that
`optDist G w s a + w a b ≤ optDist G w s u + walkWeight w p`. -/
theorem exists_cut_edge_of_walk {V : Type*} {G : SimpleGraph V}
    (w : V → V → ℝ≥0) (S : Finset V) (s : V) :
    ∀ {u t : V}, u ∈ S → t ∉ S → ∀ p : G.Walk u t,
      ∃ a b, a ∈ S ∧ b ∉ S ∧ G.Adj a b ∧
        optDist G w s a + (w a b : ℝ≥0∞) ≤ optDist G w s u + (walkWeight w p : ℝ≥0∞) := by
  intro u t hu ht p
  induction p with
  | nil => exact absurd hu ht
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ S
    · obtain ⟨x, y, hx, hy, hxy, hle⟩ := ih hb ht
      refine ⟨x, y, hx, hy, hxy, ?_⟩
      calc optDist G w s x + (w x y : ℝ≥0∞)
          ≤ optDist G w s b + (walkWeight w q : ℝ≥0∞) := hle
        _ ≤ (optDist G w s a + (w a b : ℝ≥0∞)) + (walkWeight w q : ℝ≥0∞) :=
            add_le_add_left (optDist_le_add_edge w hab) _
        _ = optDist G w s a + ((walkWeight w (.cons hab q) : ℝ≥0) : ℝ≥0∞) := by
            rw [walkWeight_cons, ENNReal.coe_add, add_assoc]
    · refine ⟨a, b, hu, hb, hab, ?_⟩
      rw [walkWeight_cons, ENNReal.coe_add, ← add_assoc]
      exact le_add_right le_rfl

/-- Cut-edge lemma specialized to walks from the source `s ∈ S` to `t ∉ S`. -/
theorem exists_cut_edge_from_source {V : Type*} {G : SimpleGraph V}
    (w : V → V → ℝ≥0) (S : Finset V) {s t : V} (hs : s ∈ S) (ht : t ∉ S) (p : G.Walk s t) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ G.Adj a b ∧
      optDist G w s a + (w a b : ℝ≥0∞) ≤ (walkWeight w p : ℝ≥0∞) := by
  obtain ⟨a, b, ha, hb, hab, hle⟩ := exists_cut_edge_of_walk w S s hs ht p
  rw [optDist_self, zero_add] at hle
  exact ⟨a, b, ha, hb, hab, hle⟩

/-! ### Dynamic bichromatic closest-pair specification (`dynBCPSpec`) -/

/-- State of the dynamic bichromatic closest-pair data structure (`main.tex:624-634`): active
settled set `R`, unsettled set `U`, and distance labels `δ`. -/
@[ext]
structure DynBCPState (n : ℕ) where
  /-- Active settled vertices `R`. -/
  R : Finset (Fin n)
  /-- Unsettled vertices `U`. -/
  U : Finset (Fin n)
  /-- Distance labels `δ` on vertices in `R`. -/
  δ : Fin n → ℝ

/-- Initial empty-`R`, full-`U` state for `dynBCPSpec`. -/
def dynBCPInit (n : ℕ) : DynBCPState n :=
  ⟨∅, Finset.univ, fun _ => 0⟩

/-- Explicit fields of `dynBCPInit`. -/
theorem dynBCPInit_eq (n : ℕ) : dynBCPInit n = ⟨∅, Finset.univ, fun _ => 0⟩ := by
  rfl

/-- Operations supported by the dynamic bichromatic closest-pair structure on `R × U`. -/
inductive DynBCPOp (n : ℕ) where
  /-- Insert vertex `u` with label `val` into `R`. -/
  | insertR (u : Fin n) (val : ℝ)
  /-- Delete dead vertex `u` from `R`. -/
  | deleteR (u : Fin n)
  /-- Delete newly settled vertex `v` from `U`. -/
  | deleteU (v : Fin n)
  /-- Query a closest pair `(u, v) ∈ R × U` minimizing `δ(u) + distFn(u, v)`. -/
  | closestPair

/-- Return type of each `DynBCPOp` operation. -/
@[expose] def DynBCPOp.Result {n : ℕ} : DynBCPOp n → Type
  | .insertR _ _ => Unit
  | .deleteR _ => Unit
  | .deleteU _ => Unit
  | .closestPair => Option (Fin n × Fin n)

/-- Pure transition function for the dynamic BCP structure under pair distance `distFn`. -/
noncomputable def dynBCPStep {n : ℕ} (distFn : Fin n → Fin n → ℝ) (st : DynBCPState n) :
    (o : DynBCPOp n) → DynBCPState n × o.Result
  | .insertR u val => (⟨insert u st.R, st.U, Function.update st.δ u val⟩, ())
  | .deleteR u => (⟨st.R.erase u, st.U, st.δ⟩, ())
  | .deleteU v => (⟨st.R, st.U.erase v, st.δ⟩, ())
  | .closestPair =>
    (st, minByFinset (st.R ×ˢ st.U) (fun p => st.δ p.1 + distFn p.1 p.2))

/-- Dynamic bichromatic closest-pair `StateTransitionSpec` under pair distance `distFn`. -/
noncomputable abbrev dynBCPSpec {n : ℕ} (distFn : Fin n → Fin n → ℝ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (dynBCPStep distFn)

/-- Functional-transition instance for `dynBCPSpec distFn`. -/
noncomputable instance instHasStepFnDynBCPSpec {n : ℕ} (distFn : Fin n → Fin n → ℝ) :
    (dynBCPSpec distFn).HasStepFn (dynBCPStep distFn) :=
  StateTransitionSpec.instHasStepFnOfFn (dynBCPStep distFn) _

/-! ### Shortest-path tree output record and Dijkstra client (`main.tex:624-663`) -/

/-- Output of single-source shortest-path tree construction: set of reachable vertices `reached`,
distance labels `dist`, and predecessor pointers `prev`. -/
@[ext]
structure SPTResult (n : ℕ) where
  /-- Set of vertices reachable from the source `s`. -/
  reached : Finset (Fin n)
  /-- Shortest-path distance labels `δ`. -/
  dist : Fin n → ℝ
  /-- Shortest-path tree predecessor pointers (`none` at `s`). -/
  prev : Fin n → Option (Fin n)

/-- Main Dijkstra loop using dynamic BCP under inter-disk distances (`main.tex:631-663`):
at each step queries the closest pair `(u, v) ∈ R × U` under `δ(u) + dist(D_u, D_v)`:
- if `dist(D_u, D_v) ≤ r`, moves `v` from `U` to `R` with label `δ(u) + dist(D_u, D_v)` and
  predecessor `u`;
- otherwise (`dist(D_u, D_v) > r`), deletes `u` from `R` (moving `u` to the dead set `K`). -/
noncomputable def dijkstraInterDiskLoop {n : ℕ} (D : Fin n → Disk) (r : ℝ) :
    ℕ → Finset (Fin n) → (Fin n → ℝ) → (Fin n → Option (Fin n)) →
    (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).Client (SPTResult n)
  | 0, settled, δ, prev => .pure ⟨settled, δ, prev⟩
  | fuel + 1, settled, δ, prev =>
    .liftBind .closestPair fun ans =>
      match ans with
      | none => .pure ⟨settled, δ, prev⟩
      | some (u, v) =>
        @ite _ (Disk.diskDist (D u) (D v) ≤ r) (Classical.propDecidable _)
          (let dv := δ u + Disk.diskDist (D u) (D v)
          .liftBind (.deleteU v) fun _ =>
            .liftBind (.insertR v dv) fun _ =>
              dijkstraInterDiskLoop D r fuel (insert v settled)
                (Function.update δ v dv) (Function.update prev v (some u)))
          (.liftBind (.deleteR u) fun _ =>
            dijkstraInterDiskLoop D r fuel settled δ prev)

/-- Full single-source shortest-path tree Dijkstra client for proximity graphs under inter-disk
weights (`main.tex:629-663`). -/
noncomputable def dijkstraInterDisk {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s : Fin n) :
    (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).Client (SPTResult n) :=
  .liftBind (.deleteU s) fun _ =>
    .liftBind (.insertR s 0) fun _ =>
      dijkstraInterDiskLoop D r (2 * n) {s} (fun _ => 0) (fun _ => none)

/-! ### Correctness and operation count of `dijkstraInterDisk` -/

private structure InterDiskInv {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s : Fin n)
    (st : DynBCPState n) (settled : Finset (Fin n)) (δ : Fin n → ℝ)
    (prev : Fin n → Option (Fin n)) (rank : Fin n → ℕ) : Prop where
  δ_eq : st.δ = δ
  s_mem : s ∈ settled
  R_sub : st.R ⊆ settled
  U_eq : st.U = Finset.univ \ settled
  dead_no_edge : ∀ u ∈ settled, u ∉ st.R → ∀ v ∈ st.U, ¬ (proximityGraph D r).Adj u v
  exact_dist : ∀ u ∈ settled,
    0 ≤ δ u ∧ ENNReal.ofReal (δ u) = optDist (proximityGraph D r) (diskWeightNN D) s u
  prev_s : prev s = none
  prev_tree : ∀ v ∈ settled, v ≠ s →
    ∃ p ∈ settled, prev v = some p ∧ (proximityGraph D r).Adj p v ∧
      δ v = δ p + Disk.diskDist (D p) (D v) ∧ rank p < rank v
  rank_lt : ∀ v ∈ settled, rank v < settled.card

private theorem diskWeightNN_coe_of_disjoint {n : ℕ} {D : Fin n → Disk}
    (hdisj : IsPairwiseDisjoint D) {u v : Fin n} (hne : u ≠ v) :
    ((diskWeightNN D u v : ℝ≥0) : ℝ) = Disk.diskDist (D u) (D v) := by
  have h0 : 0 ≤ Disk.diskDist (D u) (D v) := (isPairwiseDisjoint_iff.mp hdisj) u v hne
  rw [coe_diskWeightNN, Disk.diskWeight_eq_max, max_eq_left h0]

private theorem diskWeightNN_coe_ennreal_of_disjoint {n : ℕ} {D : Fin n → Disk}
    (hdisj : IsPairwiseDisjoint D) {u v : Fin n} (hne : u ≠ v) :
    ((diskWeightNN D u v : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Disk.diskDist (D u) (D v)) := by
  rw [← diskWeightNN_coe_of_disjoint hdisj hne, ENNReal.ofReal_coe_nnreal]

private theorem dijkstraInterDiskLoop_spec {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s : Fin n)
    (hdisj : IsPairwiseDisjoint D) :
    ∀ (fuel : ℕ) (st : DynBCPState n) (settled : Finset (Fin n)) (δ : Fin n → ℝ)
      (prev : Fin n → Option (Fin n)) (rank : Fin n → ℕ),
      InterDiskInv D r s st settled δ prev rank →
      st.R.card + 2 * st.U.card ≤ fuel →
      let spec := dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))
      let res := spec.clientResult st (dijkstraInterDiskLoop D r fuel settled δ prev)
      let hist := spec.clientHistory st (dijkstraInterDiskLoop D r fuel settled δ prev)
      (∀ v : Fin n, v ∈ res.reached ↔ (proximityGraph D r).Reachable s v) ∧
      (∀ v ∈ res.reached, 0 ≤ res.dist v ∧
        ENNReal.ofReal (res.dist v) = optDist (proximityGraph D r) (diskWeightNN D) s v) ∧
      res.prev s = none ∧
      (∃ rk : Fin n → ℕ, ∀ v ∈ res.reached, v ≠ s →
        ∃ p ∈ res.reached, res.prev v = some p ∧ (proximityGraph D r).Adj p v ∧
          res.dist v = res.dist p + Disk.diskDist (D p) (D v) ∧ rk p < rk v) ∧
      hist.length ≤ 3 * (st.R.card + 2 * st.U.card) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st settled δ prev rank hinv hfuel
    have hR0 : st.R = ∅ := Finset.card_eq_zero.mp (by omega)
    have hU0 : st.U = ∅ := Finset.card_eq_zero.mp (by omega)
    have hset_univ : settled = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      by_contra hnv
      have : v ∈ st.U := by rw [hinv.U_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnv⟩
      rw [hU0] at this; exact Finset.notMem_empty v this
    have hreach : ∀ v : Fin n, v ∈ settled ↔ (proximityGraph D r).Reachable s v := by
      intro v
      rw [hset_univ]; simp only [Finset.mem_univ, true_iff]
      have hne_top : optDist (proximityGraph D r) (diskWeightNN D) s v ≠ ⊤ := by
        rw [← (hinv.exact_dist v (by rw [hset_univ]; exact Finset.mem_univ v)).2]
        exact ENNReal.ofReal_ne_top
      exact (optDist_ne_top_iff_reachable _ _ _ _).mp hne_top
    refine ⟨hreach, hinv.exact_dist, hinv.prev_s, ⟨rank, hinv.prev_tree⟩, ?_⟩
    simp [dijkstraInterDiskLoop, StateTransitionSpec.clientHistory]
  | succ fuel ih =>
    intro st settled δ prev rank hinv hfuel
    set G := proximityGraph D r
    set w := diskWeightNN D
    set spec := dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))
    set score : Fin n × Fin n → ℝ := fun p => st.δ p.1 + Disk.diskDist (D p.1) (D p.2)
    cases hmin : minByFinset (st.R ×ˢ st.U) score with
    | none =>
      have hprod_empty : st.R ×ˢ st.U = ∅ := (minByFinset_eq_none_iff _ _).mp hmin
      have hno_cross : ∀ a ∈ settled, ∀ b ∉ settled, ¬ G.Adj a b := by
        intro a ha b hb hadj
        have hbU : b ∈ st.U := by
          rw [hinv.U_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩
        by_cases haR : a ∈ st.R
        · have hmem : (a, b) ∈ st.R ×ˢ st.U := Finset.mem_product.mpr ⟨haR, hbU⟩
          rw [hprod_empty] at hmem
          exact Finset.notMem_empty _ hmem
        · exact hinv.dead_no_edge a ha haR b hbU hadj
      have hreach : ∀ v : Fin n, v ∈ settled ↔ G.Reachable s v := by
        intro v
        constructor
        · intro hv
          have hne_top : optDist G w s v ≠ ⊤ := by
            rw [← (hinv.exact_dist v hv).2]; exact ENNReal.ofReal_ne_top
          exact (optDist_ne_top_iff_reachable G w s v).mp hne_top
        · intro ⟨p⟩
          by_contra hv
          obtain ⟨a, b, ha, hb, hab, _⟩ :=
            exists_cut_edge_from_source w settled hinv.s_mem hv p
          exact hno_cross a ha b hb hab
      have hrun : (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).runClient st
            (dijkstraInterDiskLoop D r (fuel + 1) settled δ prev) =
          (⟨settled, δ, prev⟩, st, [.closestPair]) := by
        simp only [dijkstraInterDiskLoop, StateTransitionSpec.runClient, dynBCPStep,
          score] at hmin ⊢
        rw [hmin]
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [StateTransitionSpec.clientResult, hrun] using hreach
      · simpa [StateTransitionSpec.clientResult, hrun] using hinv.exact_dist
      · simpa [StateTransitionSpec.clientResult, hrun] using hinv.prev_s
      · refine ⟨rank, ?_⟩
        simpa [StateTransitionSpec.clientResult, hrun] using hinv.prev_tree
      · simp [StateTransitionSpec.clientHistory, hrun]
    | some p =>
      rcases p with ⟨u, v⟩
      have huv_mem : (u, v) ∈ st.R ×ˢ st.U := minByFinset_mem hmin
      have huR : u ∈ st.R := (Finset.mem_product.mp huv_mem).1
      have hvU : v ∈ st.U := (Finset.mem_product.mp huv_mem).2
      have huS : u ∈ settled := hinv.R_sub huR
      have hv_notS : v ∉ settled := by
        rw [hinv.U_eq] at hvU; exact (Finset.mem_sdiff.mp hvU).2
      have huv_ne : u ≠ v := fun h => hv_notS (h ▸ huS)
      have hv_ne_s : v ≠ s := fun h => hv_notS (h ▸ hinv.s_mem)
      have huv_min : ∀ a ∈ st.R, ∀ b ∈ st.U,
          δ u + Disk.diskDist (D u) (D v) ≤ δ a + Disk.diskDist (D a) (D b) := by
        intro a ha b hb
        have hle := minByFinset_le hmin ((Finset.mem_product (p := (a, b))).mpr ⟨ha, hb⟩)
        simpa [score, hinv.δ_eq] using hle
      by_cases hadj_uv : Disk.diskDist (D u) (D v) ≤ r
      · set dv := δ u + Disk.diskDist (D u) (D v)
        set st' : DynBCPState n :=
          ⟨insert v st.R, st.U.erase v, Function.update st.δ v dv⟩
        set settled' := insert v settled
        set δ' := Function.update δ v dv
        set prev' := Function.update prev v (some u)
        set rank' := Function.update rank v settled.card
        have hG_uv : G.Adj u v := (proximityGraph_adj_iff D r u v).mpr ⟨huv_ne, hadj_uv⟩
        have hdv_nonneg : 0 ≤ dv := by
          have h1 := (hinv.exact_dist u huS).1
          have h2 : 0 ≤ Disk.diskDist (D u) (D v) := (isPairwiseDisjoint_iff.mp hdisj) u v huv_ne
          linarith
        have hdv_opt : ENNReal.ofReal dv = optDist G w s v := by
          refine le_antisymm ?_ ?_
          · refine le_optDist_of_forall_walk w fun walk => ?_
            obtain ⟨a, b, haS, hbS, hab, hcut⟩ :=
              exists_cut_edge_from_source w settled hinv.s_mem hv_notS walk
            have hbU : b ∈ st.U := by
              rw [hinv.U_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbS⟩
            have haR : a ∈ st.R := by
              by_contra hnaR
              exact hinv.dead_no_edge a haS hnaR b hbU hab
            have hab_ne : a ≠ b := hab.ne
            have hda_nonneg : 0 ≤ δ a := (hinv.exact_dist a haS).1
            have hdab_nonneg : 0 ≤ Disk.diskDist (D a) (D b) :=
              (isPairwiseDisjoint_iff.mp hdisj) a b hab_ne
            have hle_ab : ENNReal.ofReal dv ≤ optDist G w s a + (w a b : ℝ≥0∞) := by
              rw [← (hinv.exact_dist a haS).2, diskWeightNN_coe_ennreal_of_disjoint hdisj hab_ne,
                ← ENNReal.ofReal_add hda_nonneg hdab_nonneg]
              exact ENNReal.ofReal_le_ofReal (huv_min a haR b hbU)
            exact hle_ab.trans hcut
          · have h1 := optDist_le_add_edge (s := s) w hG_uv
            have hdu0 := (hinv.exact_dist u huS).1
            have hd0 : 0 ≤ Disk.diskDist (D u) (D v) :=
              (isPairwiseDisjoint_iff.mp hdisj) u v huv_ne
            rw [← (hinv.exact_dist u huS).2, diskWeightNN_coe_ennreal_of_disjoint hdisj huv_ne,
              ← ENNReal.ofReal_add hdu0 hd0] at h1
            exact h1
        have hinv' : InterDiskInv D r s st' settled' δ' prev' rank' := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [st', δ', hinv.δ_eq]
          · exact Finset.mem_insert_of_mem hinv.s_mem
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxR
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hinv.R_sub hxR)
          · ext x
            simp only [st', settled', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
              Finset.mem_insert, true_and, not_or, hinv.U_eq]
          · intro a ha haR b hbU
            have hb_orig : b ∈ st.U := Finset.mem_of_mem_erase hbU
            rcases Finset.mem_insert.mp ha with rfl | haS
            · exact absurd (Finset.mem_insert_self _ _) haR
            · exact hinv.dead_no_edge a haS (fun h => haR (Finset.mem_insert_of_mem h)) b hb_orig
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxS
            · simpa [δ'] using ⟨hdv_nonneg, hdv_opt⟩
            · have hxv : x ≠ v := fun h => hv_notS (h ▸ hxS)
              simpa [δ', hxv] using hinv.exact_dist x hxS
          · simp [prev', hv_ne_s.symm, hinv.prev_s]
          · intro x hx hxs
            rcases Finset.mem_insert.mp hx with rfl | hxS
            · refine ⟨u, Finset.mem_insert_of_mem huS, by simp [prev'], hG_uv, ?_, ?_⟩
              · simp [δ', huv_ne, dv]
              · simp [rank', huv_ne, hinv.rank_lt u huS]
            · have hxv : x ≠ v := fun h => hv_notS (h ▸ hxS)
              obtain ⟨p, hpS, hpx, hadj_px, hd_px, hrk_px⟩ := hinv.prev_tree x hxS hxs
              have hpv : p ≠ v := fun h => hv_notS (h ▸ hpS)
              exact ⟨p, Finset.mem_insert_of_mem hpS, by simp [prev', hxv, hpx], hadj_px,
                by simp [δ', hxv, hpv, hd_px], by simp [rank', hxv, hpv, hrk_px]⟩
          · intro x hx
            have hcard_ins : settled'.card = settled.card + 1 :=
              Finset.card_insert_of_notMem hv_notS
            rcases Finset.mem_insert.mp hx with rfl | hxS
            · simp [rank', hcard_ins]
            · have hxv : x ≠ v := fun h => hv_notS (h ▸ hxS)
              have := hinv.rank_lt x hxS
              simp [rank', hxv, hcard_ins]; omega
        have hv_notR : v ∉ st.R := fun h => hv_notS (hinv.R_sub h)
        have hpot : st'.R.card + 2 * st'.U.card + 1 = st.R.card + 2 * st.U.card := by
          have h1 : st'.R.card = st.R.card + 1 := Finset.card_insert_of_notMem hv_notR
          have h2 : st'.U.card = st.U.card - 1 := Finset.card_erase_of_mem hvU
          have h3 : 1 ≤ st.U.card := Finset.one_le_card.mpr ⟨v, hvU⟩
          omega
        have hih := ih st' settled' δ' prev' rank' hinv' (by omega)
        have hstep_run :
            (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).runClient st
              (dijkstraInterDiskLoop D r (fuel + 1) settled δ prev) =
            ((dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult st'
                (dijkstraInterDiskLoop D r fuel settled' δ' prev'),
              (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientState st'
                (dijkstraInterDiskLoop D r fuel settled' δ' prev'),
              .closestPair :: .deleteU v :: .insertR v dv ::
                (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientHistory st'
                  (dijkstraInterDiskLoop D r fuel settled' δ' prev')) := by
          simp only [dijkstraInterDiskLoop, StateTransitionSpec.runClient, dynBCPStep,
            score] at hmin ⊢
          rw [hmin]
          simp only [hadj_uv, ↓reduceIte]
          rfl
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa [StateTransitionSpec.clientResult, hstep_run] using hih.1
        · simpa [StateTransitionSpec.clientResult, hstep_run] using hih.2.1
        · simpa [StateTransitionSpec.clientResult, hstep_run] using hih.2.2.1
        · simpa [StateTransitionSpec.clientResult, hstep_run] using hih.2.2.2.1
        · have hlen := hih.2.2.2.2
          have hhist_eq : (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientHistory st
              (dijkstraInterDiskLoop D r (fuel + 1) settled δ prev) =
            .closestPair :: .deleteU v :: .insertR v dv ::
              (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientHistory st'
                (dijkstraInterDiskLoop D r fuel settled' δ' prev') := by
            simp only [StateTransitionSpec.clientHistory, hstep_run]
          rw [hhist_eq]
          simp only [List.length_cons]
          omega
      · have hgt : r < Disk.diskDist (D u) (D v) := lt_of_not_ge hadj_uv
        have hdead : ∀ j' ∈ st.U, ¬ G.Adj u j' := by
          intro j' hj' hadj
          have hle := ((proximityGraph_adj_iff D r u j').mp hadj).2
          linarith [lem6 D δ st.R st.U huR huv_min hgt j' hj']
        set st' : DynBCPState n := ⟨st.R.erase u, st.U, st.δ⟩
        have hinv' : InterDiskInv D r s st' settled δ prev rank := by
          refine ⟨hinv.δ_eq, hinv.s_mem, (Finset.erase_subset u st.R).trans hinv.R_sub,
            hinv.U_eq, ?_, hinv.exact_dist, hinv.prev_s, hinv.prev_tree, hinv.rank_lt⟩
          intro a ha haR b hbU
          by_cases hau : a = u
          · subst hau; exact hdead b hbU
          · exact hinv.dead_no_edge a ha (fun h => haR (Finset.mem_erase.mpr ⟨hau, h⟩)) b hbU
        have hpot : st'.R.card + 2 * st'.U.card + 1 = st.R.card + 2 * st.U.card := by
          have h1 : st'.R.card = st.R.card - 1 := Finset.card_erase_of_mem huR
          have h2 : 1 ≤ st.R.card := Finset.one_le_card.mpr ⟨u, huR⟩
          have h3 : st'.U.card = st.U.card := rfl
          omega
        have hih := ih st' settled δ prev rank hinv' (by omega)
        have hstep_run :
            (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).runClient st
              (dijkstraInterDiskLoop D r (fuel + 1) settled δ prev) =
            ((dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult st'
                (dijkstraInterDiskLoop D r fuel settled δ prev),
              (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientState st'
                (dijkstraInterDiskLoop D r fuel settled δ prev),
              .closestPair :: .deleteR u ::
                (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientHistory st'
                  (dijkstraInterDiskLoop D r fuel settled δ prev)) := by
          simp only [dijkstraInterDiskLoop, StateTransitionSpec.runClient, dynBCPStep,
            score] at hmin ⊢
          rw [hmin]
          simp only [hadj_uv, ↓reduceIte]
          rfl
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa [StateTransitionSpec.clientResult, hstep_run] using hih.1
        · simpa [StateTransitionSpec.clientResult, hstep_run] using hih.2.1
        · simpa [StateTransitionSpec.clientResult, hstep_run] using hih.2.2.1
        · simpa [StateTransitionSpec.clientResult, hstep_run] using hih.2.2.2.1
        · have hlen := hih.2.2.2.2
          have hhist_eq : (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientHistory st
              (dijkstraInterDiskLoop D r (fuel + 1) settled δ prev) =
            .closestPair :: .deleteR u ::
              (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientHistory st'
                (dijkstraInterDiskLoop D r fuel settled δ prev) := by
            simp only [StateTransitionSpec.clientHistory, hstep_run]
          rw [hhist_eq]
          simp only [List.length_cons]
          omega

/-- Full functional specification of `dijkstraInterDisk` for pairwise disjoint disks:
computes exact reachability, exact shortest-path distances, an acyclic shortest-path predecessor
tree, and issues at most `6 * n + 2` dynamic BCP operations. -/
theorem dijkstraInterDisk_spec {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s : Fin n)
    (hdisj : IsPairwiseDisjoint D) :
    let spec := dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))
    let res := spec.clientResult (dynBCPInit n) (dijkstraInterDisk D r s)
    let hist := spec.clientHistory (dynBCPInit n) (dijkstraInterDisk D r s)
    (∀ v : Fin n, v ∈ res.reached ↔ (proximityGraph D r).Reachable s v) ∧
    (∀ v ∈ res.reached, 0 ≤ res.dist v ∧
      ENNReal.ofReal (res.dist v) = optDist (proximityGraph D r) (diskWeightNN D) s v) ∧
    res.prev s = none ∧
    (∃ rk : Fin n → ℕ, ∀ v ∈ res.reached, v ≠ s →
      ∃ p ∈ res.reached, res.prev v = some p ∧ (proximityGraph D r).Adj p v ∧
        res.dist v = res.dist p + Disk.diskDist (D p) (D v) ∧ rk p < rk v) ∧
    hist.length ≤ 6 * n + 2 := by
  set spec := dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))
  set st₁ : DynBCPState n := ⟨{s}, Finset.univ.erase s, fun _ => 0⟩
  have hinv₁ : InterDiskInv D r s st₁ {s} (fun _ => 0) (fun _ => none) (fun _ => 0) := by
    refine ⟨rfl, Finset.mem_singleton_self s, Finset.Subset.rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · ext x; simp [st₁]
    · intro u hu huR; exact absurd hu huR
    · intro u hu
      rcases Finset.mem_singleton.mp hu with rfl
      simp [optDist_self]
    · intro v hv hvs; exact absurd (Finset.mem_singleton.mp hv) hvs
    · intro v _; simp
  have hpot₁ : st₁.R.card + 2 * st₁.U.card + 1 ≤ 2 * n := by
    have hR : st₁.R.card = 1 := Finset.card_singleton s
    have hU : st₁.U.card = n - 1 := by simp [st₁]
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos s).ne'
    omega
  have hloop := dijkstraInterDiskLoop_spec D r s hdisj (2 * n) st₁ {s}
    (fun _ => 0) (fun _ => none) (fun _ => 0) hinv₁ (by omega)
  have hδ_upd : Function.update (fun _ : Fin n => (0 : ℝ)) s 0 = fun _ => 0 := by
    ext x; by_cases hx : x = s <;> simp [hx]
  have hrun : (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).runClient (dynBCPInit n)
        (dijkstraInterDisk D r s) =
      ((dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult st₁
          (dijkstraInterDiskLoop D r (2 * n) {s} (fun _ => 0) (fun _ => none)),
        (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientState st₁
          (dijkstraInterDiskLoop D r (2 * n) {s} (fun _ => 0) (fun _ => none)),
        .deleteU s :: .insertR s 0 ::
          (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientHistory st₁
            (dijkstraInterDiskLoop D r (2 * n) {s} (fun _ => 0) (fun _ => none))) := by
    simp only [dijkstraInterDisk, StateTransitionSpec.runClient, dynBCPStep, dynBCPInit, hδ_upd]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [StateTransitionSpec.clientResult, hrun] using hloop.1
  · simpa [StateTransitionSpec.clientResult, hrun] using hloop.2.1
  · simpa [StateTransitionSpec.clientResult, hrun] using hloop.2.2.1
  · simpa [StateTransitionSpec.clientResult, hrun] using hloop.2.2.2.1
  · have hlen := hloop.2.2.2.2
    have hhist_eq : (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientHistory
        (dynBCPInit n) (dijkstraInterDisk D r s) =
      .deleteU s :: .insertR s 0 ::
        (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientHistory st₁
          (dijkstraInterDiskLoop D r (2 * n) {s} (fun _ => 0) (fun _ => none)) := by
      simp only [StateTransitionSpec.clientHistory, hrun]
    rw [hhist_eq]
    simp only [List.length_cons]
    omega

/-- `CostHoare` triple for `dijkstraInterDisk` under any per-operation charge bound `T`. -/
theorem costHoare_dijkstraInterDisk {n : ℕ} (D : Fin n → Disk) (r : ℝ) (s : Fin n)
    (hdisj : IsPairwiseDisjoint D)
    (charge : DynBCPState n → DynBCPOp n → ℕ) {T : ℕ} (hT : ∀ st o, charge st o ≤ T) :
    (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).CostHoare charge
      (· = dynBCPInit n) (dijkstraInterDisk D r s)
      (fun res _ =>
        (∀ v : Fin n, v ∈ res.reached ↔ (proximityGraph D r).Reachable s v) ∧
        (∀ v ∈ res.reached, 0 ≤ res.dist v ∧
          ENNReal.ofReal (res.dist v) = optDist (proximityGraph D r) (diskWeightNN D) s v) ∧
        res.prev s = none ∧
        (∃ rk : Fin n → ℕ, ∀ v ∈ res.reached, v ≠ s →
          ∃ p ∈ res.reached, res.prev v = some p ∧ (proximityGraph D r).Adj p v ∧
            res.dist v = res.dist p + Disk.diskDist (D p) (D v) ∧ rk p < rk v))
      (fun _ => (6 * n + 2) * T) := by
  set spec := dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))
  rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn]
  have hspec := dijkstraInterDisk_spec D r s hdisj
  refine ⟨fun st hst => ?_, fun st hst => ?_⟩
  · subst hst
    exact ⟨spec.validHistory_of_forall_valid (fun _ _ => trivial) _ _,
      ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩⟩
  · subst hst
    have hvalid := spec.validHistory_of_forall_valid (fun _ _ => trivial) (dynBCPInit n)
      (spec.clientHistory (dynBCPInit n) (dijkstraInterDisk D r s))
    have hcost := spec.totalCost_le_length_mul charge T (fun st o _ => hT st o) hvalid
    exact hcost.trans (Nat.mul_le_mul_right T hspec.2.2.2.2)

/-- **Theorem 3** (`thm:weight1`, `main.tex:697-700`): The shortest-path tree from any starting
disk `D_s` in the proximity graph `G_r` of `n` pairwise disjoint disks in the plane, under
inter-disk distance weights, is constructed in `O(n log^4 n)` time whenever each dynamic BCP
operation has (amortized) charge `O(log^4 n)` (as in Liu [Liu]). -/
theorem weight1 (C : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (fun n : ℕ => (f n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) * (Nat.log 2 n : ℝ) ^ 4) ∧
      ∀ (n : ℕ) (D : Fin n → Disk) (r : ℝ) (s : Fin n)
        (charge : DynBCPState n → DynBCPOp n → ℕ),
        IsPairwiseDisjoint D →
        (∀ st o, charge st o ≤ C * (Nat.log 2 n + 1) ^ 4) →
        (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).CostHoare charge
          (· = dynBCPInit n) (dijkstraInterDisk D r s)
          (fun res _ =>
            (∀ v : Fin n, v ∈ res.reached ↔ (proximityGraph D r).Reachable s v) ∧
            (∀ v ∈ res.reached, 0 ≤ res.dist v ∧
              ENNReal.ofReal (res.dist v) = optDist (proximityGraph D r) (diskWeightNN D) s v) ∧
            res.prev s = none ∧
            (∃ rk : Fin n → ℕ, ∀ v ∈ res.reached, v ≠ s →
              ∃ p ∈ res.reached, res.prev v = some p ∧ (proximityGraph D r).Adj p v ∧
                res.dist v = res.dist p + Disk.diskDist (D p) (D v) ∧ rk p < rk v))
          (fun _ => f n) := by
  let f : ℕ → ℕ := fun n => (6 * n + 2) * (C * (Nat.log 2 n + 1) ^ 4)
  refine ⟨f, ?_, ?_, fun n D r s charge hdisj hcharge => ?_⟩
  · intro a b hab
    have hlog : Nat.log 2 a + 1 ≤ Nat.log 2 b + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right hab) 1
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlog 4))
  · refine IsBigO.of_bound (128 * (C : ℝ)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hL2 : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n := by omega
    have hpow : (Nat.log 2 n + 1) ^ 4 ≤ 16 * (Nat.log 2 n) ^ 4 := by
      calc (Nat.log 2 n + 1) ^ 4
          ≤ (2 * Nat.log 2 n) ^ 4 := Nat.pow_le_pow_left hL2 4
        _ = 16 * (Nat.log 2 n) ^ 4 := by ring
    have h6n : 6 * n + 2 ≤ 8 * n := by omega
    have hnat : f n ≤ 128 * C * (n * (Nat.log 2 n) ^ 4) := by
      simp only [f]
      calc (6 * n + 2) * (C * (Nat.log 2 n + 1) ^ 4)
          ≤ (8 * n) * (C * (16 * (Nat.log 2 n) ^ 4)) :=
            Nat.mul_le_mul h6n (Nat.mul_le_mul_left C hpow)
        _ = 128 * C * (n * (Nat.log 2 n) ^ 4) := by ring
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast hnat
  · exact costHoare_dijkstraInterDisk D r s hdisj charge hcharge

/-! ### Case-1 counterexample when disks overlap under Eq. (2) (`main.tex:594, 598, 633, 658`) -/

private theorem dist_xAxis_pts (x₁ x₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, 0] : Point2D) (WithLp.toLp 2 ![x₂, 0]) = |x₁ - x₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- **Counterexample for non-disjoint disks under unclamped Eq. (2)** (`main.tex:594, 598, 633,
658`): for the three disks `D₀ = ((0,0), 0)`, `D₁ = ((1,0), 1/2)`, `D₂ = ((2,0), 3/4)` and
proximity threshold `r = 1`, `D₁` and `D₂` overlap (`dist(D₁, D₂) = -1/4 < 0`) so edge `(D₁, D₂)`
has clamped weight `0` and the true shortest-path distance from `D₀` to `D₂` is `1/2`, whereas
`dijkstraInterDisk` (Eq. (2) relaxation `δ(D') = δ(D) + dist(D, D')`) computes `δ(D₂) = 1/4 ≠ 1/2`.
This confirms that `IsPairwiseDisjoint D` (stated in `main.tex:150, 543`) is essential for
Theorem 3 (`thm:weight1`). -/
theorem interDisk_counterexample_nonDisjoint :
    ∃ (D : Fin 3 → Disk) (r : ℝ), 0 ≤ r ∧
      ¬ IsPairwiseDisjoint D ∧
      optDist (proximityGraph D r) (diskWeightNN D) 0 2 = ENNReal.ofReal (1 / 2) ∧
      ((dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult
        (dynBCPInit 3) (dijkstraInterDisk D r 0)).dist 2 = 1 / 4 ∧
      ENNReal.ofReal (((dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult
        (dynBCPInit 3) (dijkstraInterDisk D r 0)).dist 2) ≠
        optDist (proximityGraph D r) (diskWeightNN D) 0 2 := by
  let D : Fin 3 → Disk := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨WithLp.toLp 2 ![0, 0], ⟨0, by norm_num⟩⟩
    | ⟨1, _⟩ => ⟨WithLp.toLp 2 ![1, 0], ⟨1 / 2, by norm_num⟩⟩
    | ⟨2, _⟩ => ⟨WithLp.toLp 2 ![2, 0], ⟨3 / 4, by norm_num⟩⟩
  have hd01 : Disk.diskDist (D 0) (D 1) = 1 / 2 := by
    rw [Disk.diskDist_eq_dist]; dsimp only [D]; rw [dist_xAxis_pts]
    change |0 - 1| - (0 : ℝ) - (1 / 2 : ℝ) = 1 / 2; norm_num
  have hd02 : Disk.diskDist (D 0) (D 2) = 5 / 4 := by
    rw [Disk.diskDist_eq_dist]; dsimp only [D]; rw [dist_xAxis_pts]
    change |0 - 2| - (0 : ℝ) - (3 / 4 : ℝ) = 5 / 4; norm_num
  have hd12 : Disk.diskDist (D 1) (D 2) = -1 / 4 := by
    rw [Disk.diskDist_eq_dist]; dsimp only [D]; rw [dist_xAxis_pts]
    change |1 - 2| - (1 / 2 : ℝ) - (3 / 4 : ℝ) = -1 / 4; norm_num
  have hnot_disj : ¬ IsPairwiseDisjoint D := by
    intro h
    have h12 := (isPairwiseDisjoint_iff.mp h) 1 2 (by decide)
    linarith
  have hadj01 : (proximityGraph D 1).Adj 0 1 :=
    (proximityGraph_adj_iff D 1 0 1).mpr ⟨by decide, by linarith⟩
  have hadj12 : (proximityGraph D 1).Adj 1 2 :=
    (proximityGraph_adj_iff D 1 1 2).mpr ⟨by decide, by linarith⟩
  have hnadj02 : ¬ (proximityGraph D 1).Adj 0 2 := by
    intro h
    have := ((proximityGraph_adj_iff D 1 0 2).mp h).2
    linarith
  have hw01 : ((diskWeightNN D 0 1 : ℝ≥0) : ℝ) = 1 / 2 := by
    rw [coe_diskWeightNN, Disk.diskWeight_eq_max, hd01]; norm_num
  have hw12 : ((diskWeightNN D 1 2 : ℝ≥0) : ℝ) = 0 := by
    rw [coe_diskWeightNN, Disk.diskWeight_eq_max, hd12]; norm_num
  have hopt : optDist (proximityGraph D 1) (diskWeightNN D) 0 2 = ENNReal.ofReal (1 / 2) := by
    refine le_antisymm ?_ ?_
    · let w012 : (proximityGraph D 1).Walk 0 2 := .cons hadj01 (.cons hadj12 .nil)
      have hle := optDist_le_walkWeight (diskWeightNN D) w012
      refine hle.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      simp only [w012, walkWeight_cons, walkWeight_nil, NNReal.coe_add, NNReal.coe_zero,
        hw01, hw12]
      norm_num
    · refine le_optDist_of_forall_walk (diskWeightNN D) fun p => ?_
      cases p with
      | @cons _ v _ h0v q =>
        have hv1 : v = 1 := by
          fin_cases v
          · exact absurd h0v ((proximityGraph D 1).loopless.irrefl 0)
          · rfl
          · exact absurd h0v hnadj02
        subst hv1
        rw [walkWeight_cons, ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal, hw01]
        exact le_add_right le_rfl
  set spec := dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))
  have hδ0 : Function.update (fun _ : Fin 3 => (0 : ℝ)) 0 0 = fun _ => 0 := by
    ext x; by_cases hx : x = 0 <;> simp [hx]
  have hmin1 : minByFinset (({0} : Finset (Fin 3)) ×ˢ (Finset.univ.erase (0 : Fin 3)))
      (fun p => (0 : ℝ) + Disk.diskDist (D p.1) (D p.2)) = some (0, 1) := by
    have hne : (({0} : Finset (Fin 3)) ×ˢ (Finset.univ.erase (0 : Fin 3))).Nonempty :=
      ⟨(0, 1), by decide⟩
    obtain ⟨⟨a, b⟩, hmem, hab, hle_all⟩ :=
      exists_minByFinset_of_nonempty hne (fun p => (0 : ℝ) + Disk.diskDist (D p.1) (D p.2))
    have hle := hle_all (0, 1) (by decide)
    have ha0 : a = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp hmem).1
    subst ha0
    have hb1 : b = 1 := by
      have hbU := (Finset.mem_product.mp hmem).2
      fin_cases b
      · exact absurd hbU (by decide)
      · rfl
      · dsimp only at hle; linarith [hd01, hd02]
    subst hb1
    exact hab
  set δ₁ : Fin 3 → ℝ := Function.update (fun _ : Fin 3 => (0 : ℝ)) 1 (1 / 2)
  have hmin2 : minByFinset (({1, 0} : Finset (Fin 3)) ×ˢ ({2} : Finset (Fin 3)))
      (fun p => δ₁ p.1 + Disk.diskDist (D p.1) (D p.2)) = some (1, 2) := by
    have hne : (({1, 0} : Finset (Fin 3)) ×ˢ ({2} : Finset (Fin 3))).Nonempty :=
      ⟨(1, 2), by decide⟩
    obtain ⟨⟨a, b⟩, hmem, hab, hle_all⟩ :=
      exists_minByFinset_of_nonempty hne (fun p => δ₁ p.1 + Disk.diskDist (D p.1) (D p.2))
    have hle := hle_all (1, 2) (by decide)
    have hb2 : b = 2 := Finset.mem_singleton.mp (Finset.mem_product.mp hmem).2
    subst hb2
    have ha1 : a = 1 := by
      have haR := (Finset.mem_product.mp hmem).1
      fin_cases a
      · have hδ10 : δ₁ 0 = 0 := by simp [δ₁]
        have hδ11 : δ₁ 1 = 1 / 2 := by simp [δ₁]
        change δ₁ 0 + Disk.diskDist (D 0) (D 2) ≤ δ₁ 1 + Disk.diskDist (D 1) (D 2) at hle
        rw [hδ10, hδ11, hd02, hd12] at hle; linarith
      · rfl
      · exact absurd haR (by decide)
    subst ha1
    exact hab
  have hU1 : ((Finset.univ.erase (0 : Fin 3)).erase (1 : Fin 3)) = {2} := by decide
  have hU2 : ({2} : Finset (Fin 3)).erase 2 = ∅ := by decide
  have hdist2 : ((dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult
      (dynBCPInit 3) (dijkstraInterDisk D 1 0)).dist 2 = 1 / 4 := by
    have h12_le : Disk.diskDist (D 1) (D 2) ≤ 1 := by linarith
    have h01_le : Disk.diskDist (D 0) (D 1) ≤ 1 := by linarith
    have hstep0 : (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult
          (dynBCPInit 3) (dijkstraInterDisk D 1 0) =
        (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult
          ⟨{0}, Finset.univ.erase 0, fun _ => 0⟩
          (dijkstraInterDiskLoop D 1 6 {0} (fun _ => 0) (fun _ => none)) := by
      simp only [StateTransitionSpec.clientResult, dijkstraInterDisk, StateTransitionSpec.runClient,
        dynBCPStep, dynBCPInit, hδ0]
      rfl
    have hstep1 : (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult
          ⟨{0}, Finset.univ.erase 0, fun _ => 0⟩
          (dijkstraInterDiskLoop D 1 6 {0} (fun _ => 0) (fun _ => none)) =
        (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult ⟨{1, 0}, {2}, δ₁⟩
          (dijkstraInterDiskLoop D 1 5 {1, 0} δ₁ (Function.update (fun _ => none) 1 (some 0))) := by
      unfold StateTransitionSpec.clientResult
      conv_lhs => rw [dijkstraInterDiskLoop]
      simp only [StateTransitionSpec.runClient, dynBCPStep]
      rw [hmin1]
      dsimp only
      simp only [h01_le, ↓reduceIte]
      simp only [StateTransitionSpec.runClient, dynBCPStep, zero_add, hd01, hU1, δ₁]
    have hstep2 : (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult
          ⟨{1, 0}, {2}, δ₁⟩
          (dijkstraInterDiskLoop D 1 5 {1, 0} δ₁ (Function.update (fun _ => none) 1 (some 0))) =
        (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult
          ⟨insert 2 {1, 0}, ∅, Function.update δ₁ 2 (δ₁ 1 + (-1 / 4))⟩
          (dijkstraInterDiskLoop D 1 4 (insert 2 {1, 0})
            (Function.update δ₁ 2 (δ₁ 1 + (-1 / 4)))
            (Function.update (Function.update (fun _ => none) 1 (some 0)) 2 (some 1))) := by
      unfold StateTransitionSpec.clientResult
      conv_lhs => rw [dijkstraInterDiskLoop]
      simp only [StateTransitionSpec.runClient, dynBCPStep]
      rw [hmin2]
      dsimp only
      simp only [h12_le, ↓reduceIte]
      simp only [StateTransitionSpec.runClient, dynBCPStep, hd12, hU2]
    have hstep3 : (dynBCPSpec (fun u v => Disk.diskDist (D u) (D v))).clientResult
          ⟨insert 2 {1, 0}, ∅, Function.update δ₁ 2 (δ₁ 1 + (-1 / 4))⟩
          (dijkstraInterDiskLoop D 1 4 (insert 2 {1, 0})
            (Function.update δ₁ 2 (δ₁ 1 + (-1 / 4)))
            (Function.update (Function.update (fun _ => none) 1 (some 0)) 2 (some 1))) =
        ⟨insert 2 {1, 0}, Function.update δ₁ 2 (δ₁ 1 + (-1 / 4)),
          Function.update (Function.update (fun _ => none) 1 (some 0)) 2 (some 1)⟩ := by
      unfold StateTransitionSpec.clientResult
      conv_lhs => rw [dijkstraInterDiskLoop]
      simp only [StateTransitionSpec.runClient, dynBCPStep, Finset.product_empty,
        minByFinset_empty]
    rw [hstep0, hstep1, hstep2, hstep3]
    simp only [Function.update_self, δ₁, Function.update_self]
    norm_num
  refine ⟨D, 1, by norm_num, hnot_disj, hopt, hdist2, ?_⟩
  rw [hdist2, hopt]
  intro heq
  have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp heq
  norm_num at this

end Papers.arxiv_2307_14663
