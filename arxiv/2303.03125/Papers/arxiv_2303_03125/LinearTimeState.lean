module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I-Cheng Liao, Hsueh-I Lu, "A Simple
   2-Approximation for Maximum-Leaf Spanning Tree", arXiv:2303.03125,
   https://arxiv.org/abs/2303.03125, DOI: https://doi.org/10.1142/S0129054123420029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03125.ApproxRatio
public import Papers.arxiv_2303_03125.LinearTimeLists
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card

/-!
# Section 4 Main-Loop State Invariant, Potential Function, and `W2` Step

This module defines the partial execution trace `PartialTrace`, the Section 4 Word RAM main-loop
invariant `LoopState` together with its termination rank `LoopState.rank` and amortized potential
`LoopState.pot`, the output parent-array decoder `decodeParent`, and proves the `W2`-nonempty case
(`mainStepProg_spec_w2`, Section 4 Case 1) of the main-loop step specification.

## Main definitions

* `Papers.arxiv_2303_03125.decodeParent`: decodes `parent[0 .. n - 1]` into `Fin n → Fin n`.
* `Papers.arxiv_2303_03125.PartialTrace`: partial execution trace of `tree(G)` (Figure 1).
* `Papers.arxiv_2303_03125.LoopState`: Section 4 main-loop state invariant carrying
  `W2`/`W1`/`W0`.

## Main results

* `Papers.arxiv_2303_03125.mainStepProg_spec_w2`: main-loop step preservation, rank decrease, and
  potential drop when `W2` is nonempty (Cases 1a–1c).
-/

public section

namespace Papers.arxiv_2303_03125

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization SimpleGraph
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### 1. Output Parent-Array Decoding and List/Degree Helpers -/

/-- Decode the output parent array `parent[0 .. n - 1]` stored at base address `parentBase` in
memory `mem` into a parent map `Fin n → Fin n`. -/
@[expose] def decodeParent (n parentBase : ℕ) (mem : ℕ → ℕ) : Fin n → Fin n :=
  fun v ↦ if h : mem (parentBase + v.1) < n then ⟨mem (parentBase + v.1), h⟩ else v

/-- Decoded parent index when the stored entry is in bounds. -/
theorem decodeParent_val_of_lt {n parentBase : ℕ} {mem : ℕ → ℕ} {v : Fin n}
    (h : mem (parentBase + v.1) < n) :
    (decodeParent n parentBase mem v).1 = mem (parentBase + v.1) := by
  dsimp only [decodeParent]
  rw [dite_eq_left h]

/-- Decoded parent vertex when the stored entry equals `u.1`. -/
theorem decodeParent_eq_of_eq {n parentBase : ℕ} {mem : ℕ → ℕ} {v u : Fin n}
    (h : mem (parentBase + v.1) = u.1) :
    decodeParent n parentBase mem v = u :=
  Fin.ext ((decodeParent_val_of_lt (h ▸ u.2)).trans h)

private theorem idxOf_lt_of_sublist_pair {α : Type*} [DecidableEq α] {x y : α} :
    ∀ {M : List α}, M.Nodup → [x, y].Sublist M → M.idxOf x < M.idxOf y
  | [], _, hsub => by cases hsub
  | z :: zs, hnd, hsub => by
    have hz_not : z ∉ zs := (List.nodup_cons.mp hnd).1
    have hnd_zs : zs.Nodup := (List.nodup_cons.mp hnd).2
    cases hsub with
    | cons _ hsub' =>
      have hx_mem : x ∈ zs := hsub'.subset (by simp)
      have hy_mem : y ∈ zs := hsub'.subset (by simp)
      have hzx : z ≠ x := fun h ↦ hz_not (h ▸ hx_mem)
      have hzy : z ≠ y := fun h ↦ hz_not (h ▸ hy_mem)
      rw [List.idxOf_cons_ne _ (by simp [hzx]), List.idxOf_cons_ne _ (by simp [hzy])]
      exact Nat.succ_lt_succ (idxOf_lt_of_sublist_pair hnd_zs hsub')
    | cons_cons _ hsub' =>
      have hy_mem : y ∈ zs := hsub'.subset (by simp)
      have hxy : x ≠ y := fun h ↦ hz_not (h ▸ hy_mem)
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (by simp [hxy])]
      exact Nat.zero_lt_succ _

/-- If `pre ++ [u]` is a sublist of a `Nodup` list `M`, then `u` has the largest index in `M`
among all elements of `pre ++ [u]`. -/
theorem idxOf_le_last_of_sublist {α : Type*} [DecidableEq α] {pre M : List α} {u w : α}
    (hnd : M.Nodup) (hsub : (pre ++ [u]).Sublist M) (hw : w ∈ pre ++ [u]) :
    M.idxOf w ≤ M.idxOf u := by
  rcases List.mem_append.mp hw with hwpre | hwu
  · have hpair : [w, u].Sublist (pre ++ [u]) := by
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hwpre
      have h1 : [w].Sublist (a ++ w :: b) := by simp
      exact h1.append (List.Sublist.refl [u])
    exact Nat.le_of_lt (idxOf_lt_of_sublist_pair hnd (hpair.trans hsub))
  · rw [List.mem_singleton.mp hwu]

private theorem idxOf_append_left {α : Type*} [DecidableEq α] :
    ∀ {L R : List α} {x : α}, x ∈ L → (L ++ R).idxOf x = L.idxOf x
  | [], _, _, hx => nomatch hx
  | z :: zs, R, x, hx => by
    rw [List.cons_append]
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [List.idxOf_cons_ne _ (by simp [hzx]), List.idxOf_cons_ne _ (by simp [hzx])]
      have hx' : x ∈ zs := by simpa [eq_comm, hzx] using hx
      rw [idxOf_append_left hx']

private theorem length_le_idxOf_append_right {α : Type*} [DecidableEq α] :
    ∀ {L R : List α} {y : α}, y ∉ L → L.length ≤ (L ++ R).idxOf y
  | [], _, _, _ => Nat.zero_le _
  | z :: zs, R, y, hy => by
    rw [List.cons_append, List.length_cons]
    have hzy : z ≠ y := fun h ↦ hy (h ▸ List.mem_cons_self)
    have hy' : y ∉ zs := fun h ↦ hy (List.mem_cons_of_mem _ h)
    rw [List.idxOf_cons_ne _ (by simp [hzy])]
    exact Nat.succ_le_succ (length_le_idxOf_append_right hy')

/-- Sum of vertex degrees in `G` over a list `L` of vertices. -/
@[expose] noncomputable def degSum {n : ℕ} (G : SimpleGraph (Fin n)) (L : List (Fin n)) : ℕ :=
  (L.map fun x ↦ (G.neighborSet x).ncard).sum

/-- Sum of vertex degrees over all vertices of `G`. -/
@[expose] noncomputable def totalDeg {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  degSum G (List.finRange n)

/-- Sum of degrees of vertices not yet added to `joined`. -/
@[expose] noncomputable def unspannedDeg {n : ℕ} (G : SimpleGraph (Fin n))
    (joined : List (Fin n)) : ℕ :=
  totalDeg G - degSum G joined

/-- Degree sum of the empty list is zero. -/
theorem degSum_nil {n : ℕ} (G : SimpleGraph (Fin n)) : degSum G [] = 0 := rfl

/-- Degree sum over `x :: L`. -/
theorem degSum_cons {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) (L : List (Fin n)) :
    degSum G (x :: L) = (G.neighborSet x).ncard + degSum G L := by
  simp only [degSum, List.map_cons, List.sum_cons]

/-- Degree sum is additive over list concatenation. -/
theorem degSum_append {n : ℕ} (G : SimpleGraph (Fin n)) (L₁ L₂ : List (Fin n)) :
    degSum G (L₁ ++ L₂) = degSum G L₁ + degSum G L₂ := by
  simp only [degSum, List.map_append, List.sum_append]

/-- Degree sum over any duplicate-free list is bounded by `totalDeg G`. -/
theorem degSum_le_totalDeg {n : ℕ} (G : SimpleGraph (Fin n)) {L : List (Fin n)}
    (hnd : L.Nodup) : degSum G L ≤ totalDeg G := by
  classical
  have h1 : degSum G L = ∑ x ∈ L.toFinset, (G.neighborSet x).ncard := by
    unfold degSum
    rw [← List.sum_toFinset _ hnd]
  have h2 : totalDeg G = ∑ x ∈ (Finset.univ : Finset (Fin n)), (G.neighborSet x).ncard := by
    unfold totalDeg degSum
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    congr 1
    ext x
    simp
  rw [h1, h2]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Handshaking lemma: `totalDeg G = 2 * inp.edges.length`. -/
theorem totalDeg_eq_two_mul_edges {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G) :
    totalDeg G = 2 * inp.edges.length := by
  classical
  have h1 : totalDeg G = ∑ x : Fin n, G.degree x := by
    unfold totalDeg degSum
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    have huniv : (List.finRange n).toFinset = Finset.univ := by ext x; simp
    rw [huniv]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree]
  rw [h1, SimpleGraph.sum_degrees_eq_twice_card_edges, length_edges_eq_ncard_edgeSet]
  simp only [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- Algebraic rewrite for the expansion cost sum over a list of newly added vertices. -/
theorem map_cost_sum_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (L : List (Fin n)),
      (L.map fun x ↦ 8 + 13 * (G.neighborSet x).ncard).sum =
        8 * L.length + 13 * degSum G L
  | [] => rfl
  | x :: xs => by
    simp only [degSum, List.map_cons, List.sum_cons, List.length_cons]
    have ih := map_cost_sum_eq G xs
    dsimp only [degSum] at ih
    omega

/-- When `u` has a unique outside neighbor `v`, expanding `u` preserves `v`'s outside
neighbors relative to `T`. -/
theorem outsideNeighbors_expand_singleton {n : ℕ} {G : SimpleGraph (Fin n)}
    {T : G.Subgraph} {u v : Fin n} (hu : u ∈ T.verts)
    (hout : outsideNeighbors G T u = {v}) :
    outsideNeighbors G (expandSubgraph G T u) v = {w : Fin n | w ∉ T.verts ∧ G.Adj v w} := by
  ext w
  rw [mem_outsideNeighbors, verts_expandSubgraph G hu, hout]
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hwT, _⟩, hadj⟩; exact ⟨hwT, hadj⟩
  · rintro ⟨hwT, hadj⟩; exact ⟨⟨hwT, fun h ↦ G.ne_of_adj hadj h.symm⟩, hadj⟩

/-! ### 2. Partial Execution Trace and Section 4 Loop State -/

/-- A partial execution trace of Figure 1 (`tree(G)`) starting at `a`. -/
structure PartialTrace {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) where
  /-- Number of expansion steps executed so far. -/
  steps : ℕ
  /-- Sequence of intermediate subtrees `T^(0), ..., T^(steps)`. -/
  tree : Fin (steps + 1) → G.Subgraph
  /-- Sequence of expanded vertices for steps `0, ..., steps - 1`. -/
  expanded : Fin steps → Fin n
  tree_zero : tree 0 = G.singletonSubgraph a
  tree_succ : ∀ i : Fin steps, tree i.succ = expandSubgraph G (tree i.castSucc) (expanded i)
  /-- Vertices of the current tree listed in the order they joined `V(T)`. -/
  joined : List (Fin n)
  joined_nodup : joined.Nodup
  joined_mem : ∀ v : Fin n, v ∈ joined ↔ v ∈ (tree (Fin.last steps)).verts
  joined_step_lt : ∀ (i : Fin steps) (x y : Fin n),
    x ∈ (tree i.castSucc).verts →
    y ∈ (tree (Fin.last steps)).verts →
    y ∉ (tree i.castSucc).verts →
    joined.idxOf x < joined.idxOf y
  choice_rule : ∀ i : Fin steps,
    ((W2 G (tree i.castSucc)).Nonempty → expanded i ∈ W2 G (tree i.castSucc)) ∧
    (W2 G (tree i.castSucc) = ∅ → (W1 G (tree i.castSucc)).Nonempty →
      expanded i ∈ W1 G (tree i.castSucc)) ∧
    (W2 G (tree i.castSucc) = ∅ → W1 G (tree i.castSucc) = ∅ →
      expanded i ∈ W0 G (tree i.castSucc) ∧
      ∀ v ∈ W0 G (tree i.castSucc), joined.idxOf v ≤ joined.idxOf (expanded i))

/-- Current subtree at the end of a partial execution trace. -/
@[expose] def PartialTrace.curTree {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n}
    (pt : PartialTrace G a) : G.Subgraph :=
  pt.tree (Fin.last pt.steps)

private theorem PartialTrace.verts_mono {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n}
    (pt : PartialTrace G a) :
    ∀ (i j : Fin (pt.steps + 1)), i ≤ j → (pt.tree i).verts ⊆ (pt.tree j).verts := by
  have hstep : ∀ i : Fin pt.steps, (pt.tree i.castSucc).verts ⊆ (pt.tree i.succ).verts := by
    intro i x hx
    rw [pt.tree_succ i]
    exact (le_expandSubgraph G _ _).1 hx
  intro i j hij
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change i ≤ j at hij
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0; exact Set.Subset.rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (by omega) (Nat.le_of_lt_succ hlt)).trans (hstep ⟨j, by omega⟩)

private theorem PartialTrace.root_mem_curTree {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n}
    (pt : PartialTrace G a) : a ∈ pt.curTree.verts := by
  have h0 : a ∈ (pt.tree 0).verts := by rw [pt.tree_zero]; rfl
  exact pt.verts_mono 0 (Fin.last pt.steps) (Fin.zero_le _) h0

/-- Extend a `PartialTrace` by one valid Figure 1 expansion step at `u`, appending `newVerts`. -/
@[expose] def PartialTrace.extend {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n}
    (pt : PartialTrace G a) (u : Fin n) (hu : u ∈ pt.curTree.verts)
    (newVerts : List (Fin n)) (hnd : newVerts.Nodup)
    (hmem : ∀ x : Fin n, x ∈ newVerts ↔ x ∈ outsideNeighbors G pt.curTree u)
    (hrule :
      ((W2 G pt.curTree).Nonempty → u ∈ W2 G pt.curTree) ∧
      (W2 G pt.curTree = ∅ → (W1 G pt.curTree).Nonempty → u ∈ W1 G pt.curTree) ∧
      (W2 G pt.curTree = ∅ → W1 G pt.curTree = ∅ →
        u ∈ W0 G pt.curTree ∧ ∀ v ∈ W0 G pt.curTree, pt.joined.idxOf v ≤ pt.joined.idxOf u)) :
    PartialTrace G a where
  steps := pt.steps + 1
  tree := Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
  expanded := Fin.snoc (α := fun _ ↦ Fin n) pt.expanded u
  tree_zero := by
    change Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
      (Fin.castSucc 0) = _
    rw [Fin.snoc_castSucc, pt.tree_zero]
  tree_succ := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
        (Fin.last (pt.steps + 1)) =
        expandSubgraph G
          (Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
            (Fin.castSucc (Fin.last pt.steps)))
          (Fin.snoc (α := fun _ ↦ Fin n) pt.expanded u (Fin.last pt.steps))
      rw [Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    · change Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
        (Fin.castSucc j.succ) =
        expandSubgraph G
          (Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
            (Fin.castSucc j.castSucc))
          (Fin.snoc (α := fun _ ↦ Fin n) pt.expanded u (Fin.castSucc j))
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, pt.tree_succ j]
  joined := pt.joined ++ newVerts
  joined_nodup := by
    refine List.nodup_append.mpr ⟨pt.joined_nodup, hnd, fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    exact ((hmem x).mp hy).1 ((pt.joined_mem x).mp hx)
  joined_mem := fun v ↦ by
    change v ∈ pt.joined ++ newVerts ↔
      v ∈ (Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
        (Fin.last (pt.steps + 1))).verts
    rw [Fin.snoc_last, verts_expandSubgraph G hu, List.mem_append, pt.joined_mem, hmem]
    rfl
  joined_step_lt := fun i x y hx hy hy_not ↦ by
    change y ∈ (Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
      (Fin.last (pt.steps + 1))).verts at hy
    rw [Fin.snoc_last, verts_expandSubgraph G hu] at hy
    refine Fin.lastCases ?_ (fun j ↦ ?_) i hx hy_not
    · intro hx' hy_not'
      change x ∈ (Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
        (Fin.castSucc (Fin.last pt.steps))).verts at hx'
      change y ∉ (Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
        (Fin.castSucc (Fin.last pt.steps))).verts at hy_not'
      rw [Fin.snoc_castSucc] at hx' hy_not'
      have hx_in : x ∈ pt.joined := (pt.joined_mem x).mpr hx'
      have hy_out : y ∉ pt.joined := fun h ↦ hy_not' ((pt.joined_mem y).mp h)
      rw [idxOf_append_left hx_in]
      exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hx_in)
        (length_le_idxOf_append_right hy_out)
    · intro hx' hy_not'
      change x ∈ (Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
        (Fin.castSucc j.castSucc)).verts at hx'
      change y ∉ (Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
        (Fin.castSucc j.castSucc)).verts at hy_not'
      rw [Fin.snoc_castSucc] at hx' hy_not'
      have hx_cur : x ∈ pt.curTree.verts :=
        pt.verts_mono j.castSucc (Fin.last pt.steps) (Fin.le_last _) hx'
      have hx_in : x ∈ pt.joined := (pt.joined_mem x).mpr hx_cur
      rw [idxOf_append_left hx_in]
      rcases hy with hy_cur | hy_new
      · have hy_in : y ∈ pt.joined := (pt.joined_mem y).mpr hy_cur
        rw [idxOf_append_left hy_in]
        exact pt.joined_step_lt j x y hx' hy_cur hy_not'
      · have hy_out : y ∉ pt.joined := fun h ↦ hy_new.1 ((pt.joined_mem y).mp h)
        exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hx_in)
          (length_le_idxOf_append_right hy_out)
  choice_rule := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change ((W2 G (Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
          (Fin.castSucc (Fin.last pt.steps)))).Nonempty → _) ∧ _
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      refine ⟨hrule.1, hrule.2.1, fun h2 h1 ↦ ⟨(hrule.2.2 h2 h1).1, fun v hv ↦ ?_⟩⟩
      have hv_in : v ∈ pt.joined := (pt.joined_mem v).mpr hv.1
      have hu_in : u ∈ pt.joined := (pt.joined_mem u).mpr hu
      rw [idxOf_append_left hv_in, idxOf_append_left hu_in]
      exact (hrule.2.2 h2 h1).2 v hv
    · change ((W2 G (Fin.snoc (α := fun _ ↦ G.Subgraph) pt.tree (expandSubgraph G pt.curTree u)
          (Fin.castSucc j.castSucc))).Nonempty → _) ∧ _
      simp only [Fin.snoc_castSucc]
      have hcr := pt.choice_rule j
      refine ⟨hcr.1, hcr.2.1, fun h2 h1 ↦ ⟨(hcr.2.2 h2 h1).1, fun v hv ↦ ?_⟩⟩
      have hv_in : v ∈ pt.joined :=
        (pt.joined_mem v).mpr (pt.verts_mono j.castSucc (Fin.last pt.steps) (Fin.le_last _) hv.1)
      have he_in : pt.expanded j ∈ pt.joined :=
        (pt.joined_mem _).mpr
          (pt.verts_mono j.castSucc (Fin.last pt.steps) (Fin.le_last _) (hcr.2.2 h2 h1).1.1)
      rw [idxOf_append_left hv_in, idxOf_append_left he_in]
      exact (hcr.2.2 h2 h1).2 v hv

/-- Current tree of a zero-step partial trace is the root singleton subgraph. -/
theorem PartialTrace.curTree_of_steps_zero {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n}
    (pt : PartialTrace G a) (h0 : pt.steps = 0) : pt.curTree = G.singletonSubgraph a := by
  dsimp only [PartialTrace.curTree]
  have hlast : Fin.last pt.steps = 0 := Fin.ext (by simp [h0])
  rw [hlast, pt.tree_zero]

/-- Extending a partial trace at `u` updates `curTree` to `expandSubgraph G pt.curTree u`. -/
theorem PartialTrace.curTree_extend {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n}
    (pt : PartialTrace G a) (u : Fin n) (hu : u ∈ pt.curTree.verts)
    (newVerts : List (Fin n)) (hnd : newVerts.Nodup)
    (hmem : ∀ x : Fin n, x ∈ newVerts ↔ x ∈ outsideNeighbors G pt.curTree u)
    (hrule :
      ((W2 G pt.curTree).Nonempty → u ∈ W2 G pt.curTree) ∧
      (W2 G pt.curTree = ∅ → (W1 G pt.curTree).Nonempty → u ∈ W1 G pt.curTree) ∧
      (W2 G pt.curTree = ∅ → W1 G pt.curTree = ∅ →
        u ∈ W0 G pt.curTree ∧ ∀ v ∈ W0 G pt.curTree, pt.joined.idxOf v ≤ pt.joined.idxOf u)) :
    (pt.extend u hu newVerts hnd hmem hrule).curTree = expandSubgraph G pt.curTree u := by
  dsimp only [PartialTrace.curTree, PartialTrace.extend]
  exact Fin.snoc_last _ _

/-- Extending a partial trace appends `newVerts` to `joined`. -/
theorem PartialTrace.joined_extend {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n}
    (pt : PartialTrace G a) (u : Fin n) (hu : u ∈ pt.curTree.verts)
    (newVerts : List (Fin n)) (hnd : newVerts.Nodup)
    (hmem : ∀ x : Fin n, x ∈ newVerts ↔ x ∈ outsideNeighbors G pt.curTree u)
    (hrule :
      ((W2 G pt.curTree).Nonempty → u ∈ W2 G pt.curTree) ∧
      (W2 G pt.curTree = ∅ → (W1 G pt.curTree).Nonempty → u ∈ W1 G pt.curTree) ∧
      (W2 G pt.curTree = ∅ → W1 G pt.curTree = ∅ →
        u ∈ W0 G pt.curTree ∧ ∀ v ∈ W0 G pt.curTree, pt.joined.idxOf v ≤ pt.joined.idxOf u)) :
    (pt.extend u hu newVerts hnd hmem hrule).joined = pt.joined ++ newVerts :=
  rfl

/-- Promote a complete partial execution trace (`curTree.verts = Set.univ`) to a full
`TreeAlgoTrace`. -/
@[expose] def PartialTrace.toTreeAlgoTrace {n : ℕ} {G : SimpleGraph (Fin n)} {a : Fin n}
    (pt : PartialTrace G a) (hdeg : 2 ≤ (G.neighborSet a).ncard)
    (hlast : pt.curTree.verts = Set.univ) : TreeAlgoTrace G a where
  deg_root_ge_two := hdeg
  steps := pt.steps
  tree := pt.tree
  expanded := pt.expanded
  tree_zero := pt.tree_zero
  tree_succ := pt.tree_succ
  verts_last := hlast
  joinOrder := fun v ↦ pt.joined.idxOf v
  joinOrder_injective := fun x y hxy ↦ by
    dsimp only at hxy
    dsimp only [PartialTrace.curTree] at hlast
    have hx : x ∈ pt.joined := (pt.joined_mem x).mpr (by rw [hlast]; trivial)
    have hy : y ∈ pt.joined := (pt.joined_mem y).mpr (by rw [hlast]; trivial)
    have hlt : pt.joined.idxOf x < pt.joined.length := List.idxOf_lt_length_iff.mpr hx
    have h1 := List.getElem_idxOf hlt
    have h2 := List.getElem_idxOf (hxy ▸ hlt)
    calc
      x = pt.joined[pt.joined.idxOf x]'hlt := h1.symm
      _ = pt.joined[pt.joined.idxOf y]'(hxy ▸ hlt) := by simp [hxy]
      _ = y := h2
  joinOrder_step_lt := fun i x y hx hy ↦
    pt.joined_step_lt i x y hx (by dsimp only [PartialTrace.curTree] at hlast; rw [hlast]; trivial)
      hy
  choice_rule := pt.choice_rule

/-- Complete Section 4 main-loop state invariant carrying the active partial trace `pt` and the
three waiting-list slices `q2`, `q1`, `q0` explicitly for direct rank/potential calculation. -/
structure LoopState {n : ℕ} {G : SimpleGraph (Fin n)} (inp : GraphInput G)
    (c : WramCtx) (a : Fin n) (active : ℕ) (s : Memory.State) where
  /-- Active partial execution trace of Figure 1. -/
  pt : PartialTrace G a
  /-- Active queue slice `W₂[w2Head .. w2Tail)` in FIFO order. -/
  q2 : List (Fin n)
  /-- Active queue slice `W₁[w1Head .. w1Tail)` in FIFO order. -/
  q1 : List (Fin n)
  /-- Active stack slice `W₀[0 .. w0Top)` from bottom to top. -/
  q0 : List (Fin n)
  active_le : active ≤ 1
  static_inv : StaticGraphInv inp c s
  dyn_inv : DynUInv inp c pt.curTree.verts s
  parent_lt : ∀ x ∈ pt.curTree.verts, s.mem (parentAddr c x.1) < n
  parent_mem : ∀ x ∈ pt.curTree.verts,
    ∀ (h : s.mem (parentAddr c x.1) < n), (⟨s.mem (parentAddr c x.1), h⟩ : Fin n) ∈ pt.curTree.verts
  parent_adj : ∀ x y : Fin n,
    pt.curTree.Adj x y ↔
      x ≠ y ∧ x ∈ pt.curTree.verts ∧ y ∈ pt.curTree.verts ∧
      (s.mem (parentAddr c x.1) = y.1 ∨ s.mem (parentAddr c y.1) = x.1)
  w2t_eq : s.mem (w2TailAddr c) + 1 = pt.joined.length
  w2h_le : s.mem (w2HeadAddr c) ≤ s.mem (w2TailAddr c)
  w1t_le : s.mem (w1TailAddr c) ≤ s.mem (w2HeadAddr c)
  w1h_le : s.mem (w1HeadAddr c) ≤ s.mem (w1TailAddr c)
  w0t_le : s.mem (w0TopAddr c) ≤ s.mem (w1HeadAddr c)
  q2_len : q2.length = s.mem (w2TailAddr c) - s.mem (w2HeadAddr c)
  q2_arr : ∀ (i : ℕ) (hi : i < q2.length),
    s.mem (w2ArrAddr c (s.mem (w2HeadAddr c) + i)) = (q2[i]'hi).1
  q1_len : q1.length = s.mem (w1TailAddr c) - s.mem (w1HeadAddr c)
  q1_arr : ∀ (i : ℕ) (hi : i < q1.length),
    s.mem (w1ArrAddr c (s.mem (w1HeadAddr c) + i)) = (q1[i]'hi).1
  q0_len : q0.length = s.mem (w0TopAddr c)
  q0_arr : ∀ (i : ℕ) (hi : i < q0.length), s.mem (w0ArrAddr c i) = (q0[i]'hi).1
  sublist_joined : (q0 ++ q1 ++ q2).Sublist pt.joined
  covered : ∀ x ∈ pt.curTree.verts,
    0 < (outsideNeighbors G pt.curTree x).ncard → x ∈ q0 ++ q1 ++ q2
  q1_deg : ∀ x ∈ q1, (outsideNeighbors G pt.curTree x).ncard ≤ 1
  q0_spec : ∀ x ∈ q0,
    (outsideNeighbors G pt.curTree x).ncard ≤ 1 ∧
    ∀ v ∈ outsideNeighbors G pt.curTree x, {w : Fin n | w ∉ pt.curTree.verts ∧ G.Adj v w}.ncard ≤ 1
  inactive_empty : active = 0 → q2 = [] ∧ q1 = [] ∧ q0 = []

/-- Strictly decreasing termination rank for the Section 4 main loop. -/
@[expose] def LoopState.rank {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {a : Fin n} {active : ℕ} {s : Memory.State}
    (st : LoopState inp c a active s) : ℕ :=
  active + 4 * (n - st.pt.joined.length) + 3 * st.q2.length + 2 * st.q1.length + st.q0.length

/-- Amortized linear-time potential function for the Section 4 main loop. -/
@[expose] noncomputable def LoopState.pot {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {a : Fin n} {active : ℕ} {s : Memory.State}
    (st : LoopState inp c a active s) : ℕ :=
  14 * st.rank + 13 * unspannedDeg G st.pt.joined

/-- The joined vertex list has length at most `n`. -/
theorem LoopState.joined_length_le {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {a : Fin n} {active : ℕ} {s : Memory.State}
    (st : LoopState inp c a active s) : st.pt.joined.length ≤ n := by
  have := st.pt.joined_nodup.length_le_card
  simpa [Fintype.card_fin] using this

/-- The active flag is bounded above by the loop termination rank. -/
theorem LoopState.active_le_rank {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {a : Fin n} {active : ℕ} {s : Memory.State}
    (st : LoopState inp c a active s) : active ≤ st.rank := by
  dsimp only [LoopState.rank]; omega

/-- Initial rank bound after expanding the root into `q2` (`q1 = q0 = []`). -/
theorem LoopState.rank_le_of_init {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {a : Fin n} {s : Memory.State}
    (st : LoopState inp c a 1 s) (hq1 : st.q1 = []) (hq0 : st.q0 = [])
    (hj : st.pt.joined.length = 1 + st.q2.length) :
    st.rank ≤ 4 * n + 1 := by
  have hle := st.joined_length_le
  dsimp only [LoopState.rank]
  rw [hq1, hq0, List.length_nil]
  omega

/-- Upper bound on `st.pot` from a rank bound `st.rank ≤ r`. -/
theorem LoopState.pot_le_of_rank_le {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {a : Fin n} {active r : ℕ} {s : Memory.State}
    (st : LoopState inp c a active s) (hr : st.rank ≤ r) :
    st.pot ≤ 14 * r + 13 * (totalDeg G - degSum G st.pt.joined) := by
  dsimp only [LoopState.pot, unspannedDeg]
  omega

/-- Strict rank decrease and amortized potential drop when `joined` is unchanged. -/
theorem LoopState.rank_lt_and_pot_le_of_same_joined {n : ℕ} {G : SimpleGraph (Fin n)}
    {inp : GraphInput G} {c : WramCtx} {a : Fin n} {active active' cost : ℕ}
    {s s' : Memory.State} (st : LoopState inp c a active s) (st' : LoopState inp c a active' s')
    (hj : st'.pt.joined = st.pt.joined)
    (hlt : active' + 3 * st'.q2.length + 2 * st'.q1.length + st'.q0.length <
      active + 3 * st.q2.length + 2 * st.q1.length + st.q0.length)
    (hcost : cost ≤ 14 * ((active + 3 * st.q2.length + 2 * st.q1.length + st.q0.length) -
      (active' + 3 * st'.q2.length + 2 * st'.q1.length + st'.q0.length))) :
    st'.rank < st.rank ∧ cost + st'.pot ≤ st.pot := by
  dsimp only [LoopState.pot, LoopState.rank]
  rw [hj]
  omega

/-- Strict rank decrease and amortized potential drop when `joined` extends by `nv`. -/
theorem LoopState.rank_lt_and_pot_le_of_extend {n : ℕ} {G : SimpleGraph (Fin n)}
    {inp : GraphInput G} {c : WramCtx} {a : Fin n} {active active' cost : ℕ}
    {s s' : Memory.State} (st : LoopState inp c a active s) (st' : LoopState inp c a active' s')
    {nv : List (Fin n)} (hj : st'.pt.joined = st.pt.joined ++ nv)
    (hlt : active' + 3 * st'.q2.length + 2 * st'.q1.length + st'.q0.length <
      active + 4 * nv.length + 3 * st.q2.length + 2 * st.q1.length + st.q0.length)
    (hcost : cost ≤ 14 * ((active + 4 * nv.length + 3 * st.q2.length + 2 * st.q1.length +
        st.q0.length) -
      (active' + 3 * st'.q2.length + 2 * st'.q1.length + st'.q0.length)) + 13 * degSum G nv) :
    st'.rank < st.rank ∧ cost + st'.pot ≤ st.pot := by
  have hlen : st.pt.joined.length + nv.length ≤ n := by
    have := st'.joined_length_le
    rw [hj, List.length_append] at this
    exact this
  have hdeg : degSum G st.pt.joined + degSum G nv ≤ totalDeg G := by
    have := degSum_le_totalDeg G st'.pt.joined_nodup
    rw [hj, degSum_append] at this
    exact this
  dsimp only [LoopState.pot, LoopState.rank, unspannedDeg]
  rw [hj, List.length_append, degSum_append]
  omega

/-- When the `W2` queue is empty, `W2 G st.pt.curTree` is empty. -/
theorem LoopState.W2_empty_of_q2_nil {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {a : Fin n} {active : ℕ} {s : Memory.State}
    (st : LoopState inp c a active s) (hq2 : st.q2 = []) : W2 G st.pt.curTree = ∅ := by
  ext x
  simp only [mem_W2_iff, Set.mem_empty_iff_false, iff_false, not_and, not_le]
  intro hx
  by_contra hge
  push Not at hge
  have hmem := st.covered x hx (by omega)
  rw [hq2, List.append_nil, List.mem_append] at hmem
  rcases hmem with h0 | h1
  · have := (st.q0_spec x h0).1; omega
  · have := st.q1_deg x h1; omega

/-- When both `W2` and `W1` queues are empty, `W1 G st.pt.curTree` is empty. -/
theorem LoopState.W1_empty_of_q2_q1_nil {n : ℕ} {G : SimpleGraph (Fin n)}
    {inp : GraphInput G} {c : WramCtx} {a : Fin n} {active : ℕ} {s : Memory.State}
    (st : LoopState inp c a active s) (hq2 : st.q2 = []) (hq1 : st.q1 = []) :
    W1 G st.pt.curTree = ∅ := by
  ext x
  simp only [mem_W1_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx, hcard1, v, hv, hge2⟩
  have hmem := st.covered x hx (by omega)
  rw [hq2, hq1, List.append_nil, List.append_nil] at hmem
  have hout_eq : outsideNeighbors G st.pt.curTree x = {v} := by
    have hsub : {v} ⊆ outsideNeighbors G st.pt.curTree x := Set.singleton_subset_iff.mpr hv
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard1, Set.ncard_singleton])
      (Set.toFinite _)).symm
  rw [outsideNeighbors_expand_singleton hx hout_eq] at hge2
  have hle1 := (st.q0_spec x hmem).2 v hv
  omega

/-- When all three waiting lists are empty on a connected graph `G`, `curTree` spans `G`. -/
theorem LoopState.verts_univ_of_empty {n : ℕ} {G : SimpleGraph (Fin n)}
    {inp : GraphInput G} {c : WramCtx} {a : Fin n} {active : ℕ} {s : Memory.State}
    (hG : G.Connected) (st : LoopState inp c a active s)
    (hq2 : st.q2 = []) (hq1 : st.q1 = []) (hq0 : st.q0 = []) :
    st.pt.curTree.verts = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  by_contra hv_not
  have hreach : G.Reachable a v := hG a v
  obtain ⟨p⟩ := hreach
  have hex : ∃ x ∈ st.pt.curTree.verts, ∃ y ∉ st.pt.curTree.verts, G.Adj x y := by
    have haux : ∀ {u w : Fin n} (q : G.Walk u w),
        u ∈ st.pt.curTree.verts → w ∉ st.pt.curTree.verts →
        ∃ x ∈ st.pt.curTree.verts, ∃ y ∉ st.pt.curTree.verts, G.Adj x y := by
      intro u w q
      induction q with
      | nil => intro hu hw; exact (hw hu).elim
      | @cons u' z w' hadj q' ih =>
        intro hu' hw'
        by_cases hz : z ∈ st.pt.curTree.verts
        · exact ih hz hw'
        · exact ⟨u', hu', z, hz, hadj⟩
    exact haux p st.pt.root_mem_curTree hv_not
  obtain ⟨x, hx, y, hy, hadj⟩ := hex
  have hpos : 0 < (outsideNeighbors G st.pt.curTree x).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, hy, hadj⟩
  have hmem := st.covered x hx hpos
  simp [hq2, hq1, hq0] at hmem

/-- Capacity bound ensuring `w2Tail + |V_T(u)| ≤ n` before calling `expandProg`. -/
theorem LoopState.hw2t_expand {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {a : Fin n} {active : ℕ} {s : Memory.State}
    (st : LoopState inp c a active s) (u : Fin n) :
    s.mem (w2TailAddr c) + {x : Fin n | x ∉ st.pt.curTree.verts ∧ G.Adj u x}.ncard ≤ n := by
  classical
  have hdisj : Disjoint st.pt.curTree.verts {x : Fin n | x ∉ st.pt.curTree.verts ∧ G.Adj u x} :=
    Set.disjoint_left.mpr fun _ hx h2 ↦ h2.1 hx
  have hcard_T : st.pt.curTree.verts.ncard = st.pt.joined.length := by
    have hset : st.pt.joined.toFinset = st.pt.curTree.verts.toFinset := by
      ext x
      rw [List.mem_toFinset, Set.mem_toFinset, st.pt.joined_mem]
      rfl
    rw [Set.ncard_eq_toFinset_card', ← hset, List.toFinset_card_of_nodup st.pt.joined_nodup]
  have hunion : (st.pt.curTree.verts ∪ {x : Fin n | x ∉ st.pt.curTree.verts ∧ G.Adj u x}).ncard ≤
      n := by
    calc
      (st.pt.curTree.verts ∪ {x : Fin n | x ∉ st.pt.curTree.verts ∧ G.Adj u x}).ncard ≤
          (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = n := by rw [Set.ncard_univ, Nat.card_fin]
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hcard_T] at hunion
  have hw2 := st.w2t_eq
  omega

/-- Helper updating the `parent` invariant after a valid `expandProg` step. -/
theorem parent_inv_after_expand {n : ℕ} {G : SimpleGraph (Fin n)} {c : WramCtx}
    {T : G.Subgraph} {u : Fin n} {s s' : Memory.State} (hu : u ∈ T.verts)
    (hplt : ∀ x ∈ T.verts, s.mem (parentAddr c x.1) < n)
    (hpmem : ∀ x ∈ T.verts, ∀ (h : s.mem (parentAddr c x.1) < n),
      (⟨s.mem (parentAddr c x.1), h⟩ : Fin n) ∈ T.verts)
    (hpadj : ∀ x y : Fin n, T.Adj x y ↔
      x ≠ y ∧ x ∈ T.verts ∧ y ∈ T.verts ∧
      (s.mem (parentAddr c x.1) = y.1 ∨ s.mem (parentAddr c y.1) = x.1))
    (hnew : ∀ x ∈ outsideNeighbors G T u, s'.mem (parentAddr c x.1) = u.1)
    (hold : ∀ x : Fin n, x ∉ outsideNeighbors G T u →
      s'.mem (parentAddr c x.1) = s.mem (parentAddr c x.1)) :
    (∀ x ∈ (expandSubgraph G T u).verts, s'.mem (parentAddr c x.1) < n) ∧
    (∀ x ∈ (expandSubgraph G T u).verts, ∀ (h : s'.mem (parentAddr c x.1) < n),
      (⟨s'.mem (parentAddr c x.1), h⟩ : Fin n) ∈ (expandSubgraph G T u).verts) ∧
    (∀ x y : Fin n, (expandSubgraph G T u).Adj x y ↔
      x ≠ y ∧ x ∈ (expandSubgraph G T u).verts ∧ y ∈ (expandSubgraph G T u).verts ∧
      (s'.mem (parentAddr c x.1) = y.1 ∨ s'.mem (parentAddr c y.1) = x.1)) := by
  have hv_eq := verts_expandSubgraph G hu
  have hplt' : ∀ x ∈ (expandSubgraph G T u).verts, s'.mem (parentAddr c x.1) < n := by
    intro x hx
    rw [hv_eq] at hx
    rcases hx with hxT | hxout
    · rw [hold x (fun h ↦ h.1 hxT)]; exact hplt x hxT
    · rw [hnew x hxout]; exact u.2
  refine ⟨hplt', ?_, ?_⟩
  · intro x hx hlt
    rw [hv_eq] at hx ⊢
    rcases hx with hxT | hxout
    · have heq := hold x (fun h ↦ h.1 hxT)
      have h1 : (⟨s'.mem (parentAddr c x.1), hlt⟩ : Fin n) =
          ⟨s.mem (parentAddr c x.1), hplt x hxT⟩ := Fin.ext heq
      rw [h1]
      exact Or.inl (hpmem x hxT (hplt x hxT))
    · have h1 : (⟨s'.mem (parentAddr c x.1), hlt⟩ : Fin n) = u := Fin.ext (hnew x hxout)
      rw [h1]
      exact Or.inl hu
  · intro x y
    rw [adj_expandSubgraph G hu, hv_eq]
    by_cases hxT : x ∈ T.verts <;> by_cases hyT : y ∈ T.verts
    · have hxn : x ∉ outsideNeighbors G T u := fun h ↦ h.1 hxT
      have hyn : y ∉ outsideNeighbors G T u := fun h ↦ h.1 hyT
      rw [hold x hxn, hold y hyn, hpadj x y]
      simp [hxT, hyT]
    · constructor
      · rintro (hT | ⟨hxu, _, hadj⟩ | ⟨hyu, _, _⟩)
        · exact (hyT (T.edge_vert hT.symm)).elim
        · have hyo : y ∈ outsideNeighbors G T u := ⟨hyT, hxu ▸ hadj⟩
          exact ⟨fun h ↦ hyT (h ▸ hxT), Or.inl hxT, Or.inr hyo, Or.inr (hxu ▸ hnew y hyo)⟩
        · exact (hyT (hyu ▸ hu)).elim
      · rintro ⟨_, _, hyT' | hyo, hpx | hpy⟩
        · exact (hyT hyT').elim
        · exact (hyT hyT').elim
        · exfalso
          have hpm := hpmem x hxT (hplt x hxT)
          have hpx' : s.mem (parentAddr c x.1) = y.1 := by
            rw [← hold x (fun h ↦ h.1 hxT)]; exact hpx
          have hy_eq : (⟨s.mem (parentAddr c x.1), hplt x hxT⟩ : Fin n) = y := Fin.ext hpx'
          exact hyT (hy_eq ▸ hpm)
        · have hxu : x = u := Fin.ext ((hnew y hyo).symm.trans hpy).symm
          exact Or.inr (Or.inl ⟨hxu, hyT, hyo.2⟩)
    · constructor
      · rintro (hT | ⟨hxu, _, _⟩ | ⟨hyu, _, hadj⟩)
        · exact (hxT (T.edge_vert hT)).elim
        · exact (hxT (hxu ▸ hu)).elim
        · have hxo : x ∈ outsideNeighbors G T u := ⟨hxT, hyu ▸ hadj⟩
          exact ⟨fun h ↦ hxT (h ▸ hyT), Or.inr hxo, Or.inl hyT, Or.inl (hyu ▸ hnew x hxo)⟩
      · rintro ⟨_, hxT' | hxo, _, hpx | hpy⟩
        · exact (hxT hxT').elim
        · exact (hxT hxT').elim
        · have hyu : y = u := Fin.ext ((hnew x hxo).symm.trans hpx).symm
          exact Or.inr (Or.inr ⟨hyu, hxT, hxo.2⟩)
        · exfalso
          have hpm := hpmem y hyT (hplt y hyT)
          have hpy' : s.mem (parentAddr c y.1) = x.1 := by
            rw [← hold y (fun h ↦ h.1 hyT)]; exact hpy
          have hx_eq : (⟨s.mem (parentAddr c y.1), hplt y hyT⟩ : Fin n) = x := Fin.ext hpy'
          exact hxT (hx_eq ▸ hpm)
    · constructor
      · rintro (hT | ⟨hxu, _, _⟩ | ⟨hyu, _, _⟩)
        · exact (hxT (T.edge_vert hT)).elim
        · exact (hxT (hxu ▸ hu)).elim
        · exact (hyT (hyu ▸ hu)).elim
      · rintro ⟨_, hxT' | hxo, hyT' | hyo, hpx | hpy⟩
        · exact (hxT hxT').elim
        · exact (hxT hxT').elim
        · exact (hxT hxT').elim
        · exact (hxT hxT').elim
        · exact (hyT hyT').elim
        · exact (hyT hyT').elim
        · exact (hyT (Fin.ext ((hnew x hxo).symm.trans hpx) ▸ hu)).elim
        · exact (hxT (Fin.ext ((hnew y hyo).symm.trans hpy) ▸ hu)).elim

/-! ### 3. Main-Loop Step Specification (`mainStepProg_spec`) -/

/-- Updating a single queue header pointer (`w2Head`, `w1Head`, or `w0Top`) preserves all graph
invariants (`StaticGraphInv`, `DynUInv`), `parent`, and queue arrays. -/
theorem single_ptr_update_preserves {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {S : Set (Fin n)} {s : Memory.State} (hs : StaticGraphInv inp c s)
    (hd : DynUInv inp c S s) {ptr val : ℕ} (hptr_lo : c.sb ≤ ptr) (hptr : ptr < c.sb + 16) :
    let s1 : Memory.State := ⟨Function.update s.mem ptr val, s.frontier⟩
    StaticGraphInv inp c s1 ∧ DynUInv inp c S s1 ∧
    (∀ a, c.sb + 16 ≤ a → s1.mem a = s.mem a) := by
  refine ⟨hs.congr_immutable fun a ha ↦ ?_, hd.congr_u fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · exact Function.update_of_ne (by
      simp only [immutableAddr_iff] at ha
      rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega) _ _
  · exact Function.update_of_ne (by
      simp only [vertexAddr_offsets, halfEdgeAddr_offsets, scratchSize_eq_add] at ha
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) _ _
  · exact Function.update_of_ne (by omega) _ _


/-- One step of `mainStepProg` when `W2` is nonempty (`st.q2 = u :: q2'`, Section 4 Case 1):
preserves `LoopState`, establishes `MainStepExpandSafe`, strictly decreases `st.rank`, and drops
`st.pot` by at least `memoryCost (mainStepProg (c, active)) s`. -/
theorem mainStepProg_spec_w2 {n : ℕ} {G : SimpleGraph (Fin n)} {inp : GraphInput G}
    {c : WramCtx} {a : Fin n} {active : ℕ} {s : Memory.State}
    (st : LoopState inp c a active s) (hact : active ≠ 0)
    {u : Fin n} {q2' : List (Fin n)} (hq2 : st.q2 = u :: q2') :
    let active' := (Memory.spec 0).clientResult s (mainStepProg (c, active))
    let s' := (Memory.spec 0).clientState s (mainStepProg (c, active))
    MainStepExpandSafe c s ∧
    ∃ st' : LoopState inp c a active' s',
      st'.rank < st.rank ∧
      memoryCost (mainStepProg (c, active)) s + st'.pot ≤ st.pot := by
  have hn := st.static_inv.n_eq
  have hm := st.static_inv.m_eq
  have hact1 : active = 1 := by have := st.active_le; omega
  have hjoined_le : st.pt.joined.length ≤ n := st.joined_length_le
  have hw2t_lt : s.mem (w2TailAddr c) < n := by have := st.w2t_eq; omega
  have hw2h_lt : s.mem (w2HeadAddr c) < n := by have := st.w2h_le; omega
  have hw1t_lt : s.mem (w1TailAddr c) < n := by have := st.w1t_le; omega
  have hw1h_lt : s.mem (w1HeadAddr c) < n := by have := st.w1h_le; omega
  have hw0t_lt : s.mem (w0TopAddr c) < n := by have := st.w0t_le; omega
  -- Case 1: `W2` is nonempty (`w2h < w2t ∧ w2h < c.n`).
  have hcond1 : s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n := by
    have := st.q2_len; rw [hq2, List.length_cons] at this; have := st.w2h_le; omega
  have hu_read : s.mem (w2ArrAddr c (s.mem (w2HeadAddr c))) = u.1 := by
    have := st.q2_arr 0 (by rw [hq2]; simp)
    simpa [hq2] using this
  have hu_in_T : u ∈ st.pt.curTree.verts := by
    have hmem : u ∈ st.q0 ++ st.q1 ++ st.q2 := by simp [hq2]
    exact (st.pt.joined_mem u).mp (st.sublist_joined.subset hmem)
  let s1 : Memory.State := ⟨Function.update s.mem (w2HeadAddr c) (s.mem (w2HeadAddr c) + 1),
    s.frontier⟩
  obtain ⟨hs1, hd1, hpres1⟩ := single_ptr_update_preserves st.static_inv st.dyn_inv
    (ptr := w2HeadAddr c) (val := s.mem (w2HeadAddr c) + 1)
    (by simp only [headerAddr_offsets]; omega) (by simp only [headerAddr_offsets]; omega)
  have hdeg_s1 : s1.mem (uDegAddr c u.1) = (outsideNeighbors G st.pt.curTree u).ncard := by
    rw [hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
    exact st.dyn_inv.uDeg_eq_outsideNeighbors u
  have hu_lt_c : u.1 < c.n := by omega
  by_cases hdeg1 : s1.mem (uDegAddr c u.1) = 1
  · -- Case 1a: `deg = 1`, move `u` from `W2` to `W1`.
    obtain ⟨hsafe, hres_eq, hst_eq, hcost⟩ :=
      mainStepProg_eval_w2_deg1 (active := active) hcond1 hu_read hu_lt_c hdeg1 (by omega)
    let s' := (Memory.spec 0).clientState s (mainStepProg (c, active))
    let t1 := s.mem (w1TailAddr c)
    have ht1_lt : t1 < c.n := by omega
    have hs'_eq : ∀ a : ℕ, s'.mem a =
        if a = w1TailAddr c then t1 + 1
        else if a = w1ArrAddr c t1 then u.1
        else if a = w2HeadAddr c then s.mem (w2HeadAddr c) + 1
        else s.mem a := fun a ↦ by
      dsimp only [s', t1]; rw [hst_eq]; simp only [Function.update_apply]
    have hw2h' : s'.mem (w2HeadAddr c) = s.mem (w2HeadAddr c) + 1 := by
      rw [hs'_eq]; simp only [headerAddr_offsets, vertexAddr_offsets]
      repeat (rw [ite_eq_right (by omega)])
      rw [ite_true]
    have hw2t' : s'.mem (w2TailAddr c) = s.mem (w2TailAddr c) := by
      rw [hs'_eq]; simp only [headerAddr_offsets, vertexAddr_offsets]
      repeat (rw [ite_eq_right (by omega)])
    have hw1h' : s'.mem (w1HeadAddr c) = s.mem (w1HeadAddr c) := by
      rw [hs'_eq]; simp only [headerAddr_offsets, vertexAddr_offsets]
      repeat (rw [ite_eq_right (by omega)])
    have hw1t' : s'.mem (w1TailAddr c) = s.mem (w1TailAddr c) + 1 := by
      rw [hs'_eq, ite_eq_left rfl]
    have hw0t' : s'.mem (w0TopAddr c) = s.mem (w0TopAddr c) := by
      rw [hs'_eq]; simp only [headerAddr_offsets, vertexAddr_offsets]
      repeat (rw [ite_eq_right (by omega)])
    have hpres_par : ∀ x : Fin n, s'.mem (parentAddr c x.1) = s.mem (parentAddr c x.1) :=
      fun x ↦ by
        rw [hs'_eq]; simp only [headerAddr_offsets, vertexAddr_offsets]
        repeat (rw [ite_eq_right (by omega)])
    have hlist_eq : st.q0 ++ (st.q1 ++ [u]) ++ q2' = st.q0 ++ st.q1 ++ st.q2 := by
      rw [hq2]; simp [List.append_assoc]
    let st' : LoopState inp c a 1 s' :=
      { pt := st.pt
        q2 := q2'
        q1 := st.q1 ++ [u]
        q0 := st.q0
        active_le := le_rfl
        static_inv := st.static_inv.congr_immutable fun a ha ↦ by
          rw [hs'_eq a]
          simp only [headerAddr_offsets, vertexAddr_offsets, immutableAddr_iff] at ha ⊢
          rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> repeat (rw [ite_eq_right (by omega)])
        dyn_inv := st.dyn_inv.congr_u fun a ha ↦ by
          rw [hs'_eq a]
          simp only [headerAddr_offsets, vertexAddr_offsets, halfEdgeAddr_offsets,
            scratchSize_eq_add] at ha ⊢
          rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> repeat (rw [ite_eq_right (by omega)])
        parent_lt := fun x hx ↦ by rw [hpres_par]; exact st.parent_lt x hx
        parent_mem := fun x hx h ↦ by
          have heq : (⟨s'.mem (parentAddr c x.1), h⟩ : Fin n) =
              ⟨s.mem (parentAddr c x.1), st.parent_lt x hx⟩ := Fin.ext (hpres_par x)
          rw [heq]; exact st.parent_mem x hx _
        parent_adj := fun x y ↦ by rw [hpres_par, hpres_par]; exact st.parent_adj x y
        w2t_eq := by rw [hw2t']; exact st.w2t_eq
        w2h_le := by rw [hw2h', hw2t']; omega
        w1t_le := by rw [hw1t', hw2h']; have := st.w1t_le; omega
        w1h_le := by rw [hw1h', hw1t']; have := st.w1h_le; omega
        w0t_le := by rw [hw0t', hw1h']; exact st.w0t_le
        q2_len := by
          rw [hw2t', hw2h']
          have := st.q2_len; rw [hq2, List.length_cons] at this; omega
        q2_arr := fun i hi ↦ by
          rw [hw2h', hs'_eq]
          have hi_lt : s.mem (w2HeadAddr c) + 1 + i < c.n := by
            have := st.q2_len; rw [hq2, List.length_cons] at this; omega
          have hpres_w2 : s'.mem (w2ArrAddr c (s.mem (w2HeadAddr c) + 1 + i)) =
              s.mem (w2ArrAddr c (s.mem (w2HeadAddr c) + 1 + i)) := by
            rw [hs'_eq]
            let j := s.mem (w2HeadAddr c) + 1 + i
            have hj : j < c.n := hi_lt
            change (if w2ArrAddr c j = w1TailAddr c then t1 + 1
              else if w2ArrAddr c j = w1ArrAddr c t1 then u.1
              else if w2ArrAddr c j = w2HeadAddr c then s.mem (w2HeadAddr c) + 1
              else s.mem (w2ArrAddr c j)) = s.mem (w2ArrAddr c j)
            simp only [headerAddr_offsets, vertexAddr_offsets]
            repeat (rw [ite_eq_right (by omega)])
          rw [← hs'_eq, hpres_w2]
          have hidx : s.mem (w2HeadAddr c) + 1 + i = s.mem (w2HeadAddr c) + (i + 1) := by omega
          rw [hidx, st.q2_arr (i + 1) (by rw [hq2, List.length_cons]; omega)]
          simp [hq2]
        q1_len := by
          rw [hw1t', hw1h']
          have := st.q1_len; have := st.w1h_le; simp; omega
        q1_arr := fun i hi ↦ by
          rw [hw1h', hs'_eq]
          simp only [List.length_append, List.length_singleton] at hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · let j := s.mem (w1HeadAddr c) + i
            have hne : j ≠ t1 := by
              dsimp only [j, t1]; have := st.q1_len; omega
            have hget : s.mem (w1ArrAddr c j) = (st.q1[i]'hlt).1 := st.q1_arr i hlt
            change (if w1ArrAddr c j = w1TailAddr c then t1 + 1
              else if w1ArrAddr c j = w1ArrAddr c t1 then u.1
              else if w1ArrAddr c j = w2HeadAddr c then s.mem (w2HeadAddr c) + 1
              else s.mem (w1ArrAddr c j)) = _
            have hval : (if w1ArrAddr c j = w1TailAddr c then t1 + 1
              else if w1ArrAddr c j = w1ArrAddr c t1 then u.1
              else if w1ArrAddr c j = w2HeadAddr c then s.mem (w2HeadAddr c) + 1
              else s.mem (w1ArrAddr c j)) = s.mem (w1ArrAddr c j) := by
              simp only [headerAddr_offsets, vertexAddr_offsets]
              repeat (rw [ite_eq_right (by omega)])
            rw [hval, hget, List.getElem_append_left hlt]
          · have heq' : s.mem (w1HeadAddr c) + i = t1 := by
              dsimp only [t1]; have := st.q1_len; have := st.w1h_le; omega
            rw [heq']
            have hval : (if w1ArrAddr c t1 = w1TailAddr c then t1 + 1
              else if w1ArrAddr c t1 = w1ArrAddr c t1 then u.1
              else if w1ArrAddr c t1 = w2HeadAddr c then s.mem (w2HeadAddr c) + 1
              else s.mem (w1ArrAddr c t1)) = u.1 := by
              simp only [headerAddr_offsets, vertexAddr_offsets]
              rw [ite_eq_right (by omega), ite_true]
            rw [hval]
            simp [heq]
        q0_len := by rw [hw0t']; exact st.q0_len
        q0_arr := fun i hi ↦ by
          have hi_lt : i < c.n := by have := st.q0_len; omega
          rw [hs'_eq]
          have hval : (if w0ArrAddr c i = w1TailAddr c then t1 + 1
            else if w0ArrAddr c i = w1ArrAddr c t1 then u.1
            else if w0ArrAddr c i = w2HeadAddr c then s.mem (w2HeadAddr c) + 1
            else s.mem (w0ArrAddr c i)) = s.mem (w0ArrAddr c i) := by
            simp only [headerAddr_offsets, vertexAddr_offsets]
            repeat (rw [ite_eq_right (by omega)])
          rw [hval]
          exact st.q0_arr i hi
        sublist_joined := by rw [hlist_eq]; exact st.sublist_joined
        covered := fun x hx hpos ↦ by rw [hlist_eq]; exact st.covered x hx hpos
        q1_deg := fun x hx ↦ by
          rcases List.mem_append.mp hx with h1 | h2
          · exact st.q1_deg x h1
          · rw [List.mem_singleton.mp h2]; omega
        q0_spec := st.q0_spec
        inactive_empty := fun h ↦ absurd h (by decide) }
    refine ⟨hsafe, ?_⟩
    rw [hres_eq]
    refine ⟨st', ?_, ?_⟩
    · dsimp only [LoopState.rank, st']; rw [hq2]; simp; omega
    · dsimp only [LoopState.pot, LoopState.rank, st']; rw [hq2]; simp; omega
  · by_cases hdeg2 : 2 ≤ s1.mem (uDegAddr c u.1)
    · -- Case 1b: `deg ≥ 2`, expand `u ∈ W2(T)`!
      have hw2t_s1 : s1.mem (w2TailAddr c) = s.mem (w2TailAddr c) :=
        Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
      have hw2t_exp : s1.mem (w2TailAddr c) +
          {x : Fin n | x ∉ st.pt.curTree.verts ∧ G.Adj u x}.ncard ≤ n := by
        rw [hw2t_s1]; exact st.hw2t_expand u
      obtain ⟨hexp_term, hs_end, hd_end,
        ⟨nv, hnv_nd, hnv_mem, hnv_tail, hnv_arr, hnv_old, hnv_cost⟩,
        hinT_end, hoth_end, hw2h_end, hw1h_end, hw1t_end, hw0t_end, hw1a_end, hw0a_end⟩ :=
        expandProg_spec hs1 hd1 u hu_in_T hw2t_exp
      obtain ⟨hsafe, hres_eq, hst_eq, hcost_eq⟩ :=
        mainStepProg_eval_w2_deg2 (active := active) hcond1 hu_read hu_lt_c hdeg1 hdeg2 hexp_term
      have hcost : memoryCost (mainStepProg (c, active)) s ≤
          6 + 8 * nv.length + 13 * degSum G nv := by
        rw [hcost_eq]
        change 5 + memoryCost (expandProg (c, u.1)) s1 ≤ _
        change memoryCost (expandProg (c, u.1)) s1 ≤ _ at hnv_cost
        rw [map_cost_sum_eq] at hnv_cost
        omega
      have hu_W2 : u ∈ W2 G st.pt.curTree := ⟨hu_in_T, by omega⟩
      let pt' := st.pt.extend u hu_in_T nv hnv_nd hnv_mem
        ⟨fun _ ↦ hu_W2, fun h2e _ ↦ (h2e ▸ hu_W2).elim, fun h2e _ ↦ (h2e ▸ hu_W2).elim⟩
      have hcur_eq : pt'.curTree = expandSubgraph G st.pt.curTree u := by
        dsimp only [pt', PartialTrace.curTree, PartialTrace.extend]; exact Fin.snoc_last _ _
      have hverts_eq : pt'.curTree.verts =
          st.pt.curTree.verts ∪ {x : Fin n | x ∉ st.pt.curTree.verts ∧ G.Adj u x} := by
        rw [hcur_eq, verts_expandSubgraph G hu_in_T]; rfl
      have hpar := parent_inv_after_expand hu_in_T st.parent_lt st.parent_mem st.parent_adj
        (fun x hx ↦ (hinT_end x hx).2)
        (fun x hx ↦ (hoth_end x hx).2.trans (hpres1 _ (by simp only [vertexAddr_offsets]; omega)))
      have hw2h_s1 : s1.mem (w2HeadAddr c) = s.mem (w2HeadAddr c) + 1 :=
        Function.update_self _ _ _
      have hw1h_s1 : s1.mem (w1HeadAddr c) = s.mem (w1HeadAddr c) :=
        Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
      have hw1t_s1 : s1.mem (w1TailAddr c) = s.mem (w1TailAddr c) :=
        Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
      have hw0t_s1 : s1.mem (w0TopAddr c) = s.mem (w0TopAddr c) :=
        Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
      let s' := (Memory.spec 0).clientState s (mainStepProg (c, active))
      have hs'_def : s' = (Memory.spec 0).clientState s1 (expandProg (c, u.1)) := hst_eq
      let st' : LoopState inp c a 1 s' :=
        { pt := pt'
          q2 := q2' ++ nv
          q1 := st.q1
          q0 := st.q0
          active_le := le_rfl
          static_inv := hs'_def ▸ hs_end
          dyn_inv := by rw [hs'_def, hverts_eq]; exact hd_end
          parent_lt := by rw [hs'_def, hcur_eq]; exact hpar.1
          parent_mem := by rw [hs'_def, hcur_eq]; exact hpar.2.1
          parent_adj := by rw [hs'_def, hcur_eq]; exact hpar.2.2
          w2t_eq := by
            rw [hs'_def, hnv_tail, hw2t_s1]
            change s.mem (w2TailAddr c) + nv.length + 1 = (st.pt.joined ++ nv).length
            rw [List.length_append]; have := st.w2t_eq; omega
          w2h_le := by rw [hs'_def, hw2h_end, hw2h_s1, hnv_tail, hw2t_s1]; omega
          w1t_le := by rw [hs'_def, hw1t_end, hw1t_s1, hw2h_end, hw2h_s1]; have := st.w1t_le; omega
          w1h_le := by rw [hs'_def, hw1h_end, hw1h_s1, hw1t_end, hw1t_s1]; exact st.w1h_le
          w0t_le := by rw [hs'_def, hw0t_end, hw0t_s1, hw1h_end, hw1h_s1]; exact st.w0t_le
          q2_len := by
            rw [hs'_def, hnv_tail, hw2t_s1, hw2h_end, hw2h_s1, List.length_append]
            have := st.q2_len; rw [hq2, List.length_cons] at this; omega
          q2_arr := fun i hi ↦ by
            rw [hs'_def, hw2h_end, hw2h_s1]
            rw [List.length_append] at hi
            by_cases hlt : i < q2'.length
            · have hidx_lt : s.mem (w2HeadAddr c) + 1 + i < s1.mem (w2TailAddr c) := by
                rw [hw2t_s1]; have := st.q2_len; rw [hq2, List.length_cons] at this; omega
              rw [hnv_old _ hidx_lt, hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
              have hidx : s.mem (w2HeadAddr c) + 1 + i = s.mem (w2HeadAddr c) + (i + 1) := by omega
              rw [hidx, st.q2_arr (i + 1) (by rw [hq2, List.length_cons]; omega)]
              simp [hq2, List.getElem_append_left hlt]
            · have hge : q2'.length ≤ i := Nat.le_of_not_lt hlt
              have hj : i - q2'.length < nv.length := by omega
              have hidx : s.mem (w2HeadAddr c) + 1 + i =
                  s1.mem (w2TailAddr c) + (i - q2'.length) := by
                rw [hw2t_s1]; have := st.q2_len; rw [hq2, List.length_cons] at this; omega
              rw [hidx, hnv_arr (i - q2'.length) hj, List.getElem_append_right hge]
          q1_len := by rw [hs'_def, hw1t_end, hw1t_s1, hw1h_end, hw1h_s1]; exact st.q1_len
          q1_arr := fun i hi ↦ by
            rw [hs'_def, hw1h_end, hw1h_s1, hw1a_end _ (by have := st.q1_len; omega),
              hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
            exact st.q1_arr i hi
          q0_len := by rw [hs'_def, hw0t_end, hw0t_s1]; exact st.q0_len
          q0_arr := fun i hi ↦ by
            rw [hs'_def, hw0a_end _ (by have := st.q0_len; omega),
              hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
            exact st.q0_arr i hi
          sublist_joined := by
            change (st.q0 ++ st.q1 ++ (q2' ++ nv)).Sublist (st.pt.joined ++ nv)
            have hsub1 : (st.q0 ++ st.q1 ++ q2').Sublist (st.q0 ++ st.q1 ++ st.q2) := by
              rw [hq2]
              exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self u q2')
            simpa [List.append_assoc] using (hsub1.trans st.sublist_joined).append
              (List.Sublist.refl nv)
          covered := fun x hx hpos ↦ by
            rw [hverts_eq] at hx
            rcases hx with hxT | hxnew
            · by_cases hxu : x = u
              · subst hxu
                exfalso
                obtain ⟨y, hy_not, hadj⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
                exact hy_not (by
                  rw [hverts_eq]
                  by_cases hyT : y ∈ st.pt.curTree.verts
                  · exact Or.inl hyT
                  · exact Or.inr ⟨hyT, hadj⟩)
              · have hsub : outsideNeighbors G pt'.curTree x ⊆
                    outsideNeighbors G st.pt.curTree x := fun y hy ↦
                  ⟨fun hyT ↦ hy.1 (by rw [hverts_eq]; exact Or.inl hyT), hy.2⟩
                have hpos0 : 0 < (outsideNeighbors G st.pt.curTree x).ncard :=
                  lt_of_lt_of_le hpos (Set.ncard_le_ncard hsub (Set.toFinite _))
                have hmem := st.covered x hxT hpos0
                rw [hq2] at hmem
                simp only [List.mem_append, List.mem_cons] at hmem ⊢
                rcases hmem with (h0 | h1) | (rfl | h2)
                · exact Or.inl (Or.inl h0)
                · exact Or.inl (Or.inr h1)
                · exact (hxu rfl).elim
                · exact Or.inr (Or.inl h2)
            · exact List.mem_append_right _ (List.mem_append_right _ ((hnv_mem x).mpr hxnew))
          q1_deg := fun x hx ↦ by
            have hsub : outsideNeighbors G pt'.curTree x ⊆ outsideNeighbors G st.pt.curTree x :=
              fun y hy ↦ ⟨fun hyT ↦ hy.1 (by rw [hverts_eq]; exact Or.inl hyT), hy.2⟩
            exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (st.q1_deg x hx)
          q0_spec := fun x hx ↦ by
            have hsub : outsideNeighbors G pt'.curTree x ⊆ outsideNeighbors G st.pt.curTree x :=
              fun y hy ↦ ⟨fun hyT ↦ hy.1 (by rw [hverts_eq]; exact Or.inl hyT), hy.2⟩
            refine ⟨(Set.ncard_le_ncard hsub (Set.toFinite _)).trans (st.q0_spec x hx).1,
              fun v hv ↦ ?_⟩
            have hsub2 : {w : Fin n | w ∉ pt'.curTree.verts ∧ G.Adj v w} ⊆
                {w : Fin n | w ∉ st.pt.curTree.verts ∧ G.Adj v w} :=
              fun w hw ↦ ⟨fun hwT ↦ hw.1 (by rw [hverts_eq]; exact Or.inl hwT), hw.2⟩
            exact (Set.ncard_le_ncard hsub2 (Set.toFinite _)).trans
              ((st.q0_spec x hx).2 v (hsub hv))
          inactive_empty := fun h ↦ absurd h (by decide) }
      have hlen_le : st.pt.joined.length + nv.length ≤ n := by
        have := st'.joined_length_le
        change (st.pt.joined ++ nv).length ≤ n at this
        rw [List.length_append] at this; exact this
      have hdeg_le : degSum G st.pt.joined + degSum G nv ≤ totalDeg G := by
        have := degSum_le_totalDeg G st'.pt.joined_nodup
        change degSum G (st.pt.joined ++ nv) ≤ totalDeg G at this
        simpa [degSum, List.map_append, List.sum_append] using this
      refine ⟨hsafe, ?_⟩
      rw [hres_eq]
      refine ⟨st', ?_, ?_⟩
      · dsimp only [LoopState.rank, st', pt', PartialTrace.extend]
        rw [hq2, List.length_append, List.length_append, List.length_cons]
        omega
      · dsimp only [LoopState.pot, LoopState.rank, unspannedDeg, st', pt', PartialTrace.extend]
        rw [hq2, List.length_append, List.length_append, List.length_cons]
        have hds : degSum G (st.pt.joined ++ nv) = degSum G st.pt.joined + degSum G nv := by
          simp [degSum, List.map_append, List.sum_append]
        rw [hds]
        omega
    · -- Case 1c: `deg = 0`, drop `u` from `W2`.
      have hdeg0 : (outsideNeighbors G st.pt.curTree u).ncard = 0 := by omega
      obtain ⟨hsafe, hres_eq, hst_eq, hcost⟩ :=
        mainStepProg_eval_w2_deg0 (active := active) hcond1 hu_read hu_lt_c hdeg1 hdeg2
      have hw2h_s1 : s1.mem (w2HeadAddr c) = s.mem (w2HeadAddr c) + 1 :=
        Function.update_self _ _ _
      have hw2t_s1 : s1.mem (w2TailAddr c) = s.mem (w2TailAddr c) :=
        Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
      have hw1h_s1 : s1.mem (w1HeadAddr c) = s.mem (w1HeadAddr c) :=
        Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
      have hw1t_s1 : s1.mem (w1TailAddr c) = s.mem (w1TailAddr c) :=
        Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
      have hw0t_s1 : s1.mem (w0TopAddr c) = s.mem (w0TopAddr c) :=
        Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
      let s' := (Memory.spec 0).clientState s (mainStepProg (c, active))
      have hs'_def : s' = s1 := hst_eq
      let st' : LoopState inp c a 1 s' :=
        { pt := st.pt
          q2 := q2'
          q1 := st.q1
          q0 := st.q0
          active_le := le_rfl
          static_inv := hs'_def ▸ hs1
          dyn_inv := hs'_def ▸ hd1
          parent_lt := fun x hx ↦ by
            rw [hs'_def, hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
            exact st.parent_lt x hx
          parent_mem := fun x hx h ↦ by
            have heq : (⟨s'.mem (parentAddr c x.1), h⟩ : Fin n) =
                ⟨s.mem (parentAddr c x.1), st.parent_lt x hx⟩ :=
              Fin.ext (by
                dsimp only
                rw [hs'_def, hpres1 _ (by simp only [vertexAddr_offsets]; omega)])
            rw [heq]; exact st.parent_mem x hx _
          parent_adj := fun x y ↦ by
            rw [hs'_def, hpres1 _ (by simp only [vertexAddr_offsets]; omega),
              hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
            exact st.parent_adj x y
          w2t_eq := by rw [hs'_def, hw2t_s1]; exact st.w2t_eq
          w2h_le := by rw [hs'_def, hw2h_s1, hw2t_s1]; omega
          w1t_le := by rw [hs'_def, hw1t_s1, hw2h_s1]; have := st.w1t_le; omega
          w1h_le := by rw [hs'_def, hw1h_s1, hw1t_s1]; exact st.w1h_le
          w0t_le := by rw [hs'_def, hw0t_s1, hw1h_s1]; exact st.w0t_le
          q2_len := by
            rw [hs'_def, hw2t_s1, hw2h_s1]
            have := st.q2_len; rw [hq2, List.length_cons] at this; omega
          q2_arr := fun i hi ↦ by
            rw [hs'_def, hw2h_s1, hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
            have hidx : s.mem (w2HeadAddr c) + 1 + i = s.mem (w2HeadAddr c) + (i + 1) := by omega
            rw [hidx, st.q2_arr (i + 1) (by rw [hq2, List.length_cons]; omega)]
            simp [hq2]
          q1_len := by rw [hs'_def, hw1t_s1, hw1h_s1]; exact st.q1_len
          q1_arr := fun i hi ↦ by
            rw [hs'_def, hw1h_s1, hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
            exact st.q1_arr i hi
          q0_len := by rw [hs'_def, hw0t_s1]; exact st.q0_len
          q0_arr := fun i hi ↦ by
            rw [hs'_def, hpres1 _ (by simp only [vertexAddr_offsets]; omega)]
            exact st.q0_arr i hi
          sublist_joined := (List.Sublist.append (List.Sublist.refl _)
            (List.sublist_cons_self u q2')).trans (hq2 ▸ st.sublist_joined)
          covered := fun x hx hpos ↦ by
            have hmem := st.covered x hx hpos
            rw [hq2] at hmem
            simp only [List.mem_append, List.mem_cons] at hmem ⊢
            rcases hmem with (h0 | h1) | (rfl | h2)
            · exact Or.inl (Or.inl h0)
            · exact Or.inl (Or.inr h1)
            · omega
            · exact Or.inr h2
          q1_deg := st.q1_deg
          q0_spec := st.q0_spec
          inactive_empty := fun h ↦ absurd h (by decide) }
      refine ⟨hsafe, ?_⟩
      rw [hres_eq]
      refine ⟨st', ?_, ?_⟩
      · dsimp only [LoopState.rank, st']; rw [hq2]; simp; omega
      · dsimp only [LoopState.pot, LoopState.rank, st']; rw [hq2]; simp; omega

end Papers.arxiv_2303_03125
