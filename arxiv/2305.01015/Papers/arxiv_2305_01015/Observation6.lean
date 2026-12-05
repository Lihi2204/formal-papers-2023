module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.Model
public import Papers.arxiv_2305_01015.ContinuousReduction
public import Papers.arxiv_2305_01015.DiscreteChar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Spanning-Tree Restrictions and Observation 6

This module formalizes **Observation 6 (`arXiv:2305.01015`, Section 3.2, lines 385–390)**:

* `Shape.ofSpanningTree` and `OpSystem.restrictToSpanningTree`: restriction of a connected grid
  shape and its operation system to a connected spanning subgraph;
* `observation6_nodePosAt_eq`, `observation6_occupied_cells`, and
  `observation6_occupied_cells_subset`: on any connected shape `S` whose cycles cannot cause cycle
  collisions, every schedule (in particular any subset of operations) yields the exact same
  original-module positions and occupied cells as on any spanning tree `T` of `S`;
* `observation6_continuous_iff`, `observation6_discrete_iff`,
  `observation6_uncoupled_no_nontree_ops`, and `observation6_uncoupled_iff`: exact reductions of
  continuous, discrete, and uncoupled collision detection on cycle-collision-free general shapes to
  a spanning tree.
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### Spanning-tree restriction of shapes and operation systems -/

/-- Restrict a connected grid shape `S` to a connected spanning subgraph `adjT ≤ S.adj`, preserving
`n`, `pos`, and `anchor` definitionally. -/
@[expose] def Shape.ofSpanningTree (S : Shape) (adjT : SimpleGraph (Fin S.n))
    (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v) (hconn : adjT.Connected) : Shape where
  n := S.n
  pos := S.pos
  pos_injective := S.pos_injective
  adj := adjT
  adj_grid := fun _ _ h => S.adj_grid (hsub _ _ h)
  connected := hconn

/-- Restrict an operation system `ops` on `S` to a spanning subgraph `adjT ≤ S.adj`, keeping only
operations on edges of `adjT` and preserving `numCouplings` definitionally. -/
@[expose] def OpSystem.restrictToSpanningTree {S : Shape} (ops : OpSystem S)
    (adjT : SimpleGraph (Fin S.n)) (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) [DecidableRel adjT.Adj] :
    OpSystem (S.ofSpanningTree adjT hsub hconn) where
  numCouplings := ops.numCouplings
  op := fun (u v : Fin S.n) => if adjT.Adj u v then ops.op u v else none
  coupling := fun (u v : Fin S.n) => if adjT.Adj u v then ops.coupling u v else none
  op_symm := fun (u v : Fin S.n) => by
    by_cases h : adjT.Adj u v
    · simp only [h, h.symm, ↓reduceIte, ops.op_symm]
    · have h' : ¬ adjT.Adj v u := fun hs => h hs.symm
      simp only [h, h', ↓reduceIte]
  coupling_symm := fun (u v : Fin S.n) => by
    by_cases h : adjT.Adj u v
    · simp only [h, h.symm, ↓reduceIte, ops.coupling_symm]
    · have h' : ¬ adjT.Adj v u := fun hs => h hs.symm
      simp only [h, h', ↓reduceIte]
  op_adj := fun (u v : Fin S.n) h => by
    by_cases hadj : adjT.Adj u v
    · exact hadj
    · simp only [hadj, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at h
  coupling_isSome_iff := fun (u v : Fin S.n) => by
    by_cases h : adjT.Adj u v
    · simp only [h, ↓reduceIte, ops.coupling_isSome_iff]
    · simp only [h, ↓reduceIte]
      rfl
  node_disjoint := fun (u v w : Fin S.n) hv hw => by
    by_cases h1 : adjT.Adj u v
    · by_cases h2 : adjT.Adj u w
      · simp only [h1, ↓reduceIte] at hv
        simp only [h2, ↓reduceIte] at hw
        exact ops.node_disjoint u v w hv hw
      · simp only [h2, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hw
    · simp only [h1, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hv

/-- Lift a walk in a spanning subgraph `adjT ≤ S.adj` to a walk in `S`. -/
@[expose] def liftTreeWalk {S : Shape} {adjT : SimpleGraph (Fin S.n)}
    (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v) :
    ∀ {u v : Fin S.n}, adjT.Walk u v → S.adj.Walk u v
  | _, _, .nil => .nil
  | _, _, .cons hab rest => .cons (hsub _ _ hab) (liftTreeWalk hsub rest)

/-- Lifting the empty walk yields `.nil`. -/
@[simp] theorem liftTreeWalk_nil {S : Shape} {adjT : SimpleGraph (Fin S.n)}
    (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v) (u : Fin S.n) :
    liftTreeWalk hsub (.nil : adjT.Walk u u) = .nil := rfl
/-- Lifting a `cons` walk prepends the lifted edge. -/
@[simp] theorem liftTreeWalk_cons {S : Shape} {adjT : SimpleGraph (Fin S.n)}
    (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v) {u w v : Fin S.n}
    (hab : adjT.Adj u w) (rest : adjT.Walk w v) :
    liftTreeWalk hsub (.cons hab rest) = .cons (hsub u w hab) (liftTreeWalk hsub rest) := rfl

/-- `walkCouplingDelta` on a lifted spanning-tree walk equals `walkCouplingDelta` in the
restricted operation system. -/
theorem walkCouplingDelta_liftTreeWalk {S : Shape} (ops : OpSystem S)
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) [DecidableRel adjT.Adj]
    (c : Fin ops.numCouplings) {u v : Fin S.n} (p : adjT.Walk u v) :
    ops.walkCouplingDelta c (liftTreeWalk hsub p) =
      (ops.restrictToSpanningTree adjT hsub hconn).walkCouplingDelta c p := by
  induction p with
  | nil => rfl
  | @cons a b d hab rest ih =>
    let S_T := S.ofSpanningTree adjT hsub hconn
    let ops_T := ops.restrictToSpanningTree adjT hsub hconn
    let cT : Fin ops_T.numCouplings := c
    have h1 : ops.couplingEdgeDelta c a b = ops_T.couplingEdgeDelta cT a b := by
      rw [OpSystem.couplingEdgeDelta_eq ops c a b, OpSystem.couplingEdgeDelta_eq ops_T cT a b,
        OpSystem.edgeDelta_eq ops a b, OpSystem.edgeDelta_eq ops_T a b]
      dsimp only [ops_T, S_T, OpSystem.restrictToSpanningTree, Shape.ofSpanningTree, cT]
      simp only [hab, ↓reduceIte]
    exact (OpSystem.walkCouplingDelta_cons ops c (hsub a b hab) (liftTreeWalk hsub rest)).trans
      ((congrArg₂ vecAdd h1 ih).trans (OpSystem.walkCouplingDelta_cons ops_T cT hab rest).symm)

/-- `walkDisp` on a lifted spanning-tree walk agrees with `walkDisp` in the restricted system. -/
theorem walkDisp_liftTreeWalk {S : Shape} (ops : OpSystem S)
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) [DecidableRel adjT.Adj]
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) {u v : Fin S.n} (p : adjT.Walk u v) :
    walkDisp ops t₀ t (liftTreeWalk hsub p) =
      walkDisp (ops.restrictToSpanningTree adjT hsub hconn) t₀ t p := by
  let ops_T := ops.restrictToSpanningTree adjT hsub hconn
  let t₀T : ContinuousSchedule ops_T.numCouplings := t₀
  refine Prod.ext ?_ ?_
  · exact (walkDisp_fst ops t₀ t (liftTreeWalk hsub p)).trans
      ((Finset.sum_congr rfl fun c _ => by rw [walkCouplingDelta_liftTreeWalk]).trans
        (walkDisp_fst ops_T t₀T t p).symm)
  · exact (walkDisp_snd ops t₀ t (liftTreeWalk hsub p)).trans
      ((Finset.sum_congr rfl fun c _ => by rw [walkCouplingDelta_liftTreeWalk]).trans
        (walkDisp_snd ops_T t₀T t p).symm)

/-- Restricting to a spanning tree preserves `CouplingSizeLe`. -/
theorem restrictToSpanningTree_couplingSizeLe {S : Shape} {ops : OpSystem S}
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) [DecidableRel adjT.Adj] {B : ℕ} (hB : ops.CouplingSizeLe B) :
    (ops.restrictToSpanningTree adjT hsub hconn).CouplingSizeLe B := by
  intro c
  refine le_trans (Finset.card_le_card ?_) (hB c)
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp'.1, ?_⟩
  have h2 := hp'.2
  dsimp only [OpSystem.restrictToSpanningTree] at h2
  by_cases h : adjT.Adj p.1 p.2
  · simpa [h] using h2
  · simp [h] at h2

/-- Restricting to a spanning tree preserves `CouplingAxisAligned`. -/
theorem restrictToSpanningTree_couplingAxisAligned {S : Shape} {ops : OpSystem S}
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) [DecidableRel adjT.Adj] (hA : ops.CouplingAxisAligned) :
    (ops.restrictToSpanningTree adjT hsub hconn).CouplingAxisAligned := by
  intro c
  rcases hA c with hH | hV
  · left; intro u v hc
    by_cases h : adjT.Adj u v
    · exact hH u v (by simpa [OpSystem.restrictToSpanningTree, h] using hc)
    · simp [OpSystem.restrictToSpanningTree, h] at hc
  · right; intro u v hc
    by_cases h : adjT.Adj u v
    · exact hV u v (by simpa [OpSystem.restrictToSpanningTree, h] using hc)
    · simp [OpSystem.restrictToSpanningTree, h] at hc

/-- Restricting to a spanning tree preserves `Uncoupled`. -/
theorem restrictToSpanningTree_uncoupled {S : Shape} {ops : OpSystem S}
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) [DecidableRel adjT.Adj] (hU : ops.Uncoupled) :
    (ops.restrictToSpanningTree adjT hsub hconn).Uncoupled := by
  intro u₁ v₁ u₂ v₂ c h1 h2
  by_cases ha1 : adjT.Adj u₁ v₁ <;> by_cases ha2 : adjT.Adj u₂ v₂
  · exact hU u₁ v₁ u₂ v₂ c (by simpa [OpSystem.restrictToSpanningTree, ha1] using h1)
      (by simpa [OpSystem.restrictToSpanningTree, ha2] using h2)
  · simp [OpSystem.restrictToSpanningTree, ha2] at h2
  · simp [OpSystem.restrictToSpanningTree, ha1] at h1
  · simp [OpSystem.restrictToSpanningTree, ha1] at h1

/-- Restricting to a spanning tree preserves `AllHorizontal`. -/
theorem restrictToSpanningTree_allHorizontal {S : Shape} {ops : OpSystem S}
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) [DecidableRel adjT.Adj] (hH : ops.AllHorizontal) :
    (ops.restrictToSpanningTree adjT hsub hconn).AllHorizontal := by
  intro u v hop
  by_cases h : adjT.Adj u v
  · exact hH u v (by simpa [OpSystem.restrictToSpanningTree, h] using hop)
  · simp [OpSystem.restrictToSpanningTree, h] at hop

/-! ### Observation 6 (`arXiv:2305.01015`, Section 3.2, lines 385–390) -/

/-- **Observation 6 (Module Positions)**: on a shape `S` with no cycle collision at `(t₀, t)`, every
original module occupies the exact same position in `S` as in any spanning tree `T` of `S`. -/
theorem observation6_nodePosAt_eq {S : Shape} (ops : OpSystem S)
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) (hT : adjT.IsTree) [DecidableRel adjT.Adj]
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t) (v : Fin S.n) :
    nodePosAt ops t₀ t S.anchor v =
      nodePosAt (ops.restrictToSpanningTree adjT hsub hconn) t₀ t
        (S.ofSpanningTree adjT hsub hconn).anchor v := by
  let S_T := S.ofSpanningTree adjT hsub hconn
  let ops_T := ops.restrictToSpanningTree adjT hsub hconn
  have hncT : ¬ HasCycleCollisionAt ops_T t₀ t :=
    not_hasCycleCollisionAt_tree (S := S_T) hT ops_T t₀ t
  let pT : adjT.Walk S.anchor v := S_T.treePath hT S_T.anchor v
  have h1 := nodePosAt_eq_of_walk ops t₀ t hnc S.anchor v (liftTreeWalk hsub pT)
  have h2 := nodePosAt_eq_of_walk ops_T t₀ t hncT S_T.anchor v pT
  have hwd := walkDisp_liftTreeWalk ops hsub hconn t₀ t pT
  rw [h1, h2, hwd]
  rfl

/-- **Observation 6 (`arXiv:2305.01015`, Section 3.2, lines 385–387)**:
for a connected shape `S` whose cycles cannot cause cycle collisions, the set of cells occupied by
the modules under any schedule `t₀` and time `t` (in particular, after any subset `A` of operations)
equals the set of occupied cells for any spanning tree `T` of `S`. -/
theorem observation6_occupied_cells {S : Shape} (ops : OpSystem S)
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) (hT : adjT.IsTree) [DecidableRel adjT.Adj]
    (hnc : ∀ t₀ t, ¬ HasCycleCollisionAt ops t₀ t)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) :
    (Finset.univ.image (nodePosAt ops t₀ t S.anchor)) =
      Finset.univ.image
        (nodePosAt (ops.restrictToSpanningTree adjT hsub hconn) t₀ t
          (S.ofSpanningTree adjT hsub hconn).anchor) := by
  classical
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, (observation6_nodePosAt_eq ops hsub hconn hT t₀ t (hnc t₀ t) v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, observation6_nodePosAt_eq ops hsub hconn hT t₀ t (hnc t₀ t) v⟩

/-- **Observation 6 (Subset-of-Operations Form)**: after executing any subset `A` of coupling groups
to completion (schedule `fun c => if c ∈ A then -1 else 1` at `t = 0`), the occupied cells of `S`
equal those of any spanning tree `T`. -/
theorem observation6_occupied_cells_subset {S : Shape} (ops : OpSystem S)
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) (hT : adjT.IsTree) [DecidableRel adjT.Adj]
    (hnc : ∀ t₀ t, ¬ HasCycleCollisionAt ops t₀ t)
    (A : Finset (Fin ops.numCouplings)) :
    let t₀ : ContinuousSchedule ops.numCouplings := fun c => if c ∈ A then -1 else 1
    (Finset.univ.image (nodePosAt ops t₀ 0 S.anchor)) =
      Finset.univ.image
        (nodePosAt (ops.restrictToSpanningTree adjT hsub hconn) t₀ 0
          (S.ofSpanningTree adjT hsub hconn).anchor) :=
  observation6_occupied_cells ops hsub hconn hT hnc _ 0

/-- **Observation 6 (Continuous Collision Reduction to a Spanning Tree)**:
when `S` cannot have cycle collisions, `HasCollidingSchedule ops` holds iff some distinct pair
`(v, w)` not contracting in `S` has `S.pos v` within `L∞`-distance `< 1` of the spanning-tree
zonotope `zonotopeAt (S.pos w) (treePathVecs hT ops_T v w)`. -/
theorem observation6_continuous_iff {S : Shape} (ops : OpSystem S)
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) (hT : adjT.IsTree) [DecidableRel adjT.Adj]
    (hnc : ∀ t₀ t, ¬ HasCycleCollisionAt ops t₀ t) :
    HasCollidingSchedule ops ↔
      ∃ v w : Fin S.n, v ≠ w ∧ ops.op v w ≠ some .contract ∧
        ∃ p ∈ zonotopeAt (S.pos w)
          (treePathVecs (S := S.ofSpanningTree adjT hsub hconn) hT
            (ops.restrictToSpanningTree adjT hsub hconn) v w),
          |((S.pos v).1 : ℝ) - p.1| < 1 ∧ |((S.pos v).2 : ℝ) - p.2| < 1 := by
  let S_T := S.ofSpanningTree adjT hsub hconn
  let ops_T := ops.restrictToSpanningTree adjT hsub hconn
  constructor
  · rintro ⟨t₀, t, hcyc | hnode⟩
    · exact absurd hcyc (hnc t₀ t)
    · rcases continuous_expNode_reduces_to_orig ops t₀ t (hnc t₀ t) hnode with
        ⟨t₀', u, w, hnc', hne, hcon, hov⟩
      rw [Box.unitSquare_overlaps_iff] at hov
      let pT : adjT.Walk u w := S_T.treePath hT u w
      have hpath := nodePosAt_sub_eq ops t₀' 0 hnc' S.anchor u w (liftTreeWalk hsub pT)
      have hwd := walkDisp_liftTreeWalk ops hsub hconn t₀' 0 pT
      rw [hwd] at hpath
      refine ⟨u, w, hne, hcon,
        (((S.pos w).1 : ℝ) + (walkDisp ops_T t₀' 0 pT).1,
         ((S.pos w).2 : ℝ) + (walkDisp ops_T t₀' 0 pT).2),
        ⟨fun c => progress (t₀' c) 0,
          fun c => ⟨progress_nonneg _ _, progress_le_one _ _⟩, rfl, rfl⟩,
        ?_, ?_⟩
      · have h1 : ((S.pos u).1 : ℝ) - (((S.pos w).1 : ℝ) + (walkDisp ops_T t₀' 0 pT).1) =
            (nodePosAt ops t₀' 0 S.anchor u).1 - (nodePosAt ops t₀' 0 S.anchor w).1 := by
          push_cast at hpath; linarith [hpath.1]
        rw [h1]; exact hov.1
      · have h2 : ((S.pos u).2 : ℝ) - (((S.pos w).2 : ℝ) + (walkDisp ops_T t₀' 0 pT).2) =
            (nodePosAt ops t₀' 0 S.anchor u).2 - (nodePosAt ops t₀' 0 S.anchor w).2 := by
          push_cast at hpath; linarith [hpath.2]
        rw [h2]; exact hov.2
  · rintro ⟨v, w, hne, hcon, p, ⟨α, hα, hp1, hp2⟩, hx, hy⟩
    let t₀ : ContinuousSchedule ops.numCouplings := fun c => -α c
    refine ⟨t₀, 0, Or.inr ⟨.orig v, .orig w, fun h => hne (Entity.orig.inj h), hcon, ?_⟩⟩
    rw [entityBox_orig, entityBox_orig, Box.unitSquare_overlaps_iff]
    have hprog : ∀ c, progress (t₀ c) 0 = α c := fun c => by
      rw [progress_eq_max]; simp only [t₀, zero_sub, neg_neg]
      rw [min_eq_right (hα c).2, max_eq_right (hα c).1]
    let pT : adjT.Walk v w := S_T.treePath hT v w
    have hpath := nodePosAt_sub_eq ops t₀ 0 (hnc t₀ 0) S.anchor v w (liftTreeWalk hsub pT)
    have hwd := walkDisp_liftTreeWalk ops hsub hconn t₀ 0 pT
    rw [hwd] at hpath
    let t₀T : ContinuousSchedule ops_T.numCouplings := t₀
    have hwd1 : (walkDisp ops_T t₀T 0 pT).1 =
        ∑ c : Fin ops.numCouplings, α c * ((treePathVecs (S := S_T) hT ops_T v w c).1 : ℝ) :=
      (walkDisp_fst ops_T t₀T 0 pT).trans
        (Finset.sum_congr rfl fun c _ => by rw [hprog c]; rfl)
    have hwd2 : (walkDisp ops_T t₀T 0 pT).2 =
        ∑ c : Fin ops.numCouplings, α c * ((treePathVecs (S := S_T) hT ops_T v w c).2 : ℝ) :=
      (walkDisp_snd ops_T t₀T 0 pT).trans
        (Finset.sum_congr rfl fun c _ => by rw [hprog c]; rfl)
    rw [hwd1, hwd2] at hpath
    dsimp only [S_T, ops_T] at hpath
    have hp1' : p.1 = ((S.pos w).1 : ℝ) +
        ∑ c : Fin ops.numCouplings,
          α c * ((treePathVecs (S := S.ofSpanningTree adjT hsub hconn) hT
            (ops.restrictToSpanningTree adjT hsub hconn) v w c).1 : ℝ) := hp1
    have hp2' : p.2 = ((S.pos w).2 : ℝ) +
        ∑ c : Fin ops.numCouplings,
          α c * ((treePathVecs (S := S.ofSpanningTree adjT hsub hconn) hT
            (ops.restrictToSpanningTree adjT hsub hconn) v w c).2 : ℝ) := hp2
    have h1 : (nodePosAt ops t₀ 0 S.anchor v).1 - (nodePosAt ops t₀ 0 S.anchor w).1 =
        ((S.pos v).1 : ℝ) - p.1 := by
      push_cast at hpath; linarith [hpath.1, hp1']
    have h2 : (nodePosAt ops t₀ 0 S.anchor v).2 - (nodePosAt ops t₀ 0 S.anchor w).2 =
        ((S.pos v).2 : ℝ) - p.2 := by
      push_cast at hpath; linarith [hpath.2, hp2']
    rw [h1, h2]; exact ⟨hx, hy⟩

/-- **Observation 6 (Discrete Collision Reduction to a Spanning Tree)**:
when `S` cannot have cycle collisions, `HasDiscreteCollidingSchedule ops` holds iff some
non-contracting pair of distinct entities `e₁, e₂ : Entity ops` satisfies `DiscreteRawCollides`
evaluated along the spanning tree `S_T`. -/
theorem observation6_discrete_iff {S : Shape} (ops : OpSystem S)
    {adjT : SimpleGraph (Fin S.n)} (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v)
    (hconn : adjT.Connected) (hT : adjT.IsTree) [DecidableRel adjT.Adj]
    (hnc : ∀ t₀ t, ¬ HasCycleCollisionAt ops t₀ t) :
    HasDiscreteCollidingSchedule ops ↔
      ∃ e₁ e₂ : Entity ops, e₁ ≠ e₂ ∧ ¬ e₁.IsContractingPair e₂ ∧
        DiscreteRawCollides (S := S.ofSpanningTree adjT hsub hconn) hT
          (ops.restrictToSpanningTree adjT hsub hconn)
          e₁.base e₁.offset e₁.req e₂.base e₂.offset e₂.req := by
  let S_T := S.ofSpanningTree adjT hsub hconn
  let ops_T := ops.restrictToSpanningTree adjT hsub hconn
  have hgen := discrete_general_hasColliding_iff ops hnc
    (fun u v => liftTreeWalk hsub (S_T.treePath hT u v))
  rw [hgen]
  refine exists_congr fun e₁ => exists_congr fun e₂ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have hvec : (fun c => ops.walkCouplingDelta c
      (liftTreeWalk hsub (S_T.treePath hT e₁.base e₂.base))) =
      treePathVecs (S := S_T) hT ops_T e₁.base e₂.base := by
    funext c
    exact walkCouplingDelta_liftTreeWalk ops hsub hconn c (S_T.treePath hT e₁.base e₂.base)
  exact (show DiscreteVecCollides (fun c => ops.walkCouplingDelta c
        (liftTreeWalk hsub (S_T.treePath hT e₁.base e₂.base)))
        (S.pos e₁.base) e₁.offset e₁.req (S.pos e₂.base) e₂.offset e₂.req ↔
      DiscreteVecCollides (treePathVecs (S := S_T) hT ops_T e₁.base e₂.base)
        (S_T.pos e₁.base) e₁.offset e₁.req (S_T.pos e₂.base) e₂.offset e₂.req by
      rw [hvec]; exact Iff.rfl).trans
    (discreteRawCollides_iff (S := S_T) hT ops_T
      e₁.base e₁.offset e₁.req e₂.base e₂.offset e₂.req).symm

/-- Under `ops.Uncoupled` and no cycle collisions, no non-tree edge can carry an operation. -/
theorem observation6_uncoupled_no_nontree_ops {S : Shape} {ops : OpSystem S}
    (hU : ops.Uncoupled) {adjT : SimpleGraph (Fin S.n)}
    (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v) (hconn : adjT.Connected) (hT : adjT.IsTree)
    (hnc : ∀ (u : Fin S.n) (p : S.adj.Walk u u), ¬ CycleCanCauseCollision ops p)
    {u v : Fin S.n} (hop : (ops.op u v).isSome) : adjT.Adj u v := by
  by_contra hnot
  rcases Option.isSome_iff_exists.mp ((ops.coupling_isSome_iff u v).mpr hop) with ⟨c, hc⟩
  let S_T := S.ofSpanningTree adjT hsub hconn
  let p : S.adj.Walk v u := liftTreeWalk hsub (S_T.treePath hT v u)
  let cyc : S.adj.Walk u u := .cons (ops.op_adj u v hop) p
  have hp_zero : ∀ {a b : Fin S.n} (q : adjT.Walk a b),
      ops.walkCouplingDelta c (liftTreeWalk hsub q) = (0, 0) := by
    intro a b q
    induction q with
    | nil => rfl
    | @cons x y z hxy rest ih =>
      simp only [liftTreeWalk, OpSystem.walkCouplingDelta_cons, ih]
      have hne_c : ops.coupling x y ≠ some c := by
        intro hxyc
        rcases hU x y u v c hxyc hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot hxy
        · exact hnot hxy.symm
      simp [OpSystem.couplingEdgeDelta_of_ne hne_c]
  have hdelta_uv : ops.couplingEdgeDelta c u v ≠ (0, 0) := by
    rw [OpSystem.couplingEdgeDelta_of_eq hc, OpSystem.edgeDelta_eq]
    rcases Option.isSome_iff_exists.mp hop with ⟨k, hk⟩
    have hga := S.adj_grid (ops.op_adj u v hop)
    rw [gridAdj_iff] at hga
    rw [hk]
    cases k <;> intro h0 <;>
      (have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0;
       dsimp only at h1 h2; omega)
  apply hnc u cyc
  refine ⟨c, ?_⟩
  simp only [cyc, OpSystem.walkCouplingDelta_cons, p]
  rw [hp_zero (S_T.treePath hT v u)]
  intro h0
  apply hdelta_uv
  have h01 := congrArg Prod.fst h0
  have h02 := congrArg Prod.snd h0
  simp only [vecAdd_fst, vecAdd_snd, add_zero] at h01 h02
  exact Prod.ext h01 h02

/-- **Observation 6 (Uncoupled Exact Equivalence)**:
for an uncoupled operation system on a cycle-collision-free shape `S`, both continuous and discrete
`Colliding Schedule` are equivalent to the corresponding problems on any spanning tree `T`. -/
theorem observation6_uncoupled_iff {S : Shape} {ops : OpSystem S}
    (hU : ops.Uncoupled) {adjT : SimpleGraph (Fin S.n)}
    (hsub : ∀ u v, adjT.Adj u v → S.adj.Adj u v) (hconn : adjT.Connected) (hT : adjT.IsTree)
    [DecidableRel adjT.Adj]
    (hnc : ∀ t₀ t, ¬ HasCycleCollisionAt ops t₀ t) :
    let ops_T := ops.restrictToSpanningTree adjT hsub hconn
    (HasCollidingSchedule ops ↔ HasCollidingSchedule ops_T) ∧
    (HasDiscreteCollidingSchedule ops ↔ HasDiscreteCollidingSchedule ops_T) := by
  let S_T := S.ofSpanningTree adjT hsub hconn
  let ops_T := ops.restrictToSpanningTree adjT hsub hconn
  have hnc_cyc : ∀ (u : Fin S.n) (p : S.adj.Walk u u), ¬ CycleCanCauseCollision ops p := by
    intro u p hcc
    have hex : ∃ t₀, HasCycleCollision ops t₀ :=
      (hasCycleCollision_exists_iff ops).mpr ⟨u, p, hcc⟩
    rcases hex with ⟨t₀, t, hc⟩
    exact hnc t₀ t hc
  have hop_eq : ∀ u v : Fin S.n, ops_T.op u v = ops.op u v := by
    intro u v
    dsimp only [ops_T, OpSystem.restrictToSpanningTree]
    by_cases h : adjT.Adj u v
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      cases hop : ops.op u v with
      | none => rfl
      | some k =>
        exact absurd (observation6_uncoupled_no_nontree_ops hU hsub hconn hT hnc_cyc
          (by simp [hop])) h
  have hcoup_eq : ∀ u v : Fin S.n, ops_T.coupling u v = ops.coupling u v := by
    intro u v
    dsimp only [ops_T, OpSystem.restrictToSpanningTree]
    by_cases h : adjT.Adj u v
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      cases hc : ops.coupling u v with
      | none => rfl
      | some c =>
        have hop := (ops.coupling_isSome_iff u v).mp (by simp [hc])
        exact absurd (observation6_uncoupled_no_nontree_ops hU hsub hconn hT hnc_cyc hop) h
  constructor
  · have hT' : S_T.IsTree := hT
    rw [observation6_continuous_iff ops hsub hconn hT hnc,
      tree_hasCollidingSchedule_iff (S := S_T) hT' ops_T]
    exact exists_congr fun v => exists_congr fun w =>
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun h => h2 ((hop_eq v w).symm.trans h), h3⟩,
       fun ⟨h1, h2, h3⟩ => ⟨h1, fun h => h2 ((hop_eq v w).trans h), h3⟩⟩
  · have hT' : S_T.IsTree := hT
    rw [observation6_discrete_iff ops hsub hconn hT hnc,
      discrete_tree_hasColliding_iff (S := S_T) hT' ops_T]
    let toT : Entity ops → Entity ops_T
      | .orig v => .orig v
      | .exp u v hlt hexp => .exp u v hlt ((hop_eq u v).trans hexp)
    let fromT : Entity ops_T → Entity ops
      | .orig v => .orig v
      | .exp u v hlt hexp => .exp u v hlt ((hop_eq u v).symm.trans hexp)
    have hto_inj : Function.Injective toT := by
      intro a b h
      cases a <;> cases b <;> dsimp only [toT] at h
      · cases h; rfl
      · cases h
      · cases h
      · cases h; rfl
    have hfrom_inj : Function.Injective fromT := by
      intro a b h
      cases a <;> cases b <;> dsimp only [fromT] at h
      · cases h; rfl
      · cases h
      · cases h
      · cases h; rfl
    have hbase_to : ∀ e, (toT e).base = e.base := fun e => by cases e <;> rfl
    have hoff_to : ∀ e, (toT e).offset = e.offset := fun e => by cases e <;> rfl
    have hreq_to : ∀ e, (toT e).req = e.req := fun e => by
      cases e with
      | orig _ => rfl
      | exp u v _ _ => exact hcoup_eq u v
    have hbase_from : ∀ e, (fromT e).base = e.base := fun e => by cases e <;> rfl
    have hoff_from : ∀ e, (fromT e).offset = e.offset := fun e => by cases e <;> rfl
    have hreq_from : ∀ e, (fromT e).req = e.req := fun e => by
      cases e with
      | orig _ => rfl
      | exp u v _ _ => exact (hcoup_eq u v).symm
    have hcp_to : ∀ e₁ e₂, (toT e₁).IsContractingPair (toT e₂) ↔ e₁.IsContractingPair e₂ := by
      intro e₁ e₂
      match e₁, e₂ with
      | .orig v₁, .orig v₂ =>
        change ops_T.op v₁ v₂ = some .contract ↔ ops.op v₁ v₂ = some .contract
        rw [hop_eq v₁ v₂]
      | .orig _, .exp _ _ _ _ | .exp _ _ _ _, .orig _ | .exp _ _ _ _, .exp _ _ _ _ =>
        exact Iff.rfl
    have hcp_from : ∀ e₁ e₂, (fromT e₁).IsContractingPair (fromT e₂) ↔ e₁.IsContractingPair e₂ := by
      intro e₁ e₂
      match e₁, e₂ with
      | .orig v₁, .orig v₂ =>
        change ops.op v₁ v₂ = some .contract ↔ ops_T.op v₁ v₂ = some .contract
        rw [hop_eq v₁ v₂]
      | .orig _, .exp _ _ _ _ | .exp _ _ _ _, .orig _ | .exp _ _ _ _, .exp _ _ _ _ =>
        exact Iff.rfl
    constructor
    · rintro ⟨e₁, e₂, hne, hncp, hcol⟩
      refine ⟨toT e₁, toT e₂, fun h => hne (hto_inj h), by rwa [hcp_to], ?_⟩
      rw [discretePairCollides_iff]
      rw [hbase_to, hbase_to, hoff_to, hoff_to, hreq_to, hreq_to]
      exact hcol
    · rintro ⟨e₁, e₂, hne, hncp, hcol⟩
      refine ⟨fromT e₁, fromT e₂, fun h => hne (hfrom_inj h), by rwa [hcp_from], ?_⟩
      rw [hbase_from, hbase_from, hoff_from, hoff_from, hreq_from, hreq_from]
      exact hcol

end

end Papers.arxiv_2305_01015
