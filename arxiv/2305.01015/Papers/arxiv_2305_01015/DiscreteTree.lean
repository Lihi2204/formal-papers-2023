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
public import Papers.arxiv_2305_01015.UncoupledRect
public import Papers.arxiv_2305_01015.DiscreteVecs
public import Papers.arxiv_2305_01015.DiscreteChar
public import Papers.arxiv_2305_01015.SubsetDP2D
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Colliding Schedule on Trees (Theorem 4)

This module implements the step-counted direction-grouped 2D subset-sum dynamic programming
algorithm (`discreteTreeAlg`) deciding `HasDiscreteCollidingSchedule` on a tree shape `S`, proving
Bullets 1 and 2 of Theorem 4 of `arXiv:2305.01015` (Section 3.1, lines 332–339):

* `theorem4_general`: solves `HasDiscreteCollidingSchedule` in `O(n^{17/3})` unit-cost steps
  (with both exact integer `natCbrt` and real `n^(17/3)` bounds);
* `theorem4_constCoupling`: solves `HasDiscreteCollidingSchedule` in `O_B(n^5)` unit-cost steps
  under `CouplingSizeLe B`;
* `theorem4_axisAligned`: solves `HasDiscreteCollidingSchedule` in `O(n^5)` unit-cost steps under
  `CouplingAxisAligned`.

(Bullet 3, `O(n log² n)` for `Uncoupled`, is proved in `UncoupledTree.lean` as
`theorem4_uncoupled`.)
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### Step-counted tree path extraction -/

/-- Directed edge list of a graph walk. -/
@[expose] def walkEdges {S : Shape} : ∀ {a b : Fin S.n}, S.adj.Walk a b → List (Fin S.n × Fin S.n)
  | _, _, .nil => []
  | a, _, .cons (v := c) _ rest => (a, c) :: walkEdges rest

/-- `walkEdges` of the empty walk. -/
@[simp] theorem walkEdges_nil {S : Shape} (a : Fin S.n) :
    walkEdges (S := S) (.nil : S.adj.Walk a a) = [] := rfl
/-- `walkEdges` of a `cons` walk. -/
@[simp] theorem walkEdges_cons {S : Shape} {a b c : Fin S.n}
    (h : S.adj.Adj a b) (rest : S.adj.Walk b c) :
    walkEdges (.cons h rest) = (a, b) :: walkEdges rest := rfl

/-- Scan neighbor list `vs` of `u` (skipping `parent`) for the first child returning a path. -/
def findFirstPath {S : Shape} (u : Fin S.n) (parent : Option (Fin S.n))
    (recurse : Fin S.n → Timed (Option (List (Fin S.n × Fin S.n)))) :
    List (Fin S.n) → Timed (Option (List (Fin S.n × Fin S.n)))
  | [] => Timed.tick 1 none
  | v :: vs =>
    if parent == some v then (findFirstPath u parent recurse vs).charge 1
    else
      (recurse v).bind fun res =>
        match res with
        | some edges => Timed.tick 1 (some ((u, v) :: edges))
        | none => (findFirstPath u parent recurse vs).charge 1

private theorem findFirstPath_spec {S : Shape} (u : Fin S.n) (parent : Option (Fin S.n))
    (recurse : Fin S.n → Timed (Option (List (Fin S.n × Fin S.n)))) :
    ∀ vs : List (Fin S.n),
      ((∃ v ∈ vs, parent ≠ some v ∧ (recurse v).val.isSome) →
        ∃ v ∈ vs, ∃ edges, parent ≠ some v ∧ (recurse v).val = some edges ∧
          (findFirstPath u parent recurse vs).val = some ((u, v) :: edges)) ∧
      ((∀ v ∈ vs, parent ≠ some v → (recurse v).val = none) →
        (findFirstPath u parent recurse vs).val = none) ∧
      (findFirstPath u parent recurse vs).steps ≤
        vs.length + 1 +
          ((vs.filter (fun v => parent != some v)).map (fun v => (recurse v).steps)).sum
  | [] => by simp [findFirstPath]
  | v :: vs => by
    rcases findFirstPath_spec u parent recurse vs with ⟨h1, h2, h3⟩
    unfold findFirstPath
    by_cases hp : parent = some v
    · have hbeq : (parent == some v) = true := beq_iff_eq.mpr hp
      have hbne : (parent != some v) = false := by simp [hp]
      simp only [hbeq, ↓reduceIte, Timed.val_charge, Timed.steps_charge, List.length_cons,
        List.filter_cons, hbne, Bool.false_eq_true]
      refine ⟨?_, ?_, by omega⟩
      · rintro ⟨w, hw, hne, hsome⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact absurd hp hne
        · rcases h1 ⟨w, hw, hne, hsome⟩ with ⟨w', hw', edges, hne', hrec, hval⟩
          exact ⟨w', List.mem_cons_of_mem _ hw', edges, hne', hrec, hval⟩
      · intro hall
        exact h2 fun w hw hne => hall w (List.mem_cons_of_mem _ hw) hne
    · have hbeq : (parent == some v) = false := beq_false_of_ne hp
      have hbne : (parent != some v) = true := bne_iff_ne.mpr hp
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Timed.val_bind, Timed.steps_bind,
        List.length_cons, List.filter_cons, hbne, List.map_cons, List.sum_cons]
      cases hrv : (recurse v).val with
      | some edges =>
        simp only [Timed.val_tick, Timed.steps_tick]
        refine ⟨fun _ => ⟨v, List.mem_cons_self .., edges, hp, hrv, rfl⟩, ?_, by omega⟩
        intro hall
        have := hall v (List.mem_cons_self ..) hp
        rw [hrv] at this; cases this
      | none =>
        simp only [Timed.val_charge, Timed.steps_charge]
        refine ⟨?_, ?_, by omega⟩
        · rintro ⟨w, hw, hne, hsome⟩
          rcases List.mem_cons.mp hw with rfl | hw
          · rw [hrv] at hsome; simp at hsome
          · rcases h1 ⟨w, hw, hne, hsome⟩ with ⟨w', hw', edges, hne', hrec, hval⟩
            exact ⟨w', List.mem_cons_of_mem _ hw', edges, hne', hrec, hval⟩
        · intro hall
          exact h2 fun w hw hne => hall w (List.mem_cons_of_mem _ hw) hne

/-- Step-counted DFS returning the directed edge list of `S.treePath hT u target`. -/
def findPathDFS {S : Shape} (G : AdjList S) (target : Fin S.n) :
    ℕ → Fin S.n → Option (Fin S.n) → Timed (Option (List (Fin S.n × Fin S.n)))
  | 0, u, _ => if u = target then Timed.tick 1 (some []) else Timed.tick 1 none
  | fuel + 1, u, parent =>
    if u = target then Timed.tick 1 (some [])
    else
      (findFirstPath u parent (fun v => findPathDFS G target fuel v (some u)) (G.nbrs u)).charge 1

private theorem findPathDFS_spec {S : Shape} (hT : S.IsTree) (G : AdjList S) (target : Fin S.n) :
    ∀ (fuel : ℕ) (u : Fin S.n) (parent : Option (Fin S.n)),
      ParentAdj S u parent → parent ≠ some u →
      (SubComp hT (fun _ => false) u parent).card ≤ fuel + 1 →
      let res := findPathDFS G target fuel u parent
      res.val = (if target ∈ SubComp hT (fun _ => false) u parent then
        some (walkEdges (S.treePath hT u target)) else none) ∧
      res.steps ≤ 7 * (SubComp hT (fun _ => false) u parent).card
  | 0, u, parent, hpadj, hne, hcard => by
    have hself : u ∈ SubComp hT (fun _ => false) u parent := self_mem_subComp hT _ rfl hne
    have hsub_eq : SubComp hT (fun _ => false) u parent = {u} := by
      have h1 : 1 ≤ (SubComp hT (fun _ => false) u parent).card :=
        Finset.card_pos.mpr ⟨u, hself⟩
      have hcard1 : (SubComp hT (fun _ => false) u parent).card = 1 := by omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨w, hw⟩
      rw [hw] at hself ⊢
      simp only [Finset.mem_singleton] at hself
      subst hself; rfl
    unfold findPathDFS
    by_cases hut : u = target
    · subst hut
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, hsub_eq, Finset.mem_singleton,
        Finset.card_singleton, mul_one]
      have hnil : S.treePath hT u u = .nil :=
        (S.eq_treePath_of_isPath hT SimpleGraph.Walk.IsPath.nil).symm
      rw [hnil]; exact ⟨rfl, by omega⟩
    · simp only [hut, ↓reduceIte, Timed.val_tick, Timed.steps_tick, hsub_eq, Finset.mem_singleton,
        Ne.symm hut, Finset.card_singleton, mul_one]
      exact ⟨trivial, by omega⟩
  | fuel + 1, u, parent, hpadj, hne, hcard => by
    have hself : u ∈ SubComp hT (fun _ => false) u parent := self_mem_subComp hT _ rfl hne
    have hpos : 1 ≤ (SubComp hT (fun _ => false) u parent).card := Finset.card_pos.mpr ⟨u, hself⟩
    unfold findPathDFS
    by_cases hut : u = target
    · subst hut
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, hself]
      have hnil : S.treePath hT u u = .nil :=
        (S.eq_treePath_of_isPath hT SimpleGraph.Walk.IsPath.nil).symm
      rw [hnil]; exact ⟨rfl, by omega⟩
    · simp only [hut, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
      have hdec := subComp_card_eq_one_add_sum hT (fun _ => false) G hpadj rfl hne
      dsimp only at hdec
      have hfilt_eq :
          (G.nbrs u).filter (fun v => !false && parent != some v) =
          (G.nbrs u).filter (fun v => parent != some v) := by
        refine List.filter_congr fun v _ => by simp
      rw [hfilt_eq] at hdec
      have hchild : ∀ v ∈ G.nbrs u, parent ≠ some v →
          let res := findPathDFS G target fuel v (some u)
          res.val = (if target ∈ SubComp hT (fun _ => false) v (some u) then
            some (walkEdges (S.treePath hT v target)) else none) ∧
          res.steps ≤ 7 * (SubComp hT (fun _ => false) v (some u)).card := by
        intro v hv hpv
        have huv : S.adj.Adj u v := (G.mem_iff u v).mp hv
        have hmem_filt : v ∈ (G.nbrs u).filter (fun x => parent != some x) :=
          List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hpv⟩
        have hle_sum : (SubComp hT (fun _ => false) v (some u)).card ≤
            (((G.nbrs u).filter (fun x => parent != some x)).map
              (fun x => (SubComp hT (fun _ => false) x (some u)).card)).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hmem_filt)
        exact findPathDFS_spec hT G target fuel v (some u)
          (fun p hp => by cases hp; exact huv)
          (fun h => huv.ne (Option.some.inj h)) (by omega)
      rcases findFirstPath_spec u parent (fun v => findPathDFS G target fuel v (some u))
        (G.nbrs u) with ⟨hf1, hf2, hf3⟩
      have hsteps : (findFirstPath u parent (fun v => findPathDFS G target fuel v (some u))
          (G.nbrs u)).steps + 1 ≤ 7 * (SubComp hT (fun _ => false) u parent).card := by
        have hsum_le :
            (((G.nbrs u).filter (fun v => parent != some v)).map
              (fun v => (findPathDFS G target fuel v (some u)).steps)).sum ≤
            7 * (((G.nbrs u).filter (fun v => parent != some v)).map
              (fun v => (SubComp hT (fun _ => false) v (some u)).card)).sum := by
          have hgen : ∀ L : List (Fin S.n), (∀ v ∈ L, v ∈ G.nbrs u ∧ parent ≠ some v) →
              (L.map (fun v => (findPathDFS G target fuel v (some u)).steps)).sum ≤
              7 * (L.map (fun v => (SubComp hT (fun _ => false) v (some u)).card)).sum := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons a as ih =>
              intro ha
              have ha0 := ha a (List.mem_cons_self ..)
              have hstep_a := (hchild a ha0.1 ha0.2).2
              have hstep_as := ih fun x hx => ha x (List.mem_cons_of_mem _ hx)
              simp only [List.map_cons, List.sum_cons, Nat.mul_add]
              omega
          exact hgen _ fun v hv => by
            have := List.mem_filter.mp hv
            exact ⟨this.1, bne_iff_ne.mp this.2⟩
        have hdeg : (G.nbrs u).length ≤ 4 := G.length_le_four u
        omega
      refine ⟨?_, hsteps⟩
      by_cases ht : target ∈ SubComp hT (fun _ => false) u parent
      · simp only [ht, ↓reduceIte]
        rcases subComp_mem_cases hT (fun _ => false) G ht with rfl | ⟨v₀, hv₀, _, hpv₀, ht₀⟩
        · exact absurd rfl hut
        · have hex : ∃ v ∈ G.nbrs u, parent ≠ some v ∧
              (findPathDFS G target fuel v (some u)).val.isSome := by
            refine ⟨v₀, hv₀, hpv₀, ?_⟩
            rw [(hchild v₀ hv₀ hpv₀).1]; simp [ht₀]
          rcases hf1 hex with ⟨v, hv, edges, hpv, hrec, hval⟩
          rw [hval]
          have hcv := (hchild v hv hpv).1
          rw [hrec] at hcv
          by_cases htv : target ∈ SubComp hT (fun _ => false) v (some u)
          · simp only [htv, ↓reduceIte] at hcv
            have hedges : edges = walkEdges (S.treePath hT v target) := Option.some.inj hcv
            subst hedges
            have huv : S.adj.Adj u v := (G.mem_iff u v).mp hv
            have hpath_eq := (subComp_child_prop hT (fun _ => false) hpadj huv rfl hne hpv htv).2.1
            rw [hpath_eq]; rfl
          · simp only [htv, ↓reduceIte] at hcv; cases hcv
      · simp only [ht, ↓reduceIte]
        apply hf2
        intro v hv hpv
        rw [(hchild v hv hpv).1]
        have hnot : target ∉ SubComp hT (fun _ => false) v (some u) := fun htv =>
          ht (subComp_child_prop hT (fun _ => false) hpadj ((G.mem_iff u v).mp hv)
            rfl hne hpv htv).1
        simp [hnot]

/-- Extract the directed edge list of the unique tree path from `u` to `w` in `≤ 7 * S.n` steps. -/
def findTreePathEdges {S : Shape} (G : AdjList S) (u w : Fin S.n) :
    Timed (List (Fin S.n × Fin S.n)) :=
  (findPathDFS G w S.n u none).bind fun res => Timed.tick 1 (res.getD [])

private theorem findTreePathEdges_spec {S : Shape} (hT : S.IsTree) (G : AdjList S)
    (u w : Fin S.n) :
    (findTreePathEdges G u w).val = walkEdges (S.treePath hT u w) ∧
    (findTreePathEdges G u w).steps ≤ 7 * S.n + 1 := by
  have huniv : SubComp hT (fun _ => false) u none = Finset.univ := by
    ext x; simp [mem_subComp_iff]
  have hcard : (SubComp hT (fun _ => false) u none).card = S.n := by
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  rcases findPathDFS_spec hT G w S.n u none (fun _ hp => by cases hp) (by simp) (by omega) with
    ⟨hv, hs⟩
  unfold findTreePathEdges
  simp only [Timed.val_bind, Timed.val_tick, Timed.steps_bind, Timed.steps_tick, hv, huniv,
    Finset.mem_univ, ↓reduceIte, Option.getD_some]
  exact ⟨trivial, by omega⟩

/-! ### Step-counted association-list aggregation for path vectors and directions -/

/-- Look up a `GridPos` value by key in an association list, defaulting to `(0, 0)`. -/
@[expose] def assocLookup {α : Type} [DecidableEq α] (k : α) : List (α × GridPos) → GridPos
  | [] => (0, 0)
  | (k', v) :: rest => if k = k' then v else assocLookup k rest

/-- Add `d` to key `k` in an association list, inserting `(k, d)` if absent. -/
def upsertVec {α : Type} [DecidableEq α] (k : α) (d : GridPos) :
    List (α × GridPos) → Timed (List (α × GridPos))
  | [] => Timed.tick 1 [(k, d)]
  | (k', v) :: rest =>
    if k = k' then Timed.tick 1 ((k', vecAdd v d) :: rest)
    else (upsertVec k d rest).bind fun r => Timed.tick 1 ((k', v) :: r)

private theorem upsertVec_spec {α : Type} [DecidableEq α] (k : α) (d : GridPos) :
    ∀ L : List (α × GridPos), (L.map Prod.fst).Nodup →
      let res := upsertVec k d L
      (res.val.map Prod.fst).Nodup ∧
      res.val.length ≤ L.length + 1 ∧
      (∀ x, assocLookup x res.val =
        if x = k then vecAdd (assocLookup x L) d else assocLookup x L) ∧
      res.steps ≤ L.length + 1
  | [], _ => by
    simp only [upsertVec, Timed.val_tick, Timed.steps_tick, List.map_cons, List.map_nil,
      List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
      List.length_cons, List.length_nil, le_refl, true_and, and_true]
    intro x
    by_cases h : x = k
    · subst h; simp [assocLookup]
    · simp [assocLookup, h]
  | (k', v) :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold upsertVec
    by_cases hk : k = k'
    · subst hk
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, List.map_cons, List.nodup_cons,
        List.length_cons]
      refine ⟨hnd, by omega, fun x => ?_, by omega⟩
      by_cases hx : x = k
      · subst hx; simp [assocLookup]
      · simp [assocLookup, hx]
    · rcases upsertVec_spec k d rest hnd.2 with ⟨hr1, hr2, hr3, hr4⟩
      simp only [hk, ↓reduceIte, Timed.val_bind, Timed.val_tick, Timed.steps_bind, Timed.steps_tick,
        List.map_cons, List.nodup_cons, List.length_cons]
      have hk'_not : k' ∉ ((upsertVec k d rest).val.map Prod.fst) := by
        intro hmem
        have hsub : ∀ M : List (α × GridPos), ∀ y ∈ (upsertVec k d M).val.map Prod.fst,
            y = k ∨ y ∈ M.map Prod.fst := by
          intro M
          induction M with
          | nil =>
            intro y hy
            simp only [upsertVec, Timed.val_tick, List.map_cons, List.map_nil,
              List.mem_singleton] at hy
            exact Or.inl hy
          | cons p ps ih =>
            intro y hy
            unfold upsertVec at hy
            by_cases hkp : k = p.1
            · simp only [hkp, ↓reduceIte, Timed.val_tick, List.map_cons, List.mem_cons] at hy
              rcases hy with rfl | hy
              · exact Or.inl hkp.symm
              · exact Or.inr (List.mem_cons_of_mem _ hy)
            · simp only [hkp, ↓reduceIte, Timed.val_bind, Timed.val_tick, List.map_cons,
                List.mem_cons] at hy
              rcases hy with rfl | hy
              · exact Or.inr (List.mem_cons_self ..)
              · rcases ih y hy with rfl | hy'
                · exact Or.inl rfl
                · exact Or.inr (List.mem_cons_of_mem _ hy')
        rcases hsub rest k' hmem with heq | hmem'
        · exact hk heq.symm
        · exact hnd.1 hmem'
      refine ⟨⟨hk'_not, hr1⟩, by omega, fun x => ?_, by omega⟩
      by_cases hxk' : x = k'
      · subst hxk'
        have hxk : x ≠ k := Ne.symm hk
        simp [assocLookup, hxk]
      · simp only [assocLookup, hxk', ↓reduceIte]
        exact hr3 x

/-- Aggregate coupling displacement vectors along a directed edge list into a `Nodup` association
list. -/
def aggregateEdgesAux {S : Shape} (ops : OpSystem S) :
    List (Fin S.n × Fin S.n) → List (Fin ops.numCouplings × GridPos) →
      Timed (List (Fin ops.numCouplings × GridPos))
  | [], acc => Timed.tick 1 acc
  | (u, v) :: rest, acc =>
    match ops.coupling u v with
    | none => (aggregateEdgesAux ops rest acc).charge 1
    | some c =>
      (upsertVec c (ops.edgeDelta u v) acc).bind fun acc' =>
        aggregateEdgesAux ops rest acc'

private theorem aggregateEdgesAux_spec {S : Shape} (ops : OpSystem S) :
    ∀ {a b : Fin S.n} (p : S.adj.Walk a b) (acc : List (Fin ops.numCouplings × GridPos)),
      (acc.map Prod.fst).Nodup →
      let res := aggregateEdgesAux ops (walkEdges p) acc
      (res.val.map Prod.fst).Nodup ∧
      res.val.length ≤ acc.length + p.length ∧
      (∀ c, assocLookup c res.val = vecAdd (assocLookup c acc) (ops.walkCouplingDelta c p)) ∧
      res.steps ≤ p.length * (acc.length + p.length + 1) + 1
  | _, _, .nil, acc, hnd => by
    simp only [walkEdges, aggregateEdgesAux, Timed.val_tick, Timed.steps_tick,
      SimpleGraph.Walk.length_nil, add_zero, OpSystem.walkCouplingDelta_nil, zero_mul, zero_add]
    exact ⟨hnd, le_refl _, fun c => by simp, le_refl 1⟩
  | a, b, .cons (v := w) hadj rest, acc, hnd => by
    simp only [walkEdges, aggregateEdgesAux, SimpleGraph.Walk.length_cons]
    cases hc : ops.coupling a w with
    | none =>
      rcases aggregateEdgesAux_spec ops rest acc hnd with ⟨hr1, hr2, hr3, hr4⟩
      simp only [Timed.val_charge, Timed.steps_charge]
      refine ⟨hr1, by omega, fun c => ?_, ?_⟩
      · rw [hr3 c]
        have h0 : ops.couplingEdgeDelta c a w = (0, 0) :=
          OpSystem.couplingEdgeDelta_of_ne (by rw [hc]; simp)
        simp [h0]
      · have h1 := Nat.mul_le_mul_left rest.length (show acc.length + rest.length + 1 ≤
          acc.length + (rest.length + 1) + 1 by omega)
        have h2 : (rest.length + 1) * (acc.length + (rest.length + 1) + 1) =
            rest.length * (acc.length + (rest.length + 1) + 1) +
              (acc.length + (rest.length + 1) + 1) := by ring
        omega
    | some c₀ =>
      simp only [Timed.val_bind, Timed.steps_bind]
      rcases upsertVec_spec c₀ (ops.edgeDelta a w) acc hnd with ⟨hu1, hu2, hu3, hu4⟩
      set acc' := (upsertVec c₀ (ops.edgeDelta a w) acc).val
      rcases aggregateEdgesAux_spec ops rest acc' hu1 with ⟨hr1, hr2, hr3, hr4⟩
      refine ⟨hr1, by omega, fun c => ?_, ?_⟩
      · rw [hr3 c, hu3 c]
        by_cases hcc : c = c₀
        · subst hcc
          simp only [↓reduceIte, OpSystem.walkCouplingDelta_cons,
            OpSystem.couplingEdgeDelta_of_eq hc]
          ext <;> simp <;> ring
        · simp [hcc, OpSystem.couplingEdgeDelta_eq, hc, Ne.symm hcc]
      · have h1 := Nat.mul_le_mul_left rest.length (show acc'.length + rest.length + 1 ≤
          acc.length + (rest.length + 1) + 1 by omega)
        have h2 : (rest.length + 1) * (acc.length + (rest.length + 1) + 1) =
            rest.length * (acc.length + (rest.length + 1) + 1) +
              (acc.length + (rest.length + 1) + 1) := by ring
        omega

/-- Split an aggregated coupling-vector list into the sum over `reqList` and the list of nonzero
free coupling-vector pairs. -/
def splitAgg {α : Type} [DecidableEq α] (reqList : List α) :
    List (α × GridPos) → Timed (GridPos × List (α × GridPos))
  | [] => Timed.tick 1 ((0, 0), [])
  | (c, v) :: rest =>
    (splitAgg reqList rest).bind fun res =>
      if c ∈ reqList then Timed.tick 1 (vecAdd v res.1, res.2)
      else if v = (0, 0) then Timed.tick 1 res
      else Timed.tick 1 (res.1, (c, v) :: res.2)

private theorem mem_assocLookup {α : Type} [DecidableEq α] :
    ∀ {L : List (α × GridPos)}, (L.map Prod.fst).Nodup →
      ∀ {k : α} {v : GridPos}, (k, v) ∈ L → assocLookup k L = v
  | [], _, _, _, h => by cases h
  | (k', v') :: rest, hnd, k, v, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hEq | hmem'
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      simp [assocLookup]
    · have hne : k ≠ k' := fun h => hnd.1 (h ▸ List.mem_map_of_mem hmem')
      simp only [assocLookup, hne, ↓reduceIte]
      exact mem_assocLookup hnd.2 hmem'

private theorem not_mem_assocLookup {α : Type} [DecidableEq α] :
    ∀ (L : List (α × GridPos)) (k : α), k ∉ L.map Prod.fst → assocLookup k L = (0, 0)
  | [], _, _ => rfl
  | (k', v') :: rest, k, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [assocLookup, hnot.1, ↓reduceIte]
    exact not_mem_assocLookup rest k hnot.2

private theorem splitAgg_spec {α : Type} [DecidableEq α] (reqList : List α) (f : α → GridPos) :
    ∀ L : List (α × GridPos), (L.map Prod.fst).Nodup → (∀ p ∈ L, p.2 = f p.1) →
      let res := splitAgg reqList L
      res.val.1 = (∑ c ∈ (L.map Prod.fst).toFinset.filter (fun c => c ∈ reqList), (f c).1,
                   ∑ c ∈ (L.map Prod.fst).toFinset.filter (fun c => c ∈ reqList), (f c).2) ∧
      (res.val.2.map Prod.fst).Nodup ∧
      res.val.2.length ≤ L.length ∧
      (∀ p, p ∈ res.val.2 ↔ p ∈ L ∧ p.1 ∉ reqList ∧ p.2 ≠ (0, 0)) ∧
      res.steps ≤ L.length + 1
  | [], _, _ => by simp [splitAgg]
  | (c, v) :: rest, hnd, hf => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hcv : v = f c := hf (c, v) (List.mem_cons_self ..)
    rcases splitAgg_spec reqList f rest hnd.2 (fun p hp => hf p (List.mem_cons_of_mem _ hp)) with
      ⟨h1, h2, h3, h4, h5⟩
    unfold splitAgg
    simp only [Timed.val_bind, Timed.steps_bind, List.map_cons, List.toFinset_cons,
      List.length_cons]
    have hc_not : c ∉ (rest.map Prod.fst).toFinset := by simpa using hnd.1
    by_cases hcr : c ∈ reqList
    · simp only [hcr, ↓reduceIte, Timed.val_tick, Timed.steps_tick]
      refine ⟨?_, h2, by omega, ?_, by omega⟩
      · rw [Finset.filter_insert]
        simp only [hcr, ↓reduceIte]
        rw [Finset.sum_insert (by simp [hc_not]), Finset.sum_insert (by simp [hc_not]), h1, hcv]
        rfl
      · intro p
        rw [h4 p]
        constructor
        · rintro ⟨hp, hnr, hnz⟩; exact ⟨List.mem_cons_of_mem _ hp, hnr, hnz⟩
        · rintro ⟨hp, hnr, hnz⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact absurd hcr hnr
          · exact ⟨hp', hnr, hnz⟩
    · simp only [hcr, ↓reduceIte]
      have hfilt : (insert c (rest.map Prod.fst).toFinset).filter (fun x => x ∈ reqList) =
          (rest.map Prod.fst).toFinset.filter (fun x => x ∈ reqList) := by
        rw [Finset.filter_insert]; simp only [hcr, ↓reduceIte]
      by_cases hv0 : v = (0, 0)
      · simp only [hv0, ↓reduceIte, Timed.val_tick, Timed.steps_tick]
        refine ⟨by rw [hfilt]; exact h1, h2, by omega, ?_, by omega⟩
        intro p
        rw [h4 p]
        constructor
        · rintro ⟨hp, hnr, hnz⟩; exact ⟨List.mem_cons_of_mem _ hp, hnr, hnz⟩
        · rintro ⟨hp, hnr, hnz⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact False.elim (hnz rfl)
          · exact ⟨hp', hnr, hnz⟩
      · simp only [hv0, ↓reduceIte, Timed.val_tick, Timed.steps_tick, List.map_cons,
          List.nodup_cons, List.length_cons]
        have hc_not_res : c ∉ (splitAgg reqList rest).val.2.map Prod.fst := by
          intro hm
          rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
          exact hnd.1 (List.mem_map_of_mem ((h4 p).mp hp).1)
        refine ⟨by rw [hfilt]; exact h1, ⟨hc_not_res, h2⟩, by omega, ?_, by omega⟩
        intro p
        rw [List.mem_cons, h4 p]
        constructor
        · rintro (rfl | ⟨hp, hnr, hnz⟩)
          · exact ⟨List.mem_cons_self .., hcr, hv0⟩
          · exact ⟨List.mem_cons_of_mem _ hp, hnr, hnz⟩
        · rintro ⟨hp, hnr, hnz⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inl rfl
          · exact Or.inr ⟨hp', hnr, hnz⟩

/-- Look up a `ℕ` multiplicity by key in an association list, defaulting to `0`. -/
@[expose] def assocLookupNat {α : Type} [DecidableEq α] (k : α) : List (α × ℕ) → ℕ
  | [] => 0
  | (k', m) :: rest => if k = k' then m else assocLookupNat k rest

/-- Add `m` to key `k` in a `ℕ` association list, inserting `(k, m)` if absent. -/
def upsertNat {α : Type} [DecidableEq α] (k : α) (m : ℕ) : List (α × ℕ) → Timed (List (α × ℕ))
  | [] => Timed.tick 1 [(k, m)]
  | (k', m') :: rest =>
    if k = k' then Timed.tick 1 ((k', m' + m) :: rest)
    else (upsertNat k m rest).bind fun r => Timed.tick 1 ((k', m') :: r)

private theorem upsertNat_spec {α : Type} [DecidableEq α] (k : α) (m : ℕ) :
    ∀ L : List (α × ℕ), (L.map Prod.fst).Nodup →
      let res := upsertNat k m L
      (res.val.map Prod.fst).Nodup ∧
      res.val.length ≤ L.length + 1 ∧
      (∀ x, x ∈ res.val.map Prod.fst ↔ x = k ∨ x ∈ L.map Prod.fst) ∧
      (∀ x, assocLookupNat x res.val =
        if x = k then assocLookupNat x L + m else assocLookupNat x L) ∧
      res.steps ≤ L.length + 1
  | [], _ => by
    simp only [upsertNat, Timed.val_tick, Timed.steps_tick, List.map_cons, List.map_nil,
      List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
      List.length_cons, List.length_nil, le_refl, List.mem_singleton, or_false, implies_true,
      true_and, and_true]
    intro x
    by_cases h : x = k
    · subst h; simp [assocLookupNat]
    · simp [assocLookupNat, h]
  | (k', m') :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold upsertNat
    by_cases hk : k = k'
    · subst hk
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, List.map_cons, List.nodup_cons,
        List.length_cons, List.mem_cons]
      refine ⟨hnd, by omega, fun x => by tauto, fun x => ?_, by omega⟩
      by_cases hx : x = k
      · subst hx; simp [assocLookupNat]
      · simp [assocLookupNat, hx]
    · rcases upsertNat_spec k m rest hnd.2 with ⟨hr1, hr2, hr3, hr4, hr5⟩
      simp only [hk, ↓reduceIte, Timed.val_bind, Timed.val_tick, Timed.steps_bind, Timed.steps_tick,
        List.map_cons, List.nodup_cons, List.length_cons, List.mem_cons]
      have hk'_not : k' ∉ (upsertNat k m rest).val.map Prod.fst := by
        rw [hr3 k']
        rintro (h | h)
        · exact hk h.symm
        · exact hnd.1 h
      refine ⟨⟨hk'_not, hr1⟩, by omega, fun x => by rw [hr3 x]; tauto, fun x => ?_, by omega⟩
      by_cases hxk' : x = k'
      · subst hxk'; simp [assocLookupNat, Ne.symm hk]
      · simp only [assocLookupNat, hxk', ↓reduceIte]; exact hr4 x

/-- Group nonzero coupling-vector pairs by primitive positive direction `posDirOf`, summing their
multiplicities `posMultOf`. -/
def groupByPosDirAux {α : Type} :
    List (α × GridPos) → List (GridPos × ℕ) → Timed (List (GridPos × ℕ))
  | [], acc => Timed.tick 1 acc
  | (_, v) :: rest, acc =>
    (upsertNat (posDirOf v) (posMultOf v) acc).bind fun acc' =>
      groupByPosDirAux rest acc'

private theorem groupByPosDirAux_spec {α : Type} :
    ∀ (L : List (α × GridPos)) (acc : List (GridPos × ℕ)),
      (L.map Prod.fst).Nodup → (acc.map Prod.fst).Nodup →
      let res := groupByPosDirAux L acc
      (res.val.map Prod.fst).Nodup ∧
      (∀ d, d ∈ res.val.map Prod.fst ↔ d ∈ acc.map Prod.fst ∨ ∃ p ∈ L, posDirOf p.2 = d) ∧
      (∀ d, assocLookupNat d res.val =
        assocLookupNat d acc +
          ((L.filter (fun p => decide (posDirOf p.2 = d))).map (fun p => posMultOf p.2)).sum) ∧
      res.steps ≤ L.length * (acc.length + L.length + 1) + 1
  | [], acc, _, hacc => by
    simp [groupByPosDirAux, hacc]
  | (c, v) :: rest, acc, hnd, hacc => by
    unfold groupByPosDirAux
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases upsertNat_spec (posDirOf v) (posMultOf v) acc hacc with ⟨hu1, hu2, hu3, hu4, hu5⟩
    set acc' := (upsertNat (posDirOf v) (posMultOf v) acc).val
    rcases groupByPosDirAux_spec rest acc' hnd.2 hu1 with ⟨hr1, hr2, hr3, hr4⟩
    refine ⟨hr1, fun d => ?_, fun d => ?_, ?_⟩
    · rw [hr2 d, hu3 d]
      constructor
      · rintro ((rfl | hm) | ⟨p, hp, rfl⟩)
        · exact Or.inr ⟨(c, v), List.mem_cons_self .., rfl⟩
        · exact Or.inl hm
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
      · rintro (hm | ⟨p, hp, rfl⟩)
        · exact Or.inl (Or.inr hm)
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨p, hp', rfl⟩
    · rw [hr3 d, hu4 d, List.filter_cons]
      by_cases hd : posDirOf v = d
      · simp only [hd, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
      · have hne : d ≠ posDirOf v := Ne.symm hd
        simp only [hne, hd, decide_false, Bool.false_eq_true, ↓reduceIte]
    · have h1 : rest.length * (acc'.length + rest.length + 1) ≤
          rest.length * (acc.length + (rest.length + 1) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : (rest.length + 1) * (acc.length + (rest.length + 1) + 1) =
          rest.length * (acc.length + (rest.length + 1) + 1) +
            (acc.length + (rest.length + 1) + 1) := by ring
      omega

private theorem mem_assocLookupNat {α : Type} [DecidableEq α] :
    ∀ {L : List (α × ℕ)}, (L.map Prod.fst).Nodup →
      ∀ {k : α} {m : ℕ}, (k, m) ∈ L → assocLookupNat k L = m
  | [], _, _, _, h => by cases h
  | (k', m') :: rest, hnd, k, m, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hEq | hmem'
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp [assocLookupNat]
    · have hne : k ≠ k' := fun h => hnd.1 (h ▸ List.mem_map_of_mem hmem')
      simp only [assocLookupNat, hne, ↓reduceIte]
      exact mem_assocLookupNat hnd.2 hmem'

/-- Step-counted filter-and-project `Prod.snd` on a list of `(α × GridPos)` pairs. -/
def timedFilterVecs {α : Type} (pred : GridPos → Bool) :
    List (α × GridPos) → Timed (List GridPos)
  | [] => Timed.tick 1 []
  | (_, v) :: rest =>
    (timedFilterVecs pred rest).bind fun r =>
      if pred v then Timed.tick 1 (v :: r) else Timed.tick 1 r

private theorem timedFilterVecs_spec {α : Type} (pred : GridPos → Bool) :
    ∀ L : List (α × GridPos),
      (timedFilterVecs pred L).val = (L.filter (fun p => pred p.2)).map Prod.snd ∧
      (timedFilterVecs pred L).steps ≤ 2 * L.length + 1
  | [] => by simp [timedFilterVecs]
  | (c, v) :: rest => by
    rcases timedFilterVecs_spec pred rest with ⟨hv, hs⟩
    unfold timedFilterVecs
    simp only [Timed.val_bind, Timed.steps_bind, List.filter_cons, List.length_cons]
    cases hp : pred v <;> simp [hv] <;> omega

/-! ### Sublist vs. Finset subset correspondence -/

private theorem sublist_map_snd_iff_finset {α : Type} [DecidableEq α] (f : α → GridPos) :
    ∀ (L : List (α × GridPos)), (L.map Prod.fst).Nodup → (∀ p ∈ L, p.2 = f p.1) →
      ∀ s : GridPos,
        (∃ sub : List GridPos, sub.Sublist (L.map Prod.snd) ∧
          ((sub.map Prod.fst).sum, (sub.map Prod.snd).sum) = s) ↔
        (∃ A ⊆ (L.map Prod.fst).toFinset,
          (∑ c ∈ A, (f c).1, ∑ c ∈ A, (f c).2) = s)
  | [], _, _, s => by
    constructor
    · rintro ⟨sub, hsub, rfl⟩
      rw [List.map_nil, List.sublist_nil] at hsub; subst hsub
      exact ⟨∅, Finset.empty_subset _, by simp⟩
    · rintro ⟨A, hA, rfl⟩
      simp only [List.map_nil, List.toFinset_nil, Finset.subset_empty] at hA; subst hA
      exact ⟨[], List.Sublist.slnil, by simp⟩
  | (c, v) :: rest, hnd, hf, s => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hcv : v = f c := hf (c, v) (List.mem_cons_self ..)
    have ih :=
      sublist_map_snd_iff_finset f rest hnd.2 (fun p hp => hf p (List.mem_cons_of_mem _ hp))
    have hc_not : c ∉ (rest.map Prod.fst).toFinset := by simpa using hnd.1
    constructor
    · rintro ⟨sub, hsub, hs⟩
      cases hsub with
      | cons _ hsub' =>
        rcases (ih s).mp ⟨sub, hsub', hs⟩ with ⟨A, hA, hAs⟩
        exact ⟨A, hA.trans (by simp [Finset.subset_insert]), hAs⟩
      | @cons_cons sub' _ _ hsub' =>
        simp only [List.map_cons, List.sum_cons] at hs
        rcases (ih ((sub'.map Prod.fst).sum, (sub'.map Prod.snd).sum)).mp ⟨sub', hsub', rfl⟩ with
          ⟨A, hA, hAs⟩
        have hcA : c ∉ A := fun hm => hc_not (hA hm)
        refine ⟨insert c A, ?_, ?_⟩
        · rw [List.map_cons, List.toFinset_cons]
          exact Finset.insert_subset_insert c hA
        · rw [Finset.sum_insert hcA, Finset.sum_insert hcA]
          have h1 := congrArg Prod.fst hAs
          have h2 := congrArg Prod.snd hAs
          dsimp only at h1 h2
          rw [h1, h2, ← hcv]; exact hs
    · rintro ⟨A, hA, hs⟩
      rw [List.map_cons, List.toFinset_cons] at hA
      by_cases hcA : c ∈ A
      · have hA' : A.erase c ⊆ (rest.map Prod.fst).toFinset := by
          intro x hx
          have hx' := Finset.mem_erase.mp hx
          rcases Finset.mem_insert.mp (hA hx'.2) with rfl | hm
          · exact absurd rfl hx'.1
          · exact hm
        rcases (ih (∑ x ∈ A.erase c, (f x).1, ∑ x ∈ A.erase c, (f x).2)).mpr
          ⟨A.erase c, hA', rfl⟩ with ⟨sub', hsub', hsub_eq⟩
        refine ⟨v :: sub', hsub'.cons_cons v, ?_⟩
        have h1 := congrArg Prod.fst hsub_eq
        have h2 := congrArg Prod.snd hsub_eq
        dsimp only at h1 h2
        simp only [List.map_cons, List.sum_cons, h1, h2, hcv]
        rw [Finset.add_sum_erase A (fun x => (f x).1) hcA,
          Finset.add_sum_erase A (fun x => (f x).2) hcA]
        exact hs
      · have hA' : A ⊆ (rest.map Prod.fst).toFinset := by
          intro x hx
          rcases Finset.mem_insert.mp (hA hx) with rfl | hm
          · exact absurd hx hcA
          · exact hm
        rcases (ih s).mpr ⟨A, hA', hs⟩ with ⟨sub', hsub', hsub_eq⟩
        exact ⟨sub', hsub'.cons v, hsub_eq⟩

/-! ### Step-counted pair test and all-entity enumeration -/

/-- Run `subsetDPCheck` for each direction group `(dir, S_max) ∈ dirGroups`. -/
def testDirGroups {k : ℕ} (R : ℕ) (startOff : GridPos) (freePairs : List (Fin k × GridPos)) :
    List (GridPos × ℕ) → Timed Bool
  | [] => Timed.tick 1 false
  | (dir, sMax) :: rest =>
    (timedFilterVecs (fun v => decide (posDirOf v ≠ dir)) freePairs).bind fun otherVecs =>
      (subsetDPCheck R otherVecs (fun s => segHitsUnitSquare (vecAdd startOff s) dir sMax)).bind
        fun hit =>
          if hit then Timed.tick 1 true
          else (testDirGroups R startOff freePairs rest).charge 1

private theorem l1Norm_sum_filter_le {α : Type} (pred : GridPos → Bool) :
    ∀ L : List (α × GridPos),
      (((L.filter (fun p => pred p.2)).map Prod.snd).map l1Norm).sum ≤
        ((L.map Prod.snd).map l1Norm).sum
  | [] => le_refl 0
  | (_, v) :: rest => by
    have ih := l1Norm_sum_filter_le pred rest
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases pred v with
    | true => simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem testDirGroups_spec {k : ℕ} (R : ℕ) (startOff : GridPos)
    (freePairs : List (Fin k × GridPos))
    (hnorm : ((freePairs.map Prod.snd).map l1Norm).sum ≤ R) :
    ∀ dirGroups : List (GridPos × ℕ),
      ((testDirGroups R startOff freePairs dirGroups).val = true ↔
        ∃ p ∈ dirGroups, ∃ sub : List GridPos,
          sub.Sublist ((freePairs.filter (fun q => decide (posDirOf q.2 ≠ p.1))).map Prod.snd) ∧
          segHitsUnitSquare (vecAdd startOff ((sub.map Prod.fst).sum, (sub.map Prod.snd).sum))
            p.1 p.2 = true) ∧
      (testDirGroups R startOff freePairs dirGroups).steps ≤
        dirGroups.length *
          ((freePairs.length + 1) * (10 * (2 * R + 1) ^ 2 + 30 * (2 * R + 1) + 40) +
            2 * freePairs.length + 3) + 1
  | [] => by simp [testDirGroups]
  | (dir, sMax) :: rest => by
    unfold testDirGroups
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    rcases timedFilterVecs_spec (fun v => decide (posDirOf v ≠ dir)) freePairs with ⟨hfv, hfs⟩
    set otherVecs := (timedFilterVecs (fun v => decide (posDirOf v ≠ dir)) freePairs).val
    have hnorm' : (otherVecs.map l1Norm).sum ≤ R := by
      rw [hfv]
      exact le_trans (l1Norm_sum_filter_le (fun v => decide (posDirOf v ≠ dir)) freePairs) hnorm
    have hlen' : otherVecs.length ≤ freePairs.length := by
      rw [hfv, List.length_map]; exact List.length_filter_le _ _
    rcases subsetDPCheck_spec R otherVecs
      (fun s => segHitsUnitSquare (vecAdd startOff s) dir sMax) hnorm' with ⟨hdv, hds⟩
    rcases testDirGroups_spec R startOff freePairs hnorm rest with ⟨hrv, hrs⟩
    have hds' : (subsetDPCheck R otherVecs
        (fun s => segHitsUnitSquare (vecAdd startOff s) dir sMax)).steps ≤
        (freePairs.length + 1) * (10 * (2 * R + 1) ^ 2 + 30 * (2 * R + 1) + 40) :=
      le_trans hds (Nat.mul_le_mul_right _ (by omega))
    set C := (freePairs.length + 1) * (10 * (2 * R + 1) ^ 2 + 30 * (2 * R + 1) + 40) +
      2 * freePairs.length + 3
    have hmul : (rest.length + 1) * C = rest.length * C + C := by ring
    cases hhit : (subsetDPCheck R otherVecs
        (fun s => segHitsUnitSquare (vecAdd startOff s) dir sMax)).val with
    | true =>
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
      rcases hdv.mp hhit with ⟨sub, hsub, hseg⟩
      rw [hfv] at hsub
      exact ⟨⟨(dir, sMax), List.mem_cons_self .., sub, hsub, hseg⟩, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
      refine ⟨?_, by omega⟩
      rw [hrv]
      constructor
      · rintro ⟨p, hp, sub, hsub, hseg⟩
        exact ⟨p, List.mem_cons_of_mem _ hp, sub, hsub, hseg⟩
      · rintro ⟨p, hp, sub, hsub, hseg⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [← hfv] at hsub
          have ht := hdv.mpr ⟨sub, hsub, hseg⟩
          rw [hhit] at ht; cases ht
        · exact ⟨p, hp', sub, hsub, hseg⟩

/-- Test whether a raw pair `(b₁, off₁, req₁)` and `(b₂, off₂, req₂)` satisfies
`DiscreteRawCollides` along tree `S`. -/
def testDiscreteRawPair {S : Shape} (G : AdjList S) (ops : OpSystem S)
    (b₁ : Fin S.n) (off₁ : GridPos) (req₁ : Option (Fin ops.numCouplings))
    (b₂ : Fin S.n) (off₂ : GridPos) (req₂ : Option (Fin ops.numCouplings)) : Timed Bool :=
  (findTreePathEdges G b₁ b₂).bind fun edges =>
    (aggregateEdgesAux ops edges []).bind fun agg =>
      let reqList := req₁.toList ++ req₂.toList
      (splitAgg reqList agg).bind fun split =>
        let baseOff := vecSub (vecAdd (S.pos b₂) off₂) (vecAdd (S.pos b₁) off₁)
        let startOff := vecAdd baseOff split.1
        let freePairs := split.2
        (timedFilterVecs (fun _ => true) freePairs).bind fun allFreeVecs =>
          (subsetDPCheck S.n allFreeVecs (fun s => decide (vecAdd startOff s = (0, 0)))).bind
            fun hit0 =>
              if hit0 then Timed.tick 1 true
              else
                (groupByPosDirAux freePairs []).bind fun dirGroups =>
                  testDirGroups S.n startOff freePairs dirGroups

/-- Test whether a pair of entities `(e₁, e₂)` satisfies `DiscretePairCollides`. -/
def testDiscretePair {S : Shape} (G : AdjList S) (ops : OpSystem S)
    (e₁ e₂ : Entity ops) : Timed Bool :=
  testDiscreteRawPair G ops e₁.base e₁.offset e₁.req e₂.base e₂.offset e₂.req

/-- Specification and step-count bound for `testDiscreteRawPair`. -/
theorem testDiscreteRawPair_spec {S : Shape} (hT : S.IsTree) (G : AdjList S)
    (ops : OpSystem S) (b₁ : Fin S.n) (off₁ : GridPos) (req₁ : Option (Fin ops.numCouplings))
    (b₂ : Fin S.n) (off₂ : GridPos) (req₂ : Option (Fin ops.numCouplings)) :
    let D := (((Finset.univ.image (treePathVecs hT ops b₁ b₂)).erase (0, 0)).image posDirOf).card
    ((testDiscreteRawPair G ops b₁ off₁ req₁ b₂ off₂ req₂).val = true ↔
      DiscreteRawCollides hT ops b₁ off₁ req₁ b₂ off₂ req₂) ∧
    (testDiscreteRawPair G ops b₁ off₁ req₁ b₂ off₂ req₂).steps ≤ 475 * (D + 1) * S.n ^ 3 := by
  unfold testDiscreteRawPair
  simp only [Timed.val_bind, Timed.steps_bind]
  set vec : Fin ops.numCouplings → GridPos := treePathVecs hT ops b₁ b₂
  set reqList := req₁.toList ++ req₂.toList
  set reqSet := reqList.toFinset
  set baseOff : GridPos := vecSub (vecAdd (S.pos b₂) off₂) (vecAdd (S.pos b₁) off₁)
  set D := (((Finset.univ.image vec).erase (0, 0)).image posDirOf).card
  have hn_pos : 1 ≤ S.n := by have := S.anchor.isLt; omega
  rcases findTreePathEdges_spec hT G b₁ b₂ with ⟨hpv, hps⟩
  set edges := (findTreePathEdges G b₁ b₂).val
  have hp_len : (S.treePath hT b₁ b₂).length ≤ S.n - 1 :=
    isPath_length_le_n_sub_one (S.treePath_isPath hT b₁ b₂)
  have hedges_eq : edges = walkEdges (S.treePath hT b₁ b₂) := hpv
  rcases aggregateEdgesAux_spec ops (S.treePath hT b₁ b₂) [] List.nodup_nil with
    ⟨ha1, ha2, ha3, ha4⟩
  rw [← hedges_eq] at ha1 ha2 ha3 ha4
  set agg := (aggregateEdgesAux ops edges []).val
  have hagg_f : ∀ p ∈ agg, p.2 = vec p.1 := fun p hp => by
    have h1 := mem_assocLookup ha1 hp
    have h2 := ha3 p.1
    rw [h1] at h2
    simpa [assocLookup, vec] using h2
  have hagg_zero : ∀ c, c ∉ agg.map Prod.fst → vec c = (0, 0) := fun c hc => by
    have h1 := not_mem_assocLookup agg c hc
    have h2 := ha3 c
    rw [h1] at h2
    simpa [assocLookup, vec] using h2.symm
  rcases splitAgg_spec reqList vec agg ha1 hagg_f with ⟨hs1, hs2, hs3, hs4, hs5⟩
  set split := (splitAgg reqList agg).val
  set startOff := vecAdd baseOff split.1
  set freePairs := split.2
  have hreq_eq : split.1 = (∑ c ∈ reqSet, (vec c).1, ∑ c ∈ reqSet, (vec c).2) := by
    rw [hs1]
    have hgen : ∀ coord : GridPos → ℤ, coord (0, 0) = 0 →
        (∑ c ∈ (agg.map Prod.fst).toFinset.filter (fun c => c ∈ reqList), coord (vec c)) =
        ∑ c ∈ reqSet, coord (vec c) := by
      intro coord h0
      refine Finset.sum_subset ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, List.mem_toFinset] at hc
        simp only [reqSet, List.mem_toFinset]
        exact hc.2
      · intro c hc hnot
        simp only [Finset.mem_filter, List.mem_toFinset, not_and] at hnot
        have hcr : c ∈ reqList := by simpa [reqSet, reqList] using hc
        have hnot_agg : c ∉ agg.map Prod.fst := fun hm => hnot hm hcr
        rw [hagg_zero c hnot_agg, h0]
    exact Prod.ext (hgen Prod.fst rfl) (hgen Prod.snd rfl)
  have hfree_f : ∀ p ∈ freePairs, p.2 = vec p.1 := fun p hp => hagg_f p ((hs4 p).mp hp).1
  have hfree_mem : ∀ c, c ∈ freePairs.map Prod.fst ↔ c ∉ reqSet ∧ vec c ≠ (0, 0) := by
    intro c
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
      rcases (hs4 p).mp hp with ⟨hpA, hnr, hnz⟩
      have hpf := hagg_f p hpA
      exact ⟨by simpa [reqSet, reqList] using hnr, by rw [← hpf]; exact hnz⟩
    · rintro ⟨hnr, hnz⟩
      have hin : c ∈ agg.map Prod.fst := by
        by_contra hnot; exact hnz (hagg_zero c hnot)
      rcases List.mem_map.mp hin with ⟨p, hpA, rfl⟩
      have hpf := hagg_f p hpA
      have hpF : p ∈ freePairs := (hs4 p).mpr
        ⟨hpA, by simpa [reqSet, reqList] using hnr, by rw [hpf]; exact hnz⟩
      exact List.mem_map_of_mem hpF
  have hfree_norm : ((freePairs.map Prod.snd).map l1Norm).sum ≤ S.n := by
    have hsum_eq : ∀ L : List (Fin ops.numCouplings × GridPos),
        (L.map Prod.fst).Nodup → (∀ p ∈ L, p.2 = vec p.1) →
        ((L.map Prod.snd).map l1Norm).sum = ∑ c ∈ (L.map Prod.fst).toFinset, l1Norm (vec c) := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons p ps ih =>
        intro hnd hf
        simp only [List.map_cons, List.nodup_cons] at hnd
        have hpv' : p.2 = vec p.1 := hf p (List.mem_cons_self ..)
        rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa using hnd.1), hpv',
          ih hnd.2 (fun q hq => hf q (List.mem_cons_of_mem _ hq))]
    rw [hsum_eq freePairs hs2 hfree_f]
    calc ∑ c ∈ (freePairs.map Prod.fst).toFinset, l1Norm (vec c)
        ≤ ∑ c : Fin ops.numCouplings, l1Norm (vec c) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ (S.treePath hT b₁ b₂).length :=
          sum_l1Norm_walkCouplingDelta_le_length ops (S.treePath hT b₁ b₂)
      _ ≤ S.n := by omega
  rcases timedFilterVecs_spec (fun _ => true) freePairs with ⟨hf0v, hf0s⟩
  set allFreeVecs := (timedFilterVecs (fun _ => true) freePairs).val
  have hall_eq : allFreeVecs = freePairs.map Prod.snd := by rw [hf0v, List.filter_true]
  rcases subsetDPCheck_spec S.n allFreeVecs (fun s => decide (vecAdd startOff s = (0, 0)))
    (by rw [hall_eq]; exact hfree_norm) with ⟨hdp0v, hdp0s⟩
  rcases groupByPosDirAux_spec freePairs [] hs2 List.nodup_nil with ⟨hg1, hg2, hg3, hg4⟩
  set dirGroups := (groupByPosDirAux freePairs []).val
  have hdir_len : dirGroups.length ≤ D := by
    rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hg1]
    refine Finset.card_le_card fun d hd => ?_
    rw [List.mem_toFinset, hg2 d] at hd
    rcases hd with hnil | ⟨p, hp, rfl⟩
    · simp at hnil
    · have hp_info := (hs4 p).mp hp
      have hp_f := hagg_f p hp_info.1
      rw [hp_f]
      refine Finset.mem_image.mpr ⟨vec p.1, Finset.mem_erase.mpr
        ⟨by rw [← hp_f]; exact hp_info.2.2, Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩⟩,
        rfl⟩
  rcases testDirGroups_spec S.n startOff freePairs hfree_norm dirGroups with ⟨htdv, htds⟩
  -- Equivalence for Check 0
  have hcheck0_iff :
      (subsetDPCheck S.n allFreeVecs (fun s => decide (vecAdd startOff s = (0, 0)))).val = true ↔
      (∃ A : Finset (Fin ops.numCouplings), Disjoint A reqSet ∧
        vecAdd baseOff (vecAdd (∑ c ∈ reqSet, (vec c).1, ∑ c ∈ reqSet, (vec c).2)
          (∑ c ∈ A, (vec c).1, ∑ c ∈ A, (vec c).2)) = (0, 0)) := by
    rw [hdp0v, hall_eq]
    constructor
    · rintro ⟨sub, hsub, h0⟩
      rw [decide_eq_true_eq] at h0
      rcases (sublist_map_snd_iff_finset vec freePairs hs2 hfree_f
        ((sub.map Prod.fst).sum, (sub.map Prod.snd).sum)).mp ⟨sub, hsub, rfl⟩ with ⟨A, hA, hAs⟩
      refine ⟨A, Finset.disjoint_left.mpr fun c hc => ?_, ?_⟩
      · exact ((hfree_mem c).mp (List.mem_toFinset.mp (hA hc))).1
      · rw [hAs, ← hreq_eq]
        ext <;> simp only [vecAdd_fst, vecAdd_snd] <;>
          simp only [startOff, vecAdd_fst, vecAdd_snd, Prod.ext_iff] at h0 <;> omega
    · rintro ⟨A, hdisj, h0⟩
      let A' := A ∩ (freePairs.map Prod.fst).toFinset
      have hsum_eq : (∑ c ∈ A', (vec c).1, ∑ c ∈ A', (vec c).2) =
          (∑ c ∈ A, (vec c).1, ∑ c ∈ A, (vec c).2) := by
        have hgen : ∀ coord : GridPos → ℤ, coord (0, 0) = 0 →
            (∑ c ∈ A', coord (vec c)) = ∑ c ∈ A, coord (vec c) := fun coord h0' =>
          Finset.sum_subset Finset.inter_subset_left fun c hc hnot => by
            simp only [A', Finset.mem_inter, List.mem_toFinset, not_and] at hnot
            have hnr : c ∉ reqSet := Finset.disjoint_left.mp hdisj hc
            have hzero : vec c = (0, 0) := by
              by_contra hnz; exact hnot hc ((hfree_mem c).mpr ⟨hnr, hnz⟩)
            rw [hzero, h0']
        exact Prod.ext (hgen Prod.fst rfl) (hgen Prod.snd rfl)
      rcases (sublist_map_snd_iff_finset vec freePairs hs2 hfree_f
        (∑ c ∈ A, (vec c).1, ∑ c ∈ A, (vec c).2)).mpr
        ⟨A', Finset.inter_subset_right, hsum_eq⟩ with ⟨sub, hsub, hsub_eq⟩
      refine ⟨sub, hsub, decide_eq_true ?_⟩
      rw [hsub_eq]; dsimp only [startOff]; rw [hreq_eq]
      ext <;> simp only [vecAdd_fst, vecAdd_snd] <;>
        simp only [vecAdd_fst, vecAdd_snd, Prod.ext_iff] at h0 <;> omega
  -- Helper connecting `dirGroups` multiplicity sum to Finset sum
  have hdir_mult_eq : ∀ d, assocLookupNat d dirGroups =
      ∑ c ∈ Finset.univ.filter (fun c => c ∉ reqSet ∧ vec c ≠ (0, 0) ∧ posDirOf (vec c) = d),
        posMultOf (vec c) := by
    intro d
    rw [hg3 d]; simp only [assocLookupNat, zero_add]
    have hL_sum : ∀ L : List (Fin ops.numCouplings × GridPos),
        (L.map Prod.fst).Nodup → (∀ p ∈ L, p.2 = vec p.1) →
        ((L.filter (fun p => decide (posDirOf p.2 = d))).map (fun p => posMultOf p.2)).sum =
        ∑ c ∈ (L.map Prod.fst).toFinset.filter (fun c => posDirOf (vec c) = d),
          posMultOf (vec c) := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons p ps ih =>
        intro hnd hf
        simp only [List.map_cons, List.nodup_cons] at hnd
        have hpv' : p.2 = vec p.1 := hf p (List.mem_cons_self ..)
        rw [List.filter_cons, List.map_cons, List.toFinset_cons, Finset.filter_insert]
        by_cases hpd : posDirOf (vec p.1) = d
        · simp only [hpv', hpd, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
          rw [Finset.sum_insert (by simp [hnd.1]),
            ih hnd.2 (fun q hq => hf q (List.mem_cons_of_mem _ hq))]
        · simp only [hpv', hpd, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd.2 (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    rw [hL_sum freePairs hs2 hfree_f]
    congr 1
    ext c
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_univ, true_and, hfree_mem c]
    tauto
  -- Equivalence for Check dir
  have hcheckDir_iff :
      (testDirGroups S.n startOff freePairs dirGroups).val = true ↔
      (∃ dir : GridPos,
        (∃ c, c ∉ reqSet ∧ vec c ≠ (0, 0) ∧ posDirOf (vec c) = dir) ∧
        ∃ A : Finset (Fin ops.numCouplings), Disjoint A reqSet ∧
          (∀ c ∈ A, vec c ≠ (0, 0) → posDirOf (vec c) ≠ dir) ∧
          segHitsUnitSquare
            (vecAdd baseOff (vecAdd (∑ c ∈ reqSet, (vec c).1, ∑ c ∈ reqSet, (vec c).2)
              (∑ c ∈ A, (vec c).1, ∑ c ∈ A, (vec c).2)))
            dir
            (∑ c ∈ Finset.univ.filter
              (fun c => c ∉ reqSet ∧ vec c ≠ (0, 0) ∧ posDirOf (vec c) = dir),
              posMultOf (vec c)) = true) := by
    rw [htdv]
    constructor
    · rintro ⟨⟨dir, sMax⟩, hp_mem, sub, hsub, hseg⟩
      have hsMax_eq : sMax = ∑ c ∈ Finset.univ.filter
          (fun c => c ∉ reqSet ∧ vec c ≠ (0, 0) ∧ posDirOf (vec c) = dir), posMultOf (vec c) := by
        rw [← hdir_mult_eq dir, mem_assocLookupNat hg1 hp_mem]
      have hdir_ex : ∃ c, c ∉ reqSet ∧ vec c ≠ (0, 0) ∧ posDirOf (vec c) = dir := by
        have hm := (hg2 dir).mp (List.mem_map_of_mem hp_mem)
        rcases hm with hnil | ⟨q, hq, rfl⟩
        · simp at hnil
        · have hqi := (hs4 q).mp hq
          have hqf := hagg_f q hqi.1
          exact ⟨q.1, by simpa [reqSet, reqList] using hqi.2.1,
            by rw [← hqf]; exact hqi.2.2, by rw [hqf]⟩
      set filt := freePairs.filter (fun q => decide (posDirOf q.2 ≠ dir))
      have hfilt_nd : (filt.map Prod.fst).Nodup := by
        have hsubL : (filt.map Prod.fst).Sublist (freePairs.map Prod.fst) :=
          (List.filter_sublist).map Prod.fst
        exact hs2.sublist hsubL
      have hfilt_f : ∀ q ∈ filt, q.2 = vec q.1 := fun q hq =>
        hfree_f q (List.mem_filter.mp hq).1
      rcases (sublist_map_snd_iff_finset vec filt hfilt_nd hfilt_f
        ((sub.map Prod.fst).sum, (sub.map Prod.snd).sum)).mp ⟨sub, hsub, rfl⟩ with ⟨A, hA, hAs⟩
      refine ⟨dir, hdir_ex, A, Finset.disjoint_left.mpr fun c hc => ?_, ?_, ?_⟩
      · rcases List.mem_map.mp (List.mem_toFinset.mp (hA hc)) with ⟨q, hq, rfl⟩
        exact ((hfree_mem q.1).mp (List.mem_map_of_mem (List.mem_filter.mp hq).1)).1
      · intro c hc _
        rcases List.mem_map.mp (List.mem_toFinset.mp (hA hc)) with ⟨q, hq, rfl⟩
        have hq' := List.mem_filter.mp hq
        have hqf := hfree_f q hq'.1
        simpa [hqf] using hq'.2
      · rw [← hsMax_eq, hAs]
        have hq_eq : vecAdd baseOff (vecAdd (∑ c ∈ reqSet, (vec c).1, ∑ c ∈ reqSet, (vec c).2)
            ((sub.map Prod.fst).sum, (sub.map Prod.snd).sum)) =
            vecAdd startOff ((sub.map Prod.fst).sum, (sub.map Prod.snd).sum) := by
          dsimp only [startOff]; rw [hreq_eq]; ext <;> simp <;> ring
        rw [hq_eq]; exact hseg
    · rintro ⟨dir, ⟨c₀, hc₀_nr, hc₀_nz, hc₀_dir⟩, A, hdisj, hA_notdir, hseg⟩
      have hdir_in : dir ∈ dirGroups.map Prod.fst := by
        rw [hg2 dir]; right
        have hc₀_in := (hfree_mem c₀).mpr ⟨hc₀_nr, hc₀_nz⟩
        rcases List.mem_map.mp hc₀_in with ⟨q, hq, rfl⟩
        exact ⟨q, hq, by rw [hfree_f q hq]; exact hc₀_dir⟩
      rcases List.mem_map.mp hdir_in with ⟨p, hp_mem, hpfst⟩
      rcases p with ⟨dir', sMax⟩
      dsimp only at hpfst
      subst dir'
      have hsMax_eq : sMax = ∑ c ∈ Finset.univ.filter
          (fun c => c ∉ reqSet ∧ vec c ≠ (0, 0) ∧ posDirOf (vec c) = dir), posMultOf (vec c) := by
        rw [← hdir_mult_eq dir, mem_assocLookupNat hg1 hp_mem]
      set filt := freePairs.filter (fun q => decide (posDirOf q.2 ≠ dir))
      have hfilt_nd : (filt.map Prod.fst).Nodup :=
        hs2.sublist ((List.filter_sublist).map Prod.fst)
      have hfilt_f : ∀ q ∈ filt, q.2 = vec q.1 := fun q hq =>
        hfree_f q (List.mem_filter.mp hq).1
      let A' := A ∩ (filt.map Prod.fst).toFinset
      have hsum_eq : (∑ c ∈ A', (vec c).1, ∑ c ∈ A', (vec c).2) =
          (∑ c ∈ A, (vec c).1, ∑ c ∈ A, (vec c).2) := by
        have hgen : ∀ coord : GridPos → ℤ, coord (0, 0) = 0 →
            (∑ c ∈ A', coord (vec c)) = ∑ c ∈ A, coord (vec c) := fun coord h0' =>
          Finset.sum_subset Finset.inter_subset_left fun c hc hnot => by
            simp only [A', Finset.mem_inter, List.mem_toFinset, not_and] at hnot
            have hnr : c ∉ reqSet := Finset.disjoint_left.mp hdisj hc
            have hzero : vec c = (0, 0) := by
              by_contra hnz
              have hmemF := (hfree_mem c).mpr ⟨hnr, hnz⟩
              rcases List.mem_map.mp hmemF with ⟨q, hq, rfl⟩
              have hq_filt : q ∈ filt := List.mem_filter.mpr
                ⟨hq, decide_eq_true (by rw [hfree_f q hq]; exact hA_notdir q.1 hc hnz)⟩
              exact hnot hc (List.mem_map_of_mem hq_filt)
            rw [hzero, h0']
        exact Prod.ext (hgen Prod.fst rfl) (hgen Prod.snd rfl)
      rcases (sublist_map_snd_iff_finset vec filt hfilt_nd hfilt_f
        (∑ c ∈ A, (vec c).1, ∑ c ∈ A, (vec c).2)).mpr
        ⟨A', Finset.inter_subset_right, hsum_eq⟩ with ⟨sub, hsub, hsub_eq⟩
      refine ⟨(dir, sMax), hp_mem, sub, hsub, ?_⟩
      rw [hsub_eq, hsMax_eq]
      have hq_eq : vecAdd startOff (∑ c ∈ A, (vec c).1, ∑ c ∈ A, (vec c).2) =
          vecAdd baseOff (vecAdd (∑ c ∈ reqSet, (vec c).1, ∑ c ∈ reqSet, (vec c).2)
            (∑ c ∈ A, (vec c).1, ∑ c ∈ A, (vec c).2)) := by
        dsimp only [startOff]; rw [hreq_eq]; ext <;> simp <;> ring
      rw [hq_eq]; exact hseg
  -- Step bound arithmetic (no `nlinarith` over large context)
  have hagg_len : agg.length ≤ S.n := by simp at ha2; omega
  have hfree_len : freePairs.length ≤ S.n := by omega
  have hn1_2 : S.n ≤ S.n ^ 2 := Nat.le_self_pow (by decide) S.n
  have hn1_3 : S.n ≤ S.n ^ 3 := Nat.le_self_pow (by decide) S.n
  have hn2_3 : S.n ^ 2 ≤ S.n ^ 3 := Nat.pow_le_pow_right hn_pos (by decide)
  have h1_n2 : 1 ≤ S.n ^ 2 := Nat.one_le_pow 2 S.n hn_pos
  have h1_n3 : 1 ≤ S.n ^ 3 := Nat.one_le_pow 3 S.n hn_pos
  have hstep_dp_one :
      (freePairs.length + 1) * (10 * (2 * S.n + 1) ^ 2 + 30 * (2 * S.n + 1) + 40) +
        2 * freePairs.length + 3 ≤ 450 * S.n ^ 3 := by
    have hsq : (2 * S.n + 1) ^ 2 = 4 * S.n ^ 2 + 4 * S.n + 1 := by ring
    have hinner : 10 * (2 * S.n + 1) ^ 2 + 30 * (2 * S.n + 1) + 40 ≤ 220 * S.n ^ 2 := by
      rw [hsq]; omega
    have hmul1 : (freePairs.length + 1) * (10 * (2 * S.n + 1) ^ 2 + 30 * (2 * S.n + 1) + 40) ≤
        (2 * S.n) * (220 * S.n ^ 2) :=
      Nat.mul_le_mul (by omega) hinner
    have hcube : (2 * S.n) * (220 * S.n ^ 2) = 440 * S.n ^ 3 := by ring
    omega
  have hdp0s_le :
      (subsetDPCheck S.n allFreeVecs (fun s => decide (vecAdd startOff s = (0, 0)))).steps ≤
        450 * S.n ^ 3 := by
    have hlen_all : allFreeVecs.length = freePairs.length := by rw [hall_eq, List.length_map]
    rw [hlen_all] at hdp0s
    omega
  have hpre_le :
      (findTreePathEdges G b₁ b₂).steps + (aggregateEdgesAux ops edges []).steps +
        (splitAgg reqList agg).steps + (timedFilterVecs (fun _ => true) freePairs).steps +
        (groupByPosDirAux freePairs []).steps + 2 ≤ 25 * S.n ^ 3 := by
    simp only [List.length_nil, zero_add] at ha4 hg4
    have h1 : (S.treePath hT b₁ b₂).length *
        ((S.treePath hT b₁ b₂).length + 1) ≤ S.n * (S.n + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : freePairs.length * (freePairs.length + 1) ≤ S.n * (S.n + 1) :=
      Nat.mul_le_mul hfree_len (by omega)
    have h3 : S.n * (S.n + 1) = S.n ^ 2 + S.n := by ring
    omega
  have hdirs_le :
      (testDirGroups S.n startOff freePairs dirGroups).steps ≤ D * (450 * S.n ^ 3) + 1 :=
    le_trans htds (Nat.add_le_add_right (Nat.mul_le_mul hdir_len hstep_dp_one) 1)
  cases hhit0 : (subsetDPCheck S.n allFreeVecs
      (fun s => decide (vecAdd startOff s = (0, 0)))).val with
  | true =>
    simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
    refine ⟨Or.inl (hcheck0_iff.mp hhit0), ?_⟩
    have hmul : 475 * (D + 1) * S.n ^ 3 = 475 * D * S.n ^ 3 + 475 * S.n ^ 3 := by ring
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_bind, Timed.steps_bind]
    refine ⟨?_, ?_⟩
    · rw [hcheckDir_iff, discreteRawCollides_iff, discreteVecCollides_iff]
      dsimp only
      exact ⟨Or.inr, fun h =>
        h.elim (fun h0 => by have ht := hcheck0_iff.mpr h0; rw [hhit0] at ht; cases ht) id⟩
    · dsimp only [dirGroups] at hdirs_le
      have hmul1 : 475 * (D + 1) * S.n ^ 3 = 475 * D * S.n ^ 3 + 475 * S.n ^ 3 := by ring
      have hmul2 : D * (450 * S.n ^ 3) = 450 * D * S.n ^ 3 := by ring
      have hmul3 : 450 * D * S.n ^ 3 ≤ 475 * D * S.n ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      omega

/-! ### Enumerating all entities and all pairs -/

/-- Decidable Boolean check for `Entity.IsContractingPair`. -/
@[expose] def entityIsContractingBool {S : Shape} (ops : OpSystem S) :
    Entity ops → Entity ops → Bool
  | .orig u, .orig v => ops.op u v == some .contract
  | _, _ => false

/-- Equivalence between `entityIsContractingBool` and `Entity.IsContractingPair`. -/
theorem entityIsContractingBool_iff {S : Shape} (ops : OpSystem S)
    (e₁ e₂ : Entity ops) :
    entityIsContractingBool ops e₁ e₂ = true ↔ e₁.IsContractingPair e₂ := by
  cases e₁ <;> cases e₂ <;> simp [entityIsContractingBool]

/-- Collect expansion entities `(u, v)` with `u < v` from a neighbor list of `u`. -/
def collectExpNbrs {S : Shape} (ops : OpSystem S) (u : Fin S.n) :
    List (Fin S.n) → Timed (List (Entity ops))
  | [] => Timed.tick 1 []
  | v :: vs =>
    (collectExpNbrs ops u vs).bind fun rest =>
      if hlt : u < v then
        match hexp : ops.op u v with
        | some .expand => Timed.tick 1 (.exp u v hlt hexp :: rest)
        | _ => Timed.tick 1 rest
      else Timed.tick 1 rest

private theorem collectExpNbrs_spec {S : Shape} (ops : OpSystem S) (u : Fin S.n) :
    ∀ vs : List (Fin S.n),
      (collectExpNbrs ops u vs).val.length ≤ vs.length ∧
      (∀ (v : Fin S.n) (hlt : u < v) (hexp : ops.op u v = some .expand),
        v ∈ vs → Entity.exp u v hlt hexp ∈ (collectExpNbrs ops u vs).val) ∧
      (collectExpNbrs ops u vs).steps ≤ 2 * vs.length + 1
  | [] => by simp [collectExpNbrs]
  | v :: vs => by
    rcases collectExpNbrs_spec ops u vs with ⟨h1, h2, h3⟩
    unfold collectExpNbrs
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    by_cases hlt : u < v
    · simp only [hlt, ↓reduceDIte]
      split
      · rename_i hexp
        simp only [Timed.val_tick, Timed.steps_tick, List.length_cons]
        refine ⟨by omega, fun w hw hexp' hmem => ?_, by omega⟩
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (h2 w hw hexp' hm)
      · rename_i hne
        simp only [Timed.val_tick, Timed.steps_tick]
        refine ⟨by omega, fun w hw hexp' hmem => ?_, by omega⟩
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact False.elim (hne hexp')
        · exact h2 w hw hexp' hm
    · simp only [hlt, ↓reduceDIte, Timed.val_tick, Timed.steps_tick]
      refine ⟨by omega, fun w hw hexp' hmem => ?_, by omega⟩
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact absurd hw hlt
      · exact h2 w hw hexp' hm

private def appendEntities {S : Shape} {ops : OpSystem S} :
    List (Entity ops) → List (Entity ops) → Timed (List (Entity ops))
  | [], L₂ => Timed.tick 1 L₂
  | x :: xs, L₂ => (appendEntities xs L₂).bind fun rest => Timed.tick 1 (x :: rest)

private theorem appendEntities_spec {S : Shape} {ops : OpSystem S}
    (L₁ L₂ : List (Entity ops)) :
    (appendEntities L₁ L₂).val = L₁ ++ L₂ ∧ (appendEntities L₁ L₂).steps = L₁.length + 1 := by
  induction L₁ with
  | nil => simp [appendEntities]
  | cons x xs ih => simp [appendEntities, ih]

/-- Collect all entities (original + expansion) starting from vertex list `us`. -/
def collectEntitiesAux {S : Shape} (G : AdjList S) (ops : OpSystem S) :
    List (Fin S.n) → Timed (List (Entity ops))
  | [] => Timed.tick 1 []
  | u :: us =>
    (collectExpNbrs ops u (G.nbrs u)).bind fun exps =>
      (collectEntitiesAux G ops us).bind fun rest =>
        (appendEntities exps rest).bind fun joined =>
          Timed.tick 1 (.orig u :: joined)

private theorem collectEntitiesAux_spec {S : Shape} (G : AdjList S) (ops : OpSystem S) :
    ∀ us : List (Fin S.n),
      (collectEntitiesAux G ops us).val.length ≤ 5 * us.length ∧
      (∀ u ∈ us, Entity.orig u ∈ (collectEntitiesAux G ops us).val) ∧
      (∀ (u v : Fin S.n) (hlt : u < v) (hexp : ops.op u v = some .expand),
        u ∈ us → Entity.exp u v hlt hexp ∈ (collectEntitiesAux G ops us).val) ∧
      (collectEntitiesAux G ops us).steps ≤ 16 * us.length + 1
  | [] => by simp [collectEntitiesAux]
  | u :: us => by
    unfold collectEntitiesAux
    simp only [Timed.val_bind, Timed.val_tick, Timed.steps_bind, Timed.steps_tick,
      List.length_cons]
    rcases collectExpNbrs_spec ops u (G.nbrs u) with ⟨he1, he2, he3⟩
    rcases collectEntitiesAux_spec G ops us with ⟨hr1, hr2, hr3, hr4⟩
    set exps := (collectExpNbrs ops u (G.nbrs u)).val
    set rest := (collectEntitiesAux G ops us).val
    rcases appendEntities_spec exps rest with ⟨ha1, ha2⟩
    have hdeg : (G.nbrs u).length ≤ 4 := G.length_le_four u
    rw [ha1, ha2, List.length_append]
    refine ⟨by omega, ?_, ?_, by omega⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hr2 w hw'))
    · intro a b hab hexp ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · have hbn : b ∈ G.nbrs a := (G.mem_iff a b).mpr (ops.op_adj a b (by simp [hexp]))
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (he2 b hab hexp hbn))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hr3 a b hab hexp ha'))

/-- Step-counted enumeration of all entities (`≤ 5 * S.n` elements, `O(n)` steps). -/
def allEntities {S : Shape} (G : AdjList S) (ops : OpSystem S) : Timed (List (Entity ops)) :=
  collectEntitiesAux G ops (List.finRange S.n)

/-- Correctness and linear step bound for `allEntities`. -/
theorem allEntities_spec {S : Shape} (G : AdjList S) (ops : OpSystem S) :
    (allEntities G ops).val.length ≤ 5 * S.n ∧
    (∀ e : Entity ops, e ∈ (allEntities G ops).val) ∧
    (allEntities G ops).steps ≤ 16 * S.n + 1 := by
  rcases collectEntitiesAux_spec G ops (List.finRange S.n) with ⟨h1, h2, h3, h4⟩
  rw [List.length_finRange] at h1 h4
  refine ⟨h1, fun e => ?_, h4⟩
  cases e with
  | orig v => exact h2 v (List.mem_finRange v)
  | exp u v hlt hexp => exact h3 u v hlt hexp (List.mem_finRange u)

/-- Test one entity `e₁` against every entity `e₂` in `es`. -/
def testOneEntity {S : Shape} (G : AdjList S) (ops : OpSystem S) (e₁ : Entity ops) :
    List (Entity ops) → Timed Bool
  | [] => Timed.tick 1 false
  | e₂ :: rest =>
    if e₁ == e₂ || entityIsContractingBool ops e₁ e₂ then
      (testOneEntity G ops e₁ rest).charge 1
    else
      (testDiscretePair G ops e₁ e₂).bind fun hit =>
        if hit then Timed.tick 1 true
        else (testOneEntity G ops e₁ rest).charge 1

private theorem testOneEntity_spec {S : Shape} (hT : S.IsTree) (G : AdjList S) (ops : OpSystem S)
    (e₁ : Entity ops) (Dmax : ℕ)
    (hD : ∀ e₂ : Entity ops,
      (((Finset.univ.image (treePathVecs hT ops e₁.base e₂.base)).erase (0, 0)).image
        posDirOf).card ≤ Dmax) :
    ∀ es : List (Entity ops),
      ((testOneEntity G ops e₁ es).val = true ↔
        ∃ e₂ ∈ es, e₁ ≠ e₂ ∧ ¬ e₁.IsContractingPair e₂ ∧ DiscretePairCollides hT ops e₁ e₂) ∧
      (testOneEntity G ops e₁ es).steps ≤ es.length * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 1
  | [] => by simp [testOneEntity]
  | e₂ :: rest => by
    rcases testOneEntity_spec hT G ops e₁ Dmax hD rest with ⟨hrv, hrs⟩
    unfold testOneEntity
    by_cases hskip : (e₁ == e₂ || entityIsContractingBool ops e₁ e₂) = true
    · simp only [hskip, ↓reduceIte, Timed.val_charge, Timed.steps_charge, List.length_cons]
      have hskip' : e₁ = e₂ ∨ e₁.IsContractingPair e₂ := by
        rw [Bool.or_eq_true, beq_iff_eq, entityIsContractingBool_iff] at hskip
        exact hskip
      refine ⟨?_, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
      rw [hrv]
      constructor
      · rintro ⟨e, he, hne, hncp, hc⟩; exact ⟨e, List.mem_cons_of_mem _ he, hne, hncp, hc⟩
      · rintro ⟨e, he, hne, hncp, hc⟩
        rcases List.mem_cons.mp he with rfl | he'
        · rcases hskip' with h | h
          · exact absurd h hne
          · exact absurd h hncp
        · exact ⟨e, he', hne, hncp, hc⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte, Timed.val_bind, Timed.steps_bind,
        List.length_cons]
      have hnskip : e₁ ≠ e₂ ∧ ¬ e₁.IsContractingPair e₂ := by
        constructor
        · intro h; apply hskip; simp [h]
        · intro h; apply hskip; simp [(entityIsContractingBool_iff ops e₁ e₂).mpr h]
      rcases testDiscreteRawPair_spec hT G ops e₁.base e₁.offset e₁.req
          e₂.base e₂.offset e₂.req with ⟨hpv, hps⟩
      change ((testDiscretePair G ops e₁ e₂).val = true ↔ DiscretePairCollides hT ops e₁ e₂) at hpv
      change (testDiscretePair G ops e₁ e₂).steps ≤ _ at hps
      have hps' : (testDiscretePair G ops e₁ e₂).steps ≤ 475 * (Dmax + 1) * S.n ^ 3 :=
        le_trans hps
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hD e₂) 1)))
      set C := 475 * (Dmax + 1) * S.n ^ 3 + 1
      have hmul : (rest.length + 1) * C = rest.length * C + C := by ring
      cases hhit : (testDiscretePair G ops e₁ e₂).val with
      | true =>
        simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
        exact ⟨⟨e₂, List.mem_cons_self .., hnskip.1, hnskip.2, hpv.mp hhit⟩, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
        refine ⟨?_, by omega⟩
        rw [hrv]
        constructor
        · rintro ⟨e, he, hne, hncp, hc⟩; exact ⟨e, List.mem_cons_of_mem _ he, hne, hncp, hc⟩
        · rintro ⟨e, he, hne, hncp, hc⟩
          rcases List.mem_cons.mp he with rfl | he'
          · have ht := hpv.mpr hc; rw [hhit] at ht; cases ht
          · exact ⟨e, he', hne, hncp, hc⟩

/-- Test every entity in `es₁` against every entity in `es₂`. -/
def testEntityPairs {S : Shape} (G : AdjList S) (ops : OpSystem S) (es₂ : List (Entity ops)) :
    List (Entity ops) → Timed Bool
  | [] => Timed.tick 1 false
  | e₁ :: rest =>
    (testOneEntity G ops e₁ es₂).bind fun hit =>
      if hit then Timed.tick 1 true
      else (testEntityPairs G ops es₂ rest).charge 1

private theorem testEntityPairs_spec {S : Shape} (hT : S.IsTree) (G : AdjList S) (ops : OpSystem S)
    (es₂ : List (Entity ops)) (Dmax : ℕ)
    (hD : ∀ e₁ e₂ : Entity ops,
      (((Finset.univ.image (treePathVecs hT ops e₁.base e₂.base)).erase (0, 0)).image
        posDirOf).card ≤ Dmax) :
    ∀ es₁ : List (Entity ops),
      ((testEntityPairs G ops es₂ es₁).val = true ↔
        ∃ e₁ ∈ es₁, ∃ e₂ ∈ es₂, e₁ ≠ e₂ ∧ ¬ e₁.IsContractingPair e₂ ∧
          DiscretePairCollides hT ops e₁ e₂) ∧
      (testEntityPairs G ops es₂ es₁).steps ≤
        es₁.length * (es₂.length * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 2) + 1
  | [] => by simp [testEntityPairs]
  | e₁ :: rest => by
    rcases testOneEntity_spec hT G ops e₁ Dmax (hD e₁) es₂ with ⟨h1v, h1s⟩
    rcases testEntityPairs_spec hT G ops es₂ Dmax hD rest with ⟨hrv, hrs⟩
    unfold testEntityPairs
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    set C := es₂.length * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 2
    have hmul : (rest.length + 1) * C = rest.length * C + C := by ring
    cases hhit : (testOneEntity G ops e₁ es₂).val with
    | true =>
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
      rcases h1v.mp hhit with ⟨e₂, he₂, hne, hncp, hc⟩
      exact ⟨⟨e₁, List.mem_cons_self .., e₂, he₂, hne, hncp, hc⟩, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
      refine ⟨?_, by omega⟩
      rw [hrv]
      constructor
      · rintro ⟨e, he, e₂, he₂, hne, hncp, hc⟩
        exact ⟨e, List.mem_cons_of_mem _ he, e₂, he₂, hne, hncp, hc⟩
      · rintro ⟨e, he, e₂, he₂, hne, hncp, hc⟩
        rcases List.mem_cons.mp he with rfl | he'
        · have ht := h1v.mpr ⟨e₂, he₂, hne, hncp, hc⟩; rw [hhit] at ht; cases ht
        · exact ⟨e, he', e₂, he₂, hne, hncp, hc⟩

/-- Complete step-counted algorithm deciding `HasDiscreteCollidingSchedule` on a tree shape `S`
(Theorem 4, Bullets 1 and 2 of `arXiv:2305.01015`). -/
def discreteTreeAlg {S : Shape} (G : AdjList S) (ops : OpSystem S) : Timed Bool :=
  (allEntities G ops).bind fun es => testEntityPairs G ops es es

private theorem discreteTreeAlg_master {S : Shape} (hT : S.IsTree) (G : AdjList S)
    (ops : OpSystem S) (Dmax : ℕ)
    (hD : ∀ u w : Fin S.n,
      (((Finset.univ.image (treePathVecs hT ops u w)).erase (0, 0)).image posDirOf).card ≤ Dmax) :
    ((discreteTreeAlg G ops).val = true ↔ HasDiscreteCollidingSchedule ops) ∧
    (discreteTreeAlg G ops).steps ≤ 12000 * (Dmax + 1) * S.n ^ 5 := by
  unfold discreteTreeAlg
  simp only [Timed.val_bind, Timed.steps_bind]
  have hn_pos : 1 ≤ S.n := by have := S.anchor.isLt; omega
  rcases allEntities_spec G ops with ⟨he_len, he_mem, he_steps⟩
  set es := (allEntities G ops).val
  rcases testEntityPairs_spec hT G ops es Dmax (fun e₁ e₂ => hD e₁.base e₂.base) es with
    ⟨hpv, hps⟩
  refine ⟨?_, ?_⟩
  · rw [hpv, discrete_tree_hasColliding_iff hT ops]
    constructor
    · rintro ⟨e₁, _, e₂, _, hne, hncp, hc⟩; exact ⟨e₁, e₂, hne, hncp, hc⟩
    · rintro ⟨e₁, e₂, hne, hncp, hc⟩; exact ⟨e₁, he_mem e₁, e₂, he_mem e₂, hne, hncp, hc⟩
  · have hstep1 : es.length * (es.length * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 2) ≤
        (5 * S.n) * ((5 * S.n) * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 2) :=
      Nat.mul_le_mul he_len (Nat.add_le_add_right (Nat.mul_le_mul_right _ he_len) 2)
    have h1 : (5 * S.n) * ((5 * S.n) * (475 * (Dmax + 1) * S.n ^ 3 + 1) + 2) =
        11875 * ((Dmax + 1) * S.n ^ 5) + 25 * S.n ^ 2 + 10 * S.n := by ring
    have h1b : 12000 * (Dmax + 1) * S.n ^ 5 = 12000 * ((Dmax + 1) * S.n ^ 5) := by ring
    have hmul : S.n ^ 5 ≤ (Dmax + 1) * S.n ^ 5 := Nat.le_mul_of_pos_left _ (Nat.succ_pos Dmax)
    have h2 : S.n ^ 2 ≤ S.n ^ 5 := Nat.pow_le_pow_right hn_pos (by decide)
    have h3 : S.n ≤ S.n ^ 5 := Nat.le_self_pow (by decide) S.n
    have h4 : 1 ≤ S.n ^ 5 := Nat.one_le_pow 5 S.n hn_pos
    omega

/-! ### Theorem 4 (`arXiv:2305.01015`, Section 3.1, lines 332–339) -/

/-- **Theorem 4, Bullet 1 (`arXiv:2305.01015`, Section 3.1)**:
For any tree shape `S` of `n` unit-square modules with arbitrary couplings, `discreteTreeAlg`
decides `HasDiscreteCollidingSchedule ops` in `O(n^{17/3})` unit-cost steps (proved both with an
exact integer `natCbrt` bound and with the real `n^(17/3)` bound). -/
theorem theorem4_general {S : Shape} (hT : S.IsTree) (G : AdjList S) (ops : OpSystem S) :
    ((discreteTreeAlg G ops).val = true ↔ HasDiscreteCollidingSchedule ops) ∧
    (discreteTreeAlg G ops).steps ≤ 12000 * (13 * (natCbrt S.n) ^ 2 + 1) * S.n ^ 5 ∧
    ((discreteTreeAlg G ops).steps : ℝ) ≤ 168000 * (S.n : ℝ) ^ ((17 : ℝ) / 3) := by
  rcases discreteTreeAlg_master hT G ops (13 * (natCbrt S.n) ^ 2)
    (fun u w => posDir_image_card_le_general hT ops u w) with ⟨hv, hs⟩
  refine ⟨hv, hs, ?_⟩
  have hn1 : 1 ≤ S.n := by have := S.anchor.isLt; omega
  have hn_pos : (1 : ℝ) ≤ (S.n : ℝ) := by exact_mod_cast hn1
  have hcbrt : ((natCbrt S.n : ℝ) ^ 2) ≤ (S.n : ℝ) ^ ((2 : ℝ) / 3) := natCbrt_sq_le_rpow S.n
  have hone : (1 : ℝ) ≤ (S.n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn_pos (by norm_num)
  have hpow : (S.n : ℝ) ^ ((2 : ℝ) / 3) * (S.n : ℝ) ^ (5 : ℕ) = (S.n : ℝ) ^ ((17 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (S.n : ℝ) 5, ← Real.rpow_add (by linarith : (0 : ℝ) < (S.n : ℝ))]
    norm_num
  have hsR : ((discreteTreeAlg G ops).steps : ℝ) ≤
      12000 * (13 * ((natCbrt S.n : ℝ) ^ 2) + 1) * (S.n : ℝ) ^ (5 : ℕ) := by exact_mod_cast hs
  have h14 : 13 * ((natCbrt S.n : ℝ) ^ 2) + 1 ≤ 14 * (S.n : ℝ) ^ ((2 : ℝ) / 3) := by linarith
  calc ((discreteTreeAlg G ops).steps : ℝ)
      ≤ 12000 * (13 * ((natCbrt S.n : ℝ) ^ 2) + 1) * (S.n : ℝ) ^ (5 : ℕ) := hsR
    _ ≤ 12000 * (14 * (S.n : ℝ) ^ ((2 : ℝ) / 3)) * (S.n : ℝ) ^ (5 : ℕ) := by gcongr
    _ = 168000 * ((S.n : ℝ) ^ ((2 : ℝ) / 3) * (S.n : ℝ) ^ (5 : ℕ)) := by ring
    _ = 168000 * (S.n : ℝ) ^ ((17 : ℝ) / 3) := by rw [hpow]

/-- **Theorem 4, Bullet 2a (`arXiv:2305.01015`, Section 3.1)**:
When every coupling has size at most `B` (`CouplingSizeLe B`), `discreteTreeAlg` decides
`HasDiscreteCollidingSchedule ops` in `O_B(n^5)` unit-cost steps. -/
theorem theorem4_constCoupling {S : Shape} (hT : S.IsTree) (G : AdjList S) (ops : OpSystem S)
    {B : ℕ} (hB : ops.CouplingSizeLe B) :
    ((discreteTreeAlg G ops).val = true ↔ HasDiscreteCollidingSchedule ops) ∧
    (discreteTreeAlg G ops).steps ≤ 12000 * ((2 * B + 1) ^ 2 + 1) * S.n ^ 5 :=
  discreteTreeAlg_master hT G ops ((2 * B + 1) ^ 2)
    (fun u w => posDir_image_card_le_const hT hB u w)

/-- **Theorem 4, Bullet 2b (`arXiv:2305.01015`, Section 3.1)**:
When every coupling is horizontal-only or vertical-only (`CouplingAxisAligned`), `discreteTreeAlg`
decides `HasDiscreteCollidingSchedule ops` in `≤ 60000 * n^5` (`O(n^5)`) unit-cost steps. -/
theorem theorem4_axisAligned {S : Shape} (hT : S.IsTree) (G : AdjList S) (ops : OpSystem S)
    (hA : ops.CouplingAxisAligned) :
    ((discreteTreeAlg G ops).val = true ↔ HasDiscreteCollidingSchedule ops) ∧
    (discreteTreeAlg G ops).steps ≤ 60000 * S.n ^ 5 :=
  discreteTreeAlg_master hT G ops 4
    (fun u w => posDir_image_card_le_axis hT hA u w)

end

end Papers.arxiv_2305_01015
