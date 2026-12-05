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
public import Papers.arxiv_2305_01015.SegTree
public import Papers.arxiv_2305_01015.RectSweep
public import Papers.arxiv_2305_01015.UncoupledRect
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uncoupled Trees: Centroid Decomposition and `O(n log² n)` Collision Detection

This module implements and proves the `O(n log² n)` uncoupled tree algorithm for Theorems 2 and 4
of `arXiv:2305.01015` (Section 3.1):

* `SizeTree`, `buildSizeTree`, `findCentroid`: `O(m)` centroid computation guaranteeing every
  neighbor subtree has size `≤ m / 2`;
* `collectBranchRects`, `collectAllBranches`, `checkBranchPairs`: `O(m log m)` anchor collision
  and pairwise red-blue branch rectangle intersection via `redBlueRectIntersect`;
* `uncoupledCentroidSearch`, `uncoupledTreeAlg`, `theorem2_uncoupled`, `theorem4_uncoupled`:
  complete `O(n log² n)` step-counted centroid decomposition for both `HasCollidingSchedule` and
  `HasDiscreteCollidingSchedule`.
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### `SizeTree`, `buildSizeTree`, and `findCentroid` -/

/-- Explicit rose tree storing exact subtree sizes for linear-time centroid computation. -/
inductive SizeTree (n : ℕ) where
  /-- Node carrying vertex `u`, subtree size `sz`, and child trees. -/
  | node (u : Fin n) (sz : ℕ) (children : List (SizeTree n)) : SizeTree n

/-- Root vertex of a `SizeTree`. -/
@[expose] def SizeTree.root {n : ℕ} : SizeTree n → Fin n
  | .node u _ _ => u

/-- Stored subtree size of a `SizeTree`. -/
@[expose] def SizeTree.size {n : ℕ} : SizeTree n → ℕ
  | .node _ sz _ => sz

/-- Build the `SizeTree` of the unblocked subtree rooted at `u` avoiding `parent` in `O(m)`
steps. -/
def buildSizeTree {S : Shape} (G : AdjList S) (blocked : Fin S.n → Bool) :
    ℕ → Fin S.n → Option (Fin S.n) → Timed (SizeTree S.n)
  | 0, u, _ => Timed.tick 1 (.node u 1 [])
  | fuel + 1, u, parent =>
    (buildSizeChildren fuel u parent (G.nbrs u)).bind fun (csz, chs) =>
      Timed.tick 1 (.node u (1 + csz) chs)
where
  /-- Build size trees for a neighbor list `vs`, returning total child size and child trees. -/
  buildSizeChildren (fuel : ℕ) (u : Fin S.n) (parent : Option (Fin S.n)) :
      List (Fin S.n) → Timed (ℕ × List (SizeTree S.n))
    | [] => Timed.tick 1 (0, [])
    | v :: vs =>
      if blocked v || parent == some v then
        (buildSizeChildren fuel u parent vs).charge 1
      else
        (buildSizeTree G blocked fuel v (some u)).bind fun t =>
          (buildSizeChildren fuel u parent vs).bind fun (restSz, rest) =>
            Timed.tick 1 (t.size + restSz, t :: rest)

private inductive SizeTreeValid {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    (G : AdjList S) : Option (Fin S.n) → SizeTree S.n → Prop
  | mk {parent : Option (Fin S.n)} {u : Fin S.n} {sz : ℕ} {chs : List (SizeTree S.n)} :
      blocked u = false → parent ≠ some u → ParentAdj S u parent →
      sz = (SubComp hT blocked u parent).card →
      chs.map SizeTree.root = (G.nbrs u).filter (fun v => !blocked v && parent != some v) →
      (∀ ch ∈ chs, SizeTreeValid hT blocked G (some u) ch) →
      SizeTreeValid hT blocked G parent (.node u sz chs)

private theorem sizeTreeValid_size {S : Shape} {hT : S.IsTree} {blocked : Fin S.n → Bool}
    {G : AdjList S} {parent : Option (Fin S.n)} {t : SizeTree S.n}
    (hv : SizeTreeValid hT blocked G parent t) :
    t.size = (SubComp hT blocked t.root parent).card := by
  cases hv with
  | mk _ _ _ hsz _ _ => exact hsz

private theorem buildSizeTree_spec {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    (G : AdjList S) (fuel : ℕ) :
    ∀ (u : Fin S.n) (parent : Option (Fin S.n)),
      blocked u = false → parent ≠ some u → ParentAdj S u parent →
      (SubComp hT blocked u parent).card ≤ fuel →
      let res := buildSizeTree G blocked fuel u parent
      res.val.root = u ∧ SizeTreeValid hT blocked G parent res.val ∧
        res.steps ≤ 6 * (SubComp hT blocked u parent).card := by
  induction fuel with
  | zero =>
    intro u parent hu hp _ hle
    have hpos : 0 < (SubComp hT blocked u parent).card :=
      Finset.card_pos.mpr ⟨u, self_mem_subComp hT blocked hu hp⟩
    omega
  | succ fuel ih =>
    intro u parent hu hp hpadj hle
    have hch : ∀ (vs : List (Fin S.n)),
        (∀ v ∈ vs, v ∈ G.nbrs u) →
        let act := vs.filter (fun v => !blocked v && parent != some v)
        let res := buildSizeTree.buildSizeChildren G blocked fuel u parent vs
        res.val.2.map SizeTree.root = act ∧
          res.val.1 = (act.map fun v => (SubComp hT blocked v (some u)).card).sum ∧
          (∀ ch ∈ res.val.2, SizeTreeValid hT blocked G (some u) ch) ∧
          res.steps ≤ vs.length + 1 + 6 * res.val.1 := by
      intro vs hvs
      induction vs with
      | nil => simp [buildSizeTree.buildSizeChildren]
      | cons v vs ihv =>
        have hvs' : ∀ x ∈ vs, x ∈ G.nbrs u := fun x hx => hvs x (List.mem_cons_of_mem _ hx)
        rcases ihv hvs' with ⟨hmap, hsz, hval, hsteps⟩
        have huv : S.adj.Adj u v := (G.mem_iff u v).mp (hvs v (List.mem_cons_self ..))
        by_cases hskip : (blocked v || parent == some v) = true
        · have hcond : (!blocked v && parent != some v) = false := by
            cases hb : blocked v <;> cases hpeq : (parent == some v) <;> simp_all
          simp only [buildSizeTree.buildSizeChildren, hskip, ↓reduceIte, Timed.val_charge,
            Timed.steps_charge, List.filter_cons, hcond, Bool.false_eq_true, List.length_cons]
          exact ⟨hmap, hsz, hval, by omega⟩
        · have hbv : blocked v = false := by cases hb : blocked v <;> simp_all
          have hpv : parent ≠ some v := fun h => by simp [h] at hskip
          have hcond : (!blocked v && parent != some v) = true := by simp [hbv, hpv]
          have hsub_lt : (SubComp hT blocked v (some u)).card <
              (SubComp hT blocked u parent).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨u, self_mem_subComp hT blocked hu hp, fun hm =>
                (subComp_child_prop hT blocked hpadj huv hu hp hpv hm).2.2 rfl⟩
            · intro w hw
              exact (subComp_child_prop hT blocked hpadj huv hu hp hpv hw).1
          have hpadj_v : ParentAdj S v (some u) := fun p₀ hp₀ => by cases hp₀; exact huv
          rcases ih v (some u) hbv (fun h => huv.ne (Option.some.inj h))
              hpadj_v (by omega) with ⟨hv_root, hv_val, hv_steps⟩
          have hv_sz : (buildSizeTree G blocked fuel v (some u)).val.size =
              (SubComp hT blocked v (some u)).card := by
            rw [sizeTreeValid_size hv_val, hv_root]
          simp only [buildSizeTree.buildSizeChildren, hskip, Bool.false_eq_true, ↓reduceIte,
            Timed.val_bind, Timed.val_tick, Timed.steps_bind, Timed.steps_tick, List.filter_cons,
            hcond, List.map_cons, List.sum_cons, List.length_cons]
          refine ⟨by rw [hv_root, hmap], by rw [hv_sz, hsz], ?_, by omega⟩
          intro ch hch'
          simp only [List.mem_cons] at hch'
          rcases hch' with rfl | hch'
          · exact hv_val
          · exact hval ch hch'
    rcases hch (G.nbrs u) (fun _ h => h) with ⟨hmap, hsz, hval, hsteps⟩
    have hcard := subComp_card_eq_one_add_sum hT blocked G hpadj hu hp
    have hdeg := G.length_le_four u
    unfold buildSizeTree
    simp only [Timed.val_bind, Timed.val_tick, Timed.steps_bind, Timed.steps_tick]
    refine ⟨rfl, SizeTreeValid.mk hu hp hpadj (by omega) hmap hval, by omega⟩

/-- Find a centroid vertex of a `SizeTree` with total component size `total` in `O(m)` steps. -/
def findCentroid {n : ℕ} (total : ℕ) : SizeTree n → Timed (Fin n)
  | .node u _ chs => findCentroidList total u chs
where
  /-- Scan children of `u` for a heavy subtree of size `> total / 2`. -/
  findCentroidList (total : ℕ) (u : Fin n) : List (SizeTree n) → Timed (Fin n)
    | [] => Timed.tick 1 u
    | ch :: rest =>
      if 2 * ch.size > total then
        (findCentroid total ch).charge 1
      else
        (findCentroidList total u rest).charge 1

private theorem findCentroid_spec {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    (G : AdjList S) (r : Fin S.n) (total : ℕ) (htot : total = (SubComp hT blocked r none).card)
    (t : SizeTree S.n) (parent : Option (Fin S.n))
    (hv : SizeTreeValid hT blocked G parent t)
    (hmem : t.root ∈ SubComp hT blocked r none)
    (hbal : 2 * (total - t.size) ≤ total) :
    let c := (findCentroid total t).val
    c ∈ SubComp hT blocked r none ∧
      (∀ v ∈ G.nbrs c, blocked v = false → 2 * (SubComp hT blocked v (some c)).card ≤ total) ∧
      (findCentroid total t).steps ≤ 5 * t.size := by
  cases hv with
  | @mk _ u sz chs hu hp hpadj hsz hmap hchv =>
    dsimp only [SizeTree.root, SizeTree.size] at hmem hbal ⊢
    have hsz_pos : 0 < sz := by
      rw [hsz]; exact Finset.card_pos.mpr ⟨u, self_mem_subComp hT blocked hu hp⟩
    have hch_len : chs.length ≤ 4 := by
      have h1 := congrArg List.length hmap
      simp only [List.length_map] at h1
      have h2 := List.length_filter_le (fun v => !blocked v && parent != some v) (G.nbrs u)
      have h3 := G.length_le_four u
      omega
    have hlist : ∀ (rest : List (SizeTree S.n)),
        (∀ ch ∈ rest, ch ∈ chs) →
        (∀ ch ∈ chs, ch ∉ rest → 2 * ch.size ≤ total) →
        let res := findCentroid.findCentroidList total u rest
        res.val ∈ SubComp hT blocked r none ∧
          (∀ v ∈ G.nbrs res.val, blocked v = false →
            2 * (SubComp hT blocked v (some res.val)).card ≤ total) ∧
          res.steps ≤ rest.length + 5 * (sz - 1) + 1 := by
      intro rest
      induction rest with
      | nil =>
        intro _ hall_light
        simp only [findCentroid.findCentroidList, Timed.val_tick, Timed.steps_tick,
          List.length_nil]
        refine ⟨hmem, ?_, by omega⟩
        intro v hvn hbv
        by_cases hvp : parent = some v
        · have huv : S.adj.Adj u v := (G.mem_iff u v).mp hvn
          have hsplit := subComp_edge_split hT blocked huv hu
          rw [subComp_none_eq_of_mem hT blocked hmem, ← htot, ← hvp, ← hsz] at hsplit
          omega
        · have hv_act : v ∈ (G.nbrs u).filter (fun v => !blocked v && parent != some v) := by
            simp [hvn, hbv, hvp]
          rw [← hmap, List.mem_map] at hv_act
          rcases hv_act with ⟨ch, hch_mem, hch_root⟩
          have hlight := hall_light ch hch_mem (by simp)
          have hcv := hchv ch hch_mem
          rw [sizeTreeValid_size hcv, hch_root] at hlight
          exact hlight
      | cons ch rest' ihr =>
        intro hsub hall_light
        have hch_mem : ch ∈ chs := hsub ch (List.mem_cons_self ..)
        have hch_val := hchv ch hch_mem
        have hch_root_act : ch.root ∈ (G.nbrs u).filter
            (fun v => !blocked v && parent != some v) := by
          rw [← hmap]; exact List.mem_map.mpr ⟨ch, hch_mem, rfl⟩
        simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hch_root_act
        have huv : S.adj.Adj u ch.root := (G.mem_iff u ch.root).mp hch_root_act.1
        have hch_sz_eq : ch.size = (SubComp hT blocked ch.root (some u)).card :=
          sizeTreeValid_size hch_val
        have hch_sz_lt : ch.size < sz := by
          rw [hch_sz_eq, hsz]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨u, self_mem_subComp hT blocked hu hp, fun hm =>
              (subComp_child_prop hT blocked hpadj huv hu hp hch_root_act.2.2 hm).2.2 rfl⟩
          · intro w hw
            exact (subComp_child_prop hT blocked hpadj huv hu hp hch_root_act.2.2 hw).1
        by_cases hheavy : 2 * ch.size > total
        · have hch_mem_r : ch.root ∈ SubComp hT blocked r none := by
            rw [← subComp_none_eq_of_mem hT blocked hmem]
            have h1 := (subComp_child_prop hT blocked hpadj huv hu hp hch_root_act.2.2
              (self_mem_subComp hT blocked hch_root_act.2.1
                (fun h => huv.ne (Option.some.inj h)))).1
            rw [mem_subComp_iff] at h1 ⊢
            intro x hx; exact ⟨(h1 x hx).1, by simp⟩
          have _hlt_sz : sizeOf ch < sizeOf (SizeTree.node u sz chs) := by
            have h1 := List.sizeOf_lt_of_mem hch_mem
            simp only [SizeTree.node.sizeOf_spec]
            omega
          rcases findCentroid_spec hT blocked G r total htot ch (some u) hch_val hch_mem_r
              (by omega) with ⟨h1, h2, h3⟩
          simp only [findCentroid.findCentroidList, hheavy, ↓reduceIte, Timed.val_charge,
            Timed.steps_charge, List.length_cons]
          exact ⟨h1, h2, by omega⟩
        · have hrest_sub : ∀ c' ∈ rest', c' ∈ chs :=
            fun c' hc' => hsub c' (List.mem_cons_of_mem _ hc')
          have hrest_light : ∀ c' ∈ chs, c' ∉ rest' → 2 * c'.size ≤ total := by
            intro c' hc' hnot
            by_cases hcc : c' = ch
            · subst hcc; omega
            · exact hall_light c' hc' (by simp [hcc, hnot])
          rcases ihr hrest_sub hrest_light with ⟨h1, h2, h3⟩
          simp only [findCentroid.findCentroidList, hheavy, ↓reduceIte, Timed.val_charge,
            Timed.steps_charge, List.length_cons]
          exact ⟨h1, h2, by omega⟩
    rcases hlist chs (fun _ h => h) (fun _ hc hnot => absurd hc hnot) with ⟨h1, h2, h3⟩
    unfold findCentroid
    exact ⟨h1, h2, by omega⟩
termination_by sizeOf t

/-! ### Branch rectangle collection and pairwise red-blue sweep -/

/-- Decidable Boolean check for integer-rectangle containment. -/
@[expose] def rectContainsBool (r : IntRect) (p : GridPos) : Bool :=
  decide (r.xMin ≤ p.1 ∧ p.1 ≤ r.xMax ∧ r.yMin ≤ p.2 ∧ p.2 ≤ r.yMax)

private theorem rectContainsBool_eq_true (r : IntRect) (p : GridPos) :
    rectContainsBool r p = true ↔ r.Contains p := by
  simp [rectContainsBool, IntRect.contains_iff]

/-- Collect anchor-relative reachable rectangles for a branch rooted at `u` avoiding `parent`,
simultaneously checking whether any node collides with `anchor`. -/
def collectBranchRects {S : Shape} (ops : OpSystem S) (G : AdjList S) (blocked : Fin S.n → Bool)
    (anchor : Fin S.n) :
    ℕ → Fin S.n → Option (Fin S.n) → IntRect → List IntRect → Timed (Bool × List IntRect)
  | 0, _, _, _, acc => Timed.tick 1 (false, acc)
  | fuel + 1, u, parent, dispR, acc =>
    let reachR := shiftRect (S.pos u) dispR
    let hitHere := (ops.op anchor u != some .contract) && rectContainsBool reachR (S.pos anchor)
    (collectBranchChildren fuel u parent dispR (G.nbrs u) (reachR :: acc)).bind
      fun (hitCh, res) => Timed.tick 1 (hitHere || hitCh, res)
where
  /-- Traverse neighbors of `u` during `collectBranchRects`. -/
  collectBranchChildren (fuel : ℕ) (u : Fin S.n) (parent : Option (Fin S.n))
      (dispR : IntRect) : List (Fin S.n) → List IntRect → Timed (Bool × List IntRect)
    | [], acc => Timed.tick 1 (false, acc)
    | v :: vs, acc =>
      if blocked v || parent == some v then
        (collectBranchChildren fuel u parent dispR vs acc).charge 1
      else
        let dispR' := addEdgeRect (ops.edgeDelta u v) dispR
        (collectBranchRects ops G blocked anchor fuel v (some u) dispR' acc).bind
          fun (h1, acc1) =>
            (collectBranchChildren fuel u parent dispR vs acc1).bind fun (h2, acc2) =>
              Timed.tick 1 (h1 || h2, acc2)

private theorem collectBranchRects_spec {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (G : AdjList S) (blocked : Fin S.n → Bool) (anchor : Fin S.n) (fuel : ℕ) :
    ∀ (u : Fin S.n) (parent : Option (Fin S.n)) (dispR : IntRect) (acc : List IntRect),
      blocked u = false → parent ≠ some u → ParentAdj S u parent →
      (SubComp hT blocked u parent).card ≤ fuel →
      dispR = walkDispRect ops (S.treePath hT anchor u) →
      (∀ w ∈ SubComp hT blocked u parent,
        S.treePath hT anchor w = (S.treePath hT anchor u).append (S.treePath hT u w)) →
      let res := collectBranchRects ops G blocked anchor fuel u parent dispR acc
      (res.val.1 = true ↔ ∃ w ∈ SubComp hT blocked u parent,
        ops.op anchor w ≠ some .contract ∧
          (uncoupledReachRect hT ops anchor w).Contains (S.pos anchor)) ∧
      (∀ r, r ∈ res.val.2 ↔
        r ∈ acc ∨ ∃ w ∈ SubComp hT blocked u parent, r = uncoupledReachRect hT ops anchor w) ∧
      res.val.2.length = acc.length + (SubComp hT blocked u parent).card ∧
      res.steps ≤ 6 * (SubComp hT blocked u parent).card := by
  induction fuel with
  | zero =>
    intro u parent _ _ hu hp _ hle _ _
    have hpos : 0 < (SubComp hT blocked u parent).card :=
      Finset.card_pos.mpr ⟨u, self_mem_subComp hT blocked hu hp⟩
    omega
  | succ fuel ih =>
    intro u parent dispR acc hu hp hpadj hle hdisp hanc
    have hch : ∀ (vs : List (Fin S.n)) (acc0 : List IntRect),
        (∀ v ∈ vs, v ∈ G.nbrs u) →
        let act := vs.filter (fun v => !blocked v && parent != some v)
        let res := collectBranchRects.collectBranchChildren ops G blocked anchor fuel u parent
          dispR vs acc0
        (res.val.1 = true ↔ ∃ v ∈ act, ∃ w ∈ SubComp hT blocked v (some u),
          ops.op anchor w ≠ some .contract ∧
            (uncoupledReachRect hT ops anchor w).Contains (S.pos anchor)) ∧
        (∀ r, r ∈ res.val.2 ↔
          r ∈ acc0 ∨ ∃ v ∈ act, ∃ w ∈ SubComp hT blocked v (some u),
            r = uncoupledReachRect hT ops anchor w) ∧
        res.val.2.length = acc0.length +
          (act.map fun v => (SubComp hT blocked v (some u)).card).sum ∧
        res.steps ≤ vs.length + 1 +
          6 * (act.map fun v => (SubComp hT blocked v (some u)).card).sum := by
      intro vs
      induction vs with
      | nil => intro acc0 _; simp [collectBranchRects.collectBranchChildren]
      | cons v vs ihv =>
        intro acc0 hvs
        have hvs' : ∀ x ∈ vs, x ∈ G.nbrs u := fun x hx => hvs x (List.mem_cons_of_mem _ hx)
        have huv : S.adj.Adj u v := (G.mem_iff u v).mp (hvs v (List.mem_cons_self ..))
        by_cases hskip : (blocked v || parent == some v) = true
        · have hcond : (!blocked v && parent != some v) = false := by
            cases hb : blocked v <;> cases hpeq : (parent == some v) <;> simp_all
          rcases ihv acc0 hvs' with ⟨h1, h2, h3, h4⟩
          simp only [collectBranchRects.collectBranchChildren, hskip, ↓reduceIte,
            Timed.val_charge, Timed.steps_charge, List.filter_cons, hcond, Bool.false_eq_true,
            List.length_cons]
          exact ⟨h1, h2, h3, by omega⟩
        · have hbv : blocked v = false := by cases hb : blocked v <;> simp_all
          have hpv : parent ≠ some v := fun h => by simp [h] at hskip
          have hcond : (!blocked v && parent != some v) = true := by simp [hbv, hpv]
          have hv_in : v ∈ SubComp hT blocked u parent :=
            (subComp_child_prop hT blocked hpadj huv hu hp hpv
              (self_mem_subComp hT blocked hbv (fun h => huv.ne (Option.some.inj h)))).1
          have hsub_lt : (SubComp hT blocked v (some u)).card <
              (SubComp hT blocked u parent).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨u, self_mem_subComp hT blocked hu hp, fun hm =>
                (subComp_child_prop hT blocked hpadj huv hu hp hpv hm).2.2 rfl⟩
            · intro w hw
              exact (subComp_child_prop hT blocked hpadj huv hu hp hpv hw).1
          have hpadj_v : ParentAdj S v (some u) := fun p₀ hp₀ => by cases hp₀; exact huv
          have hpath_av : S.treePath hT anchor v =
              (S.treePath hT anchor u).append (.cons huv .nil) := by
            have h1 := hanc v hv_in
            have huv_path : S.treePath hT u v = .cons huv .nil :=
              (S.eq_treePath_of_isPath hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
                (by simp [huv.ne]))).symm
            rw [h1, huv_path]
          have hdisp' : addEdgeRect (ops.edgeDelta u v) dispR =
              walkDispRect ops (S.treePath hT anchor v) := by
            rw [hdisp, hpath_av, walkDispRect_append_edge]
          have hanc' : ∀ w ∈ SubComp hT blocked v (some u),
              S.treePath hT anchor w = (S.treePath hT anchor v).append (S.treePath hT v w) := by
            intro w hw
            have hcp := subComp_child_prop hT blocked hpadj huv hu hp hpv hw
            rw [hanc w hcp.1, hcp.2.1, hpath_av, ← SimpleGraph.Walk.append_assoc]
            rfl
          rcases ih v (some u) (addEdgeRect (ops.edgeDelta u v) dispR) acc0 hbv
              (fun h => huv.ne (Option.some.inj h)) hpadj_v (by omega) hdisp' hanc' with
            ⟨hv1, hv2, hv3, hv4⟩
          rcases ihv (collectBranchRects ops G blocked anchor fuel v (some u)
              (addEdgeRect (ops.edgeDelta u v) dispR) acc0).val.2 hvs' with
            ⟨hr1, hr2, hr3, hr4⟩
          simp only [collectBranchRects.collectBranchChildren, hskip, Bool.false_eq_true,
            ↓reduceIte, Timed.val_bind, Timed.val_tick, Timed.steps_bind, Timed.steps_tick,
            List.filter_cons, hcond, List.mem_cons, List.map_cons, List.sum_cons,
            List.length_cons]
          refine ⟨?_, ?_, by omega, by omega⟩
          · rw [Bool.or_eq_true, hv1, hr1]
            constructor
            · rintro (h | ⟨v', hv', h⟩)
              · exact ⟨v, Or.inl rfl, h⟩
              · exact ⟨v', Or.inr hv', h⟩
            · rintro ⟨v', rfl | hv', h⟩
              · exact Or.inl h
              · exact Or.inr ⟨v', hv', h⟩
          · intro r
            rw [hr2, hv2]
            constructor
            · rintro ((h | h) | ⟨v', hv', h⟩)
              · exact Or.inl h
              · exact Or.inr ⟨v, Or.inl rfl, h⟩
              · exact Or.inr ⟨v', Or.inr hv', h⟩
            · rintro (h | ⟨v', rfl | hv', h⟩)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr ⟨v', hv', h⟩
    have hreach_eq : shiftRect (S.pos u) dispR = uncoupledReachRect hT ops anchor u := by
      simp only [hdisp, uncoupledReachRect_eq]
    rcases hch (G.nbrs u) (shiftRect (S.pos u) dispR :: acc) (fun _ h => h) with ⟨h1, h2, h3, h4⟩
    have hcard := subComp_card_eq_one_add_sum hT blocked G hpadj hu hp
    dsimp only at hcard h3 h4
    have hdeg := G.length_le_four u
    unfold collectBranchRects
    simp only [Timed.val_bind, Timed.val_tick, Timed.steps_bind, Timed.steps_tick]
    refine ⟨?_, ?_, by simp only [List.length_cons] at h3; omega, by omega⟩
    · rw [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, rectContainsBool_eq_true, h1, hreach_eq]
      constructor
      · rintro (h | ⟨v, hv, w, hw, h⟩)
        · exact ⟨u, self_mem_subComp hT blocked hu hp, h⟩
        · simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hv
          exact ⟨w, (subComp_child_prop hT blocked hpadj ((G.mem_iff u v).mp hv.1) hu hp
            hv.2.2 hw).1, h⟩
      · rintro ⟨w, hw, h⟩
        rcases subComp_mem_cases hT blocked G hw with rfl | ⟨v, hvn, hbv, hpv, hvw⟩
        · exact Or.inl h
        · exact Or.inr ⟨v, by simp [hvn, hbv, hpv], w, hvw, h⟩
    · intro r
      rw [h2, List.mem_cons, hreach_eq]
      constructor
      · rintro ((rfl | ha) | ⟨v, hv, w, hw, hr⟩)
        · exact Or.inr ⟨u, self_mem_subComp hT blocked hu hp, rfl⟩
        · exact Or.inl ha
        · simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hv
          exact Or.inr ⟨w, (subComp_child_prop hT blocked hpadj ((G.mem_iff u v).mp hv.1) hu hp
            hv.2.2 hw).1, hr⟩
      · rintro (ha | ⟨w, hw, hr⟩)
        · exact Or.inl (Or.inr ha)
        · rcases subComp_mem_cases hT blocked G hw with rfl | ⟨v, hvn, hbv, hpv, hvw⟩
          · exact Or.inl (Or.inl hr)
          · exact Or.inr ⟨v, by simp [hvn, hbv, hpv], w, hvw, hr⟩

/-- Collect all unblocked branches incident to a centroid `c`, returning `(anchorHit, branches)`
where each entry pairs a neighbor `v` with the reachable rectangles of its branch. -/
def collectAllBranches {S : Shape} (ops : OpSystem S) (G : AdjList S) (blocked : Fin S.n → Bool)
    (c : Fin S.n) (fuel : ℕ) :
    List (Fin S.n) → Timed (Bool × List (Fin S.n × List IntRect))
  | [] => Timed.tick 1 (false, [])
  | v :: vs =>
    if blocked v then
      (collectAllBranches ops G blocked c fuel vs).charge 1
    else
      let disp0 := addEdgeRect (ops.edgeDelta c v) ⟨0, 0, 0, 0⟩
      (collectBranchRects ops G blocked c fuel v (some c) disp0 []).bind fun (h1, rects) =>
        (collectAllBranches ops G blocked c fuel vs).bind fun (h2, rest) =>
          Timed.tick 1 (h1 || h2, (v, rects) :: rest)

private theorem collectAllBranches_spec {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (G : AdjList S) (blocked : Fin S.n → Bool) (c : Fin S.n) (fuel : ℕ)
    (hc : blocked c = false) (hfuel : (SubComp hT blocked c none).card ≤ fuel) :
    ∀ (vs : List (Fin S.n)), (∀ v ∈ vs, v ∈ G.nbrs c) →
      let act := vs.filter (fun v => !blocked v)
      let res := collectAllBranches ops G blocked c fuel vs
      res.val.2.map Prod.fst = act ∧
      (res.val.1 = true ↔ ∃ v ∈ act, ∃ w ∈ SubComp hT blocked v (some c),
        ops.op c w ≠ some .contract ∧ (uncoupledReachRect hT ops c w).Contains (S.pos c)) ∧
      (∀ p ∈ res.val.2,
        (∀ r, r ∈ p.2 ↔ ∃ w ∈ SubComp hT blocked p.1 (some c),
          r = uncoupledReachRect hT ops c w) ∧
        p.2.length = (SubComp hT blocked p.1 (some c)).card) ∧
      res.steps ≤ vs.length + 1 +
        6 * (act.map fun v => (SubComp hT blocked v (some c)).card).sum := by
  intro vs
  induction vs with
  | nil => intro _; simp [collectAllBranches]
  | cons v vs ih =>
    intro hvs
    have hvs' : ∀ x ∈ vs, x ∈ G.nbrs c := fun x hx => hvs x (List.mem_cons_of_mem _ hx)
    rcases ih hvs' with ⟨hmap, hhit, hbr, hsteps⟩
    have hcv : S.adj.Adj c v := (G.mem_iff c v).mp (hvs v (List.mem_cons_self ..))
    cases hbv : blocked v with
    | true =>
      simp only [collectAllBranches, hbv, ↓reduceIte, Timed.val_charge, Timed.steps_charge,
        List.filter_cons, Bool.not_true, Bool.false_eq_true, List.length_cons]
      exact ⟨hmap, hhit, hbr, by omega⟩
    | false =>
      have hpadj_v : ParentAdj S v (some c) := fun p₀ hp₀ => by cases hp₀; exact hcv
      have hsub_le : (SubComp hT blocked v (some c)).card ≤ fuel := by
        have h1 : (SubComp hT blocked v (some c)).card ≤ (SubComp hT blocked c none).card := by
          apply Finset.card_le_card
          intro w hw
          exact (subComp_child_prop hT blocked (parent := none) (fun _ h => by cases h) hcv hc
            (by simp) (by simp) hw).1
        omega
      have hpath_cv : S.treePath hT c v = .cons hcv .nil :=
        (S.eq_treePath_of_isPath hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by simp [hcv.ne]))).symm
      have hdisp0 : addEdgeRect (ops.edgeDelta c v) ⟨0, 0, 0, 0⟩ =
          walkDispRect ops (S.treePath hT c v) := by
        rw [hpath_cv]; rfl
      have hanc0 : ∀ w ∈ SubComp hT blocked v (some c),
          S.treePath hT c w = (S.treePath hT c v).append (S.treePath hT v w) := by
        intro w hw
        have hcp := subComp_child_prop hT blocked (parent := none) (fun _ h => by cases h) hcv hc
          (by simp) (by simp) hw
        rw [hcp.2.1, hpath_cv]
        rfl
      rcases collectBranchRects_spec hT ops G blocked c fuel v (some c) _ [] hbv
          (fun h => hcv.ne (Option.some.inj h)) hpadj_v hsub_le hdisp0 hanc0 with
        ⟨hb1, hb2, hb3, hb4⟩
      simp only [collectAllBranches, hbv, Bool.false_eq_true, ↓reduceIte, Timed.val_bind,
        Timed.val_tick, Timed.steps_bind, Timed.steps_tick, List.filter_cons, Bool.not_false,
        List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨by rw [hmap], ?_, ?_, by omega⟩
      · rw [Bool.or_eq_true, hb1, hhit]
        simp only [List.mem_cons]
        constructor
        · rintro (h | ⟨v', hv', h⟩)
          · exact ⟨v, Or.inl rfl, h⟩
          · exact ⟨v', Or.inr hv', h⟩
        · rintro ⟨v', rfl | hv', h⟩
          · exact Or.inl h
          · exact Or.inr ⟨v', hv', h⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨fun r => by simpa using hb2 r, by simpa using hb3⟩
        · exact hbr p hp

/-- Test whether any rectangle in `reds` intersects any rectangle in any branch list in `rest`. -/
def checkOneVsRest (yOff : ℤ) (W : ℕ) (reds : List IntRect) :
    List (List IntRect) → Timed Bool
  | [] => Timed.tick 1 false
  | blues :: rest =>
    (redBlueRectIntersect yOff W reds blues).bind fun hit =>
      if hit then Timed.tick 1 true
      else (checkOneVsRest yOff W reds rest).charge 1

/-- Test whether any two distinct branches in `branches` contain intersecting rectangles. -/
def checkBranchPairs (yOff : ℤ) (W : ℕ) : List (List IntRect) → Timed Bool
  | [] => Timed.tick 1 false
  | r :: rest =>
    (checkOneVsRest yOff W r rest).bind fun hit =>
      if hit then Timed.tick 1 true
      else (checkBranchPairs yOff W rest).charge 1

private def sweepPairBound (m : ℕ) : ℕ :=
  8 * m * (Nat.log 2 (2 * m + 1) + 2) + 2 * m * (8 * Nat.clog 2 (4 * m + 1) + 6) + 10

private theorem sweepPairBound_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (W : ℕ) (hW : W = 4 * m₂) :
    8 * m₁ * (Nat.log 2 (2 * m₁ + 1) + 2) + 2 * m₁ * (8 * Nat.clog 2 (W + 1) + 6) + 10 ≤
      sweepPairBound m₂ := by
  subst hW
  unfold sweepPairBound
  have hlog : Nat.log 2 (2 * m₁ + 1) ≤ Nat.log 2 (2 * m₂ + 1) :=
    Nat.log_mono_right (by omega)
  have h1 : 8 * m₁ * (Nat.log 2 (2 * m₁ + 1) + 2) ≤ 8 * m₂ * (Nat.log 2 (2 * m₂ + 1) + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : 2 * m₁ * (8 * Nat.clog 2 (4 * m₂ + 1) + 6) ≤
      2 * m₂ * (8 * Nat.clog 2 (4 * m₂ + 1) + 6) :=
    Nat.mul_le_mul (by omega) (le_refl _)
  omega

private theorem checkOneVsRest_spec (yOff : ℤ) (m : ℕ) (reds : List IntRect)
    (hrv : ∀ r ∈ reds, r.Valid ∧ yOff ≤ r.yMin ∧ r.yMax ≤ yOff + (4 * m : ℕ)) :
    ∀ (rest : List (List IntRect)),
      (∀ bs ∈ rest, ∀ b ∈ bs, b.Valid ∧ yOff ≤ b.yMin ∧ b.yMax ≤ yOff + (4 * m : ℕ)) →
      (∀ bs ∈ rest, reds.length + bs.length ≤ m) →
      ((checkOneVsRest yOff (4 * m) reds rest).val = true ↔
        ∃ bs ∈ rest, ∃ r ∈ reds, ∃ b ∈ bs, r.Intersects b) ∧
      (checkOneVsRest yOff (4 * m) reds rest).steps ≤
        rest.length * (sweepPairBound m + 2) + 1 := by
  intro rest
  induction rest with
  | nil => intro _ _; simp [checkOneVsRest]
  | cons blues rest' ih =>
    intro hbv hlen
    have hb_cur := hbv blues (List.mem_cons_self ..)
    have hb_rest : ∀ bs ∈ rest', ∀ b ∈ bs,
        b.Valid ∧ yOff ≤ b.yMin ∧ b.yMax ≤ yOff + (4 * m : ℕ) :=
      fun bs hbs => hbv bs (List.mem_cons_of_mem _ hbs)
    have hlen_cur := hlen blues (List.mem_cons_self ..)
    have hlen_rest : ∀ bs ∈ rest', reds.length + bs.length ≤ m :=
      fun bs hbs => hlen bs (List.mem_cons_of_mem _ hbs)
    rcases redBlueRectIntersect_spec yOff (4 * m) reds blues hrv hb_cur with ⟨hsw, hsw_steps⟩
    have hsw_b : (redBlueRectIntersect yOff (4 * m) reds blues).steps ≤ sweepPairBound m :=
      le_trans hsw_steps (sweepPairBound_mono hlen_cur (4 * m) rfl)
    rcases ih hb_rest hlen_rest with ⟨ihv, ihs⟩
    unfold checkOneVsRest
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    cases hhit : (redBlueRectIntersect yOff (4 * m) reds blues).val with
    | true =>
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
      refine ⟨⟨blues, List.mem_cons_self .., hsw.mp hhit⟩, ?_⟩
      have : 0 ≤ rest'.length * (sweepPairBound m + 2) := Nat.zero_le _
      calc (redBlueRectIntersect yOff (4 * m) reds blues).steps + 1
          ≤ sweepPairBound m + 1 := by omega
        _ ≤ (rest'.length + 1) * (sweepPairBound m + 2) + 1 := by
            rw [Nat.add_mul, Nat.one_mul]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
      refine ⟨?_, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
      rw [ihv]
      constructor
      · rintro ⟨bs, hbs, h⟩; exact ⟨bs, List.mem_cons_of_mem _ hbs, h⟩
      · rintro ⟨bs, hbs, h⟩
        simp only [List.mem_cons] at hbs
        rcases hbs with rfl | hbs
        · have htrue := hsw.mpr h; rw [hhit] at htrue; cases htrue
        · exact ⟨bs, hbs, h⟩

private theorem checkBranchPairs_spec (yOff : ℤ) (m : ℕ) :
    ∀ (branches : List (List IntRect)),
      (∀ bs ∈ branches, ∀ r ∈ bs, r.Valid ∧ yOff ≤ r.yMin ∧ r.yMax ≤ yOff + (4 * m : ℕ)) →
      (branches.map List.length).sum ≤ m →
      ((checkBranchPairs yOff (4 * m) branches).val = true ↔
        ∃ (i j : Fin branches.length), i.1 < j.1 ∧
          ∃ r ∈ branches[i.1], ∃ b ∈ branches[j.1], r.Intersects b) ∧
      (checkBranchPairs yOff (4 * m) branches).steps ≤
        branches.length * branches.length * (sweepPairBound m + 2) + 2 * branches.length + 1 := by
  intro branches
  induction branches with
  | nil => intro _ _; simp [checkBranchPairs]
  | cons reds rest ih =>
    intro hval hsum
    have hrv := hval reds (List.mem_cons_self ..)
    have hrest_v : ∀ bs ∈ rest, ∀ r ∈ bs,
        r.Valid ∧ yOff ≤ r.yMin ∧ r.yMax ≤ yOff + (4 * m : ℕ) :=
      fun bs hbs => hval bs (List.mem_cons_of_mem _ hbs)
    simp only [List.map_cons, List.sum_cons] at hsum
    have hpair_len : ∀ bs ∈ rest, reds.length + bs.length ≤ m := by
      intro bs hbs
      have hle : bs.length ≤ (rest.map List.length).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨bs, hbs, rfl⟩)
      omega
    rcases checkOneVsRest_spec yOff m reds hrv rest hrest_v hpair_len with ⟨ho_val, ho_steps⟩
    rcases ih hrest_v (by omega) with ⟨ih_val, ih_steps⟩
    unfold checkBranchPairs
    simp only [Timed.val_bind, Timed.steps_bind, List.length_cons]
    have hquad : (rest.length + 1) * (rest.length + 1) * (sweepPairBound m + 2) =
        rest.length * rest.length * (sweepPairBound m + 2) +
          (2 * rest.length + 1) * (sweepPairBound m + 2) := by ring
    cases hhit : (checkOneVsRest yOff (4 * m) reds rest).val with
    | true =>
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
      refine ⟨?_, ?_⟩
      · rcases ho_val.mp hhit with ⟨bs, hbs, h⟩
        rcases List.getElem_of_mem hbs with ⟨j, hj, rfl⟩
        exact ⟨⟨0, by simp⟩, ⟨j + 1, by simp [hj]⟩, by simp, h⟩
      · have : rest.length * (sweepPairBound m + 2) ≤
            (2 * rest.length + 1) * (sweepPairBound m + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
      refine ⟨?_, ?_⟩
      · rw [ih_val]
        constructor
        · rintro ⟨i, j, hij, h⟩
          exact ⟨⟨i.1 + 1, by simp⟩, ⟨j.1 + 1, by simp⟩, Nat.succ_lt_succ hij, h⟩
        · rintro ⟨i, j, hij, h⟩
          rcases i with ⟨i, hi⟩
          rcases j with ⟨j, hj⟩
          dsimp only at hij
          have hi_len : i < rest.length + 1 := by simpa using hi
          have hj_len : j < rest.length + 1 := by simpa using hj
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              have htrue := ho_val.mpr ⟨rest[j']'(by omega), List.getElem_mem _, h⟩
              rw [hhit] at htrue; cases htrue
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' => exact ⟨⟨i', by omega⟩, ⟨j', by omega⟩, by dsimp; omega, h⟩
      · have : rest.length * (sweepPairBound m + 2) ≤
            (2 * rest.length + 1) * (sweepPairBound m + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega

/-! ### Complete `O(n log² n)` centroid decomposition algorithm -/

/-- Recursive centroid decomposition search for an uncoupled tree collision. -/
def uncoupledCentroidSearch {S : Shape} (ops : OpSystem S) (G : AdjList S) :
    ℕ → (Fin S.n → Bool) → Fin S.n → Timed Bool
  | 0, _, _ => Timed.tick 1 false
  | depthFuel + 1, blocked, r =>
    (buildSizeTree G blocked S.n r none).bind fun szTree =>
      let m := szTree.size
      (findCentroid m szTree).bind fun c =>
        (collectAllBranches ops G blocked c S.n (G.nbrs c)).bind fun (anchorHit, branches) =>
          if anchorHit then
            Timed.tick 1 true
          else
            let yOff : ℤ := (S.pos c).2 - 2 * (m : ℤ)
            let W : ℕ := 4 * m
            (checkBranchPairs yOff W (branches.map Prod.snd)).bind fun pairHit =>
              if pairHit then
                Timed.tick 1 true
              else
                let blocked' : Fin S.n → Bool := fun x => if x = c then true else blocked x
                (recurseBranches depthFuel blocked' (branches.map Prod.fst)).charge 1
where
  /-- Recurse on each unblocked neighbor subtree of a centroid. -/
  recurseBranches (depthFuel : ℕ) (blocked' : Fin S.n → Bool) : List (Fin S.n) → Timed Bool
    | [] => Timed.tick 1 false
    | v :: vs =>
      (uncoupledCentroidSearch ops G depthFuel blocked' v).bind fun hit =>
        if hit then Timed.tick 1 true
        else (recurseBranches depthFuel blocked' vs).charge 1

/-- Top-level `O(n log² n)` uncoupled tree colliding-schedule algorithm. -/
def uncoupledTreeAlg {S : Shape} (ops : OpSystem S) (G : AdjList S) : Timed Bool :=
  uncoupledCentroidSearch ops G S.n (fun _ => false) S.anchor

private theorem log_two_mul_add_one_le (m : ℕ) :
    Nat.log 2 (2 * m + 1) ≤ Nat.log 2 (m + 1) + 1 := by
  have hlt : 2 * m + 1 < 2 ^ (Nat.log 2 (m + 1) + 2) := by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m + 1)
    rw [pow_succ]; omega
  have h2 := Nat.log_lt_of_lt_pow (by omega : 2 * m + 1 ≠ 0) hlt
  omega

private theorem clog_four_mul_add_one_le (m : ℕ) :
    Nat.clog 2 (4 * m + 1) ≤ Nat.log 2 (m + 1) + 4 := by
  apply Nat.clog_le_of_le_pow
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m + 1)
  have h2 : 2 ^ (Nat.log 2 (m + 1) + 4) = 8 * 2 ^ (Nat.log 2 (m + 1) + 1) := by
    rw [show Nat.log 2 (m + 1) + 4 = (Nat.log 2 (m + 1) + 1) + 3 by omega, pow_add]; ring
  omega

private theorem sweepPairBound_le (m : ℕ) (hm : 1 ≤ m) :
    sweepPairBound m ≤ 24 * m * (Nat.log 2 (m + 1) + 5) := by
  unfold sweepPairBound
  have h1 := log_two_mul_add_one_le m
  have h2 := clog_four_mul_add_one_le m
  have h3 : 8 * m * (Nat.log 2 (2 * m + 1) + 2) ≤ 8 * m * (Nat.log 2 (m + 1) + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : 2 * m * (8 * Nat.clog 2 (4 * m + 1) + 6) ≤
      2 * m * (8 * (Nat.log 2 (m + 1) + 4) + 6) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : 8 * m * (Nat.log 2 (m + 1) + 3) + 2 * m * (8 * (Nat.log 2 (m + 1) + 4) + 6) + 10 =
      24 * m * Nat.log 2 (m + 1) + 100 * m + 10 := by ring
  have h6 : 24 * m * (Nat.log 2 (m + 1) + 5) = 24 * m * Nat.log 2 (m + 1) + 120 * m := by ring
  omega

private theorem log_half_succ_le {m₁ m : ℕ} (h1 : 1 ≤ m₁) (h2 : 2 * m₁ ≤ m) :
    Nat.log 2 m₁ + 1 ≤ Nat.log 2 m := by
  apply Nat.le_log_of_pow_le (by norm_num)
  have hp := Nat.pow_log_le_self 2 (by omega : m₁ ≠ 0)
  rw [pow_succ]; omega

private def centroidBudget (m : ℕ) : ℕ :=
  500 * m * (Nat.log 2 (m + 1) + 5) * (Nat.log 2 m + 1)

private theorem treePath_cross_branch {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    {c v₁ v₂ w₁ w₂ : Fin S.n} (hv₁ : S.adj.Adj c v₁) (hv₂ : S.adj.Adj c v₂) (hne : v₁ ≠ v₂)
    (hc : blocked c = false) (hw₁ : w₁ ∈ SubComp hT blocked v₁ (some c))
    (hw₂ : w₂ ∈ SubComp hT blocked v₂ (some c)) :
    S.treePath hT w₁ w₂ = (S.treePath hT c w₁).reverse.append (S.treePath hT c w₂) := by
  have hc1 := subComp_child_prop hT blocked (parent := none) (fun _ h => by cases h) hv₁ hc
    (by simp) (by simp) hw₁
  have hc2 := subComp_child_prop hT blocked (parent := none) (fun _ h => by cases h) hv₂ hc
    (by simp) (by simp) hw₂
  have hdisj := subComp_children_disjoint hT blocked hv₁ hv₂ hne
  have hconcat : ((S.treePath hT c w₁).reverse.append (S.treePath hT c w₂)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_reverse, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (S.treePath_isPath hT c w₁).support_nodup,
      (S.treePath_isPath hT c w₂).support_nodup.tail, ?_⟩
    intro x hx1 y hx2 hxy
    subst hxy
    rw [List.mem_reverse] at hx1
    rw [hc2.2.1, SimpleGraph.Walk.support_cons, List.tail_cons] at hx2
    rw [hc1.2.1, SimpleGraph.Walk.support_cons, List.mem_cons] at hx1
    rcases hx1 with hxc | hx1
    · subst hxc
      exact ((mem_subComp_iff ..).mp hw₂ _ hx2).2 rfl
    · have hx_b1 : x ∈ SubComp hT blocked v₁ (some c) := by
        rw [mem_subComp_iff] at hw₁ ⊢
        have htk := S.eq_treePath_of_isPath hT ((S.treePath_isPath hT v₁ w₁).takeUntil hx1)
        intro y hy; rw [← htk] at hy
        exact hw₁ y (SimpleGraph.Walk.support_takeUntil_subset_support _ hx1 hy)
      have hx_b2 : x ∈ SubComp hT blocked v₂ (some c) := by
        rw [mem_subComp_iff] at hw₂ ⊢
        have htk := S.eq_treePath_of_isPath hT ((S.treePath_isPath hT v₂ w₂).takeUntil hx2)
        intro y hy; rw [← htk] at hy
        exact hw₂ y (SimpleGraph.Walk.support_takeUntil_subset_support _ hx2 hy)
      exact Finset.disjoint_left.mp hdisj hx_b1 hx_b2
  exact (S.eq_treePath_of_isPath hT hconcat).symm

private theorem uncoupledCentroidSearch_spec {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (G : AdjList S) (depthFuel : ℕ) :
    ∀ (blocked : Fin S.n → Bool) (r : Fin S.n),
      blocked r = false →
      (SubComp hT blocked r none).card ≤ depthFuel →
      let res := uncoupledCentroidSearch ops G depthFuel blocked r
      (res.val = true ↔ ∃ u ∈ SubComp hT blocked r none, ∃ v ∈ SubComp hT blocked r none,
        u ≠ v ∧ ops.op u v ≠ some .contract ∧
          (uncoupledReachRect hT ops u v).Contains (S.pos u)) ∧
      res.steps ≤ centroidBudget (SubComp hT blocked r none).card := by
  induction depthFuel with
  | zero =>
    intro blocked r hr hle
    have hpos : 0 < (SubComp hT blocked r none).card :=
      Finset.card_pos.mpr ⟨r, self_mem_subComp hT blocked hr (by simp)⟩
    omega
  | succ depthFuel ih =>
    intro blocked r hr hle
    set C := SubComp hT blocked r none
    set m := C.card
    have hm_pos : 1 ≤ m := Finset.card_pos.mpr ⟨r, self_mem_subComp hT blocked hr (by simp)⟩
    have hm_le_n : m ≤ S.n := by
      have := Finset.card_le_univ C; rwa [Fintype.card_fin] at this
    rcases buildSizeTree_spec hT blocked G S.n r none hr (by simp) (fun _ h => by cases h)
        hm_le_n with ⟨hroot, hvalid, hbst_steps⟩
    set szTree := (buildSizeTree G blocked S.n r none).val
    have hsz_eq : szTree.size = m := by rw [sizeTreeValid_size hvalid, hroot]
    rcases findCentroid_spec hT blocked G r m rfl szTree none hvalid
        (by rw [hroot]; exact self_mem_subComp hT blocked hr (by simp))
        (by rw [hsz_eq]; omega) with ⟨hc_mem, hc_bal, hfc_steps⟩
    set c := (findCentroid m szTree).val
    have hc_unblocked : blocked c = false := by
      rw [mem_subComp_iff] at hc_mem
      exact (hc_mem c (SimpleGraph.Walk.end_mem_support _)).1
    have hC_eq : SubComp hT blocked c none = C := subComp_none_eq_of_mem hT blocked hc_mem
    rcases collectAllBranches_spec hT ops G blocked c S.n hc_unblocked
        (by rw [hC_eq]; exact hm_le_n) (G.nbrs c) (fun _ h => h) with
      ⟨hbr_fst, hbr_hit, hbr_spec, hbr_steps⟩
    set act := (G.nbrs c).filter (fun v => !blocked v)
    set brRes := collectAllBranches ops G blocked c S.n (G.nbrs c)
    set branches := brRes.val.2
    have hcard_c := subComp_card_eq_one_add_sum hT blocked G (parent := none)
      (fun _ h => by cases h) hc_unblocked (by simp)
    have hact_eq : (G.nbrs c).filter (fun v => !blocked v && (none : Option (Fin S.n)) != some v) =
        act := List.filter_congr fun v _ => by simp
    dsimp only at hcard_c
    rw [hC_eq, hact_eq] at hcard_c
    have hact_sum : (act.map fun v => (SubComp hT blocked v (some c)).card).sum = m - 1 := by
      omega
    have hbr_len_le : branches.length ≤ 4 := by
      have h1 := congrArg List.length hbr_fst
      simp only [List.length_map, act] at h1
      have h2 := List.length_filter_le (fun v => !blocked v) (G.nbrs c)
      have h3 := G.length_le_four c
      omega
    let yOff : ℤ := (S.pos c).2 - 2 * (m : ℤ)
    have hbr_rect_val : ∀ bs ∈ branches.map Prod.snd, ∀ r0 ∈ bs,
        r0.Valid ∧ yOff ≤ r0.yMin ∧ r0.yMax ≤ yOff + (4 * m : ℕ) := by
      intro bs hbs r0 hr0
      rw [List.mem_map] at hbs
      rcases hbs with ⟨p, hp, rfl⟩
      rcases (hbr_spec p hp).1 r0 |>.mp hr0 with ⟨w, hw, rfl⟩
      have hp_mem : p.1 ∈ act := by rw [← hbr_fst]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      simp only [act, List.mem_filter, Bool.not_eq_true'] at hp_mem
      have hw_C : w ∈ SubComp hT blocked c none :=
        (subComp_child_prop hT blocked (parent := none) (fun _ h => by cases h)
          ((G.mem_iff c p.1).mp hp_mem.1) hc_unblocked (by simp) (by simp) hw).1
      have hlen_lt : (S.treePath hT c w).length < m := by
        simpa [m, hC_eq] using treePath_length_lt_subComp_card hT blocked hw_C
      have hpd2 := abs_le.mp (walk_pos_diff_le_length (S.treePath hT c w)).2
      have hdb := walkDispRect_bounds ops (S.treePath hT c w)
      refine ⟨shiftRect_valid _ (walkDispRect_valid ops _), ?_, ?_⟩
      · simp only [uncoupledReachRect_eq, shiftRect_yMin, yOff]; omega
      · simp only [uncoupledReachRect_eq, shiftRect_yMax, yOff]; omega
    have hbr_rect_sum : ((branches.map Prod.snd).map List.length).sum ≤ m := by
      have heq : (branches.map Prod.snd).map List.length =
          act.map (fun v => (SubComp hT blocked v (some c)).card) := by
        rw [← hbr_fst, List.map_map, List.map_map]
        exact List.map_congr_left fun p hp => (hbr_spec p hp).2
      rw [heq]; omega
    rcases checkBranchPairs_spec yOff m (branches.map Prod.snd) hbr_rect_val hbr_rect_sum with
      ⟨hcp_val, hcp_steps⟩
    have hsw_le := sweepPairBound_le m hm_pos
    have hlocal_bound :
        (buildSizeTree G blocked S.n r none).steps +
        (findCentroid m szTree).steps +
        brRes.steps +
        (checkBranchPairs yOff (4 * m) (branches.map Prod.snd)).steps +
        branches.length + 10 ≤
          500 * m * (Nat.log 2 (m + 1) + 5) := by
      have hdeg := G.length_le_four c
      have hbl : (branches.map Prod.snd).length ≤ 4 := by simpa using hbr_len_le
      have hcp1 : (branches.map Prod.snd).length * (branches.map Prod.snd).length *
          (sweepPairBound m + 2) ≤ 16 * (sweepPairBound m + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hbl hbl)
      have h16 : 16 * (24 * m * (Nat.log 2 (m + 1) + 5) + 2) =
          384 * m * (Nat.log 2 (m + 1) + 5) + 32 := by ring
      have h500 : 500 * m * (Nat.log 2 (m + 1) + 5) =
          384 * m * (Nat.log 2 (m + 1) + 5) + 116 * m * (Nat.log 2 (m + 1) + 5) := by ring
      have h116 : 116 * m * 5 ≤ 116 * m * (Nat.log 2 (m + 1) + 5) :=
        Nat.mul_le_mul_left _ (by omega)
      have h16b : 16 * (sweepPairBound m + 2) ≤ 384 * m * (Nat.log 2 (m + 1) + 5) + 32 := by
        have := Nat.mul_le_mul_left 16 (Nat.add_le_add_right hsw_le 2)
        omega
      have hbst' : (buildSizeTree G blocked S.n r none).steps ≤ 6 * m := hbst_steps
      rw [hsz_eq] at hfc_steps
      omega
    have hanchor_to_pair : brRes.val.1 = true →
        ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ ops.op u v ≠ some .contract ∧
          (uncoupledReachRect hT ops u v).Contains (S.pos u) := by
      intro hh
      rcases hbr_hit.mp hh with ⟨v, hv, w, hw, hcon, hrect⟩
      simp only [act, List.mem_filter, Bool.not_eq_true'] at hv
      have hcp := subComp_child_prop hT blocked (parent := none) (fun _ h => by cases h)
        ((G.mem_iff c v).mp hv.1) hc_unblocked (by simp) (by simp) hw
      exact ⟨c, hc_mem, w, hC_eq ▸ hcp.1, hcp.2.2.symm, hcon, hrect⟩
    have hpair_to_pair : (checkBranchPairs yOff (4 * m) (branches.map Prod.snd)).val = true →
        ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ ops.op u v ≠ some .contract ∧
          (uncoupledReachRect hT ops u v).Contains (S.pos u) := by
      intro hp
      rcases hcp_val.mp hp with ⟨i, j, hij, r₁, hr₁, r₂, hr₂, hint⟩
      have hi_lt : i.1 < branches.length := by simpa using i.2
      have hj_lt : j.1 < branches.length := by simpa using j.2
      let p₁ := branches[i.1]'hi_lt
      let p₂ := branches[j.1]'hj_lt
      have hr₁' : r₁ ∈ p₁.2 := by simpa [p₁] using hr₁
      have hr₂' : r₂ ∈ p₂.2 := by simpa [p₂] using hr₂
      rcases (hbr_spec p₁ (List.getElem_mem _)).1 r₁ |>.mp hr₁' with ⟨w₁, hw₁, rfl⟩
      rcases (hbr_spec p₂ (List.getElem_mem _)).1 r₂ |>.mp hr₂' with ⟨w₂, hw₂, rfl⟩
      have hact_nd : act.Nodup := (G.nodup c).filter _
      have hp_ne : p₁.1 ≠ p₂.1 := by
        have hnd : (branches.map Prod.fst).Nodup := hbr_fst ▸ hact_nd
        intro heq
        have hget : (branches.map Prod.fst)[i.1]'(by simpa using hi_lt) =
            (branches.map Prod.fst)[j.1]'(by simpa using hj_lt) := by simpa [p₁, p₂] using heq
        have := (List.Nodup.getElem_inj_iff hnd).mp hget
        omega
      have hp₁_act : p₁.1 ∈ act := by
        rw [← hbr_fst]; exact List.mem_map.mpr ⟨p₁, List.getElem_mem _, rfl⟩
      have hp₂_act : p₂.1 ∈ act := by
        rw [← hbr_fst]; exact List.mem_map.mpr ⟨p₂, List.getElem_mem _, rfl⟩
      simp only [act, List.mem_filter, Bool.not_eq_true'] at hp₁_act hp₂_act
      have hc1 := subComp_child_prop hT blocked (parent := none) (fun _ h => by cases h)
        ((G.mem_iff c p₁.1).mp hp₁_act.1) hc_unblocked (by simp) (by simp) hw₁
      have hc2 := subComp_child_prop hT blocked (parent := none) (fun _ h => by cases h)
        ((G.mem_iff c p₂.1).mp hp₂_act.1) hc_unblocked (by simp) (by simp) hw₂
      have hdisj := subComp_children_disjoint hT blocked ((G.mem_iff c p₁.1).mp hp₁_act.1)
        ((G.mem_iff c p₂.1).mp hp₂_act.1) hp_ne
      have hw_ne : w₁ ≠ w₂ := fun h => Finset.disjoint_left.mp hdisj hw₁ (h ▸ hw₂)
      have hpath12 := treePath_cross_branch hT blocked ((G.mem_iff c p₁.1).mp hp₁_act.1)
        ((G.mem_iff c p₂.1).mp hp₂_act.1) hp_ne hc_unblocked hw₁ hw₂
      have hlen12 : 2 ≤ (S.treePath hT w₁ w₂).length := by
        rw [hpath12, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
          hc1.2.1, hc2.2.1]
        simp only [SimpleGraph.Walk.length_cons]; omega
      have hnot_adj : ¬ S.adj.Adj w₁ w₂ := by
        intro hadj
        have h1 : S.treePath hT w₁ w₂ = .cons hadj .nil :=
          (S.eq_treePath_of_isPath hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
            (by simp [hadj.ne]))).symm
        rw [h1] at hlen12; simp at hlen12
      have hnot_con : ops.op w₁ w₂ ≠ some .contract := fun hcon =>
        hnot_adj (ops.op_adj w₁ w₂ (by simp [hcon]))
      exact ⟨w₁, hC_eq ▸ hc1.1, w₂, hC_eq ▸ hc2.1, hw_ne, hnot_con,
        (uncoupledReachRect_intersects_iff hT ops c w₁ w₂ hpath12).mpr hint⟩
    let blocked' : Fin S.n → Bool := fun x => if x = c then true else blocked x
    have hrec_spec : ∀ (vs : List (Fin S.n)),
        (∀ v ∈ vs, v ∈ act) →
        let res := uncoupledCentroidSearch.recurseBranches ops G depthFuel blocked' vs
        (res.val = true ↔ ∃ v ∈ vs, ∃ u ∈ SubComp hT blocked v (some c),
          ∃ w ∈ SubComp hT blocked v (some c), u ≠ w ∧ ops.op u w ≠ some .contract ∧
            (uncoupledReachRect hT ops u w).Contains (S.pos u)) ∧
        res.steps ≤ vs.length + 1 +
          (vs.map fun v => centroidBudget (SubComp hT blocked v (some c)).card).sum := by
      intro vs
      induction vs with
      | nil => intro _; simp [uncoupledCentroidSearch.recurseBranches]
      | cons v vs ihv =>
        intro hvs
        have hv_act : v ∈ act := hvs v (List.mem_cons_self ..)
        simp only [act, List.mem_filter, Bool.not_eq_true'] at hv_act
        have hcv : S.adj.Adj c v := (G.mem_iff c v).mp hv_act.1
        have hbv' : blocked' v = false := by simp [blocked', hcv.ne.symm, hv_act.2]
        have hcomp_v : SubComp hT blocked' v none = SubComp hT blocked v (some c) :=
          subComp_update_eq_some hT blocked c v
        have hv_bal : 2 * (SubComp hT blocked v (some c)).card ≤ m := hc_bal v hv_act.1 hv_act.2
        rcases ih blocked' v hbv' (by rw [hcomp_v]; omega) with ⟨hih_val, hih_steps⟩
        rw [hcomp_v] at hih_val hih_steps
        rcases ihv (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) with ⟨hr_val, hr_steps⟩
        unfold uncoupledCentroidSearch.recurseBranches
        simp only [Timed.val_bind, Timed.steps_bind, List.length_cons, List.map_cons, List.sum_cons]
        cases hhit : (uncoupledCentroidSearch ops G depthFuel blocked' v).val with
        | true =>
          simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
          exact ⟨⟨v, List.mem_cons_self .., hih_val.mp hhit⟩, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
          refine ⟨?_, by omega⟩
          rw [hr_val]
          constructor
          · rintro ⟨v', hv', h⟩; exact ⟨v', List.mem_cons_of_mem _ hv', h⟩
          · rintro ⟨v', hv', h⟩
            simp only [List.mem_cons] at hv'
            rcases hv' with rfl | hv'
            · have htrue := hih_val.mpr h; rw [hhit] at htrue; cases htrue
            · exact ⟨v', hv', h⟩
    have hrec_budget :
        (act.map fun v => centroidBudget (SubComp hT blocked v (some c)).card).sum ≤
          500 * m * (Nat.log 2 (m + 1) + 5) * Nat.log 2 m := by
      have hterm : ∀ v ∈ act,
          centroidBudget (SubComp hT blocked v (some c)).card ≤
            (SubComp hT blocked v (some c)).card *
              (500 * (Nat.log 2 (m + 1) + 5) * Nat.log 2 m) := by
        intro v hv
        simp only [act, List.mem_filter, Bool.not_eq_true'] at hv
        set mv := (SubComp hT blocked v (some c)).card
        have hcv : S.adj.Adj c v := (G.mem_iff c v).mp hv.1
        have hmv_pos : 1 ≤ mv := Finset.card_pos.mpr ⟨v,
          self_mem_subComp hT blocked hv.2 (fun h => hcv.ne (Option.some.inj h))⟩
        have hmv_bal : 2 * mv ≤ m := hc_bal v hv.1 hv.2
        have hlog1 : Nat.log 2 (mv + 1) ≤ Nat.log 2 (m + 1) := Nat.log_mono_right (by omega)
        have hlog2 : Nat.log 2 mv + 1 ≤ Nat.log 2 m := log_half_succ_le hmv_pos hmv_bal
        unfold centroidBudget
        have hmul1 : (Nat.log 2 (mv + 1) + 5) * (Nat.log 2 mv + 1) ≤
            (Nat.log 2 (m + 1) + 5) * Nat.log 2 m := Nat.mul_le_mul (by omega) hlog2
        calc 500 * mv * (Nat.log 2 (mv + 1) + 5) * (Nat.log 2 mv + 1)
            = mv * (500 * ((Nat.log 2 (mv + 1) + 5) * (Nat.log 2 mv + 1))) := by ring
          _ ≤ mv * (500 * ((Nat.log 2 (m + 1) + 5) * Nat.log 2 m)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmul1)
          _ = mv * (500 * (Nat.log 2 (m + 1) + 5) * Nat.log 2 m) := by ring
      have hsum_le : ∀ (L : List (Fin S.n)), (∀ v ∈ L, v ∈ act) →
          (L.map fun v => centroidBudget (SubComp hT blocked v (some c)).card).sum ≤
            (L.map fun v => (SubComp hT blocked v (some c)).card).sum *
              (500 * (Nat.log 2 (m + 1) + 5) * Nat.log 2 m) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a as ihL =>
          intro hL
          simp only [List.map_cons, List.sum_cons, Nat.add_mul]
          exact Nat.add_le_add (hterm a (hL a (List.mem_cons_self ..)))
            (ihL fun x hx => hL x (List.mem_cons_of_mem _ hx))
      calc (act.map fun v => centroidBudget (SubComp hT blocked v (some c)).card).sum
          ≤ (act.map fun v => (SubComp hT blocked v (some c)).card).sum *
              (500 * (Nat.log 2 (m + 1) + 5) * Nat.log 2 m) := hsum_le act (fun _ h => h)
        _ ≤ m * (500 * (Nat.log 2 (m + 1) + 5) * Nat.log 2 m) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 500 * m * (Nat.log 2 (m + 1) + 5) * Nat.log 2 m := by ring
    have htotal_budget : 500 * m * (Nat.log 2 (m + 1) + 5) +
        500 * m * (Nat.log 2 (m + 1) + 5) * Nat.log 2 m = centroidBudget m := by
      unfold centroidBudget; ring
    unfold uncoupledCentroidSearch
    simp only [Timed.val_bind, Timed.steps_bind]
    rw [show (buildSizeTree G blocked S.n r none).val = szTree from rfl, hsz_eq,
      show (findCentroid m szTree).val = c from rfl,
      show collectAllBranches ops G blocked c S.n (G.nbrs c) = brRes from rfl]
    change ((if brRes.val.1 = true then Timed.tick 1 true else
        (checkBranchPairs yOff (4 * m) (branches.map Prod.snd)).bind fun pairHit =>
          if pairHit = true then Timed.tick 1 true else
            (uncoupledCentroidSearch.recurseBranches ops G depthFuel blocked'
              (branches.map Prod.fst)).charge 1).val = true ↔ _) ∧
      (buildSizeTree G blocked S.n r none).steps + ((findCentroid m szTree).steps +
        (brRes.steps + (if brRes.val.1 = true then Timed.tick 1 true else
          (checkBranchPairs yOff (4 * m) (branches.map Prod.snd)).bind fun pairHit =>
            if pairHit = true then Timed.tick 1 true else
              (uncoupledCentroidSearch.recurseBranches ops G depthFuel blocked'
                (branches.map Prod.fst)).charge 1).steps)) ≤ centroidBudget m
    cases ha_hit : brRes.val.1 with
    | true =>
      simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
      exact ⟨hanchor_to_pair ha_hit, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_bind, Timed.steps_bind]
      cases hp_hit : (checkBranchPairs yOff (4 * m) (branches.map Prod.snd)).val with
      | true =>
        simp only [↓reduceIte, Timed.val_tick, Timed.steps_tick, true_iff]
        exact ⟨hpair_to_pair hp_hit, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.steps_charge]
        rw [hbr_fst]
        rcases hrec_spec act (fun _ h => h) with ⟨hr_val, hr_steps⟩
        have hact_len : act.length = branches.length := by rw [← hbr_fst, List.length_map]
        refine ⟨?_, by omega⟩
        rw [hr_val]
        constructor
        · rintro ⟨v, hv, u, hu, w, hw, hne, hcon, hrect⟩
          simp only [act, List.mem_filter, Bool.not_eq_true'] at hv
          have hu' := (subComp_child_prop hT blocked (parent := none) (fun _ h => by cases h)
            ((G.mem_iff c v).mp hv.1) hc_unblocked (by simp) (by simp) hu).1
          have hw' := (subComp_child_prop hT blocked (parent := none) (fun _ h => by cases h)
            ((G.mem_iff c v).mp hv.1) hc_unblocked (by simp) (by simp) hw).1
          exact ⟨u, hC_eq ▸ hu', w, hC_eq ▸ hw', hne, hcon, hrect⟩
        · rintro ⟨u, hu, w, hw, hne, hcon, hrect⟩
          rw [← hC_eq] at hu hw
          rcases subComp_mem_cases hT blocked G hu with rfl | ⟨v₁, hv₁n, hbv₁, _, hu_b1⟩
          · rcases subComp_mem_cases hT blocked G hw with rfl | ⟨v₂, hv₂n, hbv₂, _, hw_b2⟩
            · exact absurd rfl hne
            · have htrue : brRes.val.1 = true :=
                hbr_hit.mpr ⟨v₂, by simp [act, hv₂n, hbv₂], w, hw_b2, hcon, hrect⟩
              rw [ha_hit] at htrue; cases htrue
          · rcases subComp_mem_cases hT blocked G hw with rfl | ⟨v₂, hv₂n, hbv₂, _, hw_b2⟩
            · have hsym_rect := (uncoupledReachRect_contains_symm hT ops u c).mp hrect
              have hcon' : ops.op c u ≠ some .contract := by rwa [ops.op_symm]
              have htrue : brRes.val.1 = true :=
                hbr_hit.mpr ⟨v₁, by simp [act, hv₁n, hbv₁], u, hu_b1, hcon', hsym_rect⟩
              rw [ha_hit] at htrue; cases htrue
            · by_cases hv12 : v₁ = v₂
              · subst hv12
                exact ⟨v₁, by simp [act, hv₁n, hbv₁], u, hu_b1, w, hw_b2, hne, hcon, hrect⟩
              · exfalso
                have hpath_uw := treePath_cross_branch hT blocked ((G.mem_iff c v₁).mp hv₁n)
                  ((G.mem_iff c v₂).mp hv₂n) hv12 hc_unblocked hu_b1 hw_b2
                have hint : (uncoupledReachRect hT ops c u).Intersects
                    (uncoupledReachRect hT ops c w) :=
                  (uncoupledReachRect_intersects_iff hT ops c u w hpath_uw).mp hrect
                have hv₁_map : v₁ ∈ branches.map Prod.fst := by
                  rw [hbr_fst]; simp [act, hv₁n, hbv₁]
                have hv₂_map : v₂ ∈ branches.map Prod.fst := by
                  rw [hbr_fst]; simp [act, hv₂n, hbv₂]
                rcases List.getElem_of_mem hv₁_map with ⟨i, hi, hi_eq⟩
                rcases List.getElem_of_mem hv₂_map with ⟨j, hj, hj_eq⟩
                have hi' : i < branches.length := by simpa using hi
                have hj' : j < branches.length := by simpa using hj
                have hij_ne : i ≠ j := fun h => by subst h; exact hv12 (by rw [← hi_eq, hj_eq])
                have hu_in : uncoupledReachRect hT ops c u ∈ branches[i].2 := by
                  have hfst : branches[i].1 = v₁ := by simpa using hi_eq
                  exact ((hbr_spec branches[i] (List.getElem_mem _)).1 _).mpr
                    ⟨u, hfst ▸ hu_b1, rfl⟩
                have hw_in : uncoupledReachRect hT ops c w ∈ branches[j].2 := by
                  have hfst : branches[j].1 = v₂ := by simpa using hj_eq
                  exact ((hbr_spec branches[j] (List.getElem_mem _)).1 _).mpr
                    ⟨w, hfst ▸ hw_b2, rfl⟩
                have htrue :
                    (checkBranchPairs yOff (4 * m) (branches.map Prod.snd)).val = true := by
                  rw [hcp_val]
                  rcases Nat.lt_or_gt_of_ne hij_ne with hlt | hgt
                  · exact ⟨⟨i, by simpa using hi'⟩, ⟨j, by simpa using hj'⟩, hlt,
                      uncoupledReachRect hT ops c u, by simpa using hu_in,
                      uncoupledReachRect hT ops c w, by simpa using hw_in, hint⟩
                  · exact ⟨⟨j, by simpa using hj'⟩, ⟨i, by simpa using hi'⟩, hgt,
                      uncoupledReachRect hT ops c w, by simpa using hw_in,
                      uncoupledReachRect hT ops c u, by simpa using hu_in,
                      ⟨hint.2.1, hint.1, hint.2.2.2, hint.2.2.1⟩⟩
                rw [hp_hit] at htrue; cases htrue

/-- **Theorem 2, Bullet 3 (`arXiv:2305.01015`, Section 3.1, line 289)**:
on an uncoupled tree shape `S` of `n` modules, `uncoupledTreeAlg` decides `HasCollidingSchedule`
in `O(n log² n)` unit-cost steps. -/
theorem theorem2_uncoupled {S : Shape} (hT : S.IsTree) {ops : OpSystem S}
    (hU : ops.Uncoupled) (G : AdjList S) :
    ((uncoupledTreeAlg ops G).val = true ↔ HasCollidingSchedule ops) ∧
    (uncoupledTreeAlg ops G).steps ≤
      500 * S.n * (Nat.log 2 (S.n + 1) + 5) * (Nat.log 2 S.n + 1) := by
  have huniv : SubComp hT (fun _ => false) S.anchor none = Finset.univ := by
    ext w; rw [mem_subComp_iff]; simp
  have hcard : (SubComp hT (fun _ => false) S.anchor none).card = S.n := by
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  rcases uncoupledCentroidSearch_spec hT ops G S.n (fun _ => false) S.anchor rfl
      (by omega) with ⟨hval, hsteps⟩
  rw [huniv] at hval
  rw [hcard] at hsteps
  refine ⟨?_, hsteps⟩
  unfold uncoupledTreeAlg
  rw [hval, uncoupled_tree_hasColliding_iff hT hU]
  simp

/-- **Theorem 4, Bullet 3 (`arXiv:2305.01015`, Section 3.1, line 337)**:
on an uncoupled tree shape `S` of `n` modules, `uncoupledTreeAlg` decides
`HasDiscreteCollidingSchedule` in `O(n log² n)` unit-cost steps. -/
theorem theorem4_uncoupled {S : Shape} (hT : S.IsTree) {ops : OpSystem S}
    (hU : ops.Uncoupled) (G : AdjList S) :
    ((uncoupledTreeAlg ops G).val = true ↔ HasDiscreteCollidingSchedule ops) ∧
    (uncoupledTreeAlg ops G).steps ≤
      500 * S.n * (Nat.log 2 (S.n + 1) + 5) * (Nat.log 2 S.n + 1) := by
  rcases theorem2_uncoupled hT hU G with ⟨hval, hsteps⟩
  exact ⟨hval.trans (uncoupled_tree_discrete_iff_continuous hT hU).symm, hsteps⟩

end

end Papers.arxiv_2305_01015
