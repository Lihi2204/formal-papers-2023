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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uncoupled Reachable Rectangles and Tree Subcomponents

This module establishes the structural and geometric foundations for the `O(n log² n)` uncoupled
tree algorithm of `arXiv:2305.01015` (Section 3.1):

* `walkDispRect` and `uncoupledReachRect`: exact integer bounding box of reachable positions of `w`
  relative to `v` along a tree path;
* `uncoupled_tree_hasColliding_iff` and `uncoupled_tree_discrete_iff_continuous`: on an uncoupled
  tree, continuous and discrete collision existence coincide and reduce to integer-rectangle
  containment (and equivalently to cross-branch rectangle intersection);
* `SubComp`: unblocked subtrees of a tree shape `S` and their centroid partition properties.
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### Reachable integer rectangles along tree paths -/

/-- Translate an `IntRect` by an integer grid offset `p`. -/
@[expose] def shiftRect (p : GridPos) (r : IntRect) : IntRect :=
  ⟨p.1 + r.xMin, p.1 + r.xMax, p.2 + r.yMin, p.2 + r.yMax⟩

/-- Left boundary of `shiftRect`. -/
@[simp] theorem shiftRect_xMin (p : GridPos) (r : IntRect) : (shiftRect p r).xMin = p.1 + r.xMin :=
  rfl
/-- Right boundary of `shiftRect`. -/
@[simp] theorem shiftRect_xMax (p : GridPos) (r : IntRect) : (shiftRect p r).xMax = p.1 + r.xMax :=
  rfl
/-- Bottom boundary of `shiftRect`. -/
@[simp] theorem shiftRect_yMin (p : GridPos) (r : IntRect) : (shiftRect p r).yMin = p.2 + r.yMin :=
  rfl
/-- Top boundary of `shiftRect`. -/
@[simp] theorem shiftRect_yMax (p : GridPos) (r : IntRect) : (shiftRect p r).yMax = p.2 + r.yMax :=
  rfl

/-- Minkowski sum of two integer rectangles. -/
@[expose] def rectAdd (r₁ r₂ : IntRect) : IntRect :=
  ⟨r₁.xMin + r₂.xMin, r₁.xMax + r₂.xMax, r₁.yMin + r₂.yMin, r₁.yMax + r₂.yMax⟩

/-- Negation `-r` of an integer rectangle. -/
@[expose] def rectNeg (r : IntRect) : IntRect :=
  ⟨-r.xMax, -r.xMin, -r.yMax, -r.yMin⟩

/-- Extend a displacement rectangle by one edge displacement vector `d`. -/
@[expose] def addEdgeRect (d : GridPos) (r : IntRect) : IntRect :=
  ⟨r.xMin + min 0 d.1, r.xMax + max 0 d.1, r.yMin + min 0 d.2, r.yMax + max 0 d.2⟩

/-- Displacement rectangle accumulated along a walk `p` in `S`. -/
@[expose] def walkDispRect {S : Shape} (ops : OpSystem S) :
    ∀ {u v : Fin S.n}, S.adj.Walk u v → IntRect
  | _, _, .nil => ⟨0, 0, 0, 0⟩
  | u, _, .cons (v := w) _ rest => addEdgeRect (ops.edgeDelta u w) (walkDispRect ops rest)

/-- Reachable integer rectangle of node `w` relative to anchor `v` in an uncoupled tree `S`. -/
@[expose] noncomputable def uncoupledReachRect {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (v w : Fin S.n) : IntRect :=
  shiftRect (S.pos w) (walkDispRect ops (S.treePath hT v w))

/-- Formula for `uncoupledReachRect`. -/
theorem uncoupledReachRect_eq {S : Shape} (hT : S.IsTree) (ops : OpSystem S) (v w : Fin S.n) :
    uncoupledReachRect hT ops v w = shiftRect (S.pos w) (walkDispRect ops (S.treePath hT v w)) :=
  rfl

/-- Coordinate bounds on `walkDispRect` along a walk `p`. -/
theorem walkDispRect_bounds {S : Shape} (ops : OpSystem S) {u v : Fin S.n}
    (p : S.adj.Walk u v) :
    (walkDispRect ops p).xMin ≤ 0 ∧ 0 ≤ (walkDispRect ops p).xMax ∧
      (walkDispRect ops p).yMin ≤ 0 ∧ 0 ≤ (walkDispRect ops p).yMax ∧
      -(p.length : ℤ) ≤ (walkDispRect ops p).xMin ∧ (walkDispRect ops p).xMax ≤ p.length ∧
      -(p.length : ℤ) ≤ (walkDispRect ops p).yMin ∧ (walkDispRect ops p).yMax ≤ p.length := by
  induction p with
  | nil => simp [walkDispRect]
  | @cons a b c _ rest ih =>
    have hd := ops.l1Norm_edgeDelta_le_one a b
    rw [l1Norm_eq] at hd
    simp only [walkDispRect, addEdgeRect, SimpleGraph.Walk.length_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Every `walkDispRect` is a valid `IntRect`. -/
theorem walkDispRect_valid {S : Shape} (ops : OpSystem S) {u v : Fin S.n}
    (p : S.adj.Walk u v) : (walkDispRect ops p).Valid := by
  have hb := walkDispRect_bounds ops p
  exact ⟨by omega, by omega⟩

/-- Shifting a valid rectangle preserves validity. -/
theorem shiftRect_valid (p : GridPos) {r : IntRect} (hr : r.Valid) :
    (shiftRect p r).Valid := by
  rw [IntRect.valid_iff]
  simp only [shiftRect]
  exact ⟨by have := hr.1; omega, by have := hr.2; omega⟩

/-- `walkDispRect` is additive under walk concatenation. -/
theorem walkDispRect_append {S : Shape} (ops : OpSystem S) {u v w : Fin S.n}
    (p : S.adj.Walk u v) (q : S.adj.Walk v w) :
    walkDispRect ops (p.append q) = rectAdd (walkDispRect ops p) (walkDispRect ops q) := by
  induction p with
  | nil => simp [walkDispRect, rectAdd]
  | @cons a b c _ rest ih =>
    simp only [SimpleGraph.Walk.cons_append, walkDispRect, ih, addEdgeRect, rectAdd]
    ext <;> dsimp <;> omega

/-- Appending a single edge to a walk extends `walkDispRect` by `addEdgeRect`. -/
theorem walkDispRect_append_edge {S : Shape} (ops : OpSystem S) {a u v : Fin S.n}
    (p : S.adj.Walk a u) (huv : S.adj.Adj u v) :
    walkDispRect ops (p.append (.cons huv .nil)) =
      addEdgeRect (ops.edgeDelta u v) (walkDispRect ops p) := by
  rw [walkDispRect_append]
  simp only [walkDispRect, addEdgeRect, rectAdd]
  ext <;> dsimp <;> omega

/-- Reversing a walk negates its `walkDispRect`. -/
theorem walkDispRect_reverse {S : Shape} (ops : OpSystem S) {u v : Fin S.n}
    (p : S.adj.Walk u v) :
    walkDispRect ops p.reverse = rectNeg (walkDispRect ops p) := by
  induction p with
  | nil => simp [walkDispRect, rectNeg]
  | @cons a b c _ rest ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkDispRect_append, ih]
    have hsym := ops.edgeDelta_symm a b
    simp only [walkDispRect, addEdgeRect, rectAdd, rectNeg, hsym, vecNeg_fst, vecNeg_snd]
    ext <;> dsimp <;> omega

/-- Along any walk `p` in a grid shape, coordinate differences are bounded by `p.length`. -/
theorem walk_pos_diff_le_length {S : Shape} {u v : Fin S.n} (p : S.adj.Walk u v) :
    |(S.pos v).1 - (S.pos u).1| ≤ p.length ∧ |(S.pos v).2 - (S.pos u).2| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab rest ih =>
    have hg := S.adj_grid hab
    rw [abs_le, abs_le] at ih ⊢
    simp only [SimpleGraph.Walk.length_cons]
    rcases gridAdj_cases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- For two nodes in distinct branches of an anchor `c`, `w₁` can reach `w₂` iff their
anchor-relative reachable rectangles intersect. -/
theorem uncoupledReachRect_intersects_iff {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (c w₁ w₂ : Fin S.n)
    (hpath : S.treePath hT w₁ w₂ =
      (S.treePath hT c w₁).reverse.append (S.treePath hT c w₂)) :
    (uncoupledReachRect hT ops w₁ w₂).Contains (S.pos w₁) ↔
      (uncoupledReachRect hT ops c w₁).Intersects (uncoupledReachRect hT ops c w₂) := by
  rw [IntRect.contains_iff, IntRect.intersects_iff]
  unfold uncoupledReachRect
  rw [hpath, walkDispRect_append, walkDispRect_reverse]
  simp only [shiftRect, rectAdd, rectNeg]
  constructor <;> intro h <;> exact ⟨by omega, by omega, by omega, by omega⟩

/-- Containment of `S.pos u` in `uncoupledReachRect hT ops u v` is symmetric in `u, v`. -/
theorem uncoupledReachRect_contains_symm {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (u v : Fin S.n) :
    (uncoupledReachRect hT ops u v).Contains (S.pos u) ↔
      (uncoupledReachRect hT ops v u).Contains (S.pos v) := by
  have hrev : S.treePath hT v u = (S.treePath hT u v).reverse :=
    (S.eq_treePath_of_isPath hT (S.treePath_isPath hT u v).reverse).symm
  rw [IntRect.contains_iff, IntRect.contains_iff]
  unfold uncoupledReachRect
  rw [hrev, walkDispRect_reverse]
  simp only [shiftRect, rectNeg]
  constructor <;> intro h <;> exact ⟨by omega, by omega, by omega, by omega⟩

/-! ### Continuous and discrete collision equivalence on uncoupled trees -/

private theorem walkDisp_in_walkDispRect {S : Shape} (ops : OpSystem S)
    (α : Fin ops.numCouplings → ℝ) (hα : ∀ c, 0 ≤ α c ∧ α c ≤ 1)
    {u v : Fin S.n} (p : S.adj.Walk u v) :
    ((walkDispRect ops p).xMin : ℝ) ≤
        (∑ c : Fin ops.numCouplings, α c * ((ops.walkCouplingDelta c p).1 : ℝ)) ∧
      (∑ c : Fin ops.numCouplings, α c * ((ops.walkCouplingDelta c p).1 : ℝ)) ≤
        ((walkDispRect ops p).xMax : ℝ) ∧
      ((walkDispRect ops p).yMin : ℝ) ≤
        (∑ c : Fin ops.numCouplings, α c * ((ops.walkCouplingDelta c p).2 : ℝ)) ∧
      (∑ c : Fin ops.numCouplings, α c * ((ops.walkCouplingDelta c p).2 : ℝ)) ≤
        ((walkDispRect ops p).yMax : ℝ) := by
  induction p with
  | nil => simp [walkDispRect]
  | @cons a b d hab rest ih =>
    have hstep :
        ((min 0 (ops.edgeDelta a b).1 : ℤ) : ℝ) ≤
          (∑ c : Fin ops.numCouplings, α c * ((ops.couplingEdgeDelta c a b).1 : ℝ)) ∧
        (∑ c : Fin ops.numCouplings, α c * ((ops.couplingEdgeDelta c a b).1 : ℝ)) ≤
          ((max 0 (ops.edgeDelta a b).1 : ℤ) : ℝ) ∧
        ((min 0 (ops.edgeDelta a b).2 : ℤ) : ℝ) ≤
          (∑ c : Fin ops.numCouplings, α c * ((ops.couplingEdgeDelta c a b).2 : ℝ)) ∧
        (∑ c : Fin ops.numCouplings, α c * ((ops.couplingEdgeDelta c a b).2 : ℝ)) ≤
          ((max 0 (ops.edgeDelta a b).2 : ℤ) : ℝ) := by
      cases hc : ops.coupling a b with
      | none =>
        have hop : ops.op a b = none := by
          cases h : ops.op a b with
          | none => rfl
          | some k =>
            have h1 := (ops.coupling_isSome_iff a b).mpr (by simp [h])
            simp [hc] at h1
        simp [OpSystem.couplingEdgeDelta_eq, hc, OpSystem.edgeDelta_of_none hop]
      | some c₀ =>
        have hx : (∑ c : Fin ops.numCouplings, α c * ((ops.couplingEdgeDelta c a b).1 : ℝ)) =
            α c₀ * ((ops.edgeDelta a b).1 : ℝ) := by
          rw [Finset.sum_eq_single c₀]
          · simp [OpSystem.couplingEdgeDelta_of_eq hc]
          · intro c _ hne
            simp [OpSystem.couplingEdgeDelta_eq, hc, hne.symm]
          · intro h; exact absurd (Finset.mem_univ c₀) h
        have hy : (∑ c : Fin ops.numCouplings, α c * ((ops.couplingEdgeDelta c a b).2 : ℝ)) =
            α c₀ * ((ops.edgeDelta a b).2 : ℝ) := by
          rw [Finset.sum_eq_single c₀]
          · simp [OpSystem.couplingEdgeDelta_of_eq hc]
          · intro c _ hne
            simp [OpSystem.couplingEdgeDelta_eq, hc, hne.symm]
          · intro h; exact absurd (Finset.mem_univ c₀) h
        rw [hx, hy]
        have h0 := (hα c₀).1
        have h1 := (hα c₀).2
        push_cast
        refine ⟨?_, ?_, ?_, ?_⟩
        · by_cases hpos : (0 : ℝ) ≤ ((ops.edgeDelta a b).1 : ℝ)
          · rw [min_eq_left hpos]; nlinarith
          · rw [min_eq_right (le_of_not_ge hpos)]; nlinarith
        · by_cases hpos : (0 : ℝ) ≤ ((ops.edgeDelta a b).1 : ℝ)
          · rw [max_eq_right hpos]; nlinarith
          · rw [max_eq_left (le_of_not_ge hpos)]; nlinarith
        · by_cases hpos : (0 : ℝ) ≤ ((ops.edgeDelta a b).2 : ℝ)
          · rw [min_eq_left hpos]; nlinarith
          · rw [min_eq_right (le_of_not_ge hpos)]; nlinarith
        · by_cases hpos : (0 : ℝ) ≤ ((ops.edgeDelta a b).2 : ℝ)
          · rw [max_eq_right hpos]; nlinarith
          · rw [max_eq_left (le_of_not_ge hpos)]; nlinarith
    have hsumx :
        (∑ c : Fin ops.numCouplings,
          α c * ((ops.walkCouplingDelta c (.cons hab rest)).1 : ℝ)) =
        (∑ c : Fin ops.numCouplings, α c * ((ops.couplingEdgeDelta c a b).1 : ℝ)) +
        (∑ c : Fin ops.numCouplings, α c * ((ops.walkCouplingDelta c rest).1 : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [OpSystem.walkCouplingDelta_cons, vecAdd_fst, Int.cast_add]; ring
    have hsumy :
        (∑ c : Fin ops.numCouplings,
          α c * ((ops.walkCouplingDelta c (.cons hab rest)).2 : ℝ)) =
        (∑ c : Fin ops.numCouplings, α c * ((ops.couplingEdgeDelta c a b).2 : ℝ)) +
        (∑ c : Fin ops.numCouplings, α c * ((ops.walkCouplingDelta c rest).2 : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [OpSystem.walkCouplingDelta_cons, vecAdd_snd, Int.cast_add]; ring
    rw [hsumx, hsumy]
    simp only [walkDispRect, addEdgeRect, Int.cast_add]
    exact ⟨by linarith [hstep.1, ih.1], by linarith [hstep.2.1, ih.2.1],
      by linarith [hstep.2.2.1, ih.2.2.1], by linarith [hstep.2.2.2, ih.2.2.2]⟩

private theorem walkCouplingDelta_eq_zero_of_not_mem_support {S : Shape} {ops : OpSystem S}
    (hU : ops.Uncoupled) {a b : Fin S.n} {c₀ : Fin ops.numCouplings}
    (hc₀ : ops.coupling a b = some c₀) {u v : Fin S.n} (p : S.adj.Walk u v)
    (ha : a ∉ p.support) :
    ops.walkCouplingDelta c₀ p = (0, 0) := by
  induction p with
  | nil => rfl
  | @cons x y z _ rest ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at ha
    have hne : ops.coupling x y ≠ some c₀ := by
      intro hxy
      rcases hU a b x y c₀ hc₀ hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha.1 rfl
      · exact ha.2 (SimpleGraph.Walk.start_mem_support rest)
    have h0 : ops.couplingEdgeDelta c₀ x y = (0, 0) := OpSystem.couplingEdgeDelta_of_ne hne
    simp [h0, ih ha.2]

private theorem uncoupled_walkDispRect_realize {S : Shape} {ops : OpSystem S}
    (hU : ops.Uncoupled) {u v : Fin S.n} {p : S.adj.Walk u v} (hp : p.IsPath)
    (x y : ℤ) (hxy : (walkDispRect ops p).Contains (x, y)) :
    ∃ f : Fin ops.numCouplings → Bool,
      (∀ c, ops.walkCouplingDelta c p = (0, 0) → f c = false) ∧
      (∑ c : Fin ops.numCouplings,
        (if f c then (1 : ℤ) else 0) * (ops.walkCouplingDelta c p).1) = x ∧
      (∑ c : Fin ops.numCouplings,
        (if f c then (1 : ℤ) else 0) * (ops.walkCouplingDelta c p).2) = y := by
  induction p generalizing x y with
  | nil =>
    rw [IntRect.contains_iff] at hxy
    simp only [walkDispRect] at hxy
    refine ⟨fun _ => false, fun _ _ => rfl, ?_, ?_⟩ <;> simp <;> omega
  | @cons a b d hab rest ih =>
    have hnd := hp.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hrest : rest.IsPath := SimpleGraph.Walk.IsPath.of_cons hp
    set r' := walkDispRect ops rest
    have hr'v := walkDispRect_valid ops rest
    cases hc : ops.coupling a b with
    | none =>
      have hop : ops.op a b = none := by
        cases h : ops.op a b with
        | none => rfl
        | some k =>
          have h1 := (ops.coupling_isSome_iff a b).mpr (by simp [h])
          simp [hc] at h1
      have hed : ops.edgeDelta a b = (0, 0) := OpSystem.edgeDelta_of_none hop
      have hcd : ∀ c, ops.walkCouplingDelta c (.cons hab rest) = ops.walkCouplingDelta c rest :=
        fun c => by simp [OpSystem.couplingEdgeDelta_eq, hc]
      have hxy' : r'.Contains (x, y) := by
        rw [IntRect.contains_iff] at hxy ⊢
        simp only [walkDispRect, addEdgeRect, hed] at hxy
        dsimp only [r']
        exact ⟨by omega, by omega, by omega, by omega⟩
      rcases ih hrest x y hxy' with ⟨f, hsupp, hsx, hsy⟩
      exact ⟨f, fun c h0 => hsupp c (by rwa [← hcd c]), by simpa [hcd] using hsx,
        by simpa [hcd] using hsy⟩
    | some c₀ =>
      have hrest0 : ops.walkCouplingDelta c₀ rest = (0, 0) :=
        walkCouplingDelta_eq_zero_of_not_mem_support hU hc rest hnd.1
      have hcd_eq : ops.walkCouplingDelta c₀ (.cons hab rest) = ops.edgeDelta a b := by
        simp [OpSystem.couplingEdgeDelta_of_eq hc, hrest0]
      have hcd_ne : ∀ c, c ≠ c₀ →
          ops.walkCouplingDelta c (.cons hab rest) = ops.walkCouplingDelta c rest := by
        intro c hne
        simp [OpSystem.couplingEdgeDelta_eq, hc, hne.symm]
      have hstep_pick : ∀ (b₀ : Bool) (x' y' : ℤ),
          (walkDispRect ops rest).xMin ≤ x' ∧ x' ≤ (walkDispRect ops rest).xMax ∧
            (walkDispRect ops rest).yMin ≤ y' ∧ y' ≤ (walkDispRect ops rest).yMax →
          x = x' + (if b₀ then (ops.edgeDelta a b).1 else 0) →
          y = y' + (if b₀ then (ops.edgeDelta a b).2 else 0) →
          ∃ f : Fin ops.numCouplings → Bool,
            (∀ c, ops.walkCouplingDelta c (.cons hab rest) = (0, 0) → f c = false) ∧
            (∑ c : Fin ops.numCouplings,
              (if f c then (1 : ℤ) else 0) *
                (ops.walkCouplingDelta c (.cons hab rest)).1) = x ∧
            (∑ c : Fin ops.numCouplings,
              (if f c then (1 : ℤ) else 0) *
                (ops.walkCouplingDelta c (.cons hab rest)).2) = y := by
        intro b₀ x' y' hxy' hx hy
        rcases ih hrest x' y' hxy' with ⟨f', hsupp', hsx', hsy'⟩
        let f : Fin ops.numCouplings → Bool :=
          fun c => if c = c₀ then (if ops.edgeDelta a b = (0, 0) then false else b₀) else f' c
        refine ⟨f, ?_, ?_, ?_⟩
        · intro c hc0
          by_cases hcc : c = c₀
          · subst hcc; rw [hcd_eq] at hc0; simp [f, hc0]
          · simp only [f, hcc, ↓reduceIte]
            exact hsupp' c (by rwa [← hcd_ne c hcc])
        · have h1 : (∑ c : Fin ops.numCouplings,
              (if f c then (1 : ℤ) else 0) *
                (ops.walkCouplingDelta c (.cons hab rest)).1) -
              (∑ c : Fin ops.numCouplings,
                (if f' c then (1 : ℤ) else 0) * (ops.walkCouplingDelta c rest).1) =
              (if b₀ then (ops.edgeDelta a b).1 else 0) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c₀]
            · rw [hcd_eq, hrest0]
              by_cases hed0 : ops.edgeDelta a b = (0, 0)
              · simp [f, hed0]
              · cases b₀ <;> simp [f, hed0]
            · intro c _ hne; simp [f, hne, hcd_ne c hne]
            · intro h; exact absurd (Finset.mem_univ c₀) h
          omega
        · have h2 : (∑ c : Fin ops.numCouplings,
              (if f c then (1 : ℤ) else 0) *
                (ops.walkCouplingDelta c (.cons hab rest)).2) -
              (∑ c : Fin ops.numCouplings,
                (if f' c then (1 : ℤ) else 0) * (ops.walkCouplingDelta c rest).2) =
              (if b₀ then (ops.edgeDelta a b).2 else 0) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c₀]
            · rw [hcd_eq, hrest0]
              by_cases hed0 : ops.edgeDelta a b = (0, 0)
              · simp [f, hed0]
              · cases b₀ <;> simp [f, hed0]
            · intro c _ hne; simp [f, hne, hcd_ne c hne]
            · intro h; exact absurd (Finset.mem_univ c₀) h
          omega
      have hl1 := ops.l1Norm_edgeDelta_le_one a b
      rw [l1Norm_eq] at hl1
      rw [IntRect.contains_iff] at hxy
      simp only [walkDispRect, addEdgeRect] at hxy
      rcases hr'v with ⟨hrx, hry⟩
      have hd_cases :
          ops.edgeDelta a b = (0, 0) ∨ ops.edgeDelta a b = (1, 0) ∨
          ops.edgeDelta a b = (-1, 0) ∨ ops.edgeDelta a b = (0, 1) ∨
          ops.edgeDelta a b = (0, -1) := by
        rcases h : ops.edgeDelta a b with ⟨dx, dy⟩
        rw [h] at hl1
        have : (dx = 0 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 0) ∨ (dx = -1 ∧ dy = 0) ∨
            (dx = 0 ∧ dy = 1) ∨ (dx = 0 ∧ dy = -1) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      rcases hd_cases with hd | hd | hd | hd | hd <;> (rw [hd] at hxy; dsimp only at hxy)
      · exact hstep_pick false x y ⟨by omega, by omega, by omega, by omega⟩ (by simp) (by simp)
      · by_cases hx : x ≤ (walkDispRect ops rest).xMax
        · exact hstep_pick false x y ⟨by omega, hx, by omega, by omega⟩ (by simp) (by simp)
        · exact hstep_pick true (x - 1) y ⟨by omega, by omega, by omega, by omega⟩
            (by rw [hd]; simp) (by rw [hd]; simp)
      · by_cases hx : (walkDispRect ops rest).xMin ≤ x
        · exact hstep_pick false x y ⟨hx, by omega, by omega, by omega⟩ (by simp) (by simp)
        · exact hstep_pick true (x + 1) y ⟨by omega, by omega, by omega, by omega⟩
            (by rw [hd]; simp) (by rw [hd]; simp)
      · by_cases hy : y ≤ (walkDispRect ops rest).yMax
        · exact hstep_pick false x y ⟨by omega, by omega, by omega, hy⟩ (by simp) (by simp)
        · exact hstep_pick true x (y - 1) ⟨by omega, by omega, by omega, by omega⟩
            (by rw [hd]; simp) (by rw [hd]; simp)
      · by_cases hy : (walkDispRect ops rest).yMin ≤ y
        · exact hstep_pick false x y ⟨by omega, by omega, hy, by omega⟩ (by simp) (by simp)
        · exact hstep_pick true x (y + 1) ⟨by omega, by omega, by omega, by omega⟩
            (by rw [hd]; simp) (by rw [hd]; simp)

private def discreteScheduleOfBool {k : ℕ} (f : Fin k → Bool) : DiscreteSchedule k :=
  ⟨fun c => if f c then -(c.1 : ℤ) - 1 else (c.1 : ℤ) + 1, by
    intro a b hab
    cases ha : f a <;> cases hb : f b <;>
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hab
    · exact Fin.ext (by omega)
    · omega
    · omega
    · exact Fin.ext (by omega)⟩

private theorem progress_discreteScheduleOfBool {k : ℕ} (f : Fin k → Bool) (c : Fin k) :
    progress ((discreteScheduleOfBool f).toContinuous c) 0 = if f c then 1 else 0 := by
  rw [DiscreteSchedule.toContinuous_apply, progress_eq_max]
  unfold discreteScheduleOfBool
  cases hf : f c
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have hle : (0 : ℝ) - ((c.1 : ℝ) + 1) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) c.1]
    rw [min_eq_right (by linarith), max_eq_left hle]
  · simp only [hf, ↓reduceIte, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    have hge : (1 : ℝ) ≤ 0 - (-(c.1 : ℝ) - 1) := by linarith [Nat.cast_nonneg (α := ℝ) c.1]
    rw [min_eq_left hge, max_eq_right (by norm_num)]

/-- Exact integer-rectangle characterization of `HasCollidingSchedule` on an uncoupled tree. -/
theorem uncoupled_tree_hasColliding_iff {S : Shape} (hT : S.IsTree) {ops : OpSystem S}
    (hU : ops.Uncoupled) :
    HasCollidingSchedule ops ↔
      ∃ v w : Fin S.n, v ≠ w ∧ ops.op v w ≠ some .contract ∧
        (uncoupledReachRect hT ops v w).Contains (S.pos v) := by
  rw [tree_hasCollidingSchedule_iff hT ops]
  constructor
  · rintro ⟨v, w, hne, hcon, p, ⟨α, hα, hp1, hp2⟩, hdx, hdy⟩
    have hb := walkDisp_in_walkDispRect ops α hα (S.treePath hT v w)
    rw [abs_lt] at hdx hdy
    simp only [IntRect.contains_iff, uncoupledReachRect, shiftRect]
    refine ⟨v, w, hne, hcon, ?_, ?_, ?_, ?_⟩
    · have hlt : (((S.pos w).1 + (walkDispRect ops (S.treePath hT v w)).xMin : ℤ) : ℝ) <
          (((S.pos v).1 + 1 : ℤ) : ℝ) := by
        push_cast; simp only [treePathVecs_apply] at hp1; linarith [hb.1, hp1, hdx.2]
      have := Int.cast_lt (R := ℝ).mp hlt; omega
    · have hlt : (((S.pos v).1 - 1 : ℤ) : ℝ) <
          (((S.pos w).1 + (walkDispRect ops (S.treePath hT v w)).xMax : ℤ) : ℝ) := by
        push_cast; simp only [treePathVecs_apply] at hp1; linarith [hb.2.1, hp1, hdx.1]
      have := Int.cast_lt (R := ℝ).mp hlt; omega
    · have hlt : (((S.pos w).2 + (walkDispRect ops (S.treePath hT v w)).yMin : ℤ) : ℝ) <
          (((S.pos v).2 + 1 : ℤ) : ℝ) := by
        push_cast; simp only [treePathVecs_apply] at hp2; linarith [hb.2.2.1, hp2, hdy.2]
      have := Int.cast_lt (R := ℝ).mp hlt; omega
    · have hlt : (((S.pos v).2 - 1 : ℤ) : ℝ) <
          (((S.pos w).2 + (walkDispRect ops (S.treePath hT v w)).yMax : ℤ) : ℝ) := by
        push_cast; simp only [treePathVecs_apply] at hp2; linarith [hb.2.2.2, hp2, hdy.1]
      have := Int.cast_lt (R := ℝ).mp hlt; omega
  · rintro ⟨v, w, hne, hcon, hcont⟩
    have hcont' : (walkDispRect ops (S.treePath hT v w)).Contains
        ((S.pos v).1 - (S.pos w).1, (S.pos v).2 - (S.pos w).2) := by
      simp only [IntRect.contains_iff, uncoupledReachRect, shiftRect] at hcont ⊢
      exact ⟨by omega, by omega, by omega, by omega⟩
    rcases uncoupled_walkDispRect_realize hU (S.treePath_isPath hT v w) _ _ hcont' with
      ⟨f, _, hsx, hsy⟩
    let α : Fin ops.numCouplings → ℝ := fun c => if f c then 1 else 0
    have hα : ∀ c, 0 ≤ α c ∧ α c ≤ 1 := fun c => by cases hf : f c <;> simp [α, hf]
    have hsxR : (∑ c : Fin ops.numCouplings, α c * ((treePathVecs hT ops v w c).1 : ℝ)) =
        ((S.pos v).1 : ℝ) - ((S.pos w).1 : ℝ) := by
      have hcast : ((∑ c : Fin ops.numCouplings,
          (if f c then (1 : ℤ) else 0) * (ops.walkCouplingDelta c (S.treePath hT v w)).1 : ℤ) :
          ℝ) = (((S.pos v).1 - (S.pos w).1 : ℤ) : ℝ) := congrArg Int.cast hsx
      rw [Int.cast_sum, Int.cast_sub] at hcast
      rw [← hcast]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Int.cast_mul]; cases hf : f c <;> simp [α, hf]
    have hsyR : (∑ c : Fin ops.numCouplings, α c * ((treePathVecs hT ops v w c).2 : ℝ)) =
        ((S.pos v).2 : ℝ) - ((S.pos w).2 : ℝ) := by
      have hcast : ((∑ c : Fin ops.numCouplings,
          (if f c then (1 : ℤ) else 0) * (ops.walkCouplingDelta c (S.treePath hT v w)).2 : ℤ) :
          ℝ) = (((S.pos v).2 - (S.pos w).2 : ℤ) : ℝ) := congrArg Int.cast hsy
      rw [Int.cast_sum, Int.cast_sub] at hcast
      rw [← hcast]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Int.cast_mul]; cases hf : f c <;> simp [α, hf]
    refine ⟨v, w, hne, hcon, (((S.pos v).1 : ℝ), ((S.pos v).2 : ℝ)),
      ⟨α, hα, by linarith, by linarith⟩, by norm_num, by norm_num⟩

/-- On an uncoupled tree, `HasDiscreteCollidingSchedule` is equivalent to `HasCollidingSchedule`
(`arXiv:2305.01015`, line 341). -/
theorem uncoupled_tree_discrete_iff_continuous {S : Shape} (hT : S.IsTree) {ops : OpSystem S}
    (hU : ops.Uncoupled) :
    HasDiscreteCollidingSchedule ops ↔ HasCollidingSchedule ops := by
  constructor
  · rintro ⟨d, t, hcol⟩
    exact ⟨d.toContinuous, t, hcol⟩
  · intro hcont
    rcases (uncoupled_tree_hasColliding_iff hT hU).mp hcont with ⟨v, w, hne, hcon, hrect⟩
    have hrect' : (walkDispRect ops (S.treePath hT v w)).Contains
        ((S.pos v).1 - (S.pos w).1, (S.pos v).2 - (S.pos w).2) := by
      simp only [IntRect.contains_iff, uncoupledReachRect, shiftRect] at hrect ⊢
      exact ⟨by omega, by omega, by omega, by omega⟩
    rcases uncoupled_walkDispRect_realize hU (S.treePath_isPath hT v w) _ _ hrect' with
      ⟨f, _, hsx, hsy⟩
    let d := discreteScheduleOfBool f
    have hnc := not_hasCycleCollisionAt_tree hT ops d.toContinuous 0
    have hsub := nodePosAt_sub_eq ops d.toContinuous 0 hnc S.anchor v w (S.treePath hT v w)
    have hdisp1 : (walkDisp ops d.toContinuous 0 (S.treePath hT v w)).1 =
        ((S.pos v).1 : ℝ) - ((S.pos w).1 : ℝ) := by
      rw [walkDisp_fst]
      have hcast : ((∑ c : Fin ops.numCouplings,
          (if f c then (1 : ℤ) else 0) * (ops.walkCouplingDelta c (S.treePath hT v w)).1 : ℤ) :
          ℝ) = (((S.pos v).1 - (S.pos w).1 : ℤ) : ℝ) := congrArg Int.cast hsx
      rw [Int.cast_sum, Int.cast_sub] at hcast
      rw [← hcast]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [progress_discreteScheduleOfBool, Int.cast_mul]
      cases f c <;> simp
    have hdisp2 : (walkDisp ops d.toContinuous 0 (S.treePath hT v w)).2 =
        ((S.pos v).2 : ℝ) - ((S.pos w).2 : ℝ) := by
      rw [walkDisp_snd]
      have hcast : ((∑ c : Fin ops.numCouplings,
          (if f c then (1 : ℤ) else 0) * (ops.walkCouplingDelta c (S.treePath hT v w)).2 : ℤ) :
          ℝ) = (((S.pos v).2 - (S.pos w).2 : ℤ) : ℝ) := congrArg Int.cast hsy
      rw [Int.cast_sum, Int.cast_sub] at hcast
      rw [← hcast]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [progress_discreteScheduleOfBool, Int.cast_mul]
      cases f c <;> simp
    refine ⟨d, 0, Or.inr ⟨.orig v, .orig w, fun h => hne (Entity.orig.inj h), hcon, ?_⟩⟩
    rw [entityBox_orig, entityBox_orig, Box.unitSquare_overlaps_iff]
    rw [hdisp1, hdisp2] at hsub
    push_cast at hsub
    constructor
    · have : (nodePosAt ops d.toContinuous 0 S.anchor v).1 -
          (nodePosAt ops d.toContinuous 0 S.anchor w).1 = 0 := by linarith [hsub.1]
      rw [this]; norm_num
    · have : (nodePosAt ops d.toContinuous 0 S.anchor v).2 -
          (nodePosAt ops d.toContinuous 0 S.anchor w).2 = 0 := by linarith [hsub.2]
      rw [this]; norm_num

/-! ### Unblocked subtrees and centroid partition -/

/-- The unblocked subtree rooted at `u` avoiding `parent` (if any) in a tree shape `S`. -/
noncomputable def SubComp {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    (u : Fin S.n) (parent : Option (Fin S.n)) : Finset (Fin S.n) :=
  Finset.univ.filter fun w =>
    ∀ x ∈ (S.treePath hT u w).support, blocked x = false ∧ parent ≠ some x

/-- Predicate asserting that an optional parent vertex is adjacent to `u` in `S`. -/
@[expose] def ParentAdj (S : Shape) (u : Fin S.n) (parent : Option (Fin S.n)) : Prop :=
  ∀ p₀, parent = some p₀ → S.adj.Adj p₀ u

/-- Membership characterization of `SubComp`. -/
theorem mem_subComp_iff {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    (u : Fin S.n) (parent : Option (Fin S.n)) (w : Fin S.n) :
    w ∈ SubComp hT blocked u parent ↔
      ∀ x ∈ (S.treePath hT u w).support, blocked x = false ∧ parent ≠ some x := by
  simp [SubComp]

/-- Any unblocked vertex distinct from `parent` belongs to its own `SubComp`. -/
theorem self_mem_subComp {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    {u : Fin S.n} {parent : Option (Fin S.n)}
    (hu : blocked u = false) (hp : parent ≠ some u) :
    u ∈ SubComp hT blocked u parent := by
  rw [mem_subComp_iff]
  have hnil : S.treePath hT u u = .nil :=
    (S.eq_treePath_of_isPath hT SimpleGraph.Walk.IsPath.nil).symm
  rw [hnil]
  simp [hu, hp]

/-- Removing an edge `(u, v)` splits every tree vertex into the `u`-side or the `v`-side. -/
theorem treePath_edge_dichotomy {S : Shape} (hT : S.IsTree) {u v : Fin S.n}
    (huv : S.adj.Adj u v) (w : Fin S.n) :
    (v ∉ (S.treePath hT u w).support ∧
      S.treePath hT v w = .cons huv.symm (S.treePath hT u w)) ∨
    (u ∉ (S.treePath hT v w).support ∧
      S.treePath hT u w = .cons huv (S.treePath hT v w)) := by
  by_cases hv : v ∈ (S.treePath hT u w).support
  · right
    have hp := S.treePath_isPath hT u w
    let q := (S.treePath hT u w).dropUntil v hv
    have hq_path : q.IsPath := hp.dropUntil hv
    have hq_eq : q = S.treePath hT v w := S.eq_treePath_of_isPath hT hq_path
    have hsplit : ((S.treePath hT u w).takeUntil v hv).append q = S.treePath hT u w :=
      SimpleGraph.Walk.take_spec (S.treePath hT u w) hv
    have hu_not_q : u ∉ q.support := by
      have hnd := hp.support_nodup
      cases htk : (S.treePath hT u w).takeUntil v hv with
      | nil => exact absurd rfl huv.ne
      | @cons _ b _ hab rest =>
        rw [← hsplit, htk, SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons,
          List.nodup_cons] at hnd
        intro huq
        have hmem_tail : u ∈ q.support.tail := by
          clear hq_path hq_eq hsplit hnd htk
          revert huq
          cases q with
          | nil =>
            intro huq
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at huq
            exact absurd huq huv.ne
          | cons _ rest' =>
            intro huq
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons] at huq ⊢
            exact huq.resolve_left huv.ne
        exact hnd.1 (by
          rw [SimpleGraph.Walk.support_append]
          exact List.mem_append_right _ hmem_tail)
    rw [hq_eq] at hu_not_q
    have hcons_path : (SimpleGraph.Walk.cons huv (S.treePath hT v w)).IsPath :=
      SimpleGraph.Walk.IsPath.cons (S.treePath_isPath hT v w) hu_not_q
    exact ⟨hu_not_q, (S.eq_treePath_of_isPath hT hcons_path).symm⟩
  · left
    have hcons_path : (SimpleGraph.Walk.cons huv.symm (S.treePath hT u w)).IsPath :=
      SimpleGraph.Walk.IsPath.cons (S.treePath_isPath hT u w) hv
    exact ⟨hv, (S.eq_treePath_of_isPath hT hcons_path).symm⟩

/-- Every vertex in a child `SubComp` belongs to the parent `SubComp` and routes through the edge
`(u, v)`. -/
theorem subComp_child_prop {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    {u v : Fin S.n} {parent : Option (Fin S.n)} (hpadj : ParentAdj S u parent)
    (huv : S.adj.Adj u v) (hu : blocked u = false) (hp : parent ≠ some u)
    (hpv : parent ≠ some v) {w : Fin S.n} (hw : w ∈ SubComp hT blocked v (some u)) :
    w ∈ SubComp hT blocked u parent ∧
      S.treePath hT u w = .cons huv (S.treePath hT v w) ∧ w ≠ u := by
  rw [mem_subComp_iff] at hw
  have hu_not : u ∉ (S.treePath hT v w).support := fun hm => (hw u hm).2 rfl
  have hcons : S.treePath hT u w = .cons huv (S.treePath hT v w) :=
    (S.eq_treePath_of_isPath hT
      (SimpleGraph.Walk.IsPath.cons (S.treePath_isPath hT v w) hu_not)).symm
  have hne : w ≠ u := fun h => hu_not (h ▸ SimpleGraph.Walk.end_mem_support _)
  refine ⟨(mem_subComp_iff hT blocked u parent w).mpr ?_, hcons, hne⟩
  intro x hx
  rw [hcons, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact ⟨hu, hp⟩
  · refine ⟨(hw x hx).1, ?_⟩
    intro hpx
    have hxu : S.adj.Adj x u := hpadj x hpx
    let q := (S.treePath hT v w).takeUntil x hx
    have hq_path : q.IsPath := (S.treePath_isPath hT v w).takeUntil hx
    have hu_not_q : u ∉ q.support := fun hm =>
      hu_not (SimpleGraph.Walk.support_takeUntil_subset_support _ hx hm)
    have h1 : SimpleGraph.Walk.cons huv q = S.treePath hT u x :=
      S.eq_treePath_of_isPath hT (SimpleGraph.Walk.IsPath.cons hq_path hu_not_q)
    have h2 : SimpleGraph.Walk.cons hxu.symm .nil = S.treePath hT u x :=
      S.eq_treePath_of_isPath hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
        (by simp [hxu.ne.symm]))
    have h3 : (SimpleGraph.Walk.cons huv q).support =
        (SimpleGraph.Walk.cons hxu.symm .nil).support := by
      rw [h1, ← h2]
    cases hq' : q with
    | nil => exact hpv hpx
    | cons _ rest' =>
      rw [hq'] at h3
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.cons.injEq] at h3
      exact SimpleGraph.Walk.support_ne_nil rest' h3.2.2

/-- Distinct child subcomponents of a vertex `u` are disjoint. -/
theorem subComp_children_disjoint {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    {u v₁ v₂ : Fin S.n} (h₁ : S.adj.Adj u v₁) (h₂ : S.adj.Adj u v₂) (hne : v₁ ≠ v₂) :
    Disjoint (SubComp hT blocked v₁ (some u)) (SubComp hT blocked v₂ (some u)) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_subComp_iff] at hw₁ hw₂
  have hu₁ : u ∉ (S.treePath hT v₁ w).support := fun hm => (hw₁ u hm).2 rfl
  have hu₂ : u ∉ (S.treePath hT v₂ w).support := fun hm => (hw₂ u hm).2 rfl
  have hc₁ : SimpleGraph.Walk.cons h₁ (S.treePath hT v₁ w) = S.treePath hT u w :=
    S.eq_treePath_of_isPath hT (SimpleGraph.Walk.IsPath.cons (S.treePath_isPath hT v₁ w) hu₁)
  have hc₂ : SimpleGraph.Walk.cons h₂ (S.treePath hT v₂ w) = S.treePath hT u w :=
    S.eq_treePath_of_isPath hT (SimpleGraph.Walk.IsPath.cons (S.treePath_isPath hT v₂ w) hu₂)
  have hsup : (SimpleGraph.Walk.cons h₁ (S.treePath hT v₁ w)).support =
      (SimpleGraph.Walk.cons h₂ (S.treePath hT v₂ w)).support := by rw [hc₁, hc₂]
  have htail : (S.treePath hT v₁ w).support = (S.treePath hT v₂ w).support := by
    simpa [SimpleGraph.Walk.support_cons] using hsup
  have h1m : (S.treePath hT v₁ w).support.head? = some v₁ := by
    cases S.treePath hT v₁ w <;> rfl
  have h2m : (S.treePath hT v₂ w).support.head? = some v₂ := by
    cases S.treePath hT v₂ w <;> rfl
  rw [htail, h2m] at h1m
  exact hne (Option.some.inj h1m).symm

/-- Every vertex of `SubComp hT blocked u parent` is either `u` or lies in an unblocked non-parent
neighbor's child subcomponent. -/
theorem subComp_mem_cases {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    (G : AdjList S) {u : Fin S.n} {parent : Option (Fin S.n)}
    {w : Fin S.n} (hw : w ∈ SubComp hT blocked u parent) :
    w = u ∨ ∃ v ∈ G.nbrs u, blocked v = false ∧ parent ≠ some v ∧
      w ∈ SubComp hT blocked v (some u) := by
  by_cases hwu : w = u
  · exact Or.inl hwu
  · right
    cases hp : S.treePath hT u w with
    | nil => exact absurd rfl hwu
    | @cons _ v _ huv rest =>
      have hpath := S.treePath_isPath hT u w
      rw [hp] at hpath
      have hnd := hpath.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hrest_eq : rest = S.treePath hT v w :=
        S.eq_treePath_of_isPath hT (SimpleGraph.Walk.IsPath.of_cons hpath)
      rw [mem_subComp_iff, hp] at hw
      have hv_ok := hw v (by simp [SimpleGraph.Walk.start_mem_support])
      refine ⟨v, (G.mem_iff u v).mpr huv, hv_ok.1, hv_ok.2, (mem_subComp_iff ..).mpr ?_⟩
      intro x hx
      rw [← hrest_eq] at hx
      have hx_ok := hw x (by simp [hx])
      exact ⟨hx_ok.1, fun h => hnd.1 ((Option.some.inj h).symm ▸ hx)⟩

/-- Exact cardinality decomposition of `SubComp` into `1` plus the sum of child sizes. -/
theorem subComp_card_eq_one_add_sum {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    (G : AdjList S) {u : Fin S.n} {parent : Option (Fin S.n)} (hpadj : ParentAdj S u parent)
    (hu : blocked u = false) (hp : parent ≠ some u) :
    let act := (G.nbrs u).filter (fun v => !blocked v && parent != some v)
    (SubComp hT blocked u parent).card =
      1 + (act.map (fun v => (SubComp hT blocked v (some u)).card)).sum := by
  intro act
  have hact_nd : act.Nodup := (G.nodup u).filter _
  have hdisj : Set.PairwiseDisjoint (act.toFinset : Set (Fin S.n))
      (fun v => SubComp hT blocked v (some u)) := by
    intro v₁ hv₁ v₂ hv₂ hne
    simp only [Finset.mem_coe, List.mem_toFinset, act, List.mem_filter, Bool.and_eq_true,
      Bool.not_eq_true', bne_iff_ne] at hv₁ hv₂
    exact subComp_children_disjoint hT blocked ((G.mem_iff u v₁).mp hv₁.1)
      ((G.mem_iff u v₂).mp hv₂.1) hne
  have heq : SubComp hT blocked u parent =
      insert u (act.toFinset.biUnion fun v => SubComp hT blocked v (some u)) := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset, act, List.mem_filter,
      Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
    constructor
    · intro hw
      rcases subComp_mem_cases hT blocked G hw with rfl | ⟨v, hvn, hbv, hpv, hvw⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨v, ⟨hvn, hbv, hpv⟩, hvw⟩
    · rintro (rfl | ⟨v, ⟨hvn, _, hpv⟩, hvw⟩)
      · exact self_mem_subComp hT blocked hu hp
      · exact (subComp_child_prop hT blocked hpadj ((G.mem_iff u v).mp hvn) hu hp hpv hvw).1
  have hu_not : u ∉ act.toFinset.biUnion fun v => SubComp hT blocked v (some u) := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, act, List.mem_filter, Bool.and_eq_true,
      Bool.not_eq_true', bne_iff_ne, not_exists, not_and]
    rintro v ⟨hvn, _, hpv⟩ hvu
    exact (subComp_child_prop hT blocked hpadj ((G.mem_iff u v).mp hvn) hu hp hpv hvu).2.2 rfl
  rw [heq, Finset.card_insert_of_notMem hu_not, Finset.card_biUnion hdisj]
  have hsum : ∀ (L : List (Fin S.n)), L.Nodup →
      (∑ v ∈ L.toFinset, (SubComp hT blocked v (some u)).card) =
      (L.map fun v => (SubComp hT blocked v (some u)).card).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
      intro hnd
      simp only [List.nodup_cons] at hnd
      rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]),
        List.map_cons, List.sum_cons, ih hnd.2]
  rw [hsum act hact_nd]
  omega

/-- Re-rooting an unblocked connected component at any member yields the same vertex set. -/
theorem subComp_none_eq_of_mem {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    {r c : Fin S.n} (hc : c ∈ SubComp hT blocked r none) :
    SubComp hT blocked c none = SubComp hT blocked r none := by
  have hsub : ∀ {a b : Fin S.n}, b ∈ SubComp hT blocked a none →
      SubComp hT blocked b none ⊆ SubComp hT blocked a none := by
    intro a b hb w hw
    rw [mem_subComp_iff] at hb hw ⊢
    let p := (S.treePath hT a b).append (S.treePath hT b w)
    have hp_path : p.toPath.1 = S.treePath hT a w := S.eq_treePath_of_isPath hT p.toPath.2
    intro x hx
    rw [← hp_path] at hx
    have hxm : x ∈ p.support := SimpleGraph.Walk.support_toPath_subset_support p hx
    rw [SimpleGraph.Walk.support_append] at hxm
    rcases List.mem_append.mp hxm with hx1 | hx2
    · exact hb x hx1
    · exact hw x (List.mem_of_mem_tail hx2)
  have hr : r ∈ SubComp hT blocked c none := by
    rw [mem_subComp_iff] at hc ⊢
    have hrev : S.treePath hT c r = (S.treePath hT r c).reverse :=
      (S.eq_treePath_of_isPath hT (S.treePath_isPath hT r c).reverse).symm
    intro x hx
    rw [hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    exact hc x hx
  exact Finset.Subset.antisymm (hsub hc) (hsub hr)

/-- Blocking vertex `c` turns `SubComp ... v none` into `SubComp ... v (some c)`. -/
theorem subComp_update_eq_some {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    (c v : Fin S.n) :
    SubComp hT (fun x => if x = c then true else blocked x) v none =
      SubComp hT blocked v (some c) := by
  ext w
  rw [mem_subComp_iff, mem_subComp_iff]
  constructor
  · intro h x hx
    have h1 := (h x hx).1
    by_cases hxc : x = c
    · simp [hxc] at h1
    · simp only [hxc, ↓reduceIte] at h1
      exact ⟨h1, fun hEq => hxc (Option.some.inj hEq).symm⟩
  · intro h x hx
    rcases h x hx with ⟨hb, hne⟩
    have hxc : x ≠ c := fun hEq => hne (congrArg some hEq.symm)
    exact ⟨by simp [hxc, hb], by simp⟩

/-- Removing an unblocked edge `(c, p)` partitions the component into two complementary subtrees. -/
theorem subComp_edge_split {S : Shape} (hT : S.IsTree) (blocked : Fin S.n → Bool)
    {c p : Fin S.n} (hcp : S.adj.Adj c p) (hc : blocked c = false) :
    (SubComp hT blocked c (some p)).card + (SubComp hT blocked p (some c)).card =
      (SubComp hT blocked c none).card := by
  have hdisj : Disjoint (SubComp hT blocked c (some p)) (SubComp hT blocked p (some c)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [mem_subComp_iff] at h1 h2
    rcases treePath_edge_dichotomy hT hcp w with ⟨_, hpq⟩ | ⟨_, hcq⟩
    · exact (h2 c (by rw [hpq]; simp)).2 rfl
    · exact (h1 p (by rw [hcq]; simp [SimpleGraph.Walk.start_mem_support])).2 rfl
  have hunion : SubComp hT blocked c (some p) ∪ SubComp hT blocked p (some c) =
      SubComp hT blocked c none := by
    ext w
    rw [Finset.mem_union, mem_subComp_iff, mem_subComp_iff, mem_subComp_iff]
    constructor
    · rintro (h | h)
      · intro x hx; exact ⟨(h x hx).1, by simp⟩
      · have hc_not : c ∉ (S.treePath hT p w).support := fun hm => (h c hm).2 rfl
        have hcq : S.treePath hT c w = .cons hcp (S.treePath hT p w) :=
          (S.eq_treePath_of_isPath hT
            (SimpleGraph.Walk.IsPath.cons (S.treePath_isPath hT p w) hc_not)).symm
        intro x hx
        rw [hcq, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨hc, by simp⟩
        · exact ⟨(h x hx).1, by simp⟩
    · intro hw
      rcases treePath_edge_dichotomy hT hcp w with ⟨hp_not, _⟩ | ⟨hc_not, hcq⟩
      · left
        intro x hx
        exact ⟨(hw x hx).1, fun h => hp_not ((Option.some.inj h) ▸ hx)⟩
      · right
        intro x hx
        exact ⟨(hw x (by rw [hcq]; simp [hx])).1, fun h => hc_not ((Option.some.inj h) ▸ hx)⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Any tree path inside `SubComp` has length strictly less than the subcomponent's cardinality. -/
theorem treePath_length_lt_subComp_card {S : Shape} (hT : S.IsTree)
    (blocked : Fin S.n → Bool) {u w : Fin S.n} {parent : Option (Fin S.n)}
    (hw : w ∈ SubComp hT blocked u parent) :
    (S.treePath hT u w).length < (SubComp hT blocked u parent).card := by
  have hsub : (S.treePath hT u w).support.toFinset ⊆ SubComp hT blocked u parent := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [mem_subComp_iff] at hw ⊢
    have htk : (S.treePath hT u w).takeUntil x hx = S.treePath hT u x :=
      S.eq_treePath_of_isPath hT ((S.treePath_isPath hT u w).takeUntil hx)
    intro y hy
    rw [← htk] at hy
    exact hw y (SimpleGraph.Walk.support_takeUntil_subset_support _ hx hy)
  have hcard : (S.treePath hT u w).support.length ≤ (SubComp hT blocked u parent).card := by
    rw [← List.toFinset_card_of_nodup (S.treePath_isPath hT u w).support_nodup]
    exact Finset.card_le_card hsub
  rw [SimpleGraph.Walk.length_support] at hcard
  omega

end

end Papers.arxiv_2305_01015
