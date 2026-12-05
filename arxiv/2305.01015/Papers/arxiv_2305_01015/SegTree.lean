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
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Step-Counted Merge Sort, Segment Tree, and Red-Blue Rectangle Intersection

This module provides the `O(m log m)` computational-geometry primitives used in Section 3.1 of
`arXiv:2305.01015` (Theorem 2, Bullet 3 and Theorem 4, Bullet 3):

* `IntRect` / `IntRect.Intersects`: closed integer-endpoint axis-aligned rectangles;
* `mergeSort` / `mergeSort_spec`: step-counted top-down merge sort in `O(m log m)` unit-cost steps;
* `SegTree` (`addInterval`, `subInterval`, `queryAnyPos`): implicit interval-cover segment tree
  over `[0, W]` with exact `Multiset` semantics and `O(log W)` step bounds;
* `redBlueRectIntersect` / `redBlueRectIntersect_spec`: plane-sweep algorithm deciding whether any
  red rectangle intersects any blue rectangle in `O(m (log m + log W))` unit-cost steps.
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### Closed integer-endpoint axis-aligned rectangles -/

/-- A closed axis-aligned rectangle `[xMin, xMax] × [yMin, yMax]` with integer endpoints. -/
@[ext]
structure IntRect where
  /-- Left `x`-coordinate. -/
  xMin : ℤ
  /-- Right `x`-coordinate. -/
  xMax : ℤ
  /-- Bottom `y`-coordinate. -/
  yMin : ℤ
  /-- Top `y`-coordinate. -/
  yMax : ℤ
  deriving DecidableEq

/-- An `IntRect` is valid (nonempty) iff `xMin ≤ xMax` and `yMin ≤ yMax`. -/
@[expose] def IntRect.Valid (r : IntRect) : Prop :=
  r.xMin ≤ r.xMax ∧ r.yMin ≤ r.yMax

/-- Coordinate characterization of `IntRect.Valid`. -/
theorem IntRect.valid_iff (r : IntRect) : r.Valid ↔ r.xMin ≤ r.xMax ∧ r.yMin ≤ r.yMax := Iff.rfl

/-- Two valid integer rectangles intersect iff their `x`- and `y`-intervals both overlap. -/
@[expose] def IntRect.Intersects (r₁ r₂ : IntRect) : Prop :=
  r₁.xMin ≤ r₂.xMax ∧ r₂.xMin ≤ r₁.xMax ∧ r₁.yMin ≤ r₂.yMax ∧ r₂.yMin ≤ r₁.yMax

/-- Coordinate characterization of `IntRect.Intersects`. -/
theorem IntRect.intersects_iff (r₁ r₂ : IntRect) :
    r₁.Intersects r₂ ↔
      r₁.xMin ≤ r₂.xMax ∧ r₂.xMin ≤ r₁.xMax ∧ r₁.yMin ≤ r₂.yMax ∧ r₂.yMin ≤ r₁.yMax := Iff.rfl

/-- A grid point `p` lies in `r` iff its coordinates fall within `[xMin, xMax] × [yMin, yMax]`. -/
@[expose] def IntRect.Contains (r : IntRect) (p : GridPos) : Prop :=
  r.xMin ≤ p.1 ∧ p.1 ≤ r.xMax ∧ r.yMin ≤ p.2 ∧ p.2 ≤ r.yMax

/-- Coordinate characterization of `IntRect.Contains`. -/
theorem IntRect.contains_iff (r : IntRect) (p : GridPos) :
    r.Contains p ↔ r.xMin ≤ p.1 ∧ p.1 ≤ r.xMax ∧ r.yMin ≤ p.2 ∧ p.2 ≤ r.yMax := Iff.rfl

/-- Two valid `IntRect`s intersect iff they share a common integer grid point. -/
theorem IntRect.intersects_iff_exists_point {r₁ r₂ : IntRect} (h₁ : r₁.Valid) (h₂ : r₂.Valid) :
    r₁.Intersects r₂ ↔ ∃ p : GridPos, r₁.Contains p ∧ r₂.Contains p := by
  constructor
  · intro h
    refine ⟨(max r₁.xMin r₂.xMin, max r₁.yMin r₂.yMin), ?_, ?_⟩ <;>
      unfold Contains <;> dsimp only <;>
      refine ⟨?_, ?_, ?_, ?_⟩
    · exact le_max_left _ _
    · exact max_le h₁.1 h.2.1
    · exact le_max_left _ _
    · exact max_le h₁.2 h.2.2.2
    · exact le_max_right _ _
    · exact max_le h.1 h₂.1
    · exact le_max_right _ _
    · exact max_le h.2.2.1 h₂.2
  · rintro ⟨p, h1, h2⟩
    unfold Contains at h1 h2
    exact ⟨by omega, by omega, by omega, by omega⟩

/-! ### Step-counted top-down merge sort (`O(m log m)`) -/

/-- Split a list into two balanced halves by alternating elements in `≤ L.length + 1` steps. -/
@[expose] def splitHalf {α : Type*} : List α → Timed (List α × List α)
  | [] => Timed.tick 1 ([], [])
  | [x] => Timed.tick 1 ([x], [])
  | x :: y :: rest =>
    Timed.charge 2 ((splitHalf rest).map fun p => (x :: p.1, y :: p.2))

private theorem splitHalf_spec {α : Type*} (L : List α) :
    let res := splitHalf L
    (res.val.1 ++ res.val.2).Perm L ∧
    res.val.1.length = (L.length + 1) / 2 ∧
    res.val.2.length = L.length / 2 ∧
    res.steps ≤ L.length + 1 := by
  match L with
  | [] => simp [splitHalf]
  | [x] => simp [splitHalf]
  | x :: y :: rest =>
    have ih := splitHalf_spec rest
    simp only [splitHalf, Timed.val_charge, Timed.val_map, Timed.steps_charge, Timed.steps_map,
      List.length_cons]
    refine ⟨?_, by omega, by omega, by omega⟩
    have h1 : (x :: (splitHalf rest).val.1) ++ (y :: (splitHalf rest).val.2) =
        x :: ((splitHalf rest).val.1 ++ y :: (splitHalf rest).val.2) := rfl
    rw [h1]
    have h2 : ((splitHalf rest).val.1 ++ y :: (splitHalf rest).val.2).Perm
        (y :: ((splitHalf rest).val.1 ++ (splitHalf rest).val.2)) :=
      List.perm_middle
    exact (h2.trans (ih.1.cons y)).cons x

/-- Step-counted merge of two sorted lists under a Boolean comparator `le`. -/
@[expose] def mergeLists {α : Type*} (le : α → α → Bool) :
    List α → List α → Timed (List α)
  | [], ys => Timed.tick 1 ys
  | xs, [] => Timed.tick 1 xs
  | x :: xs, y :: ys =>
    if le x y then
      Timed.charge 1 ((mergeLists le xs (y :: ys)).map (x :: ·))
    else
      Timed.charge 1 ((mergeLists le (x :: xs) ys).map (y :: ·))

private theorem mergeLists_perm {α : Type*} (le : α → α → Bool) (xs ys : List α) :
    (mergeLists le xs ys).val.Perm (xs ++ ys) ∧
      (mergeLists le xs ys).steps ≤ xs.length + ys.length + 1 := by
  match xs, ys with
  | [], ys => simp [mergeLists]
  | x :: xs, [] => simp [mergeLists]
  | x :: xs, y :: ys =>
    unfold mergeLists
    split_ifs
    · have ih := mergeLists_perm le xs (y :: ys)
      simp only [Timed.val_charge, Timed.val_map, Timed.steps_charge, Timed.steps_map,
        List.length_cons] at ih ⊢
      exact ⟨ih.1.cons x, by omega⟩
    · have ih := mergeLists_perm le (x :: xs) ys
      simp only [Timed.val_charge, Timed.val_map, Timed.steps_charge, Timed.steps_map,
        List.length_cons] at ih ⊢
      exact ⟨(ih.1.cons y).trans List.perm_middle.symm, by omega⟩
termination_by xs.length + ys.length

private theorem mergeLists_sorted {α : Type*} (le : α → α → Bool)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    {xs ys : List α} (hxs : xs.Pairwise (fun a b => le a b = true))
    (hys : ys.Pairwise (fun a b => le a b = true)) :
    (mergeLists le xs ys).val.Pairwise (fun a b => le a b = true) := by
  match xs, ys with
  | [], ys => simpa [mergeLists] using hys
  | x :: xs, [] => simpa [mergeLists] using hxs
  | x :: xs, y :: ys =>
    unfold mergeLists
    simp only [List.pairwise_cons] at hxs hys
    cases hxy : le x y with
    | true =>
      simp only [↓reduceIte, Timed.val_charge, Timed.val_map, List.pairwise_cons]
      refine ⟨fun z hz => ?_,
        mergeLists_sorted le htot htrans hxs.2 (List.pairwise_cons.mpr hys)⟩
      have hmem : z ∈ xs ++ (y :: ys) := (mergeLists_perm le xs (y :: ys)).1.subset hz
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with hz' | rfl | hz'
      · exact hxs.1 z hz'
      · exact hxy
      · exact htrans x y z hxy (hys.1 z hz')
    | false =>
      have hyx : le y x = true := (htot x y).resolve_left (by simp [hxy])
      simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge, Timed.val_map,
        List.pairwise_cons]
      refine ⟨fun z hz => ?_,
        mergeLists_sorted le htot htrans (List.pairwise_cons.mpr hxs) hys.2⟩
      have hmem : z ∈ (x :: xs) ++ ys := (mergeLists_perm le (x :: xs) ys).1.subset hz
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with (rfl | hz') | hz'
      · exact hyx
      · exact htrans y x z hyx (hxs.1 z hz')
      · exact hys.1 z hz'
termination_by xs.length + ys.length

/-- Fuel-bounded step-counted top-down merge sort. -/
@[expose] def mergeSortFuel {α : Type*} (le : α → α → Bool) : ℕ → List α → Timed (List α)
  | 0, L => Timed.tick 1 L
  | fuel + 1, L =>
    match L with
    | [] => Timed.tick 1 []
    | [x] => Timed.tick 1 [x]
    | _ :: _ :: _ =>
      (splitHalf L).bind fun p =>
        (mergeSortFuel le fuel p.1).bind fun s1 =>
          (mergeSortFuel le fuel p.2).bind fun s2 =>
            mergeLists le s1 s2

/-- Step-counted `O(m log m)` merge sort on `List α`. -/
@[expose] def mergeSort {α : Type*} (le : α → α → Bool) (L : List α) : Timed (List α) :=
  mergeSortFuel le (Nat.clog 2 L.length) L

private theorem clog_half_lt {m : ℕ} (hm : 2 ≤ m) : Nat.clog 2 ((m + 1) / 2) < Nat.clog 2 m := by
  have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
  have hpow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
  have hhalf : (m + 1) / 2 ≤ 2 ^ (Nat.clog 2 m - 1) := by
    have h2 : 2 * 2 ^ (Nat.clog 2 m - 1) = 2 ^ Nat.clog 2 m := by
      have : Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
    omega
  have hclog : Nat.clog 2 ((m + 1) / 2) ≤ Nat.clog 2 m - 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr hhalf
  omega

private theorem mergeSortFuel_spec {α : Type*} (le : α → α → Bool)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ (fuel : ℕ) (L : List α), Nat.clog 2 L.length ≤ fuel →
      (mergeSortFuel le fuel L).val.Perm L ∧
      (mergeSortFuel le fuel L).val.Pairwise (fun a b => le a b = true) ∧
      (mergeSortFuel le fuel L).steps ≤ 4 * L.length * (Nat.clog 2 L.length + 1) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro L hle
    have hlen : L.length ≤ 1 := by
      have h0 : Nat.clog 2 L.length = 0 := by omega
      have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) L.length
      rw [h0] at h1; simpa using h1
    cases L with
    | nil => simp [mergeSortFuel]
    | cons x rest =>
      cases rest with
      | nil => simp [mergeSortFuel]
      | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro L hle
    cases L with
    | nil => simp [mergeSortFuel]
    | cons x rest =>
      cases rest with
      | nil => simp [mergeSortFuel]
      | cons y rest' =>
        set L' := x :: y :: rest'
        have hL2 : 2 ≤ L'.length := by simp [L']
        have hsp := splitHalf_spec L'
        dsimp only at hsp
        set p := (splitHalf L').val with hp
        have hclog1 : Nat.clog 2 p.1.length < Nat.clog 2 L'.length := by
          rw [hsp.2.1]; exact clog_half_lt hL2
        have hclog2 : Nat.clog 2 p.2.length < Nat.clog 2 L'.length := by
          rw [hsp.2.2.1]
          exact lt_of_le_of_lt (Nat.clog_mono_right 2 (by omega)) (clog_half_lt hL2)
        rcases ih p.1 (by omega) with ⟨hperm1, hsort1, hst1⟩
        rcases ih p.2 (by omega) with ⟨hperm2, hsort2, hst2⟩
        rcases mergeLists_perm le (mergeSortFuel le fuel p.1).val
            (mergeSortFuel le fuel p.2).val with ⟨hmperm, hmst⟩
        have hmsort := mergeLists_sorted le htot htrans hsort1 hsort2
        have hlen1 : (mergeSortFuel le fuel p.1).val.length = p.1.length := hperm1.length_eq
        have hlen2 : (mergeSortFuel le fuel p.2).val.length = p.2.length := hperm2.length_eq
        have hsumlen : p.1.length + p.2.length = L'.length := by omega
        have hc1 : Nat.clog 2 p.1.length + 1 ≤ Nat.clog 2 L'.length := by omega
        have hc2 : Nat.clog 2 p.2.length + 1 ≤ Nat.clog 2 L'.length := by omega
        have hm1 : 4 * p.1.length * (Nat.clog 2 p.1.length + 1) ≤
            4 * p.1.length * Nat.clog 2 L'.length := Nat.mul_le_mul_left _ hc1
        have hm2 : 4 * p.2.length * (Nat.clog 2 p.2.length + 1) ≤
            4 * p.2.length * Nat.clog 2 L'.length := Nat.mul_le_mul_left _ hc2
        have hmsf : mergeSortFuel le (fuel + 1) L' =
            (splitHalf L').bind fun q =>
              (mergeSortFuel le fuel q.1).bind fun s1 =>
                (mergeSortFuel le fuel q.2).bind fun s2 =>
                  mergeLists le s1 s2 := rfl
        rw [hmsf]
        simp only [Timed.val_bind, Timed.steps_bind, ← hp]
        refine ⟨(hmperm.trans (hperm1.append hperm2)).trans hsp.1, hmsort, ?_⟩
        have hst_sp : (splitHalf L').steps ≤ L'.length + 1 := hsp.2.2.2
        nlinarith

/-- Exact specification of `mergeSort`: produces a sorted permutation of `L` in
`≤ 4 * L.length * (Nat.log 2 (L.length + 1) + 2) + 1` unit-cost steps. -/
theorem mergeSort_spec {α : Type*} (le : α → α → Bool)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) (L : List α) :
    (mergeSort le L).val.Perm L ∧
    (mergeSort le L).val.Pairwise (fun a b => le a b = true) ∧
    (mergeSort le L).steps ≤ 4 * L.length * (Nat.log 2 (L.length + 1) + 2) + 1 := by
  unfold mergeSort
  rcases mergeSortFuel_spec le htot htrans (Nat.clog 2 L.length) L le_rfl with ⟨hp, hs, hst⟩
  have hclog_le : Nat.clog 2 L.length ≤ Nat.log 2 (L.length + 1) + 1 := by
    by_cases h0 : L.length = 0
    · simp [h0]
    · have hpow : L.length + 1 < 2 ^ (Nat.log 2 (L.length + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num) (L.length + 1)
      exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by omega)
  refine ⟨hp, hs, ?_⟩
  have hm : 4 * L.length * (Nat.clog 2 L.length + 1) ≤
      4 * L.length * (Nat.log 2 (L.length + 1) + 2) := Nat.mul_le_mul_left _ (by omega)
  omega

/-! ### Implicit interval-cover segment tree over `[0, W]` (`O(log W)` per operation) -/

/-- Implicit binary segment tree node storing full-range active interval count `cover` and
subtree activity bit `hasActive`. -/
inductive SegTree where
  /-- Empty subtree (zero active intervals everywhere). -/
  | empty
  /-- Internal or leaf node with full-range cover count, subtree activity bit, and children. -/
  | node (cover : ℕ) (hasActive : Bool) (l r : SegTree)

/-- Whether a subtree contains any positively covered point. -/
@[expose] def SegTree.isActive : SegTree → Bool
  | .empty => false
  | .node _ ha _ _ => ha

/-- Construct a node with recomputed `hasActive` bit. -/
@[expose] def SegTree.mkNode (cover : ℕ) (l r : SegTree) : SegTree :=
  .node cover (decide (0 < cover) || l.isActive || r.isActive) l r

/-- Add one copy of integer interval `[ql, qr]` into a segment tree of depth `d` over `[lo, hi]`. -/
@[expose] def SegTree.addInterval : ℕ → ℕ → ℕ → ℕ → ℕ → SegTree → Timed SegTree
  | 0, lo, hi, ql, qr, t =>
    if ql ≤ lo ∧ hi ≤ qr then
      match t with
      | .empty => Timed.tick 1 (SegTree.mkNode 1 .empty .empty)
      | .node c _ _ _ => Timed.tick 1 (SegTree.mkNode (c + 1) .empty .empty)
    else
      Timed.tick 1 t
  | d + 1, lo, hi, ql, qr, t =>
    if qr < lo ∨ hi < ql then
      Timed.tick 1 t
    else if ql ≤ lo ∧ hi ≤ qr then
      match t with
      | .empty => Timed.tick 1 (SegTree.mkNode 1 .empty .empty)
      | .node c _ l r => Timed.tick 1 (SegTree.mkNode (c + 1) l r)
    else
      let mid := (lo + hi) / 2
      let (c, l, r) := match t with
        | .empty => (0, .empty, .empty)
        | .node c _ l r => (c, l, r)
      (addInterval d lo mid ql qr l).bind fun l' =>
        Timed.charge 1 ((addInterval d (mid + 1) hi ql qr r).map fun r' =>
          SegTree.mkNode c l' r')

/-- Remove one copy of `[ql, qr]` from a segment tree of depth `d` over `[lo, hi]`. -/
@[expose] def SegTree.subInterval : ℕ → ℕ → ℕ → ℕ → ℕ → SegTree → Timed SegTree
  | 0, lo, hi, ql, qr, t =>
    if ql ≤ lo ∧ hi ≤ qr then
      match t with
      | .empty => Timed.tick 1 .empty
      | .node c _ _ _ => Timed.tick 1 (SegTree.mkNode (c - 1) .empty .empty)
    else
      Timed.tick 1 t
  | d + 1, lo, hi, ql, qr, t =>
    if qr < lo ∨ hi < ql then
      Timed.tick 1 t
    else if ql ≤ lo ∧ hi ≤ qr then
      match t with
      | .empty => Timed.tick 1 .empty
      | .node c _ l r => Timed.tick 1 (SegTree.mkNode (c - 1) l r)
    else
      let mid := (lo + hi) / 2
      match t with
      | .empty => Timed.tick 1 .empty
      | .node c _ l r =>
        (subInterval d lo mid ql qr l).bind fun l' =>
          Timed.charge 1 ((subInterval d (mid + 1) hi ql qr r).map fun r' =>
            SegTree.mkNode c l' r')

/-- Query whether any integer `y ∈ [ql, qr] ∩ [lo, hi]` has positive active cover in `t`. -/
@[expose] def SegTree.queryAnyPos : ℕ → ℕ → ℕ → ℕ → ℕ → SegTree → Timed Bool
  | 0, lo, hi, ql, qr, t =>
    if qr < lo ∨ hi < ql then Timed.tick 1 false
    else Timed.tick 1 t.isActive
  | d + 1, lo, hi, ql, qr, t =>
    if qr < lo ∨ hi < ql then Timed.tick 1 false
    else match t with
      | .empty => Timed.tick 1 false
      | .node c ha l r =>
        if 0 < c then Timed.tick 1 true
        else if !ha then Timed.tick 1 false
        else if ql ≤ lo ∧ hi ≤ qr then Timed.tick 1 ha
        else
          let mid := (lo + hi) / 2
          (queryAnyPos d lo mid ql qr l).bind fun b1 =>
            if b1 then Timed.tick 1 true
            else Timed.charge 1 (queryAnyPos d (mid + 1) hi ql qr r)

/-- Semantic invariant: `t` faithfully encodes the active interval multiset `S` on `[lo, hi]` at
depth `d`. -/
def SegRep : ℕ → ℕ → ℕ → Multiset (ℕ × ℕ) → SegTree → Prop
  | 0, lo, hi, S, .empty =>
    ∀ iv ∈ S, ¬ (iv.1 ≤ lo ∧ hi ≤ iv.2)
  | 0, lo, hi, S, .node c ha _ _ =>
    c = (S.filter (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2)).card ∧
    (ha = true ↔ 0 < c)
  | _ + 1, lo, hi, S, .empty =>
    ∀ iv ∈ S, iv.2 < lo ∨ hi < iv.1
  | d + 1, lo, hi, S, .node c ha l r =>
    let mid := (lo + hi) / 2
    let Sleft := S.filter (fun iv => ¬ (iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ mid ∧ lo ≤ iv.2)
    let Sright := S.filter (fun iv => ¬ (iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ hi ∧ mid + 1 ≤ iv.2)
    c = (S.filter (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2)).card ∧
    SegRep d lo mid Sleft l ∧
    SegRep d (mid + 1) hi Sright r ∧
    (ha = true ↔ (0 < c ∨ l.isActive = true ∨ r.isActive = true))

/-- The empty segment tree represents the empty multiset. -/
theorem segRep_empty (d lo hi : ℕ) : SegRep d lo hi 0 .empty := by
  cases d <;> simp [SegRep]

private theorem segRep_zero_not_isActive :
    ∀ (d lo hi : ℕ) (t : SegTree), SegRep d lo hi 0 t → t.isActive ≠ true := by
  intro d
  induction d with
  | zero =>
    intro lo hi t hrep
    cases t with
    | empty => simp [SegTree.isActive]
    | node c ha l r =>
      rcases hrep with ⟨hc, hha⟩
      simp at hc
      simp [SegTree.isActive, hha, hc]
  | succ d ih =>
    intro lo hi t hrep
    cases t with
    | empty => simp [SegTree.isActive]
    | node c ha l r =>
      rcases hrep with ⟨hc, hrepl, hrepr, hha⟩
      simp only [Multiset.filter_zero, Multiset.card_zero] at hc hrepl hrepr
      have hnl := ih lo ((lo + hi) / 2) l hrepl
      have hnr := ih ((lo + hi) / 2 + 1) hi r hrepr
      intro hact
      simp only [SegTree.isActive] at hact
      rw [hha, hc] at hact
      rcases hact with hlt | hl | hr
      · omega
      · exact hnl hl
      · exact hnr hr

private theorem segRep_isActive_iff :
    ∀ (d lo hi : ℕ) (S : Multiset (ℕ × ℕ)) (t : SegTree),
      lo ≤ hi → hi - lo + 1 ≤ 2 ^ d → SegRep d lo hi S t →
      (t.isActive = true ↔ ∃ y, lo ≤ y ∧ y ≤ hi ∧ ∃ iv ∈ S, iv.1 ≤ y ∧ y ≤ iv.2) := by
  intro d
  induction d with
  | zero =>
    intro lo hi S t hle hpow hrep
    have hEq : lo = hi := by simp at hpow; omega
    subst hEq
    cases t with
    | empty =>
      simp only [SegTree.isActive, Bool.false_eq_true, false_iff]
      rintro ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
      have : y = lo := by omega
      subst this
      exact hrep iv hiv ⟨h1, h2⟩
    | node c ha l r =>
      rcases hrep with ⟨hc, hha⟩
      simp only [SegTree.isActive, hha, hc, Multiset.card_pos_iff_exists_mem,
        Multiset.mem_filter]
      constructor
      · rintro ⟨iv, hiv, h1, h2⟩; exact ⟨lo, le_rfl, le_rfl, iv, hiv, h1, h2⟩
      · rintro ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
        have : y = lo := by omega
        subst this
        exact ⟨iv, hiv, h1, h2⟩
  | succ d ih =>
    intro lo hi S t hle hpow hrep
    cases t with
    | empty =>
      simp only [SegTree.isActive, Bool.false_eq_true, false_iff]
      rintro ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
      rcases hrep iv hiv with h | h <;> omega
    | node c ha l r =>
      set mid := (lo + hi) / 2
      rcases hrep with ⟨hc, hrepl, hrepr, hha⟩
      have hpow_l : mid - lo + 1 ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      have hmid_le : lo ≤ mid := by omega
      have hihl := ih lo mid _ l hmid_le hpow_l hrepl
      simp only [SegTree.isActive, hha]
      by_cases hlt : lo < hi
      · have hpow_r : hi - (mid + 1) + 1 ≤ 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        have hihr := ih (mid + 1) hi _ r (by omega) hpow_r hrepr
        constructor
        · rintro (hcpos | hl | hr)
          · rw [hc, Multiset.card_pos_iff_exists_mem] at hcpos
            rcases hcpos with ⟨iv, hiv⟩
            rw [Multiset.mem_filter] at hiv
            exact ⟨lo, le_rfl, hle, iv, hiv.1, hiv.2.1, le_trans hle hiv.2.2⟩
          · rcases hihl.mp hl with ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
            rw [Multiset.mem_filter] at hiv
            exact ⟨y, hy1, by omega, iv, hiv.1, h1, h2⟩
          · rcases hihr.mp hr with ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
            rw [Multiset.mem_filter] at hiv
            exact ⟨y, by omega, hy2, iv, hiv.1, h1, h2⟩
        · rintro ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
          by_cases hcov : iv.1 ≤ lo ∧ hi ≤ iv.2
          · left
            rw [hc, Multiset.card_pos_iff_exists_mem]
            exact ⟨iv, Multiset.mem_filter.mpr ⟨hiv, hcov⟩⟩
          · by_cases hym : y ≤ mid
            · right; left
              exact hihl.mpr ⟨y, hy1, hym, iv,
                Multiset.mem_filter.mpr ⟨hiv, hcov, by omega, by omega⟩, h1, h2⟩
            · right; right
              exact hihr.mpr ⟨y, by omega, hy2, iv,
                Multiset.mem_filter.mpr ⟨hiv, hcov, by omega, by omega⟩, h1, h2⟩
      · have hEq : lo = hi := by omega
        subst hEq
        have hmid_eq : mid = lo := by omega
        have hSright0 : S.filter
            (fun iv => ¬(iv.1 ≤ lo ∧ lo ≤ iv.2) ∧ iv.1 ≤ lo ∧ mid + 1 ≤ iv.2) = 0 :=
          Multiset.eq_zero_iff_forall_notMem.mpr fun iv hiv => by
            rw [Multiset.mem_filter] at hiv; omega
        have hSleft0 : S.filter
            (fun iv => ¬(iv.1 ≤ lo ∧ lo ≤ iv.2) ∧ iv.1 ≤ mid ∧ lo ≤ iv.2) = 0 :=
          Multiset.eq_zero_iff_forall_notMem.mpr fun iv hiv => by
            rw [Multiset.mem_filter] at hiv; omega
        have hnotl : l.isActive ≠ true := segRep_zero_not_isActive d lo mid l (hSleft0 ▸ hrepl)
        have hnotr : r.isActive ≠ true :=
          segRep_zero_not_isActive d (mid + 1) lo r (hSright0 ▸ hrepr)
        constructor
        · rintro (hcpos | hl | hr)
          · rw [hc, Multiset.card_pos_iff_exists_mem] at hcpos
            rcases hcpos with ⟨iv, hiv⟩; rw [Multiset.mem_filter] at hiv
            exact ⟨lo, le_rfl, le_rfl, iv, hiv.1, hiv.2.1, hiv.2.2⟩
          · exact absurd hl hnotl
          · exact absurd hr hnotr
        · rintro ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
          have hyl : y = lo := by omega
          rw [hyl] at h1 h2
          left; rw [hc, Multiset.card_pos_iff_exists_mem]
          exact ⟨iv, Multiset.mem_filter.mpr ⟨hiv, h1, h2⟩⟩

private theorem segTree_steps_onesided (cost : ℕ → ℕ → ℕ → ℕ → ℕ → SegTree → ℕ)
    (h0 : ∀ lo hi ql qr t, cost 0 lo hi ql qr t ≤ 1)
    (hdisj : ∀ d lo hi ql qr t, qr < lo ∨ hi < ql → cost (d + 1) lo hi ql qr t ≤ 1)
    (hcov : ∀ d lo hi ql qr t, ql ≤ lo ∧ hi ≤ qr → cost (d + 1) lo hi ql qr t ≤ 1)
    (hrec : ∀ d lo hi ql qr t,
      ∃ l r : SegTree, cost (d + 1) lo hi ql qr t ≤
        cost d lo ((lo + hi) / 2) ql qr l + cost d ((lo + hi) / 2 + 1) hi ql qr r + 1) :
    ∀ d lo hi ql qr t, (ql ≤ lo ∨ hi ≤ qr) → cost d lo hi ql qr t ≤ 2 * d + 1 := by
  intro d
  induction d with
  | zero => intro lo hi ql qr t _; exact h0 lo hi ql qr t
  | succ d ih =>
    intro lo hi ql qr t hside
    by_cases hd : qr < lo ∨ hi < ql
    · have := hdisj d lo hi ql qr t hd; omega
    · by_cases hc : ql ≤ lo ∧ hi ≤ qr
      · have := hcov d lo hi ql qr t hc; omega
      · set mid := (lo + hi) / 2 with hmid
        rcases hrec d lo hi ql qr t with ⟨l, r, hstep⟩
        rw [← hmid] at hstep
        rcases hside with hl | hr
        · by_cases hm : qr ≤ mid
          · have hL := ih lo mid ql qr l (Or.inl hl)
            have hR : cost d (mid + 1) hi ql qr r ≤ 1 := by
              cases d with
              | zero => exact h0 _ _ _ _ _
              | succ d' => exact hdisj d' (mid + 1) hi ql qr r (Or.inl (by omega))
            omega
          · have hL : cost d lo mid ql qr l ≤ 1 := by
              cases d with
              | zero => exact h0 _ _ _ _ _
              | succ d' => exact hcov d' lo mid ql qr l ⟨hl, by omega⟩
            have hR := ih (mid + 1) hi ql qr r (Or.inl (by omega))
            omega
        · by_cases hm : mid + 1 ≤ ql
          · have hL : cost d lo mid ql qr l ≤ 1 := by
              cases d with
              | zero => exact h0 _ _ _ _ _
              | succ d' => exact hdisj d' lo mid ql qr l (Or.inr (by omega))
            have hR := ih (mid + 1) hi ql qr r (Or.inr hr)
            omega
          · have hL := ih lo mid ql qr l (Or.inr (by omega))
            have hR : cost d (mid + 1) hi ql qr r ≤ 1 := by
              cases d with
              | zero => exact h0 _ _ _ _ _
              | succ d' => exact hcov d' (mid + 1) hi ql qr r ⟨by omega, hr⟩
            omega

private theorem segTree_steps_general (cost : ℕ → ℕ → ℕ → ℕ → ℕ → SegTree → ℕ)
    (h0 : ∀ lo hi ql qr t, cost 0 lo hi ql qr t ≤ 1)
    (hdisj : ∀ d lo hi ql qr t, qr < lo ∨ hi < ql → cost (d + 1) lo hi ql qr t ≤ 1)
    (hcov : ∀ d lo hi ql qr t, ql ≤ lo ∧ hi ≤ qr → cost (d + 1) lo hi ql qr t ≤ 1)
    (hrec : ∀ d lo hi ql qr t,
      ∃ l r : SegTree, cost (d + 1) lo hi ql qr t ≤
        cost d lo ((lo + hi) / 2) ql qr l + cost d ((lo + hi) / 2 + 1) hi ql qr r + 1) :
    ∀ d lo hi ql qr t, cost d lo hi ql qr t ≤ 4 * d + 1 := by
  intro d
  induction d with
  | zero => intro lo hi ql qr t; exact h0 lo hi ql qr t
  | succ d ih =>
    intro lo hi ql qr t
    by_cases hd : qr < lo ∨ hi < ql
    · have := hdisj d lo hi ql qr t hd; omega
    · by_cases hc : ql ≤ lo ∧ hi ≤ qr
      · have := hcov d lo hi ql qr t hc; omega
      · set mid := (lo + hi) / 2 with hmid
        rcases hrec d lo hi ql qr t with ⟨l, r, hstep⟩
        rw [← hmid] at hstep
        by_cases h1 : qr ≤ mid
        · have hL := ih lo mid ql qr l
          have hR : cost d (mid + 1) hi ql qr r ≤ 1 := by
            cases d with
            | zero => exact h0 _ _ _ _ _
            | succ d' => exact hdisj d' (mid + 1) hi ql qr r (Or.inl (by omega))
          omega
        · by_cases h2 : mid + 1 ≤ ql
          · have hL : cost d lo mid ql qr l ≤ 1 := by
              cases d with
              | zero => exact h0 _ _ _ _ _
              | succ d' => exact hdisj d' lo mid ql qr l (Or.inr (by omega))
            have hR := ih (mid + 1) hi ql qr r
            omega
          · have hL := segTree_steps_onesided cost h0 hdisj hcov hrec d lo mid ql qr l
              (Or.inr (by omega))
            have hR := segTree_steps_onesided cost h0 hdisj hcov hrec d (mid + 1) hi ql qr r
              (Or.inl (by omega))
            omega

private theorem multiset_filter_cons_pos (p : ℕ × ℕ → Prop) [DecidablePred p]
    (a : ℕ × ℕ) (S : Multiset (ℕ × ℕ)) (h : p a) :
    (a ::ₘ S).filter p = a ::ₘ S.filter p :=
  Multiset.filter_cons_of_pos S h

private theorem multiset_filter_cons_neg (p : ℕ × ℕ → Prop) [DecidablePred p]
    (a : ℕ × ℕ) (S : Multiset (ℕ × ℕ)) (h : ¬ p a) :
    (a ::ₘ S).filter p = S.filter p :=
  Multiset.filter_cons_of_neg S h

/-- `SegTree.addInterval` preserves `SegRep`, adding one copy of `(ql, qr)`. -/
theorem segRep_addInterval :
    ∀ (d lo hi ql qr : ℕ) (S : Multiset (ℕ × ℕ)) (t : SegTree),
      lo ≤ hi → SegRep d lo hi S t →
      SegRep d lo hi ((ql, qr) ::ₘ S) (SegTree.addInterval d lo hi ql qr t).val := by
  intro d
  induction d with
  | zero =>
    intro lo hi ql qr S t _ hrep
    unfold SegTree.addInterval
    by_cases hc : ql ≤ lo ∧ hi ≤ qr
    · simp only [hc, and_self, ↓reduceIte]
      cases t with
      | empty =>
        simp only [Timed.val_tick, SegTree.mkNode, SegTree.isActive, Bool.or_false,
          decide_eq_true_eq, SegRep]
        have hzero : (S.filter (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
          intro iv hiv; rw [Multiset.mem_filter] at hiv; exact hrep iv hiv.1 hiv.2
        rw [multiset_filter_cons_pos (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) _ _ hc,
          Multiset.card_cons, hzero]
        exact ⟨rfl, by simp⟩
      | node c ha l r =>
        rcases hrep with ⟨hc_eq, _⟩
        simp only [Timed.val_tick, SegTree.mkNode, SegTree.isActive, Bool.or_false,
          decide_eq_true_eq, SegRep]
        rw [multiset_filter_cons_pos (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) _ _ hc,
          Multiset.card_cons, hc_eq]
        exact ⟨rfl, trivial⟩
    · simp only [hc, ↓reduceIte, Timed.val_tick]
      cases t with
      | empty =>
        intro iv hiv
        simp only [Multiset.mem_cons] at hiv
        rcases hiv with rfl | hiv
        · exact hc
        · exact hrep iv hiv
      | node c ha l r =>
        rcases hrep with ⟨hc_eq, hha⟩
        refine ⟨?_, hha⟩
        rw [multiset_filter_cons_neg (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) _ _ hc, hc_eq]
  | succ d ih =>
    intro lo hi ql qr S t hle hrep
    unfold SegTree.addInterval
    by_cases hd : qr < lo ∨ hi < ql
    · simp only [hd, ↓reduceIte, Timed.val_tick]
      have hnc : ¬ (ql ≤ lo ∧ hi ≤ qr) := by rcases hd with h | h <;> omega
      have hnl : ¬ (¬ (ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ (lo + hi) / 2 ∧ lo ≤ qr) := by
        rcases hd with h | h <;> omega
      have hnr : ¬ (¬ (ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ hi ∧ (lo + hi) / 2 + 1 ≤ qr) := by
        rcases hd with h | h <;> omega
      cases t with
      | empty =>
        intro iv hiv
        simp only [Multiset.mem_cons] at hiv
        rcases hiv with rfl | hiv
        · exact hd
        · exact hrep iv hiv
      | node c ha l r =>
        rcases hrep with ⟨hc_eq, hrepl, hrepr, hha⟩
        simp only [SegRep]
        rw [multiset_filter_cons_neg (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) _ _ hnc,
          multiset_filter_cons_neg
            (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ (lo + hi) / 2 ∧ lo ≤ iv.2) _ _ hnl,
          multiset_filter_cons_neg
            (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ hi ∧ (lo + hi) / 2 + 1 ≤ iv.2) _ _ hnr]
        exact ⟨hc_eq, hrepl, hrepr, hha⟩
    · by_cases hc : ql ≤ lo ∧ hi ≤ qr
      · simp only [hd, hc, and_self, ↓reduceIte]
        have hnl : ¬ (¬ (ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ (lo + hi) / 2 ∧ lo ≤ qr) := fun h => h.1 hc
        have hnr : ¬ (¬ (ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ hi ∧ (lo + hi) / 2 + 1 ≤ qr) := fun h => h.1 hc
        cases t with
        | empty =>
          have hS0 : ∀ iv ∈ S, ¬ (iv.1 ≤ lo ∧ hi ≤ iv.2) := fun iv hiv h => by
            rcases hrep iv hiv with h' | h' <;> omega
          have hcard0 : (S.filter (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2)).card = 0 := by
            rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
            intro iv hiv; rw [Multiset.mem_filter] at hiv; exact hS0 iv hiv.1 hiv.2
          have hl0 : S.filter (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧
              iv.1 ≤ (lo + hi) / 2 ∧ lo ≤ iv.2) = 0 :=
            Multiset.eq_zero_iff_forall_notMem.mpr fun iv hiv => by
              rw [Multiset.mem_filter] at hiv; rcases hrep iv hiv.1 with h' | h' <;> omega
          have hr0 : S.filter (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧
              iv.1 ≤ hi ∧ (lo + hi) / 2 + 1 ≤ iv.2) = 0 :=
            Multiset.eq_zero_iff_forall_notMem.mpr fun iv hiv => by
              rw [Multiset.mem_filter] at hiv; rcases hrep iv hiv.1 with h' | h' <;> omega
          simp only [Timed.val_tick, SegTree.mkNode, SegRep]
          rw [multiset_filter_cons_pos (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) _ _ hc,
            Multiset.card_cons, hcard0,
            multiset_filter_cons_neg
              (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ (lo + hi) / 2 ∧ lo ≤ iv.2) _ _ hnl,
            multiset_filter_cons_neg
              (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ hi ∧ (lo + hi) / 2 + 1 ≤ iv.2) _ _ hnr,
            hl0, hr0]
          exact ⟨rfl, segRep_empty d _ _, segRep_empty d _ _, by simp [SegTree.isActive]⟩
        | node c ha l r =>
          rcases hrep with ⟨hc_eq, hrepl, hrepr, _⟩
          simp only [Timed.val_tick, SegTree.mkNode, SegRep]
          rw [multiset_filter_cons_pos (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) _ _ hc,
            Multiset.card_cons, hc_eq,
            multiset_filter_cons_neg
              (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ (lo + hi) / 2 ∧ lo ≤ iv.2) _ _ hnl,
            multiset_filter_cons_neg
              (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ hi ∧ (lo + hi) / 2 + 1 ≤ iv.2) _ _ hnr]
          exact ⟨rfl, hrepl, hrepr, by simp⟩
      · simp only [hd, hc, ↓reduceIte, Timed.val_bind, Timed.val_charge, Timed.val_map]
        have hlt : lo < hi := by omega
        set mid := (lo + hi) / 2
        have hnode : ∀ (c : ℕ) (l r : SegTree),
            c = (S.filter (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2)).card →
            SegRep d lo mid
              (S.filter (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ mid ∧ lo ≤ iv.2)) l →
            SegRep d (mid + 1) hi
              (S.filter (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ hi ∧ mid + 1 ≤ iv.2)) r →
            SegRep (d + 1) lo hi ((ql, qr) ::ₘ S)
              (SegTree.mkNode c (SegTree.addInterval d lo mid ql qr l).val
                (SegTree.addInterval d (mid + 1) hi ql qr r).val) := by
          intro c l r hc_eq hrepl hrepr
          simp only [SegTree.mkNode, SegRep]
          rw [multiset_filter_cons_neg (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) _ _ hc]
          refine ⟨hc_eq, ?_, ?_, by simp [Bool.or_eq_true, decide_eq_true_eq, or_assoc]⟩
          · by_cases hl : ql ≤ mid ∧ lo ≤ qr
            · have hpl : ¬(ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ mid ∧ lo ≤ qr := ⟨hc, hl⟩
              rw [multiset_filter_cons_pos
                (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ mid ∧ lo ≤ iv.2) _ _ hpl]
              exact ih lo mid ql qr _ l (by omega) hrepl
            · have hnl : ¬(¬(ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ mid ∧ lo ≤ qr) := fun h => hl h.2
              rw [multiset_filter_cons_neg
                (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ mid ∧ lo ≤ iv.2) _ _ hnl]
              have hdisj_l : qr < lo ∨ mid < ql := by omega
              have hnoch : (SegTree.addInterval d lo mid ql qr l).val = l := by
                cases d with
                | zero =>
                  have hnc0 : ¬ (ql ≤ lo ∧ mid ≤ qr) := by omega
                  simp [SegTree.addInterval, hnc0]
                | succ d' => simp [SegTree.addInterval, hdisj_l]
              rw [hnoch]; exact hrepl
          · by_cases hr : ql ≤ hi ∧ mid + 1 ≤ qr
            · have hpr : ¬(ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ hi ∧ mid + 1 ≤ qr := ⟨hc, hr⟩
              rw [multiset_filter_cons_pos
                (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ hi ∧ mid + 1 ≤ iv.2) _ _ hpr]
              exact ih (mid + 1) hi ql qr _ r (by omega) hrepr
            · have hnr : ¬(¬(ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ hi ∧ mid + 1 ≤ qr) := fun h => hr h.2
              rw [multiset_filter_cons_neg
                (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ hi ∧ mid + 1 ≤ iv.2) _ _ hnr]
              have hdisj_r : qr < mid + 1 ∨ hi < ql := by omega
              have hnoch : (SegTree.addInterval d (mid + 1) hi ql qr r).val = r := by
                cases d with
                | zero =>
                  have hnc0 : ¬ (ql ≤ mid + 1 ∧ hi ≤ qr) := by omega
                  simp [SegTree.addInterval, hnc0]
                | succ d' =>
                  unfold SegTree.addInterval; simp only [hdisj_r, ↓reduceIte, Timed.val_tick]
              rw [hnoch]; exact hrepr
        cases t with
        | empty =>
          have hcard0 : (S.filter (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2)).card = 0 := by
            rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
            intro iv hiv
            rw [Multiset.mem_filter] at hiv
            rcases hrep iv hiv.1 with h' | h' <;> omega
          have hl0 : S.filter (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧
              iv.1 ≤ mid ∧ lo ≤ iv.2) = 0 :=
            Multiset.eq_zero_iff_forall_notMem.mpr fun iv hiv => by
              rw [Multiset.mem_filter] at hiv; rcases hrep iv hiv.1 with h' | h' <;> omega
          have hr0 : S.filter (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧
              iv.1 ≤ hi ∧ mid + 1 ≤ iv.2) = 0 :=
            Multiset.eq_zero_iff_forall_notMem.mpr fun iv hiv => by
              rw [Multiset.mem_filter] at hiv; rcases hrep iv hiv.1 with h' | h' <;> omega
          exact hnode 0 .empty .empty hcard0.symm (hl0 ▸ segRep_empty d _ _)
            (hr0 ▸ segRep_empty d _ _)
        | node c ha l r =>
          rcases hrep with ⟨hc_eq, hrepl, hrepr, _⟩
          exact hnode c l r hc_eq hrepl hrepr

private theorem multiset_filter_erase_pos (p : ℕ × ℕ → Prop)
    [DecidablePred p] (S : Multiset (ℕ × ℕ)) (a : ℕ × ℕ) (hp : p a) :
    (S.erase a).filter p = (S.filter p).erase a := by
  by_cases ha : a ∈ S
  · rcases Multiset.exists_cons_of_mem ha with ⟨S', rfl⟩
    rw [Multiset.erase_cons_head, Multiset.filter_cons_of_pos _ hp, Multiset.erase_cons_head]
  · rw [Multiset.erase_of_notMem ha, Multiset.erase_of_notMem]; simp [ha]

private theorem multiset_filter_erase_neg (p : ℕ × ℕ → Prop)
    [DecidablePred p] (S : Multiset (ℕ × ℕ)) (a : ℕ × ℕ) (hp : ¬ p a) :
    (S.erase a).filter p = S.filter p := by
  by_cases ha : a ∈ S
  · rcases Multiset.exists_cons_of_mem ha with ⟨S', rfl⟩
    rw [Multiset.erase_cons_head, Multiset.filter_cons_of_neg _ hp]
  · rw [Multiset.erase_of_notMem ha]

/-- `SegTree.subInterval` preserves `SegRep`, erasing one copy of `(ql, qr)`. -/
theorem segRep_subInterval :
    ∀ (d lo hi ql qr : ℕ) (S : Multiset (ℕ × ℕ)) (t : SegTree),
      lo ≤ hi → (ql, qr) ∈ S → SegRep d lo hi S t →
      SegRep d lo hi (S.erase (ql, qr)) (SegTree.subInterval d lo hi ql qr t).val := by
  intro d
  induction d with
  | zero =>
    intro lo hi ql qr S t _ hmem hrep
    unfold SegTree.subInterval
    by_cases hc : ql ≤ lo ∧ hi ≤ qr
    · simp only [hc, and_self, ↓reduceIte]
      cases t with
      | empty => exact absurd hc (hrep (ql, qr) hmem)
      | node c ha l r =>
        rcases hrep with ⟨hc_eq, _⟩
        simp only [Timed.val_tick, SegTree.mkNode, SegTree.isActive, Bool.or_false,
          decide_eq_true_eq, SegRep]
        have hmem_f : (ql, qr) ∈ S.filter (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) :=
          Multiset.mem_filter.mpr ⟨hmem, hc⟩
        rw [multiset_filter_erase_pos (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) _ _ hc,
          Multiset.card_erase_of_mem hmem_f, hc_eq]
        exact ⟨rfl, trivial⟩
    · simp only [hc, ↓reduceIte, Timed.val_tick]
      cases t with
      | empty =>
        intro iv hiv
        exact hrep iv (Multiset.mem_of_mem_erase hiv)
      | node c ha l r =>
        rcases hrep with ⟨hc_eq, hha⟩
        refine ⟨?_, hha⟩
        rw [multiset_filter_erase_neg (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) _ _ hc, hc_eq]
  | succ d ih =>
    intro lo hi ql qr S t hle hmem hrep
    unfold SegTree.subInterval
    by_cases hd : qr < lo ∨ hi < ql
    · simp only [hd, ↓reduceIte, Timed.val_tick]
      have hnc : ¬ (ql ≤ lo ∧ hi ≤ qr) := by rcases hd with h | h <;> omega
      have hnl : ¬ (¬ (ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ (lo + hi) / 2 ∧ lo ≤ qr) := by
        rcases hd with h | h <;> omega
      have hnr : ¬ (¬ (ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ hi ∧ (lo + hi) / 2 + 1 ≤ qr) := by
        rcases hd with h | h <;> omega
      cases t with
      | empty =>
        intro iv hiv; exact hrep iv (Multiset.mem_of_mem_erase hiv)
      | node c ha l r =>
        rcases hrep with ⟨hc_eq, hrepl, hrepr, hha⟩
        simp only [SegRep]
        rw [multiset_filter_erase_neg (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) _ _ hnc,
          multiset_filter_erase_neg
            (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ (lo + hi) / 2 ∧ lo ≤ iv.2) _ _ hnl,
          multiset_filter_erase_neg
            (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ hi ∧ (lo + hi) / 2 + 1 ≤ iv.2) _ _ hnr]
        exact ⟨hc_eq, hrepl, hrepr, hha⟩
    · by_cases hc : ql ≤ lo ∧ hi ≤ qr
      · simp only [hd, hc, and_self, ↓reduceIte]
        have hnl : ¬ (¬ (ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ (lo + hi) / 2 ∧ lo ≤ qr) := fun h => h.1 hc
        have hnr : ¬ (¬ (ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ hi ∧ (lo + hi) / 2 + 1 ≤ qr) := fun h => h.1 hc
        cases t with
        | empty =>
          rcases hrep (ql, qr) hmem with h' | h' <;> omega
        | node c ha l r =>
          rcases hrep with ⟨hc_eq, hrepl, hrepr, _⟩
          have hmem_f : (ql, qr) ∈ S.filter (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) :=
            Multiset.mem_filter.mpr ⟨hmem, hc⟩
          simp only [Timed.val_tick, SegTree.mkNode, SegRep]
          rw [multiset_filter_erase_pos (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) _ _ hc,
            Multiset.card_erase_of_mem hmem_f, hc_eq,
            multiset_filter_erase_neg
              (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ (lo + hi) / 2 ∧ lo ≤ iv.2) _ _ hnl,
            multiset_filter_erase_neg
              (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ hi ∧ (lo + hi) / 2 + 1 ≤ iv.2) _ _ hnr]
          exact ⟨rfl, hrepl, hrepr, by simp [Bool.or_eq_true, decide_eq_true_eq, or_assoc]⟩
      · simp only [hd, hc, ↓reduceIte]
        have hlt : lo < hi := by omega
        set mid := (lo + hi) / 2
        cases t with
        | empty => exact absurd (hrep (ql, qr) hmem) hd
        | node c ha l r =>
          rcases hrep with ⟨hc_eq, hrepl, hrepr, _⟩
          simp only [Timed.val_bind, Timed.val_charge, Timed.val_map, SegTree.mkNode, SegRep]
          rw [multiset_filter_erase_neg (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2) _ _ hc]
          refine ⟨hc_eq, ?_, ?_, by simp [Bool.or_eq_true, decide_eq_true_eq, or_assoc]⟩
          · by_cases hl : ql ≤ mid ∧ lo ≤ qr
            · have hpl : ¬(ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ mid ∧ lo ≤ qr := ⟨hc, hl⟩
              rw [multiset_filter_erase_pos
                (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ mid ∧ lo ≤ iv.2) _ _ hpl]
              exact ih lo mid ql qr _ l (by omega) (Multiset.mem_filter.mpr ⟨hmem, hpl⟩) hrepl
            · have hnl : ¬(¬(ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ mid ∧ lo ≤ qr) := fun h => hl h.2
              rw [multiset_filter_erase_neg
                (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ mid ∧ lo ≤ iv.2) _ _ hnl]
              have hdisj_l : qr < lo ∨ mid < ql := by omega
              have hnoch : (SegTree.subInterval d lo mid ql qr l).val = l := by
                cases d with
                | zero =>
                  have hnc0 : ¬ (ql ≤ lo ∧ mid ≤ qr) := by omega
                  simp [SegTree.subInterval, hnc0]
                | succ d' => simp [SegTree.subInterval, hdisj_l]
              rw [hnoch]; exact hrepl
          · by_cases hr : ql ≤ hi ∧ mid + 1 ≤ qr
            · have hpr : ¬(ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ hi ∧ mid + 1 ≤ qr := ⟨hc, hr⟩
              rw [multiset_filter_erase_pos
                (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ hi ∧ mid + 1 ≤ iv.2) _ _ hpr]
              exact ih (mid + 1) hi ql qr _ r (by omega) (Multiset.mem_filter.mpr ⟨hmem, hpr⟩) hrepr
            · have hnr : ¬(¬(ql ≤ lo ∧ hi ≤ qr) ∧ ql ≤ hi ∧ mid + 1 ≤ qr) := fun h => hr h.2
              rw [multiset_filter_erase_neg
                (fun iv => ¬(iv.1 ≤ lo ∧ hi ≤ iv.2) ∧ iv.1 ≤ hi ∧ mid + 1 ≤ iv.2) _ _ hnr]
              have hdisj_r : qr < mid + 1 ∨ hi < ql := by omega
              have hnoch : (SegTree.subInterval d (mid + 1) hi ql qr r).val = r := by
                cases d with
                | zero =>
                  have hnc0 : ¬ (ql ≤ mid + 1 ∧ hi ≤ qr) := by omega
                  simp [SegTree.subInterval, hnc0]
                | succ d' =>
                  unfold SegTree.subInterval; simp only [hdisj_r, ↓reduceIte, Timed.val_tick]
              rw [hnoch]; exact hrepr

/-- Exactness of `SegTree.queryAnyPos` under `SegRep`. -/
theorem segRep_queryAnyPos :
    ∀ (d lo hi ql qr : ℕ) (S : Multiset (ℕ × ℕ)) (t : SegTree),
      lo ≤ hi → hi - lo + 1 ≤ 2 ^ d → ql ≤ qr → SegRep d lo hi S t →
      ((SegTree.queryAnyPos d lo hi ql qr t).val = true ↔
        ∃ y, max lo ql ≤ y ∧ y ≤ min hi qr ∧ ∃ iv ∈ S, iv.1 ≤ y ∧ y ≤ iv.2) := by
  intro d
  induction d with
  | zero =>
    intro lo hi ql qr S t hle hpow hqlr hrep
    have hEq : lo = hi := by simp at hpow; omega
    subst hEq
    unfold SegTree.queryAnyPos
    by_cases hd : qr < lo ∨ lo < ql
    · simp only [hd, ↓reduceIte, Timed.val_tick, Bool.false_eq_true, false_iff]
      rintro ⟨y, hy1, hy2, _⟩
      have h1 : lo ≤ y := le_trans (le_max_left _ _) hy1
      have h2 : ql ≤ y := le_trans (le_max_right _ _) hy1
      have h3 : y ≤ lo := le_trans hy2 (min_le_left _ _)
      have h4 : y ≤ qr := le_trans hy2 (min_le_right _ _)
      omega
    · simp only [hd, ↓reduceIte, Timed.val_tick]
      rw [segRep_isActive_iff 0 lo lo S t le_rfl hpow hrep]
      constructor
      · rintro ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
        have hyl : y = lo := by omega
        rw [hyl] at h1 h2
        exact ⟨lo, max_le le_rfl (by omega), le_min le_rfl (by omega), iv, hiv, h1, h2⟩
      · rintro ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
        have hyl : y = lo := by
          have := le_trans (le_max_left lo ql) hy1
          have := le_trans hy2 (min_le_left lo qr)
          omega
        rw [hyl] at h1 h2
        exact ⟨lo, le_rfl, le_rfl, iv, hiv, h1, h2⟩
  | succ d ih =>
    intro lo hi ql qr S t hle hpow hqlr hrep
    unfold SegTree.queryAnyPos
    by_cases hd : qr < lo ∨ hi < ql
    · simp only [hd, ↓reduceIte, Timed.val_tick, Bool.false_eq_true, false_iff]
      rintro ⟨y, hy1, hy2, _⟩
      have h1 : lo ≤ y := le_trans (le_max_left _ _) hy1
      have h2 : ql ≤ y := le_trans (le_max_right _ _) hy1
      have h3 : y ≤ hi := le_trans hy2 (min_le_left _ _)
      have h4 : y ≤ qr := le_trans hy2 (min_le_right _ _)
      omega
    · simp only [hd, ↓reduceIte]
      have hnonempty : max lo ql ≤ min hi qr := by omega
      cases t with
      | empty =>
        simp only [Timed.val_tick, Bool.false_eq_true, false_iff]
        rintro ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
        have hlo : lo ≤ y := le_trans (le_max_left _ _) hy1
        have hhi : y ≤ hi := le_trans hy2 (min_le_left _ _)
        rcases hrep iv hiv with h | h <;> omega
      | node c ha l r =>
        by_cases hcpos : 0 < c
        · simp only [hcpos, ↓reduceIte, Timed.val_tick, true_iff]
          rcases hrep with ⟨hc_eq, _, _, _⟩
          rw [hc_eq, Multiset.card_pos_iff_exists_mem] at hcpos
          rcases hcpos with ⟨iv, hiv⟩
          rw [Multiset.mem_filter] at hiv
          refine ⟨max lo ql, le_rfl, hnonempty, iv, hiv.1, ?_, ?_⟩
          · exact le_trans hiv.2.1 (le_max_left _ _)
          · exact le_trans (le_trans hnonempty (min_le_left _ _)) hiv.2.2
        · simp only [hcpos, ↓reduceIte]
          by_cases hha_f : ha = false
          · simp only [hha_f, Bool.not_false, ↓reduceIte, Timed.val_tick, Bool.false_eq_true,
              false_iff]
            have hact := segRep_isActive_iff (d + 1) lo hi S (.node c ha l r) hle hpow hrep
            rintro ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
            have htrue : (SegTree.node c ha l r).isActive = true :=
              hact.mpr ⟨y, le_trans (le_max_left _ _) hy1, le_trans hy2 (min_le_left _ _),
                iv, hiv, h1, h2⟩
            simp [SegTree.isActive, hha_f] at htrue
          · have hha_t : ha = true := Bool.eq_true_of_not_eq_false hha_f
            simp only [hha_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hcov : ql ≤ lo ∧ hi ≤ qr
            · simp only [hcov, and_self, ↓reduceIte, Timed.val_tick, true_iff]
              have hact := segRep_isActive_iff (d + 1) lo hi S (.node c true l r) hle hpow
                (hha_t ▸ hrep)
              rcases hact.mp rfl with ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
              exact ⟨y, max_le hy1 (le_trans hcov.1 hy1), le_min hy2 (le_trans hy2 hcov.2),
                iv, hiv, h1, h2⟩
            · simp only [hcov, ↓reduceIte, Timed.val_bind]
              have hlt : lo < hi := by omega
              set mid := (lo + hi) / 2
              rcases hrep with ⟨hc_eq, hrepl, hrepr, _⟩
              have hc0 : c = 0 := by omega
              have hpow_l : mid - lo + 1 ≤ 2 ^ d := by
                have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
                omega
              have hpow_r : hi - (mid + 1) + 1 ≤ 2 ^ d := by
                have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
                omega
              have hihl := ih lo mid ql qr _ l (by omega) hpow_l hqlr hrepl
              have hihr := ih (mid + 1) hi ql qr _ r (by omega) hpow_r hqlr hrepr
              have hno_cov : ∀ iv ∈ S, ¬ (iv.1 ≤ lo ∧ hi ≤ iv.2) := fun iv hiv h => by
                have : 0 < (S.filter (fun iv => iv.1 ≤ lo ∧ hi ≤ iv.2)).card :=
                  Multiset.card_pos_iff_exists_mem.mpr ⟨iv, Multiset.mem_filter.mpr ⟨hiv, h⟩⟩
                omega
              cases hb1 : (SegTree.queryAnyPos d lo mid ql qr l).val with
              | true =>
                simp only [↓reduceIte, Timed.val_tick, true_iff]
                rcases hihl.mp hb1 with ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
                rw [Multiset.mem_filter] at hiv
                exact ⟨y, hy1, le_min (by have := le_trans hy2 (min_le_left _ _); omega)
                  (le_trans hy2 (min_le_right _ _)), iv, hiv.1, h1, h2⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Timed.val_charge]
                rw [hihr]
                constructor
                · rintro ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
                  rw [Multiset.mem_filter] at hiv
                  exact ⟨y, max_le (by have := le_trans (le_max_left _ _) hy1; omega)
                    (le_trans (le_max_right _ _) hy1), hy2, iv, hiv.1, h1, h2⟩
                · rintro ⟨y, hy1, hy2, iv, hiv, h1, h2⟩
                  have hlo : lo ≤ y := le_trans (le_max_left _ _) hy1
                  have hql : ql ≤ y := le_trans (le_max_right _ _) hy1
                  have hhi : y ≤ hi := le_trans hy2 (min_le_left _ _)
                  have hqr : y ≤ qr := le_trans hy2 (min_le_right _ _)
                  by_cases hym : y ≤ mid
                  · exfalso
                    have htrue : (SegTree.queryAnyPos d lo mid ql qr l).val = true :=
                      hihl.mpr ⟨y, max_le hlo hql, le_min hym hqr, iv,
                        Multiset.mem_filter.mpr ⟨hiv, hno_cov iv hiv, by omega, by omega⟩, h1, h2⟩
                    rw [hb1] at htrue; cases htrue
                  · exact ⟨y, max_le (by omega) hql, le_min hhi hqr, iv,
                      Multiset.mem_filter.mpr ⟨hiv, hno_cov iv hiv, by omega, by omega⟩, h1, h2⟩

/-- `SegTree.addInterval` runs in at most `4 * d + 1` steps. -/
theorem addInterval_steps_le (d lo hi ql qr : ℕ) (t : SegTree) :
    (SegTree.addInterval d lo hi ql qr t).steps ≤ 4 * d + 1 := by
  refine segTree_steps_general (fun d lo hi ql qr t => (SegTree.addInterval d lo hi ql qr t).steps)
    (fun _ _ _ _ u => by unfold SegTree.addInterval; split_ifs <;> [cases u <;> simp; simp])
    (fun _ _ _ _ _ _ h => by unfold SegTree.addInterval; simp [h])
    (fun _ lo' hi' ql' qr' u h => by
      unfold SegTree.addInterval
      by_cases hd : qr' < lo' ∨ hi' < ql'
      · simp [hd]
      · simp only [hd, h, and_self, ↓reduceIte]; cases u <;> simp)
    (fun _ lo hi ql qr u => ?_) d lo hi ql qr t
  by_cases hd : qr < lo ∨ hi < ql
  · refine ⟨.empty, .empty, ?_⟩
    conv_lhs => unfold SegTree.addInterval
    simp [hd]
  · by_cases hc : ql ≤ lo ∧ hi ≤ qr
    · refine ⟨.empty, .empty, ?_⟩
      conv_lhs => unfold SegTree.addInterval
      simp only [hd, hc, and_self, ↓reduceIte]
      cases u <;> simp
    · cases u with
      | empty =>
        refine ⟨.empty, .empty, ?_⟩
        conv_lhs => unfold SegTree.addInterval
        simp [hd, hc]; omega
      | node _ _ l r =>
        refine ⟨l, r, ?_⟩
        conv_lhs => unfold SegTree.addInterval
        simp [hd, hc]; omega

/-- `SegTree.subInterval` runs in at most `4 * d + 1` steps. -/
theorem subInterval_steps_le (d lo hi ql qr : ℕ) (t : SegTree) :
    (SegTree.subInterval d lo hi ql qr t).steps ≤ 4 * d + 1 := by
  refine segTree_steps_general (fun d lo hi ql qr t => (SegTree.subInterval d lo hi ql qr t).steps)
    (fun _ _ _ _ u => by unfold SegTree.subInterval; split_ifs <;> [cases u <;> simp; simp])
    (fun _ _ _ _ _ _ h => by unfold SegTree.subInterval; simp [h])
    (fun _ lo' hi' ql' qr' u h => by
      unfold SegTree.subInterval
      by_cases hd : qr' < lo' ∨ hi' < ql'
      · simp [hd]
      · simp only [hd, h, and_self, ↓reduceIte]; cases u <;> simp)
    (fun _ lo hi ql qr u => ?_) d lo hi ql qr t
  by_cases hd : qr < lo ∨ hi < ql
  · refine ⟨.empty, .empty, ?_⟩
    conv_lhs => unfold SegTree.subInterval
    simp [hd]
  · by_cases hc : ql ≤ lo ∧ hi ≤ qr
    · refine ⟨.empty, .empty, ?_⟩
      conv_lhs => unfold SegTree.subInterval
      simp only [hd, hc, and_self, ↓reduceIte]
      cases u <;> simp
    · cases u with
      | empty =>
        refine ⟨.empty, .empty, ?_⟩
        conv_lhs => unfold SegTree.subInterval
        simp [hd, hc]
      | node _ _ l r =>
        refine ⟨l, r, ?_⟩
        conv_lhs => unfold SegTree.subInterval
        simp [hd, hc]; omega

/-- `SegTree.queryAnyPos` runs in at most `4 * d + 1` steps. -/
theorem queryAnyPos_steps_le (d lo hi ql qr : ℕ) (t : SegTree) :
    (SegTree.queryAnyPos d lo hi ql qr t).steps ≤ 4 * d + 1 := by
  refine segTree_steps_general (fun d lo hi ql qr t => (SegTree.queryAnyPos d lo hi ql qr t).steps)
    (fun _ _ _ _ _ => by unfold SegTree.queryAnyPos; split_ifs <;> simp)
    (fun _ _ _ _ _ _ h => by unfold SegTree.queryAnyPos; simp [h])
    (fun _ lo' hi' ql' qr' u h => by
      unfold SegTree.queryAnyPos
      by_cases hd : qr' < lo' ∨ hi' < ql'
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        cases u with
        | empty => simp
        | node c ha _ _ =>
          by_cases h1 : 0 < c
          · simp [h1]
          · by_cases h2 : (!ha) = true
            · simp [h1, h2]
            · simp [h1, h2, h])
    (fun _ lo hi ql qr u => ?_) d lo hi ql qr t
  by_cases hd : qr < lo ∨ hi < ql
  · refine ⟨.empty, .empty, ?_⟩
    conv_lhs => unfold SegTree.queryAnyPos
    simp [hd]
  · cases u with
    | empty =>
      refine ⟨.empty, .empty, ?_⟩
      conv_lhs => unfold SegTree.queryAnyPos
      simp [hd]
    | node c ha l r =>
      by_cases h1 : 0 < c
      · refine ⟨.empty, .empty, ?_⟩
        conv_lhs => unfold SegTree.queryAnyPos
        simp [hd, h1]
      · by_cases h2 : (!ha) = true
        · refine ⟨.empty, .empty, ?_⟩
          conv_lhs => unfold SegTree.queryAnyPos
          simp [hd, h1, h2]
        · by_cases hc : ql ≤ lo ∧ hi ≤ qr
          · refine ⟨.empty, .empty, ?_⟩
            conv_lhs => unfold SegTree.queryAnyPos
            simp [hd, h1, h2, hc]
          · refine ⟨l, r, ?_⟩
            conv_lhs => unfold SegTree.queryAnyPos
            simp only [hd, h1, h2, hc, Bool.false_eq_true, ↓reduceIte]
            rw [Timed.steps_bind]
            split_ifs <;> simp; omega

end

end Papers.arxiv_2305_01015
