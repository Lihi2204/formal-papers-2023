module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, Maria Saumell, "On Voronoi
   visibility maps of 1.5D terrains with multiple viewpoints", arXiv:2301.05049,
   https://arxiv.org/abs/2301.05049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05049.UpperHull
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Split-Join Upper Convex Hull Trees

This module defines strictly concave upper convex hull lists (`IsConcaveHull`) and an AVL-balanced
split-join binary search tree (`HullTree`) storing terrain vertex indices in
`Cslib.Algorithms.Lean.TimeM ℕ`, caching subtree height and extreme endpoints for `O(1)` neighbor
lookup during Overmars–van Leeuwen bridge finding.

## Main definitions

* `IsConcaveHull`: nonempty strictly increasing vertex list with strictly decreasing slopes.
* `HullTree`, `HullTree.Valid`, `HullTree.toList`, `HullTree.toListM`.
* `HullTree.join`, `HullTree.splitLe`, `HullTree.splitLt`.

## Main results

* `HullTree.join_spec`, `HullTree.splitLe_spec`, `HullTree.splitLt_spec`: verified AVL split-join
  primitives in `TimeM ℕ`.
* `HullTree.height_le_two_mul_log`: logarithmic AVL height bound `ht ≤ 2 * Nat.log 2 (|t| + 1) + 1`.
-/

public section

namespace Papers.arxiv_2301_05049

open Cslib.Algorithms.Lean

/-- A list of terrain vertex indices is a strictly concave upper hull when it is nonempty,
strictly increasing in index, and has strictly decreasing consecutive edge slopes. -/
@[expose]
def IsConcaveHull {n : ℕ} (T : Terrain n) (h : List (Fin n)) : Prop :=
  h ≠ [] ∧
    (∀ (i : ℕ) (hi : i + 1 < h.length), h[i] < h[i + 1]) ∧
    (∀ (i : ℕ) (hi : i + 2 < h.length),
      (T.y h[i + 2] - T.y h[i + 1]) / (T.x h[i + 2] - T.x h[i + 1]) <
        (T.y h[i + 1] - T.y h[i]) / (T.x h[i + 1] - T.x h[i]))

theorem IsConcaveHull.getElem_lt_of_lt {n : ℕ} {T : Terrain n} {h : List (Fin n)}
    (hc : IsConcaveHull T h) {i j : ℕ} (hi : i < h.length) (hj : j < h.length) (hij : i < j) :
    h[i] < h[j] := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact hc.2.1 i hj
    · exact lt_trans (ih (by omega) hlt) (hc.2.1 j hj)

theorem IsConcaveHull.idx_lt_of_getElem_lt {n : ℕ} {T : Terrain n} {h : List (Fin n)}
    (hc : IsConcaveHull T h) {i j : ℕ} (hi : i < h.length) (hj : j < h.length)
    (hlt : h[i] < h[j]) : i < j := by
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hgt
  · exact lt_irrefl _ hlt
  · exact lt_asymm hlt (hc.getElem_lt_of_lt hj hi hgt)

/-- An AVL-balanced BST of terrain vertex indices caching subtree height, leftmost vertex, and
rightmost vertex for `O(1)` neighbor lookup during Overmars–van Leeuwen bridge finding. -/
inductive HullTree (n : ℕ) where
  | empty : HullTree n
  | node (ht : ℕ) (minV maxV : Fin n) (left : HullTree n) (val : Fin n)
      (right : HullTree n) : HullTree n

namespace HullTree

variable {n : ℕ}

/-- Cached height of a `HullTree`. -/
def height : HullTree n → ℕ
  | empty => 0
  | node ht _ _ _ _ _ => ht

@[simp]
theorem height_empty : (empty : HullTree n).height = 0 := by simp [height]

@[simp]
theorem height_node (ht : ℕ) (mn mx : Fin n) (l : HullTree n) (x : Fin n) (r : HullTree n) :
    (node ht mn mx l x r).height = ht := by simp [height]

/-- Leftmost vertex of a nonempty `HullTree`, if any. -/
def minV? : HullTree n → Option (Fin n)
  | empty => none
  | node _ mn _ _ _ _ => some mn

/-- Rightmost vertex of a nonempty `HullTree`, if any. -/
def maxV? : HullTree n → Option (Fin n)
  | empty => none
  | node _ _ mx _ _ _ => some mx

/-- Smart node constructor maintaining cached `ht`, `minV`, `maxV`. -/
def mkNode (l : HullTree n) (x : Fin n) (r : HullTree n) : HullTree n :=
  let ht := max l.height r.height + 1
  let mn := match l.minV? with | some v => v | none => x
  let mx := match r.maxV? with | some v => v | none => x
  node ht mn mx l x r

/-- Singleton `HullTree`. -/
def singleton (x : Fin n) : HullTree n :=
  node 1 x x empty x empty

/-- In-order traversal of a `HullTree`. -/
def toList : HullTree n → List (Fin n)
  | empty => []
  | node _ _ _ l x r => l.toList ++ x :: r.toList

@[simp]
theorem toList_empty : (empty : HullTree n).toList = [] := by simp [toList]

@[simp]
theorem toList_node (ht : ℕ) (mn mx : Fin n) (l : HullTree n) (x : Fin n) (r : HullTree n) :
    (node ht mn mx l x r).toList = l.toList ++ x :: r.toList := by simp [toList]

@[simp]
theorem toList_singleton (x : Fin n) : (singleton x).toList = [x] := by simp [singleton, toList]

/-- Linear-time in-order traversal in `TimeM ℕ`. -/
def toListAcc : HullTree n → List (Fin n) → TimeM ℕ (List (Fin n))
  | empty, acc => pure acc
  | node _ _ _ l x r, acc =>
      TimeM.tick 1 >>= fun _ ↦
        r.toListAcc acc >>= fun acc' ↦
          l.toListAcc (x :: acc')

/-- Linear-time in-order list extraction in `TimeM ℕ`. -/
def toListM (t : HullTree n) : TimeM ℕ (List (Fin n)) :=
  t.toListAcc []

theorem toListAcc_spec (t : HullTree n) (acc : List (Fin n)) :
    (t.toListAcc acc).time = t.toList.length ∧ (t.toListAcc acc).ret = t.toList ++ acc := by
  induction t generalizing acc with
  | empty => simp [toListAcc]
  | node ht mn mx l x r ihl ihr =>
    obtain ⟨htr, hrr⟩ := ihr acc
    obtain ⟨htl, hrl⟩ := ihl (x :: (r.toList ++ acc))
    simp only [toListAcc, toList_node, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind, hrr, hrl,
      List.length_append, List.length_cons, List.append_assoc, List.cons_append]
    exact ⟨by omega, trivial⟩

theorem toListM_spec (t : HullTree n) :
    t.toListM.time = t.toList.length ∧ t.toListM.ret = t.toList := by
  have h := toListAcc_spec t []
  simpa [toListM] using h

/-- Structural AVL + BST + cached-endpoint validity of a `HullTree`. -/
@[expose]
def Valid : HullTree n → Prop
  | empty => True
  | node ht mn mx l x r =>
      Valid l ∧ Valid r ∧
      ht = max l.height r.height + 1 ∧
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧
      (∀ v ∈ l.toList, v < x) ∧ (∀ v ∈ r.toList, x < v) ∧
      (match l.minV? with | some v => mn = v | none => mn = x) ∧
      (match r.maxV? with | some v => mx = v | none => mx = x)

theorem valid_singleton (x : Fin n) : (singleton x).Valid := by
  simp [singleton, Valid, minV?, maxV?]

theorem toList_eq_nil_iff {t : HullTree n} : t.toList = [] ↔ t = empty := by
  cases t <;> simp

theorem minV?_eq_head? {t : HullTree n} (hv : t.Valid) : t.minV? = t.toList.head? := by
  induction t with
  | empty => rfl
  | node ht mn mx l x r ihl _ =>
    rcases hv with ⟨hl, _, _, _, _, _, _, hmn, _⟩
    specialize ihl hl
    cases l with
    | empty =>
      simp only [minV?, toList_node, toList_empty, List.nil_append, List.head?_cons] at hmn ⊢
      exact congrArg some hmn
    | node _ lmn _ ll lx lr =>
      simp only [minV?, toList_node] at hmn ihl ⊢
      have hne : ll.toList ++ lx :: lr.toList ≠ [] := by simp
      rw [List.head?_append_of_ne_nil (l₁ := ll.toList ++ lx :: lr.toList) hne, hmn]
      exact ihl

theorem maxV?_eq_getLast? {t : HullTree n} (hv : t.Valid) : t.maxV? = t.toList.getLast? := by
  induction t with
  | empty => rfl
  | node ht mn mx l x r _ ihr =>
    rcases hv with ⟨_, hr, _, _, _, _, _, _, hmx⟩
    specialize ihr hr
    cases r with
    | empty =>
      simp only [maxV?, toList_node, toList_empty] at hmx ⊢
      rw [hmx, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x []), List.getLast?_singleton]
    | node _ _ rmx rl rx rr =>
      simp only [maxV?, toList_node] at hmx ihr ⊢
      have hne : rl.toList ++ rx :: rr.toList ≠ [] := by simp
      rw [List.getLast?_append_of_ne_nil _ (by simp)]
      cases hrl : rl.toList ++ rx :: rr.toList with
      | nil => exact absurd hrl hne
      | cons a as =>
        rw [List.getLast?_cons_cons, hmx]
        simpa [hrl] using ihr

theorem toList_pairwise_lt {t : HullTree n} (hv : t.Valid) :
    t.toList.Pairwise (· < ·) := by
  induction t with
  | empty => exact List.Pairwise.nil
  | node _ _ _ l x r ihl ihr =>
    rcases hv with ⟨hl, hr, _, _, _, hltL, hltR, _, _⟩
    rw [toList_node, List.pairwise_append]
    refine ⟨ihl hl, List.pairwise_cons.mpr ⟨hltR, ihr hr⟩, fun a ha b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hltL a ha
    · exact lt_trans (hltL a ha) (hltR b hb')

/-- Single-step AVL rebalance assuming `|l.height - r.height| ≤ 2` and `l.Valid`, `r.Valid`. -/
def balance (l : HullTree n) (x : Fin n) (r : HullTree n) : HullTree n :=
  if l.height > r.height + 1 then
    match l with
    | node _ _ _ ll lx lr =>
        if lr.height ≤ ll.height then
          mkNode ll lx (mkNode lr x r)
        else
          match lr with
          | node _ _ _ lrl lrx lrr =>
              mkNode (mkNode ll lx lrl) lrx (mkNode lrr x r)
          | empty => mkNode l x r
    | empty => mkNode l x r
  else if r.height > l.height + 1 then
    match r with
    | node _ _ _ rl rx rr =>
        if rl.height ≤ rr.height then
          mkNode (mkNode l x rl) rx rr
        else
          match rl with
          | node _ _ _ rll rlx rlr =>
              mkNode (mkNode l x rll) rlx (mkNode rlr rx rr)
          | empty => mkNode l x r
    | empty => mkNode l x r
  else
    mkNode l x r

private theorem mkNode_toList (l : HullTree n) (x : Fin n) (r : HullTree n) :
    (mkNode l x r).toList = l.toList ++ x :: r.toList := rfl

private theorem mkNode_height (l : HullTree n) (x : Fin n) (r : HullTree n) :
    (mkNode l x r).height = max l.height r.height + 1 := rfl

private theorem mkNode_valid {l r : HullTree n} {x : Fin n}
    (hl : l.Valid) (hr : r.Valid)
    (hb1 : l.height ≤ r.height + 1) (hb2 : r.height ≤ l.height + 1)
    (hltL : ∀ v ∈ l.toList, v < x) (hltR : ∀ v ∈ r.toList, x < v) :
    (mkNode l x r).Valid := by
  refine ⟨hl, hr, rfl, hb1, hb2, hltL, hltR, ?_, ?_⟩
  · cases l <;> rfl
  · cases r <;> rfl

theorem balance_spec {l r : HullTree n} {x : Fin n}
    (hl : l.Valid) (hr : r.Valid)
    (hb1 : l.height ≤ r.height + 2) (hb2 : r.height ≤ l.height + 2)
    (hltL : ∀ v ∈ l.toList, v < x) (hltR : ∀ v ∈ r.toList, x < v) :
    (balance l x r).Valid ∧
    (balance l x r).toList = l.toList ++ x :: r.toList ∧
    max l.height r.height ≤ (balance l x r).height ∧
    (balance l x r).height ≤ max l.height r.height + 1 ∧
    (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
      (balance l x r).height = max l.height r.height + 1) := by
  unfold balance
  split_ifs with hL hR
  · cases l with
    | empty => simp at hL
    | node lht lmn lmx ll lx lr =>
      dsimp only
      rcases hl with ⟨hll, hlr, hlht, hlb1, hlb2, hlllt, hlrlt, _, _⟩
      simp only [height_node] at hL hb1 hb2 ⊢
      have hll_mem : ∀ v ∈ ll.toList, v < x := fun v hv ↦ hltL v (by simp [hv])
      have hlr_mem : ∀ v ∈ lr.toList, v < x := fun v hv ↦ hltL v (by simp [hv])
      have hlx_lt : lx < x := hltL lx (by simp)
      split_ifs with hcase
      · have hr' := mkNode_valid hlr hr (by omega) (by omega) hlr_mem hltR
        have htop := mkNode_valid hll hr' (by simp [mkNode_height]; omega)
          (by simp [mkNode_height]; omega) hlllt
          (fun v hv ↦ by
            simp only [mkNode_toList, List.mem_append, List.mem_cons] at hv
            rcases hv with hv | rfl | hv
            · exact hlrlt v hv
            · exact hlx_lt
            · exact lt_trans hlx_lt (hltR v hv))
        refine ⟨htop, ?_, by simp [mkNode_height]; omega, by simp [mkNode_height]; omega,
          fun h _ ↦ by omega⟩
        simp [mkNode_toList]
      · cases lr with
        | empty => simp at hcase
        | node lrht lrmn lrmx lrl lrx lrr =>
          dsimp only
          rcases hlr with ⟨hlrl, hlrr, hlrht, hlrb1, hlrb2, hlrllt, hlrrlt, _, _⟩
          simp only [height_node] at hcase hlht hlb1 hlb2
          have hll' := mkNode_valid hll hlrl (by omega) (by omega) hlllt
            (fun v hv ↦ hlrlt v (by simp [hv]))
          have hrr' := mkNode_valid hlrr hr (by omega) (by omega)
            (fun v hv ↦ hlr_mem v (by simp [hv])) hltR
          have htop := mkNode_valid hll' hrr' (by simp [mkNode_height]; omega)
            (by simp [mkNode_height]; omega)
            (fun v hv ↦ by
              simp only [mkNode_toList, List.mem_append, List.mem_cons] at hv
              rcases hv with hv | rfl | hv
              · exact lt_trans (hlllt v hv) (hlrlt lrx (by simp))
              · exact hlrlt lrx (by simp)
              · exact hlrllt v hv)
            (fun v hv ↦ by
              simp only [mkNode_toList, List.mem_append, List.mem_cons] at hv
              rcases hv with hv | rfl | hv
              · exact hlrrlt v hv
              · exact hlr_mem lrx (by simp)
              · exact lt_trans (hlr_mem lrx (by simp)) (hltR v hv))
          refine ⟨htop, ?_, by simp [mkNode_height]; omega, by simp [mkNode_height]; omega,
            fun h _ ↦ by omega⟩
          simp [mkNode_toList]
  · cases r with
    | empty => simp at hR
    | node rht rmn rmx rl rx rr =>
      dsimp only
      rcases hr with ⟨hrl, hrr, hrht, hrb1, hrb2, hrllt, hrrlt, _, _⟩
      simp only [height_node] at hR hb1 hb2 ⊢
      have hrl_mem : ∀ v ∈ rl.toList, x < v := fun v hv ↦ hltR v (by simp [hv])
      have hrr_mem : ∀ v ∈ rr.toList, x < v := fun v hv ↦ hltR v (by simp [hv])
      have hxr_lt : x < rx := hltR rx (by simp)
      split_ifs with hcase
      · have hl' := mkNode_valid hl hrl (by omega) (by omega) hltL hrl_mem
        have htop := mkNode_valid hl' hrr (by simp [mkNode_height]; omega)
          (by simp [mkNode_height]; omega)
          (fun v hv ↦ by
            simp only [mkNode_toList, List.mem_append, List.mem_cons] at hv
            rcases hv with hv | rfl | hv
            · exact lt_trans (hltL v hv) hxr_lt
            · exact hxr_lt
            · exact hrllt v hv) hrrlt
        refine ⟨htop, ?_, by simp [mkNode_height]; omega, by simp [mkNode_height]; omega,
          fun _ h ↦ by omega⟩
        simp [mkNode_toList]
      · cases rl with
        | empty => simp at hcase
        | node rlht rlmn rlmx rll rlx rlr =>
          dsimp only
          rcases hrl with ⟨hrll, hrlr, hrlht, hrlb1, hrlb2, hrlllt, hrlrlt, _, _⟩
          simp only [height_node] at hcase hrht hrb1 hrb2
          have hll' := mkNode_valid hl hrll (by omega) (by omega) hltL
            (fun v hv ↦ hrl_mem v (by simp [hv]))
          have hrr' := mkNode_valid hrlr hrr (by omega) (by omega)
            (fun v hv ↦ hrllt v (by simp [hv])) hrrlt
          have htop := mkNode_valid hll' hrr' (by simp [mkNode_height]; omega)
            (by simp [mkNode_height]; omega)
            (fun v hv ↦ by
              simp only [mkNode_toList, List.mem_append, List.mem_cons] at hv
              rcases hv with hv | rfl | hv
              · exact lt_trans (hltL v hv) (hrl_mem rlx (by simp))
              · exact hrl_mem rlx (by simp)
              · exact hrlllt v hv)
            (fun v hv ↦ by
              simp only [mkNode_toList, List.mem_append, List.mem_cons] at hv
              rcases hv with hv | rfl | hv
              · exact hrlrlt v hv
              · exact hrllt rlx (by simp)
              · exact lt_trans (hrllt rlx (by simp)) (hrrlt v hv))
          refine ⟨htop, ?_, by simp [mkNode_height]; omega, by simp [mkNode_height]; omega,
            fun _ h ↦ by omega⟩
          simp [mkNode_toList]
  · refine ⟨mkNode_valid hl hr (by omega) (by omega) hltL hltR, rfl,
      by simp [mkNode_height], by simp [mkNode_height], fun _ _ ↦ mkNode_height l x r⟩

/-- AVL `joinWith l x r` joining `l < x < r` in `O(l.height + r.height + 1)` ticks. -/
def joinWith (l : HullTree n) (x : Fin n) (r : HullTree n) : TimeM ℕ (HullTree n) :=
  if l.height > r.height + 1 then
    match l with
    | node _ _ _ ll lx lr =>
        TimeM.tick 1 >>= fun _ ↦
          joinWith lr x r >>= fun r' ↦ pure (balance ll lx r')
    | empty => TimeM.tick 1 >>= fun _ ↦ pure (mkNode empty x r)
  else if r.height > l.height + 1 then
    match r with
    | node _ _ _ rl rx rr =>
        TimeM.tick 1 >>= fun _ ↦
          joinWith l x rl >>= fun l' ↦ pure (balance l' rx rr)
    | empty => TimeM.tick 1 >>= fun _ ↦ pure (mkNode l x empty)
  else
    TimeM.tick 1 >>= fun _ ↦ pure (mkNode l x r)
termination_by l.toList.length + r.toList.length
decreasing_by
  · simp; omega
  · simp

theorem joinWith_spec (l : HullTree n) (x : Fin n) (r : HullTree n)
    (hl : l.Valid) (hr : r.Valid)
    (hltL : ∀ v ∈ l.toList, v < x) (hltR : ∀ v ∈ r.toList, x < v) :
    let res := joinWith l x r
    res.time ≤ l.height + r.height + 1 ∧
    res.ret.Valid ∧
    res.ret.toList = l.toList ++ x :: r.toList ∧
    max l.height r.height ≤ res.ret.height ∧
    res.ret.height ≤ max l.height r.height + 1 := by
  induction hsum : l.toList.length + r.toList.length using Nat.strong_induction_on
    generalizing l r with
  | _ N ih =>
    unfold joinWith
    split_ifs with hL hR
    · cases l with
      | empty => simp at hL
      | node lht lmn lmx ll lx lr =>
        dsimp only
        rcases hl with ⟨hll, hlr, hlht, hlb1, hlb2, hlllt, hlrlt, _, _⟩
        simp only [height_node] at hL ⊢
        have hrec := ih (lr.toList.length + r.toList.length)
          (by simp at hsum; omega) lr r hlr hr
          (fun v hv ↦ hltL v (by simp [hv])) hltR rfl
        obtain ⟨ht_r, hv_r, htl_r, hh1_r, hh2_r⟩ := hrec
        have hbal := balance_spec hll hv_r (by omega) (by omega) hlllt (fun v hv ↦ by
          rw [htl_r] at hv
          simp only [List.mem_append, List.mem_cons] at hv
          rcases hv with hv | rfl | hv
          · exact hlrlt v hv
          · exact hltL lx (by simp)
          · exact lt_trans (hltL lx (by simp)) (hltR v hv))
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
          TimeM.ret_pure]
        have hlo : max lht r.height ≤ (balance ll lx (joinWith lr x r).ret).height := by
          by_cases h1 : (joinWith lr x r).ret.height ≤ ll.height + 1
          · have := hbal.2.2.2.2 (by omega) h1; omega
          · have := hbal.2.2.1; omega
        refine ⟨by omega, hbal.1, ?_, hlo, by omega⟩
        rw [hbal.2.1, htl_r]; simp
    · cases r with
      | empty => simp at hR
      | node rht rmn rmx rl rx rr =>
        dsimp only
        rcases hr with ⟨hrl, hrr, hrht, hrb1, hrb2, hrllt, hrrlt, _, _⟩
        simp only [height_node] at hR ⊢
        have hrec := ih (l.toList.length + rl.toList.length)
          (by simp at hsum; omega) l rl hl hrl
          hltL (fun v hv ↦ hltR v (by simp [hv])) rfl
        obtain ⟨ht_l, hv_l, htl_l, hh1_l, hh2_l⟩ := hrec
        have hbal := balance_spec hv_l hrr (by omega) (by omega) (fun v hv ↦ by
          rw [htl_l] at hv
          simp only [List.mem_append, List.mem_cons] at hv
          rcases hv with hv | rfl | hv
          · exact lt_trans (hltL v hv) (hltR rx (by simp))
          · exact hltR rx (by simp)
          · exact hrllt v hv) hrrlt
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind,
          TimeM.ret_pure]
        have hlo : max l.height rht ≤ (balance (joinWith l x rl).ret rx rr).height := by
          by_cases h1 : (joinWith l x rl).ret.height ≤ rr.height + 1
          · have := hbal.2.2.2.2 h1 (by omega); omega
          · have := hbal.2.2.1; omega
        refine ⟨by omega, hbal.1, ?_, hlo, by omega⟩
        rw [hbal.2.1, htl_l]; simp
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨by omega, mkNode_valid hl hr (by omega) (by omega) hltL hltR, rfl,
        by simp [mkNode_height], by simp [mkNode_height]⟩

/-- Split off the maximum (rightmost) vertex of a nonempty `HullTree` in `O(height)` ticks. -/
def popMax : HullTree n → TimeM ℕ (Option (HullTree n × Fin n))
  | empty => pure none
  | node _ _ _ l x empty => TimeM.tick 1 >>= fun _ ↦ pure (some (l, x))
  | node _ _ _ l x r =>
      TimeM.tick 1 >>= fun _ ↦
        r.popMax >>= fun
          | none => pure (some (l, x))
          | some (r', mx) => pure (some (balance l x r', mx))

theorem popMax_spec (t : HullTree n) (hv : t.Valid) (hne : t ≠ empty) :
    ∃ l' mx, t.popMax.ret = some (l', mx) ∧
      t.popMax.time ≤ t.height ∧
      l'.Valid ∧
      t.toList = l'.toList ++ [mx] ∧
      l'.height ≤ t.height ∧ t.height ≤ l'.height + 1 := by
  induction t with
  | empty => exact absurd rfl hne
  | node ht mn mx l x r _ ihr =>
    rcases hv with ⟨hl, hr, hht, hb1, hb2, hltL, hltR, _, _⟩
    cases r with
    | empty =>
      simp only [height_empty] at hht hb1 hb2
      refine ⟨l, x, by simp [popMax], by simp [popMax]; omega, hl,
        by simp, by simp; omega, by simp; omega⟩
    | node rht rmn rmx rl rx rr =>
      obtain ⟨r', m, hret, htm, hvr', htl', hh1, hh2⟩ := ihr hr (by simp)
      have hbal := balance_spec hl hvr' (by omega) (by omega) hltL
        (fun v hv ↦ hltR v (by rw [htl']; exact List.mem_append_left _ hv))
      refine ⟨balance l x r', m, ?_, ?_, hbal.1, ?_, ?_, ?_⟩
      · simp [popMax, hret]
      · simp only [popMax, TimeM.time_bind, TimeM.time_tick, hret,
          TimeM.time_pure, height_node]
        omega
      · rw [hbal.2.1]; simp [htl']
      · simp only [height_node]; omega
      · simp only [height_node]
        by_cases h1 : l.height ≤ r'.height + 1
        · have := hbal.2.2.2.2 h1 (by omega); omega
        · have := hbal.2.2.1; omega

/-- Join two valid `HullTree`s with `∀ a ∈ l, ∀ b ∈ r, a < b` in `O(l.height + r.height + 1)`. -/
def join (l r : HullTree n) : TimeM ℕ (HullTree n) :=
  match l with
  | empty => pure r
  | _ =>
      l.popMax >>= fun
        | none => pure r
        | some (l', mx) => joinWith l' mx r

theorem join_spec (l r : HullTree n) (hl : l.Valid) (hr : r.Valid)
    (hsep : ∀ a ∈ l.toList, ∀ b ∈ r.toList, a < b) :
    (join l r).time ≤ 2 * l.height + r.height + 1 ∧
    (join l r).ret.Valid ∧
    (join l r).ret.toList = l.toList ++ r.toList ∧
    (join l r).ret.height ≤ max l.height r.height + 1 := by
  cases l with
  | empty => simp [join, hr]
  | node ht mn mx ll lx lr =>
    obtain ⟨l', m, hret, htm, hvl', htl', hh1, _⟩ :=
      popMax_spec (node ht mn mx ll lx lr) hl (by simp)
    have hpw := toList_pairwise_lt hl
    rw [htl', List.pairwise_append] at hpw
    have hltL : ∀ v ∈ l'.toList, v < m := fun v hv ↦ hpw.2.2 v hv m (List.mem_singleton_self m)
    have hltR : ∀ v ∈ r.toList, m < v := fun v hv ↦
      hsep m (by rw [htl']; exact List.mem_append_right _ (List.mem_singleton_self m)) v hv
    have hjw := joinWith_spec l' m r hvl' hr hltL hltR
    simp only [join, TimeM.time_bind, TimeM.ret_bind, hret]
    refine ⟨by omega, hjw.2.1, ?_, by omega⟩
    rw [hjw.2.2.1, htl']; simp

/-- Split a `HullTree` at key `k` into `(≤ k, > k)` in `O(height^2)` ticks. -/
def splitLe (t : HullTree n) (k : Fin n) : TimeM ℕ (HullTree n × HullTree n) :=
  match t with
  | empty => pure (empty, empty)
  | node _ _ _ l x r =>
      TimeM.tick 1 >>= fun _ ↦
        if x ≤ k then
          r.splitLe k >>= fun p ↦
            joinWith l x p.1 >>= fun l' ↦ pure (l', p.2)
        else
          l.splitLe k >>= fun p ↦
            joinWith p.2 x r >>= fun r' ↦ pure (p.1, r')

theorem splitLe_spec (t : HullTree n) (hv : t.Valid) (k : Fin n) :
    let res := t.splitLe k
    res.time ≤ 2 * (t.height + 1) ^ 2 ∧
    res.ret.1.Valid ∧ res.ret.2.Valid ∧
    res.ret.1.toList = t.toList.filter (fun v ↦ decide (v ≤ k)) ∧
    res.ret.2.toList = t.toList.filter (fun v ↦ decide (k < v)) ∧
    res.ret.1.height ≤ t.height ∧ res.ret.2.height ≤ t.height := by
  induction t with
  | empty => simp [splitLe, Valid]
  | node ht mn mx l x r ihl ihr =>
    rcases hv with ⟨hl, hr, hht, hb1, hb2, hltL, hltR, _, _⟩
    simp only [splitLe, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
    split_ifs with hxk
    · obtain ⟨htr, hrl_v, hrr_v, hrl_l, hrr_l, hrl_h, hrr_h⟩ := ihr hr
      have hlt_rl : ∀ v ∈ (r.splitLe k).ret.1.toList, x < v := fun v hv ↦ by
        rw [hrl_l, List.mem_filter] at hv; exact hltR v hv.1
      have hjw := joinWith_spec l x (r.splitLe k).ret.1 hl hrl_v hltL hlt_rl
      have hfiltL : l.toList.filter (fun v ↦ decide (v ≤ k)) = l.toList :=
        List.filter_eq_self.mpr fun v hv ↦ decide_eq_true (le_trans (le_of_lt (hltL v hv)) hxk)
      have hfiltL' : l.toList.filter (fun v ↦ decide (k < v)) = [] :=
        List.filter_eq_nil_iff.mpr fun v hv ↦ by
          simp only [decide_eq_true_eq, not_lt]; exact le_trans (le_of_lt (hltL v hv)) hxk
      simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure, height_node]
      have h1 : l.height + 1 ≤ ht := by omega
      have h2 : r.height + 1 ≤ ht := by omega
      refine ⟨by nlinarith [hjw.1], hjw.2.1, hrr_v, ?_, ?_, by omega, by omega⟩
      · rw [hjw.2.2.1]; simp [decide_eq_true hxk, hfiltL, hrl_l]
      · simp [decide_eq_false (not_lt.mpr hxk), hfiltL', hrr_l]
    · have hkx : k < x := lt_of_not_ge hxk
      obtain ⟨htl, hll_v, hlr_v, hll_l, hlr_l, hll_h, hlr_h⟩ := ihl hl
      have hlt_lr : ∀ v ∈ (l.splitLe k).ret.2.toList, v < x := fun v hv ↦ by
        rw [hlr_l, List.mem_filter] at hv; exact hltL v hv.1
      have hjw := joinWith_spec (l.splitLe k).ret.2 x r hlr_v hr hlt_lr hltR
      have hfiltR : r.toList.filter (fun v ↦ decide (v ≤ k)) = [] :=
        List.filter_eq_nil_iff.mpr fun v hv ↦ by
          simp only [decide_eq_true_eq, not_le]; exact lt_trans hkx (hltR v hv)
      have hfiltR' : r.toList.filter (fun v ↦ decide (k < v)) = r.toList :=
        List.filter_eq_self.mpr fun v hv ↦ decide_eq_true (lt_trans hkx (hltR v hv))
      simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure, height_node]
      have h1 : l.height + 1 ≤ ht := by omega
      have h2 : r.height + 1 ≤ ht := by omega
      refine ⟨by nlinarith [hjw.1], hll_v, hjw.2.1, ?_, ?_, by omega, by omega⟩
      · simp [decide_eq_false hxk, hfiltR, hll_l]
      · rw [hjw.2.2.1]; simp [decide_eq_true hkx, hfiltR', hlr_l]

/-- Split a `HullTree` at key `k` into `(< k, ≥ k)` in `O(height^2)` ticks. -/
def splitLt (t : HullTree n) (k : Fin n) : TimeM ℕ (HullTree n × HullTree n) :=
  match t with
  | empty => pure (empty, empty)
  | node _ _ _ l x r =>
      TimeM.tick 1 >>= fun _ ↦
        if x < k then
          r.splitLt k >>= fun p ↦
            joinWith l x p.1 >>= fun l' ↦ pure (l', p.2)
        else
          l.splitLt k >>= fun p ↦
            joinWith p.2 x r >>= fun r' ↦ pure (p.1, r')

theorem splitLt_spec (t : HullTree n) (hv : t.Valid) (k : Fin n) :
    let res := t.splitLt k
    res.time ≤ 2 * (t.height + 1) ^ 2 ∧
    res.ret.1.Valid ∧ res.ret.2.Valid ∧
    res.ret.1.toList = t.toList.filter (fun v ↦ decide (v < k)) ∧
    res.ret.2.toList = t.toList.filter (fun v ↦ decide (k ≤ v)) ∧
    res.ret.1.height ≤ t.height ∧ res.ret.2.height ≤ t.height := by
  induction t with
  | empty => simp [splitLt, Valid]
  | node ht mn mx l x r ihl ihr =>
    rcases hv with ⟨hl, hr, hht, hb1, hb2, hltL, hltR, _, _⟩
    simp only [splitLt, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
    split_ifs with hxk
    · obtain ⟨htr, hrl_v, hrr_v, hrl_l, hrr_l, hrl_h, hrr_h⟩ := ihr hr
      have hlt_rl : ∀ v ∈ (r.splitLt k).ret.1.toList, x < v := fun v hv ↦ by
        rw [hrl_l, List.mem_filter] at hv; exact hltR v hv.1
      have hjw := joinWith_spec l x (r.splitLt k).ret.1 hl hrl_v hltL hlt_rl
      have hfiltL : l.toList.filter (fun v ↦ decide (v < k)) = l.toList :=
        List.filter_eq_self.mpr fun v hv ↦ decide_eq_true (lt_trans (hltL v hv) hxk)
      have hfiltL' : l.toList.filter (fun v ↦ decide (k ≤ v)) = [] :=
        List.filter_eq_nil_iff.mpr fun v hv ↦ by
          simp only [decide_eq_true_eq, not_le]; exact lt_trans (hltL v hv) hxk
      simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure, height_node]
      have h1 : l.height + 1 ≤ ht := by omega
      have h2 : r.height + 1 ≤ ht := by omega
      refine ⟨by nlinarith [hjw.1], hjw.2.1, hrr_v, ?_, ?_, by omega, by omega⟩
      · rw [hjw.2.2.1]; simp [decide_eq_true hxk, hfiltL, hrl_l]
      · simp [decide_eq_false (not_le.mpr hxk), hfiltL', hrr_l]
    · have hkx : k ≤ x := not_lt.mp hxk
      obtain ⟨htl, hll_v, hlr_v, hll_l, hlr_l, hll_h, hlr_h⟩ := ihl hl
      have hlt_lr : ∀ v ∈ (l.splitLt k).ret.2.toList, v < x := fun v hv ↦ by
        rw [hlr_l, List.mem_filter] at hv; exact hltL v hv.1
      have hjw := joinWith_spec (l.splitLt k).ret.2 x r hlr_v hr hlt_lr hltR
      have hfiltR : r.toList.filter (fun v ↦ decide (v < k)) = [] :=
        List.filter_eq_nil_iff.mpr fun v hv ↦ by
          simp only [decide_eq_true_eq, not_lt]; exact le_of_lt (lt_of_le_of_lt hkx (hltR v hv))
      have hfiltR' : r.toList.filter (fun v ↦ decide (k ≤ v)) = r.toList :=
        List.filter_eq_self.mpr fun v hv ↦
          decide_eq_true (le_of_lt (lt_of_le_of_lt hkx (hltR v hv)))
      simp only [TimeM.time_bind, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure, height_node]
      have h1 : l.height + 1 ≤ ht := by omega
      have h2 : r.height + 1 ≤ ht := by omega
      refine ⟨by nlinarith [hjw.1], hll_v, hjw.2.1, ?_, ?_, by omega, by omega⟩
      · simp [decide_eq_false hxk, hfiltR, hll_l]
      · rw [hjw.2.2.1]; simp [decide_eq_true hkx, hfiltR', hlr_l]

/-- AVL height bound: `2 ^ (t.height / 2) ≤ t.toList.length + 1`. -/
theorem pow_half_height_le {t : HullTree n} (hv : t.Valid) :
    2 ^ (t.height / 2) ≤ t.toList.length + 1 := by
  induction t with
  | empty => simp
  | node ht mn mx l x r ihl ihr =>
    rcases hv with ⟨hl, hr, hht, hb1, hb2, _, _, _, _⟩
    have h1 := ihl hl
    have h2 := ihr hr
    simp only [height_node, toList_node, List.length_append, List.length_cons]
    by_cases h0 : ht ≤ 1
    · have : ht / 2 = 0 := by omega
      rw [this]; simp
    · have hmin : ht / 2 - 1 ≤ l.height / 2 ∧ ht / 2 - 1 ≤ r.height / 2 := by omega
      have hp1 : 2 ^ (ht / 2 - 1) ≤ 2 ^ (l.height / 2) := Nat.pow_le_pow_right (by omega) hmin.1
      have hp2 : 2 ^ (ht / 2 - 1) ≤ 2 ^ (r.height / 2) := Nat.pow_le_pow_right (by omega) hmin.2
      have hpow : 2 ^ (ht / 2) = 2 ^ (ht / 2 - 1) + 2 ^ (ht / 2 - 1) := by
        have hpos : 1 ≤ ht / 2 := by omega
        conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ]
        omega
      omega

theorem height_le_two_mul_log {t : HullTree n} (hv : t.Valid) :
    t.height ≤ 2 * Nat.log 2 (t.toList.length + 1) + 1 := by
  have hpow := pow_half_height_le hv
  have hlog : t.height / 2 ≤ Nat.log 2 (t.toList.length + 1) :=
    Nat.le_log_of_pow_le (by decide) hpow
  omega

end HullTree

end Papers.arxiv_2301_05049
