module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced 1D Segment Tree and `O((n + m) log (n + m))` 2D Dominance Sum Oracles

This module provides the near-linear orthogonal dominance query primitives used by the
covering-LP solver in `YoungLP.lean` and the near-linear square MPGSC algorithms in
`NearLinearSquares.lean`:

* `SegTree1D`: static balanced binary tree over `[lo, hi)` supporting `O(N)` construction,
  `O(log N)` point addition (`SegTree1D.add`), and `O(log N)` suffix-sum queries
  (`SegTree1D.suffixSum`).
* `domForwardSum` and `domBackwardSum`: exact `O((n + m) log (n + m))` 2D dominance
  matrix-vector and transpose-matrix-vector products (`A x` and `A^T y`) via coordinate
  compression and `SegTree1D`.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-! ### 1D Balanced Binary Segment Tree (`O(log N)` Point-Add and Suffix-Sum) -/

/-- Balanced binary tree over an integer index interval `[lo, hi)` storing real subtree sums. -/
inductive SegTree1D where
  /-- Empty interval `hi ≤ lo`. -/
  | empty
  /-- Singleton interval `[lo, lo + 1)` holding `val`. -/
  | leaf (val : ℝ)
  /-- Internal node holding the sum over `[lo, hi)` and left/right children. -/
  | node (sum : ℝ) (left right : SegTree1D)

/-- Total sum stored at the root of a `SegTree1D`. -/
@[expose] def SegTree1D.totalSum : SegTree1D → ℝ
  | .empty => 0
  | .leaf v => v
  | .node s _ _ => s

/-- Height of a `SegTree1D`. -/
@[expose] def SegTree1D.height : SegTree1D → ℕ
  | .empty => 0
  | .leaf _ => 0
  | .node _ l r => max l.height r.height + 1

/-- Structural invariant: `t` represents the function `f : ℕ → ℝ` on `[lo, hi)`. -/
def SegTree1D.Valid (lo hi : ℕ) (f : ℕ → ℝ) : SegTree1D → Prop
  | .empty => hi ≤ lo
  | .leaf v => hi = lo + 1 ∧ v = f lo
  | .node s l r =>
    lo + 1 < hi ∧
    s = ∑ i ∈ Finset.Ico lo hi, f i ∧
    SegTree1D.Valid lo ((lo + hi) / 2) f l ∧
    SegTree1D.Valid ((lo + hi) / 2) hi f r

/-- Root total sum of a valid `SegTree1D` equals the range sum over `[lo, hi)`. -/
theorem SegTree1D.Valid.totalSum_eq {lo hi : ℕ} {f : ℕ → ℝ} {t : SegTree1D}
    (hv : t.Valid lo hi f) : t.totalSum = ∑ i ∈ Finset.Ico lo hi, f i := by
  cases t with
  | empty =>
    have hle : hi ≤ lo := hv
    simp [SegTree1D.totalSum, Finset.Ico_eq_empty_of_le hle]
  | leaf v =>
    obtain ⟨hhi, rfl⟩ := hv
    simp [SegTree1D.totalSum, hhi]
  | node s l r =>
    exact hv.2.1

/-- Height of a valid `SegTree1D` on `[lo, hi)` is bounded by `⌈log₂(hi - lo)⌉`. -/
theorem SegTree1D.Valid.height_le {lo hi : ℕ} {f : ℕ → ℝ} {t : SegTree1D}
    (hv : t.Valid lo hi f) : t.height ≤ Nat.clog 2 (hi - lo) := by
  induction t generalizing lo hi with
  | empty => simp [SegTree1D.height]
  | leaf _ => simp [SegTree1D.height]
  | node s l r ihl ihr =>
    obtain ⟨hlt, _, hvl, hvr⟩ := hv
    have hl := ihl hvl
    have hr := ihr hvr
    have hn : 1 < hi - lo := by omega
    have hclog : Nat.clog 2 (hi - lo) = Nat.clog 2 ((hi - lo + 1) / 2) + 1 :=
      Nat.clog_of_one_lt (by norm_num) hn
    have hle1 : (lo + hi) / 2 - lo ≤ (hi - lo + 1) / 2 := by omega
    have hle2 : hi - (lo + hi) / 2 ≤ (hi - lo + 1) / 2 := by omega
    have hc1 : Nat.clog 2 ((lo + hi) / 2 - lo) ≤ Nat.clog 2 ((hi - lo + 1) / 2) :=
      Nat.clog_mono_right 2 hle1
    have hc2 : Nat.clog 2 (hi - (lo + hi) / 2) ≤ Nat.clog 2 ((hi - lo + 1) / 2) :=
      Nat.clog_mono_right 2 hle2
    simp only [SegTree1D.height, hclog]
    omega

/-- Build an all-zero `SegTree1D` over `[lo, hi)` in `O(hi - lo)` steps. -/
def SegTree1D.build (lo hi : ℕ) : TimeM ℕ SegTree1D :=
  if h1 : hi ≤ lo then tickRet .empty
  else if h2 : hi = lo + 1 then tickRet (.leaf 0)
  else do
    let mid := (lo + hi) / 2
    let l ← SegTree1D.build lo mid
    let r ← SegTree1D.build mid hi
    tickRet (.node 0 l r)
termination_by hi - lo
decreasing_by all_goals omega

/-- Correctness and linear step bound of `SegTree1D.build`. -/
theorem SegTree1D.build_spec (lo hi : ℕ) :
    (SegTree1D.build lo hi).ret.Valid lo hi (fun _ ↦ 0) ∧
    (SegTree1D.build lo hi).time ≤ 2 * (hi - lo) + 1 := by
  have hmain : ∀ (m a b : ℕ), b - a = m →
      (SegTree1D.build a b).ret.Valid a b (fun _ ↦ 0) ∧
      (SegTree1D.build a b).time ≤ if a < b then 2 * (b - a) - 1 else 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a b hba
      rw [SegTree1D.build]
      by_cases h1 : b ≤ a
      · have hna : ¬ a < b := by omega
        simp only [h1, ↓reduceDIte, hna, ↓reduceIte, ret_tickRet, time_tickRet]
        exact ⟨h1, le_rfl⟩
      · by_cases h2 : b = a + 1
        · subst h2
          have h1' : ¬ (a + 1 ≤ a) := by omega
          have ha : a < a + 1 := by omega
          simp only [h1', ↓reduceDIte, ha, ↓reduceIte, ret_tickRet, time_tickRet]
          exact ⟨⟨rfl, rfl⟩, by omega⟩
        · have ha : a < b := by omega
          have hl1 : a < (a + b) / 2 := by omega
          have hr1 : (a + b) / 2 < b := by omega
          have ihl := ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) rfl
          have ihr := ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b rfl
          simp only [h1, h2, ↓reduceDIte, ha, ↓reduceIte, TimeM.ret_bind, ret_tickRet,
            TimeM.time_bind, time_tickRet]
          refine ⟨⟨by omega, by simp, ihl.1, ihr.1⟩, ?_⟩
          have htl : (SegTree1D.build a ((a + b) / 2)).time ≤ 2 * ((a + b) / 2 - a) - 1 := by
            simpa [hl1] using ihl.2
          have htr : (SegTree1D.build ((a + b) / 2) b).time ≤ 2 * (b - (a + b) / 2) - 1 := by
            simpa [hr1] using ihr.2
          omega
  obtain ⟨hv, ht⟩ := hmain (hi - lo) lo hi rfl
  refine ⟨hv, ht.trans ?_⟩
  split_ifs <;> omega

/-- Point addition: add `δ` at index `idx` in `O(log N)` steps. -/
def SegTree1D.add (lo hi idx : ℕ) (δ : ℝ) : SegTree1D → TimeM ℕ SegTree1D
  | .empty => tickRet .empty
  | .leaf v => tickRet (.leaf (if idx = lo then v + δ else v))
  | .node _ l r =>
    let mid := (lo + hi) / 2
    if idx < mid then do
      let l' ← SegTree1D.add lo mid idx δ l
      tickRet (.node (l'.totalSum + r.totalSum) l' r)
    else do
      let r' ← SegTree1D.add mid hi idx δ r
      tickRet (.node (l.totalSum + r'.totalSum) l r')

/-- Correctness and logarithmic step bound of `SegTree1D.add`. -/
theorem SegTree1D.add_spec {lo hi : ℕ} {f : ℕ → ℝ} {t : SegTree1D}
    (hv : t.Valid lo hi f) (idx : ℕ) (δ : ℝ) :
    (t.add lo hi idx δ).ret.Valid lo hi (fun i ↦ f i + if idx = i then δ else 0) ∧
    (t.add lo hi idx δ).time ≤ t.height + 1 := by
  induction t generalizing lo hi with
  | empty =>
    simp only [SegTree1D.add, ret_tickRet, time_tickRet, SegTree1D.height]
    exact ⟨hv, by omega⟩
  | leaf v =>
    obtain ⟨hhi, rfl⟩ := hv
    simp only [SegTree1D.add, ret_tickRet, time_tickRet, SegTree1D.height]
    refine ⟨⟨hhi, ?_⟩, by omega⟩
    by_cases h : idx = lo <;> simp [h]
  | node s l r ihl ihr =>
    obtain ⟨hlt, _, hvl, hvr⟩ := hv
    have hmid1 : lo ≤ (lo + hi) / 2 := by omega
    have hmid2 : (lo + hi) / 2 ≤ hi := by omega
    let f' : ℕ → ℝ := fun i ↦ f i + if idx = i then δ else 0
    have hsplit : ∑ i ∈ Finset.Ico lo hi, f' i =
        (∑ i ∈ Finset.Ico lo ((lo + hi) / 2), f' i) +
          (∑ i ∈ Finset.Ico ((lo + hi) / 2) hi, f' i) :=
      (Finset.sum_Ico_consecutive f' hmid1 hmid2).symm
    have hno_right : idx < (lo + hi) / 2 →
        ∀ i ∈ Finset.Ico ((lo + hi) / 2) hi, f' i = f i := fun hlt' i hi' ↦ by
      have : (lo + hi) / 2 ≤ i := (Finset.mem_Ico.mp hi').1
      simp only [f', show idx ≠ i by omega, ↓reduceIte, add_zero]
    have hno_left : ¬ idx < (lo + hi) / 2 →
        ∀ i ∈ Finset.Ico lo ((lo + hi) / 2), f' i = f i := fun hge' i hi' ↦ by
      have : i < (lo + hi) / 2 := (Finset.mem_Ico.mp hi').2
      simp only [f', show idx ≠ i by omega, ↓reduceIte, add_zero]
    have hvalid_congr : ∀ {a b : ℕ} {g₁ g₂ : ℕ → ℝ} {u : SegTree1D},
        u.Valid a b g₁ → (∀ i ∈ Finset.Ico a b, g₁ i = g₂ i) → u.Valid a b g₂ := by
      intro a b g₁ g₂ u
      induction u generalizing a b with
      | empty => intro hu _; exact hu
      | leaf v =>
        intro ⟨hb, hv'⟩ hEq
        exact ⟨hb, hv'.trans (hEq a (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))⟩
      | node s' l' r' il' ir' =>
        intro ⟨hb, hs', hl', hr'⟩ hEq
        refine ⟨hb, hs'.trans (Finset.sum_congr rfl hEq),
          il' hl' (fun i hi' ↦ hEq i (Finset.mem_Ico.mpr
            ⟨(Finset.mem_Ico.mp hi').1, (Finset.mem_Ico.mp hi').2.trans_le (by omega)⟩)),
          ir' hr' (fun i hi' ↦ hEq i (Finset.mem_Ico.mpr
            ⟨le_trans (by omega) (Finset.mem_Ico.mp hi').1, (Finset.mem_Ico.mp hi').2⟩))⟩
    by_cases hidx : idx < (lo + hi) / 2
    · obtain ⟨hvl', htl'⟩ := ihl hvl
      have hvr' : r.Valid ((lo + hi) / 2) hi f' :=
        hvalid_congr hvr (fun i hi' ↦ (hno_right hidx i hi').symm)
      simp only [SegTree1D.add, hidx, ↓reduceIte, TimeM.ret_bind, ret_tickRet, TimeM.time_bind,
        time_tickRet, SegTree1D.height]
      refine ⟨⟨hlt, ?_, hvl', hvr'⟩, by omega⟩
      rw [hvl'.totalSum_eq, hvr'.totalSum_eq, hsplit]
    · obtain ⟨hvr', htr'⟩ := ihr hvr
      have hvl' : l.Valid lo ((lo + hi) / 2) f' :=
        hvalid_congr hvl (fun i hi' ↦ (hno_left hidx i hi').symm)
      simp only [SegTree1D.add, hidx, ↓reduceIte, TimeM.ret_bind, ret_tickRet, TimeM.time_bind,
        time_tickRet, SegTree1D.height]
      refine ⟨⟨hlt, ?_, hvl', hvr'⟩, by omega⟩
      rw [hvl'.totalSum_eq, hvr'.totalSum_eq, hsplit]

/-- Suffix sum over `[max lo q, hi)` in `O(log N)` steps (one path down the tree). -/
def SegTree1D.suffixSum (lo hi q : ℕ) : SegTree1D → TimeM ℕ ℝ
  | .empty => tickRet 0
  | .leaf v => tickRet (if q ≤ lo then v else 0)
  | .node s l r =>
    if hi ≤ q then tickRet 0
    else if q ≤ lo then tickRet s
    else
      let mid := (lo + hi) / 2
      if mid ≤ q then
        SegTree1D.suffixSum mid hi q r
      else do
        let sl ← SegTree1D.suffixSum lo mid q l
        tickRet (sl + r.totalSum)

/-- Correctness and logarithmic step bound of `SegTree1D.suffixSum`. -/
theorem SegTree1D.suffixSum_spec {lo hi : ℕ} {f : ℕ → ℝ} {t : SegTree1D}
    (hv : t.Valid lo hi f) (q : ℕ) :
    (t.suffixSum lo hi q).ret = ∑ i ∈ Finset.Ico (max lo q) hi, f i ∧
    (t.suffixSum lo hi q).time ≤ t.height + 1 := by
  induction t generalizing lo hi with
  | empty =>
    have hle : hi ≤ lo := hv
    have hmax : hi ≤ max lo q := hle.trans (le_max_left _ _)
    simp [SegTree1D.suffixSum, SegTree1D.height, Finset.Ico_eq_empty_of_le hmax]
  | leaf v =>
    obtain ⟨hhi, rfl⟩ := hv
    simp only [SegTree1D.suffixSum, ret_tickRet, time_tickRet, SegTree1D.height]
    refine ⟨?_, by omega⟩
    by_cases hq : q ≤ lo
    · simp [hq, hhi]
    · have hmax : hi ≤ max lo q := by omega
      simp [hq, Finset.Ico_eq_empty_of_le hmax]
  | node s l r ihl ihr =>
    obtain ⟨hlt, hs, hvl, hvr⟩ := hv
    simp only [SegTree1D.suffixSum, SegTree1D.height]
    split_ifs with h1 h2 h3
    · have hmax : hi ≤ max lo q := h1.trans (le_max_right _ _)
      simp [Finset.Ico_eq_empty_of_le hmax]
    · simp [max_eq_left h2, hs]
    · obtain ⟨hret, htm⟩ := ihr hvr
      refine ⟨?_, by omega⟩
      have heq1 : max lo q = q := max_eq_right (by omega)
      have heq2 : max ((lo + hi) / 2) q = q := max_eq_right h3
      rw [hret, heq1, heq2]
    · obtain ⟨hret, htm⟩ := ihl hvl
      simp only [TimeM.ret_bind, ret_tickRet, TimeM.time_bind, time_tickRet]
      refine ⟨?_, by omega⟩
      rw [hret, hvr.totalSum_eq]
      have heq1 : max lo q = q := max_eq_right (by omega)
      rw [heq1]
      exact Finset.sum_Ico_consecutive f (by omega : q ≤ (lo + hi) / 2)
        (by omega : (lo + hi) / 2 ≤ hi)

/-! ### `O((n + m) log (n + m))` 2D Dominance Forward and Backward Sum Oracles -/

/-- Event emitted during the 2D dominance sweep. -/
private inductive DomEvent where
  /-- Quadrant insertion with `x`-coordinate, compressed `y`-rank, and weight. -/
  | quad (qx : ℝ) (yrank : ℕ) (w : ℝ)
  /-- Point query with original point index, `x`-coordinate, and compressed `y`-rank. -/
  | pt (idx : ℕ) (px : ℝ) (yrank : ℕ)

private def DomEvent.xKey : DomEvent → ℝ ×ₗ Bool
  | .quad qx _ _ => toLex (-qx, false)
  | .pt _ px _ => toLex (-px, true)

private def timeZipIdxAux {α : Type} : ℕ → List α → TimeM ℕ (List (ℕ × α))
  | _, [] => pure []
  | k, a :: l => do
    let rest ← timeZipIdxAux (k + 1) l
    TimeM.tick 1
    return (k, a) :: rest

private theorem length_timeZipIdxAux {α : Type} (k : ℕ) (l : List α) :
    (timeZipIdxAux k l).ret.length = l.length := by
  induction l generalizing k with
  | nil => simp [timeZipIdxAux]
  | cons a l ih => simp [timeZipIdxAux, ih]

private theorem timeZipIdxAux_spec {α : Type} (k : ℕ) (l : List α) :
    (timeZipIdxAux k l).ret.length = l.length ∧
    (∀ (i : ℕ) (hi : i < l.length),
      (timeZipIdxAux k l).ret[i]'(by rw [length_timeZipIdxAux]; exact hi) = (k + i, l[i])) ∧
    (timeZipIdxAux k l).time = l.length := by
  induction l generalizing k with
  | nil => simp [timeZipIdxAux]
  | cons a l ih =>
    obtain ⟨hlen, hget, htm⟩ := ih (k + 1)
    have hlen' : (timeZipIdxAux k (a :: l)).ret.length = l.length + 1 := by
      simp [timeZipIdxAux, hlen]
    refine ⟨hlen', fun i hi ↦ ?_, by simp [timeZipIdxAux, htm]⟩
    cases i with
    | zero => simp [timeZipIdxAux]
    | succ i =>
      simp only [timeZipIdxAux, TimeM.ret_bind, TimeM.ret_pure, List.getElem_cons_succ]
      have hg := hget i (by simp at hi; omega)
      have hadd : k + 1 + i = k + (i + 1) := by omega
      simpa [hadd] using hg

/-- Local step-counted fold for `domForwardSum` so step counts unfold directly. -/
private def timeFoldlSeg {α β : Type} (f : β → α → TimeM ℕ β) : β → List α → TimeM ℕ β
  | acc, [] => pure acc
  | acc, a :: l => do
    let acc' ← f acc a
    TimeM.tick 1
    timeFoldlSeg f acc' l

private theorem ret_timeFoldlSeg {α β : Type} (f : β → α → TimeM ℕ β) (acc : β) (l : List α) :
    (timeFoldlSeg f acc l).ret = l.foldl (fun b a ↦ (f b a).ret) acc := by
  induction l generalizing acc with
  | nil => simp [timeFoldlSeg]
  | cons a l ih => simp [timeFoldlSeg, ih]

private def domMkEvent (pts : List (ℝ × ℝ)) (wQuads : List ((ℝ × ℝ) × ℝ))
    (p : ℕ × (Fin pts.length ⊕ Fin wQuads.length)) : TimeM ℕ DomEvent :=
  match p.2 with
  | Sum.inl i => tickRet (DomEvent.pt i.1 pts[i].1 p.1)
  | Sum.inr j => tickRet (DomEvent.quad wQuads[j].1.1 p.1 wQuads[j].2)

private def domStep (N : ℕ) (st : SegTree1D × List (ℕ × ℝ)) (ev : DomEvent) :
    TimeM ℕ (SegTree1D × List (ℕ × ℝ)) :=
  match ev with
  | .quad _ r w => do
    let t' ← st.1.add 0 N r w
    tickRet (t', st.2)
  | .pt idx _ r => do
    let v ← st.1.suffixSum 0 N r
    tickRet (st.1, (idx, v) :: st.2)

/-- Step-counted exact 2D dominance forward sum `A x`: for `pts : List (ℝ × ℝ)` and weighted
quadrants `wQuads : List ((ℝ × ℝ) × ℝ)`, returns `cov : List ℝ` of length `pts.length` with
`cov[i] = ∑ j, if pts[i].1 ≤ wQuads[j].1.1 ∧ pts[i].2 ≤ wQuads[j].1.2 then wQuads[j].2 else 0`
in `O((n + m) log (n + m))` steps. -/
noncomputable def domForwardSum (pts : List (ℝ × ℝ)) (wQuads : List ((ℝ × ℝ) × ℝ)) :
    TimeM ℕ (List ℝ) := do
  let n := pts.length
  let m := wQuads.length
  let N := n + m
  let yItems : List (Fin n ⊕ Fin m) :=
    (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr
  let yKey : (Fin n ⊕ Fin m) → ℝ ×ₗ Bool := fun
    | Sum.inl i => toLex (pts[i].2, false)
    | Sum.inr j => toLex (wQuads[j].1.2, true)
  let ySorted ← timeSortByKey yKey yItems
  let yRanked ← timeZipIdxAux 0 ySorted
  let xEvents ← timeMap (domMkEvent pts wQuads) yRanked
  let xSorted ← timeSortByKey DomEvent.xKey xEvents
  let initTree ← SegTree1D.build 0 N
  let res ← timeFoldlSeg (domStep N) (initTree, []) xSorted
  let outSorted ← timeSortByKey Prod.fst res.2
  timeMap (fun p ↦ tickRet p.2) outSorted

/-- Correctness and `O((n + m) log (n + m))` time bound of `domForwardSum`. -/
theorem domForwardSum_spec (pts : List (ℝ × ℝ)) (wQuads : List ((ℝ × ℝ) × ℝ)) :
    let cov := (domForwardSum pts wQuads).ret
    ∃ hlen : cov.length = pts.length,
      (∀ i : Fin pts.length,
        cov[i.1]'(by rw [hlen]; exact i.2) =
          ∑ j : Fin wQuads.length,
            if pts[i].1 ≤ wQuads[j].1.1 ∧ pts[i].2 ≤ wQuads[j].1.2 then wQuads[j].2 else 0) ∧
      (domForwardSum pts wQuads).time ≤
        14 * ((pts.length + wQuads.length) * Nat.clog 2 (pts.length + wQuads.length) +
          (pts.length + wQuads.length)) + 5 := by
  classical
  set n := pts.length
  set m := wQuads.length
  set N := n + m
  let yItems : List (Fin n ⊕ Fin m) :=
    (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr
  let yKey : (Fin n ⊕ Fin m) → ℝ ×ₗ Bool := fun
    | Sum.inl i => toLex (pts[i].2, false)
    | Sum.inr j => toLex (wQuads[j].1.2, true)
  set ySorted := (timeSortByKey yKey yItems).ret
  set yRanked := (timeZipIdxAux 0 ySorted).ret
  let mkEvent : ℕ × (Fin n ⊕ Fin m) → DomEvent := fun p ↦
    match p.2 with
    | Sum.inl i => DomEvent.pt i.1 pts[i].1 p.1
    | Sum.inr j => DomEvent.quad wQuads[j].1.1 p.1 wQuads[j].2
  set xEvents := yRanked.map mkEvent
  set xSorted := (timeSortByKey DomEvent.xKey xEvents).ret
  have hyItems_len : yItems.length = N := by simp [yItems, N]
  have hyItems_nd : yItems.Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange n).map Sum.inl_injective,
      (List.nodup_finRange m).map Sum.inr_injective, ?_⟩
    intro x hx y hy hEq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    cases hEq
  have hyPerm : ySorted.Perm yItems := timeSortByKey_perm yKey yItems
  have hySort : ySorted.Pairwise (fun a b ↦ yKey a ≤ yKey b) := timeSortByKey_sorted yKey yItems
  have hySorted_len : ySorted.length = N := hyPerm.length_eq.trans hyItems_len
  have hySorted_nd : ySorted.Nodup := hyPerm.nodup_iff.mpr hyItems_nd
  have hyZip := timeZipIdxAux_spec 0 ySorted
  have hyRanked_len : yRanked.length = N := hyZip.1.trans hySorted_len
  -- Every `i : Fin n` and `j : Fin m` has a unique rank in `ySorted`.
  have hex_rank : ∀ a : Fin n ⊕ Fin m, ∃ r : Fin N, ySorted[r.1]'(by omega) = a := by
    intro a
    have ha : a ∈ ySorted := hyPerm.mem_iff.mpr (by
      cases a with
      | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    obtain ⟨r, hr, hget⟩ := List.getElem_of_mem ha
    exact ⟨⟨r, by omega⟩, hget⟩
  choose rankOf hrankOf using hex_rank
  have hrank_inj : Function.Injective rankOf := fun a b hEq ↦ by
    have h1 := hrankOf a
    have h2 := hrankOf b
    rw [hEq] at h1
    exact h1.symm.trans h2
  have hrank_y_iff : ∀ (i : Fin n) (j : Fin m),
      pts[i].2 ≤ wQuads[j].1.2 ↔ (rankOf (Sum.inl i)).1 ≤ (rankOf (Sum.inr j)).1 := by
    intro i j
    have hne : (rankOf (Sum.inl i)).1 ≠ (rankOf (Sum.inr j)).1 := fun h ↦ by
      have : Sum.inl i = (Sum.inr j : Fin n ⊕ Fin m) := hrank_inj (Fin.ext h)
      cases this
    have hpw := List.pairwise_iff_getElem.mp hySort
    constructor
    · intro hle
      by_contra hgt
      have hlt : (rankOf (Sum.inr j)).1 < (rankOf (Sum.inl i)).1 := by omega
      have hkey := hpw (rankOf (Sum.inr j)).1 (rankOf (Sum.inl i)).1
        (by omega) (by omega) hlt
      rw [hrankOf (Sum.inr j), hrankOf (Sum.inl i)] at hkey
      dsimp only [yKey] at hkey
      rcases Prod.Lex.le_iff.mp hkey with hlt' | ⟨_, hbf⟩
      · simp only [ofLex_toLex] at hlt'; linarith
      · simp only [ofLex_toLex] at hbf; exact absurd hbf (by decide)
    · intro hle
      have hlt : (rankOf (Sum.inl i)).1 < (rankOf (Sum.inr j)).1 := by omega
      have hkey := hpw (rankOf (Sum.inl i)).1 (rankOf (Sum.inr j)).1
        (by omega) (by omega) hlt
      rw [hrankOf (Sum.inl i), hrankOf (Sum.inr j)] at hkey
      dsimp only [yKey] at hkey
      rcases Prod.Lex.le_iff.mp hkey with hlt' | ⟨heq', _⟩
      · simp only [ofLex_toLex] at hlt'; exact hlt'.le
      · simp only [ofLex_toLex] at heq'; exact heq'.le
  -- Map `xSorted` via bijection back to `(Fin n ⊕ Fin m)`!
  let evOf : Fin n ⊕ Fin m → DomEvent := fun
    | Sum.inl i => DomEvent.pt i.1 pts[i].1 (rankOf (Sum.inl i)).1
    | Sum.inr j => DomEvent.quad wQuads[j].1.1 (rankOf (Sum.inr j)).1 wQuads[j].2
  have hxEvents_eq : xEvents = ySorted.map evOf := by
    refine List.ext_getElem (by simp [xEvents, hyRanked_len, hySorted_len]) fun idx h1 h2 ↦ ?_
    have hidxN : idx < ySorted.length := by
      have h1' : idx < yRanked.length := by simpa [xEvents] using h1
      omega
    have hget : yRanked[idx]'(by omega) = (0 + idx, ySorted[idx]) := hyZip.2.1 idx hidxN
    have hrk : rankOf ySorted[idx] = ⟨idx, by omega⟩ := by
      have hnd := List.nodup_iff_injective_getElem.mp hySorted_nd
      have heq := hrankOf ySorted[idx]
      have hinj := @hnd ⟨(rankOf ySorted[idx]).1, by omega⟩ ⟨idx, hidxN⟩ heq
      exact Fin.ext (by simpa using congrArg Fin.val hinj)
    simp only [xEvents, List.getElem_map]
    rw [hget, zero_add]
    cases hy : ySorted[idx] with
    | inl i =>
      have hr : (rankOf (Sum.inl i)).1 = idx := by rw [← hy, hrk]
      simp [mkEvent, evOf, hr]
    | inr j =>
      have hr : (rankOf (Sum.inr j)).1 = idx := by rw [← hy, hrk]
      simp [mkEvent, evOf, hr]
  have hxPerm : xSorted.Perm xEvents := timeSortByKey_perm DomEvent.xKey xEvents
  have hxSort : xSorted.Pairwise (fun a b ↦ a.xKey ≤ b.xKey) :=
    timeSortByKey_sorted DomEvent.xKey xEvents
  -- Index `xSorted` via `evOf ∘ perm` (every `a : Fin n ⊕ Fin m` occurs once in `xSorted`!).
  have hperm_items : xSorted.Perm (yItems.map evOf) :=
    hxPerm.trans (hxEvents_eq ▸ hyPerm.map evOf)
  have hevOf_inj : Function.Injective evOf := fun a b hEq ↦ by
    cases a <;> cases b <;>
      simp only [evOf, DomEvent.pt.injEq, DomEvent.quad.injEq, reduceCtorEq] at hEq
    · exact congrArg Sum.inl (Fin.ext hEq.1)
    · exact hrank_inj (Fin.ext hEq.2.1)
  have hxSorted_nd : xSorted.Nodup :=
    hperm_items.nodup_iff.mpr (hyItems_nd.map hevOf_inj)
  have hxSorted_len : xSorted.length = N := by
    rw [hperm_items.length_eq, List.length_map, hyItems_len]
  -- Track the fold over `xSorted`: after processing prefix `pre`, tree holds all `quad`s in `pre`,
  -- and `out` holds `(i, val)` for every `pt i` in `pre` with the exact suffix sum.
  let treeFunc : List DomEvent → ℕ → ℝ := fun pre r ↦
    ∑ j : Fin m, if evOf (Sum.inr j) ∈ pre ∧ (rankOf (Sum.inr j)).1 = r then wQuads[j].2 else 0
  have hfold_inv : ∀ (pre suf : List DomEvent) (st : SegTree1D × List (ℕ × ℝ)),
      pre ++ suf = xSorted →
      st.1.Valid 0 N (treeFunc pre) →
      (∀ p ∈ st.2, ∃ i : Fin n, evOf (Sum.inl i) ∈ pre ∧ p.1 = i.1 ∧
        p.2 = ∑ j : Fin m,
          if pts[i].1 ≤ wQuads[j].1.1 ∧ pts[i].2 ≤ wQuads[j].1.2 then wQuads[j].2 else 0) →
      (∀ i : Fin n, evOf (Sum.inl i) ∈ pre → ∃ v, (i.1, v) ∈ st.2) →
      (st.2.map Prod.fst).Nodup →
      let fin := suf.foldl (fun s ev ↦ (domStep N s ev).ret) st
      (∀ p ∈ fin.2, ∃ i : Fin n, p.1 = i.1 ∧
        p.2 = ∑ j : Fin m,
          if pts[i].1 ≤ wQuads[j].1.1 ∧ pts[i].2 ≤ wQuads[j].1.2 then wQuads[j].2 else 0) ∧
      (∀ i : Fin n, ∃ v, (i.1, v) ∈ fin.2) ∧
      (fin.2.map Prod.fst).Nodup ∧
      (timeFoldlSeg (domStep N) st suf).time ≤ suf.length * (Nat.clog 2 N + 4) := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro st hcat _ hout hcov hnd
      rw [List.append_nil] at hcat
      refine ⟨fun p hp ↦ ?_, fun i ↦ hcov i ?_, hnd, by simp [timeFoldlSeg]⟩
      · obtain ⟨i, _, h1, h2⟩ := hout p hp
        exact ⟨i, h1, h2⟩
      · rw [hcat, hperm_items.mem_iff]
        exact List.mem_map.mpr ⟨Sum.inl i,
          List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩), rfl⟩
    | cons ev rest ih =>
      intro st hcat hval hout hcov hnd
      have hht : st.1.height ≤ Nat.clog 2 N := by simpa using hval.height_le
      have hmul_step : (rest.length + 1) * (Nat.clog 2 N + 4) =
          (Nat.clog 2 N + 4) + rest.length * (Nat.clog 2 N + 4) := by ring
      have hev_mem : ev ∈ xSorted := by rw [← hcat]; simp
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp (hperm_items.mem_iff.mp hev_mem)
      have hev_not_pre : evOf a ∉ pre := by
        have hnd' := hcat ▸ hxSorted_nd
        rw [List.nodup_append] at hnd'
        intro hmem
        exact hnd'.2.2 (evOf a) hmem (evOf a) (List.mem_cons_self ..) rfl
      cases a with
      | inr j₀ =>
        -- `evOf (Sum.inr j₀)` is a quad: adds `wQuads[j₀].2` at rank `(rankOf (Sum.inr j₀)).1`.
        have hadd := st.1.add_spec hval (rankOf (Sum.inr j₀)).1 wQuads[j₀].2
        have hfunc_eq : (fun r ↦ treeFunc pre r +
            if (rankOf (Sum.inr j₀)).1 = r then wQuads[j₀].2 else 0) =
            treeFunc (pre ++ [evOf (Sum.inr j₀)]) := by
          funext r
          simp only [treeFunc, List.mem_append, List.mem_singleton]
          have hterm : ∀ j : Fin m,
              (if (evOf (Sum.inr j) ∈ pre ∨ evOf (Sum.inr j) = evOf (Sum.inr j₀)) ∧
                  (rankOf (Sum.inr j)).1 = r then wQuads[j].2 else 0) =
              (if evOf (Sum.inr j) ∈ pre ∧ (rankOf (Sum.inr j)).1 = r then wQuads[j].2 else 0) +
              (if j = j₀ ∧ (rankOf (Sum.inr j₀)).1 = r then wQuads[j₀].2 else 0) := by
            intro j
            by_cases hj : j = j₀
            · subst hj
              simp only [true_and, hev_not_pre, false_and, ↓reduceIte, zero_add, or_true]
            · have hne_ev : evOf (Sum.inr j) ≠ evOf (Sum.inr j₀) := fun h ↦
                hj (Sum.inr.inj (hevOf_inj h))
              simp [hj, hne_ev]
          have hsum_j0 : (∑ j : Fin m,
              if j = j₀ ∧ (rankOf (Sum.inr j₀)).1 = r then wQuads[j₀].2 else 0) =
              if (rankOf (Sum.inr j₀)).1 = r then wQuads[j₀].2 else 0 := by
            by_cases hr : (rankOf (Sum.inr j₀)).1 = r <;> simp [hr]
          rw [← hsum_j0, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ (hterm j).symm
        have hval' : (domStep N st (evOf (Sum.inr j₀))).ret.1.Valid 0 N
            (treeFunc (pre ++ [evOf (Sum.inr j₀)])) := by
          rw [← hfunc_eq]
          simpa [domStep, evOf] using hadd.1
        have hstep_snd : (domStep N st (evOf (Sum.inr j₀))).ret.2 = st.2 := by
          simp [domStep, evOf]
        have hih := ih (pre ++ [evOf (Sum.inr j₀)]) (domStep N st (evOf (Sum.inr j₀))).ret
          (by simpa [List.append_assoc] using hcat) hval'
          (fun p hp ↦ by
            rw [hstep_snd] at hp
            obtain ⟨i, hi, h1, h2⟩ := hout p hp
            exact ⟨i, List.mem_append_left _ hi, h1, h2⟩)
          (fun i hi ↦ by
            rw [hstep_snd]
            rcases List.mem_append.mp hi with hpre | hsing
            · exact hcov i hpre
            · simp only [List.mem_singleton] at hsing
              exact (Sum.inl_ne_inr (hevOf_inj hsing)).elim)
          (by rwa [hstep_snd])
        refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_⟩
        have hst : (domStep N st (evOf (Sum.inr j₀))).time ≤ Nat.clog 2 N + 3 := by
          simp only [domStep, evOf, TimeM.time_bind, time_tickRet]
          omega
        simp only [timeFoldlSeg, TimeM.time_bind, TimeM.time_tick, List.length_cons]
        have htm := hih.2.2.2
        omega
      | inl i₀ =>
        -- `evOf (Sum.inl i₀)` is a point: query `suffixSum 0 N (rankOf (Sum.inl i₀)).1`.
        have hsuf := st.1.suffixSum_spec hval (rankOf (Sum.inl i₀)).1
        -- Show `j` is in `pre` iff `pts[i₀].1 ≤ wQuads[j].1.1`!
        have hj_in_pre_iff : ∀ j : Fin m,
            evOf (Sum.inr j) ∈ pre ↔ pts[i₀].1 ≤ wQuads[j].1.1 := by
          intro j
          have hpw := List.pairwise_append.mp (hcat ▸ hxSort)
          constructor
          · intro hmem
            have hle := hpw.2.2 (evOf (Sum.inr j)) hmem (evOf (Sum.inl i₀)) (List.mem_cons_self ..)
            simp only [evOf, DomEvent.xKey] at hle
            rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
            · simp only [ofLex_toLex] at hlt; linarith
            · simp only [ofLex_toLex] at heq; linarith
          · intro hle_x
            by_contra hnot
            have hmem_all : evOf (Sum.inr j) ∈ pre ++ evOf (Sum.inl i₀) :: rest := by
              rw [hcat, hperm_items.mem_iff]
              exact List.mem_map.mpr ⟨Sum.inr j,
                List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩), rfl⟩
            have hmem_rest : evOf (Sum.inr j) ∈ rest := by
              rcases List.mem_append.mp hmem_all with h1 | h2
              · exact (hnot h1).elim
              · rcases List.mem_cons.mp h2 with hEq | h3
                · exact (Sum.inr_ne_inl (hevOf_inj hEq)).elim
                · exact h3
            have hle := (List.pairwise_cons.mp hpw.2.1).1 (evOf (Sum.inr j)) hmem_rest
            simp only [evOf, DomEvent.xKey] at hle
            rcases Prod.Lex.le_iff.mp hle with hlt | ⟨_, hbf⟩
            · simp only [ofLex_toLex] at hlt; linarith
            · simp only [ofLex_toLex] at hbf; exact absurd hbf (by decide)
        -- Evaluate the suffix sum!
        have hval_eq : (st.1.suffixSum 0 N (rankOf (Sum.inl i₀)).1).ret =
            ∑ j : Fin m,
              if pts[i₀].1 ≤ wQuads[j].1.1 ∧ pts[i₀].2 ≤ wQuads[j].1.2 then wQuads[j].2 else 0 := by
          rw [hsuf.1, Nat.zero_max]
          simp only [treeFunc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [hj_in_pre_iff j, hrank_y_iff i₀ j]
          have hrj_lt : (rankOf (Sum.inr j)).1 < N := (rankOf (Sum.inr j)).2
          by_cases hcond : pts[i₀].1 ≤ wQuads[j].1.1 ∧
              (rankOf (Sum.inl i₀)).1 ≤ (rankOf (Sum.inr j)).1
          · have hmemIco : (rankOf (Sum.inr j)).1 ∈ Finset.Ico (rankOf (Sum.inl i₀)).1 N :=
              Finset.mem_Ico.mpr ⟨hcond.2, hrj_lt⟩
            simp only [hcond, and_self, ↓reduceIte, true_and]
            rw [Finset.sum_ite_eq _ (rankOf (Sum.inr j)).1 (fun _ ↦ wQuads[j].2)]
            simp [hmemIco]
          · simp only [hcond, ↓reduceIte]
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hr_ge : (rankOf (Sum.inl i₀)).1 ≤ r := (Finset.mem_Ico.mp hr).1
            split_ifs with h2
            · exact (hcond ⟨h2.1, h2.2 ▸ hr_ge⟩).elim
            · rfl
        have hfunc_same : treeFunc (pre ++ [evOf (Sum.inl i₀)]) = treeFunc pre := by
          funext r
          simp only [treeFunc, List.mem_append, List.mem_singleton]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hne : evOf (Sum.inr j) ≠ evOf (Sum.inl i₀) := fun h ↦
            Sum.inr_ne_inl (hevOf_inj h)
          simp [hne]
        have hnot_idx : i₀.1 ∉ st.2.map Prod.fst := by
          intro hmem
          obtain ⟨p, hp, hp1⟩ := List.mem_map.mp hmem
          obtain ⟨i', hi', hi1, _⟩ := hout p hp
          have heq : i' = i₀ := Fin.ext (hi1.symm.trans hp1)
          exact hev_not_pre (heq ▸ hi')
        have hval' : (domStep N st (evOf (Sum.inl i₀))).ret.1.Valid 0 N
            (treeFunc (pre ++ [evOf (Sum.inl i₀)])) := by
          rw [hfunc_same]; simpa [domStep, evOf] using hval
        have hih := ih (pre ++ [evOf (Sum.inl i₀)]) (domStep N st (evOf (Sum.inl i₀))).ret
          (by simpa [List.append_assoc] using hcat) hval'
          (fun p hp ↦ by
            simp only [domStep, evOf, TimeM.ret_bind, ret_tickRet, List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact ⟨i₀, by simp, rfl, hval_eq⟩
            · obtain ⟨i, hi, h1, h2⟩ := hout p hp
              exact ⟨i, List.mem_append_left _ hi, h1, h2⟩)
          (fun i hi ↦ by
            simp only [domStep, evOf, TimeM.ret_bind, ret_tickRet, List.mem_cons]
            rcases List.mem_append.mp hi with hpre | hsing
            · obtain ⟨v, hv⟩ := hcov i hpre
              exact ⟨v, Or.inr hv⟩
            · simp only [List.mem_singleton] at hsing
              have : i = i₀ := Sum.inl.inj (hevOf_inj hsing)
              subst this
              exact ⟨_, Or.inl rfl⟩)
          (by
            simp only [domStep, evOf, TimeM.ret_bind, ret_tickRet, List.map_cons, List.nodup_cons]
            exact ⟨hnot_idx, hnd⟩)
        refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_⟩
        have hst : (domStep N st (evOf (Sum.inl i₀))).time ≤ Nat.clog 2 N + 3 := by
          simp only [domStep, evOf, TimeM.time_bind, time_tickRet]
          omega
        simp only [timeFoldlSeg, TimeM.time_bind, TimeM.time_tick, List.length_cons]
        have htm := hih.2.2.2
        omega
  -- Apply `hfold_inv` to `pre = []`, `suf = xSorted`, `st = (initTree, [])`.
  have hbuild := SegTree1D.build_spec 0 N
  have htree0 : (SegTree1D.build 0 N).ret.Valid 0 N (treeFunc []) := by
    have : treeFunc [] = fun _ ↦ 0 := by funext r; simp [treeFunc]
    rw [this]; exact hbuild.1
  have hfin := hfold_inv [] xSorted ((SegTree1D.build 0 N).ret, []) rfl htree0
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) List.nodup_nil
  set resList := (xSorted.foldl (fun s ev ↦ (domStep N s ev).ret)
    ((SegTree1D.build 0 N).ret, [])).2
  set outSorted := (timeSortByKey Prod.fst resList).ret
  have houtPerm : outSorted.Perm resList := timeSortByKey_perm Prod.fst resList
  have houtSort : outSorted.Pairwise (fun a b ↦ a.1 ≤ b.1) := timeSortByKey_sorted Prod.fst resList
  have houtNd : (outSorted.map Prod.fst).Nodup := (houtPerm.map Prod.fst).nodup_iff.mpr hfin.2.2.1
  -- Show `outSorted.map Prod.fst = List.range n`!
  have hout_fst_range : outSorted.map Prod.fst = List.range n := by
    have hmem_iff : ∀ k : ℕ, k ∈ outSorted.map Prod.fst ↔ k < n := fun k ↦ by
      rw [List.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨i, h1, _⟩ := hfin.1 p (houtPerm.mem_iff.mp hp)
        omega
      · intro hk
        obtain ⟨v, hv⟩ := hfin.2.1 ⟨k, hk⟩
        exact ⟨(k, v), houtPerm.mem_iff.mpr hv, rfl⟩
    have hsort_nat : (outSorted.map Prod.fst).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      have hpw_le := List.pairwise_iff_getElem.mp houtSort
      have hnd_inj := List.nodup_iff_injective_getElem.mp houtNd
      refine List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ ?_
      have hle := hpw_le a b ha hb hab
      have hne : outSorted[a].1 ≠ outSorted[b].1 := fun hEq ↦ by
        have hEqIdx := congrArg Fin.val
          (@hnd_inj ⟨a, by simp [ha]⟩ ⟨b, by simp [hb]⟩ (by simpa using hEq))
        dsimp only at hEqIdx
        omega
      omega
    have hcard : (outSorted.map Prod.fst).length = n := by
      have hset : toFset (outSorted.map Prod.fst) = Finset.range n := by
        ext k; simp [hmem_iff]
      rw [← card_toFset_of_nodup houtNd, hset, Finset.card_range]
    refine List.ext_getElem (by simp [hcard]) fun k hk1 hk2 ↦ ?_
    simp only [List.getElem_range]
    -- A strictly increasing sequence of `n` naturals in `[0, n)` is the identity `k ↦ k`!
    have hge_k : ∀ j (hj : j < (outSorted.map Prod.fst).length),
        j ≤ (outSorted.map Prod.fst)[j] := by
      intro j
      induction j with
      | zero => intro _; omega
      | succ j ihj =>
        intro hj
        have hlt := List.pairwise_iff_getElem.mp hsort_nat j (j + 1) (by omega) hj (by omega)
        have := ihj (by omega)
        omega
    have hle_k : ∀ d (j : ℕ) (hj : j < (outSorted.map Prod.fst).length),
        (outSorted.map Prod.fst).length - 1 - j = d → (outSorted.map Prod.fst)[j] ≤ j := by
      intro d
      induction d with
      | zero =>
        intro j hj hd
        have hlt : (outSorted.map Prod.fst)[j] < n :=
          (hmem_iff _).mp (List.getElem_mem hj)
        omega
      | succ d ihd =>
        intro j hj hd
        have hlt := List.pairwise_iff_getElem.mp hsort_nat j (j + 1) hj (by omega) (by omega)
        have hnext := ihd (j + 1) (by omega) (by omega)
        omega
    exact le_antisymm (hle_k _ k hk1 rfl) (hge_k k hk1)
  have houtLen : outSorted.length = n := by
    have := congrArg List.length hout_fst_range
    simpa using this
  have hret3 : (timeMap (domMkEvent pts wQuads) yRanked).ret = xEvents := by
    rw [ret_timeMap]
    refine List.map_congr_left fun p _ ↦ ?_
    rcases p with ⟨r, i | j⟩ <;> simp [domMkEvent, mkEvent]
  have hret6 : (timeFoldlSeg (domStep N) ((SegTree1D.build 0 N).ret, []) xSorted).ret.2 =
      resList := by
    rw [ret_timeFoldlSeg]
  have hret_eq : (domForwardSum pts wQuads).ret = outSorted.map Prod.snd := by
    unfold domForwardSum
    simp only [TimeM.ret_bind]
    change (timeMap (fun p : ℕ × ℝ ↦ tickRet p.2)
      (timeSortByKey Prod.fst
        (timeFoldlSeg (domStep N) ((SegTree1D.build 0 N).ret, [])
          (timeSortByKey DomEvent.xKey
            (timeMap (domMkEvent pts wQuads) yRanked).ret).ret).ret.2).ret).ret =
      outSorted.map Prod.snd
    rw [hret3]
    change (timeMap (fun p : ℕ × ℝ ↦ tickRet p.2)
      (timeSortByKey Prod.fst
        (timeFoldlSeg (domStep N) ((SegTree1D.build 0 N).ret, []) xSorted).ret.2).ret).ret = _
    rw [hret6]
    change (timeMap (fun p : ℕ × ℝ ↦ tickRet p.2) outSorted).ret = outSorted.map Prod.snd
    simp only [ret_timeMap, ret_tickRet]
  refine ⟨by rw [hret_eq, List.length_map, houtLen], fun i ↦ ?_, ?_⟩
  · have hget_fst : outSorted[i.1].1 = i.1 := by
      have h1 := congrArg (fun l : List ℕ ↦ l[i.1]?) hout_fst_range
      have hi_rng : i.1 < (List.range n).length := by rw [List.length_range]; exact i.2
      rw [List.getElem?_map,
        List.getElem?_eq_getElem (show i.1 < outSorted.length by omega),
        List.getElem?_eq_getElem hi_rng, List.getElem_range] at h1
      exact Option.some.inj (by simpa using h1)
    have hmem_res : outSorted[i.1] ∈ resList :=
      houtPerm.mem_iff.mp (List.getElem_mem (show i.1 < outSorted.length by omega))
    obtain ⟨i', hi1, hi2⟩ := hfin.1 outSorted[i.1] hmem_res
    have hi_eq : i' = i := Fin.ext (hi1.symm.trans hget_fst)
    subst hi_eq
    simpa [hret_eq] using hi2
  · have ht1 : (timeSortByKey yKey yItems).time ≤ N * Nat.clog 2 N + N := by
      simpa [hyItems_len] using timeSortByKey_time_le yKey yItems
    have ht2 : (timeZipIdxAux 0 ySorted).time = N := hyZip.2.2.trans hySorted_len
    have ht3 : (timeMap (domMkEvent pts wQuads) yRanked).time ≤ 2 * N := by
      have h1 := time_timeMap_le (domMkEvent pts wQuads) yRanked 1 (fun p _ ↦ by
        rcases p with ⟨r, i | j⟩ <;> simp [domMkEvent])
      omega
    have hxEvents_len : xEvents.length = N := by simp [xEvents, hyRanked_len]
    have ht4 : (timeSortByKey DomEvent.xKey xEvents).time ≤ N * Nat.clog 2 N + N := by
      simpa [hxEvents_len] using timeSortByKey_time_le DomEvent.xKey xEvents
    have ht5 : (SegTree1D.build 0 N).time ≤ 2 * N + 1 := by simpa using hbuild.2
    have ht6 : (timeFoldlSeg (domStep N) ((SegTree1D.build 0 N).ret, []) xSorted).time ≤
        N * (Nat.clog 2 N + 4) := by
      simpa [hxSorted_len] using hfin.2.2.2
    have hres_len : resList.length = n := by rw [← houtPerm.length_eq, houtLen]
    have ht7 : (timeSortByKey Prod.fst resList).time ≤ N * Nat.clog 2 N + N := by
      have h1 := timeSortByKey_time_le Prod.fst resList
      rw [hres_len] at h1
      have hleN : n ≤ N := by omega
      have h2 : n * Nat.clog 2 n ≤ N * Nat.clog 2 N :=
        Nat.mul_le_mul hleN (Nat.clog_mono_right 2 hleN)
      omega
    have ht8 : (timeMap (fun p : ℕ × ℝ ↦ tickRet p.2) outSorted).time ≤ 2 * N :=
      (time_timeMap_le _ outSorted 1 (fun _ _ ↦ by simp)).trans (by rw [houtLen]; omega)
    have hmul6 : N * (Nat.clog 2 N + 4) = N * Nat.clog 2 N + 4 * N := by ring
    have htime_eq : (domForwardSum pts wQuads).time =
        (timeSortByKey yKey yItems).time + ((timeZipIdxAux 0 ySorted).time +
        ((timeMap (domMkEvent pts wQuads) yRanked).time +
        ((timeSortByKey DomEvent.xKey xEvents).time +
        ((SegTree1D.build 0 N).time +
        ((timeFoldlSeg (domStep N) ((SegTree1D.build 0 N).ret, []) xSorted).time +
        ((timeSortByKey Prod.fst resList).time +
        (timeMap (fun p : ℕ × ℝ ↦ tickRet p.2) outSorted).time)))))) := by
      unfold domForwardSum
      simp only [TimeM.time_bind]
      change (timeSortByKey yKey yItems).time + ((timeZipIdxAux 0 ySorted).time +
        ((timeMap (domMkEvent pts wQuads) yRanked).time +
        ((timeSortByKey DomEvent.xKey (timeMap (domMkEvent pts wQuads) yRanked).ret).time +
        ((SegTree1D.build 0 N).time +
        ((timeFoldlSeg (domStep N) ((SegTree1D.build 0 N).ret, [])
          (timeSortByKey DomEvent.xKey (timeMap (domMkEvent pts wQuads) yRanked).ret).ret).time +
        ((timeSortByKey Prod.fst
          (timeFoldlSeg (domStep N) ((SegTree1D.build 0 N).ret, [])
            (timeSortByKey DomEvent.xKey
              (timeMap (domMkEvent pts wQuads) yRanked).ret).ret).ret.2).time +
        (timeMap (fun p : ℕ × ℝ ↦ tickRet p.2)
          (timeSortByKey Prod.fst
            (timeFoldlSeg (domStep N) ((SegTree1D.build 0 N).ret, [])
              (timeSortByKey DomEvent.xKey
                (timeMap (domMkEvent pts wQuads) yRanked).ret).ret).ret.2).ret).time)))))) = _
      rw [hret3]
      change _ + (_ + (_ + (_ + (_ + (_ + ((timeSortByKey Prod.fst
        (timeFoldlSeg (domStep N) ((SegTree1D.build 0 N).ret, []) xSorted).ret.2).time +
        (timeMap (fun p : ℕ × ℝ ↦ tickRet p.2)
          (timeSortByKey Prod.fst
            (timeFoldlSeg (domStep N) ((SegTree1D.build 0 N).ret, [])
              xSorted).ret.2).ret).time)))))) = _
      rw [hret6]
    rw [htime_eq]
    omega

/-! ### Exact 2D Dominance Backward Sum `A^T y` via Coordinate Negation -/

/-- Step-counted exact 2D dominance backward sum `A^T y`: returns `d : List ℝ` of length
`quads.length` with `d[j] = ∑ i, if pts[i].1 ≤ quads[j].1 ∧ pts[i].2 ≤ quads[j].2 then y[i] else 0`
in `O((n + m) log (n + m))` steps by delegating to `domForwardSum` with negated coordinates. -/
noncomputable def domBackwardSum (pts : List (ℝ × ℝ)) (quads : List (ℝ × ℝ)) (y : List ℝ) :
    TimeM ℕ (List ℝ) := do
  let negQuads ← timeMap (fun q : ℝ × ℝ ↦ tickRet (-q.1, -q.2)) quads
  let negPts ← timeMap (fun p : (ℝ × ℝ) × ℝ ↦ tickRet ((-p.1.1, -p.1.2), p.2)) (pts.zip y)
  domForwardSum negQuads negPts

/-- Correctness and `O((n + m) log (n + m))` time bound of `domBackwardSum`. -/
theorem domBackwardSum_spec (pts : List (ℝ × ℝ)) (quads : List (ℝ × ℝ)) (y : List ℝ)
    (hy : y.length = pts.length) :
    let d := (domBackwardSum pts quads y).ret
    ∃ hlen : d.length = quads.length,
      (∀ j : Fin quads.length,
        d[j.1]'(by rw [hlen]; exact j.2) =
          ∑ i : Fin pts.length,
            if pts[i].1 ≤ quads[j].1 ∧ pts[i].2 ≤ quads[j].2 then y[i.1]'(by rw [hy]; exact i.2)
            else 0) ∧
      (domBackwardSum pts quads y).time ≤
        16 * ((pts.length + quads.length) * Nat.clog 2 (pts.length + quads.length) +
          (pts.length + quads.length)) + 5 := by
  set nQ := quads.map fun q : ℝ × ℝ ↦ (-q.1, -q.2)
  set nP := (pts.zip y).map fun p : (ℝ × ℝ) × ℝ ↦ ((-p.1.1, -p.1.2), p.2)
  have hlenQ : nQ.length = quads.length := by simp [nQ]
  have hlenP : nP.length = pts.length := by simp [nP, hy]
  obtain ⟨hf_len, hf_get, hf_time⟩ := domForwardSum_spec nQ nP
  have hret : (domBackwardSum pts quads y).ret = (domForwardSum nQ nP).ret := by
    simp [domBackwardSum, nQ, nP]
  refine ⟨by rw [hret, hf_len, hlenQ], fun j ↦ ?_, ?_⟩
  · have hg := hf_get ⟨j.1, by rw [hlenQ]; exact j.2⟩
    simp only [hret]
    refine hg.trans ?_
    refine Fintype.sum_equiv (finCongr hlenP) _ _ fun i ↦ ?_
    simp only [Fin.getElem_fin, nQ, nP, List.getElem_map, List.getElem_zip, finCongr_apply,
      Fin.val_cast]
    have hiff : (-quads[j.1].1 ≤ -pts[i.1].1 ∧ -quads[j.1].2 ≤ -pts[i.1].2) ↔
        (pts[i.1].1 ≤ quads[j.1].1 ∧ pts[i.1].2 ≤ quads[j.1].2) := by
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    simp only [hiff]
  · unfold domBackwardSum
    simp only [TimeM.time_bind]
    have h1 : (timeMap (fun q : ℝ × ℝ ↦ tickRet (-q.1, -q.2)) quads).time ≤ 2 * quads.length :=
      (time_timeMap_le _ quads 1 (fun _ _ ↦ by simp)).trans (by omega)
    have h2 : (timeMap (fun p : (ℝ × ℝ) × ℝ ↦ tickRet ((-p.1.1, -p.1.2), p.2))
        (pts.zip y)).time ≤ 2 * pts.length :=
      (time_timeMap_le _ (pts.zip y) 1 (fun _ _ ↦ by simp)).trans (by simp [hy]; omega)
    have hr1 : (timeMap (fun q : ℝ × ℝ ↦ tickRet (-q.1, -q.2)) quads).ret = nQ := by
      simp [ret_timeMap, nQ]
    have hr2 : (timeMap (fun p : (ℝ × ℝ) × ℝ ↦ tickRet ((-p.1.1, -p.1.2), p.2))
        (pts.zip y)).ret = nP := by
      simp [ret_timeMap, nP]
    rw [hr1, hr2]
    have h3 : (domForwardSum nQ nP).time ≤
        14 * ((pts.length + quads.length) * Nat.clog 2 (pts.length + quads.length) +
          (pts.length + quads.length)) + 5 := by
      rw [hlenQ, hlenP, Nat.add_comm quads.length pts.length] at hf_time
      exact hf_time
    omega


end Papers.arxiv_2305_03985
