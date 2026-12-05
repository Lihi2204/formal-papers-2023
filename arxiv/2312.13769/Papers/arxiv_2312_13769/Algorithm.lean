module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Turau, "Counting Problems in Trees,
   with Applications to Fixed Points of Cellular Automata", arXiv:2312.13769,
   https://arxiv.org/abs/2312.13769. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2312_13769.TreeDP

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (`fig:algo`) and Theorem 1 (`theo:1`)

Formalization of Algorithm 1 (`main.tex:612-635`) as a computable `Cslib.Algorithms.Lean.TimeM ℕ`
algorithm operating on adjacency lists of any finite tree, together with **Theorem 1** (`theo:1`,
`main.tex:168-172`): exact counting of both $|\mathcal{F}_{\mathcal{M}}(T)|$ and
$|\mathcal{P}_{\mathcal{M}}(T)|$ in $O(n \Delta)$ time for both minority and majority rules.
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph
open Cslib.Algorithms.Lean

/-! ### Part 1: Rooted Ordered Trees and Computable Algorithm 1 in `TimeM ℕ` -/

/-- A rooted ordered tree with vertex labels in `α`, used to execute Algorithm 1 (`fig:algo`)
in postorder via `Cslib.Algorithms.Lean.TimeM`. -/
inductive RootedTree (α : Type*) : Type _ where
  /-- A node `val` with its ordered list of child subtrees. -/
  | node (val : α) (children : List (RootedTree α)) : RootedTree α

/-- The list of all vertex labels in a `RootedTree` (in preorder). -/
def RootedTree.verts {α : Type*} : RootedTree α → List α
  | .node u cs => u :: cs.flatMap RootedTree.verts

/-- The root label of a `RootedTree`. -/
@[expose]
def RootedTree.root {α : Type*} : RootedTree α → α
  | .node u _ => u

/-- Number of nodes in a `RootedTree`. -/
def RootedTree.size {α : Type*} : RootedTree α → ℕ
  | .node _ cs => 1 + (cs.map RootedTree.size).sum

private lemma rootedTree_verts_length {α : Type*} (t : RootedTree α) :
    t.verts.length = t.size := by
  match t with
  | .node u cs =>
    simp only [RootedTree.verts, RootedTree.size, List.length_cons, List.length_flatMap]
    have hmap : cs.map (fun c ↦ c.verts.length) = cs.map RootedTree.size :=
      List.map_congr_left fun c _ ↦ rootedTree_verts_length c
    rw [hmap]
    omega

mutual
/-- Build a `RootedTree` of the induced subgraph on `isInner` from adjacency lists `adj`
with structural fuel `fuel`, charging `|adj u| + 1` time ticks per visited vertex. -/
@[expose]
def buildTreeM {n : ℕ} (adj : Fin n → List (Fin n)) (isInner : Fin n → Bool) :
    ℕ → Option (Fin n) → Fin n → TimeM ℕ (RootedTree (Fin n))
  | 0, _, u => pure (.node u [])
  | fuel + 1, parent, u => do
    let nbrs := adj u
    let _ ← TimeM.tick (nbrs.length + 1)
    let childVerts := nbrs.filter (fun w ↦ isInner w && (parent != some w))
    let cs ← buildForestM adj isInner fuel (some u) childVerts
    pure (.node u cs)

/-- Recursively build child subtrees for a list of child vertices. -/
@[expose]
def buildForestM {n : ℕ} (adj : Fin n → List (Fin n)) (isInner : Fin n → Bool)
    (fuel : ℕ) (parent : Option (Fin n)) : List (Fin n) → TimeM ℕ (List (RootedTree (Fin n)))
  | [] => pure []
  | w :: ws => do
    let t ← buildTreeM adj isInner fuel parent w
    let ts ← buildForestM adj isInner fuel parent ws
    pure (t :: ts)
end

/-- Safe lookup in a 0-indexed DP row `row : List ℕ` at an integer index `b : ℤ`
(returns `0` for `b < 0` or out-of-bounds). -/
@[expose]
def getRow (row : List ℕ) (b : ℤ) : ℕ :=
  if 0 ≤ b then row.getD b.toNat 0 else 0

/-- One row update of Algorithm 1 (`main.tex:627-630`), computing the new row of length `B + 1`
for $b = 0, \dots, B$ from the previous sibling row `prevRow` and the child subtree values
`wFull = W(l(k), b_k)` and `wLess = W(l(k), b_k - 1)`, charging `B + 1` ticks. -/
@[expose]
def algoCombineRowM (B : ℕ) (prevRow : List ℕ) (wFull wLess : ℕ) : TimeM ℕ (List ℕ) := do
  let _ ← TimeM.tick (B + 1)
  pure ((List.range (B + 1)).map fun (b : ℕ) ↦
    if b = 0 then
      getRow prevRow 0 * wFull
    else
      getRow prevRow (b : ℤ) * wFull + getRow prevRow ((b : ℤ) - 1) * wLess)

/-- Initial row `W(0, b) = 1` for $b = 0, \dots, B$ (`main.tex:615-617`), charging `B + 1` ticks. -/
@[expose]
def algoInitRowM (B : ℕ) : TimeM ℕ (List ℕ) := do
  let _ ← TimeM.tick (B + 1)
  pure (List.replicate (B + 1) 1)

mutual
/-- Postorder DP execution of **Algorithm 1** (`fig:algo`, `main.tex:612-635`) on a `RootedTree`
with capacity function `cap` and maximum capacity `B`: returns the row
`[W(l(u), 0), ..., W(l(u), B)]` representing `w'(S_u, b)` for $b = 0, \dots, B$. -/
@[expose]
def algoRunTreeM {α : Type*} (cap : α → ℕ) (B : ℕ) :
    RootedTree α → TimeM ℕ (List ℕ)
  | .node _ cs => do
    let row0 ← algoInitRowM B
    algoFoldChildrenM cap B row0 cs

/-- Fold Algorithm 1 across the ordered list of children of a node. -/
@[expose]
def algoFoldChildrenM {α : Type*} (cap : α → ℕ) (B : ℕ) (accRow : List ℕ) :
    List (RootedTree α) → TimeM ℕ (List ℕ)
  | [] => pure accRow
  | c :: cs => do
    let childRow ← algoRunTreeM cap B c
    let ck := cap c.root
    let wFull := getRow childRow ck
    let wLess := getRow childRow ((ck : ℤ) - 1)
    let nextRow ← algoCombineRowM B accRow wFull wLess
    algoFoldChildrenM cap B nextRow cs
end

/-- Full $O(n \Delta)$ counting algorithm (`theo:1`, `main.tex:168-172`) for the number of
fixed points $|\mathcal{F}_{\mathcal{M}}(T)|$ of a tree on `Fin n` given by adjacency lists. -/
@[expose]
def countFixedPointsM (n : ℕ) (adj : Fin n → List (Fin n)) : TimeM ℕ ℕ := do
  let _ ← TimeM.tick (n + 1)
  let innerVerts := (List.finRange n).filter (fun v ↦ 2 ≤ (adj v).length)
  match innerVerts with
  | [] =>
    if n = 0 then pure 1 else pure 2
  | r :: _ =>
    let deg : Fin n → ℕ := fun v ↦ (adj v).length
    let cap : Fin n → ℕ := fun v ↦ deg v / 2
    let isInner : Fin n → Bool := fun v ↦ decide (2 ≤ deg v)
    let rt ← buildTreeM adj isInner n none r
    let B := (List.finRange n).foldl (fun acc v ↦ max acc (cap v)) 0
    let _ ← TimeM.tick (n + 1)
    let rootRow ← algoRunTreeM cap B rt
    pure (2 * getRow rootRow (cap r))

/-- Full $O(n \Delta)$ counting algorithm (`theo:1`, `main.tex:168-172` and `main.tex:1083-1090`)
for the number of pure 2-cycles $|\mathcal{P}_{\mathcal{M}}(T)|$ of a tree on `Fin n` given by
adjacency lists. -/
@[expose]
def countPureTwoCyclesM (n : ℕ) (adj : Fin n → List (Fin n)) : TimeM ℕ ℕ := do
  let _ ← TimeM.tick (n + 1)
  let innerVerts := (List.finRange n).filter (fun v ↦ 2 ≤ (adj v).length)
  match innerVerts with
  | [] =>
    if n = 2 then pure 2 else pure 0
  | r :: _ =>
    let deg : Fin n → ℕ := fun v ↦ (adj v).length
    let cap : Fin n → ℕ := fun v ↦ (deg v - 1) / 2
    let isInner : Fin n → Bool := fun v ↦ decide (2 ≤ deg v)
    let rt ← buildTreeM adj isInner n none r
    let B := (List.finRange n).foldl (fun acc v ↦ max acc (cap v)) 0
    let _ ← TimeM.tick (n + 1)
    let rootRow ← algoRunTreeM cap B rt
    pure (2 * getRow rootRow (cap r))

/-! ### Part 1b: Evaluation API Lemmas for Algorithm 1 -/

/-- The root of `.node u cs` is `u`. -/
theorem RootedTree.root_node {α : Type*} (u : α) (cs : List (RootedTree α)) :
    (RootedTree.node u cs).root = u :=
  rfl

/-- Return value of `buildTreeM` with nonzero fuel. -/
theorem buildTreeM_succ_ret {n : ℕ} (adj : Fin n → List (Fin n)) (isInner : Fin n → Bool)
    (fuel : ℕ) (parent : Option (Fin n)) (u : Fin n) :
    (buildTreeM adj isInner (fuel + 1) parent u).ret =
      .node u (buildForestM adj isInner fuel (some u)
        ((adj u).filter (fun w ↦ isInner w && (parent != some w)))).ret := by
  simp [buildTreeM]

/-- Return value of `buildForestM` on the empty child list. -/
theorem buildForestM_nil_ret {n : ℕ} (adj : Fin n → List (Fin n)) (isInner : Fin n → Bool)
    (fuel : ℕ) (parent : Option (Fin n)) :
    (buildForestM adj isInner fuel parent []).ret = [] := by
  simp [buildForestM]

/-- Return value of `buildForestM` on a nonempty child list. -/
theorem buildForestM_cons_ret {n : ℕ} (adj : Fin n → List (Fin n)) (isInner : Fin n → Bool)
    (fuel : ℕ) (parent : Option (Fin n)) (w : Fin n) (ws : List (Fin n)) :
    (buildForestM adj isInner fuel parent (w :: ws)).ret =
      (buildTreeM adj isInner fuel parent w).ret ::
        (buildForestM adj isInner fuel parent ws).ret := by
  simp [buildForestM]

/-- `getRow` at a nonnegative integer index `b : ℕ` reads `row.getD b 0`. -/
theorem getRow_natCast (row : List ℕ) (b : ℕ) :
    getRow row (b : ℤ) = row.getD b 0 := by
  simp [getRow]

/-- `getRow` at `(b : ℤ) - 1` returns `0` when `b = 0` and `row.getD (b - 1) 0` otherwise. -/
theorem getRow_natCast_sub_one (row : List ℕ) (b : ℕ) :
    getRow row ((b : ℤ) - 1) = if b = 0 then 0 else row.getD (b - 1) 0 := by
  cases b with
  | zero => simp [getRow]
  | succ k =>
    have h : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [h, getRow_natCast]
    simp

/-- Return value of `algoInitRowM B`. -/
theorem algoInitRowM_ret (B : ℕ) :
    (algoInitRowM B).ret = List.replicate (B + 1) 1 := by
  simp [algoInitRowM]

/-- Return value of `algoCombineRowM`. -/
theorem algoCombineRowM_ret (B : ℕ) (prevRow : List ℕ) (wFull wLess : ℕ) :
    (algoCombineRowM B prevRow wFull wLess).ret =
      (List.range (B + 1)).map fun (b : ℕ) ↦
        if b = 0 then prevRow.getD 0 0 * wFull
        else prevRow.getD b 0 * wFull + prevRow.getD (b - 1) 0 * wLess := by
  simp only [algoCombineRowM, TimeM.ret_bind, TimeM.ret_pure]
  refine List.map_congr_left fun b _ ↦ ?_
  by_cases hb : b = 0
  · subst hb
    have h0 : getRow prevRow 0 = prevRow.getD 0 0 := getRow_natCast prevRow 0
    simp [h0]
  · simp [hb, getRow_natCast, getRow_natCast_sub_one]

/-- Return value of `algoRunTreeM` on `.node u cs`. -/
theorem algoRunTreeM_node_ret {α : Type*} (cap : α → ℕ) (B : ℕ)
    (u : α) (cs : List (RootedTree α)) :
    (algoRunTreeM cap B (.node u cs)).ret =
      (algoFoldChildrenM cap B (List.replicate (B + 1) 1) cs).ret := by
  simp [algoRunTreeM, algoInitRowM_ret]

/-- Return value of `algoFoldChildrenM` on the empty child list. -/
theorem algoFoldChildrenM_nil_ret {α : Type*} (cap : α → ℕ) (B : ℕ) (accRow : List ℕ) :
    (algoFoldChildrenM cap B accRow []).ret = accRow := by
  simp [algoFoldChildrenM]

/-- Return value of `algoFoldChildrenM` on a nonempty child list. -/
theorem algoFoldChildrenM_cons_ret {α : Type*} (cap : α → ℕ) (B : ℕ) (accRow : List ℕ)
    (c : RootedTree α) (cs : List (RootedTree α)) :
    (algoFoldChildrenM cap B accRow (c :: cs)).ret =
      (algoFoldChildrenM cap B
        (algoCombineRowM B accRow
          ((algoRunTreeM cap B c).ret.getD (cap c.root) 0)
          (if cap c.root = 0 then 0 else (algoRunTreeM cap B c).ret.getD (cap c.root - 1) 0)).ret
        cs).ret := by
  simp [algoFoldChildrenM, getRow_natCast, getRow_natCast_sub_one]

/-- Return value of `countFixedPointsM` when the inner-vertex list is nonempty (`r :: rs`). -/
theorem countFixedPointsM_ret_of_cons {n : ℕ} {adj : Fin n → List (Fin n)} {r : Fin n}
    {rs : List (Fin n)}
    (hIV : (List.finRange n).filter (fun v ↦ 2 ≤ (adj v).length) = r :: rs) :
    (countFixedPointsM n adj).ret =
      2 * (algoRunTreeM (fun v ↦ (adj v).length / 2)
        ((List.finRange n).foldl (fun acc v ↦ max acc ((adj v).length / 2)) 0)
        (buildTreeM adj (fun v ↦ decide (2 ≤ (adj v).length)) n none r).ret).ret.getD
        ((adj r).length / 2) 0 := by
  simp only [countFixedPointsM, TimeM.ret_bind, TimeM.ret_pure, hIV]
  rw [getRow_natCast]

/-- Return value of `countPureTwoCyclesM` when the inner-vertex list is nonempty (`r :: rs`). -/
theorem countPureTwoCyclesM_ret_of_cons {n : ℕ} {adj : Fin n → List (Fin n)} {r : Fin n}
    {rs : List (Fin n)}
    (hIV : (List.finRange n).filter (fun v ↦ 2 ≤ (adj v).length) = r :: rs) :
    (countPureTwoCyclesM n adj).ret =
      2 * (algoRunTreeM (fun v ↦ ((adj v).length - 1) / 2)
        ((List.finRange n).foldl (fun acc v ↦ max acc (((adj v).length - 1) / 2)) 0)
        (buildTreeM adj (fun v ↦ decide (2 ≤ (adj v).length)) n none r).ret).ret.getD
        (((adj r).length - 1) / 2) 0 := by
  simp only [countPureTwoCyclesM, TimeM.ret_bind, TimeM.ret_pure, hIV]
  rw [getRow_natCast]

/-! ### Part 2: Correctness and $O(n \Delta)$ Running-Time Proofs for Theorem 1 -/

/-- Specification of valid adjacency lists representing a `SimpleGraph (Fin n)`. -/
def IsValidAdjList {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → List (Fin n)) : Prop :=
  ∀ u : Fin n, (adj u).Nodup ∧ ∀ v : Fin n, v ∈ adj u ↔ G.Adj u v

/-- Semantic characterization of `IsValidAdjList`. -/
theorem isValidAdjList_iff {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)} :
    IsValidAdjList G adj ↔ ∀ u : Fin n, (adj u).Nodup ∧ ∀ v : Fin n, v ∈ adj u ↔ G.Adj u v :=
  Iff.rfl

/-- A `RootedTree` cleanly embeds a subtree of `H` when its vertex list is nodup and its
parent-child edges are exactly the edges of `H` induced on its vertex set. -/
private def IsInducedSubtree {V : Type*} (H : SimpleGraph V) : RootedTree V → Prop
  | .node u cs =>
    let S := (RootedTree.node u cs).verts
    S.Nodup ∧
    (∀ c ∈ cs, IsInducedSubtree H c) ∧
    (∀ c ∈ cs, H.Adj u c.root) ∧
    (∀ c ∈ cs, ∀ x ∈ c.verts, H.Adj u x → x = c.root) ∧
    (∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ → ∀ x ∈ c₁.verts, ∀ y ∈ c₂.verts, ¬H.Adj x y)

private lemma mem_verts_root {α : Type*} (t : RootedTree α) : t.root ∈ t.verts := by
  cases t with
  | node u cs => simp [RootedTree.root, RootedTree.verts]

private lemma getRow_algoInitRow {B : ℕ} {b : ℕ} (hb : b ≤ B) :
    getRow (algoInitRowM B).ret b = 1 := by
  unfold algoInitRowM getRow
  simp only [TimeM.ret_bind, TimeM.ret_pure, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  simp [Nat.lt_succ_of_le hb]

private lemma getRow_algoCombineRow {B : ℕ} (prevRow : List ℕ) (wFull wLess : ℕ)
    {b : ℕ} (hb : b ≤ B) :
    getRow (algoCombineRowM B prevRow wFull wLess).ret b =
      if b = 0 then getRow prevRow 0 * wFull
      else getRow prevRow b * wFull + getRow prevRow ((b : ℤ) - 1) * wLess := by
  unfold algoCombineRowM getRow
  simp only [TimeM.ret_bind, TimeM.ret_pure, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hb)]
  rfl

private lemma algoFoldChildrenM_time {α : Type*} (cap : α → ℕ) (B : ℕ) (accRow : List ℕ)
    (cs : List (RootedTree α)) :
    (algoFoldChildrenM cap B accRow cs).time =
      (cs.map (fun c ↦ (algoRunTreeM cap B c).time + (B + 1))).sum := by
  induction cs generalizing accRow with
  | nil => simp [algoFoldChildrenM, TimeM.time_pure]
  | cons c rest ih =>
    simp only [algoFoldChildrenM, TimeM.time_bind, algoCombineRowM, TimeM.time_tick,
      TimeM.time_pure, add_zero, List.map_cons, List.sum_cons]
    rw [ih]
    omega

private lemma algoRunTreeM_time_exact {α : Type*} (cap : α → ℕ) (B : ℕ) (t : RootedTree α) :
    (algoRunTreeM cap B t).time = (2 * t.size - 1) * (B + 1) := by
  match t with
  | .node u cs =>
    simp only [algoRunTreeM, TimeM.time_bind, algoInitRowM, TimeM.time_tick, TimeM.time_pure,
      add_zero, RootedTree.size]
    rw [algoFoldChildrenM_time]
    have hmap : cs.map (fun c ↦ (algoRunTreeM cap B c).time + (B + 1)) =
        cs.map (fun c ↦ 2 * c.size * (B + 1)) := by
      refine List.map_congr_left fun c _ ↦ ?_
      rw [algoRunTreeM_time_exact cap B c]
      have hc_pos : 1 ≤ c.size := by cases c; simp [RootedTree.size]
      have hsub : 2 * c.size - 1 + 1 = 2 * c.size := by omega
      calc (2 * c.size - 1) * (B + 1) + (B + 1)
          = (2 * c.size - 1 + 1) * (B + 1) := by ring
        _ = 2 * c.size * (B + 1) := by rw [hsub]
    rw [hmap]
    have hsum : (cs.map (fun c ↦ 2 * c.size * (B + 1))).sum =
        2 * (cs.map RootedTree.size).sum * (B + 1) := by
      clear u hmap
      induction cs with
      | nil => simp
      | cons c rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        ring
    rw [hsum]
    have h1 : 2 * (1 + (cs.map RootedTree.size).sum) - 1 =
        1 + 2 * (cs.map RootedTree.size).sum := by omega
    rw [h1]
    ring

private lemma algoRunTreeM_time {α : Type*} (cap : α → ℕ) (B : ℕ) (t : RootedTree α) :
    (algoRunTreeM cap B t).time ≤ 2 * t.size * (B + 1) := by
  rw [algoRunTreeM_time_exact]
  exact Nat.mul_le_mul_right (B + 1) (by omega)

/-- Correctness of `algoRunTreeM`: for any induced subtree `t` of `H` and capacity bound `B`
with `∀ v ∈ t.verts, cap v ≤ B`, the returned row matches `wCountUnclamped` on `t.verts.toFinset`
for every `0 ≤ b ≤ B`. -/
private theorem algoRunTreeM_correct {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (cap : V → ℕ) (B : ℕ)
    (t : RootedTree V) (ht : IsInducedSubtree H t) (hB : ∀ v ∈ t.verts, cap v ≤ B) :
    ∀ b : ℕ, b ≤ B →
      getRow (algoRunTreeM cap B t).ret b =
        wCountUnclamped (H.induce (↑t.verts.toFinset : Set V))
          ⟨t.root, List.mem_toFinset.mpr (mem_verts_root t)⟩ (fun x ↦ cap x.val) b := by
  match t with
  | .node u cs =>
    unfold IsInducedSubtree at ht
    rcases ht with ⟨hnodup, hcs_sub, hcs_adj, hcs_br, hcs_disj⟩
    rw [RootedTree.verts] at hnodup
    simp only [algoRunTreeM, TimeM.ret_bind, RootedTree.root]
    suffices hfold : ∀ (pref suf : List (RootedTree V)),
        pref ++ suf = cs →
        ∀ (accRow : List ℕ),
          (∀ b ≤ B, getRow accRow b =
            wCountUnclamped (H.induce (↑((u :: pref.flatMap RootedTree.verts).toFinset) : Set V))
              ⟨u, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩ (fun x ↦ cap x.val) b) →
          ∀ b ≤ B,
            getRow (algoFoldChildrenM cap B accRow suf).ret b =
              wCountUnclamped
                (H.induce (↑((u :: (pref ++ suf).flatMap RootedTree.verts).toFinset) : Set V))
                ⟨u, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩ (fun x ↦ cap x.val) b by
      have hinit : ∀ b ≤ B, getRow (algoInitRowM B).ret b =
          wCountUnclamped (H.induce (↑(({u} : Finset V)) : Set V))
            ⟨u, Finset.mem_singleton_self u⟩ (fun x ↦ cap x.val) b := by
        intro b hb
        rw [getRow_algoInitRow hb]
        have : Subsingleton (↑({u} : Finset V) : Set V) := ⟨fun x y ↦ Subtype.ext (by
          have hx := Finset.mem_singleton.mp x.prop
          have hy := Finset.mem_singleton.mp y.prop
          exact hx.trans hy.symm)⟩
        exact (wCountUnclamped_subsingleton _ _ _ (Nat.cast_nonneg b)).symm
      intro b hb
      have hnil_eq : (u :: ([] : List (RootedTree V)).flatMap RootedTree.verts).toFinset = {u} := by
        simp
      have hres := hfold [] cs rfl (algoInitRowM B).ret (fun b' hb' ↦ by
        rw [wCountUnclamped_induce_congr cap hnil_eq
          (List.mem_toFinset.mpr (List.mem_cons_self ..)) (Finset.mem_singleton_self u) b']
        exact hinit b' hb') b hb
      have hroot_eq : (RootedTree.node u cs).verts.toFinset =
          (u :: ([] ++ cs).flatMap RootedTree.verts).toFinset := by
        simp [RootedTree.verts]
      have hu_in_node : u ∈ (RootedTree.node u cs).verts := by simp [RootedTree.verts]
      rw [wCountUnclamped_induce_congr cap hroot_eq
        (List.mem_toFinset.mpr hu_in_node)
        (List.mem_toFinset.mpr (List.mem_cons_self ..)) b]
      exact hres
    intro pref suf
    induction suf generalizing pref with
    | nil =>
      intro _ accRow hacc b hb
      have hnil : (u :: (pref ++ []).flatMap RootedTree.verts).toFinset =
          (u :: pref.flatMap RootedTree.verts).toFinset := by simp
      rw [wCountUnclamped_induce_congr cap hnil
        (List.mem_toFinset.mpr (List.mem_cons_self ..))
        (List.mem_toFinset.mpr (List.mem_cons_self ..)) b]
      simpa [algoFoldChildrenM, TimeM.ret_pure] using hacc b hb
    | cons c rest ih =>
      intro hsplit accRow hacc b hb
      simp only [algoFoldChildrenM, TimeM.ret_bind]
      have hc_mem : c ∈ cs := by rw [← hsplit]; simp
      have hc_sub : IsInducedSubtree H c := hcs_sub c hc_mem
      have hc_B : ∀ v ∈ c.verts, cap v ≤ B := fun v hv ↦ hB v (by
        simp only [RootedTree.verts, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨c, hc_mem, hv⟩)
      have hc_corr := algoRunTreeM_correct cap B c hc_sub hc_B
      let A : Finset V := (u :: pref.flatMap RootedTree.verts).toFinset
      let Bc : Finset V := c.verts.toFinset
      have hdisj_AB : Disjoint A Bc := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        rw [List.mem_toFinset] at hxA hxB
        have hnodup' : (u :: (pref ++ c :: rest).flatMap RootedTree.verts).Nodup :=
          hsplit ▸ hnodup
        rw [List.nodup_cons] at hnodup'
        rcases List.mem_cons.mp hxA with rfl | hxpref
        · exact hnodup'.1 (List.mem_flatMap.mpr ⟨c, by simp, hxB⟩)
        · have hnd_flat := hnodup'.2
          rw [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd_flat
          exact hnd_flat.2.2 x hxpref x (List.mem_append_left _ hxB) rfl
      have huA : u ∈ A := List.mem_toFinset.mpr (List.mem_cons_self ..)
      have hkB : c.root ∈ Bc := List.mem_toFinset.mpr (mem_verts_root c)
      have huk : H.Adj u c.root := hcs_adj c hc_mem
      have hbr_AB : ∀ a ∈ A, ∀ y ∈ Bc, H.Adj a y → a = u ∧ y = c.root := by
        intro a ha y hy hadj
        rw [List.mem_toFinset] at ha hy
        rcases List.mem_cons.mp ha with rfl | hapref
        · exact ⟨rfl, hcs_br c hc_mem y hy hadj⟩
        · rcases List.mem_flatMap.mp hapref with ⟨p, hp_mem, ha_p⟩
          have hp_cs : p ∈ cs := by rw [← hsplit]; simp [hp_mem]
          have hp_ne_c : p ≠ c := by
            intro heq
            subst heq
            have hnodup' : (u :: (pref ++ p :: rest).flatMap RootedTree.verts).Nodup :=
              hsplit ▸ hnodup
            have hnd_flat := (List.nodup_cons.mp hnodup').2
            rw [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd_flat
            exact hnd_flat.2.2 a (List.mem_flatMap.mpr ⟨p, hp_mem, ha_p⟩) a
              (List.mem_append_left _ ha_p) rfl
          exact False.elim (hcs_disj p hp_cs c hc_mem hp_ne_c a ha_p y hy hadj)
      have hnext : ∀ b' ≤ B,
          getRow (algoCombineRowM B accRow (getRow (algoRunTreeM cap B c).ret (cap c.root))
            (getRow (algoRunTreeM cap B c).ret ((cap c.root : ℤ) - 1))).ret b' =
          wCountUnclamped
            (H.induce (↑((u :: (pref ++ [c]).flatMap RootedTree.verts).toFinset) : Set V))
            ⟨u, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩ (fun x ↦ cap x.val) b' := by
        intro b' hb'
        rw [getRow_algoCombineRow accRow _ _ hb']
        have hjoin := wCountUnclamped_join_edge cap hdisj_AB huA hkB huk hbr_AB (b := b')
        have hunion_eq : A ∪ Bc = (u :: (pref ++ [c]).flatMap RootedTree.verts).toFinset := by
          ext x
          simp only [A, Bc, Finset.mem_union, List.mem_toFinset, List.mem_cons,
            List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_append]
          tauto
        have hck_le : cap c.root ≤ B := hc_B c.root (mem_verts_root c)
        have hwFull : getRow (algoRunTreeM cap B c).ret (cap c.root) =
            wCountUnclamped (H.induce (↑Bc : Set V)) ⟨c.root, hkB⟩
              (fun x ↦ cap x.val) (cap c.root) :=
          hc_corr (cap c.root) hck_le
        have hwLess : getRow (algoRunTreeM cap B c).ret ((cap c.root : ℤ) - 1) =
            wCountUnclamped (H.induce (↑Bc : Set V)) ⟨c.root, hkB⟩
              (fun x ↦ cap x.val) ((cap c.root : ℤ) - 1) := by
          by_cases hck0 : cap c.root = 0
          · simp [hck0, getRow, wCountUnclamped_neg_one]
          · have h1 : ((cap c.root : ℤ) - 1) = ((cap c.root - 1 : ℕ) : ℤ) := by omega
            rw [h1]
            exact hc_corr (cap c.root - 1) (by omega)
        have hacc_b : getRow accRow b' =
            wCountUnclamped (H.induce (↑A : Set V)) ⟨u, huA⟩ (fun x ↦ cap x.val) b' :=
          hacc b' hb'
        rw [← wCountUnclamped_induce_congr cap hunion_eq
          (Finset.mem_union_left _ huA) (List.mem_toFinset.mpr (List.mem_cons_self ..)) b']
        by_cases hb0 : b' = 0
        · subst hb0
          simp only [↓reduceIte]
          have h0 : wCountUnclamped (H.induce (↑A : Set V)) ⟨u, huA⟩
              (fun x ↦ cap x.val) ((0 : ℕ) - 1 : ℤ) = 0 := by
            simp [wCountUnclamped_neg_one]
          rw [h0, zero_mul, add_zero] at hjoin
          rw [Nat.cast_zero] at hacc_b
          rw [hacc_b, hwFull]
          exact hjoin.symm
        · simp only [hb0, ↓reduceIte]
          have hprev : getRow accRow ((b' : ℤ) - 1) =
              wCountUnclamped (H.induce (↑A : Set V)) ⟨u, huA⟩
                (fun x ↦ cap x.val) ((b' : ℤ) - 1) := by
            have h1 : ((b' : ℤ) - 1) = ((b' - 1 : ℕ) : ℤ) := by omega
            rw [h1]
            exact hacc (b' - 1) (by omega)
          rw [hacc_b, hwFull, hprev, hwLess]
          exact hjoin.symm
      have hres := ih (pref ++ [c]) (by simpa [List.append_assoc] using hsplit) _ hnext b hb
      have hset_eq : (u :: ((pref ++ [c]) ++ rest).flatMap RootedTree.verts).toFinset =
          (u :: (pref ++ c :: rest).flatMap RootedTree.verts).toFinset := by
        simp [List.append_assoc]
      rw [← wCountUnclamped_induce_congr cap hset_eq
        (List.mem_toFinset.mpr (List.mem_cons_self ..))
        (List.mem_toFinset.mpr (List.mem_cons_self ..)) b]
      exact hres

/-- Helper: in a tree, if `q` is a path from `w` to `x` avoiding `u` with `G.Adj u w`,
`G.Adj p u`, and `p ≠ w`, then `p ∉ q.support`. -/
private lemma not_mem_support_of_adj_parent {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {p u w x : V} (hpu : G.Adj p u) (huw : G.Adj u w) (hpw : p ≠ w)
    {q : G.Walk w x} (hq : q.IsPath) (hu_not : u ∉ q.support) : p ∉ q.support := by
  classical
  intro hp_q
  have htake : (q.takeUntil p hp_q).IsPath := hq.takeUntil hp_q
  have hu_not_take : u ∉ (q.takeUntil p hp_q).support := fun hm ↦
    hu_not (Walk.support_takeUntil_subset_support q hp_q hm)
  have hp1 : (Walk.cons hpu.symm Walk.nil : G.Walk u p).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hpu.ne.symm])
  have hp2 : (Walk.cons huw (q.takeUntil p hp_q) : G.Walk u p).IsPath :=
    htake.cons hu_not_take
  have hsub := hT.isAcyclic.subsingleton_path u p
  have heq : (Walk.cons hpu.symm Walk.nil : G.Walk u p) = Walk.cons huw (q.takeUntil p hp_q) :=
    congrArg Subtype.val (Subsingleton.elim ⟨_, hp1⟩ ⟨_, hp2⟩)
  have hs := congrArg Walk.snd heq
  simp only [Walk.snd_cons] at hs
  exact hpw hs

/-- Helper: `buildTreeM` on a tree `G` visits every vertex of the component of `G.induce isInner`
containing `u` (avoiding `parent`) in `≤ fuel` depth, produces a valid `IsInducedSubtree`, and
consumes time bounded by `∑ v ∈ t.verts, ((adj v).length + 1)`. -/
private lemma buildTreeM_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    (hT : G.IsTree) {adj : Fin n → List (Fin n)} (hadj : IsValidAdjList G adj)
    (isInner : Fin n → Bool)
    (fuel : ℕ) (parent : Option (Fin n)) (u : Fin n)
    (hu_in : isInner u = true)
    (hparent_adj : ∀ p, parent = some p → G.Adj p u)
    (hfuel : ∀ x : Fin n,
      (∀ p, parent = some p → p ∉ (hT.connected.exists_isPath u x).choose.support) →
      (∀ z ∈ (hT.connected.exists_isPath u x).choose.support, isInner z = true) →
      (hT.connected.exists_isPath u x).choose.length < fuel) :
    let res := buildTreeM adj isInner fuel parent u
    let t := res.ret
    t.root = u ∧
    IsInducedSubtree G t ∧
    (∀ x : Fin n, x ∈ t.verts ↔
      (∀ p, parent = some p → p ∉ (hT.connected.exists_isPath u x).choose.support) ∧
      (∀ z ∈ (hT.connected.exists_isPath u x).choose.support, isInner z = true)) ∧
    res.time ≤ (t.verts.map (fun v ↦ (adj v).length + 1)).sum := by
  induction fuel generalizing parent u with
  | zero =>
    exfalso
    have h0 := hfuel u (fun p hp hmem ↦ by
      have hnil : (hT.connected.exists_isPath u u).choose = Walk.nil := by
        have := hT.isAcyclic.subsingleton_path u u
        exact congrArg Subtype.val
          (Subsingleton.elim ⟨_, (hT.connected.exists_isPath u u).choose_spec⟩
            ⟨Walk.nil, Walk.IsPath.nil⟩)
      rw [hnil, Walk.support_nil, List.mem_singleton] at hmem
      exact (hparent_adj p hp).ne hmem) (fun z hz ↦ by
      have hnil : (hT.connected.exists_isPath u u).choose = Walk.nil := by
        have := hT.isAcyclic.subsingleton_path u u
        exact congrArg Subtype.val
          (Subsingleton.elim ⟨_, (hT.connected.exists_isPath u u).choose_spec⟩
            ⟨Walk.nil, Walk.IsPath.nil⟩)
      rw [hnil, Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ hu_in)
    omega
  | succ fuel ih =>
    let childVerts := (adj u).filter (fun w ↦ isInner w && (parent != some w))
    have hcw_nodup : childVerts.Nodup := (hadj u).1.filter _
    have hcw_spec : ∀ w : Fin n, w ∈ childVerts ↔
        G.Adj u w ∧ isInner w = true ∧ parent ≠ some w := by
      intro w
      simp only [childVerts, List.mem_filter, (hadj u).2 w, Bool.and_eq_true, bne_iff_ne, ne_eq]
    have hchild_ok : ∀ w ∈ childVerts,
        let r := buildTreeM adj isInner fuel (some u) w
        r.ret.root = w ∧
        IsInducedSubtree G r.ret ∧
        (∀ x : Fin n, x ∈ r.ret.verts ↔
          u ∉ (hT.connected.exists_isPath w x).choose.support ∧
          ∀ z ∈ (hT.connected.exists_isPath w x).choose.support, isInner z = true) ∧
        r.time ≤ (r.ret.verts.map (fun v ↦ (adj v).length + 1)).sum := by
      intro w hw
      obtain ⟨huw, hw_in, hwp⟩ := (hcw_spec w).mp hw
      have hih := ih (some u) w hw_in (fun p hp ↦ by cases hp; exact huw) (fun x hx_u hx_in ↦ by
        have hxu : u ∉ (hT.connected.exists_isPath w x).choose.support := hx_u u rfl
        let q := (hT.connected.exists_isPath w x).choose
        have hq : q.IsPath := (hT.connected.exists_isPath w x).choose_spec
        have hcons_path : (Walk.cons huw q).IsPath := hq.cons hxu
        have huniq : (hT.connected.exists_isPath u x).choose = Walk.cons huw q := by
          have := hT.isAcyclic.subsingleton_path u x
          exact congrArg Subtype.val
            (Subsingleton.elim ⟨_, (hT.connected.exists_isPath u x).choose_spec⟩
              ⟨Walk.cons huw q, hcons_path⟩)
        have hlt := hfuel x (fun p hp hp_mem ↦ by
          rw [huniq, Walk.support_cons, List.mem_cons] at hp_mem
          rcases hp_mem with rfl | hp_q
          · exact (hparent_adj p hp).ne rfl
          · exact not_mem_support_of_adj_parent hT (hparent_adj p hp) huw
              (fun h ↦ hwp (by rw [hp, h])) hq hxu hp_q) (fun z hz ↦ by
          rw [huniq, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact hu_in
          · exact hx_in z hz')
        rw [huniq, Walk.length_cons] at hlt
        change q.length < fuel
        omega)
      refine ⟨hih.1, hih.2.1, fun x ↦ ?_, hih.2.2.2⟩
      simpa using hih.2.2.1 x
    have hforest_ret : ∀ ws : List (Fin n),
        (buildForestM adj isInner fuel (some u) ws).ret =
          ws.map (fun w ↦ (buildTreeM adj isInner fuel (some u) w).ret) := by
      intro ws
      induction ws with
      | nil => simp [buildForestM, TimeM.ret_pure]
      | cons w ws ihw =>
        simp [buildForestM, TimeM.ret_bind, ihw]
    have hforest_time : ∀ ws : List (Fin n),
        (buildForestM adj isInner fuel (some u) ws).time =
          (ws.map (fun w ↦ (buildTreeM adj isInner fuel (some u) w).time)).sum := by
      intro ws
      induction ws with
      | nil => simp [buildForestM, TimeM.time_pure]
      | cons w ws ihw =>
        simp [buildForestM, TimeM.time_bind, ihw]
    let cs := childVerts.map (fun w ↦ (buildTreeM adj isInner fuel (some u) w).ret)
    have hret_eq : (buildTreeM adj isInner (fuel + 1) parent u).ret = .node u cs := by
      simp [buildTreeM, TimeM.ret_bind, hforest_ret, cs, childVerts]
    have htime_eq : (buildTreeM adj isInner (fuel + 1) parent u).time =
        ((adj u).length + 1) +
          (childVerts.map (fun w ↦ (buildTreeM adj isInner fuel (some u) w).time)).sum := by
      simp [buildTreeM, TimeM.time_bind, TimeM.time_tick, hforest_time, childVerts]
    have hmem_child : ∀ {w : Fin n} (hw : w ∈ childVerts) {x : Fin n},
        x ∈ (buildTreeM adj isInner fuel (some u) w).ret.verts →
        (hT.connected.exists_isPath u x).choose =
          Walk.cons ((hcw_spec w).mp hw).1 (hT.connected.exists_isPath w x).choose := by
      intro w hw x hx
      obtain ⟨_, _, hspec, _⟩ := hchild_ok w hw
      obtain ⟨hu_not, _⟩ := (hspec x).mp hx
      have huw := ((hcw_spec w).mp hw).1
      have hq := (hT.connected.exists_isPath w x).choose_spec
      have := hT.isAcyclic.subsingleton_path u x
      exact congrArg Subtype.val
        (Subsingleton.elim ⟨_, (hT.connected.exists_isPath u x).choose_spec⟩
          ⟨Walk.cons huw _, hq.cons hu_not⟩)
    have hdisj_children : ∀ {w₁ w₂ : Fin n} (hw₁ : w₁ ∈ childVerts) (hw₂ : w₂ ∈ childVerts),
        w₁ ≠ w₂ → ∀ x ∈ (buildTreeM adj isInner fuel (some u) w₁).ret.verts,
        x ∉ (buildTreeM adj isInner fuel (some u) w₂).ret.verts := by
      intro w₁ w₂ hw₁ hw₂ hne x hx₁ hx₂
      have hp₁ := hmem_child hw₁ hx₁
      have hp₂ := hmem_child hw₂ hx₂
      have hsnd := congrArg Walk.snd (hp₁.symm.trans hp₂)
      simp only [Walk.snd_cons] at hsnd
      exact hne hsnd
    have hno_cross : ∀ {w₁ w₂ : Fin n} (hw₁ : w₁ ∈ childVerts) (hw₂ : w₂ ∈ childVerts),
        w₁ ≠ w₂ → ∀ x ∈ (buildTreeM adj isInner fuel (some u) w₁).ret.verts,
        ∀ y ∈ (buildTreeM adj isInner fuel (some u) w₂).ret.verts, ¬G.Adj x y := by
      intro w₁ w₂ hw₁ hw₂ hne x hx₁ y hy₂ hxy
      have hp₁ := hmem_child hw₁ hx₁
      have hp₂ := hmem_child hw₂ hy₂
      have hpx := (hT.connected.exists_isPath u x).choose_spec
      have hpy := (hT.connected.exists_isPath u y).choose_spec
      by_cases hx_in : x ∈ (hT.connected.exists_isPath u y).choose.support
      · have hcat := hT.isAcyclic.path_concat hpx hpy hxy hx_in
        have hsnd_eq : (hT.connected.exists_isPath u y).choose.snd = w₁ := by
          rw [hcat, hp₁]
          change (Walk.cons _ _).snd = w₁
          rw [Walk.snd_cons]
        rw [hp₂, Walk.snd_cons] at hsnd_eq
        exact hne hsnd_eq.symm
      · have hy_in : y ∈ (hT.connected.exists_isPath u x).choose.support :=
          hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpx hpy hxy hx_in
        have hcat := hT.isAcyclic.path_concat hpy hpx hxy.symm hy_in
        have hsnd_eq : (hT.connected.exists_isPath u x).choose.snd = w₂ := by
          rw [hcat, hp₂]
          change (Walk.cons _ _).snd = w₂
          rw [Walk.snd_cons]
        rw [hp₁, Walk.snd_cons] at hsnd_eq
        exact hne hsnd_eq
    dsimp only
    rw [hret_eq]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · unfold IsInducedSubtree
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [RootedTree.verts, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hu_mem
          rcases List.mem_flatMap.mp hu_mem with ⟨c, hc, hu_c⟩
          rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩
          exact ((hchild_ok w hw).2.2.1 u).mp hu_c |>.1 (Walk.end_mem_support _)
        · have hfm : cs.flatMap RootedTree.verts =
              childVerts.flatMap (fun w ↦ (buildTreeM adj isInner fuel (some u) w).ret.verts) := by
            simp [cs, List.flatMap_map]
          rw [hfm]
          have hnd_fm : ∀ ws : List (Fin n), ws.Nodup →
              (∀ w ∈ ws, ((buildTreeM adj isInner fuel (some u) w).ret.verts).Nodup) →
              (∀ w₁ ∈ ws, ∀ w₂ ∈ ws, w₁ ≠ w₂ →
                ∀ x ∈ (buildTreeM adj isInner fuel (some u) w₁).ret.verts,
                x ∉ (buildTreeM adj isInner fuel (some u) w₂).ret.verts) →
              (ws.flatMap (fun w ↦ (buildTreeM adj isInner fuel (some u) w).ret.verts)).Nodup := by
            intro ws
            induction ws with
            | nil => intro _ _ _; simp
            | cons w ws ihw =>
              intro hnd hverts hdisj
              rw [List.nodup_cons] at hnd
              rw [List.flatMap_cons, List.nodup_append]
              refine ⟨hverts w (List.mem_cons_self ..), ?_, ?_⟩
              · exact ihw hnd.2 (fun z hz ↦ hverts z (List.mem_cons_of_mem w hz))
                  (fun w₁ hw₁ w₂ hw₂ hne ↦
                    hdisj w₁ (List.mem_cons_of_mem w hw₁) w₂ (List.mem_cons_of_mem w hw₂) hne)
              · intro x hx y hy hxy
                subst hxy
                rcases List.mem_flatMap.mp hy with ⟨w', hw', hx'⟩
                have hne : w ≠ w' := fun h ↦ hnd.1 (h ▸ hw')
                exact hdisj w (List.mem_cons_self ..) w' (List.mem_cons_of_mem w hw') hne x hx hx'
          refine hnd_fm childVerts hcw_nodup (fun w hw ↦ ?_)
            (fun w₁ hw₁ w₂ hw₂ hne ↦ hdisj_children hw₁ hw₂ hne)
          have h := (hchild_ok w hw).2.1
          cases ht : (buildTreeM adj isInner fuel (some u) w).ret with
          | node a bs =>
            rw [ht] at h
            unfold IsInducedSubtree at h
            exact h.1
      · intro c hc
        rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩
        exact (hchild_ok w hw).2.1
      · intro c hc
        rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩
        rw [(hchild_ok w hw).1]
        exact ((hcw_spec w).mp hw).1
      · intro c hc x hx hux
        rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩
        rw [(hchild_ok w hw).1]
        have hp := hmem_child hw hx
        have hpx := (hT.connected.exists_isPath u x).choose_spec
        have h1 : (hT.connected.exists_isPath u x).choose = Walk.cons hux Walk.nil := by
          have := hT.isAcyclic.subsingleton_path u x
          exact congrArg Subtype.val
            (Subsingleton.elim ⟨_, hpx⟩
              ⟨Walk.cons hux Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hux.ne])⟩)
        have hs := congrArg Walk.snd (h1.symm.trans hp)
        simp only [Walk.snd_cons] at hs
        exact hs
      · intro c₁ hc₁ c₂ hc₂ hne x hx y hy
        rcases List.mem_map.mp hc₁ with ⟨w₁, hw₁, rfl⟩
        rcases List.mem_map.mp hc₂ with ⟨w₂, hw₂, rfl⟩
        have hwne : w₁ ≠ w₂ := fun h ↦ hne (by subst h; rfl)
        exact hno_cross hw₁ hw₂ hwne x hx y hy
    · intro x
      simp only [RootedTree.verts, List.mem_cons, List.mem_flatMap, cs, List.mem_map]
      constructor
      · rintro (hx_eq | ⟨c, ⟨w, hw, rfl⟩, hx⟩)
        · rw [hx_eq]
          have hnil : (hT.connected.exists_isPath u u).choose = Walk.nil := by
            have := hT.isAcyclic.subsingleton_path u u
            exact congrArg Subtype.val
              (Subsingleton.elim ⟨_, (hT.connected.exists_isPath u u).choose_spec⟩
                ⟨Walk.nil, Walk.IsPath.nil⟩)
          rw [hnil, Walk.support_nil]
          exact ⟨fun p hp hm ↦ (hparent_adj p hp).ne (List.mem_singleton.mp hm),
            fun z hz ↦ (List.mem_singleton.mp hz) ▸ hu_in⟩
        · have hp := hmem_child hw hx
          obtain ⟨hu_not, hq_in⟩ := ((hchild_ok w hw).2.2.1 x).mp hx
          obtain ⟨huw, _, hwp⟩ := (hcw_spec w).mp hw
          refine ⟨fun p hp_eq hp_mem ↦ ?_, fun z hz ↦ ?_⟩
          · rw [hp, Walk.support_cons, List.mem_cons] at hp_mem
            rcases hp_mem with rfl | hp_q
            · exact (hparent_adj p hp_eq).ne rfl
            · exact not_mem_support_of_adj_parent hT (hparent_adj p hp_eq) huw
                (fun h ↦ hwp (by rw [hp_eq, h]))
                (hT.connected.exists_isPath w x).choose_spec hu_not hp_q
          · rw [hp, Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hu_in
            · exact hq_in z hz'
      · rintro ⟨hx_p, hx_in⟩
        by_cases hxu : x = u
        · exact Or.inl hxu
        · right
          have hp_spec : (hT.connected.exists_isPath u x).choose.IsPath :=
            (hT.connected.exists_isPath u x).choose_spec
          generalize hpeq : (hT.connected.exists_isPath u x).choose = p at hp_spec hx_p hx_in
          cases p with
          | nil => exact False.elim (hxu rfl)
          | @cons _ w _ huw q =>
            have hq : q.IsPath := hp_spec.of_cons
            have hu_not : u ∉ q.support := (List.nodup_cons.mp hp_spec.support_nodup).1
            have hw_in : isInner w = true := hx_in w (by simp [Walk.support_cons])
            have hwp : parent ≠ some w := fun h ↦
              hx_p w h (by simp [Walk.support_cons])
            have hw_mem : w ∈ childVerts := (hcw_spec w).mpr ⟨huw, hw_in, hwp⟩
            have hq_uniq : (hT.connected.exists_isPath w x).choose = q := by
              have := hT.isAcyclic.subsingleton_path w x
              exact congrArg Subtype.val
                (Subsingleton.elim ⟨_, (hT.connected.exists_isPath w x).choose_spec⟩ ⟨q, hq⟩)
            refine ⟨_, ⟨w, hw_mem, rfl⟩, ((hchild_ok w hw_mem).2.2.1 x).mpr ⟨?_, ?_⟩⟩
            · rwa [hq_uniq]
            · intro z hz
              rw [hq_uniq] at hz
              exact hx_in z (List.mem_cons_of_mem u hz)
    · rw [htime_eq, RootedTree.verts, List.map_cons, List.sum_cons, List.map_flatMap]
      have hsum_le : ∀ ws : List (Fin n),
          (∀ w ∈ ws, (buildTreeM adj isInner fuel (some u) w).time ≤
            ((buildTreeM adj isInner fuel (some u) w).ret.verts.map
              (fun v ↦ (adj v).length + 1)).sum) →
          (ws.map (fun w ↦ (buildTreeM adj isInner fuel (some u) w).time)).sum ≤
          (ws.flatMap (fun w ↦ (buildTreeM adj isInner fuel (some u) w).ret.verts.map
            (fun v ↦ (adj v).length + 1))).sum := by
        intro ws
        induction ws with
        | nil => intro _; simp
        | cons w ws ihw =>
          intro hws
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append]
          have hw := hws w (List.mem_cons_self ..)
          have hrest := ihw (fun z hz ↦ hws z (List.mem_cons_of_mem w hz))
          omega
      have hbound := hsum_le childVerts (fun w hw ↦ (hchild_ok w hw).2.2.2)
      have hfm : (cs.flatMap (fun a ↦ a.verts.map (fun v ↦ (adj v).length + 1))) =
          childVerts.flatMap (fun w ↦ (buildTreeM adj isInner fuel (some u) w).ret.verts.map
            (fun v ↦ (adj v).length + 1)) := by
        simp [cs, List.flatMap_map]
      rw [hfm]
      omega

private lemma foldl_max_le {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    (∀ x ∈ l, f x ≤ l.foldl (fun acc v ↦ max acc (f v)) init) ∧
    (init ≤ l.foldl (fun acc v ↦ max acc (f v)) init) ∧
    (∀ M, init ≤ M → (∀ x ∈ l, f x ≤ M) → l.foldl (fun acc v ↦ max acc (f v)) init ≤ M) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (max init (f a))
    refine ⟨fun x hx ↦ ?_, (le_max_left init (f a)).trans h2, fun M hM hx ↦ ?_⟩
    · rcases List.mem_cons.mp hx with hxa | hx'
      · rw [hxa]
        exact (le_max_right init (f a)).trans h2
      · exact h1 x hx'
    · exact h3 M (max_le hM (hx a (List.mem_cons_self ..)))
        (fun x hx' ↦ hx x (List.mem_cons_of_mem a hx'))

private lemma adj_length_eq_degree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hadj : IsValidAdjList G adj) (v : Fin n) :
    (adj v).length = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup (hadj v).1]
  congr 1
  ext w
  simp [List.mem_toFinset, (hadj v).2 w, SimpleGraph.mem_neighborFinset]

private lemma sum_adj_length_tree {n : ℕ} {G : SimpleGraph (Fin n)}
    (hT : G.IsTree) {adj : Fin n → List (Fin n)} (hadj : IsValidAdjList G adj) :
    ∑ v : Fin n, (adj v).length ≤ 2 * n := by
  classical
  have h1 : ∑ v : Fin n, (adj v).length = ∑ v : Fin n, G.degree v :=
    Finset.sum_congr rfl (fun v _ ↦ adj_length_eq_degree hadj v)
  rw [h1, G.sum_degrees_eq_twice_card_edges]
  have hedge := hT.card_edgeFinset
  simp only [Fintype.card_fin] at hedge
  omega

/-- **Theorem 1 (`theo:1`, `main.tex:168-172`)**: For any finite tree $T$ with $n$ nodes and
maximum degree $\Delta$, represented by its adjacency lists `adj`, both the number of fixed
points $|\mathcal{F}_{\mathcal{M}}(T)|$ and the number of pure 2-cycles
$|\mathcal{P}_{\mathcal{M}}(T)|$ (for $\mathcal{M} \in \{\mathcal{MIN}, \mathcal{MAJ}\}$)
are computed exactly by `countFixedPointsM` and `countPureTwoCyclesM` in $O(n \Delta)$ time
(explicitly, at most $6 (n \Delta + 1)$ time steps in `Cslib.Algorithms.Lean.TimeM ℕ`). -/
theorem theorem1_counting_algorithm {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hT : G.IsTree) {adj : Fin n → List (Fin n)} (hadj : IsValidAdjList G adj) (r : Rule) :
    (countFixedPointsM n adj).ret = (fixedPoints G r).card ∧
    (countPureTwoCyclesM n adj).ret = (pureTwoCycles G r).card ∧
    (countFixedPointsM n adj).time ≤ 6 * (n * G.maxDegree + 1) ∧
    (countPureTwoCyclesM n adj).time ≤ 6 * (n * G.maxDegree + 1) := by
  classical
  have hn_pos : 0 < n := by
    have := hT.connected.nonempty
    exact Fintype.card_pos_iff.mpr this |> fun h ↦ by simpa using h
  have hdeg_eq : ∀ v : Fin n, (adj v).length = G.degree v := adj_length_eq_degree hadj
  have hinner_eq : ∀ v : Fin n, decide (2 ≤ (adj v).length) = true ↔ IsInner G v := by
    intro v; simp [hdeg_eq v, isInner_iff]
  let innerVerts := (List.finRange n).filter (fun v ↦ 2 ≤ (adj v).length)
  cases hIV : innerVerts with
  | nil =>
    have hno_inner : ∀ v : Fin n, G.degree v ≤ 1 := by
      intro v
      by_contra hgt
      have hmem : v ∈ innerVerts := by
        simp [innerVerts, hdeg_eq v]; omega
      rw [hIV] at hmem
      simp at hmem
    have hn_le2 : n ≤ 2 := by
      have hedge := hT.card_edgeFinset
      have hhand := G.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : Fin n, G.degree v ≤ n := by
        calc ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, 1 :=
              Finset.sum_le_sum (fun v _ ↦ hno_inner v)
          _ = n := by simp
      simp only [Fintype.card_fin] at hedge
      omega
    have hfix1 : (eFix G).card = 1 := by
      have hsub : eFix G = {∅} := by
        ext F
        simp only [mem_eFix_iff, isFLegal_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hdeg⟩
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            have h1 := one_le_edgeDeg_of_mem he (Sym2.mem_mk_left a b)
            have := hdeg a
            have := hno_inner a
            omega
        · rintro rfl; exact ⟨Finset.empty_subset _, fun v ↦ by simp⟩
      rw [hsub, Finset.card_singleton]
    have hpure_eq : (ePure G).card = if n = 2 then 1 else 0 := by
      by_cases hn2 : n = 2
      · simp only [hn2, ↓reduceIte]
        have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp [hn2])
        have hmin1 := hT.minDegree_eq_one_of_nontrivial
        have hsub : ePure G = {∅} := by
          ext F
          simp only [mem_ePure_iff, isPLegal_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hdeg⟩
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            induction e using Sym2.ind with
            | _ a b =>
              have h1 := one_le_edgeDeg_of_mem he (Sym2.mem_mk_left a b)
              have := hdeg a; have := hno_inner a; omega
          · rintro rfl
            refine ⟨Finset.empty_subset _, fun v ↦ ?_⟩
            have := G.minDegree_le_degree v
            rw [edgeDeg_empty]; omega
        rw [hsub, Finset.card_singleton]
      · simp only [hn2, ↓reduceIte]
        have hn1 : n = 1 := by omega
        have hsub : ePure G = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro F hF
          rw [mem_ePure_iff, isPLegal_iff] at hF
          have hdeg0 : G.degree ⟨0, hn_pos⟩ = 0 := by
            have := G.degree_lt_card_verts ⟨0, hn_pos⟩
            simp only [Fintype.card_fin] at this
            omega
          have := hF.2 ⟨0, hn_pos⟩
          omega
        rw [hsub, Finset.card_empty]
    have hD_ge : n ≤ n * G.maxDegree + 1 := by
      by_cases hn1 : n = 1
      · omega
      · have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
        have hmin1 := hT.minDegree_eq_one_of_nontrivial
        have hle := G.minDegree_le_degree ⟨0, hn_pos⟩
        have hmax := G.degree_le_maxDegree ⟨0, hn_pos⟩
        have hD1 : 1 ≤ G.maxDegree := by omega
        nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [card_fixedPoints_eq_two_mul_card_eFix hT r, hfix1]
      unfold countFixedPointsM
      have hn0 : n ≠ 0 := by omega
      simp only [innerVerts] at hIV
      simp [hIV, hn0]
    · rw [card_pureTwoCycles_eq_two_mul_card_ePure hT r, hpure_eq]
      unfold countPureTwoCyclesM
      simp only [innerVerts] at hIV
      simp only [hIV, TimeM.ret_bind]
      split_ifs <;> rfl
    · unfold countFixedPointsM
      simp only [innerVerts] at hIV
      simp only [hIV, TimeM.time_bind, TimeM.time_tick]
      split_ifs <;> simp only [TimeM.time_pure] <;> omega
    · unfold countPureTwoCyclesM
      simp only [innerVerts] at hIV
      simp only [hIV, TimeM.time_bind, TimeM.time_tick]
      split_ifs <;> simp only [TimeM.time_pure] <;> omega
  | cons rootVert rest =>
    have hroot_mem : rootVert ∈ innerVerts := by rw [hIV]; exact List.mem_cons_self ..
    have hroot_inner : IsInner G rootVert := by
      have hm := (List.mem_filter.mp hroot_mem).2
      rw [hdeg_eq, isInner_iff] at *
      exact of_decide_eq_true hm
    have hne_inner : (innerNodes G).Nonempty :=
      ⟨rootVert, mem_innerNodes_iff.mpr (isInner_iff.mp hroot_inner)⟩
    have hTR_tree : (leafPruned G).IsTree := isTree_leafPruned hT hne_inner
    have hn_ge3 : 3 ≤ n := by
      have h2 := isInner_iff.mp hroot_inner
      have hlt := G.degree_lt_card_verts rootVert
      simp only [Fintype.card_fin] at hlt
      omega
    have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    have hmin_deg : ∀ v : Fin n, 1 ≤ G.degree v := fun v ↦ by
      have h1 := hT.minDegree_eq_one_of_nontrivial
      have := G.minDegree_le_degree v
      omega
    have hDelta_ge2 : 2 ≤ G.maxDegree :=
      (isInner_iff.mp hroot_inner).trans (G.degree_le_maxDegree rootVert)
    let isInnerBool : Fin n → Bool := fun v ↦ decide (2 ≤ (adj v).length)
    have hfuel : ∀ x : Fin n,
        (∀ p, (none : Option (Fin n)) = some p →
          p ∉ (hT.connected.exists_isPath rootVert x).choose.support) →
        (∀ z ∈ (hT.connected.exists_isPath rootVert x).choose.support, isInnerBool z = true) →
        (hT.connected.exists_isPath rootVert x).choose.length < n := by
      intro x _ _
      have hlt := (hT.connected.exists_isPath rootVert x).choose_spec.length_lt
      simpa using hlt
    have hspec := buildTreeM_spec hT hadj isInnerBool n none rootVert
      ((hinner_eq rootVert).mpr hroot_inner) (fun _ h ↦ by cases h) hfuel
    let rt := (buildTreeM adj isInnerBool n none rootVert).ret
    have hrt_root : rt.root = rootVert := hspec.1
    have hrt_sub : IsInducedSubtree G rt := hspec.2.1
    have hrt_verts : ∀ x : Fin n, x ∈ rt.verts ↔ IsInner G x := by
      intro x
      rw [hspec.2.2.1 x]
      constructor
      · rintro ⟨_, h⟩
        exact (hinner_eq x).mp (h x (Walk.end_mem_support _))
      · intro hx
        refine ⟨(fun _ h ↦ by cases h), fun z hz ↦ (hinner_eq z).mpr ?_⟩
        obtain ⟨q, hq⟩ := hTR_tree.connected.exists_isPath ⟨rootVert, hroot_inner⟩ ⟨x, hx⟩
        let qG : G.Walk rootVert x :=
          q.map ⟨Subtype.val, fun h ↦ leafPruned_adj_iff.mp h⟩
        have hqG_path : qG.IsPath := hq.map (by intro a b h; exact Subtype.ext h)
        have huniq : (hT.connected.exists_isPath rootVert x).choose = qG := by
          have := hT.isAcyclic.subsingleton_path rootVert x
          exact congrArg Subtype.val
            (Subsingleton.elim ⟨_, (hT.connected.exists_isPath rootVert x).choose_spec⟩
              ⟨qG, hqG_path⟩)
        rw [huniq] at hz
        have hsup : qG.support = q.support.map Subtype.val := Walk.support_map _ _
        rw [hsup, List.mem_map] at hz
        rcases hz with ⟨z', _, rfl⟩
        exact z'.prop
    have hrt_nodup : rt.verts.Nodup := by
      cases hrt : rt with
      | node _ _ =>
        rw [hrt] at hrt_sub
        unfold IsInducedSubtree at hrt_sub
        exact hrt_sub.1
    have hrt_size_le : rt.size ≤ n := by
      rw [← rootedTree_verts_length, ← List.toFinset_card_of_nodup hrt_nodup]
      exact Finset.card_le_univ _ |>.trans (by simp)
    have hbuild_time : (buildTreeM adj isInnerBool n none rootVert).time ≤ 3 * n := by
      have ht : (buildTreeM adj isInnerBool n none rootVert).time ≤
          (rt.verts.map (fun v ↦ (adj v).length + 1)).sum := hspec.2.2.2
      have hsum_eq : (rt.verts.map (fun v ↦ (adj v).length + 1)).sum =
          ∑ v ∈ rt.verts.toFinset, ((adj v).length + 1) := by
        rw [← List.sum_toFinset _ hrt_nodup]
      have hsum_le : ∑ v ∈ rt.verts.toFinset, ((adj v).length + 1) ≤
          ∑ v : Fin n, ((adj v).length + 1) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      have htot : ∑ v : Fin n, ((adj v).length + 1) ≤ 3 * n := by
        rw [Finset.sum_add_distrib]
        have h1 := sum_adj_length_tree hT hadj
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      omega
    let hind_iso : G.induce (↑rt.verts.toFinset : Set (Fin n)) ≃g leafPruned G :=
      { toFun := fun x ↦ ⟨x.val, (hrt_verts x.val).mp (List.mem_toFinset.mp x.prop)⟩
        invFun := fun x ↦ ⟨x.val, List.mem_toFinset.mpr ((hrt_verts x.val).mpr x.prop)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := fun {a b} ↦ by simp [leafPruned_adj_iff] }
    have hcap_iso : ∀ cap : Fin n → ℕ,
        wCountUnclamped (G.induce (↑rt.verts.toFinset : Set (Fin n)))
          ⟨rt.root, List.mem_toFinset.mpr (mem_verts_root rt)⟩ (fun x ↦ cap x.val) (cap rootVert) =
        wCount (leafPruned G) ⟨rootVert, hroot_inner⟩ (fun x ↦ cap x.val) (cap rootVert) := by
      intro cap
      rw [wCount_self]
      have hle_root : (cap rootVert : ℤ) ≤
          ((fun x : (↑rt.verts.toFinset : Set (Fin n)) ↦ cap x.val)
            ⟨rt.root, List.mem_toFinset.mpr (mem_verts_root rt)⟩ : ℕ) := by
        simp [hrt_root]
      rw [← wCount_eq_wCountUnclamped_of_le (G.induce (↑rt.verts.toFinset : Set (Fin n)))
        ⟨rt.root, List.mem_toFinset.mpr (mem_verts_root rt)⟩ (fun x ↦ cap x.val) hle_root]
      have hself : wCount (G.induce (↑rt.verts.toFinset : Set (Fin n)))
          ⟨rt.root, List.mem_toFinset.mpr (mem_verts_root rt)⟩ (fun x ↦ cap x.val)
          (cap rootVert : ℕ) =
          (capLegal (G.induce (↑rt.verts.toFinset : Set (Fin n))) (fun x ↦ cap x.val)).card := by
        have hcap_r : cap rootVert =
            (fun x : (↑rt.verts.toFinset : Set (Fin n)) ↦ cap x.val)
              ⟨rt.root, List.mem_toFinset.mpr (mem_verts_root rt)⟩ := by
          simp [hrt_root]
        rw [hcap_r]
        exact wCount_self _ _ _
      rw [hself]
      let f : (↑rt.verts.toFinset : Set (Fin n)) ↪ LeafPrunedVert G := hind_iso.toEquiv.toEmbedding
      let g : LeafPrunedVert G ↪ (↑rt.verts.toFinset : Set (Fin n)) :=
        hind_iso.symm.toEquiv.toEmbedding
      refine Finset.card_bij (fun F _ ↦ F.map f.sym2Map) ?_ ?_ ?_
      · intro F hF
        rw [mem_capLegal_iff] at hF ⊢
        refine ⟨?_, fun w ↦ ?_⟩
        · intro x hx
          rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
          have hy' := SimpleGraph.mem_edgeFinset.mp (hF.1 hy)
          rw [SimpleGraph.mem_edgeFinset]
          induction y using Sym2.ind with
          | _ a b => exact hind_iso.map_rel_iff.mpr hy'
        · have hw : w = f (hind_iso.symm w) := (hind_iso.apply_symm_apply w).symm
          rw [hw, edgeDeg_map]
          have hval : (f (hind_iso.symm w)).val = (hind_iso.symm w).val := rfl
          rw [hval]
          exact hF.2 (hind_iso.symm w)
      · intro _ _ _ _ h; exact Finset.map_injective _ h
      · intro F' hF'
        refine ⟨F'.map g.sym2Map, ?_, ?_⟩
        · rw [mem_capLegal_iff] at hF' ⊢
          refine ⟨?_, fun v ↦ ?_⟩
          · intro x hx
            rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
            have hy' := SimpleGraph.mem_edgeFinset.mp (hF'.1 hy)
            rw [SimpleGraph.mem_edgeFinset]
            induction y using Sym2.ind with
            | _ a b => exact hind_iso.symm.map_rel_iff.mpr hy'
          · have hv : v = g (hind_iso v) := (hind_iso.symm_apply_apply v).symm
            rw [hv, edgeDeg_map]
            have hval : (g (hind_iso v)).val = (hind_iso v).val := rfl
            rw [hval]
            exact hF'.2 (hind_iso v)
        · ext z
          simp only [Finset.mem_map, Function.Embedding.sym2Map_apply]
          constructor
          · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
            have hfg : Sym2.map f (Sym2.map g w) = w := by
              induction w using Sym2.ind with
              | _ a b =>
                change s(hind_iso (hind_iso.symm a), hind_iso (hind_iso.symm b)) = s(a, b)
                simp
            rwa [hfg]
          · intro hz
            refine ⟨Sym2.map g z, ⟨z, hz, rfl⟩, ?_⟩
            induction z using Sym2.ind with
            | _ a b =>
              change s(hind_iso (hind_iso.symm a), hind_iso (hind_iso.symm b)) = s(a, b)
              simp
    let capFix : Fin n → ℕ := fun v ↦ (adj v).length / 2
    let capPure : Fin n → ℕ := fun v ↦ ((adj v).length - 1) / 2
    let BFix := (List.finRange n).foldl (fun acc v ↦ max acc (capFix v)) 0
    let BPure := (List.finRange n).foldl (fun acc v ↦ max acc (capPure v)) 0
    have hBFix_spec := foldl_max_le capFix (List.finRange n) 0
    have hBPure_spec := foldl_max_le capPure (List.finRange n) 0
    have hBFix_le : BFix ≤ G.maxDegree / 2 :=
      hBFix_spec.2.2 (G.maxDegree / 2) (Nat.zero_le _) fun v _ ↦ by
        dsimp only [capFix]
        rw [hdeg_eq v]
        exact Nat.div_le_div_right (G.degree_le_maxDegree v)
    have hBPure_le : BPure ≤ G.maxDegree / 2 :=
      hBPure_spec.2.2 (G.maxDegree / 2) (Nat.zero_le _) fun v _ ↦ by
        dsimp only [capPure]
        rw [hdeg_eq v]
        exact Nat.div_le_div_right ((Nat.sub_le _ _).trans (G.degree_le_maxDegree v))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [card_fixedPoints_eq_two_mul_card_eFix hT r]
      unfold countFixedPointsM
      simp only [innerVerts] at hIV
      simp only [hIV, TimeM.ret_bind, TimeM.ret_pure]
      congr 1
      have hcorr := algoRunTreeM_correct capFix BFix rt hrt_sub
        (fun v _ ↦ hBFix_spec.1 v (List.mem_finRange v))
        (capFix rootVert) (hBFix_spec.1 rootVert (List.mem_finRange rootVert))
      change getRow (algoRunTreeM capFix BFix rt).ret (capFix rootVert) = (eFix G).card
      rw [hcorr, hcap_iso capFix]
      have hcap_eq : (fun x : LeafPrunedVert G ↦ capFix x.val) =
          (fun x ↦ G.degree x.val / 2) :=
        funext fun x ↦ by simp [capFix, hdeg_eq x.val]
      rw [hcap_eq, show capFix rootVert = G.degree rootVert / 2 from by simp [capFix, hdeg_eq]]
      exact (lem_observation ⟨rootVert, hroot_inner⟩).symm
    · rw [card_pureTwoCycles_eq_two_mul_card_ePure hT r]
      unfold countPureTwoCyclesM
      simp only [innerVerts] at hIV
      simp only [hIV, TimeM.ret_bind, TimeM.ret_pure]
      congr 1
      have hcorr := algoRunTreeM_correct capPure BPure rt hrt_sub
        (fun v _ ↦ hBPure_spec.1 v (List.mem_finRange v))
        (capPure rootVert) (hBPure_spec.1 rootVert (List.mem_finRange rootVert))
      change getRow (algoRunTreeM capPure BPure rt).ret (capPure rootVert) = (ePure G).card
      rw [hcorr, hcap_iso capPure]
      have hcap_eq : (fun x : LeafPrunedVert G ↦ capPure x.val) =
          (fun x ↦ (G.degree x.val - 1) / 2) :=
        funext fun x ↦ by simp [capPure, hdeg_eq x.val]
      rw [hcap_eq, show capPure rootVert = (G.degree rootVert - 1) / 2 from by
        simp [capPure, hdeg_eq]]
      exact (lem_observation_pure hmin_deg ⟨rootVert, hroot_inner⟩).symm
    · unfold countFixedPointsM
      simp only [innerVerts] at hIV
      simp only [hIV, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have hdp := algoRunTreeM_time capFix BFix rt
      have hmul : 2 * rt.size * (BFix + 1) ≤ n * G.maxDegree + 2 * n := by
        have h1 : 2 * (BFix + 1) ≤ G.maxDegree + 2 := by omega
        calc 2 * rt.size * (BFix + 1)
            = rt.size * (2 * (BFix + 1)) := by ring
          _ ≤ n * (G.maxDegree + 2) := Nat.mul_le_mul hrt_size_le h1
          _ = n * G.maxDegree + 2 * n := by ring
      have h2n : 2 * n ≤ n * G.maxDegree := by nlinarith
      change (n + 1) + ((buildTreeM adj isInnerBool n none rootVert).time +
        ((n + 1) + (algoRunTreeM capFix BFix rt).time)) ≤ 6 * (n * G.maxDegree + 1)
      omega
    · unfold countPureTwoCyclesM
      simp only [innerVerts] at hIV
      simp only [hIV, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have hdp := algoRunTreeM_time capPure BPure rt
      have hmul : 2 * rt.size * (BPure + 1) ≤ n * G.maxDegree + 2 * n := by
        have h1 : 2 * (BPure + 1) ≤ G.maxDegree + 2 := by omega
        calc 2 * rt.size * (BPure + 1)
            = rt.size * (2 * (BPure + 1)) := by ring
          _ ≤ n * (G.maxDegree + 2) := Nat.mul_le_mul hrt_size_le h1
          _ = n * G.maxDegree + 2 * n := by ring
      have h2n : 2 * n ≤ n * G.maxDegree := by nlinarith
      change (n + 1) + ((buildTreeM adj isInnerBool n none rootVert).time +
        ((n + 1) + (algoRunTreeM capPure BPure rt).time)) ≤ 6 * (n * G.maxDegree + 1)
      omega

end Papers.arxiv_2312_13769
