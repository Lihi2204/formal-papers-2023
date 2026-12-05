module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farah Ben Naoum, Christophe Godin, Romain
   Azaïs, "Characterization of random walks on space of unordered trees using efficient metric
   simulation", arXiv:2308.10861, https://arxiv.org/abs/2308.10861. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10861.ForestMCFProblemB
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Incremental CUTED Algorithm and Complexity Analysis (`arXiv:2308.10861`, §3.2 & Appendix A)

Formalizes the full incremental tree edit distance algorithm (`alg:tree-edit-distance`,
`main.tex:342-455, 763-790`), proves exact preservation of the distance table and optimal MCF flows
across all four elementary edit operations (`incrementalUpdate_valid`,
`incrementalUpdate_treeDist_root`), and proves **Proposition 1** (`main.tex:503-551`) together with
the single-node edge-case witness (`proposition_1_single_node_witness`).

## Main definitions

* `emptyRightFlow`, `optimalFlowSingletonRight`: exact `O(m)` optimal flows for empty and
  singleton right forests (`main.tex:420`).
* `Pos.stepChild`: child-step position combinator inside a tree.
* `DistTable`, `DistTable.Valid`: stored distance information `δ(v, w)`, `δ_F(v, w)`, and optimal
  MCF flows `f*(v, w)` for all `(v, w) ∈ Pos T₀ × Pos T` (`main.tex:353`).
* `initDistTableSelf`: computable initial distance table for `(T₀, T₀)` at step `h = 0`.
* `incrementalUpdate`: computable incremental update algorithm (Algorithm 1, `main.tex:763-790`)
  reusing all non-ancestor entries unchanged and calling Problem B at `P(k)` and Problem A along
  `P⁺(P(k))`.
* `problemACost`, `problemBCost`, `incrementalOpCount`: exact operation-count model matching
  `main.tex:543`.

## Main results

* `incrementalUpdate_valid`, `incrementalUpdate_treeDist_root`: exactness of Algorithm 1
  (`treeDist .root .root = cutedDist T₀.toUnordered o.apply.toUnordered`).
* `incrementalUpdate_preserves_other_child`: non-ancestor subtrees are reused verbatim without
  recomputation (`main.tex:358`).
* `proposition_1_complexity_bound`: **Proposition 1** (`main.tex:503-551`) for `2 ≤ T'.size`.
* `proposition_1_complexity_bound_all`: unconditional bound valid for all trees (including
  `#T' = 1`).
* `proposition_1_single_node_witness`: compiling witness for the `#T' = 1` boundary case.
-/

public section

namespace Papers.arxiv_2308_10861

open OTree Cslib.Algorithms.Lean.MaxFlow

/-! ### 1. Empty-Right, Singleton-Right, and Diagonal Optimal Flows -/

/-- Exact optimal flow when the right forest is empty (`n = 0`). -/
@[expose] def emptyRightFlow {m : ℕ} (d : Fin m → Fin 0 → ℕ) (wL : Fin m → ℕ) (wR : Fin 0 → ℕ) :
    (forestCostNetwork d wL wR).Flow :=
  ofForestMapping d wL wR (ForestMapping.empty m 0) (by simp [ForestMapping.empty_pairs])

theorem emptyRightFlow_isMinCost {m : ℕ} (d : Fin m → Fin 0 → ℕ) (wL : Fin m → ℕ)
    (wR : Fin 0 → ℕ) : (emptyRightFlow d wL wR).IsMinCost := by
  rw [isMinCost_iff_totalCost_eq_minForestMappingCost (fun _ j => Fin.elim0 j)]
  rw [emptyRightFlow, totalCost_ofForestMapping]
  congr 1
  refine le_antisymm ?_ (minForestMappingCost_le _ _ _ _)
  refine le_minForestMappingCost _ _ _ fun M => ?_
  have hEq : M = ForestMapping.empty m 0 := by
    ext ⟨_, j⟩; exact Fin.elim0 j
  rw [hEq]

/-- Exact `O(m)` optimal flow when the right forest has a single subtree (`n = 1`), used in
internal-node insertion Case (ii) (`main.tex:420`). -/
@[expose] def optimalFlowSingletonRight {m : ℕ} (d : Fin m → Fin 1 → ℕ) (wL : Fin m → ℕ)
    (wR : Fin 1 → ℕ) : (forestCostNetwork d wL wR).Flow :=
  if hm : 0 < m then
    let iBest : Fin m := (List.finRange m).foldl
      (fun best i =>
        if (d i 0 : ℤ) - (wL i : ℤ) < (d best 0 : ℤ) - (wL best : ℤ) then i else best)
      ⟨0, hm⟩
    ofForestMapping d wL wR
      ⟨{(iBest, 0)}, by
        intro a ha b hb
        simp only [Finset.mem_singleton] at ha hb
        subst ha; subst hb; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
      (by simp; omega)
  else
    ofForestMapping d wL wR (ForestMapping.empty m 1)
      (by simp [ForestMapping.empty_pairs]; omega)

theorem optimalFlowSingletonRight_isMinCost {m : ℕ} (d : Fin m → Fin 1 → ℕ) (wL : Fin m → ℕ)
    (wR : Fin 1 → ℕ) :
    (optimalFlowSingletonRight d wL wR).IsMinCost := by
  intro g
  by_cases hm : 0 < m
  · simp only [optimalFlowSingletonRight, hm, ↓reduceDIte]
    set score : Fin m → ℤ := fun i => (d i 0 : ℤ) - (wL i : ℤ)
    set iBest := (List.finRange m).foldl
      (fun best i => if score i < score best then i else best) ⟨0, hm⟩
    have hiBest : ∀ i : Fin m, score iBest ≤ score i := by
      have hfold : ∀ (l : List (Fin m)) (acc : Fin m),
          score (l.foldl (fun best i => if score i < score best then i else best) acc) ≤
            score acc ∧
          ∀ x ∈ l,
            score (l.foldl (fun best i => if score i < score best then i else best) acc) ≤
              score x := by
        intro l
        induction l with
        | nil => intro acc; exact ⟨le_rfl, fun _ h => by simp at h⟩
        | cons x xs ih =>
          intro acc
          simp only [List.foldl_cons]
          split_ifs with hlt
          · obtain ⟨h1, h2⟩ := ih x
            refine ⟨h1.trans hlt.le, fun y hy => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hmem
            · exact h1
            · exact h2 y hmem
          · obtain ⟨h1, h2⟩ := ih acc
            refine ⟨h1, fun y hy => ?_⟩
            rcases List.mem_cons.mp hy with rfl | hmem
            · exact h1.trans (not_lt.mp hlt)
            · exact h2 y hmem
      exact fun i => (hfold (List.finRange m) ⟨0, hm⟩).2 i (List.mem_finRange i)
    rw [totalCost_ofForestMapping, totalCost_eq_toForestMapping_cost]
    set M := toForestMapping g
    have hMcard : M.pairs.card = 1 := by
      have hR := forestFlow_right_sum g 0
      have hth0 : g .theta (.right 0) = 0 := forestFlow_theta_right_zero_of_le g (by omega) 0
      have hex : ∃ i : Fin m, g (.left i) (.right 0) = 1 := by
        by_contra hall; push Not at hall
        have h0 : ∑ i : Fin m, g (.left i) (.right 0) = 0 := Finset.sum_eq_zero fun i _ => by
          have := forestFlow_le_one_left_right g i 0
          have := hall i; omega
        omega
      have hle1 := M.card_pairs_le_min
      obtain ⟨i, hi⟩ := hex
      have hpos : 0 < M.pairs.card :=
        Finset.card_pos.mpr ⟨(i, 0), (mem_toForestMapping_pairs_iff g i 0).mpr hi⟩
      omega
    obtain ⟨⟨i₁, j₁⟩, hp₁⟩ := Finset.card_eq_one.mp hMcard
    have hj₁ : j₁ = 0 := Fin.eq_zero j₁
    subst hj₁
    have hcost_singleton : ∀ i : Fin m, ∀ (M' : ForestMapping m 1), M'.pairs = {(i, 0)} →
        (M'.cost d wL wR : ℤ) = (∑ k : Fin m, (wL k : ℤ)) + score i := by
      intro i M' hMp
      have hL : M'.unmatchedLeft = Finset.univ.erase i := by
        ext k
        simp only [ForestMapping.mem_unmatchedLeft_iff, hMp, Finset.mem_singleton, Prod.mk.injEq,
          Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro h hk; exact h 0 ⟨hk, rfl⟩
        · intro hne j ⟨hk, _⟩; exact hne hk
      have hR : M'.unmatchedRight = ∅ := by
        ext j
        simp only [ForestMapping.mem_unmatchedRight_iff, hMp, Finset.mem_singleton, Prod.mk.injEq,
          Finset.notMem_empty, iff_false]
        push Not
        exact ⟨i, rfl, Fin.eq_zero j⟩
      have hsumL := Finset.add_sum_erase Finset.univ (fun k => (wL k : ℤ)) (Finset.mem_univ i)
      simp only [ForestMapping.cost_eq, hMp, Finset.sum_singleton, hL, hR, Finset.sum_empty,
        add_zero, Nat.cast_add, Nat.cast_sum, score]
      linarith
    rw [hcost_singleton iBest _ rfl, hcost_singleton i₁ M hp₁]
    linarith [hiBest i₁]
  · simp only [optimalFlowSingletonRight, hm, ↓reduceDIte]
    have hm0 : m = 0 := by omega
    subst hm0
    rw [totalCost_ofForestMapping, totalCost_eq_toForestMapping_cost]
    have hEq : toForestMapping g = ForestMapping.empty 0 1 := by
      ext ⟨i, _⟩; exact Fin.elim0 i
    rw [hEq]

/-- Reindex a feasible flow across a definitional/propositional equality of right forest sizes. -/
@[expose] def reindexRightFlow {m n n' : ℕ} (h : n = n')
    {d : Fin m → Fin n → ℕ} {wL : Fin m → ℕ} {wR : Fin n → ℕ}
    {d' : Fin m → Fin n' → ℕ} {wR' : Fin n' → ℕ}
    (f : (forestCostNetwork d wL wR).Flow) :
    (forestCostNetwork d' wL wR').Flow := by
  subst h
  exact castFlow f

/-- Build an exact optimal flow on any `forestCostNetwork` by running `CostNetwork.cycleCancelInt`
from an arbitrary maximum-cardinality matching (used only for initialization at `h = 0`). -/
@[expose] def initialOptimalFlow {m n : ℕ} (d : Fin m → Fin n → ℕ)
    (wL : Fin m → ℕ) (wR : Fin n → ℕ) : (forestCostNetwork d wL wR).Flow :=
  let M0 : ForestMapping m n :=
    ⟨(Finset.univ.filter fun k : Fin (min m n) => True).image
      (fun k => (⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_left m n)⟩,
        ⟨k.1, Nat.lt_of_lt_of_le k.2 (min_le_right m n)⟩)), by
      intro a ha b hb
      rw [Finset.mem_image] at ha hb
      obtain ⟨k₁, _, rfl⟩ := ha
      obtain ⟨k₂, _, rfl⟩ := hb
      simp [Fin.ext_iff]⟩
  have hcard : M0.pairs.card = min m n := by
    change ((Finset.univ.filter fun _ : Fin (min m n) => True).image _).card = min m n
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Fin.ext h.1
  let f0 := ofForestMapping d wL wR M0 hcard
  ((forestCostNetwork d wL wR).cycleCancelInt (forestNodeList m n) f0).flow

theorem initialOptimalFlow_isMinCost {m n : ℕ} (d : Fin m → Fin n → ℕ)
    (wL : Fin m → ℕ) (wR : Fin n → ℕ) :
    (initialOptimalFlow d wL wR).IsMinCost :=
  ((forestCostNetwork d wL wR).cycleCancelInt_correct (mem_forestNodeList m n) _).1

/-! ### 2. Distance Table Structure and Bottom-Up Column Constructor (`main.tex:353`) -/

/-- Append a single child step `i` beneath vertex `v` in `T`. -/
@[expose] def OTree.Pos.stepChild :
    {T : OTree} → (v : Pos T) → Fin (T.subtree v).children.length → Pos T
  | _, .root, i => .child i .root
  | _, .child k p, i => .child k (OTree.Pos.stepChild p i)

theorem subtree_stepChild : {T : OTree} → (v : Pos T) → (i : Fin (T.subtree v).children.length) →
    T.subtree (v.stepChild i) = (T.subtree v).children[i]
  | _, .root, _ => rfl
  | _, .child _ p, i => subtree_stepChild p i

theorem size_subtree_stepChild_lt {T : OTree} (v : Pos T)
    (i : Fin (T.subtree v).children.length) :
    (T.subtree (v.stepChild i)).size < (T.subtree v).size := by
  rw [subtree_stepChild]
  exact size_child_lt' (List.getElem_mem i.2)

/-- Stored distance information at all pairs `(v, w) ∈ Pos T₀ × Pos T` (`main.tex:353`):
subtree distances `δ(v, w)`, forest distances `δ_F(v, w)`, and optimal MCF flows `f*(v, w)`. -/
structure DistTable (T₀ T : OTree) where
  /-- Subtree edit distance `δ(T₀[v], T[w])`. -/
  treeDist : Pos T₀ → Pos T → ℕ
  /-- Forest edit distance `δ_F(T₀[v], T[w])`. -/
  forestDist : Pos T₀ → Pos T → ℕ
  /-- Optimal MCF flow `f*(v, w)` matching child forests `F₀[v]` and `F[w]`. -/
  optFlow : (v : Pos T₀) → (w : Pos T) →
    (forestCostNetwork
      (fun (i : Fin (T₀.subtree v).children.length) (j : Fin (T.subtree w).children.length) =>
        treeDist (v.stepChild i) (w.stepChild j))
      (fun i => (T₀.subtree v).children[i].size)
      (fun j => (T.subtree w).children[j].size)).Flow

/-- Correctness invariant for `DistTable T₀ T`: every entry matches Zhang's recursive DP distance
and every stored MCF flow is globally minimum-cost. -/
structure DistTable.Valid {T₀ T : OTree} (tab : DistTable T₀ T) : Prop where
  /-- Exact subtree edit distance at every `(v, w)`. -/
  treeDist_eq : ∀ v w, tab.treeDist v w = zhangDist (T₀.subtree v) (T.subtree w)
  /-- Exact forest edit distance at every `(v, w)`. -/
  forestDist_eq : ∀ v w, tab.forestDist v w = zhangForestDist (T₀.subtree v) (T.subtree w)
  /-- Global minimum-cost optimality of every stored MCF flow `f*(v, w)`. -/
  optFlow_min : ∀ v w, (tab.optFlow v w).IsMinCost

/-- If `tab : DistTable T₀ T` is valid, its root entry equals the CUTED distance `δ(T₀, T)`. -/
theorem DistTable.Valid.treeDist_root_eq_cutedDist {T₀ T : OTree} {tab : DistTable T₀ T}
    (hv : tab.Valid) :
    tab.treeDist .root .root = cutedDist T₀.toUnordered T.toUnordered := by
  rw [hv.treeDist_eq .root .root, subtree_root, subtree_root, zhangDist_eq_cutedDist]

/-- Restrict a distance table on `T = .node cs` to child `j` (`O(1)`, zero recomputation). -/
@[expose] def DistTable.restrictChild {T₀ : OTree} {cs : List OTree}
    (tab : DistTable T₀ (.node cs)) (j : Fin cs.length) : DistTable T₀ cs[j] where
  treeDist v p := tab.treeDist v (.child j p)
  forestDist v p := tab.forestDist v (.child j p)
  optFlow v p := tab.optFlow v (.child j p)

theorem DistTable.restrictChild_valid {T₀ : OTree} {cs : List OTree}
    {tab : DistTable T₀ (.node cs)} (hv : tab.Valid) (j : Fin cs.length) :
    (tab.restrictChild j).Valid where
  treeDist_eq v p := hv.treeDist_eq v (.child j p)
  forestDist_eq v p := hv.forestDist_eq v (.child j p)
  optFlow_min v p := hv.optFlow_min v (.child j p)

/-- Bottom-up evaluation of the root column `v ↦ δ(T₀[v], .node cs)` from already-computed child
tables `subTab` and root-level optimal MCF flows `rootFlow`. -/
@[expose] def evalRootDist (T₀ : OTree) (cs : List OTree)
    (subTab : (j : Fin cs.length) → DistTable T₀ cs[j])
    (rootFlow : (v : Pos T₀) →
      (forestCostNetwork
        (fun (i : Fin (T₀.subtree v).children.length) (j : Fin cs.length) =>
          (subTab j).treeDist (v.stepChild i) .root)
        (fun i => (T₀.subtree v).children[i].size)
        (fun j => cs[j].size)).Flow)
    (v : Pos T₀) : ℕ :=
  let fm : ℕ := (rootFlow v).totalCost.toNat
  let bR := (List.finRange cs.length).map fun j =>
    ((OTree.node cs).size - cs[j].size) + (subTab j).treeDist v .root
  let bL := (List.finRange (T₀.subtree v).children.length).map fun i =>
    have hterm : (T₀.subtree (v.stepChild i)).size < (T₀.subtree v).size :=
      size_subtree_stepChild_lt v i
    ((T₀.subtree v).size - (T₀.subtree v).children[i].size) +
      evalRootDist T₀ cs subTab rootFlow (v.stepChild i)
  listMin (listMin fm bR) bL
termination_by (T₀.subtree v).size

private theorem evalRootDist_eq (T₀ : OTree) (cs : List OTree)
    (subTab : (j : Fin cs.length) → DistTable T₀ cs[j])
    (rootFlow : (v : Pos T₀) →
      (forestCostNetwork
        (fun (i : Fin (T₀.subtree v).children.length) (j : Fin cs.length) =>
          (subTab j).treeDist (v.stepChild i) .root)
        (fun i => (T₀.subtree v).children[i].size)
        (fun j => cs[j].size)).Flow)
    (v : Pos T₀) :
    evalRootDist T₀ cs subTab rootFlow v =
      listMin
        (listMin (rootFlow v).totalCost.toNat
          ((List.finRange cs.length).map fun j =>
            ((OTree.node cs).size - cs[j].size) + (subTab j).treeDist v .root))
        ((List.finRange (T₀.subtree v).children.length).map fun i =>
          ((T₀.subtree v).size - (T₀.subtree v).children[i].size) +
            evalRootDist T₀ cs subTab rootFlow (v.stepChild i)) := by
  conv_lhs => unfold evalRootDist

/-- Assemble a `DistTable T₀ (.node cs)` from child tables `subTab` and root MCF flows `rootFlow`.
-/
@[expose] def mkNodeTable (T₀ : OTree) (cs : List OTree)
    (subTab : (j : Fin cs.length) → DistTable T₀ cs[j])
    (rootFlow : (v : Pos T₀) →
      (forestCostNetwork
        (fun (i : Fin (T₀.subtree v).children.length) (j : Fin cs.length) =>
          (subTab j).treeDist (v.stepChild i) .root)
        (fun i => (T₀.subtree v).children[i].size)
        (fun j => cs[j].size)).Flow) :
    DistTable T₀ (.node cs) where
  treeDist v w :=
    match w with
    | .root => evalRootDist T₀ cs subTab rootFlow v
    | .child j p => (subTab j).treeDist v p
  forestDist v w :=
    match w with
    | .root => evalRootDist T₀ cs subTab rootFlow v
    | .child j p => (subTab j).forestDist v p
  optFlow v w :=
    match w with
    | .root => rootFlow v
    | .child j p => (subTab j).optFlow v p

private theorem distTable_valid_cast {T₀ T₁ T₂ : OTree} (h : T₁ = T₂)
    {tab : DistTable T₀ T₁} (hv : tab.Valid) : (h ▸ tab).Valid := by
  subst h; exact hv

private theorem evalRootDist_eq_zhangDist (T₀ : OTree) (cs : List OTree)
    (subTab : (j : Fin cs.length) → DistTable T₀ cs[j])
    (rootFlow : (v : Pos T₀) →
      (forestCostNetwork
        (fun (i : Fin (T₀.subtree v).children.length) (j : Fin cs.length) =>
          (subTab j).treeDist (v.stepChild i) .root)
        (fun i => (T₀.subtree v).children[i].size)
        (fun j => cs[j].size)).Flow)
    (hsub : ∀ j, (subTab j).Valid) (hflow : ∀ v, (rootFlow v).IsMinCost)
    (v : Pos T₀) :
    evalRootDist T₀ cs subTab rootFlow v = zhangDist (T₀.subtree v) (.node cs) := by
  rw [evalRootDist_eq, zhangDist_eq_min]
  have hfm : (rootFlow v).totalCost.toNat = zhangFM (T₀.subtree v) (.node cs) := by
    have hd_eq : (fun (i : Fin (T₀.subtree v).children.length) (j : Fin cs.length) =>
        (subTab j).treeDist (v.stepChild i) .root) =
        (fun i j => zhangDist (T₀.subtree v).children[i] cs[j]) := by
      funext i j
      rw [(hsub j).treeDist_eq (v.stepChild i) .root, subtree_stepChild, subtree_root]
    have hle : ∀ i (j : Fin cs.length), (subTab j).treeDist (v.stepChild i) .root ≤
        (T₀.subtree v).children[i].size + cs[j].size := fun i j => by
      rw [(hsub j).treeDist_eq, subtree_stepChild, subtree_root]
      exact le_of_lt (zhangDist_lt_add_size _ _)
    have hmin := (isMinCost_iff_totalCost_eq_minForestMappingCost hle (rootFlow v)).mp (hflow v)
    rw [hmin, Int.toNat_natCast, zhangFM_eq_minForestMappingCost]
    simp only [children_node]
    rw [hd_eq]
  have hbR : ((List.finRange cs.length).map fun j =>
      ((OTree.node cs).size - cs[j].size) + (subTab j).treeDist v .root) =
      ((List.finRange cs.length).map fun j =>
        ((OTree.node cs).size - cs[j].size) + zhangDist (T₀.subtree v) cs[j]) := by
    congr 1; funext j; rw [(hsub j).treeDist_eq, subtree_root]
  have hbL : ((List.finRange (T₀.subtree v).children.length).map fun i =>
      ((T₀.subtree v).size - (T₀.subtree v).children[i].size) +
        evalRootDist T₀ cs subTab rootFlow (v.stepChild i)) =
      ((List.finRange (T₀.subtree v).children.length).map fun i =>
        ((T₀.subtree v).size - (T₀.subtree v).children[i].size) +
          zhangDist (T₀.subtree v).children[i] (.node cs)) := by
    congr 1; funext i
    have hterm : (T₀.subtree (v.stepChild i)).size < (T₀.subtree v).size :=
      size_subtree_stepChild_lt v i
    rw [evalRootDist_eq_zhangDist T₀ cs subTab rootFlow hsub hflow (v.stepChild i),
      subtree_stepChild]
  rw [hfm, hbR, hbL]; rfl
termination_by (T₀.subtree v).size

theorem mkNodeTable_valid {T₀ : OTree} {cs : List OTree}
    {subTab : (j : Fin cs.length) → DistTable T₀ cs[j]}
    {rootFlow : (v : Pos T₀) →
      (forestCostNetwork
        (fun (i : Fin (T₀.subtree v).children.length) (j : Fin cs.length) =>
          (subTab j).treeDist (v.stepChild i) .root)
        (fun i => (T₀.subtree v).children[i].size)
        (fun j => cs[j].size)).Flow}
    (hsub : ∀ j, (subTab j).Valid) (hflow : ∀ v, (rootFlow v).IsMinCost) :
    (mkNodeTable T₀ cs subTab rootFlow).Valid := by
  have heval := evalRootDist_eq_zhangDist T₀ cs subTab rootFlow hsub hflow
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    cases w with
    | root => exact heval v
    | child j p => exact (hsub j).treeDist_eq v p
  · intro v w
    cases w with
    | root => rw [← zhangDist_eq_zhangForestDist]; exact heval v
    | child j p => exact (hsub j).forestDist_eq v p
  · intro v w
    cases w with
    | root => exact hflow v
    | child j p => exact (hsub j).optFlow_min v p

/-- Exact distance table when `T = leaf` (`main.tex:374`, Case (i) of leaf insertion). -/
@[expose] def leafTable (T₀ : OTree) : DistTable T₀ leaf :=
  mkNodeTable T₀ [] (fun j => Fin.elim0 j) fun _ => emptyRightFlow _ _ _

theorem leafTable_valid (T₀ : OTree) : (leafTable T₀).Valid :=
  mkNodeTable_valid (fun j => Fin.elim0 j) fun _ => emptyRightFlow_isMinCost _ _ _

/-- Computable initial distance table for any pair `(T₀, T)` (used at step `h = 0`). -/
@[expose] def initDistTable (T₀ : OTree) : (T : OTree) → DistTable T₀ T
  | .node cs =>
    let subTab : (j : Fin cs.length) → DistTable T₀ cs[j] := fun j =>
      have hterm : cs[j.1].size < 1 + (cs.map size).sum := by
        have := size_child_lt (List.getElem_mem j.2); rwa [size_node] at this
      initDistTable T₀ cs[j]
    mkNodeTable T₀ cs subTab fun v => initialOptimalFlow _ _ _
termination_by T => T.size

theorem initDistTable_valid (T₀ : OTree) : (T : OTree) → (initDistTable T₀ T).Valid
  | .node cs => by
    unfold initDistTable
    refine mkNodeTable_valid (fun j => ?_) (fun _ => initialOptimalFlow_isMinCost _ _ _)
    have hterm : cs[j.1].size < 1 + (cs.map size).sum := by
      have := size_child_lt (List.getElem_mem j.2); rwa [size_node] at this
    exact initDistTable_valid T₀ cs[j]
termination_by T => T.size

/-! ### 3. Incremental Update Algorithm (`alg:tree-edit-distance`, `main.tex:371-434, 763-790`) -/

/-- Common Problem A ancestor update (`main.tex:385-391, 410, 422, 432`): child `j₀` of `.node cs`
is replaced by `S'` with updated child table `newSub`, all other children `j ≠ j₀` reuse `tab`
unchanged (`main.tex:358`), and every `(v, .root)` MCF flow is re-optimized via `solveProblemA`. -/
@[expose] def updateChildTable {T₀ : OTree} {cs : List OTree}
    (tab : DistTable T₀ (.node cs)) (j₀ : Fin cs.length) (S' : OTree)
    (newSub : DistTable T₀ S') : DistTable T₀ (.node (cs.set j₀.1 S')) :=
  let cs' := cs.set j₀.1 S'
  let subTab' : (j : Fin cs'.length) → DistTable T₀ cs'[j] := fun j =>
    if hj : j.1 = j₀.1 then
      have hget : cs'[j] = S' := by
        change (cs.set j₀.1 S')[j.1] = S'
        simp [hj]
      hget.symm ▸ newSub
    else
      have hlt : j.1 < cs.length := by
        have := j.2; simp only [cs', List.length_set] at this; exact this
      let jOld : Fin cs.length := ⟨j.1, hlt⟩
      have hget : cs'[j] = cs[jOld] := by
        change (cs.set j₀.1 S')[j.1] = cs[j.1]
        exact List.getElem_set_ne (Ne.symm hj) j.2
      hget.symm ▸ tab.restrictChild jOld
  mkNodeTable T₀ cs' subTab' fun v =>
    solveProblemA _ (reindexRightFlow List.length_set.symm (tab.optFlow v .root))

theorem updateChildTable_valid {T₀ : OTree} {cs : List OTree}
    {tab : DistTable T₀ (.node cs)} (hv : tab.Valid) (j₀ : Fin cs.length) {S' : OTree}
    (hstep : OneStepEdit cs[j₀].toUnordered S'.toUnordered)
    {newSub : DistTable T₀ S'} (hnew : newSub.Valid) :
    (updateChildTable tab j₀ S' newSub).Valid := by
  unfold updateChildTable
  set cs' := cs.set j₀.1 S'
  let subTab' : (j : Fin cs'.length) → DistTable T₀ cs'[j] := fun j =>
    if hj : j.1 = j₀.1 then
      have hget : cs'[j] = S' := by change (cs.set j₀.1 S')[j.1] = S'; simp [hj]
      hget.symm ▸ newSub
    else
      have hlt : j.1 < cs.length := by
        have := j.2; simp only [cs', List.length_set] at this; exact this
      let jOld : Fin cs.length := ⟨j.1, hlt⟩
      have hget : cs'[j] = cs[jOld] := by
        change (cs.set j₀.1 S')[j.1] = cs[j.1]; exact List.getElem_set_ne (Ne.symm hj) j.2
      hget.symm ▸ tab.restrictChild jOld
  have hsub : ∀ j : Fin cs'.length, (subTab' j).Valid := by
    intro j
    dsimp only [subTab']
    by_cases hj : j.1 = j₀.1
    · simp only [hj, ↓reduceDIte]
      exact distTable_valid_cast _ hnew
    · simp only [hj, ↓reduceDIte]
      have hlt : j.1 < cs.length := by
        have := j.2; simp only [cs', List.length_set] at this; exact this
      exact distTable_valid_cast _ (tab.restrictChild_valid hv ⟨j.1, hlt⟩)
  refine mkNodeTable_valid hsub fun v => ?_
  have hlen : cs.length = cs'.length := List.length_set.symm
  have hd_old : (fun (i : Fin (T₀.subtree v).children.length) (j : Fin cs.length) =>
      tab.treeDist (v.stepChild i) ((.root : Pos (.node cs)).stepChild j)) =
      (fun i j => zhangDist (T₀.subtree v).children[i] cs[j]) := by
    funext i j
    rw [hv.treeDist_eq, subtree_stepChild]; rfl
  have hd_new : (fun (i : Fin (T₀.subtree v).children.length) (j : Fin cs'.length) =>
      (subTab' j).treeDist (v.stepChild i) .root) =
      (fun i j => zhangDist (T₀.subtree v).children[i] cs'[j]) := by
    funext i j
    rw [(hsub j).treeDist_eq, subtree_stepChild, subtree_root]
  let F₁ : Fin (T₀.subtree v).children.length → OTree := fun i => (T₀.subtree v).children[i]
  let F₂ : Fin cs.length → OTree := fun j => cs[j]
  let F₂' : Fin cs.length → OTree := fun j => cs'[finCongr hlen j]
  have hother : ∀ j : Fin cs.length, j ≠ j₀ → F₂' j = F₂ j := fun j hj => by
    have hne : j₀.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
    change (cs.set j₀.1 S')[j.1] = cs[j.1]
    exact List.getElem_set_ne hne (by simp [j.2])
  have hj0_eq : F₂' j₀ = S' := by
    change (cs.set j₀.1 S')[j₀.1] = S'; exact List.getElem_set_self (by simp [j₀.2])
  have hstep' : OneStepEdit (F₂ j₀).toUnordered (F₂' j₀).toUnordered := by
    rw [hj0_eq]; exact hstep
  have hmin0 : (tab.optFlow v .root).IsMinCost := hv.optFlow_min v .root
  -- Transport across `hd_old`, `hd_new`, and `hlen : cs.length = cs'.length`
  suffices hgen : ∀ (n' : ℕ) (h : cs.length = n') (F₂'' : Fin n' → OTree)
      (d_old : Fin (T₀.subtree v).children.length → Fin cs.length → ℕ)
      (d_new : Fin (T₀.subtree v).children.length → Fin n' → ℕ)
      (f : (forestCostNetwork d_old (fun i => (F₁ i).size) (fun j => (F₂ j).size)).Flow),
      d_old = (fun i j => zhangDist (F₁ i) (F₂ j)) →
      d_new = (fun i j => zhangDist (F₁ i) (F₂'' j)) →
      (∀ j : Fin cs.length, j ≠ j₀ → F₂'' (finCongr h j) = F₂ j) →
      F₂'' (finCongr h j₀) = S' →
      f.IsMinCost →
      (solveProblemA (forestCostNetwork d_new (fun i => (F₁ i).size) (fun j => (F₂'' j).size))
        (reindexRightFlow h f)).IsMinCost by
    exact hgen cs'.length hlen (fun j => cs'[j]) _ _ (tab.optFlow v .root)
      hd_old hd_new hother hj0_eq hmin0
  intro n' h F₂'' d_old d_new f hold hnew_d hoth hj0' hfmin
  subst h; subst hold; subst hnew_d
  have hstep'' : OneStepEdit (F₂ j₀).toUnordered (F₂'' j₀).toUnordered := by
    have : F₂'' j₀ = S' := hj0'
    rw [this]; exact hstep
  exact solveProblemA_trees_isMinCost F₁ F₂ F₂'' j₀ hoth hstep'' hfmin

theorem getElem_eraseIdx_eq_succAbove {cs : List OTree} {n : ℕ}
    (hlen : cs.length = n + 1) (j₀ : Fin cs.length)
    (k : Fin (cs.eraseIdx j₀.1).length) (hlen' : n = (cs.eraseIdx j₀.1).length) :
    (cs.eraseIdx j₀.1)[k] =
      cs[finCongr hlen.symm ((finCongr hlen j₀).succAbove (finCongr hlen'.symm k))] := by
  change (cs.eraseIdx j₀.1)[k.1] = cs[((finCongr hlen j₀).succAbove (finCongr hlen'.symm k)).1]
  rw [List.getElem_eraseIdx]
  by_cases hlt : k.1 < j₀.1
  · have hlt' : (finCongr hlen'.symm k).castSucc < finCongr hlen j₀ := by
      simp [Fin.lt_def, hlt]
    simp only [hlt, ↓reduceDIte, Fin.succAbove_of_castSucc_lt _ _ hlt']
    rfl
  · have hlt' : finCongr hlen j₀ ≤ (finCongr hlen'.symm k).castSucc := by
      simp [Fin.le_def]; omega
    simp only [hlt, ↓reduceDIte, Fin.succAbove_of_le_castSucc _ _ hlt']
    rfl

/-- **Algorithm 1 (`alg:tree-edit-distance`, `main.tex:763-790`)**: computable incremental update of
the distance table `DistTable T₀ T` across any elementary edit operation `o : EditOp T`.
Reuses every non-ancestor subtree verbatim, calls Problem B at `P(k)`, and calls Problem A along
`P⁺(P(k))`. -/
@[expose] def incrementalUpdate {T₀ : OTree} :
    {T : OTree} → DistTable T₀ T → (o : EditOp T) → DistTable T₀ o.apply
  | .node cs, tab, .addLeaf .root =>
    let cs' := cs ++ [leaf]
    let subTab' : (j : Fin cs'.length) → DistTable T₀ cs'[j] := fun j =>
      if hj : j.1 < cs.length then
        let jOld : Fin cs.length := ⟨j.1, hj⟩
        have hget : cs'[j] = cs[jOld] := List.getElem_append_left hj
        hget.symm ▸ tab.restrictChild jOld
      else
        have hget : cs'[j] = leaf := by
          have hj_eq : j.1 = cs.length := by have := j.2; simp [cs'] at this; omega
          change (cs ++ [leaf])[j.1] = leaf
          simp [hj_eq]
        hget.symm ▸ leafTable T₀
    have hlen : cs.length + 1 = cs'.length := by simp [cs']
    mkNodeTable T₀ cs' subTab' fun v =>
      reindexRightFlow hlen
        (restoreInsertLeaf (fun i => (T₀.subtree v).children[i].size - 1) 1 (tab.optFlow v .root))
  | .node cs, tab, .addLeaf (.child j₀ p) =>
    have hterm : cs[j₀.1].size < 1 + (cs.map size).sum := by
      have := size_child_lt (List.getElem_mem j₀.2); rwa [size_node] at this
    updateChildTable tab j₀ (EditOp.addLeaf p).apply
      (incrementalUpdate (tab.restrictChild j₀) (.addLeaf p))
  | .node cs, _, .delLeaf .root _ hne => absurd rfl hne
  | .node cs, tab, .delLeaf (.child j₀ .root) _ _ =>
    let cs' := cs.eraseIdx j₀.1
    let n : ℕ := cs.length - 1
    have hj₀_lt : j₀.1 < cs.length := j₀.2
    have hlen : cs.length = n + 1 := by omega
    have hlen' : n = cs'.length := by
      have : cs'.length = cs.length - 1 := List.length_eraseIdx_of_lt hj₀_lt
      omega
    let j₀' : Fin (n + 1) := finCongr hlen j₀
    let subTab' : (k : Fin cs'.length) → DistTable T₀ cs'[k] := fun k =>
      let j : Fin cs.length := finCongr hlen.symm (j₀'.succAbove (finCongr hlen'.symm k))
      have hget : cs'[k] = cs[j] := getElem_eraseIdx_eq_succAbove hlen j₀ k hlen'
      hget.symm ▸ tab.restrictChild j
    mkNodeTable T₀ cs' subTab' fun v =>
      let f' : (forestCostNetwork
        (fun (i : Fin (T₀.subtree v).children.length) (j : Fin (n + 1)) =>
          tab.treeDist (v.stepChild i) ((.root : Pos (.node cs)).stepChild (finCongr hlen.symm j)))
        (fun i => (T₀.subtree v).children[i].size)
        (fun j => cs[finCongr hlen.symm j].size)).Flow :=
        reindexRightFlow hlen (tab.optFlow v .root)
      reindexRightFlow hlen' (restoreDeleteLeaf j₀' f')
  | .node cs, tab, .delLeaf (.child j₀ (.child r q)) hl _ =>
    have hterm : cs[j₀.1].size < 1 + (cs.map size).sum := by
      have := size_child_lt (List.getElem_mem j₀.2); rwa [size_node] at this
    let o_sub : EditOp cs[j₀] := .delLeaf (.child r q) hl (by intro h; cases h)
    updateChildTable tab j₀ o_sub.apply (incrementalUpdate (tab.restrictChild j₀) o_sub)
  | .node cs, tab, .addInternal .root _ =>
    mkNodeTable T₀ [.node cs] (fun j => (Fin.eq_zero j).symm ▸ tab) fun _ =>
      optimalFlowSingletonRight _ _ _
  | .node cs, tab, .addInternal (.child j₀ p) hnl =>
    have hterm : cs[j₀.1].size < 1 + (cs.map size).sum := by
      have := size_child_lt (List.getElem_mem j₀.2); rwa [size_node] at this
    let o_sub : EditOp cs[j₀] := .addInternal p hnl
    updateChildTable tab j₀ o_sub.apply (incrementalUpdate (tab.restrictChild j₀) o_sub)
  | .node _, _, .delInternal .root _ hu => False.elim hu
  | .node cs, tab, .delInternal (.child j₀ .root) _ _ =>
    tab.restrictChild j₀
  | .node cs, tab, .delInternal (.child j₀ (.child r q)) hnl hu =>
    have hterm : cs[j₀.1].size < 1 + (cs.map size).sum := by
      have := size_child_lt (List.getElem_mem j₀.2); rwa [size_node] at this
    let o_sub : EditOp cs[j₀] := .delInternal (.child r q) hnl hu
    updateChildTable tab j₀ o_sub.apply (incrementalUpdate (tab.restrictChild j₀) o_sub)
termination_by T => T.size

/-- **Exactness of Algorithm 1**: for every valid `DistTable T₀ T` and every elementary edit
operation `o : EditOp T`, `incrementalUpdate tab o` produces a valid `DistTable T₀ o.apply`. -/
theorem incrementalUpdate_valid {T₀ : OTree} :
    {T : OTree} → {tab : DistTable T₀ T} → tab.Valid → (o : EditOp T) →
      (incrementalUpdate tab o).Valid
  | .node cs, tab, hv, .addLeaf .root => by
    unfold incrementalUpdate
    set cs' := cs ++ [leaf]
    have hlen : cs.length + 1 = cs'.length := by simp [cs']
    let subTab' : (j : Fin cs'.length) → DistTable T₀ cs'[j] := fun j =>
      if hj : j.1 < cs.length then
        let jOld : Fin cs.length := ⟨j.1, hj⟩
        have hget : cs'[j] = cs[jOld] := List.getElem_append_left hj
        hget.symm ▸ tab.restrictChild jOld
      else
        have hget : cs'[j] = leaf := by
          have hj_eq : j.1 = cs.length := by have := j.2; simp [cs'] at this; omega
          change (cs ++ [leaf])[j.1] = leaf; simp [hj_eq]
        hget.symm ▸ leafTable T₀
    have hsub : ∀ j : Fin cs'.length, (subTab' j).Valid := by
      intro j
      dsimp only [subTab']
      by_cases hj : j.1 < cs.length
      · simp only [hj, ↓reduceDIte]
        exact distTable_valid_cast _ (tab.restrictChild_valid hv ⟨j.1, hj⟩)
      · simp only [hj, ↓reduceDIte]
        exact distTable_valid_cast _ (leafTable_valid T₀)
    refine mkNodeTable_valid hsub fun v => ?_
    have hd_old : ∀ i (j : Fin cs.length),
        tab.treeDist (v.stepChild i) ((.root : Pos (.node cs)).stepChild j) + 2 ≤
        (T₀.subtree v).children[i].size + cs[j].size := fun i j => by
      rw [hv.treeDist_eq, subtree_stepChild]
      have h := zhangDist_le_add_size_sub_two (T₀.subtree v).children[i] cs[j]
      have := (T₀.subtree v).children[i].size_pos
      have := cs[j].size_pos
      change zhangDist (T₀.subtree v).children[i] cs[j] + 2 ≤ _
      omega
    have hwL : ∀ i : Fin (T₀.subtree v).children.length,
        1 ≤ (T₀.subtree v).children[i].size :=
      fun i => (T₀.subtree v).children[i].size_pos
    have hmin_ins := restoreInsertLeaf_isMinCost hwL hd_old (hv.optFlow_min v .root)
    suffices hgen : ∀ (n' : ℕ) (h : cs.length + 1 = n')
        (d' : Fin (T₀.subtree v).children.length → Fin n' → ℕ) (wR' : Fin n' → ℕ)
        (f : (forestCostNetwork
          (appendCol (fun i j => tab.treeDist (v.stepChild i)
            ((.root : Pos (.node cs)).stepChild j)) (fun i => (T₀.subtree v).children[i].size - 1))
          (fun i => (T₀.subtree v).children[i].size)
          (appendWeight (fun j => cs[j].size) 1)).Flow),
        (∀ i (j : Fin n'), d' i j = appendCol (fun i j => tab.treeDist (v.stepChild i)
          ((.root : Pos (.node cs)).stepChild j)) (fun i => (T₀.subtree v).children[i].size - 1)
          i (finCongr h.symm j)) →
        (∀ j : Fin n', wR' j = appendWeight (fun j => cs[j].size) 1 (finCongr h.symm j)) →
        f.IsMinCost →
        (reindexRightFlow h (d' := d') (wR' := wR') f).IsMinCost by
      refine hgen cs'.length hlen _ _ _ (fun i j => ?_) (fun j => ?_) hmin_ins
      · rw [(hsub j).treeDist_eq, subtree_stepChild, subtree_root]
        by_cases hj : j.1 < cs.length
        · let jOld : Fin cs.length := ⟨j.1, hj⟩
          have hget : cs'[j] = cs[jOld] := List.getElem_append_left hj
          rw [hget]
          simp only [appendCol_apply, finCongr_apply, Fin.val_cast, subtree_root, children_node,
            hj, ↓reduceDIte]
          rw [hv.treeDist_eq, subtree_stepChild]; rfl
        · have hj_eq : j.1 = cs.length := by have := j.2; simp [cs'] at this; omega
          have hget : cs'[j] = leaf := by change (cs ++ [leaf])[j.1] = leaf; simp [hj_eq]
          rw [hget, zhangDist_leaf_right]
          simp [appendCol_apply, hj]
      · by_cases hj : j.1 < cs.length
        · let jOld : Fin cs.length := ⟨j.1, hj⟩
          have hget : cs'[j] = cs[jOld] := List.getElem_append_left hj
          rw [hget]; simp [appendWeight_apply, hj, jOld]
        · have hj_eq : j.1 = cs.length := by have := j.2; simp [cs'] at this; omega
          have hget : cs'[j] = leaf := by change (cs ++ [leaf])[j.1] = leaf; simp [hj_eq]
          rw [hget]; simp [appendWeight_apply, hj]
    intro n' h d' wR' f hd' hwR' hf
    subst h
    have hd_eq : d' = _ := funext fun i => funext fun j => hd' i j
    have hw_eq : wR' = _ := funext fun j => hwR' j
    subst hd_eq; subst hw_eq
    exact hf
  | .node cs, tab, hv, .addLeaf (.child j₀ p) => by
    unfold incrementalUpdate
    have hterm : cs[j₀.1].size < 1 + (cs.map size).sum := by
      have := size_child_lt (List.getElem_mem j₀.2); rwa [size_node] at this
    exact updateChildTable_valid hv j₀ ⟨cs[j₀], .addLeaf p, rfl, rfl⟩
      (incrementalUpdate_valid (tab.restrictChild_valid hv j₀) (.addLeaf p))
  | .node _, _, _, .delLeaf .root _ hne => absurd rfl hne
  | .node cs, tab, hv, .delLeaf (.child j₀ .root) hl _ => by
    unfold incrementalUpdate
    set cs' := cs.eraseIdx j₀.1
    have hleaf : cs[j₀] = leaf := by
      have hl' : cs[j₀].children = [] := hl
      cases h : cs[j₀] with
      | node sub => rw [h] at hl'; have : sub = [] := hl'; subst this; rfl
    set n : ℕ := cs.length - 1
    have hj₀_lt : j₀.1 < cs.length := j₀.2
    have hlen : cs.length = n + 1 := by omega
    have hlen' : n = cs'.length := by
      have : cs'.length = cs.length - 1 := List.length_eraseIdx_of_lt hj₀_lt
      omega
    let j₀' : Fin (n + 1) := finCongr hlen j₀
    let subTab' : (k : Fin cs'.length) → DistTable T₀ cs'[k] := fun k =>
      let j : Fin cs.length := finCongr hlen.symm (j₀'.succAbove (finCongr hlen'.symm k))
      have hget : cs'[k] = cs[j] := getElem_eraseIdx_eq_succAbove hlen j₀ k hlen'
      hget.symm ▸ tab.restrictChild j
    have hsub : ∀ k : Fin cs'.length, (subTab' k).Valid := fun k =>
      distTable_valid_cast _ (tab.restrictChild_valid hv _)
    refine mkNodeTable_valid hsub fun v => ?_
    let d_pre : Fin (T₀.subtree v).children.length → Fin (n + 1) → ℕ :=
      fun i j => tab.treeDist (v.stepChild i)
        ((.root : Pos (.node cs)).stepChild (finCongr hlen.symm j))
    let wR_pre : Fin (n + 1) → ℕ := fun j => cs[finCongr hlen.symm j].size
    have hmin_pre : (reindexRightFlow hlen (d' := d_pre) (wR' := wR_pre)
        (tab.optFlow v .root)).IsMinCost := by
      suffices hgen : ∀ (mR : ℕ) (h : cs.length = mR)
          (d1 : Fin (T₀.subtree v).children.length → Fin mR → ℕ) (wR1 : Fin mR → ℕ)
          (f : (forestCostNetwork
            (fun i j => tab.treeDist (v.stepChild i) ((.root : Pos (.node cs)).stepChild j))
            (fun i => (T₀.subtree v).children[i].size)
            (fun j => cs[j].size)).Flow),
          (∀ i j, d1 i j = tab.treeDist (v.stepChild i)
            ((.root : Pos (.node cs)).stepChild (finCongr h.symm j))) →
          (∀ j, wR1 j = cs[finCongr h.symm j].size) →
          f.IsMinCost → (reindexRightFlow h (d' := d1) (wR' := wR1) f).IsMinCost from
        hgen (n + 1) hlen d_pre wR_pre (tab.optFlow v .root) (fun _ _ => rfl) (fun _ => rfl)
          (hv.optFlow_min v .root)
      intro mR h d1 wR1 f hd1 hwR1 hf
      subst h
      have hd_eq : d1 = _ := funext fun i => funext fun j => hd1 i j
      have hw_eq : wR1 = _ := funext fun j => hwR1 j
      subst hd_eq; subst hw_eq
      exact hf
    have hwR0 : wR_pre j₀' = 1 := by
      change cs[j₀].size = 1
      rw [hleaf, size_leaf]
    have hd0 : ∀ i : Fin (T₀.subtree v).children.length,
        d_pre i j₀' = (T₀.subtree v).children[i].size - 1 := fun i => by
      change tab.treeDist (v.stepChild i)
        ((.root : Pos (.node cs)).stepChild (finCongr hlen.symm j₀')) = _
      have hstep : ((.root : Pos (.node cs)).stepChild (finCongr hlen.symm j₀')) =
          Pos.child j₀ .root := by
        simp only [Pos.stepChild]
        rfl
      rw [hstep, hv.treeDist_eq, subtree_stepChild]
      change zhangDist (T₀.subtree v).children[i] cs[j₀] = _
      rw [hleaf, zhangDist_leaf_right]
    have hwL : ∀ i : Fin (T₀.subtree v).children.length,
        1 ≤ (T₀.subtree v).children[i].size :=
      fun i => (T₀.subtree v).children[i].size_pos
    have hle_pre : ∀ i j, d_pre i j + 2 ≤ (T₀.subtree v).children[i].size + wR_pre j :=
      fun i j => by
      simp only [d_pre, wR_pre]
      rw [hv.treeDist_eq, subtree_stepChild]
      have h := zhangDist_le_add_size_sub_two (T₀.subtree v).children[i] cs[finCongr hlen.symm j]
      have := (T₀.subtree v).children[i].size_pos
      have := cs[finCongr hlen.symm j].size_pos
      change zhangDist (T₀.subtree v).children[i] cs[finCongr hlen.symm j] + 2 ≤ _
      omega
    have hmin_del := restoreDeleteLeaf_isMinCost j₀' hwR0 hd0 hwL hle_pre hmin_pre
    suffices hgen : ∀ (n' : ℕ) (h : n = n')
        (d2 : Fin (T₀.subtree v).children.length → Fin n' → ℕ) (wR2 : Fin n' → ℕ)
        (f : (forestCostNetwork (deleteCol d_pre j₀')
          (fun i => (T₀.subtree v).children[i].size) (deleteWeight wR_pre j₀')).Flow),
        (∀ i k, d2 i k = deleteCol d_pre j₀' i (finCongr h.symm k)) →
        (∀ k, wR2 k = deleteWeight wR_pre j₀' (finCongr h.symm k)) →
        f.IsMinCost → (reindexRightFlow h (d' := d2) (wR' := wR2) f).IsMinCost by
      refine hgen cs'.length hlen' _ _ _ (fun i k => ?_) (fun k => ?_) hmin_del
      · rw [(hsub k).treeDist_eq, subtree_stepChild, subtree_root]
        simp only [deleteCol_apply, d_pre]
        rw [hv.treeDist_eq, subtree_stepChild, getElem_eraseIdx_eq_succAbove hlen j₀ k hlen']; rfl
      · simp only [deleteWeight_apply, wR_pre]
        rw [getElem_eraseIdx_eq_succAbove hlen j₀ k hlen']
    intro n' h d2 wR2 f hd2 hwR2 hf
    subst h
    have hd_eq : d2 = _ := funext fun i => funext fun k => hd2 i k
    have hw_eq : wR2 = _ := funext fun k => hwR2 k
    subst hd_eq; subst hw_eq
    exact hf
  | .node cs, tab, hv, .delLeaf (.child j₀ (.child r q)) hl _ => by
    unfold incrementalUpdate
    have hterm : cs[j₀.1].size < 1 + (cs.map size).sum := by
      have := size_child_lt (List.getElem_mem j₀.2); rwa [size_node] at this
    let o_sub : EditOp cs[j₀] := .delLeaf (.child r q) hl (by intro h; cases h)
    exact updateChildTable_valid hv j₀ ⟨cs[j₀], o_sub, rfl, rfl⟩
      (incrementalUpdate_valid (tab.restrictChild_valid hv j₀) o_sub)
  | .node cs, tab, hv, .addInternal .root _ => by
    unfold incrementalUpdate
    refine mkNodeTable_valid (fun j => ?_) (fun _ => optimalFlowSingletonRight_isMinCost _ _ _)
    have hj : j = 0 := Fin.eq_zero j
    subst hj; exact hv
  | .node cs, tab, hv, .addInternal (.child j₀ p) hnl => by
    unfold incrementalUpdate
    have hterm : cs[j₀.1].size < 1 + (cs.map size).sum := by
      have := size_child_lt (List.getElem_mem j₀.2); rwa [size_node] at this
    let o_sub : EditOp cs[j₀] := .addInternal p hnl
    exact updateChildTable_valid hv j₀ ⟨cs[j₀], o_sub, rfl, rfl⟩
      (incrementalUpdate_valid (tab.restrictChild_valid hv j₀) o_sub)
  | .node _, _, _, .delInternal .root _ hu => False.elim hu
  | .node cs, tab, hv, .delInternal (.child j₀ .root) _ _ => by
    unfold incrementalUpdate
    exact tab.restrictChild_valid hv j₀
  | .node cs, tab, hv, .delInternal (.child j₀ (.child r q)) hnl hu => by
    unfold incrementalUpdate
    have hterm : cs[j₀.1].size < 1 + (cs.map size).sum := by
      have := size_child_lt (List.getElem_mem j₀.2); rwa [size_node] at this
    let o_sub : EditOp cs[j₀] := .delInternal (.child r q) hnl hu
    exact updateChildTable_valid hv j₀ ⟨cs[j₀], o_sub, rfl, rfl⟩
      (incrementalUpdate_valid (tab.restrictChild_valid hv j₀) o_sub)
termination_by T => T.size

/-- Headline correctness corollary: the root entry of `incrementalUpdate tab o` equals the exact
CUTED distance `cutedDist T₀.toUnordered o.apply.toUnordered`. -/
theorem incrementalUpdate_treeDist_root {T₀ T : OTree} {tab : DistTable T₀ T}
    (hv : tab.Valid) (o : EditOp T) :
    (incrementalUpdate tab o).treeDist .root .root =
      cutedDist T₀.toUnordered o.apply.toUnordered :=
  (incrementalUpdate_valid hv o).treeDist_root_eq_cutedDist

/-- Non-ancestor preservation (`main.tex:358`): for every child `j ≠ j₀`, `updateChildTable` reuses
the exact stored `treeDist` entries of `tab` without recomputation. -/
theorem updateChildTable_preserves_other_child {T₀ : OTree} {cs : List OTree}
    (tab : DistTable T₀ (.node cs)) (j₀ : Fin cs.length) (S' : OTree)
    (newSub : DistTable T₀ S') (v : Pos T₀) (j : Fin (cs.set j₀.1 S').length)
    (hj : j.1 ≠ j₀.1) (p : Pos (cs.set j₀.1 S')[j]) :
    have hlt : j.1 < cs.length := by have := j.2; simp only [List.length_set] at this; exact this
    have hget : (cs.set j₀.1 S')[j] = cs[(⟨j.1, hlt⟩ : Fin cs.length)] :=
      List.getElem_set_ne (Ne.symm hj) j.2
    (updateChildTable tab j₀ S' newSub).treeDist v (.child j p) =
      tab.treeDist v (.child ⟨j.1, hlt⟩ (hget ▸ p)) := by
  intro hlt hget
  unfold updateChildTable mkNodeTable
  simp only [hj, ↓reduceDIte]
  let jOld : Fin cs.length := ⟨j.1, hlt⟩
  have hcast : ∀ {T₁ T₂ : OTree} (heq : T₁ = T₂) (t : DistTable T₀ T₁) (q : Pos T₂),
      (heq ▸ t).treeDist v q = t.treeDist v (heq.symm ▸ q) := by
    intro T₁ T₂ heq t q; subst heq; rfl
  exact hcast hget.symm (tab.restrictChild jOld) p

/-! ### 4. Proposition 1: Computational Complexity Bound (`main.tex:503-551`) -/

/-- Worst-case operation count of Problem A at pair `(v, w)`: `D(v) · D(w) · max(D(v), D(w))`
(`main.tex:533`). -/
@[expose] def problemACost (dv dw : ℕ) : ℕ :=
  dv * dw * max dv dw

/-- Worst-case operation count of Problem B + vertex-`k` update at `(v, P(k))`: `D(v) + D(P(k)) + 1`
(`main.tex:537, 543`). -/
@[expose] def problemBCost (dv dw : ℕ) : ℕ :=
  dv + dw + 1

/-- Total operation count of Algorithm 1 (`main.tex:543`) when vertex `k : Pos T'` is edited in
`T'`: `∑_{v ∈ T₀} (D(v) + D(T') + 1 + ∑_{w ∈ P⁺(k)} D(v) · D(w) · max(D(v), D(w)))`. -/
@[expose] def incrementalOpCount (T₀ T' : OTree) (k : Pos T') : ℕ :=
  ∑ v : Pos T₀,
    (problemBCost (T₀.vertexOutdegree v) T'.outdegree +
      ((T'.ancestors k).map fun w =>
        problemACost (T₀.vertexOutdegree v) (T'.vertexOutdegree w)).sum)

private theorem ancestors_problemA_sum_le (T₀ T' : OTree) (v : Pos T₀) (k : Pos T') :
    ((T'.ancestors k).map fun w =>
        problemACost (T₀.vertexOutdegree v) (T'.vertexOutdegree w)).sum ≤
      T₀.vertexOutdegree v *
        (T'.height * T'.outdegree * max T₀.outdegree T'.outdegree) := by
  have hbound : ∀ w ∈ T'.ancestors k,
      problemACost (T₀.vertexOutdegree v) (T'.vertexOutdegree w) ≤
        T₀.vertexOutdegree v * (T'.outdegree * max T₀.outdegree T'.outdegree) := fun w _ => by
    unfold problemACost
    have hv : T₀.vertexOutdegree v ≤ T₀.outdegree := vertexOutdegree_le_outdegree v
    have hw : T'.vertexOutdegree w ≤ T'.outdegree := vertexOutdegree_le_outdegree w
    have hmax : max (T₀.vertexOutdegree v) (T'.vertexOutdegree w) ≤ max T₀.outdegree T'.outdegree :=
      max_le_max hv hw
    calc T₀.vertexOutdegree v * T'.vertexOutdegree w *
            max (T₀.vertexOutdegree v) (T'.vertexOutdegree w)
        = T₀.vertexOutdegree v *
            (T'.vertexOutdegree w * max (T₀.vertexOutdegree v) (T'.vertexOutdegree w)) := by ring
      _ ≤ T₀.vertexOutdegree v * (T'.outdegree * max T₀.outdegree T'.outdegree) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hw hmax)
  have hlist : ∀ (l : List (Pos T')) (f : Pos T' → ℕ) (B : ℕ),
      (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
    intro l f B hB
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hB a List.mem_cons_self
      have h2 := ih fun x hx => hB x (List.mem_cons_of_mem a hx)
      omega
  have h1 := hlist (T'.ancestors k)
    (fun w => problemACost (T₀.vertexOutdegree v) (T'.vertexOutdegree w))
    (T₀.vertexOutdegree v * (T'.outdegree * max T₀.outdegree T'.outdegree)) hbound
  have hlen : (T'.ancestors k).length ≤ T'.height := length_ancestors_le_height k
  calc ((T'.ancestors k).map fun w =>
          problemACost (T₀.vertexOutdegree v) (T'.vertexOutdegree w)).sum
      ≤ (T'.ancestors k).length *
          (T₀.vertexOutdegree v * (T'.outdegree * max T₀.outdegree T'.outdegree)) := h1
    _ ≤ T'.height *
          (T₀.vertexOutdegree v * (T'.outdegree * max T₀.outdegree T'.outdegree)) :=
        Nat.mul_le_mul_right _ hlen
    _ = T₀.vertexOutdegree v * (T'.height * T'.outdegree * max T₀.outdegree T'.outdegree) := by
        ring

private theorem height_pos_of_two_le_size {T : OTree} (h : 2 ≤ T.size) : 1 ≤ T.height := by
  cases T with
  | node cs =>
    cases cs with
    | nil => simp [size_node] at h
    | cons a rest =>
      rw [height_node_of_ne_nil (List.cons_ne_nil a rest)]
      omega

/-- Unconditional complexity bound valid for ALL trees `T₀` and `T'` (including `#T' = 1`). -/
theorem proposition_1_complexity_bound_all (T₀ T' : OTree) (k : Pos T') :
    incrementalOpCount T₀ T' k ≤
      2 * T₀.size + T₀.size * T'.outdegree +
        T₀.size * T'.height * T'.outdegree * max T₀.outdegree T'.outdegree := by
  unfold incrementalOpCount problemBCost
  have hsum_deg : (∑ v : Pos T₀, T₀.vertexOutdegree v) = T₀.size - 1 :=
    sum_vertexOutdegree_eq_size_sub_one T₀
  have hcard : Fintype.card (Pos T₀) = T₀.size := card_pos_eq_size T₀
  have h1 : (∑ v : Pos T₀, (T₀.vertexOutdegree v + T'.outdegree + 1)) =
      (T₀.size - 1) + T₀.size * T'.outdegree + T₀.size := by
    simp only [Finset.sum_add_distrib, hsum_deg, Finset.sum_const, Finset.card_univ, hcard,
      smul_eq_mul, mul_one]
  have h2 : (∑ v : Pos T₀, ((T'.ancestors k).map fun w =>
        problemACost (T₀.vertexOutdegree v) (T'.vertexOutdegree w)).sum) ≤
      T₀.size * T'.height * T'.outdegree * max T₀.outdegree T'.outdegree := by
    calc (∑ v : Pos T₀, ((T'.ancestors k).map fun w =>
            problemACost (T₀.vertexOutdegree v) (T'.vertexOutdegree w)).sum)
        ≤ ∑ v : Pos T₀,
            T₀.vertexOutdegree v * (T'.height * T'.outdegree * max T₀.outdegree T'.outdegree) :=
          Finset.sum_le_sum fun v _ => ancestors_problemA_sum_le T₀ T' v k
      _ = (∑ v : Pos T₀, T₀.vertexOutdegree v) *
            (T'.height * T'.outdegree * max T₀.outdegree T'.outdegree) :=
          (Finset.sum_mul _ _ _).symm
      _ = (T₀.size - 1) * (T'.height * T'.outdegree * max T₀.outdegree T'.outdegree) := by
          rw [hsum_deg]
      _ ≤ T₀.size * (T'.height * T'.outdegree * max T₀.outdegree T'.outdegree) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = T₀.size * T'.height * T'.outdegree * max T₀.outdegree T'.outdegree := by ring
  rw [Finset.sum_add_distrib, h1]
  omega

/-- **Proposition 1** (`main.tex:503-551`): for any non-trivial post-edit tree `T'` (`2 ≤ #T'`),
the incremental edit-distance operation count satisfies
`incrementalOpCount T₀ T' k ≤ 4 · #T₀ · H(T') · D(T') · max(D(T₀), D(T'))`. -/
theorem proposition_1_complexity_bound (T₀ T' : OTree) (k : Pos T') (h2 : 2 ≤ T'.size) :
    incrementalOpCount T₀ T' k ≤
      4 * (T₀.size * T'.height * T'.outdegree * max T₀.outdegree T'.outdegree) := by
  have hH : 1 ≤ T'.height := height_pos_of_two_le_size h2
  have hD : 1 ≤ T'.outdegree := outdegree_pos_of_two_le_size h2
  have hM : 1 ≤ max T₀.outdegree T'.outdegree := le_trans hD (le_max_right _ _)
  have hbase := proposition_1_complexity_bound_all T₀ T' k
  have h1 : T₀.size ≤ T₀.size * T'.height * T'.outdegree * max T₀.outdegree T'.outdegree := by
    calc T₀.size = T₀.size * 1 * 1 * 1 := by ring
      _ ≤ T₀.size * T'.height * T'.outdegree * max T₀.outdegree T'.outdegree :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hH) hD) hM
  have h2' : T₀.size * T'.outdegree ≤
      T₀.size * T'.height * T'.outdegree * max T₀.outdegree T'.outdegree := by
    calc T₀.size * T'.outdegree = T₀.size * 1 * T'.outdegree * 1 := by ring
      _ ≤ T₀.size * T'.height * T'.outdegree * max T₀.outdegree T'.outdegree :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hH)) hM
  omega

/-- **Compiling Witness for Proposition 1 Single-Node Boundary (`main.tex:503-505, 548`)**:
when `T' = leaf` (`#T' = 1`), the asymptotic product `#T₀ · H(T') · D(T') · max(D(T₀), D(T'))`
vanishes (`= 0`), whereas Algorithm 1 still iterates over all `v ∈ T₀`, incurring
`incrementalOpCount T₀ leaf .root ≥ #T₀ > 0` (`= 5` for `T₀ = star3OTree`). -/
theorem proposition_1_single_node_witness :
    star3OTree.size * leaf.height * leaf.outdegree * max star3OTree.outdegree leaf.outdegree = 0 ∧
    0 < incrementalOpCount star3OTree leaf .root ∧
    incrementalOpCount star3OTree leaf .root = 5 := by
  have hprod : star3OTree.size * leaf.height * leaf.outdegree *
      max star3OTree.outdegree leaf.outdegree = 0 := by
    simp [height_leaf]
  have hop : incrementalOpCount star3OTree leaf .root = 5 := by
    unfold incrementalOpCount problemBCost
    have hanc : leaf.ancestors .root = [] := rfl
    have hout : leaf.outdegree = 0 := outdegree_leaf
    simp only [hanc, hout, List.map_nil, List.sum_nil, add_zero, Finset.sum_add_distrib,
      sum_vertexOutdegree_eq_size_sub_one, Finset.sum_const, Finset.card_univ, card_pos_eq_size,
      smul_eq_mul, mul_one]
    have := witness_tree_characteristics
    omega
  exact ⟨hprod, by omega, hop⟩

end Papers.arxiv_2308_10861
