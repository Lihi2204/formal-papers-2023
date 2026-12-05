module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingming Jin, Jiongzhi Zheng, Kun He,
   "KD-Club: An Efficient Exact Algorithm with New Coloring-based Upper Bound for the Maximum
   k-Defective Clique Problem", arXiv:2308.07235, https://arxiv.org/abs/2308.07235. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2308_07235.ColorBound
public import Papers.arxiv_2308_07235.Defs
public import Papers.arxiv_2308_07235.KDBB

import Mathlib.Data.Finset.Prod

/-!
# The KD-Club Branch-and-Bound Algorithm (`Preprocessing`, `BnB`, `KD-Club`)

This module formalizes Section 4 (`main.tex:522-648`) of `arXiv:2308.07235`:

* **Algorithm 4 (`Preprocessing`, `main.tex:545-598`)**:
  `checkVertexWithRule1`, `checkVertexWithRule3`, `checkEdgeWithRule2`, `checkEdgeWithRule4`,
  and `preprocessing`, iteratively applying Rules 1–4 until convergence.
* **KDBB local `reduction` (`main.tex:620, 633`)**: `bnbReduction`, removing infeasible vertices
  $w \in V \setminus S$ and infeasible edges $(x, y) \in E$ relative to the current solution `S`.
* **Algorithm 5 (`BnB`, `main.tex:626-647`)**: `selectMinDeg` and `bnb`,
  implementing CLUB-pruned binary branching (restoring the `V \ S = ∅` base case present in
  commented form at `main.tex:634`).
* **Algorithm 3 (`KD-Club`, `main.tex:531-542`)**: `fastLB`,
  `kdClubWithLB`, and `kdClub`.

## Main results

* `preprocessing_preserves_max`: Algorithm 4 preserves $\max(LB, \omega_{G,k}(\emptyset))$.
* `bnbReduction_spec`: local KDBB reduction preserves $\omega_{G[U],k}(S)$ and ensures
  every remaining candidate vertex is feasible with `S`.
* `bnb_eq_max_omega`: Algorithm 5 returns $\max(LB, \omega_{G[U],k}(S))$.
* `kdClubWithLB_eq_omega`, `kdClub_eq_omega`: Algorithm 3 (`KD-Club`) returns the exact maximum
  $k$-defective clique size $\omega_{G,k}(\emptyset)$.
-/

public section

namespace Papers.arxiv_2308_07235

open Finset SimpleGraph

section ActiveSubgraphBase

variable {V : Type*} (G₀ : SimpleGraph V)

/-- The graph obtained from `G₀` by deleting the finite set of edges `D`. -/
abbrev currGraph (D : Finset (Sym2 V)) : SimpleGraph V :=
  G₀.deleteEdges (D : Set (Sym2 V))

/-- Adjacency characterization for `currGraph G₀ D`. -/
theorem currGraph_adj (D : Finset (Sym2 V)) (x y : V) :
    (currGraph G₀ D).Adj x y ↔ G₀.Adj x y ∧ s(x, y) ∉ D := by
  simp [currGraph, SimpleGraph.deleteEdges_adj]

/-- Deleting one more edge `s(u, v)` from `currGraph G₀ D` equals
`currGraph G₀ (insert s(u, v) D)`. -/
theorem currGraph_insert_eq_deleteEdges [DecidableEq V] (D : Finset (Sym2 V)) (u v : V) :
    currGraph G₀ (insert s(u, v) D) = (currGraph G₀ D).deleteEdges {s(u, v)} := by
  ext x y
  simp only [currGraph, SimpleGraph.deleteEdges_adj, Finset.mem_coe, Finset.mem_insert,
    Set.mem_singleton_iff, not_or]
  tauto

/-- `currGraph` is antitone in the deleted-edge set `D`. -/
theorem currGraph_anti {D₁ D₂ : Finset (Sym2 V)} (h : D₁ ⊆ D₂) :
    currGraph G₀ D₂ ≤ currGraph G₀ D₁ := by
  intro x y hadj
  rw [currGraph_adj] at hadj ⊢
  exact ⟨hadj.1, fun hm => hadj.2 (h hm)⟩

end ActiveSubgraphBase

section ActiveSubgraph

variable {V : Type*} [LinearOrder V] (G₀ : SimpleGraph V) [DecidableRel G₀.Adj]

/-- Computable adjacency decidability for `currGraph G₀ D`. -/
instance instDecidableRelCurrGraph (D : Finset (Sym2 V)) :
    DecidableRel (currGraph G₀ D).Adj := fun x y =>
  decidable_of_iff (G₀.Adj x y ∧ s(x, y) ∉ D) (currGraph_adj G₀ D x y).symm

/-- Ordered active edges `(u, v)` with `u < v` inside vertex set `U` not yet deleted in `D`. -/
def activeEdgePairs (U : Finset V) (D : Finset (Sym2 V)) : Finset (V × V) :=
  (U ×ˢ U).filter fun p => p.1 < p.2 ∧ (currGraph G₀ D).Adj p.1 p.2

/-- Monotonicity of `activeEdgePairs` under shrinking `U` and growing `D`. -/
theorem activeEdgePairs_subset {U₁ U₂ : Finset V} {D₁ D₂ : Finset (Sym2 V)}
    (hU : U₁ ⊆ U₂) (hD : D₁ ⊆ D₂) :
    activeEdgePairs G₀ U₁ D₂ ⊆ activeEdgePairs G₀ U₂ D₁ := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpU, hlt, hadj⟩
  refine Finset.mem_filter.mpr ⟨Finset.product_subset_product hU hU hpU, hlt, ?_⟩
  exact currGraph_anti G₀ hD hadj

/-- Deleting an active edge `{u, v}` with endpoints in `U` strictly decreases
`(activeEdgePairs G₀ U D).card`. -/
theorem card_activeEdgePairs_insert_lt {U : Finset V} {D : Finset (Sym2 V)} {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) (hadj : (currGraph G₀ D).Adj u v) :
    (activeEdgePairs G₀ U (insert s(u, v) D)).card < (activeEdgePairs G₀ U D).card := by
  have hsub : activeEdgePairs G₀ U (insert s(u, v) D) ⊆ activeEdgePairs G₀ U D :=
    activeEdgePairs_subset G₀ Subset.rfl (Finset.subset_insert _ _)
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hlt, hadj⟩, ?_⟩
    intro hmem
    have h1 := (currGraph_adj G₀ _ u v).mp (Finset.mem_filter.mp hmem).2.2
    exact h1.2 (Finset.mem_insert_self _ _)
  · exact absurd hadj ((currGraph G₀ D).loopless.irrefl u)
  · refine ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hgt, hadj.symm⟩, ?_⟩
    intro hmem
    have h1 := (currGraph_adj G₀ _ v u).mp (Finset.mem_filter.mp hmem).2.2
    rw [Sym2.eq_swap] at h1
    exact h1.2 (Finset.mem_insert_self _ _)

/-- Deterministic list of ordered active edges in `U`. -/
def activeEdgeList (U : Finset V) (D : Finset (Sym2 V)) : List (V × V) :=
  (U.sort (· ≤ ·)).flatMap fun u =>
    ((U.filter fun v => u < v ∧ (currGraph G₀ D).Adj u v).sort (· ≤ ·)).map fun v => (u, v)

/-- Deterministic list of active edges in `U` incident to `u` or `v`. -/
def incidentEdgeList (U : Finset V) (D : Finset (Sym2 V)) (u v : V) : List (V × V) :=
  (activeEdgeList G₀ U D).filter fun p => decide (p.1 = u ∨ p.2 = u ∨ p.1 = v ∨ p.2 = v)

end ActiveSubgraph

section Preprocessing

variable {V : Type*} [LinearOrder V] (G₀ : SimpleGraph V) [DecidableRel G₀.Adj]

/-- Worklist vertex-reduction loop implementing `check_vertex_with_Rule1` (`useRule3 = false`)
and `check_vertex_with_Rule3` (`useRule3 = true`, `main.tex:564-582`). -/
def checkVertexLoop (k LB : ℕ) (useRule3 : Bool) (D : Finset (Sym2 V)) :
    Finset V → List V → Finset V
  | U, [] => U
  | U, v :: Q =>
    if _hv : v ∈ U then
      let G := currGraph G₀ D
      if kdbbUBVertex G k ∅ (U.erase v) v ≤ LB ∨
          (useRule3 = true ∧ colorBound G k {v} (U.erase v) ≤ LB) then
        let U' := U.erase v
        let nbrs := (U'.filter fun w => G.Adj v w).sort (· ≤ ·)
        checkVertexLoop k LB useRule3 D U' (nbrs ++ Q)
      else
        checkVertexLoop k LB useRule3 D U Q
    else
      checkVertexLoop k LB useRule3 D U Q
termination_by U Q => (U.card, Q.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem _hv)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- `checkVertexLoop` returns a subset of `U` and preserves
$\max(LB, \omega_{G[U],k}(\emptyset))$. -/
theorem checkVertexLoop_spec (k LB : ℕ) (useRule3 : Bool) (D : Finset (Sym2 V)) :
    ∀ (U : Finset V) (Q : List V),
      let U' := checkVertexLoop G₀ k LB useRule3 D U Q
      U' ⊆ U ∧
        max LB (maxDefectiveCliqueSizeOn (currGraph G₀ D) k U' ∅) =
          max LB (maxDefectiveCliqueSizeOn (currGraph G₀ D) k U ∅) := by
  intro U
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ihU =>
    intro Q
    induction Q with
    | nil =>
      rw [checkVertexLoop.eq_def]
      exact ⟨Subset.rfl, rfl⟩
    | cons v Q ihQ =>
      rw [checkVertexLoop.eq_def]
      dsimp only
      by_cases hv : v ∈ U
      · rw [dite_eq_left_of_eq_true (eq_true hv)]
        by_cases hrem : kdbbUBVertex (currGraph G₀ D) k ∅ (U.erase v) v ≤ LB ∨
            (useRule3 = true ∧ colorBound (currGraph G₀ D) k {v} (U.erase v) ≤ LB)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hrem h)]
          have hlt : (U.erase v).card < n := hn ▸ Finset.card_erase_lt_of_mem hv
          have hrec := ihU (U.erase v).card hlt (U.erase v) rfl
            (((U.erase v).filter fun w => (currGraph G₀ D).Adj v w).sort (· ≤ ·) ++ Q)
          have hstep : max LB (maxDefectiveCliqueSizeOn (currGraph G₀ D) k (U.erase v) ∅) =
              max LB (maxDefectiveCliqueSizeOn (currGraph G₀ D) k U ∅) := by
            rcases hrem with h1 | ⟨_, h3⟩
            · exact rule1_preserves_max (currGraph G₀ D) h1
            · exact rule3_colorBound_preserves_max (currGraph G₀ D) h3
          exact ⟨hrec.1.trans (Finset.erase_subset v U), hrec.2.trans hstep⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hrem)]
          exact ihQ
      · rw [dite_eq_right_of_eq_false (eq_false hv)]
        exact ihQ

/-- Worklist edge-reduction loop implementing `check_edge_with_Rule2` (`useRule4 = false`)
and `check_edge_with_Rule4` (`useRule4 = true`, `main.tex:584-597`). -/
def checkEdgeLoop (k LB : ℕ) (useRule4 : Bool) (U : Finset V) :
    Finset (Sym2 V) → List (V × V) → Finset (Sym2 V)
  | D, [] => D
  | D, (u, v) :: Q =>
    if _hact : u ∈ U ∧ v ∈ U ∧ (currGraph G₀ D).Adj u v then
      let G := currGraph G₀ D
      if kdbbUBEdge G k ∅ ((U.erase u).erase v) u v ≤ LB ∨
          (useRule4 = true ∧ colorBound G k {u, v} ((U.erase u).erase v) ≤ LB) then
        let D' := insert s(u, v) D
        let inc := incidentEdgeList G₀ U D' u v
        checkEdgeLoop k LB useRule4 U D' (inc ++ Q)
      else
        checkEdgeLoop k LB useRule4 U D Q
    else
      checkEdgeLoop k LB useRule4 U D Q
termination_by D Q => ((activeEdgePairs G₀ U D).card, Q.length)
decreasing_by
  · exact Prod.Lex.left _ _ (card_activeEdgePairs_insert_lt G₀ _hact.1 _hact.2.1 _hact.2.2)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- `checkEdgeLoop` grows `D` monotonically and preserves
$\max(LB, \omega_{G[U],k}(\emptyset))$. -/
theorem checkEdgeLoop_spec (k LB : ℕ) (useRule4 : Bool) (U : Finset V) :
    ∀ (D : Finset (Sym2 V)) (Q : List (V × V)),
      let D' := checkEdgeLoop G₀ k LB useRule4 U D Q
      D ⊆ D' ∧
        max LB (maxDefectiveCliqueSizeOn (currGraph G₀ D') k U ∅) =
          max LB (maxDefectiveCliqueSizeOn (currGraph G₀ D) k U ∅) := by
  intro D
  induction hn : (activeEdgePairs G₀ U D).card using Nat.strong_induction_on generalizing D with
  | _ n ihD =>
    intro Q
    induction Q with
    | nil =>
      rw [checkEdgeLoop.eq_def]
      exact ⟨Subset.rfl, rfl⟩
    | cons p Q ihQ =>
      rcases p with ⟨u, v⟩
      rw [checkEdgeLoop.eq_def]
      dsimp only
      by_cases hact : u ∈ U ∧ v ∈ U ∧ (currGraph G₀ D).Adj u v
      · rw [dite_eq_left_of_eq_true (eq_true hact)]
        by_cases hrem : kdbbUBEdge (currGraph G₀ D) k ∅ ((U.erase u).erase v) u v ≤ LB ∨
            (useRule4 = true ∧ colorBound (currGraph G₀ D) k {u, v} ((U.erase u).erase v) ≤ LB)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hrem h)]
          have hlt : (activeEdgePairs G₀ U (insert s(u, v) D)).card < n :=
            hn ▸ card_activeEdgePairs_insert_lt G₀ hact.1 hact.2.1 hact.2.2
          have hrec := ihD (activeEdgePairs G₀ U (insert s(u, v) D)).card hlt
            (insert s(u, v) D) rfl (incidentEdgeList G₀ U (insert s(u, v) D) u v ++ Q)
          have hstep : max LB (maxDefectiveCliqueSizeOn (currGraph G₀ (insert s(u, v) D)) k U ∅) =
              max LB (maxDefectiveCliqueSizeOn (currGraph G₀ D) k U ∅) := by
            have hdel : currGraph G₀ (insert s(u, v) D) = (currGraph G₀ D).deleteEdges {s(u, v)} :=
              currGraph_insert_eq_deleteEdges G₀ D u v
            have hEq : maxDefectiveCliqueSizeOn (currGraph G₀ (insert s(u, v) D)) k U ∅ =
                maxDefectiveCliqueSizeOn ((currGraph G₀ D).deleteEdges {s(u, v)}) k U ∅ := by
              apply le_antisymm
              · exact maxDefectiveCliqueSizeOn_mono_graph (le_of_eq hdel) _ _ _
              · exact maxDefectiveCliqueSizeOn_mono_graph (le_of_eq hdel.symm) _ _ _
            rw [hEq]
            rcases hrem with h2 | ⟨_, h4⟩
            · exact rule2_preserves_max (currGraph G₀ D) h2
            · exact rule4_colorBound_preserves_max (currGraph G₀ D) h4
          exact ⟨(Finset.subset_insert _ _).trans hrec.1, hrec.2.trans hstep⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hrem)]
          exact ihQ
      · rw [dite_eq_right_of_eq_false (eq_false hact)]
        exact ihQ

/-- `check_vertex_with_Rule1(G, k, LB)` (`main.tex:552`). -/
def checkVertexWithRule1 (k LB : ℕ) (U : Finset V) (D : Finset (Sym2 V)) : Finset V :=
  checkVertexLoop G₀ k LB false D U (U.sort (· ≤ ·))

/-- `check_vertex_with_Rule3(G, k, LB)` (`main.tex:553, 564-582`). -/
def checkVertexWithRule3 (k LB : ℕ) (U : Finset V) (D : Finset (Sym2 V)) : Finset V :=
  checkVertexLoop G₀ k LB true D U (U.sort (· ≤ ·))

/-- `check_edge_with_Rule2(G, k, LB)` (`main.tex:554`). -/
def checkEdgeWithRule2 (k LB : ℕ) (U : Finset V) (D : Finset (Sym2 V)) : Finset (Sym2 V) :=
  checkEdgeLoop G₀ k LB false U D (activeEdgeList G₀ U D)

/-- `check_edge_with_Rule4(G, k, LB)` (`main.tex:558, 584-597`). -/
def checkEdgeWithRule4 (k LB : ℕ) (U : Finset V) (D : Finset (Sym2 V)) : Finset (Sym2 V) :=
  checkEdgeLoop G₀ k LB true U D (activeEdgeList G₀ U D)

/-- Outer convergence loop of Algorithm 4 (`Preprocessing`, `main.tex:555-561`): alternately
applies `checkVertexWithRule3` and `checkEdgeWithRule4` until no vertex or edge is removed. -/
def preprocessingLoop (k LB : ℕ) (U : Finset V) (D : Finset (Sym2 V)) :
    Finset V × Finset (Sym2 V) :=
  let U' := checkVertexWithRule3 G₀ k LB U D
  let D' := checkEdgeWithRule4 G₀ k LB U' D
  if _h : U'.card + (activeEdgePairs G₀ U' D').card <
      U.card + (activeEdgePairs G₀ U D).card then
    preprocessingLoop k LB U' D'
  else
    (U', D')
termination_by U.card + (activeEdgePairs G₀ U D).card

/-- `preprocessingLoop` preserves $\max(LB, \omega_{G[U],k}(\emptyset))$. -/
theorem preprocessingLoop_spec (k LB : ℕ) :
    ∀ (U : Finset V) (D : Finset (Sym2 V)),
      let res := preprocessingLoop G₀ k LB U D
      res.1 ⊆ U ∧ D ⊆ res.2 ∧
        max LB (maxDefectiveCliqueSizeOn (currGraph G₀ res.2) k res.1 ∅) =
          max LB (maxDefectiveCliqueSizeOn (currGraph G₀ D) k U ∅) := by
  intro U D
  induction hn : U.card + (activeEdgePairs G₀ U D).card using Nat.strong_induction_on
      generalizing U D with
  | _ n ih =>
    let U' := checkVertexWithRule3 G₀ k LB U D
    let D' := checkEdgeWithRule4 G₀ k LB U' D
    have hV := checkVertexLoop_spec G₀ k LB true D U (U.sort (· ≤ ·))
    have hE := checkEdgeLoop_spec G₀ k LB true U' D (activeEdgeList G₀ U' D)
    rw [preprocessingLoop.eq_def]
    dsimp only
    by_cases hlt : U'.card + (activeEdgePairs G₀ U' D').card <
        U.card + (activeEdgePairs G₀ U D).card
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have hrec := ih (U'.card + (activeEdgePairs G₀ U' D').card) (hn ▸ hlt) U' D' rfl
      exact ⟨hrec.1.trans hV.1, hE.1.trans hrec.2.1, hrec.2.2.trans (hE.2.trans hV.2)⟩
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      exact ⟨hV.1, hE.1, hE.2.trans hV.2⟩

/-- **Algorithm 4 (`Preprocessing(G, k)`, `main.tex:545-598`)**: applies Rules 1, 3, and 2 in
sequence, then iterates Rules 3 and 4 until no further vertices or edges are removed. -/
def preprocessing [Fintype V] (k LB : ℕ) : Finset V × Finset (Sym2 V) :=
  let U₁ := checkVertexWithRule1 G₀ k LB Finset.univ ∅
  let U₂ := checkVertexWithRule3 G₀ k LB U₁ ∅
  let D₁ := checkEdgeWithRule2 G₀ k LB U₂ ∅
  preprocessingLoop G₀ k LB U₂ D₁

/-- **Soundness of Algorithm 4 (`Preprocessing`)**: the reduced graph preserves
$\max(LB, \omega_{G,k}(\emptyset))$. -/
theorem preprocessing_preserves_max [Fintype V] (k LB : ℕ) :
    let res := preprocessing G₀ k LB
    max LB (maxDefectiveCliqueSizeOn (currGraph G₀ res.2) k res.1 ∅) =
      max LB (maxDefectiveCliqueSize G₀ k) := by
  unfold preprocessing
  let U₁ := checkVertexWithRule1 G₀ k LB Finset.univ ∅
  let U₂ := checkVertexWithRule3 G₀ k LB U₁ ∅
  let D₁ := checkEdgeWithRule2 G₀ k LB U₂ ∅
  have h1 := checkVertexLoop_spec G₀ k LB false ∅ Finset.univ (Finset.univ.sort (· ≤ ·))
  have h2 := checkVertexLoop_spec G₀ k LB true ∅ U₁ (U₁.sort (· ≤ ·))
  have h3 := checkEdgeLoop_spec G₀ k LB false U₂ ∅ (activeEdgeList G₀ U₂ ∅)
  have h4 := preprocessingLoop_spec G₀ k LB U₂ D₁
  have h0 : currGraph G₀ ∅ = G₀ := by
    ext x y
    simp
  have hG0 : maxDefectiveCliqueSizeOn (currGraph G₀ ∅) k Finset.univ ∅ =
      maxDefectiveCliqueSize G₀ k := by
    rw [maxDefectiveCliqueSize_eq_on]
    apply le_antisymm
    · exact maxDefectiveCliqueSizeOn_mono_graph (le_of_eq h0) _ _ _
    · exact maxDefectiveCliqueSizeOn_mono_graph (le_of_eq h0.symm) _ _ _
  calc max LB (maxDefectiveCliqueSizeOn
        (currGraph G₀ (preprocessingLoop G₀ k LB U₂ D₁).2) k
        (preprocessingLoop G₀ k LB U₂ D₁).1 ∅)
      = max LB (maxDefectiveCliqueSizeOn (currGraph G₀ D₁) k U₂ ∅) := h4.2.2
    _ = max LB (maxDefectiveCliqueSizeOn (currGraph G₀ ∅) k U₂ ∅) := h3.2
    _ = max LB (maxDefectiveCliqueSizeOn (currGraph G₀ ∅) k U₁ ∅) := h2.2
    _ = max LB (maxDefectiveCliqueSizeOn (currGraph G₀ ∅) k Finset.univ ∅) := h1.2
    _ = max LB (maxDefectiveCliqueSize G₀ k) := by rw [hG0]

end Preprocessing

section BranchAndBound

variable {V : Type*} [LinearOrder V] (G₀ : SimpleGraph V) [DecidableRel G₀.Adj]

/-- Local KDBB reduction (`main.tex:620, 633`): removes each vertex $w \in U \setminus S$ if
$S \cup \{w\}$ is not a $k$-defective clique, and removes each active edge $(x, y)$ if
$S \cup \{x, y\}$ is not a $k$-defective clique. -/
def bnbReduction (k : ℕ) (U : Finset V) (D : Finset (Sym2 V)) (S : Finset V) :
    Finset V × Finset (Sym2 V) :=
  let G := currGraph G₀ D
  let U' := (U ∩ S) ∪ (U \ S).filter fun w => IsKDefectiveClique G k (insert w S)
  let badEdges :=
    ((activeEdgePairs G₀ U' D).filter fun p =>
      ¬IsKDefectiveClique G k (insert p.1 (insert p.2 S))).image fun p => s(p.1, p.2)
  (U', D ∪ badEdges)

/-- `bnbReduction` shrinks `U` unconditionally (so `U' \ S ⊆ U \ S`). -/
theorem bnbReduction_subset_left (k : ℕ) (U : Finset V) (D : Finset (Sym2 V)) (S : Finset V) :
    (bnbReduction G₀ k U D S).1 ⊆ U := by
  unfold bnbReduction
  exact Finset.union_subset Finset.inter_subset_left
    ((Finset.filter_subset _ _).trans Finset.sdiff_subset)

/-- Helper: deleting edges that never lie entirely inside `T` leaves `missingEdgeCount`
unchanged. -/
private theorem missingEdgeCount_currGraph_eq_of_disjoint
    {D E : Finset (Sym2 V)} {T : Finset V}
    (h : ∀ e ∈ E, ¬(∀ w ∈ e, w ∈ T)) :
    missingEdgeCount (currGraph G₀ (D ∪ E)) T = missingEdgeCount (currGraph G₀ D) T := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e E he ih =>
    have hE : ∀ e' ∈ E, ¬(∀ w ∈ e', w ∈ T) := fun e' he' => h e' (Finset.mem_insert_of_mem he')
    have he_not : ¬(∀ w ∈ e, w ∈ T) := h e (Finset.mem_insert_self e E)
    rw [Finset.union_insert]
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : ¬(x ∈ T ∧ y ∈ T) := fun ⟨hx, hy⟩ => by
        apply he_not
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hx
        · exact hy
      have hdel := currGraph_insert_eq_deleteEdges G₀ (D ∪ E) x y
      have hEq : missingEdgeCount (currGraph G₀ (insert s(x, y) (D ∪ E))) T =
          missingEdgeCount ((currGraph G₀ (D ∪ E)).deleteEdges {s(x, y)}) T := by
        apply le_antisymm
        · exact missingEdgeCount_anti_graph (le_of_eq hdel.symm) T
        · exact missingEdgeCount_anti_graph (le_of_eq hdel) T
      rw [hEq, missingEdgeCount_deleteEdges_of_not_both_mem _ hxy]
      exact ih hE

/-- Full soundness invariant of `bnbReduction` (`main.tex:620, 633`): assuming `S ⊆ U` is a
$k$-defective clique, `bnbReduction` preserves `S ⊆ U'`, preserves feasibility of `S`, ensures
every remaining candidate `w ∈ U' \ S` forms a $k$-defective clique with `S`, and preserves
$\omega_{G[U],k}(S)$ exactly. -/
theorem bnbReduction_spec {k : ℕ} {U : Finset V} {D : Finset (Sym2 V)} {S : Finset V}
    (hSU : S ⊆ U) (hS : IsKDefectiveClique (currGraph G₀ D) k S) :
    let res := bnbReduction G₀ k U D S
    S ⊆ res.1 ∧
      res.1 ⊆ U ∧
      IsKDefectiveClique (currGraph G₀ res.2) k S ∧
      (∀ w ∈ res.1 \ S, IsKDefectiveClique (currGraph G₀ res.2) k (insert w S)) ∧
      maxDefectiveCliqueSizeOn (currGraph G₀ res.2) k res.1 S =
        maxDefectiveCliqueSizeOn (currGraph G₀ D) k U S := by
  let G := currGraph G₀ D
  let U' := (U ∩ S) ∪ (U \ S).filter fun w => IsKDefectiveClique G k (insert w S)
  let badEdges :=
    ((activeEdgePairs G₀ U' D).filter fun p =>
      ¬IsKDefectiveClique G k (insert p.1 (insert p.2 S))).image fun p => s(p.1, p.2)
  have hS_sub : S ⊆ U' := by
    intro w hw
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hSU hw, hw⟩)
  have hU'_sub : U' ⊆ U := bnbReduction_subset_left G₀ k U D S
  have hbad_preserve : ∀ {T : Finset V}, S ⊆ T → IsKDefectiveClique G k T →
      ∀ e ∈ badEdges, ¬(∀ w ∈ e, w ∈ T) := by
    intro T hST hT e he hmem
    rcases Finset.mem_image.mp he with ⟨⟨x, y⟩, hxy, rfl⟩
    have hnot : ¬IsKDefectiveClique G k (insert x (insert y S)) := (Finset.mem_filter.mp hxy).2
    have hxT : x ∈ T := hmem x (Sym2.mem_mk_left x y)
    have hyT : y ∈ T := hmem y (Sym2.mem_mk_right x y)
    have hsub : insert x (insert y S) ⊆ T :=
      Finset.insert_subset hxT (Finset.insert_subset hyT hST)
    exact hnot (isKDefectiveClique_subset G hsub hT)
  have hS' : IsKDefectiveClique (currGraph G₀ (D ∪ badEdges)) k S := by
    rw [isKDefectiveClique_iff,
      missingEdgeCount_currGraph_eq_of_disjoint G₀ (hbad_preserve Subset.rfl hS)]
    exact (isKDefectiveClique_iff G k S).mp hS
  have hcand : ∀ w ∈ U' \ S, IsKDefectiveClique (currGraph G₀ (D ∪ badEdges)) k (insert w S) := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwU', hwS⟩
    have hw_filt : w ∈ (U \ S).filter fun x => IsKDefectiveClique G k (insert x S) := by
      rcases Finset.mem_union.mp hwU' with h1 | h2
      · exact absurd (Finset.mem_inter.mp h1).2 hwS
      · exact h2
    have hw_feas : IsKDefectiveClique G k (insert w S) := (Finset.mem_filter.mp hw_filt).2
    rw [isKDefectiveClique_iff,
      missingEdgeCount_currGraph_eq_of_disjoint G₀
        (hbad_preserve (Finset.subset_insert w S) hw_feas)]
    exact (isKDefectiveClique_iff G k (insert w S)).mp hw_feas
  have homega : maxDefectiveCliqueSizeOn (currGraph G₀ (D ∪ badEdges)) k U' S =
      maxDefectiveCliqueSizeOn G k U S := by
    apply le_antisymm
    · exact (maxDefectiveCliqueSizeOn_mono_graph
        (currGraph_anti G₀ Finset.subset_union_left) k U' S).trans
        (maxDefectiveCliqueSizeOn_mono_vertices G hU'_sub)
    · rw [maxDefectiveCliqueSizeOn_le_iff]
      intro T hTU hST hT
      have hTU' : T ⊆ U' := by
        intro w hwT
        by_cases hwS : w ∈ S
        · exact hS_sub hwS
        · apply Finset.mem_union_right
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hTU hwT, hwS⟩, ?_⟩
          exact isKDefectiveClique_subset G (Finset.insert_subset hwT hST) hT
      have hT' : IsKDefectiveClique (currGraph G₀ (D ∪ badEdges)) k T := by
        rw [isKDefectiveClique_iff,
          missingEdgeCount_currGraph_eq_of_disjoint G₀ (hbad_preserve hST hT)]
        exact (isKDefectiveClique_iff G k T).mp hT
      exact card_le_maxDefectiveCliqueSizeOn (currGraph G₀ (D ∪ badEdges)) hTU' hST hT'
  exact ⟨hS_sub, hU'_sub, hS', hcand, homega⟩

/-- Selects a vertex in `C` with minimum degree in `G[U]` (breaking ties deterministically by the
linear order on `V`, `main.tex:623, 639`). -/
def selectMinDeg (G : SimpleGraph V) [DecidableRel G.Adj] (U C : Finset V) (hC : C.Nonempty) : V :=
  let deg : V → ℕ := fun w => (U.filter fun x => G.Adj w x).card
  match hsort : C.sort (· ≤ ·) with
  | [] =>
    absurd (by
      rcases hC with ⟨v, hv⟩
      have hv' : v ∈ C.sort (· ≤ ·) := (Finset.mem_sort ..).mpr hv
      rw [hsort] at hv'
      exact nomatch hv') (by intro h; exact h)
  | v₀ :: vs =>
    vs.foldl (fun best w => if deg w < deg best then w else best) v₀

/-- `selectMinDeg` returns a member of `C`. -/
theorem selectMinDeg_mem (G : SimpleGraph V) [DecidableRel G.Adj] (U C : Finset V)
    (hC : C.Nonempty) : selectMinDeg G U C hC ∈ C := by
  let deg : V → ℕ := fun w => (U.filter fun x => G.Adj w x).card
  have hfold : ∀ (L : List V) (acc : V), acc ∈ C → (∀ w ∈ L, w ∈ C) →
      L.foldl (fun best w => if deg w < deg best then w else best) acc ∈ C := by
    intro L
    induction L with
    | nil => intro acc hacc _; exact hacc
    | cons w L ih =>
      intro acc hacc hall
      apply ih
      · dsimp only
        split_ifs
        · exact hall w (List.mem_cons_self ..)
        · exact hacc
      · intro x hx
        exact hall x (List.mem_cons_of_mem w hx)
  unfold selectMinDeg
  split
  · rename_i hsort
    rcases hC with ⟨v, hv⟩
    have hv' : v ∈ C.sort (· ≤ ·) := (Finset.mem_sort ..).mpr hv
    rw [hsort] at hv'
    exact nomatch hv'
  · rename_i v₀ vs hsort
    apply hfold vs v₀
    · exact (Finset.mem_sort (r := (· ≤ ·))).mp (hsort ▸ List.mem_cons_self ..)
    · intro w hw
      exact (Finset.mem_sort (r := (· ≤ ·))).mp (hsort ▸ List.mem_cons_of_mem v₀ hw)

/-- `selectMinDeg` achieves the minimum degree in `G[U]` among all vertices of `C`
(`main.tex:639`). -/
theorem selectMinDeg_le_deg (G : SimpleGraph V) [DecidableRel G.Adj] (U C : Finset V)
    (hC : C.Nonempty) {w : V} (hw : w ∈ C) :
    (U.filter fun x => G.Adj (selectMinDeg G U C hC) x).card ≤
      (U.filter fun x => G.Adj w x).card := by
  let deg : V → ℕ := fun u => (U.filter fun x => G.Adj u x).card
  have hfold_acc : ∀ (L : List V) (acc : V),
      deg (L.foldl (fun best x => if deg x < deg best then x else best) acc) ≤ deg acc := by
    intro L
    induction L with
    | nil => intro acc; exact le_rfl
    | cons a L ih =>
      intro acc
      refine (ih _).trans ?_
      dsimp only
      split_ifs with hlt
      · exact le_of_lt hlt
      · exact le_rfl
  have hfold_mem : ∀ (L : List V) (acc : V) {x : V}, x ∈ L →
      deg (L.foldl (fun best y => if deg y < deg best then y else best) acc) ≤ deg x := by
    intro L
    induction L with
    | nil => intro _ _ hx; exact nomatch hx
    | cons a L ih =>
      intro acc x hx
      rcases List.mem_cons.mp hx with rfl | hxL
      · refine (hfold_acc L _).trans ?_
        dsimp only
        split_ifs with hlt
        · exact le_rfl
        · omega
      · exact ih _ hxL
  unfold selectMinDeg
  split
  · rename_i hsort
    have hv' : w ∈ C.sort (· ≤ ·) := (Finset.mem_sort ..).mpr hw
    rw [hsort] at hv'
    exact nomatch hv'
  · rename_i v₀ vs hsort
    have hw_sort : w ∈ v₀ :: vs := hsort ▸ (Finset.mem_sort ..).mpr hw
    rcases List.mem_cons.mp hw_sort with rfl | hw_vs
    · exact hfold_acc vs w
    · exact hfold_mem vs v₀ hw_vs

/-- **Algorithm 5 (`BnB(G, k, S, v, LB)`, `main.tex:626-647`)**: CLUB-pruned binary
branch-and-bound search returning $\max(LB, \omega_{G[U],k}(S))$. Restores the `U \ S = ∅`
leaf return `|S|` noted in commented form at `main.tex:634`. -/
def bnb (k : ℕ) (U : Finset V) (D : Finset (Sym2 V)) (S : Finset V) (v : Option V) (LB : ℕ) : ℕ :=
  let red := match v with
    | none => (U, D)
    | some _ => bnbReduction G₀ k U D S
  let U₁ := red.1
  let D₁ := red.2
  if U₁.card ≤ LB then
    LB
  else
    let C := U₁ \ S
    if hC : C.Nonempty then
      let G₁ := currGraph G₀ D₁
      let ub := colorBound G₁ k S C
      if ub > LB then
        let u := selectMinDeg G₁ U₁ C hC
        let size₁ := bnb k U₁ D₁ (insert u S) (some u) LB
        let LB₁ := max LB size₁
        let size₂ := bnb k (U₁.erase u) D₁ S (some u) LB₁
        max LB₁ size₂
      else
        LB
    else
      S.card
termination_by (U \ S).card
decreasing_by
  · have hU₁ : U₁ ⊆ U := by
      dsimp only [U₁, red]
      cases v
      · exact Subset.rfl
      · exact bnbReduction_subset_left G₀ k U D S
    have huC : u ∈ U₁ \ S := selectMinDeg_mem _ U₁ (U₁ \ S) hC
    have hsd : U₁ \ insert u S = (U₁ \ S).erase u := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [hsd]
    exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem huC)
      (Finset.card_le_card (Finset.sdiff_subset_sdiff hU₁ Subset.rfl))
  · have hU₁ : U₁ ⊆ U := by
      dsimp only [U₁, red]
      cases v
      · exact Subset.rfl
      · exact bnbReduction_subset_left G₀ k U D S
    have huC : u ∈ U₁ \ S := selectMinDeg_mem _ U₁ (U₁ \ S) hC
    have hsd : U₁.erase u \ S = (U₁ \ S).erase u := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [hsd]
    exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem huC)
      (Finset.card_le_card (Finset.sdiff_subset_sdiff hU₁ Subset.rfl))

private theorem bnb_eq_max_omega_aux (k : ℕ) :
    ∀ (n : ℕ) (U : Finset V) (D : Finset (Sym2 V)) (S : Finset V) (v : Option V) (LB : ℕ),
      (U \ S).card = n →
      S ⊆ U →
      IsKDefectiveClique (currGraph G₀ D) k S →
      (v = none → ∀ w ∈ U \ S, IsKDefectiveClique (currGraph G₀ D) k (insert w S)) →
      bnb G₀ k U D S v LB = max LB (maxDefectiveCliqueSizeOn (currGraph G₀ D) k U S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U D S v LB hn hSU hS hv_none
    rw [bnb.eq_def]
    dsimp only
    let red := match v with
      | none => (U, D)
      | some _ => bnbReduction G₀ k U D S
    let U₁ := red.1
    let D₁ := red.2
    have hred : S ⊆ U₁ ∧ U₁ ⊆ U ∧
        IsKDefectiveClique (currGraph G₀ D₁) k S ∧
        (∀ w ∈ U₁ \ S, IsKDefectiveClique (currGraph G₀ D₁) k (insert w S)) ∧
        maxDefectiveCliqueSizeOn (currGraph G₀ D₁) k U₁ S =
          maxDefectiveCliqueSizeOn (currGraph G₀ D) k U S := by
      cases v with
      | none =>
        exact ⟨hSU, Subset.rfl, hS, hv_none rfl, rfl⟩
      | some _ =>
        exact bnbReduction_spec G₀ hSU hS
    rcases hred with ⟨hSU₁, hU₁U, hS₁, hcand₁, homega₁⟩
    rw [← homega₁]
    by_cases hUle : U₁.card ≤ LB
    · rw [ite_eq_left_iff.mpr (fun h => absurd hUle h)]
      have hle := (maxDefectiveCliqueSizeOn_le_card (currGraph G₀ D₁) (k := k) (U := U₁)
        (S := S)).trans hUle
      exact (Nat.max_eq_left hle).symm
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hUle)]
      let C := U₁ \ S
      by_cases hC : C.Nonempty
      · rw [dite_eq_left_of_eq_true (eq_true hC)]
        let G₁ := currGraph G₀ D₁
        let ub := colorBound G₁ k S C
        by_cases hub : ub > LB
        · rw [ite_eq_left_iff.mpr (fun h => absurd hub h)]
          let u := selectMinDeg G₁ U₁ C hC
          have huC : u ∈ C := selectMinDeg_mem G₁ U₁ C hC
          have huU₁ : u ∈ U₁ := (Finset.mem_sdiff.mp huC).1
          have huS : u ∉ S := (Finset.mem_sdiff.mp huC).2
          have hcard_lt : (U₁ \ insert u S).card < n := by
            have hsd : U₁ \ insert u S = (U₁ \ S).erase u := by
              ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
            rw [hsd, ← hn]
            exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem huC)
              (Finset.card_le_card (Finset.sdiff_subset_sdiff hU₁U Subset.rfl))
          have hcard_lt₂ : (U₁.erase u \ S).card < n := by
            have hsd : U₁.erase u \ S = (U₁ \ S).erase u := by
              ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
            rw [hsd, ← hn]
            exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem huC)
              (Finset.card_le_card (Finset.sdiff_subset_sdiff hU₁U Subset.rfl))
          have hcall₁ := ih (U₁ \ insert u S).card hcard_lt U₁ D₁ (insert u S) (some u) LB rfl
            (Finset.insert_subset huU₁ hSU₁) (hcand₁ u huC) (fun h => nomatch h)
          let LB₁ := max LB (bnb G₀ k U₁ D₁ (insert u S) (some u) LB)
          have hSU₁' : S ⊆ U₁.erase u := Finset.subset_erase.mpr ⟨hSU₁, huS⟩
          have hcall₂ := ih (U₁.erase u \ S).card hcard_lt₂ (U₁.erase u) D₁ S (some u) LB₁ rfl
            hSU₁' hS₁ (fun h => nomatch h)
          change max LB₁ (bnb G₀ k (U₁.erase u) D₁ S (some u) LB₁) = _
          rw [hcall₂]
          have hLB₁ :
              LB₁ = max LB (maxDefectiveCliqueSizeOn (currGraph G₀ D₁) k U₁ (insert u S)) := by
            dsimp only [LB₁]
            rw [hcall₁]
            omega
          rw [hLB₁]
          conv_rhs => rw [maxDefectiveCliqueSizeOn_split (currGraph G₀ D₁) (u := u)]
          omega
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hub)]
          have hle : maxDefectiveCliqueSizeOn (currGraph G₀ D₁) k U₁ S ≤ LB := by
            have h1 := maxDefectiveCliqueSizeOn_le_colorBound (currGraph G₀ D₁) k U₁ S
            dsimp only [ub, G₁, C] at hub
            omega
          exact (Nat.max_eq_left hle).symm
      · rw [dite_eq_right_of_eq_false (eq_false hC)]
        have hCempty : U₁ \ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
        have hEq : U₁ = S := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hCempty)
          hSU₁
        rw [hEq, maxDefectiveCliqueSizeOn_self (currGraph G₀ D₁) hS₁]
        rw [hEq] at hUle
        omega

/-- **Exactness of Algorithm 5 (`BnB`)** (`main.tex:626-647`): whenever `S ⊆ U` is a
$k$-defective clique (and when `v = none`, every candidate `w ∈ U \ S` is feasible with `S`),
`bnb G₀ k U D S v LB` returns $\max(LB, \omega_{G[U],k}(S))$. -/
theorem bnb_eq_max_omega (k : ℕ) (U : Finset V) (D : Finset (Sym2 V)) (S : Finset V)
    (v : Option V) (LB : ℕ) (hSU : S ⊆ U)
    (hS : IsKDefectiveClique (currGraph G₀ D) k S)
    (hnone : v = none → ∀ w ∈ U \ S, IsKDefectiveClique (currGraph G₀ D) k (insert w S)) :
    bnb G₀ k U D S v LB = max LB (maxDefectiveCliqueSizeOn (currGraph G₀ D) k U S) :=
  bnb_eq_max_omega_aux G₀ k (U \ S).card U D S v LB rfl hSU hS hnone

/-- **FastLB heuristic** (`main.tex:527, 538`): greedily constructs a valid $k$-defective clique
by scanning vertices and adding each vertex that preserves $k$-defective-clique feasibility. -/
def fastLB [Fintype V] (k : ℕ) : ℕ :=
  ((Finset.univ.sort (· ≤ ·)).foldl
    (fun S v => if IsKDefectiveClique G₀ k (insert v S) then insert v S else S) ∅).card

/-- `fastLB G₀ k` is a valid lower bound on $\omega_{G_0,k}(\emptyset)$. -/
theorem fastLB_le_omega [Fintype V] (k : ℕ) :
    fastLB G₀ k ≤ maxDefectiveCliqueSize G₀ k := by
  have hfold : ∀ (L : List V) (S : Finset V), IsKDefectiveClique G₀ k S →
      IsKDefectiveClique G₀ k
        (L.foldl (fun A v =>
          if IsKDefectiveClique G₀ k (insert v A) then insert v A else A) S) := by
    intro L
    induction L with
    | nil => intro S hS; exact hS
    | cons v _ ih =>
      intro S hS
      apply ih
      dsimp only
      split_ifs with h
      · exact h
      · exact hS
  exact card_le_maxDefectiveCliqueSize G₀
    (hfold (Finset.univ.sort (· ≤ ·)) ∅ (isKDefectiveClique_empty G₀ k))

/-- **Algorithm 3 (`KD-Club(G, k)`, parameterized by initial lower bound `LB`)**
(`main.tex:531-542`): runs `Preprocessing` then `BnB`. -/
def kdClubWithLB [Fintype V] (k LB : ℕ) : ℕ :=
  let red := preprocessing G₀ k LB
  bnb G₀ k red.1 red.2 ∅ none LB

/-- **Algorithm 3 (`KD-Club(G, k)`)** (`main.tex:531-542`): initializes `LB ← FastLB`, runs
`Preprocessing`, then runs `BnB`. -/
def kdClub [Fintype V] (k : ℕ) : ℕ :=
  kdClubWithLB G₀ k (fastLB G₀ k)

/-- `kdClubWithLB G₀ k LB` returns $\max(LB, \omega_{G_0,k}(\emptyset))$ unconditionally. -/
theorem kdClubWithLB_eq_max [Fintype V] (k LB : ℕ) :
    kdClubWithLB G₀ k LB = max LB (maxDefectiveCliqueSize G₀ k) := by
  unfold kdClubWithLB
  let red := preprocessing G₀ k LB
  have hbnb := bnb_eq_max_omega G₀ k red.1 red.2 ∅ none LB
    (Finset.empty_subset _) (isKDefectiveClique_empty _ k)
    (fun _ w _ => by
      have : insert w (∅ : Finset V) = {w} := rfl
      rw [this]
      exact isKDefectiveClique_singleton _ k w)
  exact hbnb.trans (preprocessing_preserves_max G₀ k LB)

/-- **Exactness of `KD-Club` with any valid lower bound**: if $LB \le \omega_{G_0,k}(\emptyset)$,
then `kdClubWithLB G₀ k LB` returns $\omega_{G_0,k}(\emptyset)$ (`main.tex:527, 536`). -/
theorem kdClubWithLB_eq_omega [Fintype V] {k LB : ℕ}
    (hLB : LB ≤ maxDefectiveCliqueSize G₀ k) :
    kdClubWithLB G₀ k LB = maxDefectiveCliqueSize G₀ k := by
  rw [kdClubWithLB_eq_max, Nat.max_eq_right hLB]

/-- **Main Exactness Theorem for Algorithm 3 (`KD-Club`, `main.tex:527, 531-542`)**:
for every finite simple graph `G₀` and every `k : ℕ`, `kdClub G₀ k` computes the exact size
$\omega_{G_0,k}(\emptyset)$ of a maximum $k$-defective clique in `G₀`. -/
theorem kdClub_eq_omega [Fintype V] (k : ℕ) :
    kdClub G₀ k = maxDefectiveCliqueSize G₀ k :=
  kdClubWithLB_eq_omega G₀ (fastLB_le_omega G₀ k)

end BranchAndBound

end Papers.arxiv_2308_07235

end
