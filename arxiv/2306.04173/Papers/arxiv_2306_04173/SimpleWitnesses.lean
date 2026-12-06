module

/- Source paper attribution (adapted work):
   Adapted from: Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   "Local version of Vizing's theorem for multi-graphs", arXiv:2306.04173v2,
   https://arxiv.org/abs/2306.04173 (J. Graph Theory, https://doi.org/10.1002/jgt.23155).
   Copyright (c) 2023-2024 Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2306_04173.PartialColoring

import PaperLib.Combinatorics.Graph.Bipartite

/-!
# Simple-Graph Intended-Domain and Sharpness Witnesses

Concrete simple-graph constructions witnessing intended-domain non-vacuity and hypothesis
sharpness for Section 1 of Clinton T. Conley, Jan Grebík, and Oleg Pikhurko, *"Local version of
Vizing's theorem for multi-graphs"* (`arXiv:2306.04173v2`), strictly isolated in
`namespace Papers.arxiv_2306_04173`:

1. **Cyclic non-bipartite maximum-degree-forest witness (`pendantTriangle`)**: a $5$-vertex simple
   graph containing a triangle `{0, 1, 2}` with pendant edges `{0, 3}` and `{1, 4}`, satisfying
   `maxDegree = 3` with `{v | degree v = 3} = {0, 1}` inducing an acyclic non-empty $K_2$
   subgraph, while the ambient graph is neither acyclic nor $2$-colourable. Both a multigraph
   `Graph.EdgeColoring` (`pendantTriangleLocalColoring`) and a direct `SimpleGraph.EdgeLabeling`
   (`pendantTriangleEdgeLabeling`) witness proper local edge colouring with colours in `{1, 2, 3}`.
2. **Cycle-freeness sharpness on $K_3$ (`completeGraph (Fin 3)`)**: a simple graph of maximum
   degree `k = 2` whose degree-`2` locus spans a $3$-cycle and admits no proper edge colouring into
   `{1, 2}`, proved both via `(Graph.ofSimpleGraph (completeGraph (Fin 3))).EdgeColoring ℕ+` and
   directly via `(completeGraph (Fin 3)).EdgeLabeling ℕ+`.

## Main declarations

- `pendantTriangle`, `pendantTriangle_adj`, `instDecidableRelPendantTriangleAdj`,
  `pendantTriangle_degree_zero`, `pendantTriangle_degree_one`, `pendantTriangle_degree_two`,
  `pendantTriangle_degree_three`, `pendantTriangle_degree_four`, `pendantTriangle_maxDegree`,
  `setOf_pendantTriangle_degree_eq_three`,
  `isAcyclic_induce_pendantTriangle_degree_eq_three`,
  `induce_pendantTriangle_degree_eq_three_ne_bot`, `not_isAcyclic_pendantTriangle`,
  `not_colorable_two_pendantTriangle`, `pendantTriangleLocalColoring`,
  `pendantTriangleLocalColoring_apply`,
  `isLocalEdgeColoring_and_le_three_pendantTriangleLocalColoring`,
  `pendantTriangleEdgeLabeling`, `pendantTriangleEdgeLabeling_apply`,
  `isProperEdgeColoring_and_le_three_pendantTriangleEdgeLabeling`.
- `completeGraph_fin_three_degree`, `completeGraph_fin_three_maxDegree`,
  `setOf_completeGraph_fin_three_degree_eq_two`,
  `not_isAcyclic_induce_completeGraph_fin_three_degree_eq_two`,
  `not_exists_edgeColoring_le_two_completeGraph_fin_three`,
  `not_exists_localEdgeColoring_le_two_completeGraph_fin_three`,
  `not_exists_isProperEdgeColoring_le_two_completeGraph_fin_three`,
  `not_exists_localIsProperEdgeColoring_le_two_completeGraph_fin_three`.

## Source correspondence

- Sec. 1, line 124 (`th:Delta` non-bipartite witness and sharpness of degree-$k$
  cycle-freeness): all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_04173

open Finset Set SimpleGraph
open scoped Graph Sym2

section TriangleCycleHelper

private lemma not_isAcyclic_of_adj_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) : ¬ G.IsAcyclic := by
  intro hAcyc
  let p : G.Walk v u := .cons hvw (.cons hwu .nil)
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hvw.ne, huv.ne.symm, hwu.ne]
  have hnot_mem : s(u, v) ∉ p.edges := by
    simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff]
    rintro ((⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨_, rfl⟩))
    · exact huv.ne rfl
    · exact hwu.ne rfl
    · exact hwu.ne rfl
    · exact hvw.ne rfl
  exact hAcyc (.cons huv p) ((Walk.cons_isCycle_iff p huv).mpr ⟨hp_path, hnot_mem⟩)

end TriangleCycleHelper

/-! ### 1. Cyclic Non-Bipartite Witness (`pendantTriangle`) -/

section PendantTriangle

/-- The $5$-vertex simple graph on `Fin 5` formed by the triangle `{0, 1}`, `{1, 2}`, `{0, 2}`
together with the two pendant edges `{0, 3}` and `{1, 4}`. -/
@[nolint defsWithUnderscore]
def pendantTriangle : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Characterization of adjacency in `pendantTriangle`. -/
@[simp, grind =]
theorem pendantTriangle_adj (u v : Fin 5) :
    pendantTriangle.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) := Iff.rfl

/-- Computable decidability instance for `pendantTriangle.Adj`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelPendantTriangleAdj : DecidableRel pendantTriangle.Adj :=
  fun u v ↦ decidable_of_iff' _ (pendantTriangle_adj u v)

/-- Vertex `0` of `pendantTriangle` has degree `3`. -/
theorem pendantTriangle_degree_zero : pendantTriangle.degree 0 = 3 := by decide

/-- Vertex `1` of `pendantTriangle` has degree `3`. -/
theorem pendantTriangle_degree_one : pendantTriangle.degree 1 = 3 := by decide

/-- Vertex `2` of `pendantTriangle` has degree `2`. -/
theorem pendantTriangle_degree_two : pendantTriangle.degree 2 = 2 := by decide

/-- Vertex `3` of `pendantTriangle` has degree `1`. -/
theorem pendantTriangle_degree_three : pendantTriangle.degree 3 = 1 := by decide

/-- Vertex `4` of `pendantTriangle` has degree `1`. -/
theorem pendantTriangle_degree_four : pendantTriangle.degree 4 = 1 := by decide

/-- `pendantTriangle` has maximum degree `3`. -/
theorem pendantTriangle_maxDegree : pendantTriangle.maxDegree = 3 := by decide

/-- The set of vertices of degree `3` in `pendantTriangle` is `{0, 1}`. -/
theorem setOf_pendantTriangle_degree_eq_three :
    {v : Fin 5 | pendantTriangle.degree v = 3} = ({0, 1} : Set (Fin 5)) := by
  ext v
  fin_cases v <;> decide

/-- The subgraph of `pendantTriangle` induced by the vertices of maximum degree `3` is
acyclic. -/
theorem isAcyclic_induce_pendantTriangle_degree_eq_three :
    (pendantTriangle.induce {v : Fin 5 | pendantTriangle.degree v = 3}).IsAcyclic := by
  apply IsAcyclic.of_card_le_two
  rw [ENat.card_coe_set_eq, setOf_pendantTriangle_degree_eq_three]
  exact (Set.encard_insert_le {1} (0 : Fin 5)).trans (by rw [Set.encard_singleton]; decide)

/-- The subgraph of `pendantTriangle` induced by the vertices of degree `3` is non-edgeless
(vertices `0` and `1` are adjacent). -/
theorem induce_pendantTriangle_degree_eq_three_ne_bot :
    pendantTriangle.induce {v : Fin 5 | pendantTriangle.degree v = 3} ≠ ⊥ := by
  intro hbot
  have hadj : (pendantTriangle.induce {v : Fin 5 | pendantTriangle.degree v = 3}).Adj
      ⟨0, pendantTriangle_degree_zero⟩ ⟨1, pendantTriangle_degree_one⟩ := by decide
  rw [hbot] at hadj
  exact hadj

/-- `pendantTriangle` is not acyclic because vertices `0, 1, 2` span a $3$-cycle. -/
theorem not_isAcyclic_pendantTriangle : ¬ pendantTriangle.IsAcyclic :=
  not_isAcyclic_of_adj_triangle (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide)

/-- `pendantTriangle` is not $2$-colourable (not bipartite). -/
theorem not_colorable_two_pendantTriangle : ¬ pendantTriangle.Colorable 2 := by
  rintro ⟨col⟩
  have h₀₁ : col 0 ≠ col 1 := col.valid (by decide : pendantTriangle.Adj 0 1)
  have h₁₂ : col 1 ≠ col 2 := col.valid (by decide : pendantTriangle.Adj 1 2)
  have h₀₂ : col 0 ≠ col 2 := col.valid (by decide : pendantTriangle.Adj 0 2)
  have := (col 0).2
  have := (col 1).2
  have := (col 2).2
  rw [ne_eq, Fin.ext_iff] at h₀₁ h₁₂ h₀₂
  omega

private lemma mem_edgeSet_pendantTriangle (e : Sym2 (Fin 5)) :
    e ∈ pendantTriangle.edgeSet ↔
      e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(0, 2) ∨ e = s(0, 3) ∨ e = s(1, 4) := by
  rcases e with ⟨a, b⟩
  rw [mem_edgeSet]
  fin_cases a <;> fin_cases b <;> decide

/-- Explicit proper edge colouring of `Graph.ofSimpleGraph pendantTriangle` into `{1, 2, 3}`
assigning colour `1` to `{0, 1}`, colour `2` to `{1, 2}` and `{0, 3}`, and colour `3` to `{0, 2}`
and `{1, 4}`. -/
@[nolint defsWithUnderscore]
def pendantTriangleLocalColoring :
    (Graph.ofSimpleGraph pendantTriangle).EdgeColoring ℕ+ :=
  Graph.EdgeColoring.mk
    (fun e ↦
      if e.1 = s(0, 1) then 1
      else if e.1 = s(1, 2) ∨ e.1 = s(0, 3) then 2
      else 3) <| by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ x hne h₁ h₂ heq
    rw [ne_eq, Subtype.ext_iff] at hne
    dsimp only at hne h₁ h₂ heq
    rw [Graph.edgeSet_ofSimpleGraph, mem_edgeSet_pendantTriangle] at he₁ he₂
    rw [Graph.inc_ofSimpleGraph] at h₁ h₂
    have hx₁ := h₁.2
    have hx₂ := h₂.2
    clear h₁ h₂
    rcases he₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases he₂ with rfl | rfl | rfl | rfl | rfl <;>
      fin_cases x <;> simp_all

/-- Evaluation of `pendantTriangleLocalColoring`. -/
@[simp, grind =]
theorem pendantTriangleLocalColoring_apply (e : E(Graph.ofSimpleGraph pendantTriangle)) :
    pendantTriangleLocalColoring e =
      if e.1 = s(0, 1) then 1
      else if e.1 = s(1, 2) ∨ e.1 = s(0, 3) then 2
      else 3 :=
  congrFun (Graph.EdgeColoring.coe_mk _ _) e

/-- `pendantTriangleLocalColoring` is a proper local edge colouring of
`Graph.ofSimpleGraph pendantTriangle` taking values in `{1, 2, 3}`. -/
theorem isLocalEdgeColoring_and_le_three_pendantTriangleLocalColoring :
    IsLocalEdgeColoring (Graph.ofSimpleGraph pendantTriangle) pendantTriangleLocalColoring ∧
      ∀ e : E(Graph.ofSimpleGraph pendantTriangle), (pendantTriangleLocalColoring e : ℕ) ≤ 3 := by
  have hle3 : ∀ e : E(Graph.ofSimpleGraph pendantTriangle),
      (pendantTriangleLocalColoring e : ℕ) ≤ 3 := by
    intro e
    rw [pendantTriangleLocalColoring_apply]
    split_ifs <;> decide
  refine ⟨isLocalEdgeColoring_iff_of_simple.mpr fun ⟨e, he⟩ x y hxy ↦ ?_, hle3⟩
  dsimp only at hxy
  rw [Graph.ofSimpleGraph_isLink] at hxy
  obtain ⟨rfl, hadj⟩ := hxy
  rw [mem_edgeSet, pendantTriangle_adj] at hadj
  have he3 := hle3 ⟨s(x, y), he⟩
  rw [Graph.degree_ofSimpleGraph, Graph.degree_ofSimpleGraph]
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [pendantTriangle_degree_zero, pendantTriangle_degree_one,
      pendantTriangle_degree_two, pendantTriangle_degree_three, pendantTriangle_degree_four] <;>
    omega

/-- Explicit `SimpleGraph.EdgeLabeling` of `pendantTriangle` into `{1, 2, 3}` assigning colour
`1` to `{0, 1}`, colour `2` to `{1, 2}` and `{0, 3}`, and colour `3` to `{0, 2}` and `{1, 4}`.
-/
@[nolint defsWithUnderscore]
def pendantTriangleEdgeLabeling : pendantTriangle.EdgeLabeling ℕ+ :=
  fun e ↦
    if e.1 = s(0, 1) then 1
    else if e.1 = s(1, 2) ∨ e.1 = s(0, 3) then 2
    else 3

/-- Evaluation of `pendantTriangleEdgeLabeling`. -/
@[simp, grind =]
theorem pendantTriangleEdgeLabeling_apply (e : pendantTriangle.edgeSet) :
    pendantTriangleEdgeLabeling e =
      if e.1 = s(0, 1) then 1
      else if e.1 = s(1, 2) ∨ e.1 = s(0, 3) then 2
      else 3 := by
  unfold pendantTriangleEdgeLabeling
  rfl

/-- `pendantTriangleEdgeLabeling` is a `SimpleGraph.IsProperEdgeColoring` of `pendantTriangle`
satisfying both the local bound `max (d(x)) (d(y)) + 1` and the global bound `3`. -/
theorem isProperEdgeColoring_and_le_three_pendantTriangleEdgeLabeling :
    pendantTriangle.IsProperEdgeColoring pendantTriangleEdgeLabeling ∧
      ∀ (e : pendantTriangle.edgeSet) {x y : Fin 5}, e.1 = s(x, y) →
        (pendantTriangleEdgeLabeling e : ℕ) ≤
          max (pendantTriangle.degree x) (pendantTriangle.degree y) + 1 ∧
        (pendantTriangleEdgeLabeling e : ℕ) ≤ 3 := by
  have hle3 : ∀ e : pendantTriangle.edgeSet, (pendantTriangleEdgeLabeling e : ℕ) ≤ 3 := by
    intro e
    rw [pendantTriangleEdgeLabeling_apply]
    split_ifs <;> decide
  refine ⟨isProperEdgeColoring_iff_forall_adj.mpr fun v w₁ w₂ h₁ h₂ hcol ↦ ?_, ?_⟩
  · fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> revert h₁ h₂ hcol <;> decide
  · intro ⟨e, he⟩ x y hxy
    refine ⟨?_, hle3 ⟨e, he⟩⟩
    subst hxy
    rw [mem_edgeSet, pendantTriangle_adj] at he
    have he3 := hle3 ⟨s(x, y), he⟩
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [pendantTriangle_degree_zero, pendantTriangle_degree_one,
        pendantTriangle_degree_two, pendantTriangle_degree_three, pendantTriangle_degree_four] <;>
      omega

end PendantTriangle

/-! ### 2. Sharpness of Degree-$k$ Cycle-Freeness on $K_3$ (`completeGraph (Fin 3)`) -/

section CompleteGraphFinThree

/-- Every vertex of `completeGraph (Fin 3)` has degree `2`. -/
theorem completeGraph_fin_three_degree (v : Fin 3) :
    (completeGraph (Fin 3)).degree v = 2 := by
  fin_cases v <;> decide

/-- The complete graph `completeGraph (Fin 3)` has maximum degree `2`. -/
theorem completeGraph_fin_three_maxDegree :
    (completeGraph (Fin 3)).maxDegree = 2 := by
  rw [maxDegree_top, Fintype.card_fin]

/-- Every vertex of `completeGraph (Fin 3)` lies in the degree-`2` locus. -/
theorem setOf_completeGraph_fin_three_degree_eq_two :
    {v : Fin 3 | (completeGraph (Fin 3)).degree v = 2} = Set.univ := by
  ext v
  simp only [mem_ofPred_eq, Set.mem_univ, iff_true]
  exact completeGraph_fin_three_degree v

/-- In `completeGraph (Fin 3)`, the vertices of maximum degree `2` span a $3$-cycle and therefore
do not induce an acyclic subgraph. -/
theorem not_isAcyclic_induce_completeGraph_fin_three_degree_eq_two :
    ¬ ((completeGraph (Fin 3)).induce
        {v : Fin 3 | (completeGraph (Fin 3)).degree v = 2}).IsAcyclic :=
  not_isAcyclic_of_adj_triangle
    (u := ⟨0, completeGraph_fin_three_degree 0⟩)
    (v := ⟨1, completeGraph_fin_three_degree 1⟩)
    (w := ⟨2, completeGraph_fin_three_degree 2⟩)
    (by decide) (by decide) (by decide)

/-- `Graph.ofSimpleGraph (completeGraph (Fin 3))` admits no proper edge colouring into `ℕ+` taking
values at most `2`, showing that the cycle-freeness hypothesis on vertices of degree `k` cannot be
dropped when `k = 2`. -/
theorem not_exists_edgeColoring_le_two_completeGraph_fin_three :
    ¬ ∃ ϕ : (Graph.ofSimpleGraph (completeGraph (Fin 3))).EdgeColoring ℕ+,
      ∀ e : E(Graph.ofSimpleGraph (completeGraph (Fin 3))), (ϕ e : ℕ) ≤ 2 := by
  rintro ⟨ϕ, hϕ⟩
  let e₀₁ : E(Graph.ofSimpleGraph (completeGraph (Fin 3))) :=
    ⟨s(0, 1), by rw [Graph.edgeSet_ofSimpleGraph]; decide⟩
  let e₁₂ : E(Graph.ofSimpleGraph (completeGraph (Fin 3))) :=
    ⟨s(1, 2), by rw [Graph.edgeSet_ofSimpleGraph]; decide⟩
  let e₀₂ : E(Graph.ofSimpleGraph (completeGraph (Fin 3))) :=
    ⟨s(0, 2), by rw [Graph.edgeSet_ofSimpleGraph]; decide⟩
  have hne₁ : (ϕ e₀₁ : ℕ) ≠ (ϕ e₁₂ : ℕ) :=
    PNat.coe_injective.ne <| ϕ.ne_of_inc (by decide)
      (x := 1) (by rw [Graph.inc_ofSimpleGraph]; decide)
      (by rw [Graph.inc_ofSimpleGraph]; decide)
  have hne₂ : (ϕ e₀₁ : ℕ) ≠ (ϕ e₀₂ : ℕ) :=
    PNat.coe_injective.ne <| ϕ.ne_of_inc (by decide)
      (x := 0) (by rw [Graph.inc_ofSimpleGraph]; decide)
      (by rw [Graph.inc_ofSimpleGraph]; decide)
  have hne₃ : (ϕ e₁₂ : ℕ) ≠ (ϕ e₀₂ : ℕ) :=
    PNat.coe_injective.ne <| ϕ.ne_of_inc (by decide)
      (x := 2) (by rw [Graph.inc_ofSimpleGraph]; decide)
      (by rw [Graph.inc_ofSimpleGraph]; decide)
  have := (ϕ e₀₁).pos
  have := (ϕ e₁₂).pos
  have := (ϕ e₀₂).pos
  have := hϕ e₀₁
  have := hϕ e₁₂
  have := hϕ e₀₂
  omega

/-- Without the cycle-freeness hypothesis on degree-`2` vertices, `completeGraph (Fin 3)` admits no
proper local edge colouring into `{1, 2}` on `Graph.ofSimpleGraph (completeGraph (Fin 3))`. -/
theorem not_exists_localEdgeColoring_le_two_completeGraph_fin_three :
    ¬ ∃ ϕ : (Graph.ofSimpleGraph (completeGraph (Fin 3))).EdgeColoring ℕ+,
      IsLocalEdgeColoring (Graph.ofSimpleGraph (completeGraph (Fin 3))) ϕ ∧
        ∀ e : E(Graph.ofSimpleGraph (completeGraph (Fin 3))), (ϕ e : ℕ) ≤ 2 := by
  rintro ⟨ϕ, _, hϕ⟩
  exact not_exists_edgeColoring_le_two_completeGraph_fin_three ⟨ϕ, hϕ⟩

/-- Direct `SimpleGraph.EdgeLabeling` sharpness on `completeGraph (Fin 3)`: there is no
`SimpleGraph.IsProperEdgeColoring` into `ℕ+` taking values at most `2`. -/
theorem not_exists_isProperEdgeColoring_le_two_completeGraph_fin_three :
    ¬ ∃ c : (completeGraph (Fin 3)).EdgeLabeling ℕ+,
      (completeGraph (Fin 3)).IsProperEdgeColoring c ∧
        ∀ e : (completeGraph (Fin 3)).edgeSet, (c e : ℕ) ≤ 2 := by
  rintro ⟨c, hc, hle⟩
  rw [isProperEdgeColoring_iff_forall_adj] at hc
  let e₀₁ : (completeGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
  let e₁₂ : (completeGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩
  let e₀₂ : (completeGraph (Fin 3)).edgeSet := ⟨s(0, 2), by decide⟩
  have hne₁ : (c e₀₁ : ℕ) ≠ (c e₁₂ : ℕ) := by
    intro h
    have heq : c ⟨s(1, 0), by decide⟩ = c ⟨s(1, 2), by decide⟩ := by
      have hs : (⟨s(1, 0), by decide⟩ : (completeGraph (Fin 3)).edgeSet) = e₀₁ :=
        Subtype.ext (Sym2.eq_swap)
      rw [hs]
      exact PNat.coe_injective h
    exact absurd (hc 1 0 2 (by decide) (by decide) heq) (by decide)
  have hne₂ : (c e₀₁ : ℕ) ≠ (c e₀₂ : ℕ) := by
    intro h
    exact absurd (hc 0 1 2 (by decide) (by decide) (PNat.coe_injective h)) (by decide)
  have hne₃ : (c e₁₂ : ℕ) ≠ (c e₀₂ : ℕ) := by
    intro h
    have heq : c ⟨s(2, 1), by decide⟩ = c ⟨s(2, 0), by decide⟩ := by
      have hs₁ : (⟨s(2, 1), by decide⟩ : (completeGraph (Fin 3)).edgeSet) = e₁₂ :=
        Subtype.ext (Sym2.eq_swap)
      have hs₂ : (⟨s(2, 0), by decide⟩ : (completeGraph (Fin 3)).edgeSet) = e₀₂ :=
        Subtype.ext (Sym2.eq_swap)
      rw [hs₁, hs₂]
      exact PNat.coe_injective h
    exact absurd (hc 2 1 0 (by decide) (by decide) heq) (by decide)
  have := (c e₀₁).pos
  have := (c e₁₂).pos
  have := (c e₀₂).pos
  have := hle e₀₁
  have := hle e₁₂
  have := hle e₀₂
  omega

/-- Direct `SimpleGraph.EdgeLabeling` local sharpness on `completeGraph (Fin 3)`: without the
cycle-freeness hypothesis on degree-`2` vertices, there is no local
`SimpleGraph.IsProperEdgeColoring` into `{1, 2}`. -/
theorem not_exists_localIsProperEdgeColoring_le_two_completeGraph_fin_three :
    ¬ ∃ c : (completeGraph (Fin 3)).EdgeLabeling ℕ+,
      (completeGraph (Fin 3)).IsProperEdgeColoring c ∧
      (∀ (e : (completeGraph (Fin 3)).edgeSet) {x y : Fin 3}, e.1 = s(x, y) →
        (c e : ℕ) ≤
          max ((completeGraph (Fin 3)).degree x) ((completeGraph (Fin 3)).degree y) + 1) ∧
      ∀ e : (completeGraph (Fin 3)).edgeSet, (c e : ℕ) ≤ 2 := by
  rintro ⟨c, hc, _, hle⟩
  exact not_exists_isProperEdgeColoring_le_two_completeGraph_fin_three ⟨c, hc, hle⟩

end CompleteGraphFinThree

end Papers.arxiv_2306_04173
