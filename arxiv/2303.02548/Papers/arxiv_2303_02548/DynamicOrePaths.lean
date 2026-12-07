module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Dynamic cycles in edge-colored multigraphs", arXiv:2303.02548,
   https://arxiv.org/abs/2303.02548, DOI: https://doi.org/10.1007/s00373-024-02868-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02548.Basic

import Papers.arxiv_2303_02548.DynamicOreCycles
import Papers.arxiv_2303_02548.HamiltonianDynamic
import Papers.arxiv_2303_02548.WalkLifting

/-!
# Ore and Dirac Theorems for Spanning $H$-Paths, Hamiltonian-Connectedness, and Dirac Corollaries

This module completes Section 3 of Galeana-Sánchez and Vilchis-Alfaro (`arXiv:2303.02548`),
formalizing the spanning $H$-path and Hamiltonian-connected $H$-path Ore theorems together with
the dynamic Dirac corollaries (Corollaries 12–13).

## Main declarations

* `hamiltonianHPath_of_ore_adjDynamic`,
  `hamiltonianHPath_of_ore_loopless_completeMultipartite`: Ore's theorem for spanning $H$-paths.
* `hamiltonianConnectedHPath_of_ore_adjDynamic`,
  `hamiltonianConnectedHPath_of_ore_loopless_completeMultipartite`: Ore's theorem for spanning
  $H$-paths between every pair of distinct vertices.
* `hamiltonianDynamicCycle_of_dirac_adjDynamic`,
  `hamiltonianDynamicCycle_of_dirac_loopless_completeMultipartite`: Dirac corollary for spanning
  dynamic $H$-cycles with at most one parallel-edge change.
* `hamiltonianHCycle_of_dirac_k3_adjDynamic`,
  `hamiltonianHCycle_of_dirac_k3_loopless_completeMultipartite`: Dirac corollary for spanning
  $H$-cycles (`0` changes) when every auxiliary graph has at least three parts.

## Source correspondence

Corresponds to Section 3 Theorems 10–11 (`main.tex:342-348`), Corollary 12 (`main.tex:350-352`),
and Corollary 13 (`main.tex:355-357`).

## Formalization Notes

See `README.md#formalization-notes` for the distinction between `IsDynamicEdgeSet` and the
repaired `IsAdjDynamicEdgeSet` predicate outside loopless complete multipartite color graphs `H`.
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2303_02548

section DynamicOrePaths

/-- **Dynamic Ore theorem for Hamiltonian `H`-paths under `IsAdjDynamicEdgeSet`**: if `G` is
finite, nonempty, every `auxGraph G H c u` is complete `k_u`-partite (`2 ≤ k_u`), and every
pair of distinct vertices not joined by an adjacent-dynamic edge set satisfies
`V(G).ncard - 1 ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v`, then `G` admits a
spanning `H`-path. -/
theorem hamiltonianHPath_of_ore_adjDynamic {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C) (hV : V(G).Nonempty) [Finite V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k)
    (hore : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsAdjDynamicEdgeSet G H c u v →
      V(G).ncard - 1 ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v) :
    ∃ (u v : V) (P : G.Walk u v), isHPath P H c ∧ ∀ w ∈ V(G), w ∈ P.support := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  let S := adjDynamicGraph G H c
  have hS_ore : ∀ ⦃u v : V(G)⦄, u ≠ v → ¬ S.Adj u v →
      Fintype.card V(G) - 1 ≤ S.degree u + S.degree v := by
    intro u v huv hnot
    have hnot_dyn : ¬ IsAdjDynamicEdgeSet G H c u.1 v.1 := fun hd ↦
      hnot ((adjDynamicGraph_adj G H c u v).mpr ⟨huv, hd⟩)
    rw [degree_adjDynamicGraph G H c u, degree_adjDynamicGraph G H c v,
      ← ncard_vertexSet_eq_fintypeCard G]
    exact hore u.1 u.2 v.1 v.2 (fun h ↦ huv (Subtype.ext h)) hnot_dyn
  obtain ⟨u₀, hu₀⟩ := hV
  have hcard1 : 1 ≤ Fintype.card V(G) := Fintype.card_pos_iff.mpr ⟨⟨u₀, hu₀⟩⟩
  obtain ⟨u, v, T, hT_ham⟩ := SimpleGraph.exists_isHamiltonian_walk_of_ore hcard1 hS_ore
  have hcm := isCompleteMultipartite_of_forall_kPartite hpart
  obtain ⟨p, hp_supp, hp_hwalk, -⟩ := exists_hWalk_of_walk_adjDynamic G H c hcm T
  have hp_path : p.IsPath := isPath_of_support_eq_map hp_supp hT_ham.isPath
  refine ⟨u.1, v.1, p, ⟨hp_path, hp_hwalk⟩, fun w hw ↦ ?_⟩
  rw [hp_supp, List.mem_map]
  exact ⟨⟨w, hw⟩, hT_ham.mem_support ⟨w, hw⟩, rfl⟩

/-- **Verbatim Dynamic Ore theorem for Hamiltonian `H`-paths** when `H` is loopless and
complete multipartite. -/
theorem hamiltonianHPath_of_ore_loopless_completeMultipartite {V E C : Type*}
    (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C)
    (hV : V(G).Nonempty) [Finite V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k)
    (hore : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsDynamicEdgeSet G H c u v →
      V(G).ncard - 1 ≤ dynamicDegree G H c u + dynamicDegree G H c v) :
    ∃ (u v : V) (P : G.Walk u v), isHPath P H c ∧ ∀ w ∈ V(G), w ∈ P.support := by
  have hore' : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsAdjDynamicEdgeSet G H c u v →
      V(G).ncard - 1 ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v := by
    intro u hu v hv huv hnot
    rw [← dynamicDegree_eq_adjDynamicDegree H hloop hcm c u,
      ← dynamicDegree_eq_adjDynamicDegree H hloop hcm c v]
    rw [← isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite H hloop hcm]
      at hnot
    exact hore u hu v hv huv hnot
  exact hamiltonianHPath_of_ore_adjDynamic G H c hV hpart hore'

/-- **Dynamic Ore theorem for Hamiltonian-connected `H`-paths under `IsAdjDynamicEdgeSet`**:
if `G` is finite, every `auxGraph G H c u` is complete `k_u`-partite (`2 ≤ k_u`), and every pair
of distinct vertices not joined by an adjacent-dynamic edge set satisfies
`V(G).ncard + 1 ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v`, then every pair of
distinct vertices in `V(G)` is joined by a spanning `H`-path. -/
theorem hamiltonianConnectedHPath_of_ore_adjDynamic {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C) [Finite V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k)
    (hore : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsAdjDynamicEdgeSet G H c u v →
      V(G).ncard + 1 ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v) :
    ∀ x ∈ V(G), ∀ y ∈ V(G), x ≠ y →
      ∃ P : G.Walk x y, isHPath P H c ∧ ∀ w ∈ V(G), w ∈ P.support := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  intro x hx y hy hxy
  let S := adjDynamicGraph G H c
  have hS_ore : ∀ ⦃u v : V(G)⦄, u ≠ v → ¬ S.Adj u v →
      Fintype.card V(G) + 1 ≤ S.degree u + S.degree v := by
    intro u v huv hnot
    have hnot_dyn : ¬ IsAdjDynamicEdgeSet G H c u.1 v.1 := fun hd ↦
      hnot ((adjDynamicGraph_adj G H c u v).mpr ⟨huv, hd⟩)
    rw [degree_adjDynamicGraph G H c u, degree_adjDynamicGraph G H c v,
      ← ncard_vertexSet_eq_fintypeCard G]
    exact hore u.1 u.2 v.1 v.2 (fun h ↦ huv (Subtype.ext h)) hnot_dyn
  have hcard2 := two_le_card_of_kPartite G H c ⟨x, hx⟩ hpart
  obtain ⟨T, hT_ham⟩ := exists_isHamiltonian_walk_between_of_ore hcard2 hS_ore
    (show (⟨x, hx⟩ : V(G)) ≠ ⟨y, hy⟩ from fun h ↦ hxy (congrArg Subtype.val h))
  have hcm := isCompleteMultipartite_of_forall_kPartite hpart
  obtain ⟨p, hp_supp, hp_hwalk, -⟩ := exists_hWalk_of_walk_adjDynamic G H c hcm T
  have hp_path : p.IsPath := isPath_of_support_eq_map hp_supp hT_ham.isPath
  refine ⟨p, ⟨hp_path, hp_hwalk⟩, fun w hw ↦ ?_⟩
  rw [hp_supp, List.mem_map]
  exact ⟨⟨w, hw⟩, hT_ham.mem_support ⟨w, hw⟩, rfl⟩

/-- **Verbatim Dynamic Ore theorem for Hamiltonian-connected `H`-paths** when `H` is loopless
and complete multipartite. -/
theorem hamiltonianConnectedHPath_of_ore_loopless_completeMultipartite {V E C : Type*}
    (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C) [Finite V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k)
    (hore : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsDynamicEdgeSet G H c u v →
      V(G).ncard + 1 ≤ dynamicDegree G H c u + dynamicDegree G H c v) :
    ∀ x ∈ V(G), ∀ y ∈ V(G), x ≠ y →
      ∃ P : G.Walk x y, isHPath P H c ∧ ∀ w ∈ V(G), w ∈ P.support := by
  have hore' : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ¬ IsAdjDynamicEdgeSet G H c u v →
      V(G).ncard + 1 ≤ adjDynamicDegree G H c u + adjDynamicDegree G H c v := by
    intro u hu v hv huv hnot
    rw [← dynamicDegree_eq_adjDynamicDegree H hloop hcm c u,
      ← dynamicDegree_eq_adjDynamicDegree H hloop hcm c v]
    rw [← isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite H hloop hcm]
      at hnot
    exact hore u hu v hv huv hnot
  exact hamiltonianConnectedHPath_of_ore_adjDynamic G H c hpart hore'

end DynamicOrePaths

section DynamicDirac

/-- **Dynamic Dirac theorem (Corollary 12, `main.tex:350-352`) under `IsAdjDynamicEdgeSet`**: if
`G` is finite, nonempty, every `auxGraph G H c u` is complete `k_u`-partite (`2 ≤ k_u`), and
`V(G).ncard ≤ 2 * adjDynamicDegree G H c u` for every `u ∈ V(G)`, then `G` admits a spanning
dynamic `H`-cycle with at most one parallel-edge change. -/
theorem hamiltonianDynamicCycle_of_dirac_adjDynamic {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C) (hV : V(G).Nonempty) [Finite V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k)
    (hdirac : ∀ u ∈ V(G), V(G).ncard ≤ 2 * adjDynamicDegree G H c u) :
    ∃ (u : V) (W : DynamicWalk G u u),
      W.IsDynamicHCycle H c ∧ W.changes ≤ 1 ∧ W.IsSpanning := by
  refine hamiltonianDynamicCycle_of_ore_adjDynamic G H c hV hpart fun u hu v hv _ _ ↦ ?_
  have hu' := hdirac u hu
  have hv' := hdirac v hv
  omega

/-- **Verbatim Dynamic Dirac theorem (Corollary 12, `main.tex:350-352`)** when `H` is loopless and
complete multipartite, phrased directly in terms of `dynamicDegree G H c`. -/
theorem hamiltonianDynamicCycle_of_dirac_loopless_completeMultipartite {V E C : Type*}
    (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C)
    (hV : V(G).Nonempty) [Finite V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 2, IsCompleteKPartite (auxGraph G H c u) k)
    (hdirac : ∀ u ∈ V(G), V(G).ncard ≤ 2 * dynamicDegree G H c u) :
    ∃ (u : V) (W : DynamicWalk G u u),
      W.IsDynamicHCycle H c ∧ W.changes ≤ 1 ∧ W.IsSpanning := by
  refine hamiltonianDynamicCycle_of_ore_loopless_completeMultipartite G H hloop hcm c hV
    hpart fun u hu v hv _ _ ↦ ?_
  have hu' := hdirac u hu
  have hv' := hdirac v hv
  omega

/-- **Dynamic Dirac theorem for `3+`-partite auxiliary graphs (Corollary 13, `main.tex:355-357`)
under `IsAdjDynamicEdgeSet`**: if `G` is finite, nonempty, every `auxGraph G H c u` is complete
`k_u`-partite (`3 ≤ k_u`), and `V(G).ncard + 1 ≤ 2 * adjDynamicDegree G H c u` for every
`u ∈ V(G)`, then `G` admits a spanning `H`-cycle (`0` changes). -/
theorem hamiltonianHCycle_of_dirac_k3_adjDynamic {V E C : Type*} (G : Graph V E) [G.Loopless]
    (H : LoopedGraph C) (c : E(G) → C) (hV : V(G).Nonempty) [Finite V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 3, IsCompleteKPartite (auxGraph G H c u) k)
    (hdirac : ∀ u ∈ V(G), V(G).ncard + 1 ≤ 2 * adjDynamicDegree G H c u) :
    ∃ (u : V) (W : G.Walk u u), isHCycle W H c ∧ ∀ w ∈ V(G), w ∈ W.support := by
  obtain ⟨x₀, hx₀⟩ := hV
  obtain ⟨k₀, hk₀, hk₀_part⟩ := hpart x₀ hx₀
  refine hamiltonianHCycle_of_ore_k3_adjDynamic G H c
    (fun u hu ↦ let ⟨k, hk, hp⟩ := hpart u hu; ⟨k, by omega, hp⟩)
    ⟨x₀, hx₀, k₀, hk₀, hk₀_part⟩ fun u hu v hv _ _ ↦ ?_
  have hu' := hdirac u hu
  have hv' := hdirac v hv
  omega

/-- **Verbatim Dynamic Dirac theorem (Corollary 13, `main.tex:355-357`)** when `H` is loopless and
complete multipartite, phrased directly in terms of `dynamicDegree G H c`. -/
theorem hamiltonianHCycle_of_dirac_k3_loopless_completeMultipartite {V E C : Type*}
    (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C)
    (hV : V(G).Nonempty) [Finite V(G)]
    (hpart : ∀ u ∈ V(G), ∃ k ≥ 3, IsCompleteKPartite (auxGraph G H c u) k)
    (hdirac : ∀ u ∈ V(G), V(G).ncard + 1 ≤ 2 * dynamicDegree G H c u) :
    ∃ (u : V) (W : G.Walk u u), isHCycle W H c ∧ ∀ w ∈ V(G), w ∈ W.support := by
  obtain ⟨x₀, hx₀⟩ := hV
  obtain ⟨k₀, hk₀, hk₀_part⟩ := hpart x₀ hx₀
  refine hamiltonianHCycle_of_ore_k3_loopless_completeMultipartite G H hloop hcm c
    (fun u hu ↦ let ⟨k, hk, hp⟩ := hpart u hu; ⟨k, by omega, hp⟩)
    ⟨x₀, hx₀, k₀, hk₀, hk₀_part⟩ fun u hu v hv _ _ ↦ ?_
  have hu' := hdirac u hu
  have hv' := hdirac v hv
  omega

end DynamicDirac

end Papers.arxiv_2303_02548
