module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.NecSufConditions
public import Papers.arxiv_2309_09999.OddCycleCondition

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2309_09999.Exactness

/-!
# Right Canal Bank Decomposition (`NrCL_e^r ∪ SrCL_e^r`, `RGB2_nolineno.tex:786-790`)

Formalizes the right canal bank decomposition of Subsection 12.2 (`RGB2_nolineno.tex:786-790`)
for an extremum non-`4`-colorable MPG `EP`, any edge `e = ab` (`d₀ : G.Dart`), and any
`T_rgb ∈ RGBT0 (EP - {e}) .red` (covering both Type A `4b`/`4g` and Type B `2g2b` boundaries in
Figure 27 `fig:AtypeBtype00` up to green/blue synonyms; the switching remarks on `(1)`, `(3)`,
and `(2)` in `RGB2_nolineno.tex:791-801` continue in `RightBankSwitching.lean`):

1. **North/South Red Canal Rings (`NrCL_e`, `SrCL_e`) and Right Banks (`NrCL_e^r`, `SrCL_e^r`)**:
   - `northRedCanal`, `southRedCanal`: the distinct north (`rCL(aN)`) and south (`rCL(aS)`) red
     canal lines on `Q = EP - {e}`, with `a, b` in the same red block `C_ab` and `N, S` in
     distinct red blocks `C_N ≠ C_S`.
   - `IsRightBankDart`, `rightBankEdges` (`NrCL_e^r`, `SrCL_e^r`), `rightBankNS` (`rNS(EP;e;T)`),
     `dejaVuEdges`, `rightBankDJV` (`rDJV(EP;e;T)`), and `rightBankRest`: the exact three-part
     disjoint partition of `NrCL_e^r ∪ SrCL_e^r` (`rightBankEdges_partition`), with `e ∈ rNS`.
2. **Vertex-Degree Balance and Red Even-Cycle Decomposition (`(3)`, `(3a)–(3c)`)**:
   - Proves via `M.rot`-telescoping (`sum_rightBankDart_zmod2_eq_zero`) that every vertex has even
     degree in `rightBankRest` (`even_degree_rightBankRest`) and `rightBankRest ⊆ T_r` is
     `2`-colorable (`rightBankRest_colorable_two`), decomposing `rightBankRest` into pairwise
     edge-disjoint independent even cycles (`rightBankRest_cycle_decomposition`), each classified
     into `(3a)` mixed `NrCL_e^r`/`SrCL_e^r`, `(3b)` pure `NrCL_e^r`, or `(3c)` pure `SrCL_e^r`.

## Source correspondence

* `NrCL_e`, `SrCL_e`, `NrCL_e^r`, `SrCL_e^r` (`RGB2_nolineno.tex:786-788`): `northRedCanal`,
  `southRedCanal`, `rightBankEdges`, `north_south_redCanal_props`
* Three-part decomposition `(1)`, `(2)`, `(3)`, `(3a)–(3c)` (`RGB2_nolineno.tex:788-790`):
  `rightBankNS`, `rightBankDJV`, `rightBankRest`, `rightBankEdges_partition`,
  `rightBankRest_cycle_decomposition`
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. `NrCL_e`, `SrCL_e`, and the Three-Part Right-Bank Partition -/

section RightBankPartition

variable {V : Type*}

private lemma ep_card4 [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) : 4 ≤ Nat.card V :=
  le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)

private lemma dartEdge_eq {G : SimpleGraph V} (d : G.Dart) : dartEdge d = s(d.fst, d.snd) := by
  rcases d with ⟨⟨u, v⟩, h⟩
  exact dartEdge_mk h

/-- Every `T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) .red` avoids `.red` on all four outer quad
edges. -/
lemma outerQuadEdge_notMem_redSet_of_rgbT0 [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    {T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)}
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    (k : Fin 4) :
    outerQuadEdge (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) k ∉
      T_rgb.colorSet .red := by
  rw [mem_rgbT0_iff, outerQuadColorCount_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at hT0
  intro hmem
  exact hT0 (Finset.mem_univ k) ((T_rgb.mem_colorSet .red _).mp hmem).2

private lemma reachable_ab_and_not_reachable_NS_aux [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    {Q : PlanarMap (G.deleteEdges {s(d₀.fst, d₀.snd)})}
    (hQeq : Q = deleteEdge hEP.isMPG.2.1 M d₀
      (isVertexConnected_two_deleteEdge_of_three
        (isVertexConnected_three_of_isMPG hEP.isMPG (ep_card4 hEP)) d₀.fst d₀.snd))
    {T_rgb : RGBTiling Q (deleteEdgeOuterDart hEP.isMPG d₀)}
    (hT0 : T_rgb ∈ RGBT0 Q (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    (T_rgb.colorGraph .red).Reachable d₀.fst d₀.snd ∧
      ¬ (T_rgb.colorGraph .red).Reachable (M.facePerm d₀).snd (M.facePerm d₀.symm).snd := by
  subst hQeq
  obtain ⟨⟨_, _, _, _, h_empty⟩, _⟩ := second_fundamental_v2 hEP d₀
  have hem := empty_east_slash_implies_not_reachable_NS_and_reachable_ab hEP.isMPG (ep_card4 hEP) d₀
    ⟨h_empty .east (by decide) (by decide), h_empty .slash (by decide) (by decide)⟩
  have hnored : ∀ k : Fin 4,
      T_rgb.color (outerQuadEdge (deleteEdge hEP.isMPG.2.1 M d₀
        (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hEP.isMPG (ep_card4 hEP)) d₀.fst d₀.snd))
        (deleteEdgeOuterDart hEP.isMPG d₀) k) ≠ .red := by
    intro k hc
    rw [mem_rgbT0_iff, outerQuadColorCount_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at hT0
    exact hT0 (Finset.mem_univ k) hc
  exact ⟨hem.2 T_rgb .red hnored, hem.1 T_rgb hT0⟩

/-- For any `T_rgb ∈ RGBT0 (EP - {e}) .red`, `a = d₀.fst` and `b = d₀.snd` lie in the same red
component while `N` and `S` lie in distinct red components (`RGB2_nolineno.tex:728-731`). -/
theorem reachable_ab_and_not_reachable_NS_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    {T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)}
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    (T_rgb.colorGraph .red).Reachable d₀.fst d₀.snd ∧
      ¬ (T_rgb.colorGraph .red).Reachable (M.facePerm d₀).snd (M.facePerm d₀.symm).snd :=
  reachable_ab_and_not_reachable_NS_aux hEP d₀ (epDeleteEdge_def hEP d₀) hT0

/-- The north red canal ring `NrCL_e := rCL(aN)` of `(EP, e, T_rgb)` (`RGB2_nolineno.tex:786`). -/
noncomputable def northRedCanal [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) (T_rgb.colorSet .red) :=
  let Q := epDeleteEdge hEP d₀
  let d_out := deleteEdgeOuterDart hEP.isMPG d₀
  (canalEdgeGraph Q d_out (T_rgb.colorSet .red)).connectedComponentMk
    ⟨outerQuadEdge Q d_out 3,
      by rw [outerQuadEdge_def]; exact ((Q.facePerm ^ 3) d_out).adj,
      outerQuadEdge_notMem_redSet_of_rgbT0 hEP d₀ hT0 3⟩

/-- The south red canal ring `SrCL_e := rCL(aS)` of `(EP, e, T_rgb)` (`RGB2_nolineno.tex:786`). -/
noncomputable def southRedCanal [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) (T_rgb.colorSet .red) :=
  let Q := epDeleteEdge hEP d₀
  let d_out := deleteEdgeOuterDart hEP.isMPG d₀
  (canalEdgeGraph Q d_out (T_rgb.colorSet .red)).connectedComponentMk
    ⟨outerQuadEdge Q d_out 0,
      by rw [outerQuadEdge_def]; exact ((Q.facePerm ^ 0) d_out).adj,
      outerQuadEdge_notMem_redSet_of_rgbT0 hEP d₀ hT0 0⟩

theorem northRedCanal_memEdges_aN [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    (northRedCanal hEP d₀ T_rgb hT0).memEdges s(d₀.fst, (M.facePerm d₀).snd) := by
  let Q := epDeleteEdge hEP d₀
  let d_out := deleteEdgeOuterDart hEP.isMPG d₀
  have hquad := deleteEdge_outerQuadEdge_eq hEP.isMPG (ep_card4 hEP) d₀
  dsimp only at hquad
  rw [← epDeleteEdge_def hEP d₀] at hquad
  have h3 := hquad.2.2.2
  have h3' : s(d₀.fst, (M.facePerm d₀).snd) = outerQuadEdge Q d_out 3 :=
    Sym2.eq_swap.trans h3.symm
  refine (CanalLine.memEdges_iff _ _).mpr ⟨⟨?_, ?_⟩, ?_⟩
  · rw [h3', outerQuadEdge_def]; exact ((Q.facePerm ^ 3) d_out).adj
  · rw [h3']; exact outerQuadEdge_notMem_redSet_of_rgbT0 hEP d₀ hT0 3
  · simp only [northRedCanal, h3']; rfl

theorem southRedCanal_memEdges_aS [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    (southRedCanal hEP d₀ T_rgb hT0).memEdges s(d₀.fst, (M.facePerm d₀.symm).snd) := by
  let Q := epDeleteEdge hEP d₀
  let d_out := deleteEdgeOuterDart hEP.isMPG d₀
  have hquad := deleteEdge_outerQuadEdge_eq hEP.isMPG (ep_card4 hEP) d₀
  dsimp only at hquad
  rw [← epDeleteEdge_def hEP d₀] at hquad
  have h0 := hquad.1
  refine (CanalLine.memEdges_iff _ _).mpr ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← h0, outerQuadEdge_def]; exact ((Q.facePerm ^ 0) d_out).adj
  · rw [← h0]; exact outerQuadEdge_notMem_redSet_of_rgbT0 hEP d₀ hT0 0
  · simp only [southRedCanal, h0]

/-- Bank pairs of `NrCL_e` and `SrCL_e`: `NrCL_e` separates `C_ab` and `C_N`, `SrCL_e` separates
`C_ab` and `C_S`, both `bN ∈ NrCL_e` and `bS ∈ SrCL_e`, and `NrCL_e ≠ SrCL_e`. -/
theorem north_south_redCanal_props [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    let hQ := isSemiMPG_epDeleteEdge hEP d₀
    let hT := T_rgb.isRTiling_colorSet .red
    let Hr := edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) (T_rgb.colorSet .red)
    let C_ab := Hr.connectedComponentMk d₀.fst
    let C_N := Hr.connectedComponentMk (M.facePerm d₀).snd
    let C_S := Hr.connectedComponentMk (M.facePerm d₀.symm).snd
    Hr.connectedComponentMk d₀.snd = C_ab ∧ C_N ≠ C_S ∧ C_ab ≠ C_N ∧ C_ab ≠ C_S ∧
    (northRedCanal hEP d₀ T_rgb hT0).bankPair hQ hT = s(C_ab, C_N) ∧
    (southRedCanal hEP d₀ T_rgb hT0).bankPair hQ hT = s(C_ab, C_S) ∧
    (northRedCanal hEP d₀ T_rgb hT0).memEdges s(d₀.snd, (M.facePerm d₀).snd) ∧
    (southRedCanal hEP d₀ T_rgb hT0).memEdges s(d₀.snd, (M.facePerm d₀.symm).snd) ∧
    northRedCanal hEP d₀ T_rgb hT0 ≠ southRedCanal hEP d₀ T_rgb hT0 := by
  intro hQ hT Hr C_ab C_N C_S
  let Q := epDeleteEdge hEP d₀
  let d_out := deleteEdgeOuterDart hEP.isMPG d₀
  obtain ⟨hr_ab, hnot_NS⟩ := reachable_ab_and_not_reachable_NS_of_ep hEP d₀ hT0
  have hcg_eq : T_rgb.colorGraph .red = Hr := by
    ext u v
    rw [RGBTiling.colorGraph_adj, edgeSubgraph_adj, RGBTiling.mem_colorSet, mem_edgeSet]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hcg_eq] at hr_ab hnot_NS
  have hCab_eq : Hr.connectedComponentMk d₀.snd = C_ab :=
    ConnectedComponent.sound (show Hr.Reachable d₀.snd d₀.fst from hr_ab.symm)
  have hCNS_ne : C_N ≠ C_S := fun h ↦ hnot_NS (ConnectedComponent.exact h)
  have hbpN : (northRedCanal hEP d₀ T_rgb hT0).bankPair hQ hT = s(C_ab, C_N) :=
    CanalLine.bankPair_eq_of_memEdges hQ hT (northRedCanal_memEdges_aN hEP d₀ T_rgb hT0)
  have hbpS : (southRedCanal hEP d₀ T_rgb hT0).bankPair hQ hT = s(C_ab, C_S) :=
    CanalLine.bankPair_eq_of_memEdges hQ hT (southRedCanal_memEdges_aS hEP d₀ T_rgb hT0)
  have hCab_N : C_ab ≠ C_N := by
    have hnd := CanalLine.bankPair_not_isDiag hQ hT (northRedCanal hEP d₀ T_rgb hT0)
    rwa [hbpN, Sym2.mk_isDiag_iff] at hnd
  have hCab_S : C_ab ≠ C_S := by
    have hnd := CanalLine.bankPair_not_isDiag hQ hT (southRedCanal hEP d₀ T_rgb hT0)
    rwa [hbpS, Sym2.mk_isDiag_iff] at hnd
  have hquad := deleteEdge_outerQuadEdge_eq hEP.isMPG (ep_card4 hEP) d₀
  dsimp only at hquad
  rw [← epDeleteEdge_def hEP d₀] at hquad
  have h2 := hquad.2.2.1
  have h1 := hquad.2.1
  have hbN_mem : (northRedCanal hEP d₀ T_rgb hT0).memEdges s(d₀.snd, (M.facePerm d₀).snd) := by
    have hnon : s(d₀.snd, (M.facePerm d₀).snd) ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet ∧
        s(d₀.snd, (M.facePerm d₀).snd) ∉ T_rgb.colorSet .red :=
      ⟨by rw [← h2, outerQuadEdge_def]; exact ((Q.facePerm ^ 2) d_out).adj,
        by rw [← h2]; exact outerQuadEdge_notMem_redSet_of_rgbT0 hEP d₀ hT0 2⟩
    let LbN : CanalLine Q d_out (T_rgb.colorSet .red) :=
      (canalEdgeGraph Q d_out (T_rgb.colorSet .red)).connectedComponentMk
        ⟨s(d₀.snd, (M.facePerm d₀).snd), hnon⟩
    have hbp_bN : LbN.bankPair hQ hT = s(C_ab, C_N) := by
      have h := CanalLine.bankPair_eq_of_memEdges hQ hT
        ((CanalLine.memEdges_iff LbN _).mpr ⟨hnon, rfl⟩)
      rwa [show Hr.connectedComponentMk d₀.snd = C_ab from hCab_eq] at h
    have heq : LbN = northRedCanal hEP d₀ T_rgb hT0 :=
      CanalLine.bankPair_injective hQ hT (hbp_bN.trans hbpN.symm)
    exact (CanalLine.memEdges_iff _ _).mpr ⟨hnon, heq⟩
  have hbS_mem :
      (southRedCanal hEP d₀ T_rgb hT0).memEdges s(d₀.snd, (M.facePerm d₀.symm).snd) := by
    have h1' : s(d₀.snd, (M.facePerm d₀.symm).snd) = outerQuadEdge Q d_out 1 :=
      Sym2.eq_swap.trans h1.symm
    have hnon :
        s(d₀.snd, (M.facePerm d₀.symm).snd) ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet ∧
          s(d₀.snd, (M.facePerm d₀.symm).snd) ∉ T_rgb.colorSet .red :=
      ⟨by rw [h1', outerQuadEdge_def]; exact ((Q.facePerm ^ 1) d_out).adj,
        by rw [h1']; exact outerQuadEdge_notMem_redSet_of_rgbT0 hEP d₀ hT0 1⟩
    let LbS : CanalLine Q d_out (T_rgb.colorSet .red) :=
      (canalEdgeGraph Q d_out (T_rgb.colorSet .red)).connectedComponentMk
        ⟨s(d₀.snd, (M.facePerm d₀.symm).snd), hnon⟩
    have hbp_bS : LbS.bankPair hQ hT = s(C_ab, C_S) := by
      have h := CanalLine.bankPair_eq_of_memEdges hQ hT
        ((CanalLine.memEdges_iff LbS _).mpr ⟨hnon, rfl⟩)
      rwa [show Hr.connectedComponentMk d₀.snd = C_ab from hCab_eq] at h
    have heq : LbS = southRedCanal hEP d₀ T_rgb hT0 :=
      CanalLine.bankPair_injective hQ hT (hbp_bS.trans hbpS.symm)
    exact (CanalLine.memEdges_iff _ _).mpr ⟨hnon, heq⟩
  have hne : northRedCanal hEP d₀ T_rgb hT0 ≠ southRedCanal hEP d₀ T_rgb hT0 := by
    intro h
    have hbp_eq := congrArg (fun L ↦ L.bankPair hQ hT) h
    rw [hbpN, hbpS] at hbp_eq
    rcases Sym2.eq_iff.mp hbp_eq with ⟨_, hNS⟩ | ⟨_, hNC⟩
    · exact hCNS_ne hNS
    · exact hCab_N hNC.symm
  exact ⟨hCab_eq, hCNS_ne, hCab_N, hCab_S, hbpN, hbpS, hbN_mem, hbS_mem, hne⟩

/-- Dart-level criterion for lying on the right canal bank (the `{a, b}` red-component `C_ab`
side) of a canal line `L` of `T_rgb.colorSet .red` in `EP = M`: `d` is red in
`insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red)`, `d.fst` belongs to `C_ab`, and the face of
`d` in `M` enters `L` via `M.facePerm d`. -/
def IsRightBankDart [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red))
    (d : G.Dart) : Prop :=
  let Hr := edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) (T_rgb.colorSet .red)
  s(d.fst, d.snd) ∈ insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red) ∧
    Hr.connectedComponentMk d.fst = Hr.connectedComponentMk d₀.fst ∧
    L.memEdges (dartEdge (M.facePerm d))

theorem isRightBankDart_iff [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red))
    (d : G.Dart) :
    IsRightBankDart hEP d₀ T_rgb L d ↔
      s(d.fst, d.snd) ∈ insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red) ∧
        (edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)})
          (T_rgb.colorSet .red)).connectedComponentMk d.fst =
          (edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)})
            (T_rgb.colorSet .red)).connectedComponentMk d₀.fst ∧
        L.memEdges (dartEdge (M.facePerm d)) := by rfl

/-- The **right canal bank** edge set `L^r` (`NrCL_e^r` or `SrCL_e^r`): red edges in `EP` having
at least one side bordering `L` on the `C_ab` right bank. -/
def rightBankEdges [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red)) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ d : G.Dart, s(d.fst, d.snd) = e ∧ IsRightBankDart hEP d₀ T_rgb L d}

/-- **Déjà-vu edges** of a right canal bank `L^r` (`RGB2_nolineno.tex:786, 789`): red edges in `EP`
whose **both** incident darts `d` and `d.symm` border `L` on the right bank (`C_ab` side). -/
def dejaVuEdges [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red)) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ d : G.Dart, s(d.fst, d.snd) = e ∧
    IsRightBankDart hEP d₀ T_rgb L d ∧ IsRightBankDart hEP d₀ T_rgb L d.symm}

/-- Shared right-bank intersection `rNS(EP; e; T) := NrCL_e^r ∩ SrCL_e^r`
(`RGB2_nolineno.tex:788`). -/
noncomputable def rightBankNS [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    Set (Sym2 V) :=
  rightBankEdges hEP d₀ T_rgb (northRedCanal hEP d₀ T_rgb hT0) ∩
    rightBankEdges hEP d₀ T_rgb (southRedCanal hEP d₀ T_rgb hT0)

/-- Combined right-bank déjà-vu set `rDJV(EP; e; T)` (`RGB2_nolineno.tex:789`). -/
noncomputable def rightBankDJV [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    Set (Sym2 V) :=
  dejaVuEdges hEP d₀ T_rgb (northRedCanal hEP d₀ T_rgb hT0) ∪
    dejaVuEdges hEP d₀ T_rgb (southRedCanal hEP d₀ T_rgb hT0)

/-- Residual edges `(NrCL_e^r ∪ SrCL_e^r) \ (rNS ∪ rDJV)` of part `(3)`
(`RGB2_nolineno.tex:789`). -/
noncomputable def rightBankRest [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    Set (Sym2 V) :=
  (rightBankEdges hEP d₀ T_rgb (northRedCanal hEP d₀ T_rgb hT0) ∪
    rightBankEdges hEP d₀ T_rgb (southRedCanal hEP d₀ T_rgb hT0)) \
    (rightBankNS hEP d₀ T_rgb hT0 ∪ rightBankDJV hEP d₀ T_rgb hT0)

/-- `NrCL_e^r`-edges belonging to `rightBankRest`. -/
noncomputable def rightBankRestN [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    Set (Sym2 V) :=
  rightBankRest hEP d₀ T_rgb hT0 ∩
    rightBankEdges hEP d₀ T_rgb (northRedCanal hEP d₀ T_rgb hT0)

/-- `SrCL_e^r`-edges belonging to `rightBankRest`. -/
noncomputable def rightBankRestS [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    Set (Sym2 V) :=
  rightBankRest hEP d₀ T_rgb hT0 ∩
    rightBankEdges hEP d₀ T_rgb (southRedCanal hEP d₀ T_rgb hT0)

theorem mem_rightBankEdges_iff [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red)) (e : Sym2 V) :
    e ∈ rightBankEdges hEP d₀ T_rgb L ↔
      ∃ d : G.Dart, s(d.fst, d.snd) = e ∧ IsRightBankDart hEP d₀ T_rgb L d := by rfl

theorem mem_dejaVuEdges_iff [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red)) (e : Sym2 V) :
    e ∈ dejaVuEdges hEP d₀ T_rgb L ↔
      ∃ d : G.Dart, s(d.fst, d.snd) = e ∧
        IsRightBankDart hEP d₀ T_rgb L d ∧ IsRightBankDart hEP d₀ T_rgb L d.symm := by rfl

theorem mem_rightBankNS_iff [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    (e : Sym2 V) :
    e ∈ rightBankNS hEP d₀ T_rgb hT0 ↔
      e ∈ rightBankEdges hEP d₀ T_rgb (northRedCanal hEP d₀ T_rgb hT0) ∧
        e ∈ rightBankEdges hEP d₀ T_rgb (southRedCanal hEP d₀ T_rgb hT0) := by rfl

theorem mem_rightBankDJV_iff [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    (e : Sym2 V) :
    e ∈ rightBankDJV hEP d₀ T_rgb hT0 ↔
      e ∈ dejaVuEdges hEP d₀ T_rgb (northRedCanal hEP d₀ T_rgb hT0) ∨
        e ∈ dejaVuEdges hEP d₀ T_rgb (southRedCanal hEP d₀ T_rgb hT0) := by rfl

private lemma dart_pair_of_sym2_eq {G : SimpleGraph V} {d d₁ : G.Dart}
    (h : s(d₁.fst, d₁.snd) = s(d.fst, d.snd)) : d₁ = d ∨ d₁ = d.symm := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Dart.ext _ _ (Prod.ext h1 h2))
  · exact Or.inr (Dart.ext _ _ (Prod.ext h1 h2))

theorem dejaVuEdges_subset_rightBankEdges [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red)) :
    dejaVuEdges hEP d₀ T_rgb L ⊆ rightBankEdges hEP d₀ T_rgb L := by
  rintro e ⟨d, hd, h1, _⟩
  exact ⟨d, hd, h1⟩

/-- The deleted edge `e = s(a, b)` lies in `rNS(EP; e; T)` (`RGB2_nolineno.tex:789`). -/
theorem mem_rightBankNS_d₀ [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    s(d₀.fst, d₀.snd) ∈ rightBankNS hEP d₀ T_rgb hT0 := by
  obtain ⟨hCab_eq, _, _, _, _, _, hbN_mem, _, _⟩ := north_south_redCanal_props hEP d₀ T_rgb hT0
  have haS_mem := southRedCanal_memEdges_aS hEP d₀ T_rgb hT0
  refine ⟨⟨d₀, rfl, Set.mem_insert _ _, rfl, ?_⟩, ⟨d₀.symm, Sym2.eq_swap, ?_, ?_, ?_⟩⟩
  · rwa [dartEdge_eq, M.facePerm_fst]
  · rw [show s(d₀.symm.fst, d₀.symm.snd) = s(d₀.fst, d₀.snd) from Sym2.eq_swap]
    exact Set.mem_insert _ _
  · exact hCab_eq
  · rwa [dartEdge_eq, M.facePerm_fst]

/-- On the same dart `d`, `NrCL_e` and `SrCL_e` are mutually exclusive on the right bank. -/
theorem isRightBankDart_nr_sr_exclusive [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    {d : G.Dart} :
    ¬ (IsRightBankDart hEP d₀ T_rgb (northRedCanal hEP d₀ T_rgb hT0) d ∧
        IsRightBankDart hEP d₀ T_rgb (southRedCanal hEP d₀ T_rgb hT0) d) := by
  rintro ⟨⟨_, _, hN⟩, ⟨_, _, hS⟩⟩
  exact (north_south_redCanal_props hEP d₀ T_rgb hT0).2.2.2.2.2.2.2.2
    (CanalLine.eq_of_memEdges hN hS)

/-- `rNS(EP; e; T)` and `rDJV(EP; e; T)` are disjoint, and `NrCL_e^r ∪ SrCL_e^r` is the exact
pairwise-disjoint union of `rNS`, `rDJV`, `rightBankRestN`, and `rightBankRestS`, with
`rightBankRest ⊆ T_rgb.colorSet .red` (`RGB2_nolineno.tex:788-790`). -/
theorem rightBankEdges_partition [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    Disjoint (rightBankNS hEP d₀ T_rgb hT0) (rightBankDJV hEP d₀ T_rgb hT0) ∧
    Disjoint (rightBankNS hEP d₀ T_rgb hT0) (rightBankRest hEP d₀ T_rgb hT0) ∧
    Disjoint (rightBankDJV hEP d₀ T_rgb hT0) (rightBankRest hEP d₀ T_rgb hT0) ∧
    Disjoint (rightBankRestN hEP d₀ T_rgb hT0) (rightBankRestS hEP d₀ T_rgb hT0) ∧
    rightBankEdges hEP d₀ T_rgb (northRedCanal hEP d₀ T_rgb hT0) ∪
      rightBankEdges hEP d₀ T_rgb (southRedCanal hEP d₀ T_rgb hT0) =
      rightBankNS hEP d₀ T_rgb hT0 ∪ rightBankDJV hEP d₀ T_rgb hT0 ∪
        rightBankRest hEP d₀ T_rgb hT0 ∧
    rightBankRest hEP d₀ T_rgb hT0 =
      rightBankRestN hEP d₀ T_rgb hT0 ∪ rightBankRestS hEP d₀ T_rgb hT0 ∧
    rightBankRest hEP d₀ T_rgb hT0 ⊆ T_rgb.colorSet .red := by
  have hNS_DJV : Disjoint (rightBankNS hEP d₀ T_rgb hT0) (rightBankDJV hEP d₀ T_rgb hT0) := by
    rw [Set.disjoint_iff]
    rintro e ⟨⟨⟨dN, hdN, hrN⟩, ⟨dS, hdS, hrS⟩⟩, hdjv⟩
    rcases hdjv with ⟨d₁, hd₁, h1, h1s⟩ | ⟨d₁, hd₁, h1, h1s⟩
    · rcases dart_pair_of_sym2_eq (hdS.trans hd₁.symm) with rfl | rfl
      · exact isRightBankDart_nr_sr_exclusive hEP d₀ T_rgb hT0 ⟨h1, hrS⟩
      · exact isRightBankDart_nr_sr_exclusive hEP d₀ T_rgb hT0 ⟨h1s, hrS⟩
    · rcases dart_pair_of_sym2_eq (hdN.trans hd₁.symm) with rfl | rfl
      · exact isRightBankDart_nr_sr_exclusive hEP d₀ T_rgb hT0 ⟨hrN, h1⟩
      · exact isRightBankDart_nr_sr_exclusive hEP d₀ T_rgb hT0 ⟨hrN, h1s⟩
  have hsub_u : rightBankNS hEP d₀ T_rgb hT0 ∪ rightBankDJV hEP d₀ T_rgb hT0 ⊆
      rightBankEdges hEP d₀ T_rgb (northRedCanal hEP d₀ T_rgb hT0) ∪
        rightBankEdges hEP d₀ T_rgb (southRedCanal hEP d₀ T_rgb hT0) := by
    rintro e (⟨hN, _⟩ | (h | h))
    · exact Or.inl hN
    · exact Or.inl (dejaVuEdges_subset_rightBankEdges hEP d₀ T_rgb _ h)
    · exact Or.inr (dejaVuEdges_subset_rightBankEdges hEP d₀ T_rgb _ h)
  have hdisj_NR_SR :
      Disjoint (rightBankRestN hEP d₀ T_rgb hT0) (rightBankRestS hEP d₀ T_rgb hT0) :=
    Set.disjoint_iff.mpr fun e ⟨⟨heR, heN⟩, ⟨_, heS⟩⟩ ↦ heR.2 (Or.inl ⟨heN, heS⟩)
  have hrest_eq : rightBankRest hEP d₀ T_rgb hT0 =
      rightBankRestN hEP d₀ T_rgb hT0 ∪ rightBankRestS hEP d₀ T_rgb hT0 := by
    ext e; refine ⟨fun h ↦ h.1.elim (fun hN ↦ Or.inl ⟨h, hN⟩) (fun hS ↦ Or.inr ⟨h, hS⟩), ?_⟩
    rintro (h | h) <;> exact h.1
  have hrest_sub : rightBankRest hEP d₀ T_rgb hT0 ⊆ T_rgb.colorSet .red := by
    rintro e ⟨heU, hnot⟩
    have hnot_ns : e ∉ rightBankNS hEP d₀ T_rgb hT0 := fun h ↦ hnot (Or.inl h)
    have hmem_ep : e ∈ insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red) := by
      rcases heU with ⟨d, hd, hrb⟩ | ⟨d, hd, hrb⟩ <;> exact hd ▸ hrb.1
    refine (Set.mem_insert_iff.mp hmem_ep).resolve_left fun heq ↦ ?_
    exact hnot_ns (heq ▸ mem_rightBankNS_d₀ hEP d₀ T_rgb hT0)
  refine ⟨hNS_DJV, Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2.2 (Or.inl h1),
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2.2 (Or.inr h1), hdisj_NR_SR, ?_, hrest_eq, hrest_sub⟩
  rw [rightBankRest, Set.union_sdiff_cancel hsub_u]

end RightBankPartition

/-! ### 2. Vertex-Degree Balance and Red Even-Cycle Decomposition (`(3)`, `(3a)–(3c)`) -/

section RightBankCycles

variable {V : Type*}

private lemma inner_triangle_canal_iff_aux [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    {Q : PlanarMap (G.deleteEdges {s(d₀.fst, d₀.snd)})}
    (hQeq : Q = deleteEdge hEP.isMPG.2.1 M d₀
      (isVertexConnected_two_deleteEdge_of_three
        (isVertexConnected_three_of_isMPG hEP.isMPG (ep_card4 hEP)) d₀.fst d₀.snd))
    (T_rgb : RGBTiling Q (deleteEdgeOuterDart hEP.isMPG d₀))
    (L : CanalLine Q (deleteEdgeOuterDart hEP.isMPG d₀) (T_rgb.colorSet .red))
    {x y : G.Dart} (hx_not : dartEdge x ∉ insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red))
    (hy_not : dartEdge y ∉ insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red))
    (hsf : M.SameFace x y) (hnot_d0 : ¬ M.SameFace x d₀) (hnot_d0s : ¬ M.SameFace x d₀.symm) :
    L.memEdges (dartEdge x) ↔ L.memEdges (dartEdge y) := by
  subst hQeq
  classical
  let Q' := deleteEdge hEP.isMPG.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
    (isVertexConnected_three_of_isMPG hEP.isMPG (ep_card4 hEP)) d₀.fst d₀.snd)
  let d_out := deleteEdgeOuterDart hEP.isMPG d₀
  have hQ := (isSemiMPG_deleteEdge hEP.isMPG (ep_card4 hEP) d₀).1
  have hx_ne : x ≠ d₀ ∧ x ≠ d₀.symm :=
    ⟨fun h ↦ hnot_d0 (h ▸ M.sameFace_refl d₀), fun h ↦ hnot_d0s (h ▸ M.sameFace_refl d₀.symm)⟩
  let xQ := dartLiftDeleteEdge d₀ x hx_ne.1 hx_ne.2
  have hxQ_inc : dartInclDeleteEdge d₀ xQ = x :=
    dartInclDeleteEdge_dartLiftDeleteEdge d₀ x hx_ne.1 hx_ne.2
  have hnot_out :
      ¬ (deleteEdge hEP.isMPG.2.1 M d₀
        (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hEP.isMPG (ep_card4 hEP)) d₀.fst d₀.snd)).SameFace
        xQ d_out := by
    obtain ⟨hi0, hi1, hi2, hi3⟩ := deleteEdge_step0 hEP.isMPG (ep_card4 hEP) d₀
    intro hsfQ
    obtain ⟨k, hk⟩ := (sameFace_iff_exists_outerQuad hQ xQ).mp hsfQ
    have hinc : dartInclDeleteEdge d₀ (((deleteEdge hEP.isMPG.2.1 M d₀
        (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hEP.isMPG (ep_card4 hEP))
            d₀.fst d₀.snd)).facePerm ^ k.1) d_out) = x := by
      rw [hk, hxQ_inc]
    fin_cases k
    · simp only [pow_zero, Perm.one_apply] at hinc; rw [hi0] at hinc
      exact hnot_d0s (hinc ▸ M.sameFace_symm ⟨1, by rw [zpow_one]⟩)
    · simp only [pow_one] at hinc; rw [hi1] at hinc
      exact hnot_d0s (hinc ▸ M.sameFace_symm ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast]⟩)
    · change dartInclDeleteEdge d₀ (((deleteEdge _ M d₀ _).facePerm ^ 2) d_out) = x at hinc
      rw [hi2] at hinc
      exact hnot_d0 (hinc ▸ M.sameFace_symm ⟨1, by rw [zpow_one]⟩)
    · change dartInclDeleteEdge d₀ (((deleteEdge _ M d₀ _).facePerm ^ 3) d_out) = x at hinc
      rw [hi3] at hinc
      exact hnot_d0 (hinc ▸ M.sameFace_symm ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast]⟩)
  have hpow_inner : ∀ k : ℕ, dartInclDeleteEdge d₀
      (((deleteEdge hEP.isMPG.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
        (isVertexConnected_three_of_isMPG hEP.isMPG (ep_card4 hEP)) d₀.fst d₀.snd)).facePerm ^ k)
          xQ) = (M.facePerm ^ k) x := by
    intro k
    induction k with
    | zero => rw [pow_zero, Perm.one_apply, pow_zero, Perm.one_apply, hxQ_inc]
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, dartInclDeleteEdge_deleteEdge_facePerm_of_ne]
      · rw [ih, ← Perm.mul_apply, ← pow_succ']
      · rw [ih, ← Perm.mul_apply, ← pow_succ']
        exact fun h ↦ hnot_d0 ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, h]⟩
      · rw [ih, ← Perm.mul_apply, ← pow_succ']
        exact fun h ↦ hnot_d0s ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, h]⟩
  have hdart_inc : ∀ z : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Dart,
      dartEdge (dartInclDeleteEdge d₀ z) = dartEdge z := fun z ↦ by
    simp only [dartEdge_eq, dartInclDeleteEdge_fst, dartInclDeleteEdge_snd]
  have he0 : dartEdge xQ = dartEdge x := by rw [← hdart_inc, hxQ_inc]
  have he1 : dartEdge (Q'.facePerm xQ) = dartEdge (M.facePerm x) := by
    rw [← hdart_inc, ← pow_one Q'.facePerm, hpow_inner 1, pow_one]
  have he2 : dartEdge ((Q'.facePerm ^ 2) xQ) = dartEdge ((M.facePerm ^ 2) x) := by
    rw [← hdart_inc, hpow_inner 2]
  have hT := T_rgb.isRTiling_colorSet .red
  have hsum := L.inner_faceSum_zmod2_eq_zero hQ hT hnot_out
  dsimp only at hsum
  change (if L.memEdges (dartEdge xQ) then (1 : ZMod 2) else 0) +
    (if L.memEdges (dartEdge (Q'.facePerm xQ)) then 1 else 0) +
    (if L.memEdges (dartEdge ((Q'.facePerm ^ 2) xQ)) then 1 else 0) = 0 at hsum
  rw [he0, he1, he2] at hsum
  have hx_nT : dartEdge x ∉ T_rgb.colorSet .red := fun h ↦ hx_not (Set.mem_insert_of_mem _ h)
  have hy_nT : dartEdge y ∉ T_rgb.colorSet .red := fun h ↦ hy_not (Set.mem_insert_of_mem _ h)
  have hnot_mem_of_T : ∀ {e : Sym2 V}, e ∈ T_rgb.colorSet .red → ¬ L.memEdges e :=
    fun he hm ↦ CanalLine.notMem_of_memEdges hm he
  rcases (sameFace_iff_exists_lt_minimalPeriod M x y).mp hsf with ⟨m, hm, rfl⟩
  rw [hEP.isMPG.2.2 x] at hm
  rcases hT.inner_unique xQ hnot_out with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have h0' : dartEdge x ∈ T_rgb.colorSet .red := by
      rw [← he0, dartEdge_eq]; exact h0
    exact (hx_nT h0').elim
  · have h1' : dartEdge (M.facePerm x) ∈ T_rgb.colorSet .red := by
      rw [← he1, dartEdge_eq]; exact h1
    have hn1 : ¬ L.memEdges (dartEdge (M.facePerm x)) := hnot_mem_of_T h1'
    rcases m with _ | _ | m
    · rw [pow_zero, Perm.one_apply]
    · rw [pow_one] at hy_nT; exact (hy_nT h1').elim
    · have hm2 : m = 0 := by omega
      subst hm2
      simp only [hn1, ↓reduceIte, add_zero] at hsum
      by_cases hLx : L.memEdges (dartEdge x) <;>
        by_cases hL2 : L.memEdges (dartEdge ((M.facePerm ^ 2) x)) <;>
        simp_all
  · have h2' : dartEdge ((M.facePerm ^ 2) x) ∈ T_rgb.colorSet .red := by
      rw [← he2, dartEdge_eq]; exact h2
    have hn2 : ¬ L.memEdges (dartEdge ((M.facePerm ^ 2) x)) := hnot_mem_of_T h2'
    rcases m with _ | _ | m
    · rw [pow_zero, Perm.one_apply]
    · rw [pow_one]
      simp only [hn2, ↓reduceIte, add_zero] at hsum
      by_cases hLx : L.memEdges (dartEdge x) <;>
        by_cases hL1 : L.memEdges (dartEdge (M.facePerm x)) <;>
        simp_all
    · have hm2 : m = 0 := by omega
      subst hm2
      exact (hy_nT h2').elim

private lemma inner_triangle_canal_iff [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)
      (T_rgb.colorSet .red))
    {x y : G.Dart} (hx_not : dartEdge x ∉ insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red))
    (hy_not : dartEdge y ∉ insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red))
    (hsf : M.SameFace x y) (hnot_d0 : ¬ M.SameFace x d₀) (hnot_d0s : ¬ M.SameFace x d₀.symm) :
    L.memEdges (dartEdge x) ↔ L.memEdges (dartEdge y) :=
  inner_triangle_canal_iff_aux hEP d₀ (epDeleteEdge_def hEP d₀) T_rgb L hx_not hy_not hsf
    hnot_d0 hnot_d0s

private lemma mpgRTiling_insert_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    {Q : PlanarMap (G.deleteEdges {s(d₀.fst, d₀.snd)})}
    (hQeq : Q = deleteEdge hEP.isMPG.2.1 M d₀
      (isVertexConnected_two_deleteEdge_of_three
        (isVertexConnected_three_of_isMPG hEP.isMPG (ep_card4 hEP)) d₀.fst d₀.snd))
    {T_rgb : RGBTiling Q (deleteEdgeOuterDart hEP.isMPG d₀)}
    (hT0 : T_rgb ∈ RGBT0 Q (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    IsMPGRTiling M (insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red)) := by
  subst hQeq
  refine mpgRTiling_insert_deleteEdge hEP.isMPG (ep_card4 hEP) d₀
    (T_rgb.isRTiling_colorSet .red) fun k hmem ↦ ?_
  rw [mem_rgbT0_iff, outerQuadColorCount_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at hT0
  exact hT0 (Finset.mem_univ k) ((T_rgb.mem_colorSet .red _).mp hmem).2

private lemma red_in_face_iff_eq_d0 [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    {T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀)}
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    let T_r_EP := insert s(d₀.fst, d₀.snd) (T_rgb.colorSet .red)
    (∀ d : G.Dart, M.SameFace d d₀ → s(d.fst, d.snd) ∈ T_r_EP → d = d₀) ∧
    (∀ d : G.Dart, M.SameFace d d₀.symm → s(d.fst, d.snd) ∈ T_r_EP → d = d₀.symm) := by
  intro T_r_EP
  have hT_mpg : IsMPGRTiling M T_r_EP :=
    mpgRTiling_insert_ep hEP d₀ (epDeleteEdge_def hEP d₀) hT0
  have ht_d0 : s((M.facePerm d₀).fst, (M.facePerm d₀).snd) ∉ T_r_EP ∧
      s(((M.facePerm ^ 2) d₀).fst, ((M.facePerm ^ 2) d₀).snd) ∉ T_r_EP := by
    rcases hT_mpg.2 d₀ with ⟨_, h1, h2⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
    · exact ⟨h1, h2⟩
    · exact absurd (Set.mem_insert s(d₀.fst, d₀.snd) _) h0
    · exact absurd (Set.mem_insert s(d₀.fst, d₀.snd) _) h0
  have ht_d0s : s((M.facePerm d₀.symm).fst, (M.facePerm d₀.symm).snd) ∉ T_r_EP ∧
      s(((M.facePerm ^ 2) d₀.symm).fst, ((M.facePerm ^ 2) d₀.symm).snd) ∉ T_r_EP := by
    have hmem : s(d₀.symm.fst, d₀.symm.snd) ∈ T_r_EP := by
      rw [show s(d₀.symm.fst, d₀.symm.snd) = s(d₀.fst, d₀.snd) from Sym2.eq_swap]
      exact Set.mem_insert _ _
    rcases hT_mpg.2 d₀.symm with ⟨_, h1, h2⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
    · exact ⟨h1, h2⟩
    · exact absurd hmem h0
    · exact absurd hmem h0
  constructor
  · intro d hsf hmem
    obtain ⟨k, hk, rfl⟩ := (sameFace_iff_exists_lt_minimalPeriod M d₀ d).mp hsf.symm
    rw [hEP.isMPG.2.2 d₀] at hk
    rcases k with _ | _ | k
    · rfl
    · exact absurd hmem (by rw [pow_one]; exact ht_d0.1)
    · have hk2 : k = 0 := by omega
      subst hk2; exact absurd hmem ht_d0.2
  · intro d hsf hmem
    obtain ⟨k, hk, rfl⟩ := (sameFace_iff_exists_lt_minimalPeriod M d₀.symm d).mp hsf.symm
    rw [hEP.isMPG.2.2 d₀.symm] at hk
    rcases k with _ | _ | k
    · rfl
    · exact absurd hmem (by rw [pow_one]; exact ht_d0s.1)
    · have hk2 : k = 0 := by omega
      subst hk2; exact absurd hmem ht_d0s.2

/-- Around every vertex `v : V` and any canal line `L`, the number of right-bank darts leaving or
entering `v` (counting non-déjà-vu edges once and déjà-vu edges twice) is even (`0` in `ZMod 2`). -/
theorem sum_rightBankDart_zmod2_eq_zero [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red)
    (L : CanalLine (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) (T_rgb.colorSet .red))
    (v : V) :
    let _ := Fintype.ofFinite V
    let _ : Finite G.Dart := M.finite_dart
    let _ : Fintype G.Dart := Fintype.ofFinite _
    ∀ _ : DecidableEq V,
    (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v),
      let _ := Classical.propDecidable
      ((if IsRightBankDart hEP d₀ T_rgb L d then (1 : ZMod 2) else 0) +
       (if IsRightBankDart hEP d₀ T_rgb L d.symm then 1 else 0))) = 0 := by
  dsimp only
  intro _
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite _
  let T_r := T_rgb.colorSet .red
  let T_r_EP := insert s(d₀.fst, d₀.snd) T_r
  let Hr := edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) T_r
  let C_ab := Hr.connectedComponentMk d₀.fst
  obtain ⟨hCab_eq, _, hCab_N, hCab_S, _, _, hbN_mem, hbS_mem, _⟩ :=
    north_south_redCanal_props hEP d₀ T_rgb hT0
  have haN_mem := northRedCanal_memEdges_aN hEP d₀ T_rgb hT0
  have haS_mem := southRedCanal_memEdges_aS hEP d₀ T_rgb hT0
  have hT_mpg : IsMPGRTiling M T_r_EP :=
    mpgRTiling_insert_ep hEP d₀ (epDeleteEdge_def hEP d₀) hT0
  have hred_reach : ∀ {d : G.Dart}, s(d.fst, d.snd) ∈ T_r_EP →
      Hr.connectedComponentMk d.fst = Hr.connectedComponentMk d.snd := by
    intro d hd
    rcases Set.mem_insert_iff.mp hd with heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hCab_eq]
      · rw [h1, h2, hCab_eq]
    · have hadj : Hr.Adj d.fst d.snd :=
        edgeSubgraph_adj.mpr ⟨deleteEdge_adj_of_ne d₀ d.adj (fun heq ↦ by
          have := (T_rgb.isRTiling_colorSet .red).subset_edgeSet hmem
          rw [heq, mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff] at this
          exact this.2 rfl), hmem⟩
      exact ConnectedComponent.sound hadj.reachable
  by_cases hv : Hr.connectedComponentMk v = C_ab
  · let η : G.Dart → ZMod 2 := fun x ↦
      if s(x.fst, x.snd) ∉ T_r_EP ∧ L.memEdges (dartEdge x) then 1 else 0
    have htele : ∀ x : G.Dart, x.fst = v →
        η (M.rot x) + η x =
          (if IsRightBankDart hEP d₀ T_rgb L x.symm then (1 : ZMod 2) else 0) +
          (if IsRightBankDart hEP d₀ T_rgb L (M.rot x) then 1 else 0) := by
      intro x hx_v
      let t := x.symm
      have htx : M.facePerm t = M.rot x := by rw [M.facePerm_apply]; rfl
      have hs_t : s(t.fst, t.snd) = s(x.fst, x.snd) := Sym2.eq_swap
      have h_L_aN : L.memEdges s(d₀.fst, (M.facePerm d₀).snd) ↔
          L.memEdges s(d₀.snd, (M.facePerm d₀).snd) :=
        ⟨fun h ↦ (CanalLine.eq_of_memEdges h haN_mem) ▸ hbN_mem,
         fun h ↦ (CanalLine.eq_of_memEdges h hbN_mem) ▸ haN_mem⟩
      have h_L_aS : L.memEdges s(d₀.fst, (M.facePerm d₀.symm).snd) ↔
          L.memEdges s(d₀.snd, (M.facePerm d₀.symm).snd) :=
        ⟨fun h ↦ (CanalLine.eq_of_memEdges h haS_mem) ▸ hbS_mem,
         fun h ↦ (CanalLine.eq_of_memEdges h hbS_mem) ▸ haS_mem⟩
      rcases hT_mpg.2 t with ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩
      · have hx_in : s(x.fst, x.snd) ∈ T_r_EP := hs_t ▸ ht0
        have hrot_out : s((M.rot x).fst, (M.rot x).snd) ∉ T_r_EP := htx ▸ ht1
        have htsnd : t.snd = v := hx_v
        have ht_Cab : Hr.connectedComponentMk x.symm.fst = C_ab :=
          (hred_reach ht0).trans (by dsimp only [Hr, C_ab, t]; rw [htsnd, hv])
        have hrb_t : IsRightBankDart hEP d₀ T_rgb L x.symm ↔ L.memEdges (dartEdge (M.rot x)) := by
          dsimp only [T_r_EP, T_r, Hr, C_ab] at hx_in ht_Cab
          rw [isRightBankDart_iff]
          simp only [show s(x.symm.fst, x.symm.snd) = s(x.fst, x.snd) from Sym2.eq_swap,
            hx_in, ht_Cab, show M.facePerm x.symm = M.rot x from htx, true_and]
        have hrb_rot : ¬ IsRightBankDart hEP d₀ T_rgb L (M.rot x) := fun h ↦ hrot_out h.1
        dsimp only [η]
        simp only [T_r_EP, T_r, hx_in, hrot_out, not_true_eq_false, false_and,
          not_false_eq_true, true_and, ↓reduceIte, add_zero, hrb_rot]
        by_cases hL : L.memEdges (dartEdge (M.rot x))
        · simp only [hrb_t.mpr hL, hL, ↓reduceIte]
        · simp only [mt hrb_t.mp hL, hL, ↓reduceIte]
      · have hx_out : s(x.fst, x.snd) ∉ T_r_EP := fun h ↦ ht0 (hs_t ▸ h)
        have hrot_in : s((M.rot x).fst, (M.rot x).snd) ∈ T_r_EP := htx ▸ ht1
        have ht2_out : dartEdge ((M.facePerm ^ 2) t) ∉ T_r_EP := by
          rw [dartEdge_eq]; exact ht2
        have hrot_Cab : Hr.connectedComponentMk (M.rot x).fst = C_ab := by
          rw [M.rot_fst, hx_v, hv]
        have hiff_L : L.memEdges (dartEdge (M.facePerm (M.rot x))) ↔ L.memEdges (dartEdge x) := by
          have hfp_rot : M.facePerm (M.rot x) = (M.facePerm ^ 2) t := by
            rw [← htx, pow_two, Perm.mul_apply]
          rw [hfp_rot]
          have hd_x : dartEdge x = dartEdge t := (dartEdge_symm x).symm
          rw [hd_x]
          by_cases heq0 : M.rot x = d₀
          · have hx_eq : t = (M.facePerm ^ 2) d₀ := by
              have h3 : (M.facePerm ^ 3) d₀ = d₀ := by
                have hp := facePerm_pow_minimalPeriod M d₀; rwa [hEP.isMPG.2.2 d₀] at hp
              have h' : M.facePerm t = M.facePerm ((M.facePerm ^ 2) d₀) := by
                rw [← Perm.mul_apply, ← pow_succ', h3, htx, heq0]
              exact M.facePerm.injective h'
            have hf2_t : (M.facePerm ^ 2) t = M.facePerm d₀ := by
              rw [← hfp_rot, heq0]
            rw [hf2_t, hx_eq]
            have h1 : dartEdge (M.facePerm d₀) = s(d₀.snd, (M.facePerm d₀).snd) := by
              rw [dartEdge_eq, M.facePerm_fst]
            have h2 : dartEdge ((M.facePerm ^ 2) d₀) = s(d₀.fst, (M.facePerm d₀).snd) := by
              rw [dartEdge_eq, pow_two, Perm.mul_apply, M.facePerm_fst]
              have h3 : (M.facePerm ^ 3) d₀ = d₀ := by
                have hp := facePerm_pow_minimalPeriod M d₀; rwa [hEP.isMPG.2.2 d₀] at hp
              have h'' : M.facePerm (M.facePerm (M.facePerm d₀)) = d₀ := by
                simpa only [pow_succ', pow_zero, Perm.one_apply, Perm.mul_apply] using h3
              have hlast : (M.facePerm (M.facePerm d₀)).snd = d₀.fst := by
                rw [← M.facePerm_fst, h'']
              rw [hlast, Sym2.eq_swap]
            rw [h1, h2, h_L_aN]
          · by_cases heq0s : M.rot x = d₀.symm
            · have hx_eq : t = (M.facePerm ^ 2) d₀.symm := by
                have h3 : (M.facePerm ^ 3) d₀.symm = d₀.symm := by
                  have hp := facePerm_pow_minimalPeriod M d₀.symm; rwa [hEP.isMPG.2.2 d₀.symm] at hp
                have h' : M.facePerm t = M.facePerm ((M.facePerm ^ 2) d₀.symm) := by
                  rw [← Perm.mul_apply, ← pow_succ', h3, htx, heq0s]
                exact M.facePerm.injective h'
              have hf2_t : (M.facePerm ^ 2) t = M.facePerm d₀.symm := by
                rw [← hfp_rot, heq0s]
              rw [hf2_t, hx_eq]
              have h1 : dartEdge (M.facePerm d₀.symm) = s(d₀.fst, (M.facePerm d₀.symm).snd) := by
                rw [dartEdge_eq, M.facePerm_fst]; rfl
              have h2 : dartEdge ((M.facePerm ^ 2) d₀.symm) =
                  s(d₀.snd, (M.facePerm d₀.symm).snd) := by
                rw [dartEdge_eq, pow_two, Perm.mul_apply, M.facePerm_fst]
                have h3 : (M.facePerm ^ 3) d₀.symm = d₀.symm := by
                  have hp := facePerm_pow_minimalPeriod M d₀.symm; rwa [hEP.isMPG.2.2 d₀.symm] at hp
                have h'' : M.facePerm (M.facePerm (M.facePerm d₀.symm)) = d₀.symm := by
                  simpa only [pow_succ', pow_zero, Perm.one_apply, Perm.mul_apply] using h3
                have hlast : (M.facePerm (M.facePerm d₀.symm)).snd = d₀.snd := by
                  rw [← M.facePerm_fst, h'']; rfl
                rw [hlast, Sym2.eq_swap]
              rw [h1, h2, h_L_aS]
            · obtain ⟨hr0, hr0s⟩ := red_in_face_iff_eq_d0 hEP d₀ hT0
              have hnot0 : ¬ M.SameFace ((M.facePerm ^ 2) t) d₀ := fun h ↦ by
                have hsf : M.SameFace (M.rot x) d₀ :=
                  ((M.sameFace_symm (⟨1, by rw [zpow_one, htx]⟩ : M.SameFace t (M.rot x))).trans
                    ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast]⟩).trans h
                exact heq0 (hr0 _ hsf hrot_in)
              have hnot0s : ¬ M.SameFace ((M.facePerm ^ 2) t) d₀.symm := fun h ↦ by
                have hsf : M.SameFace (M.rot x) d₀.symm :=
                  ((M.sameFace_symm (⟨1, by rw [zpow_one, htx]⟩ : M.SameFace t (M.rot x))).trans
                    ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast]⟩).trans h
                exact heq0s (hr0s _ hsf hrot_in)
              exact inner_triangle_canal_iff hEP d₀ T_rgb L ht2_out
                (by rw [dartEdge_eq, hs_t]; exact hx_out)
                (M.sameFace_symm ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast]⟩) hnot0 hnot0s
        have hrb_t : ¬ IsRightBankDart hEP d₀ T_rgb L x.symm := fun h ↦ hx_out (hs_t ▸ h.1)
        have hrb_rot : IsRightBankDart hEP d₀ T_rgb L (M.rot x) ↔ L.memEdges (dartEdge x) := by
          dsimp only [T_r_EP, T_r, Hr, C_ab] at hrot_in hrot_Cab
          simp only [isRightBankDart_iff, hrot_in, hrot_Cab, hiff_L, true_and]
        dsimp only [η]
        simp only [T_r_EP, T_r, hrot_in, hx_out, not_true_eq_false, false_and,
          not_false_eq_true, true_and, ↓reduceIte, zero_add, hrb_t]
        by_cases hL : L.memEdges (dartEdge x)
        · simp only [hrb_rot.mpr hL, hL, ↓reduceIte]
        · simp only [mt hrb_rot.mp hL, hL, ↓reduceIte]
      · have hx_out : s(x.fst, x.snd) ∉ T_r_EP := fun h ↦ ht0 (hs_t ▸ h)
        have hrot_out' : s((M.rot x).fst, (M.rot x).snd) ∉ T_r_EP := htx ▸ ht1
        have hrb_t : ¬ IsRightBankDart hEP d₀ T_rgb L x.symm := fun h ↦ hx_out (hs_t ▸ h.1)
        have hrb_rot : ¬ IsRightBankDart hEP d₀ T_rgb L (M.rot x) := fun h ↦ hrot_out' h.1
        obtain ⟨hr0, hr0s⟩ := red_in_face_iff_eq_d0 hEP d₀ hT0
        have hnot0 : ¬ M.SameFace t d₀ := fun h ↦ by
          have hd2 := hr0 _ ((M.sameFace_symm
            ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast]⟩).trans h) ht2
          have ht_eq : t = M.facePerm d₀ := by
            have h3 : (M.facePerm ^ 3) d₀ = d₀ := by
              have hp := facePerm_pow_minimalPeriod M d₀; rwa [hEP.isMPG.2.2 d₀] at hp
            have h' : (M.facePerm ^ 2) t = (M.facePerm ^ 2) (M.facePerm d₀) := by
              rw [hd2, ← Perm.mul_apply, ← pow_succ, h3]
            exact (M.facePerm ^ 2).injective h'
          have hvN : v = (M.facePerm d₀).snd := by
            have hfst : t.snd = (M.facePerm d₀).snd := congrArg (fun d : G.Dart ↦ d.snd) ht_eq
            have hxs : t.snd = x.fst := rfl
            rw [← hx_v, ← hxs, hfst]
          exact hCab_N (hv.symm.trans (hvN ▸ rfl))
        have hnot0s : ¬ M.SameFace t d₀.symm := fun h ↦ by
          have hd2 := hr0s _ ((M.sameFace_symm
            ⟨((2 : ℕ) : ℤ), by rw [zpow_natCast]⟩).trans h) ht2
          have ht_eq : t = M.facePerm d₀.symm := by
            have h3 : (M.facePerm ^ 3) d₀.symm = d₀.symm := by
              have hp := facePerm_pow_minimalPeriod M d₀.symm; rwa [hEP.isMPG.2.2 d₀.symm] at hp
            have h' : (M.facePerm ^ 2) t = (M.facePerm ^ 2) (M.facePerm d₀.symm) := by
              rw [hd2, ← Perm.mul_apply, ← pow_succ, h3]
            exact (M.facePerm ^ 2).injective h'
          have hvS : v = (M.facePerm d₀.symm).snd := by
            have hfst : t.snd = (M.facePerm d₀.symm).snd :=
              congrArg (fun d : G.Dart ↦ d.snd) ht_eq
            have hxs : t.snd = x.fst := rfl
            rw [← hx_v, ← hxs, hfst]
          exact hCab_S (hv.symm.trans (hvS ▸ rfl))
        have hL_iff : L.memEdges (dartEdge (M.rot x)) ↔ L.memEdges (dartEdge x) := by
          rw [show dartEdge x = dartEdge t from (dartEdge_symm x).symm]
          exact (inner_triangle_canal_iff hEP d₀ T_rgb L
            (by rw [dartEdge_eq, hs_t]; exact hx_out)
            (by rw [dartEdge_eq]; exact hrot_out')
            (htx ▸ ⟨1, by rw [zpow_one]⟩) hnot0 hnot0s).symm
        dsimp only [η]
        simp only [T_r_EP, T_r, hrb_t, hrb_rot, ↓reduceIte, add_zero, hrot_out', hx_out,
          not_false_eq_true, true_and, hL_iff]
        by_cases hL : L.memEdges (dartEdge x)
        · simp only [hL, ↓reduceIte, CharTwo.add_self_eq_zero]
        · simp only [hL, ↓reduceIte, add_zero]
    let S := Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)
    have hrot_bij :
        ∑ x ∈ S, (if IsRightBankDart hEP d₀ T_rgb L (M.rot x) then (1 : ZMod 2) else 0) =
        ∑ d ∈ S, (if IsRightBankDart hEP d₀ T_rgb L d then (1 : ZMod 2) else 0) := by
      refine Finset.sum_bij (fun x _ ↦ M.rot x) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx; rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, (M.rot_fst x).trans hx.2⟩
      · intro _ _ _ _ h; exact M.rot.injective h
      · intro d hd; rw [Finset.mem_filter] at hd
        refine ⟨M.rot⁻¹ d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        have h := M.rot_fst (M.rot⁻¹ d); simpa [hd.2] using h.symm
    have heta_bij : ∑ x ∈ S, η (M.rot x) = ∑ x ∈ S, η x := by
      refine Finset.sum_bij (fun x _ ↦ M.rot x) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro x hx; rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, (M.rot_fst x).trans hx.2⟩
      · intro _ _ _ _ h; exact M.rot.injective h
      · intro d hd; rw [Finset.mem_filter] at hd
        refine ⟨M.rot⁻¹ d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        have h := M.rot_fst (M.rot⁻¹ d); simpa [hd.2] using h.symm
    have hsum_eq : ∑ d ∈ S,
        ((if IsRightBankDart hEP d₀ T_rgb L d then (1 : ZMod 2) else 0) +
         (if IsRightBankDart hEP d₀ T_rgb L d.symm then 1 else 0)) =
        ∑ x ∈ S, (η (M.rot x) + η x) := by
      calc ∑ d ∈ S, ((if IsRightBankDart hEP d₀ T_rgb L d then (1 : ZMod 2) else 0) +
            (if IsRightBankDart hEP d₀ T_rgb L d.symm then 1 else 0))
          = (∑ d ∈ S, (if IsRightBankDart hEP d₀ T_rgb L d then (1 : ZMod 2) else 0)) +
            (∑ d ∈ S, (if IsRightBankDart hEP d₀ T_rgb L d.symm then 1 else 0)) :=
              Finset.sum_add_distrib
        _ = (∑ x ∈ S, (if IsRightBankDart hEP d₀ T_rgb L (M.rot x) then (1 : ZMod 2) else 0)) +
            (∑ x ∈ S, (if IsRightBankDart hEP d₀ T_rgb L x.symm then 1 else 0)) := by
              rw [hrot_bij]
        _ = ∑ x ∈ S, ((if IsRightBankDart hEP d₀ T_rgb L x.symm then (1 : ZMod 2) else 0) +
              (if IsRightBankDart hEP d₀ T_rgb L (M.rot x) then 1 else 0)) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
        _ = ∑ x ∈ S, (η (M.rot x) + η x) :=
              Finset.sum_congr rfl fun x hx ↦ (htele x (Finset.mem_filter.mp hx).2).symm
    have hS_eq : Finset.univ.filter (fun x : G.Dart ↦ x.fst = v) = S := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_congr hS_eq (fun _ _ ↦ rfl), hsum_eq, Finset.sum_add_distrib, heta_bij,
      CharTwo.add_self_eq_zero]
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hfst : d.fst = v := (Finset.mem_filter.mp hd).2
    have hn1 : ¬ IsRightBankDart hEP d₀ T_rgb L d := fun h ↦ hv (hfst ▸ h.2.1)
    have hn2 : ¬ IsRightBankDart hEP d₀ T_rgb L d.symm := fun h ↦
      hv (hfst ▸ ((hred_reach h.1).symm.trans (by dsimp only [Hr]; exact h.2.1)))
    simp only [hn1, hn2, ↓reduceIte, add_zero]

private lemma card_filter_eq_zero_mod_two_even_rb {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] (hsum : ∑ a ∈ s, (if p a then (1 : ZMod 2) else 0) = 0) :
    Even (s.filter p).card := by
  have hcast : ((s.filter p).card : ZMod 2) = 0 := by rw [← Finset.sum_boole]; exact hsum
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff (s.filter p).card 2).mp hcast)

private lemma even_degree_of_dart_zmod2 [Finite V] {G : SimpleGraph V} [hfinD : Finite G.Dart]
    (E : Set (Sym2 V)) (_hE_sub : E ⊆ G.edgeSet)
    (hsum : ∀ v : V,
      let _ := Fintype.ofFinite V
      let _ : Fintype G.Dart := Fintype.ofFinite _
      ∀ _ : DecidableEq V,
      (∑ d ∈ Finset.univ.filter (fun x : G.Dart ↦ x.fst = v),
        let _ := Classical.propDecidable
        if s(d.fst, d.snd) ∈ E then (1 : ZMod 2) else 0) = 0) :
    ∀ [Fintype V] [DecidableRel (edgeSubgraph G E).Adj] (v : V),
      Even ((edgeSubgraph G E).degree v) := by
  classical
  intro _ _ v
  let _ : Fintype G.Dart := Fintype.ofFinite _
  have hcard : (edgeSubgraph G E).degree v =
      ((Finset.univ.filter (fun x : G.Dart ↦ x.fst = v)).filter
        (fun d ↦ s(d.fst, d.snd) ∈ E)).card := by
    change ((edgeSubgraph G E).neighborFinset v).card = _
    refine Finset.card_bij (fun w hw ↦
        ⟨(v, w), ((edgeSubgraph_adj.mp ((mem_neighborFinset _ v w).mp hw)).1)⟩) ?_ ?_ ?_
    · intro w hw
      have h := edgeSubgraph_adj.mp ((mem_neighborFinset _ v w).mp hw)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, h.2⟩
    · intro _ _ _ _ h; exact congrArg (fun x : G.Dart ↦ x.snd) h
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_filter] at hd
      have hfst : d.fst = v := hd.1.2
      rcases d with ⟨⟨a, b⟩, hab⟩
      dsimp only at hfst; subst hfst
      exact ⟨b, (mem_neighborFinset _ a b).mpr (edgeSubgraph_adj.mpr ⟨hab, hd.2⟩), rfl⟩
  rw [hcard]
  have hcast := hsum v (Classical.decEq V)
  refine card_filter_eq_zero_mod_two_even_rb _ _ (Eq.trans ?_ hcast)
  refine Finset.sum_congr (by ext x; simp) (fun _ _ ↦ rfl)

private lemma indicator_xor_zmod2 (a b c d_ : Prop) [Decidable a] [Decidable b] [Decidable c]
    [Decidable d_] (h_ab : ¬ (a ∧ b)) (h_cd : ¬ (c ∧ d_)) (e : Prop) [Decidable e]
    (he : e ↔ ((a ∨ b) ↔ ¬ (c ∨ d_))) :
    (if e then (1 : ZMod 2) else 0) =
      ((if a then (1 : ZMod 2) else 0) + (if c then 1 else 0)) +
      ((if b then (1 : ZMod 2) else 0) + (if d_ then 1 else 0)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd_ : d_
  all_goals
    try exact (h_ab ⟨ha, hb⟩).elim
    try exact (h_cd ⟨hc, hd_⟩).elim
  all_goals
    by_cases he' : e
    · simp only [he', ha, hb, hc, hd_, ↓reduceIte]
      first | decide | (exfalso; rw [he] at he'; tauto)
    · simp only [he', ha, hb, hc, hd_, ↓reduceIte]
      first | decide | (exfalso; apply he'; rw [he]; tauto)

/-- Every vertex has even degree in `rightBankRest` (`RGB2_nolineno.tex:789`). -/
theorem even_degree_rightBankRest [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    ∀ [Fintype V] [DecidableRel (edgeSubgraph G (rightBankRest hEP d₀ T_rgb hT0)).Adj] (v : V),
      Even ((edgeSubgraph G (rightBankRest hEP d₀ T_rgb hT0)).degree v) := by
  classical
  intro _ _ v
  let _ : Finite G.Dart := M.finite_dart
  let _ : Fintype G.Dart := Fintype.ofFinite _
  set Nr := northRedCanal hEP d₀ T_rgb hT0
  set Sr := southRedCanal hEP d₀ T_rgb hT0
  have hsub : rightBankRest hEP d₀ T_rgb hT0 ⊆ G.edgeSet := by
    intro e he
    have := (rightBankEdges_partition hEP d₀ T_rgb hT0).2.2.2.2.2.2 he
    exact edgeSet_mono (deleteEdges_le _) ((T_rgb.isRTiling_colorSet .red).subset_edgeSet this)
  refine even_degree_of_dart_zmod2 (rightBankRest hEP d₀ T_rgb hT0) hsub (fun u _ ↦ ?_) v
  have hN := sum_rightBankDart_zmod2_eq_zero hEP d₀ T_rgb hT0 Nr u (Classical.decEq V)
  have hS := sum_rightBankDart_zmod2_eq_zero hEP d₀ T_rgb hT0 Sr u (Classical.decEq V)
  have hadd := congrArg₂ (· + ·) hN hS
  rw [add_zero, ← Finset.sum_add_distrib] at hadd
  refine Eq.trans ?_ hadd
  refine Finset.sum_congr (by ext x; simp) fun d _ ↦ ?_
  have hexcl : ∀ x : G.Dart,
      ¬ (IsRightBankDart hEP d₀ T_rgb Nr x ∧ IsRightBankDart hEP d₀ T_rgb Sr x) :=
    fun x ↦ isRightBankDart_nr_sr_exclusive hEP d₀ T_rgb hT0
  have hrest_iff : s(d.fst, d.snd) ∈ rightBankRest hEP d₀ T_rgb hT0 ↔
      ((IsRightBankDart hEP d₀ T_rgb Nr d ∨ IsRightBankDart hEP d₀ T_rgb Sr d) ↔
        ¬ (IsRightBankDart hEP d₀ T_rgb Nr d.symm ∨ IsRightBankDart hEP d₀ T_rgb Sr d.symm)) := by
    constructor
    · rintro ⟨hU, hnot⟩
      have hnot_ns : s(d.fst, d.snd) ∉ rightBankNS hEP d₀ T_rgb hT0 := fun h ↦ hnot (Or.inl h)
      have hnot_djv : s(d.fst, d.snd) ∉ rightBankDJV hEP d₀ T_rgb hT0 := fun h ↦ hnot (Or.inr h)
      have h1 : (IsRightBankDart hEP d₀ T_rgb Nr d ∨ IsRightBankDart hEP d₀ T_rgb Sr d) ∨
          (IsRightBankDart hEP d₀ T_rgb Nr d.symm ∨ IsRightBankDart hEP d₀ T_rgb Sr d.symm) := by
        rcases hU with ⟨d₁, hd₁, hr₁⟩ | ⟨d₁, hd₁, hr₁⟩
        · rcases dart_pair_of_sym2_eq hd₁ with hd_eq | hd_eq <;> rw [hd_eq] at hr₁
          · exact Or.inl (Or.inl hr₁)
          · exact Or.inr (Or.inl hr₁)
        · rcases dart_pair_of_sym2_eq hd₁ with hd_eq | hd_eq <;> rw [hd_eq] at hr₁
          · exact Or.inl (Or.inr hr₁)
          · exact Or.inr (Or.inr hr₁)
      have hno2 : ¬ ((IsRightBankDart hEP d₀ T_rgb Nr d ∨ IsRightBankDart hEP d₀ T_rgb Sr d) ∧
          (IsRightBankDart hEP d₀ T_rgb Nr d.symm ∨ IsRightBankDart hEP d₀ T_rgb Sr d.symm)) := by
        rintro ⟨hd1 | hd1, hd2 | hd2⟩
        · exact hnot_djv (Or.inl ⟨d, rfl, hd1, hd2⟩)
        · exact hnot_ns ⟨⟨d, rfl, hd1⟩, ⟨d.symm, Sym2.eq_swap, hd2⟩⟩
        · exact hnot_ns ⟨⟨d.symm, Sym2.eq_swap, hd2⟩, ⟨d, rfl, hd1⟩⟩
        · exact hnot_djv (Or.inr ⟨d, rfl, hd1, hd2⟩)
      tauto
    · intro hxor
      have hd_or : (IsRightBankDart hEP d₀ T_rgb Nr d ∨ IsRightBankDart hEP d₀ T_rgb Sr d) ∨
          (IsRightBankDart hEP d₀ T_rgb Nr d.symm ∨ IsRightBankDart hEP d₀ T_rgb Sr d.symm) := by
        tauto
      have hnot_both : ¬ ((IsRightBankDart hEP d₀ T_rgb Nr d ∨ IsRightBankDart hEP d₀ T_rgb Sr d) ∧
          (IsRightBankDart hEP d₀ T_rgb Nr d.symm ∨ IsRightBankDart hEP d₀ T_rgb Sr d.symm)) := by
        tauto
      refine ⟨?_, ?_⟩
      · rcases hd_or with (h | h) | (h | h)
        · exact Or.inl ⟨d, rfl, h⟩
        · exact Or.inr ⟨d, rfl, h⟩
        · exact Or.inl ⟨d.symm, Sym2.eq_swap, h⟩
        · exact Or.inr ⟨d.symm, Sym2.eq_swap, h⟩
      · rintro (⟨⟨dN, hdN, hrN⟩, ⟨dS, hdS, hrS⟩⟩ |
            (⟨d₁, hd₁, hr₁, hr₁s⟩ | ⟨d₁, hd₁, hr₁, hr₁s⟩))
        · rcases dart_pair_of_sym2_eq hdN with hdN_eq | hdN_eq <;> rw [hdN_eq] at hrN <;>
            rcases dart_pair_of_sym2_eq hdS with hdS_eq | hdS_eq <;> rw [hdS_eq] at hrS
          · exact hexcl d ⟨hrN, hrS⟩
          · exact hnot_both ⟨Or.inl hrN, Or.inr hrS⟩
          · exact hnot_both ⟨Or.inr hrS, Or.inl hrN⟩
          · exact hexcl d.symm ⟨hrN, hrS⟩
        · rcases dart_pair_of_sym2_eq hd₁ with hd1_eq | hd1_eq <;> rw [hd1_eq] at hr₁ hr₁s
          · exact hnot_both ⟨Or.inl hr₁, Or.inl hr₁s⟩
          · simp only [Dart.symm_symm] at hr₁s
            exact hnot_both ⟨Or.inl hr₁s, Or.inl hr₁⟩
        · rcases dart_pair_of_sym2_eq hd₁ with hd1_eq | hd1_eq <;> rw [hd1_eq] at hr₁ hr₁s
          · exact hnot_both ⟨Or.inr hr₁, Or.inr hr₁s⟩
          · simp only [Dart.symm_symm] at hr₁s
            exact hnot_both ⟨Or.inr hr₁s, Or.inr hr₁⟩
  exact indicator_xor_zmod2 _ _ _ _ (hexcl d) (hexcl d.symm) _ hrest_iff

/-- `rightBankRest` is `2`-colorable (`rightBankRest ⊆ T_r`), so every simple cycle in
`rightBankRest` has even length (`≥ 4`). -/
theorem rightBankRest_colorable_two [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    (edgeSubgraph G (rightBankRest hEP d₀ T_rgb hT0)).Colorable 2 := by
  have hQ := isSemiMPG_epDeleteEdge hEP d₀
  have hbip := (isRTilingStar_iff _ _ _).mp (hQ.isRTilingStar_colorSet T_rgb .red) |>.2
  have hsub := (rightBankEdges_partition hEP d₀ T_rgb hT0).2.2.2.2.2.2
  obtain ⟨C₂⟩ := hbip
  exact ⟨C₂.comap ⟨id, fun {u v} h ↦ by
    obtain ⟨hadj, hm⟩ := edgeSubgraph_adj.mp h
    exact edgeSubgraph_adj.mpr ⟨deleteEdge_adj_of_ne d₀ hadj (fun heq ↦ by
      have hmT := (T_rgb.isRTiling_colorSet .red).subset_edgeSet (hsub hm)
      change s(u, v) = s(d₀.fst, d₀.snd) at heq
      rw [heq, mem_edgeSet, deleteEdges_adj, Set.mem_singleton_iff] at hmT; exact hmT.2 rfl),
      hsub hm⟩⟩⟩

private lemma walk_cons_of_pos_rb {H : SimpleGraph V} :
    ∀ {u v : V} (p : H.Walk u v), 1 ≤ p.length →
      ∃ (w : V) (h : H.Adj u w) (r : H.Walk w v), p = .cons h r
  | _, _, .nil, h => by simp at h
  | _, _, .cons h r, _ => ⟨_, h, r, rfl⟩

private lemma exists_two_neighbors_of_isCycle_rb {H : SimpleGraph V} {u : V}
    {p : H.Walk u u} (hp : p.IsCycle) {v : V} (hv : v ∈ p.support) :
    ∃ w y : V, w ≠ y ∧ H.Adj v w ∧ H.Adj v y ∧
      ∀ z : V, s(v, z) ∈ p.edges ↔ z = w ∨ z = y := by
  classical
  have hq := hp.rotate hv; have h3 := hq.three_le_length
  obtain ⟨w, hvw, r, hqr⟩ := walk_cons_of_pos_rb (p.rotate v hv) (by omega)
  have hr_p : r.IsPath := ((Walk.cons_isCycle_iff r hvw).mp (hqr ▸ hq)).1
  rw [hqr, Walk.length_cons] at h3
  obtain ⟨y, hvy, t, hrr⟩ := walk_cons_of_pos_rb r.reverse (by rw [Walk.length_reverse]; omega)
  have hrr_p : (Walk.cons hvy t).IsPath := hrr ▸ hr_p.reverse
  have hwy : w ≠ y := by
    rintro rfl; cases t with
    | nil =>
      have := congrArg Walk.length hrr; rw [Walk.length_reverse] at this; simp at this; omega
    | cons _ t' => exact (List.nodup_cons.mp
        (Walk.support_cons _ _ ▸ hrr_p.of_cons.support_nodup)).1 t'.end_mem_support
  refine ⟨w, y, hwy, hvw, hvy, fun z ↦ ?_⟩
  rw [← (p.rotate_edges v hv).mem_iff, hqr, Walk.edges_cons, List.mem_cons]
  have hm : ∀ e, e ∈ r.edges ↔ e = s(v, y) ∨ e ∈ t.edges := fun e ↦ by
    rw [← List.mem_reverse, ← Walk.edges_reverse, hrr, Walk.edges_cons, List.mem_cons]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with heq | hr
    · rcases Sym2.eq_iff.mp heq with ⟨_, hz⟩ | ⟨h', _⟩
      · exact .inl hz
      · exact (hvw.ne h').elim
    · rcases (hm _).mp hr with heq | ht
      · rcases Sym2.eq_iff.mp heq with ⟨_, hz⟩ | ⟨h', _⟩
        · exact .inr hz
        · exact (hvy.ne h').elim
      · exact ((List.nodup_cons.mp (Walk.support_cons _ _ ▸ hrr_p.support_nodup)).1
          (Walk.fst_mem_support_of_mem_edges t ht)).elim
  · exact h.elim (fun h ↦ .inl (h ▸ rfl)) (fun h ↦ .inr ((hm _).mpr (.inl (h ▸ rfl))))

private lemma exists_cycle_of_ne_bot_even_degree [Finite V] {G : SimpleGraph V} (E : Set (Sym2 V))
    (hE_sub : E ⊆ G.edgeSet) (hne : E.Nonempty)
    (heven : ∀ [Fintype V] [DecidableRel (edgeSubgraph G E).Adj] (v : V),
      Even ((edgeSubgraph G E).degree v)) :
    ∃ (u : V) (p : (edgeSubgraph G E).Walk u u), p.IsCycle := by
  classical
  let _ := Fintype.ofFinite V
  let H := edgeSubgraph G E
  have hH_ne : H ≠ ⊥ := by
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with | _ u v =>
    have hadj : H.Adj u v := edgeSubgraph_adj.mpr ⟨hE_sub he, he⟩
    intro hbot; rw [hbot] at hadj; exact hadj
  have hnacyc : ¬ H.IsAcyclic := fun ha ↦
    hH_ne (eq_bot_of_isAcyclic_of_even_degree ha (heven))
  dsimp only [IsAcyclic] at hnacyc
  push Not at hnacyc
  obtain ⟨u, p, hp⟩ := hnacyc
  exact ⟨u, p, hp⟩

private lemma even_degree_sdiff_cycle {G : SimpleGraph V} (E : Set (Sym2 V))
    (heven : ∀ [Fintype V] [DecidableRel (edgeSubgraph G E).Adj] (v : V),
      Even ((edgeSubgraph G E).degree v))
    {u : V} {p : (edgeSubgraph G E).Walk u u} (hp : p.IsCycle) :
    ∀ [Fintype V] [DecidableRel (edgeSubgraph G (E \ {e | e ∈ p.edges})).Adj] (v : V),
      Even ((edgeSubgraph G (E \ {e | e ∈ p.edges})).degree v) := by
  classical
  intro _ _ v
  let H := edgeSubgraph G E
  let H' := edgeSubgraph G (E \ {e | e ∈ p.edges})
  let F := H.neighborFinset v
  let C_n : Finset V := F.filter (fun w ↦ s(v, w) ∈ p.edges)
  have hsub_n : H'.neighborFinset v = F \ C_n := by
    ext w
    simp only [F, C_n, H', H, mem_neighborFinset, edgeSubgraph_adj, Set.mem_sdiff,
      Set.mem_ofPred_eq, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hC_sub : C_n ⊆ F := Finset.filter_subset _ _
  have hC_even : Even C_n.card := by
    by_cases hv : v ∈ p.support
    · obtain ⟨w₁, w₂, hne12, hw₁, hw₂, hiff⟩ := exists_two_neighbors_of_isCycle_rb hp hv
      have hC_eq : C_n = {w₁, w₂} := by
        ext z
        simp only [C_n, F, Finset.mem_filter, mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton, hiff]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (· ▸ hw₁) (· ▸ hw₂), h⟩⟩
      rw [hC_eq, Finset.card_pair hne12]
      exact even_two
    · have hC_empty : C_n = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hm := (Finset.mem_filter.mp hw).2
        exact hv (p.fst_mem_support_of_mem_edges hm)
      rw [hC_empty, Finset.card_empty]
      exact Even.zero
  change Even (H'.neighborFinset v).card
  rw [hsub_n, Finset.card_sdiff_of_subset hC_sub]
  have hF_even : Even F.card := heven v
  obtain ⟨a, ha⟩ := hF_even
  obtain ⟨b, hb⟩ := hC_even
  have hle : C_n.card ≤ F.card := Finset.card_le_card hC_sub
  refine ⟨a - b, ?_⟩
  omega

private lemma exists_cycle_decomposition_of_even_degree [Finite V] {G : SimpleGraph V} :
    ∀ (n : ℕ) (E : Set (Sym2 V)), E.ncard ≤ n → E ⊆ G.edgeSet →
      (∀ [Fintype V] [DecidableRel (edgeSubgraph G E).Adj] (v : V),
        Even ((edgeSubgraph G E).degree v)) →
      ∃ Cs : Finset (Set (Sym2 V)),
        (⋃ C ∈ Cs, C) = E ∧ (Cs : Set (Set (Sym2 V))).PairwiseDisjoint id ∧
          ∀ C ∈ Cs, IsIndependentCycle (G := G) C ∧ C ⊆ E := by
  classical
  intro n
  induction n with
  | zero =>
    intro E hn hsub _
    have hE_fin : E.Finite := Set.toFinite E
    have hcard0 : E.ncard = 0 := Nat.eq_zero_of_le_zero hn
    have hE_emp : E = ∅ := (Set.ncard_eq_zero hE_fin).mp hcard0
    exact ⟨∅, by simp [hE_emp], by simp, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ n ih =>
    intro E hn hsub heven
    by_cases hemp : E = ∅
    · exact ⟨∅, by simp [hemp], by simp, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    · have hne : E.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨u, p, hp⟩ := exists_cycle_of_ne_bot_even_degree E hsub hne heven
      let C : Set (Sym2 V) := {e : Sym2 V | e ∈ p.edges}
      have hC_sub : C ⊆ E := fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        exact (edgeSubgraph_adj.mp (p.adj_of_mem_edges he)).2
      let p' : (edgeSubgraph G C).Walk u u := p.transfer _ fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        exact edgeSubgraph_adj.mpr ⟨(edgeSubgraph_adj.mp (p.adj_of_mem_edges he)).1, he⟩
      have hp' : p'.IsCycle := hp.transfer _
      have hC_ind : IsIndependentCycle (G := G) C :=
        (isIndependentCycle_iff_exists_isCycle C).mpr ⟨u, p', hp', by simp [C, p']⟩
      have hC_ne : C.Nonempty := by
        have hlen := hp.three_le_length
        rcases p with _ | ⟨_, _⟩
        · simp at hlen
        · exact ⟨_, List.mem_cons_self⟩
      let E' := E \ C
      have hE_fin : E.Finite := Set.toFinite E
      have hC_pos : 0 < C.ncard := (Set.ncard_pos (hE_fin.subset hC_sub)).mpr hC_ne
      have hcard_E : E'.ncard + C.ncard = E.ncard :=
        Set.ncard_sdiff_add_ncard_of_subset hC_sub hE_fin
      obtain ⟨Cs', hU', hdisj', hCs'⟩ := ih E' (by omega)
        (Set.sdiff_subset.trans hsub) (even_degree_sdiff_cycle E heven hp)
      have hdisj_C : ∀ C' ∈ Cs', Disjoint C C' := fun C' hC' ↦
        Set.disjoint_iff.mpr fun e ⟨heC, heC'⟩ ↦ ((hCs' C' hC').2 heC').2 heC
      have hC_not : C ∉ Cs' := fun h ↦ by
        obtain ⟨e, he⟩ := hC_ne
        exact (hdisj_C C h).notMem_of_mem_left he he
      refine ⟨insert C Cs', ?_, ?_, ?_⟩
      · rw [Finset.set_biUnion_insert, hU']
        exact Set.union_sdiff_cancel hC_sub
      · simp only [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hdisj', fun C' hC' _ ↦ hdisj_C C' hC'⟩
      · intro C₀ hC₀
        rcases Finset.mem_insert.mp hC₀ with rfl | hC₀'
        · exact ⟨hC_ind, hC_sub⟩
        · exact ⟨(hCs' C₀ hC₀').1, (hCs' C₀ hC₀').2.trans Set.sdiff_subset⟩

/-- **Part `(3)` and `(3a)–(3c)` (`RGB2_nolineno.tex:789-790`)**: the residual edge set
`rightBankRest = (NrCL_e^r ∪ SrCL_e^r) \ (rNS ∪ rDJV)` decomposes into pairwise edge-disjoint
independent red even cycles (disjoint from `rNS` and `rDJV`), each made either `(3a)` of edges
from both `NrCL_e^r` and `SrCL_e^r`, `(3b)` only of edges from `NrCL_e^r`, or `(3c)` only of
edges from `SrCL_e^r`. -/
theorem rightBankRest_cycle_decomposition [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (d₀ : G.Dart)
    (T_rgb : RGBTiling (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀))
    (hT0 : T_rgb ∈ RGBT0 (epDeleteEdge hEP d₀) (deleteEdgeOuterDart hEP.isMPG d₀) .red) :
    ∃ Cs : Finset (Set (Sym2 V)),
      (⋃ C ∈ Cs, C) = rightBankRest hEP d₀ T_rgb hT0 ∧
      (Cs : Set (Set (Sym2 V))).PairwiseDisjoint id ∧
      ∀ C ∈ Cs,
        IsIndependentCycle (G := G) C ∧ Even C.ncard ∧ 4 ≤ C.ncard ∧
        Disjoint C (rightBankNS hEP d₀ T_rgb hT0) ∧
        Disjoint C (rightBankDJV hEP d₀ T_rgb hT0) ∧
        (((C ∩ rightBankRestN hEP d₀ T_rgb hT0).Nonempty ∧
            (C ∩ rightBankRestS hEP d₀ T_rgb hT0).Nonempty) ∨
          C ⊆ rightBankRestN hEP d₀ T_rgb hT0 ∨
          C ⊆ rightBankRestS hEP d₀ T_rgb hT0) := by
  let E := rightBankRest hEP d₀ T_rgb hT0
  have hpart := rightBankEdges_partition hEP d₀ T_rgb hT0
  have hsubG : E ⊆ G.edgeSet := fun e he ↦
    edgeSet_mono (deleteEdges_le _)
      ((T_rgb.isRTiling_colorSet .red).subset_edgeSet (hpart.2.2.2.2.2.2 he))
  obtain ⟨Cs, hU, hdisj, hCs⟩ := exists_cycle_decomposition_of_even_degree E.ncard E le_rfl hsubG
    (even_degree_rightBankRest hEP d₀ T_rgb hT0)
  have hbip := rightBankRest_colorable_two hEP d₀ T_rgb hT0
  refine ⟨Cs, hU, hdisj, fun C hC ↦ ?_⟩
  obtain ⟨hC_ind, hC_sub⟩ := hCs C hC
  obtain ⟨u, p, hp, hC_eq⟩ := (isIndependentCycle_iff_exists_isCycle C).mp hC_ind
  let pE : (edgeSubgraph G E).Walk u u := p.transfer _ fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    have hm : s(a, b) ∈ C := by simpa [hC_eq] using he
    exact edgeSubgraph_adj.mpr ⟨hsubG (hC_sub hm), hC_sub hm⟩
  have hev_p : Even p.length := by
    have h := even_length_of_colorable_two hbip pE
    rwa [Walk.length_transfer] at h
  have hcard_eq : p.length = C.ncard := (hC_ind.eq_edges_of_isCycle p hp).2
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have h4 : 4 ≤ C.ncard := by
    obtain ⟨k, hk⟩ := hev_p
    omega
  have hdisj_NS : Disjoint C (rightBankNS hEP d₀ T_rgb hT0) :=
    Set.disjoint_of_subset_left hC_sub hpart.2.1.symm
  have hdisj_DJV : Disjoint C (rightBankDJV hEP d₀ T_rgb hT0) :=
    Set.disjoint_of_subset_left hC_sub hpart.2.2.1.symm
  refine ⟨hC_ind, hcard_eq ▸ hev_p, h4, hdisj_NS, hdisj_DJV, ?_⟩
  have hC_split : C ⊆ rightBankRestN hEP d₀ T_rgb hT0 ∪ rightBankRestS hEP d₀ T_rgb hT0 :=
    hC_sub.trans (le_of_eq hpart.2.2.2.2.2.1)
  by_cases hN : (C ∩ rightBankRestN hEP d₀ T_rgb hT0).Nonempty
  · by_cases hS : (C ∩ rightBankRestS hEP d₀ T_rgb hT0).Nonempty
    · exact Or.inl ⟨hN, hS⟩
    · refine Or.inr (Or.inl fun e he ↦ ?_)
      rcases hC_split he with heN | heS
      · exact heN
      · exact False.elim (hS ⟨e, he, heS⟩)
  · by_cases hS : (C ∩ rightBankRestS hEP d₀ T_rgb hT0).Nonempty
    · refine Or.inr (Or.inr fun e he ↦ ?_)
      rcases hC_split he with heN | heS
      · exact False.elim (hN ⟨e, he, heN⟩)
      · exact heS
    · exfalso
      have hC_emp : C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        rcases hC_split he with heN | heS
        · exact hN ⟨e, he, heN⟩
        · exact hS ⟨e, he, heS⟩
      rw [hC_emp, Set.ncard_empty] at h4
      omega

end RightBankCycles

end Papers.arxiv_2309_09999
