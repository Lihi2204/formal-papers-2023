module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.ExtremumMPG
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Papers.arxiv_2309_09999.Exactness
import Mathlib.Data.ZMod.Basic

/-!
# Red Canal System, Red Block Tree, and VCS–ECS Duality (`RGB2_nolineno.tex:184-299, 322-334`)

Formalizes the canal-line system, the red block graph $rBG(Q; T_r)$, its tree theorem
(`Lemma 10.5` / `thm:BGisTree`), edge-color-switching (ECS, `Def 10.3` / `def:Edge-CS`), the $2^N$
coexisting `RGBTiling`s theorem (`RGB2_nolineno.tex:334`), `RGBTiling` congruence
(`RGBTiling.IsCongruent`, `RGB2_nolineno.tex:265`), vertex-color-switching (VCS), Observations
(V)/(E), and Example `ex:ECStwoSide` (`RGB2_nolineno.tex:234-299`) from `arXiv:2309.09999v1`.
Degree-`5` Kempe-chain tangling, Lemma `thm:rCijrCLk`, and renewal Type A/B $e$-diamonds are
formalized in `Papers.«arxiv-2309.09999».BlockTreeAndSwitching`.

## Main declarations

* `Papers.«arxiv-2309.09999».NonTEdge`, `Papers.«arxiv-2309.09999».canalEdgeGraph`,
  `Papers.«arxiv-2309.09999».CanalLine`: non-`T` edges, canal adjacency across inner triangles,
  and canal lines/rings as connected components.
* `Papers.«arxiv-2309.09999».CanalLine.exists_potential`,
  `Papers.«arxiv-2309.09999».CanalLine.blockPotential`,
  `Papers.«arxiv-2309.09999».CanalLine.bankPair`,
  `Papers.«arxiv-2309.09999».CanalLine.bankPair_injective`: `ZMod 2` vertex/block potential
  separating the two red-component banks of every canal line.
* `Papers.«arxiv-2309.09999».redBlockGraph`, `Papers.«arxiv-2309.09999».canalLineEquivBlockEdge`,
  `Papers.«arxiv-2309.09999».redBlockGraph_isTree`,
  `Papers.«arxiv-2309.09999».mpg_redBlockGraph_isTree`: the red block graph, the bijection between
  canal lines and block-graph edges, and Lemma `thm:BGisTree`.
* `Papers.«arxiv-2309.09999».EdgeColor.otherSwap`, `Papers.«arxiv-2309.09999».RGBTiling.ecsSet`,
  `Papers.«arxiv-2309.09999».RGBTiling.ecs`, `Papers.«arxiv-2309.09999».RGBTiling.IsCongruent`:
  edge-color-switching on canal lines (`def:Edge-CS`) and tiling congruence (`≅`).
* `Papers.«arxiv-2309.09999».rgbTilingWithColorSetEquiv`,
  `Papers.«arxiv-2309.09999».natCard_rgbTiling_with_colorSet_eq`,
  `Papers.«arxiv-2309.09999».ncard_rgbTiling_with_colorSet_eq`: exact $2^N$ count of coexisting
  `RGBTiling`s with a fixed `c`-color class `T`.
* `Papers.«arxiv-2309.09999».vcsSetColoring`, `Papers.«arxiv-2309.09999».vcsColoring`,
  `Papers.«arxiv-2309.09999».rgbTilingOfColoringFour_vcsSetColoring`,
  `Papers.«arxiv-2309.09999».vcs_eq_ecsSet_incident`,
  `Papers.«arxiv-2309.09999».ecs_eq_vcsSet_side`,
  `Papers.«arxiv-2309.09999».ecs_two_sides_eq`: VCS–ECS bridge, Observations (V)/(E), and
  Example `ex:ECStwoSide`.

## Source correspondence

* `def:Edge-CS` (`RGB2_nolineno.tex:184-186`): `RGBTiling.ecs`, `RGBTiling.ecsSet`
* Observations (V)/(E) & `ex:ECStwoSide` (`RGB2_nolineno.tex:234-254, 291-299`):
  `vcs_eq_ecsSet_incident`, `ecs_eq_vcsSet_side`, `ecs_two_sides_eq`
* `thm:BGisTree` (`RGB2_nolineno.tex:240-245`): `redBlockGraph_isTree`, `mpg_redBlockGraph_isTree`
* Congruence `≅` (`RGB2_nolineno.tex:265`): `RGBTiling.IsCongruent`,
  `RGBTiling.IsCongruent.equivalence`
* `Example 10.10` (`RGB2_nolineno.tex:322-329`): `RGBTiling.ecsSet_univ_eq_permute_otherSwap`
* $2^N$ coexisting `RGBTiling`s (`RGB2_nolineno.tex:334`): `ncard_rgbTiling_with_colorSet_eq`
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Red Canal System and Canal Lines (`RGB2_nolineno.tex:208-224`) -/

section CanalSystem

variable {V : Type*}

/-- Subtype of edges of `G` outside a chosen tiling set `T` (the green/blue or "black" edges when
`T` is a red tiling). -/
abbrev NonTEdge (G : SimpleGraph V) (T : Set (Sym2 V)) :=
  {e : Sym2 V // e ∈ G.edgeSet ∧ e ∉ T}

/-- Unordered boundary edge of a dart `d : G.Dart`. -/
def dartEdge {G : SimpleGraph V} (d : G.Dart) : Sym2 V :=
  s(d.fst, d.snd)

@[simp]
theorem dartEdge_mk {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    dartEdge (⟨(u, v), h⟩ : G.Dart) = s(u, v) := by rfl

@[simp]
theorem dartEdge_symm {G : SimpleGraph V} (d : G.Dart) :
    dartEdge d.symm = dartEdge d := by
  rcases d with ⟨⟨u, v⟩, _⟩
  exact Sym2.eq_swap

theorem dartEdge_mem_edgeSet {G : SimpleGraph V} (d : G.Dart) :
    dartEdge d ∈ G.edgeSet :=
  d.adj

/-- Predicate stating that `e` is one of the first three boundary edges along the face of `d`
(for a triangular face, its exact three boundary edges). -/
def IsFaceTriangleEdge {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) (e : Sym2 V) : Prop :=
  e = dartEdge d ∨ e = dartEdge (M.facePerm d) ∨ e = dartEdge ((M.facePerm ^ 2) d)

theorem isFaceTriangleEdge_iff {G : SimpleGraph V} (M : PlanarMap G) (d : G.Dart) (e : Sym2 V) :
    IsFaceTriangleEdge M d e ↔
      e = dartEdge d ∨ e = dartEdge (M.facePerm d) ∨ e = dartEdge ((M.facePerm ^ 2) d) :=
  Iff.rfl

/-- The **canal edge graph** on `NonTEdge G T`: two distinct non-`T` edges are canal-adjacent when
they share a common non-outer face triangle of `(M, d_out)`. -/
def canalEdgeGraph {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (T : Set (Sym2 V)) : SimpleGraph (NonTEdge G T) where
  Adj x y := x ≠ y ∧ ∃ d : G.Dart, ¬ M.SameFace d d_out ∧
    IsFaceTriangleEdge M d x.1 ∧ IsFaceTriangleEdge M d y.1
  symm := ⟨fun _ _ ⟨hne, d, hd, hx, hy⟩ ↦ ⟨hne.symm, d, hd, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem canalEdgeGraph_adj {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (T : Set (Sym2 V)) (x y : NonTEdge G T) :
    (canalEdgeGraph M d_out T).Adj x y ↔
      x ≠ y ∧ ∃ d : G.Dart, ¬ M.SameFace d d_out ∧
        IsFaceTriangleEdge M d x.1 ∧ IsFaceTriangleEdge M d y.1 :=
  Iff.rfl

/-- A **canal line** (either an open canal path ending on the outer boundary or a closed canal
ring) of `(M, d_out, T)` is a connected component of `canalEdgeGraph M d_out T`. -/
abbrev CanalLine {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) (T : Set (Sym2 V)) :=
  (canalEdgeGraph M d_out T).ConnectedComponent

/-- Membership of an undirected edge `e : Sym2 V` in a canal line `L : CanalLine M d_out T`. -/
def CanalLine.memEdges {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {T : Set (Sym2 V)} (L : CanalLine M d_out T) (e : Sym2 V) : Prop :=
  ∃ h : e ∈ G.edgeSet ∧ e ∉ T, (canalEdgeGraph M d_out T).connectedComponentMk ⟨e, h⟩ = L

theorem CanalLine.memEdges_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {T : Set (Sym2 V)} (L : CanalLine M d_out T) (e : Sym2 V) :
    L.memEdges e ↔
      ∃ h : e ∈ G.edgeSet ∧ e ∉ T, (canalEdgeGraph M d_out T).connectedComponentMk ⟨e, h⟩ = L :=
  Iff.rfl

theorem CanalLine.mem_edgeSet_of_memEdges {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {T : Set (Sym2 V)} {L : CanalLine M d_out T} {e : Sym2 V} (he : L.memEdges e) :
    e ∈ G.edgeSet :=
  he.choose.1

theorem CanalLine.notMem_of_memEdges {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {T : Set (Sym2 V)} {L : CanalLine M d_out T} {e : Sym2 V} (he : L.memEdges e) :
    e ∉ T :=
  he.choose.2

theorem CanalLine.eq_of_memEdges {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {T : Set (Sym2 V)} {L₁ L₂ : CanalLine M d_out T} {e : Sym2 V}
    (h₁ : L₁.memEdges e) (h₂ : L₂.memEdges e) : L₁ = L₂ :=
  h₁.choose_spec.symm.trans h₂.choose_spec

private lemma triangle_face_edges_distinct {G : SimpleGraph V} (M : PlanarMap G) {d : G.Dart}
    (hfix3 : (M.facePerm ^ 3) d = d) :
    dartEdge d ≠ dartEdge (M.facePerm d) ∧
    dartEdge (M.facePerm d) ≠ dartEdge ((M.facePerm ^ 2) d) ∧
    dartEdge d ≠ dartEdge ((M.facePerm ^ 2) d) := by
  let u := d.fst
  let v := d.snd
  let w := (M.facePerm d).snd
  have h01 : (M.facePerm d).fst = v := M.facePerm_fst d
  have h12 : ((M.facePerm ^ 2) d).fst = w := by
    rw [pow_two, Perm.mul_apply, M.facePerm_fst]
  have h20 : ((M.facePerm ^ 2) d).snd = u := by
    have h := M.facePerm_fst ((M.facePerm ^ 2) d)
    rw [← Perm.mul_apply, ← pow_succ', hfix3] at h
    exact h.symm
  have he0 : dartEdge d = s(u, v) := rfl
  have he1 : dartEdge (M.facePerm d) = s(v, w) := by
    change s((M.facePerm d).fst, w) = s(v, w); rw [h01]
  have he2 : dartEdge ((M.facePerm ^ 2) d) = s(w, u) := by
    change s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) = s(w, u); rw [h12, h20]
  have huv : u ≠ v := d.fst_ne_snd
  have hvw : v ≠ w := by rw [← h01]; exact (M.facePerm d).fst_ne_snd
  have hwu : w ≠ u := by rw [← h12, ← h20]; exact ((M.facePerm ^ 2) d).fst_ne_snd
  rw [he0, he1, he2]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact huv ha
    · exact hwu ha.symm
  · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact hvw ha
    · exact huv ha.symm
  · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact hwu ha.symm
    · exact hvw hb

/-- On every inner triangular face `d` of an $n$-semi-MPG with R-tiling `T`, any canal line `L`
contains either `0` or `2` of the three boundary edges of `d`. -/
theorem CanalLine.inner_faceSum_zmod2_eq_zero {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    {T : Set (Sym2 V)} (hT : IsRTiling M d_out T)
    (L : CanalLine M d_out T) {d : G.Dart} (hd : ¬ M.SameFace d d_out) :
    let _ := Classical.propDecidable
    (if L.memEdges (dartEdge d) then (1 : ZMod 2) else 0) +
    (if L.memEdges (dartEdge (M.facePerm d)) then 1 else 0) +
    (if L.memEdges (dartEdge ((M.facePerm ^ 2) d)) then 1 else 0) = 0 := by
  classical
  have hper3 : Function.minimalPeriod M.facePerm d = 3 := hM.2.2.2 d hd
  have hfix3 : (M.facePerm ^ 3) d = d := by
    rw [← hper3]
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.facePerm) (x := d)
  obtain ⟨hne01, hne12, hne02⟩ := triangle_face_edges_distinct M hfix3
  have hadj_iff : ∀ {a b : Sym2 V} (ha : a ∈ G.edgeSet ∧ a ∉ T) (hb : b ∈ G.edgeSet ∧ b ∉ T),
      a ≠ b → IsFaceTriangleEdge M d a → IsFaceTriangleEdge M d b →
      (L.memEdges a ↔ L.memEdges b) := by
    intro a b ha hb hab hfa hfb
    have hca : (canalEdgeGraph M d_out T).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
      ⟨fun h ↦ hab (congrArg Subtype.val h), d, hd, hfa, hfb⟩
    have hmk : (canalEdgeGraph M d_out T).connectedComponentMk ⟨a, ha⟩ =
        (canalEdgeGraph M d_out T).connectedComponentMk ⟨b, hb⟩ :=
      ConnectedComponent.sound hca.reachable
    exact ⟨fun ⟨_, hL⟩ ↦ ⟨hb, hmk.symm.trans hL⟩, fun ⟨_, hL⟩ ↦ ⟨ha, hmk.trans hL⟩⟩
  rcases hT.inner_unique d hd with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have hn0 : ¬ CanalLine.memEdges L (dartEdge d) := fun hm ↦
      CanalLine.notMem_of_memEdges hm h0
    have heq12 : CanalLine.memEdges L (dartEdge (M.facePerm d)) ↔
        CanalLine.memEdges L (dartEdge ((M.facePerm ^ 2) d)) :=
      hadj_iff ⟨(M.facePerm d).adj, h1⟩ ⟨((M.facePerm ^ 2) d).adj, h2⟩ hne12
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    by_cases hm1 : CanalLine.memEdges L (dartEdge (M.facePerm d))
    · have hm2 := heq12.mp hm1
      simp only [hn0, hm1, hm2, ↓reduceIte]; decide
    · have hm2 : ¬ CanalLine.memEdges L (dartEdge ((M.facePerm ^ 2) d)) :=
        fun h ↦ hm1 (heq12.mpr h)
      simp only [hn0, hm1, hm2, ↓reduceIte]; decide
  · have hn1 : ¬ CanalLine.memEdges L (dartEdge (M.facePerm d)) := fun hm ↦
      CanalLine.notMem_of_memEdges hm h1
    have heq02 : CanalLine.memEdges L (dartEdge d) ↔
        CanalLine.memEdges L (dartEdge ((M.facePerm ^ 2) d)) :=
      hadj_iff ⟨d.adj, h0⟩ ⟨((M.facePerm ^ 2) d).adj, h2⟩ hne02
        (Or.inl rfl) (Or.inr (Or.inr rfl))
    by_cases hm0 : CanalLine.memEdges L (dartEdge d)
    · have hm2 := heq02.mp hm0
      simp only [hm0, hn1, hm2, ↓reduceIte]; decide
    · have hm2 : ¬ CanalLine.memEdges L (dartEdge ((M.facePerm ^ 2) d)) :=
        fun h ↦ hm0 (heq02.mpr h)
      simp only [hm0, hn1, hm2, ↓reduceIte]; decide
  · have hn2 : ¬ CanalLine.memEdges L (dartEdge ((M.facePerm ^ 2) d)) := fun hm ↦
      CanalLine.notMem_of_memEdges hm h2
    have heq01 : CanalLine.memEdges L (dartEdge d) ↔
        CanalLine.memEdges L (dartEdge (M.facePerm d)) :=
      hadj_iff ⟨d.adj, h0⟩ ⟨(M.facePerm d).adj, h1⟩ hne01
        (Or.inl rfl) (Or.inr (Or.inl rfl))
    by_cases hm0 : CanalLine.memEdges L (dartEdge d)
    · have hm1 := heq01.mp hm0
      simp only [hm0, hm1, hn2, ↓reduceIte]; decide
    · have hm1 : ¬ CanalLine.memEdges L (dartEdge (M.facePerm d)) :=
        fun h ↦ hm0 (heq01.mpr h)
      simp only [hm0, hm1, hn2, ↓reduceIte]; decide

/-- Every canal line `L` of an R-tiling `T` on a finite $n$-semi-MPG `(M, d_out)` is the exact
`ZMod 2` coboundary of a vertex potential `g_L : V → ZMod 2`: an edge of `G` belongs to `L` iff
`g_L` takes distinct values on its endpoints. -/
theorem CanalLine.exists_potential [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    {T : Set (Sym2 V)} (hT : IsRTiling M d_out T) (L : CanalLine M d_out T) :
    ∃ g : V → ZMod 2, ∀ ⦃u v : V⦄, G.Adj u v → (L.memEdges s(u, v) ↔ g u ≠ g v) := by
  classical
  let ω : G.Dart → ZMod 2 := fun d ↦ if L.memEdges (dartEdge d) then 1 else 0
  have hsymm : ∀ d : G.Dart, ω d.symm = ω d := fun d ↦ by
    dsimp only [ω]; rw [dartEdge_symm]
  have hinner : ∀ d : G.Dart, ¬ M.SameFace d d_out →
      ∑ i : Fin (Function.minimalPeriod M.facePerm d), ω ((M.facePerm ^ i.1) d) = 0 := by
    intro d hd
    have hper3 : Function.minimalPeriod M.facePerm d = 3 := hM.2.2.2 d hd
    let e : Fin 3 ≃ Fin (Function.minimalPeriod M.facePerm d) := finCongr hper3.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_three]
    have he0 : ((M.facePerm ^ (e 0).1) d) = d := rfl
    have he1 : ((M.facePerm ^ (e 1).1) d) = M.facePerm d := by
      change (M.facePerm ^ 1) d = M.facePerm d; rw [pow_one]
    have he2 : ((M.facePerm ^ (e 2).1) d) = (M.facePerm ^ 2) d := rfl
    rw [he0, he1, he2]
    convert L.inner_faceSum_zmod2_eq_zero hM hT hd
  have hface := faceSum_eq_zero_of_other_faces_eq_zero CharTwo.add_self_eq_zero M d_out ω
    hsymm hinner
  have hantisymm : ∀ d : G.Dart, ω d.symm = -ω d := fun d ↦
    (hsymm d).trans (CharTwo.neg_eq _).symm
  obtain ⟨g, hg⟩ := exact_of_faceSum_eq_zero hM.2.1 M ω hantisymm hface
  refine ⟨g, fun u v huv ↦ ?_⟩
  have hd := hg ⟨(u, v), huv⟩
  dsimp only [ω, dartEdge] at hd
  by_cases hm : L.memEdges s(u, v)
  · simp only [hm, ↓reduceIte] at hd
    simp only [hm, true_iff]
    intro heq
    rw [heq, sub_self] at hd
    exact absurd hd (by decide)
  · simp only [hm, ↓reduceIte] at hd
    simp only [hm, false_iff, not_not]
    exact (sub_eq_zero.mp hd.symm).symm

/-- Canonical `ZMod 2` potential on red-connected components `(edgeSubgraph G T).ConnectedComponent`
associated to a canal line `L`, normalized so `blockPotential _ _ L ⟦d_out.fst⟧ = 0`. -/
noncomputable def CanalLine.blockPotential [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    {T : Set (Sym2 V)} (hT : IsRTiling M d_out T) (L : CanalLine M d_out T) :
    (edgeSubgraph G T).ConnectedComponent → ZMod 2 :=
  let g₀ := (L.exists_potential hM hT).choose
  let hg₀ := (L.exists_potential hM hT).choose_spec
  let g : V → ZMod 2 := fun v ↦ g₀ v - g₀ d_out.fst
  Quot.lift g fun u v (hreach : (edgeSubgraph G T).Reachable u v) ↦ by
    obtain ⟨p⟩ := hreach
    have hconst : ∀ {a b : V}, (edgeSubgraph G T).Walk a b → g₀ a = g₀ b := by
      intro a b q
      induction q with
      | nil => rfl
      | @cons x y _ hxy _ ih =>
        rw [edgeSubgraph_adj] at hxy
        have hnotL : ¬ CanalLine.memEdges L s(x, y) :=
          fun hm ↦ CanalLine.notMem_of_memEdges hm hxy.2
        have heq : g₀ x = g₀ y := not_ne_iff.mp (mt (hg₀ hxy.1).mpr hnotL)
        exact heq.trans ih
    dsimp only [g]
    rw [hconst p]

theorem CanalLine.memEdges_iff_blockPotential_ne [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    {T : Set (Sym2 V)} (hT : IsRTiling M d_out T) (L : CanalLine M d_out T)
    {u v : V} (huv : G.Adj u v) :
    L.memEdges s(u, v) ↔
      L.blockPotential hM hT ((edgeSubgraph G T).connectedComponentMk u) ≠
        L.blockPotential hM hT ((edgeSubgraph G T).connectedComponentMk v) := by
  let g₀ := (L.exists_potential hM hT).choose
  have hg₀ := (L.exists_potential hM hT).choose_spec
  have hmk : ∀ w : V,
      L.blockPotential hM hT ((edgeSubgraph G T).connectedComponentMk w) =
        g₀ w - g₀ d_out.fst := fun _ ↦ rfl
  rw [hmk u, hmk v, hg₀ huv, ne_eq, ne_eq, sub_left_inj]

/-- Unordered pair of `(edgeSubgraph G T)`-components connected by an edge `e : Sym2 V`. -/
def edgeBankPair (G : SimpleGraph V) (T : Set (Sym2 V)) (e : Sym2 V) :
    Sym2 (edgeSubgraph G T).ConnectedComponent :=
  e.map (edgeSubgraph G T).connectedComponentMk

@[simp]
theorem edgeBankPair_mk (G : SimpleGraph V) (T : Set (Sym2 V)) (u v : V) :
    edgeBankPair G T s(u, v) =
      s((edgeSubgraph G T).connectedComponentMk u, (edgeSubgraph G T).connectedComponentMk v) := by
  rfl

private lemma edgeBankPair_eq_of_canalAdj {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    {T : Set (Sym2 V)} (hT : IsRTiling M d_out T)
    {x y : NonTEdge G T} (hadj : (canalEdgeGraph M d_out T).Adj x y) :
    edgeBankPair G T x.1 = edgeBankPair G T y.1 := by
  obtain ⟨hne_xy, d, hd, hx, hy⟩ := hadj
  have hper3 : Function.minimalPeriod M.facePerm d = 3 := hM.2.2.2 d hd
  have hfix3 : (M.facePerm ^ 3) d = d := by
    rw [← hper3]
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := M.facePerm) (x := d)
  have h01 : (M.facePerm d).fst = d.snd := M.facePerm_fst d
  have h12 : ((M.facePerm ^ 2) d).fst = (M.facePerm d).snd := by
    rw [pow_two, Perm.mul_apply, M.facePerm_fst]
  have h20 : ((M.facePerm ^ 2) d).snd = d.fst := by
    have h := M.facePerm_fst ((M.facePerm ^ 2) d)
    rw [← Perm.mul_apply, ← pow_succ', hfix3] at h
    exact h.symm
  let u := d.fst
  let v := d.snd
  let w := (M.facePerm d).snd
  have he0 : dartEdge d = s(u, v) := rfl
  have he1 : dartEdge (M.facePerm d) = s(v, w) := by
    change s((M.facePerm d).fst, (M.facePerm d).snd) = s(v, w)
    rw [h01]
  have he2 : dartEdge ((M.facePerm ^ 2) d) = s(w, u) := by
    change s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) = s(w, u)
    rw [h12, h20]
  have huv : G.Adj u v := d.adj
  have hvw : G.Adj v w := by
    have h := (M.facePerm d).adj; rwa [h01] at h
  have hwu : G.Adj w u := by
    have h := ((M.facePerm ^ 2) d).adj; rwa [h12, h20] at h
  dsimp only [IsFaceTriangleEdge] at hx hy
  rw [he0, he1, he2] at hx hy
  rcases hT.inner_unique d hd with ⟨ht0, _, _⟩ | ⟨_, ht1, _⟩ | ⟨_, _, ht2⟩
  · change s(u, v) ∈ T at ht0
    have hmk : (edgeSubgraph G T).connectedComponentMk u =
        (edgeSubgraph G T).connectedComponentMk v :=
      ConnectedComponent.sound (Adj.reachable (edgeSubgraph_adj.mpr ⟨huv, ht0⟩))
    rcases hx.resolve_left (fun h ↦ x.2.2 (h ▸ ht0)) with hx1 | hx2 <;>
      rcases hy.resolve_left (fun h ↦ y.2.2 (h ▸ ht0)) with hy1 | hy2
    · exact (hne_xy (Subtype.ext (hx1.trans hy1.symm))).elim
    · rw [hx1, hy2, edgeBankPair_mk, edgeBankPair_mk, hmk, Sym2.eq_swap]
    · rw [hx2, hy1, edgeBankPair_mk, edgeBankPair_mk, hmk, Sym2.eq_swap]
    · exact (hne_xy (Subtype.ext (hx2.trans hy2.symm))).elim
  · rw [show s((M.facePerm d).fst, (M.facePerm d).snd) = dartEdge (M.facePerm d) from rfl,
      he1] at ht1
    have hmk : (edgeSubgraph G T).connectedComponentMk v =
        (edgeSubgraph G T).connectedComponentMk w :=
      ConnectedComponent.sound (Adj.reachable (edgeSubgraph_adj.mpr ⟨hvw, ht1⟩))
    rcases hx with hx0 | hx1 | hx2
    · rcases hy with hy0 | hy1 | hy2
      · exact (hne_xy (Subtype.ext (hx0.trans hy0.symm))).elim
      · exact (y.2.2 (hy1 ▸ ht1)).elim
      · rw [hx0, hy2, edgeBankPair_mk, edgeBankPair_mk, hmk, Sym2.eq_swap]
    · exact (x.2.2 (hx1 ▸ ht1)).elim
    · rcases hy with hy0 | hy1 | hy2
      · rw [hx2, hy0, edgeBankPair_mk, edgeBankPair_mk, hmk, Sym2.eq_swap]
      · exact (y.2.2 (hy1 ▸ ht1)).elim
      · exact (hne_xy (Subtype.ext (hx2.trans hy2.symm))).elim
  · rw [show s(((M.facePerm ^ 2) d).fst, ((M.facePerm ^ 2) d).snd) =
        dartEdge ((M.facePerm ^ 2) d) from rfl, he2] at ht2
    have hmk : (edgeSubgraph G T).connectedComponentMk w =
        (edgeSubgraph G T).connectedComponentMk u :=
      ConnectedComponent.sound (Adj.reachable (edgeSubgraph_adj.mpr ⟨hwu, ht2⟩))
    rcases hx with hx0 | hx1 | hx2
    · rcases hy with hy0 | hy1 | hy2
      · exact (hne_xy (Subtype.ext (hx0.trans hy0.symm))).elim
      · rw [hx0, hy1, edgeBankPair_mk, edgeBankPair_mk, ← hmk, Sym2.eq_swap]
      · exact (y.2.2 (hy2 ▸ ht2)).elim
    · rcases hy with hy0 | hy1 | hy2
      · rw [hx1, hy0, edgeBankPair_mk, edgeBankPair_mk, ← hmk, Sym2.eq_swap]
      · exact (hne_xy (Subtype.ext (hx1.trans hy1.symm))).elim
      · exact (y.2.2 (hy2 ▸ ht2)).elim
    · exact (x.2.2 (hx2 ▸ ht2)).elim

/-- Every canal line `L` of an R-tiling `T` on an $n$-semi-MPG connects a single well-defined
unordered pair `L.bankPair hM hT` of red-connected components (`rCL^l` and `rCL^r`). -/
def CanalLine.bankPair {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart} {n : ℕ}
    (hM : IsSemiMPG M d_out n) {T : Set (Sym2 V)} (hT : IsRTiling M d_out T)
    (L : CanalLine M d_out T) : Sym2 (edgeSubgraph G T).ConnectedComponent :=
  Quot.lift (fun x : NonTEdge G T ↦ edgeBankPair G T x.1)
    (fun x y (hr : (canalEdgeGraph M d_out T).Reachable x y) ↦ by
      obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | @cons a b _ hab _ ih => exact (edgeBankPair_eq_of_canalAdj hM hT hab).trans ih)
    L

theorem CanalLine.bankPair_eq_of_memEdges {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) {T : Set (Sym2 V)}
    (hT : IsRTiling M d_out T) {L : CanalLine M d_out T} {u v : V}
    (hm : L.memEdges s(u, v)) :
    L.bankPair hM hT =
      s((edgeSubgraph G T).connectedComponentMk u, (edgeSubgraph G T).connectedComponentMk v) := by
  obtain ⟨he, rfl⟩ := hm
  rfl

theorem CanalLine.exists_memEdges_of_bankPair {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) {T : Set (Sym2 V)}
    (hT : IsRTiling M d_out T) (L : CanalLine M d_out T) :
    ∃ u v : V, G.Adj u v ∧ L.memEdges s(u, v) ∧
      L.bankPair hM hT =
        s((edgeSubgraph G T).connectedComponentMk u,
          (edgeSubgraph G T).connectedComponentMk v) := by
  obtain ⟨⟨e, heG, heT⟩, rfl⟩ := Quot.exists_rep L
  induction e using Sym2.ind with | _ u v =>
  exact ⟨u, v, heG, ⟨⟨heG, heT⟩, rfl⟩, rfl⟩

/-- The two bank components of any canal line `L` on a finite $n$-semi-MPG are distinct (and
separated by `L.blockPotential`). -/
theorem CanalLine.bankPair_not_isDiag [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    {T : Set (Sym2 V)} (hT : IsRTiling M d_out T) (L : CanalLine M d_out T) :
    ¬ (L.bankPair hM hT).IsDiag := by
  obtain ⟨u, v, huv, hm, hbp⟩ := L.exists_memEdges_of_bankPair hM hT
  rw [hbp, Sym2.mk_isDiag_iff]
  intro heq
  exact ((L.memEdges_iff_blockPotential_ne hM hT huv).mp hm) (congrArg _ heq)

/-- At most one canal line connects any unordered pair of red-connected components on a finite
$n$-semi-MPG: `CanalLine.bankPair hM hT` is injective! -/
theorem CanalLine.bankPair_injective [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    {T : Set (Sym2 V)} (hT : IsRTiling M d_out T) :
    Function.Injective (fun L : CanalLine M d_out T ↦ L.bankPair hM hT) := by
  intro L₁ L₂ heq
  by_contra hne
  obtain ⟨u₁, v₁, huv₁, hm₁, hbp₁⟩ := L₁.exists_memEdges_of_bankPair hM hT
  obtain ⟨u₂, v₂, huv₂, hm₂, hbp₂⟩ := L₂.exists_memEdges_of_bankPair hM hT
  have hnot₁₂ : ¬ L₁.memEdges s(u₂, v₂) := fun hm ↦ hne (CanalLine.eq_of_memEdges hm hm₂)
  have heq_pot : L₁.blockPotential hM hT ((edgeSubgraph G T).connectedComponentMk u₂) =
      L₁.blockPotential hM hT ((edgeSubgraph G T).connectedComponentMk v₂) :=
    not_ne_iff.mp (mt (L₁.memEdges_iff_blockPotential_ne hM hT huv₂).mpr hnot₁₂)
  have hne_pot : L₁.blockPotential hM hT ((edgeSubgraph G T).connectedComponentMk u₁) ≠
      L₁.blockPotential hM hT ((edgeSubgraph G T).connectedComponentMk v₁) :=
    (L₁.memEdges_iff_blockPotential_ne hM hT huv₁).mp hm₁
  have hsym : s((edgeSubgraph G T).connectedComponentMk u₁,
        (edgeSubgraph G T).connectedComponentMk v₁) =
      s((edgeSubgraph G T).connectedComponentMk u₂,
        (edgeSubgraph G T).connectedComponentMk v₂) :=
    hbp₁.symm.trans (heq.trans hbp₂)
  rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hne_pot (by rw [ha, hb, heq_pot])
  · exact hne_pot (by rw [ha, hb, heq_pot])

end CanalSystem

/-! ### 2. Red Block Graph and Lemma `thm:BGisTree` (`RGB2_nolineno.tex:216-246`) -/

section RedBlockTree

variable {V : Type*}

/-- **The Red Block Graph** $rBG(M; T)$ (`RGB2_nolineno.tex:216`): vertices are the connected
components of `edgeSubgraph G T`, and two distinct blocks `C₁ ≠ C₂` are linked iff some non-`T`
edge of `G` joins `C₁` and `C₂` (equivalently, iff a unique canal line `L` has banks `{C₁, C₂}`). -/
def redBlockGraph {G : SimpleGraph V} (_M : PlanarMap G) (_d_out : G.Dart)
    (T : Set (Sym2 V)) : SimpleGraph (edgeSubgraph G T).ConnectedComponent where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ∃ u v : V, G.Adj u v ∧ s(u, v) ∉ T ∧
    (edgeSubgraph G T).connectedComponentMk u = C₁ ∧
    (edgeSubgraph G T).connectedComponentMk v = C₂
  symm := ⟨fun _ _ ⟨hne, u, v, huv, hnT, hu, hv⟩ ↦
    ⟨hne.symm, v, u, huv.symm, by simpa only [Sym2.eq_swap] using hnT, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem redBlockGraph_adj_iff_exists_canalLine [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    {T : Set (Sym2 V)} (hT : IsRTiling M d_out T)
    (C₁ C₂ : (edgeSubgraph G T).ConnectedComponent) :
    (redBlockGraph M d_out T).Adj C₁ C₂ ↔
      ∃ L : CanalLine M d_out T, L.bankPair hM hT = s(C₁, C₂) := by
  constructor
  · rintro ⟨_, u, v, huv, hnT, rfl, rfl⟩
    let L : CanalLine M d_out T :=
      (canalEdgeGraph M d_out T).connectedComponentMk ⟨s(u, v), huv, hnT⟩
    exact ⟨L, rfl⟩
  · rintro ⟨L, hbp⟩
    have hnd := CanalLine.bankPair_not_isDiag hM hT L
    rw [hbp, Sym2.mk_isDiag_iff] at hnd
    obtain ⟨u, v, huv, hm, hbp'⟩ := CanalLine.exists_memEdges_of_bankPair hM hT L
    have hsym := hbp.symm.trans hbp'
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hnd, u, v, huv, CanalLine.notMem_of_memEdges hm, rfl, rfl⟩
    · exact ⟨hnd, v, u, huv.symm,
        by simpa only [Sym2.eq_swap] using CanalLine.notMem_of_memEdges hm, rfl, rfl⟩

/-- **1-to-1 Bijection Between Canal Lines and Red Block Graph Edges**: on a finite $n$-semi-MPG
`(M, d_out)` with R-tiling `T`, sending each canal line `L` to `L.bankPair hM hT` is an explicit
equivalence `CanalLine M d_out T ≃ (redBlockGraph M d_out T).edgeSet`. -/
noncomputable def canalLineEquivBlockEdge [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    {T : Set (Sym2 V)} (hT : IsRTiling M d_out T) :
    CanalLine M d_out T ≃ (redBlockGraph M d_out T).edgeSet :=
  Equiv.ofBijective
    (fun L ↦ ⟨L.bankPair hM hT, by
      obtain ⟨u, v, _, _, hbp⟩ := CanalLine.exists_memEdges_of_bankPair hM hT L
      rw [hbp]
      exact (redBlockGraph_adj_iff_exists_canalLine hM hT _ _).mpr ⟨L, hbp⟩⟩)
    ⟨fun _ _ h ↦ CanalLine.bankPair_injective hM hT (congrArg Subtype.val h),
     fun ⟨e, he⟩ ↦ by
       induction e using Sym2.ind with | _ C₁ C₂ =>
       obtain ⟨L, hL⟩ := (redBlockGraph_adj_iff_exists_canalLine hM hT C₁ C₂).mp he
       exact ⟨L, Subtype.ext hL⟩⟩

@[simp]
theorem canalLineEquivBlockEdge_apply_coe [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    {T : Set (Sym2 V)} (hT : IsRTiling M d_out T) (L : CanalLine M d_out T) :
    ((canalLineEquivBlockEdge hM hT L) : Sym2 (edgeSubgraph G T).ConnectedComponent) =
      L.bankPair hM hT := by rfl

/-- **Lemma `thm:BGisTree` (`RGB2_nolineno.tex:240-245`)**: for any finite $n$-semi-MPG `(M, d_out)`
and any R-tiling `T`, the red block graph `redBlockGraph M d_out T` is a tree. -/
theorem redBlockGraph_isTree [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    {T : Set (Sym2 V)} (hT : IsRTiling M d_out T) :
    (redBlockGraph M d_out T).IsTree := by
  have hconnG : G.Connected := hM.2.1.connected (by decide)
  obtain ⟨_, g_gr, hg_gr⟩ := (isGrandRTiling_iff G T).mp (hM.isGrandRTiling hT)
  have hconnB : (redBlockGraph M d_out T).Connected := by
    rw [connected_iff]
    refine ⟨fun C₁ C₂ ↦ ?_, ⟨(edgeSubgraph G T).connectedComponentMk d_out.fst⟩⟩
    induction C₁ using ConnectedComponent.ind with | h u =>
    induction C₂ using ConnectedComponent.ind with | h w =>
    obtain ⟨p⟩ := hconnG.preconnected u w
    induction p with
    | nil => exact .refl _
    | @cons a b _ hab _ ih =>
      by_cases hmem : s(a, b) ∈ T
      · have heq : (edgeSubgraph G T).connectedComponentMk a =
            (edgeSubgraph G T).connectedComponentMk b :=
          ConnectedComponent.sound (Adj.reachable (edgeSubgraph_adj.mpr ⟨hab, hmem⟩))
        rwa [heq]
      · have hne_g : g_gr a ≠ g_gr b := fun heq ↦ hmem ((hg_gr hab).mpr heq)
        have hne_cc : (edgeSubgraph G T).connectedComponentMk a ≠
            (edgeSubgraph G T).connectedComponentMk b := fun hcc ↦
          hne_g (same_part_of_reachable_edgeSubgraph hg_gr (ConnectedComponent.exact hcc))
        have hadjB : (redBlockGraph M d_out T).Adj
            ((edgeSubgraph G T).connectedComponentMk a)
            ((edgeSubgraph G T).connectedComponentMk b) :=
          ⟨hne_cc, a, b, hab, hmem, rfl, rfl⟩
        exact hadjB.reachable.trans ih
  refine ⟨hconnB, isAcyclic_iff_forall_adj_isBridge.mpr fun {C₁ C₂} hadj ↦ ?_⟩
  rw [isBridge_iff]
  intro hreach_del
  obtain ⟨L, hL⟩ := (redBlockGraph_adj_iff_exists_canalLine hM hT C₁ C₂).mp hadj
  have hpot_ne : CanalLine.blockPotential hM hT L C₁ ≠ CanalLine.blockPotential hM hT L C₂ := by
    obtain ⟨u, v, huv, hm, hbp⟩ := CanalLine.exists_memEdges_of_bankPair hM hT L
    have hne_uv := (CanalLine.memEdges_iff_blockPotential_ne hM hT L huv).mp hm
    rcases Sym2.eq_iff.mp (hL.symm.trans hbp) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne_uv
    · exact hne_uv.symm
  obtain ⟨q⟩ := hreach_del
  have hpot_const : ∀ {X Y : (edgeSubgraph G T).ConnectedComponent},
      ((redBlockGraph M d_out T).deleteEdges {s(C₁, C₂)}).Walk X Y →
      CanalLine.blockPotential hM hT L X = CanalLine.blockPotential hM hT L Y := by
    intro X Y w
    induction w with
    | nil => rfl
    | @cons A B _ hAB _ ih =>
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hAB
      obtain ⟨L', hL'⟩ := (redBlockGraph_adj_iff_exists_canalLine hM hT A B).mp hAB.1
      have hL'_ne : L' ≠ L := fun heq ↦ hAB.2 (hL'.symm.trans (heq ▸ hL))
      obtain ⟨u, v, huv, hm', hbp'⟩ := CanalLine.exists_memEdges_of_bankPair hM hT L'
      have hnotL : ¬ CanalLine.memEdges L s(u, v) :=
        fun hm ↦ hL'_ne (CanalLine.eq_of_memEdges hm' hm)
      have heq_uv : CanalLine.blockPotential hM hT L ((edgeSubgraph G T).connectedComponentMk u) =
          CanalLine.blockPotential hM hT L ((edgeSubgraph G T).connectedComponentMk v) :=
        not_ne_iff.mp (mt (CanalLine.memEdges_iff_blockPotential_ne hM hT L huv).mpr hnotL)
      have heq_AB : CanalLine.blockPotential hM hT L A = CanalLine.blockPotential hM hT L B := by
        rcases Sym2.eq_iff.mp (hL'.symm.trans hbp') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact heq_uv
        · exact heq_uv.symm
      exact heq_AB.trans ih
  exact hpot_ne (hpot_const q)

/-- **Lemma `thm:BGisTree` for MPGs (`RGB2_nolineno.tex:241`)**: for any finite MPG `M` and any
MPG R-tiling `T`, the red block graph `redBlockGraph M d_out T` is a tree. -/
theorem mpg_redBlockGraph_isTree [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) (d_out : G.Dart)
    {T : Set (Sym2 V)} (hT : IsMPGRTiling M T) :
    (redBlockGraph M d_out T).IsTree :=
  redBlockGraph_isTree (hM.isSemiMPG d_out) (hT.isRTiling d_out)

end RedBlockTree

/-! ### 3. Edge-Color-Switching (ECS) and $2^N$ Coexisting `RGBTiling`s -/

section EdgeColorSwitching

variable {V : Type*}

private lemma klein_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 :=
  Prod.ext (CharTwo.add_self_eq_zero x.1) (CharTwo.add_self_eq_zero x.2)

/-- Permutation of `EdgeColor` fixing `c` and swapping the other two edge colors (e.g., swapping
`.green` and `.blue` when `c = .red`). -/
def EdgeColor.otherSwap : EdgeColor → Perm EdgeColor
  | .red => Equiv.swap .green .blue
  | .green => Equiv.swap .red .blue
  | .blue => Equiv.swap .red .green

@[simp]
theorem EdgeColor.otherSwap_self (c : EdgeColor) : c.otherSwap c = c := by
  cases c <;> decide

@[simp]
theorem EdgeColor.otherSwap_otherSwap (c d : EdgeColor) :
    c.otherSwap (c.otherSwap d) = d := by
  cases c <;> cases d <;> decide

theorem EdgeColor.otherSwap_eq_self_iff (c d : EdgeColor) :
    c.otherSwap d = d ↔ d = c := by
  cases c <;> cases d <;> decide

theorem EdgeColor.otherSwap_eq_iff (c d₁ d₂ : EdgeColor) :
    c.otherSwap d₁ = d₂ ↔ d₁ = c.otherSwap d₂ := by
  cases c <;> cases d₁ <;> cases d₂ <;> decide

theorem EdgeColor.otherSwap_toKlein_of_ne {c d : EdgeColor} (hd : d ≠ c) :
    (c.otherSwap d).toKlein = d.toKlein + c.toKlein := by
  have hd_swap : d ≠ c.otherSwap d :=
    fun h ↦ hd ((EdgeColor.otherSwap_eq_self_iff c d).mp h.symm)
  have hc_swap : c ≠ c.otherSwap d := by
    intro h
    have h' := (EdgeColor.otherSwap_eq_iff c d c).mp h.symm
    rw [EdgeColor.otherSwap_self] at h'
    exact hd h'
  have hsum :=
    (EdgeColor.toKlein_add_three_eq_zero_iff c d (c.otherSwap d)).mpr ⟨hd.symm, hd_swap, hc_swap⟩
  calc (c.otherSwap d).toKlein
      = (c.toKlein + d.toKlein + (c.otherSwap d).toKlein) + (d.toKlein + c.toKlein) := by
          rw [show (c.toKlein + d.toKlein + (c.otherSwap d).toKlein) + (d.toKlein + c.toKlein) =
            (c.otherSwap d).toKlein + ((c.toKlein + c.toKlein) + (d.toKlein + d.toKlein)) by abel,
            klein_add_self, klein_add_self, add_zero, add_zero]
    _ = d.toKlein + c.toKlein := by rw [hsum, zero_add]

/-- Transport of canal lines across equal edge sets `T₁ = T₂`. -/
def CanalLine.congr {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {T₁ T₂ : Set (Sym2 V)} (h : T₁ = T₂) :
    CanalLine M d_out T₁ ≃ CanalLine M d_out T₂ :=
  h ▸ Equiv.refl _

@[simp]
theorem CanalLine.memEdges_congr {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {T₁ T₂ : Set (Sym2 V)} (h : T₁ = T₂) (L : CanalLine M d_out T₁) (e : Sym2 V) :
    (CanalLine.congr h L).memEdges e ↔ L.memEdges e := by
  subst h; rfl

private lemma ecsSet_face_pair_ne {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (S : Set (CanalLine M d_out (T_rgb.colorSet c)))
    {d : G.Dart} (hd : ¬ M.SameFace d d_out)
    {a b : Sym2 V} (ha_e : a ∈ G.edgeSet) (hb_e : b ∈ G.edgeSet)
    (hfa : IsFaceTriangleEdge M d a) (hfb : IsFaceTriangleEdge M d b)
    (hne_col : T_rgb.color a ≠ T_rgb.color b) :
    let _ := Classical.propDecidable
    (if ∃ L ∈ S, CanalLine.memEdges L a then c.otherSwap (T_rgb.color a) else T_rgb.color a) ≠
    (if ∃ L ∈ S, CanalLine.memEdges L b then c.otherSwap (T_rgb.color b) else T_rgb.color b) := by
  classical
  by_cases ha_c : T_rgb.color a = c
  · have hnSa : ¬ ∃ L ∈ S, CanalLine.memEdges L a := fun ⟨_, _, hm⟩ ↦
      CanalLine.notMem_of_memEdges hm ((T_rgb.mem_colorSet c a).mpr ⟨ha_e, ha_c⟩)
    have hb_nc : T_rgb.color b ≠ c := fun h ↦ hne_col (ha_c.trans h.symm)
    simp only [hnSa, ↓reduceIte, ha_c]
    by_cases hSb : ∃ L ∈ S, CanalLine.memEdges L b
    · simp only [hSb, ↓reduceIte]
      intro h
      exact hb_nc (((EdgeColor.otherSwap_eq_iff c _ c).mp h.symm).trans (c.otherSwap_self))
    · simp only [hSb, ↓reduceIte]
      exact hb_nc.symm
  · by_cases hb_c : T_rgb.color b = c
    · have hnSb : ¬ ∃ L ∈ S, CanalLine.memEdges L b := fun ⟨_, _, hm⟩ ↦
        CanalLine.notMem_of_memEdges hm ((T_rgb.mem_colorSet c b).mpr ⟨hb_e, hb_c⟩)
      simp only [hnSb, ↓reduceIte, hb_c]
      by_cases hSa : ∃ L ∈ S, CanalLine.memEdges L a
      · simp only [hSa, ↓reduceIte]
        intro h
        exact ha_c (((EdgeColor.otherSwap_eq_iff c _ c).mp h).trans (c.otherSwap_self))
      · simp only [hSa, ↓reduceIte]
        exact ha_c
    · have ha_nT : a ∉ T_rgb.colorSet c := fun hm ↦ ha_c ((T_rgb.mem_colorSet c a).mp hm).2
      have hb_nT : b ∉ T_rgb.colorSet c := fun hm ↦ hb_c ((T_rgb.mem_colorSet c b).mp hm).2
      have hab : a ≠ b := fun h ↦ hne_col (congrArg T_rgb.color h)
      have hca : (canalEdgeGraph M d_out (T_rgb.colorSet c)).Adj
          ⟨a, ha_e, ha_nT⟩ ⟨b, hb_e, hb_nT⟩ :=
        ⟨fun h ↦ hab (congrArg Subtype.val h), d, hd, hfa, hfb⟩
      have hmk := ConnectedComponent.sound hca.reachable
      have hiff : (∃ L ∈ S, CanalLine.memEdges L a) ↔ (∃ L ∈ S, CanalLine.memEdges L b) :=
        ⟨fun ⟨L, hLS, _, hLa⟩ ↦ ⟨L, hLS, ⟨hb_e, hb_nT⟩, hmk.symm.trans hLa⟩,
         fun ⟨L, hLS, _, hLb⟩ ↦ ⟨L, hLS, ⟨ha_e, ha_nT⟩, hmk.trans hLb⟩⟩
      by_cases hSa : ∃ L ∈ S, CanalLine.memEdges L a
      · have hSb := hiff.mp hSa
        simp only [hSa, hSb, ↓reduceIte, ne_eq, (c.otherSwap).injective.eq_iff]
        exact hne_col
      · have hSb : ¬ ∃ L ∈ S, CanalLine.memEdges L b := fun h ↦ hSa (hiff.mpr h)
        simp only [hSa, hSb, ↓reduceIte]
        exact hne_col

/-- **Simultaneous Edge-Color-Switching (`RGBTiling.ecsSet`, `def:Edge-CS`,
`RGB2_nolineno.tex:184-186`)**: given `T_rgb : RGBTiling M d_out`, a fixed color `c : EdgeColor`,
and a set `S` of `c`-canal lines, swaps the two non-`c` colors on all edges belonging to canal
lines in `S` while leaving `T_rgb.colorSet c` unchanged. -/
noncomputable def RGBTiling.ecsSet {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (S : Set (CanalLine M d_out (T_rgb.colorSet c))) : RGBTiling M d_out where
  color e :=
    let _ := Classical.propDecidable (∃ L ∈ S, CanalLine.memEdges L e)
    if ∃ L ∈ S, CanalLine.memEdges L e then c.otherSwap (T_rgb.color e) else T_rgb.color e
  color_of_notMem e he := by
    have hnot : ¬ ∃ L ∈ S, CanalLine.memEdges L e :=
      fun ⟨_, _, hm⟩ ↦ he (CanalLine.mem_edgeSet_of_memEdges hm)
    simp only [hnot, ↓reduceIte]
    exact T_rgb.color_of_notMem e he
  inner_distinct d hd := by
    obtain ⟨hn01, hn12, hn02⟩ := T_rgb.inner_distinct d hd
    exact ⟨ecsSet_face_pair_ne T_rgb c S hd d.adj (M.facePerm d).adj
        (Or.inl rfl) (Or.inr (Or.inl rfl)) hn01,
      ecsSet_face_pair_ne T_rgb c S hd (M.facePerm d).adj ((M.facePerm ^ 2) d).adj
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hn12,
      ecsSet_face_pair_ne T_rgb c S hd d.adj ((M.facePerm ^ 2) d).adj
        (Or.inl rfl) (Or.inr (Or.inr rfl)) hn02⟩

/-- **Single-Canal-Line Edge-Color-Switching (`RGBTiling.ecs`, `def:Edge-CS`)**: exchanges the two
non-`c` edge colors along a single canal line `L` of `T_rgb.colorSet c`. -/
noncomputable def RGBTiling.ecs {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (L : CanalLine M d_out (T_rgb.colorSet c)) : RGBTiling M d_out :=
  T_rgb.ecsSet c {L}

theorem RGBTiling.ecsSet_color {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (S : Set (CanalLine M d_out (T_rgb.colorSet c))) (e : Sym2 V) :
    let _ := Classical.propDecidable (∃ L ∈ S, CanalLine.memEdges L e)
    (T_rgb.ecsSet c S).color e =
      if ∃ L ∈ S, CanalLine.memEdges L e then c.otherSwap (T_rgb.color e) else T_rgb.color e := by
  rfl

theorem RGBTiling.ecsSet_color_of_exists {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (S : Set (CanalLine M d_out (T_rgb.colorSet c))) {e : Sym2 V}
    (h : ∃ L ∈ S, CanalLine.memEdges L e) :
    (T_rgb.ecsSet c S).color e = c.otherSwap (T_rgb.color e) := by
  change (let _ := Classical.propDecidable (∃ L ∈ S, CanalLine.memEdges L e);
    if ∃ L ∈ S, CanalLine.memEdges L e then c.otherSwap (T_rgb.color e) else T_rgb.color e) = _
  simp only [h, ↓reduceIte]

theorem RGBTiling.ecsSet_color_of_not_exists {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (S : Set (CanalLine M d_out (T_rgb.colorSet c))) {e : Sym2 V}
    (h : ¬ ∃ L ∈ S, CanalLine.memEdges L e) :
    (T_rgb.ecsSet c S).color e = T_rgb.color e := by
  change (let _ := Classical.propDecidable (∃ L ∈ S, CanalLine.memEdges L e);
    if ∃ L ∈ S, CanalLine.memEdges L e then c.otherSwap (T_rgb.color e) else T_rgb.color e) = _
  simp only [h, ↓reduceIte]

theorem RGBTiling.ecs_color_of_mem {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (L : CanalLine M d_out (T_rgb.colorSet c)) {e : Sym2 V} (h : CanalLine.memEdges L e) :
    (T_rgb.ecs c L).color e = c.otherSwap (T_rgb.color e) :=
  T_rgb.ecsSet_color_of_exists c {L} ⟨L, rfl, h⟩

theorem RGBTiling.ecs_color_of_notMem {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (L : CanalLine M d_out (T_rgb.colorSet c)) {e : Sym2 V} (h : ¬ CanalLine.memEdges L e) :
    (T_rgb.ecs c L).color e = T_rgb.color e :=
  T_rgb.ecsSet_color_of_not_exists c {L} fun ⟨_, hL, hm⟩ ↦ h (hL ▸ hm)

@[simp]
theorem RGBTiling.ecsSet_colorSet_self {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (S : Set (CanalLine M d_out (T_rgb.colorSet c))) :
    (T_rgb.ecsSet c S).colorSet c = T_rgb.colorSet c := by
  ext e
  simp only [RGBTiling.mem_colorSet]
  by_cases hS : ∃ L ∈ S, CanalLine.memEdges L e
  · rw [T_rgb.ecsSet_color_of_exists c S hS, EdgeColor.otherSwap_eq_iff, EdgeColor.otherSwap_self]
  · rw [T_rgb.ecsSet_color_of_not_exists c S hS]

@[simp]
theorem RGBTiling.ecs_colorSet_self {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (L : CanalLine M d_out (T_rgb.colorSet c)) :
    (T_rgb.ecs c L).colorSet c = T_rgb.colorSet c :=
  T_rgb.ecsSet_colorSet_self c {L}

/-- `RGBTiling.ecs` is an involution: performing ECS twice on the same canal line `L` restores the
original `RGBTiling`. -/
@[simp]
theorem RGBTiling.ecs_ecs_self {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (L : CanalLine M d_out (T_rgb.colorSet c)) :
    (T_rgb.ecs c L).ecs c (CanalLine.congr (T_rgb.ecs_colorSet_self c L).symm L) = T_rgb := by
  ext e he
  let L' := CanalLine.congr (T_rgb.ecs_colorSet_self c L).symm L
  by_cases hm : CanalLine.memEdges L e
  · have hm' : CanalLine.memEdges L' e := (CanalLine.memEdges_congr _ L e).mpr hm
    rw [(T_rgb.ecs c L).ecs_color_of_mem c L' hm', T_rgb.ecs_color_of_mem c L hm,
      EdgeColor.otherSwap_otherSwap]
  · have hm' : ¬ CanalLine.memEdges L' e := fun h ↦ hm ((CanalLine.memEdges_congr _ L e).mp h)
    rw [(T_rgb.ecs c L).ecs_color_of_notMem c L' hm', T_rgb.ecs_color_of_notMem c L hm]

/-- Performing ECS simultaneously on **all** `c`-canal lines (`S = Set.univ`) produces the global
synonym `T_rgb.permute c.otherSwap` (`Example 10.10`, `RGB2_nolineno.tex:322-329`). -/
theorem RGBTiling.ecsSet_univ_eq_permute_otherSwap {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} (T_rgb : RGBTiling M d_out) (c : EdgeColor) :
    T_rgb.ecsSet c Set.univ = T_rgb.permute c.otherSwap := by
  let U : Set (CanalLine M d_out (T_rgb.colorSet c)) := Set.univ
  ext e he
  rw [RGBTiling.permute_color_of_mem _ _ he]
  by_cases hc : T_rgb.color e = c
  · have hnot : ¬ ∃ L ∈ U, CanalLine.memEdges L e := fun ⟨_, _, hm⟩ ↦
      CanalLine.notMem_of_memEdges hm ((T_rgb.mem_colorSet c e).mpr ⟨he, hc⟩)
    rw [T_rgb.ecsSet_color_of_not_exists c U hnot, hc, EdgeColor.otherSwap_self]
  · have hnT : e ∉ T_rgb.colorSet c := fun h ↦ hc ((T_rgb.mem_colorSet c e).mp h).2
    have hmem : ∃ L ∈ U, CanalLine.memEdges L e :=
      ⟨(canalEdgeGraph M d_out (T_rgb.colorSet c)).connectedComponentMk ⟨e, he, hnT⟩,
        Set.mem_univ _, ⟨he, hnT⟩, rfl⟩
    exact T_rgb.ecsSet_color_of_exists c U hmem

private lemma face_distinct_of_ne {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) {d : G.Dart} (hd : ¬ M.SameFace d d_out)
    {a b : Sym2 V} (hab : a ≠ b)
    (hfa : IsFaceTriangleEdge M d a) (hfb : IsFaceTriangleEdge M d b) :
    T_rgb.color a ≠ T_rgb.color b := by
  obtain ⟨h01, h12, h02⟩ := T_rgb.inner_distinct d hd
  rcases hfa with rfl | rfl | rfl <;> rcases hfb with h | h | h
  · exact (hab h.symm).elim
  · rw [h]; exact h01
  · rw [h]; exact h02
  · rw [h]; exact h01.symm
  · exact (hab h.symm).elim
  · rw [h]; exact h12
  · rw [h]; exact h02.symm
  · rw [h]; exact h12.symm
  · exact (hab h.symm).elim

/-- Two `RGBTiling`s with the same `c`-color set `T` agree or differ uniformly along each canal
line `L : CanalLine M d_out T`. -/
private lemma color_eq_const_on_canalLine {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {T : Set (Sym2 V)} {c : EdgeColor}
    {T₁ T₂ : RGBTiling M d_out} (hT₁ : T₁.colorSet c = T) (hT₂ : T₂.colorSet c = T)
    {x y : NonTEdge G T} (hr : (canalEdgeGraph M d_out T).Reachable x y) :
    (T₁.color x.1 = T₂.color x.1) ↔ (T₁.color y.1 = T₂.color y.1) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | @cons a b _ hab _ ih =>
    refine Iff.trans ?_ ih
    obtain ⟨hne_ab, d, hd, hfa, hfb⟩ := hab
    have hab_val : a.1 ≠ b.1 := fun h ↦ hne_ab (Subtype.ext h)
    have h1_ne : T₁.color a.1 ≠ T₁.color b.1 := face_distinct_of_ne T₁ hd hab_val hfa hfb
    have h2_ne : T₂.color a.1 ≠ T₂.color b.1 := face_distinct_of_ne T₂ hd hab_val hfa hfb
    have ha1_nc : T₁.color a.1 ≠ c :=
      fun hc ↦ a.2.2 (hT₁ ▸ (T₁.mem_colorSet c a.1).mpr ⟨a.2.1, hc⟩)
    have hb1_nc : T₁.color b.1 ≠ c :=
      fun hc ↦ b.2.2 (hT₁ ▸ (T₁.mem_colorSet c b.1).mpr ⟨b.2.1, hc⟩)
    have ha2_nc : T₂.color a.1 ≠ c :=
      fun hc ↦ a.2.2 (hT₂ ▸ (T₂.mem_colorSet c a.1).mpr ⟨a.2.1, hc⟩)
    have hb2_nc : T₂.color b.1 ≠ c :=
      fun hc ↦ b.2.2 (hT₂ ▸ (T₂.mem_colorSet c b.1).mpr ⟨b.2.1, hc⟩)
    revert h1_ne h2_ne ha1_nc hb1_nc ha2_nc hb2_nc
    cases T₁.color a.1 <;> cases T₁.color b.1 <;>
      cases T₂.color a.1 <;> cases T₂.color b.1 <;> cases c <;> decide

private noncomputable def rgbTilingWithColorSetSelfEquiv {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} (T₀ : RGBTiling M d_out) (c : EdgeColor) :
    (CanalLine M d_out (T₀.colorSet c) → Bool) ≃
      {T_rgb : RGBTiling M d_out // T_rgb.colorSet c = T₀.colorSet c} := by
  classical
  let toTiling (f : CanalLine M d_out (T₀.colorSet c) → Bool) :
      {T_rgb : RGBTiling M d_out // T_rgb.colorSet c = T₀.colorSet c} :=
    ⟨T₀.ecsSet c {L | f L = true}, T₀.ecsSet_colorSet_self c _⟩
  let toDiff (X : {T_rgb : RGBTiling M d_out // T_rgb.colorSet c = T₀.colorSet c}) :
      CanalLine M d_out (T₀.colorSet c) → Bool :=
    Quot.lift (fun x : NonTEdge G (T₀.colorSet c) ↦ decide (T₀.color x.1 ≠ X.1.color x.1))
      fun _ _ hr ↦ decide_eq_decide.mpr (not_congr (color_eq_const_on_canalLine rfl X.2 hr))
  refine
    { toFun := toTiling
      invFun := toDiff
      left_inv := fun f ↦ by
        ext L
        induction L using ConnectedComponent.ind with | h x =>
        change decide (T₀.color x.1 ≠ (T₀.ecsSet c {L' | f L' = true}).color x.1) =
          f ((canalEdgeGraph M d_out (T₀.colorSet c)).connectedComponentMk x)
        have hx_nc : T₀.color x.1 ≠ c :=
          fun hc ↦ x.2.2 ((T₀.mem_colorSet c x.1).mpr ⟨x.2.1, hc⟩)
        let Lx := (canalEdgeGraph M d_out (T₀.colorSet c)).connectedComponentMk x
        have hmem_iff : (∃ L' ∈ {L' | f L' = true}, CanalLine.memEdges L' x.1) ↔ f Lx = true := by
          constructor
          · rintro ⟨L', hL'f, _, rfl⟩; exact hL'f
          · intro hfx; exact ⟨Lx, hfx, x.2, rfl⟩
        by_cases hfx : f Lx = true
        · rw [T₀.ecsSet_color_of_exists c _ (hmem_iff.mpr hfx), hfx, decide_eq_true_eq]
          exact fun heq ↦ hx_nc ((EdgeColor.otherSwap_eq_self_iff c _).mp heq.symm)
        · have hnot : ¬ ∃ L' ∈ {L' | f L' = true}, CanalLine.memEdges L' x.1 :=
            fun hm ↦ hfx (hmem_iff.mp hm)
          rw [T₀.ecsSet_color_of_not_exists c _ hnot, Bool.eq_false_iff.mpr hfx]
          simp
      right_inv := fun ⟨T₁, hT₁⟩ ↦ by
        apply Subtype.ext
        ext e he
        dsimp only [toTiling]
        by_cases heT : e ∈ T₀.colorSet c
        · have hc0 : T₀.color e = c := ((T₀.mem_colorSet c e).mp heT).2
          have hc1 : T₁.color e = c := ((T₁.mem_colorSet c e).mp (hT₁.symm ▸ heT)).2
          have hnot : ¬ ∃ L' ∈ {L' | toDiff ⟨T₁, hT₁⟩ L' = true}, CanalLine.memEdges L' e :=
            fun ⟨_, _, hm⟩ ↦ CanalLine.notMem_of_memEdges hm heT
          rw [T₀.ecsSet_color_of_not_exists c _ hnot, hc0, hc1]
        · have hc0_ne : T₀.color e ≠ c := fun hc ↦ heT ((T₀.mem_colorSet c e).mpr ⟨he, hc⟩)
          have hc1_ne : T₁.color e ≠ c :=
            fun hc ↦ heT (hT₁ ▸ (T₁.mem_colorSet c e).mpr ⟨he, hc⟩)
          let Le := (canalEdgeGraph M d_out (T₀.colorSet c)).connectedComponentMk ⟨e, he, heT⟩
          have hiff : (∃ L' ∈ {L' | toDiff ⟨T₁, hT₁⟩ L' = true}, CanalLine.memEdges L' e) ↔
              T₀.color e ≠ T₁.color e :=
            ⟨fun ⟨_, hL'd, _, rfl⟩ ↦ of_decide_eq_true hL'd,
             fun hne_col ↦ ⟨Le, decide_eq_true hne_col, ⟨he, heT⟩, rfl⟩⟩
          by_cases hne_col : T₀.color e ≠ T₁.color e
          · rw [T₀.ecsSet_color_of_exists c _ (hiff.mpr hne_col)]
            revert hc0_ne hc1_ne hne_col
            rcases c with _ | _ | _ <;> cases T₀.color e <;> cases T₁.color e <;> decide
          · push Not at hne_col
            have hnot : ¬ ∃ L' ∈ {L' | toDiff ⟨T₁, hT₁⟩ L' = true}, CanalLine.memEdges L' e :=
              fun hm ↦ (hiff.mp hm) hne_col
            rw [T₀.ecsSet_color_of_not_exists c _ hnot, hne_col] }

/-- **Explicit Bijection for the $2^N$ Coexisting `RGBTiling`s Theorem
(`RGB2_nolineno.tex:334`)**: for any `IsRTilingStar M d_out T` on a finite $n$-semi-MPG `(M, d_out)`
and any `c : EdgeColor`, the coexisting `RGBTiling`s with `colorSet c = T` are in explicit
bijection with `(CanalLine M d_out T → Bool)`. -/
noncomputable def rgbTilingWithColorSetEquiv [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    (c : EdgeColor) {T : Set (Sym2 V)} (hT : IsRTilingStar M d_out T) :
    (CanalLine M d_out T → Bool) ≃ {T_rgb : RGBTiling M d_out // T_rgb.colorSet c = T} :=
  let T₀ := (hM.exists_rgbTiling_extending c hT).choose
  have hT₀ : T₀.colorSet c = T := (hM.exists_rgbTiling_extending c hT).choose_spec
  hT₀ ▸ rgbTilingWithColorSetSelfEquiv T₀ c

/-- **`2^N` Coexisting `RGBTiling`s Theorem (`Nat.card` form, `RGB2_nolineno.tex:334`)**: for any
`IsRTilingStar M d_out T` on a finite $n$-semi-MPG `(M, d_out)`, the number of `RGBTiling M d_out`
with `colorSet c = T` equals `2 ^ Nat.card (CanalLine M d_out T)`. -/
theorem natCard_rgbTiling_with_colorSet_eq [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    (c : EdgeColor) {T : Set (Sym2 V)} (hT : IsRTilingStar M d_out T) :
    Nat.card {T_rgb : RGBTiling M d_out // T_rgb.colorSet c = T} =
      2 ^ Nat.card (CanalLine M d_out T) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (CanalLine M d_out T)
  rw [← Nat.card_congr (rgbTilingWithColorSetEquiv hM c hT), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]

/-- **`2^N` Coexisting `RGBTiling`s Theorem (`Set.ncard` form, `RGB2_nolineno.tex:334`)**: for any
`IsRTilingStar M d_out T` on a finite $n$-semi-MPG `(M, d_out)`, the set of `RGBTiling M d_out`
having `colorSet c = T` has cardinality `2 ^ Nat.card (CanalLine M d_out T)`. -/
theorem ncard_rgbTiling_with_colorSet_eq [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n)
    (c : EdgeColor) {T : Set (Sym2 V)} (hT : IsRTilingStar M d_out T) :
    {T_rgb : RGBTiling M d_out | T_rgb.colorSet c = T}.ncard =
      2 ^ Nat.card (CanalLine M d_out T) := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_rgbTiling_with_colorSet_eq hM c hT

theorem RGBTiling.ecs_def {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (L : CanalLine M d_out (T_rgb.colorSet c)) :
    T_rgb.ecs c L = T_rgb.ecsSet c {L} := by rfl

@[simp] theorem EdgeColor.otherSwap_red_green : EdgeColor.red.otherSwap .green = .blue := by decide
@[simp] theorem EdgeColor.otherSwap_red_blue : EdgeColor.red.otherSwap .blue = .green := by decide
@[simp] theorem EdgeColor.otherSwap_green_red : EdgeColor.green.otherSwap .red = .blue := by decide
@[simp] theorem EdgeColor.otherSwap_green_blue : EdgeColor.green.otherSwap .blue = .red := by decide
@[simp] theorem EdgeColor.otherSwap_blue_red : EdgeColor.blue.otherSwap .red = .green := by decide
@[simp] theorem EdgeColor.otherSwap_blue_green : EdgeColor.blue.otherSwap .green = .red := by decide

/-- Elementary step of `RGBTiling` congruence (`RGB2_nolineno.tex:265`): either a single-canal-line
ECS step or a global synonym permutation of `EdgeColor`. -/
def RGBTiling.CongruenceStep {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T₁ T₂ : RGBTiling M d_out) : Prop :=
  (∃ (c : EdgeColor) (L : CanalLine M d_out (T₁.colorSet c)), T₂ = T₁.ecs c L) ∨
    RGBTiling.IsSynonym T₁ T₂

@[simp]
theorem RGBTiling.congruenceStep_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T₁ T₂ : RGBTiling M d_out) :
    RGBTiling.CongruenceStep T₁ T₂ ↔
      (∃ (c : EdgeColor) (L : CanalLine M d_out (T₁.colorSet c)), T₂ = T₁.ecs c L) ∨
        RGBTiling.IsSynonym T₁ T₂ := Iff.rfl

/-- **Congruence of `RGBTiling`s (`T₁ ≅ T₂`, `RGB2_nolineno.tex:265`)**: reflexive-transitive
closure of single-step ECS and synonym permutations. -/
def RGBTiling.IsCongruent {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T₁ T₂ : RGBTiling M d_out) : Prop :=
  Relation.ReflTransGen RGBTiling.CongruenceStep T₁ T₂

@[simp]
theorem RGBTiling.isCongruent_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T₁ T₂ : RGBTiling M d_out) :
    RGBTiling.IsCongruent T₁ T₂ ↔
      Relation.ReflTransGen RGBTiling.CongruenceStep T₁ T₂ := Iff.rfl

private lemma permute_permute_eq {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) (σ₁ σ₂ : Perm EdgeColor) :
    (T.permute σ₁).permute σ₂ = T.permute (σ₂ * σ₁) := by
  ext e he
  rw [RGBTiling.permute_color_of_mem _ _ he, RGBTiling.permute_color_of_mem _ _ he,
    RGBTiling.permute_color_of_mem _ _ he, Perm.mul_apply]

private lemma permute_one_eq {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling M d_out) : T.permute 1 = T := by
  ext e he
  rw [RGBTiling.permute_color_of_mem _ _ he, Perm.one_apply]

theorem RGBTiling.CongruenceStep.symm {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {T₁ T₂ : RGBTiling M d_out} (h : RGBTiling.CongruenceStep T₁ T₂) :
    RGBTiling.CongruenceStep T₂ T₁ := by
  rcases h with ⟨c, L, rfl⟩ | hsyn
  · exact Or.inl ⟨c, CanalLine.congr (T₁.ecs_colorSet_self c L).symm L,
      (T₁.ecs_ecs_self c L).symm⟩
  · obtain ⟨σ, rfl⟩ := (RGBTiling.isSynonym_iff T₁ T₂).mp hsyn
    refine Or.inr ((RGBTiling.isSynonym_iff _ _).mpr ⟨σ⁻¹, ?_⟩)
    rw [permute_permute_eq, inv_mul_cancel, permute_one_eq]

/-- `RGBTiling.IsCongruent` is an equivalence relation on `RGBTiling M d_out`. -/
theorem RGBTiling.IsCongruent.equivalence {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart} :
    Equivalence (@RGBTiling.IsCongruent V G M d_out) where
  refl _ := .refl
  symm h := by
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih
  trans h₁ h₂ := h₁.trans h₂

theorem RGBTiling.isCongruent_ecs {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (L : CanalLine M d_out (T_rgb.colorSet c)) :
    RGBTiling.IsCongruent T_rgb (T_rgb.ecs c L) :=
  Relation.ReflTransGen.single (Or.inl ⟨c, L, rfl⟩)

theorem RGBTiling.isCongruent_of_isSynonym {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {T₁ T₂ : RGBTiling M d_out} (h : RGBTiling.IsSynonym T₁ T₂) :
    RGBTiling.IsCongruent T₁ T₂ :=
  Relation.ReflTransGen.single (Or.inr h)

/-- Every `RGBTiling` obtained by simultaneous ECS on any set `S` of `c`-canal lines on a finite
planar map is congruent to the original `RGBTiling`. -/
theorem RGBTiling.isCongruent_ecsSet [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} (T_rgb : RGBTiling M d_out) (c : EdgeColor)
    (S : Set (CanalLine M d_out (T_rgb.colorSet c))) :
    RGBTiling.IsCongruent T_rgb (T_rgb.ecsSet c S) := by
  classical
  let α := CanalLine M d_out (T_rgb.colorSet c)
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite α
  let F : Finset α := S.toFinset
  have hS_eq : S = (↑F : Set α) := S.coe_toFinset.symm
  rw [hS_eq]
  clear hS_eq
  induction F using Finset.induction_on with
  | empty =>
    have hemp : T_rgb.ecsSet c (↑(∅ : Finset α) : Set α) = T_rgb := by
      ext e he
      exact T_rgb.ecsSet_color_of_not_exists c _ (by simp)
    rw [hemp]
    exact .refl
  | @insert L₀ F₀ hnotMem ih =>
    let T_prev := T_rgb.ecsSet c (↑F₀ : Set α)
    have hcol_eq : T_prev.colorSet c = T_rgb.colorSet c := T_rgb.ecsSet_colorSet_self c _
    let L₀' := CanalLine.congr hcol_eq.symm L₀
    have hstep_eq : T_rgb.ecsSet c (↑(insert L₀ F₀) : Set α) = T_prev.ecs c L₀' := by
      ext e he
      have hor : (∃ L ∈ (↑(insert L₀ F₀) : Set α), CanalLine.memEdges L e) ↔
          CanalLine.memEdges L₀ e ∨ ∃ L ∈ (↑F₀ : Set α), CanalLine.memEdges L e := by
        simp only [Finset.coe_insert, Set.mem_insert_iff, exists_eq_or_imp]
      have hdisj : ¬ (CanalLine.memEdges L₀ e ∧
          ∃ L ∈ (↑F₀ : Set α), CanalLine.memEdges L e) := by
        rintro ⟨hm₀, L, hLF, hmL⟩
        exact hnotMem (CanalLine.eq_of_memEdges hm₀ hmL ▸ Finset.mem_coe.mp hLF)
      by_cases hm₀ : CanalLine.memEdges L₀ e <;>
        by_cases hmF : ∃ L ∈ (↑F₀ : Set α), CanalLine.memEdges L e
      · exact (hdisj ⟨hm₀, hmF⟩).elim
      · have hm₀' : CanalLine.memEdges L₀' e := (CanalLine.memEdges_congr _ L₀ e).mpr hm₀
        rw [T_rgb.ecsSet_color_of_exists c _ (hor.mpr (Or.inl hm₀)),
          T_prev.ecs_color_of_mem c L₀' hm₀', T_rgb.ecsSet_color_of_not_exists c _ hmF]
      · have hm₀' : ¬ CanalLine.memEdges L₀' e :=
          fun h ↦ hm₀ ((CanalLine.memEdges_congr _ L₀ e).mp h)
        rw [T_rgb.ecsSet_color_of_exists c _ (hor.mpr (Or.inr hmF)),
          T_prev.ecs_color_of_notMem c L₀' hm₀', T_rgb.ecsSet_color_of_exists c _ hmF]
      · have hm₀' : ¬ CanalLine.memEdges L₀' e :=
          fun h ↦ hm₀ ((CanalLine.memEdges_congr _ L₀ e).mp h)
        have hnins : ¬ ∃ L ∈ (↑(insert L₀ F₀) : Set α), CanalLine.memEdges L e :=
          fun h ↦ (hor.mp h).elim hm₀ hmF
        rw [T_rgb.ecsSet_color_of_not_exists c _ hnins,
          T_prev.ecs_color_of_notMem c L₀' hm₀', T_rgb.ecsSet_color_of_not_exists c _ hmF]
    rw [hstep_eq]
    exact ih.trans (T_prev.isCongruent_ecs c L₀')

end EdgeColorSwitching

/-! ### 4. Vertex-Color-Switching and Observations (V)/(E) -/

section VCSAndDuality

variable {V : Type*}

private lemma klein_neg_eq (x : ZMod 2 × ZMod 2) : -x = x :=
  Prod.ext (CharTwo.neg_eq x.1) (CharTwo.neg_eq x.2)

private lemma klein_sub_eq_add (x y : ZMod 2 × ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, klein_neg_eq]

private lemma zmod2_or (z : ZMod 2) : z = 0 ∨ z = 1 := by
  match z with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

/-- **Simultaneous Vertex-Color-Switching (`vcsSetColoring`)**: given a proper `4`-coloring `C` on
an $n$-semi-MPG `(M, d_out)`, a color `c : EdgeColor`, and a set `B` of `c`-connected blocks of
`T_rgb := hM.rgbTilingOfColoringFour C`, adds `c.toKlein` to `fin4EquivKlein (C v)` on all vertices
whose `c`-block lies in `B` (e.g., swapping `1 ↔ 3` and `2 ↔ 4` on `B` when `c = .red`). -/
noncomputable def vcsSetColoring {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart} {n : ℕ}
    (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4)) (c : EdgeColor)
    (B : Set (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent) :
    G.Coloring (Fin 4) := by
  classical
  let T_rgb := hM.rgbTilingOfColoringFour C
  let T := T_rgb.colorSet c
  let shift (v : V) : ZMod 2 × ZMod 2 :=
    if (edgeSubgraph G T).connectedComponentMk v ∈ B then c.toKlein else 0
  refine Coloring.mk (fun v ↦ fin4EquivKlein.symm (fin4EquivKlein (C v) + shift v)) ?_
  intro u v huv heq
  have hklein_eq : fin4EquivKlein (C u) + shift u = fin4EquivKlein (C v) + shift v :=
    fin4EquivKlein.symm.injective heq
  by_cases hsame : ((edgeSubgraph G T).connectedComponentMk u ∈ B) ↔
      ((edgeSubgraph G T).connectedComponentMk v ∈ B)
  · have hsh : shift u = shift v := by
      dsimp only [shift]
      by_cases hu : (edgeSubgraph G T).connectedComponentMk u ∈ B
      · simp only [hu, hsame.mp hu, ↓reduceIte]
      · have hv : (edgeSubgraph G T).connectedComponentMk v ∉ B := fun h ↦ hu (hsame.mpr h)
        simp only [hu, hv, ↓reduceIte]
    rw [hsh] at hklein_eq
    exact C.valid huv (fin4EquivKlein.injective (add_right_cancel hklein_eq))
  · have hnotT : s(u, v) ∉ T := fun hm ↦
      hsame (by rw [ConnectedComponent.sound (Adj.reachable (edgeSubgraph_adj.mpr ⟨huv, hm⟩))])
    have hcol_ne : T_rgb.color s(u, v) ≠ c :=
      fun hc ↦ hnotT ((T_rgb.mem_colorSet c s(u, v)).mpr ⟨huv, hc⟩)
    have hsh_diff : shift v + shift u = c.toKlein := by
      dsimp only [shift]
      by_cases hu : (edgeSubgraph G T).connectedComponentMk u ∈ B
      · have hv : (edgeSubgraph G T).connectedComponentMk v ∉ B :=
          fun h ↦ hsame ⟨fun _ ↦ h, fun _ ↦ hu⟩
        simp only [hu, hv, ↓reduceIte, zero_add]
      · have hv : (edgeSubgraph G T).connectedComponentMk v ∈ B :=
          Decidable.byContradiction fun h ↦ hsame ⟨fun h' ↦ (hu h').elim, fun h' ↦ (h h').elim⟩
        simp only [hu, hv, ↓reduceIte, add_zero]
    have hdiff_c : fin4EquivKlein (C v) - fin4EquivKlein (C u) = c.toKlein := by
      rw [klein_sub_eq_add]
      calc fin4EquivKlein (C v) + fin4EquivKlein (C u)
          = ((fin4EquivKlein (C v) + shift v) + (fin4EquivKlein (C u) + shift u)) +
              (shift v + shift u) := by
                rw [show ((fin4EquivKlein (C v) + shift v) + (fin4EquivKlein (C u) + shift u)) +
                  (shift v + shift u) = (fin4EquivKlein (C v) + fin4EquivKlein (C u)) +
                  ((shift v + shift v) + (shift u + shift u)) by abel,
                  klein_add_self, klein_add_self, add_zero, add_zero]
        _ = c.toKlein := by rw [← hklein_eq, klein_add_self, zero_add, hsh_diff]
    have htk := hM.rgbTilingOfColoringFour_toKlein C huv
    rw [hdiff_c] at htk
    exact hcol_ne (EdgeColor.toKlein_injective htk)

/-- **Single-Block Vertex-Color-Switching (`vcsColoring`)**: performs VCS on a single `c`-connected
component `K`. -/
noncomputable def vcsColoring {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart} {n : ℕ}
    (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4)) (c : EdgeColor)
    (K : (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent) :
    G.Coloring (Fin 4) :=
  vcsSetColoring hM C c {K}

theorem vcsSetColoring_toKlein_of_mem {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart} {n : ℕ}
    (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4)) (c : EdgeColor)
    (B : Set (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent)
    {v : V}
    (hv : (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk v ∈ B) :
    fin4EquivKlein (vcsSetColoring hM C c B v) = fin4EquivKlein (C v) + c.toKlein := by
  dsimp only [vcsSetColoring, Coloring.mk]
  change fin4EquivKlein (fin4EquivKlein.symm _) = _
  rw [fin4EquivKlein.apply_symm_apply]
  simp only [hv, ↓reduceIte]

theorem vcsSetColoring_toKlein_of_notMem {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {n : ℕ} (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4)) (c : EdgeColor)
    (B : Set (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent)
    {v : V}
    (hv : (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk v ∉ B) :
    fin4EquivKlein (vcsSetColoring hM C c B v) = fin4EquivKlein (C v) := by
  dsimp only [vcsSetColoring, Coloring.mk]
  change fin4EquivKlein (fin4EquivKlein.symm _) = _
  rw [fin4EquivKlein.apply_symm_apply]
  simp only [hv, ↓reduceIte, add_zero]

@[simp]
theorem vcsSetColoring_apply_of_notMem {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {n : ℕ} (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4)) (c : EdgeColor)
    (B : Set (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent)
    {v : V}
    (hv : (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk v ∉ B) :
    vcsSetColoring hM C c B v = C v :=
  fin4EquivKlein.injective (vcsSetColoring_toKlein_of_notMem hM C c B hv)

theorem vcsColoring_def {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart} {n : ℕ}
    (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4)) (c : EdgeColor)
    (K : (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent) :
    vcsColoring hM C c K = vcsSetColoring hM C c {K} := by rfl

theorem vcsColoring_toKlein_of_mem {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {n : ℕ} (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4)) (c : EdgeColor)
    (K : (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent)
    {v : V}
    (hv : (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk v = K) :
    fin4EquivKlein (vcsColoring hM C c K v) = fin4EquivKlein (C v) + c.toKlein := by
  rw [vcsColoring_def]
  exact vcsSetColoring_toKlein_of_mem hM C c {K} hv

theorem vcsColoring_apply_of_notMem {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    {n : ℕ} (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4)) (c : EdgeColor)
    (K : (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent)
    {v : V}
    (hv : (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk v ≠ K) :
    vcsColoring hM C c K v = C v := by
  rw [vcsColoring_def]
  exact vcsSetColoring_apply_of_notMem hM C c {K} hv

/-- **Master VCS–ECS Bridge Theorem**: performing VCS on any set `B` of `c`-connected blocks
induces the exact same `RGBTiling` as performing ECS on the boundary canal lines separating `B`
from `Bᶜ` in `redBlockGraph`. -/
theorem rgbTilingOfColoringFour_vcsSetColoring {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4))
    (c : EdgeColor)
    (B : Set (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent) :
    let T_rgb := hM.rgbTilingOfColoringFour C
    let hT := T_rgb.isRTiling_colorSet c
    hM.rgbTilingOfColoringFour (vcsSetColoring hM C c B) =
      T_rgb.ecsSet c
        {L | ∃ C₁ ∈ B, ∃ C₂ ∉ B, CanalLine.bankPair hM hT L = s(C₁, C₂)} := by
  intro T_rgb hT
  ext e he
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := he
  apply EdgeColor.toKlein_injective
  rw [hM.rgbTilingOfColoringFour_toKlein _ huv]
  let Cu := (edgeSubgraph G (T_rgb.colorSet c)).connectedComponentMk u
  let Cv := (edgeSubgraph G (T_rgb.colorSet c)).connectedComponentMk v
  let S := {L | ∃ C₁ ∈ B, ∃ C₂ ∉ B, CanalLine.bankPair hM hT L = s(C₁, C₂)}
  by_cases heT : s(u, v) ∈ T_rgb.colorSet c
  · have hmk : Cu = Cv :=
      ConnectedComponent.sound (Adj.reachable (edgeSubgraph_adj.mpr ⟨huv, heT⟩))
    have hnotL : ¬ ∃ L ∈ S, CanalLine.memEdges L s(u, v) :=
      fun ⟨_, _, hm⟩ ↦ CanalLine.notMem_of_memEdges hm heT
    rw [T_rgb.ecsSet_color_of_not_exists c S hnotL]
    by_cases hu : Cu ∈ B
    · have hv : Cv ∈ B := hmk ▸ hu
      rw [vcsSetColoring_toKlein_of_mem hM C c B hu, vcsSetColoring_toKlein_of_mem hM C c B hv,
        add_sub_add_right_eq_sub, hM.rgbTilingOfColoringFour_toKlein C huv]
    · have hv : Cv ∉ B := hmk ▸ hu
      rw [vcsSetColoring_toKlein_of_notMem hM C c B hu,
        vcsSetColoring_toKlein_of_notMem hM C c B hv,
        hM.rgbTilingOfColoringFour_toKlein C huv]
  · have hcol_ne : T_rgb.color s(u, v) ≠ c :=
      fun hc ↦ heT ((T_rgb.mem_colorSet c s(u, v)).mpr ⟨huv, hc⟩)
    let L₀ : CanalLine M d_out (T_rgb.colorSet c) :=
      (canalEdgeGraph M d_out (T_rgb.colorSet c)).connectedComponentMk ⟨s(u, v), huv, heT⟩
    have hm₀ : CanalLine.memEdges L₀ s(u, v) := (CanalLine.memEdges_iff L₀ _).mpr ⟨⟨huv, heT⟩, rfl⟩
    have hbp₀ : CanalLine.bankPair hM hT L₀ = s(Cu, Cv) :=
      CanalLine.bankPair_eq_of_memEdges hM hT hm₀
    have hS_iff : (∃ L ∈ S, CanalLine.memEdges L s(u, v)) ↔
        ((Cu ∈ B ∧ Cv ∉ B) ∨ (Cu ∉ B ∧ Cv ∈ B)) := by
      constructor
      · rintro ⟨L, ⟨C₁, hC₁, C₂, hC₂, hbp⟩, hm⟩
        rw [CanalLine.eq_of_memEdges hm hm₀, hbp₀] at hbp
        rcases Sym2.eq_iff.mp hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hC₁, hC₂⟩
        · exact Or.inr ⟨hC₂, hC₁⟩
      · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · exact ⟨L₀, ⟨Cu, hu, Cv, hv, hbp₀⟩, hm₀⟩
        · exact ⟨L₀, ⟨Cv, hv, Cu, hu, hbp₀.trans Sym2.eq_swap⟩, hm₀⟩
    by_cases hu : Cu ∈ B <;> by_cases hv : Cv ∈ B
    · have hnS : ¬ ∃ L ∈ S, CanalLine.memEdges L s(u, v) := by rw [hS_iff]; simp [hu, hv]
      rw [T_rgb.ecsSet_color_of_not_exists c S hnS,
        vcsSetColoring_toKlein_of_mem hM C c B hv, vcsSetColoring_toKlein_of_mem hM C c B hu,
        add_sub_add_right_eq_sub, hM.rgbTilingOfColoringFour_toKlein C huv]
    · rw [T_rgb.ecsSet_color_of_exists c S (hS_iff.mpr (Or.inl ⟨hu, hv⟩)),
        vcsSetColoring_toKlein_of_notMem hM C c B hv, vcsSetColoring_toKlein_of_mem hM C c B hu,
        EdgeColor.otherSwap_toKlein_of_ne hcol_ne,
        hM.rgbTilingOfColoringFour_toKlein C huv, klein_sub_eq_add, klein_sub_eq_add]
      abel
    · rw [T_rgb.ecsSet_color_of_exists c S (hS_iff.mpr (Or.inr ⟨hu, hv⟩)),
        vcsSetColoring_toKlein_of_mem hM C c B hv, vcsSetColoring_toKlein_of_notMem hM C c B hu,
        EdgeColor.otherSwap_toKlein_of_ne hcol_ne,
        hM.rgbTilingOfColoringFour_toKlein C huv, klein_sub_eq_add, klein_sub_eq_add]
      abel
    · have hnS : ¬ ∃ L ∈ S, CanalLine.memEdges L s(u, v) := by rw [hS_iff]; simp [hu, hv]
      rw [T_rgb.ecsSet_color_of_not_exists c S hnS,
        vcsSetColoring_toKlein_of_notMem hM C c B hv,
        vcsSetColoring_toKlein_of_notMem hM C c B hu,
        hM.rgbTilingOfColoringFour_toKlein C huv]

/-- **Observation (V) (`RGB2_nolineno.tex:235, 251`)**: performing VCS on a single `c`-connected
block `K` induces the exact same `RGBTiling` as performing simultaneous ECS on all canal lines
incident to `K` in `redBlockGraph`. -/
theorem vcs_eq_ecsSet_incident [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4))
    (c : EdgeColor)
    (K : (edgeSubgraph G ((hM.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent) :
    let T_rgb := hM.rgbTilingOfColoringFour C
    let hT := T_rgb.isRTiling_colorSet c
    hM.rgbTilingOfColoringFour (vcsColoring hM C c K) =
      T_rgb.ecsSet c {L | K ∈ CanalLine.bankPair hM hT L} := by
  intro T_rgb hT
  rw [vcsColoring, rgbTilingOfColoringFour_vcsSetColoring]
  congr 1
  ext L
  change (∃ C₁ ∈ ({K} : Set _), ∃ C₂ ∉ ({K} : Set _), CanalLine.bankPair hM hT L = s(C₁, C₂)) ↔
    K ∈ CanalLine.bankPair hM hT L
  simp only [Set.mem_singleton_iff, exists_eq_left]
  obtain ⟨u, v, _, _, hbp⟩ := CanalLine.exists_memEdges_of_bankPair hM hT L
  have hnd := CanalLine.bankPair_not_isDiag hM hT L
  rw [hbp, Sym2.mk_isDiag_iff] at hnd
  rw [hbp, Sym2.mem_iff]
  constructor
  · rintro ⟨C₂, _, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, Ne.symm hnd, rfl⟩
    · exact ⟨_, hnd, Sym2.eq_swap⟩

/-- **Observation (E) (`RGB2_nolineno.tex:236, 252`)**: because `redBlockGraph` is a tree, deleting
canal link `L` splits the `c`-blocks into two sides `{K | L.blockPotential K = b}` (`b ∈ ZMod 2`),
and performing VCS on all blocks on side `b` induces `T_rgb.ecs c L`. -/
theorem ecs_eq_vcsSet_side [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4))
    (c : EdgeColor)
    (L : CanalLine M d_out ((hM.rgbTilingOfColoringFour C).colorSet c))
    (b : ZMod 2) :
    let T_rgb := hM.rgbTilingOfColoringFour C
    let hT := T_rgb.isRTiling_colorSet c
    hM.rgbTilingOfColoringFour
      (vcsSetColoring hM C c {K | CanalLine.blockPotential hM hT L K = b}) =
      T_rgb.ecs c L := by
  intro T_rgb hT
  rw [RGBTiling.ecs_def, rgbTilingOfColoringFour_vcsSetColoring]
  congr 1
  ext L'
  change (∃ C₁, CanalLine.blockPotential hM hT L C₁ = b ∧
      ∃ C₂, CanalLine.blockPotential hM hT L C₂ ≠ b ∧
        CanalLine.bankPair hM hT L' = s(C₁, C₂)) ↔ L' = L
  constructor
  · rintro ⟨C₁, hC₁, C₂, hC₂, hbp'⟩
    by_contra hne
    obtain ⟨u, v, huv, hm', hbp_uv⟩ := CanalLine.exists_memEdges_of_bankPair hM hT L'
    have hnotL : ¬ CanalLine.memEdges L s(u, v) :=
      fun hm ↦ hne (CanalLine.eq_of_memEdges hm' hm)
    have heq_pot : CanalLine.blockPotential hM hT L
          ((edgeSubgraph G (T_rgb.colorSet c)).connectedComponentMk u) =
        CanalLine.blockPotential hM hT L
          ((edgeSubgraph G (T_rgb.colorSet c)).connectedComponentMk v) :=
      not_ne_iff.mp (mt (CanalLine.memEdges_iff_blockPotential_ne hM hT L huv).mpr hnotL)
    rcases Sym2.eq_iff.mp (hbp'.symm.trans hbp_uv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hC₂ (heq_pot.symm.trans hC₁)
    · exact hC₂ (heq_pot.trans hC₁)
  · intro hL'_eq
    subst hL'_eq
    obtain ⟨u, v, huv, hm, hbp⟩ := CanalLine.exists_memEdges_of_bankPair hM hT L'
    have hne_pot := (CanalLine.memEdges_iff_blockPotential_ne hM hT L' huv).mp hm
    let Cu := (edgeSubgraph G (T_rgb.colorSet c)).connectedComponentMk u
    let Cv := (edgeSubgraph G (T_rgb.colorSet c)).connectedComponentMk v
    have hor : CanalLine.blockPotential hM hT L' Cu = b ∨
        CanalLine.blockPotential hM hT L' Cv = b := by
      rcases zmod2_or b with rfl | rfl <;>
        rcases zmod2_or (CanalLine.blockPotential hM hT L' Cu) with hu | hu <;>
        rcases zmod2_or (CanalLine.blockPotential hM hT L' Cv) with hv | hv
      · exact Or.inl hu
      · exact Or.inl hu
      · exact Or.inr hv
      · exact (hne_pot (hu.trans hv.symm)).elim
      · exact (hne_pot (hu.trans hv.symm)).elim
      · exact Or.inr hv
      · exact Or.inl hu
      · exact Or.inl hu
    rcases hor with hu | hv
    · exact ⟨Cu, hu, Cv, fun hv ↦ hne_pot (hu.trans hv.symm), hbp⟩
    · exact ⟨Cv, hv, Cu, fun hu ↦ hne_pot (hu.trans hv.symm), hbp.trans Sym2.eq_swap⟩

/-- **Example `ex:ECStwoSide` (`RGB2_nolineno.tex:291-299`)**: choosing side `0` vs side `1` of a
canal line `L` for simultaneous VCS produces vertex `4`-colorings differing globally by
`+ c.toKlein` on every vertex, and both induce the exact same `RGBTiling` `T_rgb.ecs c L`. -/
theorem ecs_two_sides_eq [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) (C : G.Coloring (Fin 4))
    (c : EdgeColor)
    (L : CanalLine M d_out ((hM.rgbTilingOfColoringFour C).colorSet c)) :
    let T_rgb := hM.rgbTilingOfColoringFour C
    let hT := T_rgb.isRTiling_colorSet c
    let C₀ := vcsSetColoring hM C c {K | CanalLine.blockPotential hM hT L K = 0}
    let C₁ := vcsSetColoring hM C c {K | CanalLine.blockPotential hM hT L K = 1}
    (∀ v : V, fin4EquivKlein (C₁ v) = fin4EquivKlein (C₀ v) + c.toKlein) ∧
    hM.rgbTilingOfColoringFour C₀ = T_rgb.ecs c L ∧
    hM.rgbTilingOfColoringFour C₁ = T_rgb.ecs c L := by
  intro T_rgb hT C₀ C₁
  refine ⟨fun v ↦ ?_, ecs_eq_vcsSet_side hM C c L 0, ecs_eq_vcsSet_side hM C c L 1⟩
  let Kv := (edgeSubgraph G (T_rgb.colorSet c)).connectedComponentMk v
  rcases zmod2_or (CanalLine.blockPotential hM hT L Kv) with hp | hp
  · have h_in0 : Kv ∈ {K | CanalLine.blockPotential hM hT L K = 0} := hp
    have h_not1 : Kv ∉ {K | CanalLine.blockPotential hM hT L K = 1} :=
      fun h ↦ zero_ne_one (hp.symm.trans h)
    rw [vcsSetColoring_toKlein_of_notMem hM C c _ h_not1,
      vcsSetColoring_toKlein_of_mem hM C c _ h_in0, add_assoc, klein_add_self, add_zero]
  · have h_not0 : Kv ∉ {K | CanalLine.blockPotential hM hT L K = 0} :=
      fun h ↦ zero_ne_one (h.symm.trans hp)
    have h_in1 : Kv ∈ {K | CanalLine.blockPotential hM hT L K = 1} := hp
    rw [vcsSetColoring_toKlein_of_mem hM C c _ h_in1,
      vcsSetColoring_toKlein_of_notMem hM C c _ h_not0]

end VCSAndDuality

end Papers.arxiv_2309_09999

