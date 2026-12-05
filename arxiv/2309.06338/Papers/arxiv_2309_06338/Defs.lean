module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Arora, Rajiv Mishra, "Eccentric graph
   of trees and their Cartesian products", arXiv:2309.06338v2, https://arxiv.org/abs/2309.06338,
   DOI: https://doi.org/10.1016/j.disc.2024.114062. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
public import PaperLib.Combinatorics.SimpleGraph.EccentricGraphTree
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull

/-!
# Shared Definitions for Eccentric Graphs of Trees and Cartesian Products

This module formalizes the foundational paper-specific definitions and structural predicates from
Anita Arora and Rajiv Mishra, *Eccentric graph of trees and their Cartesian products*
(`arXiv:2309.06338v2`), stated on canonical `SimpleGraph` and `Matrix` carriers under standard Lean
axioms:

1. **Distance matrix**: `distanceMatrix` (`D(G)`) and its entrywise relation to
   `SimpleGraph.eccentMatrix` (`ℰ_G`).
2. **Eccentric and diametrical paths**: `IsEccentricPath`, `IsDiametricalPath` (with equivalence to
   maximum-length eccentric paths on nontrivial finite connected graphs), and
   `HasUniqueDiametricalPath` (with unordered endpoint-pair characterization on trees).
3. **`C₄`-freeness and classical eccentric-graph families**: `IsC4Free`, `oddPathEccentricModel`
   (`H_t`, proved `C₄`-free of girth `3`), `disjointEdgesGraph` (`k K₂`), `disjointCyclesGraph`
   (`k C_m`, proved of girth `m`), and the Section 1 classifications for `E(P_n)` and `E(C_n)`.

## Main declarations

- `Papers.arxiv_2309_06338.distanceMatrix`,
  `Papers.arxiv_2309_06338.eccentMatrix_apply_eq_ite_distanceMatrix`,
  `Papers.arxiv_2309_06338.adjMatrix_eccentricGraph_eq_indicator_eccentMatrix`
- `Papers.arxiv_2309_06338.IsEccentricPath`,
  `Papers.arxiv_2309_06338.IsDiametricalPath`,
  `Papers.arxiv_2309_06338.isDiametricalPath_iff_maximal_isEccentricPath`,
  `Papers.arxiv_2309_06338.HasUniqueDiametricalPath`,
  `Papers.arxiv_2309_06338.hasUniqueDiametricalPath_iff_unique_pair_of_isTree`
- `Papers.arxiv_2309_06338.IsC4Free`,
  `Papers.arxiv_2309_06338.isC4Free_iff_forall_four_verts`
- `Papers.arxiv_2309_06338.oddPathEccentricModel`,
  `Papers.arxiv_2309_06338.isC4Free_oddPathEccentricModel`,
  `Papers.arxiv_2309_06338.girth_oddPathEccentricModel`,
  `Papers.arxiv_2309_06338.eccentricGraph_pathGraph_eq_top_of_le_three`,
  `Papers.arxiv_2309_06338.eccentricGraphPathGraphEvenOfGtThreeIso`,
  `Papers.arxiv_2309_06338.eccentricGraphPathGraphOddIso`,
  `Papers.arxiv_2309_06338.eccentricGraphCycleGraphEvenIso`,
  `Papers.arxiv_2309_06338.disjointEdgesGraph`,
  `Papers.arxiv_2309_06338.disjointCyclesGraph`,
  `Papers.arxiv_2309_06338.girth_disjointCyclesGraph`

## Source correspondence

Corresponds to `Verson2.tex`:
- Section 1 (lines 131–229): `distanceMatrix`,
  `eccentMatrix_apply_eq_ite_distanceMatrix`, `IsEccentricPath`, `IsDiametricalPath`,
  `oddPathEccentricModel`, `disjointEdgesGraph`.
- Section 3 (lines 1143–1154): `HasUniqueDiametricalPath`.
- Section 4.1 (lines 1569–1578): `IsC4Free`.
- Section 4.3 (lines 2000–2013): `disjointCyclesGraph`.
-/

public section

namespace Papers.arxiv_2309_06338

open SimpleGraph

/-! ### 1. Distance Matrix and Eccentricity Matrix Bridge -/

section DistanceMatrix

variable {V : Type*}

/-- The *distance matrix* `D(G)` of a simple graph `G` with entries in `R`, whose `(u, v)`-entry is
`(G.dist u v : R)`. -/
noncomputable def distanceMatrix (G : SimpleGraph V) (R : Type*) [NatCast R] : Matrix V V R :=
  Matrix.of fun u v ↦ (G.dist u v : R)

/-- Unapplied definitional expansion of `distanceMatrix`. -/
theorem distanceMatrix_def (G : SimpleGraph V) (R : Type*) [NatCast R] :
    distanceMatrix G R = Matrix.of fun u v ↦ (G.dist u v : R) := by rfl

@[simp, grind =]
theorem distanceMatrix_apply (G : SimpleGraph V) (R : Type*) [NatCast R] (u v : V) :
    distanceMatrix G R u v = (G.dist u v : R) := by rfl

theorem distanceMatrix_diag (G : SimpleGraph V) (R : Type*) [AddMonoidWithOne R] (v : V) :
    distanceMatrix G R v v = 0 := by
  simp

/-- The distance matrix `D(G)` is symmetric. -/
theorem isSymm_distanceMatrix (G : SimpleGraph V) (R : Type*) [NatCast R] :
    (distanceMatrix G R).IsSymm := by
  ext u v
  simp [Matrix.transpose_apply, dist_comm]

/-- On a finite connected graph, `G.eccentMatrix R` is obtained from `distanceMatrix G R` by
retaining entries where `G.dist u v = min (G.natEccent u) (G.natEccent v)` and setting all other
entries to `0`. -/
theorem eccentMatrix_apply_eq_ite_distanceMatrix [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    (R : Type*) [AddMonoidWithOne R] (u v : V) :
    G.eccentMatrix R u v =
      if G.dist u v = min (G.natEccent u) (G.natEccent v) then distanceMatrix G R u v else 0 := by
  rw [hG.eccentMatrix_apply_eq_ite_min, distanceMatrix_apply]

/-- Replacing nonzero entries of the eccentricity matrix `G.eccentMatrix R` (in characteristic
zero) by `1 : S` recovers the adjacency matrix of the eccentric graph `G.eccentricGraph`. -/
theorem adjMatrix_eccentricGraph_eq_indicator_eccentMatrix (G : SimpleGraph V)
    [DecidableRel G.eccentricGraph.Adj] (R : Type*) [AddMonoidWithOne R] [CharZero R]
    [DecidableEq R] (S : Type*) [Zero S] [One S] :
    (Matrix.of fun u v ↦ if G.eccentMatrix R u v ≠ 0 then (1 : S) else 0) =
      G.eccentricGraph.adjMatrix S :=
  G.adjMatrix_eccentricGraph_eq_indicator_eccentMatrix R S

end DistanceMatrix

/-! ### 2. Eccentric Paths, Diametrical Paths, and Unique Diametrical Paths -/

section DiametricalPaths

variable {V : Type*}

/-- A walk `p` from `v` to `u` in `G` is an *eccentric path* (starting at `v`) if `p` is a shortest
simple path from `v` to a vertex `u` eccentric to `v`. -/
@[expose] def IsEccentricPath (G : SimpleGraph V) {v u : V} (p : G.Walk v u) : Prop :=
  p.IsPath ∧ G.IsEccentricTo u v ∧ p.length = G.dist v u

theorem isEccentricPath_def (G : SimpleGraph V) {v u : V} (p : G.Walk v u) :
    IsEccentricPath G p = (p.IsPath ∧ G.IsEccentricTo u v ∧ p.length = G.dist v u) := by rfl

@[simp, grind =]
theorem isEccentricPath_iff {G : SimpleGraph V} {v u : V} {p : G.Walk v u} :
    IsEccentricPath G p ↔ p.IsPath ∧ G.IsEccentricTo u v ∧ p.length = G.dist v u := by rfl

theorem IsEccentricPath.length_eq_natEccent {G : SimpleGraph V} {v u : V} {p : G.Walk v u}
    (hp : IsEccentricPath G p) : p.length = G.natEccent v := by
  rw [hp.2.2, dist_comm, hp.2.1.dist_eq_natEccent]

/-- A walk `p` from `u` to `v` in `G` is a *diametrical path* if `p` is a shortest simple path
between distinct vertices at finite nonzero distance `G.diam`. -/
@[expose] def IsDiametricalPath (G : SimpleGraph V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ u ≠ v ∧ p.length = G.dist u v ∧ G.dist u v = G.diam ∧ G.ediam ≠ ⊤

theorem isDiametricalPath_def (G : SimpleGraph V) {u v : V} (p : G.Walk u v) :
    IsDiametricalPath G p =
      (p.IsPath ∧ u ≠ v ∧ p.length = G.dist u v ∧ G.dist u v = G.diam ∧ G.ediam ≠ ⊤) := by rfl

@[simp, grind =]
theorem isDiametricalPath_iff {G : SimpleGraph V} {u v : V} {p : G.Walk u v} :
    IsDiametricalPath G p ↔
      p.IsPath ∧ u ≠ v ∧ p.length = G.dist u v ∧ G.dist u v = G.diam ∧ G.ediam ≠ ⊤ := by rfl

theorem IsDiametricalPath.length_eq_diam {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : IsDiametricalPath G p) : p.length = G.diam :=
  hp.2.2.1.trans hp.2.2.2.1

theorem IsDiametricalPath.reverse {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : IsDiametricalPath G p) : IsDiametricalPath G p.reverse :=
  ⟨hp.1.reverse, hp.2.1.symm, by rw [Walk.length_reverse, dist_comm, hp.2.2.1],
    by rw [dist_comm, hp.2.2.2.1], hp.2.2.2.2⟩

/-- Every diametrical path on a finite connected graph is an eccentric path. -/
theorem IsDiametricalPath.isEccentricPath [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} {p : G.Walk u v} (hp : IsDiametricalPath G p) : IsEccentricPath G p := by
  refine ⟨hp.1, hG.isEccentricTo_iff_ne_and_dist_eq_natEccent.mpr ⟨hp.2.1.symm, ?_⟩, hp.2.2.1⟩
  have hle : G.natEccent u ≤ G.diam := ENat.toNat_le_toNat G.eccent_le_ediam hp.2.2.2.2
  have hge : G.diam ≤ G.natEccent u := hp.2.2.2.1 ▸ hG.dist_le_natEccent u v
  rw [dist_comm, hp.2.2.2.1, le_antisymm hle hge]

/-- On any nontrivial finite connected graph `G`, `IsDiametricalPath G p` holds if and only if `p`
is a longest path among all eccentric paths in `G`. -/
theorem isDiametricalPath_iff_maximal_isEccentricPath [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {u v : V} {p : G.Walk u v} :
    IsDiametricalPath G p ↔
      IsEccentricPath G p ∧
        ∀ ⦃x y : V⦄ (q : G.Walk x y), IsEccentricPath G q → q.length ≤ p.length := by
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  constructor
  · intro hp
    refine ⟨hp.isEccentricPath hG, fun x y q hq ↦ ?_⟩
    rw [hq.length_eq_natEccent, hp.length_eq_diam]
    exact ENat.toNat_le_toNat G.eccent_le_ediam hed
  · rintro ⟨hp, hmax⟩
    classical
    obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
    have hba : G.IsEccentricTo b a := by
      refine hG.isEccentricTo_iff_dist_eq_natEccent.mpr ?_
      have hle : G.natEccent a ≤ G.diam := ENat.toNat_le_toNat G.eccent_le_ediam hed
      have hge : G.diam ≤ G.natEccent a := hab ▸ hG.dist_le_natEccent a b
      rw [dist_comm, hab, le_antisymm hle hge]
    obtain ⟨q, hq_len⟩ := (hG a b).exists_walk_length_eq_dist
    let q₀ := q.bypass
    have hq₀_len : q₀.length = G.dist a b :=
      le_antisymm (q.length_bypass_le_length.trans_eq hq_len) (dist_le q₀)
    have hq₀_ecc : IsEccentricPath G q₀ := ⟨q.bypass_isPath, hba, hq₀_len⟩
    have hge : G.diam ≤ p.length := by
      have hm := hmax q₀ hq₀_ecc
      rwa [hq₀_len, hab] at hm
    have hle : p.length ≤ G.diam := by
      rw [hp.length_eq_natEccent]
      exact ENat.toNat_le_toNat G.eccent_le_ediam hed
    have hlen_diam : p.length = G.diam := le_antisymm hle hge
    exact ⟨hp.1, hp.2.1.ne.symm, hp.2.2, hp.2.2.symm.trans hlen_diam, hed⟩

/-- On a nontrivial finite tree `T`, `hT.uniquePath u v` is a diametrical path iff
`T.dist u v = T.diam`. -/
theorem isDiametricalPath_uniquePath_iff [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} :
    IsDiametricalPath T (hT.uniquePath u v) ↔ T.dist u v = T.diam := by
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have hpos : 0 < T.diam := Nat.pos_of_ne_zero (diam_ne_zero_of_ediam_ne_top hed)
  refine ⟨fun h ↦ h.2.2.2.1, fun hd ↦ ⟨hT.uniquePath_isPath u v, ?_,
    hT.uniquePath_length_eq_dist u v, hd, hed⟩⟩
  intro huv
  rw [huv, dist_self] at hd
  omega

/-- Every nontrivial finite tree admits a diametrical path. -/
theorem exists_isDiametricalPath_of_isTree [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) : ∃ (u v : V) (p : T.Walk u v), IsDiametricalPath T p := by
  obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  exact ⟨u, v, hT.uniquePath u v, (isDiametricalPath_uniquePath_iff hT).mpr huv⟩

/-- A graph `G` has a *unique diametrical path* (as an undirected subgraph) if there is a unique
subgraph `H` of `G` realized as `p.toSubgraph` of some diametrical path `p`. -/
@[expose] def HasUniqueDiametricalPath (G : SimpleGraph V) : Prop :=
  ∃! H : G.Subgraph, ∃ (u v : V) (p : G.Walk u v), IsDiametricalPath G p ∧ p.toSubgraph = H

theorem hasUniqueDiametricalPath_def (G : SimpleGraph V) :
    HasUniqueDiametricalPath G =
      (∃! H : G.Subgraph, ∃ (u v : V) (p : G.Walk u v),
        IsDiametricalPath G p ∧ p.toSubgraph = H) := by rfl

@[simp, grind =]
theorem hasUniqueDiametricalPath_iff {G : SimpleGraph V} :
    HasUniqueDiametricalPath G ↔
      ∃! H : G.Subgraph, ∃ (u v : V) (p : G.Walk u v),
        IsDiametricalPath G p ∧ p.toSubgraph = H := by rfl

private lemma coe_isLeaf_congr {G : SimpleGraph V} {H₁ H₂ : G.Subgraph} (h : H₁ = H₂)
    {w : V} (hw₁ : w ∈ H₁.verts) :
    H₁.coe.IsLeaf ⟨w, hw₁⟩ ↔ H₂.coe.IsLeaf ⟨w, h ▸ hw₁⟩ := by
  subst h; rfl

private lemma pathSubgraph_coe_isLeaf_iff {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) :
    ∀ z : (hT.pathSubgraph u v).verts,
      (hT.pathSubgraph u v).coe.IsLeaf z ↔ z.1 = u ∨ z.1 = v := by
  classical
  let p := hT.uniquePath u v
  have hp : p.IsPath := hT.uniquePath_isPath u v
  have hH : hT.pathSubgraph u v = p.toSubgraph := hT.pathSubgraph_def u v
  rw [hH]
  intro z
  let iso := hp.pathGraphIsoToSubgraph
  have hlen : 1 ≤ p.length := by
    rw [hT.uniquePath_length_eq_dist]
    exact (hT.connected u v).pos_dist_of_ne huv
  have hleaf_iso : p.toSubgraph.coe.IsLeaf z ↔
      (pathGraph (p.length + 1)).IsLeaf (iso.symm z) :=
    iso.symm.isLeaf_iff z
  rw [hleaf_iso]
  let k := iso.symm z
  have hk_leaf : (pathGraph (p.length + 1)).IsLeaf k ↔ k.1 = 0 ∨ k.1 = p.length := by
    rw [isLeaf_iff]
    constructor
    · rintro ⟨m, _, huniq⟩
      by_contra hmid
      push Not at hmid
      have hklt := k.isLt
      let m₁ : Fin (p.length + 1) := ⟨k.1 - 1, by omega⟩
      let m₂ : Fin (p.length + 1) := ⟨k.1 + 1, by omega⟩
      have hadj1 : (pathGraph (p.length + 1)).Adj k m₁ :=
        pathGraph_adj.mpr (Or.inr (by simp [m₁]; omega))
      have hadj2 : (pathGraph (p.length + 1)).Adj k m₂ :=
        pathGraph_adj.mpr (Or.inl (by simp [m₂]))
      have heq12 : m₁ = m₂ := (huniq m₁ hadj1).trans (huniq m₂ hadj2).symm
      have hv12 := congrArg Fin.val heq12
      simp only [m₁, m₂] at hv12; omega
    · rintro (hk0 | hkL)
      · refine ⟨⟨1, by omega⟩, pathGraph_adj.mpr (Or.inl (by simp [hk0])), fun m hm ↦ ?_⟩
        rcases pathGraph_adj.mp hm with h1 | h2 <;> apply Fin.ext <;> dsimp <;> omega
      · refine ⟨⟨p.length - 1, by omega⟩, pathGraph_adj.mpr (Or.inr (by simp [hkL]; omega)),
          fun m hm ↦ ?_⟩
        have hm_lt := m.isLt
        rcases pathGraph_adj.mp hm with h1 | h2 <;> apply Fin.ext <;> dsimp <;> omega
  rw [hk_leaf]
  have hz_eq : (iso k).1 = p.getVert k.1 := by
    have hget := (p.getVert_eq_support_getElem (Nat.le_of_lt_succ k.isLt)).symm
    simpa [iso, Walk.IsPath.pathGraphIsoToSubgraph, Walk.pathGraphHomToSubgraph] using hget
  have hzk : z = iso k := (iso.apply_symm_apply z).symm
  have hz_val : z.1 = p.getVert k.1 := by rw [hzk, hz_eq]
  constructor
  · rintro (hk0 | hkL)
    · left; rw [hz_val, hk0, Walk.getVert_zero]
    · right; rw [hz_val, hkL, Walk.getVert_length]
  · rintro (hzu | hzv)
    · left
      have h0 : p.getVert k.1 = p.getVert 0 := by rw [← hz_val, hzu, Walk.getVert_zero]
      exact hp.getVert_injOn (Nat.le_of_lt_succ k.isLt) (Nat.zero_le _) h0
    · right
      have hL : p.getVert k.1 = p.getVert p.length := by rw [← hz_val, hzv, Walk.getVert_length]
      exact hp.getVert_injOn (Nat.le_of_lt_succ k.isLt) (Nat.le_refl _) hL

private lemma endpoints_eq_of_pathSubgraph_eq {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (heq : hT.pathSubgraph u v = hT.pathSubgraph x y) : s(u, v) = s(x, y) := by
  have hset : ({u, v} : Set V) = {x, y} := by
    ext w
    constructor
    · intro hmem
      rcases hmem with rfl | rfl
      · have hw : w ∈ (hT.pathSubgraph w v).verts := hT.left_mem_verts_pathSubgraph w v
        have hlw := (pathSubgraph_coe_isLeaf_iff hT huv ⟨w, hw⟩).mpr (Or.inl rfl)
        exact (pathSubgraph_coe_isLeaf_iff hT hxy ⟨w, heq ▸ hw⟩).mp
          ((coe_isLeaf_congr heq hw).mp hlw)
      · have hw : w ∈ (hT.pathSubgraph u w).verts := hT.right_mem_verts_pathSubgraph u w
        have hlw := (pathSubgraph_coe_isLeaf_iff hT huv ⟨w, hw⟩).mpr (Or.inr rfl)
        exact (pathSubgraph_coe_isLeaf_iff hT hxy ⟨w, heq ▸ hw⟩).mp
          ((coe_isLeaf_congr heq hw).mp hlw)
    · intro hmem
      rcases hmem with rfl | rfl
      · have hw : w ∈ (hT.pathSubgraph w y).verts := hT.left_mem_verts_pathSubgraph w y
        have hlw := (pathSubgraph_coe_isLeaf_iff hT hxy ⟨w, hw⟩).mpr (Or.inl rfl)
        exact (pathSubgraph_coe_isLeaf_iff hT huv ⟨w, heq.symm ▸ hw⟩).mp
          ((coe_isLeaf_congr heq.symm hw).mp hlw)
      · have hw : w ∈ (hT.pathSubgraph x w).verts := hT.right_mem_verts_pathSubgraph x w
        have hlw := (pathSubgraph_coe_isLeaf_iff hT hxy ⟨w, hw⟩).mpr (Or.inr rfl)
        exact (pathSubgraph_coe_isLeaf_iff hT huv ⟨w, heq.symm ▸ hw⟩).mp
          ((coe_isLeaf_congr heq.symm hw).mp hlw)
  have hu_mem : u ∈ ({x, y} : Set V) := hset ▸ Set.mem_insert u {v}
  have hv_mem : v ∈ ({x, y} : Set V) := hset ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
  rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
  · exact (huv rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (huv rfl).elim

/-- On a nontrivial finite tree `T`, `HasUniqueDiametricalPath T` holds iff there is a unique
unordered pair `s(u, v)` of vertices at distance `T.diam`. -/
theorem hasUniqueDiametricalPath_iff_unique_pair_of_isTree [Finite V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    HasUniqueDiametricalPath T ↔
      ∃ u v : V, T.dist u v = T.diam ∧ ∀ x y : V, T.dist x y = T.diam → s(x, y) = s(u, v) := by
  constructor
  · rintro ⟨H, ⟨u, v, p, hp, rfl⟩, huniq⟩
    refine ⟨u, v, hp.2.2.2.1, fun x y hxy ↦ ?_⟩
    let q := hT.uniquePath x y
    have hq : IsDiametricalPath T q := (isDiametricalPath_uniquePath_iff hT).mpr hxy
    have hsub_p : p.toSubgraph = hT.pathSubgraph u v := hT.toSubgraph_eq_pathSubgraph hp.1
    have hsub_q : q.toSubgraph = hT.pathSubgraph x y := hT.toSubgraph_eq_pathSubgraph hq.1
    have heq : hT.pathSubgraph x y = hT.pathSubgraph u v := by
      rw [← hsub_q, ← hsub_p]
      exact huniq q.toSubgraph ⟨x, y, q, hq, rfl⟩
    exact endpoints_eq_of_pathSubgraph_eq hT hq.2.1 hp.2.1 heq
  · rintro ⟨u, v, huv, huniq⟩
    let p := hT.uniquePath u v
    have hp : IsDiametricalPath T p := (isDiametricalPath_uniquePath_iff hT).mpr huv
    refine ⟨p.toSubgraph, ⟨u, v, p, hp, rfl⟩, ?_⟩
    rintro H ⟨x, y, q, hq, rfl⟩
    rw [hT.toSubgraph_eq_pathSubgraph hq.1, hT.toSubgraph_eq_pathSubgraph hp.1]
    have hsym := huniq x y hq.2.2.2.1
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hT.pathSubgraph_symm x y

end DiametricalPaths

/-! ### 3. `C₄`-Freeness and Classical Target Graph Models -/

section ModelsAndC4Free

variable {V W : Type*}

/-- Predicate asserting that a simple graph `G` contains no simple cycle of length `4`. -/
@[expose] def IsC4Free (G : SimpleGraph V) : Prop :=
  ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4

theorem isC4Free_def (G : SimpleGraph V) :
    IsC4Free G = ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by rfl

@[simp, grind =]
theorem isC4Free_iff {G : SimpleGraph V} :
    IsC4Free G ↔ ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by rfl

/-- Graph isomorphisms preserve `IsC4Free`. -/
theorem Iso.isC4Free_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsC4Free H ↔ IsC4Free G := by
  constructor
  · intro hH ⟨v, c, hc, hlen⟩
    exact hH ⟨e v, c.map e.toHom, hc.map e.injective, by simpa using hlen⟩
  · intro hG ⟨w, c, hc, hlen⟩
    exact hG ⟨e.symm w, c.map e.symm.toHom, hc.map e.symm.injective, by simpa using hlen⟩

/-- Characterization of `IsC4Free G` via four-vertex configurations: `G` has no `4`-cycle iff
no four vertices `a, b, c, d` with `a ≠ c` and `b ≠ d` satisfy `a ~ b ~ c ~ d ~ a`. -/
theorem isC4Free_iff_forall_four_verts {G : SimpleGraph V} :
    IsC4Free G ↔
      ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a := by
  constructor
  · intro hfree a b c d hac hbd hab hbc hcd hda
    let w : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda .nil)))
    have hcyc : w.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by simp [w]⟩
      rw [Walk.isPath_def]
      simp [w, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hbd, hac.symm]
    exact hfree ⟨a, w, hcyc, rfl⟩
  · rintro hno ⟨a, w, hw, hlen⟩
    cases w with
    | nil => simp at hlen
    | @cons _ b _ hab w1 =>
      cases w1 with
      | nil => simp at hlen
      | @cons _ c _ hbc w2 =>
        cases w2 with
        | nil => simp at hlen
        | @cons _ d _ hcd w3 =>
          cases w3 with
          | nil => simp at hlen
          | @cons _ _ _ hda w4 =>
            cases w4 with
            | nil =>
              have hnd := hw.support_nodup
              simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
                List.mem_cons, not_or] at hnd
              exact hno a b c d (Ne.symm hnd.2.1.2.1) hnd.1.2.1 hab hbc hcd hda
            | cons _ _ => simp at hlen

/-- The graph `H_t` (`oddPathEccentricModel t`) obtained by adding `t` pendant vertices to each of
two vertices (`0` and `1`) of a triangle `Fin 3`, modeling `E(P_{2t+3})`. -/
def oddPathEccentricModel (t : ℕ) : SimpleGraph (Fin 3 ⊕ (Bool × Fin t)) where
  Adj x y :=
    match x, y with
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr (b, _) => (b = false ∧ i = 0) ∨ (b = true ∧ i = 1)
    | .inr (b, _), .inl i => (b = false ∧ i = 0) ∨ (b = true ∧ i = 1)
    | .inr _, .inr _ => False
  symm := ⟨by
    intro x y h
    rcases x with i | ⟨b, k⟩ <;> rcases y with j | ⟨b', k'⟩
    · exact Ne.symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by rintro (i | ⟨b, k⟩) <;> simp⟩

theorem oddPathEccentricModel_def (t : ℕ) :
    (oddPathEccentricModel t).Adj = fun x y ↦
      match x, y with
      | .inl i, .inl j => i ≠ j
      | .inl i, .inr (b, _) => (b = false ∧ i = 0) ∨ (b = true ∧ i = 1)
      | .inr (b, _), .inl i => (b = false ∧ i = 0) ∨ (b = true ∧ i = 1)
      | .inr _, .inr _ => False := by rfl

@[simp, grind =]
theorem oddPathEccentricModel_adj_inl_inl {t : ℕ} {i j : Fin 3} :
    (oddPathEccentricModel t).Adj (.inl i) (.inl j) ↔ i ≠ j := by rfl

@[simp, grind =]
theorem oddPathEccentricModel_adj_inl_inr {t : ℕ} {i : Fin 3} {b : Bool} {k : Fin t} :
    (oddPathEccentricModel t).Adj (.inl i) (.inr (b, k)) ↔
      (b = false ∧ i = 0) ∨ (b = true ∧ i = 1) := by rfl

@[simp, grind =]
theorem oddPathEccentricModel_adj_inr_inl {t : ℕ} {b : Bool} {k : Fin t} {i : Fin 3} :
    (oddPathEccentricModel t).Adj (.inr (b, k)) (.inl i) ↔
      (b = false ∧ i = 0) ∨ (b = true ∧ i = 1) := by rfl

@[simp]
theorem oddPathEccentricModel_adj_inr_inr {t : ℕ} {p q : Bool × Fin t} :
    ¬ (oddPathEccentricModel t).Adj (.inr p) (.inr q) := by
  intro h; exact h

/-- The matching graph `k K₂` (`disjointEdgesGraph k`) consisting of `k` vertex-disjoint edges on
`Fin k × Bool`. -/
def disjointEdgesGraph (k : ℕ) : SimpleGraph (Fin k × Bool) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ ↦ h2 rfl⟩

theorem disjointEdgesGraph_def (k : ℕ) :
    (disjointEdgesGraph k).Adj = fun x y ↦ x.1 = y.1 ∧ x.2 ≠ y.2 := by rfl

@[simp, grind =]
theorem disjointEdgesGraph_adj {k : ℕ} {x y : Fin k × Bool} :
    (disjointEdgesGraph k).Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by rfl

/-- `disjointEdgesGraph k` is acyclic for every `k : ℕ`. -/
theorem isAcyclic_disjointEdgesGraph (k : ℕ) : (disjointEdgesGraph k).IsAcyclic := by
  intro x c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ y _ hxy c1 =>
    cases c1 with
    | nil => exact (disjointEdgesGraph k).loopless.irrefl x hxy
    | @cons _ z _ hyz c2 =>
      have hxz : z = x := by
        have h1 : x.1 = y.1 ∧ x.2 ≠ y.2 := hxy
        have h2 : y.1 = z.1 ∧ y.2 ≠ z.2 := hyz
        refine Prod.ext (h2.1.symm.trans h1.1.symm) ?_
        rw [Bool.eq_not_of_ne h2.2.symm, Bool.eq_not_of_ne h1.2.symm, Bool.not_not]
      subst hxz
      have hnd := hc.edges_nodup
      simp [Sym2.eq_swap] at hnd

/-- The disjoint union `k C_m` (`disjointCyclesGraph k m`) of `k` copies of `cycleGraph m` on
`Fin k × Fin m`. -/
def disjointCyclesGraph (k m : ℕ) : SimpleGraph (Fin k × Fin m) where
  Adj x y := x.1 = y.1 ∧ (cycleGraph m).Adj x.2 y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ ↦ (cycleGraph m).loopless.irrefl _ h2⟩

theorem disjointCyclesGraph_def (k m : ℕ) :
    (disjointCyclesGraph k m).Adj = fun x y ↦ x.1 = y.1 ∧ (cycleGraph m).Adj x.2 y.2 := by rfl

@[simp, grind =]
theorem disjointCyclesGraph_adj {k m : ℕ} {x y : Fin k × Fin m} :
    (disjointCyclesGraph k m).Adj x y ↔ x.1 = y.1 ∧ (cycleGraph m).Adj x.2 y.2 := by rfl

/-- For every `t : ℕ`, `oddPathEccentricModel t` (`H_t`) is `C₄`-free. -/
theorem isC4Free_oddPathEccentricModel (t : ℕ) : IsC4Free (oddPathEccentricModel t) := by
  rw [isC4Free_iff_forall_four_verts]
  intro a b c d hac hbd hab hbc hcd hda
  have hinl : ∀ {x y z : Fin 3 ⊕ (Bool × Fin t)}, y ≠ z →
      (oddPathEccentricModel t).Adj x y → (oddPathEccentricModel t).Adj x z →
      ∃ i : Fin 3, x = .inl i := by
    rintro (i | ⟨b₀, k₀⟩) (j₁ | p₁) (j₂ | p₂) hyz h1 h2
    · exact ⟨i, rfl⟩
    · exact ⟨i, rfl⟩
    · exact ⟨i, rfl⟩
    · exact ⟨i, rfl⟩
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨hbf, rfl⟩ | ⟨hbt, rfl⟩
      · exact (hyz rfl).elim
      · cases hbt
      · cases hbf
      · exact (hyz rfl).elim
    · cases h2
    · cases h1
    · cases h1
  obtain ⟨i₁, rfl⟩ := hinl hbd hab hda.symm
  obtain ⟨i₂, rfl⟩ := hinl hac.symm hbc hab.symm
  obtain ⟨i₃, rfl⟩ := hinl hbd.symm hcd hbc.symm
  obtain ⟨i₄, rfl⟩ := hinl hac hda hcd.symm
  have h12 : i₁ ≠ i₂ := hab
  have h23 : i₂ ≠ i₃ := hbc
  have h34 : i₃ ≠ i₄ := hcd
  have h41 : i₄ ≠ i₁ := hda
  have h13 : i₁ ≠ i₃ := fun h ↦ hac (congrArg Sum.inl h)
  have h24 : i₂ ≠ i₄ := fun h ↦ hbd (congrArg Sum.inl h)
  omega

/-- For every `t : ℕ`, `oddPathEccentricModel t` (`H_t`) has girth `3`. -/
theorem girth_oddPathEccentricModel (t : ℕ) : (oddPathEccentricModel t).girth = 3 := by
  have h01 : (oddPathEccentricModel t).Adj (.inl 0) (.inl 1) :=
    oddPathEccentricModel_adj_inl_inl.mpr (by decide)
  have h12 : (oddPathEccentricModel t).Adj (.inl 1) (.inl 2) :=
    oddPathEccentricModel_adj_inl_inl.mpr (by decide)
  have h20 : (oddPathEccentricModel t).Adj (.inl 2) (.inl 0) :=
    oddPathEccentricModel_adj_inl_inl.mpr (by decide)
  let w : (oddPathEccentricModel t).Walk (.inl 0) (.inl 0) :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h20 .nil))
  have hcyc : w.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [w]⟩
    rw [Walk.isPath_def]
    simp [w]
  have hle : (oddPathEccentricModel t).girth ≤ 3 := hcyc.girth_le_length
  have hge : 3 ≤ (oddPathEccentricModel t).girth := three_le_girth (fun ha ↦ ha w hcyc)
  omega

/-- For `n ≤ 3`, the eccentric graph of `pathGraph n` is the complete graph `⊤` (`E(P_n) = K_n`). -/
theorem eccentricGraph_pathGraph_eq_top_of_le_three {n : ℕ} (hn : n ≤ 3) :
    (pathGraph n).eccentricGraph = ⊤ := by
  ext u v
  by_cases huv : u = v
  · simp [huv]
  · have hu := u.isLt; have hv := v.isLt
    have h2 : 2 ≤ n := by omega
    rw [eccentricGraph_adj, isEccentricTo_pathGraph_iff h2, isEccentricTo_pathGraph_iff h2, top_adj]
    refine ⟨fun _ ↦ huv, fun _ ↦ ?_⟩
    have hne_val : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
    omega

private def pathGraphCongrIso {m n : ℕ} (h : m = n) : pathGraph m ≃g pathGraph n where
  toEquiv := finCongr h
  map_rel_iff' := by subst h; intro _ _; rfl

/-- For even `n > 3`, `(pathGraph n).eccentricGraph` is isomorphic to the balanced double star
`doubleStar ((n - 2) / 2) ((n - 2) / 2)`. -/
def eccentricGraphPathGraphEvenOfGtThreeIso {n : ℕ} (hn : 3 < n) (heven : Even n) :
    (pathGraph n).eccentricGraph ≃g doubleStar ((n - 2) / 2) ((n - 2) / 2) := by
  have hk_eq : 2 * (n / 2) = n := by obtain ⟨k, rfl⟩ := heven; omega
  have hk_pos : 1 ≤ n / 2 := by omega
  have hsub : n / 2 - 1 = (n - 2) / 2 := by omega
  exact (pathGraphCongrIso hk_eq.symm).eccentricGraphIso.trans
    (hsub ▸ eccentricGraphPathGraphEvenIso hk_pos)

private def oddPathEquiv (t : ℕ) : Fin (2 * t + 3) ≃ Fin 3 ⊕ (Bool × Fin t) where
  toFun x :=
    if hx0 : x.1 = 0 then .inl 0
    else if hxm : x.1 = t + 1 then .inl 2
    else if hxl : x.1 = 2 * t + 2 then .inl 1
    else if hlt : x.1 < t + 1 then .inr (true, ⟨x.1 - 1, by omega⟩)
    else .inr (false, ⟨x.1 - (t + 2), by omega⟩)
  invFun
    | .inl i =>
      if i.1 = 0 then ⟨0, by omega⟩
      else if i.1 = 1 then ⟨2 * t + 2, by omega⟩
      else ⟨t + 1, by omega⟩
    | .inr (true, k) => ⟨k.1 + 1, by omega⟩
    | .inr (false, k) => ⟨t + 2 + k.1, by omega⟩
  left_inv x := by
    have hx := x.isLt
    dsimp
    split_ifs <;> ext <;> simp <;> omega
  right_inv y := by
    rcases y with i | ⟨b, k⟩
    · fin_cases i
      · simp
      · have h2 : 2 * t + 2 ≠ t + 1 := by omega
        simp [h2]
      · simp
    · rcases b with _ | _
      · have hk := k.isLt
        have h1 : t + 2 + k.1 ≠ 0 := by omega
        have h2 : t + 2 + k.1 ≠ t + 1 := by omega
        have h3 : t + 2 + k.1 ≠ 2 * t + 2 := by omega
        have h4 : ¬ t + 2 + k.1 < t + 1 := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        congr 2; ext; dsimp; omega
      · have hk := k.isLt
        have h1 : k.1 + 1 ≠ 0 := by omega
        have h2 : k.1 + 1 ≠ t + 1 := by omega
        have h3 : k.1 + 1 ≠ 2 * t + 2 := by omega
        have h4 : k.1 + 1 < t + 1 := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
        congr 2

/-- Explicit graph isomorphism `(pathGraph (2 * t + 3)).eccentricGraph ≃g oddPathEccentricModel t`
(`E(P_{2t+3}) ≃g H_t`) for every `t : ℕ`. -/
def eccentricGraphPathGraphOddIso (t : ℕ) :
    (pathGraph (2 * t + 3)).eccentricGraph ≃g oddPathEccentricModel t where
  toEquiv := oddPathEquiv t
  map_rel_iff' {x y} := by
    have hn : 2 ≤ 2 * t + 3 := by omega
    obtain ⟨u, rfl⟩ := (oddPathEquiv t).symm.surjective x
    obtain ⟨v, rfl⟩ := (oddPathEquiv t).symm.surjective y
    change (oddPathEccentricModel t).Adj ((oddPathEquiv t) ((oddPathEquiv t).symm u))
        ((oddPathEquiv t) ((oddPathEquiv t).symm v)) ↔ _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, eccentricGraph_adj,
      isEccentricTo_pathGraph_iff hn, isEccentricTo_pathGraph_iff hn]
    rcases u with i | ⟨_ | _, ⟨ku, hku⟩⟩ <;> rcases v with j | ⟨_ | _, ⟨kv, hkv⟩⟩
    · fin_cases i <;> fin_cases j <;> simp [oddPathEquiv] <;> omega
    · fin_cases i <;> simp [oddPathEquiv] <;> omega
    · fin_cases i <;> simp [oddPathEquiv] <;> omega
    · fin_cases j <;> simp [oddPathEquiv] <;> omega
    · simp [oddPathEquiv]; omega
    · simp [oddPathEquiv]; omega
    · fin_cases j <;> simp [oddPathEquiv] <;> omega
    · simp [oddPathEquiv]; omega
    · simp [oddPathEquiv]; omega

/-- For odd `n ≥ 3`, `(pathGraph n).eccentricGraph` is isomorphic to
`oddPathEccentricModel ((n - 3) / 2)` (`H_{(n-3)/2}`). -/
def eccentricGraphPathGraphOddOfThreeLeIso {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (pathGraph n).eccentricGraph ≃g oddPathEccentricModel ((n - 3) / 2) := by
  have ht_eq : 2 * ((n - 3) / 2) + 3 = n := by obtain ⟨k, rfl⟩ := hodd; omega
  exact (pathGraphCongrIso ht_eq.symm).eccentricGraphIso.trans
    (eccentricGraphPathGraphOddIso ((n - 3) / 2))

/-- Explicit graph isomorphism `(cycleGraph (2 * k)).eccentricGraph ≃g disjointEdgesGraph k`
(`E(C_{2k}) ≃g k K₂`) for every `1 ≤ k`. -/
def eccentricGraphCycleGraphEvenIso {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k)).eccentricGraph ≃g disjointEdgesGraph k where
  toFun x :=
    if hlt : x.1 < k then (⟨x.1, hlt⟩, false)
    else (⟨x.1 - k, by omega⟩, true)
  invFun
    | (i, false) => ⟨i.1, by omega⟩
    | (i, true) => ⟨i.1 + k, by omega⟩
  left_inv x := by
    have hx := x.isLt
    dsimp; split_ifs with hlt
    · rfl
    · ext; dsimp; omega
  right_inv := by
    rintro ⟨i, _ | _⟩
    · simp [i.isLt]
    · have hlt : ¬ i.1 + k < k := by omega
      simp only [hlt, ↓reduceDIte]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  map_rel_iff' {x y} := by
    have : NeZero (2 * k) := ⟨by omega⟩
    have hx := x.isLt; have hy := y.isLt
    dsimp
    rw [eccentricGraph_cycleGraph_even_adj hk, disjointEdgesGraph_adj]
    split_ifs with h1 h2 h2
    · dsimp
      refine ⟨fun ⟨_, hb⟩ ↦ (hb rfl).elim, fun h ↦ ?_⟩
      have hv := congrArg Fin.val h
      rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : x.1 + k < 2 * k)] at hv; omega
    · dsimp
      refine ⟨fun ⟨heq, _⟩ ↦ Fin.ext ?_, fun h ↦ ⟨Fin.ext ?_, Bool.false_ne_true⟩⟩
      · have hv := congrArg Fin.val heq; dsimp at hv
        rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : x.1 + k < 2 * k)]; omega
      · have hv := congrArg Fin.val h
        rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : x.1 + k < 2 * k)] at hv
        dsimp; omega
    · dsimp
      have hmod : (x.1 + k) % (2 * k) = x.1 - k := by
        have hrewrite : x.1 + k = (x.1 - k) + 2 * k := by omega
        rw [hrewrite, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun ⟨heq, _⟩ ↦ Fin.ext ?_, fun h ↦ ⟨Fin.ext ?_, Bool.false_ne_true.symm⟩⟩
      · have hv := congrArg Fin.val heq; dsimp at hv
        rw [Fin.val_add, hmod]; omega
      · have hv := congrArg Fin.val h
        rw [Fin.val_add, hmod] at hv
        dsimp; omega
    · dsimp
      have hmod : (x.1 + k) % (2 * k) = x.1 - k := by
        have hrewrite : x.1 + k = (x.1 - k) + 2 * k := by omega
        rw [hrewrite, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun ⟨_, hb⟩ ↦ (hb rfl).elim, fun h ↦ ?_⟩
      have hv := congrArg Fin.val h
      rw [Fin.val_add, hmod] at hv; omega

private lemma walk_fst_eq_of_disjointCyclesGraph {k m : ℕ} {x y : Fin k × Fin m}
    (w : (disjointCyclesGraph k m).Walk x y) : x.1 = y.1 := by
  induction w with
  | nil => rfl
  | @cons _ _ _ hadj _ ih => exact hadj.1.trans ih

private def disjointCyclesGraphSndHom (k m : ℕ) : disjointCyclesGraph k m →g cycleGraph m where
  toFun := Prod.snd
  map_rel' h := h.2

private lemma disjointCyclesGraphSndHom_injective_on_support {k m : ℕ} {x : Fin k × Fin m}
    (w : (disjointCyclesGraph k m).Walk x x) {a b : Fin k × Fin m}
    (ha : a ∈ w.support) (hb : b ∈ w.support) (heq : a.2 = b.2) : a = b := by
  have ha1 : x.1 = a.1 := walk_fst_eq_of_disjointCyclesGraph (w.takeUntil a ha)
  have hb1 : x.1 = b.1 := walk_fst_eq_of_disjointCyclesGraph (w.takeUntil b hb)
  exact Prod.ext (ha1.symm.trans hb1) heq

private def cycleGraphToDisjointCyclesEmb {k : ℕ} (i₀ : Fin k) (m : ℕ) :
    cycleGraph m ↪g disjointCyclesGraph k m where
  toFun v := (i₀, v)
  inj' _ _ h := (Prod.mk.inj h).2
  map_rel_iff' {a b} := by
    change (i₀ = i₀ ∧ (cycleGraph m).Adj a b) ↔ (cycleGraph m).Adj a b
    simp

/-- For `1 ≤ k` and `3 ≤ m`, `disjointCyclesGraph k m` (`k C_m`) has girth `m`. -/
theorem girth_disjointCyclesGraph {k m : ℕ} (hk : 1 ≤ k) (hm : 3 ≤ m) :
    (disjointCyclesGraph k m).girth = m := by
  let emb := cycleGraphToDisjointCyclesEmb ⟨0, hk⟩ m
  have hc_m : ∃ (u : Fin m) (c : (cycleGraph m).Walk u u), c.IsCycle ∧ c.length = m := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    exact ⟨0, cycleGraph.cycle n, cycleGraph.isCycle_cycle, cycleGraph.length_cycle⟩
  obtain ⟨u, c, hc, hlen⟩ := hc_m
  let c' := c.map emb.toHom
  have hc'_cyc : c'.IsCycle := hc.map emb.injective
  have hle : (disjointCyclesGraph k m).girth ≤ m := by
    have hg := hc'_cyc.girth_le_length
    simpa [c', hlen] using hg
  have hna : ¬ (disjointCyclesGraph k m).IsAcyclic := fun ha ↦ ha c' hc'_cyc
  obtain ⟨x, w, hw, hw_len⟩ := exists_girth_eq_length.mpr hna
  have hw₂_cyc : (w.map (disjointCyclesGraphSndHom k m)).IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, by simpa using hw.ne_nil, ?_⟩
    · rw [Walk.isTrail_def, Walk.edges_map]
      refine hw.edges_nodup.map_on ?_
      intro e₁ he₁ e₂ he₂ heq
      rcases e₁ with ⟨a₁, b₁⟩
      rcases e₂ with ⟨a₂, b₂⟩
      have ha₁ : a₁ ∈ w.support := Walk.fst_mem_support_of_mem_edges w he₁
      have hb₁ : b₁ ∈ w.support := Walk.snd_mem_support_of_mem_edges w he₁
      have ha₂ : a₂ ∈ w.support := Walk.fst_mem_support_of_mem_edges w he₂
      have hb₂ : b₂ ∈ w.support := Walk.snd_mem_support_of_mem_edges w he₂
      change s(a₁.2, b₁.2) = s(a₂.2, b₂.2) at heq
      rw [Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨disjointCyclesGraphSndHom_injective_on_support w ha₁ ha₂ h1,
          disjointCyclesGraphSndHom_injective_on_support w hb₁ hb₂ h2⟩
      · exact Or.inr ⟨disjointCyclesGraphSndHom_injective_on_support w ha₁ hb₂ h1,
          disjointCyclesGraphSndHom_injective_on_support w hb₁ ha₂ h2⟩
    · rw [Walk.support_map]
      have htail : (w.support.map (disjointCyclesGraphSndHom k m)).tail =
          w.support.tail.map (disjointCyclesGraphSndHom k m) := by
        cases w <;> rfl
      rw [htail]
      exact hw.support_nodup.map_on fun a ha b hb h ↦
        disjointCyclesGraphSndHom_injective_on_support w
          (List.mem_of_mem_tail ha) (List.mem_of_mem_tail hb) h
  have hge : m ≤ (disjointCyclesGraph k m).girth := by
    have hg₂ := hw₂_cyc.girth_le_length
    rw [girth_cycleGraph_of_three_le hm, Walk.length_map, ← hw_len] at hg₂
    exact hg₂
  exact le_antisymm hle hge

end ModelsAndC4Free

end Papers.arxiv_2309_06338
