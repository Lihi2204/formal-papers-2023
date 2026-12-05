module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Zhi-Zhong Chen, Guohui Lin,
   Zhaohui Zhan, "An Approximation Algorithm for Covering Vertices by 4^+-Paths",
   arXiv:2304.12779, https://arxiv.org/abs/2304.12779. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12779.Operations

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Bounding `opt(G)` and Step 5(b) Packing (Notations 8–9 and Lemma 17)

This module formalizes Section 3.5 of Gong–Chen–Lin–Zhan (`arXiv:2304.12779`):

- **Notations 8–9 (`setR`, `setK`, `compRCount`, `setKi`, `setKic`, `setRc`, `setUc`, `graphGc`,
  `main.tex:1822–1861`)**.
- **Lemma 17 (`lemma17`, `main.tex:1863`)**: at any terminal state,
  `opt(G) ≤ opt(G_c) + 7 * ∑_{i=1}^5 i * |𝒦_i|`.
- **Step 5(b) packing (`RescueState.exists_fivePath_packing_Rc`, `card_graphGc_add_five_le`)**:
  disjoint `5⁺`-paths `⋃_{v ∈ R_c} P_v` inside `R_c ∪ U_c` of total order `≥ 5 * |R_c|`.
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section Notations89AndLemma17

variable {V : Type*}

/-- **Notation 8 (`nota08`, `main.tex:1822`)**: The set `R ⊆ V(H)` of vertices that are `2`-anchors
or responsible `1`-anchors in `H + C`. -/
def RescueState.setR {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : Set V :=
  {v : V | ∃ Kc, st.IsCenter Kc ∧ Kc.IsAnchor v ∧
    (st.anchorDeg Kc v = 2 ∨ st.IsResponsibleAnchor Kc v)}

/-- Characterization of `RescueState.setR`. -/
theorem RescueState.mem_setR_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {v : V} :
    v ∈ st.setR ↔ ∃ Kc, st.IsCenter Kc ∧ Kc.IsAnchor v ∧
      (st.anchorDeg Kc v = 2 ∨ st.IsResponsibleAnchor Kc v) := by rfl

/-- **Notation 9 (`𝒦`, `main.tex:1841`)**: Set of components of `H + C` that are not isolated bad
components of `H` (indexed 1:1 by their center elements `Kc`). -/
def RescueState.setK {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : Set (HComp G) :=
  {Kc : HComp G | st.IsCenter Kc}

/-- Characterization of `RescueState.setK`. -/
theorem RescueState.mem_setK_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {Kc : HComp G} :
    Kc ∈ st.setK ↔ st.IsCenter Kc := by rfl

/-- `|R ∩ V(K)|` for a component `K ∈ 𝒦` centered at `Kc`. -/
noncomputable def RescueState.compRCount {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) : ℕ :=
  (st.setR ∩ st.compVerts Kc).ncard

/-- Characterization of `RescueState.compRCount` as the cardinality of `setR ∩ compVerts Kc`. -/
theorem RescueState.compRCount_eq_ncard {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (Kc : HComp G) :
    st.compRCount Kc = (st.setR ∩ st.compVerts Kc).ncard := by rfl

/-- Helper: `twoAnchorCount` equals `{a | Kc.IsAnchor a ∧ st.anchorDeg Kc a = 2}.ncard` on any
non-triangle component `Kc`. -/
private theorem twoAnchorCount_eq_ncard {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hnt : ¬Kc.isTriangle) :
    st.twoAnchorCount Kc = {a : V | Kc.IsAnchor a ∧ st.anchorDeg Kc a = 2}.ncard := by
  classical
  cases Kc with
  | triangle v w u hnd h1 h2 h3 =>
    exact absurd (HComp.isTriangle_triangle v w u hnd h1 h2 h3) hnt
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    rw [st.twoAnchorCount_star]
    let Kst : HComp G := .star c mSat extraSats hne hcn hmn hcm hextra
    let s : Finset V := {c}
    have heq : {a : V | Kst.IsAnchor a ∧ st.anchorDeg Kst a = 2} =
        ((s.filter fun a => st.anchorDeg Kst a = 2) : Set V) := by
      ext x; simp [s, Kst, HComp.isAnchor_star_iff]
    rw [heq, Set.ncard_coe_finset, Finset.card_filter]
    simp only [s, Kst, Finset.sum_singleton]
  | edge e =>
    rw [st.twoAnchorCount_edge]
    let s : Finset V := {e.v, e.w}
    have heq : {a : V | (HComp.edge e).IsAnchor a ∧ st.anchorDeg (.edge e) a = 2} =
        ((s.filter fun a => st.anchorDeg (.edge e) a = 2) : Set V) := by
      ext x; simp [s, HComp.isAnchor_edge_iff, EdgeComp.verts_eq]
    rw [heq, Set.ncard_coe_finset, Finset.card_filter]
    dsimp only [s]; rw [Finset.sum_pair e.adj.ne]
  | fivePath p =>
    rw [st.twoAnchorCount_fivePath]
    have hnd := p.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    let s : Finset V := {p.v₁, p.v₂, p.v₃, p.v₄, p.v₅}
    have heq : {a : V | (HComp.fivePath p).IsAnchor a ∧ st.anchorDeg (.fivePath p) a = 2} =
        ((s.filter fun a => st.anchorDeg (.fivePath p) a = 2) : Set V) := by
      ext x; simp [s, HComp.isAnchor_fivePath_iff, FivePathComp.verts_eq]
    rw [heq, Set.ncard_coe_finset, Finset.card_filter]
    dsimp only [s]
    rw [Finset.sum_insert (by simp [hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2]),
      Finset.sum_insert (by simp [hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2]),
      Finset.sum_insert (by simp [hnd.2.2.1.1, hnd.2.2.1.2]),
      Finset.sum_pair hnd.2.2.2.1]
    omega

/-- Exact formula: `|R ∩ V(K)| = twoAnchorCount Kc + respAnchorCount Kc` and `≤ 5`. -/
theorem RescueState.compRCount_eq [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc) :
    st.compRCount Kc = st.twoAnchorCount Kc + st.respAnchorCount Kc ∧
    st.compRCount Kc ≤ 5 := by
  have hKcp := st.isCenter_iff.mp hKc
  have heq : st.setR ∩ st.compVerts Kc =
      {v : V | Kc.IsAnchor v ∧ st.anchorDeg Kc v = 2} ∪
      {v : V | st.IsResponsibleAnchor Kc v} := by
    ext v
    simp only [Set.mem_inter_iff, st.mem_setR_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨Kc', hKc', hv_anc', h2orR⟩, hv_comp⟩
      have hEq : Kc' = Kc := by
        by_contra hne
        have hvKc' : v ∈ Kc'.verts := HComp.mem_verts_of_isAnchor hv_anc'
        rcases st.mem_compVerts_iff.mp hv_comp with hvK | ⟨S, hSm, hvS⟩
        · exact Set.disjoint_left.mp
            (res.disjoint_comps (st.isCenter_iff.mp hKc').1 hKcp.1 hne) hvKc' hvK
        · obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp hSm
          have hne' : Kc' ≠ S := fun h => by
            have hnone := (st.isCenter_iff.mp hKc').2.1
            rw [h, hsat] at hnone; cases hnone
          exact Set.disjoint_left.mp
            (res.disjoint_comps (st.isCenter_iff.mp hKc').1 (st.sat_mem_bad S Kc a w hsat).1 hne')
            hvKc' hvS
      subst hEq
      rcases h2orR with h2 | hR
      · exact Or.inl ⟨hv_anc', h2⟩
      · exact Or.inr hR
    · rintro (⟨hv_anc, h2⟩ | hR)
      · exact ⟨⟨Kc, hKc, hv_anc, Or.inl h2⟩,
          st.mem_compVerts_iff.mpr (Or.inl (HComp.mem_verts_of_isAnchor hv_anc))⟩
      · have hv_anc := (st.isResponsibleAnchor_iff.mp hR).2.1
        exact ⟨⟨Kc, hKc, hv_anc, Or.inr hR⟩,
          st.mem_compVerts_iff.mpr (Or.inl (HComp.mem_verts_of_isAnchor hv_anc))⟩
  have hdisj : Disjoint {v : V | Kc.IsAnchor v ∧ st.anchorDeg Kc v = 2}
      {v : V | st.IsResponsibleAnchor Kc v} := by
    rw [Set.disjoint_left]
    intro v ⟨_, h2⟩ hR
    have h1 := (st.isResponsibleAnchor_iff.mp hR).2.2.1
    omega
  have hsum : st.compRCount Kc = st.twoAnchorCount Kc + st.respAnchorCount Kc := by
    rw [RescueState.compRCount, heq,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      twoAnchorCount_eq_ncard st (st.lemma07.1 Kc hKc), RescueState.respAnchorCount_eq]
  have hle5 : st.compRCount Kc ≤ 5 := by
    have hsub : st.setR ∩ st.compVerts Kc ⊆ {v : V | Kc.IsAnchor v} := by
      rw [heq]; rintro v (⟨h, _⟩ | hR)
      · exact h
      · exact (st.isResponsibleAnchor_iff.mp hR).2.1
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    cases Kc with
    | triangle v u z hnd h1 h2 h3 =>
      exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2 h3) (st.lemma07.1 _ hKc)
    | star c mSat extraSats hne hcn hmn hcm hextra =>
      have : {v : V | (HComp.star c mSat extraSats hne hcn hmn hcm hextra).IsAnchor v} = {c} := by
        ext v; simp [HComp.isAnchor_star_iff]
      rw [this, Set.ncard_singleton]; omega
    | edge e =>
      have : {v : V | (HComp.edge e).IsAnchor v} = {e.v, e.w} := by
        ext v; simp [HComp.isAnchor_edge_iff, EdgeComp.verts_eq]
      rw [this]
      exact ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])).trans (by omega)
    | fivePath p =>
      have : {v : V | (HComp.fivePath p).IsAnchor v} = {p.v₁, p.v₂, p.v₃, p.v₄, p.v₅} := by
        ext v; simp [HComp.isAnchor_fivePath_iff, FivePathComp.verts_eq]
      rw [this]
      refine (Set.ncard_insert_le _ _).trans ?_
      refine Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans ?_) 1
      refine Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans ?_) 1
      exact Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) 1
  exact ⟨hsum, hle5⟩

/-- **Notation 9 (`𝒦_i`, `main.tex:1844`)**: Subset of `𝒦` with `|R ∩ V(K)| = i`. -/
def RescueState.setKi {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (i : ℕ) : Set (HComp G) :=
  {Kc : HComp G | st.IsCenter Kc ∧ st.compRCount Kc = i}

/-- Characterization of `RescueState.setKi`. -/
theorem RescueState.mem_setKi_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {i : ℕ} {Kc : HComp G} :
    Kc ∈ st.setKi i ↔ st.IsCenter Kc ∧ st.compRCount Kc = i := by rfl

/-- **Notation 9 (`𝒦_{i,c}`, `main.tex:1848`)**: Critical components in `𝒦_i`. -/
def RescueState.setKic {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (i : ℕ) : Set (HComp G) :=
  {Kc : HComp G | Kc ∈ st.setKi i ∧ st.IsCritical Kc}

/-- Characterization of `RescueState.setKic`. -/
theorem RescueState.mem_setKic_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {i : ℕ} {Kc : HComp G} :
    Kc ∈ st.setKic i ↔ Kc ∈ st.setKi i ∧ st.IsCritical Kc := by rfl

/-- **Notation 9 (`R_c`, `main.tex:1854`)**: The set of `2`-anchors in critical components. -/
def RescueState.setRc {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : Set V :=
  {v : V | ∃ Kc, st.IsCriticalAnchor Kc v}

/-- Characterization of `RescueState.setRc`. -/
theorem RescueState.mem_setRc_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {v : V} :
    v ∈ st.setRc ↔ ∃ Kc, st.IsCriticalAnchor Kc v := by rfl

/-- **Notation 9 (`U_c`, `main.tex:1857`)**: Vertices appearing in critical satellite elements. -/
def RescueState.setUc {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : Set V :=
  {w : V | ∃ S, st.IsCriticalSat S ∧ w ∈ S.verts}

/-- Characterization of `RescueState.setUc`. -/
theorem RescueState.mem_setUc_iff {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {w : V} :
    w ∈ st.setUc ↔ ∃ S, st.IsCriticalSat S ∧ w ∈ S.verts := by rfl

/-- **Notation 9 (`G_c`, `main.tex:1859`)**: The induced subgraph `G[V(G) \ (R_c ∪ U_c)]`. -/
def RescueState.graphGc {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : SimpleGraph {v : V // v ∈ (st.setRc ∪ st.setUc)ᶜ} :=
  G.induce (st.setRc ∪ st.setUc)ᶜ

/-- Lifting any feasible `4⁺`-path packing of `G_c` back into `G` inside `(R_c ∪ U_c)ᶜ`. -/
theorem RescueState.lift_packing_graphGc {G : SimpleGraph V} {res : Phase1Result G}
    {st : RescueState res} {ℱ : Set st.graphGc.Subgraph} (hℱ : IsFeasiblePacking st.graphGc ℱ) :
    ∃ ℱ' : Set G.Subgraph, IsFeasiblePacking G ℱ' ∧
      packingVertices ℱ' = Subtype.val '' packingVertices ℱ ∧
      packingOrder ℱ' = packingOrder ℱ :=
  hℱ.map_induce

/-- `|R| = ∑_{i=1}^5 i * |𝒦_i|` (`main.tex:1876`). -/
theorem RescueState.ncard_setR_eq_sum [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) :
    st.setR.ncard = ∑ i ∈ Finset.Icc 1 5, i * (st.setKi i).ncard := by
  classical
  have hfinK : st.setK.Finite :=
    (List.finite_toSet res.comps).subset fun Kc h => (st.isCenter_iff.mp h).1
  let sK : Finset (HComp G) := hfinK.toFinset
  have hpart : st.setR = ⋃ Kc ∈ sK, (st.setR ∩ st.compVerts Kc) := by
    ext v; simp only [Set.mem_iUnion, Set.mem_inter_iff, sK, hfinK.mem_toFinset, exists_prop]
    constructor
    · intro hv
      obtain ⟨Kc, hKc, hv_anc, _⟩ := st.mem_setR_iff.mp hv
      exact ⟨Kc, hKc, hv, st.mem_compVerts_iff.mpr (Or.inl (HComp.mem_verts_of_isAnchor hv_anc))⟩
    · rintro ⟨_, _, hv, _⟩; exact hv
  have hpw : (sK : Set (HComp G)).Pairwise fun K₁ K₂ =>
      Disjoint (st.setR ∩ st.compVerts K₁) (st.setR ∩ st.compVerts K₂) := by
    intro K₁ h1 K₂ h2 hne
    exact (st.disjoint_compVerts (hfinK.mem_toFinset.mp h1) (hfinK.mem_toFinset.mp h2) hne).mono
      Set.inter_subset_right Set.inter_subset_right
  have hsumK : st.setR.ncard = ∑ Kc ∈ sK, st.compRCount Kc := by
    rw [hpart, ncard_biUnion_finset_of_pairwiseDisjoint sK _ hpw]
    rfl
  rw [hsumK]
  have hpart_Icc : ∑ Kc ∈ sK, st.compRCount Kc =
      ∑ i ∈ Finset.Icc 0 5, ∑ Kc ∈ sK.filter (fun Kc => st.compRCount Kc = i),
        st.compRCount Kc := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := st.compRCount) (t := Finset.Icc 0 5)]
    intro Kc hKc
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (st.compRCount_eq (hfinK.mem_toFinset.mp hKc)).2⟩
  rw [hpart_Icc]
  have h0 : Finset.Icc 0 5 = insert 0 (Finset.Icc 1 5) := by decide
  rw [h0, Finset.sum_insert (by decide)]
  have hzero : ∑ Kc ∈ sK.filter (fun Kc => st.compRCount Kc = 0), st.compRCount Kc = 0 := by
    apply Finset.sum_eq_zero; intro Kc hKc; exact (Finset.mem_filter.mp hKc).2
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∑ Kc ∈ sK.filter (fun Kc => st.compRCount Kc = i), st.compRCount Kc =
      (sK.filter (fun Kc => st.compRCount Kc = i)).card * i := by
    rw [Finset.sum_congr rfl fun Kc hKc => (Finset.mem_filter.mp hKc).2, Finset.sum_const,
      smul_eq_mul]
  rw [hconst, mul_comm]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1; ext Kc
  simp [sK, hfinK.mem_toFinset, st.mem_setKi_iff, st.mem_setK_iff]

/-- `|R_c| = |𝒦_{1,c}| + 2 * |𝒦_{2,c}|` (`main.tex:1854, 1913`). -/
theorem RescueState.ncard_setRc_eq [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) :
    st.setRc.ncard = (st.setKic 1).ncard + 2 * (st.setKic 2).ncard := by
  classical
  have hfinC : {Kc : HComp G | st.IsCritical Kc}.Finite :=
    (List.finite_toSet res.comps).subset fun Kc h =>
      (st.isCenter_iff.mp (st.isRawCritical_iff.mp (st.isCritical_iff.mp h).1).1).1
  let sC : Finset (HComp G) := hfinC.toFinset
  have hpart : st.setRc = ⋃ Kc ∈ sC, {v : V | Kc.IsAnchor v ∧ st.anchorDeg Kc v = 2} := by
    ext v; simp only [st.mem_setRc_iff, st.isCriticalAnchor_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq, sC, hfinC.mem_toFinset, exists_prop]
  have hpw : (sC : Set (HComp G)).Pairwise fun K₁ K₂ =>
      Disjoint {v : V | K₁.IsAnchor v ∧ st.anchorDeg K₁ v = 2}
        {v : V | K₂.IsAnchor v ∧ st.anchorDeg K₂ v = 2} := by
    intro K₁ h1 K₂ h2 hne
    have hK₁ := (st.isRawCritical_iff.mp (st.isCritical_iff.mp (hfinC.mem_toFinset.mp h1)).1).1
    have hK₂ := (st.isRawCritical_iff.mp (st.isCritical_iff.mp (hfinC.mem_toFinset.mp h2)).1).1
    exact (res.disjoint_comps (st.isCenter_iff.mp hK₁).1 (st.isCenter_iff.mp hK₂).1 hne).mono
      (fun v hv => HComp.mem_verts_of_isAnchor hv.1) (fun v hv => HComp.mem_verts_of_isAnchor hv.1)
  rw [hpart, ncard_biUnion_finset_of_pairwiseDisjoint sC _ hpw]
  have hsum : ∑ Kc ∈ sC, ({v : V | Kc.IsAnchor v ∧ st.anchorDeg Kc v = 2}).ncard =
      ∑ Kc ∈ sC, st.twoAnchorCount Kc :=
    Finset.sum_congr rfl fun Kc hKc =>
      (twoAnchorCount_eq_ncard st
        (st.lemma07.1 Kc (st.isRawCritical_iff.mp
          (st.isCritical_iff.mp (hfinC.mem_toFinset.mp hKc)).1).1)).symm
  rw [hsum]
  have hcrit_r : ∀ Kc, st.IsCritical Kc →
      st.compRCount Kc = st.twoAnchorCount Kc ∧
      (st.twoAnchorCount Kc = 1 ∨ st.twoAnchorCount Kc = 2) := by
    intro Kc hcr
    have hraw := (st.isCritical_iff.mp hcr).1
    have hKc := (st.isRawCritical_iff.mp hraw).1
    have hnr : ¬st.IsResponsible Kc := st.not_isCritical_and_isResponsible hcr
    have hrc0 : st.respAnchorCount Kc = 0 := by
      have hempty : {v : V | st.IsResponsibleAnchor Kc v} = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hr => hnr (st.isResponsible_iff.mpr ⟨v, hr⟩)
      rw [RescueState.respAnchorCount_eq, hempty, Set.ncard_empty]
    have h1 := (st.compRCount_eq hKc).1
    exact ⟨by omega, (st.rawCritical_structure hraw).1⟩
  have hpart12 : ∑ Kc ∈ sC, st.twoAnchorCount Kc =
      (sC.filter fun Kc => st.twoAnchorCount Kc = 1).card +
      2 * (sC.filter fun Kc => st.twoAnchorCount Kc = 2).card := by
    have hsplit : ∑ Kc ∈ sC, st.twoAnchorCount Kc =
        ∑ i ∈ ({1, 2} : Finset ℕ), ∑ Kc ∈ sC.filter (fun Kc => st.twoAnchorCount Kc = i),
          st.twoAnchorCount Kc := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := st.twoAnchorCount) (t := {1, 2})]
      intro Kc hKc
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact (hcrit_r Kc (hfinC.mem_toFinset.mp hKc)).2
    rw [hsplit, Finset.sum_pair (by decide)]
    have s1 : ∑ Kc ∈ sC.filter (fun Kc => st.twoAnchorCount Kc = 1), st.twoAnchorCount Kc =
        (sC.filter fun Kc => st.twoAnchorCount Kc = 1).card := by
      rw [Finset.sum_congr rfl fun Kc hKc => (Finset.mem_filter.mp hKc).2, Finset.sum_const,
        smul_eq_mul, mul_one]
    have s2 : ∑ Kc ∈ sC.filter (fun Kc => st.twoAnchorCount Kc = 2), st.twoAnchorCount Kc =
        2 * (sC.filter fun Kc => st.twoAnchorCount Kc = 2).card := by
      rw [Finset.sum_congr rfl fun Kc hKc => (Finset.mem_filter.mp hKc).2, Finset.sum_const,
        smul_eq_mul, mul_comm]
    rw [s1, s2]
  rw [hpart12]
  congr 1
  · rw [← Set.ncard_coe_finset]; congr 1; ext Kc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, sC, hfinC.mem_toFinset,
      st.mem_setKic_iff, st.mem_setKi_iff]
    constructor
    · rintro ⟨hcr, h1⟩
      exact ⟨⟨(st.isRawCritical_iff.mp (st.isCritical_iff.mp hcr).1).1,
        (hcrit_r Kc hcr).1.trans h1⟩, hcr⟩
    · rintro ⟨⟨_, hr1⟩, hcr⟩
      exact ⟨hcr, (hcrit_r Kc hcr).1.symm.trans hr1⟩
  · congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext Kc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, sC, hfinC.mem_toFinset,
      st.mem_setKic_iff, st.mem_setKi_iff]
    constructor
    · rintro ⟨hcr, h2⟩
      exact ⟨⟨(st.isRawCritical_iff.mp (st.isCritical_iff.mp hcr).1).1,
        (hcrit_r Kc hcr).1.trans h2⟩, hcr⟩
    · rintro ⟨⟨_, hr2⟩, hcr⟩
      exact ⟨hcr, (hcrit_r Kc hcr).1.symm.trans hr2⟩

/-- Helper: if a walk in `G` has a vertex in `S` and a vertex outside `S`, then some step crosses
from `S` to `Sᶜ`. -/
private theorem walk_exists_crossing_edge {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (S : Set V) (h1 : ∃ x ∈ w.support, x ∈ S) (h2 : ∃ y ∈ w.support, y ∉ S) :
    ∃ a b : V, a ∈ w.support ∧ b ∈ w.support ∧ G.Adj a b ∧ a ∈ S ∧ b ∉ S := by
  induction w with
  | nil =>
    obtain ⟨x, hx, hxS⟩ := h1; obtain ⟨y, hy, hyS⟩ := h2
    simp only [Walk.support_nil, List.mem_singleton] at hx hy
    subst hx; subst hy; exact absurd hxS hyS
  | @cons u₁ u₂ v₁ hadj rest ih =>
    by_cases hu1 : u₁ ∈ S
    · by_cases hu2 : u₂ ∈ S
      · obtain ⟨y, hy, hyS⟩ := h2
        have hy_rest : y ∈ rest.support := by
          rcases List.mem_cons.mp hy with rfl | h
          · exact absurd hu1 hyS
          · exact h
        obtain ⟨a, b, ha, hb, hab, haS, hbS⟩ :=
          ih ⟨u₂, Walk.start_mem_support rest, hu2⟩ ⟨y, hy_rest, hyS⟩
        exact ⟨a, b, List.mem_cons_of_mem u₁ ha, List.mem_cons_of_mem u₁ hb, hab, haS, hbS⟩
      · exact ⟨u₁, u₂, List.mem_cons_self, List.mem_cons_of_mem u₁ (Walk.start_mem_support rest),
          hadj, hu1, hu2⟩
    · by_cases hu2 : u₂ ∈ S
      · exact ⟨u₂, u₁, List.mem_cons_of_mem u₁ (Walk.start_mem_support rest), List.mem_cons_self,
          hadj.symm, hu2, hu1⟩
      · obtain ⟨x, hx, hxS⟩ := h1
        have hx_rest : x ∈ rest.support := by
          rcases List.mem_cons.mp hx with rfl | h
          · exact absurd hxS hu1
          · exact h
        obtain ⟨a, b, ha, hb, hab, haS, hbS⟩ :=
          ih ⟨x, hx_rest, hxS⟩ ⟨u₂, Walk.start_mem_support rest, hu2⟩
        exact ⟨a, b, List.mem_cons_of_mem u₁ ha, List.mem_cons_of_mem u₁ hb, hab, haS, hbS⟩

/-- **Lemma 17 (`lemma17`, `main.tex:1863`)**: At any terminal state `st` (none of Operations 1–3
applicable), `opt(G) ≤ opt(G_c) + 7 * ∑_{i=1}^5 i * |𝒦_i|`. -/
theorem lemma17 [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (hterm : ¬OpApplicable st) :
    opt G ≤ opt st.graphGc + 7 * ∑ i ∈ Finset.Icc 1 5, i * (st.setKi i).ncard := by
  classical
  rw [← st.ncard_setR_eq_sum]
  obtain ⟨ℱ, hℱb, hℱord⟩ := fact01_exists_opt_bounded G
  have hℱb' := isBoundedFeasiblePacking_iff.mp hℱb
  have hℱp := isFeasiblePacking_iff.mp hℱb'.1
  let RU : Set V := st.setRc ∪ st.setUc
  let ℱ_hit : Set G.Subgraph := {P ∈ ℱ | (P.verts ∩ RU).Nonempty}
  let ℱ_keep : Set G.Subgraph := {P ∈ ℱ | Disjoint P.verts RU}
  have hℱ_part : ℱ = ℱ_keep ∪ ℱ_hit := by
    ext P; simp only [ℱ_keep, ℱ_hit, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hP
      by_cases hne : (P.verts ∩ RU).Nonempty
      · exact Or.inr ⟨hP, hne⟩
      · exact Or.inl ⟨hP,
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)⟩
    · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
  have hℱ_disj : Disjoint (packingVertices ℱ_keep) (packingVertices ℱ_hit) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨P₁, hP₁, hxP₁⟩ := mem_packingVertices_iff.mp hx1
    obtain ⟨P₂, hP₂, hxP₂⟩ := mem_packingVertices_iff.mp hx2
    have hne : P₁ ≠ P₂ := fun h => by
      subst h; obtain ⟨y, hy1, hy2⟩ := hP₂.2
      exact Set.disjoint_left.mp hP₁.2 hy1 hy2
    exact Set.disjoint_left.mp (hℱp.2 hP₁.1 hP₂.1 hne) hxP₁ hxP₂
  have hord_split : packingOrder ℱ = packingOrder ℱ_keep + packingOrder ℱ_hit := by
    have hvp : packingVertices ℱ = packingVertices ℱ_keep ∪ packingVertices ℱ_hit := by
      ext x; simp [mem_packingVertices_iff, hℱ_part, or_and_right, exists_or]
    rw [packingOrder_eq_ncard, hvp, Set.ncard_union_eq hℱ_disj (Set.toFinite _) (Set.toFinite _),
      ← packingOrder_eq_ncard, ← packingOrder_eq_ncard]
  -- Bound 1: `packingOrder ℱ_keep ≤ opt st.graphGc`.
  have hkeep_le : packingOrder ℱ_keep ≤ opt st.graphGc := by
    have hsub_keep : ∀ P : ℱ_keep, P.1.verts ⊆ RUᶜ := fun P x hx =>
      Set.disjoint_left.mp P.2.2 hx
    have hlift : ∀ P : ℱ_keep, ∃ Q : st.graphGc.Subgraph,
        IsGeKPath st.graphGc 4 Q ∧ Subtype.val '' Q.verts = P.1.verts := fun P =>
      (hℱp.1 P.1 P.2.1).restrict_induce (hsub_keep P)
    choose fQ hfQ_path hfQ_verts using hlift
    let 𝒢 : Set st.graphGc.Subgraph := Set.range fQ
    have h𝒢 : IsFeasiblePacking st.graphGc 𝒢 := by
      refine isFeasiblePacking_iff.mpr ⟨?_, ?_⟩
      · rintro Q ⟨P, rfl⟩; exact hfQ_path P
      · rintro Q₁ ⟨P₁, rfl⟩ Q₂ ⟨P₂, rfl⟩ hne
        have hPne : P₁.1 ≠ P₂.1 := fun h => hne (congrArg fQ (Subtype.ext h))
        rw [Set.disjoint_left]
        intro x hx1 hx2
        have hx1' : x.1 ∈ P₁.1.verts := by rw [← hfQ_verts P₁]; exact ⟨x, hx1, rfl⟩
        have hx2' : x.1 ∈ P₂.1.verts := by rw [← hfQ_verts P₂]; exact ⟨x, hx2, rfl⟩
        exact Set.disjoint_left.mp (hℱp.2 P₁.2.1 P₂.2.1 hPne) hx1' hx2'
    have himg : Subtype.val '' packingVertices 𝒢 = packingVertices ℱ_keep := by
      ext v; simp only [Set.mem_image, mem_packingVertices_iff, 𝒢, Set.mem_range]
      constructor
      · rintro ⟨x, ⟨Q, ⟨P, rfl⟩, hxQ⟩, rfl⟩
        exact ⟨P.1, P.2, hfQ_verts P ▸ ⟨x, hxQ, rfl⟩⟩
      · rintro ⟨P, hP, hvP⟩
        have hv' : v ∈ Subtype.val '' (fQ ⟨P, hP⟩).verts := by rw [hfQ_verts ⟨P, hP⟩]; exact hvP
        obtain ⟨x, hx, rfl⟩ := hv'
        exact ⟨x, ⟨fQ ⟨P, hP⟩, ⟨⟨P, hP⟩, rfl⟩, hx⟩, rfl⟩
    have hord_eq : packingOrder ℱ_keep = packingOrder 𝒢 := by
      rw [packingOrder_eq_ncard, packingOrder_eq_ncard, ← himg,
        Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hord_eq ▸ h𝒢.packingOrder_le_opt
  -- Bound 2: every `P ∈ ℱ_hit` intersects `st.setR`, so `ℱ_hit.ncard ≤ st.setR.ncard`, hence
  -- `packingOrder ℱ_hit ≤ 7 * st.setR.ncard`!
  have hhit_R : ∀ P ∈ ℱ_hit, (P.verts ∩ st.setR).Nonempty := by
    intro P ⟨hPℱ, x, hxP, hxRU⟩
    rcases hxRU with hxRc | hxUc
    · obtain ⟨Kc, hca'⟩ := st.mem_setRc_iff.mp hxRc
      have hca := st.isCriticalAnchor_iff.mp hca'
      exact ⟨x, hxP, st.mem_setR_iff.mpr
        ⟨Kc, (st.isRawCritical_iff.mp (st.isCritical_iff.mp hca.1).1).1, hca.2.1, Or.inl hca.2.2⟩⟩
    · obtain ⟨S, hScrit, hxS⟩ := st.mem_setUc_iff.mp hxUc
      obtain ⟨K, a, w₀, hsatS, _⟩ := st.isCriticalSat_iff.mp hScrit
      have hSbad := st.sat_mem_bad S K a w₀ hsatS
      obtain ⟨u, v, w, hw, hlen, rfl⟩ := isGeKPath_iff.mp (hℱp.1 P hPℱ)
      have hnot_sub : ¬w.toSubgraph.verts ⊆ S.verts := by
        intro hsub
        obtain ⟨Q', hQ', _⟩ := (hℱp.1 w.toSubgraph hPℱ).restrict_induce hsub
        exact res.bad_no_geFourPath hSbad.1 hSbad.2 Q' hQ'
      rw [Set.not_subset] at hnot_sub
      obtain ⟨y, hyP, hyNotS⟩ := hnot_sub
      obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, ha₁S, hb₁NotS⟩ :=
        walk_exists_crossing_edge w S.verts ⟨x, by simpa using hxP, hxS⟩ ⟨y, by simpa using hyP,
          hyNotS⟩
      have hb₁R : b₁ ∈ st.setR := by
        by_contra hnotR
        have hnot2 : ¬∃ K', st.IsCenter K' ∧ K'.IsAnchor b₁ ∧ st.anchorDeg K' b₁ = 2 := by
          rintro ⟨K', h1, h2, h3⟩; exact hnotR (st.mem_setR_iff.mpr ⟨K', h1, h2, Or.inl h3⟩)
        have hnotR1 : ¬∃ K', st.IsResponsibleAnchor K' b₁ := by
          rintro ⟨K', hR1⟩
          exact hnotR (st.mem_setR_iff.mpr
            ⟨K', (st.isResponsibleAnchor_iff.mp hR1).1, (st.isResponsibleAnchor_iff.mp hR1).2.1,
              Or.inr hR1⟩)
        exact hterm (opApplicable_iff.mpr ⟨S, a₁, b₁,
          lemma15 st hScrit ha₁S hb₁NotS hab₁ hnot2 hnotR1⟩)
      exact ⟨b₁, by simpa using hb₁, hb₁R⟩
  have hhit_le : packingOrder ℱ_hit ≤ 7 * st.setR.ncard := by
    have hfinH : ℱ_hit.Finite := by
      have : Finite (G.Subgraph) := Finite.of_injective
        (fun H : G.Subgraph => (H.verts, H.Adj))
        (fun H₁ H₂ h => by
          cases H₁; cases H₂; simp only [Prod.mk.injEq] at h
          congr
          · exact h.1
          · exact h.2)
      exact Set.toFinite _
    let sH : Finset G.Subgraph := hfinH.toFinset
    have hcard_le : sH.card ≤ st.setR.ncard := by
      have : Finite ℱ_hit := hfinH.to_subtype
      choose g hgP hgR using fun P : ℱ_hit => hhit_R P.1 P.2
      have hinj : Function.Injective g := by
        intro P₁ P₂ heq
        by_contra hne
        exact Set.disjoint_left.mp
          (hℱp.2 P₁.2.1 P₂.2.1 (fun h => hne (Subtype.ext h))) (hgP P₁) (heq ▸ hgP P₂)
      have hsub : Set.range g ⊆ st.setR := by rintro _ ⟨P, rfl⟩; exact hgR P
      calc sH.card = ℱ_hit.ncard := by rw [← Set.ncard_coe_finset]; simp [sH]
        _ = Nat.card ℱ_hit := (Nat.card_coe_set_eq ℱ_hit).symm
        _ = (Set.range g).ncard := (Set.ncard_range_of_injective hinj).symm
        _ ≤ st.setR.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hverts_eq : packingVertices ℱ_hit = ⋃ P ∈ sH, P.verts := by
      ext v; simp [mem_packingVertices_iff, sH, hfinH.mem_toFinset]
    have hpwH : (sH : Set G.Subgraph).Pairwise fun P₁ P₂ => Disjoint P₁.verts P₂.verts :=
      fun P₁ h1 P₂ h2 hne =>
        hℱp.2 (hfinH.mem_toFinset.mp h1).1 (hfinH.mem_toFinset.mp h2).1 hne
    rw [packingOrder_eq_ncard, hverts_eq, ncard_biUnion_finset_of_pairwiseDisjoint sH _ hpwH]
    calc ∑ P ∈ sH, P.verts.ncard ≤ ∑ _P ∈ sH, 7 :=
          Finset.sum_le_sum fun P hP => hℱb'.2 P (hfinH.mem_toFinset.mp hP).1
      _ = 7 * sH.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 7 * st.setR.ncard := Nat.mul_le_mul_left 7 hcard_le
  rw [← hℱord, hord_split]
  omega

/-- **Step 5(b) packing (`main.tex:1930–1935`)**: For `R_c` (critical `2`-anchors), the union
`⋃_{v ∈ R_c} P_v` is a feasible packing of `G` entirely inside `R_c ∪ U_c` of order at least
`5 * |R_c|`. Consequently, whenever `R_c` is nonempty, `|V(G_c)| + 5 ≤ |V(G)|`. -/
theorem RescueState.exists_fivePath_packing_Rc [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) :
    ∃ ℱ : Set G.Subgraph, IsFeasiblePacking G ℱ ∧
      packingVertices ℱ ⊆ st.setRc ∪ st.setUc ∧
      5 * st.setRc.ncard ≤ packingOrder ℱ := by
  classical
  have hfinR : st.setRc.Finite := Set.toFinite _
  let sR : Finset V := hfinR.toFinset
  have hex : ∀ v : st.setRc, ∃ (Kc : HComp G) (P : G.Subgraph),
      st.IsCriticalAnchor Kc v.1 ∧ IsGeKPath G 4 P ∧
      5 ≤ P.verts.ncard ∧ P.verts ⊆ st.anchorRegion Kc {v.1} := fun v => by
    obtain ⟨Kc, hca⟩ := st.mem_setRc_iff.mp v.2
    have hca' := st.isCriticalAnchor_iff.mp hca
    have hKc := (st.isRawCritical_iff.mp (st.isCritical_iff.mp hca'.1).1).1
    obtain ⟨l, hlvp, hllen, hlreg⟩ := st.exists_anchorP hKc hca'.2.2
    have hlvpG : IsVertexPath G l := by
      have hp := isVertexPath_iff.mp hlvp
      exact isVertexPath_iff.mpr ⟨hp.1, hp.2.1.imp fun _ _ h => st.compGraph_le Kc h, hp.2.2⟩
    obtain ⟨P, hP, hPv, hPcard⟩ := hlvpG.exists_geKPath (k := 4) (by omega)
    exact ⟨Kc, P, hca, hP, by omega, fun x hx => by rw [hPv] at hx; exact hlreg x hx⟩
  choose fK fP hfca hfP hflen hfreg using hex
  -- Distinct `v₁, v₂ ∈ st.setRc` have disjoint `anchorRegion (fK vᵢ) {vᵢ}`!
  have hdisj_reg : ∀ v₁ v₂ : st.setRc, v₁ ≠ v₂ →
      Disjoint (st.anchorRegion (fK v₁) {v₁.1}) (st.anchorRegion (fK v₂) {v₂.1}) := by
    intro v₁ v₂ hne
    by_cases hK : fK v₁ = fK v₂
    · have h1 := st.isCriticalAnchor_iff.mp (hfca v₁)
      have h2 := st.isCriticalAnchor_iff.mp (hfca v₂)
      rw [← hK] at h2 ⊢
      exact st.disjoint_anchorRegion (st.isRawCritical_iff.mp (st.isCritical_iff.mp h1.1).1).1
        (Set.singleton_subset_iff.mpr (HComp.mem_verts_of_isAnchor h1.2.1))
        (Set.singleton_subset_iff.mpr (HComp.mem_verts_of_isAnchor h2.2.1))
        (Set.disjoint_singleton.mpr (fun h => hne (Subtype.ext h)))
    · have h1ca := st.isCriticalAnchor_iff.mp (hfca v₁)
      have h2ca := st.isCriticalAnchor_iff.mp (hfca v₂)
      have h1 := (st.isRawCritical_iff.mp (st.isCritical_iff.mp h1ca.1).1).1
      have h2 := (st.isRawCritical_iff.mp (st.isCritical_iff.mp h2ca.1).1).1
      have hsub1 : st.anchorRegion (fK v₁) {v₁.1} ⊆ st.compVerts (fK v₁) := by
        intro x hx; rw [st.mem_anchorRegion_iff] at hx; rw [st.mem_compVerts_iff]
        rcases hx with rfl | ⟨a, rfl, S, hSm, hxS⟩
        · exact Or.inl (HComp.mem_verts_of_isAnchor h1ca.2.1)
        · obtain ⟨w, hsat⟩ := st.mem_anchorSats_iff.mp hSm
          exact Or.inr ⟨S, st.mem_satsOf_iff.mpr ⟨v₁.1, w, hsat⟩, hxS⟩
      have hsub2 : st.anchorRegion (fK v₂) {v₂.1} ⊆ st.compVerts (fK v₂) := by
        intro x hx; rw [st.mem_anchorRegion_iff] at hx; rw [st.mem_compVerts_iff]
        rcases hx with rfl | ⟨a, rfl, S, hSm, hxS⟩
        · exact Or.inl (HComp.mem_verts_of_isAnchor h2ca.2.1)
        · obtain ⟨w, hsat⟩ := st.mem_anchorSats_iff.mp hSm
          exact Or.inr ⟨S, st.mem_satsOf_iff.mpr ⟨v₂.1, w, hsat⟩, hxS⟩
      exact (st.disjoint_compVerts h1 h2 hK).mono hsub1 hsub2
  let ℱ : Set G.Subgraph := Set.range fP
  have hfP_inj : Function.Injective fP := by
    intro v₁ v₂ heq
    by_contra hne
    have hneP : (fP v₁).verts.Nonempty := Set.nonempty_of_ncard_ne_zero (by have := hflen v₁; omega)
    obtain ⟨x, hx⟩ := hneP
    exact Set.disjoint_left.mp (hdisj_reg v₁ v₂ hne) (hfreg v₁ hx) (hfreg v₂ (heq ▸ hx))
  have hℱ : IsFeasiblePacking G ℱ := by
    refine isFeasiblePacking_iff.mpr ⟨?_, ?_⟩
    · rintro P ⟨v, rfl⟩; exact hfP v
    · rintro P₁ ⟨v₁, rfl⟩ P₂ ⟨v₂, rfl⟩ hne
      exact (hdisj_reg v₁ v₂ (fun h => hne (congrArg fP h))).mono (hfreg v₁) (hfreg v₂)
  have hsub_RU : packingVertices ℱ ⊆ st.setRc ∪ st.setUc := by
    intro x hx
    obtain ⟨P, ⟨v, rfl⟩, hxP⟩ := mem_packingVertices_iff.mp hx
    have hxreg := st.mem_anchorRegion_iff.mp (hfreg v hxP)
    rcases hxreg with rfl | ⟨a, rfl, S, hSm, hxS⟩
    · exact Or.inl v.2
    · obtain ⟨w, hsat⟩ := st.mem_anchorSats_iff.mp hSm
      exact Or.inr (st.mem_setUc_iff.mpr ⟨S, st.isCriticalSat_iff.mpr ⟨fK v, v.1, w, hsat, hfca v⟩,
        hxS⟩)
  have hord : 5 * st.setRc.ncard ≤ packingOrder ℱ := by
    have : Finite st.setRc := hfinR.to_subtype
    have : Fintype st.setRc := Fintype.ofFinite st.setRc
    let sV : Finset st.setRc := Finset.univ
    have hvp : packingVertices ℱ = ⋃ v ∈ sV, (fP v).verts := by
      ext x; simp [mem_packingVertices_iff, ℱ, sV]
    have hpw : (sV : Set st.setRc).Pairwise fun v₁ v₂ => Disjoint (fP v₁).verts (fP v₂).verts :=
      fun v₁ _ v₂ _ hne => (hdisj_reg v₁ v₂ hne).mono (hfreg v₁) (hfreg v₂)
    rw [packingOrder_eq_ncard, hvp, ncard_biUnion_finset_of_pairwiseDisjoint sV _ hpw]
    calc 5 * st.setRc.ncard = 5 * Nat.card st.setRc := by rw [Nat.card_coe_set_eq]
      _ = 5 * sV.card := by rw [Nat.card_eq_fintype_card]; rfl
      _ = ∑ _v ∈ sV, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ sV, (fP v).verts.ncard := Finset.sum_le_sum fun v _ => hflen v
  exact ⟨ℱ, hℱ, hsub_RU, hord⟩

/-- Whenever `R_c` is nonempty, `|V(G_c)| + 5 ≤ |V(G)|` (ensuring termination of Step 5 recursion
in at most `|V(G)| / 5` calls). -/
theorem RescueState.card_graphGc_add_five_le [Finite V] {G : SimpleGraph V}
    {res : Phase1Result G} (st : RescueState res) (hne : st.setRc.Nonempty) :
    Nat.card {v : V // v ∈ (st.setRc ∪ st.setUc)ᶜ} + 5 ≤ Nat.card V := by
  obtain ⟨ℱ, _, hsub, hord⟩ := st.exists_fivePath_packing_Rc
  have h1 : 1 ≤ st.setRc.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
  have h5 : 5 ≤ (st.setRc ∪ st.setUc).ncard := by
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [packingOrder_eq_ncard] at hord
    omega
  rw [Nat.card_coe_set_eq]
  have htot := Set.ncard_add_ncard_compl (st.setRc ∪ st.setUc)
  omega

end Notations89AndLemma17

end Papers.arxiv_2304_12779
