module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.ComputableComps

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Computable Kruskal Spanning-Tree Extension and Tree-Path Extraction

This module implements and certifies under `Turing.MultiTapeTM.ComputableInPolyTime` the greedy
spanning-tree extension `kruskalExtend` used in the polynomial-time construction of Lemma 12
(`arXiv:2302.04747`, Section 4), together with bidirectional unit-cost BFS tree-path extraction
`treeBfsEdges` matching `treePathVerts` exactly.

## Main definitions

* `Papers.arxiv_2302_04747.kruskalStep`, `Papers.arxiv_2302_04747.kruskalExtend`:
  1-pass greedy extension of a disjoint arborescence edge forest to a spanning tree.
* `Papers.arxiv_2302_04747.treeBfsEdges`: bidirectional unit-cost directed edges for a spanning
  tree on `⟨K, indRaw⟩`.

## Main results

* `Papers.arxiv_2302_04747.computableInPolyTime_kruskalExtend`
* `Papers.arxiv_2302_04747.kruskalExtend_spanningTree`: `kruskalExtend` produces a genuine
  `SpanningTree` extending the initial pairwise vertex-disjoint arborescences.
* `Papers.arxiv_2302_04747.computableInPolyTime_treeBfsEdges`
* `Papers.arxiv_2302_04747.traceBfs_treeBfsEdges_eq_treePathVerts`: `traceBfs` on `treeBfsEdges`
  recovers `treePathVerts T' r₁ v` exactly for every vertex `v`.
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open scoped Cslib.Complexity List

/-! ### Greedy Kruskal Extension -/

/-- One greedy Kruskal step: append edge index `j` iff its endpoints in `indRaw` do not yet lie in
the same weakly connected component of `(K, selected edges)`. -/
@[expose] def kruskalStep (K : List ℕ) (indRaw : List (ℕ × ℕ)) (acc : List ℕ) (j : ℕ) : List ℕ :=
  let e := indRaw.getD j (0, 0)
  let curEdges := acc.map fun idx => indRaw.getD idx (0, 0)
  let comps := weakCompsAfter K curEdges []
  if comps.any fun C => memNat e.1 C && memNat e.2 C then acc else acc ++ [j]

/-- Greedy 1-pass Kruskal extension of an initial edge-index list `initPos` to a spanning tree
of `⟨K, indRaw⟩`. -/
@[expose] def kruskalExtend (K : List ℕ) (indRaw : List (ℕ × ℕ)) (initPos : List ℕ) : List ℕ :=
  (List.range indRaw.length).foldl (kruskalStep K indRaw) initPos

/-- `kruskalStep` is computable in polynomial time when edge indices are encoded in unary. -/
private theorem computableInPolyTime_kruskalStep :
    ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        kruskalStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encList encUnary)) encUnary)
      (encList encUnary) := by
  let encG := encPair (encList encNat) (encList (encPair encNat encNat))
  let encGA := encPair encG (encList encUnary)
  let encIn := encPair encGA encUnary
  have hga := ComputableInPolyTime.fst encGA encUnary
  have hj_u := ComputableInPolyTime.snd encGA encUnary
  have hK := hga.fst'.fst'
  have hind := hga.fst'.snd'
  have hacc := hga.snd'
  have he := ComputableInPolyTime.listGetDWithInput hind hj_u (0, 0)
  have hcur : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        q.1.2.map fun idx => q.1.1.2.getD idx (0, 0))
      encIn (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWithInput hacc
      (ComputableInPolyTime.listGetDWithInput
        (hind.comp (ComputableInPolyTime.fst encIn encUnary))
        (ComputableInPolyTime.snd encIn encUnary) (0, 0))
  have hcomps0 := computableInPolyTime_weakCompsAfter.comp
    ((hK.prod hcur).prod (ComputableInPolyTime.const []))
  have hcomps : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        weakCompsAfter q.1.1.1 (q.1.2.map fun idx => q.1.1.2.getD idx (0, 0)) [])
      encIn (encList (encList encNat)) := hcomps0
  let encInC := encPair encIn (encList encNat)
  have hmem1 := computableInPolyTime_memNat.comp
    ((he.fst'.comp (ComputableInPolyTime.fst encIn (encList encNat))).prod
      (ComputableInPolyTime.snd encIn (encList encNat)))
  have hmem2 := computableInPolyTime_memNat.comp
    ((he.snd'.comp (ComputableInPolyTime.fst encIn (encList encNat))).prod
      (ComputableInPolyTime.snd encIn (encList encNat)))
  have hpred : ComputableInPolyTime
      (fun r : (((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) × List ℕ =>
        memNat (r.1.1.1.2.getD r.1.2 (0, 0)).1 r.2 &&
        memNat (r.1.1.1.2.getD r.1.2 (0, 0)).2 r.2)
      encInC encBool := boolAndPoly hmem1 hmem2
  have hany := ComputableInPolyTime.anyWithInput
    (test := fun q C =>
      memNat (q.1.1.2.getD q.2 (0, 0)).1 C && memNat (q.1.1.2.getD q.2 (0, 0)).2 C)
    hcomps hpred
  have hsnoc := (ComputableInPolyTime.listAppend encUnary).comp
    (hacc.prod ((ComputableInPolyTime.cons encUnary).comp
      (hj_u.prod (ComputableInPolyTime.const []))))
  exact hany.ite hacc hsnoc

/-- Encoding-length growth bound for a single `kruskalStep`. -/
private theorem kruskalStep_encLength_le (K : List ℕ) (indRaw : List (ℕ × ℕ))
    (state : List ℕ) (j : ℕ) :
    (encList encUnary (kruskalStep K indRaw state j)).length ≤
      (encList encUnary state).length + (2 * j + 1) := by
  dsimp only [kruskalStep]
  split_ifs
  · omega
  · simp only [length_encList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, encUnary_apply, List.length_replicate]
    omega

/-- Abstract fold-over-range polynomial-time wrapper keeping `step` opaque during elaboration. -/
private theorem computableInPolyTime_foldlRange_step
    (step : (List ℕ × List (ℕ × ℕ)) → List ℕ → ℕ → List ℕ)
    (hstep : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => step q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encList encUnary)) encUnary)
      (encList encUnary))
    (hlen : ∀ K indRaw state j,
      (encList encUnary (step (K, indRaw) state j)).length ≤
        (encList encUnary state).length + (2 * j + 1)) :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ =>
        (List.range p.1.2.length).foldl (step p.1) p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encUnary))
      (encList encUnary) := by
  let encG := encPair (encList encNat) (encList (encPair encNat encNat))
  let encIn := encPair encG (encList encUnary)
  have hg := ComputableInPolyTime.fst encG (encList encUnary)
  have hinit := ComputableInPolyTime.snd encG (encList encUnary)
  have hlist0 := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp hg.snd')
  have hlist : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => List.range p.1.2.length)
      encIn (encList encUnary) := hlist0
  have hpoly : PolyBounded (fun p => (encIn p).length) (fun p => 2 * (encIn p).length + 2) :=
    PolyBounded.of_forall_le 2 1 fun p => by
      simp only [pow_one, Nat.mul_add, Nat.mul_one]
      exact le_rfl
  have hgrowth : ∀ (p : (List ℕ × List (ℕ × ℕ)) × List ℕ) (state : List ℕ) (j : ℕ),
      j ∈ List.range p.1.2.length →
      (encList encUnary (step p.1 state j)).length ≤
        (encList encUnary state).length + (2 * (encIn p).length + 2) := by
    intro p state j hj
    have hj_lt : j < p.1.2.length := List.mem_range.mp hj
    have hL1 : (encIn p).length =
        2 * (encG p.1).length + 1 + (encList encUnary p.2).length := length_encPair p
    have hL2 : (encG p.1).length =
        2 * (encList encNat p.1.1).length + 1 +
          (encList (encPair encNat encNat) p.1.2).length := length_encPair p.1
    have hL3 : p.1.2.length ≤ (encList (encPair encNat encNat) p.1.2).length :=
      length_le_length_encList (encPair encNat encNat) p.1.2
    have hst := hlen p.1.1 p.1.2 state j
    generalize (encIn p).length = L at hL1 ⊢
    generalize (encG p.1).length = g at hL1 hL2
    generalize (encList encUnary p.2).length = u at hL1
    generalize (encList encNat p.1.1).length = v at hL2
    generalize (encList (encPair encNat encNat) p.1.2).length = e at hL2 hL3
    generalize (encList encUnary (step p.1 state j)).length = s1 at hst ⊢
    generalize (encList encUnary state).length = s0 at hst ⊢
    omega
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (step := step) hg hlist hinit hstep hpoly hgrowth

/-- `kruskalExtend` is computable in polynomial time (with unary edge-index lists). -/
theorem computableInPolyTime_kruskalExtend :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => kruskalExtend p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encUnary))
      (encList encUnary) :=
  computableInPolyTime_foldlRange_step (fun par => kruskalStep par.1 par.2)
    computableInPolyTime_kruskalStep kruskalStep_encLength_le

/-! ### Correctness of `kruskalExtend`: Genuine `SpanningTree` Extending `A_K` -/

/-- Helper: `weakCompsAfter K curEdges []` has a component containing both `u` and `v` iff `u` and
`v` are weakly reachable in `⟨K, curEdges⟩`. -/
private theorem any_weakCompsAfter_iff {K : List ℕ} {curEdges : List (ℕ × ℕ)}
    (hnd : K.Nodup) (hedges : ∀ e ∈ curEdges, e.1 ∈ K ∧ e.2 ∈ K) {u v : ℕ}
    (hu : u ∈ K) (hv : v ∈ K) :
    ((weakCompsAfter K curEdges []).any fun C => memNat u C && memNat v C) = true ↔
      WeaklyReachable ⟨K, curEdges⟩ Finset.univ u v := by
  let G : Graph := ⟨K, curEdges⟩
  have hwc := weakCompsAfter_spec K curEdges [] hnd hedges
  have hdel_eq : graphDelEdges G ([] : List ℕ).toFinset = Finset.univ := by
    ext e; simp [mem_graphDelEdges]
  simp only [List.any_eq_true, Bool.and_eq_true, memNat_eq_true_iff]
  constructor
  · rintro ⟨C, hC, huC, hvC⟩
    obtain ⟨w, -, hCw⟩ := mem_weakComponentsAfterRemoval.mp (hwc.1 C hC).2.2
    have h1 := (mem_weakCompAfterRemoval.mp (hCw.symm ▸ List.mem_toFinset.mpr huC)).2
    have h2 := (mem_weakCompAfterRemoval.mp (hCw.symm ▸ List.mem_toFinset.mpr hvC)).2
    rw [hdel_eq] at h1 h2
    exact h1.symm.trans h2
  · intro huv
    have hu_sd : u ∈ vertexFinset G \ ([] : List ℕ).toFinset := by
      simp [mem_vertexFinset, G, hu]
    obtain ⟨C', hC'_in, huC'⟩ := exists_mem_weakComponentsAfterRemoval hu_sd
    have hC'_mem : C' ∈ (weakCompsAfter K curEdges []).map List.toFinset := by
      rw [← List.mem_toFinset, hwc.2.2]; exact hC'_in
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'_mem
    obtain ⟨w, -, hCw⟩ := mem_weakComponentsAfterRemoval.mp hC'_in
    have hwu := (mem_weakCompAfterRemoval.mp (hCw.symm ▸ huC')).2
    rw [hdel_eq] at hwu
    have hvC : v ∈ C.toFinset := by
      rw [← hCw, mem_weakCompAfterRemoval, hdel_eq]
      exact ⟨by simp [mem_vertexFinset, G, hv], hwu.trans huv⟩
    exact ⟨C, hC, List.mem_toFinset.mp huC', List.mem_toFinset.mp hvC⟩

/-- Helper: weak reachability in `GK` restricted to a subset of edge indices `acc` matches weak
reachability in `⟨K, acc.map fun idx => indRaw.getD idx (0, 0)⟩`. -/
private theorem weaklyReachable_sublist_edges_iff {K : List ℕ} {indRaw : List (ℕ × ℕ)}
    {acc : List ℕ} (hlt : ∀ idx ∈ acc, idx < indRaw.length) {u v : ℕ} :
    WeaklyReachable ⟨K, acc.map fun idx => indRaw.getD idx (0, 0)⟩ Finset.univ u v ↔
      WeaklyReachable ⟨K, indRaw⟩ (Finset.univ.filter fun e : Fin indRaw.length => e.val ∈ acc) u v
    := by
  let G1 : Graph := ⟨K, acc.map fun idx => indRaw.getD idx (0, 0)⟩
  let G2 : Graph := ⟨K, indRaw⟩
  let E2 : Finset (Fin G2.edges.length) := Finset.univ.filter fun e => e.val ∈ acc
  have hadj : ∀ x y, WeakAdj G1 Finset.univ x y ↔ WeakAdj G2 E2 x y := by
    intro x y
    rw [weakAdj_iff, weakAdj_iff]
    constructor
    · rintro ⟨e, -, hdir⟩
      have he_lt : e.val < acc.length := by simpa [G1] using e.isLt
      let idx := acc[e.val]'he_lt
      have hidx_mem : idx ∈ acc := List.getElem_mem he_lt
      have hidx_lt : idx < indRaw.length := hlt idx hidx_mem
      let e2 : Fin G2.edges.length := ⟨idx, hidx_lt⟩
      have hget : G1.edges[e] = G2.edges[e2] := by
        simp only [G1, G2, e2, Fin.getElem_fin, List.getElem_map]
        exact List.getD_eq_getElem indRaw (0, 0) hidx_lt
      exact ⟨e2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_mem⟩,
        by rwa [← hget]⟩
    · rintro ⟨e, heE2, hdir⟩
      have he_mem : e.val ∈ acc := (Finset.mem_filter.mp heE2).2
      obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem he_mem
      let e1 : Fin G1.edges.length := ⟨k, by simpa [G1] using hk⟩
      have hget : G1.edges[e1] = G2.edges[e] := by
        simp only [G1, G2, e1, Fin.getElem_fin, List.getElem_map, hk_eq]
        exact List.getD_eq_getElem indRaw (0, 0) e.isLt
      exact ⟨e1, Finset.mem_univ _, by rwa [hget]⟩
  rw [weaklyReachable_iff, weaklyReachable_iff]
  constructor
  · intro h; induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact ih.trans (Relation.ReflTransGen.single ((hadj _ _).mp hab))
  · intro h; induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact ih.trans (Relation.ReflTransGen.single ((hadj _ _).mpr hab))

/-- **Spanning-Tree Theorem for `kruskalExtend`**: on a valid, weakly connected graph
`GK = ⟨K, indRaw⟩` with `K.Nodup` and a spanning family of pairwise vertex-disjoint partial
arborescences `A r` (`r ∈ rootsK`, `r₁ ∈ rootsK`) whose union edge set is encoded by `initPos`,
`kruskalExtend K indRaw initPos` returns a duplicate-free list `treePos` forming a genuine
`SpanningTree GK r₁` containing `⋃_r (A r).edges`. -/
theorem kruskalExtend_spanningTree (K : List ℕ) (indRaw : List (ℕ × ℕ)) (initPos : List ℕ)
    (hnd : K.Nodup) (hVG : ValidGraph ⟨K, indRaw⟩)
    (rootsK : Finset ℕ) (hrootsK : ∀ r ∈ rootsK, r ∈ K)
    (A : ∀ r ∈ rootsK, PartialArborescence ⟨K, indRaw⟩ r)
    (hdisj : ∀ r₁ (h₁ : r₁ ∈ rootsK) r₂ (h₂ : r₂ ∈ rootsK), r₁ ≠ r₂ →
      Disjoint (A r₁ h₁).verts (A r₂ h₂).verts)
    (hcov : ∀ v ∈ K, ∃ r, ∃ hr : r ∈ rootsK, v ∈ (A r hr).verts)
    (r₁ : ℕ) (hr₁ : r₁ ∈ rootsK)
    (hconn : ∀ v ∈ K, WeaklyReachable ⟨K, indRaw⟩ Finset.univ r₁ v)
    (hinit_nd : initPos.Nodup)
    (hinit_lt : ∀ j ∈ initPos, j < indRaw.length)
    (hinit_eq : ∀ e : Fin indRaw.length,
      e.val ∈ initPos ↔ e ∈ rootsK.attach.biUnion fun x => (A x.1 x.2).edges) :
    let GK : Graph := ⟨K, indRaw⟩
    let treePos := kruskalExtend K indRaw initPos
    ∃ T' : SpanningTree GK r₁,
      treePos.Nodup ∧
      (∀ j ∈ treePos, j < indRaw.length) ∧
      (∀ e : Fin GK.edges.length, e ∈ T'.edges ↔ e.val ∈ treePos) ∧
      (rootsK.attach.biUnion fun x => (A x.1 x.2).edges) ⊆ T'.edges := by
  intro GK treePos
  classical
  let Aedges : Finset (Fin GK.edges.length) := rootsK.attach.biUnion fun x => (A x.1 x.2).edges
  let comp (E : Finset (Fin GK.edges.length)) (u : ℕ) : Finset ℕ :=
    (vertexFinset GK).filter fun v => WeaklyReachable GK E u v
  let compsOf (E : Finset (Fin GK.edges.length)) : Finset (Finset ℕ) :=
    (vertexFinset GK).image (comp E)
  -- Initial component decomposition for `Aedges`: components are exactly `(A r hr).verts`.
  have hsame_comp : ∀ {r : ℕ} (hr : r ∈ rootsK) {u v : ℕ},
      u ∈ (A r hr).verts → WeaklyReachable GK Aedges u v → v ∈ (A r hr).verts := by
    intro r hr u v hu huv
    rw [weaklyReachable_iff] at huv
    induction huv with
    | refl => exact hu
    | @tail y z _ hyz ih =>
      rw [weakAdj_iff] at hyz
      rcases hyz with ⟨e, he, hdir⟩
      obtain ⟨⟨r', hr'⟩, -, her'⟩ := Finset.mem_biUnion.mp he
      have hin := (A r' hr').edges_in e her'
      have hyr' : y ∈ (A r' hr').verts := by
        rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩; exacts [h1 ▸ hin.1, h2 ▸ hin.2]
      have hzr' : z ∈ (A r' hr').verts := by
        rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩; exacts [h2 ▸ hin.2, h1 ▸ hin.1]
      have hreq : r' = r := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj r' hr' r hr hne) hyr' ih
      subst hreq; exact hzr'
  have hcomp_init : ∀ (r : ℕ) (hr : r ∈ rootsK) (u : ℕ), u ∈ (A r hr).verts →
      comp Aedges u = (A r hr).verts := by
    intro r hr u hu
    ext v
    simp only [comp, Finset.mem_filter, mem_vertexFinset]
    constructor
    · exact fun ⟨_, huv⟩ => hsame_comp hr hu huv
    · intro hv
      have hsub : (A r hr).edges ⊆ Aedges := fun e he =>
        Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, he⟩
      exact ⟨(A r hr).verts_sub v hv,
        (((A r hr).weaklyReachable hu).symm.trans ((A r hr).weaklyReachable hv)).mono hsub⟩
  have hcomps_init_card : (compsOf Aedges).card = rootsK.card := by
    have himg : compsOf Aedges = rootsK.attach.image fun x => (A x.1 x.2).verts := by
      ext S
      simp only [compsOf, Finset.mem_image, mem_vertexFinset, Finset.mem_attach, true_and,
        Subtype.exists]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨r, hr, hur⟩ := hcov u hu
        exact ⟨r, hr, (hcomp_init r hr u hur).symm⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r, hrootsK r hr, hcomp_init r hr r (A r hr).root_mem⟩
    rw [himg, Finset.card_image_of_injective]
    · simp
    · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      dsimp only at hab
      apply Subtype.ext
      by_contra hne
      have ha_mem : a ∈ (A b hb).verts := hab ▸ (A a ha).root_mem
      exact Finset.disjoint_left.mp (hdisj a ha b hb hne) (A a ha).root_mem ha_mem
  have hAedges_card : Aedges.card + (compsOf Aedges).card = (vertexFinset GK).card := by
    rw [hcomps_init_card]
    have hE_disj : Set.PairwiseDisjoint (rootsK.attach : Set {r // r ∈ rootsK})
        (fun x => (A x.1 x.2).edges) := fun x _ y _ hxy => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro e hex hey
      exact Finset.disjoint_left.mp (hdisj x.1 x.2 y.1 y.2 fun h => hxy (Subtype.ext h))
        ((A x.1 x.2).edges_in e hex).1 ((A y.1 y.2).edges_in e hey).1
    have hV_disj : Set.PairwiseDisjoint (rootsK.attach : Set {r // r ∈ rootsK})
        (fun x => (A x.1 x.2).verts) := fun x _ y _ hxy =>
      hdisj x.1 x.2 y.1 y.2 fun h => hxy (Subtype.ext h)
    have hV_eq : rootsK.attach.biUnion (fun x => (A x.1 x.2).verts) = vertexFinset GK := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
        mem_vertexFinset]
      exact ⟨fun ⟨r, hr, hvr⟩ => (A r hr).verts_sub v hvr, hcov v⟩
    rw [Finset.card_biUnion hE_disj, ← hV_eq, Finset.card_biUnion hV_disj,
      show rootsK.card = ∑ _x ∈ rootsK.attach, (1 : ℕ) by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (A x.1 x.2).card_edges_add_one
  -- Main Kruskal invariant by induction on `n ≤ indRaw.length`.
  have hinv : ∀ (n : ℕ) (hn : n ≤ indRaw.length),
      let acc := (List.range n).foldl (kruskalStep K indRaw) initPos
      let E : Finset (Fin GK.edges.length) := Finset.univ.filter fun e => e.val ∈ acc
      acc.Nodup ∧ (∀ j ∈ acc, j < indRaw.length) ∧ Aedges ⊆ E ∧
        E.card + (compsOf E).card = (vertexFinset GK).card ∧
        ∀ (j : ℕ) (hj : j < n),
          WeaklyReachable GK E (indRaw[j]'(by omega)).1 (indRaw[j]'(by omega)).2 := by
    intro n
    induction n with
    | zero =>
      intro _
      dsimp only
      have hE0 : (Finset.univ.filter fun e : Fin GK.edges.length =>
          e.val ∈ (List.range 0).foldl (kruskalStep K indRaw) initPos) = Aedges := by
        ext e
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, List.range_zero, List.foldl_nil]
        exact hinit_eq e
      rw [hE0]
      simp only [List.range_zero, List.foldl_nil]
      exact ⟨hinit_nd, hinit_lt, Finset.Subset.refl _, hAedges_card,
        fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      intro hle
      obtain ⟨hnd_n, hlt_n, hsub_n, hcard_n, hreach_n⟩ := ih (by omega)
      set acc_n := (List.range n).foldl (kruskalStep K indRaw) initPos
      set E_n : Finset (Fin GK.edges.length) := Finset.univ.filter fun e => e.val ∈ acc_n
      have hfold_succ : (List.range (n + 1)).foldl (kruskalStep K indRaw) initPos =
          kruskalStep K indRaw acc_n n := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold_succ]
      let eN : Fin GK.edges.length := ⟨n, hle⟩
      have hgetN : indRaw.getD n (0, 0) = indRaw[n]'hle := List.getD_eq_getElem _ _ hle
      have huK : (indRaw[n]'hle).1 ∈ K := (hVG.endpoints_mem eN).1
      have hvK : (indRaw[n]'hle).2 ∈ K := (hVG.endpoints_mem eN).2
      have hcur_edges : ∀ e ∈ acc_n.map fun idx => indRaw.getD idx (0, 0), e.1 ∈ K ∧ e.2 ∈ K := by
        intro e he
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
        have hlt_i := hlt_n idx hidx
        rw [List.getD_eq_getElem _ _ hlt_i]
        exact hVG.endpoints_mem ⟨idx, hlt_i⟩
      have hany_iff :
          ((weakCompsAfter K (acc_n.map fun idx => indRaw.getD idx (0, 0)) []).any fun C =>
            memNat (indRaw.getD n (0, 0)).1 C && memNat (indRaw.getD n (0, 0)).2 C) = true ↔
          WeaklyReachable GK E_n (indRaw[n]'hle).1 (indRaw[n]'hle).2 := by
        rw [hgetN, any_weakCompsAfter_iff hnd hcur_edges huK hvK,
          weaklyReachable_sublist_edges_iff hlt_n]
      dsimp only [kruskalStep]
      split_ifs with hany
      · have hwrN : WeaklyReachable GK E_n (indRaw[n]'hle).1 (indRaw[n]'hle).2 := hany_iff.mp hany
        refine ⟨hnd_n, hlt_n, hsub_n, hcard_n, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt_j | rfl
        · exact hreach_n j hlt_j
        · exact hwrN
      · have hnot_wr : ¬ WeaklyReachable GK E_n (indRaw[n]'hle).1 (indRaw[n]'hle).2 :=
          fun h => hany (hany_iff.mpr h)
        have hn_not_acc : n ∉ acc_n := fun hmem => by
          have heN_in : eN ∈ E_n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
          exact hnot_wr (by
            rw [weaklyReachable_iff]
            exact Relation.ReflTransGen.single
              (by rw [weakAdj_iff]; exact ⟨eN, heN_in, Or.inl ⟨rfl, rfl⟩⟩))
        have hnd_next : (acc_n ++ [n]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnd_n, List.nodup_singleton n, fun a ha b hb => by
            rw [List.mem_singleton.mp hb]; intro h; subst h; exact hn_not_acc ha⟩
        have hlt_next : ∀ j ∈ acc_n ++ [n], j < indRaw.length := by
          intro j hj; rcases List.mem_append.mp hj with h1 | h2
          · exact hlt_n j h1
          · rw [List.mem_singleton.mp h2]; exact hle
        have hE_next : (Finset.univ.filter fun e : Fin GK.edges.length => e.val ∈ acc_n ++ [n]) =
            insert eN E_n := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
            List.mem_singleton, Finset.mem_insert, E_n, Fin.ext_iff, eN]
          tauto
        rw [hE_next]
        have heN_not_En : eN ∉ E_n := fun h => hn_not_acc (Finset.mem_filter.mp h).2
        have hcard_E : (insert eN E_n).card = E_n.card + 1 :=
          Finset.card_insert_of_notMem heN_not_En
        -- `WeaklyReachable GK (insert eN E_n)` merges `comp E_n u` and `comp E_n v`.
        set u := (indRaw[n]'hle).1
        set v := (indRaw[n]'hle).2
        have hclass : ∀ x y : ℕ, WeaklyReachable GK (insert eN E_n) x y →
            WeaklyReachable GK E_n x y ∨
              ((WeaklyReachable GK E_n u x ∨ WeaklyReachable GK E_n v x) ∧
               (WeaklyReachable GK E_n u y ∨ WeaklyReachable GK E_n v y)) := by
          intro x y hxy
          rw [weaklyReachable_iff] at hxy
          induction hxy with
          | refl => exact Or.inl (WeaklyReachable.refl _ _ _)
          | @tail a b _ hab ihw =>
            rw [weakAdj_iff] at hab
            rcases hab with ⟨e', he', hdir⟩
            rcases Finset.mem_insert.mp he' with rfl | he'E
            · have ha_end : WeaklyReachable GK E_n u a ∨ WeaklyReachable GK E_n v a := by
                rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact Or.inl (h1 ▸ WeaklyReachable.refl _ _ _)
                · exact Or.inr (h2 ▸ WeaklyReachable.refl _ _ _)
              have hb_end : WeaklyReachable GK E_n u b ∨ WeaklyReachable GK E_n v b := by
                rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact Or.inr (h2 ▸ WeaklyReachable.refl _ _ _)
                · exact Or.inl (h1 ▸ WeaklyReachable.refl _ _ _)
              rcases ihw with hxa | ⟨hx_end, _⟩
              · refine Or.inr ⟨?_, hb_end⟩
                rcases ha_end with h | h
                · exact Or.inl (h.trans hxa.symm)
                · exact Or.inr (h.trans hxa.symm)
              · exact Or.inr ⟨hx_end, hb_end⟩
            · have habE : WeaklyReachable GK E_n a b := by
                rw [weaklyReachable_iff]
                exact Relation.ReflTransGen.single (by rw [weakAdj_iff]; exact ⟨e', he'E, hdir⟩)
              rcases ihw with hxa | ⟨hx_end, ha_end⟩
              · exact Or.inl (hxa.trans habE)
              · refine Or.inr ⟨hx_end, ?_⟩
                rcases ha_end with h | h
                · exact Or.inl (h.trans habE)
                · exact Or.inr (h.trans habE)
        have huv_ins : WeaklyReachable GK (insert eN E_n) u v := by
          rw [weaklyReachable_iff]
          exact Relation.ReflTransGen.single
            (by rw [weakAdj_iff]; exact ⟨eN, Finset.mem_insert_self _ _, Or.inl ⟨rfl, rfl⟩⟩)
        have hcomp_ins : ∀ x, comp (insert eN E_n) x =
            if WeaklyReachable GK E_n u x ∨ WeaklyReachable GK E_n v x
            then comp E_n u ∪ comp E_n v else comp E_n x := by
          intro x
          split_ifs with hx
          · ext y
            simp only [comp, Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hy, hxy⟩
              rcases hclass x y hxy with hxyE | ⟨_, hy_end⟩
              · rcases hx with hux | hvx
                · exact Or.inl ⟨hy, hux.trans hxyE⟩
                · exact Or.inr ⟨hy, hvx.trans hxyE⟩
              · rcases hy_end with huy | hvy
                · exact Or.inl ⟨hy, huy⟩
                · exact Or.inr ⟨hy, hvy⟩
            · rintro (⟨hy, huy⟩ | ⟨hy, hvy⟩)
              · refine ⟨hy, ?_⟩
                rcases hx with hux | hvx
                · exact (hux.symm.trans huy).mono (Finset.subset_insert _ _)
                · exact (hvx.symm.mono (Finset.subset_insert _ _)).trans
                    (huv_ins.symm.trans (huy.mono (Finset.subset_insert _ _)))
              · refine ⟨hy, ?_⟩
                rcases hx with hux | hvx
                · exact (hux.symm.mono (Finset.subset_insert _ _)).trans
                    (huv_ins.trans (hvy.mono (Finset.subset_insert _ _)))
                · exact (hvx.symm.trans hvy).mono (Finset.subset_insert _ _)
          · push Not at hx
            ext y
            simp only [comp, Finset.mem_filter]
            constructor
            · rintro ⟨hy, hxy⟩
              rcases hclass x y hxy with hxyE | ⟨hxe, _⟩
              · exact ⟨hy, hxyE⟩
              · rcases hxe with h | h
                · exact (hx.1 h).elim
                · exact (hx.2 h).elim
            · rintro ⟨hy, hxyE⟩
              exact ⟨hy, hxyE.mono (Finset.subset_insert _ _)⟩
        have hCu_in : comp E_n u ∈ compsOf E_n :=
          Finset.mem_image_of_mem _ (mem_vertexFinset.mpr huK)
        have hCv_in : comp E_n v ∈ compsOf E_n :=
          Finset.mem_image_of_mem _ (mem_vertexFinset.mpr hvK)
        have hCu_ne_Cv : comp E_n u ≠ comp E_n v := fun heq => by
          have hv_in : v ∈ comp E_n u := heq ▸ Finset.mem_filter.mpr
            ⟨mem_vertexFinset.mpr hvK, WeaklyReachable.refl _ _ _⟩
          exact hnot_wr (Finset.mem_filter.mp hv_in).2
        have hcomps_eq : compsOf (insert eN E_n) =
            insert (comp E_n u ∪ comp E_n v)
              (((compsOf E_n).erase (comp E_n u)).erase (comp E_n v)) := by
          ext S
          simp only [compsOf, Finset.mem_insert, Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            rw [hcomp_ins x]
            split_ifs with hxu
            · exact Or.inl rfl
            · push Not at hxu
              refine Or.inr ⟨?_, ?_, x, hx, rfl⟩
              · intro heq
                have hv_in : v ∈ comp E_n x := heq ▸ Finset.mem_filter.mpr
                  ⟨mem_vertexFinset.mpr hvK, WeaklyReachable.refl _ _ _⟩
                exact hxu.2 (Finset.mem_filter.mp hv_in).2.symm
              · intro heq
                have hu_in : u ∈ comp E_n x := heq ▸ Finset.mem_filter.mpr
                  ⟨mem_vertexFinset.mpr huK, WeaklyReachable.refl _ _ _⟩
                exact hxu.1 (Finset.mem_filter.mp hu_in).2.symm
          · rintro (rfl | ⟨hSv, hSu, x, hx, rfl⟩)
            · refine ⟨u, mem_vertexFinset.mpr huK, ?_⟩
              rw [hcomp_ins u]; simp [WeaklyReachable.refl]
            · refine ⟨x, hx, ?_⟩
              rw [hcomp_ins x]
              split_ifs with hxu
              · exfalso
                rcases hxu with hux | hvx
                · apply hSu; ext y; simp only [comp, Finset.mem_filter]
                  exact ⟨fun ⟨hy, hxy⟩ => ⟨hy, hux.trans hxy⟩,
                    fun ⟨hy, huy⟩ => ⟨hy, hux.symm.trans huy⟩⟩
                · apply hSv; ext y; simp only [comp, Finset.mem_filter]
                  exact ⟨fun ⟨hy, hxy⟩ => ⟨hy, hvx.trans hxy⟩,
                    fun ⟨hy, hvy⟩ => ⟨hy, hvx.symm.trans hvy⟩⟩
              · rfl
        have hunion_not : comp E_n u ∪ comp E_n v ∉
            ((compsOf E_n).erase (comp E_n u)).erase (comp E_n v) := by
          intro hmem
          have h1 := (Finset.mem_erase.mp hmem).2
          have h2 := (Finset.mem_erase.mp h1).2
          obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp h2
          have hu_in : u ∈ comp E_n x := hx_eq.symm ▸ Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr huK, WeaklyReachable.refl _ _ _⟩)
          have hv_in : v ∈ comp E_n x := hx_eq.symm ▸ Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hvK, WeaklyReachable.refl _ _ _⟩)
          exact hnot_wr ((Finset.mem_filter.mp hu_in).2.symm.trans (Finset.mem_filter.mp hv_in).2)
        have hcard_comps : (compsOf (insert eN E_n)).card + 1 = (compsOf E_n).card := by
          rw [hcomps_eq, Finset.card_insert_of_notMem hunion_not,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hCu_ne_Cv.symm, hCv_in⟩),
            Finset.card_erase_of_mem hCu_in]
          have h2 : 2 ≤ (compsOf E_n).card := by
            have := Finset.card_le_card
              (Finset.insert_subset_iff.mpr ⟨hCu_in, Finset.singleton_subset_iff.mpr hCv_in⟩)
            rwa [Finset.card_pair hCu_ne_Cv] at this
          omega
        refine ⟨hnd_next, hlt_next, hsub_n.trans (Finset.subset_insert _ _), by omega,
          fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt_j | rfl
        · exact (hreach_n j hlt_j).mono (Finset.subset_insert _ _)
        · exact huv_ins
  obtain ⟨htree_nd, htree_lt, hA_sub, hcard_end, hreach_all_e⟩ := hinv indRaw.length le_rfl
  let E_fin : Finset (Fin GK.edges.length) := Finset.univ.filter fun e => e.val ∈ treePos
  -- Every vertex in `K` is weakly reachable from `r₁` in `E_fin`!
  have hall_reach : ∀ v ∈ GK.vertices, WeaklyReachable GK E_fin r₁ v := by
    intro v hv
    have hwr := hconn v hv
    clear hv
    rw [weaklyReachable_iff] at hwr
    induction hwr with
    | refl => exact WeaklyReachable.refl _ _ _
    | @tail a b _ hab ih =>
      rw [weakAdj_iff] at hab
      rcases hab with ⟨e, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ih.trans (h1 ▸ h2 ▸ hreach_all_e e.val e.isLt)
      · exact ih.trans (h1 ▸ h2 ▸ (hreach_all_e e.val e.isLt).symm)
  have hcomps_one : (compsOf E_fin).card = 1 := by
    have heq : compsOf E_fin = {vertexFinset GK} := by
      ext S
      simp only [compsOf, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨u, hu, rfl⟩
        ext v
        simp only [comp, Finset.mem_filter, and_iff_left_iff_imp]
        intro hv
        exact (hall_reach u (mem_vertexFinset.mp hu)).symm.trans
          (hall_reach v (mem_vertexFinset.mp hv))
      · rintro rfl
        refine ⟨r₁, mem_vertexFinset.mpr (hrootsK r₁ hr₁), ?_⟩
        ext v
        simp only [comp, Finset.mem_filter, and_iff_left_iff_imp]
        intro hv; exact hall_reach v (mem_vertexFinset.mp hv)
    rw [heq, Finset.card_singleton]
  have hcard_tree : E_fin.card + 1 = (vertexFinset GK).card := by
    change E_fin.card + (compsOf E_fin).card = (vertexFinset GK).card at hcard_end
    omega
  refine ⟨SpanningTree.of_card_edges_add_one hVG (hrootsK r₁ hr₁) hall_reach hcard_tree,
    htree_nd, htree_lt, ?_, ?_⟩
  · intro e
    rw [SpanningTree.of_card_edges_add_one_edges hVG (hrootsK r₁ hr₁) hall_reach hcard_tree]
    simp [E_fin]
  · rw [SpanningTree.of_card_edges_add_one_edges hVG (hrootsK r₁ hr₁) hall_reach hcard_tree]
    exact hA_sub

/-! ### Bidirectional Unit-Cost Spanning-Tree BFS and Exact `treePathVerts` Recovery -/

/-- Build bidirectional unit-cost directed edges `((u, v), (1, j))` and `((v, u), (1, j))` for
every tree edge position `j ∈ treePos`. -/
@[expose] def treeBfsEdges (indRaw : List (ℕ × ℕ)) (treePos : List ℕ) : List WorkEdge :=
  treePos.flatMap fun j =>
    let e := indRaw.getD j (0, 0)
    [(e, (1, j)), ((e.2, e.1), (1, j))]

/-- `treeBfsEdges` is computable in polynomial time (with unary tree-edge indices). -/
theorem computableInPolyTime_treeBfsEdges :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List ℕ => treeBfsEdges p.1 p.2)
      (encPair (encList (encPair encNat encNat)) (encList encUnary))
      (encList encWorkEdge) := by
  unfold treeBfsEdges
  let encIn := encPair (encList (encPair encNat encNat)) (encList encUnary)
  let encQ := encPair encIn encUnary
  have hind := ComputableInPolyTime.fst (encList (encPair encNat encNat)) (encList encUnary)
  have hpos := ComputableInPolyTime.snd (encList (encPair encNat encNat)) (encList encUnary)
  have hj_u := ComputableInPolyTime.snd encIn encUnary
  have hj_b := ComputableInPolyTime.unary_to_binary.comp hj_u
  have he := ComputableInPolyTime.listGetDWithInput
    (hind.comp (ComputableInPolyTime.fst encIn encUnary)) hj_u (0, 0)
  have h1 : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × List ℕ) × ℕ => (q.1.1.getD q.2 (0, 0), (1, q.2)))
      encQ encWorkEdge :=
    he.prod ((ComputableInPolyTime.const 1).prod hj_b)
  have h2 : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × List ℕ) × ℕ =>
        (((q.1.1.getD q.2 (0, 0)).2, (q.1.1.getD q.2 (0, 0)).1), (1, q.2)))
      encQ encWorkEdge :=
    (he.snd'.prod he.fst').prod ((ComputableInPolyTime.const 1).prod hj_b)
  have hpair := (ComputableInPolyTime.cons encWorkEdge).comp
    (h1.prod ((ComputableInPolyTime.cons encWorkEdge).comp
      (h2.prod (ComputableInPolyTime.const []))))
  exact ComputableInPolyTime.flatMapWithInput hpos hpair

/-- Running `multiBFS` and `traceBfs` on `treeBfsEdges indRaw treePos` from `[r₁]` recovers the
exact unique tree path vertices `treePathVerts T' r₁ v` for every vertex `v ∈ K`! -/
theorem traceBfs_treeBfsEdges_eq_treePathVerts (K : List ℕ) (indRaw : List (ℕ × ℕ))
    (treePos : List ℕ) (r₁ : ℕ) (hnd : K.Nodup) (hVG : ValidGraph ⟨K, indRaw⟩)
    (T' : SpanningTree ⟨K, indRaw⟩ r₁)
    (htree_lt : ∀ j ∈ treePos, j < indRaw.length)
    (htree_iff : ∀ e : Fin indRaw.length, e ∈ T'.edges ↔ e.val ∈ treePos)
    (v : ℕ) (hv : v ∈ K) :
    let edgesT := treeBfsEdges indRaw treePos
    let tbl := multiBFS K edgesT [r₁]
    (traceBfs K edgesT tbl v).1.1.toFinset = treePathVerts T' r₁ v := by
  intro edgesT tbl
  let GK : Graph := ⟨K, indRaw⟩
  let GT : Graph := ⟨K, edgesT.map Prod.fst⟩
  have hedgesT : ∀ e ∈ edgesT, e.1.1 ∈ K ∧ e.1.2 ∈ K := by
    intro e he
    simp only [edgesT, treeBfsEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at he
    obtain ⟨j, hj, rfl | rfl⟩ := he
    · have hlt := htree_lt j hj; rw [List.getD_eq_getElem _ _ hlt]
      exact hVG.endpoints_mem ⟨j, hlt⟩
    · have hlt := htree_lt j hj; rw [List.getD_eq_getElem _ _ hlt]
      exact (hVG.endpoints_mem ⟨j, hlt⟩).symm
  have hrootsT : ∀ r ∈ ([r₁] : List ℕ), r ∈ K := fun r hr =>
    (List.mem_singleton.mp hr) ▸ T'.root_mem
  -- Every vertex `v ∈ K` is reachable from `r₁` in `GT` (from `T'.connected`).
  have hreach_GT : ∃ r ∈ ([r₁] : List ℕ).toFinset, Reachable GT Finset.univ r v := by
    refine ⟨r₁, by simp, ?_⟩
    have hwr := T'.connected v hv
    clear hv
    rw [weaklyReachable_iff] at hwr
    induction hwr with
    | refl => exact Reachable.refl _ _ _
    | @tail a b _ hab ih =>
      rw [weakAdj_iff] at hab
      rcases hab with ⟨e, heT, hdir⟩
      have he_pos : e.val ∈ treePos := (htree_iff e).mp heT
      have hget : indRaw.getD e.val (0, 0) = indRaw[e.val]'e.isLt :=
        List.getD_eq_getElem _ _ e.isLt
      have hstep : Reachable GT Finset.univ a b := by
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have he_in : ((a, b), (1, e.val)) ∈ edgesT := by
            simp only [edgesT, treeBfsEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
              or_false]
            refine ⟨e.val, he_pos, Or.inl ?_⟩
            rw [hget]; ext <;> simp [← h1, ← h2]
          obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem he_in
          let eT : Fin GT.edges.length := ⟨idx, by simpa [GT] using hidx⟩
          have hof := Reachable.of_edge (G := GT) (F := Finset.univ) (e := eT) (Finset.mem_univ _)
          have hge : GT.edges[eT] = (a, b) := by simp [GT, eT, hidx_eq]
          rwa [hge] at hof
        · have he_in : ((a, b), (1, e.val)) ∈ edgesT := by
            simp only [edgesT, treeBfsEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
              or_false]
            refine ⟨e.val, he_pos, Or.inr ?_⟩
            rw [hget]; ext <;> simp [← h1, ← h2]
          obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem he_in
          let eT : Fin GT.edges.length := ⟨idx, by simpa [GT] using hidx⟩
          have hof := Reachable.of_edge (G := GT) (F := Finset.univ) (e := eT) (Finset.mem_univ _)
          have hge : GT.edges[eT] = (a, b) := by simp [GT, eT, hidx_eq]
          rwa [hge] at hof
      exact ih.trans hstep
  obtain ⟨hr_mem, hlt_tr, hdip, -, hveq, -⟩ :=
    traceBfs_of_reachable K edgesT [r₁] hnd hedgesT hrootsT v hv hreach_GT
  have hrt : (traceBfs K edgesT tbl v).2 = r₁ :=
    List.mem_singleton.mp (List.mem_toFinset.mp hr_mem)
  rw [hrt] at hdip hveq
  -- Map the simple dipath in `GT` to a simple undirected path in `T'.edges` with identical
  -- vertices.
  have hdart : ∀ (eT : Fin GT.edges.length),
      ∃ d : Dart GK, d.1 ∈ T'.edges ∧ d.vertex = (GT.edges[eT]).1 ∧
        d.reverse.vertex = (GT.edges[eT]).2 := by
    intro eT
    have he_lt : eT.val < edgesT.length := by simpa [GT] using eT.isLt
    have he_mem := List.getElem_mem he_lt
    simp only [edgesT, treeBfsEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at he_mem
    obtain ⟨j, hj, hcase⟩ := he_mem
    have hlt_j := htree_lt j hj
    have hj_T : (⟨j, hlt_j⟩ : Fin GK.edges.length) ∈ T'.edges := (htree_iff ⟨j, hlt_j⟩).mpr hj
    have hGT_eq : GT.edges[eT] = (edgesT[eT.val]'he_lt).1 := by simp [GT]
    have hget_j : indRaw.getD j (0, 0) = indRaw[j]'hlt_j := List.getD_eq_getElem _ _ hlt_j
    have hve := Dart.edge_eq_vertices (G := GK) ⟨j, hlt_j⟩
    have hvF : Dart.vertex (G := GK) (⟨j, hlt_j⟩, false) = (indRaw[j]'hlt_j).1 :=
      (congrArg Prod.fst hve).symm
    have hvT : Dart.vertex (G := GK) (⟨j, hlt_j⟩, true) = (indRaw[j]'hlt_j).2 :=
      (congrArg Prod.snd hve).symm
    rcases hcase with heq | heq
    · change edgesT[eT.val]'he_lt = _ at heq
      have h1 : GT.edges[eT] = indRaw[j]'hlt_j := by rw [hGT_eq, heq, hget_j]
      refine ⟨(⟨j, hlt_j⟩, false), hj_T, ?_, ?_⟩
      · rw [h1]; exact hvF
      · rw [h1]; exact hvT
    · change edgesT[eT.val]'he_lt = _ at heq
      have h1 : GT.edges[eT] = ((indRaw[j]'hlt_j).2, (indRaw[j]'hlt_j).1) := by
        rw [hGT_eq, heq, hget_j]
      refine ⟨(⟨j, hlt_j⟩, true), hj_T, ?_, ?_⟩
      · rw [h1]; exact hvT
      · rw [h1]; exact hvF
  choose dartOf hdart_T hdart_src hdart_tgt using hdart
  let q : List (Fin GT.edges.length) :=
    (traceBfs K edgesT tbl v).1.2.1.attach.map fun x => ⟨x.1, hlt_tr x.1 x.2⟩
  have hwalk_u : ∀ (a : ℕ) (l : List (Fin GT.edges.length)),
      IsDiwalk GT Finset.univ a v l →
      IsUWalk GK T'.edges a v (l.map dartOf) ∧
        uwalkVertices GK a (l.map dartOf) = diwalkVertices GT a l := by
    intro a l hl
    induction l generalizing a with
    | nil =>
      rw [isDiwalk_nil] at hl; subst hl
      exact ⟨by simp, by simp⟩
    | cons e es ih =>
      rw [isDiwalk_cons] at hl
      obtain ⟨hw_es, hv_es⟩ := ih _ hl.2.2
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, isUWalk_cons]
        exact ⟨hdart_T e, (hdart_src e).trans hl.2.1, (hdart_tgt e).symm ▸ hw_es⟩
      · rw [List.map_cons, uwalkVertices_cons, diwalkVertices_cons, hdart_tgt e, hv_es]
  obtain ⟨huw, huv_eq⟩ := hwalk_u r₁ q (hdip.isDiwalk.mono (Finset.subset_univ _))
  have hup : IsUPath GK T'.edges r₁ v (q.map dartOf) :=
    IsUPath.mk huw (huv_eq.symm ▸ hdip.nodup_vertices)
  have htp := T'.uwalkVertices_eq_treePathVerts T'.root_mem hv hup
  rw [← htp, huv_eq, ← hveq]

end Papers.arxiv_2302_04747
