module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.GridFamilies

import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith

/-!
# Complete Bipartite Graphs `K_{k, k}` and Linear-Vertex-Size Clique Reduction

This module defines the complete bipartite graph `K_{k, k}` (`completeBipartite k`) and constructs
a linear-vertex-size `K_{k, k}`-coloured host graph `bicliqueHost k G` with
`|V(host)| = 2k * (|V(G)| + 1)` whose colour-preserving homomorphisms from `(K_{k, k}, id)` are in
exact 1-to-1 bijection with `k`-cliques in `G` (for all `k ≥ 1`). This simultaneously yields
`⊕W[1]`-hardness of `⊕cp-Hom(𝒬)` and the linear-vertex-size fine-grained reduction needed for the
`rETH` lower bound `f(k) · |V(G)|^{o(k)}` on `ℱ_β` (Lemma `lem:cliques_and_bicliques`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-- The complete bipartite graph `K_{k, k}` on vertex set `{0, ..., 2k - 1}` with bipartition
`{0, ..., k - 1}` and `{k, ..., 2k - 1}`. -/
@[expose]
def completeBipartite (k : ℕ) : Graph :=
  ⟨List.range (2 * k),
    (List.range k).flatMap fun i => (List.range k).map fun j => (i, k + j)⟩

theorem completeBipartite_def (k : ℕ) :
    completeBipartite k = (
      ⟨List.range (2 * k),
        (List.range k).flatMap fun i => (List.range k).map fun j => (i, k + j)⟩) := rfl

theorem completeBipartite_adj_iff (k u v : ℕ) :
    (completeBipartite k).toSimpleGraph.Adj u v ↔
      (u < k ∧ k ≤ v ∧ v < 2 * k) ∨ (v < k ∧ k ≤ u ∧ u < 2 * k) := by
  simp only [Graph.toSimpleGraph, completeBipartite, List.mem_flatMap,
    List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨i, hi, j, hj, rfl, rfl⟩ | ⟨i, hi, j, hj, rfl, rfl⟩⟩
    · exact Or.inl ⟨hi, by omega, by omega⟩
    · exact Or.inr ⟨hi, by omega, by omega⟩
  · rintro (⟨hu, hkv, hv⟩ | ⟨hv, hku, hu⟩)
    · exact ⟨by omega, Or.inl ⟨u, hu, v - k, by omega, rfl, by omega⟩⟩
    · exact ⟨by omega, Or.inr ⟨v, hv, u - k, by omega, rfl, by omega⟩⟩

/-- Vertex-colour pairs of `bicliqueHost k G`: `n + 1` copies per colour (`u = n` is an isolated
surjectivity sentinel). -/
@[expose]
def bicliqueHostVertsWithCol (k : ℕ) (G : Graph) : List (ℕ × ℕ) :=
  let n := G.distinctVertices.length
  let stride := n + 1
  (List.range (2 * k)).flatMap fun q =>
    (List.range stride).map fun u => (q * stride + u, q)

theorem bicliqueHostVertsWithCol_def (k : ℕ) (G : Graph) :
    bicliqueHostVertsWithCol k G = (
      let n := G.distinctVertices.length
      let stride := n + 1
      (List.range (2 * k)).flatMap fun q =>
        (List.range stride).map fun u => (q * stride + u, q)) := rfl

/-- Edges of `bicliqueHost k G`: connect `(i, u)` to `(k + j, v)` iff
`gridPairValid G gs i j u v`. -/
@[expose]
def bicliqueHostEdges (k : ℕ) (G : Graph) : List (ℕ × ℕ) :=
  let gs := G.distinctVertices
  let n := gs.length
  let stride := n + 1
  (List.range k).flatMap fun i =>
    (List.range k).flatMap fun j =>
      (List.range n).flatMap fun u =>
        ((List.range n).filter fun v => gridPairValid G gs i j u v).map fun v =>
          (i * stride + u, (k + j) * stride + v)

theorem bicliqueHostEdges_def (k : ℕ) (G : Graph) :
    bicliqueHostEdges k G = (
      let gs := G.distinctVertices
      let n := gs.length
      let stride := n + 1
      (List.range k).flatMap fun i =>
        (List.range k).flatMap fun j =>
          (List.range n).flatMap fun u =>
            ((List.range n).filter fun v => gridPairValid G gs i j u v).map fun v =>
              (i * stride + u, (k + j) * stride + v)) := rfl

/-- Linear-vertex-size `CpHomInstance` reducing `k`-clique counting to `cp-Hom(K_{k, k})`. -/
@[expose]
def bicliqueHost (k : ℕ) (G : Graph) : CpHomInstance :=
  let vc := bicliqueHostVertsWithCol k G
  ⟨completeBipartite k, ⟨vc.map Prod.fst, bicliqueHostEdges k G⟩, vc.map Prod.snd⟩

theorem bicliqueHost_def (k : ℕ) (G : Graph) :
    bicliqueHost k G = (
      let vc := bicliqueHostVertsWithCol k G
      ⟨completeBipartite k, ⟨vc.map Prod.fst, bicliqueHostEdges k G⟩, vc.map Prod.snd⟩) := rfl

private theorem bicliqueHost_lookupCol (k : ℕ) (G : Graph) {q u : ℕ}
    (hq : q < 2 * k) (hu : u < G.distinctVertices.length + 1) :
    lookupCol (bicliqueHost k G).host (bicliqueHost k G).colList
      (q * (G.distinctVertices.length + 1) + u) = q := by
  set stride := G.distinctVertices.length + 1
  have hnd : ((bicliqueHostVertsWithCol k G).map Prod.fst).Nodup := by
    unfold bicliqueHostVertsWithCol
    rw [List.map_flatMap]
    simp only [List.map_map, Function.comp_def]
    rw [List.nodup_flatMap]
    refine ⟨fun q' _ => (List.nodup_range (n := stride)).map fun u₁ u₂ heq => by omega, ?_⟩
    exact (List.nodup_range (n := 2 * k)).imp fun {q₁ q₂} hne => by
      intro x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨u₁, hu₁, rfl⟩
      rcases hx₂ with ⟨u₂, hu₂, heq⟩
      rw [List.mem_range] at hu₁ hu₂
      exact hne (pair_coord_inj hu₂ hu₁ heq).1.symm
  have hmem : (q * stride + u, q) ∈ bicliqueHostVertsWithCol k G := by
    simp only [bicliqueHostVertsWithCol, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨q, hq, u, hu, rfl⟩
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  simp only [lookupCol_def]; unfold bicliqueHost
  dsimp only
  have hidx : ((bicliqueHostVertsWithCol k G).map Prod.fst).idxOf (q * stride + u) = i := by
    rw [← List.Nodup.getElem_inj_iff hnd]
    · rw [List.getElem_idxOf, List.getElem_map, hget]
    · rw [List.idxOf_lt_length_iff, List.mem_map]; exact ⟨_, hmem, rfl⟩
    · rw [List.length_map]; exact hi
  rw [hidx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_map]; exact hi), List.getElem_map, hget]
  rfl

theorem bicliqueHost_validSurjective (k : ℕ) (G : Graph) :
    (bicliqueHost k G).IsValidSurjective := by
  set n := G.distinctVertices.length
  set stride := n + 1
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [bicliqueHost, bicliqueHostVertsWithCol, List.mem_map, List.mem_flatMap,
      List.mem_range] at hv
    rcases hv with ⟨⟨_, _⟩, ⟨q, hq, u, hu, heq⟩, rfl⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    dsimp only
    rw [bicliqueHost_lookupCol k G hq hu]
    simp only [bicliqueHost, completeBipartite, List.mem_range]
    exact hq
  · intro u v _ _ hadj
    rcases hadj with ⟨_, hmem | hmem⟩
    · simp only [bicliqueHost, bicliqueHostEdges, List.mem_flatMap, List.mem_map,
        List.mem_filter, List.mem_range] at hmem
      rcases hmem with ⟨i, hi, j, hj, x, hx, y, ⟨hy, _⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [bicliqueHost_lookupCol k G (by omega) (by omega),
        bicliqueHost_lookupCol k G (by omega) (by omega)]
      change (completeBipartite k).toSimpleGraph.Adj i (k + j)
      rw [completeBipartite_adj_iff]
      exact Or.inl ⟨hi, by omega, by omega⟩
    · simp only [bicliqueHost, bicliqueHostEdges, List.mem_flatMap, List.mem_map,
        List.mem_filter, List.mem_range] at hmem
      rcases hmem with ⟨i, hi, j, hj, x, hx, y, ⟨hy, _⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [bicliqueHost_lookupCol k G (by omega) (by omega),
        bicliqueHost_lookupCol k G (by omega) (by omega)]
      change (completeBipartite k).toSimpleGraph.Adj (k + j) i
      rw [completeBipartite_adj_iff]
      exact Or.inr ⟨hi, by omega, by omega⟩
  · intro q hq
    simp only [bicliqueHost, completeBipartite, List.mem_range] at hq
    refine ⟨q * stride + n, ?_, bicliqueHost_lookupCol k G hq (by omega)⟩
    simp only [bicliqueHost, bicliqueHostVertsWithCol, List.mem_map, List.mem_flatMap,
      List.mem_range]
    exact ⟨(q * stride + n, q), ⟨q, hq, n, by omega, rfl⟩, rfl⟩

/-- Exact vertex count of `bicliqueHost k G`: `2k * (|V(G)| + 1)` (linear in `|V(G)|`). -/
theorem bicliqueHost_vertex_count (k : ℕ) (G : Graph) :
    (bicliqueHost k G).host.vertices.length = 2 * k * (G.distinctVertices.length + 1) := by
  simp only [bicliqueHost, bicliqueHostVertsWithCol, List.length_map, List.length_flatMap,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]

/-- **Exact 1-to-1 bijection** between colour-preserving homomorphisms
`(K_{k, k}, id) → bicliqueHost k G` and `k`-cliques in `G` for all `k ≥ 1`. -/
theorem colHomCount_bicliqueHost {k : ℕ} (hk : 1 ≤ k) (G : Graph) :
    colHomCount (QColouredGraph.id (completeBipartite k).induced)
      ((bicliqueHost k G).toQColoured (bicliqueHost_validSurjective k G)) =
      subgraphCount (⊤ : SimpleGraph (Fin k)) G.induced := by
  classical
  set Q := completeBipartite k
  set gs := G.distinctVertices with hgs
  set n := gs.length with hn
  have hng : n = G.distinctVertices.length := rfl
  set stride := n + 1 with hstride
  set Hc := (bicliqueHost k G).toQColoured (bicliqueHost_validSurjective k G)
  have hgpv_iff : ∀ i j (u v : Fin n),
      gridPairValid G gs i j u.1 v.1 = true ↔
        (i = j ∧ u = v) ∨
        (i < j ∧ u < v ∧ G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v)) ∨
        (j < i ∧ v < u ∧ G.induced.Adj (G.vertexEquiv v) (G.vertexEquiv u)) := by
    intro i j u v
    simp only [gridPairValid_def]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
    have hget : ∀ a : Fin n, gs.getD a.1 0 = (G.vertexEquiv a).1 := fun a => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a.2]
      rfl
    rw [hget u, hget v]
    simp only [Fin.ext_iff, Fin.lt_def, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
      Graph.induced]
    tauto
  have hmem_v : ∀ q < 2 * k, ∀ u < stride,
      q * stride + u ∈ (bicliqueHost k G).host.vertices := fun q hq u hu => by
    simp only [bicliqueHost, bicliqueHostVertsWithCol, List.mem_map, List.mem_flatMap,
      List.mem_range]
    exact ⟨(q * stride + u, q), ⟨q, hq, u, hu, rfl⟩, rfl⟩
  have hcoord : ∀ (φ : ColHom (QColouredGraph.id Q.induced) Hc) (q : Fin (2 * k)),
      ∃ u < stride, (φ.toHom ⟨q.1, by simp [Q, completeBipartite, q.2]⟩).1 =
        q.1 * stride + u := by
    intro φ q
    have hv := (φ.toHom ⟨q.1, by simp [Q, completeBipartite, q.2]⟩).2
    simp only [bicliqueHost, bicliqueHostVertsWithCol, List.mem_map, List.mem_flatMap,
      List.mem_range] at hv
    rcases hv with ⟨⟨vid, col⟩, ⟨q', hq', u, hu, heq⟩, hvid⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    dsimp only at hvid
    have hcol : lookupCol (bicliqueHost k G).host (bicliqueHost k G).colList
        (φ.toHom ⟨q.1, by simp [Q, completeBipartite, q.2]⟩).1 = q.1 :=
      congrArg Subtype.val (φ.col_comp ⟨q.1, by simp [Q, completeBipartite, q.2]⟩)
    have hvid' : q' * stride + u =
        (φ.toHom ⟨q.1, by simp [Q, completeBipartite, q.2]⟩).1 := hvid
    rw [← hvid', bicliqueHost_lookupCol k G hq' hu] at hcol
    subst hcol
    exact ⟨u, hu, hvid'.symm⟩
  have hadj_pair : ∀ (φ : ColHom (QColouredGraph.id Q.induced) Hc) (i j : Fin k),
      ∃ (u v : Fin n),
        (φ.toHom ⟨i.1, by simp [Q, completeBipartite]; omega⟩).1 = i.1 * stride + u.1 ∧
        (φ.toHom ⟨k + j.1, by simp [Q, completeBipartite]; omega⟩).1 = (k + j.1) * stride + v.1 ∧
        gridPairValid G gs i.1 j.1 u.1 v.1 = true := by
    intro φ i j
    have hqadj : Q.induced.Adj
        ⟨i.1, by simp [Q, completeBipartite]; omega⟩
        ⟨k + j.1, by simp [Q, completeBipartite]; omega⟩ := by
      change (completeBipartite k).toSimpleGraph.Adj i.1 (k + j.1)
      rw [completeBipartite_adj_iff]
      exact Or.inl ⟨i.2, by omega, by omega⟩
    have hφadj : (bicliqueHost k G).host.toSimpleGraph.Adj
        (φ.toHom ⟨i.1, by simp [Q, completeBipartite]; omega⟩).1
        (φ.toHom ⟨k + j.1, by simp [Q, completeBipartite]; omega⟩).1 :=
      φ.toHom.map_rel hqadj
    rcases hcoord φ ⟨i.1, by omega⟩ with ⟨ui, hui, hφi⟩
    rcases hcoord φ ⟨k + j.1, by omega⟩ with ⟨vj, hvj, hφj⟩
    dsimp only at hφi hφj
    rcases hφadj with ⟨_, hmem | hmem⟩
    · simp only [bicliqueHost, bicliqueHostEdges, List.mem_flatMap, List.mem_map,
        List.mem_filter, List.mem_range] at hmem
      rcases hmem with ⟨i', _, j', _, u, hu, v, ⟨hv, hgpv⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
      have heq1' := heq1.trans hφi
      have heq2' := heq2.trans hφj
      have h1 := pair_coord_inj (by omega : u < stride) hui heq1'
      have h2 := pair_coord_inj (by omega : v < stride) hvj heq2'
      have hi_eq : i' = i.1 := h1.1
      have hj_eq : j' = j.1 := by omega
      subst hi_eq; subst hj_eq
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, by rw [hφi, ← h1.2], by rw [hφj, ← h2.2], hgpv⟩
    · simp only [bicliqueHost, bicliqueHostEdges, List.mem_flatMap, List.mem_map,
        List.mem_filter, List.mem_range] at hmem
      rcases hmem with ⟨i', hi', _, _, u, hu, _, _, heq⟩
      rcases Prod.mk.inj heq with ⟨heq1, _⟩
      have heq1' := heq1.trans hφj
      have h1 := pair_coord_inj (by omega : u < stride) hvj heq1'
      omega
  let toFun : ColHom (QColouredGraph.id Q.induced) Hc → IncreasingCliques k G := fun φ =>
    ⟨fun i => (hadj_pair φ i i).choose, fun i j hij => by
      have hspec_i := (hadj_pair φ i i).choose_spec
      have hspec_j := (hadj_pair φ j j).choose_spec
      have hspec_ij := (hadj_pair φ i j).choose_spec
      set ui := (hadj_pair φ i i).choose
      set uj := (hadj_pair φ j j).choose
      set vj := hspec_j.choose
      set uij := (hadj_pair φ i j).choose
      set vij := hspec_ij.choose
      have hui_eq : uij = ui := by
        have h := hspec_ij.choose_spec.1.symm.trans hspec_i.choose_spec.1
        exact Fin.ext (pair_coord_inj (by omega : uij.1 < stride) (by omega : ui.1 < stride) h).2
      have hvj_eq : vij = vj := by
        have h := hspec_ij.choose_spec.2.1.symm.trans hspec_j.choose_spec.2.1
        exact Fin.ext (pair_coord_inj (by omega : vij.1 < stride) (by omega : vj.1 < stride) h).2
      have hvj_uj : vj = uj := by
        have h := (hgpv_iff j.1 j.1 uj vj).mp hspec_j.choose_spec.2.2
        rcases h with ⟨_, heq⟩ | ⟨hlt, _⟩ | ⟨hlt, _⟩
        · exact heq.symm
        · omega
        · omega
      have h := (hgpv_iff i.1 j.1 uij vij).mp hspec_ij.choose_spec.2.2
      rw [hui_eq, hvj_eq, hvj_uj] at h
      rcases h with ⟨heq, _⟩ | ⟨_, hlt, hadj⟩ | ⟨hlt, _⟩
      · exact absurd (Fin.ext heq) (ne_of_lt hij)
      · exact ⟨hlt, hadj⟩
      · omega⟩
  let invFun : IncreasingCliques k G → ColHom (QColouredGraph.id Q.induced) Hc := fun ⟨ι, hι⟩ =>
    let fVid (q : {v // v ∈ Q.vertices}) : ℕ :=
      if hlt : q.1 < k then q.1 * stride + (ι ⟨q.1, hlt⟩).1
      else q.1 * stride + (ι ⟨q.1 - k, by
        have hq : q.1 < 2 * k := by simpa [Q, completeBipartite] using q.2
        omega⟩).1
    have hfMem : ∀ q, fVid q ∈ (bicliqueHost k G).host.vertices := fun q => by
      have hq : q.1 < 2 * k := by simpa [Q, completeBipartite] using q.2
      dsimp only [fVid]
      split_ifs with hlt
      · exact hmem_v q.1 hq _ (by omega)
      · exact hmem_v q.1 hq _ (by omega)
    { toHom :=
        { toFun := fun q => ⟨fVid q, hfMem q⟩
          map_rel' := by
            intro q₁ q₂ hadj
            change (completeBipartite k).toSimpleGraph.Adj q₁.1 q₂.1 at hadj
            rw [completeBipartite_adj_iff] at hadj
            change (bicliqueHost k G).host.toSimpleGraph.Adj (fVid q₁) (fVid q₂)
            have hmake : ∀ (i j : Fin k),
                (bicliqueHost k G).host.toSimpleGraph.Adj
                  (i.1 * stride + (ι i).1) ((k + j.1) * stride + (ι j).1) := fun i j => by
              refine ⟨?_, Or.inl ?_⟩
              · intro heq
                have := (pair_coord_inj (by omega : (ι i).1 < stride)
                  (by omega : (ι j).1 < stride) heq).1
                omega
              · simp only [bicliqueHost, bicliqueHostEdges, List.mem_flatMap, List.mem_map,
                  List.mem_filter, List.mem_range]
                refine ⟨i.1, i.2, j.1, j.2, (ι i).1, (ι i).2, (ι j).1, ⟨(ι j).2, ?_⟩, rfl⟩
                rw [hgpv_iff i.1 j.1 (ι i) (ι j)]
                rcases lt_trichotomy i j with hlt | rfl | hgt
                · exact Or.inr (Or.inl ⟨hlt, hι i j hlt⟩)
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr (Or.inr ⟨hgt, hι j i hgt⟩)
            rcases hadj with ⟨hq₁, hkq₂, hq₂⟩ | ⟨hq₂, hkq₁, hq₁⟩
            · have hf1 : fVid q₁ = q₁.1 * stride + (ι ⟨q₁.1, hq₁⟩).1 := by
                dsimp only [fVid]; rw [dite_eq_left_of_eq_true (eq_true hq₁)]
              have hnot : ¬(q₂.1 < k) := by omega
              have hf2 : fVid q₂ = (k + (q₂.1 - k)) * stride + (ι ⟨q₂.1 - k, by omega⟩).1 := by
                dsimp only [fVid]; rw [dite_eq_right_of_eq_false (eq_false hnot)]
                rw [Nat.add_sub_of_le hkq₂]
              rw [hf1, hf2]
              exact hmake ⟨q₁.1, hq₁⟩ ⟨q₂.1 - k, by omega⟩
            · have hf2 : fVid q₂ = q₂.1 * stride + (ι ⟨q₂.1, hq₂⟩).1 := by
                dsimp only [fVid]; rw [dite_eq_left_of_eq_true (eq_true hq₂)]
              have hnot : ¬(q₁.1 < k) := by omega
              have hf1 : fVid q₁ = (k + (q₁.1 - k)) * stride + (ι ⟨q₁.1 - k, by omega⟩).1 := by
                dsimp only [fVid]; rw [dite_eq_right_of_eq_false (eq_false hnot)]
                rw [Nat.add_sub_of_le hkq₁]
              rw [hf1, hf2]
              exact (hmake ⟨q₂.1, hq₂⟩ ⟨q₁.1 - k, by omega⟩).symm }
      col_comp := fun q => by
        apply Subtype.ext
        have hq : q.1 < 2 * k := by simpa [Q, completeBipartite] using q.2
        change lookupCol (bicliqueHost k G).host (bicliqueHost k G).colList (fVid q) = q.1
        dsimp only [fVid]
        split_ifs with hlt
        · exact bicliqueHost_lookupCol k G hq (by omega)
        · exact bicliqueHost_lookupCol k G hq (by omega) }
  have hbij : ColHom (QColouredGraph.id Q.induced) Hc ≃ IncreasingCliques k G := by
    refine ⟨toFun, invFun, ?_, ?_⟩
    · intro φ
      ext q
      have hq : q.1 < 2 * k := by simpa [Q, completeBipartite] using q.2
      by_cases hlt : q.1 < k
      · change (if hlt' : q.1 < k then q.1 * stride + ((toFun φ).1 ⟨q.1, hlt'⟩).1
            else q.1 * stride + ((toFun φ).1 ⟨q.1 - k, by omega⟩).1) = (φ.toHom q).1
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        exact (hadj_pair φ ⟨q.1, hlt⟩ ⟨q.1, hlt⟩).choose_spec.choose_spec.1.symm
      · change (if hlt' : q.1 < k then q.1 * stride + ((toFun φ).1 ⟨q.1, hlt'⟩).1
            else q.1 * stride + ((toFun φ).1 ⟨q.1 - k, by omega⟩).1) = (φ.toHom q).1
        rw [dite_eq_right_of_eq_false (eq_false hlt)]
        set j : Fin k := ⟨q.1 - k, by omega⟩
        have hsp := (hadj_pair φ j j).choose_spec
        have hu_eq_v : (hadj_pair φ j j).choose = hsp.choose := by
          have h := (hgpv_iff j.1 j.1 _ _).mp hsp.choose_spec.2.2
          rcases h with ⟨_, heq⟩ | ⟨hlt', _⟩ | ⟨hlt', _⟩
          · exact heq
          · omega
          · omega
        have hq_eq :
            (⟨k + j.1, by simp [Q, completeBipartite]; omega⟩ : {v // v ∈ Q.vertices}) = q :=
          Subtype.ext (by dsimp only [j]; omega)
        have hkj : k + j.1 = q.1 := by dsimp only [j]; omega
        have h2 : (φ.toHom q).1 = q.1 * stride + ((hadj_pair φ j j).choose).1 := by
          calc (φ.toHom q).1
              = (φ.toHom ⟨k + j.1, by simp [Q, completeBipartite]; omega⟩).1 :=
                  congrArg (fun x => (φ.toHom x).1) hq_eq.symm
            _ = (k + j.1) * stride + hsp.choose.1 := hsp.choose_spec.2.1
            _ = q.1 * stride + ((hadj_pair φ j j).choose).1 :=
                  congrArg₂ (· * stride + ·) hkj (congrArg Fin.val hu_eq_v.symm)
        exact h2.symm
    · rintro ⟨ι, hι⟩
      apply Subtype.ext
      funext i
      dsimp only [toFun]
      have hsp := (hadj_pair (invFun ⟨ι, hι⟩) i i).choose_spec.choose_spec.1
      have hinv : ((invFun ⟨ι, hι⟩).toHom ⟨i.1, by simp [Q, completeBipartite]; omega⟩).1 =
          i.1 * stride + (ι i).1 := by
        change (if hlt : i.1 < k then i.1 * stride + (ι ⟨i.1, hlt⟩).1
          else i.1 * stride + (ι ⟨i.1 - k, by omega⟩).1) = i.1 * stride + (ι i).1
        rw [dite_eq_left_of_eq_true (eq_true i.2)]
      have hcomb : i.1 * stride + (ι i).1 =
          i.1 * stride + ((hadj_pair (invFun ⟨ι, hι⟩) i i).choose).1 :=
        hinv.symm.trans hsp
      exact Fin.ext (pair_coord_inj (by omega : (ι i).1 < stride)
        (by omega : ((hadj_pair (invFun ⟨ι, hι⟩) i i).choose).1 < stride) hcomb).2.symm
  simp only [subgraphCount_def]
  exact Nat.card_congr (hbij.trans (subgraphCopiesTopEquivIncreasingCliques k G).symm)

theorem computableInPolyTime_completeBipartite :
    ComputableInPolyTime completeBipartite encUnary encGraph := by
  unfold completeBipartite
  have hk := ComputableInPolyTime.id' (encIn := encUnary)
  have h2k := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk
  have hverts := computableInPolyTime_range_nat.comp h2k
  have hedges : ComputableInPolyTime
      (fun k : ℕ => (List.range k).flatMap fun i => (List.range k).map fun j => (i, k + j))
      encUnary (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk) ?_
    let encA := encPair encUnary encUnary
    have hkA := ComputableInPolyTime.fst encUnary encUnary
    have hiA := ComputableInPolyTime.snd encUnary encUnary
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hkA) ?_
    have hkB := hkA.comp (ComputableInPolyTime.fst encA encUnary)
    have hiB := hiA.comp (ComputableInPolyTime.fst encA encUnary)
    have hjB := ComputableInPolyTime.snd encA encUnary
    exact (ComputableInPolyTime.unary_to_binary.comp hiB).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hkB hjB))
  exact encGraph_mk_polyTime hverts hedges

theorem computableInPolyTime_bicliqueHost :
    ComputableInPolyTime (fun p : ℕ × Graph => bicliqueHost p.1 p.2)
      (encPair encUnary encGraph) encCpHomInstance := by
  let encP := encPair encUnary encGraph
  have hk := ComputableInPolyTime.fst encUnary encGraph
  have hG := ComputableInPolyTime.snd encUnary encGraph
  have hgs : ComputableInPolyTime (fun p : ℕ × Graph => p.2.distinctVertices)
      encP (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun p : ℕ × Graph => p.2.distinctVertices.length)
      encP encUnary := (ComputableInPolyTime.length (enc := encNat)).comp hgs
  have hstride : ComputableInPolyTime (fun p : ℕ × Graph => p.2.distinctVertices.length + 1)
      encP encUnary := ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)
  have hvc : ComputableInPolyTime (fun p : ℕ × Graph => bicliqueHostVertsWithCol p.1 p.2)
      encP (encList (encPair encNat encNat)) := by
    unfold bicliqueHostVertsWithCol
    have h2k := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp h2k) ?_
    let encA := encPair encP encUnary
    have hpA := ComputableInPolyTime.fst encP encUnary
    have hqA := ComputableInPolyTime.snd encP encUnary
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hstride.comp hpA)) ?_
    have hpB := hpA.comp (ComputableInPolyTime.fst encA encUnary)
    have hqB := hqA.comp (ComputableInPolyTime.fst encA encUnary)
    have huB := ComputableInPolyTime.snd encA encUnary
    have hvid := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hqB (hstride.comp hpB)) huB)
    exact hvid.prod (ComputableInPolyTime.unary_to_binary.comp hqB)
  have hedges : ComputableInPolyTime (fun p : ℕ × Graph => bicliqueHostEdges p.1 p.2)
      encP (encList (encPair encNat encNat)) := by
    unfold bicliqueHostEdges
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk) ?_
    let encA := encPair encP encUnary
    have hpA := ComputableInPolyTime.fst encP encUnary
    have hiA := ComputableInPolyTime.snd encP encUnary
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp (hk.comp hpA)) ?_
    let encB := encPair encA encUnary
    have haB := ComputableInPolyTime.fst encA encUnary
    have hjB := ComputableInPolyTime.snd encA encUnary
    have hpB := hpA.comp haB
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp (hn.comp hpB)) ?_
    let encC := encPair encB encUnary
    have hbC := ComputableInPolyTime.fst encB encUnary
    have huC := ComputableInPolyTime.snd encB encUnary
    have hpC := hpB.comp hbC
    have hfv : ComputableInPolyTime
        (fun x : (((ℕ × Graph) × ℕ) × ℕ) × ℕ =>
          (List.range x.1.1.1.2.distinctVertices.length).filter fun v =>
            gridPairValid x.1.1.1.2 x.1.1.1.2.distinctVertices x.1.1.2 x.1.2 x.2 v)
        encC (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp (hn.comp hpC)) ?_
      have hcD := ComputableInPolyTime.fst encC encUnary
      have hvD := ComputableInPolyTime.snd encC encUnary
      have hpD := hpC.comp hcD
      have hiD := ComputableInPolyTime.unary_to_binary.comp
        (hiA.comp (haB.comp (hbC.comp hcD)))
      have hjD := ComputableInPolyTime.unary_to_binary.comp (hjB.comp (hbC.comp hcD))
      exact computableInPolyTime_gridPairValid.comp
        (((((hG.comp hpD).prod (hgs.comp hpD)).prod (hiD.prod hjD)).prod (huC.comp hcD)).prod hvD)
    refine ComputableInPolyTime.mapWithInput hfv ?_
    have hcD := ComputableInPolyTime.fst encC encUnary
    have hvD := ComputableInPolyTime.snd encC encUnary
    have hpD := hpC.comp hcD
    have hiD := hiA.comp (haB.comp (hbC.comp hcD))
    have hjD := hjB.comp (hbC.comp hcD)
    have hstD := hstride.comp hpD
    have hvL := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hiD hstD) (huC.comp hcD))
    have hvR := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_add' (hk.comp hpD) hjD) hstD) hvD)
    exact hvL.prod hvR
  unfold bicliqueHost
  have hpat := computableInPolyTime_completeBipartite.comp hk
  have hverts := (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encNat)).comp hvc
  have hcols := (ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encNat)).comp hvc
  exact encCpHomInstance_mk_polyTime hpat (encGraph_mk_polyTime hverts hedges) hcols

private theorem computableInPolyTime_iteBicliqueHost :
    ComputableInPolyTime
      (fun q : Bool × (ℕ × Graph) => if q.1 = true then [bicliqueHost q.2.1 q.2.2] else [])
      (encPair encBool (encPair encUnary encGraph)) (encList encCpHomInstance) := by
  have hgen : ∀ (f : ℕ × Graph → CpHomInstance),
      ComputableInPolyTime f (encPair encUnary encGraph) encCpHomInstance →
      ComputableInPolyTime
        (fun q : Bool × (ℕ × Graph) => if q.1 = true then [f q.2] else [])
        (encPair encBool (encPair encUnary encGraph)) (encList encCpHomInstance) := fun f hf =>
    ComputableInPolyTime.ite (ComputableInPolyTime.fst encBool (encPair encUnary encGraph))
      (ComputableInPolyTime.cons'
        (hf.comp (ComputableInPolyTime.snd encBool (encPair encUnary encGraph)))
        (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
  exact hgen (fun p => bicliqueHost p.1 p.2) computableInPolyTime_bicliqueHost

private theorem graphSize_completeBipartite_le (k : ℕ) :
    graphSize (completeBipartite k) ≤ 2 * k + k * k := by
  simp only [graphSize_def]
  have hv : (completeBipartite k).distinctVertices.length ≤ 2 * k := by
    have hcard : (completeBipartite k).distinctVertices.toFinset.card ≤
        (Finset.range (2 * k)).card := by
      refine Finset.card_le_card fun v hv => ?_
      rw [List.mem_toFinset, Graph.mem_distinctVertices] at hv
      simpa [completeBipartite, Finset.mem_range] using hv
    rw [List.toFinset_card_of_nodup (Graph.nodup_distinctVertices _), Finset.card_range] at hcard
    exact hcard
  have he : (completeBipartite k).edgeList.length ≤ k * k := by
    have hnd : (completeBipartite k).edgeList.Nodup :=
      (Graph.pairwise_edgeList (completeBipartite k)).imp fun h => h.1.symm
    have hcard : (completeBipartite k).edgeList.toFinset.card ≤
        (completeBipartite k).edges.toFinset.card := by
      refine Finset.card_le_card fun e he => ?_
      rw [List.mem_toFinset] at he ⊢
      exact (Graph.of_mem_edgeList he).1
    have hlen : (completeBipartite k).edges.length = k * k := by
      simp [completeBipartite, List.length_flatMap, List.map_const', List.sum_replicate]
    rw [List.toFinset_card_of_nodup hnd] at hcard
    exact le_trans hcard (le_trans (List.toFinset_card_le _) (le_of_eq hlen))
  omega

/-- Direct non-adaptive parameterised reduction `⊕Clique ≤^{fpt}_T ⊕cp-Hom(𝒬)` whenever `𝒬`
contains all complete bipartite graphs `K_{k, k}` (`k ≥ 1`). -/
noncomputable def parityClique_fptQueryList_parityCpHom_bicliques {𝒬 : Set Graph}
    (hmem : ∀ k ≥ 1, completeBipartite k ∈ 𝒬) :
    FPTQueryListReduction encCliqueInstance (encCpHomInstanceOn 𝒬)
      CliqueInstance.m (paramCpHom 𝒬) ParityClique (ParityCpHom 𝒬) := by
  let encP := encPair encCliqueInstance encUnary
  let encQ := encPair encP encBits
  let queries (p : CliqueInstance × ℕ) : List (CpHomInstanceOn 𝒬) :=
    if h1 : 1 ≤ p.1.m ∧ p.1.m ≤ p.2 then
      [⟨bicliqueHost p.1.m p.1.graph, ⟨hmem p.1.m h1.1, bicliqueHost_validSurjective _ _⟩⟩]
    else []
  let post (q : (CliqueInstance × ℕ) × List Bool) : Bool :=
    if q.1.1.m = 0 then true else q.2.headD false
  refine ⟨queries, post, id, fun k => 2 * k + k * k,
    isComputable_id encNat, ?_, ?_, ?_, ?_, ?_⟩
  · have hg : Primrec (fun k : ℕ => 2 * k + k * k) :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
        (Primrec.nat_mul.comp Primrec.id Primrec.id)
    exact isComputable_nat_of_computable hg.to_comp
  · have hcli := ComputableInPolyTime.fst encCliqueInstance encUnary
    have hpad := ComputableInPolyTime.snd encCliqueInstance encUnary
    have hm := encCliqueInstance_m_polyTime hcli
    have hG := encCliqueInstance_graph_polyTime hcli
    have hm1 : ComputableInPolyTime (fun p : CliqueInstance × ℕ => decide (1 ≤ p.1.m))
        encP encBool := by
      have hlt := ComputableInPolyTime.binary_lt' hm (ComputableInPolyTime.const 1)
      have heq : (fun p : CliqueInstance × ℕ => decide (1 ≤ p.1.m)) =
          fun p => !(decide (p.1.m < 1)) := by
        funext p; by_cases h : p.1.m < 1 <;> simp [h]; omega
      rw [heq]; exact ComputableInPolyTime.bool_not.comp hlt
    have hmpad : ComputableInPolyTime (fun p : CliqueInstance × ℕ => decide (p.1.m ≤ p.2))
        encP encBool := by
      have hlt := ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hpad) hm
      have heq : (fun p : CliqueInstance × ℕ => decide (p.1.m ≤ p.2)) =
          fun p => !(decide (p.2 < p.1.m)) := by
        funext p; by_cases h : p.2 < p.1.m <;> simp [h]; omega
      rw [heq]; exact ComputableInPolyTime.bool_not.comp hlt
    have hm_unary : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ => min p.1.m p.2) encP encUnary := by
      have hfilt : ComputableInPolyTime
          (fun p : CliqueInstance × ℕ => (List.range p.2).filter fun i => decide (i < p.1.m))
          encP (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hpad) ?_
        exact ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP encUnary))
          (hm.comp (ComputableInPolyTime.fst encP encUnary))
      have hlen : ComputableInPolyTime
          (fun p : CliqueInstance × ℕ =>
            ((List.range p.2).filter fun i => decide (i < p.1.m)).length) encP encUnary :=
        (ComputableInPolyTime.length (enc := encUnary)).comp hfilt
      have heq : (fun p : CliqueInstance × ℕ =>
            ((List.range p.2).filter fun i => decide (i < p.1.m)).length) =
          fun p => min p.1.m p.2 := by
        funext p
        have hgen : ∀ m, ((List.range m).filter fun i => decide (i < p.1.m)) =
            List.range (min m p.1.m) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.filter_append, ih, List.filter_cons, List.filter_nil]
            by_cases h : m < p.1.m
            · have hmin' : min m p.1.m = m := by omega
              simp [h, hmin', List.range_succ]
            · have hmin : min (m + 1) p.1.m = p.1.m := by omega
              have hmin' : min m p.1.m = p.1.m := by omega
              simp [h, hmin, hmin']
        rw [hgen p.2, List.length_range, Nat.min_comm]
      rw [heq] at hlen; exact hlen
    have hraw : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ =>
          if (decide (1 ≤ p.1.m) && decide (p.1.m ≤ p.2)) = true then
            [bicliqueHost (min p.1.m p.2) p.1.graph]
          else []) encP (encList encCpHomInstance) :=
      computableInPolyTime_iteBicliqueHost.comp
        ((ComputableInPolyTime.bool_and' hm1 hmpad).prod (hm_unary.prod hG))
    refine ComputableInPolyTime.of_enc_eq hraw fun p => ?_
    dsimp only [queries]
    by_cases h1 : 1 ≤ p.1.m ∧ p.1.m ≤ p.2
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      have hcond : (decide (1 ≤ p.1.m) && decide (p.1.m ≤ p.2)) = true := by simp [h1.1, h1.2]
      simp only [hcond, ↓reduceIte, Nat.min_eq_left h1.2]
      rfl
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      have hcond : (decide (1 ≤ p.1.m) && decide (p.1.m ≤ p.2)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rfl
  · dsimp only [post]
    have hcli := (ComputableInPolyTime.fst encCliqueInstance encUnary).comp
      (ComputableInPolyTime.fst encP encBits)
    have hm := encCliqueInstance_m_polyTime hcli
    have hhead : ComputableInPolyTime
        (fun q : (CliqueInstance × ℕ) × List Bool => q.2.headD false) encQ encBool :=
      Decoder.bool.computableInPolyTime.comp (ComputableInPolyTime.snd encP encBits)
    have hite : ComputableInPolyTime
        (fun q : (CliqueInstance × ℕ) × List Bool =>
          if decide (q.1.1.m = 0) = true then true else q.2.headD false) encQ encBool :=
      ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 0))
        (ComputableInPolyTime.const true) hhead
    have heq : (fun q : (CliqueInstance × ℕ) × List Bool =>
          if q.1.1.m = 0 then true else q.2.headD false) =
        fun q => if decide (q.1.1.m = 0) = true then true else q.2.headD false := by
      funext q; simp
    rw [heq]; exact hite
  · intro x pad hpad
    dsimp only [post, queries]
    by_cases hm0 : x.m = 0
    · simp only [hm0, ↓reduceIte]
      have hcnt : subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced = 1 := by
        rw [hm0]; exact subgraphCount_top_zero x.graph
      have hmemx : x ∈ ParityClique := by
        change Odd (subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced)
        rw [hcnt]; exact odd_one
      simp [hmemx]
    · have hm1 : 1 ≤ x.m := by omega
      have h1 : 1 ≤ x.m ∧ x.m ≤ pad := ⟨hm1, hpad⟩
      simp only [hm0, ↓reduceIte]
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      simp only [List.map_singleton, List.headD_cons]
      have hcnt := colHomCount_bicliqueHost hm1 x.graph
      have hiff : (⟨bicliqueHost x.m x.graph,
          ⟨hmem x.m hm1, bicliqueHost_validSurjective x.m x.graph⟩⟩ : CpHomInstanceOn 𝒬) ∈
            ParityCpHom 𝒬 ↔ x ∈ ParityClique := by
        change Odd (colHomCount (QColouredGraph.id (completeBipartite x.m).induced)
            ((bicliqueHost x.m x.graph).toQColoured _)) ↔
          Odd (subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced)
        rw [hcnt]
      simp [hiff]
  · intro x pad _ b hb
    dsimp only [queries] at hb
    split_ifs at hb with h1
    · rw [List.mem_singleton] at hb; subst hb
      exact graphSize_completeBipartite_le x.m
    · cases hb

/-- Any graph class `𝒬` containing all `K_{k, k}` (`k ≥ 1`) has `⊕W[1]`-hard `⊕cp-Hom(𝒬)`. -/
theorem parityW1Hard_parityCpHom_bicliques {𝒬 : Set Graph}
    (hmem : ∀ k ≥ 1, completeBipartite k ∈ 𝒬) :
    ParityW1Hard (encCpHomInstanceOn 𝒬) (paramCpHom 𝒬) (ParityCpHom 𝒬) :=
  (parityClique_fptQueryList_parityCpHom_bicliques hmem).toFPTTuringReducible

end Papers.arxiv_2301_01696
