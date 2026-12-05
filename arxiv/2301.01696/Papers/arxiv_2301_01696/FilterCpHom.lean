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

public import Papers.arxiv_2301_01696.FineGrained
public import Papers.arxiv_2301_01696.FractureTheory
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Vertex-Bit Filtering for `⊕cp-Hom` Instances

This module provides polynomial-time vertex-bit filtering for `CpHomInstance`:
- `filterCpHomByBits x w`: filters `x.host.distinctVertices` by the Boolean mask `w` and appends
  one isolated dummy vertex per pattern vertex so `IsValidSurjective` always holds.
- `colHomCount_filterCpHomByBits`: when `NoIsolated x.pattern.induced`, the number of
  colour-preserving homomorphisms into `filterCpHomByBits x w` equals the number of
  `cpHomIndexFamily x hx` members selected by `w`, yielding direct Boolean Möbius parity isolation.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Strict upper bound strictly larger than all elements of a list of natural numbers. -/
def listUpperBound (l : List ℕ) : ℕ :=
  l.sum + 1

theorem lt_listUpperBound {l : List ℕ} {v : ℕ} (hv : v ∈ l) : v < listUpperBound l :=
  Nat.lt_succ_of_le (List.le_sum_of_mem hv)

/-- Filter a `CpHomInstance` by a Boolean seed string `w` selecting vertices of `x.host`, appending
one isolated dummy vertex per vertex of `x.pattern.distinctVertices` to preserve surjectivity. -/
@[expose]
def filterCpHomByBits (x : CpHomInstance) (w : List Bool) : CpHomInstance :=
  let vs := x.host.distinctVertices
  let qvs := x.pattern.distinctVertices
  let base := listUpperBound vs
  let kept := ((List.range vs.length).filter fun i => w.getD i false).map fun i => vs.getD i 0
  let dummies := (List.range qvs.length).map fun j => base + j
  let keptCols := kept.map fun v => lookupCol x.host x.colList v
  { pattern := x.pattern
    host :=
      { vertices := kept ++ dummies
        edges := x.host.edges.filter fun e => kept.contains e.1 && kept.contains e.2 }
    colList := keptCols ++ qvs }

theorem filterCpHomByBits_pattern (x : CpHomInstance) (w : List Bool) :
    (filterCpHomByBits x w).pattern = x.pattern := by
  unfold filterCpHomByBits; rfl

theorem filterCpHomByBits_prefix (x : CpHomInstance) (u rest : List Bool)
    (hu : x.host.distinctVertices.length ≤ u.length) :
    filterCpHomByBits x (u ++ rest) = filterCpHomByBits x u := by
  unfold filterCpHomByBits
  have hfilt : ((List.range x.host.distinctVertices.length).filter fun i =>
      (u ++ rest).getD i false) =
      ((List.range x.host.distinctVertices.length).filter fun i => u.getD i false) := by
    refine List.filter_congr fun i hi => ?_
    have hilt : i < u.length := lt_of_lt_of_le (List.mem_range.mp hi) hu
    rw [getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hilt (by simp)),
      getD_eq_getElem _ _ hilt, List.getElem_append_left hilt]
  simp only [hfilt]

private theorem kept_nodup (x : CpHomInstance) (w : List Bool) :
    (((List.range x.host.distinctVertices.length).filter fun i => w.getD i false).map
      fun i => x.host.distinctVertices.getD i 0).Nodup := by
  refine (List.nodup_range.filter _).map_on ?_
  intro i hi j hj hEq
  have hi' : i < x.host.distinctVertices.length := List.mem_range.mp (List.mem_filter.mp hi).1
  have hj' : j < x.host.distinctVertices.length := List.mem_range.mp (List.mem_filter.mp hj).1
  have hget : x.host.distinctVertices[i]'hi' = x.host.distinctVertices[j]'hj' := by
    simpa [List.getD_eq_getElem?_getD, hi', hj'] using hEq
  exact (List.Nodup.getElem_inj_iff x.host.nodup_distinctVertices).mp hget

private theorem kept_mem_iff (x : CpHomInstance) (w : List Bool) (v : ℕ) :
    v ∈ (((List.range x.host.distinctVertices.length).filter fun i => w.getD i false).map
      fun i => x.host.distinctVertices.getD i 0) ↔
    ∃ i : Fin x.host.distinctVertices.length,
      x.host.distinctVertices[i.1] = v ∧ w.getD i.1 false = true := by
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hwi⟩, rfl⟩
    exact ⟨⟨i, hi⟩, by simp [List.getD_eq_getElem?_getD, hi], hwi⟩
  · rintro ⟨⟨i, hi⟩, rfl, hwi⟩
    exact ⟨i, ⟨hi, hwi⟩, by simp [List.getD_eq_getElem?_getD, hi]⟩

private theorem kept_lt_base (x : CpHomInstance) (w : List Bool) {v : ℕ}
    (hv : v ∈ (((List.range x.host.distinctVertices.length).filter fun i => w.getD i false).map
      fun i => x.host.distinctVertices.getD i 0)) :
    v < listUpperBound x.host.distinctVertices := by
  obtain ⟨i, rfl, _⟩ := (kept_mem_iff x w v).mp hv
  exact lt_listUpperBound (List.getElem_mem i.2)

theorem filterCpHomByBits_vertices_nodup (x : CpHomInstance) (w : List Bool) :
    (filterCpHomByBits x w).host.vertices.Nodup := by
  unfold filterCpHomByBits
  dsimp only
  rw [List.nodup_append]
  refine ⟨kept_nodup x w, List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h), ?_⟩
  intro a ha b hb hEq
  subst hEq
  have h1 := kept_lt_base x w ha
  obtain ⟨j, _, hbj⟩ := List.mem_map.mp hb
  omega

theorem lookupCol_filterCpHomByBits_kept (x : CpHomInstance) (w : List Bool) {v : ℕ}
    (hv : v ∈ (((List.range x.host.distinctVertices.length).filter fun i => w.getD i false).map
      fun i => x.host.distinctVertices.getD i 0)) :
    lookupCol (filterCpHomByBits x w).host (filterCpHomByBits x w).colList v =
      lookupCol x.host x.colList v := by
  simp only [lookupCol_def]; unfold filterCpHomByBits
  dsimp only
  set kept := ((List.range x.host.distinctVertices.length).filter fun i => w.getD i false).map
    fun i => x.host.distinctVertices.getD i 0
  set dummies := (List.range x.pattern.distinctVertices.length).map
    fun j => listUpperBound x.host.distinctVertices + j
  have hidx_lt : kept.idxOf v < kept.length := List.idxOf_lt_length_of_mem hv
  have hidx_eq : (kept ++ dummies).idxOf v = kept.idxOf v := by
    rw [List.idxOf_append_of_mem hv]
  rw [hidx_eq]
  have hlen_lt : kept.idxOf v < (kept.map fun u => lookupCol x.host x.colList u).length := by
    simpa using hidx_lt
  rw [getD_eq_getElem _ _ (Nat.lt_of_lt_of_le hlen_lt (by simp)),
    List.getElem_append_left hlen_lt, List.getElem_map, List.getElem_idxOf hidx_lt]
  rfl

theorem lookupCol_filterCpHomByBits_dummy (x : CpHomInstance) (w : List Bool)
    {j : ℕ} (hj : j < x.pattern.distinctVertices.length) :
    lookupCol (filterCpHomByBits x w).host (filterCpHomByBits x w).colList
      (listUpperBound x.host.distinctVertices + j) = x.pattern.distinctVertices[j] := by
  simp only [lookupCol_def]; unfold filterCpHomByBits
  dsimp only
  set kept := ((List.range x.host.distinctVertices.length).filter fun i => w.getD i false).map
    fun i => x.host.distinctVertices.getD i 0
  set dummies := (List.range x.pattern.distinctVertices.length).map
    fun j => listUpperBound x.host.distinctVertices + j
  have hnot : listUpperBound x.host.distinctVertices + j ∉ kept := fun hmem => by
    have := kept_lt_base x w hmem; omega
  have hd_idx : dummies.idxOf (listUpperBound x.host.distinctVertices + j) = j := by
    have hnod : dummies.Nodup := List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)
    have hget : dummies[j]'(by simp [dummies, hj]) =
        listUpperBound x.host.distinctVertices + j := by simp [dummies]
    rw [← hget]
    exact List.Nodup.idxOf_getElem hnod j (by simp [dummies, hj])
  rw [List.idxOf_append_of_notMem hnot, hd_idx]
  have hlen_eq : (kept.map fun u => lookupCol x.host x.colList u).length = kept.length :=
    List.length_map _
  rw [getD_eq_getElem _ _ (by simp [hlen_eq, hj]),
    List.getElem_append_right (by omega)]
  simp [hlen_eq]

theorem filterCpHomByBits_validSurjective {x : CpHomInstance} (hx : x.IsValidSurjective)
    (w : List Bool) :
    (filterCpHomByBits x w).IsValidSurjective := by
  set kept := ((List.range x.host.distinctVertices.length).filter fun i => w.getD i false).map
    fun i => x.host.distinctVertices.getD i 0
  set dummies := (List.range x.pattern.distinctVertices.length).map
    fun j => listUpperBound x.host.distinctVertices + j
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hvk | hvd
    · rw [lookupCol_filterCpHomByBits_kept x w hvk]
      obtain ⟨i, rfl, _⟩ := (kept_mem_iff x w v).mp hvk
      exact hx.1 _ (Graph.mem_distinctVertices.mp (List.getElem_mem i.2))
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hvd
      have hj' : j < x.pattern.distinctVertices.length := List.mem_range.mp hj
      rw [lookupCol_filterCpHomByBits_dummy x w hj']
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hj')
  · intro u v _ _ huv
    have hraw : u ≠ v ∧ ((u, v) ∈ (filterCpHomByBits x w).host.edges ∨
        (v, u) ∈ (filterCpHomByBits x w).host.edges) := Graph.toSimpleGraph_adj.mp huv
    have huk : u ∈ kept ∧ v ∈ kept ∧ x.host.toSimpleGraph.Adj u v := by
      rcases hraw.2 with h1 | h2
      · obtain ⟨he, hfilt⟩ := List.mem_filter.mp h1
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hfilt
        exact ⟨hfilt.1, hfilt.2, Graph.toSimpleGraph_adj.mpr ⟨hraw.1, Or.inl he⟩⟩
      · obtain ⟨he, hfilt⟩ := List.mem_filter.mp h2
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hfilt
        exact ⟨hfilt.2, hfilt.1, Graph.toSimpleGraph_adj.mpr ⟨hraw.1, Or.inr he⟩⟩
    rw [lookupCol_filterCpHomByBits_kept x w huk.1, lookupCol_filterCpHomByBits_kept x w huk.2.1]
    obtain ⟨i, rfl, _⟩ := (kept_mem_iff x w u).mp huk.1
    obtain ⟨j, rfl, _⟩ := (kept_mem_iff x w v).mp huk.2.1
    exact hx.2.1 _ _ (Graph.mem_distinctVertices.mp (List.getElem_mem i.2))
      (Graph.mem_distinctVertices.mp (List.getElem_mem j.2)) huk.2.2
  · intro q hq
    have hq' : q ∈ x.pattern.vertices := by rwa [filterCpHomByBits_pattern] at hq
    obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr hq')
    refine ⟨listUpperBound x.host.distinctVertices + j, ?_, ?_⟩
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    · rw [lookupCol_filterCpHomByBits_dummy x w hj, hqj]

theorem graphSize_filterCpHomByBits_le (x : CpHomInstance) (w : List Bool) :
    graphSize (filterCpHomByBits x w).host ≤
      graphSize x.host + x.pattern.distinctVertices.length := by
  classical
  simp only [graphSize_def]
  set F := (filterCpHomByBits x w).host
  have hv : F.distinctVertices.length ≤
      x.host.distinctVertices.length + x.pattern.distinctVertices.length := by
    rw [Graph.length_distinctVertices]
    refine (List.toFinset_card_le F.vertices).trans ?_
    change (((List.range x.host.distinctVertices.length).filter fun i => w.getD i false).map
      (fun i => x.host.distinctVertices.getD i 0) ++
      (List.range x.pattern.distinctVertices.length).map
        (fun j => listUpperBound x.host.distinctVertices + j)).length ≤ _
    rw [List.length_append, List.length_map, List.length_map, List.length_range]
    have hf := List.length_filter_le (fun i => w.getD i false)
      (List.range x.host.distinctVertices.length)
    rw [List.length_range] at hf
    omega
  have he : F.edgeList.length ≤ x.host.edgeList.length := by
    have hex : ∀ i : Fin F.edgeList.length,
        ∃ j : Fin x.host.edgeList.length,
          x.host.edgeList.getD j.1 (0, 0) = F.edgeList.getD i.1 (0, 0) ∨
          x.host.edgeList.getD j.1 (0, 0) = (F.edgeList.getD i.1 (0, 0)).swap := by
      intro i
      obtain ⟨heF, hne, _, _⟩ := F.of_mem_edgeList (F.getD_edgeList_mem i.2)
      obtain ⟨heH, hfilt⟩ := List.mem_filter.mp heF
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hfilt
      obtain ⟨k₁, hk₁, _⟩ := (kept_mem_iff x w _).mp hfilt.1
      obtain ⟨k₂, hk₂, _⟩ := (kept_mem_iff x w _).mp hfilt.2
      have hv1 : (F.edgeList.getD i.1 (0, 0)).1 ∈ x.host.vertices := by
        rw [← hk₁]; exact Graph.mem_distinctVertices.mp (List.getElem_mem k₁.2)
      have hv2 : (F.edgeList.getD i.1 (0, 0)).2 ∈ x.host.vertices := by
        rw [← hk₂]; exact Graph.mem_distinctVertices.mp (List.getElem_mem k₂.2)
      have hadjH : x.host.induced.Adj ⟨_, hv1⟩ ⟨_, hv2⟩ :=
        (x.host.induced_adj.trans x.host.toSimpleGraph_adj).mpr ⟨hne, Or.inl heH⟩
      rcases x.host.exists_mem_edgeList hadjH with h1 | h2
      · obtain ⟨j, hj, hget⟩ := x.host.exists_getD_edgeList h1
        exact ⟨⟨j, hj⟩, Or.inl hget⟩
      · obtain ⟨j, hj, hget⟩ := x.host.exists_getD_edgeList h2
        exact ⟨⟨j, hj⟩, Or.inr hget⟩
    let φ : Fin F.edgeList.length → Fin x.host.edgeList.length := fun i => (hex i).choose
    have hφ_inj : Function.Injective φ := fun i₁ i₂ hEq => by
      have h1 := (hex i₁).choose_spec
      have h2 := (hex i₂).choose_spec
      rw [show (hex i₁).choose = (hex i₂).choose from hEq] at h1
      have hrel : F.edgeList.getD i₁.1 (0, 0) = F.edgeList.getD i₂.1 (0, 0) ∨
          F.edgeList.getD i₁.1 (0, 0) = (F.edgeList.getD i₂.1 (0, 0)).swap := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Or.inl (h1.symm.trans h2)
        · exact Or.inr (h1.symm.trans h2)
        · exact Or.inr (by rw [← Prod.swap_swap (F.edgeList.getD i₁.1 (0, 0)), ← h1, h2])
        · exact Or.inl (by have := congrArg Prod.swap (h1.symm.trans h2); simpa using this)
      exact Fin.ext (F.eq_of_getD_edgeList i₁.2 i₂.2 hrel)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj
  omega

theorem computableInPolyTime_listUpperBound :
    ComputableInPolyTime listUpperBound (encList encNat) encNat :=
  ComputableInPolyTime.binary_add' ComputableInPolyTime.binary_sum
    (ComputableInPolyTime.const 1)

/-- Polynomial-time computability of `filterCpHomByBits` (fixed absolute polynomial degree). -/
theorem computableInPolyTime_filterCpHomByBits :
    ComputableInPolyTime (fun p : CpHomInstance × List Bool => filterCpHomByBits p.1 p.2)
      (encPair encCpHomInstance encBits) encCpHomInstance := by
  let encP := encPair encCpHomInstance encBits
  have hx : ComputableInPolyTime (fun p : CpHomInstance × List Bool => p.1)
      encP encCpHomInstance := ComputableInPolyTime.fst encCpHomInstance encBits
  have hw : ComputableInPolyTime (fun p : CpHomInstance × List Bool => p.2)
      encP encBits := ComputableInPolyTime.snd encCpHomInstance encBits
  have hpat := encCpHomInstance_pattern_polyTime hx
  have hhost := encCpHomInstance_host_polyTime hx
  have hcol := encCpHomInstance_colList_polyTime hx
  have hvs := Graph.computableInPolyTime_distinctVertices.comp hhost
  have hqvs := Graph.computableInPolyTime_distinctVertices.comp hpat
  have hbase := computableInPolyTime_listUpperBound.comp hvs
  have hlen := (ComputableInPolyTime.length (enc := encNat)).comp hvs
  have hrange := ComputableInPolyTime.range.comp hlen
  have hgetBit : ComputableInPolyTime
      (fun q : (CpHomInstance × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encPair encP encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput
      (hw.comp (ComputableInPolyTime.fst encP encUnary))
      (ComputableInPolyTime.snd encP encUnary) false
  have hfiltIdx := ComputableInPolyTime.filterWithInput
    (test := fun (p : CpHomInstance × List Bool) (i : ℕ) => p.2.getD i false) hrange hgetBit
  have hgetV := ComputableInPolyTime.listGetDWithInput
    (hvs.comp (ComputableInPolyTime.fst encP encUnary))
    (ComputableInPolyTime.snd encP encUnary) 0
  have hkept := ComputableInPolyTime.mapWithInput
    (f := fun (p : CpHomInstance × List Bool) (i : ℕ) => p.1.host.distinctVertices.getD i 0)
    hfiltIdx hgetV
  have hqlen := (ComputableInPolyTime.length (enc := encNat)).comp hqvs
  have hqrange := ComputableInPolyTime.range.comp hqlen
  have hdummies : ComputableInPolyTime
      (fun p : CpHomInstance × List Bool =>
        (List.range p.1.pattern.distinctVertices.length).map
          fun j => listUpperBound p.1.host.distinctVertices + j)
      encP (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (f := fun (p : CpHomInstance × List Bool) (j : ℕ) =>
        listUpperBound p.1.host.distinctVertices + j)
      hqrange
      (ComputableInPolyTime.binary_add'
        (hbase.comp (ComputableInPolyTime.fst encP encUnary))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP encUnary)))
  have hverts := ComputableInPolyTime.listAppend' hkept hdummies
  have hedges := encGraph_edges_polyTime hhost
  have hfiltE : ComputableInPolyTime
      (fun p : CpHomInstance × List Bool =>
        let kept := ((List.range p.1.host.distinctVertices.length).filter fun i =>
          p.2.getD i false).map fun i => p.1.host.distinctVertices.getD i 0
        p.1.host.edges.filter fun e => kept.contains e.1 && kept.contains e.2)
      encP (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput
      (test := fun (p : CpHomInstance × List Bool) (e : ℕ × ℕ) =>
        let kept := ((List.range p.1.host.distinctVertices.length).filter fun i =>
          p.2.getD i false).map fun i => p.1.host.distinctVertices.getD i 0
        kept.contains e.1 && kept.contains e.2) hedges ?_
    have hkeptQ := hkept.comp (ComputableInPolyTime.fst encP (encPair encNat encNat))
    have he1 := (ComputableInPolyTime.fst encNat encNat).comp
      (ComputableInPolyTime.snd encP (encPair encNat encNat))
    have he2 := (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd encP (encPair encNat encNat))
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.contains hkeptQ he1)
      (ComputableInPolyTime.contains hkeptQ he2)
  have hnewHost := encGraph_mk_polyTime hverts hfiltE
  have hlookup : ComputableInPolyTime
      (fun q : (CpHomInstance × List Bool) × ℕ => lookupCol q.1.1.host q.1.1.colList q.2)
      (encPair encP encNat) encNat := by
    have hhv := encGraph_vertices_polyTime (hhost.comp (ComputableInPolyTime.fst encP encNat))
    have hhc := hcol.comp (ComputableInPolyTime.fst encP encNat)
    have hv := ComputableInPolyTime.snd encP encNat
    have hidx : ComputableInPolyTime
        (fun q : (CpHomInstance × List Bool) × ℕ => q.1.1.host.vertices.idxOf q.2)
        (encPair encP encNat) encUnary :=
      ComputableInPolyTime.idxOfWithInput hhv hv
    exact ComputableInPolyTime.listGetDWithInput hhc hidx 0
  have hkeptCols := ComputableInPolyTime.mapWithInput
    (f := fun (p : CpHomInstance × List Bool) (v : ℕ) => lookupCol p.1.host p.1.colList v)
    hkept hlookup
  have hnewCol := ComputableInPolyTime.listAppend' hkeptCols hqvs
  exact encCpHomInstance_mk_polyTime hpat hnewHost hnewCol

private theorem finite_colHom {V W U : Type*} [Finite W] [Finite U]
    {Q : SimpleGraph V} (H : QColouredGraph Q W) (G : QColouredGraph Q U) :
    Finite (ColHom H G) :=
  Finite.of_injective (fun f : ColHom H G => (f.toHom : W → U)) fun f₁ f₂ hEq => by
    ext w; exact congrFun hEq w

/-- The `|V(Q)|`-uniform family of index sets of images of colour-preserving homomorphisms from
`(x.pattern, id)` into `(x.host, x.colList)`. -/
noncomputable def cpHomIndexFamily (x : CpHomInstance) (hx : x.IsValidSurjective) :
    Finset (Finset (Fin x.host.distinctVertices.length)) := by
  classical
  have : Finite (ColHom (QColouredGraph.id x.pattern.induced) (x.toQColoured hx)) :=
    finite_colHom _ _
  let : Fintype (ColHom (QColouredGraph.id x.pattern.induced) (x.toQColoured hx)) :=
    Fintype.ofFinite _
  exact Finset.univ.image fun f :
      ColHom (QColouredGraph.id x.pattern.induced) (x.toQColoured hx) =>
    Finset.univ.filter fun i : Fin x.host.distinctVertices.length =>
      ∃ q : {u // u ∈ x.pattern.vertices}, (f.toHom q).1 = x.host.distinctVertices[i.1]

theorem cpHomIndexFamily_uniform (x : CpHomInstance) (hx : x.IsValidSurjective) :
    ∀ C ∈ cpHomIndexFamily x hx, C.card = x.pattern.distinctVertices.length := by
  classical
  intro C hC
  unfold cpHomIndexFamily at hC
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hC
  have hfinj : Function.Injective (fun q : {u // u ∈ x.pattern.vertices} => (f.toHom q).1) := by
    intro q₁ q₂ hEq
    have hsub : f.toHom q₁ = f.toHom q₂ := Subtype.ext hEq
    have hc1 := f.col_comp q₁
    have hc2 := f.col_comp q₂
    change (x.toQColoured hx).col (f.toHom q₁) = q₁ at hc1
    change (x.toQColoured hx).col (f.toHom q₂) = q₂ at hc2
    rw [← hc1, ← hc2, hsub]
  rw [← Fintype.card_fin x.pattern.distinctVertices.length,
    ← Fintype.card_congr x.pattern.vertexEquiv.symm]
  refine Finset.card_bij
    (fun i hi => (Finset.mem_filter.mp hi).2.choose)
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ hEq => by
      have h1 := (Finset.mem_filter.mp hi₁).2.choose_spec
      have h2 := (Finset.mem_filter.mp hi₂).2.choose_spec
      rw [hEq] at h1
      exact Fin.ext ((List.Nodup.getElem_inj_iff x.host.nodup_distinctVertices).mp
        (h1.symm.trans h2)))
    (fun q _ => ?_)
  obtain ⟨idx, hidx, hget⟩ :=
    List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr (f.toHom q).2)
  have hmem : (⟨idx, hidx⟩ : Fin x.host.distinctVertices.length) ∈
      Finset.univ.filter (fun i : Fin x.host.distinctVertices.length =>
        ∃ q' : {u // u ∈ x.pattern.vertices}, (f.toHom q').1 = x.host.distinctVertices[i.1]) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hget.symm⟩
  refine ⟨⟨idx, hidx⟩, hmem, ?_⟩
  have hspec := (Finset.mem_filter.mp hmem).2.choose_spec
  exact hfinj (hspec.trans hget)

theorem cpHomIndexFamily_nonempty_iff (x : CpHomInstance) (hx : x.IsValidSurjective) :
    (cpHomIndexFamily x hx).Nonempty ↔
      0 < colHomCount (QColouredGraph.id x.pattern.induced) (x.toQColoured hx) := by
  classical
  have : Finite (ColHom (QColouredGraph.id x.pattern.induced) (x.toQColoured hx)) :=
    finite_colHom _ _
  let : Fintype (ColHom (QColouredGraph.id x.pattern.induced) (x.toQColoured hx)) :=
    Fintype.ofFinite _
  unfold cpHomIndexFamily; simp only [colHomCount_def]
  rw [Finset.image_nonempty, Finset.univ_nonempty_iff, Nat.card_pos_iff]
  exact ⟨fun h => ⟨h, inferInstance⟩, fun h => h.1⟩

/-- When `x.pattern` has no isolated vertices, colour-preserving homomorphisms into
`filterCpHomByBits x w` are in exact bijection with members of `cpHomIndexFamily x hx` selected
by `w`. -/
theorem colHomCount_filterCpHomByBits {x : CpHomInstance} (hx : x.IsValidSurjective)
    (hNoIso : NoIsolated x.pattern.induced) (w : List Bool) :
    colHomCount (QColouredGraph.id x.pattern.induced)
      ((filterCpHomByBits x w).toQColoured (filterCpHomByBits_validSurjective hx w)) =
    ((cpHomIndexFamily x hx).filter fun C => ∀ i ∈ C, w.getD i.1 false = true).card := by
  classical
  have : Finite (ColHom (QColouredGraph.id x.pattern.induced) (x.toQColoured hx)) :=
    finite_colHom _ _
  let : Fintype (ColHom (QColouredGraph.id x.pattern.induced) (x.toQColoured hx)) :=
    Fintype.ofFinite _
  change Nat.card (ColHom (QColouredGraph.id x.pattern.induced)
    ((filterCpHomByBits x w).toQColoured (filterCpHomByBits_validSurjective hx w))) = _
  set F := (cpHomIndexFamily x hx).filter fun C => ∀ i ∈ C, w.getD i.1 false = true
  set xw := filterCpHomByBits x w
  have hxw : xw.IsValidSurjective := filterCpHomByBits_validSurjective hx w
  set kept := ((List.range x.host.distinctVertices.length).filter fun i => w.getD i false).map
    fun i => x.host.distinctVertices.getD i 0
  have hg_kept : ∀ (g : ColHom (QColouredGraph.id x.pattern.induced) (xw.toQColoured hxw))
      (q : {u // u ∈ x.pattern.vertices}), (g.toHom q).1 ∈ kept := fun g q => by
    obtain ⟨q', hqq'⟩ := hNoIso q
    have hadj := g.toHom.map_rel hqq'
    have hraw := Graph.toSimpleGraph_adj.mp hadj
    rcases hraw.2 with h1 | h2
    · obtain ⟨_, hf⟩ := List.mem_filter.mp h1
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hf
      exact hf.1
    · obtain ⟨_, hf⟩ := List.mem_filter.mp h2
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hf
      exact hf.2
  let liftHom (g : ColHom (QColouredGraph.id x.pattern.induced) (xw.toQColoured hxw)) :
      ColHom (QColouredGraph.id x.pattern.induced) (x.toQColoured hx) :=
    { toHom :=
        { toFun := fun q =>
            ⟨(g.toHom q).1, by
              obtain ⟨i, hi, _⟩ := (kept_mem_iff x w (g.toHom q).1).mp (hg_kept g q)
              rw [← hi]; exact Graph.mem_distinctVertices.mp (List.getElem_mem i.2)⟩
          map_rel' := fun {q₁ q₂} hq => by
            have hadj := g.toHom.map_rel hq
            have hraw := Graph.toSimpleGraph_adj.mp hadj
            refine Graph.toSimpleGraph_adj.mpr ⟨hraw.1, ?_⟩
            rcases hraw.2 with h1 | h2
            · exact Or.inl (List.mem_filter.mp h1).1
            · exact Or.inr (List.mem_filter.mp h2).1 }
      col_comp := fun q => by
        have hc := g.col_comp q
        change (⟨lookupCol xw.host xw.colList (g.toHom q).1, _⟩ :
          {u // u ∈ x.pattern.vertices}) = q at hc
        apply Subtype.ext
        have := congrArg Subtype.val hc
        dsimp only at this
        rwa [lookupCol_filterCpHomByBits_kept x w (hg_kept g q)] at this }
  let toIdx (g : ColHom (QColouredGraph.id x.pattern.induced) (xw.toQColoured hxw)) : F :=
    ⟨Finset.univ.filter fun i : Fin x.host.distinctVertices.length =>
        ∃ q : {u // u ∈ x.pattern.vertices}, (g.toHom q).1 = x.host.distinctVertices[i.1], by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · unfold cpHomIndexFamily
        exact Finset.mem_image.mpr ⟨liftHom g, Finset.mem_univ _, rfl⟩
      · intro i hi
        obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨j, hj_eq, hwj⟩ := (kept_mem_iff x w (g.toHom q).1).mp (hg_kept g q)
        have hij : j = i :=
          Fin.ext ((List.Nodup.getElem_inj_iff x.host.nodup_distinctVertices).mp (hj_eq.trans hq))
        rwa [← hij]⟩
  rw [← Fintype.card_coe (s := F), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective toIdx ⟨?_, ?_⟩)
  · intro g₁ g₂ hEq
    have hset : ∀ i : Fin x.host.distinctVertices.length,
        (∃ q, (g₁.toHom q).1 = x.host.distinctVertices[i.1]) ↔
        (∃ q, (g₂.toHom q).1 = x.host.distinctVertices[i.1]) := fun i => by
      have h := Finset.ext_iff.mp (congrArg Subtype.val hEq) i
      simp only [toIdx, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h
    apply ColHom.ext
    ext q
    obtain ⟨i, hi_eq, _⟩ := (kept_mem_iff x w (g₁.toHom q).1).mp (hg_kept g₁ q)
    obtain ⟨q₂, hq₂⟩ := (hset i).mp ⟨q, hi_eq.symm⟩
    have hc1 : lookupCol xw.host xw.colList (g₁.toHom q).1 = q.1 :=
      congrArg Subtype.val (g₁.col_comp q)
    have hc2 : lookupCol xw.host xw.colList (g₂.toHom q₂).1 = q₂.1 :=
      congrArg Subtype.val (g₂.col_comp q₂)
    have hval_eq : (g₁.toHom q).1 = (g₂.toHom q₂).1 := hi_eq.symm.trans hq₂.symm
    have hqq : q = q₂ := Subtype.ext (by rw [← hc1, ← hc2, hval_eq])
    subst hqq
    exact hval_eq
  · rintro ⟨C, hC⟩
    obtain ⟨hCmem, hCw⟩ := Finset.mem_filter.mp hC
    unfold cpHomIndexFamily at hCmem
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hCmem
    have hf_kept : ∀ q : {u // u ∈ x.pattern.vertices}, (f.toHom q).1 ∈ kept := fun q => by
      obtain ⟨idx, hidx, hget⟩ :=
        List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr (f.toHom q).2)
      have hmemC : (⟨idx, hidx⟩ : Fin x.host.distinctVertices.length) ∈
          Finset.univ.filter fun i : Fin x.host.distinctVertices.length =>
            ∃ q' : {u // u ∈ x.pattern.vertices}, (f.toHom q').1 = x.host.distinctVertices[i.1] :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hget.symm⟩
      exact (kept_mem_iff x w _).mpr ⟨⟨idx, hidx⟩, hget, hCw _ hmemC⟩
    let g : ColHom (QColouredGraph.id x.pattern.induced) (xw.toQColoured hxw) :=
      { toHom :=
          { toFun := fun q => ⟨(f.toHom q).1, List.mem_append_left _ (hf_kept q)⟩
            map_rel' := fun {q₁ q₂} hq => by
              have hadj := f.toHom.map_rel hq
              have hraw := Graph.toSimpleGraph_adj.mp hadj
              refine Graph.toSimpleGraph_adj.mpr ⟨hraw.1, ?_⟩
              have hboth12 : (kept.contains (f.toHom q₁).1 && kept.contains (f.toHom q₂).1) =
                true := by
                rw [Bool.and_eq_true, List.contains_eq_mem, List.contains_eq_mem,
                  decide_eq_true_eq, decide_eq_true_eq]
                exact ⟨hf_kept q₁, hf_kept q₂⟩
              have hboth21 : (kept.contains (f.toHom q₂).1 && kept.contains (f.toHom q₁).1) =
                true := by
                rw [Bool.and_eq_true, List.contains_eq_mem, List.contains_eq_mem,
                  decide_eq_true_eq, decide_eq_true_eq]
                exact ⟨hf_kept q₂, hf_kept q₁⟩
              rcases hraw.2 with h1 | h2
              · left
                exact List.mem_filter.mpr ⟨h1, hboth12⟩
              · right
                exact List.mem_filter.mpr ⟨h2, hboth21⟩ }
        col_comp := fun q => by
          apply Subtype.ext
          change lookupCol (filterCpHomByBits x w).host (filterCpHomByBits x w).colList
            (f.toHom q).1 = q.1
          rw [lookupCol_filterCpHomByBits_kept x w (hf_kept q)]
          exact congrArg Subtype.val (f.col_comp q) }
    refine ⟨g, Subtype.ext rfl⟩

end Papers.arxiv_2301_01696
