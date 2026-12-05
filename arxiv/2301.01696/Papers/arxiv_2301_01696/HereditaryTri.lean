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

public import Papers.arxiv_2301_01696.HereditaryChar
public import Papers.arxiv_2301_01696.InducedEdgeCol

import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# Section 3.1: Triangle Packings (`lem:trianglepackings`)

This module proves both the `⊕W[1]`-hardness and the fine-grained `rETH` lower bound
`f(|H|) · |V(G)|^{o(|V(H)| / log |V(H)|)}` for `ParitySub ℋ` whenever `trianglePackingClass ⊆ ℋ`:

1. **Triangle bijection & unique fracture (`obs:triangle_bijection`, `lem:trianglepackings`)**:
   for any 3-regular triangle-free graph `H`, every triangle in `L(H)` consists of the 3 edges
   incident to a unique vertex `v ∈ V(H)`, so there is a **unique** fracture `τ_tri H` of `L(H)`
   with `L(H) ♯ τ_tri H ≃g |V(H)| K_3`, and it is a 2-block fracture. Hence
   `Odd (fractureCoeff (lineGraph H) (trianglePacking |V(H)|) ⊤)`.
2. **Grid-minor lift (`lineHexWallCert`)**: lifts `hexWall k` (`k ≥ 2`) to a polynomial-time
   family of `k × k` grid-minor certificates inside `lineGraph (hexWall k)`, yielding
   `ParityW1Hard (ParitySub ℋ)`.
3. **Fine-grained `rETH` lower bound**: applies
   `rETH_not_solvableInSubLogExpTime_paritySub_of_benes_oddTopCoeff`
   to `lineGraph (cbBenes d)` (`d ≥ 2`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Combinatorics of Line Graphs of 3-Regular Triangle-Free Graphs -/

section TriangleFracture

/-- `hasEndpoint H v i` asserts that the `i`-th edge of `H.edgeList` is incident to vertex `v`. -/
@[expose]
def hasEndpoint (H : Graph) (v i : ℕ) : Prop :=
  let e := H.edgeList.getD i (0, 0)
  e.1 = v ∨ e.2 = v

private theorem lineGraph_adj_exists_shared (H : Graph) {i j : ℕ}
    (hadj : (lineGraph H).toSimpleGraph.Adj i j) :
    ∃ v ∈ H.vertices, hasEndpoint H v i ∧ hasEndpoint H v j := by
  rw [lineGraph_adj_iff] at hadj
  rcases hadj with ⟨hi, hj, _, hsh⟩
  have hmi := H.of_mem_edgeList (H.getD_edgeList_mem hi)
  rcases hsh with h | h | h | h
  · exact ⟨(H.edgeList.getD i (0, 0)).1, hmi.2.2.1, Or.inl rfl, Or.inl h.symm⟩
  · exact ⟨(H.edgeList.getD i (0, 0)).1, hmi.2.2.1, Or.inl rfl, Or.inr h.symm⟩
  · exact ⟨(H.edgeList.getD i (0, 0)).2, hmi.2.2.2, Or.inr rfl, Or.inl h.symm⟩
  · exact ⟨(H.edgeList.getD i (0, 0)).2, hmi.2.2.2, Or.inr rfl, Or.inr h.symm⟩

private theorem lineGraph_shared_unique (H : Graph) {i j v₁ v₂ : ℕ}
    (hi : i < H.edgeList.length) (hj : j < H.edgeList.length) (hne : i ≠ j)
    (hi1 : hasEndpoint H v₁ i) (hj1 : hasEndpoint H v₁ j)
    (hi2 : hasEndpoint H v₂ i) (hj2 : hasEndpoint H v₂ j) :
    v₁ = v₂ := by
  by_contra hvv
  set e₁ := H.edgeList.getD i (0, 0)
  set e₂ := H.edgeList.getD j (0, 0)
  have hrel : e₁ = e₂ ∨ e₁ = e₂.swap := by
    rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2
    · exact absurd (h1.symm.trans h2) hvv
    · rcases hj1 with h3 | h3 <;> rcases hj2 with h4 | h4
      · exact absurd (h3.symm.trans h4) hvv
      · left; exact Prod.ext (h1.trans h3.symm) (h2.trans h4.symm)
      · right; exact Prod.ext (h1.trans h3.symm) (h2.trans h4.symm)
      · exact absurd (h3.symm.trans h4) hvv
    · rcases hj1 with h3 | h3 <;> rcases hj2 with h4 | h4
      · exact absurd (h3.symm.trans h4) hvv
      · right; exact Prod.ext (h2.trans h4.symm) (h1.trans h3.symm)
      · left; exact Prod.ext (h2.trans h4.symm) (h1.trans h3.symm)
      · exact absurd (h3.symm.trans h4) hvv
    · exact absurd (h1.symm.trans h2) hvv
  exact hne (H.eq_of_getD_edgeList hi hj hrel)

/-- `obs:triangle_bijection`: in the line graph of a triangle-free graph `H`, every triangle
`{i, j, k}` consists of three edges of `H` sharing a single common vertex `v ∈ H.vertices`. -/
theorem lineGraph_triangle_common_vertex {H : Graph}
    (htf : ∀ a b c : {u // u ∈ H.vertices},
      H.induced.Adj a b → H.induced.Adj b c → ¬H.induced.Adj a c)
    {i j k : ℕ}
    (hij : (lineGraph H).toSimpleGraph.Adj i j)
    (hjk : (lineGraph H).toSimpleGraph.Adj j k)
    (hik : (lineGraph H).toSimpleGraph.Adj i k) :
    ∃ v ∈ H.vertices, hasEndpoint H v i ∧ hasEndpoint H v j ∧ hasEndpoint H v k := by
  obtain ⟨u, hu, hui, huj⟩ := lineGraph_adj_exists_shared H hij
  obtain ⟨v, hv, hvj, hvk⟩ := lineGraph_adj_exists_shared H hjk
  obtain ⟨w, hw, hwi, hwk⟩ := lineGraph_adj_exists_shared H hik
  by_cases huv : u = v
  · subst huv
    exact ⟨u, hu, hui, huj, hvk⟩
  · by_cases huw : u = w
    · subst huw
      exact ⟨u, hu, hui, huj, hwk⟩
    · by_cases hvw : v = w
      · subst hvw
        exact ⟨v, hv, hwi, hvj, hvk⟩
      · exfalso
        have hi_lt : i < H.edgeList.length := ((lineGraph_adj_iff H).mp hij).1
        have hj_lt : j < H.edgeList.length := ((lineGraph_adj_iff H).mp hij).2.1
        have hk_lt : k < H.edgeList.length := ((lineGraph_adj_iff H).mp hik).2.1
        have hadj_of : ∀ {e a b : ℕ} (he : e < H.edgeList.length),
            a ≠ b → hasEndpoint H a e → hasEndpoint H b e →
            H.toSimpleGraph.Adj a b := fun {e a b} he hab ha hb => by
          have hm := H.of_mem_edgeList (H.getD_edgeList_mem he)
          rcases ha with h1 | h1 <;> rcases hb with h2 | h2
          · exact absurd (h1.symm.trans h2) hab
          · exact ⟨hab, Or.inl (by rw [← h1, ← h2]; exact hm.1)⟩
          · exact ⟨hab, Or.inr (by rw [← h1, ← h2]; exact hm.1)⟩
          · exact absurd (h1.symm.trans h2) hab
        have h1 : H.induced.Adj ⟨u, hu⟩ ⟨w, hw⟩ := hadj_of hi_lt huw hui hwi
        have h2 : H.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj_of hj_lt huv huj hvj
        have h3 : H.induced.Adj ⟨v, hv⟩ ⟨w, hw⟩ := hadj_of hk_lt hvw hvk hwk
        exact htf ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ h2 h3 h1

private theorem mem_lineGraph_vertices_iff (H : Graph) (i : ℕ) :
    i ∈ (lineGraph H).vertices ↔ i < H.edgeList.length := by
  simp [lineGraph_def]

/-- The shared endpoint in `H` of an incident edge `f` at vertex `e` of `lineGraph H`. -/
private noncomputable def incSharedVertex (H : Graph)
    (e : {u // u ∈ (lineGraph H).vertices})
    (f : IncidentEdge (lineGraph H).induced e) : ℕ :=
  let := Classical.propDecidable
  let e' := Sym2.Mem.other f.2
  have hadj : (lineGraph H).toSimpleGraph.Adj e.1 e'.1 := by
    have hs : s(e, e') = f.1.1 := Sym2.other_spec f.2
    have hmem : s(e, e') ∈ (lineGraph H).induced.edgeSet := by rw [hs]; exact f.1.2
    exact hmem
  (lineGraph_adj_exists_shared H hadj).choose

private theorem incSharedVertex_spec (H : Graph)
    (e : {u // u ∈ (lineGraph H).vertices})
    (f : IncidentEdge (lineGraph H).induced e) :
    let v := incSharedVertex H e f
    v ∈ H.vertices ∧ hasEndpoint H v e.1 ∧ hasEndpoint H v (Sym2.Mem.other f.2).1 := by
  classical
  have hadj : (lineGraph H).toSimpleGraph.Adj e.1 (Sym2.Mem.other f.2).1 := by
    have hs : s(e, Sym2.Mem.other f.2) = f.1.1 := Sym2.other_spec f.2
    have hmem : s(e, Sym2.Mem.other f.2) ∈ (lineGraph H).induced.edgeSet := by rw [hs]; exact f.1.2
    exact hmem
  exact (lineGraph_adj_exists_shared H hadj).choose_spec

private theorem incSharedVertex_eq_of_shared (H : Graph)
    (e : {u // u ∈ (lineGraph H).vertices})
    (f : IncidentEdge (lineGraph H).induced e) {v : ℕ}
    (h1 : hasEndpoint H v e.1) (h2 : hasEndpoint H v (Sym2.Mem.other f.2).1) :
    incSharedVertex H e f = v := by
  have hsp := incSharedVertex_spec H e f
  have hadj : (lineGraph H).toSimpleGraph.Adj e.1 (Sym2.Mem.other f.2).1 := by
    have hs : s(e, Sym2.Mem.other f.2) = f.1.1 := Sym2.other_spec f.2
    have hmem : s(e, Sym2.Mem.other f.2) ∈ (lineGraph H).induced.edgeSet := by rw [hs]; exact f.1.2
    exact hmem
  have hne : e.1 ≠ (Sym2.Mem.other f.2).1 := (lineGraph H).toSimpleGraph.ne_of_adj hadj
  exact lineGraph_shared_unique H
    ((mem_lineGraph_vertices_iff H _).mp e.2)
    ((mem_lineGraph_vertices_iff H _).mp (Sym2.Mem.other f.2).2)
    hne hsp.2.1 hsp.2.2 h1 h2

/-- The canonical 2-block fracture `τ_tri H` of `L(H)`: two edges of `L(H)` incident to an
`H`-edge `e = {u, v}` are in the same block iff they share the same endpoint (`u` or `v`) of `e`. -/
noncomputable def triFracture (H : Graph) : Fracture (lineGraph H).induced where
  rel e :=
    { r := fun f₁ f₂ => incSharedVertex H e f₁ = incSharedVertex H e f₂
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ }

theorem triFracture_numBlocks_le (H : Graph) (e : {u // u ∈ (lineGraph H).vertices}) :
    (triFracture H).numBlocks e ≤ 2 := by
  classical
  let ep := H.edgeList.getD e.1 (0, 0)
  let toBool : Quotient ((triFracture H).rel e) → Bool :=
    Quotient.lift (fun f => decide (incSharedVertex H e f = ep.1)) (fun _ _ h => by rw [h])
  have hinj : Function.Injective toBool := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | _ f₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ f₂ =>
        change decide (incSharedVertex H e f₁ = ep.1) = decide (incSharedVertex H e f₂ = ep.1) at hq
        have h1 := (incSharedVertex_spec H e f₁).2.1
        have h2 := (incSharedVertex_spec H e f₂).2.1
        change ep.1 = incSharedVertex H e f₁ ∨ ep.2 = incSharedVertex H e f₁ at h1
        change ep.1 = incSharedVertex H e f₂ ∨ ep.2 = incSharedVertex H e f₂ at h2
        apply Quotient.sound
        change incSharedVertex H e f₁ = incSharedVertex H e f₂
        by_cases c1 : incSharedVertex H e f₁ = ep.1
        · simp only [c1, decide_true] at hq
          exact c1.trans (of_decide_eq_true hq.symm).symm
        · simp only [c1, decide_false] at hq
          have hc2 : incSharedVertex H e f₂ ≠ ep.1 := of_decide_eq_false hq.symm
          rcases h1 with h1 | h1
          · exact absurd h1.symm c1
          · rcases h2 with h2 | h2
            · exact absurd h2.symm hc2
            · exact h1.symm.trans h2
  simp only [Fracture.numBlocks_def]
  calc Nat.card (Quotient ((triFracture H).rel e))
      ≤ Nat.card Bool := Nat.card_le_card_of_injective toBool hinj
    _ = 2 := by simp

private theorem exists_third_incident_edge {H : Graph}
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = 3)
    {v : {u // u ∈ H.vertices}} {i j : ℕ}
    (hi : i < H.edgeList.length) (hj : j < H.edgeList.length) (hij : i ≠ j)
    (hvi : hasEndpoint H v.1 i) (hvj : hasEndpoint H v.1 j) :
    ∃ k < H.edgeList.length, k ≠ i ∧ k ≠ j ∧ hasEndpoint H v.1 k := by
  classical
  have otherOf : ∀ {e : ℕ} (he : e < H.edgeList.length), hasEndpoint H v.1 e →
      ∃ w : {u // u ∈ H.vertices}, H.induced.Adj v w ∧ hasEndpoint H w.1 e := by
    intro e he hve
    have hm := H.of_mem_edgeList (H.getD_edgeList_mem he)
    rcases hve with h1 | h1
    · refine ⟨⟨(H.edgeList.getD e (0, 0)).2, hm.2.2.2⟩, ?_, Or.inr rfl⟩
      rw [Graph.induced_adj]
      exact ⟨by rw [← h1]; exact hm.2.1, Or.inl (by rw [← h1]; exact hm.1)⟩
    · refine ⟨⟨(H.edgeList.getD e (0, 0)).1, hm.2.2.1⟩, ?_, Or.inl rfl⟩
      rw [Graph.induced_adj]
      exact ⟨by rw [← h1]; exact Ne.symm hm.2.1, Or.inr (by rw [← h1]; exact hm.1)⟩
  obtain ⟨w₁, hw₁, hwe₁⟩ := otherOf hi hvi
  obtain ⟨w₂, hw₂, hwe₂⟩ := otherOf hj hvj
  have hcard : ((H.induced.neighborFinset v) \ {w₁, w₂}).card ≥ 1 := by
    have hsub : ({w₁, w₂} : Finset _) ⊆ H.induced.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset ..).mpr (by assumption)
    rw [Finset.card_sdiff_of_subset hsub, ← SimpleGraph.degree, hreg v]
    have hle : ({w₁, w₂} : Finset _).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨w₃, hw₃⟩ :=
    Finset.card_pos.mp (by omega : 0 < ((H.induced.neighborFinset v) \ {w₁, w₂}).card)
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hw₃
  rcases hw₃ with ⟨hadj3, hne1, hne2⟩
  let k := (edgeIdxOf H hadj3).1
  have hk_lt : k < H.edgeList.length := (edgeIdxOf H hadj3).2
  have hk_spec := edgeIdxOf_spec H hadj3
  have hvk : hasEndpoint H v.1 k := by
    rcases hk_spec with h | h <;>
      [exact Or.inl (congrArg Prod.fst h); exact Or.inr (congrArg Prod.snd h)]
  have hwk : hasEndpoint H w₃.1 k := by
    rcases hk_spec with h | h <;>
      [exact Or.inr (congrArg Prod.snd h); exact Or.inl (congrArg Prod.fst h)]
  refine ⟨k, hk_lt, ?_, ?_, hvk⟩
  · intro heq
    subst heq
    have hvw1 : v.1 ≠ w₁.1 := fun h => H.induced.ne_of_adj hw₁ (Subtype.ext h)
    have hvw3 : v.1 ≠ w₃.1 := fun h => H.induced.ne_of_adj hadj3 (Subtype.ext h)
    rcases hvi with h1 | h1 <;> rcases hwe₁ with h2 | h2 <;> rcases hwk with h3 | h3
    · exact hvw1 (h1.symm.trans h2)
    · exact hvw1 (h1.symm.trans h2)
    · exact hvw3 (h1.symm.trans h3)
    · exact hne1 (Subtype.ext (h3.symm.trans h2))
    · exact hne1 (Subtype.ext (h3.symm.trans h2))
    · exact hvw3 (h1.symm.trans h3)
    · exact hvw1 (h1.symm.trans h2)
    · exact hvw1 (h1.symm.trans h2)
  · intro heq
    subst heq
    have hvw2 : v.1 ≠ w₂.1 := fun h => H.induced.ne_of_adj hw₂ (Subtype.ext h)
    have hvw3 : v.1 ≠ w₃.1 := fun h => H.induced.ne_of_adj hadj3 (Subtype.ext h)
    rcases hvj with h1 | h1 <;> rcases hwe₂ with h2 | h2 <;> rcases hwk with h3 | h3
    · exact hvw2 (h1.symm.trans h2)
    · exact hvw2 (h1.symm.trans h2)
    · exact hvw3 (h1.symm.trans h3)
    · exact hne2 (Subtype.ext (h3.symm.trans h2))
    · exact hne2 (Subtype.ext (h3.symm.trans h2))
    · exact hvw3 (h1.symm.trans h3)
    · exact hvw2 (h1.symm.trans h2)
    · exact hvw2 (h1.symm.trans h2)

/-- For any 3-regular graph `H`, `L(H) ♯ τ_tri(H)` is isomorphic to `|V(H)| K_3`. -/
theorem triFracture_iso_trianglePacking {H : Graph}
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = 3) :
    Nonempty (fractureGraph (lineGraph H).induced (triFracture H) ≃g
      (trianglePacking H.distinctVertices.length).induced) := by
  classical
  let IncVert := {p : {u // u ∈ H.vertices} × Fin H.edgeList.length // hasEndpoint H p.1.1 p.2.1}
  let IncG : SimpleGraph IncVert :=
    { Adj := fun a b => a.1.1 = b.1.1 ∧ a.1.2 ≠ b.1.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨_, h2⟩ => h2 rfl⟩ }
  -- Step 1: `fractureGraph (lineGraph H).induced (triFracture H) ≃g IncG`
  have hex_inc_adj : ∀ (v : {u // u ∈ H.vertices}) (i : Fin H.edgeList.length),
      hasEndpoint H v.1 i.1 →
      ∃ j : Fin H.edgeList.length,
        (lineGraph H).induced.Adj ⟨i.1, (mem_lineGraph_vertices_iff H i.1).mpr i.2⟩
          ⟨j.1, (mem_lineGraph_vertices_iff H j.1).mpr j.2⟩ ∧ hasEndpoint H v.1 j.1 := by
    intro v i hvi
    have hm := H.of_mem_edgeList (H.getD_edgeList_mem i.2)
    have hother : ∃ w : {u // u ∈ H.vertices}, H.induced.Adj v w ∧ hasEndpoint H w.1 i.1 := by
      rcases hvi with h1 | h1
      · refine ⟨⟨(H.edgeList.getD i.1 (0, 0)).2, hm.2.2.2⟩, ?_, Or.inr rfl⟩
        rw [Graph.induced_adj]
        exact ⟨by rw [← h1]; exact hm.2.1, Or.inl (by rw [← h1]; exact hm.1)⟩
      · refine ⟨⟨(H.edgeList.getD i.1 (0, 0)).1, hm.2.2.1⟩, ?_, Or.inl rfl⟩
        rw [Graph.induced_adj]
        exact ⟨by rw [← h1]; exact Ne.symm hm.2.1, Or.inr (by rw [← h1]; exact hm.1)⟩
    obtain ⟨w₁, hw₁, hwe₁⟩ := hother
    have hcard : ((H.induced.neighborFinset v) \ {w₁}).card ≥ 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((SimpleGraph.mem_neighborFinset ..).mpr hw₁)), ← SimpleGraph.degree, hreg v,
        Finset.card_singleton]
    obtain ⟨w₂, hw₂⟩ :=
      Finset.card_pos.mp (by omega : 0 < ((H.induced.neighborFinset v) \ {w₁}).card)
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw₂
    let j := edgeIdxOf H hw₂.1
    have hj_spec := edgeIdxOf_spec H hw₂.1
    have hvj : hasEndpoint H v.1 j.1 := by
      rcases hj_spec with h | h <;>
        [exact Or.inl (congrArg Prod.fst h); exact Or.inr (congrArg Prod.snd h)]
    have hwj : hasEndpoint H w₂.1 j.1 := by
      rcases hj_spec with h | h <;>
        [exact Or.inr (congrArg Prod.snd h); exact Or.inl (congrArg Prod.fst h)]
    have hij : i.1 ≠ j.1 := by
      intro heq
      have hvw1 : v.1 ≠ w₁.1 := fun h => H.induced.ne_of_adj hw₁ (Subtype.ext h)
      have hvw2 : v.1 ≠ w₂.1 := fun h => H.induced.ne_of_adj hw₂.1 (Subtype.ext h)
      rw [← heq] at hwj
      rcases hvi with h1 | h1 <;> rcases hwe₁ with h2 | h2 <;> rcases hwj with h3 | h3
      · exact hvw1 (h1.symm.trans h2)
      · exact hvw1 (h1.symm.trans h2)
      · exact hvw2 (h1.symm.trans h3)
      · exact hw₂.2 (Subtype.ext (h3.symm.trans h2))
      · exact hw₂.2 (Subtype.ext (h3.symm.trans h2))
      · exact hvw2 (h1.symm.trans h3)
      · exact hvw1 (h1.symm.trans h2)
      · exact hvw1 (h1.symm.trans h2)
    refine ⟨j, ?_, hvj⟩
    rw [Graph.induced_adj, lineGraph_adj_iff]
    refine ⟨i.2, j.2, hij, ?_⟩
    rcases hvi with h1 | h1 <;> rcases hvj with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (Or.inl (h1.trans h2.symm))
    · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
    · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))
  let toInc : FractureVert (lineGraph H).induced (triFracture H) → IncVert := fun ⟨e, b⟩ =>
    Quotient.lift
      (fun f =>
        let hsp := incSharedVertex_spec H e f
        ⟨(⟨incSharedVertex H e f, hsp.1⟩, ⟨e.1, (mem_lineGraph_vertices_iff H e.1).mp e.2⟩),
          hsp.2.1⟩)
      (fun f₁ f₂ h => Subtype.ext (Prod.ext (Subtype.ext h) rfl))
      b
  let ofInc : IncVert → FractureVert (lineGraph H).induced (triFracture H) := fun ⟨⟨v, i⟩, hvi⟩ =>
    let e : {u // u ∈ (lineGraph H).vertices} := ⟨i.1, (mem_lineGraph_vertices_iff H i.1).mpr i.2⟩
    let j := (hex_inc_adj v i hvi).choose
    let hj := (hex_inc_adj v i hvi).choose_spec
    ⟨e, Quotient.mk ((triFracture H).rel e) (incidentEdgeOfAdj hj.1)⟩
  have hleft : Function.LeftInverse ofInc toInc := by
    rintro ⟨e, b⟩
    induction b using Quotient.inductionOn with
    | _ f =>
      dsimp only [toInc, ofInc]
      refine Sigma.ext rfl (heq_of_eq (Quotient.sound ?_))
      change incSharedVertex H e _ = incSharedVertex H e f
      have hsp := incSharedVertex_spec H e f
      have hj := (hex_inc_adj ⟨incSharedVertex H e f, hsp.1⟩
        ⟨e.1, (mem_lineGraph_vertices_iff H e.1).mp e.2⟩ hsp.2.1).choose_spec
      have hoth : Sym2.Mem.other (incidentEdgeOfAdj hj.1).2 =
          ⟨(hex_inc_adj ⟨incSharedVertex H e f, hsp.1⟩
            ⟨e.1, (mem_lineGraph_vertices_iff H e.1).mp e.2⟩ hsp.2.1).choose.1,
            (mem_lineGraph_vertices_iff H _).mpr
              (hex_inc_adj ⟨incSharedVertex H e f, hsp.1⟩
                ⟨e.1, (mem_lineGraph_vertices_iff H e.1).mp e.2⟩ hsp.2.1).choose.2⟩ := by
        have hs := Sym2.other_spec (incidentEdgeOfAdj hj.1).2
        change s(e, Sym2.Mem.other (incidentEdgeOfAdj hj.1).2) = s(e, _) at hs
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h ((lineGraph H).induced.ne_of_adj hj.1)
      refine incSharedVertex_eq_of_shared H e (incidentEdgeOfAdj hj.1) hsp.2.1 ?_
      rw [hoth]; exact hj.2
  have hright : Function.RightInverse ofInc toInc := by
    rintro ⟨⟨v, i⟩, hvi⟩
    dsimp only [toInc, ofInc]
    have hj := (hex_inc_adj v i hvi).choose_spec
    have hoth : Sym2.Mem.other (incidentEdgeOfAdj hj.1).2 =
        ⟨(hex_inc_adj v i hvi).choose.1,
          (mem_lineGraph_vertices_iff H _).mpr (hex_inc_adj v i hvi).choose.2⟩ := by
      have hs := Sym2.other_spec (incidentEdgeOfAdj hj.1).2
      change s(_, Sym2.Mem.other (incidentEdgeOfAdj hj.1).2) = s(_, _) at hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h ((lineGraph H).induced.ne_of_adj hj.1)
    have hsh : incSharedVertex H ⟨i.1, (mem_lineGraph_vertices_iff H i.1).mpr i.2⟩
        (incidentEdgeOfAdj hj.1) = v.1 := by
      refine incSharedVertex_eq_of_shared H _ (incidentEdgeOfAdj hj.1) hvi ?_
      rw [hoth]; exact hj.2
    exact Subtype.ext (Prod.ext (Subtype.ext hsh) rfl)
  have hiso1 : fractureGraph (lineGraph H).induced (triFracture H) ≃g IncG :=
    { toFun := toInc
      invFun := ofInc
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩
        induction b₁ using Quotient.inductionOn with
        | _ f₁ =>
          induction b₂ using Quotient.inductionOn with
          | _ f₂ =>
            dsimp only [toInc, IncG, Equiv.coe_fn_mk, fractureGraph_def]
            simp only [Quotient.lift_mk, Subtype.mk.injEq, ne_eq, Fin.mk.injEq]
            constructor
            · rintro ⟨hv, hne⟩
              have hsp1 := incSharedVertex_spec H e₁ f₁
              have hsp2 := incSharedVertex_spec H e₂ f₂
              have hadj : (lineGraph H).induced.Adj e₁ e₂ := by
                rw [Graph.induced_adj, lineGraph_adj_iff]
                refine ⟨(mem_lineGraph_vertices_iff H _).mp e₁.2,
                  (mem_lineGraph_vertices_iff H _).mp e₂.2, hne, ?_⟩
                rw [hv] at hsp1
                rcases hsp1.2.1 with h1 | h1 <;> rcases hsp2.2.1 with h2 | h2
                · exact Or.inl (h1.trans h2.symm)
                · exact Or.inr (Or.inl (h1.trans h2.symm))
                · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
                · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))
              refine ⟨hadj, Quotient.sound ?_, Quotient.sound ?_⟩
              · change incSharedVertex H e₁ f₁ = incSharedVertex H e₁ (incidentEdgeOfAdj hadj)
                have hoth : Sym2.Mem.other (incidentEdgeOfAdj hadj).2 = e₂ := by
                  have hs := Sym2.other_spec (incidentEdgeOfAdj hadj).2
                  change s(e₁, Sym2.Mem.other (incidentEdgeOfAdj hadj).2) = s(e₁, e₂) at hs
                  rw [Sym2.eq_iff] at hs
                  rcases hs with ⟨_, h⟩ | ⟨h, _⟩
                  · exact h
                  · exact absurd h ((lineGraph H).induced.ne_of_adj hadj)
                rw [incSharedVertex_eq_of_shared H e₁ (incidentEdgeOfAdj hadj) hsp1.2.1
                  (by rw [hoth, hv]; exact hsp2.2.1)]
              · change incSharedVertex H e₂ f₂ = incSharedVertex H e₂ (incidentEdgeOfAdj hadj.symm)
                have hoth : Sym2.Mem.other (incidentEdgeOfAdj hadj.symm).2 = e₁ := by
                  have hs := Sym2.other_spec (incidentEdgeOfAdj hadj.symm).2
                  change s(e₂, Sym2.Mem.other (incidentEdgeOfAdj hadj.symm).2) = s(e₂, e₁) at hs
                  rw [Sym2.eq_iff] at hs
                  rcases hs with ⟨_, h⟩ | ⟨h, _⟩
                  · exact h
                  · exact absurd h ((lineGraph H).induced.ne_of_adj hadj.symm)
                rw [incSharedVertex_eq_of_shared H e₂ (incidentEdgeOfAdj hadj.symm) hsp2.2.1
                  (by rw [hoth, ← hv]; exact hsp1.2.1)]
            · rintro ⟨hadj, hq1, hq2⟩
              have h1 : incSharedVertex H e₁ f₁ = incSharedVertex H e₁ (incidentEdgeOfAdj hadj) :=
                Quotient.exact hq1
              have h2 : incSharedVertex H e₂ f₂ =
                  incSharedVertex H e₂ (incidentEdgeOfAdj hadj.symm) := Quotient.exact hq2
              have hsp := incSharedVertex_spec H e₁ (incidentEdgeOfAdj hadj)
              have hoth1 : Sym2.Mem.other (incidentEdgeOfAdj hadj).2 = e₂ := by
                have hs := Sym2.other_spec (incidentEdgeOfAdj hadj).2
                change s(e₁, Sym2.Mem.other (incidentEdgeOfAdj hadj).2) = s(e₁, e₂) at hs
                rw [Sym2.eq_iff] at hs
                rcases hs with ⟨_, h⟩ | ⟨h, _⟩
                · exact h
                · exact absurd h ((lineGraph H).induced.ne_of_adj hadj)
              have hoth2 : Sym2.Mem.other (incidentEdgeOfAdj hadj.symm).2 = e₁ := by
                have hs := Sym2.other_spec (incidentEdgeOfAdj hadj.symm).2
                change s(e₂, Sym2.Mem.other (incidentEdgeOfAdj hadj.symm).2) = s(e₂, e₁) at hs
                rw [Sym2.eq_iff] at hs
                rcases hs with ⟨_, h⟩ | ⟨h, _⟩
                · exact h
                · exact absurd h ((lineGraph H).induced.ne_of_adj hadj.symm)
              rw [hoth1] at hsp
              have hsh2 : incSharedVertex H e₂ (incidentEdgeOfAdj hadj.symm) =
                  incSharedVertex H e₁ (incidentEdgeOfAdj hadj) :=
                incSharedVertex_eq_of_shared H e₂ (incidentEdgeOfAdj hadj.symm) hsp.2.2
                  (by rw [hoth2]; exact hsp.2.1)
              exact ⟨by rw [h1, h2, hsh2],
                fun heq => (lineGraph H).induced.ne_of_adj hadj (Subtype.ext heq)⟩ }
  -- Step 2: `IncG ≃g (trianglePacking H.distinctVertices.length).induced`
  have hfiber : ∀ v : {u // u ∈ H.vertices},
      Nonempty ({i : Fin H.edgeList.length // hasEndpoint H v.1 i.1} ≃ Fin 3) := fun v => by
    have hcard : Fintype.card {i : Fin H.edgeList.length // hasEndpoint H v.1 i.1} = 3 := by
      have hbi : {i : Fin H.edgeList.length // hasEndpoint H v.1 i.1} ≃
          {w : {u // u ∈ H.vertices} // H.induced.Adj v w} :=
        { toFun := fun ⟨i, hvi⟩ =>
            let hm := H.of_mem_edgeList (H.getD_edgeList_mem i.2)
            if h1 : (H.edgeList.getD i.1 (0, 0)).1 = v.1 then
              ⟨⟨(H.edgeList.getD i.1 (0, 0)).2, hm.2.2.2⟩, by
                rw [Graph.induced_adj]
                exact ⟨by rw [← h1]; exact hm.2.1, Or.inl (by rw [← h1]; exact hm.1)⟩⟩
            else
              have h2 : (H.edgeList.getD i.1 (0, 0)).2 = v.1 := hvi.resolve_left h1
              ⟨⟨(H.edgeList.getD i.1 (0, 0)).1, hm.2.2.1⟩, by
                rw [Graph.induced_adj]
                exact ⟨by rw [← h2]; exact Ne.symm hm.2.1, Or.inr (by rw [← h2]; exact hm.1)⟩⟩
          invFun := fun ⟨w, hw⟩ => ⟨edgeIdxOf H hw, by
            rcases edgeIdxOf_spec H hw with h | h <;>
              [exact Or.inl (congrArg Prod.fst h); exact Or.inr (congrArg Prod.snd h)]⟩
          left_inv := fun ⟨i, hvi⟩ => by
            ext
            dsimp only
            have hm := H.of_mem_edgeList (H.getD_edgeList_mem i.2)
            split_ifs with h1
            · have hadj1 : H.induced.Adj v ⟨(H.edgeList.getD i.1 (0, 0)).2, hm.2.2.2⟩ := by
                rw [Graph.induced_adj]
                exact ⟨by rw [← h1]; exact hm.2.1, Or.inl (by rw [← h1]; exact hm.1)⟩
              have hsp := edgeIdxOf_spec H hadj1
              refine H.eq_of_getD_edgeList (edgeIdxOf H hadj1).2 i.2 ?_
              rcases hsp with h | h
              · left; rw [h, ← h1]
              · right; rw [h, ← h1]; rfl
            · have h2 : (H.edgeList.getD i.1 (0, 0)).2 = v.1 := hvi.resolve_left h1
              have hadj2 : H.induced.Adj v ⟨(H.edgeList.getD i.1 (0, 0)).1, hm.2.2.1⟩ := by
                rw [Graph.induced_adj]
                exact ⟨by rw [← h2]; exact Ne.symm hm.2.1, Or.inr (by rw [← h2]; exact hm.1)⟩
              have hsp := edgeIdxOf_spec H hadj2
              refine H.eq_of_getD_edgeList (edgeIdxOf H hadj2).2 i.2 ?_
              rcases hsp with h | h
              · right; rw [h, ← h2]; rfl
              · left; rw [h, ← h2]
          right_inv := fun ⟨w, hw⟩ => by
            ext
            dsimp only
            have hsp := edgeIdxOf_spec H hw
            split_ifs with h1
            · rcases hsp with h | h
              · exact congrArg Prod.snd h
              · exact absurd ((congrArg Prod.fst h).symm.trans h1)
                  (fun heq => H.induced.ne_of_adj hw (Subtype.ext heq.symm))
            · rcases hsp with h | h
              · exact absurd (congrArg Prod.fst h) h1
              · exact congrArg Prod.fst h }
      rw [Fintype.card_congr hbi, Fintype.card_subtype]
      have hset : (Finset.univ.filter fun w => H.induced.Adj v w) = H.induced.neighborFinset v := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hset, SimpleGraph.card_neighborFinset_eq_degree]
      exact hreg v
    exact ⟨Fintype.equivFinOfCardEq hcard⟩
  let eVert := H.vertexEquiv.symm
  let eFib : ∀ v : {u // u ∈ H.vertices},
      {i : Fin H.edgeList.length // hasEndpoint H v.1 i.1} ≃ Fin 3 :=
    fun v => (hfiber v).some
  let toTP : IncVert → {u // u ∈ (trianglePacking H.distinctVertices.length).vertices} :=
    fun ⟨⟨v, i⟩, hvi⟩ =>
      ⟨3 * (eVert v).1 + (eFib v ⟨i, hvi⟩).1, by
        simp only [trianglePacking_def, List.mem_range]; omega⟩
  let ofTP : {u // u ∈ (trianglePacking H.distinctVertices.length).vertices} → IncVert :=
    fun ⟨x, hx⟩ =>
      have hx' : x < 3 * H.distinctVertices.length := by
        simpa [trianglePacking_def] using hx
      let v := eVert.symm ⟨x / 3, by omega⟩
      let fi := (eFib v).symm ⟨x % 3, by omega⟩
      ⟨(v, fi.1), fi.2⟩
  have hiso2 : IncG ≃g (trianglePacking H.distinctVertices.length).induced :=
    { toFun := toTP
      invFun := ofTP
      left_inv := fun ⟨⟨v, i⟩, hvi⟩ => by
        dsimp only [toTP, ofTP]
        have hdiv : (3 * (eVert v).1 + (eFib v ⟨i, hvi⟩).1) / 3 = (eVert v).1 := by omega
        have hmod : (3 * (eVert v).1 + (eFib v ⟨i, hvi⟩).1) % 3 = (eFib v ⟨i, hvi⟩).1 := by omega
        have hv : eVert.symm ⟨(3 * (eVert v).1 + (eFib v ⟨i, hvi⟩).1) / 3, by omega⟩ = v := by
          simp only [hdiv, Fin.eta, Equiv.symm_apply_apply]
        refine Subtype.ext (Prod.ext hv ?_)
        have hcast : ∀ (v' : {u // u ∈ H.vertices}) (hv' : v' = v)
            (r : Fin 3) (hr : r = eFib v ⟨i, hvi⟩), ((eFib v').symm r).1 = i := by
          rintro _ rfl _ rfl; simp
        exact hcast _ hv _ (Fin.ext hmod)
      right_inv := fun ⟨x, hx⟩ => by
        ext
        dsimp only [toTP, ofTP]
        simp only [Subtype.eta, Equiv.apply_symm_apply]
        omega
      map_rel_iff' := by
        rintro ⟨⟨v₁, i₁⟩, h₁⟩ ⟨⟨v₂, i₂⟩, h₂⟩
        dsimp only [toTP, IncG]
        rw [Graph.induced_adj, trianglePacking_adj_iff]
        dsimp only [Equiv.coe_fn_mk]
        have hlt1 : 3 * (eVert v₁).1 + (eFib v₁ ⟨i₁, h₁⟩).1 < 3 * H.distinctVertices.length := by
          omega
        have hlt2 : 3 * (eVert v₂).1 + (eFib v₂ ⟨i₂, h₂⟩).1 < 3 * H.distinctVertices.length := by
          omega
        have hd1 : (3 * (eVert v₁).1 + (eFib v₁ ⟨i₁, h₁⟩).1) / 3 = (eVert v₁).1 := by omega
        have hd2 : (3 * (eVert v₂).1 + (eFib v₂ ⟨i₂, h₂⟩).1) / 3 = (eVert v₂).1 := by omega
        rw [hd1, hd2]
        constructor
        · rintro ⟨hne, _, _, hdiv⟩
          have hv : v₁ = v₂ := eVert.injective (Fin.ext hdiv)
          subst hv
          refine ⟨rfl, fun hi => hne ?_⟩
          subst hi; rfl
        · rintro ⟨rfl, hne⟩
          refine ⟨fun heq => hne ?_, hlt1, hlt2, rfl⟩
          have hf : (eFib v₁ ⟨i₁, h₁⟩).1 = (eFib v₁ ⟨i₂, h₂⟩).1 := by omega
          exact congrArg Subtype.val ((eFib v₁).injective (Fin.ext hf)) }
  exact ⟨hiso1.trans hiso2⟩

/-- **Uniqueness of the triangle-packing fracture** (`lem:trianglepackings`):
for any 3-regular triangle-free graph `H`, ANY fracture `ρ` of `L(H)` with
`L(H) ♯ ρ ≃g |V(H)| K_3` must equal `triFracture H`. -/
theorem eq_triFracture_of_iso_trianglePacking {H : Graph}
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = 3)
    (htf : ∀ a b c : {u // u ∈ H.vertices},
      H.induced.Adj a b → H.induced.Adj b c → ¬H.induced.Adj a c)
    {ρ : Fracture (lineGraph H).induced}
    (hiso : Nonempty (fractureGraph (lineGraph H).induced ρ ≃g
      (trianglePacking H.distinctVertices.length).induced)) :
    ρ = triFracture H := by
  classical
  obtain ⟨iso⟩ := hiso
  -- Every edge in `trianglePacking n` lies in a triangle, and every vertex has degree 2.
  have htp_tri : ∀ a b : {u // u ∈ (trianglePacking H.distinctVertices.length).vertices},
      (trianglePacking H.distinctVertices.length).induced.Adj a b →
      ∃ c, (trianglePacking H.distinctVertices.length).induced.Adj a c ∧
        (trianglePacking H.distinctVertices.length).induced.Adj b c := by
    intro a b hab
    rw [Graph.induced_adj, trianglePacking_adj_iff] at hab
    rcases hab with ⟨hne, ha, hb, hdiv⟩
    set q := a.1 / 3
    have hq : q < H.distinctVertices.length := by omega
    have hex : ∃ r < 3, 3 * q + r ≠ a.1 ∧ 3 * q + r ≠ b.1 := by
      have ha' : a.1 = 3 * q ∨ a.1 = 3 * q + 1 ∨ a.1 = 3 * q + 2 := by omega
      have hb' : b.1 = 3 * q ∨ b.1 = 3 * q + 1 ∨ b.1 = 3 * q + 2 := by omega
      rcases ha' with h1 | h1 | h1 <;> rcases hb' with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact ⟨2, by omega, by omega, by omega⟩
      · exact ⟨1, by omega, by omega, by omega⟩
      · exact ⟨2, by omega, by omega, by omega⟩
      · exact absurd (h1.trans h2.symm) hne
      · exact ⟨0, by omega, by omega, by omega⟩
      · exact ⟨1, by omega, by omega, by omega⟩
      · exact ⟨0, by omega, by omega, by omega⟩
      · exact absurd (h1.trans h2.symm) hne
    obtain ⟨r, hr, hca, hcb⟩ := hex
    refine ⟨⟨3 * q + r, by simp only [trianglePacking_def, List.mem_range]; omega⟩, ?_, ?_⟩
    · rw [Graph.induced_adj, trianglePacking_adj_iff]
      dsimp only; exact ⟨Ne.symm hca, ha, by omega, by omega⟩
    · rw [Graph.induced_adj, trianglePacking_adj_iff]
      dsimp only; exact ⟨Ne.symm hcb, hb, by omega, by omega⟩
  have htp_deg : ∀ a : {u // u ∈ (trianglePacking H.distinctVertices.length).vertices},
      (trianglePacking H.distinctVertices.length).induced.degree a = 2 := by
    intro a
    have ha : a.1 < 3 * H.distinctVertices.length := by simpa [trianglePacking_def] using a.2
    set q := a.1 / 3
    have hq : q < H.distinctVertices.length := by omega
    have hset : (trianglePacking H.distinctVertices.length).induced.neighborFinset a =
        (Finset.univ.filter fun r : Fin 3 => 3 * q + r.1 ≠ a.1).image
          (fun r : Fin 3 => (⟨3 * q +
            r.1, by simp only [trianglePacking_def, List.mem_range]; omega⟩ :
            {u // u ∈ (trianglePacking H.distinctVertices.length).vertices})) := by
      ext b
      simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj, trianglePacking_adj_iff,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, _, hb, hdiv⟩
        refine ⟨⟨b.1 % 3, by omega⟩, by dsimp only; omega, Subtype.ext (by dsimp only; omega)⟩
      · rintro ⟨r, hne, rfl⟩
        dsimp only; exact ⟨Ne.symm hne, ha, by omega, by omega⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset,
      Finset.card_image_of_injective _ (fun r₁ r₂ h => Fin.ext (by
        have := congrArg Subtype.val h; dsimp only at this; omega))]
    have ha_mod : a.1 % 3 < 3 := by omega
    have hfilt : (Finset.univ.filter fun r : Fin 3 => 3 * q + r.1 ≠ a.1) =
        Finset.univ \ {⟨a.1 % 3, ha_mod⟩} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ _)),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  -- Transfer triangle-containment and degree-2 to `fractureGraph (lineGraph H).induced ρ`
  have hfg_tri : ∀ x y : FractureVert (lineGraph H).induced ρ,
      (fractureGraph (lineGraph H).induced ρ).Adj x y →
      ∃ z, (fractureGraph (lineGraph H).induced ρ).Adj x z ∧
        (fractureGraph (lineGraph H).induced ρ).Adj y z := fun x y hxy => by
    obtain ⟨c, hac, hbc⟩ := htp_tri (iso x) (iso y) (iso.map_rel_iff.mpr hxy)
    exact ⟨iso.symm c,
      iso.map_rel_iff.mp (by simpa using hac),
      iso.map_rel_iff.mp (by simpa using hbc)⟩
  have hfg_deg : ∀ x : FractureVert (lineGraph H).induced ρ,
      (fractureGraph (lineGraph H).induced ρ).degree x = 2 := fun x => by
    rw [← iso.degree_eq x]; exact htp_deg (iso x)
  -- Direction 1: `triFracture H ≤ ρ`
  have hle : triFracture H ≤ ρ := by
    intro e f₁ f₂ hsame
    change incSharedVertex H e f₁ = incSharedVertex H e f₂ at hsame
    by_cases hfeq : f₁ = f₂
    · subst hfeq; exact (ρ.rel e).iseqv.refl f₁
    · set e₁ := Sym2.Mem.other f₁.2
      set e₂ := Sym2.Mem.other f₂.2
      have hadj1 : (lineGraph H).induced.Adj e e₁ := by
        have hs := Sym2.other_spec f₁.2
        have hm : s(e, e₁) ∈ (lineGraph H).induced.edgeSet := by rw [hs]; exact f₁.1.2
        exact hm
      have hadj2 : (lineGraph H).induced.Adj e e₂ := by
        have hs := Sym2.other_spec f₂.2
        have hm : s(e, e₂) ∈ (lineGraph H).induced.edgeSet := by rw [hs]; exact f₂.1.2
        exact hm
      have he12 : e₁ ≠ e₂ := by
        intro heq
        apply hfeq
        apply Subtype.ext; apply Subtype.ext
        rw [← Sym2.other_spec f₁.2, ← Sym2.other_spec f₂.2]
        exact congrArg (fun a => s(e, a)) heq
      -- In `fractureGraph (lineGraph H).induced ρ`, the edge corresponding to `f₁` lies in a
      -- triangle
      let x : FractureVert (lineGraph H).induced ρ := ⟨e, Quotient.mk (ρ.rel e) f₁⟩
      let y : FractureVert (lineGraph H).induced ρ :=
        ⟨e₁, Quotient.mk (ρ.rel e₁) (incidentEdgeOfAdj hadj1.symm)⟩
      have hxy : (fractureGraph (lineGraph H).induced ρ).Adj x y := by
        refine ⟨hadj1, ?_, rfl⟩
        dsimp only [x]
        congr 1; apply Subtype.ext; apply Subtype.ext
        exact (Sym2.other_spec f₁.2).symm
      obtain ⟨z, hxz, hyz⟩ := hfg_tri x y hxy
      -- `z.1` forms a triangle with `e` and `e₁` in `lineGraph H`
      obtain ⟨v, hv, hve, hve1, hvz⟩ := lineGraph_triangle_common_vertex htf hadj1 hyz.1 hxz.1
      have hv_eq : incSharedVertex H e f₁ = v :=
        incSharedVertex_eq_of_shared H e f₁ hve hve1
      -- `z.1` shares vertex `v` with `e`, `e₁`, AND `e₂` also shares `v` with `e`!
      -- Since `deg_H(v) = 3`, `v` has only 3 incident edges in `H`: `e, e₁, e₂`, so `z.1 = e₂`!
      have hv_e2 : hasEndpoint H v e₂.1 := by
        rw [← hv_eq, hsame]; exact (incSharedVertex_spec H e f₂).2.2
      have hz_eq : z.1 = e₂ := by
        by_contra hz2
        have hne_ze : z.1.1 ≠ e.1 :=
          fun h => (lineGraph H).induced.ne_of_adj hxz.1 (Subtype.ext h.symm)
        have hne_ze1 : z.1.1 ≠ e₁.1 :=
          fun h => (lineGraph H).induced.ne_of_adj hyz.1 (Subtype.ext h.symm)
        have hne_ee1 : e.1 ≠ e₁.1 := fun h => (lineGraph H).induced.ne_of_adj hadj1 (Subtype.ext h)
        have hne_ee2 : e.1 ≠ e₂.1 := fun h => (lineGraph H).induced.ne_of_adj hadj2 (Subtype.ext h)
        have hne_e12 : e₁.1 ≠ e₂.1 := fun h => he12 (Subtype.ext h)
        have hne_ze2 : z.1.1 ≠ e₂.1 := fun h => hz2 (Subtype.ext h)
        -- 4 distinct edges incident to `v` contradicts `H.induced.degree ⟨v, hv⟩ = 3`!
        let f_e : Fin H.edgeList.length := ⟨e.1, (mem_lineGraph_vertices_iff H _).mp e.2⟩
        let f_e1 : Fin H.edgeList.length := ⟨e₁.1, (mem_lineGraph_vertices_iff H _).mp e₁.2⟩
        let f_e2 : Fin H.edgeList.length := ⟨e₂.1, (mem_lineGraph_vertices_iff H _).mp e₂.2⟩
        let f_z : Fin H.edgeList.length := ⟨z.1.1, (mem_lineGraph_vertices_iff H _).mp z.1.2⟩
        let S : Finset (Fin H.edgeList.length) := {f_e, f_e1, f_e2, f_z}
        have hScard : S.card = 4 := by
          dsimp only [S]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [f_e2, f_z, Fin.ext_iff, Ne.symm hne_ze2]
          · simp [f_e1, f_e2, f_z, Fin.ext_iff, hne_e12, Ne.symm hne_ze1]
          · simp [f_e, f_e1, f_e2, f_z, Fin.ext_iff, hne_ee1, hne_ee2, Ne.symm hne_ze]
        -- Map each edge in `S` to its other endpoint (a neighbour of `⟨v, hv⟩` in `H`)
        let toNbr : Fin H.edgeList.length → {u // u ∈ H.vertices} := fun idx =>
          let p := H.edgeList.getD idx.1 (0, 0)
          let hm := H.of_mem_edgeList (H.getD_edgeList_mem idx.2)
          if p.1 = v then ⟨p.2, hm.2.2.2⟩ else ⟨p.1, hm.2.2.1⟩
        have hS_ep : ∀ idx ∈ S, hasEndpoint H v idx.1 := fun idx hidx => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hidx
          rcases hidx with rfl | rfl | rfl | rfl
          · exact hve
          · exact hve1
          · exact hv_e2
          · exact hvz
        have hmem_nbr : ∀ idx ∈ S, toNbr idx ∈ H.induced.neighborFinset ⟨v, hv⟩ := by
          intro idx hidx
          have hvi := hS_ep idx hidx
          rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
          dsimp only [toNbr]
          have hm := H.of_mem_edgeList (H.getD_edgeList_mem idx.2)
          split_ifs with h1
          · exact ⟨by rw [← h1]; exact hm.2.1, Or.inl (by rw [← h1]; exact hm.1)⟩
          · have h2 : (H.edgeList.getD idx.1 (0, 0)).2 = v := hvi.resolve_left h1
            exact ⟨by rw [← h2]; exact Ne.symm hm.2.1, Or.inr (by rw [← h2]; exact hm.1)⟩
        have hinj : Set.InjOn toNbr (S : Set (Fin H.edgeList.length)) := by
          intro idx₁ h1 idx₂ h2 heq
          have hv1 := hS_ep idx₁ h1
          have hv2 := hS_ep idx₂ h2
          have hveq : (toNbr idx₁).1 = (toNbr idx₂).1 := congrArg Subtype.val heq
          dsimp only [toNbr] at hveq
          refine Fin.ext (H.eq_of_getD_edgeList idx₁.2 idx₂.2 ?_)
          split_ifs at hveq with c1 c2 c2
          · left; exact Prod.ext (c1.trans c2.symm) hveq
          · have d2 := hv2.resolve_left c2
            right; exact Prod.ext (c1.trans d2.symm) hveq
          · have d1 := hv1.resolve_left c1
            right; exact Prod.ext hveq (d1.trans c2.symm)
          · have d1 := hv1.resolve_left c1
            have d2 := hv2.resolve_left c2
            left; exact Prod.ext hveq (d1.trans d2.symm)
        have hle_deg : S.card ≤ H.induced.degree ⟨v, hv⟩ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card fun w hw => by
            rcases Finset.mem_image.mp hw with ⟨idx, hidx, rfl⟩
            exact hmem_nbr idx hidx
        rw [hScard, hreg ⟨v, hv⟩] at hle_deg
        omega
      -- Now `hxz` gives `Quotient.mk (ρ.rel e) f₁ = Quotient.mk (ρ.rel e) (incidentEdgeOfAdj
      -- hxz.1)`,
      -- and `z.1 = e₂` means `incidentEdgeOfAdj hxz.1 = f₂`!
      have hinc_eq : incidentEdgeOfAdj hxz.1 = f₂ := by
        apply Subtype.ext; apply Subtype.ext
        change s(e, z.1) = f₂.1.1
        rw [hz_eq, Sym2.other_spec f₂.2]
      have hq : Quotient.mk (ρ.rel e) f₁ = Quotient.mk (ρ.rel e) f₂ := by
        rw [← hinc_eq]; exact hxz.2.1
      exact Quotient.exact hq
  -- Direction 2: `ρ ≤ triFracture H` (otherwise some block has ≥ 3 incident edges → degree ≥ 3!)
  have hge : ρ ≤ triFracture H := by
    intro e f₁ f₂ hrel
    by_contra hdiff
    change incSharedVertex H e f₁ ≠ incSharedVertex H e f₂ at hdiff
    -- `f₁` has a distinct partner `f₁'` with the SAME shared vertex (from 3-regularity of `H`)!
    have hsp1 := incSharedVertex_spec H e f₁
    set v := incSharedVertex H e f₁
    set e₁ := Sym2.Mem.other f₁.2
    have he1_ne : e.1 ≠ e₁.1 := by
      have hs := Sym2.other_spec f₁.2
      have hm : (lineGraph H).induced.Adj e e₁ := by
        have : s(e, e₁) ∈ (lineGraph H).induced.edgeSet := by rw [hs]; exact f₁.1.2
        exact this
      exact (lineGraph H).toSimpleGraph.ne_of_adj hm
    obtain ⟨k, hk_lt, hke, hke1, hvk⟩ := exists_third_incident_edge hreg (v := ⟨v, hsp1.1⟩)
      ((mem_lineGraph_vertices_iff H _).mp e.2) ((mem_lineGraph_vertices_iff H _).mp e₁.2)
      he1_ne hsp1.2.1 hsp1.2.2
    let ek : {u // u ∈ (lineGraph H).vertices} := ⟨k, (mem_lineGraph_vertices_iff H _).mpr hk_lt⟩
    have hadjk : (lineGraph H).induced.Adj e ek := by
      rw [Graph.induced_adj, lineGraph_adj_iff]
      refine ⟨(mem_lineGraph_vertices_iff H _).mp e.2, hk_lt, Ne.symm hke, ?_⟩
      rcases hsp1.2.1 with h1 | h1 <;> rcases hvk with h2 | h2
      · exact Or.inl (h1.trans h2.symm)
      · exact Or.inr (Or.inl (h1.trans h2.symm))
      · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
      · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))
    let fk : IncidentEdge (lineGraph H).induced e := incidentEdgeOfAdj hadjk
    have hothk : Sym2.Mem.other fk.2 = ek := by
      have hs := Sym2.other_spec fk.2
      change s(e, Sym2.Mem.other fk.2) = s(e, ek) at hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h ((lineGraph H).induced.ne_of_adj hadjk)
    have hshk : incSharedVertex H e fk = v :=
      incSharedVertex_eq_of_shared H e fk hsp1.2.1 (by rw [hothk]; exact hvk)
    -- By `hle`, `(ρ.rel e).r f₁ fk` holds! So `f₁, fk, f₂` are 3 distinct incident edges in the
    -- same `ρ`-block at `e`, giving `x = ⟨e, [f₁]⟩` at least 3 distinct neighbours in `L(H) ♯ ρ`!
    have hrel_k : (ρ.rel e).r f₁ fk := hle e hshk.symm
    let x : FractureVert (lineGraph H).induced ρ := ⟨e, Quotient.mk (ρ.rel e) f₁⟩
    set e₂ := Sym2.Mem.other f₂.2
    have hadj1 : (lineGraph H).induced.Adj e e₁ := by
      have hs := Sym2.other_spec f₁.2
      have hm : s(e, e₁) ∈ (lineGraph H).induced.edgeSet := by rw [hs]; exact f₁.1.2
      exact hm
    have hadj2 : (lineGraph H).induced.Adj e e₂ := by
      have hs := Sym2.other_spec f₂.2
      have hm : s(e, e₂) ∈ (lineGraph H).induced.edgeSet := by rw [hs]; exact f₂.1.2
      exact hm
    let y₁ : FractureVert (lineGraph H).induced ρ :=
      ⟨e₁, Quotient.mk (ρ.rel e₁) (incidentEdgeOfAdj hadj1.symm)⟩
    let yk : FractureVert (lineGraph H).induced ρ :=
      ⟨ek, Quotient.mk (ρ.rel ek) (incidentEdgeOfAdj hadjk.symm)⟩
    let y₂ : FractureVert (lineGraph H).induced ρ :=
      ⟨e₂, Quotient.mk (ρ.rel e₂) (incidentEdgeOfAdj hadj2.symm)⟩
    have hxy1 : (fractureGraph (lineGraph H).induced ρ).Adj x y₁ :=
      ⟨hadj1, by
        dsimp only [x]
        congr 1; apply Subtype.ext; apply Subtype.ext; exact (Sym2.other_spec f₁.2).symm,
        rfl⟩
    have hxyk : (fractureGraph (lineGraph H).induced ρ).Adj x yk :=
      ⟨hadjk, Quotient.sound hrel_k, rfl⟩
    have hxy2 : (fractureGraph (lineGraph H).induced ρ).Adj x y₂ :=
      ⟨hadj2, (Quotient.sound hrel).trans (by
        congr 1; apply Subtype.ext; apply Subtype.ext; exact (Sym2.other_spec f₂.2).symm), rfl⟩
    have hne1k : y₁ ≠ yk := fun h => hke1 (congrArg (fun a : FractureVert _ _ => a.1.1) h).symm
    have hne12 : y₁ ≠ y₂ := fun h => by
      have heq : e₁ = e₂ := congrArg Sigma.fst h
      have hfeq : f₁ = f₂ := Subtype.ext (Subtype.ext (by
        rw [← Sym2.other_spec f₁.2, ← Sym2.other_spec f₂.2]
        exact congrArg (fun a => s(e, a)) heq))
      exact hdiff (congrArg (incSharedVertex H e) hfeq)
    have hnek2 : yk ≠ y₂ := fun h => by
      have heq : ek = e₂ := congrArg Sigma.fst h
      have hfeq : fk = f₂ := Subtype.ext (Subtype.ext (by
        rw [← Sym2.other_spec fk.2, ← Sym2.other_spec f₂.2, hothk]
        exact congrArg (fun a => s(e, a)) heq))
      exact hdiff (hshk.symm.trans (congrArg (incSharedVertex H e) hfeq))
    have hsub : ({y₁, yk, y₂} : Finset _) ⊆
        (fractureGraph (lineGraph H).induced ρ).neighborFinset x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;>
        exact (SimpleGraph.mem_neighborFinset ..).mpr (by assumption)
    have hcard3 : ({y₁, yk, y₂} : Finset _).card = 3 := by
      simp [Finset.card_insert_of_notMem, hne1k, hne12, hnek2]
    have hdeg3 : 3 ≤ (fractureGraph (lineGraph H).induced ρ).degree x := by
      rw [← hcard3, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    rw [hfg_deg x] at hdeg3
    omega
  exact le_antisymm hge hle

/-- **Section 3.1 Master Combinatorial Theorem (`lem:trianglepackings`)**:
for any 3-regular triangle-free graph `H`, the top fracture coefficient of `|V(H)| K_3` inside
`L(H)` is odd (`fractureCoeff (lineGraph H) (trianglePacking |V(H)|) ⊤ ≡ 1 (mod 2)`). -/
theorem odd_fractureCoeff_lineGraph_trianglePacking {H : Graph}
    (hreg : ∀ v : {u // u ∈ H.vertices}, H.induced.degree v = 3)
    (htf : ∀ a b c : {u // u ∈ H.vertices},
      H.induced.Adj a b → H.induced.Adj b c → ¬H.induced.Adj a c) :
    Odd (fractureCoeff (lineGraph H).induced (trianglePacking H.distinctVertices.length).induced
      (Fracture.top (lineGraph H).induced)) := by
  classical
  rw [odd_fractureCoeff_top_iff]
  have hsing : (Finset.univ.filter fun ρ : Fracture (lineGraph H).induced =>
      (∀ v, ρ.numBlocks v ≤ 2) ∧
        Nonempty (fractureGraph (lineGraph H).induced ρ ≃g
          (trianglePacking H.distinctVertices.length).induced)) = {triFracture H} := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hiso⟩
      exact eq_triFracture_of_iso_trianglePacking hreg htf hiso
    · rintro rfl
      exact ⟨triFracture_numBlocks_le H, triFracture_iso_trianglePacking hreg⟩
  rw [hsing, Finset.card_singleton]
  exact odd_one

end TriangleFracture

/-! ### 2. Fine-Grained `rETH` Lower Bound for Triangle Packings -/

section TriangleFineGrained

/-- Any graph admitting a proper 2-colouring is triangle-free. -/
theorem triangleFree_of_bipartite {H : Graph} (col : ℕ → Bool)
    (hcol : ∀ {u v : ℕ}, H.toSimpleGraph.Adj u v → col u ≠ col v) :
    ∀ a b c : {u // u ∈ H.vertices},
      H.induced.Adj a b → H.induced.Adj b c → ¬H.induced.Adj a c := by
  intro a b c hab hbc hac
  have h1 : col a.1 ≠ col b.1 := hcol hab
  have h2 : col b.1 ≠ col c.1 := hcol hbc
  have h3 : col a.1 ≠ col c.1 := hcol hac
  cases ha : col a.1 <;> cases hb : col b.1 <;> cases hc : col c.1 <;> simp_all

/-- **Section 3.1 Fine-Grained `rETH` Lower Bound (`lem:trianglepackings`)**:
if `ℋ` contains all triangle packings (`trianglePackingClass ⊆ ℋ`), then assuming `rETH`,
`⊕Sub(ℋ)` cannot be solved in time `f(|H|) · |G|^{o(|V(H)| / log |V(H)|)}`. -/
theorem rETH_not_solvableInSubLogExpTime_paritySub_trianglePackings
    {ℋ : Set Graph} (hTri : trianglePackingClass ⊆ ℋ) (hrETH : rETH) :
    ¬SolvableInSubLogExpTime (encSubInstanceOn ℋ) (ParitySub ℋ)
      (paramSub ℋ) (fun x => x.1.pattern.distinctVertices.length)
      (fun x => graphSize x.1.host) := by
  refine rETH_not_solvableInSubLogExpTime_paritySub_of_benes_oddTopCoeff
    (fun d => lineGraph (cbBenes d))
    (fun d hd => benesRouter_lineCBBenes hd)
    (fun d hd => lineGraph_noIsolated_of_regular (r := 3) (by decide) (cbBenes_degree hd))
    (C_V := 6) (C_H := 2) (by decide) (by decide)
    (fun d hd => by
      rw [lineCBBenes_distinctVertices_length hd]
      have : 1 ≤ 6 * d := by omega
      nlinarith [Nat.two_pow_pos d])
    (fun d hd => by rw [lineCBBenes_distinctVertices_length hd])
    ℋ (fun d => trianglePacking (cbBenes d).distinctVertices.length)
    (fun d _ => hTri (trianglePacking_mem_trianglePackingClass _))
    (fun d hd => by
      have hcb : (cbBenes d).distinctVertices.length = 4 * d * 2 ^ d := by
        rw [Graph.length_distinctVertices, cbBenes_def,
          List.toFinset_card_of_nodup List.nodup_range,
          List.length_range]
      rw [lineCBBenes_distinctVertices_length hd, trianglePacking_distinctVertices_length, hcb]
      nlinarith [Nat.two_pow_pos d])
    (fun d hd => by
      have hcb : (cbBenes d).distinctVertices.length = 4 * d * 2 ^ d := by
        rw [Graph.length_distinctVertices, cbBenes_def,
          List.toFinset_card_of_nodup List.nodup_range,
          List.length_range]
      rw [lineCBBenes_distinctVertices_length hd, trianglePacking_distinctVertices_length, hcb]
      nlinarith [Nat.two_pow_pos d])
    (fun d hd => odd_fractureCoeff_lineGraph_trianglePacking (cbBenes_degree hd)
      (triangleFree_of_bipartite (cbBenesBipart d) (cbBenes_bipartite hd)))
    hrETH

end TriangleFineGrained

end Papers.arxiv_2301_01696
