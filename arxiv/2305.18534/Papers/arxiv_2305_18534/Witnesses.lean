module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Chan, Simon C. Benjamin, "Actis: A
   Strictly Local Union-Find Decoder", arXiv:2305.18534, https://arxiv.org/abs/2305.18534, DOI:
   https://doi.org/10.22331/q-2023-11-14-1183. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18534.RuntimeScaling

/-!
# Non-Degenerate Intended-Domain Witnesses for Actis (ALUF & SLUF)

Concrete, unconditional, non-degenerate joint-hypothesis witnesses on the exact 2D and 3D surface
code lattices from Tim Chan and Simon C. Benjamin, *Actis: A Strictly Local Union-Find Decoder*
(`arXiv:2305.18534`, Figures 1 and 2):

## Main results

* `Papers.arxiv_2305_18534.witness_surfaceCode2D_5_nontrivial_decode`: nontrivial 2-edge error
  and 2-defect bulk syndrome on `surfaceCode2D 5` (`30` vertices, Fig. 1), witnessing both ALUF
  (`aluf_surfaceCode2D_decodes_correctly`) and SLUF (`sluf_surfaceCode2D_decodes_correctly`).
* `Papers.arxiv_2305_18534.witness_surfaceCode2D_5_leftover_cycle`: distinct correction `C ≠ E`
  on `surfaceCode2D 5` whose leftover `E ∆ C` is a nontrivial 4-cycle plaquette satisfying Lemma 1
  (`IsLeftoverDecomp`).
* `Papers.arxiv_2305_18534.witness_surfaceCode2D_5_cluster_activity`: simultaneous witnesses of
  an active odd-bulk cluster, an inactive even-bulk cluster, and an inactive boundary-touching
  odd-defect cluster on `surfaceCode2D 5` (Lemma 2 and Appendix B).
* `Papers.arxiv_2305_18534.witness_surfaceCode3D_3_3_spacetime_decode`: verification of
  Figure 2(a) parameters (`N = 36`, `span = 8`, IDs `0`, `17`, `18`, `19`) and nontrivial
  spacelike + timelike error decoding under ALUF and SLUF on `surfaceCode3D 3 3`.
* `Papers.arxiv_2305_18534.witness_doppler_effect_merging_2D`: genuine multi-step `Merging`
  wave on `surfaceCode2DLocal 3` (`span = 6`) arriving at `T = 8 > span + 1`, instantiating
  Proposition 1 (`doppler_effect_merging`) non-vacuously.
-/

public section

namespace Papers.arxiv_2305_18534

open scoped symmDiff

section Witness2D

/-- Helper: concrete syndrome computation for a single bulk-to-bulk edge. -/
private theorem syndrome_singleton_of_bulk {V : Type*} [Fintype V] [DecidableEq V]
    (dg : DecodingGraph V) {u v : V} (hu : u ∈ dg.bulk) (hv : v ∈ dg.bulk) :
    dg.syndrome {s(u, v)} = {u, v} := by
  rw [dg.syndrome_singleton]
  ext x
  simp only [Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · exact And.right
  · rintro (rfl | rfl)
    · exact ⟨hu, Or.inl rfl⟩
    · exact ⟨hv, Or.inr rfl⟩

/-- **Non-Degenerate 2D Surface Code Witness (`d = 5`, `30` vertices, Fig. 1)**:
on `surfaceCode2D 5`, the 2-edge bulk chain `E = {s((1,1),(1,2)), s((1,2),(1,3))}` produces the
2-defect syndrome `S = {(1,1), (1,3)}` (`S.card = 2`), and both ALUF and SLUF terminate with valid
corrections `C` satisfying `σ(C) = S` and Lemma 1 (`IsLeftoverDecomp`). -/
theorem witness_surfaceCode2D_5_nontrivial_decode :
    let v₁ : SurfaceVert2D 5 := (⟨1, by omega⟩, ⟨1, by omega⟩)
    let v₂ : SurfaceVert2D 5 := (⟨1, by omega⟩, ⟨2, by omega⟩)
    let v₃ : SurfaceVert2D 5 := (⟨1, by omega⟩, ⟨3, by omega⟩)
    let E : Finset (Sym2 (SurfaceVert2D 5)) := {s(v₁, v₂), s(v₂, v₃)}
    let L := surfaceCode2DLocal 5 (by omega)
    Fintype.card (SurfaceVert2D 5) = 30 ∧
    E.card = 2 ∧
    (surfaceCode2D 5).syndrome E = {v₁, v₃} ∧
    ((surfaceCode2D 5).syndrome E).card = 2 ∧
    (∃ t,
      let sEnd := (alufStep L.toIndexedDecodingGraph)^[t]
        (alufInit L.toIndexedDecodingGraph ((surfaceCode2D 5).syndrome E))
      sEnd.stage = .done ∧
      (∀ e ∈ sEnd.correction, e ∈ (surfaceCode2D 5).graph.edgeSet) ∧
      (surfaceCode2D 5).syndrome sEnd.correction = {v₁, v₃} ∧
      IsLeftoverDecomp (surfaceCode2D 5) (E ∆ sEnd.correction)) ∧
    (∃ t,
      let sEnd := (slufStep L)^[t] (slufInit L ((surfaceCode2D 5).syndrome E))
      sEnd.ctrlStage = .done ∧ (∀ v, sEnd.nodeStage v = .done) ∧
      (∀ e ∈ sEnd.data.correction, e ∈ (surfaceCode2D 5).graph.edgeSet) ∧
      (surfaceCode2D 5).syndrome sEnd.data.correction = {v₁, v₃} ∧
      IsLeftoverDecomp (surfaceCode2D 5) (E ∆ sEnd.data.correction)) := by
  intro v₁ v₂ v₃ E L
  have hv₁ : v₁ ∈ (surfaceCode2D 5).bulk := by simp [v₁]
  have hv₂ : v₂ ∈ (surfaceCode2D 5).bulk := by simp [v₂]
  have hv₃ : v₃ ∈ (surfaceCode2D 5).bulk := by simp [v₃]
  have h12 : (surfaceCode2D 5).graph.Adj v₁ v₂ := Or.inl ⟨rfl, Or.inl rfl⟩
  have h23 : (surfaceCode2D 5).graph.Adj v₂ v₃ := Or.inl ⟨rfl, Or.inl rfl⟩
  have hE_edges : ∀ e ∈ E, e ∈ (surfaceCode2D 5).graph.edgeSet := by
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact h12
    · exact h23
  have hne_e : s(v₁, v₂) ≠ s(v₂, v₃) := by decide
  have hne_13 : v₁ ≠ v₃ := by decide
  have hE_sd : E = ({s(v₁, v₂)} : Finset (Sym2 (SurfaceVert2D 5))) ∆ {s(v₂, v₃)} := by
    ext e
    simp only [E, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, hne_e⟩
      · exact Or.inr ⟨rfl, hne_e.symm⟩
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hsyn : (surfaceCode2D 5).syndrome E = {v₁, v₃} := by
    rw [hE_sd, (surfaceCode2D 5).syndrome_symmDiff,
      syndrome_singleton_of_bulk _ hv₁ hv₂, syndrome_singleton_of_bulk _ hv₂ hv₃]
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    have h12' : v₁ ≠ v₂ := by decide
    have h23' : v₂ ≠ v₃ := by decide
    constructor
    · rintro (⟨rfl | rfl, hn⟩ | ⟨rfl | rfl, hn⟩)
      · exact Or.inl rfl
      · exact absurd (Or.inl rfl) hn
      · exact absurd (Or.inr rfl) hn
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨Or.inl rfl, fun h ↦ h.elim h12' hne_13⟩
      · exact Or.inr ⟨Or.inr rfl, fun h ↦ h.elim (fun e ↦ hne_13 e.symm) (fun e ↦ h23' e.symm)⟩
  obtain ⟨tA, _, hA_done, hA_edges, hA_syn, hA_left⟩ :=
    aluf_surfaceCode2D_decodes_correctly (d := 5) (by omega) hE_edges
  obtain ⟨tS, _, hS_done, hS_nodes, hS_edges, hS_syn, hS_left⟩ :=
    sluf_surfaceCode2D_decodes_correctly (d := 5) (by omega) hE_edges
  refine ⟨by rw [card_surfaceVert2D], Finset.card_pair hne_e, hsyn,
    by rw [hsyn, Finset.card_pair hne_13], ?_, ?_⟩
  · refine ⟨tA, ?_, hA_edges, hA_syn.trans hsyn, hA_left⟩
    exact hA_done
  · refine ⟨tS, hS_done, hS_nodes, hS_edges, hS_syn.trans hsyn, hS_left⟩

/-- **Non-Degenerate Lemma 1 Plaquette Leftover Witness (`d = 5`)**:
on `surfaceCode2D 5`, the single-edge error `E = {s((1,1),(1,2))}` and distinct 3-edge detour
correction `C = {s((1,1),(2,1)), s((2,1),(2,2)), s((2,2),(1,2))}` share the same 2-defect
syndrome `{(1,1),(1,2)}`, satisfy `C ≠ E` and `(E ∆ C).card = 4`, and admit a Lemma 1
leftover decomposition `IsLeftoverDecomp (surfaceCode2D 5) (E ∆ C)`. -/
theorem witness_surfaceCode2D_5_leftover_cycle :
    let v₁₁ : SurfaceVert2D 5 := (⟨1, by omega⟩, ⟨1, by omega⟩)
    let v₁₂ : SurfaceVert2D 5 := (⟨1, by omega⟩, ⟨2, by omega⟩)
    let v₂₁ : SurfaceVert2D 5 := (⟨2, by omega⟩, ⟨1, by omega⟩)
    let v₂₂ : SurfaceVert2D 5 := (⟨2, by omega⟩, ⟨2, by omega⟩)
    let E : Finset (Sym2 (SurfaceVert2D 5)) := {s(v₁₁, v₁₂)}
    let C : Finset (Sym2 (SurfaceVert2D 5)) := {s(v₁₁, v₂₁), s(v₂₁, v₂₂), s(v₂₂, v₁₂)}
    C ≠ E ∧
    (E ∆ C).card = 4 ∧
    (surfaceCode2D 5).syndrome C = (surfaceCode2D 5).syndrome E ∧
    IsLeftoverDecomp (surfaceCode2D 5) (E ∆ C) := by
  intro v₁₁ v₁₂ v₂₁ v₂₂ E C
  have hv₁₁ : v₁₁ ∈ (surfaceCode2D 5).bulk := by simp [v₁₁]
  have hv₁₂ : v₁₂ ∈ (surfaceCode2D 5).bulk := by simp [v₁₂]
  have hv₂₁ : v₂₁ ∈ (surfaceCode2D 5).bulk := by simp [v₂₁]
  have hv₂₂ : v₂₂ ∈ (surfaceCode2D 5).bulk := by simp [v₂₂]
  have hE_edges : ∀ e ∈ E, e ∈ (surfaceCode2D 5).graph.edgeSet := by
    intro e he; simp only [E, Finset.mem_singleton] at he; subst he
    exact Or.inl ⟨rfl, Or.inl rfl⟩
  have hC_edges : ∀ e ∈ C, e ∈ (surfaceCode2D 5).graph.edgeSet := by
    intro e he
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr ⟨rfl, by simp [v₁₁], by simp [v₁₁], Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inr ⟨rfl, by simp [v₂₂], by simp [v₂₂], Or.inr rfl⟩
  have hsynE : (surfaceCode2D 5).syndrome E = {v₁₁, v₁₂} :=
    syndrome_singleton_of_bulk _ hv₁₁ hv₁₂
  have hC_sd : C = ({s(v₁₁, v₂₁)} : Finset (Sym2 (SurfaceVert2D 5))) ∆
      (({s(v₂₁, v₂₂)} : Finset (Sym2 (SurfaceVert2D 5))) ∆ {s(v₂₂, v₁₂)}) := by
    ext e
    simp only [C, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    have h1 : s(v₁₁, v₂₁) ≠ s(v₂₁, v₂₂) := by decide
    have h2 : s(v₁₁, v₂₁) ≠ s(v₂₂, v₁₂) := by decide
    have h3 : s(v₂₁, v₂₂) ≠ s(v₂₂, v₁₂) := by decide
    constructor
    · rintro (rfl | rfl | rfl)
      · left; exact ⟨rfl, fun h ↦ h.elim (fun e ↦ h1 e.1) (fun e ↦ h2 e.1)⟩
      · right; exact ⟨Or.inl ⟨rfl, h3⟩, h1.symm⟩
      · right; exact ⟨Or.inr ⟨rfl, h3.symm⟩, h2.symm⟩
    · rintro (⟨rfl, _⟩ | ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hsynC : (surfaceCode2D 5).syndrome C = {v₁₁, v₁₂} := by
    rw [hC_sd, (surfaceCode2D 5).syndrome_symmDiff, (surfaceCode2D 5).syndrome_symmDiff,
      syndrome_singleton_of_bulk _ hv₁₁ hv₂₁, syndrome_singleton_of_bulk _ hv₂₁ hv₂₂,
      syndrome_singleton_of_bulk _ hv₂₂ hv₁₂]
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    have h1 : v₁₁ ≠ v₂₁ := by decide
    have h2 : v₁₁ ≠ v₂₂ := by decide
    have h3 : v₁₁ ≠ v₁₂ := by decide
    have h4 : v₂₁ ≠ v₂₂ := by decide
    have h5 : v₂₁ ≠ v₁₂ := by decide
    have h6 : v₂₂ ≠ v₁₂ := by decide
    constructor
    · rintro (⟨rfl | rfl, hn⟩ | ⟨⟨rfl | rfl, hn1⟩ | ⟨rfl | rfl, hn1⟩, hn2⟩)
      · exact Or.inl rfl
      · exact absurd (Or.inl ⟨Or.inl rfl, fun h ↦ h.elim h4 h5⟩) hn
      · exact absurd (Or.inr rfl) hn2
      · exact absurd (Or.inl rfl) hn1
      · exact absurd (Or.inr rfl) hn1
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · left; refine ⟨Or.inl rfl, ?_⟩
        rintro (⟨h | h, _⟩ | ⟨h | h, _⟩)
        · exact h1 h
        · exact h2 h
        · exact h2 h
        · exact h3 h
      · right; refine ⟨Or.inr ⟨Or.inr rfl, fun h ↦ h.elim (fun e ↦ h5 e.symm) (fun e ↦ h6 e.symm)⟩,
          fun h ↦ h.elim (fun e ↦ h3 e.symm) (fun e ↦ h5 e.symm)⟩
  have hEC_card : (E ∆ C).card = 4 := by
    have hdisj : Disjoint E C := by
      rw [Finset.disjoint_left]
      intro e he hc
      simp only [E, C, Finset.mem_insert, Finset.mem_singleton] at he hc
      subst he
      rcases hc with h | h | h <;> exact absurd h (by decide)
    rw [hdisj.symmDiff_eq_sup, Finset.card_union_of_disjoint hdisj]
    have hE1 : E.card = 1 := Finset.card_singleton _
    have hC3 : C.card = 3 := by
      rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
    omega
  have hne_CE : C ≠ E := by
    intro hEq
    have hc1 : C.card = 3 := by
      rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
    have hc2 : E.card = 1 := Finset.card_singleton _
    rw [hEq] at hc1
    omega
  refine ⟨hne_CE, hEC_card, hsynC.trans hsynE.symm,
    surfaceCode2D_leftover_decomposition (by omega) hE_edges hC_edges (hsynC.trans hsynE.symm)⟩

/-- **Non-Degenerate Lemma 2 & Appendix B Cluster Activity Witness (`d = 5`)**:
on `surfaceCode2D 5` with syndrome `S = {(1,1), (1,3)}`:
1. The bulk 2-vertex cluster on `{(1,1), (1,2)}` (`1` defect, no boundary) is **active**.
2. The bulk 3-vertex cluster on `{(1,1), (1,2), (1,3)}` (`2` defects, no boundary) is **inactive**.
3. The boundary-touching 2-vertex cluster on `{(1,0), (1,1)}` (`1` defect, touches west boundary
   `(1,0)`) is **inactive**. -/
theorem witness_surfaceCode2D_5_cluster_activity :
    let v₀ : SurfaceVert2D 5 := (⟨1, by omega⟩, ⟨0, by omega⟩)
    let v₁ : SurfaceVert2D 5 := (⟨1, by omega⟩, ⟨1, by omega⟩)
    let v₂ : SurfaceVert2D 5 := (⟨1, by omega⟩, ⟨2, by omega⟩)
    let v₃ : SurfaceVert2D 5 := (⟨1, by omega⟩, ⟨3, by omega⟩)
    let S : Finset (SurfaceVert2D 5) := {v₁, v₃}
    let H₁ : (surfaceCode2D 5).graph.Subgraph := (⊤ : (surfaceCode2D 5).graph.Subgraph).induce
      ({v₁, v₂} : Set (SurfaceVert2D 5))
    let H₂ : (surfaceCode2D 5).graph.Subgraph := (⊤ : (surfaceCode2D 5).graph.Subgraph).induce
      ({v₁, v₂, v₃} : Set (SurfaceVert2D 5))
    let H₃ : (surfaceCode2D 5).graph.Subgraph := (⊤ : (surfaceCode2D 5).graph.Subgraph).induce
      ({v₀, v₁} : Set (SurfaceVert2D 5))
    ClusterActive (surfaceCode2D 5) S H₁ ∧
    ClusterInactive (surfaceCode2D 5) S H₂ ∧
    ClusterInactive (surfaceCode2D 5) S H₃ := by
  intro v₀ v₁ v₂ v₃ S H₁ H₂ H₃
  have hS : S ⊆ (surfaceCode2D 5).bulk := by
    intro v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [v₁, v₃]
  have hadj01 : (surfaceCode2D 5).graph.Adj v₀ v₁ := Or.inl ⟨rfl, Or.inl rfl⟩
  have hadj12 : (surfaceCode2D 5).graph.Adj v₁ v₂ := Or.inl ⟨rfl, Or.inl rfl⟩
  have hadj23 : (surfaceCode2D 5).graph.Adj v₂ v₃ := Or.inl ⟨rfl, Or.inl rfl⟩
  have hconn₁ : H₁.Connected :=
    ⟨{ nonempty := ⟨⟨v₁, Or.inl rfl⟩⟩
       preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
         have ha' : a = v₁ ∨ a = v₂ := ha
         have hb' : b = v₁ ∨ b = v₂ := hb
         have he12 : H₁.coe.Adj ⟨v₁, Or.inl rfl⟩ ⟨v₂, Or.inr rfl⟩ :=
           ⟨Or.inl rfl, Or.inr rfl, hadj12⟩
         rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
         · exact SimpleGraph.Reachable.refl _
         · exact he12.reachable
         · exact he12.reachable.symm
         · exact SimpleGraph.Reachable.refl _ }⟩
  have hconn₂ : H₂.Connected :=
    ⟨{ nonempty := ⟨⟨v₂, Or.inr (Or.inl rfl)⟩⟩
       preconnected := fun a b ↦ by
         have he12 : H₂.coe.Adj ⟨v₁, Or.inl rfl⟩ ⟨v₂, Or.inr (Or.inl rfl)⟩ :=
           ⟨Or.inl rfl, Or.inr (Or.inl rfl), hadj12⟩
         have he23 : H₂.coe.Adj ⟨v₂, Or.inr (Or.inl rfl)⟩ ⟨v₃, Or.inr (Or.inr rfl)⟩ :=
           ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hadj23⟩
         have hto2 : ∀ x : H₂.verts, H₂.coe.Reachable x ⟨v₂, Or.inr (Or.inl rfl)⟩ := by
           rintro ⟨x, hx⟩
           have hx' : x = v₁ ∨ x = v₂ ∨ x = v₃ := hx
           rcases hx' with rfl | rfl | rfl
           · exact he12.reachable
           · exact SimpleGraph.Reachable.refl _
           · exact he23.reachable.symm
         exact (hto2 a).trans (hto2 b).symm }⟩
  have hconn₃ : H₃.Connected :=
    ⟨{ nonempty := ⟨⟨v₀, Or.inl rfl⟩⟩
       preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
         have ha' : a = v₀ ∨ a = v₁ := ha
         have hb' : b = v₀ ∨ b = v₁ := hb
         have he01 : H₃.coe.Adj ⟨v₀, Or.inl rfl⟩ ⟨v₁, Or.inr rfl⟩ :=
           ⟨Or.inl rfl, Or.inr rfl, hadj01⟩
         rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
         · exact SimpleGraph.Reachable.refl _
         · exact he01.reachable
         · exact he01.reachable.symm
         · exact SimpleGraph.Reachable.refl _ }⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [cluster_active_iff _ hS hconn₁]
    refine ⟨?_, ?_⟩
    · have hinter : (S : Set (SurfaceVert2D 5)) ∩ H₁.verts = {v₁} := by
        ext x
        simp only [S, H₁, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, SimpleGraph.Subgraph.induce_verts, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, h | h⟩
          · rfl
          · rfl
          · exact absurd h (by decide : v₃ ≠ v₁)
          · exact absurd h (by decide : v₃ ≠ v₂)
        · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
      rw [hinter, Set.ncard_singleton]
      exact odd_one
    · rw [Set.disjoint_left]
      intro x hxb hxh
      simp only [Finset.mem_coe, mem_surfaceBoundary2D_iff] at hxb
      simp only [H₁, SimpleGraph.Subgraph.induce_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hxh
      rcases hxh with rfl | rfl <;> simp [v₁, v₂] at hxb
  · rw [cluster_inactive_iff _ hS hconn₂]
    left
    have hinter : (S : Set (SurfaceVert2D 5)) ∩ H₂.verts = {v₁, v₃} := by
      ext x
      simp only [S, H₂, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, SimpleGraph.Subgraph.induce_verts, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · exact And.left
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr rfl, Or.inr (Or.inr rfl)⟩
    rw [hinter, Set.ncard_pair (by decide : v₁ ≠ v₃)]
    exact even_two
  · rw [cluster_inactive_iff _ hS hconn₃]
    right
    refine ⟨v₀, ?_, Or.inl rfl⟩
    simp only [Finset.mem_coe, mem_surfaceBoundary2D_iff]
    exact Or.inl rfl

end Witness2D

section Witness3D

/-- **Non-Degenerate 3D Spacetime Surface Code Witness (`d = τ = 3`, `36` vertices, Fig. 2(a))**:
1. Verifies the Figure 2(a) parameters of `surfaceCode3DLocal 3 3`: `36` vertices, `span = 8`,
   `nodeId (0,0,3) = 0`, `nodeId (2,2,0) = 17` with `hop = 8`, and timelike edge
   `s((0,0,1), (1,0,1))` connecting nodes with IDs `18` and `19`.
2. For the 2-edge spacetime error `E` combining one spacelike edge `s((0,1,1),(0,1,2))` and one
   timelike measurement fault `s((0,1,2),(1,1,2))`, proves `σ(E) = {(0,1,1), (1,1,2)}` and
   instantiates both `aluf_surfaceCode3D_decodes_correctly` and
   `sluf_surfaceCode3D_decodes_correctly`. -/
theorem witness_surfaceCode3D_3_3_spacetime_decode :
    let L := surfaceCode3DLocal 3 3 (by omega) (by omega)
    let w₀ : SurfaceVert3D 3 3 := (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)
    let w₁ : SurfaceVert3D 3 3 := (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)
    let w₂ : SurfaceVert3D 3 3 := (⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)
    let E : Finset (Sym2 (SurfaceVert3D 3 3)) := {s(w₀, w₁), s(w₁, w₂)}
    Fintype.card (SurfaceVert3D 3 3) = 36 ∧
    L.span = 8 ∧
    L.nodeId (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨3, by omega⟩) = 0 ∧
    L.nodeId (⟨2, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩) = 17 ∧
    L.hop (⟨2, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩) = 8 ∧
    L.nodeId (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩) = 18 ∧
    L.nodeId (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩) = 19 ∧
    (surfaceCode3D 3 3).syndrome E = {w₀, w₂} ∧
    (∃ t,
      let sEnd := (alufStep L.toIndexedDecodingGraph)^[t]
        (alufInit L.toIndexedDecodingGraph ((surfaceCode3D 3 3).syndrome E))
      sEnd.stage = .done ∧
      (∀ e ∈ sEnd.correction, e ∈ (surfaceCode3D 3 3).graph.edgeSet) ∧
      (surfaceCode3D 3 3).syndrome sEnd.correction = {w₀, w₂} ∧
      IsLeftoverDecomp (surfaceCode3D 3 3) (E ∆ sEnd.correction)) ∧
    (∃ t,
      let sEnd := (slufStep L)^[t] (slufInit L ((surfaceCode3D 3 3).syndrome E))
      sEnd.ctrlStage = .done ∧ (∀ v, sEnd.nodeStage v = .done) ∧
      (∀ e ∈ sEnd.data.correction, e ∈ (surfaceCode3D 3 3).graph.edgeSet) ∧
      (surfaceCode3D 3 3).syndrome sEnd.data.correction = {w₀, w₂} ∧
      IsLeftoverDecomp (surfaceCode3D 3 3) (E ∆ sEnd.data.correction)) := by
  intro L w₀ w₁ w₂ E
  have hw₀ : w₀ ∈ (surfaceCode3D 3 3).bulk := by simp [w₀]
  have hw₁ : w₁ ∈ (surfaceCode3D 3 3).bulk := by simp [w₁]
  have hw₂ : w₂ ∈ (surfaceCode3D 3 3).bulk := by simp [w₂]
  have hE_edges : ∀ e ∈ E, e ∈ (surfaceCode3D 3 3).graph.edgeSet := by
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact Or.inr ⟨rfl, by simp [w₁], by simp [w₁], Or.inl rfl⟩
  have hne_e : s(w₀, w₁) ≠ s(w₁, w₂) := by decide
  have hE_sd : E = ({s(w₀, w₁)} : Finset (Sym2 (SurfaceVert3D 3 3))) ∆ {s(w₁, w₂)} := by
    ext e
    simp only [E, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, hne_e⟩
      · exact Or.inr ⟨rfl, hne_e.symm⟩
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hsyn : (surfaceCode3D 3 3).syndrome E = {w₀, w₂} := by
    rw [hE_sd, (surfaceCode3D 3 3).syndrome_symmDiff,
      syndrome_singleton_of_bulk _ hw₀ hw₁, syndrome_singleton_of_bulk _ hw₁ hw₂]
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    have h01 : w₀ ≠ w₁ := by decide
    have h02 : w₀ ≠ w₂ := by decide
    have h12 : w₁ ≠ w₂ := by decide
    constructor
    · rintro (⟨rfl | rfl, hn⟩ | ⟨rfl | rfl, hn⟩)
      · exact Or.inl rfl
      · exact absurd (Or.inl rfl) hn
      · exact absurd (Or.inr rfl) hn
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨Or.inl rfl, fun h ↦ h.elim h01 h02⟩
      · exact Or.inr ⟨Or.inr rfl, fun h ↦ h.elim (fun e ↦ h02 e.symm) (fun e ↦ h12 e.symm)⟩
  obtain ⟨tA, _, hA_done, hA_edges, hA_syn, hA_left⟩ :=
    aluf_surfaceCode3D_decodes_correctly (d := 3) (τ := 3) (by omega) (by omega) hE_edges
  obtain ⟨tS, _, hS_done, hS_nodes, hS_edges, hS_syn, hS_left⟩ :=
    sluf_surfaceCode3D_decodes_correctly (d := 3) (τ := 3) (by omega) (by omega) hE_edges
  refine ⟨by rw [card_surfaceVert3D], by simp [L],
    by rw [surfaceCode3DLocal_nodeId]; rfl,
    by rw [surfaceCode3DLocal_nodeId]; rfl,
    by simp [L],
    by rw [surfaceCode3DLocal_nodeId]; rfl,
    by rw [surfaceCode3DLocal_nodeId]; rfl,
    hsyn,
    ⟨tA, hA_done, hA_edges, hA_syn.trans hsyn, hA_left⟩,
    ⟨tS, hS_done, hS_nodes, hS_edges, hS_syn.trans hsyn, hS_left⟩⟩

end Witness3D

section WitnessDoppler

/-- **Non-Degenerate Proposition 1 (Doppler Effect) Witness on `surfaceCode2DLocal 3`**:
on `L := surfaceCode2DLocal 3` (`span = 6`, `W = span + 1 = 7`), a 3-edge fully grown row-1 path
`(1,0)--(1,1)--(1,2)--(1,3)` propagates lower-ID `cid = 1` away from the controller over `3`
timesteps, causing west boundary node `(1,0)` (`hop = 5`) to emit a `busy` signal at `t = 3` that
reaches the controller at `T = 8 > span + 1`. Proposition 1 (`doppler_effect_merging`) fires
non-vacuously at `T = 8`, exhibiting a prior arrival `T' < 8` with `8 - T' ≤ 2`. -/
theorem witness_doppler_effect_merging_2D :
    let L := surfaceCode2DLocal 3 (by omega)
    let idg := L.toIndexedDecodingGraph
    let bW : SurfaceVert2D 3 := (⟨1, by omega⟩, ⟨0, by omega⟩)
    let u₁ : SurfaceVert2D 3 := (⟨1, by omega⟩, ⟨1, by omega⟩)
    let u₂ : SurfaceVert2D 3 := (⟨1, by omega⟩, ⟨2, by omega⟩)
    let bE : SurfaceVert2D 3 := (⟨1, by omega⟩, ⟨3, by omega⟩)
    let sInit : ALUFState (SurfaceVert2D 3) :=
      { alufInit idg ∅ with active := fun v ↦ decide (v = bW ∨ v = u₁ ∨ v = u₂ ∨ v = bE) }
    let s₀ : ALUFState (SurfaceVert2D 3) := stepGrowing sInit
    let busyAt : ℕ → SurfaceVert2D 3 → Bool := fun t v ↦
      match t with
      | 0 => false
      | k + 1 => (stepMerging idg ((stepMerging idg)^[k] s₀)).busy v
    PointerValid idg s₀.support s₀.cid s₀.pointer ∧
    L.span + 1 < 8 ∧
    controllerSeesBusy L busyAt 8 ∧
    ∃ T' : ℕ, 1 ≤ T' ∧ T' < 8 ∧ 8 - T' ≤ 2 ∧ controllerSeesBusy L busyAt T' := by
  intro L idg bW u₁ u₂ bE sInit s₀ busyAt
  have hptr_init : PointerValid idg sInit.support sInit.cid sInit.pointer :=
    pointerValid_alufInit idg ∅
  have hptr : PointerValid idg s₀.support s₀.cid s₀.pointer :=
    pointerValid_stepGrowing hptr_init
  have hdg : L.toDecodingGraph = surfaceCode2D 3 := surfaceCode2DLocal_toDecodingGraph 3 (by omega)
  have hgraph : idg.graph = (surfaceCode2D 3).graph := congrArg DecodingGraph.graph hdg
  have hadj_W1 : idg.graph.Adj bW u₁ := by rw [hgraph]; exact Or.inl ⟨rfl, Or.inl rfl⟩
  have hadj_12 : idg.graph.Adj u₁ u₂ := by rw [hgraph]; exact Or.inl ⟨rfl, Or.inl rfl⟩
  have hadj_2E : idg.graph.Adj u₂ bE := by rw [hgraph]; exact Or.inl ⟨rfl, Or.inl rfl⟩
  have hsup_full : ∀ x y : SurfaceVert2D 3,
      s₀.support s(x, y) = .full ↔
        (x = bW ∨ x = u₁ ∨ x = u₂ ∨ x = bE) ∧ (y = bW ∨ y = u₁ ∨ y = u₂ ∨ y = bE) := by
    intro x y
    dsimp only [s₀]
    rw [stepGrowing_support_mk]
    have h0 : sInit.support s(x, y) = .zero := alufInit_support idg ∅ s(x, y)
    rw [h0]
    dsimp only [sInit]
    cases hx : decide (x = bW ∨ x = u₁ ∨ x = u₂ ∨ x = bE) <;>
    cases hy : decide (y = bW ∨ y = u₁ ∨ y = u₂ ∨ y = bE)
    · simp only [decide_eq_false_iff_not] at hx hy
      exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h.1 hx⟩
    · simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hx hy
      exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h.1 hx⟩
    · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hx hy
      exact ⟨(fun h ↦ by cases h), fun h ↦ absurd h.2 hy⟩
    · simp only [decide_eq_true_eq] at hx hy
      exact ⟨fun _ ↦ ⟨hx, hy⟩, fun _ ↦ rfl⟩
  have hacc_bW : ∀ x, x ∈ accessibles idg s₀.support bW ↔ x = u₁ := by
    intro x
    rw [mem_accessibles_iff, hsup_full]
    constructor
    · rintro ⟨hadj, _, hx⟩
      rw [hgraph] at hadj
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd hadj (by decide)
      · rfl
      · exact absurd hadj (by decide)
      · exact absurd hadj (by decide)
    · rintro rfl; exact ⟨hadj_W1, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  have hacc_u₁ : ∀ x, x ∈ accessibles idg s₀.support u₁ ↔ x = bW ∨ x = u₂ := by
    intro x
    rw [mem_accessibles_iff, hsup_full]
    constructor
    · rintro ⟨hadj, _, hx⟩
      rw [hgraph] at hadj
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hadj (by decide)
      · exact Or.inr rfl
      · exact absurd hadj (by decide)
    · rintro (rfl | rfl)
      · exact ⟨hadj_W1.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨hadj_12, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
  have hacc_u₂ : ∀ x, x ∈ accessibles idg s₀.support u₂ ↔ x = u₁ ∨ x = bE := by
    intro x
    rw [mem_accessibles_iff, hsup_full]
    constructor
    · rintro ⟨hadj, _, hx⟩
      rw [hgraph] at hadj
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd hadj (by decide)
      · exact Or.inl rfl
      · exact absurd hadj (by decide)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hadj_12.symm, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩
      · exact ⟨hadj_2E, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))⟩
  have hcid0 : ∀ v, s₀.cid v = L.nodeId v := fun v ↦ by
    dsimp only [s₀]; rw [stepGrowing_cid]; exact alufInit_cid idg ∅ v
  have hid_bW : s₀.cid bW = 4 := by rw [hcid0, surfaceCode2DLocal_nodeId]; rfl
  have hid_u₁ : s₀.cid u₁ = 8 := by rw [hcid0, surfaceCode2DLocal_nodeId]; rfl
  have hid_u₂ : s₀.cid u₂ = 9 := by rw [hcid0, surfaceCode2DLocal_nodeId]; rfl
  have hid_bE : s₀.cid bE = 1 := by rw [hcid0, surfaceCode2DLocal_nodeId]; rfl
  let s₁ := stepMerging idg s₀
  let s₂ := stepMerging idg s₁
  have hsup₁ : s₁.support = s₀.support := stepMerging_support idg s₀
  have hsup₂ : s₂.support = s₀.support := (stepMerging_support idg s₁).trans hsup₁
  -- Step 1: `s₁.cid u₂ = 1`, `s₁.cid u₁ = 4`, `s₁.cid bW = 4`.
  have hs₁_u₂ : s₁.cid u₂ = 1 := by
    rw [show s₁ = stepMerging idg s₀ from rfl, stepMerging_cid]
    cases hbl : bestLowerNeighbor idg s₀ u₂ with
    | none =>
      have hall := (bestLowerNeighbor_eq_none_iff idg s₀ u₂).mp hbl
      have hle := hall bE ((hacc_u₂ bE).mpr (Or.inr rfl))
      omega
    | some w =>
      obtain ⟨hw_acc, _, hw_min⟩ := bestLowerNeighbor_spec idg s₀ hbl
      have hw_le := hw_min bE ((hacc_u₂ bE).mpr (Or.inr rfl))
      rcases (hacc_u₂ w).mp hw_acc with rfl | rfl <;> omega
  have hs₁_u₁ : s₁.cid u₁ = 4 := by
    rw [show s₁ = stepMerging idg s₀ from rfl, stepMerging_cid]
    cases hbl : bestLowerNeighbor idg s₀ u₁ with
    | none =>
      have hall := (bestLowerNeighbor_eq_none_iff idg s₀ u₁).mp hbl
      have hle := hall bW ((hacc_u₁ bW).mpr (Or.inl rfl))
      omega
    | some w =>
      obtain ⟨hw_acc, _, hw_min⟩ := bestLowerNeighbor_spec idg s₀ hbl
      have hw_le := hw_min bW ((hacc_u₁ bW).mpr (Or.inl rfl))
      rcases (hacc_u₁ w).mp hw_acc with rfl | rfl <;> omega
  have hs₁_bW : s₁.cid bW = 4 := by
    rw [show s₁ = stepMerging idg s₀ from rfl, stepMerging_cid]
    have hnone : bestLowerNeighbor idg s₀ bW = none := by
      rw [bestLowerNeighbor_eq_none_iff]
      intro w hw; rcases (hacc_bW w).mp hw; omega
    rw [hnone]; exact hid_bW
  -- Step 2: `s₂.cid u₁ = 1`, `s₂.cid bW = 4`.
  have hs₂_u₁ : s₂.cid u₁ = 1 := by
    rw [show s₂ = stepMerging idg s₁ from rfl, stepMerging_cid]
    cases hbl : bestLowerNeighbor idg s₁ u₁ with
    | none =>
      have hall := (bestLowerNeighbor_eq_none_iff idg s₁ u₁).mp hbl
      have hle := hall u₂ (by rw [hsup₁]; exact (hacc_u₁ u₂).mpr (Or.inr rfl))
      omega
    | some w =>
      obtain ⟨hw_acc, _, hw_min⟩ := bestLowerNeighbor_spec idg s₁ hbl
      rw [hsup₁] at hw_acc
      have hw_le := hw_min u₂ (by rw [hsup₁]; exact (hacc_u₁ u₂).mpr (Or.inr rfl))
      rcases (hacc_u₁ w).mp hw_acc with rfl | rfl <;> omega
  have hs₂_bW : s₂.cid bW = 4 := by
    rw [show s₂ = stepMerging idg s₁ from rfl, stepMerging_cid]
    have hnone : bestLowerNeighbor idg s₁ bW = none := by
      rw [bestLowerNeighbor_eq_none_iff]
      intro w hw; rw [hsup₁] at hw; rcases (hacc_bW w).mp hw; omega
    rw [hnone]; exact hs₁_bW
  -- Step 3: `bW` is busy at `t = 3`, arriving at controller at `T = 3 + 5 = 8 > 7 = L.span + 1`!
  have hbusy3 : busyAt 3 bW = true := by
    change (stepMerging idg s₂).busy bW = true
    rw [stepMerging_busy, Bool.or_eq_true]
    right
    rw [Option.isSome_iff_ne_none]
    intro hnone
    have hall := (bestLowerNeighbor_eq_none_iff idg s₂ bW).mp hnone
    have hle := hall u₁ (by rw [hsup₂]; exact (hacc_bW u₁).mpr rfl)
    omega
  have hsee8 : controllerSeesBusy L busyAt 8 :=
    (controllerSeesBusy_iff L busyAt 8).mpr
      ⟨3, bW, by omega, hbusy3, by simp [L, bW]⟩
  have hgt : L.span + 1 < 8 := by simp [L]
  exact ⟨hptr, hgt, hsee8, doppler_effect_merging L hptr hgt hsee8⟩

end WitnessDoppler

end Papers.arxiv_2305_18534
