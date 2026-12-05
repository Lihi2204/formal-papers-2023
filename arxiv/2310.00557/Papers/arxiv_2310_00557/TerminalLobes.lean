module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00557.Defs
public import Papers.arxiv_2310_00557.InnerFacesEuler
public import Papers.arxiv_2310_00557.PeripheralLobes
public import Papers.arxiv_2310_00557.TriangularBlocks
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import Papers.arxiv_2310_00557.EdgeMaximal
import Papers.arxiv_2310_00557.FaceBoundary
import Papers.arxiv_2310_00557.InnerFaceCycle
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

/-!
# Terminal Triangular Blocks and Peripheral Lobe Equality

This module proves that the boundary edge `s(v i, v (cycNext i))` of a peripheral lobe
`innerFaceLobe hO f i` is an outerface edge of `G.induce (innerFaceLobe hO f i)`
(`isOuterFaceEdge_induce_innerFaceLobe`), and that in a `2`-connected finite outerplanar plane
graph `(G, ν, γ)` any terminal triangular block `B` containing `s(v i, v (cycNext i))` around a
`(4+)`-innerface `f` coincides with the full lobe
(`verts_eq_innerFaceLobe_of_isTerminalTriangularBlock`,
`isEdgeMaximalOuterplanar_induce_of_isTerminalTriangularBlock`) under standard Lean axioms.

## Source correspondence

- `outerplanarck.tex`, lines 178–202 and 225–240.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_00557

open Complex Function Set SimpleGraph Topology
open scoped unitInterval

/-! ### 1. Outerface edge preservation on peripheral lobes -/

section OuterFaceEdgeOnLobe

variable {V : Type*}

/-- Every boundary edge `s(innerFaceCycleVert hO f i, innerFaceCycleVert hO f (cycNext i))` of
an innerface `f` is an outerface edge of the induced peripheral lobe subgraph
`G.induce (innerFaceLobe hO f i)`. -/
theorem isOuterFaceEdge_induce_innerFaceLobe [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (f : InnerFace G ν γ) (i : Fin (faceSize f)) :
    IsOuterFaceEdge (G.induce (innerFaceLobe hO f i)) (ν ∘ Subtype.val)
      (fun _ _ hadj ↦ γ hadj)
      s(⟨innerFaceCycleVert hO f i, (innerFaceLobe_spec hO f).2.2.2.2.2.1 i |>.1⟩,
        ⟨innerFaceCycleVert hO f (cycNext i), (innerFaceLobe_spec hO f).2.2.2.2.2.1 i |>.2⟩) := by
  classical
  set L := innerFaceLobe hO f i; set v := innerFaceCycleVert hO f
  let Gᵢ := G.induce L; let νᵢ : L → ℂ := ν ∘ Subtype.val
  let γᵢ : ∀ ⦃u w : L⦄, Gᵢ.Adj u w → _root_.Path (νᵢ u) (νᵢ w) := fun _ _ h ↦ γ h
  have hℓ3 : 3 ≤ faceSize f := three_le_faceSize hO f
  have hD := hO.isPlanarDrawing; have hDᵢ := (hO.induce L).isPlanarDrawing
  obtain ⟨hv_inj, hv_adj, hv_edges, _, _, h_ends, h_inter_range, _⟩ := innerFaceLobe_spec hO f
  let a : L := ⟨v i, (h_ends i).1⟩; let b : L := ⟨v (cycNext i), (h_ends i).2⟩
  have hab : Gᵢ.Adj a b := hv_adj i
  let m : Fin (faceSize f) := cycNext (cycNext i)
  have hvm_not_L : v m ∉ L := fun hL ↦ by
    have hm : v m ∈ L ∩ Set.range v := ⟨hL, mem_range_self m⟩
    rw [h_inter_range i, mem_insert_iff, mem_singleton_iff] at hm
    exact hm.elim (fun h ↦ cycNext_cycNext_ne_self hℓ3 i (hv_inj h))
      (fun h ↦ cycNext_ne_self (by omega) (cycNext i) (hv_inj h))
  have hvm_not_Dᵢ : ν (v m) ∉ planarDrawingSet Gᵢ νᵢ γᵢ := by
    rw [mem_planarDrawingSet_iff]; rintro (⟨u, hu⟩ | ⟨u, w, huw, hzg⟩)
    · exact hvm_not_L (hD.injective_vertex hu ▸ u.2)
    · exact hD.vertex_notMem_range huw (fun h ↦ hvm_not_L (by rw [h]; exact u.2))
        (fun h ↦ hvm_not_L (by rw [h]; exact w.2)) hzg
  have hopen_outᵢ : IsOpen (outerFace Gᵢ νᵢ γᵢ) :=
    faceSet_outerFaceComponent Gᵢ νᵢ γᵢ ▸ isOpen_faceSet isCompact_planarDrawingSet.isClosed _
  have hvm_outᵢ : ν (v m) ∈ outerFace Gᵢ νᵢ γᵢ := by_contra fun hnot ↦ by
    have hfr : ν (v m) ∈ frontier (outerFace Gᵢ νᵢ γᵢ) := by
      rw [frontier, hopen_outᵢ.interior_eq]
      exact ⟨closure_mono (outerFace_subset_comap_copy (Copy.induce G L))
        (hO.vertex_mem_closure_outerFace (v m)), hnot⟩
    rw [← faceSet_outerFaceComponent Gᵢ νᵢ γᵢ] at hfr
    exact hvm_not_Dᵢ (frontier_faceSet_subset isCompact_planarDrawingSet.isClosed _ hfr)
  obtain ⟨_, c, C, hc, hC_simp, hC_eq, _, _, hedges, _, _, hfr_f⟩ :=
    exists_bounding_cycle_of_innerFace hO f
  have hce := (walk_cycle_to_simpleCycle_list hc).2.2.2; rw [← hC_eq] at hce
  have hvm_C : v m ∈ C := (ChenYuPlanar.mem_of_mem_cycleEdgeSet
    (by rw [hce, ← hedges, hv_edges]; exact mem_range_self m)).1
  obtain ⟨z₀, hz₀_out, hz₀_in⟩ := _root_.mem_closure_iff.mp
    (frontier_subset_closure (hfr_f ▸ hC_simp.vertex_mem_cycleCurve hvm_C))
    (outerFace Gᵢ νᵢ γᵢ) hopen_outᵢ hvm_outᵢ
  have hDᵢ_sub : planarDrawingSet Gᵢ νᵢ γᵢ ⊆ planarDrawingSet G ν γ := fun _ hz ↦ by
    rw [mem_planarDrawingSet_iff] at hz ⊢
    exact hz.imp (fun ⟨u, hu⟩ ↦ ⟨u.1, hu⟩) fun ⟨u, w, huw, hzg⟩ ↦ ⟨u.1, w.1, huw, hzg⟩
  have hf_sub_outᵢ : innerFaceSet f ⊆ outerFace Gᵢ νᵢ γᵢ := by
    obtain ⟨xf, _, _, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f.1
    obtain ⟨xo, _, _, hoeq⟩ :=
      exists_faceSet_eq_connectedComponentIn (outerFaceComponent Gᵢ νᵢ γᵢ)
    rw [faceSet_outerFaceComponent] at hoeq; rw [hoeq] at hz₀_out
    rw [hoeq, connectedComponentIn_eq hz₀_out]
    exact (by rw [innerFaceSet_def, hfeq]; exact isPreconnected_connectedComponentIn :
      IsPreconnected (innerFaceSet f)).subset_connectedComponentIn hz₀_in fun _ hz hD ↦
      (disjoint_innerFaceSet_planarDrawingSet f).notMem_of_mem_left hz (hDᵢ_sub hD)
  obtain ⟨_, z, hz_int, hz_fr⟩ :=
    mem_innerFaceEdges_iff.mp (hv_edges ▸ mem_range_self i : s(v i, v (cycNext i)) ∈ _)
  rw [hD.edgeInterior_mk (hv_adj i)] at hz_int; rw [isOuterFaceEdge_iff]
  refine ⟨hab, z, ?_, closure_mono hf_sub_outᵢ hz_fr.1,
    notMem_interior_outerFace_of_mem_planarDrawingSet
      (mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, image_subset_range _ _ hz_int⟩))⟩
  rw [hDᵢ.edgeInterior_mk hab]; exact hz_int

end OuterFaceEdgeOnLobe

/-! ### 2. Terminal triangular block lobe equality -/

section TerminalTriangularBlockEquality

variable {V : Type*}

private lemma connected_of_forall_reachable {G : SimpleGraph V} {S : Set V} {x₀ : V}
    (hx₀ : x₀ ∈ S) (h : ∀ y : S, (G.induce S).Reachable ⟨x₀, hx₀⟩ y) :
    (G.induce S).Connected :=
  let _ : Nonempty S := ⟨⟨x₀, hx₀⟩⟩; ⟨fun u w ↦ (h u).symm.trans (h w)⟩

private lemma not_nonconsecutive_neighbors_on_cycle {G : SimpleGraph V} (hG : G.IsOuterplanar)
    {C : List V} (hC : ChenYuPlanar.IsSimpleCycle G C) {K : Set V}
    (hK_sub : K ⊆ {x | x ∈ C}ᶜ) (hK_conn : (G.induce K).Connected)
    {a b : V} (haC : a ∈ C) (hbC : b ∈ C) (hab : a ≠ b)
    (ha : ∃ u ∈ K, G.Adj u a) (hb : ∃ u ∈ K, G.Adj u b) :
    s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C := by
  obtain ⟨ia, hia, ha_eq⟩ := List.mem_iff_getElem.mp haC
  let C' := C.rotate ia
  have hC' : ChenYuPlanar.IsSimpleCycle G C' := hC.rotate ia
  have hlen : C'.length = C.length := List.length_rotate C ia
  have hℓ : 3 ≤ C'.length := hC'.2.1
  have h0 : C'[0]'(by omega) = a := by
    simpa [C', List.getElem_rotate, Nat.mod_eq_of_lt hia] using ha_eq
  obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp (List.mem_rotate.mpr hbC)
  change r < C'.length at hr; change C'[r]'hr = b at hr_eq
  have hr_ne0 : r ≠ 0 := fun h ↦ hab (h0.symm.trans (by subst h; exact hr_eq))
  by_cases hconsec : r = 1 ∨ r = C'.length - 1
  · rcases hconsec with rfl | rfl
    · refine ⟨ia, hia, ?_⟩
      rw [← ha_eq, ← hr_eq, List.getElem_rotate]
      simp [Nat.add_comm]
    · have hlen_pos : 0 < C.length := by omega
      let j := (C.length - 1 + ia) % C.length
      refine ⟨j, Nat.mod_lt _ hlen_pos, ?_⟩
      have hj1 : (j + 1) % C.length = ia := by
        dsimp [j]; rw [Nat.mod_add_mod, show C.length - 1 + ia + 1 = ia + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hia]
      rw [Sym2.eq_swap, ← hr_eq, ← ha_eq, Sym2.eq_iff]; left
      refine ⟨?_, by simp [j, hj1]⟩
      dsimp only [C']; rw [List.getElem_rotate]; simp [j]
  · push Not at hconsec
    have hr2 : 2 ≤ r := by omega
    have hr_ub : r + 2 ≤ C'.length := by omega
    let arc (s t : ℕ) : Set V := {x | ∃ k, s ≤ k ∧ k ≤ t ∧ ∃ hk : k < C'.length, C'[k] = x}
    have harc_conn : ∀ s t, s ≤ t → t < C'.length → (G.induce (arc s t)).Connected := by
      intro s t hst ht
      refine connected_of_forall_reachable ⟨s, le_rfl, hst, by omega, rfl⟩
        fun ⟨_, k, hsk, hkt, _, rfl⟩ ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hsk; induction m with
      | zero => rfl
      | succ m ih =>
        have hstep : (G.induce (arc s t)).Adj
            ⟨C'[s + m]'(by omega), ⟨s + m, by omega, by omega, by omega, rfl⟩⟩
            ⟨C'[s + (m + 1)]'(by omega), ⟨s + (m + 1), by omega, hkt, by omega, rfl⟩⟩ := by
          change G.Adj (C'[s + m]'(by omega)) (C'[s + (m + 1)]'(by omega))
          convert hC'.2.2 (s + m) (by omega); exact (Nat.mod_eq_of_lt (by omega)).symm
        exact (ih (by omega) (by omega) (by omega)).trans hstep.reachable
    have hdisj_arc : ∀ {s₁ t₁ s₂ t₂}, t₁ < s₂ → Disjoint (arc s₁ t₁) (arc s₂ t₂) :=
      fun hlt ↦ Set.disjoint_left.mpr fun _ ⟨k₁, _, h1, hk1, e1⟩ ⟨k₂, h2, _, hk2, e2⟩ ↦ by
        have := (List.Nodup.getElem_inj_iff hC'.1).mp (e1.trans e2.symm); omega
    have hdisj_sing : ∀ {k₀ s t} (hk₀ : k₀ < C'.length), (k₀ < s ∨ t < k₀) →
        Disjoint ({C'[k₀]} : Set V) (arc s t) := fun hk₀ hnot ↦
      Set.disjoint_singleton_left.mpr fun ⟨k, h1, h2, hk, e⟩ ↦ by
        have := (List.Nodup.getElem_inj_iff hC'.1).mp e; omega
    have hdisj_K : ∀ s t, Disjoint (arc s t) K := fun s t ↦
      Set.disjoint_left.mpr fun _ ⟨k, _, _, hk, e⟩ hxK ↦
        hK_sub hxK (List.mem_rotate.mp (e ▸ List.getElem_mem hk))
    let M : Fin 2 ⊕ Fin 3 → Set V
      | .inl 0 => {a} | .inl 1 => {b}
      | .inr 0 => arc 1 (r - 1) | .inr 1 => arc (r + 1) (C'.length - 1) | .inr 2 => K
    have hsing_conn : ∀ x : V, (G.induce ({x} : Set V)).Connected := fun x ↦
      connected_of_forall_reachable (x₀ := x) rfl fun ⟨_, hy⟩ ↦ by subst hy; rfl
    have hmodel : IsMinorModel (completeBipartiteGraph (Fin 2) (Fin 3)) G M := by
      rw [isMinorModel_iff]; refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (p | q)
        · fin_cases p <;> exact ⟨_, rfl⟩
        · fin_cases q
          · exact ⟨_, 1, le_rfl, by omega, by omega, rfl⟩
          · exact ⟨_, r + 1, le_rfl, by omega, by omega, rfl⟩
          · exact hK_conn.nonempty.elim fun ⟨x, hx⟩ ↦ ⟨x, hx⟩
      · rintro (p | q)
        · fin_cases p <;> exact hsing_conn _
        · fin_cases q <;> first | exact harc_conn _ _ (by omega) (by omega) | exact hK_conn
      · rintro (p | q) (p' | q') h
        · fin_cases p <;> fin_cases p' <;> dsimp [M] <;> first
            | exact (h rfl).elim | exact disjoint_singleton.mpr hab
            | exact disjoint_singleton.mpr hab.symm
        · fin_cases p <;> fin_cases q' <;> dsimp [M] <;> first
            | exact h0 ▸ hdisj_sing (k₀ := 0) (by omega) (by omega)
            | exact hr_eq ▸ hdisj_sing (k₀ := r) hr (by omega)
            | exact Set.disjoint_singleton_left.mpr fun hx ↦ hK_sub hx haC
            | exact Set.disjoint_singleton_left.mpr fun hx ↦ hK_sub hx hbC
        · fin_cases p' <;> fin_cases q <;> dsimp [M] <;> first
            | exact (h0 ▸ hdisj_sing (k₀ := 0) (by omega) (by omega)).symm
            | exact (hr_eq ▸ hdisj_sing (k₀ := r) hr (by omega)).symm
            | exact (Set.disjoint_singleton_left.mpr fun hx ↦ hK_sub hx haC).symm
            | exact (Set.disjoint_singleton_left.mpr fun hx ↦ hK_sub hx hbC).symm
        · fin_cases q <;> fin_cases q' <;> dsimp [M] <;> first
            | exact (h rfl).elim | exact hdisj_K _ _ | exact (hdisj_K _ _).symm
            | exact hdisj_arc (by omega) | exact (hdisj_arc (by omega)).symm
      · have hadj_pair : ∀ (p : Fin 2) (q : Fin 3),
            ∃ x ∈ M (.inl p), ∃ y ∈ M (.inr q), G.Adj x y := fun p q ↦ by
          fin_cases p <;> fin_cases q
          · exact ⟨a, rfl, _, ⟨1, le_rfl, by omega, by omega, rfl⟩, by
              rw [← h0]; convert hC'.2.2 0 (by omega); exact (Nat.mod_eq_of_lt (by omega)).symm⟩
          · exact ⟨a, rfl, _, ⟨C'.length - 1, by omega, le_rfl, by omega, rfl⟩, by
              rw [← h0]; convert (hC'.2.2 (C'.length - 1) (by omega)).symm
              rw [show C'.length - 1 + 1 = C'.length by omega, Nat.mod_self]⟩
          · obtain ⟨u, hu, huadj⟩ := ha; exact ⟨a, rfl, u, hu, huadj.symm⟩
          · exact ⟨b, rfl, _, ⟨r - 1, by omega, le_rfl, by omega, rfl⟩, by
              rw [← hr_eq]; convert (hC'.2.2 (r - 1) (by omega)).symm
              rw [show r - 1 + 1 = r by omega, Nat.mod_eq_of_lt hr]⟩
          · exact ⟨b, rfl, _, ⟨r + 1, le_rfl, by omega, by omega, rfl⟩, by
              rw [← hr_eq]; convert hC'.2.2 r (by omega)
              exact (Nat.mod_eq_of_lt (by omega)).symm⟩
          · obtain ⟨u, hu, huadj⟩ := hb; exact ⟨b, rfl, u, hu, huadj.symm⟩
        rintro (p | q) (p' | q') h
        · simp [completeBipartiteGraph] at h
        · exact hadj_pair p q'
        · obtain ⟨x, hx, y, hy, hxy⟩ := hadj_pair p' q; exact ⟨y, hy, x, hx, hxy.symm⟩
        · simp [completeBipartiteGraph] at h
    exact (hG.not_isMinor_completeBipartiteGraph_fin2_fin3
      ((SimpleGraph.isMinor_iff _ _).mpr ⟨M, hmodel⟩)).elim

private lemma mem_support_map_induce_ne {G : SimpleGraph V} {S : Set V} {x₀ : V} :
    ∀ {u v : S} (p : (G.induce S).Walk u v), (∀ t ∈ p.support, t.1 ≠ x₀) → ∀ {z : V},
      z ∈ (p.map (Embedding.induce S).toHom).support → z ∈ S ∧ z ≠ x₀
  | _, _, .nil, hp, _, hz => by
    simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact ⟨Subtype.prop _, hp _ (Walk.start_mem_support _)⟩
  | _, _, .cons _ q, hp, _, hz => by
    simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (· ▸ ⟨Subtype.prop _, hp _ (Walk.start_mem_support _)⟩)
      (mem_support_map_induce_ne q fun t ht ↦ hp t (List.mem_cons_of_mem _ ht))

private lemma exists_component_two_neighbors [Finite V] {G : SimpleGraph V} {L Bv : Set V}
    (h2L : (G.induce L).IsVertexConnected 2) (hBv_sub : Bv ⊆ L) (hBv_2 : 2 ≤ Bv.ncard)
    {w : V} (hwL : w ∈ L) (hwBv : w ∉ Bv) :
    ∃ K : Set V, w ∈ K ∧ K ⊆ L \ Bv ∧ (G.induce K).Connected ∧
      ∃ a ∈ Bv, ∃ b ∈ Bv, a ≠ b ∧ (∃ u₁ ∈ K, G.Adj u₁ a) ∧ (∃ u₂ ∈ K, G.Adj u₂ b) := by
  classical
  let S : Set L := {x : L | x.1 ∈ Bv}
  let K₀ := ((G.induce L).induce Sᶜ).connectedComponentMk ⟨⟨w, hwL⟩, hwBv⟩
  let K : Set V := {x : V | ∃ (hx : x ∈ L) (hxBv : x ∉ Bv),
    ((G.induce L).induce Sᶜ).connectedComponentMk ⟨⟨x, hx⟩, hxBv⟩ = K₀}
  have hwK : w ∈ K := ⟨hwL, hwBv, rfl⟩
  have hK_sub : K ⊆ L \ Bv := fun _ ⟨hxL, hxBv, _⟩ ↦ ⟨hxL, hxBv⟩
  have hK_conn : (G.induce K).Connected := connected_of_forall_reachable hwK fun ⟨x, hx⟩ ↦ by
    obtain ⟨r⟩ := ConnectedComponent.eq.mp hx.2.2.symm
    have hwalk : ∀ {p q : ↥Sᶜ} (r : ((G.induce L).induce Sᶜ).Walk p q)
        (hp : p.1.1 ∈ K) (hq : q.1.1 ∈ K), (G.induce K).Reachable ⟨_, hp⟩ ⟨_, hq⟩ := by
      intro p q r hp hq; induction r with
      | nil => rfl
      | @cons _ u₂ _ hadj _ ih =>
        have hu₂ : u₂.1.1 ∈ K :=
          ⟨u₂.1.2, u₂.2, (ConnectedComponent.eq.mpr hadj.symm.reachable).trans hp.2.2⟩
        exact (show (G.induce K).Adj ⟨_, hp⟩ ⟨_, hu₂⟩ from hadj).reachable.trans (ih hu₂ hq)
    exact hwalk r hwK hx
  refine ⟨K, hwK, hK_sub, hK_conn, ?_⟩
  let N : Set V := {a ∈ Bv | ∃ u ∈ K, G.Adj u a}
  by_contra hnot; push Not at hnot
  have hN_sub : N.Subsingleton := fun a ha b hb ↦ by_contra fun hab ↦
    let ⟨u₂, hu₂, hbu₂⟩ := hb.2; hnot a ha.1 b hb.1 hab ha.2 u₂ hu₂ hbu₂
  obtain ⟨x₀, hx₀Bv, hx₀⟩ : ∃ x₀ ∈ Bv, ∀ a ∈ N, a = x₀ := by
    rcases N.eq_empty_or_nonempty with hE | ⟨x₀, hx₀⟩
    · obtain ⟨x₀, hx₀⟩ := (Set.ncard_pos (Set.toFinite Bv)).mp (by omega)
      exact ⟨x₀, hx₀, fun a ha ↦ (hE ▸ ha).elim⟩
    · exact ⟨x₀, hx₀.1, fun a ha ↦ hN_sub ha hx₀⟩
  obtain ⟨y, hyBv, hy_ne⟩ : ∃ y ∈ Bv, y ≠ x₀ := by
    by_contra! hall
    have hle := Set.ncard_le_ncard (fun z hz ↦ mem_singleton_iff.mpr (hall z hz)) (Set.toFinite _)
    rw [Set.ncard_singleton] at hle; omega
  obtain ⟨_, hconnL, hcutL⟩ := isVertexConnected_two_iff.mp h2L
  obtain ⟨q, hq⟩ : ∃ q : G.Walk w y, ∀ z ∈ q.support, z ∈ L ∧ z ≠ x₀ := by
    by_cases hx₀L : x₀ ∈ L
    · obtain ⟨p, hp_not⟩ :=
        (hconnL ⟨w, hwL⟩ ⟨y, hBv_sub hyBv⟩).exists_walk_notMem_support_of_not_isCutVertex
          (hcutL ⟨x₀, hx₀L⟩) (fun h ↦ hwBv ((Subtype.mk.inj h) ▸ hx₀Bv))
          (fun h ↦ hy_ne (congrArg Subtype.val h))
      exact ⟨p.map (Embedding.induce L).toHom, fun z hz ↦ mem_support_map_induce_ne p
        (fun t ht hEq ↦ hp_not (by rwa [show (⟨x₀, hx₀L⟩ : L) = t from Subtype.ext hEq.symm])) hz⟩
    · obtain ⟨p⟩ := hconnL ⟨w, hwL⟩ ⟨y, hBv_sub hyBv⟩
      exact ⟨p.map (Embedding.induce L).toHom, fun z hz ↦
        mem_support_map_induce_ne p (fun t _ hEq ↦ hx₀L (by rw [← hEq]; exact t.2)) hz⟩
  have hstay : ∀ {a b : V} (r : G.Walk a b),
      (∀ z ∈ r.support, z ∈ L ∧ z ≠ x₀) → a ∈ K → b ∈ K := fun r ↦ by
    induction r with
    | nil => exact fun _ haK ↦ haK
    | @cons u z _ huz _ ih =>
      intro hr haK; have hz := hr z (List.mem_cons_of_mem _ (Walk.start_mem_support _))
      refine ih (fun t ht ↦ hr t (List.mem_cons_of_mem _ ht)) ?_
      by_cases hzBv : z ∈ Bv
      · exact (hz.2 (hx₀ z ⟨hzBv, u, haK, huz⟩)).elim
      · exact ⟨hz.1, hzBv, (ConnectedComponent.eq.mpr
          (show ((G.induce L).induce Sᶜ).Adj ⟨⟨u, haK.1⟩, haK.2.1⟩ ⟨⟨z, hz.1⟩, hzBv⟩ from
            huz).symm.reachable).trans haK.2.2⟩
  exact (hK_sub (hstay q hq hwK)).2 hyBv

private lemma exists_path_via_component {G : SimpleGraph V} {K Bv : Set V}
    (hdisj : Disjoint K Bv) (hK_conn : (G.induce K).Connected)
    {a b u₁ u₂ : V} (ha : a ∈ Bv) (hb : b ∈ Bv) (hab : a ≠ b)
    (hu₁ : u₁ ∈ K) (hau₁ : G.Adj u₁ a) (hu₂ : u₂ ∈ K) (hu₂b : G.Adj u₂ b) :
    ∃ P₂ : G.Walk a b, P₂.IsPath ∧ 2 ≤ P₂.length ∧ P₂.snd ∈ K ∧
      (∀ x ∈ P₂.support, x = a ∨ x = b ∨ x ∈ K) ∧ s(a, b) ∉ P₂.edges := by
  classical
  obtain ⟨p₀⟩ := hK_conn ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩; let q₀ := p₀.toPath
  let p₁ : G.Walk u₁ u₂ := q₀.1.map (Embedding.induce K).toHom
  have hp₁_K : ∀ x ∈ p₁.support, x ∈ K := fun x hx ↦ (mem_support_map_induce_ne (x₀ := a) q₀.1
    (fun t _ hEq ↦ Set.disjoint_left.mp hdisj t.2 (hEq ▸ ha)) hx).1
  have ha_not : a ∉ p₁.support := fun h ↦ Set.disjoint_left.mp hdisj (hp₁_K a h) ha
  have hb_not : b ∉ p₁.support := fun h ↦ Set.disjoint_left.mp hdisj (hp₁_K b h) hb
  let P₂ : G.Walk a b := Walk.cons hau₁.symm (p₁.concat hu₂b)
  have hP₂_supp : P₂.support = a :: (p₁.support ++ [b]) := by
    simp [P₂, Walk.support_cons, Walk.support_concat]
  have hP₂_path : P₂.IsPath := by
    rw [Walk.isPath_def, hP₂_supp, List.nodup_cons, List.mem_append, List.mem_singleton]
    refine ⟨not_or.mpr ⟨ha_not, hab⟩, List.nodup_append.mpr
      ⟨(q₀.2.map Subtype.val_injective).support_nodup, List.nodup_singleton b,
        fun x hx₁ y hx₂ hEq ↦ hb_not ((hEq.trans (List.mem_singleton.mp hx₂)) ▸ hx₁)⟩⟩
  have hP₂_K : ∀ x ∈ P₂.support, x = a ∨ x = b ∨ x ∈ K := fun x hx ↦ by
    rw [hP₂_supp, List.mem_cons, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | hx | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr (hp₁_K x hx));
      exact Or.inr (Or.inl rfl)]
  have hP₂_not_e : s(a, b) ∉ P₂.edges := fun h ↦ by
    simp only [P₂, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
      List.mem_append, List.mem_nil_iff, or_false] at h
    rcases h with hEq | hmem | hEq
    · exact (Sym2.eq_iff.mp hEq).elim (fun ⟨_, h1⟩ ↦ Set.disjoint_left.mp hdisj hu₁ (h1 ▸ hb))
        (fun ⟨_, h2⟩ ↦ hab h2.symm)
    · exact ha_not (p₁.fst_mem_support_of_mem_edges hmem)
    · exact (Sym2.eq_iff.mp hEq).elim (fun ⟨h1, _⟩ ↦ Set.disjoint_left.mp hdisj hu₂ (h1 ▸ ha))
        (fun ⟨h1, _⟩ ↦ hab h1)
  refine ⟨P₂, hP₂_path, by simp [P₂, Walk.length_cons, Walk.length_concat], ?_, hP₂_K, hP₂_not_e⟩
  simpa [P₂] using hu₁

private lemma edges_eq_of_isPath_mem_ends {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    {P : G.Walk a b} (hP : P.IsPath) (he : s(a, b) ∈ P.edges) : P.edges = [s(a, b)] := by
  cases P with
  | nil => exact (hab rfl).elim
  | @cons _ w _ _ q => cases q with
    | nil => simp
    | @cons _ _ _ hwz q' =>
      exfalso; have hnd := hP.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      have hnd2 := hnd.2; rw [Walk.support_cons, List.nodup_cons] at hnd2
      rcases List.mem_cons.mp he with hEq | he'
      · exact (Sym2.eq_iff.mp hEq).elim
          (fun ⟨_, h1⟩ ↦ hnd2.1 (h1 ▸ Walk.end_mem_support q')) (fun ⟨_, h2⟩ ↦ hab h2.symm)
      · exact hnd.1 ((Walk.cons hwz q').fst_mem_support_of_mem_edges he')

private lemma outer_arc_from_cycle {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) {a b : V} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b)
    (heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C) :
    ∃ P₁ : G.Walk a b, P₁.IsPath ∧ 2 ≤ P₁.length ∧ s(a, b) ∉ P₁.edges ∧
      (∀ x ∈ P₁.support, x ∈ C) ∧
      ∀ e, e ∈ ChenYuPlanar.cycleEdgeSet C ↔
        e ∈ P₁.edges ∨ e ∈ (Walk.cons (hC.adj_of_mem_cycleEdgeSet heC) .nil).edges := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, _, hcovV, hcovE, hdisjE⟩ := hC.split_at ha hb hab
  have hlen2 : ∀ {P : G.Walk a b}, s(a, b) ∉ P.edges → 2 ≤ P.length := fun {P} hnot ↦ by
    cases P with | nil => exact (hab rfl).elim | cons _ q =>
    cases q with | nil => exact (hnot (by simp)).elim | cons _ _ => simp
  rcases (hcovE s(a, b)).mp heC with he1 | he2
  · refine ⟨Q₂, hQ₂, hlen2 fun h ↦ hdisjE _ he1 h, fun h ↦ hdisjE _ he1 h,
      fun x hx ↦ (hcovV x).mpr (Or.inr hx), fun e ↦ ?_⟩
    rw [hcovE e, edges_eq_of_isPath_mem_ends hab hQ₁ he1]; simp [or_comm]
  · refine ⟨Q₁, hQ₁, hlen2 fun h ↦ hdisjE _ h he2, fun h ↦ hdisjE _ h he2,
      fun x hx ↦ (hcovV x).mpr (Or.inl hx), fun e ↦ ?_⟩
    rw [hcovE e, edges_eq_of_isPath_mem_ends hab hQ₂ he2]; simp

private lemma simpleCycle_map_subtype {G : SimpleGraph V} {B : G.Subgraph} {CB : List B.verts}
    (hCB : ChenYuPlanar.IsSimpleCycle B.coe CB) :
    ChenYuPlanar.IsSimpleCycle G (CB.map Subtype.val) := by
  refine ⟨hCB.1.map Subtype.val_injective, by simpa using hCB.2.1, fun i hi ↦ ?_⟩
  simp only [List.length_map] at hi ⊢; rw [List.getElem_map, List.getElem_map]
  exact B.coe_adj_sub _ _ (hCB.2.2 i hi)

private lemma vertex_notMem_jordanInside_of_subset_D {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) {J : Set ℂ} (hJC : TauCeti.IsJordanCurve J)
    (hJD : J ⊆ planarDrawingSet G ν γ) (u : V) : ν u ∉ TauCeti.jordanInside J := fun hu ↦ by
  obtain ⟨_, hz_in, hz_out⟩ := _root_.mem_closure_iff.mp (hO.vertex_mem_closure_outerFace u)
    (TauCeti.jordanInside J) hJC.isOpen_jordanInside hu
  exact mem_outerFace_iff.mp hz_out
    (TauCeti.filledHull_mono hJD (TauCeti.mem_jordanInside_iff.mp hz_in).1)

private lemma walkPath_snd_mem_image_Ioo {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {a b : V} (hab : a ≠ b) {P : G.Walk a b} (hP : P.IsPath) (h2 : 2 ≤ P.length) :
    ν P.snd ∈ walkPath γ P '' Ioo (0 : unitInterval) 1 := by
  refine (hD.mem_walkPath_image_Ioo_iff hP hab).mpr
    (Or.inl ⟨P.snd, Walk.getVert_mem_support P 1, fun h ↦ ?_, fun h ↦ ?_, rfl⟩)
  · have := hP.getVert_injOn (by simp [show 1 ≤ P.length by omega]) (by simp)
      (by simpa using h : P.getVert 1 = P.getVert 0); omega
  · have := hP.getVert_injOn (by simp [show 1 ≤ P.length by omega]) (by simp)
      (by simpa using h : P.getVert 1 = P.getVert P.length); omega

private lemma walkPath_range_subset_D {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {a b : V} (P : G.Walk a b) : range (walkPath γ P) ⊆ planarDrawingSet G ν γ := fun _ hz ↦ by
  rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD] at hz
  exact hz.elim (· ▸ mem_planarDrawingSet_iff.mpr (Or.inl ⟨a, rfl⟩))
    fun ⟨x, y, hxy, _, hzx⟩ ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨x, y, hxy, hzx⟩)

private lemma exists_innerFace_inside_cycle [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hO : IsOuterplanarDrawing G ν γ)
    {K : Set V} {a b : V} (hab_ne : a ≠ b) {C₁ : List V} (hC₁ : ChenYuPlanar.IsSimpleCycle G C₁)
    (heC₁ : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C₁) (hC₁_notK : ∀ x ∈ C₁, x ∉ K)
    {P₂ : G.Walk a b} (hP₂ : P₂.IsPath) (hlen₂ : 2 ≤ P₂.length)
    (hP₂_K : ∀ x ∈ P₂.support, x = a ∨ x = b ∨ x ∈ K) (hnotE₂ : s(a, b) ∉ P₂.edges) :
    let hab := hC₁.adj_of_mem_cycleEdgeSet heC₁
    ∃ (f' : InnerFace G ν γ) (C₂ : List V), ChenYuPlanar.IsSimpleCycle G C₂ ∧
      (∀ x, x ∈ C₂ ↔ x ∈ (Walk.cons hab .nil).support ∨ x ∈ P₂.support) ∧
      s(a, b) ∈ innerFaceEdges f' ∧
      innerFaceSet f' ⊆ TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C₂) ∧
      Disjoint (TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C₁)) (innerFaceSet f') := by
  classical
  have hD := hO.isPlanarDrawing; have hab : G.Adj a b := hC₁.adj_of_mem_cycleEdgeSet heC₁
  obtain ⟨P₁, hP₁, hlen₁, hnotE₁, hP₁_mem, hP₁_covE⟩ := outer_arc_from_cycle hC₁
    (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC₁).1
    (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC₁).2 hab_ne heC₁
  have hdisjV : ∀ x ∈ P₁.support, x ∈ P₂.support → x = a ∨ x = b := fun x hx1 hx2 ↦
    (hP₂_K x hx2).elim Or.inl
      (fun h ↦ h.elim Or.inr fun hxK ↦ (hC₁_notK x (hP₁_mem x hx1) hxK).elim)
  have hdisjE₁₂ : ∀ e ∈ P₁.edges, e ∉ P₂.edges := fun e he1 he2 ↦ by
    induction e using Sym2.ind with | _ x y =>
    have hne := (P₁.adj_of_mem_edges he1).ne
    rcases hdisjV x (P₁.fst_mem_support_of_mem_edges he1)
        (P₂.fst_mem_support_of_mem_edges he2) with rfl | rfl <;>
      rcases hdisjV y (P₁.snd_mem_support_of_mem_edges he1)
        (P₂.snd_mem_support_of_mem_edges he2) with rfl | rfl <;>
      first | exact hne rfl | exact hnotE₁ he1 | exact hnotE₁ (Sym2.eq_swap ▸ he1)
  let R : G.Walk a b := Walk.cons hab .nil
  have hR : R.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne])
  have hER₂ : ∀ e ∈ R.edges, e ∉ P₂.edges := fun _ heR he₂ ↦
    hnotE₂ ((by simpa [R] using heR : _ = s(a, b)) ▸ he₂)
  have htriad : TauCeti.IsThetaTriad (walkPath γ P₁) (γ hab) (walkPath γ P₂) := by
    have h := ChenYuPlanar.IsPlanarDrawing.isThetaTriad_of_paths hD hab.ne hP₁ hR hP₂
      (fun _ _ hx ↦ by simpa [R] using hx) (fun _ hx _ ↦ by simpa [R] using hx)
      hdisjV (fun _ he₁ heR ↦ hnotE₁ ((by simpa [R] using heR : _ = s(a, b)) ▸ he₁)) hER₂
      hdisjE₁₂
    rwa [walkPath_cons_nil] at h
  have hP₁_D := walkPath_range_subset_D hD P₁; have hP₂_D := walkPath_range_subset_D hD P₂
  have hab_D : range (γ hab) ⊆ planarDrawingSet G ν γ := fun _ h ↦
    mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, h⟩)
  have hcross : γ hab '' Ioo (0 : unitInterval) 1 ⊆
      TauCeti.filledHull (range (walkPath γ P₁) ∪ range (walkPath γ P₂)) \
        (range (walkPath γ P₁) ∪ range (walkPath γ P₂)) := by
    rcases htriad.crosscut_trichotomy with h1 | h2 | h3
    · exact h1
    · exact (vertex_notMem_jordanInside_of_subset_D hO htriad.isJordanCurve_union_left
        (union_subset hP₁_D hab_D) P₂.snd
        (TauCeti.jordanInside_def _ ▸ h2 (walkPath_snd_mem_image_Ioo hD hab.ne hP₂ hlen₂))).elim
    · rw [union_comm (range (γ hab)), ← TauCeti.jordanInside_def] at h3
      exact (vertex_notMem_jordanInside_of_subset_D hO htriad.symm₂₃.isJordanCurve_union_mid
        (union_subset hP₂_D hab_D) P₁.snd
        (h3 (walkPath_snd_mem_image_Ioo hD hab.ne hP₁ hlen₁))).elim
  have hdisj_in : Disjoint (TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C₁))
      (TauCeti.jordanInside (range (walkPath γ P₂) ∪ range (γ hab))) := by
    rw [ChenYuPlanar.cycleCurve_eq_range_union hD hab.ne hP₁_covE, walkPath_cons_nil,
      TauCeti.jordanInside_def, TauCeti.jordanInside_def]
    exact htriad.disjoint_inside_of_crosscut hcross
  obtain ⟨C₂, hC₂_simp, hC₂_covV, hC₂_covE⟩ := ChenYuPlanar.IsSimpleCycle.of_two_paths
    hab.ne hR hP₂ (fun _ hx _ ↦ by simpa [R] using hx) hER₂
  have hJ₂_eq : ChenYuPlanar.cycleCurve ν γ C₂ = range (walkPath γ P₂) ∪ range (γ hab) := by
    rw [ChenYuPlanar.cycleCurve_eq_range_union hD hab.ne hC₂_covE, walkPath_cons_nil, union_comm]
  have hnot_br : ¬ G.IsBridge s(a, b) := by
    rw [isBridge_iff]; intro hnot
    exact hnot ⟨P₂.toDeleteEdges {s(a, b)} fun _ he hm ↦ hnotE₂ (mem_singleton_iff.mp hm ▸ he)⟩
  obtain ⟨f₁, f₂, hne12, _, hiff⟩ := hD.cycle_edge_faces hab hnot_br
  obtain ⟨g_in, _, hg_in_sub, _, htwo⟩ := edge_on_cycleCurve_two_side_faces hD hC₂_simp hab
    ((hC₂_covE _).mpr (Or.inl (by simp [R])))
  have hg_in_eq : g_in = f₁ ∨ g_in = f₂ := by
    rcases htwo f₁ ((hiff f₁).mpr (Or.inl rfl)) with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr ((htwo f₂ ((hiff f₂).mpr (Or.inr rfl))).resolve_right (h1 ▸ hne12.symm)).symm
  have hg_ne_out : faceSet (planarDrawingSet G ν γ) g_in ≠ outerFace G ν γ := fun hEq ↦ by
    obtain ⟨y, hy⟩ := nonempty_faceSet (outerFaceComponent G ν γ)
    rw [faceSet_outerFaceComponent] at hy
    exact mem_outerFace_iff.mp hy (TauCeti.filledHull_mono (hJ₂_eq ▸ union_subset hP₂_D hab_D)
      (TauCeti.mem_jordanInside_iff.mp (hg_in_sub (hEq ▸ hy))).1)
  exact ⟨⟨g_in, hg_ne_out⟩, C₂, hC₂_simp, hC₂_covV, ⟨hab, (hiff g_in).mpr hg_in_eq⟩,
    hg_in_sub, hdisj_in.mono_right (hJ₂_eq ▸ hg_in_sub)⟩

private lemma third_vertex_of_triangle {G : SimpleGraph V} {C : List V}
    (hC : ChenYuPlanar.IsSimpleCycle G C) (hlen : C.length = 3)
    {a b : V} (heC : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C) :
    ∃ z ∈ C, z ≠ a ∧ z ≠ b ∧ G.Adj a z ∧ G.Adj b z := by
  obtain ⟨r, hr, ha_eq⟩ := List.mem_iff_getElem.mp (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).1
  let C' := C.rotate r; have hC' := hC.rotate r
  have hlen' : C'.length = 3 := List.length_rotate C r |>.trans hlen
  have h0 : C'[0]'(by rw [hlen']; omega) = a := by
    simpa [C', List.getElem_rotate, Nat.mod_eq_of_lt hr] using ha_eq
  obtain ⟨k, hk, hb_eq⟩ := List.mem_iff_getElem.mp
    (List.mem_rotate.mpr (ChenYuPlanar.mem_of_mem_cycleEdgeSet heC).2)
  have hadj : ∀ t : Fin 3, G.Adj (C'[t.1]'(by rw [hlen']; omega))
      (C'[(t.1 + 1) % 3]'(by rw [hlen']; omega)) := fun t ↦ by
    convert hC'.2.2 t.1 (by rw [hlen']; omega); simp [hlen]
  have hmem_C : ∀ t (ht : t < 3), C'[t]'(by rw [hlen']; omega) ∈ C := fun t ht ↦
    List.mem_rotate.mp (List.getElem_mem (by rw [hlen']; exact ht))
  rw [hlen'] at hk; interval_cases k
  · exact ((hC.adj_of_mem_cycleEdgeSet heC).ne (h0.symm.trans hb_eq)).elim
  · exact ⟨C'[2]'(by rw [hlen']; omega), hmem_C 2 (by omega), h0 ▸ (hadj 2).ne,
      hb_eq ▸ (hadj 1).ne.symm, h0 ▸ (hadj 2).symm, hb_eq ▸ hadj 1⟩
  · exact ⟨C'[1]'(by rw [hlen']; omega), hmem_C 1 (by omega), h0 ▸ (hadj 0).ne.symm,
      hb_eq ▸ (hadj 1).ne, h0 ▸ hadj 0, hb_eq ▸ (hadj 1).symm⟩

private lemma extend_triangular_block_contradiction [Finite V] {G : SimpleGraph V}
    (hO : G.IsOuterplanar) {B : G.Subgraph} (hB : IsTriangularBlock G B)
    {a b z : V} (ha : a ∈ B.verts) (hb : b ∈ B.verts) (hab : a ≠ b)
    (hz : z ∉ B.verts) (haz : G.Adj a z) (hbz : G.Adj b z) : False := by
  let B' : G.Subgraph :=
    { verts := insert z B.verts
      Adj := fun x y ↦ B.Adj x y ∨ (x = z ∧ (y = a ∨ y = b)) ∨ (y = z ∧ (x = a ∨ x = b))
      adj_sub := by rintro x y (h | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;>
        first | exact B.adj_sub h | exact haz.symm | exact hbz.symm | exact haz | exact hbz
      edge_vert := by rintro x y (h | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> first
        | exact Or.inr (B.edge_vert h) | exact Or.inl rfl | exact Or.inr ha | exact Or.inr hb
      symm := ⟨by
        rintro x y (h | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;>
          first | exact Or.inl h.symm | simp⟩ }
  have hE_eq : B'.edgeSet = insert s(a, z) (insert s(b, z) B.edgeSet) := by
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [Subgraph.mem_edgeSet, mem_insert_iff, Sym2.eq_iff, B']; constructor
    · rintro (h | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> first | exact Or.inr (Or.inr h) | simp
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h) <;>
        first | exact Or.inl h | simp
  have hnot_az : s(a, z) ∉ insert s(b, z) B.edgeSet := by
    rintro (hEq | hB_az)
    · exact (Sym2.eq_iff.mp hEq).elim (fun ⟨h1, _⟩ ↦ hab h1) fun ⟨h1, _⟩ ↦ hz (h1 ▸ ha)
    · exact hz (B.mem_verts_of_mem_edge hB_az (Sym2.mem_mk_right a z))
  have hnot_bz : s(b, z) ∉ B.edgeSet := fun h ↦
    hz (B.mem_verts_of_mem_edge h (Sym2.mem_mk_right b z))
  have hB'_V : B'.verts.ncard = B.verts.ncard + 1 := Set.ncard_insert_of_notMem hz
  have hB'_E : B'.edgeSet.ncard = B.edgeSet.ncard + 2 := by
    rw [hE_eq, Set.ncard_insert_of_notMem hnot_az, Set.ncard_insert_of_notMem hnot_bz]
  have hcoe_E : ∀ H : G.Subgraph, H.coe.edgeSet.ncard = H.edgeSet.ncard := fun H ↦ by
    rw [← H.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hB_E := (isEdgeMaximalOuterplanar_iff_ncard_edgeSet
    ((hO.induce B.verts).mono fun _ _ h ↦ B.coe_adj_sub _ _ h)
    (by rw [Nat.card_coe_set_eq]; exact hB.1)).mp hB.2.1
  have hB'_O : B'.coe.IsOuterplanar := (hO.induce B'.verts).mono fun _ _ h ↦ B'.coe_adj_sub _ _ h
  have hB'_2 : 2 ≤ Nat.card B'.verts := by rw [Nat.card_coe_set_eq, hB'_V]; have := hB.1; omega
  have hB'_max : IsEdgeMaximalOuterplanar B'.coe := by
    rw [isEdgeMaximalOuterplanar_iff_ncard_edgeSet hB'_O hB'_2,
      Nat.card_coe_set_eq, hcoe_E B', hB'_E, hB'_V]
    rw [Nat.card_coe_set_eq, hcoe_E B] at hB_E; omega
  exact (fun hEq : B' = B ↦ hz (hEq ▸ Or.inl rfl))
    (hB.2.2 B' ⟨fun _ hx ↦ Or.inr hx, fun _ _ h ↦ Or.inl h⟩ hB'_max)

/-- In a `2`-connected finite outerplanar plane drawing `(G, ν, γ)`, if a terminal triangular
block `B` contains a boundary edge `s(v i, v (cycNext i))` of a `(4+)`-innerface `f`, then
`B.verts` equals the entire peripheral lobe `innerFaceLobe hO f i`. -/
theorem verts_eq_innerFaceLobe_of_isTerminalTriangularBlock [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (h2 : G.IsVertexConnected 2)
    {f : InnerFace G ν γ} (hf : 4 ≤ faceSize f) {i : Fin (faceSize f)}
    {B : G.Subgraph} (hterm : IsTerminalTriangularBlock G ν γ B)
    (hmem : s(innerFaceCycleVert hO f i, innerFaceCycleVert hO f (cycNext i)) ∈ B.edgeSet) :
    B.verts = innerFaceLobe hO f i := by
  classical
  have hB := hterm.1; let L := innerFaceLobe hO f i; let v := innerFaceCycleVert hO f
  obtain ⟨hB_sub, hinter_eq⟩ := triangularBlock_inter_innerFaceEdges_eq hO hf hB hmem
  obtain ⟨_, hv_adj, hv_edges, _, _, _, h_inter_range, _⟩ := innerFaceLobe_spec hO f
  by_contra hne
  obtain ⟨w, hwL, hwBv⟩ := Set.not_subset.mp fun hsub ↦ hne (Subset.antisymm hB_sub hsub)
  have hL3 : 3 ≤ (innerFaceLobe hO f i).ncard := by
    have hlt := Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hB_sub, hne⟩) (Set.toFinite _)
    have := hB.1; omega
  obtain ⟨K, _, hK_sub, hK_conn, a, haBv, b, hbBv, hab_ne, ⟨u₁, hu₁, hau₁⟩, ⟨u₂, hu₂, hu₂b⟩⟩ :=
    exists_component_two_neighbors (isVertexConnected_two_induce_innerFaceLobe hO f h2 hL3)
      hB_sub hB.1 hwL hwBv
  obtain ⟨P₂, hP₂, hP₂_len, _, hP₂_K, hP₂_not_e⟩ := exists_path_via_component
    (Set.disjoint_left.mpr fun _ hx ↦ (hK_sub hx).2) hK_conn haBv hbBv hab_ne hu₁ hau₁ hu₂ hu₂b
  have hD := hO.isPlanarDrawing
  have hvi_B : v i ∈ B.verts := B.mem_verts_of_mem_edge hmem (Sym2.mem_mk_left _ _)
  have hvn_B : v (cycNext i) ∈ B.verts := B.mem_verts_of_mem_edge hmem (Sym2.mem_mk_right _ _)
  have hex_arc : ∃ (hab : G.Adj a b) (f' : InnerFace G ν γ) (C₂ : List V),
      ChenYuPlanar.IsSimpleCycle G C₂ ∧
      (∀ x, x ∈ C₂ ↔ x ∈ (Walk.cons hab .nil).support ∨ x ∈ P₂.support) ∧
      s(a, b) ∈ innerFaceEdges f' ∧
      innerFaceSet f' ⊆ TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ C₂) ∧ f' ≠ f := by
    by_cases he_eq : s(a, b) = s(v i, v (cycNext i))
    · obtain ⟨_, c, C_f, hc, hCf_simp, hCf_eq, _, _, hedges, _, hf_in, _⟩ :=
        exists_bounding_cycle_of_innerFace hO f
      have hce := (walk_cycle_to_simpleCycle_list hc).2.2.2; rw [← hCf_eq] at hce
      have he_Cf : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C_f := by
        rw [hce, ← hedges, he_eq, hv_edges]; exact mem_range_self i
      have hCf_notK : ∀ x ∈ C_f, x ∉ K := fun x hx hxK ↦ by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        obtain ⟨j, hj⟩ := hv_edges ▸ (by rw [hedges, ← hce]; exact ⟨k, hk, rfl⟩ :
          s(C_f[k], C_f[(k + 1) % C_f.length]'(Nat.mod_lt _ (by omega))) ∈ innerFaceEdges f)
        have hm : C_f[k] ∈ L ∩ Set.range v := ⟨(hK_sub hxK).1,
          (Sym2.eq_iff.mp hj).elim (fun h ↦ ⟨j, h.1⟩) fun h ↦ ⟨cycNext j, h.2⟩⟩
        rw [h_inter_range i, mem_insert_iff, mem_singleton_iff] at hm
        exact (hK_sub hxK).2 (hm.elim (· ▸ hvi_B) (· ▸ hvn_B))
      obtain ⟨f', C₂, hC₂_simp, hC₂_covV, he_f', hf'_in, hdisj_f'⟩ :=
        exists_innerFace_inside_cycle hO hab_ne hCf_simp he_Cf hCf_notK
          hP₂ hP₂_len hP₂_K hP₂_not_e
      refine ⟨hCf_simp.adj_of_mem_cycleEdgeSet he_Cf, f', C₂, hC₂_simp, hC₂_covV, he_f', hf'_in,
        fun hEq ↦ ?_⟩
      obtain ⟨z, hz⟩ := nonempty_innerFaceSet f'
      exact Set.disjoint_left.mp hdisj_f' (hf_in ▸ hEq ▸ hz) hz
    · have hB_ne2 : B.verts.ncard ≠ 2 := fun hB2 ↦ by
        have hpair : ({v i, v (cycNext i)} : Set V) = B.verts := Set.eq_of_subset_of_ncard_le
          (fun _ hz ↦ hz.elim (· ▸ hvi_B) (· ▸ hvn_B)) (by rw [Set.ncard_pair (hv_adj i).ne, hB2])
        have ha_p : a ∈ ({v i, v (cycNext i)} : Set V) := hpair ▸ haBv
        have hb_p : b ∈ ({v i, v (cycNext i)} : Set V) := hpair ▸ hbBv
        rw [mem_insert_iff, mem_singleton_iff] at ha_p hb_p
        rcases ha_p with rfl | rfl <;> rcases hb_p with rfl | rfl <;>
          first | exact hab_ne rfl | exact he_eq rfl | exact he_eq Sym2.eq_swap
      have h2B := ((isEdgeMaximalOuterplanar_iff_isVertexConnected_two_and_triangular
        (hO.subgraph B) (by rw [Nat.card_coe_set_eq]; have := hB.1; omega)).mp hB.2.1).1
      obtain ⟨CB, hOCB⟩ :=
        ChenYuPlanar.exists_isOuterCycleDrawing h2B (hO.subgraph B).isPlanarDrawing
      let C_B := CB.map Subtype.val; have hCB_simp := simpleCycle_map_subtype hOCB.cycle
      have hCB_mem : ∀ x, x ∈ C_B ↔ x ∈ B.verts := fun x ↦ by
        simp only [C_B, List.mem_map]
        exact ⟨fun ⟨t, _, ht⟩ ↦ ht ▸ t.2,
          fun hx ↦ ⟨⟨x, hx⟩, (hO.subgraph B).mem_outerCycle hOCB ⟨x, hx⟩, rfl⟩⟩
      have he_CB : s(a, b) ∈ ChenYuPlanar.cycleEdgeSet C_B :=
        not_nonconsecutive_neighbors_on_cycle hO.isOuterplanar hCB_simp
          (fun _ hxK ↦ (hCB_mem _).not.mpr (hK_sub hxK).2) hK_conn
          ((hCB_mem a).mpr haBv) ((hCB_mem b).mpr hbBv) hab_ne ⟨u₁, hu₁, hau₁⟩ ⟨u₂, hu₂, hu₂b⟩
      obtain ⟨f', C₂, hC₂_simp, hC₂_covV, he_f', hf'_in, _⟩ :=
        exists_innerFace_inside_cycle hO hab_ne hCB_simp he_CB
          (fun x hx hxK ↦ (hK_sub hxK).2 ((hCB_mem x).mp hx)) hP₂ hP₂_len hP₂_K hP₂_not_e
      have hab := hCB_simp.adj_of_mem_cycleEdgeSet he_CB
      refine ⟨hab, f', C₂, hC₂_simp, hC₂_covV, he_f', hf'_in, fun hEq ↦ ?_⟩
      have he_mem : s(a, b) ∈ innerFaceEdges f ∩ B.edgeSet :=
        ⟨hEq ▸ he_f', hB.2.1.subgraph_induced hO.isOuterplanar haBv hbBv hab⟩
      rw [hinter_eq, mem_singleton_iff] at he_mem; exact he_eq he_mem
  obtain ⟨hab, f', C₂, hC₂_simp, hC₂_covV, he_f', hf'_in, hf'_ne⟩ := hex_arc
  have hf'_3 : faceSize f' = 3 := by
    have he_B : s(a, b) ∈ B.edgeSet := hB.2.1.subgraph_induced hO.isOuterplanar haBv hbBv hab
    have hlt4 : ¬ (4 ≤ faceSize f') := fun hf'4 ↦ hf'_ne <| hterm.2
      ⟨hf'4, ⟨s(a, b), he_f', he_B⟩⟩
      ⟨hf, ⟨s(v i, v (cycNext i)), hv_edges ▸ mem_range_self i, hmem⟩⟩
    have := three_le_faceSize hO f'; omega
  obtain ⟨_, c', C', hc', hC'_simp, hC'_eq, hlen', _, hedges', _, _, hfr_f'⟩ :=
    exists_bounding_cycle_of_innerFace hO f'
  have hce' := (walk_cycle_to_simpleCycle_list hc').2.2.2; rw [← hC'_eq] at hce'
  obtain ⟨z, hzC', hza, hzb, haz, hbz⟩ := third_vertex_of_triangle hC'_simp
    (by rw [hC'_eq, (walk_cycle_to_simpleCycle_list hc').2.1, ← hlen', hf'_3])
    (by rw [hce', ← hedges']; exact he_f')
  have hJC₂ := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD hC₂_simp
  have hz_C₂ : z ∈ C₂ :=
    (ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff hD hC₂_simp).mp <| by_contra fun hnot ↦
      vertex_notMem_jordanInside_of_subset_D hO hJC₂ (fun x hx ↦ by
        obtain ⟨x₁, x₂, hx₁₂, _, hzx⟩ := ChenYuPlanar.mem_cycleCurve_iff.mp hx
        exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨x₁, x₂, hx₁₂, hzx⟩)) z
        (TauCeti.mem_jordanInside_iff.mpr ⟨by
          rw [← hJC₂.closure_jordanInside]
          exact closure_mono hf'_in
            (frontier_subset_closure (hfr_f' ▸ hC'_simp.vertex_mem_cycleCurve hzC')), hnot⟩)
  have hz_P₂ : z ∈ P₂.support := ((hC₂_covV z).mp hz_C₂).resolve_left fun hR ↦ by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hR
    exact hR.elim hza hzb
  exact extend_triangular_block_contradiction hO.isOuterplanar hB haBv hbBv hab_ne
    (hK_sub (((hP₂_K z hz_P₂).resolve_left hza).resolve_left hzb)).2 haz hbz

/-- Consequently, in a `2`-connected finite outerplanar plane drawing `(G, ν, γ)`, the induced
subgraph `G.induce (innerFaceLobe hO f i)` on any peripheral lobe containing a terminal triangular
block along `s(v i, v (cycNext i))` is edge-maximal outerplanar. -/
theorem isEdgeMaximalOuterplanar_induce_of_isTerminalTriangularBlock [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (h2 : G.IsVertexConnected 2)
    {f : InnerFace G ν γ} (hf : 4 ≤ faceSize f) {i : Fin (faceSize f)}
    {B : G.Subgraph} (hterm : IsTerminalTriangularBlock G ν γ B)
    (hmem : s(innerFaceCycleVert hO f i, innerFaceCycleVert hO f (cycNext i)) ∈ B.edgeSet) :
    IsEdgeMaximalOuterplanar (G.induce (innerFaceLobe hO f i)) := by
  have hEq := verts_eq_innerFaceLobe_of_isTerminalTriangularBlock hO h2 hf hterm hmem
  exact (Iso.isEdgeMaximalOuterplanar_iff
    { toFun := fun x ↦ ⟨x.1, hEq ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, hEq.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {x y} ↦
        ⟨fun h ↦ hterm.1.2.1.subgraph_induced hO.isOuterplanar x.2 y.2 h,
          fun h ↦ B.coe_adj_sub _ _ h⟩ : B.coe ≃g G.induce (innerFaceLobe hO f i)}).mp
    hterm.1.2.1

end TerminalTriangularBlockEquality

end Papers.arxiv_2310_00557
