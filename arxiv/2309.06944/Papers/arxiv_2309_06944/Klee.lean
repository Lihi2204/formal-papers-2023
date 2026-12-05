module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Kardoš, Edita Máčajová, Jean Paul
   Zerafa, "Three-Cuts are a Charm: Acyclicity in 3-Connected Cubic Graphs", arXiv:2309.06944,
   https://arxiv.org/abs/2309.06944, DOI: https://doi.org/10.1007/s00493-024-00126-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06944.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Klee-Graphs

Formalization of Section 2 (through the triangle characterization) of `arXiv:2309.06944`
(*Three-cuts are a charm: acyclicity in 3-connected cubic graphs*): vertex-to-triangle expansions,
Klee-graphs, cubicity, cyclic 3-edge-connectivity, Hamiltonicity, unique 3-edge-coloring, existence
of acyclic-quelling pairs of perfect matchings, hitting disjoint circuit collections, and triangle
structure and vertex-disjointness.

## Main declarations
- `expandVertex`, `expandVertexPerm`, `expandVertexIso`,
  `IsTriangleExpansion`, `IsKleeGraphFin`, `IsKleeGraph`,
  `IsCubic.exists_isTriangleExpansion_of_triangle`,
  `IsKleeGraph.isCubic`, `IsKleeGraph.isCyclicallyEdgeConnected_three`,
  `IsTriangleExpansion.isHamiltonian`, `IsKleeGraph.isHamiltonian`
- `IsThreeEdgePartition`, `IsKleeGraph.exists_isThreeEdgePartition`,
  `IsKleeGraph.unique_isThreeEdgePartition`,
  `IsKleeGraph.exists_two_perfectMatchingSets_acyclic`,
  `IsKleeGraph.exists_perfectMatchingSet_hitting`
- `cycle_of_three_adj`,
  `cycle_exists_three_vertices_of_length_three`,
  `cycle_ext_of_verts_eq_of_length_three`,
  `iso_ncard_triangles_eq`, `iso_pairwise_disjoint_triangles_iff`,
  `expandVertex_triangle_characterization`,
  `IsKleeGraph.two_le_card_triangles_and_disjoint`

## Source correspondence
In `Manuscript.tex`:
- Section 2: `expandVertex`,
  `IsTriangleExpansion`, `IsKleeGraphFin`, `IsKleeGraph`.
- Section 2 (unique 3-edge-coloring lemma): `IsThreeEdgePartition`,
  `IsKleeGraph.exists_isThreeEdgePartition`,
  `IsKleeGraph.unique_isThreeEdgePartition`.
- Section 2:
  `IsKleeGraph.exists_two_perfectMatchingSets_acyclic`.
- Section 2:
  `IsKleeGraph.exists_perfectMatchingSet_hitting`.
- Section 2.1:
  `IsKleeGraph.two_le_card_triangles_and_disjoint`,
  `expandVertex_triangle_characterization`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Vertex-to-Triangle Expansion and Klee-Graphs -/

section TriangleExpansion

variable {U V W : Type*}

/-- Replace vertex `v₀` of `G₀` by a triangle on `Fin 3`, joining vertex `i` of the new triangle
to `nbr i`. -/
def expandVertex (G₀ : SimpleGraph W) (v₀ : W) (nbr : Fin 3 → W) :
    SimpleGraph ({w : W // w ≠ v₀} ⊕ Fin 3) where
  Adj
    | Sum.inl x, Sum.inl y => G₀.Adj x.1 y.1
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl x, Sum.inr i => x.1 = nbr i
    | Sum.inr i, Sum.inl x => x.1 = nbr i
  symm := ⟨by rintro (x | i) (y | j) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun z ↦ match z with | Sum.inl x => G₀.loopless.irrefl x.1 | Sum.inr _ => (· rfl)⟩

@[simp] lemma expandVertex_adj_inl_inl (G₀ : SimpleGraph W) (v₀ : W) (nbr : Fin 3 → W)
    (x y : {w : W // w ≠ v₀}) :
    (expandVertex G₀ v₀ nbr).Adj (Sum.inl x) (Sum.inl y) ↔ G₀.Adj x.1 y.1 := Iff.rfl
@[simp] lemma expandVertex_adj_inr_inr (G₀ : SimpleGraph W) (v₀ : W) (nbr : Fin 3 → W)
    (i j : Fin 3) :
    (expandVertex G₀ v₀ nbr).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := Iff.rfl
@[simp] lemma expandVertex_adj_inl_inr (G₀ : SimpleGraph W) (v₀ : W) (nbr : Fin 3 → W)
    (x : {w : W // w ≠ v₀}) (i : Fin 3) :
    (expandVertex G₀ v₀ nbr).Adj (Sum.inl x) (Sum.inr i) ↔ x.1 = nbr i := Iff.rfl
@[simp] lemma expandVertex_adj_inr_inl (G₀ : SimpleGraph W) (v₀ : W) (nbr : Fin 3 → W)
    (i : Fin 3) (x : {w : W // w ≠ v₀}) :
    (expandVertex G₀ v₀ nbr).Adj (Sum.inr i) (Sum.inl x) ↔ x.1 = nbr i := Iff.rfl

/-- Permuting the neighbor enumeration of `v₀` produces an isomorphic vertex-to-triangle
expansion. -/
def expandVertexPerm (G₀ : SimpleGraph W) (v₀ : W) (nbr : Fin 3 → W) (σ : Equiv.Perm (Fin 3)) :
    expandVertex G₀ v₀ (nbr ∘ σ) ≃g expandVertex G₀ v₀ nbr where
  toEquiv := Equiv.sumCongr (Equiv.refl _) σ
  map_rel_iff' := by rintro (x | i) (y | j) <;> simp

@[simp] lemma expandVertexPerm_inl (G₀ : SimpleGraph W) (v₀ : W) (nbr : Fin 3 → W)
    (σ : Equiv.Perm (Fin 3)) (x : {w : W // w ≠ v₀}) :
    expandVertexPerm G₀ v₀ nbr σ (Sum.inl x) = Sum.inl x := rfl
@[simp] lemma expandVertexPerm_inr (G₀ : SimpleGraph W) (v₀ : W) (nbr : Fin 3 → W)
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    expandVertexPerm G₀ v₀ nbr σ (Sum.inr i) = Sum.inr (σ i) := rfl

/-- Transport `expandVertex` along a graph isomorphism `e : G₀ ≃g H₀`. -/
def expandVertexIso {G₀ : SimpleGraph W} {H₀ : SimpleGraph U} (e : G₀ ≃g H₀)
    (v₀ : W) (nbr : Fin 3 → W) :
    expandVertex G₀ v₀ nbr ≃g expandVertex H₀ (e v₀) (e ∘ nbr) where
  toEquiv := Equiv.sumCongr
    { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩,
      invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 (by rw [← e.apply_symm_apply y.1, h])⟩,
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    (Equiv.refl _)
  map_rel_iff' := by rintro (x | i) (y | j) <;> simp [e.map_adj_iff, e.injective.eq_iff]

@[simp] lemma expandVertexIso_inl {G₀ : SimpleGraph W} {H₀ : SimpleGraph U} (e : G₀ ≃g H₀)
    (v₀ : W) (nbr : Fin 3 → W) (x : {w : W // w ≠ v₀}) :
    expandVertexIso e v₀ nbr (Sum.inl x) = Sum.inl ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩ := rfl
@[simp] lemma expandVertexIso_inr {G₀ : SimpleGraph W} {H₀ : SimpleGraph U} (e : G₀ ≃g H₀)
    (v₀ : W) (nbr : Fin 3 → W) (i : Fin 3) :
    expandVertexIso e v₀ nbr (Sum.inr i) = Sum.inr i := rfl

/-- Graph `G` is obtained from `G₀` by replacing a vertex of degree 3 by a triangle. -/
def IsTriangleExpansion (G₀ : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (v₀ : W) (nbr : Fin 3 → W), Function.Injective nbr ∧
    G₀.neighborSet v₀ = Set.range nbr ∧ Nonempty (G ≃g expandVertex G₀ v₀ nbr)
lemma isTriangleExpansion_def (G₀ : SimpleGraph W) (G : SimpleGraph V) :
    IsTriangleExpansion G₀ G = (∃ (v₀ : W) (nbr : Fin 3 → W), Function.Injective nbr ∧
      G₀.neighborSet v₀ = Set.range nbr ∧ Nonempty (G ≃g expandVertex G₀ v₀ nbr)) := rfl
@[simp, grind =] lemma isTriangleExpansion_iff (G₀ : SimpleGraph W) (G : SimpleGraph V) :
    IsTriangleExpansion G₀ G ↔ ∃ (v₀ : W) (nbr : Fin 3 → W), Function.Injective nbr ∧
      G₀.neighborSet v₀ = Set.range nbr ∧ Nonempty (G ≃g expandVertex G₀ v₀ nbr) := Iff.rfl

/-- Right-congruence of `IsTriangleExpansion` under graph isomorphism. -/
lemma IsTriangleExpansion.congr_right {G₀ : SimpleGraph W} {G : SimpleGraph V} {H : SimpleGraph U}
    (h : IsTriangleExpansion G₀ G) (e : G ≃g H) : IsTriangleExpansion G₀ H :=
  let ⟨v₀, nbr, hinj, hN, ⟨φ⟩⟩ := h; ⟨v₀, nbr, hinj, hN, ⟨e.symm.trans φ⟩⟩

/-- Left-congruence of `IsTriangleExpansion` under graph isomorphism. -/
lemma IsTriangleExpansion.congr_left {G₀ : SimpleGraph W} {H₀ : SimpleGraph U} {G : SimpleGraph V}
    (h : IsTriangleExpansion G₀ G) (e : G₀ ≃g H₀) : IsTriangleExpansion H₀ G := by
  obtain ⟨v₀, nbr, hinj, hN, ⟨φ⟩⟩ := h
  refine ⟨e v₀, e ∘ nbr, e.injective.comp hinj, ?_, ⟨φ.trans (expandVertexIso e v₀ nbr)⟩⟩
  ext y; simp only [mem_neighborSet, Set.mem_range, Function.comp_apply]
  refine ⟨fun hy ↦ ?_,
    fun ⟨i, hi⟩ ↦ hi ▸ (by rw [e.map_adj_iff, ← mem_neighborSet, hN]; exact ⟨i, rfl⟩)⟩
  have hmem : e.symm y ∈ G₀.neighborSet v₀ := by
    rw [mem_neighborSet, ← e.map_adj_iff, e.apply_symm_apply]; exact hy
  rw [hN] at hmem; obtain ⟨i, hi⟩ := hmem; exact ⟨i, by rw [hi, e.apply_symm_apply]⟩

/-- Expanding a vertex into a triangle increases the vertex count by 2. -/
lemma IsTriangleExpansion.card_eq [Fintype W] [Fintype V] {G₀ : SimpleGraph W}
    {G : SimpleGraph V} (h : IsTriangleExpansion G₀ G) : Fintype.card V = Fintype.card W + 2 := by
  classical
  obtain ⟨v₀, _, _, _, ⟨φ⟩⟩ := h
  rw [Fintype.card_congr φ.toEquiv, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v₀⟩; omega

private lemma nbr_ne_v₀ {G₀ : SimpleGraph W} {v₀ : W} {nbr : Fin 3 → W}
    (hN : G₀.neighborSet v₀ = Set.range nbr) (i : Fin 3) : nbr i ≠ v₀ := fun h ↦
  G₀.loopless.irrefl v₀ (h ▸ (by rw [← mem_neighborSet, hN]; exact ⟨i, rfl⟩ : G₀.Adj v₀ (nbr i)))

private lemma expandVertex_isCubic_iff {G₀ : SimpleGraph W} {v₀ : W} {nbr : Fin 3 → W}
    (hinj : Function.Injective nbr) (hN : G₀.neighborSet v₀ = Set.range nbr) :
    IsCubic G₀ ↔ IsCubic (expandVertex G₀ v₀ nbr) := by
  classical
  let H := expandVertex G₀ v₀ nbr
  have hdeg_inr : ∀ i : Fin 3, (H.neighborSet (Sum.inr i)).encard = 3 := fun i ↦ by
    have hset : H.neighborSet (Sum.inr i) =
        {Sum.inr (i + 1), Sum.inr (i + 2), Sum.inl ⟨nbr i, nbr_ne_v₀ hN i⟩} := by
      ext z; rcases z with x | j
      · simp [H, Subtype.ext_iff]
      · simp only [mem_neighborSet, expandVertex_adj_inr_inr, Set.mem_insert_iff,
          Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, or_false, H]
        fin_cases i <;> fin_cases j <;> decide
    have hne1 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    rw [hset, Set.encard_insert_of_notMem (by simp [hne1]),
      Set.encard_insert_of_notMem (by simp), Set.encard_singleton]; rfl
  have hdeg_inl : ∀ x : {w : W // w ≠ v₀},
      (H.neighborSet (Sum.inl x)).encard = (G₀.neighborSet x.1).encard := fun x ↦ by
    let toF : H.neighborSet (Sum.inl x) → G₀.neighborSet x.1 := fun ⟨z, hz⟩ ↦
      match z, hz with
      | Sum.inl y, hy => ⟨y.1, hy⟩
      | Sum.inr i, hi => ⟨v₀, (hi : x.1 = nbr i) ▸
          (by rw [← mem_neighborSet, hN]; exact ⟨i, rfl⟩ : G₀.Adj v₀ (nbr i)).symm⟩
    let invF : G₀.neighborSet x.1 → H.neighborSet (Sum.inl x) := fun ⟨y, hy⟩ ↦
      if h : y = v₀ then
        let hi : x.1 ∈ Set.range nbr := by
          rw [← hN, mem_neighborSet]; exact (h ▸ hy : G₀.Adj x.1 v₀).symm
        ⟨Sum.inr hi.choose, hi.choose_spec.symm⟩
      else ⟨Sum.inl ⟨y, h⟩, hy⟩
    let eqv : H.neighborSet (Sum.inl x) ≃ G₀.neighborSet x.1 :=
      { toFun := toF, invFun := invF
        left_inv := fun ⟨z, hz⟩ ↦ by
          rcases z with y | i
          · simp [toF, invF, y.2]
          · have hx : x.1 = nbr i := hz
            exact Subtype.ext (by simp [toF, invF, hinj ((⟨i, hx.symm⟩ :
              x.1 ∈ Set.range nbr).choose_spec.trans hx)])
        right_inv := fun ⟨y, _⟩ ↦ by by_cases h : y = v₀ <;> simp [toF, invF, h] }
    rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]; exact ENat.card_congr eqv
  rw [isCubic_iff, isCubic_iff]
  refine ⟨fun hG₀ z ↦ z.casesOn (fun x ↦ (hdeg_inl x).trans (hG₀ x.1)) hdeg_inr, fun hH w ↦ ?_⟩
  by_cases hw : w = v₀
  · subst hw
    rw [hN, ← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
    rfl
  · rw [← hdeg_inl ⟨w, hw⟩]; exact hH (Sum.inl ⟨w, hw⟩)

/-- A vertex-to-triangle expansion is cubic if and only if the base graph is cubic. -/
lemma IsTriangleExpansion.isCubic_iff {G₀ : SimpleGraph W} {G : SimpleGraph V}
    (h : IsTriangleExpansion G₀ G) : IsCubic G₀ ↔ IsCubic G :=
  let ⟨_, _, hinj, hN, ⟨φ⟩⟩ := h; (expandVertex_isCubic_iff hinj hN).trans (iso_isCubic_iff φ).symm

/-- Expanding a vertex of a cubic graph into a triangle preserves cubicity. -/
lemma IsTriangleExpansion.isCubic {G₀ : SimpleGraph W} {G : SimpleGraph V}
    (h : IsTriangleExpansion G₀ G) (hG₀ : IsCubic G₀) : IsCubic G := h.isCubic_iff.mp hG₀

/-- **Triangle contraction criterion**: if a cubic graph `G` has a triangle `t : Fin 3 → V` whose
external neighbors `w : Fin 3 → V` are pairwise distinct, then contracting the triangle to a single
vertex produces a graph `G₀` of which `G` is a triangle expansion. -/
theorem IsCubic.exists_isTriangleExpansion_of_triangle {G : SimpleGraph V} (hG : IsCubic G)
    {t w : Fin 3 → V} (ht_adj : ∀ i j : Fin 3, i ≠ j → G.Adj (t i) (t j))
    (hw_inj : Function.Injective w) (htw_disj : ∀ i j : Fin 3, t i ≠ w j)
    (htw_adj : ∀ i : Fin 3, G.Adj (t i) (w i)) :
    ∃ G₀ : SimpleGraph (Option {v : V // v ∉ Set.range t}), IsTriangleExpansion G₀ G := by
  classical
  have ht_inj : Function.Injective t := fun i j h ↦ by
    by_contra hne; exact G.loopless.irrefl (t i) (h ▸ ht_adj i j hne)
  let G₀ : SimpleGraph (Option {v : V // v ∉ Set.range t}) :=
    { Adj
        | some x, some y => G.Adj x.1 y.1
        | none, some x => x.1 ∈ Set.range w
        | some x, none => x.1 ∈ Set.range w
        | none, none => False
      symm := ⟨by rintro (_ | x) (_ | y) h <;> first | exact h | exact h.symm⟩
      loopless := ⟨fun z ↦ match z with | none => False.elim | some x => G.loopless.irrefl x.1⟩ }
  let nbr : Fin 3 → Option {v : V // v ∉ Set.range t} :=
    fun i ↦ some ⟨w i, fun ⟨j, hj⟩ ↦ htw_disj j i hj⟩
  have hnbr_inj : Function.Injective nbr := fun i j h ↦
    hw_inj (by simpa [nbr, Subtype.ext_iff] using h)
  have hN₀ : G₀.neighborSet none = Set.range nbr := by
    ext x; rcases x with _ | x
    · simp [G₀, nbr]
    · simp [G₀, nbr, Subtype.ext_iff]
  have ht_nbr : ∀ i : Fin 3, G.neighborSet (t i) = {t (i + 1), t (i + 2), w i} := fun i ↦ by
    have hsub : ({t (i + 1), t (i + 2), w i} : Set V) ⊆ G.neighborSet (t i) := by
      rintro z (rfl | rfl | rfl)
      · exact ht_adj i (i + 1) (by fin_cases i <;> decide)
      · exact ht_adj i (i + 2) (by fin_cases i <;> decide)
      · exact htw_adj i
    have hne1 : t (i + 1) ≠ t (i + 2) := fun h ↦ by have := ht_inj h; fin_cases i <;> simp_all
    have h3 : ({t (i + 1), t (i + 2), w i} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hne1, htw_disj]),
        Set.ncard_insert_of_notMem (by simp [htw_disj]), Set.ncard_singleton]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [h3, hG.ncard_neighborSet])
      (hG.neighborSet_finite (t i))).symm
  let eqv : V ≃ ({x : Option {v : V // v ∉ Set.range t} // x ≠ none} ⊕ Fin 3) :=
    { toFun := fun v ↦ if hv : v ∈ Set.range t then Sum.inr hv.choose
        else Sum.inl ⟨some ⟨v, hv⟩, Option.some_ne_none _⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨some x, _⟩ => x.1 | Sum.inl ⟨none, h⟩ => (h rfl).elim | Sum.inr i => t i
      left_inv := fun v ↦ by
        by_cases hv : v ∈ Set.range t
        · simp [hv, hv.choose_spec]
        · simp [hv]
      right_inv := fun s ↦ by
        rcases s with ⟨_ | x, hx⟩ | i
        · exact (hx rfl).elim
        · simp [x.2]
        · have hi : t i ∈ Set.range t := ⟨i, rfl⟩; simp [hi, ht_inj hi.choose_spec] }
  have hmix : ∀ (i : Fin 3) {z : V}, z ∉ Set.range t → (z = w i ↔ G.Adj (t i) z) :=
    fun i z hz ↦ ⟨fun h ↦ h ▸ htw_adj i, fun h ↦ by
      have hmem : z ∈ G.neighborSet (t i) := h; rw [ht_nbr i] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact (hz ⟨i + 1, rfl⟩).elim
      · exact (hz ⟨i + 2, rfl⟩).elim
      · rfl⟩
  refine ⟨G₀, none, nbr, hnbr_inj, hN₀, ⟨⟨eqv, fun {u v} ↦ ?_⟩⟩⟩
  by_cases hu : u ∈ Set.range t <;> by_cases hv : v ∈ Set.range t
  · obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
    have hi : t i ∈ Set.range t := ⟨i, rfl⟩; have hj : t j ∈ Set.range t := ⟨j, rfl⟩
    simp only [eqv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte, expandVertex_adj_inr_inr,
      ht_inj hi.choose_spec, ht_inj hj.choose_spec]
    exact ⟨fun h ↦ ht_adj i j h, fun h hij ↦ G.loopless.irrefl (t i) (hij ▸ h)⟩
  · obtain ⟨i, rfl⟩ := hu; have hi : t i ∈ Set.range t := ⟨i, rfl⟩
    simp only [eqv, Equiv.coe_fn_mk, hi, hv, ↓reduceDIte, expandVertex_adj_inr_inl,
      ht_inj hi.choose_spec, nbr, Option.some.injEq, Subtype.mk.injEq]
    exact hmix i hv
  · obtain ⟨j, rfl⟩ := hv; have hj : t j ∈ Set.range t := ⟨j, rfl⟩
    simp only [eqv, Equiv.coe_fn_mk, hu, hj, ↓reduceDIte, expandVertex_adj_inl_inr,
      ht_inj hj.choose_spec, nbr, Option.some.injEq, Subtype.mk.injEq]
    exact (hmix j hu).trans (G.adj_comm _ _)
  · simp only [eqv, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, expandVertex_adj_inl_inl]; rfl

/-- Inductive definition of Klee-graphs on canonical vertex types `Fin n`: `K_4` is a Klee-graph,
and any vertex-to-triangle expansion of a Klee-graph is a Klee-graph. -/
inductive IsKleeGraphFin : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop
  | base {G : SimpleGraph (Fin 4)} :
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) → IsKleeGraphFin G
  | step {n : ℕ} {G₀ : SimpleGraph (Fin n)} {G : SimpleGraph (Fin (n + 2))} :
      IsKleeGraphFin G₀ → IsTriangleExpansion G₀ G → IsKleeGraphFin G

/-- Transport `IsKleeGraphFin` along a graph isomorphism between equal-sized `Fin` types. -/
lemma IsKleeGraphFin.congr {m n : ℕ} (h : m = n) {G : SimpleGraph (Fin m)}
    {H : SimpleGraph (Fin n)} (e : G ≃g H) (hG : IsKleeGraphFin G) : IsKleeGraphFin H := by
  subst h; cases hG with
  | base hφ => exact .base ⟨e.symm.trans hφ.some⟩
  | step hG₀ hexp => exact .step hG₀ (hexp.congr_right e)

/-- A finite simple graph `G` is a Klee-graph if it is isomorphic to a graph obtained from `K_4`
by iterated vertex-to-triangle expansions. -/
def IsKleeGraph [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ G' : SimpleGraph (Fin (Fintype.card V)), Nonempty (G ≃g G') ∧ IsKleeGraphFin G'
lemma isKleeGraph_def [Fintype V] (G : SimpleGraph V) :
    IsKleeGraph G =
      (∃ G' : SimpleGraph (Fin (Fintype.card V)), Nonempty (G ≃g G') ∧ IsKleeGraphFin G') := rfl

private def pullbackGraph (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

private def pullbackIso (G : SimpleGraph V) (e : V ≃ W) : G ≃g pullbackGraph G e :=
  ⟨e, by intro a b; simp [pullbackGraph]⟩

/-- Every graph satisfying `IsKleeGraphFin` satisfies `IsKleeGraph`. -/
lemma IsKleeGraphFin.isKleeGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsKleeGraphFin G) : IsKleeGraph G :=
  let eqv := finCongr (Fintype.card_fin n).symm
  ⟨pullbackGraph G eqv, ⟨pullbackIso G eqv⟩,
    hG.congr (Fintype.card_fin n).symm (pullbackIso G eqv)⟩

/-- Graph isomorphisms preserve `IsKleeGraph`. -/
lemma iso_isKleeGraph_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsKleeGraph G ↔ IsKleeGraph H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine ⟨fun ⟨G', ⟨φ⟩, hfin⟩ ↦ ?_, fun ⟨H', ⟨φ⟩, hfin⟩ ↦ ?_⟩
  · let eqv := finCongr hcard
    exact ⟨pullbackGraph G' eqv, ⟨(e.symm.trans φ).trans (pullbackIso G' eqv)⟩,
      hfin.congr hcard (pullbackIso G' eqv)⟩
  · let eqv := finCongr hcard.symm
    exact ⟨pullbackGraph H' eqv, ⟨(e.trans φ).trans (pullbackIso H' eqv)⟩,
      hfin.congr hcard.symm (pullbackIso H' eqv)⟩

/-- The complete graph `K_4` is a Klee-graph. -/
theorem isKleeGraph_top_fin4 : IsKleeGraph (⊤ : SimpleGraph (Fin 4)) :=
  (IsKleeGraphFin.base ⟨Iso.refl⟩).isKleeGraph

/-- Any vertex-to-triangle expansion of a Klee-graph is a Klee-graph. -/
theorem IsKleeGraph.expand [Fintype W] [Fintype V] {G₀ : SimpleGraph W} {G : SimpleGraph V}
    (hG₀ : IsKleeGraph G₀) (hexp : IsTriangleExpansion G₀ G) : IsKleeGraph G := by
  obtain ⟨G₀', ⟨e₀⟩, hfin₀⟩ := hG₀
  let eqv : V ≃ Fin (Fintype.card W + 2) := (Fintype.equivFin V).trans (finCongr hexp.card_eq)
  let iso := pullbackIso G eqv
  exact (iso_isKleeGraph_iff iso).mpr
    (IsKleeGraphFin.step hfin₀ ((hexp.congr_left e₀).congr_right iso)).isKleeGraph

private lemma IsKleeGraphFin.base_or_step {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsKleeGraphFin G) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) ∨
      ∃ (m : ℕ) (G₀ : SimpleGraph (Fin m)), IsKleeGraph G₀ ∧ IsTriangleExpansion G₀ G :=
  match hG with
  | .base hφ => Or.inl hφ
  | .step hG₀ hexp => Or.inr ⟨_, _, hG₀.isKleeGraph, hexp⟩

/-- Recursive characterization of Klee-graphs: either isomorphic to `K_4` or a vertex-to-triangle
expansion of a smaller Klee-graph. -/
theorem isKleeGraph_iff [Fintype V] {G : SimpleGraph V} :
    IsKleeGraph G ↔ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) ∨
      ∃ (m : ℕ) (G₀ : SimpleGraph (Fin m)), IsKleeGraph G₀ ∧ IsTriangleExpansion G₀ G := by
  refine ⟨fun ⟨_, ⟨e⟩, hfin⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hfin.base_or_step with hφ | ⟨m, G₀, hG₀, hexp⟩
    · exact Or.inl ⟨e.trans hφ.some⟩
    · exact Or.inr ⟨m, G₀, hG₀, hexp.congr_right e.symm⟩
  · rcases h with hφ | ⟨_, _, hG₀, hexp⟩
    · exact (iso_isKleeGraph_iff hφ.some).mpr isKleeGraph_top_fin4
    · exact hG₀.expand hexp

private lemma isCubic_top_fin4 : IsCubic (⊤ : SimpleGraph (Fin 4)) := fun v ↦ by
  have h : (⊤ : SimpleGraph (Fin 4)).neighborSet v = (({v}ᶜ : Finset (Fin 4)) : Set (Fin 4)) := by
    ext w; simp [ne_comm]
  rw [h, Set.encard_coe_eq_coe_finsetCard, Finset.card_compl, Finset.card_singleton,
    Fintype.card_fin]; rfl

/-- Every canonical Klee-graph on `Fin n` is cubic. -/
lemma IsKleeGraphFin.isCubic {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsKleeGraphFin G) :
    IsCubic G := by
  induction hG with
  | base hφ => exact (iso_isCubic_iff hφ.some).mpr isCubic_top_fin4
  | step _ hexp ih => exact hexp.isCubic ih

/-- Every Klee-graph is cubic. -/
theorem IsKleeGraph.isCubic [Fintype V] {G : SimpleGraph V} (hG : IsKleeGraph G) : IsCubic G :=
  let ⟨_, ⟨e⟩, hfin⟩ := hG; (iso_isCubic_iff e).mpr hfin.isCubic

/-- Every canonical Klee-graph on `Fin n` has `4 ≤ n`. -/
lemma IsKleeGraphFin.four_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsKleeGraphFin G) :
    4 ≤ n := by induction hG with | base _ => omega | step _ _ ih => omega

/-- Every Klee-graph has at least 4 vertices. -/
theorem IsKleeGraph.four_le_card [Fintype V] {G : SimpleGraph V} (hG : IsKleeGraph G) :
    4 ≤ Fintype.card V := let ⟨_, _, hfin⟩ := hG; hfin.four_le

/-- Every Klee-graph has an even number of vertices. -/
theorem IsKleeGraph.even_card [Fintype V] {G : SimpleGraph V} (hG : IsKleeGraph G) :
    Even (Fintype.card V) := hG.isCubic.even_card

private lemma iso_ncard_edgeCut {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    (edgeCut G S).ncard = (edgeCut H (e '' S)).ncard := by
  rw [← Set.ncard_image_of_injective (edgeCut G S) (Sym2.map.injective e.injective)]
  congr 1; ext f; induction f using Sym2.inductionOn with
  | _ a b =>
    simp only [Set.mem_image, mem_edgeCut_iff, mem_edgeSet]
    refine ⟨fun ⟨x, ⟨hx, hcr⟩, hxe⟩ ↦ ?_, fun ⟨hab, hcr⟩ ↦ ?_⟩
    · induction x using Sym2.inductionOn with
      | _ u v =>
        rw [Sym2.map_mk] at hxe
        rcases Sym2.eq_iff.mp hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨e.map_adj_iff.mpr hx,
            by simpa [Sym2.crosses_mk_iff, e.injective.mem_set_image] using hcr⟩
        · exact ⟨e.map_adj_iff.mpr hx.symm,
            by simpa [Sym2.crosses_mk_iff, e.injective.mem_set_image, or_comm] using hcr⟩
    · refine ⟨s(e.symm a, e.symm b), ⟨e.map_adj_iff.mp (by simpa using hab), ?_⟩, by simp⟩
      have hmem : ∀ z : W, e.symm z ∈ S ↔ z ∈ e '' S := fun z ↦ by
        rw [← e.injective.mem_set_image, e.apply_symm_apply]
      simpa [Sym2.crosses_mk_iff, hmem] using hcr

private lemma three_le_edgeCut_top_fin4 (S : Set (Fin 4)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    3 ≤ (edgeCut (⊤ : SimpleGraph (Fin 4)) S).ncard := by
  classical
  have h1 : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hS
  have h2 : 1 ≤ Sᶜ.ncard := (Set.ncard_pos (Set.toFinite Sᶜ)).mpr hSc
  have hsum : S.ncard + Sᶜ.ncard = 4 := by
    rw [Set.ncard_eq_toFinset_card' S, Set.ncard_eq_toFinset_card' Sᶜ, Set.toFinset_compl,
      Finset.card_add_card_compl, Fintype.card_fin]
  have hdeg := isCubic_top_fin4.sum_degree_induce_add_edgeCut S
  have h2e : 2 * ((⊤ : SimpleGraph (Fin 4)).induce S).edgeSet.ncard ≤ S.ncard * (S.ncard - 1) := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, ← sum_degrees_eq_twice_card_edges]
    calc ∑ v : S, ((⊤ : SimpleGraph (Fin 4)).induce S).degree v
        ≤ ∑ _v : S, (Fintype.card S - 1) := Finset.sum_le_sum fun v _ ↦ by
          have := ((⊤ : SimpleGraph (Fin 4)).induce S).degree_lt_card_verts v; omega
      _ = S.ncard * (S.ncard - 1) := by
          simp [Set.ncard_eq_toFinset_card' S, Set.toFinset_card]
  rcases (by omega : S.ncard = 1 ∨ S.ncard = 2 ∨ S.ncard = 3) with hc | hc | hc <;>
    rw [hc] at hdeg h2e <;> omega

private lemma three_le_edgeCut_expandVertex [Finite W] {G₀ : SimpleGraph W}
    (hcut₀ : ∀ S₀ : Set W, S₀.Nonempty → S₀ᶜ.Nonempty → 3 ≤ (edgeCut G₀ S₀).ncard)
    {v₀ : W} {nbr : Fin 3 → W} (hN : G₀.neighborSet v₀ = Set.range nbr)
    (S : Set ({w : W // w ≠ v₀} ⊕ Fin 3)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    3 ≤ (edgeCut (expandVertex G₀ v₀ nbr) S).ncard := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let H := expandVertex G₀ v₀ nbr
  let π : ({w : W // w ≠ v₀} ⊕ Fin 3) → W := Sum.elim Subtype.val (fun _ ↦ v₀)
  have hzero : ∀ S' : Set ({w : W // w ≠ v₀} ⊕ Fin 3), S'.Nonempty →
      (∀ i : Fin 3, Sum.inr i ∉ S') → 3 ≤ (edgeCut H S').ncard := fun S' hS' hno ↦ by
    let S₀ : Set W := {w : W | ∃ h : w ≠ v₀, Sum.inl ⟨w, h⟩ ∈ S'}
    have hS₀_ne : S₀.Nonempty := match hS' with
      | ⟨Sum.inl x, hz⟩ => ⟨x.1, x.2, hz⟩
      | ⟨Sum.inr i, hz⟩ => (hno i hz).elim
    have hsub : edgeCut G₀ S₀ ⊆ Sym2.map π '' edgeCut H S' := fun e he ↦ by
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hmk : ∀ x y : W, G₀.Adj x y → x ∈ S₀ → y ∉ S₀ →
            s(x, y) ∈ Sym2.map π '' edgeCut H S' := fun x y hxy ⟨hxne, hxS'⟩ hyS ↦ by
          by_cases hy0 : y = v₀
          · subst hy0
            obtain ⟨i, hi⟩ := (show x ∈ Set.range nbr by rw [← hN, mem_neighborSet]; exact hxy.symm)
            exact ⟨s(Sum.inl ⟨x, hxne⟩, Sum.inr i),
              ⟨by simpa [H] using hi.symm, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hxS', hno i⟩)⟩,
              by simp [π]⟩
          · exact ⟨s(Sum.inl ⟨x, hxne⟩, Sum.inl ⟨y, hy0⟩),
              ⟨hxy, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hxS', fun h ↦ hyS ⟨hy0, h⟩⟩)⟩, by simp [π]⟩
        rcases Sym2.crosses_mk_iff.mp he.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact hmk a b he.1 ha hb
        · rw [Sym2.eq_swap]; exact hmk b a he.1.symm hb ha
    exact (hcut₀ S₀ hS₀_ne ⟨v₀, fun ⟨h, _⟩ ↦ h rfl⟩).trans
      ((Set.ncard_le_ncard hsub ((Set.toFinite _).image _)).trans
        (Set.ncard_image_le (Set.toFinite _) (f := Sym2.map π)))
  have hone : ∀ S' : Set ({w : W // w ≠ v₀} ⊕ Fin 3), ∀ i : Fin 3,
      Sum.inr i ∈ S' → (∀ j : Fin 3, j ≠ i → Sum.inr j ∉ S') → 3 ≤ (edgeCut H S').ncard :=
    fun S' i hi hother ↦ by
      let e₁ : Sym2 ({w : W // w ≠ v₀} ⊕ Fin 3) := s(Sum.inr i, Sum.inr (i + 1))
      let e₂ : Sym2 ({w : W // w ≠ v₀} ⊕ Fin 3) := s(Sum.inr i, Sum.inr (i + 2))
      let e₃ : Sym2 ({w : W // w ≠ v₀} ⊕ Fin 3) := s(Sum.inr i, Sum.inl ⟨nbr i, nbr_ne_v₀ hN i⟩)
      have h1 : i ≠ i + 1 := by fin_cases i <;> decide
      have h2 : i ≠ i + 2 := by fin_cases i <;> decide
      have hne12 : e₁ ≠ e₂ := fun h ↦ (Sym2.eq_iff.mp h).elim
        (fun ⟨_, h'⟩ ↦ by fin_cases i <;> simp_all) (fun ⟨h', _⟩ ↦ h2 (Sum.inr.inj h'))
      have he₁ : e₁ ∈ edgeCut H S' :=
        ⟨h1, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hi, hother (i + 1) h1.symm⟩)⟩
      have he₂ : e₂ ∈ edgeCut H S' :=
        ⟨h2, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hi, hother (i + 2) h2.symm⟩)⟩
      by_cases hnbr : Sum.inl ⟨nbr i, nbr_ne_v₀ hN i⟩ ∈ S'
      · let S'' := S' \ {Sum.inr i}
        have hS''_no : ∀ j : Fin 3, Sum.inr j ∉ S'' := fun j hj ↦
          if hji : j = i then hj.2 (by simp [hji]) else hother j hji hj.1
        have hcut'' := hzero S'' ⟨Sum.inl ⟨nbr i, nbr_ne_v₀ hN i⟩, hnbr, by simp⟩ hS''_no
        have hsub : edgeCut H S'' ⊆ insert e₃ ((edgeCut H S' \ {e₁}) \ {e₂}) := fun e he ↦ by
          induction e using Sym2.inductionOn with
          | _ a b =>
            have hstep : ∀ p q, p ∈ S'' → q ∉ S'' → H.Adj p q →
                s(p, q) ∈ insert e₃ ((edgeCut H S' \ {e₁}) \ {e₂}) := fun p q hp hq hpq ↦ by
              by_cases hqi : q = Sum.inr i
              · subst hqi; rcases p with x | j
                · left; exact Sym2.eq_swap ▸ congrArg (s(Sum.inr i, ·))
                    (congrArg Sum.inl (Subtype.ext (hpq : x.1 = nbr i)))
                · exact (hS''_no j hp).elim
              · have hpne : p ≠ Sum.inr i := fun h ↦ hp.2 h
                have hne_i : ∀ k : Fin 3, s(p, q) ≠ s(Sum.inr i, Sum.inr k) := fun k h ↦ by
                  rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩ <;>
                    first | exact hpne h' | exact hqi h'
                exact Or.inr ⟨⟨⟨hpq, Sym2.crosses_mk_iff.mpr (Or.inl ⟨hp.1, fun h ↦ hq ⟨h, hqi⟩⟩)⟩,
                  hne_i (i + 1)⟩, hne_i (i + 2)⟩
            rcases Sym2.crosses_mk_iff.mp he.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
            · exact hstep a b ha hb he.1
            · rw [Sym2.eq_swap]; exact hstep b a hb ha he.1.symm
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        have h_ins := Set.ncard_insert_le e₃ ((edgeCut H S' \ {e₁}) \ {e₂})
        have hc1 := Set.ncard_sdiff_singleton_add_one he₁ (Set.toFinite _)
        have hc2 := Set.ncard_sdiff_singleton_add_one (a := e₂)
          (s := edgeCut H S' \ {e₁}) ⟨he₂, hne12.symm⟩ (Set.toFinite _)
        omega
      · have hsub : ({e₁, e₂, e₃} : Set _) ⊆ edgeCut H S' := by
          rintro e (rfl | rfl | rfl)
          · exact he₁
          · exact he₂
          · exact ⟨(by rfl : (⟨nbr i, nbr_ne_v₀ hN i⟩ : {w : W // w ≠ v₀}).1 = nbr i),
              Sym2.crosses_mk_iff.mpr (Or.inl ⟨hi, hnbr⟩)⟩
        have hne_inl : ∀ k : Fin 3, s(Sum.inr i, Sum.inr k) ≠ e₃ := fun k h ↦
          (Sym2.eq_iff.mp h).elim (fun h' ↦ by cases h'.2) (fun h' ↦ by cases h'.1)
        have hne13 : e₁ ≠ e₃ := hne_inl (i + 1)
        have hne23 : e₂ ≠ e₃ := hne_inl (i + 2)
        have h3 : ({e₁, e₂, e₃} : Set _).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hne12, hne13]),
            Set.ncard_insert_of_notMem (by simp [hne23]), Set.ncard_singleton]
        have := Set.ncard_le_ncard hsub (Set.toFinite (edgeCut H S')); omega
  let T : Finset (Fin 3) := Finset.univ.filter fun i ↦ Sum.inr i ∈ S
  have hTle : T.card ≤ 3 := (Finset.card_le_univ T).trans (by simp)
  rcases (by omega : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3) with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero] at h0; exact hzero S hS fun i hi ↦
      Finset.notMem_empty i (h0 ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩ : i ∈ T))
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    exact hone S i (Finset.mem_filter.mp (by rw [hi]; simp : i ∈ T)).2 fun j hji hjS ↦ hji
      (Finset.mem_singleton.mp (hi ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS⟩ : j ∈ T)))
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_compl, Fintype.card_fin, h2] : Tᶜ.card = 1)
    rw [← edgeCut_compl]
    exact hone Sᶜ i (by simpa [T] using (by rw [hi]; simp : i ∈ Tᶜ)) fun j hji hjSc ↦ hji
      (Finset.mem_singleton.mp (hi ▸ (by simpa [T] using hjSc : j ∈ Tᶜ)))
  · have hTun : T = Finset.univ := Finset.eq_univ_of_card T (by rw [h3, Fintype.card_fin])
    rw [← edgeCut_compl]
    exact hzero Sᶜ hSc fun i hi ↦ hi (Finset.mem_filter.mp (by rw [hTun]; simp : i ∈ T)).2

private lemma IsKleeGraphFin.three_le_edgeCut {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsKleeGraphFin G) :
    ∀ S : Set (Fin n), S.Nonempty → Sᶜ.Nonempty → 3 ≤ (edgeCut G S).ncard := by
  induction hG with
  | base hφ =>
    intro S hS hSc; rw [iso_ncard_edgeCut hφ.some S]
    exact three_le_edgeCut_top_fin4 _ (hS.image _)
      (by rw [← Set.image_compl_eq hφ.some.bijective]; exact hSc.image _)
  | step _ hexp ih =>
    intro S hS hSc; obtain ⟨v₀, nbr, _, hN, ⟨φ⟩⟩ := hexp; rw [iso_ncard_edgeCut φ S]
    exact three_le_edgeCut_expandVertex ih hN _ (hS.image _)
      (by rw [← Set.image_compl_eq φ.bijective]; exact hSc.image _)

/-- Every Klee-graph is cyclically 3-edge-connected. -/
theorem IsKleeGraph.isCyclicallyEdgeConnected_three [Fintype V] {G : SimpleGraph V}
    (hG : IsKleeGraph G) : IsCyclicallyEdgeConnected G 3 := by
  obtain ⟨G', ⟨e⟩, hfin⟩ := hG; rw [(iso_isCyclicallyEdgeConnected_iff e)]
  have h4 := hfin.four_le
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
  rw [hfin.isCubic.isCyclicallyEdgeConnected_three_iff]
  intro S hS
  have hne : ∀ T : Set (Fin (Fintype.card V)), ¬ (G'.induce T).IsAcyclic → T.Nonempty :=
    fun T hna ↦ by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; subst h
      exact hna fun {u} _ _ ↦ u.2
  exact hfin.three_le_edgeCut S (hne S hS.1) (hne Sᶜ hS.2)

private def liftWalkAvoiding {G₀ : SimpleGraph W} {v₀ : W} {nbr : Fin 3 → W} :
    ∀ {a b : W} (s : G₀.Walk a b) (hs : v₀ ∉ s.support),
      (expandVertex G₀ v₀ nbr).Walk
        (Sum.inl ⟨a, fun h ↦ hs (h ▸ s.start_mem_support)⟩)
        (Sum.inl ⟨b, fun h ↦ hs (h ▸ s.end_mem_support)⟩)
  | _, _, .nil, _ => .nil
  | _, _, .cons hab r, hs =>
      .cons (by simpa using hab) (liftWalkAvoiding r fun h ↦ hs (by simp [h]))

private lemma liftWalkAvoiding_length {G₀ : SimpleGraph W} {v₀ : W} {nbr : Fin 3 → W}
    {a b : W} (s : G₀.Walk a b) (hs : v₀ ∉ s.support) :
    (liftWalkAvoiding (nbr := nbr) s hs).length = s.length := by
  induction s with | nil => rfl | cons _ _ ih => simp [liftWalkAvoiding, ih]

private lemma liftWalkAvoiding_support_map {G₀ : SimpleGraph W} {v₀ : W} {nbr : Fin 3 → W}
    {a b : W} (s : G₀.Walk a b) (hs : v₀ ∉ s.support) :
    (liftWalkAvoiding (nbr := nbr) s hs).support.map (Sum.elim Subtype.val (fun _ ↦ v₀)) =
      s.support := by
  induction s with | nil => rfl | cons _ _ ih => simp [liftWalkAvoiding, ih]

private lemma liftWalkAvoiding_support_inr_notMem {G₀ : SimpleGraph W} {v₀ : W} {nbr : Fin 3 → W}
    {a b : W} (s : G₀.Walk a b) (hs : v₀ ∉ s.support) (i : Fin 3) :
    Sum.inr i ∉ (liftWalkAvoiding (nbr := nbr) s hs).support := by
  induction s with | nil => simp [liftWalkAvoiding] | cons _ _ ih => simp [liftWalkAvoiding, ih]

/-- Expanding a vertex of a finite Hamiltonian graph into a triangle preserves Hamiltonicity. -/
theorem IsTriangleExpansion.isHamiltonian [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {G₀ : SimpleGraph W} {G : SimpleGraph V} (h : IsTriangleExpansion G₀ G)
    (hH : G₀.IsHamiltonian) : G.IsHamiltonian := by
  obtain ⟨v₀, nbr, hinj, hN, ⟨φ⟩⟩ := h
  have h4W : 4 ≤ Fintype.card W := by
    have hsub := Finset.card_le_univ ({v₀, nbr 0, nbr 1, nbr 2} : Finset W)
    have hne := nbr_ne_v₀ hN
    have h4 : ({v₀, nbr 0, nbr 1, nbr 2} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [(hne 0).symm, (hne 1).symm, (hne 2).symm]),
        Finset.card_insert_of_notMem (by simp [hinj.eq_iff]),
        Finset.card_insert_of_notMem (by simp [hinj.eq_iff]), Finset.card_singleton]
    omega
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p, hp⟩ := hH.exists_isHamiltonianCycle v₀
  cases p with
  | nil => exact (hp.isCycle.ne_nil rfl).elim
  | @cons _ w₁ _ h₁ q =>
    rcases (Walk.cons_isCycle_iff q h₁).mp hp.isCycle with ⟨hq, _⟩
    have hq_len : q.length = Fintype.card W - 1 := by have := hp.length_eq; simp at this; omega
    cases hqr : q.reverse with
    | nil =>
      have : q.reverse.length = 0 := by rw [hqr]; rfl
      rw [Walk.length_reverse] at this; omega
    | @cons _ w₂ _ h₂ s =>
      have hqr_path : (Walk.cons h₂ s).IsPath := hqr ▸ hq.reverse
      have hs_path : s.IsPath := hqr_path.of_cons
      have hv₀_not : v₀ ∉ s.support := (List.nodup_cons.mp hqr_path.support_nodup).1
      have hs_len : s.length = Fintype.card W - 2 := by
        have := congrArg Walk.length hqr; rw [Walk.length_reverse] at this; simp at this; omega
      have hw_ne : w₂ ≠ w₁ := fun heq ↦ by
        subst heq; have : s = Walk.nil := by
          cases s with
          | nil => rfl
          | cons _ r => exact ((List.nodup_cons.mp hs_path.support_nodup).1 r.end_mem_support).elim
        rw [this] at hs_len; simp at hs_len; omega
      obtain ⟨i₁, hi₁⟩ := (show w₁ ∈ Set.range nbr by rw [← hN, mem_neighborSet]; exact h₁)
      obtain ⟨i₂, hi₂⟩ := (show w₂ ∈ Set.range nbr by rw [← hN, mem_neighborSet]; exact h₂)
      have hi12 : i₁ ≠ i₂ := fun heq ↦ hw_ne (hi₂.symm.trans (heq ▸ hi₁))
      obtain ⟨i₃, hi31, hi32⟩ : ∃ i₃ : Fin 3, i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
        fin_cases i₁ <;> fin_cases i₂ <;> first | exact (hi12 rfl).elim | decide
      let H := expandVertex G₀ v₀ nbr
      let s' := liftWalkAvoiding (nbr := nbr) s hv₀_not
      have hs'_path : s'.IsPath := Walk.IsPath.mk' (List.Nodup.of_map
        (Sum.elim Subtype.val (fun _ ↦ v₀))
        (by rw [liftWalkAvoiding_support_map]; exact hs_path.support_nodup))
      have hadj32 : H.Adj (Sum.inr i₃) (Sum.inr i₂) := hi32
      have hadj2w : H.Adj (Sum.inr i₂) (Sum.inl ⟨w₂, fun h ↦ hv₀_not (h ▸ s.start_mem_support)⟩) :=
        hi₂.symm
      have hadjw1 : H.Adj (Sum.inl ⟨w₁, fun h ↦ hv₀_not (h ▸ s.end_mem_support)⟩) (Sum.inr i₁) :=
        hi₁.symm
      let tailW : H.Walk (Sum.inr i₃) (Sum.inr i₁) :=
        Walk.cons hadj32 (Walk.cons hadj2w (s'.concat hadjw1))
      have htail_path : tailW.IsPath := Walk.IsPath.mk' <| by
        rw [show tailW.support = Sum.inr i₃ :: Sum.inr i₂ :: (s'.support ++ [Sum.inr i₁]) by
          simp [tailW, Walk.support_concat], List.nodup_cons, List.nodup_cons, List.nodup_append]
        refine ⟨by simp [hi32, hi31, s', liftWalkAvoiding_support_inr_notMem],
          by simp [hi12.symm, s', liftWalkAvoiding_support_inr_notMem],
          hs'_path.support_nodup, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
        rw [List.mem_singleton] at hy; subst hy; subst hxy
        exact liftWalkAvoiding_support_inr_notMem s hv₀_not i₁ hx
      have hnot_edge : s(Sum.inr i₁, Sum.inr i₃) ∉ tailW.edges := by
        simp only [tailW, Walk.edges_cons, Walk.edges_concat, List.mem_cons, not_or]
        refine ⟨fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hi31 (by simpa using h'.1.symm))
            (fun h' ↦ hi12 (by simpa using h'.1)),
          fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ by cases h'.2) (fun h' ↦ by cases h'.1),
          fun h ↦ ?_⟩
        rw [List.concat_eq_append, List.mem_append, List.mem_singleton] at h
        rcases h with h | h
        · exact liftWalkAvoiding_support_inr_notMem s hv₀_not i₁ (s'.fst_mem_support_of_mem_edges h)
        · exact (Sym2.eq_iff.mp h).elim (fun h' ↦ by cases h'.1) (fun h' ↦ by cases h'.2)
      have hadj13 : H.Adj (Sum.inr i₁) (Sum.inr i₃) := hi31.symm
      let cyc : H.Walk (Sum.inr i₁) (Sum.inr i₁) := Walk.cons hadj13 tailW
      have hcyc_len : cyc.length = Fintype.card ({w : W // w ≠ v₀} ⊕ Fin 3) := by
        have hs'_len : s'.length = Fintype.card W - 2 :=
          (liftWalkAvoiding_length s hv₀_not).trans hs_len
        simp only [cyc, tailW, Walk.length_cons, Walk.length_concat, hs'_len,
          Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      exact ((Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
        ⟨(Walk.cons_isCycle_iff tailW _).mpr ⟨htail_path, hnot_edge⟩, hcyc_len⟩).map
          (f := φ.symm.toHom) φ.symm.bijective).isHamiltonian

/-- Every Klee-graph is Hamiltonian. -/
theorem IsKleeGraph.isHamiltonian [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsKleeGraph G) : G.IsHamiltonian := by
  have hfin_ham : ∀ {n : ℕ} {H : SimpleGraph (Fin n)}, IsKleeGraphFin H → H.IsHamiltonian := by
    intro n H hH; induction hH with
    | base hφ =>
      obtain ⟨_, _, hp⟩ := (isHamiltonian_top (α := Fin 4) (by simp)) (by simp)
      exact (hp.map (f := hφ.some.symm.toHom) hφ.some.symm.bijective).isHamiltonian
    | step _ hexp ih => exact hexp.isHamiltonian ih
  obtain ⟨_, ⟨e⟩, hfin⟩ := hG; have h4 := hfin.four_le
  obtain ⟨_, _, hp⟩ := (hfin_ham hfin) (by simp; omega)
  exact (hp.map (f := e.symm.toHom) e.symm.bijective).isHamiltonian

end TriangleExpansion

/-! ### 2. Unique 3-Edge-Coloring, Acyclic Quelling, and Circuit-Hitting -/

section ThreeEdgeColoring

variable {V W : Type*}

/-- A 3-edge-coloring (partition of `G.edgeSet` into 3 pairwise disjoint perfect matchings). -/
def IsThreeEdgePartition (G : SimpleGraph V) (M : Fin 3 → Set (Sym2 V)) : Prop :=
  (∀ i, IsPerfectMatchingSet G (M i)) ∧ Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧
    (⋃ i, M i) = G.edgeSet
lemma isThreeEdgePartition_def (G : SimpleGraph V) (M : Fin 3 → Set (Sym2 V)) :
    IsThreeEdgePartition G M =
      ((∀ i, IsPerfectMatchingSet G (M i)) ∧ Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧
        (⋃ i, M i) = G.edgeSet) := rfl
@[simp, grind =] lemma isThreeEdgePartition_iff (G : SimpleGraph V) (M : Fin 3 → Set (Sym2 V)) :
    IsThreeEdgePartition G M ↔
      (∀ i, IsPerfectMatchingSet G (M i)) ∧ Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧
        (⋃ i, M i) = G.edgeSet := Iff.rfl

private lemma sym2_map_image_edgeSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Sym2.map e '' G.edgeSet = H.edgeSet := by
  ext y; induction y using Sym2.inductionOn with
  | _ w₁ w₂ =>
    refine ⟨fun ⟨x, hx, hxe⟩ ↦ ?_, fun h ↦ ⟨s(e.symm w₁, e.symm w₂),
      e.map_adj_iff.mp (by simpa using h), by simp⟩⟩
    induction x using Sym2.inductionOn with
    | _ u v =>
      rw [Sym2.map_mk] at hxe
      rcases Sym2.eq_iff.mp hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact e.map_adj_iff.mpr (by first | exact hx | exact hx.symm)

/-- Graph isomorphisms preserve 3-edge-partitions. -/
lemma iso_isThreeEdgePartition_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {M : Fin 3 → Set (Sym2 V)} :
    IsThreeEdgePartition G M ↔ IsThreeEdgePartition H (fun i ↦ Sym2.map e '' M i) := by
  have hinj := Sym2.map.injective e.injective
  rw [isThreeEdgePartition_iff G M, isThreeEdgePartition_iff H]
  refine and_congr (forall_congr' fun _ ↦ (iso_isPerfectMatchingSet_iff e))
    (and_congr (forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      (Set.disjoint_image_iff hinj).symm) ?_)
  rw [← Set.image_iUnion, ← sym2_map_image_edgeSet e]
  exact ⟨congrArg (Sym2.map e '' ·), fun h ↦ Set.image_injective.mpr hinj h⟩

private def topFin4PM : Fin 3 → Set (Sym2 (Fin 4))
  | ⟨0, _⟩ => {s(0, 1), s(2, 3)}
  | ⟨1, _⟩ => {s(0, 2), s(1, 3)}
  | ⟨2, _⟩ => {s(0, 3), s(1, 2)}

private lemma isPerfectMatchingSet_topFin4_pair {a b c d : Fin 4}
    (hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    IsPerfectMatchingSet (⊤ : SimpleGraph (Fin 4)) {s(a, b), s(c, d)} := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hd
  refine ⟨fun e he ↦ he.elim (fun h ↦ h ▸ hab) (fun h ↦ h ▸ hcd), fun v ↦ ?_⟩
  have hstep : ∀ a' b' c' d' v' : Fin 4, a' ≠ b' → a' ≠ c' → a' ≠ d' → b' ≠ c' →
      b' ≠ d' → c' ≠ d' → v' = a' ∨ v' = b' ∨ v' = c' ∨ v' = d' := by decide
  rcases hstep a b c d v hab hac had hbc hbd hcd with rfl | rfl | rfl | rfl <;>
    (first | refine ⟨b, Or.inl rfl, ?_⟩ | refine ⟨a, Or.inl Sym2.eq_swap, ?_⟩
           | refine ⟨d, Or.inr rfl, ?_⟩ | refine ⟨c, Or.inr Sym2.eq_swap, ?_⟩) <;>
    (intro w hw; rcases hw with h | h <;> rcases Sym2.eq_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> tauto)

private lemma isThreeEdgePartition_topFin4PM :
    IsThreeEdgePartition (⊤ : SimpleGraph (Fin 4)) topFin4PM := by
  refine ⟨fun i ↦ by fin_cases i <;> exact isPerfectMatchingSet_topFin4_pair (by decide),
    fun i j hij ↦ ?_, ?_⟩
  · dsimp only; rw [Set.disjoint_left]; intro e he₁ he₂
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | (rcases he₁ with rfl | rfl <;> rcases he₂ with h | h <;> exact absurd h (by decide))
  · ext e; induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [Set.mem_iUnion, mem_edgeSet, top_adj]
      refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> rcases hi with h | h <;>
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide,
        fun hab ↦ ?_⟩
      have hstep : ∀ x y : Fin 4, x ≠ y → s(x, y) = s(0, 1) ∨ s(x, y) = s(2, 3) ∨
          s(x, y) = s(0, 2) ∨ s(x, y) = s(1, 3) ∨ s(x, y) = s(0, 3) ∨ s(x, y) = s(1, 2) := by decide
      rcases hstep a b hab with h | h | h | h | h | h <;>
        first
        | exact ⟨0, h ▸ Or.inl rfl⟩ | exact ⟨0, h ▸ Or.inr rfl⟩
        | exact ⟨1, h ▸ Or.inl rfl⟩ | exact ⟨1, h ▸ Or.inr rfl⟩
        | exact ⟨2, h ▸ Or.inl rfl⟩ | exact ⟨2, h ▸ Or.inr rfl⟩

private lemma unique_isThreeEdgePartition_top_fin4 {N : Fin 3 → Set (Sym2 (Fin 4))}
    (hN : IsThreeEdgePartition (⊤ : SimpleGraph (Fin 4)) N) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, N i = topFin4PM (σ i) := by
  have hpartner : ∀ i : Fin 3, ∃ j : Fin 3, N i = topFin4PM j := fun i ↦ by
    obtain ⟨w, hw, _⟩ := (hN.1 i).2 0
    have hw0 : w ≠ 0 := (((mem_edgeSet _).mp ((hN.1 i).1 hw)) : (0 : Fin 4) ≠ w).symm
    have hcase : ∀ (a b c : Fin 4),
        (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
        s(0, a) ∈ N i → N i = {s(0, a), s(b, c)} :=
      fun a b c ⟨ha0, hb0, hc0, hab, hac, hbc⟩ h0a ↦ by
      obtain ⟨u, hbu, _⟩ := (hN.1 i).2 b
      have hub : u ≠ b := (((mem_edgeSet _).mp ((hN.1 i).1 hbu)) : b ≠ u).symm
      have hu0 : u ≠ 0 := fun h ↦ hab ((hN.1 i).eq_of_mem_left h0a (Sym2.eq_swap ▸ (h ▸ hbu)))
      have hua : u ≠ a := fun h ↦ hb0 ((hN.1 i).eq_of_mem_left
        (Sym2.eq_swap ▸ h0a) (Sym2.eq_swap ▸ (h ▸ hbu))).symm
      have hstep : ∀ a' b' c' u' : Fin 4, a' ≠ 0 → b' ≠ 0 → c' ≠ 0 → a' ≠ b' → a' ≠ c' →
          b' ≠ c' → u' = 0 ∨ u' = a' ∨ u' = b' ∨ u' = c' := by decide
      have huc : u = c := by
        rcases hstep a b c u ha0 hb0 hc0 hab hac hbc with rfl | rfl | rfl | rfl <;>
          first | exact (hu0 rfl).elim | exact (hua rfl).elim | exact (hub rfl).elim | rfl
      have hbc_mem : s(b, c) ∈ N i := huc ▸ hbu
      ext e; induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hxy ↦ ?_, fun h ↦ h.elim (· ▸ h0a) (· ▸ hbc_mem)⟩
        rcases hstep a b c x ha0 hb0 hc0 hab hac hbc with rfl | rfl | rfl | rfl
        · left; rw [(hN.1 i).eq_of_mem_left hxy h0a]
        · left; rw [(hN.1 i).eq_of_mem_left hxy (Sym2.eq_swap ▸ h0a), Sym2.eq_swap]
        · right; rw [(hN.1 i).eq_of_mem_left hxy hbc_mem]
        · right; rw [(hN.1 i).eq_of_mem_left hxy (Sym2.eq_swap ▸ hbc_mem), Sym2.eq_swap]
    fin_cases w
    · exact (hw0 rfl).elim
    · exact ⟨0, hcase 1 2 3 (by decide) hw⟩
    · exact ⟨1, hcase 2 1 3 (by decide) hw⟩
    · exact ⟨2, hcase 3 1 2 (by decide) hw⟩
  choose f hf using hpartner
  have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ by
    by_contra hne
    have hdisj : Disjoint (N i₁) (N i₂) := hN.2.1 hne
    rw [hf i₁, hf i₂, heq, disjoint_self] at hdisj
    have hne : (topFin4PM (f i₂)).Nonempty := by
      generalize f i₂ = k
      fin_cases k <;> exact ⟨_, Or.inl rfl⟩
    exact hne.ne_empty hdisj
  exact ⟨Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩, hf⟩

private def expandPMRel {v₀ : W} (nbr : Fin 3 → W) (P : Set (Sym2 W)) (k : Fin 3) :
    ({w : W // w ≠ v₀} ⊕ Fin 3) → ({w : W // w ≠ v₀} ⊕ Fin 3) → Prop
  | Sum.inl x, Sum.inl y => s(x.1, y.1) ∈ P
  | Sum.inl x, Sum.inr i => i = k ∧ x.1 = nbr k
  | Sum.inr i, Sum.inl x => i = k ∧ x.1 = nbr k
  | Sum.inr i, Sum.inr j => (i = k + 1 ∧ j = k + 2) ∨ (i = k + 2 ∧ j = k + 1)

private lemma expandPMRel_symm {v₀ : W} (nbr : Fin 3 → W) (P : Set (Sym2 W)) (k : Fin 3) :
    ∀ a b, expandPMRel (v₀ := v₀) nbr P k a b = expandPMRel (v₀ := v₀) nbr P k b a := by
  rintro (x | i) (y | j) <;> simp [expandPMRel, Sym2.eq_swap, or_comm, and_comm]

private def expandPM {v₀ : W} (nbr : Fin 3 → W) (P : Set (Sym2 W)) (k : Fin 3) :
    Set (Sym2 ({w : W // w ≠ v₀} ⊕ Fin 3)) :=
  {e | Sym2.lift ⟨expandPMRel nbr P k, expandPMRel_symm nbr P k⟩ e}

private lemma isPerfectMatchingSet_expandPM {G₀ : SimpleGraph W} {v₀ : W} {nbr : Fin 3 → W}
    (hN : G₀.neighborSet v₀ = Set.range nbr) {P : Set (Sym2 W)} (hP : IsPerfectMatchingSet G₀ P)
    {k : Fin 3} (hk : s(v₀, nbr k) ∈ P) :
    IsPerfectMatchingSet (expandVertex G₀ v₀ nbr) (expandPM nbr P k) := by
  refine ⟨fun e he ↦ ?_, fun z ↦ ?_⟩
  · induction e using Sym2.inductionOn with
    | _ a b =>
      rcases a with x | i <;> rcases b with y | j
      · exact hP.1 he
      · exact (he.1 ▸ he.2 : x.1 = nbr j)
      · exact (he.1 ▸ he.2 : y.1 = nbr i)
      · change i ≠ j; exact (by decide : ∀ k' i' j' : Fin 3,
          (i' = k' + 1 ∧ j' = k' + 2) ∨ (i' = k' + 2 ∧ j' = k' + 1) → i' ≠ j') k i j he
  · rcases z with x | i
    · by_cases hxk : x.1 = nbr k
      · refine ⟨Sum.inr k, ⟨rfl, hxk⟩, fun w hw ↦ ?_⟩
        rcases w with y | j
        · exact (y.2 (hP.eq_of_mem_left (hxk ▸ hw) (Sym2.eq_swap ▸ hk))).elim
        · rw [hw.1]
      · obtain ⟨y, hxy, hy_uniq⟩ := hP.2 x.1
        have hy_ne : y ≠ v₀ := fun hy0 ↦ hxk (hP.eq_of_mem_left (Sym2.eq_swap ▸ (hy0 ▸ hxy)) hk)
        refine ⟨Sum.inl ⟨y, hy_ne⟩, hxy, fun w hw ↦ ?_⟩
        rcases w with y' | j
        · exact congrArg Sum.inl (Subtype.ext (hy_uniq y'.1 hw))
        · exact (hxk hw.2).elim
    · by_cases hik : i = k
      · subst hik; refine ⟨Sum.inl ⟨nbr i, nbr_ne_v₀ hN i⟩, ⟨rfl, rfl⟩, fun w hw ↦ ?_⟩
        rcases w with y | j
        · exact congrArg Sum.inl (Subtype.ext hw.2)
        · exact ((by decide : ∀ i' j' : Fin 3,
            ¬((i' = i' + 1 ∧ j' = i' + 2) ∨ (i' = i' + 2 ∧ j' = i' + 1))) i j hw).elim
      · rcases (by decide : ∀ x y : Fin 3, y ≠ x → y = x + 1 ∨ y = x + 2) k i hik with rfl | rfl
        · refine ⟨Sum.inr (k + 2), Or.inl ⟨rfl, rfl⟩, fun w hw ↦ ?_⟩
          rcases w with y | j
          · exact (hik hw.1).elim
          · exact congrArg Sum.inr (hw.elim (fun ⟨_, h⟩ ↦ h) fun ⟨h', _⟩ ↦
              absurd h' ((by decide : ∀ k' : Fin 3, ¬ k' + 1 = k' + 2) k))
        · refine ⟨Sum.inr (k + 1), Or.inr ⟨rfl, rfl⟩, fun w hw ↦ ?_⟩
          rcases w with y | j
          · exact (hik hw.1).elim
          · exact congrArg Sum.inr (hw.elim (fun ⟨h', _⟩ ↦
              absurd h' ((by decide : ∀ k' : Fin 3, ¬ k' + 2 = k' + 1) k)) fun ⟨_, h⟩ ↦ h)

private lemma exists_isThreeEdgePartition_expandVertex {G₀ : SimpleGraph W} {v₀ : W}
    {nbr : Fin 3 → W} (hN : G₀.neighborSet v₀ = Set.range nbr)
    {M₀ : Fin 3 → Set (Sym2 W)} (hM₀ : IsThreeEdgePartition G₀ M₀) :
    ∃ M : Fin 3 → Set (Sym2 ({w : W // w ≠ v₀} ⊕ Fin 3)),
      IsThreeEdgePartition (expandVertex G₀ v₀ nbr) M := by
  have hk_ex : ∀ i : Fin 3, ∃ k : Fin 3, s(v₀, nbr k) ∈ M₀ i := fun i ↦ by
    obtain ⟨w, hw, _⟩ := (hM₀.1 i).2 v₀
    obtain ⟨k, rfl⟩ := (show w ∈ Set.range nbr by rw [← hN, mem_neighborSet]; exact (hM₀.1 i).1 hw)
    exact ⟨k, hw⟩
  choose ρ hρ using hk_ex
  have hρ_inj : Function.Injective ρ := fun i j hij ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hM₀.2.1 hne) (hρ i) (hij ▸ hρ j)
  have hρ_surj : Function.Surjective ρ := Finite.injective_iff_surjective.mp hρ_inj
  refine ⟨fun i ↦ expandPM nbr (M₀ i) (ρ i),
    fun i ↦ isPerfectMatchingSet_expandPM hN (hM₀.1 i) (hρ i), fun i j hij ↦ ?_, ?_⟩
  · dsimp only; rw [Set.disjoint_left]; intro e he₁ he₂
    induction e using Sym2.inductionOn with
    | _ a b =>
      rcases a with x | k <;> rcases b with y | l
      · exact Set.disjoint_left.mp (hM₀.2.1 hij) he₁ he₂
      · exact hij (hρ_inj (he₁.1.symm.trans he₂.1))
      · exact hij (hρ_inj (he₁.1.symm.trans he₂.1))
      · have hpair : ∀ a b c d : Fin 3,
            ((c = a + 1 ∧ d = a + 2) ∨ (c = a + 2 ∧ d = a + 1)) →
            ((c = b + 1 ∧ d = b + 2) ∨ (c = b + 2 ∧ d = b + 1)) → a = b := by decide
        exact hij (hρ_inj (hpair (ρ i) (ρ j) k l he₁ he₂))
  · ext e; induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [Set.mem_iUnion, mem_edgeSet]
      refine ⟨fun ⟨i, hi⟩ ↦ (isPerfectMatchingSet_expandPM hN (hM₀.1 i) (hρ i)).1 hi,
        fun hab ↦ ?_⟩
      rcases a with x | k <;> rcases b with y | l
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by rw [hM₀.2.2]; exact hab : s(x.1, y.1) ∈ ⋃ i, M₀ i)
        exact ⟨i, hi⟩
      · obtain ⟨i, hi⟩ := hρ_surj l; exact ⟨i, ⟨hi.symm, hi ▸ hab⟩⟩
      · obtain ⟨i, hi⟩ := hρ_surj k; exact ⟨i, ⟨hi.symm, hi ▸ hab⟩⟩
      · have hex : ∀ k' l' : Fin 3, k' ≠ l' → ∃ m : Fin 3,
            (k' = m + 1 ∧ l' = m + 2) ∨ (k' = m + 2 ∧ l' = m + 1) := by decide
        obtain ⟨m, hm⟩ := hex k l hab; obtain ⟨i, hi⟩ := hρ_surj m; exact ⟨i, hi ▸ hm⟩

private lemma contract_isThreeEdgePartition_expandVertex {G₀ : SimpleGraph W} {v₀ : W}
    {nbr : Fin 3 → W} (hinj : Function.Injective nbr) (hN : G₀.neighborSet v₀ = Set.range nbr)
    {N : Fin 3 → Set (Sym2 ({w : W // w ≠ v₀} ⊕ Fin 3))}
    (hN_part : IsThreeEdgePartition (expandVertex G₀ v₀ nbr) N) :
    ∃ (π : Equiv.Perm (Fin 3)) (N₀ : Fin 3 → Set (Sym2 W)),
      IsThreeEdgePartition G₀ N₀ ∧ (∀ i, s(v₀, nbr (π i)) ∈ N₀ i) ∧
        ∀ i, N i = expandPM nbr (N₀ i) (π i) := by
  classical
  have hfin3 : ∀ x y : Fin 3, y ≠ x → y = x + 1 ∨ y = x + 2 := by decide
  have htri_ex : ∀ k : Fin 3, ∃ i : Fin 3, s(Sum.inr (k + 1), Sum.inr (k + 2)) ∈ N i := fun k ↦
    Set.mem_iUnion.mp (by rw [hN_part.2.2]; exact (by fin_cases k <;> decide : k + 1 ≠ k + 2))
  choose f hf using htri_ex
  have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by
    by_contra hne
    have h1' : ∀ a b : Fin 3, a ≠ b → s(a + 1, a + 2) = s(-(a + b), b) := by decide
    have h2' : ∀ a b : Fin 3, a ≠ b → s(b + 1, b + 2) = s(-(a + b), a) := by decide
    have h1'' : s(Sum.inr (k₁ + 1), Sum.inr (k₁ + 2)) =
        (s(Sum.inr (-(k₁ + k₂)), Sum.inr k₂) : Sym2 ({w : W // w ≠ v₀} ⊕ Fin 3)) :=
      congrArg (Sym2.map Sum.inr) (h1' k₁ k₂ hne)
    have h2'' : s(Sum.inr (k₂ + 1), Sum.inr (k₂ + 2)) =
        (s(Sum.inr (-(k₁ + k₂)), Sum.inr k₁) : Sym2 ({w : W // w ≠ v₀} ⊕ Fin 3)) :=
      congrArg (Sym2.map Sum.inr) (h2' k₁ k₂ hne)
    exact hne (Sum.inr.inj
      ((hN_part.1 (f k₁)).eq_of_mem_left (h1'' ▸ hf k₁) (h2'' ▸ (heq ▸ hf k₂)))).symm
  let eqf : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  let π : Equiv.Perm (Fin 3) := eqf.symm
  have htri_mem : ∀ i : Fin 3, s(Sum.inr (π i + 1), Sum.inr (π i + 2)) ∈ N i := fun i ↦ by
    have h1 := hf (π i); have h2 : f (π i) = i := eqf.apply_symm_apply i; rwa [h2] at h1
  have hext_mem : ∀ i : Fin 3, s(Sum.inl ⟨nbr (π i), nbr_ne_v₀ hN (π i)⟩, Sum.inr (π i)) ∈ N i :=
    fun i ↦ by
      obtain ⟨w, hw, _⟩ := (hN_part.1 i).2 (Sum.inr (π i))
      rcases w with x | j
      · have hx : x = ⟨nbr (π i), nbr_ne_v₀ hN (π i)⟩ :=
          Subtype.ext ((mem_edgeSet _).mp ((hN_part.1 i).1 hw))
        rw [Sym2.eq_swap, hx] at hw; exact hw
      · rcases hfin3 (π i) j (((mem_edgeSet _).mp ((hN_part.1 i).1 hw)) : π i ≠ j).symm with
          rfl | rfl
        · exact absurd (Sum.inr.inj ((hN_part.1 i).eq_of_mem_left
            (Sym2.eq_swap ▸ hw) (htri_mem i))) ((by decide : ∀ x : Fin 3, ¬ x = x + 2) (π i))
        · exact absurd (Sum.inr.inj ((hN_part.1 i).eq_of_mem_left
            (Sym2.eq_swap ▸ hw) (Sym2.eq_swap ▸ htri_mem i)))
            ((by decide : ∀ x : Fin 3, ¬ x = x + 1) (π i))
  let rel : Fin 3 → W → W → Prop := fun i a b ↦
    if ha : a = v₀ then b = nbr (π i) else if hb : b = v₀ then a = nbr (π i)
    else s(Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩) ∈ N i
  have rel_symm : ∀ i a b, rel i a b = rel i b a := fun i a b ↦ by
    by_cases ha : a = v₀ <;> by_cases hb : b = v₀ <;>
      simp [rel, ha, hb, (nbr_ne_v₀ hN (π i)).symm, Sym2.eq_swap]
  let N₀ : Fin 3 → Set (Sym2 W) := fun i ↦ {e | Sym2.lift ⟨rel i, rel_symm i⟩ e}
  have hN_eq : ∀ i, N i = expandPM nbr (N₀ i) (π i) := fun i ↦ by
    have hmix : ∀ (x : {w : W // w ≠ v₀}) (l : Fin 3),
        s(Sum.inl x, Sum.inr l) ∈ N i ↔ l = π i ∧ x.1 = nbr (π i) := fun x l ↦
      ⟨fun he ↦ by
          have hkl : l = π i := by
            by_contra hne; rcases hfin3 (π i) l hne with rfl | rfl
            · cases (hN_part.1 i).eq_of_mem_left (Sym2.eq_swap ▸ he) (htri_mem i)
            · cases (hN_part.1 i).eq_of_mem_left (Sym2.eq_swap ▸ he) (Sym2.eq_swap ▸ htri_mem i)
          subst hkl; exact ⟨rfl, (mem_edgeSet _).mp ((hN_part.1 i).1 he)⟩,
        fun ⟨hl, hx⟩ ↦ by
          subst hl
          rw [show x = ⟨nbr (π i), nbr_ne_v₀ hN (π i)⟩ from Subtype.ext hx]; exact hext_mem i⟩
    ext e; induction e using Sym2.inductionOn with
    | _ a b =>
      rcases a with x | k <;> rcases b with y | l
      · simp [N₀, rel, x.2, y.2, expandPM, expandPMRel]
      · exact hmix x l
      · rw [Sym2.eq_swap]; exact hmix y k
      · refine ⟨fun he ↦ ?_, fun h ↦ by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact htri_mem i
            · exact Sym2.eq_swap ▸ htri_mem i⟩
        have hne : k ≠ l := (hN_part.1 i).1 he
        have hk : k ≠ π i := fun h ↦ by
          subst h; cases (hN_part.1 i).eq_of_mem_left he (Sym2.eq_swap ▸ hext_mem i)
        have hl : l ≠ π i := fun h ↦ by
          subst h; cases (hN_part.1 i).eq_of_mem_left (Sym2.eq_swap ▸ he)
            (Sym2.eq_swap ▸ hext_mem i)
        exact (by decide : ∀ x k' l' : Fin 3, k' ≠ l' → k' ≠ x → l' ≠ x →
          (k' = x + 1 ∧ l' = x + 2) ∨ (k' = x + 2 ∧ l' = x + 1)) (π i) k l hne hk hl
  have hN₀_pm : ∀ i, IsPerfectMatchingSet G₀ (N₀ i) := fun i ↦ by
    refine ⟨fun e he ↦ ?_, fun w ↦ ?_⟩
    · induction e using Sym2.inductionOn with
      | _ a b =>
        change rel i a b at he
        by_cases ha : a = v₀ <;> by_cases hb : b = v₀
        · subst ha hb
          exact (nbr_ne_v₀ hN (π i) (by simpa [rel] using he : b = nbr (π i)).symm).elim
        · subst ha; change G₀.Adj a b; rw [← mem_neighborSet, hN]
          exact ⟨π i, (by simpa [rel] using he : b = nbr (π i)).symm⟩
        · subst hb; change G₀.Adj a b; rw [(by simpa [rel, ha] using he : a = nbr (π i))]
          exact ((by rw [← mem_neighborSet, hN]; exact ⟨π i, rfl⟩ :
            G₀.Adj b (nbr (π i)))).symm
        · simp only [rel, ha, hb, ↓reduceDIte] at he; exact (hN_part.1 i).1 he
    · by_cases hw : w = v₀
      · subst hw; refine ⟨nbr (π i), by simp [N₀, rel], fun u hu ↦ by simpa [N₀, rel] using hu⟩
      · by_cases hwn : w = nbr (π i)
        · subst hwn; refine ⟨v₀, by simp [N₀, rel, hw], fun u hu ↦ ?_⟩
          by_cases hu0 : u = v₀
          · exact hu0
          · cases (hN_part.1 i).eq_of_mem_left
              (show s(Sum.inl ⟨nbr (π i), hw⟩, Sum.inl ⟨u, hu0⟩) ∈ N i by
                simpa [N₀, rel, hw, hu0] using hu) (hext_mem i)
        · obtain ⟨z, hz, hz_uniq⟩ := (hN_part.1 i).2 (Sum.inl ⟨w, hw⟩)
          rcases z with y | k
          · refine ⟨y.1, by simp [N₀, rel, hw, y.2, hz], fun u hu ↦ ?_⟩
            by_cases hu0 : u = v₀
            · subst hu0; exact (hwn (by simpa [N₀, rel, hw] using hu)).elim
            · exact congrArg Subtype.val (Sum.inl.inj (hz_uniq (Sum.inl ⟨u, hu0⟩)
                (by simpa [N₀, rel, hw, hu0] using hu)))
          · have hmem : s(Sum.inl ⟨w, hw⟩, Sum.inr k) ∈ expandPM nbr (N₀ i) (π i) :=
              hN_eq i ▸ hz
            exact (hwn (hmem.1 ▸ ((hN_part.1 i).1 hz : w = nbr k))).elim
  refine ⟨π, N₀, ⟨hN₀_pm, fun i j hij ↦ ?_, ?_⟩, fun i ↦ by simp [N₀, rel], hN_eq⟩
  · dsimp only; rw [Set.disjoint_left]; intro e he₁ he₂
    induction e using Sym2.inductionOn with
    | _ a b =>
      change rel i a b at he₁; change rel j a b at he₂
      by_cases ha : a = v₀ <;> by_cases hb : b = v₀
      · subst ha hb
        exact (nbr_ne_v₀ hN (π i) (by simpa [rel] using he₁ : b = nbr (π i)).symm).elim
      · subst ha; exact hij (π.injective (hinj ((by simpa [rel] using he₁ :
          b = nbr (π i)).symm.trans (by simpa [rel] using he₂))))
      · subst hb; exact hij (π.injective (hinj ((by simpa [rel, ha] using he₁ :
          a = nbr (π i)).symm.trans (by simpa [rel, ha] using he₂))))
      · exact Set.disjoint_left.mp (hN_part.2.1 hij)
          (by simpa [rel, ha, hb] using he₁) (by simpa [rel, ha, hb] using he₂)
  · ext e; induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [Set.mem_iUnion, mem_edgeSet]
      refine ⟨fun ⟨i, hi⟩ ↦ (hN₀_pm i).1 hi, fun hab ↦ ?_⟩
      by_cases ha : a = v₀
      · subst ha; obtain ⟨k, rfl⟩ := (show b ∈ Set.range nbr by rw [← hN]; exact hab)
        exact ⟨π.symm k, by simp [N₀, rel]⟩
      · by_cases hb : b = v₀
        · subst hb; obtain ⟨k, rfl⟩ := (show a ∈ Set.range nbr by rw [← hN]; exact hab.symm)
          exact ⟨π.symm k, by simp [N₀, rel, ha]⟩
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
            (by rw [hN_part.2.2]; exact hab : s(Sum.inl ⟨a, ha⟩, Sum.inl ⟨b, hb⟩) ∈ ⋃ i, N i)
          exact ⟨i, by simp [N₀, rel, ha, hb, hi]⟩

private lemma IsKleeGraphFin.exists_unique_isThreeEdgePartition {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : IsKleeGraphFin G) :
    (∃ M : Fin 3 → Set (Sym2 (Fin n)), IsThreeEdgePartition G M) ∧
    (∀ M N : Fin 3 → Set (Sym2 (Fin n)), IsThreeEdgePartition G M → IsThreeEdgePartition G N →
      ∃ σ : Equiv.Perm (Fin 3), ∀ i, N i = M (σ i)) := by
  induction hG with
  | base hφ =>
    obtain ⟨φ⟩ := hφ
    refine ⟨⟨fun i ↦ Sym2.map φ.symm '' topFin4PM i,
        (iso_isThreeEdgePartition_iff φ.symm).mp isThreeEdgePartition_topFin4PM⟩,
      fun M N hM hN ↦ ?_⟩
    obtain ⟨σ₁, hσ₁⟩ :=
      unique_isThreeEdgePartition_top_fin4 ((iso_isThreeEdgePartition_iff φ).mp hM)
    obtain ⟨σ₂, hσ₂⟩ :=
      unique_isThreeEdgePartition_top_fin4 ((iso_isThreeEdgePartition_iff φ).mp hN)
    exact ⟨σ₂.trans σ₁.symm, fun i ↦ Set.image_injective.mpr (Sym2.map.injective φ.injective)
      (by simp only [Equiv.trans_apply, hσ₂ i, hσ₁, Equiv.apply_symm_apply])⟩
  | step _ hexp ih =>
    obtain ⟨v₀, nbr, hinj, hN, ⟨φ⟩⟩ := hexp; obtain ⟨⟨M₀, hM₀⟩, huniq₀⟩ := ih
    obtain ⟨M', hM'⟩ := exists_isThreeEdgePartition_expandVertex hN hM₀
    refine ⟨⟨fun i ↦ Sym2.map φ.symm '' M' i, (iso_isThreeEdgePartition_iff φ.symm).mp hM'⟩,
      fun M N hM hN_p ↦ ?_⟩
    obtain ⟨π₁, M₁, hM₁, hM₁v, hM₁eq⟩ :=
      contract_isThreeEdgePartition_expandVertex hinj hN ((iso_isThreeEdgePartition_iff φ).mp hM)
    obtain ⟨π₂, N₁, hN₁, hN₁v, hN₁eq⟩ :=
      contract_isThreeEdgePartition_expandVertex hinj hN ((iso_isThreeEdgePartition_iff φ).mp hN_p)
    obtain ⟨σ, hσ⟩ := huniq₀ M₁ N₁ hM₁ hN₁
    refine ⟨σ, fun i ↦ Set.image_injective.mpr (Sym2.map.injective φ.injective) ?_⟩
    rw [hN₁eq i, hM₁eq (σ i), hσ i, hinj ((hN₁.1 i).eq_of_mem_left (hN₁v i) (hσ i ▸ hM₁v (σ i)))]

/-- Every Klee-graph admits a partition of its edge set into three pairwise disjoint perfect
matchings. -/
theorem IsKleeGraph.exists_isThreeEdgePartition [Fintype V] {G : SimpleGraph V}
    (hG : IsKleeGraph G) : ∃ M : Fin 3 → Set (Sym2 V), IsThreeEdgePartition G M := by
  obtain ⟨_, ⟨e⟩, hfin⟩ := hG; obtain ⟨M', hM'⟩ := hfin.exists_unique_isThreeEdgePartition.1
  exact ⟨fun i ↦ Sym2.map e.symm '' M' i, (iso_isThreeEdgePartition_iff e.symm).mp hM'⟩

/-- The partition of the edge set of a Klee-graph into three pairwise disjoint perfect matchings
is unique up to permutation of the three matchings. -/
theorem IsKleeGraph.unique_isThreeEdgePartition [Fintype V] {G : SimpleGraph V}
    (hG : IsKleeGraph G) {M N : Fin 3 → Set (Sym2 V)}
    (hM : IsThreeEdgePartition G M) (hN : IsThreeEdgePartition G N) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, N i = M (σ i) := by
  obtain ⟨_, ⟨e⟩, hfin⟩ := hG
  obtain ⟨σ, hσ⟩ := hfin.exists_unique_isThreeEdgePartition.2
    (fun i ↦ Sym2.map e '' M i) (fun i ↦ Sym2.map e '' N i)
    ((iso_isThreeEdgePartition_iff e).mp hM) ((iso_isThreeEdgePartition_iff e).mp hN)
  exact ⟨σ, fun i ↦ Set.image_injective.mpr (Sym2.map.injective e.injective) (hσ i)⟩

/-- Every Klee-graph admits two perfect matchings whose union leaves an acyclic spanning
subgraph. -/
theorem IsKleeGraph.exists_two_perfectMatchingSets_acyclic [Fintype V] {G : SimpleGraph V}
    (hG : IsKleeGraph G) :
    ∃ M₁ M₂ : Set (Sym2 V), IsPerfectMatchingSet G M₁ ∧ IsPerfectMatchingSet G M₂ ∧
      (G.deleteEdges (M₁ ∪ M₂)).IsAcyclic := by
  obtain ⟨M, hM⟩ := hG.exists_isThreeEdgePartition
  refine ⟨M 0, M 1, hM.1 0, hM.1 1, fun {u} c hc ↦ ?_⟩
  have hmem2 : ∀ {a b : V}, (G.deleteEdges (M 0 ∪ M 1)).Adj a b → s(a, b) ∈ M 2 :=
    fun {a b} hab ↦ by
      obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp hab
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hM.2.2.symm ▸ hadj : s(a, b) ∈ ⋃ i, M i)
      fin_cases i
      · exact (hnot (Or.inl hi)).elim
      · exact (hnot (Or.inr hi)).elim
      · exact hi
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ v _ hab q =>
    cases q with
    | nil => exact hab.ne rfl
    | @cons _ w _ hbc _ =>
      have huw : u = w := (hM.1 2).eq_of_mem_left (Sym2.eq_swap ▸ hmem2 hab) (hmem2 hbc)
      exact ((Walk.cons_isCycle_iff _ hab).mp hc).2
        (by rw [Walk.edges_cons, List.mem_cons]; left; rw [huw, Sym2.eq_swap])

/-- For any collection of pairwise vertex-disjoint circuits in a Klee-graph, there exists a
perfect matching intersecting every circuit in the collection. -/
theorem IsKleeGraph.exists_perfectMatchingSet_hitting [Fintype V] {G : SimpleGraph V}
    (hG : IsKleeGraph G) (𝒞 : Set (SimpleCycle G)) (h𝒞 : IsDisjointCircuitCollection G 𝒞) :
    ∃ M : Set (Sym2 V), IsPerfectMatchingSet G M ∧ ∀ C ∈ 𝒞, ∃ f ∈ M, f ∈ C.edges := by
  classical
  exact hG.isCubic.exists_perfectMatchingSet_hitting_of_isHamiltonian hG.isHamiltonian 𝒞 h𝒞

end ThreeEdgeColoring

/-! ### 3. Triangles in Klee-Graphs -/

section Triangles

variable {V W : Type*}

@[simp] lemma cycleMap_cycleMap_symm {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (C : SimpleCycle H) : cycleMap e (cycleMap e.symm C) = C :=
  cycleMap_symm_cycleMap e.symm C

/-- Graph isomorphisms preserve the number of triangles. -/
lemma iso_ncard_triangles_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    {C : SimpleCycle G | C.length = 3}.ncard = {C : SimpleCycle H | C.length = 3}.ncard := by
  have hinj : Function.Injective (cycleMap e) := fun C₁ C₂ h ↦ by
    have := congrArg (cycleMap e.symm) h; simpa using this
  have himg : cycleMap e '' {C : SimpleCycle G | C.length = 3} =
      {C : SimpleCycle H | C.length = 3} := by
    ext C; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨C₀, hlen, heq⟩ ↦ heq ▸ (by simpa using hlen),
      fun hlen ↦ ⟨cycleMap e.symm C, by simpa using hlen, by simp⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ hinj]

/-- Graph isomorphisms preserve pairwise vertex-disjointness of triangles. -/
lemma iso_pairwise_disjoint_triangles_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    ({C : SimpleCycle G | C.length = 3}.Pairwise
        fun T₁ T₂ ↦ Disjoint (cycleVerts T₁) (cycleVerts T₂)) ↔
      ({C : SimpleCycle H | C.length = 3}.Pairwise
        fun T₁ T₂ ↦ Disjoint (cycleVerts T₁) (cycleVerts T₂)) := by
  refine ⟨fun h T₁ hT₁ T₂ hT₂ hne ↦ ?_, fun h T₁ hT₁ T₂ hT₂ hne ↦ ?_⟩
  · have hdisj := h (show (cycleMap e.symm T₁).length = 3 by simpa using hT₁)
      (show (cycleMap e.symm T₂).length = 3 by simpa using hT₂)
      (fun h' ↦ hne (by simpa using congrArg (cycleMap e) h'))
    simpa [cycleVerts_cycleMap, Set.disjoint_image_iff e.symm.injective] using hdisj
  · have hdisj := h (show (cycleMap e T₁).length = 3 by simpa using hT₁)
      (show (cycleMap e T₂).length = 3 by simpa using hT₂)
      (fun h' ↦ hne (by simpa using congrArg (cycleMap e.symm) h'))
    simpa [cycleVerts_cycleMap, Set.disjoint_image_iff e.injective] using hdisj

private lemma simpleCycle_verts_of_edges_three {G : SimpleGraph V} {T : SimpleCycle G}
    {a b c : V} (he : ∀ e, e ∈ T.edges ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a)) :
    (cycleVerts T) = {a, b, c} := by
  ext v; simp only [mem_cycleVerts_iff, he, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨e, h, hve⟩ ↦ by rcases h with rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hve <;>
      tauto,
    by rintro (rfl | rfl | rfl)
       · exact ⟨_, Or.inl rfl, Sym2.mem_mk_left _ _⟩
       · exact ⟨_, Or.inl rfl, Sym2.mem_mk_right _ _⟩
       · exact ⟨_, Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _⟩⟩

/-- Three pairwise adjacent vertices determine a 3-cycle with explicit edges and vertex set. -/
lemma cycle_of_three_adj {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ T : SimpleCycle G, T.length = 3 ∧
      (∀ e, e ∈ T.edges ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a)) ∧
        cycleVerts T = {a, b, c} := by
  classical
  let w : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, by simp [w], by simp [w, hab.ne.symm, hbc.ne, hca.ne]⟩
    simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hab.ne h'.1) (fun h' ↦ hca.ne.symm h'.1),
      fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hca.ne.symm h'.1) (fun h' ↦ hbc.ne h'.2)⟩,
      fun h ↦ (Sym2.eq_iff.mp h).elim (fun h' ↦ hbc.ne h'.1) (fun h' ↦ hab.ne h'.1.symm)⟩
  let T : SimpleCycle G := SimpleCycle.ofWalk w hw_cyc
  have he : ∀ e, e ∈ T.edges ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a) := fun e ↦ by
    simp [T, w, SimpleCycle.mem_edges_ofWalk_iff]
  exact ⟨T, by simp [T, w], he, simpleCycle_verts_of_edges_three he⟩

/-- Every 3-cycle is spanned by three pairwise adjacent vertices. -/
lemma cycle_exists_three_vertices_of_length_three {G : SimpleGraph V} {T : SimpleCycle G}
    (hT : T.length = 3) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      (∀ e, e ∈ T.edges ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a)) ∧
        cycleVerts T = {a, b, c} := by
  classical
  obtain ⟨a, c, hc, rfl⟩ := T.exists_ofWalk_eq; rw [SimpleCycle.length_ofWalk] at hT
  match c with
  | @Walk.cons _ _ _ b _ hab (@Walk.cons _ _ _ d _ hbc (.cons hca .nil)) =>
    have he : ∀ e, e ∈ (SimpleCycle.ofWalk (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil)))
        hc).edges ↔ e = s(a, b) ∨ e = s(b, d) ∨ e = s(d, a) := fun e ↦ by
      simp [SimpleCycle.mem_edges_ofWalk_iff]
    exact ⟨a, b, d, hab, hbc, hca, he, simpleCycle_verts_of_edges_three he⟩
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil)
  | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp at hT

/-- Two 3-cycles with the same vertex set are equal. -/
lemma cycle_ext_of_verts_eq_of_length_three {G : SimpleGraph V} {T₁ T₂ : SimpleCycle G}
    (hT₁ : T₁.length = 3) (hT₂ : T₂.length = 3) (hverts : cycleVerts T₁ = cycleVerts T₂) :
    T₁ = T₂ := by
  classical
  obtain ⟨a, b, c, hab, hbc, hca, he₁, hv₁⟩ := cycle_exists_three_vertices_of_length_three hT₁
  obtain ⟨x, y, z, _, _, _, he₂, hv₂⟩ := cycle_exists_three_vertices_of_length_three hT₂
  have hmem : ∀ v ∈ ({a, b, c} : Set V), v = x ∨ v = y ∨ v = z := fun v hv ↦ by
    have : v ∈ ({x, y, z} : Set V) := hv₂ ▸ hverts ▸ hv₁.symm ▸ hv; simpa using this
  have hedge : ∀ {u v : V}, u ≠ v → (u = x ∨ u = y ∨ u = z) → (v = x ∨ v = y ∨ v = z) →
      s(u, v) = s(x, y) ∨ s(u, v) = s(y, z) ∨ s(u, v) = s(z, x) := by
    rintro u v huv (rfl | rfl | rfl) (rfl | rfl | rfl) <;>
      first
      | exact (huv rfl).elim
      | exact Or.inl rfl | exact Or.inl Sym2.eq_swap
      | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap)
      | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
  have hsub₁ : T₁.edges ⊆ T₂.edges := fun e he ↦ by
    rw [he₁] at he; rw [he₂]
    rcases he with rfl | rfl | rfl
    · exact hedge hab.ne (hmem a (by simp)) (hmem b (by simp))
    · exact hedge hbc.ne (hmem b (by simp)) (hmem c (by simp))
    · exact hedge hca.ne (hmem c (by simp)) (hmem a (by simp))
  exact SimpleCycle.ext (Finset.eq_of_subset_of_card_le hsub₁
    (by rw [← SimpleCycle.length_def, ← SimpleCycle.length_def, hT₁, hT₂]))

/-- **Triangle characterization under vertex-to-triangle expansion**: every triangle of
`expandVertex G₀ v₀ nbr` is either the new triangle `{Sum.inr 0, Sum.inr 1, Sum.inr 2}` or the
lift of a triangle of `G₀` avoiding `v₀`, and conversely every triangle of `G₀` avoiding `v₀`
lifts uniquely to a triangle of `expandVertex G₀ v₀ nbr`. -/
theorem expandVertex_triangle_characterization {G₀ : SimpleGraph W}
    {v₀ : W} {nbr : Fin 3 → W} (hinj : Function.Injective nbr) :
    (∀ T : SimpleCycle (expandVertex G₀ v₀ nbr), T.length = 3 →
      (cycleVerts T) = Set.range Sum.inr ∨
        ∃ T₀ : SimpleCycle G₀, T₀.length = 3 ∧ v₀ ∉ (cycleVerts T₀) ∧
          (cycleVerts T) = (fun x : {w : W // w ≠ v₀} ↦ Sum.inl x) '' {x | x.1 ∈ cycleVerts T₀}) ∧
    (∀ T₀ : SimpleCycle G₀, T₀.length = 3 → v₀ ∉ (cycleVerts T₀) →
      ∃! T : SimpleCycle (expandVertex G₀ v₀ nbr), T.length = 3 ∧
        (cycleVerts T) = (fun x : {w : W // w ≠ v₀} ↦ Sum.inl x) '' {x | x.1 ∈ cycleVerts T₀}) := by
  classical
  let H := expandVertex G₀ v₀ nbr
  have hverts_lift : ∀ {a b c : {w : W // w ≠ v₀}},
      ({Sum.inl a, Sum.inl b, Sum.inl c} : Set ({w : W // w ≠ v₀} ⊕ Fin 3)) =
        (fun x : {w : W // w ≠ v₀} ↦ Sum.inl x) '' {x | x.1 ∈ ({a.1, b.1, c.1} : Set W)} :=
    fun {a b c} ↦ by
      ext (u | r)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq,
          Sum.inl.injEq, exists_eq_right]
        simp [Subtype.ext_iff]
      · simp
  refine ⟨fun T hT3 ↦ ?_, fun T₀ hT₀3 hv₀ ↦ ?_⟩
  · obtain ⟨a, b, c, hab, hbc, hca, _, hTverts⟩ := cycle_exists_three_vertices_of_length_three hT3
    rcases a with x | i <;> rcases b with y | j <;> rcases c with z | k
    · obtain ⟨T₀, hT₀3, _, hT₀v⟩ := cycle_of_three_adj (G := G₀) hab hbc hca
      refine Or.inr ⟨T₀, hT₀3, ?_, by rw [hTverts, hT₀v]; exact hverts_lift⟩
      rw [hT₀v]; rintro (h | h | h) <;>
        first | exact x.2 h.symm | exact y.2 h.symm | exact z.2 h.symm
    · exact absurd ((show x.1 = nbr k from hca).trans (show y.1 = nbr k from hbc).symm)
        (fun h ↦ hab.ne (congrArg Sum.inl (Subtype.ext h)))
    · exact absurd ((show x.1 = nbr j from hab).trans (show z.1 = nbr j from hbc).symm)
        (fun h ↦ hca.ne (congrArg Sum.inl (Subtype.ext h.symm)))
    · exact absurd (hinj ((show x.1 = nbr j from hab).symm.trans (show x.1 = nbr k from hca)))
        (by simpa using hbc.ne)
    · exact absurd ((show y.1 = nbr i from hab).trans (show z.1 = nbr i from hca).symm)
        (fun h ↦ hbc.ne (congrArg Sum.inl (Subtype.ext h)))
    · exact absurd (hinj ((show y.1 = nbr k from hbc).symm.trans (show y.1 = nbr i from hab)))
        (by simpa using hca.ne)
    · exact absurd (hinj ((show z.1 = nbr i from hca).symm.trans (show z.1 = nbr j from hbc)))
        (by simpa using hab.ne)
    · refine Or.inl ?_; rw [hTverts]; ext w; rcases w with _ | r
      · simp
      · have hstep : ∀ a' b' c' r' : Fin 3, a' ≠ b' → b' ≠ c' → c' ≠ a' →
            r' = a' ∨ r' = b' ∨ r' = c' := by decide
        simpa [Set.mem_range] using hstep i j k r hab hbc hca
  · obtain ⟨a, b, c, hab, hbc, hca, _, hT₀v⟩ := cycle_exists_three_vertices_of_length_three hT₀3
    let a' : {w : W // w ≠ v₀} := ⟨a, fun h ↦ hv₀ (hT₀v ▸ h ▸ Or.inl rfl)⟩
    let b' : {w : W // w ≠ v₀} := ⟨b, fun h ↦ hv₀ (hT₀v ▸ h ▸ Or.inr (Or.inl rfl))⟩
    let c' : {w : W // w ≠ v₀} := ⟨c, fun h ↦ hv₀ (hT₀v ▸ h ▸ Or.inr (Or.inr rfl))⟩
    obtain ⟨T, hT3, _, hTv⟩ := cycle_of_three_adj (G := H)
      (a := Sum.inl a') (b := Sum.inl b') (c := Sum.inl c') hab hbc hca
    have hTv_eq : cycleVerts T =
        (fun x : {w : W // w ≠ v₀} ↦ Sum.inl x) '' {x | x.1 ∈ cycleVerts T₀} := by
      rw [hTv, hT₀v]; exact hverts_lift
    exact ⟨T, ⟨hT3, hTv_eq⟩, fun T' ⟨hT'3, hT'v⟩ ↦
      cycle_ext_of_verts_eq_of_length_three hT'3 hT3 (hT'v.trans hTv_eq.symm)⟩

private lemma k4_expandVertex_triangles {v₀ : Fin 4} {nbr : Fin 3 → Fin 4}
    (hinj : Function.Injective nbr)
    (hN : (⊤ : SimpleGraph (Fin 4)).neighborSet v₀ = Set.range nbr) :
    2 ≤ {T : SimpleCycle (expandVertex (⊤ : SimpleGraph (Fin 4)) v₀ nbr) | T.length = 3}.ncard ∧
      ({T : SimpleCycle (expandVertex (⊤ : SimpleGraph (Fin 4)) v₀ nbr) | T.length = 3}.Pairwise
        fun T₁ T₂ ↦ Disjoint (cycleVerts T₁) (cycleVerts T₂)) := by
  classical
  let H := expandVertex (⊤ : SimpleGraph (Fin 4)) v₀ nbr
  have h1 :=
    (expandVertex_triangle_characterization (G₀ := (⊤ : SimpleGraph (Fin 4))) (v₀ := v₀) hinj).1
  have htri_verts : ∀ T : SimpleCycle H, T.length = 3 →
      (cycleVerts T) = Set.range Sum.inr ∨ (cycleVerts T) = Sum.inl '' Set.univ := fun T hT3 ↦ by
    rcases h1 T hT3 with hv | ⟨T₀, hT₀3, hv₀, hv⟩
    · exact Or.inl hv
    · right; rw [hv]; ext w; rcases w with u | r
      · simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, true_and, Sum.inl.injEq,
          exists_eq_right]
        obtain ⟨a, b, c, hab, hbc, hca, _, hT₀v⟩ := cycle_exists_three_vertices_of_length_three hT₀3
        have ha : a ≠ v₀ := fun h ↦ hv₀ (hT₀v ▸ h ▸ Or.inl rfl)
        have hb : b ≠ v₀ := fun h ↦ hv₀ (hT₀v ▸ h ▸ Or.inr (Or.inl rfl))
        have hc : c ≠ v₀ := fun h ↦ hv₀ (hT₀v ▸ h ▸ Or.inr (Or.inr rfl))
        have h4 : (insert v₀ ({a, b, c} : Finset (Fin 4))).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm, hc.symm]),
            Finset.card_insert_of_notMem (by simp [hab.ne, hca.ne.symm]),
            Finset.card_insert_of_notMem (by simp [hbc.ne]), Finset.card_singleton]
        have hu_mem : u.1 ∈ ({a, b, c} : Finset (Fin 4)) := by
          have : insert v₀ ({a, b, c} : Finset (Fin 4)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [h4, Fintype.card_fin])
          exact (Finset.mem_insert.mp (this ▸ Finset.mem_univ u.1)).resolve_left u.2
        rw [hT₀v]; simpa using hu_mem
      · simp
  obtain ⟨T₁, hT₁3, _, hT₁v⟩ := cycle_of_three_adj (G := H)
    (a := Sum.inr 0) (b := Sum.inr 1) (c := Sum.inr 2)
    (show (0 : Fin 3) ≠ 1 by decide) (show (1 : Fin 3) ≠ 2 by decide)
    (show (2 : Fin 3) ≠ 0 by decide)
  let x₀ : {w : Fin 4 // w ≠ v₀} := ⟨nbr 0, nbr_ne_v₀ hN 0⟩
  let x₁ : {w : Fin 4 // w ≠ v₀} := ⟨nbr 1, nbr_ne_v₀ hN 1⟩
  let x₂ : {w : Fin 4 // w ≠ v₀} := ⟨nbr 2, nbr_ne_v₀ hN 2⟩
  obtain ⟨T₂, hT₂3, _, hT₂v⟩ := cycle_of_three_adj (G := H)
    (a := Sum.inl x₀) (b := Sum.inl x₁) (c := Sum.inl x₂)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
  have hne : T₁ ≠ T₂ := fun h ↦ by
    have : Sum.inr 0 ∈ cycleVerts T₂ := h ▸ (by rw [hT₁v]; simp)
    rw [hT₂v] at this; rcases this with h' | h' | h' <;> cases h'
  refine ⟨(Set.one_lt_ncard_iff (Set.toFinite _)).mpr ⟨T₁, T₂, hT₁3, hT₂3, hne⟩,
    fun A hA B hB hneAB ↦ ?_⟩
  rcases htri_verts A hA with hvA | hvA <;> rcases htri_verts B hB with hvB | hvB
  · exact (hneAB (cycle_ext_of_verts_eq_of_length_three hA hB (hvA.trans hvB.symm))).elim
  · rw [hvA, hvB, Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨x, _, h⟩; cases h
  · rw [hvA, hvB, Set.disjoint_left]; rintro _ ⟨x, _, h⟩ ⟨i, rfl⟩; cases h
  · exact (hneAB (cycle_ext_of_verts_eq_of_length_three hA hB (hvA.trans hvB.symm))).elim

private lemma IsKleeGraphFin.triangles_of_six_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsKleeGraphFin G) (hn : 6 ≤ n) :
    2 ≤ {T : SimpleCycle G | T.length = 3}.ncard ∧
      ({T : SimpleCycle G | T.length = 3}.Pairwise
        fun T₁ T₂ ↦ Disjoint (cycleVerts T₁) (cycleVerts T₂)) := by
  induction hG with
  | base _ => omega
  | @step m G₀ G hG₀ hexp ih =>
    obtain ⟨v₀, nbr, hinj, hN, ⟨φ⟩⟩ := hexp
    rw [(iso_ncard_triangles_eq φ), (iso_pairwise_disjoint_triangles_iff φ)]
    by_cases hm : m = 4
    · subst hm
      cases hG₀ with
      | base hφ₀ =>
        obtain ⟨v₁, nbr₁, hinj₁, hN₁, ⟨ψ⟩⟩ :=
          IsTriangleExpansion.congr_left ⟨v₀, nbr, hinj, hN, ⟨φ⟩⟩ hφ₀.some
        let χ : expandVertex G₀ v₀ nbr ≃g expandVertex (⊤ : SimpleGraph (Fin 4)) v₁ nbr₁ :=
          φ.symm.trans ψ
        rw [(iso_ncard_triangles_eq χ), (iso_pairwise_disjoint_triangles_iff χ)]
        exact k4_expandVertex_triangles hinj₁ hN₁
      | step hG₀₀ _ => have := hG₀₀.four_le; omega
    · have hm4 := hG₀.four_le
      have hm6 : 6 ≤ m := by
        obtain ⟨k, hk⟩ := hG₀.isCubic.even_card; rw [Fintype.card_fin] at hk; omega
      obtain ⟨h2₀, hdisj₀⟩ := ih hm6
      obtain ⟨h1, h2⟩ := expandVertex_triangle_characterization (G₀ := G₀) (v₀ := v₀) hinj
      obtain ⟨Tnew, hTnew3, _, hTnewv⟩ := cycle_of_three_adj
        (G := expandVertex G₀ v₀ nbr) (a := Sum.inr 0) (b := Sum.inr 1) (c := Sum.inr 2)
        (show (0 : Fin 3) ≠ 1 by decide) (show (1 : Fin 3) ≠ 2 by decide)
        (show (2 : Fin 3) ≠ 0 by decide)
      have hTnew_range : (cycleVerts Tnew) = Set.range Sum.inr := by
        rw [hTnewv]; ext (_ | r)
        · simp
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Sum.inr.injEq]
          fin_cases r <;> decide
      have hdisj_H : {T : SimpleCycle (expandVertex G₀ v₀ nbr) | T.length = 3}.Pairwise
          fun T₁ T₂ ↦ Disjoint (cycleVerts T₁) (cycleVerts T₂) := fun T₁ hT₁ T₂ hT₂ hne ↦ by
        rcases h1 T₁ hT₁ with hv₁ | ⟨T₀₁, hT₀₁, _, hv₁⟩ <;>
          rcases h1 T₂ hT₂ with hv₂ | ⟨T₀₂, hT₀₂, _, hv₂⟩
        · exact (hne (cycle_ext_of_verts_eq_of_length_three hT₁ hT₂
            (hv₁.trans hv₂.symm))).elim
        · rw [hv₁, hv₂, Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨x, _, h⟩; cases h
        · rw [hv₁, hv₂, Set.disjoint_left]; rintro _ ⟨x, _, h⟩ ⟨i, rfl⟩; cases h
        · have hne0 : T₀₁ ≠ T₀₂ := fun h ↦ by
            subst h
            exact hne (cycle_ext_of_verts_eq_of_length_three hT₁ hT₂ (hv₁.trans hv₂.symm))
          rw [hv₁, hv₂, Set.disjoint_left]; rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
          exact Set.disjoint_left.mp (hdisj₀ hT₀₁ hT₀₂ hne0) hx₁
            ((congrArg Subtype.val (Sum.inl.inj heq)) ▸ hx₂)
      have hex_avoid : ∃ T₀ : SimpleCycle G₀, T₀.length = 3 ∧ v₀ ∉ (cycleVerts T₀) := by
        by_contra! hall
        obtain ⟨T₁, T₂, hT₁, hT₂, hne⟩ :=
          (Set.one_lt_ncard_iff (s := {T : SimpleCycle G₀ | T.length = 3})
            (Set.toFinite _)).mp (by omega)
        exact Set.disjoint_left.mp (hdisj₀ hT₁ hT₂ hne) (hall T₁ hT₁) (hall T₂ hT₂)
      obtain ⟨T₀, hT₀3, hv₀⟩ := hex_avoid
      obtain ⟨Tlift, ⟨hTlift3, hTliftv⟩, _⟩ := h2 T₀ hT₀3 hv₀
      have hne_nl : Tnew ≠ Tlift := fun h ↦ by
        have : Sum.inr 0 ∈ cycleVerts Tlift := h ▸ hTnew_range ▸ ⟨0, rfl⟩
        rw [hTliftv] at this; obtain ⟨x, _, hx⟩ := this; cases hx
      exact ⟨(Set.one_lt_ncard_iff (Set.toFinite _)).mpr
        ⟨Tnew, Tlift, hTnew3, hTlift3, hne_nl⟩, hdisj_H⟩

/-- Every Klee-graph on at least 6 vertices has at least two triangles and all its triangles are
pairwise vertex-disjoint. -/
theorem IsKleeGraph.two_le_card_triangles_and_disjoint [Fintype V] {G : SimpleGraph V}
    (hG : IsKleeGraph G) (h6 : 6 ≤ Fintype.card V) :
    2 ≤ {C : SimpleCycle G | C.length = 3}.ncard ∧
      ({C : SimpleCycle G | C.length = 3}.Pairwise
        fun T₁ T₂ ↦ Disjoint (cycleVerts T₁) (cycleVerts T₂)) := by
  obtain ⟨_, ⟨e⟩, hfin⟩ := hG
  rw [(iso_ncard_triangles_eq e), (iso_pairwise_disjoint_triangles_iff e)]
  exact hfin.triangles_of_six_le h6

end Triangles

end Papers.arxiv_2309_06944
