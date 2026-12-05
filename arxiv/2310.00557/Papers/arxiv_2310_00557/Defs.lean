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

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Hamiltonian
public import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Outerplanar Plane Drawings and Outerplanar Turán Numbers

This module defines outerplanar plane drawings (`outerFace`, `IsOuterplanarDrawing`) and
outerplanar Turán numbers (`outerplanarTuranNumber`) for
Ervin Győri, Guilherme Zeus Dantas e Moura, and Runtian Zhou,
*"Outerplanar Tur\'an number of a cycle"* (`arXiv:2310.00557v1`), under standard Lean axioms:

1. **Outerplanar plane drawings**: topological planar drawings `(ν, γ)` of simple graphs in `ℂ`
   whose vertices all lie on the frontier of the unbounded complementary face `outerFace G ν γ`,
   together with subgraph, induced-subgraph, and `SimpleGraph.Subgraph` restriction permanence.
2. **Outerplanar Turán numbers**: `outerplanarTuranNumber n H` (`ex_{\mathcal{OP}}(n, H)`),
   `cycleGraph` containment equivalence with simple cycles of length `k`, and universe-polymorphic
   upper/lower bound lemmas across arbitrary finite vertex types.

## Main declarations

- `Papers.arxiv_2310_00557.outerFace`, `Papers.arxiv_2310_00557.IsOuterplanarDrawing`
- `Papers.arxiv_2310_00557.outerplanarTuranNumber`
- `Papers.arxiv_2310_00557.le_outerplanarTuranNumber`
- `Papers.arxiv_2310_00557.exists_extremal_outerplanar`

## Source correspondence

- `outerplanarck.tex`, lines 66–76 and 95–97.

## Formalization Notes

None in this module (see `README.md#formalization-notes` regarding the quoted display formula
in the introductory background citation).
-/

public section

namespace Papers.arxiv_2310_00557

open Bornology Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

/-! ### 1. Unbounded outerface and outerplanar plane drawings -/

section OuterplanarDrawings

variable {W V : Type*}

/-- The **outerface** of a planar graph drawing `(ν, γ)` in `ℂ`: the unbounded connected component
`(TauCeti.filledHull (planarDrawingSet G ν γ))ᶜ` of the complement of the drawing trace. -/
@[expose]
noncomputable def outerFace (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Set ℂ :=
  (TauCeti.filledHull (planarDrawingSet G ν γ))ᶜ

/-- Explicit unfolding of `outerFace`. -/
theorem outerFace_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    outerFace G ν γ = (TauCeti.filledHull (planarDrawingSet G ν γ))ᶜ := by rfl

/-- Membership characterization for `outerFace`. -/
@[simp, grind =]
theorem mem_outerFace_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {z : ℂ} :
    z ∈ outerFace G ν γ ↔ z ∉ TauCeti.filledHull (planarDrawingSet G ν γ) := by rfl

/-- Restricting to a spanning subgraph `H ≤ G` enlarges `outerFace`. -/
theorem outerFace_anti {H G : SimpleGraph V} (hle : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    outerFace G ν γ ⊆ outerFace H ν (fun _ _ h ↦ γ (hle h)) :=
  compl_subset_compl.mpr (TauCeti.filledHull_mono (planarDrawingSet_mono hle))

/-- Pulling back along a subgraph copy `f : Copy H G` enlarges `outerFace`. -/
theorem outerFace_subset_comap_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    outerFace G ν γ ⊆ outerFace H (ν ∘ f) (fun _ _ h ↦ γ (f.toHom.map_adj h)) := by
  refine compl_subset_compl.mpr (TauCeti.filledHull_mono fun z hz ↦ ?_)
  rw [mem_planarDrawingSet_iff] at hz ⊢
  rcases hz with ⟨w, rfl⟩ | ⟨u, v, h, hz⟩
  · exact Or.inl ⟨f w, rfl⟩
  · exact Or.inr ⟨f u, f v, f.toHom.map_adj h, hz⟩

/-- An **outerplanar plane graph** (outerplanar planar drawing) in `ℂ`: a topological planar
drawing `(ν, γ)` of `G` in which every placed vertex `ν v` belongs to the frontier of the
unbounded outerface `outerFace G ν γ`. -/
@[expose]
def IsOuterplanarDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G.IsPlanarDrawing ν γ ∧ ∀ v : V, ν v ∈ frontier (outerFace G ν γ)

/-- Explicit unfolding of `IsOuterplanarDrawing`. -/
theorem isOuterplanarDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    IsOuterplanarDrawing G ν γ ↔
      G.IsPlanarDrawing ν γ ∧ ∀ v : V, ν v ∈ frontier (outerFace G ν γ) := by rfl

/-- Point-free characterization of `IsOuterplanarDrawing`. -/
@[simp, grind =]
theorem isOuterplanarDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    IsOuterplanarDrawing G ν γ ↔
      G.IsPlanarDrawing ν γ ∧ ∀ v : V, ν v ∈ frontier (outerFace G ν γ) := by rfl

/-- Underlying planar drawing of an outerplanar drawing. -/
theorem IsOuterplanarDrawing.isPlanarDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h : IsOuterplanarDrawing G ν γ) : G.IsPlanarDrawing ν γ := h.1

/-- Every outerplanar drawing witnesses topological planarity. -/
theorem IsOuterplanarDrawing.isTopologicallyPlanar {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h : IsOuterplanarDrawing G ν γ) : G.IsTopologicallyPlanar := h.1.isTopologicallyPlanar

/-- Vertex outerface-frontier membership in an outerplanar drawing. -/
theorem IsOuterplanarDrawing.vertex_mem_frontier_outerFace {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h : IsOuterplanarDrawing G ν γ) (v : V) : ν v ∈ frontier (outerFace G ν γ) := h.2 v

/-- Every placed vertex of an outerplanar drawing lies in `closure (outerFace G ν γ)`. -/
theorem IsOuterplanarDrawing.vertex_mem_closure_outerFace {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h : IsOuterplanarDrawing G ν γ) (v : V) : ν v ∈ closure (outerFace G ν γ) :=
  (h.2 v).1

/-- No point of `planarDrawingSet G ν γ` lies in `interior (outerFace G ν γ)`. -/
theorem notMem_interior_outerFace_of_mem_planarDrawingSet {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {z : ℂ}
    (hz : z ∈ planarDrawingSet G ν γ) : z ∉ interior (outerFace G ν γ) :=
  fun hint ↦ interior_subset hint (TauCeti.subset_filledHull hz)

/-- Pulling back an outerplanar drawing along `f : Copy H G` yields an outerplanar drawing of
`H`. -/
theorem IsOuterplanarDrawing.comap_copy {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h : IsOuterplanarDrawing G ν γ) :
    IsOuterplanarDrawing H (ν ∘ f) (fun _ _ hadj ↦ γ (f.toHom.map_adj hadj)) := by
  refine ⟨h.1.comap_copy f, fun w ↦ ⟨?_, ?_⟩⟩
  · exact closure_mono (outerFace_subset_comap_copy f) (h.vertex_mem_closure_outerFace (f w))
  · exact notMem_interior_outerFace_of_mem_planarDrawingSet
      (mem_planarDrawingSet_iff.mpr (Or.inl ⟨w, rfl⟩))

/-- Restricting an outerplanar drawing to a spanning subgraph `H ≤ G` preserves outerplanarity of
the drawing. -/
theorem IsOuterplanarDrawing.mono {H G : SimpleGraph V} (hle : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h : IsOuterplanarDrawing G ν γ) :
    IsOuterplanarDrawing H ν (fun _ _ hadj ↦ γ (hle hadj)) :=
  h.comap_copy (Copy.ofLE _ _ hle)

/-- Restricting an outerplanar drawing to an induced subgraph `G.induce s` yields an outerplanar
drawing. -/
theorem IsOuterplanarDrawing.induce {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h : IsOuterplanarDrawing G ν γ) (s : Set V) :
    IsOuterplanarDrawing (G.induce s) (ν ∘ Subtype.val) (fun _ _ hadj ↦ γ hadj) :=
  h.comap_copy (Copy.induce G s)

/-- Restricting an outerplanar drawing to `B.coe` for any `B : Subgraph G` yields an outerplanar
drawing. -/
theorem IsOuterplanarDrawing.subgraph {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h : IsOuterplanarDrawing G ν γ) (B : G.Subgraph) :
    IsOuterplanarDrawing B.coe (ν ∘ Subtype.val) (fun _ _ hadj ↦ γ (B.coe_adj_sub _ _ hadj)) :=
  h.comap_copy ⟨⟨Subtype.val, fun hadj ↦ B.coe_adj_sub _ _ hadj⟩, Subtype.val_injective⟩

/-- Ambient homeomorphisms of `ℂ` preserve `IsOuterplanarDrawing`. -/
theorem IsOuterplanarDrawing.map_homeomorph {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h : IsOuterplanarDrawing G ν γ) (e : ℂ ≃ₜ ℂ) :
    IsOuterplanarDrawing G (e ∘ ν) (fun _ _ hadj ↦ (γ hadj).map e.continuous) := by
  have htrace : planarDrawingSet G (e ∘ ν) (fun _ _ hadj ↦ (γ hadj).map e.continuous) =
      e '' planarDrawingSet G ν γ := by
    ext w
    simp only [mem_planarDrawingSet_iff, mem_image, Function.comp_apply, _root_.Path.map_coe,
      range_comp]
    constructor
    · rintro (⟨v, rfl⟩ | ⟨u, v, hadj, z, hz, rfl⟩)
      · exact ⟨ν v, Or.inl ⟨v, rfl⟩, rfl⟩
      · exact ⟨z, Or.inr ⟨u, v, hadj, hz⟩, rfl⟩
    · rintro ⟨z, ⟨v, rfl⟩ | ⟨u, v, hadj, hz⟩, rfl⟩
      · exact Or.inl ⟨v, rfl⟩
      · exact Or.inr ⟨u, v, hadj, z, hz, rfl⟩
  have hout : outerFace G (e ∘ ν) (fun _ _ hadj ↦ (γ hadj).map e.continuous) =
      e '' outerFace G ν γ := by
    rw [outerFace_def, outerFace_def, htrace, ← TauCeti.image_filledHull_homeomorph,
      Set.image_compl_eq e.bijective]
  refine ⟨h.1.map_homeomorph e, fun v ↦ ?_⟩
  rw [hout, ← e.image_frontier]
  exact mem_image_of_mem e (h.2 v)

end OuterplanarDrawings


/-! ### 2. Outerplanar Turán number and cycle-containment characterizations -/

section OuterplanarTuran

variable {W V : Type*}

/-- **Outerplanar Turán number** `ex_{\mathcal{OP}}(n, H)`: the maximum number of edges in an
`n`-vertex outerplanar simple graph containing no subgraph copy of `H`. -/
noncomputable def outerplanarTuranNumber (n : ℕ) (H : SimpleGraph W) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsOuterplanar ∧ H.Free G ∧ G.edgeSet.ncard = m}

/-- Explicit unfolding of `outerplanarTuranNumber`. -/
theorem outerplanarTuranNumber_def (n : ℕ) (H : SimpleGraph W) :
    outerplanarTuranNumber n H =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n),
        G.IsOuterplanar ∧ H.Free G ∧ G.edgeSet.ncard = m} := by rfl

private lemma bddAbove_outerplanarTuranSet (n : ℕ) (H : SimpleGraph W) :
    BddAbove {m : ℕ | ∃ G : SimpleGraph (Fin n),
      G.IsOuterplanar ∧ H.Free G ∧ G.edgeSet.ncard = m} := by
  refine ⟨(⊤ : SimpleGraph (Fin n)).edgeSet.ncard, ?_⟩
  rintro m ⟨G, _, _, rfl⟩
  exact Set.ncard_le_ncard (edgeSet_mono le_top) (Set.toFinite _)

private lemma transport_edgeSet_ncard {n : ℕ} (G : SimpleGraph V)
    (e : Fin n ≃ V) :
    (G.comap e.toEmbedding).edgeSet.ncard = G.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨Sym2.map e x.1, ?_⟩
      invFun := fun y ↦ ⟨Sym2.map e.symm y.1, ?_⟩
      left_inv := fun x ↦ Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun y ↦ Subtype.ext (by simp [Sym2.map_map]) }
  · rcases x with ⟨x, hx⟩; induction x using Sym2.ind with | _ a b => exact hx
  · rcases y with ⟨y, hy⟩
    induction y using Sym2.ind with | _ a b =>
    change G.Adj (e (e.symm a)) (e (e.symm b))
    simpa using hy

/-- Every `n`-vertex `H`-free outerplanar graph `G` on any finite vertex type `V` satisfies
`G.edgeSet.ncard ≤ outerplanarTuranNumber n H`. -/
theorem le_outerplanarTuranNumber [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (hn : Nat.card V = n) (hO : G.IsOuterplanar) (hFree : H.Free G) :
    G.edgeSet.ncard ≤ outerplanarTuranNumber n H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : Fintype.card (Fin n) = Fintype.card V := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hn]
  let e : Fin n ≃ V := Fintype.equivOfCardEq hcard
  let G' : SimpleGraph (Fin n) := G.comap e.toEmbedding
  let iso : G' ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hO' : G'.IsOuterplanar := iso.isOuterplanar_iff.mpr hO
  have hFree' : H.Free G' := fun hc ↦ hFree (hc.trans ⟨iso.toCopy⟩)
  rw [← transport_edgeSet_ncard G e]
  exact le_csSup (bddAbove_outerplanarTuranSet n H) ⟨G', hO', hFree', rfl⟩

/-- Upper-bound criterion for `outerplanarTuranNumber n H` when `H ≠ ⊥` (so `⊥` is `H`-free):
`outerplanarTuranNumber n H ≤ M` iff every `H`-free outerplanar graph on `Fin n` has at most `M`
edges. -/
theorem outerplanarTuranNumber_le_iff {n M : ℕ} {H : SimpleGraph W} (hH : H ≠ ⊥) :
    outerplanarTuranNumber n H ≤ M ↔
      ∀ G : SimpleGraph (Fin n), G.IsOuterplanar → H.Free G → G.edgeSet.ncard ≤ M := by
  refine ⟨fun h G hO hF ↦ (le_outerplanarTuranNumber (by simp) hO hF).trans h, fun h ↦ ?_⟩
  have hne : {m : ℕ | ∃ G : SimpleGraph (Fin n),
      G.IsOuterplanar ∧ H.Free G ∧ G.edgeSet.ncard = m}.Nonempty :=
    ⟨(⊥ : SimpleGraph (Fin n)).edgeSet.ncard, ⊥, isOuterplanar_bot, free_bot hH, rfl⟩
  exact csSup_le hne fun _ ⟨G, hO, hF, hm⟩ ↦ hm ▸ h G hO hF

/-- For `k ≥ 3`, `cycleGraph k` is contained in `G` iff `G` has a simple cycle of length `k`. -/
theorem cycleGraph_isContained_iff_exists_isCycle {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) :
    cycleGraph k ⊑ G ↔ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = k :=
  cycleGraph_isContained_iff (by omega)

/-- For `k ≥ 3`, `(cycleGraph k).Free G` holds iff `G` has no simple cycle of length `k`. -/
theorem cycleGraph_free_iff_forall_isCycle {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) :
    (cycleGraph k).Free G ↔ ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ k := by
  rw [SimpleGraph.Free, cycleGraph_isContained_iff_exists_isCycle hk]
  push Not
  rfl

/-- For `k ≥ 3`, `cycleGraph k ≠ ⊥`. -/
theorem cycleGraph_ne_bot {k : ℕ} (hk : 3 ≤ k) : cycleGraph k ≠ ⊥ := by
  intro hbot
  have hadj : (cycleGraph k).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [cycleGraph_adj']
    right
    change (k - 0 + 1) % k = 1
    have : k - 0 + 1 = k + 1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hbot] at hadj
  exact hadj

/-- Attainment of `outerplanarTuranNumber n H`: whenever `H ≠ ⊥`, there exists an `n`-vertex
`H`-free outerplanar graph on `Fin n` with `outerplanarTuranNumber n H` edges. -/
theorem exists_extremal_outerplanar {n : ℕ} {H : SimpleGraph W} (hH : H ≠ ⊥) :
    ∃ G : SimpleGraph (Fin n),
      G.IsOuterplanar ∧ H.Free G ∧ G.edgeSet.ncard = outerplanarTuranNumber n H := by
  let S := {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsOuterplanar ∧ H.Free G ∧ G.edgeSet.ncard = m}
  have hne : S.Nonempty := ⟨0, ⊥, isOuterplanar_bot, free_bot hH, by simp⟩
  have hfin : S.Finite := (Set.finite_le_nat _).subset fun m hm ↦
    (bddAbove_outerplanarTuranSet n H).choose_spec hm
  exact Nat.sSup_mem hne (bddAbove_outerplanarTuranSet n H)

end OuterplanarTuran

end Papers.arxiv_2310_00557
