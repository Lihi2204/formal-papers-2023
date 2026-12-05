module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Laky, Victor M. Zavala, "A Fast
   and Scalable Computational Topology Framework for the Euler Characteristic",
   arXiv:2311.11740, https://arxiv.org/abs/2311.11740, DOI: https://doi.org/10.1039/D3DD00226H.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# 2D and 3D Cubical Complexes, Euler Characteristic, and Sublevel Filtrations

This module formalizes the foundational cubical-complex objects and identities from Section 2 of
Laky and Zavala (`arXiv:2311.11740`):

- Equation (2.1) (`eqn:EC_formula`): the Euler characteristic $\chi = V - E + F - C$ of 2D and 3D
  cubical complexes (`CubicalComplex2D.eulerChar` and `CubicalComplex3D.eulerChar`).
- Equation (2.2) (`eqn:sublevel_set`): sublevel set filtrations $g^-_c(f)$ of 2D and 3D fields and
  the induced cubical complexes under vertex adjacency (8-C in 2D, 26-C in 3D).
- Equation (2.3) (`eqn:inclusion_exclusion`): the inclusion-exclusion principle
  $\chi(A \cup B) = \chi(A) + \chi(B) - \chi(A \cap B)$ for both 2D and 3D cubical complexes.
- Global geometric descriptors of binary 2D and 3D fields: area, perimeter, primal and dual
  4-connected Euler characteristic in 2D; volume, surface area, and boundary dihedral crease
  perimeter in 3D.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_11740

/-! ## 2D Cubical Cells and Complexes -/

/-- A 2D integer lattice coordinate `(row, col)` indexing a grid vertex or unit square face
`[row, row + 1] × [col, col + 1]`. -/
@[ext]
structure Coord2D where
  /-- Row index (height coordinate). -/
  row : ℕ
  /-- Column index (width coordinate). -/
  col : ℕ
  deriving DecidableEq, Repr

instance : Inhabited Coord2D := ⟨⟨0, 0⟩⟩

/-- A unit grid edge in the 2D integer lattice. -/
inductive Edge2D where
  /-- Horizontal edge connecting `(row, col)` to `(row, col + 1)`. -/
  | horiz (row col : ℕ) : Edge2D
  /-- Vertical edge connecting `(row, col)` to `(row + 1, col)`. -/
  | vert (row col : ℕ) : Edge2D
  deriving DecidableEq, Repr

/-- The two endpoint vertices of a 2D unit grid edge. -/
def Edge2D.endpoints : Edge2D → Finset Coord2D
  | .horiz i j => {⟨i, j⟩, ⟨i, j + 1⟩}
  | .vert i j => {⟨i, j⟩, ⟨i + 1, j⟩}

/-- The four boundary edges of the 2D unit square face at `f`. -/
def face2DEdges (f : Coord2D) : Finset Edge2D :=
  {.horiz f.row f.col, .horiz (f.row + 1) f.col, .vert f.row f.col, .vert f.row (f.col + 1)}

/-- The four corner vertices of the 2D unit square face at `f`. -/
def face2DVertices (f : Coord2D) : Finset Coord2D :=
  {⟨f.row, f.col⟩, ⟨f.row, f.col + 1⟩, ⟨f.row + 1, f.col⟩, ⟨f.row + 1, f.col + 1⟩}

/-- Every 2D unit square face has 4 distinct corner vertices. -/
theorem card_face2DVertices (f : Coord2D) : (face2DVertices f).card = 4 := by
  simp [face2DVertices, Coord2D.ext_iff]

/-- Every 2D unit square face has 4 distinct boundary edges. -/
theorem card_face2DEdges (f : Coord2D) : (face2DEdges f).card = 4 := by
  have h01 : Edge2D.horiz f.row f.col ≠ Edge2D.horiz (f.row + 1) f.col := by
    intro h; injection h with h1 _; omega
  have h23 : Edge2D.vert f.row f.col ≠ Edge2D.vert f.row (f.col + 1) := by
    intro h; injection h with _ h2; omega
  simp [face2DEdges, h01, h23]

/-- A finite 2D cubical complex consisting of vertices, edges, and unit square faces, closed under
taking boundary faces. -/
@[ext]
structure CubicalComplex2D where
  /-- 0-dimensional cubical cells (vertices). -/
  vertices : Finset Coord2D
  /-- 1-dimensional cubical cells (edges). -/
  edges : Finset Edge2D
  /-- 2-dimensional cubical cells (faces/pixels). -/
  faces : Finset Coord2D
  /-- Every edge has both endpoints in `vertices`. -/
  edge_closed : ∀ e ∈ edges, e.endpoints ⊆ vertices
  /-- Every face has all four boundary edges in `edges`. -/
  face_closed : ∀ f ∈ faces, face2DEdges f ⊆ edges

namespace CubicalComplex2D

/-- The empty 2D cubical complex. -/
def empty : CubicalComplex2D where
  vertices := ∅
  edges := ∅
  faces := ∅
  edge_closed _ h := absurd h (Finset.notMem_empty _)
  face_closed _ h := absurd h (Finset.notMem_empty _)

instance : EmptyCollection CubicalComplex2D := ⟨empty⟩

/-- The Euler characteristic $\chi = V - E + F$ of a 2D cubical complex (`eqn:EC_formula`, 2D). -/
def eulerChar (K : CubicalComplex2D) : ℤ :=
  (K.vertices.card : ℤ) - (K.edges.card : ℤ) + (K.faces.card : ℤ)

/-- Formula relating `K.eulerChar` to its cell counts $V - E + F$. -/
theorem eulerChar_eq (K : CubicalComplex2D) :
    K.eulerChar = (K.vertices.card : ℤ) - (K.edges.card : ℤ) + (K.faces.card : ℤ) := by rfl

/-- Every corner vertex of a face in `K` belongs to `K.vertices`. -/
theorem face_vertices_subset (K : CubicalComplex2D) {f : Coord2D} (hf : f ∈ K.faces) :
    face2DVertices f ⊆ K.vertices := by
  intro v hv
  have hedges := K.face_closed f hf
  have h0 : Edge2D.horiz f.row f.col ∈ K.edges := hedges (by simp [face2DEdges])
  have h1 : Edge2D.horiz (f.row + 1) f.col ∈ K.edges := hedges (by simp [face2DEdges])
  simp only [face2DVertices, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact K.edge_closed _ h0 (by simp [Edge2D.endpoints])
  · exact K.edge_closed _ h0 (by simp [Edge2D.endpoints])
  · exact K.edge_closed _ h1 (by simp [Edge2D.endpoints])
  · exact K.edge_closed _ h1 (by simp [Edge2D.endpoints])

/-- Componentwise union of two 2D cubical complexes. -/
def union (A B : CubicalComplex2D) : CubicalComplex2D where
  vertices := A.vertices ∪ B.vertices
  edges := A.edges ∪ B.edges
  faces := A.faces ∪ B.faces
  edge_closed e he := by
    rcases Finset.mem_union.mp he with hA | hB
    · exact (A.edge_closed e hA).trans Finset.subset_union_left
    · exact (B.edge_closed e hB).trans Finset.subset_union_right
  face_closed f hf := by
    rcases Finset.mem_union.mp hf with hA | hB
    · exact (A.face_closed f hA).trans Finset.subset_union_left
    · exact (B.face_closed f hB).trans Finset.subset_union_right

/-- Componentwise intersection of two 2D cubical complexes. -/
def inter (A B : CubicalComplex2D) : CubicalComplex2D where
  vertices := A.vertices ∩ B.vertices
  edges := A.edges ∩ B.edges
  faces := A.faces ∩ B.faces
  edge_closed e he := by
    rcases Finset.mem_inter.mp he with ⟨hA, hB⟩
    exact Finset.subset_inter (A.edge_closed e hA) (B.edge_closed e hB)
  face_closed f hf := by
    rcases Finset.mem_inter.mp hf with ⟨hA, hB⟩
    exact Finset.subset_inter (A.face_closed f hA) (B.face_closed f hB)

instance : Union CubicalComplex2D := ⟨union⟩
instance : Inter CubicalComplex2D := ⟨inter⟩

@[simp]
theorem eulerChar_empty : (∅ : CubicalComplex2D).eulerChar = 0 := by
  change ((∅ : Finset Coord2D).card : ℤ) - (∅ : Finset Edge2D).card +
    (∅ : Finset Coord2D).card = 0
  simp

/-- Inclusion-exclusion principle for the Euler characteristic of 2D cubical complexes
(Equation (2.3), `eqn:inclusion_exclusion`):
$\chi(A \cup B) = \chi(A) + \chi(B) - \chi(A \cap B)$. -/
theorem eulerChar_union (A B : CubicalComplex2D) :
    (A ∪ B).eulerChar = A.eulerChar + B.eulerChar - (A ∩ B).eulerChar := by
  have hv := Finset.card_union_add_card_inter A.vertices B.vertices
  have he := Finset.card_union_add_card_inter A.edges B.edges
  have hf := Finset.card_union_add_card_inter A.faces B.faces
  change ((A.vertices ∪ B.vertices).card : ℤ) - (A.edges ∪ B.edges).card +
    (A.faces ∪ B.faces).card =
    ((A.vertices.card : ℤ) - A.edges.card + A.faces.card) +
    ((B.vertices.card : ℤ) - B.edges.card + B.faces.card) -
    ((A.vertices ∩ B.vertices).card - (A.edges ∩ B.edges).card +
      (A.faces ∩ B.faces).card)
  omega

/-- The 2D cubical complex generated by a finite set of faces (closing downward to all incident
edges and vertices, corresponding to 8-connectivity). -/
def ofFaces (F : Finset Coord2D) : CubicalComplex2D where
  vertices := F.biUnion face2DVertices
  edges := F.biUnion face2DEdges
  faces := F
  edge_closed e he := by
    rcases Finset.mem_biUnion.mp he with ⟨f, hf, hfe⟩
    intro v hv
    refine Finset.mem_biUnion.mpr ⟨f, hf, ?_⟩
    simp only [face2DEdges, Finset.mem_insert, Finset.mem_singleton] at hfe
    rcases hfe with rfl | rfl | rfl | rfl <;>
      simp only [Edge2D.endpoints, Finset.mem_insert, Finset.mem_singleton] at hv <;>
      rcases hv with rfl | rfl <;> simp [face2DVertices]
  face_closed f hf := Finset.subset_biUnion_of_mem face2DEdges hf

/-- A single closed unit square face has Euler characteristic $4 - 4 + 1 = 1$. -/
theorem eulerChar_ofFaces_singleton (f : Coord2D) : (ofFaces {f}).eulerChar = 1 := by
  simp [eulerChar, ofFaces, card_face2DVertices, card_face2DEdges]

/-- Taking unions of face sets commutes with generating 2D cubical complexes. -/
theorem ofFaces_union (F₁ F₂ : Finset Coord2D) :
    ofFaces (F₁ ∪ F₂) = ofFaces F₁ ∪ ofFaces F₂ := by
  ext x <;> simp [ofFaces, Union.union, union, or_and_right, exists_or]

end CubicalComplex2D

/-! ## 2D Binary Fields, Sublevel Filtrations, and Global Descriptors -/

/-- The active face coordinates of a 2D binary field `B : Fin h → Fin w → Bool`. -/
def activeFaces2D {h w : ℕ} (B : Fin h → Fin w → Bool) : Finset Coord2D :=
  (Finset.univ.filter (fun p : Fin h × Fin w ↦ B p.1 p.2 = true)).image
    (fun p ↦ ⟨p.1.val, p.2.val⟩)

/-- The 8-connected 2D cubical complex generated by the active faces of `B`. -/
def complexOfField2D {h w : ℕ} (B : Fin h → Fin w → Bool) : CubicalComplex2D :=
  CubicalComplex2D.ofFaces (activeFaces2D B)

/-- The sublevel set $g^-_c(f) = \{(i, j) \mid f(i, j) \le c\}$ of a 2D field
(Equation (2.2), `eqn:sublevel_set`). -/
def sublevelSet2D {h w : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → α) (c : α) : Finset (Fin h × Fin w) :=
  Finset.univ.filter (fun p ↦ f p.1 p.2 ≤ c)

/-- The binary indicator field of the sublevel set $g^-_c(f)$. -/
def sublevelBinary2D {h w : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → α) (c : α) : Fin h → Fin w → Bool :=
  fun i j ↦ decide (f i j ≤ c)

/-- The 2D cubical complex at sublevel filtration threshold `c`. -/
def sublevelComplex2D {h w : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → α) (c : α) : CubicalComplex2D :=
  complexOfField2D (sublevelBinary2D f c)

theorem sublevelSet2D_mono {h w : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → α) {c₁ c₂ : α} (hc : c₁ ≤ c₂) :
    sublevelSet2D f c₁ ⊆ sublevelSet2D f c₂ := by
  intro p hp
  simp only [sublevelSet2D, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact le_trans hp hc

theorem activeFaces2D_sublevel_mono {h w : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → α) {c₁ c₂ : α} (hc : c₁ ≤ c₂) :
    activeFaces2D (sublevelBinary2D f c₁) ⊆ activeFaces2D (sublevelBinary2D f c₂) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
  refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sublevelBinary2D,
    decide_eq_true_eq] at hp ⊢
  exact le_trans hp hc

/-- Safe lookup of a 2D binary field at integer coordinates `(r, c)`, returning `false` outside
`[0, h) × [0, w)` (zero-padded exterior collar). -/
def sampleField2D {h w : ℕ} (B : Fin h → Fin w → Bool) (r c : ℤ) : Bool :=
  if hr : 0 ≤ r ∧ r < h then
    if hc : 0 ≤ c ∧ c < w then
      B ⟨r.toNat, by omega⟩ ⟨c.toNat, by omega⟩
    else false
  else false

/-- Semantic characterization of `sampleField2D` at nonnegative coordinates. -/
theorem sampleField2D_eq_true_iff {h w : ℕ} (B : Fin h → Fin w → Bool) (r c : ℤ) :
    sampleField2D B r c = true ↔
      ∃ (i : Fin h) (j : Fin w), r = i.val ∧ c = j.val ∧ B i j = true := by
  unfold sampleField2D
  split_ifs with hr hc
  · constructor
    · intro hB
      exact ⟨⟨r.toNat, by omega⟩, ⟨c.toNat, by omega⟩,
        by dsimp; omega, by dsimp; omega, hB⟩
    · rintro ⟨i, j, rfl, rfl, hB⟩
      simpa using hB
  · constructor
    · intro h; simp at h
    · rintro ⟨i, j, rfl, rfl, _⟩; exact absurd ⟨Int.natCast_nonneg _, by omega⟩ hc
  · constructor
    · intro h; simp at h
    · rintro ⟨i, j, rfl, rfl, _⟩; exact absurd ⟨Int.natCast_nonneg _, by omega⟩ hr

theorem mem_activeFaces2D_iff {h w : ℕ} (B : Fin h → Fin w → Bool) (f : Coord2D) :
    f ∈ activeFaces2D B ↔ sampleField2D B f.row f.col = true := by
  rw [activeFaces2D, Finset.mem_image, sampleField2D_eq_true_iff]
  constructor
  · rintro ⟨⟨i, j⟩, hp, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨i, j, rfl, rfl, hp⟩
  · rintro ⟨i, j, h1, h2, hB⟩
    refine ⟨(i, j), by simp [hB], ?_⟩
    ext <;> dsimp <;> omega

theorem mem_complexOfField2D_faces_iff {h w : ℕ} (B : Fin h → Fin w → Bool) (f : Coord2D) :
    f ∈ (complexOfField2D B).faces ↔ sampleField2D B f.row f.col = true :=
  mem_activeFaces2D_iff B f

theorem mem_complexOfField2D_edges_iff {h w : ℕ} (B : Fin h → Fin w → Bool) (e : Edge2D) :
    e ∈ (complexOfField2D B).edges ↔
      match e with
      | .horiz i j =>
          sampleField2D B ((i : ℤ) - 1) j = true ∨ sampleField2D B i j = true
      | .vert i j =>
          sampleField2D B i ((j : ℤ) - 1) = true ∨ sampleField2D B i j = true := by
  change e ∈ (activeFaces2D B).biUnion face2DEdges ↔ _
  rw [Finset.mem_biUnion]
  cases e with
  | horiz i j =>
    constructor
    · rintro ⟨f, hf, hfe⟩
      rw [mem_activeFaces2D_iff] at hf
      simp only [face2DEdges, Finset.mem_insert, Finset.mem_singleton] at hfe
      rcases hfe with h | h | h | h
      · cases h; exact Or.inr hf
      · cases h; left; simpa using hf
      · cases h
      · cases h
    · rintro (h | h)
      · rw [sampleField2D_eq_true_iff] at h
        rcases h with ⟨a, b, ha, hb, hB⟩
        refine ⟨⟨a.val, b.val⟩, (mem_activeFaces2D_iff B _).mpr ?_, ?_⟩
        · exact (sampleField2D_eq_true_iff B _ _).mpr ⟨a, b, rfl, rfl, hB⟩
        · have hi : a.val + 1 = i := by omega
          have hj : b.val = j := by omega
          simp [face2DEdges, hi, hj]
      · refine ⟨⟨i, j⟩, (mem_activeFaces2D_iff B _).mpr h, by simp [face2DEdges]⟩
  | vert i j =>
    constructor
    · rintro ⟨f, hf, hfe⟩
      rw [mem_activeFaces2D_iff] at hf
      simp only [face2DEdges, Finset.mem_insert, Finset.mem_singleton] at hfe
      rcases hfe with h | h | h | h
      · cases h
      · cases h
      · cases h; exact Or.inr hf
      · cases h; left; simpa using hf
    · rintro (h | h)
      · rw [sampleField2D_eq_true_iff] at h
        rcases h with ⟨a, b, ha, hb, hB⟩
        refine ⟨⟨a.val, b.val⟩, (mem_activeFaces2D_iff B _).mpr ?_, ?_⟩
        · exact (sampleField2D_eq_true_iff B _ _).mpr ⟨a, b, rfl, rfl, hB⟩
        · have hi : a.val = i := by omega
          have hj : b.val + 1 = j := by omega
          simp [face2DEdges, hi, hj]
      · refine ⟨⟨i, j⟩, (mem_activeFaces2D_iff B _).mpr h, by simp [face2DEdges]⟩

theorem mem_complexOfField2D_vertices_iff {h w : ℕ} (B : Fin h → Fin w → Bool) (v : Coord2D) :
    v ∈ (complexOfField2D B).vertices ↔
      sampleField2D B ((v.row : ℤ) - 1) ((v.col : ℤ) - 1) = true ∨
      sampleField2D B ((v.row : ℤ) - 1) v.col = true ∨
      sampleField2D B v.row ((v.col : ℤ) - 1) = true ∨
      sampleField2D B v.row v.col = true := by
  change v ∈ (activeFaces2D B).biUnion face2DVertices ↔ _
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨f, hf, hfv⟩
    rw [mem_activeFaces2D_iff] at hf
    simp only [face2DVertices, Finset.mem_insert, Finset.mem_singleton] at hfv
    rcases hfv with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr hf))
    · exact Or.inr (Or.inr (Or.inl (by simpa using hf)))
    · exact Or.inr (Or.inl (by simpa using hf))
    · exact Or.inl (by simpa using hf)
  · rintro (h | h | h | h)
    · rw [sampleField2D_eq_true_iff] at h
      rcases h with ⟨a, b, ha, hb, hB⟩
      refine ⟨⟨a.val, b.val⟩, (mem_activeFaces2D_iff B _).mpr ?_, ?_⟩
      · exact (sampleField2D_eq_true_iff B _ _).mpr ⟨a, b, rfl, rfl, hB⟩
      · have h1 : a.val + 1 = v.row := by omega
        have h2 : b.val + 1 = v.col := by omega
        simp [face2DVertices, Coord2D.ext_iff, h1, h2]
    · rw [sampleField2D_eq_true_iff] at h
      rcases h with ⟨a, b, ha, hb, hB⟩
      refine ⟨⟨a.val, b.val⟩, (mem_activeFaces2D_iff B _).mpr ?_, ?_⟩
      · exact (sampleField2D_eq_true_iff B _ _).mpr ⟨a, b, rfl, rfl, hB⟩
      · have h1 : a.val + 1 = v.row := by omega
        have h2 : b.val = v.col := by omega
        simp [face2DVertices, Coord2D.ext_iff, h1, h2]
    · rw [sampleField2D_eq_true_iff] at h
      rcases h with ⟨a, b, ha, hb, hB⟩
      refine ⟨⟨a.val, b.val⟩, (mem_activeFaces2D_iff B _).mpr ?_, ?_⟩
      · exact (sampleField2D_eq_true_iff B _ _).mpr ⟨a, b, rfl, rfl, hB⟩
      · have h1 : a.val = v.row := by omega
        have h2 : b.val + 1 = v.col := by omega
        simp [face2DVertices, Coord2D.ext_iff, h1, h2]
    · refine ⟨v, (mem_activeFaces2D_iff B _).mpr h, by simp [face2DVertices]⟩

/-- Global area of a 2D binary field, equal to the number of active unit square faces. -/
def area2D {h w : ℕ} (B : Fin h → Fin w → Bool) : ℕ :=
  (activeFaces2D B).card

/-- The two potential faces adjacent to a 2D grid edge `e`, counted as active in `B`. -/
def incidentActiveFaceCount2D {h w : ℕ} (B : Fin h → Fin w → Bool) : Edge2D → ℕ
  | .horiz i j =>
      (if sampleField2D B ((i : ℤ) - 1) j then 1 else 0) +
      (if sampleField2D B i j then 1 else 0)
  | .vert i j =>
      (if sampleField2D B i ((j : ℤ) - 1) then 1 else 0) +
      (if sampleField2D B i j then 1 else 0)

/-- Exterior (boundary) edges of a 2D binary field: edges incident to exactly one active face. -/
def boundaryEdges2D {h w : ℕ} (B : Fin h → Fin w → Bool) : Finset Edge2D :=
  (complexOfField2D B).edges.filter (fun e ↦ incidentActiveFaceCount2D B e = 1)

/-- Interior edges of a 2D binary field: edges shared by two active faces. -/
def interiorEdges2D {h w : ℕ} (B : Fin h → Fin w → Bool) : Finset Edge2D :=
  (complexOfField2D B).edges.filter (fun e ↦ incidentActiveFaceCount2D B e = 2)

/-- Global perimeter of a 2D binary field: the number of exterior (boundary) edges. -/
def perimeter2D {h w : ℕ} (B : Fin h → Fin w → Bool) : ℕ :=
  (boundaryEdges2D B).card

/-- Grid vertices `(i, j)` where all four surrounding pixels are active (`Q₄` blocks). -/
def fullBlocks2D {h w : ℕ} (B : Fin h → Fin w → Bool) : Finset (Fin (h + 1) × Fin (w + 1)) :=
  Finset.univ.filter fun v ↦
    sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) = true ∧
    sampleField2D B ((v.1.val : ℤ) - 1) v.2.val = true ∧
    sampleField2D B v.1.val ((v.2.val : ℤ) - 1) = true ∧
    sampleField2D B v.1.val v.2.val = true

/-- Grid vertices `(i, j)` where two diagonally opposite surrounding pixels are active and the
other two are inactive (`Q_d` pinch vertices, which split into two vertices under 4-connectivity).
-/
def pinchVertices2D {h w : ℕ} (B : Fin h → Fin w → Bool) : Finset (Fin (h + 1) × Fin (w + 1)) :=
  Finset.univ.filter fun v ↦
    let a := sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1)
    let b := sampleField2D B ((v.1.val : ℤ) - 1) v.2.val
    let c := sampleField2D B v.1.val ((v.2.val : ℤ) - 1)
    let d := sampleField2D B v.1.val v.2.val
    (a = true ∧ d = true ∧ b = false ∧ c = false) ∨
    (b = true ∧ c = true ∧ a = false ∧ d = false)

/-- Number of 4-connected vertices of a 2D binary field, resolving diagonal pinch vertices into two
separate edge-connected corner clusters. -/
def vertices4C {h w : ℕ} (B : Fin h → Fin w → Bool) : ℕ :=
  (complexOfField2D B).vertices.card + (pinchVertices2D B).card

/-- Primal 4-connected (edge-adjacency) Euler characteristic $V_{4\mathrm{C}} - E + F$. -/
def eulerChar4C {h w : ℕ} (B : Fin h → Fin w → Bool) : ℤ :=
  (vertices4C B : ℤ) - ((complexOfField2D B).edges.card : ℤ) +
    ((complexOfField2D B).faces.card : ℤ)

/-- Dual 4-connected Euler characteristic $V^* - E^* + F^*$ of the dual pixel-center cubical
complex (active pixels as 0-cells, 4-adjacent pixel pairs as 1-cells, $2 \times 2$ active blocks as
2-cells). -/
def dualEulerChar4C {h w : ℕ} (B : Fin h → Fin w → Bool) : ℤ :=
  (area2D B : ℤ) - ((interiorEdges2D B).card : ℤ) + ((fullBlocks2D B).card : ℤ)

theorem sublevelBinary2D_apply {h w : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → α) (c : α) (i : Fin h) (j : Fin w) :
    sublevelBinary2D f c i j = decide (f i j ≤ c) := by rfl

theorem sublevelComplex2D_eq {h w : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → α) (c : α) :
    sublevelComplex2D f c = complexOfField2D (sublevelBinary2D f c) := by rfl

theorem sampleField2D_of_lt {h w : ℕ} (B : Fin h → Fin w → Bool) {i j : ℕ}
    (hi : i < h) (hj : j < w) :
    sampleField2D B i j = B ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold sampleField2D
  simp [hi, hj]

theorem sampleField2D_of_neg_row {h w : ℕ} (B : Fin h → Fin w → Bool) {r c : ℤ} (hr : r < 0) :
    sampleField2D B r c = false := by
  unfold sampleField2D
  rw [dite_eq_right (fun h ↦ absurd h.1 (by omega))]

theorem sampleField2D_of_neg_col {h w : ℕ} (B : Fin h → Fin w → Bool) {r c : ℤ} (hc : c < 0) :
    sampleField2D B r c = false := by
  unfold sampleField2D
  split_ifs with hr hcc
  · omega
  · rfl
  · rfl

theorem sampleField2D_of_ge_row {h w : ℕ} (B : Fin h → Fin w → Bool) {r c : ℤ} (hr : h ≤ r) :
    sampleField2D B r c = false := by
  unfold sampleField2D
  rw [dite_eq_right (fun h ↦ absurd h.2 (by omega))]

theorem sampleField2D_of_ge_col {h w : ℕ} (B : Fin h → Fin w → Bool) {r c : ℤ} (hc : w ≤ c) :
    sampleField2D B r c = false := by
  unfold sampleField2D
  split_ifs with hr hcc
  · omega
  · rfl
  · rfl

theorem mem_complexOfField2D_vertices_bounds {h w : ℕ} (B : Fin h → Fin w → Bool) {v : Coord2D}
    (hv : v ∈ (complexOfField2D B).vertices) : v.row < h + 1 ∧ v.col < w + 1 := by
  rw [mem_complexOfField2D_vertices_iff] at hv
  rcases hv with h1 | h1 | h1 | h1 <;>
    · rw [sampleField2D_eq_true_iff] at h1
      rcases h1 with ⟨a, b, ha, hb, _⟩
      omega

theorem mem_complexOfField2D_edges_bounds {h w : ℕ} (B : Fin h → Fin w → Bool) {e : Edge2D}
    (he : e ∈ (complexOfField2D B).edges) :
    match e with
    | .horiz i j => i < h + 1 ∧ j < w
    | .vert i j => i < h ∧ j < w + 1 := by
  rw [mem_complexOfField2D_edges_iff] at he
  cases e with
  | horiz i j =>
    rcases he with h1 | h1 <;>
      · rw [sampleField2D_eq_true_iff] at h1
        rcases h1 with ⟨a, b, ha, hb, _⟩
        omega
  | vert i j =>
    rcases he with h1 | h1 <;>
      · rw [sampleField2D_eq_true_iff] at h1
        rcases h1 with ⟨a, b, ha, hb, _⟩
        omega

theorem mem_boundaryEdges2D_iff {h w : ℕ} (B : Fin h → Fin w → Bool) (e : Edge2D) :
    e ∈ boundaryEdges2D B ↔
      match e with
      | .horiz i j =>
          sampleField2D B ((i : ℤ) - 1) j ≠ sampleField2D B i j
      | .vert i j =>
          sampleField2D B i ((j : ℤ) - 1) ≠ sampleField2D B i j := by
  rw [boundaryEdges2D, Finset.mem_filter, mem_complexOfField2D_edges_iff]
  cases e with
  | horiz i j =>
    simp only [incidentActiveFaceCount2D]
    cases sampleField2D B ((i : ℤ) - 1) j <;> cases sampleField2D B i j <;> simp
  | vert i j =>
    simp only [incidentActiveFaceCount2D]
    cases sampleField2D B i ((j : ℤ) - 1) <;> cases sampleField2D B i j <;> simp

theorem mem_interiorEdges2D_iff {h w : ℕ} (B : Fin h → Fin w → Bool) (e : Edge2D) :
    e ∈ interiorEdges2D B ↔
      match e with
      | .horiz i j =>
          sampleField2D B ((i : ℤ) - 1) j = true ∧ sampleField2D B i j = true
      | .vert i j =>
          sampleField2D B i ((j : ℤ) - 1) = true ∧ sampleField2D B i j = true := by
  rw [interiorEdges2D, Finset.mem_filter, mem_complexOfField2D_edges_iff]
  cases e with
  | horiz i j =>
    simp only [incidentActiveFaceCount2D]
    cases sampleField2D B ((i : ℤ) - 1) j <;> cases sampleField2D B i j <;> simp
  | vert i j =>
    simp only [incidentActiveFaceCount2D]
    cases sampleField2D B i ((j : ℤ) - 1) <;> cases sampleField2D B i j <;> simp

theorem area2D_eq_faces_card {h w : ℕ} (B : Fin h → Fin w → Bool) :
    area2D B = (complexOfField2D B).faces.card := by rfl

theorem perimeter2D_eq_card {h w : ℕ} (B : Fin h → Fin w → Bool) :
    perimeter2D B = (boundaryEdges2D B).card := by rfl

theorem eulerChar4C_eq {h w : ℕ} (B : Fin h → Fin w → Bool) :
    eulerChar4C B = ((complexOfField2D B).vertices.card + (pinchVertices2D B).card : ℤ) -
      ((complexOfField2D B).edges.card : ℤ) + ((complexOfField2D B).faces.card : ℤ) := by
  simp [eulerChar4C, vertices4C]

theorem dualEulerChar4C_eq {h w : ℕ} (B : Fin h → Fin w → Bool) :
    dualEulerChar4C B = ((complexOfField2D B).faces.card : ℤ) -
      ((interiorEdges2D B).card : ℤ) + ((fullBlocks2D B).card : ℤ) := by rfl

theorem mem_fullBlocks2D_iff {h w : ℕ} (B : Fin h → Fin w → Bool)
    (v : Fin (h + 1) × Fin (w + 1)) :
    v ∈ fullBlocks2D B ↔
      sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) = true ∧
      sampleField2D B ((v.1.val : ℤ) - 1) v.2.val = true ∧
      sampleField2D B v.1.val ((v.2.val : ℤ) - 1) = true ∧
      sampleField2D B v.1.val v.2.val = true := by
  simp [fullBlocks2D]

theorem mem_pinchVertices2D_iff {h w : ℕ} (B : Fin h → Fin w → Bool)
    (v : Fin (h + 1) × Fin (w + 1)) :
    v ∈ pinchVertices2D B ↔
      (sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) = true ∧
       sampleField2D B v.1.val v.2.val = true ∧
       sampleField2D B ((v.1.val : ℤ) - 1) v.2.val = false ∧
       sampleField2D B v.1.val ((v.2.val : ℤ) - 1) = false) ∨
      (sampleField2D B ((v.1.val : ℤ) - 1) v.2.val = true ∧
       sampleField2D B v.1.val ((v.2.val : ℤ) - 1) = true ∧
       sampleField2D B ((v.1.val : ℤ) - 1) ((v.2.val : ℤ) - 1) = false ∧
       sampleField2D B v.1.val v.2.val = false) := by
  simp [pinchVertices2D]

/-! ## 3D Cubical Cells and Complexes -/

/-- A 3D integer lattice coordinate `(row, col, depth)` indexing a grid vertex or unit voxel
`[row, row + 1] × [col, col + 1] × [depth, depth + 1]`. -/
@[ext]
structure Coord3D where
  /-- Row index (height coordinate). -/
  row : ℕ
  /-- Column index (width coordinate). -/
  col : ℕ
  /-- Depth index. -/
  depth : ℕ
  deriving DecidableEq, Repr

instance : Inhabited Coord3D := ⟨⟨0, 0, 0⟩⟩

/-- A unit grid edge in the 3D integer lattice. -/
inductive Edge3D where
  /-- Edge along the row axis from `(i, j, k)` to `(i + 1, j, k)`. -/
  | rowEdge (i j k : ℕ) : Edge3D
  /-- Edge along the column axis from `(i, j, k)` to `(i, j + 1, k)`. -/
  | colEdge (i j k : ℕ) : Edge3D
  /-- Edge along the depth axis from `(i, j, k)` to `(i, j, k + 1)`. -/
  | depthEdge (i j k : ℕ) : Edge3D
  deriving DecidableEq, Repr

/-- The two endpoint vertices of a 3D unit grid edge. -/
def Edge3D.endpoints : Edge3D → Finset Coord3D
  | .rowEdge i j k => {⟨i, j, k⟩, ⟨i + 1, j, k⟩}
  | .colEdge i j k => {⟨i, j, k⟩, ⟨i, j + 1, k⟩}
  | .depthEdge i j k => {⟨i, j, k⟩, ⟨i, j, k + 1⟩}

/-- A unit square face in the 3D integer lattice. -/
inductive Face3D where
  /-- Face orthogonal to the row axis: `{i} × [j, j + 1] × [k, k + 1]`. -/
  | colDepth (i j k : ℕ) : Face3D
  /-- Face orthogonal to the column axis: `[i, i + 1] × {j} × [k, k + 1]`. -/
  | rowDepth (i j k : ℕ) : Face3D
  /-- Face orthogonal to the depth axis: `[i, i + 1] × [j, j + 1] × {k}`. -/
  | rowCol (i j k : ℕ) : Face3D
  deriving DecidableEq, Repr

/-- The four boundary edges of a 3D unit square face. -/
def Face3D.edges : Face3D → Finset Edge3D
  | .colDepth i j k =>
      {.colEdge i j k, .colEdge i j (k + 1), .depthEdge i j k, .depthEdge i (j + 1) k}
  | .rowDepth i j k =>
      {.rowEdge i j k, .rowEdge i j (k + 1), .depthEdge i j k, .depthEdge (i + 1) j k}
  | .rowCol i j k =>
      {.rowEdge i j k, .rowEdge i (j + 1) k, .colEdge i j k, .colEdge (i + 1) j k}

/-- The six boundary faces of the unit voxel at `v`. -/
def voxelFaces (v : Coord3D) : Finset Face3D :=
  {.colDepth v.row v.col v.depth, .colDepth (v.row + 1) v.col v.depth,
   .rowDepth v.row v.col v.depth, .rowDepth v.row (v.col + 1) v.depth,
   .rowCol v.row v.col v.depth, .rowCol v.row v.col (v.depth + 1)}

/-- The twelve boundary edges of the unit voxel at `v`. -/
def voxelEdges (v : Coord3D) : Finset Edge3D :=
  (voxelFaces v).biUnion Face3D.edges

/-- The eight corner vertices of the unit voxel at `v`. -/
def voxelVertices (v : Coord3D) : Finset Coord3D :=
  (voxelEdges v).biUnion Edge3D.endpoints

/-- A finite 3D cubical complex consisting of vertices, edges, faces, and voxels, closed under
taking boundary cells. -/
@[ext]
structure CubicalComplex3D where
  /-- 0-dimensional cubical cells (vertices). -/
  vertices : Finset Coord3D
  /-- 1-dimensional cubical cells (edges). -/
  edges : Finset Edge3D
  /-- 2-dimensional cubical cells (faces). -/
  faces : Finset Face3D
  /-- 3-dimensional cubical cells (cells/voxels). -/
  voxels : Finset Coord3D
  /-- Every edge has both endpoints in `vertices`. -/
  edge_closed : ∀ e ∈ edges, e.endpoints ⊆ vertices
  /-- Every face has all four boundary edges in `edges`. -/
  face_closed : ∀ f ∈ faces, f.edges ⊆ edges
  /-- Every voxel has all six boundary faces in `faces`. -/
  voxel_closed : ∀ v ∈ voxels, voxelFaces v ⊆ faces

namespace CubicalComplex3D

/-- The empty 3D cubical complex. -/
def empty : CubicalComplex3D where
  vertices := ∅
  edges := ∅
  faces := ∅
  voxels := ∅
  edge_closed _ h := absurd h (Finset.notMem_empty _)
  face_closed _ h := absurd h (Finset.notMem_empty _)
  voxel_closed _ h := absurd h (Finset.notMem_empty _)

instance : EmptyCollection CubicalComplex3D := ⟨empty⟩

/-- The Euler characteristic $\chi = V - E + F - C$ of a 3D cubical complex
(Equation (2.1), `eqn:EC_formula`). -/
def eulerChar (K : CubicalComplex3D) : ℤ :=
  (K.vertices.card : ℤ) - (K.edges.card : ℤ) + (K.faces.card : ℤ) - (K.voxels.card : ℤ)

/-- Formula relating `K.eulerChar` to its cell counts $V - E + F - C$. -/
theorem eulerChar_eq (K : CubicalComplex3D) :
    K.eulerChar = (K.vertices.card : ℤ) - (K.edges.card : ℤ) +
      (K.faces.card : ℤ) - (K.voxels.card : ℤ) := by rfl

/-- Componentwise union of two 3D cubical complexes. -/
def union (A B : CubicalComplex3D) : CubicalComplex3D where
  vertices := A.vertices ∪ B.vertices
  edges := A.edges ∪ B.edges
  faces := A.faces ∪ B.faces
  voxels := A.voxels ∪ B.voxels
  edge_closed e he := by
    rcases Finset.mem_union.mp he with hA | hB
    · exact (A.edge_closed e hA).trans Finset.subset_union_left
    · exact (B.edge_closed e hB).trans Finset.subset_union_right
  face_closed f hf := by
    rcases Finset.mem_union.mp hf with hA | hB
    · exact (A.face_closed f hA).trans Finset.subset_union_left
    · exact (B.face_closed f hB).trans Finset.subset_union_right
  voxel_closed v hv := by
    rcases Finset.mem_union.mp hv with hA | hB
    · exact (A.voxel_closed v hA).trans Finset.subset_union_left
    · exact (B.voxel_closed v hB).trans Finset.subset_union_right

/-- Componentwise intersection of two 3D cubical complexes. -/
def inter (A B : CubicalComplex3D) : CubicalComplex3D where
  vertices := A.vertices ∩ B.vertices
  edges := A.edges ∩ B.edges
  faces := A.faces ∩ B.faces
  voxels := A.voxels ∩ B.voxels
  edge_closed e he := by
    rcases Finset.mem_inter.mp he with ⟨hA, hB⟩
    exact Finset.subset_inter (A.edge_closed e hA) (B.edge_closed e hB)
  face_closed f hf := by
    rcases Finset.mem_inter.mp hf with ⟨hA, hB⟩
    exact Finset.subset_inter (A.face_closed f hA) (B.face_closed f hB)
  voxel_closed v hv := by
    rcases Finset.mem_inter.mp hv with ⟨hA, hB⟩
    exact Finset.subset_inter (A.voxel_closed v hA) (B.voxel_closed v hB)

instance : Union CubicalComplex3D := ⟨union⟩
instance : Inter CubicalComplex3D := ⟨inter⟩

@[simp]
theorem eulerChar_empty : (∅ : CubicalComplex3D).eulerChar = 0 := by
  change ((∅ : Finset Coord3D).card : ℤ) - (∅ : Finset Edge3D).card +
    (∅ : Finset Face3D).card - (∅ : Finset Coord3D).card = 0
  simp

/-- Inclusion-exclusion principle for the Euler characteristic of 3D cubical complexes
(Equation (2.3), `eqn:inclusion_exclusion`):
$\chi(A \cup B) = \chi(A) + \chi(B) - \chi(A \cap B)$. -/
theorem eulerChar_union (A B : CubicalComplex3D) :
    (A ∪ B).eulerChar = A.eulerChar + B.eulerChar - (A ∩ B).eulerChar := by
  have hv := Finset.card_union_add_card_inter A.vertices B.vertices
  have he := Finset.card_union_add_card_inter A.edges B.edges
  have hf := Finset.card_union_add_card_inter A.faces B.faces
  have hc := Finset.card_union_add_card_inter A.voxels B.voxels
  change ((A.vertices ∪ B.vertices).card : ℤ) - (A.edges ∪ B.edges).card +
    (A.faces ∪ B.faces).card - (A.voxels ∪ B.voxels).card =
    ((A.vertices.card : ℤ) - A.edges.card + A.faces.card - A.voxels.card) +
    ((B.vertices.card : ℤ) - B.edges.card + B.faces.card - B.voxels.card) -
    ((A.vertices ∩ B.vertices).card - (A.edges ∩ B.edges).card +
      (A.faces ∩ B.faces).card - (A.voxels ∩ B.voxels).card)
  omega

/-- The 3D cubical complex generated by a finite set of voxels (closing downward to all incident
faces, edges, and vertices, corresponding to 26-connectivity). -/
def ofVoxels (V : Finset Coord3D) : CubicalComplex3D where
  vertices := V.biUnion voxelVertices
  edges := V.biUnion voxelEdges
  faces := V.biUnion voxelFaces
  voxels := V
  edge_closed e he := by
    rcases Finset.mem_biUnion.mp he with ⟨v, hv, hve⟩
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_biUnion.mpr ⟨e, hve, hu⟩⟩
  face_closed f hf := by
    rcases Finset.mem_biUnion.mp hf with ⟨v, hv, hvf⟩
    intro e he
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_biUnion.mpr ⟨f, hvf, he⟩⟩
  voxel_closed v hv := Finset.subset_biUnion_of_mem voxelFaces hv

theorem ofVoxels_union (V₁ V₂ : Finset Coord3D) :
    ofVoxels (V₁ ∪ V₂) = ofVoxels V₁ ∪ ofVoxels V₂ := by
  ext x <;> simp [ofVoxels, Union.union, union, or_and_right, exists_or]

end CubicalComplex3D

/-! ## 3D Binary Fields, Sublevel Filtrations, and Global Descriptors -/

/-- The active voxel coordinates of a 3D binary field `B : Fin h → Fin w → Fin d → Bool`. -/
def activeVoxels3D {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) : Finset Coord3D :=
  (Finset.univ.filter (fun p : Fin h × Fin w × Fin d ↦ B p.1 p.2.1 p.2.2 = true)).image
    (fun p ↦ ⟨p.1.val, p.2.1.val, p.2.2.val⟩)

/-- The 26-connected 3D cubical complex generated by the active voxels of `B`. -/
def complexOfField3D {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) : CubicalComplex3D :=
  CubicalComplex3D.ofVoxels (activeVoxels3D B)

/-- The sublevel set $g^-_c(f) = \{(i, j, k) \mid f(i, j, k) \le c\}$ of a 3D field. -/
def sublevelSet3D {h w d : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → Fin d → α) (c : α) : Finset (Fin h × Fin w × Fin d) :=
  Finset.univ.filter (fun p ↦ f p.1 p.2.1 p.2.2 ≤ c)

/-- The binary indicator field of the 3D sublevel set $g^-_c(f)$. -/
def sublevelBinary3D {h w d : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → Fin d → α) (c : α) : Fin h → Fin w → Fin d → Bool :=
  fun i j k ↦ decide (f i j k ≤ c)

/-- The 3D cubical complex at sublevel filtration threshold `c`. -/
def sublevelComplex3D {h w d : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → Fin d → α) (c : α) : CubicalComplex3D :=
  complexOfField3D (sublevelBinary3D f c)

theorem sublevelSet3D_mono {h w d : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → Fin d → α) {c₁ c₂ : α} (hc : c₁ ≤ c₂) :
    sublevelSet3D f c₁ ⊆ sublevelSet3D f c₂ := by
  intro p hp
  simp only [sublevelSet3D, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact le_trans hp hc

/-- Safe lookup of a 3D binary field at integer coordinates `(r, c, z)`, returning `false` outside
`[0, h) × [0, w) × [0, d)`. -/
def sampleField3D {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) (r c z : ℤ) : Bool :=
  if hr : 0 ≤ r ∧ r < h then
    if hc : 0 ≤ c ∧ c < w then
      if hz : 0 ≤ z ∧ z < d then
        B ⟨r.toNat, by omega⟩ ⟨c.toNat, by omega⟩ ⟨z.toNat, by omega⟩
      else false
    else false
  else false

/-- Semantic characterization of `sampleField3D`. -/
theorem sampleField3D_eq_true_iff {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) (r c z : ℤ) :
    sampleField3D B r c z = true ↔
      ∃ (i : Fin h) (j : Fin w) (k : Fin d),
        r = i.val ∧ c = j.val ∧ z = k.val ∧ B i j k = true := by
  unfold sampleField3D
  split_ifs with hr hc hz
  · constructor
    · intro hB
      exact ⟨⟨r.toNat, by omega⟩, ⟨c.toNat, by omega⟩, ⟨z.toNat, by omega⟩,
        by dsimp; omega, by dsimp; omega, by dsimp; omega, hB⟩
    · rintro ⟨i, j, k, rfl, rfl, rfl, hB⟩
      simpa using hB
  · constructor
    · intro h; simp at h
    · rintro ⟨i, j, k, rfl, rfl, rfl, _⟩; exact absurd ⟨Int.natCast_nonneg _, by omega⟩ hz
  · constructor
    · intro h; simp at h
    · rintro ⟨i, j, k, rfl, rfl, rfl, _⟩; exact absurd ⟨Int.natCast_nonneg _, by omega⟩ hc
  · constructor
    · intro h; simp at h
    · rintro ⟨i, j, k, rfl, rfl, rfl, _⟩; exact absurd ⟨Int.natCast_nonneg _, by omega⟩ hr

theorem mem_activeVoxels3D_iff {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) (v : Coord3D) :
    v ∈ activeVoxels3D B ↔ sampleField3D B v.row v.col v.depth = true := by
  rw [activeVoxels3D, Finset.mem_image, sampleField3D_eq_true_iff]
  constructor
  · rintro ⟨⟨i, j, k⟩, hp, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨i, j, k, rfl, rfl, rfl, hp⟩
  · rintro ⟨i, j, k, h1, h2, h3, hB⟩
    refine ⟨(i, j, k), by simp [hB], ?_⟩
    ext <;> dsimp <;> omega

theorem mem_complexOfField3D_voxels_iff {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    (v : Coord3D) :
    v ∈ (complexOfField3D B).voxels ↔ sampleField3D B v.row v.col v.depth = true :=
  mem_activeVoxels3D_iff B v

theorem mem_complexOfField3D_faces_iff {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    (f : Face3D) :
    f ∈ (complexOfField3D B).faces ↔
      match f with
      | .colDepth i j k =>
          sampleField3D B ((i : ℤ) - 1) j k = true ∨ sampleField3D B i j k = true
      | .rowDepth i j k =>
          sampleField3D B i ((j : ℤ) - 1) k = true ∨ sampleField3D B i j k = true
      | .rowCol i j k =>
          sampleField3D B i j ((k : ℤ) - 1) = true ∨ sampleField3D B i j k = true := by
  change f ∈ (activeVoxels3D B).biUnion voxelFaces ↔ _
  rw [Finset.mem_biUnion]
  cases f with
  | colDepth i j k =>
    constructor
    · rintro ⟨v, hv, hvf⟩
      rw [mem_activeVoxels3D_iff] at hv
      simp only [voxelFaces, Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with h | h | h | h | h | h
      · cases h; exact Or.inr hv
      · cases h; left; simpa using hv
      · cases h
      · cases h
      · cases h
      · cases h
    · rintro (h | h)
      · rw [sampleField3D_eq_true_iff] at h
        rcases h with ⟨a, b, c, ha, hb, hc, hB⟩
        refine ⟨⟨a.val, b.val, c.val⟩, (mem_activeVoxels3D_iff B _).mpr ?_, ?_⟩
        · exact (sampleField3D_eq_true_iff B _ _ _).mpr ⟨a, b, c, rfl, rfl, rfl, hB⟩
        · have h1 : a.val + 1 = i := by omega
          have h2 : b.val = j := by omega
          have h3 : c.val = k := by omega
          simp [voxelFaces, h1, h2, h3]
      · refine ⟨⟨i, j, k⟩, (mem_activeVoxels3D_iff B _).mpr h, by simp [voxelFaces]⟩
  | rowDepth i j k =>
    constructor
    · rintro ⟨v, hv, hvf⟩
      rw [mem_activeVoxels3D_iff] at hv
      simp only [voxelFaces, Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with h | h | h | h | h | h
      · cases h
      · cases h
      · cases h; exact Or.inr hv
      · cases h; left; simpa using hv
      · cases h
      · cases h
    · rintro (h | h)
      · rw [sampleField3D_eq_true_iff] at h
        rcases h with ⟨a, b, c, ha, hb, hc, hB⟩
        refine ⟨⟨a.val, b.val, c.val⟩, (mem_activeVoxels3D_iff B _).mpr ?_, ?_⟩
        · exact (sampleField3D_eq_true_iff B _ _ _).mpr ⟨a, b, c, rfl, rfl, rfl, hB⟩
        · have h1 : a.val = i := by omega
          have h2 : b.val + 1 = j := by omega
          have h3 : c.val = k := by omega
          simp [voxelFaces, h1, h2, h3]
      · refine ⟨⟨i, j, k⟩, (mem_activeVoxels3D_iff B _).mpr h, by simp [voxelFaces]⟩
  | rowCol i j k =>
    constructor
    · rintro ⟨v, hv, hvf⟩
      rw [mem_activeVoxels3D_iff] at hv
      simp only [voxelFaces, Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with h | h | h | h | h | h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h; exact Or.inr hv
      · cases h; left; simpa using hv
    · rintro (h | h)
      · rw [sampleField3D_eq_true_iff] at h
        rcases h with ⟨a, b, c, ha, hb, hc, hB⟩
        refine ⟨⟨a.val, b.val, c.val⟩, (mem_activeVoxels3D_iff B _).mpr ?_, ?_⟩
        · exact (sampleField3D_eq_true_iff B _ _ _).mpr ⟨a, b, c, rfl, rfl, rfl, hB⟩
        · have h1 : a.val = i := by omega
          have h2 : b.val = j := by omega
          have h3 : c.val + 1 = k := by omega
          simp [voxelFaces, h1, h2, h3]
      · refine ⟨⟨i, j, k⟩, (mem_activeVoxels3D_iff B _).mpr h, by simp [voxelFaces]⟩

theorem mem_complexOfField3D_edges_iff {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    (e : Edge3D) :
    e ∈ (complexOfField3D B).edges ↔
      match e with
      | .rowEdge i j k =>
          sampleField3D B i ((j : ℤ) - 1) ((k : ℤ) - 1) = true ∨
          sampleField3D B i ((j : ℤ) - 1) k = true ∨
          sampleField3D B i j ((k : ℤ) - 1) = true ∨
          sampleField3D B i j k = true
      | .colEdge i j k =>
          sampleField3D B ((i : ℤ) - 1) j ((k : ℤ) - 1) = true ∨
          sampleField3D B ((i : ℤ) - 1) j k = true ∨
          sampleField3D B i j ((k : ℤ) - 1) = true ∨
          sampleField3D B i j k = true
      | .depthEdge i j k =>
          sampleField3D B ((i : ℤ) - 1) ((j : ℤ) - 1) k = true ∨
          sampleField3D B ((i : ℤ) - 1) j k = true ∨
          sampleField3D B i ((j : ℤ) - 1) k = true ∨
          sampleField3D B i j k = true := by
  have hbi : e ∈ (complexOfField3D B).edges ↔
      ∃ f ∈ (complexOfField3D B).faces, e ∈ f.edges := by
    change e ∈ (activeVoxels3D B).biUnion voxelEdges ↔
      ∃ f ∈ (activeVoxels3D B).biUnion voxelFaces, e ∈ f.edges
    simp only [voxelEdges, Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hv, f, hvf, hfe⟩; exact ⟨f, ⟨v, hv, hvf⟩, hfe⟩
    · rintro ⟨f, ⟨v, hv, hvf⟩, hfe⟩; exact ⟨v, hv, f, hvf, hfe⟩
  rw [hbi]
  cases e with
  | rowEdge i j k =>
    constructor
    · rintro ⟨f, hf, hfe⟩
      rw [mem_complexOfField3D_faces_iff] at hf
      cases f with
      | colDepth a b c => simp [Face3D.edges] at hfe
      | rowDepth a b c =>
        simp only [Face3D.edges, Finset.mem_insert, Finset.mem_singleton] at hfe
        rcases hfe with h | h | h | h
        · cases h; exact hf.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inr h)))
        · cases h
          exact hf.elim (fun h ↦ Or.inl (by simpa using h))
            (fun h ↦ Or.inr (Or.inr (Or.inl (by simpa using h))))
        · cases h
        · cases h
      | rowCol a b c =>
        simp only [Face3D.edges, Finset.mem_insert, Finset.mem_singleton] at hfe
        rcases hfe with h | h | h | h
        · cases h
          exact hf.elim (fun h ↦ Or.inr (Or.inr (Or.inl h))) (fun h ↦ Or.inr (Or.inr (Or.inr h)))
        · cases h
          exact hf.elim (fun h ↦ Or.inl (by simpa using h))
            (fun h ↦ Or.inr (Or.inl (by simpa using h)))
        · cases h
        · cases h
    · rintro (h | h | h | h)
      · rw [sampleField3D_eq_true_iff] at h
        rcases h with ⟨a, b, c, ha, hb, hc, hB⟩
        refine ⟨.rowDepth i j c.val, (mem_complexOfField3D_faces_iff B _).mpr ?_, ?_⟩
        · left; exact (sampleField3D_eq_true_iff B _ _ _).mpr ⟨a, b, c, ha, hb, rfl, hB⟩
        · have hc' : c.val + 1 = k := by omega
          simp [Face3D.edges, hc']
      · exact ⟨.rowDepth i j k, (mem_complexOfField3D_faces_iff B _).mpr (Or.inl h),
          by simp [Face3D.edges]⟩
      · exact ⟨.rowCol i j k, (mem_complexOfField3D_faces_iff B _).mpr (Or.inl h),
          by simp [Face3D.edges]⟩
      · exact ⟨.rowDepth i j k, (mem_complexOfField3D_faces_iff B _).mpr (Or.inr h),
          by simp [Face3D.edges]⟩
  | colEdge i j k =>
    constructor
    · rintro ⟨f, hf, hfe⟩
      rw [mem_complexOfField3D_faces_iff] at hf
      cases f with
      | colDepth a b c =>
        simp only [Face3D.edges, Finset.mem_insert, Finset.mem_singleton] at hfe
        rcases hfe with h | h | h | h
        · cases h; exact hf.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inr h)))
        · cases h
          exact hf.elim (fun h ↦ Or.inl (by simpa using h))
            (fun h ↦ Or.inr (Or.inr (Or.inl (by simpa using h))))
        · cases h
        · cases h
      | rowDepth a b c => simp [Face3D.edges] at hfe
      | rowCol a b c =>
        simp only [Face3D.edges, Finset.mem_insert, Finset.mem_singleton] at hfe
        rcases hfe with h | h | h | h
        · cases h
        · cases h
        · cases h
          exact hf.elim (fun h ↦ Or.inr (Or.inr (Or.inl h))) (fun h ↦ Or.inr (Or.inr (Or.inr h)))
        · cases h
          exact hf.elim (fun h ↦ Or.inl (by simpa using h))
            (fun h ↦ Or.inr (Or.inl (by simpa using h)))
    · rintro (h | h | h | h)
      · rw [sampleField3D_eq_true_iff] at h
        rcases h with ⟨a, b, c, ha, hb, hc, hB⟩
        refine ⟨.colDepth i j c.val, (mem_complexOfField3D_faces_iff B _).mpr ?_, ?_⟩
        · left; exact (sampleField3D_eq_true_iff B _ _ _).mpr ⟨a, b, c, ha, hb, rfl, hB⟩
        · have hc' : c.val + 1 = k := by omega
          simp [Face3D.edges, hc']
      · exact ⟨.colDepth i j k, (mem_complexOfField3D_faces_iff B _).mpr (Or.inl h),
          by simp [Face3D.edges]⟩
      · exact ⟨.rowCol i j k, (mem_complexOfField3D_faces_iff B _).mpr (Or.inl h),
          by simp [Face3D.edges]⟩
      · exact ⟨.colDepth i j k, (mem_complexOfField3D_faces_iff B _).mpr (Or.inr h),
          by simp [Face3D.edges]⟩
  | depthEdge i j k =>
    constructor
    · rintro ⟨f, hf, hfe⟩
      rw [mem_complexOfField3D_faces_iff] at hf
      cases f with
      | colDepth a b c =>
        simp only [Face3D.edges, Finset.mem_insert, Finset.mem_singleton] at hfe
        rcases hfe with h | h | h | h
        · cases h
        · cases h
        · cases h
          exact hf.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inr h)))
        · cases h
          exact hf.elim (fun h ↦ Or.inl (by simpa using h))
            (fun h ↦ Or.inr (Or.inr (Or.inl (by simpa using h))))
      | rowDepth a b c =>
        simp only [Face3D.edges, Finset.mem_insert, Finset.mem_singleton] at hfe
        rcases hfe with h | h | h | h
        · cases h
        · cases h
        · cases h
          exact hf.elim (fun h ↦ Or.inr (Or.inr (Or.inl h))) (fun h ↦ Or.inr (Or.inr (Or.inr h)))
        · cases h
          exact hf.elim (fun h ↦ Or.inl (by simpa using h))
            (fun h ↦ Or.inr (Or.inl (by simpa using h)))
      | rowCol a b c => simp [Face3D.edges] at hfe
    · rintro (h | h | h | h)
      · rw [sampleField3D_eq_true_iff] at h
        rcases h with ⟨a, b, c, ha, hb, hc, hB⟩
        refine ⟨.colDepth i b.val k, (mem_complexOfField3D_faces_iff B _).mpr ?_, ?_⟩
        · left; exact (sampleField3D_eq_true_iff B _ _ _).mpr ⟨a, b, c, ha, rfl, hc, hB⟩
        · have hb' : b.val + 1 = j := by omega
          simp [Face3D.edges, hb']
      · exact ⟨.colDepth i j k, (mem_complexOfField3D_faces_iff B _).mpr (Or.inl h),
          by simp [Face3D.edges]⟩
      · exact ⟨.rowDepth i j k, (mem_complexOfField3D_faces_iff B _).mpr (Or.inl h),
          by simp [Face3D.edges]⟩
      · exact ⟨.colDepth i j k, (mem_complexOfField3D_faces_iff B _).mpr (Or.inr h),
          by simp [Face3D.edges]⟩

theorem mem_complexOfField3D_vertices_iff {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    (v : Coord3D) :
    v ∈ (complexOfField3D B).vertices ↔
      ∃ (di dj dk : Fin 2),
        sampleField3D B ((v.row : ℤ) - 1 + di.val) ((v.col : ℤ) - 1 + dj.val)
          ((v.depth : ℤ) - 1 + dk.val) = true := by
  have hbi : v ∈ (complexOfField3D B).vertices ↔
      ∃ e ∈ (complexOfField3D B).edges, v ∈ e.endpoints := by
    change v ∈ (activeVoxels3D B).biUnion voxelVertices ↔
      ∃ e ∈ (activeVoxels3D B).biUnion voxelEdges, v ∈ e.endpoints
    simp only [voxelVertices, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, e, hue, hev⟩; exact ⟨e, ⟨u, hu, hue⟩, hev⟩
    · rintro ⟨e, ⟨u, hu, hue⟩, hev⟩; exact ⟨u, hu, e, hue, hev⟩
  rw [hbi]
  constructor
  · rintro ⟨e, he, hev⟩
    rw [mem_complexOfField3D_edges_iff] at he
    cases e with
    | rowEdge a b c =>
      simp only [Edge3D.endpoints, Finset.mem_insert, Finset.mem_singleton] at hev
      rcases hev with rfl | rfl
      · rcases he with h | h | h | h
        · exact ⟨1, 0, 0, by simpa using h⟩
        · exact ⟨1, 0, 1, by simpa using h⟩
        · exact ⟨1, 1, 0, by simpa using h⟩
        · exact ⟨1, 1, 1, by simpa using h⟩
      · rcases he with h | h | h | h
        · exact ⟨0, 0, 0, by simpa using h⟩
        · exact ⟨0, 0, 1, by simpa using h⟩
        · exact ⟨0, 1, 0, by simpa using h⟩
        · exact ⟨0, 1, 1, by simpa using h⟩
    | colEdge a b c =>
      simp only [Edge3D.endpoints, Finset.mem_insert, Finset.mem_singleton] at hev
      rcases hev with rfl | rfl
      · rcases he with h | h | h | h
        · exact ⟨0, 1, 0, by simpa using h⟩
        · exact ⟨0, 1, 1, by simpa using h⟩
        · exact ⟨1, 1, 0, by simpa using h⟩
        · exact ⟨1, 1, 1, by simpa using h⟩
      · rcases he with h | h | h | h
        · exact ⟨0, 0, 0, by simpa using h⟩
        · exact ⟨0, 0, 1, by simpa using h⟩
        · exact ⟨1, 0, 0, by simpa using h⟩
        · exact ⟨1, 0, 1, by simpa using h⟩
    | depthEdge a b c =>
      simp only [Edge3D.endpoints, Finset.mem_insert, Finset.mem_singleton] at hev
      rcases hev with rfl | rfl
      · rcases he with h | h | h | h
        · exact ⟨0, 0, 1, by simpa using h⟩
        · exact ⟨0, 1, 1, by simpa using h⟩
        · exact ⟨1, 0, 1, by simpa using h⟩
        · exact ⟨1, 1, 1, by simpa using h⟩
      · rcases he with h | h | h | h
        · exact ⟨0, 0, 0, by simpa using h⟩
        · exact ⟨0, 1, 0, by simpa using h⟩
        · exact ⟨1, 0, 0, by simpa using h⟩
        · exact ⟨1, 1, 0, by simpa using h⟩
  · rintro ⟨di, dj, dk, h⟩
    fin_cases di
    · dsimp at h
      rw [sampleField3D_eq_true_iff] at h
      rcases h with ⟨a, b, c, ha, hb, hc, hB⟩
      refine ⟨.rowEdge a.val v.col v.depth, (mem_complexOfField3D_edges_iff B _).mpr ?_, ?_⟩
      · fin_cases dj <;> fin_cases dk <;> dsimp at hb hc
        · left; exact (sampleField3D_eq_true_iff B _ _ _).mpr ⟨a, b, c, rfl, by omega, by omega, hB⟩
        · right; left
          exact (sampleField3D_eq_true_iff B _ _ _).mpr ⟨a, b, c, rfl, by omega, by omega, hB⟩
        · right; right; left
          exact (sampleField3D_eq_true_iff B _ _ _).mpr ⟨a, b, c, rfl, by omega, by omega, hB⟩
        · right; right; right
          exact (sampleField3D_eq_true_iff B _ _ _).mpr ⟨a, b, c, rfl, by omega, by omega, hB⟩
      · have ha' : a.val + 1 = v.row := by omega
        simp [Edge3D.endpoints, Coord3D.ext_iff, ha']
    · dsimp at h
      refine ⟨.rowEdge v.row v.col v.depth, (mem_complexOfField3D_edges_iff B _).mpr ?_,
        by simp [Edge3D.endpoints]⟩
      fin_cases dj <;> fin_cases dk <;> dsimp at h
      · left; simpa using h
      · right; left; simpa using h
      · right; right; left; simpa using h
      · right; right; right; simpa using h

/-- Global volume of a 3D binary field, equal to the number of active unit voxels. -/
def volume3D {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) : ℕ :=
  (activeVoxels3D B).card

/-- Number of active voxels in `B` incident to a 3D unit square face (0, 1, or 2). -/
def incidentActiveVoxelCount3D {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) : Face3D → ℕ
  | .colDepth i j k =>
      (if sampleField3D B ((i : ℤ) - 1) j k then 1 else 0) +
      (if sampleField3D B i j k then 1 else 0)
  | .rowDepth i j k =>
      (if sampleField3D B i ((j : ℤ) - 1) k then 1 else 0) +
      (if sampleField3D B i j k then 1 else 0)
  | .rowCol i j k =>
      (if sampleField3D B i j ((k : ℤ) - 1) then 1 else 0) +
      (if sampleField3D B i j k then 1 else 0)

/-- Exterior (boundary) faces of a 3D binary field: faces incident to exactly one active voxel. -/
def boundaryFaces3D {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) : Finset Face3D :=
  (complexOfField3D B).faces.filter (fun f ↦ incidentActiveVoxelCount3D B f = 1)

/-- Global boundary surface area of a 3D binary field: the number of exterior unit square faces. -/
def surfaceArea3D {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) : ℕ :=
  (boundaryFaces3D B).card

/-- Dihedral crease multiplicity of a 2 × 2 binary cross-section around a 3D grid edge:
`1` for a single convex or concave right-angle crease (1 or 3 active voxels), `2` when two
diagonally opposite active voxels meet along the edge (two convex right-angle creases), and `0`
for empty, flat (2 adjacent), or fully interior (4 active) cross-sections. -/
def sliceCreaseMultiplicity (a b c d : Bool) : ℕ :=
  match a, b, c, d with
  | false, false, false, false => 0
  | true,  true,  true,  true  => 0
  | true,  true,  false, false => 0
  | false, false, true,  true  => 0
  | true,  false, true,  false => 0
  | false, true,  false, true  => 0
  | true,  false, false, true  => 2
  | false, true,  true,  false => 2
  | _,     _,     _,     _     => 1

/-- Boundary dihedral crease multiplicity of a 3D grid edge `e` in a binary field `B`. -/
def edgeCreaseMultiplicity3D {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) : Edge3D → ℕ
  | .rowEdge i j k =>
      sliceCreaseMultiplicity
        (sampleField3D B i ((j : ℤ) - 1) ((k : ℤ) - 1))
        (sampleField3D B i ((j : ℤ) - 1) k)
        (sampleField3D B i j ((k : ℤ) - 1))
        (sampleField3D B i j k)
  | .colEdge i j k =>
      sliceCreaseMultiplicity
        (sampleField3D B ((i : ℤ) - 1) j ((k : ℤ) - 1))
        (sampleField3D B ((i : ℤ) - 1) j k)
        (sampleField3D B i j ((k : ℤ) - 1))
        (sampleField3D B i j k)
  | .depthEdge i j k =>
      sliceCreaseMultiplicity
        (sampleField3D B ((i : ℤ) - 1) ((j : ℤ) - 1) k)
        (sampleField3D B ((i : ℤ) - 1) j k)
        (sampleField3D B i ((j : ℤ) - 1) k)
        (sampleField3D B i j k)

/-- Global 3D perimeter (total boundary dihedral crease length) of a 3D binary field `B`. -/
def perimeter3D {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) : ℕ :=
  ∑ e ∈ (complexOfField3D B).edges, edgeCreaseMultiplicity3D B e

theorem sublevelBinary3D_apply {h w d : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → Fin d → α) (c : α) (i : Fin h) (j : Fin w) (k : Fin d) :
    sublevelBinary3D f c i j k = decide (f i j k ≤ c) := by rfl

theorem sublevelComplex3D_eq {h w d : ℕ} {α : Type*} [LinearOrder α]
    (f : Fin h → Fin w → Fin d → α) (c : α) :
    sublevelComplex3D f c = complexOfField3D (sublevelBinary3D f c) := by rfl

theorem sampleField3D_of_lt {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) {i j k : ℕ}
    (hi : i < h) (hj : j < w) (hk : k < d) :
    sampleField3D B i j k = B ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ := by
  unfold sampleField3D
  simp [hi, hj, hk]

theorem sampleField3D_of_out_of_bounds {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    {r c z : ℤ} (h_out : r < 0 ∨ h ≤ r ∨ c < 0 ∨ w ≤ c ∨ z < 0 ∨ d ≤ z) :
    sampleField3D B r c z = false := by
  unfold sampleField3D
  split_ifs with hr hc hz
  · omega
  · rfl
  · rfl
  · rfl

theorem mem_complexOfField3D_vertices_bounds {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    {v : Coord3D} (hv : v ∈ (complexOfField3D B).vertices) :
    v.row < h + 1 ∧ v.col < w + 1 ∧ v.depth < d + 1 := by
  rw [mem_complexOfField3D_vertices_iff] at hv
  rcases hv with ⟨di, dj, dk, h1⟩
  rw [sampleField3D_eq_true_iff] at h1
  rcases h1 with ⟨a, b, c, ha, hb, hc, _⟩
  omega

theorem mem_complexOfField3D_edges_bounds {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    {e : Edge3D} (he : e ∈ (complexOfField3D B).edges) :
    match e with
    | .rowEdge i j k => i < h ∧ j < w + 1 ∧ k < d + 1
    | .colEdge i j k => i < h + 1 ∧ j < w ∧ k < d + 1
    | .depthEdge i j k => i < h + 1 ∧ j < w + 1 ∧ k < d := by
  rw [mem_complexOfField3D_edges_iff] at he
  cases e with
  | rowEdge i j k =>
    rcases he with h1 | h1 | h1 | h1 <;>
      · rw [sampleField3D_eq_true_iff] at h1
        rcases h1 with ⟨a, b, c, ha, hb, hc, _⟩
        omega
  | colEdge i j k =>
    rcases he with h1 | h1 | h1 | h1 <;>
      · rw [sampleField3D_eq_true_iff] at h1
        rcases h1 with ⟨a, b, c, ha, hb, hc, _⟩
        omega
  | depthEdge i j k =>
    rcases he with h1 | h1 | h1 | h1 <;>
      · rw [sampleField3D_eq_true_iff] at h1
        rcases h1 with ⟨a, b, c, ha, hb, hc, _⟩
        omega

theorem mem_complexOfField3D_faces_bounds {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    {f : Face3D} (hf : f ∈ (complexOfField3D B).faces) :
    match f with
    | .colDepth i j k => i < h + 1 ∧ j < w ∧ k < d
    | .rowDepth i j k => i < h ∧ j < w + 1 ∧ k < d
    | .rowCol i j k => i < h ∧ j < w ∧ k < d + 1 := by
  rw [mem_complexOfField3D_faces_iff] at hf
  cases f with
  | colDepth i j k =>
    rcases hf with h1 | h1 <;>
      · rw [sampleField3D_eq_true_iff] at h1
        rcases h1 with ⟨a, b, c, ha, hb, hc, _⟩
        omega
  | rowDepth i j k =>
    rcases hf with h1 | h1 <;>
      · rw [sampleField3D_eq_true_iff] at h1
        rcases h1 with ⟨a, b, c, ha, hb, hc, _⟩
        omega
  | rowCol i j k =>
    rcases hf with h1 | h1 <;>
      · rw [sampleField3D_eq_true_iff] at h1
        rcases h1 with ⟨a, b, c, ha, hb, hc, _⟩
        omega

theorem mem_boundaryFaces3D_iff {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) (f : Face3D) :
    f ∈ boundaryFaces3D B ↔
      match f with
      | .colDepth i j k =>
          sampleField3D B ((i : ℤ) - 1) j k ≠ sampleField3D B i j k
      | .rowDepth i j k =>
          sampleField3D B i ((j : ℤ) - 1) k ≠ sampleField3D B i j k
      | .rowCol i j k =>
          sampleField3D B i j ((k : ℤ) - 1) ≠ sampleField3D B i j k := by
  rw [boundaryFaces3D, Finset.mem_filter, mem_complexOfField3D_faces_iff]
  cases f with
  | colDepth i j k =>
    simp only [incidentActiveVoxelCount3D]
    cases sampleField3D B ((i : ℤ) - 1) j k <;> cases sampleField3D B i j k <;> simp
  | rowDepth i j k =>
    simp only [incidentActiveVoxelCount3D]
    cases sampleField3D B i ((j : ℤ) - 1) k <;> cases sampleField3D B i j k <;> simp
  | rowCol i j k =>
    simp only [incidentActiveVoxelCount3D]
    cases sampleField3D B i j ((k : ℤ) - 1) <;> cases sampleField3D B i j k <;> simp

theorem volume3D_eq_voxels_card {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    volume3D B = (complexOfField3D B).voxels.card := by rfl

theorem surfaceArea3D_eq_card {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    surfaceArea3D B = (boundaryFaces3D B).card := by rfl

theorem perimeter3D_eq_sum {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool) :
    perimeter3D B = ∑ e ∈ (complexOfField3D B).edges, edgeCreaseMultiplicity3D B e := by rfl

theorem edgeCreaseMultiplicity3D_rowEdge {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    (i j k : ℕ) :
    edgeCreaseMultiplicity3D B (.rowEdge i j k) =
      sliceCreaseMultiplicity
        (sampleField3D B i ((j : ℤ) - 1) ((k : ℤ) - 1))
        (sampleField3D B i ((j : ℤ) - 1) k)
        (sampleField3D B i j ((k : ℤ) - 1))
        (sampleField3D B i j k) := by rfl

theorem edgeCreaseMultiplicity3D_colEdge {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    (i j k : ℕ) :
    edgeCreaseMultiplicity3D B (.colEdge i j k) =
      sliceCreaseMultiplicity
        (sampleField3D B ((i : ℤ) - 1) j ((k : ℤ) - 1))
        (sampleField3D B ((i : ℤ) - 1) j k)
        (sampleField3D B i j ((k : ℤ) - 1))
        (sampleField3D B i j k) := by rfl

theorem edgeCreaseMultiplicity3D_depthEdge {h w d : ℕ} (B : Fin h → Fin w → Fin d → Bool)
    (i j k : ℕ) :
    edgeCreaseMultiplicity3D B (.depthEdge i j k) =
      sliceCreaseMultiplicity
        (sampleField3D B ((i : ℤ) - 1) ((j : ℤ) - 1) k)
        (sampleField3D B ((i : ℤ) - 1) j k)
        (sampleField3D B i ((j : ℤ) - 1) k)
        (sampleField3D B i j k) := by rfl

theorem sliceCreaseMultiplicity_eq_zero_of_all_false :
    sliceCreaseMultiplicity false false false false = 0 := by rfl

/-- Evaluation equation for `sliceCreaseMultiplicity` on arbitrary booleans. -/
theorem sliceCreaseMultiplicity_spec (a b c d : Bool) :
    sliceCreaseMultiplicity a b c d =
      match a, b, c, d with
      | false, false, false, false => 0
      | true,  true,  true,  true  => 0
      | true,  true,  false, false => 0
      | false, false, true,  true  => 0
      | true,  false, true,  false => 0
      | false, true,  false, true  => 0
      | true,  false, false, true  => 2
      | false, true,  true,  false => 2
      | _,     _,     _,     _     => 1 := by rfl

end Papers.arxiv_2311_11740
