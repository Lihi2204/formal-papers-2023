module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Saito, Stefan C. Schonsheck, Eugene
   Shvarts, "Multiscale Hodge Scattering Networks for Data Analysis", arXiv:2311.10270 (v6),
   https://arxiv.org/abs/2311.10270, DOI: https://doi.org/10.1016/j.acha.2026.101876. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge

/-!
# Simplicial Complexes, Adjacency Relations, and Hodge Laplacians

Formalizes Section 2.1–2.2 (`\label{sec:Dict}`, `\label{sec:hodgelap}`), the two-triangle example
(`\label{fig:twotriangle}`), and the off-diagonal adjacency characterization of Section 6 of Saito,
Schonsheck, and Shvarts (`arXiv:2311.10270v6`).

## Main declarations

- `Papers.«arxiv-2311.10270».SimplexRegion`, `Papers.«arxiv-2311.10270».IsWeaklyAdjacent`,
  `Papers.«arxiv-2311.10270».simplexHull`, `Papers.«arxiv-2311.10270».IsStronglyAdjacent`,
  `Papers.«arxiv-2311.10270».IsKappaAdjacent`: $\kappa$-regions and weak, strong, and
  $\kappa$-adjacency relations on $\kappa$-simplices of an `AbstractSimplicialComplex`.
- `Papers.«arxiv-2311.10270».twoTriangleComplex`: the $2$-complex of `\label{fig:twotriangle}` on
  `Fin 4`, together with verified adjacency relations among its edges and triangles.
- `Papers.«arxiv-2311.10270».SimplexOrientation`, `Papers.«arxiv-2311.10270».faceNatParity`,
  `Papers.«arxiv-2311.10270».orientedBoundaryMatrix`,
  `Papers.«arxiv-2311.10270».orientedCoboundaryMatrix`: simplex orientations, natural face parity,
  and boundary/coboundary matrices $B_\kappa$ and $B_\kappa^\top$.
- `Papers.«arxiv-2311.10270».combHodgeLaplacianMatrix`,
  `Papers.«arxiv-2311.10270».symNormBoundaryMatrix`,
  `Papers.«arxiv-2311.10270».symNormHodgeLaplacianMatrix`: combinatorial Hodge Laplacian $L_\kappa$
  and symmetrically normalized, weighted Hodge Laplacian $\mathcal{L}_\kappa$, symmetry, positive
  semidefiniteness, bridge to `AbstractSimplicialComplex.hodgeLaplacian`, and characterization of
  nonzero off-diagonal entries of $L_\kappa$ via $\kappa$-adjacency.

## Source correspondence

- `main.tex`, Section 2.1 (`L126-L165`): `SimplexRegion`,
  `IsWeaklyAdjacent`, `simplexHull`, `IsStronglyAdjacent`, `IsKappaAdjacent`, `faceNatParity`,
  `SimplexOrientation`, `orientedBoundaryMatrix`, `orientedCoboundaryMatrix`.
- `main.tex`, Figure 1 (`\label{fig:twotriangle}`, `L145-L150`):
  `twoTriangleComplex` and adjacency lemmas.
- `main.tex`, Section 2.2 (`\label{sec:hodgelap}`, `L166-L188`) and
  Section 6 (`L609`): `combHodgeLaplacianMatrix`, `symNormBoundaryMatrix`,
  `symNormHodgeLaplacianMatrix`, `combHodgeLaplacianMatrix_apply_ne_zero_iff_isKappaAdjacent`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

universe u

namespace Papers.arxiv_2311_10270

/-! ### 1. Simplicial Regions and Adjacency Relations -/

section SimplicialAdjacency

variable {ι : Type u}

/-- A $\kappa$-region of an abstract simplicial complex `K`: a nonempty finite subset of
$\kappa$-simplices `K.RealizationCell κ`. -/
abbrev SimplexRegion (K : AbstractSimplicialComplex ι) (κ : ℕ) : Type u :=
  {R : Finset (K.RealizationCell κ) // R.Nonempty}

/-- Two distinct `(m + 1)`-simplices `σ` and `τ` in `K` are *weakly adjacent* (`σ ~ τ`) if they
share a common `m`-face. -/
def IsWeaklyAdjacent (K : AbstractSimplicialComplex ι) (m : ℕ)
    (σ τ : K.RealizationCell (m + 1)) : Prop :=
  σ ≠ τ ∧ ∃ α : K.RealizationCell m, α.1.1 ⊆ σ.1.1 ∧ α.1.1 ⊆ τ.1.1

/-- Definitional characterization of `IsWeaklyAdjacent`. -/
theorem isWeaklyAdjacent_def (K : AbstractSimplicialComplex ι) (m : ℕ)
    (σ τ : K.RealizationCell (m + 1)) :
    IsWeaklyAdjacent K m σ τ ↔
      σ ≠ τ ∧ ∃ α : K.RealizationCell m, α.1.1 ⊆ σ.1.1 ∧ α.1.1 ⊆ τ.1.1 :=
  Iff.rfl

/-- Weak adjacency is irreflexive. -/
theorem not_isWeaklyAdjacent_self (K : AbstractSimplicialComplex ι) (m : ℕ)
    (σ : K.RealizationCell (m + 1)) : ¬ IsWeaklyAdjacent K m σ σ :=
  fun h ↦ h.1 rfl

/-- Weak adjacency is symmetric. -/
theorem IsWeaklyAdjacent.symm {K : AbstractSimplicialComplex ι} {m : ℕ}
    {σ τ : K.RealizationCell (m + 1)} (h : IsWeaklyAdjacent K m σ τ) :
    IsWeaklyAdjacent K m τ σ :=
  ⟨h.1.symm, let ⟨α, hα1, hα2⟩ := h.2; ⟨α, hα2, hα1⟩⟩

/-- The hull `hl(σ, τ)` of two simplices `σ` and `τ`, given by the union of their vertex sets. -/
def simplexHull [DecidableEq ι] {K : AbstractSimplicialComplex ι} {κ : ℕ}
    (σ τ : K.RealizationCell κ) : Finset ι :=
  σ.1.1 ∪ τ.1.1

/-- Definitional equation for `simplexHull`. -/
theorem simplexHull_def [DecidableEq ι] {K : AbstractSimplicialComplex ι} {κ : ℕ}
    (σ τ : K.RealizationCell κ) : simplexHull σ τ = σ.1.1 ∪ τ.1.1 := by
  rfl

/-- Two `(m + 1)`-simplices `σ` and `τ` in `K` are *strongly adjacent* (`σ ≃ τ`) if they are
weakly adjacent and their hull `hl(σ, τ)` belongs to `K`. -/
def IsStronglyAdjacent [DecidableEq ι] (K : AbstractSimplicialComplex ι) (m : ℕ)
    (σ τ : K.RealizationCell (m + 1)) : Prop :=
  IsWeaklyAdjacent K m σ τ ∧ simplexHull σ τ ∈ K

/-- Definitional characterization of `IsStronglyAdjacent`. -/
theorem isStronglyAdjacent_def [DecidableEq ι] (K : AbstractSimplicialComplex ι) (m : ℕ)
    (σ τ : K.RealizationCell (m + 1)) :
    IsStronglyAdjacent K m σ τ ↔ IsWeaklyAdjacent K m σ τ ∧ simplexHull σ τ ∈ K :=
  Iff.rfl

/-- Strong adjacency is symmetric. -/
theorem IsStronglyAdjacent.symm [DecidableEq ι] {K : AbstractSimplicialComplex ι} {m : ℕ}
    {σ τ : K.RealizationCell (m + 1)} (h : IsStronglyAdjacent K m σ τ) :
    IsStronglyAdjacent K m τ σ :=
  ⟨h.1.symm, by
    rw [simplexHull_def, Finset.union_comm]
    exact h.2⟩

/-- Two `(m + 1)`-simplices `σ` and `τ` in `K` are *$\kappa$-adjacent* (`σ ~_κ τ`, where
`κ = m + 1`) if they are weakly adjacent but not strongly adjacent in `K`. -/
def IsKappaAdjacent [DecidableEq ι] (K : AbstractSimplicialComplex ι) (m : ℕ)
    (σ τ : K.RealizationCell (m + 1)) : Prop :=
  IsWeaklyAdjacent K m σ τ ∧ ¬ IsStronglyAdjacent K m σ τ

/-- Definitional characterization of `IsKappaAdjacent`. -/
theorem isKappaAdjacent_def [DecidableEq ι] (K : AbstractSimplicialComplex ι) (m : ℕ)
    (σ τ : K.RealizationCell (m + 1)) :
    IsKappaAdjacent K m σ τ ↔ IsWeaklyAdjacent K m σ τ ∧ ¬ IsStronglyAdjacent K m σ τ :=
  Iff.rfl

/-- $\kappa$-adjacency is equivalent to sharing a face without sharing a co-face in `K`. -/
theorem isKappaAdjacent_iff_not_hull_mem [DecidableEq ι] (K : AbstractSimplicialComplex ι) (m : ℕ)
    (σ τ : K.RealizationCell (m + 1)) :
    IsKappaAdjacent K m σ τ ↔ IsWeaklyAdjacent K m σ τ ∧ simplexHull σ τ ∉ K := by
  rw [isKappaAdjacent_def, isStronglyAdjacent_def]
  tauto

/-- $\kappa$-adjacency is symmetric. -/
theorem IsKappaAdjacent.symm [DecidableEq ι] {K : AbstractSimplicialComplex ι} {m : ℕ}
    {σ τ : K.RealizationCell (m + 1)} (h : IsKappaAdjacent K m σ τ) :
    IsKappaAdjacent K m τ σ :=
  ⟨h.1.symm, fun hs ↦ h.2 hs.symm⟩

/-- If two `(m + 1)`-simplices `σ` and `τ` are weakly adjacent, their intersection has cardinality
`m + 1` and their hull has cardinality `m + 3` (hence `simplexHull σ τ ∈ K` gives a common
`(m + 2)`-simplex co-face). -/
theorem card_simplexHull_of_isWeaklyAdjacent [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {m : ℕ} {σ τ : K.RealizationCell (m + 1)}
    (h : IsWeaklyAdjacent K m σ τ) :
    (σ.1.1 ∩ τ.1.1).card = m + 1 ∧ (simplexHull σ τ).card = m + 3 := by
  obtain ⟨hne, α, hασ, hατ⟩ := h
  have hsub : α.1.1 ⊆ σ.1.1 ∩ τ.1.1 := Finset.subset_inter hασ hατ
  have hle : m + 1 ≤ (σ.1.1 ∩ τ.1.1).card := by
    simpa only [α.2] using Finset.card_le_card hsub
  have hlt : (σ.1.1 ∩ τ.1.1).card < m + 2 := by
    by_contra hge
    have hσc : σ.1.1.card = m + 2 := σ.2
    have hτc : τ.1.1.card = m + 2 := τ.2
    have hle' : (σ.1.1 ∩ τ.1.1).card ≤ σ.1.1.card := Finset.card_le_card Finset.inter_subset_left
    have heq1 : (σ.1.1 ∩ τ.1.1).card = σ.1.1.card := by omega
    have heq2 : σ.1.1 ∩ τ.1.1 = σ.1.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left heq1.ge
    have hστ : σ.1.1 ⊆ τ.1.1 := heq2 ▸ Finset.inter_subset_right
    have heq3 : σ.1.1 = τ.1.1 := Finset.eq_of_subset_of_card_le hστ (by rw [hσc, hτc])
    exact hne (AbstractSimplicialComplex.RealizationCell.ext heq3)
  have hinter : (σ.1.1 ∩ τ.1.1).card = m + 1 := by omega
  have hunion := Finset.card_union_add_card_inter σ.1.1 τ.1.1
  rw [simplexHull_def]
  have hσc : σ.1.1.card = m + 2 := σ.2
  have hτc : τ.1.1.card = m + 2 := τ.2
  omega

/-- Two weakly adjacent `(m + 1)`-simplices share a unique `m`-face. -/
theorem existsUnique_common_face_of_isWeaklyAdjacent
    {K : AbstractSimplicialComplex ι} {m : ℕ} {σ τ : K.RealizationCell (m + 1)}
    (h : IsWeaklyAdjacent K m σ τ) :
    ∃! α : K.RealizationCell m, α.1.1 ⊆ σ.1.1 ∧ α.1.1 ⊆ τ.1.1 := by
  classical
  obtain ⟨α, hασ, hατ⟩ := h.2
  refine ⟨α, ⟨hασ, hατ⟩, fun β ⟨hβσ, hβτ⟩ ↦ ?_⟩
  have hcard := (card_simplexHull_of_isWeaklyAdjacent h).1
  have hαeq : α.1.1 = σ.1.1 ∩ τ.1.1 :=
    Finset.eq_of_subset_of_card_le (Finset.subset_inter hασ hατ) (by rw [hcard, α.2])
  have hβeq : β.1.1 = σ.1.1 ∩ τ.1.1 :=
    Finset.eq_of_subset_of_card_le (Finset.subset_inter hβσ hβτ) (by rw [hcard, β.2])
  exact AbstractSimplicialComplex.RealizationCell.ext (hβeq.trans hαeq.symm)

end SimplicialAdjacency

/-! ### 2. Two-Triangle 2-Complex Example (`\label{fig:twotriangle}`) -/

section TwoTriangleExample

private def twoTriangleFaces : Set (Finset (Fin 4)) :=
  {s | s.Nonempty ∧ (s ⊆ ({0, 1, 2} : Finset (Fin 4)) ∨ s ⊆ ({1, 2, 3} : Finset (Fin 4)))}

/-- The two-triangle $2$-complex on vertices `{v₁, v₂, v₃, v₄}` (`Fin 4`) from
`\label{fig:twotriangle}`, consisting of triangles `t₁ = {v₁, v₂, v₃}` and `t₂ = {v₂, v₃, v₄}`
glued along edge `e₃ = {v₂, v₃}`. -/
def twoTriangleComplex : AbstractSimplicialComplex (Fin 4) where
  faces := twoTriangleFaces
  isRelLowerSet_faces := by
    intro s hs
    rcases hs with ⟨hsne, h1 | h2⟩
    · exact ⟨hsne, fun t hts ht ↦ ⟨ht, Or.inl (hts.trans h1)⟩⟩
    · exact ⟨hsne, fun t hts ht ↦ ⟨ht, Or.inr (hts.trans h2)⟩⟩
  singleton_mem v := by
    fin_cases v
    · exact ⟨Finset.singleton_nonempty 0, Or.inl (by decide)⟩
    · exact ⟨Finset.singleton_nonempty 1, Or.inl (by decide)⟩
    · exact ⟨Finset.singleton_nonempty 2, Or.inl (by decide)⟩
    · exact ⟨Finset.singleton_nonempty 3, Or.inr (by decide)⟩

/-- Edge `e₁ = {v₁, v₂}` of `twoTriangleComplex`. -/
def ttEdge1 : twoTriangleComplex.RealizationCell 1 :=
  ⟨⟨{0, 1}, ⟨by decide, Or.inl (by decide)⟩⟩, by decide⟩

/-- Edge `e₂ = {v₁, v₃}` of `twoTriangleComplex`. -/
def ttEdge2 : twoTriangleComplex.RealizationCell 1 :=
  ⟨⟨{0, 2}, ⟨by decide, Or.inl (by decide)⟩⟩, by decide⟩

/-- Shared edge `e₃ = {v₂, v₃}` of `twoTriangleComplex`. -/
def ttEdge3 : twoTriangleComplex.RealizationCell 1 :=
  ⟨⟨{1, 2}, ⟨by decide, Or.inl (by decide)⟩⟩, by decide⟩

/-- Edge `e₄ = {v₂, v₄}` of `twoTriangleComplex`. -/
def ttEdge4 : twoTriangleComplex.RealizationCell 1 :=
  ⟨⟨{1, 3}, ⟨by decide, Or.inr (by decide)⟩⟩, by decide⟩

/-- Edge `e₅ = {v₃, v₄}` of `twoTriangleComplex`. -/
def ttEdge5 : twoTriangleComplex.RealizationCell 1 :=
  ⟨⟨{2, 3}, ⟨by decide, Or.inr (by decide)⟩⟩, by decide⟩

/-- Triangle `t₁ = {v₁, v₂, v₃}` of `twoTriangleComplex`. -/
def ttTri1 : twoTriangleComplex.RealizationCell 2 :=
  ⟨⟨{0, 1, 2}, ⟨by decide, Or.inl (by decide)⟩⟩, by decide⟩

/-- Triangle `t₂ = {v₂, v₃, v₄}` of `twoTriangleComplex`. -/
def ttTri2 : twoTriangleComplex.RealizationCell 2 :=
  ⟨⟨{1, 2, 3}, ⟨by decide, Or.inr (by decide)⟩⟩, by decide⟩

/-- In the two-triangle complex of `\label{fig:twotriangle}`, edges `e₁ = {v₁, v₂}` and
`e₄ = {v₂, v₄}` are weakly adjacent (`e₁ ~ e₄`, sharing `v₂`) and $1$-adjacent (`e₁ ~₁ e₄`),
`e₁` and `e₂ = {v₁, v₃}` are strongly adjacent (`e₁ ≃ e₂`, sharing `v₁` and hull `t₁`),
`e₁` and `e₅ = {v₃, v₄}` are not weakly adjacent, and triangles `t₁` and `t₂` are
$2$-adjacent (`t₁ ~₂ t₂`). -/
theorem twoTriangleComplex_adjacency_relations :
    IsWeaklyAdjacent twoTriangleComplex 0 ttEdge1 ttEdge4 ∧
      IsWeaklyAdjacent twoTriangleComplex 0 ttEdge1 ttEdge2 ∧
      IsStronglyAdjacent twoTriangleComplex 0 ttEdge1 ttEdge2 ∧
      IsKappaAdjacent twoTriangleComplex 0 ttEdge1 ttEdge4 ∧
      ¬ IsWeaklyAdjacent twoTriangleComplex 0 ttEdge1 ttEdge5 ∧
      IsWeaklyAdjacent twoTriangleComplex 1 ttTri1 ttTri2 ∧
      IsKappaAdjacent twoTriangleComplex 1 ttTri1 ttTri2 := by
  have hv1 : (AbstractSimplicialComplex.RealizationCell.vertex twoTriangleComplex 1).1.1 ⊆
      ttEdge1.1.1 ∧
      (AbstractSimplicialComplex.RealizationCell.vertex twoTriangleComplex 1).1.1 ⊆
        ttEdge4.1.1 := by
    rw [AbstractSimplicialComplex.RealizationCell.vertex_val]; decide
  have hv0 : (AbstractSimplicialComplex.RealizationCell.vertex twoTriangleComplex 0).1.1 ⊆
      ttEdge1.1.1 ∧
      (AbstractSimplicialComplex.RealizationCell.vertex twoTriangleComplex 0).1.1 ⊆
        ttEdge2.1.1 := by
    rw [AbstractSimplicialComplex.RealizationCell.vertex_val]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, AbstractSimplicialComplex.RealizationCell.vertex twoTriangleComplex 1, hv1⟩
  · exact ⟨by decide, AbstractSimplicialComplex.RealizationCell.vertex twoTriangleComplex 0, hv0⟩
  · refine ⟨⟨by decide, AbstractSimplicialComplex.RealizationCell.vertex twoTriangleComplex 0,
      hv0⟩, ?_⟩
    change simplexHull ttEdge1 ttEdge2 ∈ twoTriangleFaces
    exact ⟨by decide, Or.inl (by decide)⟩
  · rw [isKappaAdjacent_iff_not_hull_mem]
    refine ⟨⟨by decide, AbstractSimplicialComplex.RealizationCell.vertex twoTriangleComplex 1,
      hv1⟩, ?_⟩
    change simplexHull ttEdge1 ttEdge4 ∉ twoTriangleFaces
    rintro ⟨_, h | h⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rintro ⟨_, v, hv1', hv5'⟩
    have hsub : v.1.1 ⊆ ({0, 1} : Finset (Fin 4)) ∩ {2, 3} := Finset.subset_inter hv1' hv5'
    have hinter : ({0, 1} : Finset (Fin 4)) ∩ {2, 3} = ∅ := by decide
    rw [hinter, Finset.subset_empty] at hsub
    have hcard := v.2
    rw [hsub, Finset.card_empty] at hcard
    omega
  · exact ⟨by decide, ttEdge3, by decide⟩
  · rw [isKappaAdjacent_iff_not_hull_mem]
    refine ⟨⟨by decide, ttEdge3, by decide⟩, ?_⟩
    change simplexHull ttTri1 ttTri2 ∉ twoTriangleFaces
    rintro ⟨_, h | h⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)

end TwoTriangleExample

/-! ### 3. Natural Parity, Orientations, Boundary Matrices, and Hodge Laplacians -/

section BoundaryAndLaplacian

section FaceParityAndOrientations

variable {ι : Type u} [LinearOrder ι]

/-- Natural parity `nat(σ, α)` of a `(κ + 1)`-simplex `σ` with respect to a `κ`-simplex `α`:
equals `(-1)^j` (i.e. `(-1)^(ℓ* + 1)` for 1-based position `ℓ* = j + 1`) when `α = σ.face j`,
and `0` when `α` is not a face of `σ`. -/
def faceNatParity {K : AbstractSimplicialComplex ι} {κ : ℕ}
    (σ : K.RealizationCell (κ + 1)) (α : K.RealizationCell κ) : ℝ :=
  by
    classical
    exact if h : ∃ j : Fin (κ + 2), σ.face j = α then
      (-1 : ℝ) ^ ((Classical.choose h : Fin (κ + 2)) : ℕ)
    else 0

/-- Evaluation of `faceNatParity` at the `j`-th ordered face `σ.face j` equals `(-1)^j`. -/
@[simp, grind =]
theorem faceNatParity_face {K : AbstractSimplicialComplex ι} {κ : ℕ}
    (σ : K.RealizationCell (κ + 1)) (j : Fin (κ + 2)) :
    faceNatParity σ (σ.face j) = (-1 : ℝ) ^ (j : ℕ) := by
  classical
  have hex : ∃ i : Fin (κ + 2), σ.face i = σ.face j := ⟨j, rfl⟩
  rw [faceNatParity, dite_eq_left_of_eq_true (eq_true hex)]
  congr 2
  exact σ.face_injective (Classical.choose_spec hex)

/-- Evaluation of `faceNatParity` when `α` is not a subset of `σ` equals `0`. -/
theorem faceNatParity_eq_zero_of_not_subset {K : AbstractSimplicialComplex ι} {κ : ℕ}
    (σ : K.RealizationCell (κ + 1)) (α : K.RealizationCell κ) (h : ¬ α.1.1 ⊆ σ.1.1) :
    faceNatParity σ α = 0 := by
  classical
  have hnex : ¬ ∃ j : Fin (κ + 2), σ.face j = α := by
    rwa [σ.exists_face_eq_iff_subset α]
  rw [faceNatParity, dite_eq_right_of_eq_false (eq_false hnex)]

/-- Characterization of when `faceNatParity σ α` is nonzero. -/
theorem faceNatParity_ne_zero_iff {K : AbstractSimplicialComplex ι} {κ : ℕ}
    (σ : K.RealizationCell (κ + 1)) (α : K.RealizationCell κ) :
    faceNatParity σ α ≠ 0 ↔ α.1.1 ⊆ σ.1.1 := by
  rw [← σ.exists_face_eq_iff_subset α]
  constructor
  · intro hne
    by_contra hnex
    classical
    rw [faceNatParity, dite_eq_right_of_eq_false (eq_false hnex)] at hne
    exact hne rfl
  · rintro ⟨j, rfl⟩
    rw [faceNatParity_face]
    exact pow_ne_zero _ (by norm_num)

end FaceParityAndOrientations

/-- An orientation assignment `p_σ ∈ {±1}` on all simplices of an abstract simplicial complex
`K`. -/
structure SimplexOrientation {ι : Type u} (K : AbstractSimplicialComplex ι) where
  /-- Orientation sign `p κ σ ∈ {1, -1}` of each `κ`-simplex `σ`. -/
  sign : ∀ κ : ℕ, K.RealizationCell κ → ℝ
  /-- Every simplex orientation sign lies in `{1, -1}`. -/
  sign_eq_one_or_neg_one : ∀ (κ : ℕ) (σ : K.RealizationCell κ),
    sign κ σ = 1 ∨ sign κ σ = -1

/-- The natural orientation (`p_σ = +1` for every simplex `σ`). -/
def naturalOrientation {ι : Type u} (K : AbstractSimplicialComplex ι) : SimplexOrientation K where
  sign _ _ := 1
  sign_eq_one_or_neg_one _ _ := Or.inl rfl

@[simp, grind =]
theorem naturalOrientation_sign {ι : Type u} (K : AbstractSimplicialComplex ι) (κ : ℕ)
    (σ : K.RealizationCell κ) : (naturalOrientation K).sign κ σ = 1 := by
  rfl

theorem SimplexOrientation.sign_sq {ι : Type u} {K : AbstractSimplicialComplex ι}
    (p : SimplexOrientation K) (κ : ℕ) (σ : K.RealizationCell κ) :
    p.sign κ σ ^ 2 = 1 := by
  rcases p.sign_eq_one_or_neg_one κ σ with h | h <;> simp [h]

theorem SimplexOrientation.sign_ne_zero {ι : Type u} {K : AbstractSimplicialComplex ι}
    (p : SimplexOrientation K) (κ : ℕ) (σ : K.RealizationCell κ) :
    p.sign κ σ ≠ 0 := by
  rcases p.sign_eq_one_or_neg_one κ σ with h | h <;> simp [h]

variable {ι : Type u} [LinearOrder ι]

/-- The oriented boundary matrix `B_κ` of `K` with orientation `p`, whose `(α, σ)` entry is
`p_σ p_α nat(σ, α)`. -/
def orientedBoundaryMatrix (K : AbstractSimplicialComplex ι) (p : SimplexOrientation K)
    (κ : ℕ) : Matrix (K.RealizationCell κ) (K.RealizationCell (κ + 1)) ℝ :=
  fun α σ ↦ p.sign (κ + 1) σ * p.sign κ α * faceNatParity σ α

/-- Definitional entry formula for `orientedBoundaryMatrix`. -/
theorem orientedBoundaryMatrix_apply (K : AbstractSimplicialComplex ι) (p : SimplexOrientation K)
    (κ : ℕ) (α : K.RealizationCell κ) (σ : K.RealizationCell (κ + 1)) :
    orientedBoundaryMatrix K p κ α σ = p.sign (κ + 1) σ * p.sign κ α * faceNatParity σ α := by
  rfl

/-- The coboundary matrix `B_κᵀ` of `K` with orientation `p`. -/
def orientedCoboundaryMatrix (K : AbstractSimplicialComplex ι) (p : SimplexOrientation K)
    (κ : ℕ) : Matrix (K.RealizationCell (κ + 1)) (K.RealizationCell κ) ℝ :=
  (orientedBoundaryMatrix K p κ)ᵀ

/-- Definitional formula for `orientedCoboundaryMatrix`. -/
theorem orientedCoboundaryMatrix_def (K : AbstractSimplicialComplex ι) (p : SimplexOrientation K)
    (κ : ℕ) : orientedCoboundaryMatrix K p κ = (orientedBoundaryMatrix K p κ)ᵀ := by
  rfl

/-- For the natural orientation, the action of `orientedBoundaryMatrix` agrees with
`TauCeti.OrderedSimplicialChain.boundary`. -/
theorem orientedBoundaryMatrix_mulVec_natural (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (κ : ℕ) (f : K.RealizationCell (κ + 1) → ℝ)
    (α : K.RealizationCell κ) :
    let := Fintype.ofFinite (K.RealizationCell (κ + 1))
    let := Fintype.ofFinite (K.RealizationCell κ)
    (orientedBoundaryMatrix K (naturalOrientation K) κ).mulVec f α =
      TauCeti.OrderedSimplicialChain.boundary ℝ κ
        (Finsupp.equivFunOnFinite.symm f) α := by
  classical
  let := Fintype.ofFinite (K.RealizationCell (κ + 1))
  let := Fintype.ofFinite (K.RealizationCell κ)
  change (∑ σ : K.RealizationCell (κ + 1),
    orientedBoundaryMatrix K (naturalOrientation K) κ α σ * f σ) = _
  have hsum : (Finsupp.equivFunOnFinite.symm f : TauCeti.OrderedSimplicialChain K ℝ (κ + 1)) =
      ∑ σ : K.RealizationCell (κ + 1), Finsupp.single σ (f σ) := by
    ext τ
    simp [Finsupp.single_apply]
  have hcoe_sum : ∀ (γ : Type u) (s : Finset γ) (g : γ → K.RealizationCell κ →₀ ℝ),
      (∑ x ∈ s, g x) α = ∑ x ∈ s, g x α := by
    intro γ s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih,
        Finset.sum_insert ha]
  have hcoe_sum2 : ∀ (s : Finset (Fin (κ + 2))) (g : Fin (κ + 2) → K.RealizationCell κ →₀ ℝ),
      (∑ x ∈ s, g x) α = ∑ x ∈ s, g x α := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih,
        Finset.sum_insert ha]
  rw [hsum, map_sum, hcoe_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [TauCeti.OrderedSimplicialChain.boundary_single, hcoe_sum2]
  simp only [orientedBoundaryMatrix_apply, naturalOrientation_sign, one_mul,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  by_cases hsub : α.1.1 ⊆ σ.1.1
  · obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset α).mpr hsub
    rw [faceNatParity_face, Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro i _ hij
      have hne : σ.face i ≠ σ.face j := fun h ↦ hij (σ.face_injective h)
      simp [hne]
    · simp
  · rw [faceNatParity_eq_zero_of_not_subset σ α hsub, zero_mul, Finset.sum_eq_zero]
    intro j _
    have hne : σ.face j ≠ α := fun h ↦ hsub (h ▸ σ.face_val_subset j)
    simp [hne]

/-- The fundamental chain-complex identity `B_κ * B_{κ + 1} = 0` for any simplex orientation `p`. -/
theorem orientedBoundaryMatrix_mul_succ (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (p : SimplexOrientation K) (κ : ℕ) :
    let := Fintype.ofFinite (K.RealizationCell (κ + 1))
    orientedBoundaryMatrix K p κ * orientedBoundaryMatrix K p (κ + 1) = 0 := by
  classical
  let := Fintype.ofFinite (K.RealizationCell (κ + 1))
  let := Fintype.ofFinite (K.RealizationCell κ)
  let := Fintype.ofFinite (K.RealizationCell (κ + 2))
  ext α τ
  simp only [Matrix.mul_apply, Matrix.zero_apply, orientedBoundaryMatrix_apply]
  have hcoe_sum : ∀ (s : Finset (Fin (κ + 3))) (g : Fin (κ + 3) → K.RealizationCell κ →₀ ℝ),
      (∑ x ∈ s, g x) α = ∑ x ∈ s, g x α := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih,
        Finset.sum_insert ha]
  have hcoe_sum2 : ∀ (s : Finset (Fin (κ + 2))) (g : Fin (κ + 2) → K.RealizationCell κ →₀ ℝ),
      (∑ x ∈ s, g x) α = ∑ x ∈ s, g x α := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih,
        Finset.sum_insert ha]
  have hnat : ∑ σ : K.RealizationCell (κ + 1),
      faceNatParity τ σ * faceNatParity σ α = 0 := by
    have hb := LinearMap.congr_fun
      (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) ℝ κ)
      (Finsupp.single τ (1 : ℝ))
    have hbα := DFunLike.congr_fun hb α
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply] at hbα
    rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
      TauCeti.OrderedSimplicialChain.boundaryCell_def, map_sum, hcoe_sum] at hbα
    have h1 : (∑ σ : K.RealizationCell (κ + 1), faceNatParity τ σ * faceNatParity σ α) =
        ∑ j : Fin (κ + 3), faceNatParity τ (τ.face j) * faceNatParity (τ.face j) α := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image τ.face))]
      · rw [Finset.sum_image]
        intro i _ j _ hij
        exact τ.face_injective hij
      · intro σ _ hmem
        have hnex : ¬ ∃ j : Fin (κ + 3), τ.face j = σ := by
          simpa [Finset.mem_image] using hmem
        have hnot : ¬ σ.1.1 ⊆ τ.1.1 := by
          rwa [← τ.exists_face_eq_iff_subset σ]
        rw [faceNatParity_eq_zero_of_not_subset τ σ hnot, zero_mul]
    rw [h1, ← hbα]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [faceNatParity_face, map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one,
      TauCeti.OrderedSimplicialChain.boundaryCell_def, Finsupp.smul_apply, smul_eq_mul,
      hcoe_sum2]
    congr 1
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hsub : α.1.1 ⊆ (τ.face j).1.1
    · obtain ⟨i, hi⟩ := ((τ.face j).exists_face_eq_iff_subset α).mpr hsub
      rw [← hi, faceNatParity_face, Finset.sum_eq_single i]
      · simp
      · intro r _ hri
        have hne : (τ.face j).face r ≠ (τ.face j).face i :=
          fun h ↦ hri ((τ.face j).face_injective h)
        simp [hne]
      · simp
    · rw [faceNatParity_eq_zero_of_not_subset (τ.face j) α hsub, Finset.sum_eq_zero]
      intro r _
      have hne : (τ.face j).face r ≠ α := fun h ↦ hsub (h ▸ (τ.face j).face_val_subset r)
      simp [hne]
  calc ∑ σ : K.RealizationCell (κ + 1),
        (p.sign (κ + 1) σ * p.sign κ α * faceNatParity σ α) *
          (p.sign (κ + 2) τ * p.sign (κ + 1) σ * faceNatParity τ σ)
      = (p.sign (κ + 2) τ * p.sign κ α) *
          ∑ σ : K.RealizationCell (κ + 1),
            (p.sign (κ + 1) σ ^ 2) * (faceNatParity τ σ * faceNatParity σ α) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        ring
    _ = (p.sign (κ + 2) τ * p.sign κ α) *
          ∑ σ : K.RealizationCell (κ + 1), faceNatParity τ σ * faceNatParity σ α := by
        congr 1
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [p.sign_sq, one_mul]
    _ = 0 := by rw [hnat, mul_zero]

/-- The combinatorial $\kappa$-Hodge Laplacian matrix
`L_κ = B_{κ - 1}ᵀ B_{κ - 1} + B_κ B_κᵀ` (with down-term `0` when `κ = 0`). -/
def combHodgeLaplacianMatrix (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (p : SimplexOrientation K) :
    (κ : ℕ) → Matrix (K.RealizationCell κ) (K.RealizationCell κ) ℝ
  | 0 =>
      let := Fintype.ofFinite (K.RealizationCell 1)
      orientedBoundaryMatrix K p 0 * orientedCoboundaryMatrix K p 0
  | m + 1 =>
      let := Fintype.ofFinite (K.RealizationCell m)
      let := Fintype.ofFinite (K.RealizationCell (m + 2))
      orientedCoboundaryMatrix K p m * orientedBoundaryMatrix K p m +
        orientedBoundaryMatrix K p (m + 1) * orientedCoboundaryMatrix K p (m + 1)

/-- The symmetrically normalized boundary matrix
`\mathcal{B}_κ = D_κ^{-1/2} B_κ D_{κ + 1}^{1/2}` for positive simplex weights `w`. -/
def symNormBoundaryMatrix (K : AbstractSimplicialComplex ι) (p : SimplexOrientation K)
    (w : ∀ κ : ℕ, K.RealizationCell κ → ℝ) (κ : ℕ) :
    Matrix (K.RealizationCell κ) (K.RealizationCell (κ + 1)) ℝ :=
  fun α σ ↦ (Real.sqrt (w κ α))⁻¹ * orientedBoundaryMatrix K p κ α σ * Real.sqrt (w (κ + 1) σ)

/-- The symmetrically normalized, weighted $\kappa$-Hodge Laplacian matrix
`\mathcal{L}_κ = \mathcal{B}_{κ - 1}ᵀ \mathcal{B}_{κ - 1} + \mathcal{B}_κ \mathcal{B}_κᵀ`. -/
def symNormHodgeLaplacianMatrix (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (p : SimplexOrientation K)
    (w : ∀ κ : ℕ, K.RealizationCell κ → ℝ) :
    (κ : ℕ) → Matrix (K.RealizationCell κ) (K.RealizationCell κ) ℝ
  | 0 =>
      let := Fintype.ofFinite (K.RealizationCell 1)
      symNormBoundaryMatrix K p w 0 * (symNormBoundaryMatrix K p w 0)ᵀ
  | m + 1 =>
      let := Fintype.ofFinite (K.RealizationCell m)
      let := Fintype.ofFinite (K.RealizationCell (m + 2))
      (symNormBoundaryMatrix K p w m)ᵀ * symNormBoundaryMatrix K p w m +
        symNormBoundaryMatrix K p w (m + 1) * (symNormBoundaryMatrix K p w (m + 1))ᵀ

/-- Symmetry of the symmetrically normalized weighted Hodge Laplacian matrix `\mathcal{L}_κ`. -/
theorem symNormHodgeLaplacianMatrix_isSymm (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (p : SimplexOrientation K)
    (w : ∀ κ : ℕ, K.RealizationCell κ → ℝ) (κ : ℕ) :
    (symNormHodgeLaplacianMatrix K p w κ).IsSymm := by
  cases κ with
  | zero =>
      simp [symNormHodgeLaplacianMatrix, Matrix.IsSymm, Matrix.transpose_mul]
  | succ m =>
      simp [symNormHodgeLaplacianMatrix, Matrix.IsSymm, Matrix.transpose_add,
        Matrix.transpose_mul]

/-- Symmetry of the combinatorial Hodge Laplacian matrix `L_κ`. -/
theorem combHodgeLaplacianMatrix_isSymm (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (p : SimplexOrientation K) (κ : ℕ) :
    (combHodgeLaplacianMatrix K p κ).IsSymm := by
  cases κ with
  | zero =>
      simp [combHodgeLaplacianMatrix, orientedCoboundaryMatrix_def, Matrix.IsSymm,
        Matrix.transpose_mul]
  | succ m =>
      simp [combHodgeLaplacianMatrix, orientedCoboundaryMatrix_def, Matrix.IsSymm,
        Matrix.transpose_add, Matrix.transpose_mul]

/-- Positive semidefiniteness of `\mathcal{L}_κ`: `0 ≤ x ⬝ᵥ (\mathcal{L}_κ *ᵥ x)` for all `x`. -/
theorem symNormHodgeLaplacianMatrix_quadratic_nonneg (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (p : SimplexOrientation K)
    (w : ∀ κ : ℕ, K.RealizationCell κ → ℝ) (κ : ℕ)
    (x : K.RealizationCell κ → ℝ) :
    let := Fintype.ofFinite (K.RealizationCell κ)
    0 ≤ x ⬝ᵥ (symNormHodgeLaplacianMatrix K p w κ).mulVec x := by
  let := Fintype.ofFinite (K.RealizationCell κ)
  cases κ with
  | zero =>
      let := Fintype.ofFinite (K.RealizationCell 1)
      change 0 ≤ x ⬝ᵥ (symNormBoundaryMatrix K p w 0 *
        (symNormBoundaryMatrix K p w 0)ᵀ).mulVec x
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  | succ m =>
      let := Fintype.ofFinite (K.RealizationCell m)
      let := Fintype.ofFinite (K.RealizationCell (m + 2))
      change 0 ≤ x ⬝ᵥ ((symNormBoundaryMatrix K p w m)ᵀ * symNormBoundaryMatrix K p w m +
        symNormBoundaryMatrix K p w (m + 1) *
          (symNormBoundaryMatrix K p w (m + 1))ᵀ).mulVec x
      rw [Matrix.add_mulVec, dotProduct_add]
      have h1 :
          x ⬝ᵥ ((symNormBoundaryMatrix K p w m)ᵀ * symNormBoundaryMatrix K p w m).mulVec x =
            (symNormBoundaryMatrix K p w m).mulVec x ⬝ᵥ
              (symNormBoundaryMatrix K p w m).mulVec x := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose]
      have h2 :
          x ⬝ᵥ (symNormBoundaryMatrix K p w (m + 1) *
              (symNormBoundaryMatrix K p w (m + 1))ᵀ).mulVec x =
            (symNormBoundaryMatrix K p w (m + 1))ᵀ.mulVec x ⬝ᵥ
              (symNormBoundaryMatrix K p w (m + 1))ᵀ.mulVec x := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [h1, h2]
      exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)

/-- Bridge to `AbstractSimplicialComplex.weightedBoundary` from
`PaperLib.AlgebraicTopology.SimplicialComplex.Hodge`: for the natural orientation and a positive
weight `w`, `symNormBoundaryMatrix K (naturalOrientation K) w κ` has the exact same matrix
entries as `K.weightedBoundary` with reciprocal weight `w' κ σ = (w κ σ)⁻¹`. -/
theorem symNormBoundaryMatrix_eq_inner_weightedBoundary (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {w : ∀ κ : ℕ, K.RealizationCell κ → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (κ : ℕ)
    (α : K.RealizationCell κ) (σ : K.RealizationCell (κ + 1)) :
    let hw' : K.IsPositiveSimplicialWeight (fun n c ↦ (w n c)⁻¹) := fun n c ↦ inv_pos.mpr (hw n c)
    symNormBoundaryMatrix K (naturalOrientation K) w κ α σ =
      ⟪K.hilbertBasis κ α,
        K.weightedBoundary hw' κ (K.hilbertBasis (κ + 1) σ)⟫_ℝ := by
  classical
  intro hw'
  rw [K.weightedBoundary_hilbertBasis hw' κ σ, inner_sum, symNormBoundaryMatrix,
    orientedBoundaryMatrix_apply, naturalOrientation_sign, naturalOrientation_sign,
    one_mul, one_mul]
  by_cases hsub : α.1.1 ⊆ σ.1.1
  · obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset α).mpr hsub
    rw [faceNatParity_face, Finset.sum_eq_single j]
    · simp only [K.inner_hilbertBasis_left, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, K.hilbertBasis_apply_self, mul_one,
        Real.sqrt_div (inv_nonneg.mpr (hw κ (σ.face j)).le), Real.sqrt_inv]
      rw [div_eq_mul_inv, inv_inv]
      ring
    · intro i _ hij
      have hne : σ.face j ≠ σ.face i := fun h ↦ hij (σ.face_injective h.symm)
      simp [hne]
    · simp
  · rw [faceNatParity_eq_zero_of_not_subset σ α hsub, mul_zero, zero_mul, Finset.sum_eq_zero]
    intro j _
    have hne : σ.face j ≠ α := fun h ↦ hsub (h ▸ σ.face_val_subset j)
    simp [K.inner_hilbertBasis_left, K.hilbertBasis_apply_of_ne κ hne.symm]

/-- Section 6 off-diagonal entry characterization (`L609`): for distinct `(m + 1)`-simplices
`σ ≠ τ` (`κ = m + 1 ≥ 1`), the off-diagonal entry `(L_κ)_{σ, τ}` of the combinatorial Hodge
Laplacian `combHodgeLaplacianMatrix K (naturalOrientation K) (m + 1)` is nonzero if and only if
`σ` and `τ` are `(m + 1)`-adjacent (`IsKappaAdjacent K m σ τ`). -/
theorem combHodgeLaplacianMatrix_apply_ne_zero_iff_isKappaAdjacent
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (m : ℕ)
    {σ τ : K.RealizationCell (m + 1)} (hne : σ ≠ τ) :
    combHodgeLaplacianMatrix K (naturalOrientation K) (m + 1) σ τ ≠ 0 ↔
      IsKappaAdjacent K m σ τ := by
  classical
  let := Fintype.ofFinite (K.RealizationCell m)
  let := Fintype.ofFinite (K.RealizationCell (m + 1))
  let := Fintype.ofFinite (K.RealizationCell (m + 2))
  simp only [combHodgeLaplacianMatrix, Matrix.add_apply, Matrix.mul_apply,
    orientedCoboundaryMatrix_def, Matrix.transpose_apply, orientedBoundaryMatrix_apply,
    naturalOrientation_sign, one_mul]
  have hup_zero (hhull : simplexHull σ τ ∉ K) :
      (∑ c : K.RealizationCell (m + 2), faceNatParity c σ * faceNatParity c τ) = 0 := by
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hsub : σ.1.1 ⊆ c.1.1 ∧ τ.1.1 ⊆ c.1.1
    · exfalso
      apply hhull
      rw [simplexHull_def]
      have hne_σ : σ.1.1.Nonempty := Finset.card_pos.mp (by rw [σ.2]; omega)
      exact (K.isRelLowerSet_faces c.1.2).2 (Finset.union_subset hsub.1 hsub.2)
        (hne_σ.mono Finset.subset_union_left)
    · rw [not_and_or] at hsub
      rcases hsub with h1 | h2
      · rw [faceNatParity_eq_zero_of_not_subset c σ h1, zero_mul]
      · rw [faceNatParity_eq_zero_of_not_subset c τ h2, mul_zero]
  rw [isKappaAdjacent_iff_not_hull_mem]
  by_cases hweak : IsWeaklyAdjacent K m σ τ
  · obtain ⟨α₀, ⟨hα₀σ, hα₀τ⟩, huniq⟩ := existsUnique_common_face_of_isWeaklyAdjacent hweak
    have hdown_single : (∑ α : K.RealizationCell m, faceNatParity σ α * faceNatParity τ α) =
        faceNatParity σ α₀ * faceNatParity τ α₀ := by
      refine Finset.sum_eq_single α₀ (fun α _ hα ↦ ?_) (by simp)
      by_cases h1 : α.1.1 ⊆ σ.1.1
      · by_cases h2 : α.1.1 ⊆ τ.1.1
        · exact absurd (huniq α ⟨h1, h2⟩) hα
        · rw [faceNatParity_eq_zero_of_not_subset τ α h2, mul_zero]
      · rw [faceNatParity_eq_zero_of_not_subset σ α h1, zero_mul]
    have hdown_ne : faceNatParity σ α₀ * faceNatParity τ α₀ ≠ 0 :=
      mul_ne_zero ((faceNatParity_ne_zero_iff σ α₀).mpr hα₀σ)
        ((faceNatParity_ne_zero_iff τ α₀).mpr hα₀τ)
    by_cases hhull : simplexHull σ τ ∈ K
    · simp only [hweak, hhull, not_true_eq_false, and_false, iff_false, not_not]
      have hcard := (card_simplexHull_of_isWeaklyAdjacent hweak).2
      let c₀ : K.RealizationCell (m + 2) := ⟨⟨simplexHull σ τ, hhull⟩, hcard⟩
      have hup_single : (∑ c : K.RealizationCell (m + 2), faceNatParity c σ * faceNatParity c τ) =
          faceNatParity c₀ σ * faceNatParity c₀ τ := by
        refine Finset.sum_eq_single c₀ (fun c _ hc ↦ ?_) (by simp)
        by_cases h1 : σ.1.1 ⊆ c.1.1
        · by_cases h2 : τ.1.1 ⊆ c.1.1
          · exfalso
            apply hc
            apply AbstractSimplicialComplex.RealizationCell.ext
            exact (Finset.eq_of_subset_of_card_le (Finset.union_subset h1 h2)
              (by rw [simplexHull_def] at hcard; rw [c.2, hcard])).symm
          · rw [faceNatParity_eq_zero_of_not_subset c τ h2, mul_zero]
        · rw [faceNatParity_eq_zero_of_not_subset c σ h1, zero_mul]
      rw [hdown_single, hup_single]
      have hchain := congrFun (congrFun
        (orientedBoundaryMatrix_mul_succ K (naturalOrientation K) m) α₀) c₀
      simp only [Matrix.mul_apply, Matrix.zero_apply, orientedBoundaryMatrix_apply,
        naturalOrientation_sign, one_mul] at hchain
      have hchain_two : ∑ β : K.RealizationCell (m + 1),
          faceNatParity β α₀ * faceNatParity c₀ β =
          faceNatParity σ α₀ * faceNatParity c₀ σ + faceNatParity τ α₀ * faceNatParity c₀ τ := by
        rw [← Finset.sum_subset (Finset.subset_univ ({σ, τ} : Finset (K.RealizationCell (m + 1))))]
        · rw [Finset.sum_pair hne]
        · intro β _ hβ
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hβ
          by_cases h1 : α₀.1.1 ⊆ β.1.1
          · by_cases h2 : β.1.1 ⊆ c₀.1.1
            · exfalso
              have hdiff_sub : β.1.1 \ α₀.1.1 ⊆ (σ.1.1 ∪ τ.1.1) \ (σ.1.1 ∩ τ.1.1) := by
                intro x hx
                rw [Finset.mem_sdiff] at hx ⊢
                refine ⟨h2 hx.1, fun hinter ↦ hx.2 ?_⟩
                have hαeq : α₀.1.1 = σ.1.1 ∩ τ.1.1 :=
                  Finset.eq_of_subset_of_card_le (Finset.subset_inter hα₀σ hα₀τ)
                    (by rw [(card_simplexHull_of_isWeaklyAdjacent hweak).1, α₀.2])
                rwa [hαeq]
              have hcard_βdiff : (β.1.1 \ α₀.1.1).card = 1 := by
                rw [Finset.card_sdiff_of_subset h1, β.2, α₀.2]; omega
              obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard_βdiff
              have hx_mem : x ∈ (σ.1.1 ∪ τ.1.1) \ (σ.1.1 ∩ τ.1.1) :=
                hdiff_sub (hx_eq ▸ Finset.mem_singleton_self x)
              have hβ_ins : β.1.1 = insert x α₀.1.1 := by
                rw [← Finset.sdiff_union_of_subset h1, hx_eq, Finset.singleton_union]
              rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, not_and_or] at hx_mem
              rcases hx_mem.1 with hxσ | hxτ
              · apply hβ.1
                apply AbstractSimplicialComplex.RealizationCell.ext
                exact Finset.eq_of_subset_of_card_le
                  (hβ_ins ▸ Finset.insert_subset hxσ hα₀σ) (by rw [β.2, σ.2])
              · apply hβ.2
                apply AbstractSimplicialComplex.RealizationCell.ext
                exact Finset.eq_of_subset_of_card_le
                  (hβ_ins ▸ Finset.insert_subset hxτ hα₀τ) (by rw [β.2, τ.2])
            · rw [faceNatParity_eq_zero_of_not_subset c₀ β h2, mul_zero]
          · rw [faceNatParity_eq_zero_of_not_subset β α₀ h1, zero_mul]
      rw [hchain_two] at hchain
      have hs1 : faceNatParity σ α₀ ^ 2 = 1 := by
        obtain ⟨j, hj⟩ := (σ.exists_face_eq_iff_subset α₀).mpr hα₀σ
        rw [← hj, faceNatParity_face, ← pow_mul, mul_comm _ 2, pow_mul]; norm_num
      have hs2 : faceNatParity c₀ σ ^ 2 = 1 := by
        obtain ⟨j, hj⟩ := (c₀.exists_face_eq_iff_subset σ).mpr Finset.subset_union_left
        rw [← hj, faceNatParity_face, ← pow_mul, mul_comm _ 2, pow_mul]; norm_num
      have hmul_zero := congrArg (· * (faceNatParity τ α₀ * faceNatParity c₀ σ)) hchain
      simp only [zero_mul] at hmul_zero
      have hid :
          (faceNatParity σ α₀ * faceNatParity c₀ σ + faceNatParity τ α₀ * faceNatParity c₀ τ) *
            (faceNatParity τ α₀ * faceNatParity c₀ σ) =
          faceNatParity σ α₀ * faceNatParity τ α₀ * faceNatParity c₀ σ ^ 2 +
            faceNatParity τ α₀ ^ 2 * (faceNatParity c₀ σ * faceNatParity c₀ τ) := by ring
      have ht1 : faceNatParity τ α₀ ^ 2 = 1 := by
        obtain ⟨j, hj⟩ := (τ.exists_face_eq_iff_subset α₀).mpr hα₀τ
        rw [← hj, faceNatParity_face, ← pow_mul, mul_comm _ 2, pow_mul]; norm_num
      rw [hid, hs2, ht1, mul_one, one_mul] at hmul_zero
      exact hmul_zero
    · simp only [hweak, hhull, not_false_eq_true, and_self, iff_true]
      rw [hdown_single, hup_zero hhull, add_zero]
      exact hdown_ne
  · simp only [hweak, false_and, iff_false, not_not]
    have hdown0 : (∑ α : K.RealizationCell m, faceNatParity σ α * faceNatParity τ α) = 0 := by
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      by_cases h1 : α.1.1 ⊆ σ.1.1
      · by_cases h2 : α.1.1 ⊆ τ.1.1
        · exact absurd ⟨hne, α, h1, h2⟩ hweak
        · rw [faceNatParity_eq_zero_of_not_subset τ α h2, mul_zero]
      · rw [faceNatParity_eq_zero_of_not_subset σ α h1, zero_mul]
    have hup0 : (∑ c : K.RealizationCell (m + 2), faceNatParity c σ * faceNatParity c τ) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases h1 : σ.1.1 ⊆ c.1.1
      · by_cases h2 : τ.1.1 ⊆ c.1.1
        · exfalso
          apply hweak
          obtain ⟨j, hj⟩ := (c.exists_face_eq_iff_subset σ).mpr h1
          obtain ⟨i, hi⟩ := (c.exists_face_eq_iff_subset τ).mpr h2
          have hji : j ≠ i := fun h ↦ hne (hj.symm.trans (h ▸ hi))
          have hi_mem : i ∈ Set.range j.succAbove := by
            rw [Fin.range_succAbove]
            exact Set.mem_compl_singleton_iff.mpr hji.symm
          obtain ⟨r, hr⟩ := hi_mem
          refine ⟨hne, (c.face j).face r, ?_, ?_⟩
          · rw [← hj]
            exact (c.face j).face_val_subset r
          · rw [← hi, ← hr, c.face_face]
            exact (c.face (j.succAbove r)).face_val_subset _
        · rw [faceNatParity_eq_zero_of_not_subset c τ h2, mul_zero]
      · rw [faceNatParity_eq_zero_of_not_subset c σ h1, zero_mul]
    rw [hdown0, hup0, add_zero]

end BoundaryAndLaplacian

end Papers.arxiv_2311_10270
