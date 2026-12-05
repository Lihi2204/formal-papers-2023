module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Amorim, Miriam Manoel, "Synchrony
   patterns in Laplacian networks", arXiv:2308.09097, https://arxiv.org/abs/2308.09097, DOI:
   https://doi.org/10.1007/s40687-024-00428-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoupledCellNetwork.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Coupled Cell Networks, Admissible Maps, and Synchrony Subspaces

Foundational definitions and characterizations from Sections 2 and 3.0 of Tiago Amorim and
Miriam Manoel, *Synchrony patterns in Laplacian networks* (`arXiv:2308.09097`,
`Laplacian_network.tex`, lines 159–249), proved under standard Lean
axioms.

The general coupled cell network theory (networks, bidirectedness, adjacency matrices, input sets
and bijections, homogeneous and regular networks, admissible maps, polydiagonals, balanced
relations, and the Stewart–Golubitsky–Török characterization) is imported from
`PaperLib.Combinatorics.SimpleGraph.CoupledCellNetwork.Basic` and re-exposed inside
`Papers.arxiv_2308_09097` alongside the paper-specific errata witness and coordinate Jacobian
matrix definition.

## Main declarations

- **Networks, edges, bidirectedness, and adjacency matrices**: `CoupledCellNetwork`,
  `CoupledCellNetwork.Edge`, `CoupledCellNetwork.Edge.tail`, `CoupledCellNetwork.Edge.head`,
  `CoupledCellNetwork.IsBidirected`, `CoupledCellNetwork.toSimpleGraph`,
  `CoupledCellNetwork.adjMatrix`, `CoupledCellNetwork.weightedAdjMatrix`,
  `CoupledCellNetwork.totalAdjMatrix`.
- **Input sets, input bijections, homogeneous and regular networks**:
  `CoupledCellNetwork.InputSet`, `CoupledCellNetwork.inputSetEquiv`,
  `CoupledCellNetwork.InputEquiv`, `CoupledCellNetwork.inputEquivRel`,
  `CoupledCellNetwork.IsHomogeneous`, `CoupledCellNetwork.IsRegular`,
  `CoupledCellNetwork.IsHomogeneous.exists_inputEquiv_eq_of_edgeRel`,
  `CoupledCellNetwork.ofSimpleGraph`, `CoupledCellNetwork.ofEdgeColoring`.
- **Admissible maps**: `CoupledCellNetwork.IsAdmissible`,
  `CoupledCellNetwork.isAdmissible_iff_exists_component`,
  `CoupledCellNetwork.admissibleSubmodule`,
  `CoupledCellNetwork.isAdmissible_adjMatrix_mulVec`,
  `CoupledCellNetwork.isAdmissible_totalAdjMatrix_mulVec`.
- **Polydiagonal, synchrony subspaces, and coordinate Jacobian matrix**:
  `CoupledCellNetwork.polydiagonal`, `CoupledCellNetwork.polydiagonalSubmodule`,
  `CoupledCellNetwork.IsBalanced`, `CoupledCellNetwork.IsRobustlyPolysynchronous`,
  `CoupledCellNetwork.IsSynchronySubspace`,
  `CoupledCellNetwork.isBalanced_iff_adjMatrix_invariant`,
  `CoupledCellNetwork.isBalanced_iff_isRobustlyPolysynchronous`,
  `CoupledCellNetwork.strictPolydiagonal_zero_not_mem`, `jacobianMatrix`.

## Source correspondence

- `Laplacian_network.tex`:
  - Section 2 (lines 171–199, eqs. `(2.2)`–`(2.3)`):
    `CoupledCellNetwork`, `IsBidirected`, `adjMatrix`, `weightedAdjMatrix`, `totalAdjMatrix`,
    `InputSet`, `InputEquiv`, `IsHomogeneous`, `IsRegular`.
  - Section 2 (`\label{def:adm map}`, lines 202–218): `IsAdmissible`,
    `isAdmissible_iff_exists_component`, `admissibleSubmodule`.
  - Section 3 (lines 228–243, eq. `(3.1)` / `\label{eq: condition to balanced}`):
    `polydiagonal`, `polydiagonalSubmodule`, `IsBalanced`,
    `IsRobustlyPolysynchronous`, `IsSynchronySubspace`, `isBalanced_iff_adjMatrix_invariant`,
    `isBalanced_iff_isRobustlyPolysynchronous`, `strictPolydiagonal_zero_not_mem`.

## Formalization Notes

Line 233 writes `x_c = x_d ⇔ c ⋈ d` in the display for `\Delta_{\bowtie}`, whereas a linear
polydiagonal synchrony subspace containing total synchrony `(t, ..., t)` and matching `Fix(Σ)`
(lines 237, 263, 277) requires the implication `c ⋈ d ⇒ x_c = x_d`; see
`CoupledCellNetwork.strictPolydiagonal_zero_not_mem` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09097

universe u

/-- A coupled cell network on cell type `C`, re-exported from
`SimpleGraph.CoupledCellNetwork`. -/
abbrev CoupledCellNetwork (C : Type u) := SimpleGraph.CoupledCellNetwork C

namespace CoupledCellNetwork

section Reexports

variable {C : Type u}

/-- Extensionality for coupled cell networks with equal edge, cell, and edge-type relations. -/
theorem ext {G₁ G₂ : CoupledCellNetwork C}
    (hedge : ∀ c d, G₁.edge c d ↔ G₂.edge c d) (hcell : ∀ c d, G₁.cellRel.r c d ↔ G₂.cellRel.r c d)
    (hedgerel : ∀ (c₁ d₁ c₂ d₂ : C) (h₁ : G₁.edge c₁ d₁) (h₂ : G₁.edge c₂ d₂)
      (h₁' : G₂.edge c₁ d₁) (h₂' : G₂.edge c₂ d₂),
      G₁.edgeRel.r ⟨(c₁, d₁), h₁⟩ ⟨(c₂, d₂), h₂⟩ ↔
      G₂.edgeRel.r ⟨(c₁, d₁), h₁'⟩ ⟨(c₂, d₂), h₂'⟩) : G₁ = G₂ :=
  SimpleGraph.CoupledCellNetwork.ext hedge hcell hedgerel

/-- The subtype of directed edges `(c, d)` of a coupled cell network `G`. -/
abbrev Edge (G : CoupledCellNetwork C) := SimpleGraph.CoupledCellNetwork.Edge G

/-- The tail (source cell) of a directed edge `e`. -/
abbrev Edge.tail {G : CoupledCellNetwork C} (e : G.Edge) : C :=
  SimpleGraph.CoupledCellNetwork.Edge.tail e

/-- The head (target cell) of a directed edge `e`. -/
abbrev Edge.head {G : CoupledCellNetwork C} (e : G.Edge) : C :=
  SimpleGraph.CoupledCellNetwork.Edge.head e

theorem Edge.tail_def {G : CoupledCellNetwork C} (e : G.Edge) : e.tail = e.1.1 := rfl
theorem Edge.head_def {G : CoupledCellNetwork C} (e : G.Edge) : e.head = e.1.2 := rfl

theorem Edge.ext {G : CoupledCellNetwork C} {e₁ e₂ : G.Edge}
    (ht : e₁.tail = e₂.tail) (hh : e₁.head = e₂.head) : e₁ = e₂ :=
  SimpleGraph.CoupledCellNetwork.Edge.ext ht hh

theorem Edge.tail_ne_head {G : CoupledCellNetwork C} (e : G.Edge) : e.tail ≠ e.head :=
  SimpleGraph.CoupledCellNetwork.Edge.tail_ne_head e

theorem Edge.compat {G : CoupledCellNetwork C} {e₁ e₂ : G.Edge} (h : G.edgeRel.r e₁ e₂) :
    G.cellRel.r e₁.tail e₂.tail ∧ G.cellRel.r e₁.head e₂.head :=
  SimpleGraph.CoupledCellNetwork.Edge.compat h

/-- Bidirectedness of a coupled cell network. -/
abbrev IsBidirected (G : CoupledCellNetwork C) : Prop :=
  SimpleGraph.CoupledCellNetwork.IsBidirected G

theorem isBidirected_iff (G : CoupledCellNetwork C) :
    G.IsBidirected ↔ ∀ c d, (G.edge c d ↔ G.edge d c) ∧
      ∀ (h₁ : G.edge c d) (h₂ : G.edge d c), G.edgeRel.r ⟨(c, d), h₁⟩ ⟨(d, c), h₂⟩ := Iff.rfl

/-- Underlying simple graph of a bidirected coupled cell network. -/
abbrev toSimpleGraph (G : CoupledCellNetwork C) (hbi : G.IsBidirected) : SimpleGraph C :=
  SimpleGraph.CoupledCellNetwork.toSimpleGraph G hbi

theorem toSimpleGraph_adj (G : CoupledCellNetwork C) (hbi : G.IsBidirected) (c d : C) :
    (G.toSimpleGraph hbi).Adj c d ↔ G.edge c d := Iff.rfl

/-- Class adjacency matrix `A^ξ` associated to an edge-equivalence class `ξ`. -/
noncomputable abbrev adjMatrix (G : CoupledCellNetwork C) (ξ : Quotient G.edgeRel) :
    Matrix C C ℝ :=
  SimpleGraph.CoupledCellNetwork.adjMatrix G ξ

/-- Weighted adjacency matrix associated to edge-class weights `w`. -/
noncomputable abbrev weightedAdjMatrix (G : CoupledCellNetwork C)
    (w : Quotient G.edgeRel → ℝ) : Matrix C C ℝ :=
  SimpleGraph.CoupledCellNetwork.weightedAdjMatrix G w

theorem weightedAdjMatrix_apply_of_edge (G : CoupledCellNetwork C)
    (w : Quotient G.edgeRel → ℝ) {i j : C} (h : G.edge j i) :
    G.weightedAdjMatrix w i j = w (Quotient.mk G.edgeRel ⟨(j, i), h⟩) :=
  SimpleGraph.CoupledCellNetwork.weightedAdjMatrix_apply_of_edge G w h

theorem weightedAdjMatrix_apply_of_not_edge (G : CoupledCellNetwork C)
    (w : Quotient G.edgeRel → ℝ) {i j : C} (h : ¬ G.edge j i) :
    G.weightedAdjMatrix w i j = 0 :=
  SimpleGraph.CoupledCellNetwork.weightedAdjMatrix_apply_of_not_edge G w h

/-- Total adjacency matrix of `G`. -/
noncomputable abbrev totalAdjMatrix (G : CoupledCellNetwork C) : Matrix C C ℝ :=
  SimpleGraph.CoupledCellNetwork.totalAdjMatrix G

theorem totalAdjMatrix_apply_of_edge (G : CoupledCellNetwork C) {i j : C} (h : G.edge j i) :
    G.totalAdjMatrix i j = 1 :=
  SimpleGraph.CoupledCellNetwork.totalAdjMatrix_apply_of_edge G h

theorem totalAdjMatrix_apply_of_not_edge (G : CoupledCellNetwork C) {i j : C}
    (h : ¬ G.edge j i) : G.totalAdjMatrix i j = 0 :=
  SimpleGraph.CoupledCellNetwork.totalAdjMatrix_apply_of_not_edge G h

theorem totalAdjMatrix_diag (G : CoupledCellNetwork C) (i : C) : G.totalAdjMatrix i i = 0 :=
  SimpleGraph.CoupledCellNetwork.totalAdjMatrix_diag G i

theorem totalAdjMatrix_eq_adjMatrix_of_edgeRel_all {G : CoupledCellNetwork C}
    (hall : ∀ e₁ e₂ : G.Edge, G.edgeRel.r e₁ e₂) (e₀ : G.Edge) :
    G.totalAdjMatrix = G.adjMatrix (Quotient.mk G.edgeRel e₀) :=
  SimpleGraph.CoupledCellNetwork.totalAdjMatrix_eq_adjMatrix_of_edgeRel_all hall e₀

/-- Input set `I(c)` of a cell `c`. -/
abbrev InputSet (G : CoupledCellNetwork C) (c : C) :=
  SimpleGraph.CoupledCellNetwork.InputSet G c

/-- Canonical bijection between `I(c)` and `{d : C // G.edge d c}`. -/
abbrev inputSetEquiv (G : CoupledCellNetwork C) (c : C) :
    G.InputSet c ≃ {d : C // G.edge d c} :=
  SimpleGraph.CoupledCellNetwork.inputSetEquiv G c

theorem inputSetEquiv_apply (G : CoupledCellNetwork C) (c : C) (e : G.InputSet c) :
    (G.inputSetEquiv c e : C) = e.1.1.1 := rfl

/-- Arrow-type preserving bijection `β : I(c) ≃ I(d)`. -/
abbrev InputEquiv (G : CoupledCellNetwork C) (c d : C) :=
  SimpleGraph.CoupledCellNetwork.InputEquiv G c d

/-- Input equivalence relation `~_I` on cells. -/
abbrev inputEquivRel (G : CoupledCellNetwork C) : Setoid C :=
  SimpleGraph.CoupledCellNetwork.inputEquivRel G

/-- Homogeneity of a coupled cell network. -/
abbrev IsHomogeneous (G : CoupledCellNetwork C) : Prop :=
  SimpleGraph.CoupledCellNetwork.IsHomogeneous G

/-- Regularity of a coupled cell network. -/
abbrev IsRegular (G : CoupledCellNetwork C) : Prop :=
  SimpleGraph.CoupledCellNetwork.IsRegular G

/-- Coupled cell network induced by a `SimpleGraph`. -/
abbrev ofSimpleGraph (S : SimpleGraph C) : CoupledCellNetwork C :=
  SimpleGraph.CoupledCellNetwork.ofSimpleGraph S

theorem ofSimpleGraph_edge (S : SimpleGraph C) (c d : C) :
    (ofSimpleGraph S).edge c d ↔ S.Adj c d := Iff.rfl

theorem isBidirected_ofSimpleGraph (S : SimpleGraph C) : (ofSimpleGraph S).IsBidirected :=
  SimpleGraph.CoupledCellNetwork.isBidirected_ofSimpleGraph S

theorem totalAdjMatrix_ofSimpleGraph (S : SimpleGraph C) [DecidableRel S.Adj] :
    (ofSimpleGraph S).totalAdjMatrix = S.adjMatrix ℝ :=
  SimpleGraph.CoupledCellNetwork.totalAdjMatrix_ofSimpleGraph S

theorem isRegular_ofSimpleGraph_iff (S : SimpleGraph C) [Fintype C] [DecidableRel S.Adj] :
    (ofSimpleGraph S).IsRegular ↔ ∀ c d : C, S.degree c = S.degree d :=
  SimpleGraph.CoupledCellNetwork.isRegular_ofSimpleGraph_iff S

/-- Coupled cell network induced by a loopless edge coloring. -/
abbrev ofEdgeColoring {κ : Type*} (color : C → C → Option κ)
    (loopless : ∀ c, color c c = none) : CoupledCellNetwork C :=
  SimpleGraph.CoupledCellNetwork.ofEdgeColoring color loopless

theorem isBidirected_ofEdgeColoring {κ : Type*} (color : C → C → Option κ)
    (symm : ∀ c d, color c d = color d c) (loopless : ∀ c, color c c = none) :
    (ofEdgeColoring color loopless).IsBidirected :=
  SimpleGraph.CoupledCellNetwork.isBidirected_ofEdgeColoring color symm loopless

/-- `G`-admissibility of a map `f : (C → P) → (C → P)`. -/
abbrev IsAdmissible (G : CoupledCellNetwork C) {P : Type*} (f : (C → P) → (C → P)) : Prop :=
  SimpleGraph.CoupledCellNetwork.IsAdmissible G f

theorem isAdmissible_iff (G : CoupledCellNetwork C) {P : Type*} (f : (C → P) → (C → P)) :
    G.IsAdmissible f ↔
      (∀ c (x y : C → P),
        x c = y c → (∀ e : G.InputSet c, x e.1.1.1 = y e.1.1.1) → f x c = f y c) ∧
      (∀ c d (β : G.InputEquiv c d) (x y : C → P),
        x c = y d → (∀ e : G.InputSet c, x e.1.1.1 = y (β e).1.1.1) → f x c = f y d) := Iff.rfl

/-- Submodule `ℳ(G, P)` of `G`-admissible maps. -/
abbrev admissibleSubmodule (G : CoupledCellNetwork C) (P : Type*)
    [AddCommGroup P] [Module ℝ P] : Submodule ℝ ((C → P) → (C → P)) :=
  SimpleGraph.CoupledCellNetwork.admissibleSubmodule G P

theorem isAdmissible_iff_exists_component (G : CoupledCellNetwork C) {P : Type*}
    (f : (C → P) → (C → P)) :
    G.IsAdmissible f ↔
      ∃ fHat : ∀ c : C, P × (G.InputSet c → P) → P,
        (∀ c (x : C → P), f x c = fHat c (x c, fun e ↦ x e.1.1.1)) ∧
        (∀ c d (β : G.InputEquiv c d) (u : P) (z : G.InputSet d → P),
          fHat d (u, z) = fHat c (u, z ∘ β)) :=
  SimpleGraph.CoupledCellNetwork.isAdmissible_iff_exists_component G f

theorem isAdmissible_adjMatrix_mulVec (G : CoupledCellNetwork C) [Fintype C]
    (ξ : Quotient G.edgeRel) : G.IsAdmissible (G.adjMatrix ξ).mulVec :=
  SimpleGraph.CoupledCellNetwork.isAdmissible_adjMatrix_mulVec G ξ

theorem isAdmissible_totalAdjMatrix_mulVec (G : CoupledCellNetwork C) [Fintype C] :
    G.IsAdmissible G.totalAdjMatrix.mulVec :=
  SimpleGraph.CoupledCellNetwork.isAdmissible_totalAdjMatrix_mulVec G

/-- Polydiagonal set `Δ_R(P)` associated to an equivalence relation `R` on cells. -/
abbrev polydiagonal (R : Setoid C) (P : Type*) : Set (C → P) :=
  SimpleGraph.CoupledCellNetwork.polydiagonal R P

theorem mem_polydiagonal_iff (R : Setoid C) {P : Type*} (x : C → P) :
    x ∈ polydiagonal R P ↔ ∀ c d, R.r c d → x c = x d := Iff.rfl

theorem const_mem_polydiagonal (R : Setoid C) {P : Type*} (a : P) :
    (fun _ ↦ a) ∈ polydiagonal R P :=
  SimpleGraph.CoupledCellNetwork.const_mem_polydiagonal R a

theorem polydiagonal_antitone {P : Type*} : Antitone (fun R : Setoid C ↦ polydiagonal R P) :=
  SimpleGraph.CoupledCellNetwork.polydiagonal_antitone

/-- Polydiagonal synchrony subspace `Δ_R(P)` as an `ℝ`-submodule. -/
abbrev polydiagonalSubmodule (R : Setoid C) (P : Type*) [AddCommGroup P] [Module ℝ P] :
    Submodule ℝ (C → P) :=
  SimpleGraph.CoupledCellNetwork.polydiagonalSubmodule R P

/-- Balancedness of an equivalence relation `R` for `G`. -/
abbrev IsBalanced (G : CoupledCellNetwork C) (R : Setoid C) : Prop :=
  SimpleGraph.CoupledCellNetwork.IsBalanced G R

/-- Synchrony subspace predicate for `G` (Definition 3.1). -/
abbrev IsSynchronySubspace (G : CoupledCellNetwork C) {P : Type*} (S : Set (C → P)) : Prop :=
  SimpleGraph.CoupledCellNetwork.IsSynchronySubspace G S

/-- Robust polysynchrony of an equivalence relation `R` for `G`. -/
abbrev IsRobustlyPolysynchronous (G : CoupledCellNetwork C) (R : Setoid C) : Prop :=
  SimpleGraph.CoupledCellNetwork.IsRobustlyPolysynchronous G R

theorem isBalanced_bot (G : CoupledCellNetwork C) : G.IsBalanced ⊥ :=
  SimpleGraph.CoupledCellNetwork.isBalanced_bot G

theorem isBalanced_top_of_isHomogeneous (G : CoupledCellNetwork C) (hhom : G.IsHomogeneous) :
    G.IsBalanced ⊤ :=
  SimpleGraph.CoupledCellNetwork.isBalanced_top_of_isHomogeneous G hhom

theorem isBalanced_iff_adjMatrix_invariant (G : CoupledCellNetwork C) [Fintype C]
    (R : Setoid C) :
    G.IsBalanced R ↔
      ∀ ξ : Quotient G.edgeRel,
        Set.MapsTo (G.adjMatrix ξ).mulVec (polydiagonal R ℝ) (polydiagonal R ℝ) :=
  SimpleGraph.CoupledCellNetwork.isBalanced_iff_adjMatrix_invariant G R

theorem isBalanced_iff_isRobustlyPolysynchronous (G : CoupledCellNetwork C) [Finite C]
    (R : Setoid C) :
    G.IsBalanced R ↔ G.IsRobustlyPolysynchronous R :=
  SimpleGraph.CoupledCellNetwork.isBalanced_iff_isRobustlyPolysynchronous G R

theorem isBalanced_ofEdgeColoring_iff {κ : Type*} [Fintype C] [DecidableEq κ]
    (color : C → C → Option κ) (loopless : ∀ c, color c c = none)
    (R : Setoid C) [DecidableRel R.r] :
    (ofEdgeColoring color loopless).IsBalanced R ↔
      ∀ c d, R.r c d → ∀ (k : κ) (u : C),
        (Finset.univ.filter fun v : C ↦ color v c = some k ∧ R.r v u).card =
        (Finset.univ.filter fun v : C ↦ color v d = some k ∧ R.r v u).card :=
  SimpleGraph.CoupledCellNetwork.isBalanced_ofEdgeColoring_iff color loopless R

theorem isHomogeneous_ofEdgeColoring_iff {κ : Type*} [Fintype C] [DecidableEq κ]
    (color : C → C → Option κ) (loopless : ∀ c, color c c = none) :
    (ofEdgeColoring color loopless).IsHomogeneous ↔
      ∀ c d : C, ∀ k : κ,
        (Finset.univ.filter fun u : C ↦ color u c = some k).card =
        (Finset.univ.filter fun v : C ↦ color v d = some k).card :=
  SimpleGraph.CoupledCellNetwork.isHomogeneous_ofEdgeColoring_iff color loopless

/-- Errata witness for line 233: writing `x c = x d ↔ R.r c d` instead of `R.r c d → x c = x d`
excludes `0` on `Fin 2 → ℝ` for `R = ⊥`, so the resulting set is not a linear subspace. -/
theorem strictPolydiagonal_zero_not_mem :
    (0 : Fin 2 → ℝ) ∉ {x : Fin 2 → ℝ | ∀ c d : Fin 2, x c = x d ↔ (⊥ : Setoid (Fin 2)).r c d} := by
  intro h
  have h01 := (h 0 1).mp rfl
  exact Fin.zero_ne_one h01

end Reexports

end CoupledCellNetwork

section JacobianMatrix

/-- The coordinate Jacobian matrix `Jf(x)` of a map `f : (C → ℝ) → (C → ℝ)` at `x : C → ℝ`, with
`(i, j)` entry equal to the directional derivative `fderiv ℝ (fun y ↦ f y i) x (Pi.single j 1)`. -/
noncomputable def jacobianMatrix {C : Type*} [DecidableEq C]
    (f : (C → ℝ) → (C → ℝ)) (x : C → ℝ) : Matrix C C ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ f y i) x (Pi.single j 1)

theorem jacobianMatrix_def {C : Type*} [DecidableEq C]
    (f : (C → ℝ) → (C → ℝ)) (x : C → ℝ) :
    jacobianMatrix f x = Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ f y i) x (Pi.single j 1) := rfl

@[simp, grind =]
theorem jacobianMatrix_apply {C : Type*} [DecidableEq C]
    (f : (C → ℝ) → (C → ℝ)) (x : C → ℝ) (i j : C) :
    jacobianMatrix f x i j = fderiv ℝ (fun y ↦ f y i) x (Pi.single j 1) := rfl

end JacobianMatrix

end Papers.arxiv_2308_09097
