module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Embeddings and hyperplanes
   of the Lie incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$", arXiv:2306.17079 (v2),
   https://arxiv.org/abs/2306.17079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Atoms

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Connected Point-Line Geometries, Projective Embeddings, and Semilinear Morphisms

This file develops connected point-line geometries, their collinearity graphs, complete subspace
lattices, maximal subspaces, geometric hyperplanes, Shult's maximality criterion, induced point-line
geometries on connected subspaces, generating ranks, Desarguesian projective lines and projective
hyperplanes, projective embeddings over arbitrary division rings, and semilinear morphisms of
Desarguesian projective spaces under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_17079.PointLineGeometry`: connected point-line geometries with lines modeled
  as sets of at least two distinct points.
* `Papers.arxiv_2306_17079.PointLineGeometry.collinearGraph`,
  `Papers.arxiv_2306_17079.PointLineGeometry.CollinearOrEq`: collinearity graph and reflexive
  collinearity relation.
* `Papers.arxiv_2306_17079.PointLineGeometry.IsSubspace`,
  `Papers.arxiv_2306_17079.PointLineGeometry.Subspace`,
  `Papers.arxiv_2306_17079.PointLineGeometry.IsMaximalSubspace`,
  `Papers.arxiv_2306_17079.PointLineGeometry.IsGeometricHyperplane`: subspaces, complete subspace
  lattice with span Galois insertion, maximal proper subspaces, and geometric hyperplanes.
* `PointLineGeometry.isMaximalSubspace_of_isGeometricHyperplane_of_compl_connected`:
  maximality of geometric hyperplanes with connected complement (Shult's criterion).
* `Papers.arxiv_2306_17079.PointLineGeometry.subspaceGeometry`: induced point-line geometry on a
  connected nonempty subspace, together with subspace, maximality, and hyperplane restriction APIs.
* `Papers.arxiv_2306_17079.PointLineGeometry.generatingRank`: generating rank in `ℕ∞`.
* `Papers.arxiv_2306_17079.IsProjLine`, `Papers.arxiv_2306_17079.IsProjHyperplane`:
  projective lines and projective hyperplanes in `ℙ D W`.
* `Papers.arxiv_2306_17079.ProjEmbedding`: projective embeddings, vector rank, projective
  dimension, and generating-rank bound.
* `Papers.arxiv_2306_17079.ProjSpaceHom`, `Papers.arxiv_2306_17079.EmbeddingHom`: semilinear
  morphisms of Desarguesian projective spaces and projective embeddings, surjectivity, and
  uniqueness on connected point-line geometries.

## Source correspondence

* Section 1.2: `PointLineGeometry`, `IsSubspace`, `Subspace`,
  `IsMaximalSubspace`, `IsGeometricHyperplane`, `generatingRank`, `ProjEmbedding`, `ProjSpaceHom`,
  `EmbeddingHom`.
* Proposition 1.2: `ProjEmbedding.vectorRank_le_generatingRank`.
* Shult [9, Lemma 4.1.1] (cited in Lemma 5.1):
  `PointLineGeometry.isMaximalSubspace_of_isGeometricHyperplane_of_compl_connected`.
-/

@[expose] public section

namespace Papers.arxiv_2306_17079

open scoped LinearAlgebra.Projectivization

universe u v w v' w' v₃ w₃

/-! ### Connected point-line geometries, collinearity graph, subspaces, and hyperplanes -/

/-- A connected point-line geometry on a nonempty point type `P`, where lines are subsets of `P`
containing at least two distinct points and the collinearity graph is connected. -/
@[ext]
structure PointLineGeometry (P : Type u) where
  /-- The family of lines, modeled as subsets of `P`. -/
  lines : Set (Set P)
  /-- The point set is nonempty. -/
  nonempty_points : Nonempty P
  /-- Every line contains at least two distinct points. -/
  two_le_line : ∀ ℓ ∈ lines, ∃ x ∈ ℓ, ∃ y ∈ ℓ, x ≠ y
  /-- Any two points are joined by a finite walk of collinear steps. -/
  connected : ∀ x y : P,
    Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ ∃ ℓ ∈ lines, a ∈ ℓ ∧ b ∈ ℓ) x y

namespace PointLineGeometry

variable {P : Type u} (Γ : PointLineGeometry P)

/-- The collinearity simple graph of `Γ`, where two distinct points are adjacent iff they share a
line of `Γ`. -/
def collinearGraph : SimpleGraph P where
  Adj x y := x ≠ y ∧ ∃ ℓ ∈ Γ.lines, x ∈ ℓ ∧ y ∈ ℓ
  symm := ⟨fun _ _ ⟨hne, ℓ, hℓ, hx, hy⟩ ↦ ⟨hne.symm, ℓ, hℓ, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `Γ.collinearGraph` holds iff the two points are distinct and share a line. -/
@[simp, grind =]
theorem collinearGraph_adj {x y : P} :
    Γ.collinearGraph.Adj x y ↔ x ≠ y ∧ ∃ ℓ ∈ Γ.lines, x ∈ ℓ ∧ y ∈ ℓ := Iff.rfl

/-- Reflexive collinearity relation (`x = y` or `x` and `y` are adjacent in `Γ.collinearGraph`). -/
def CollinearOrEq (x y : P) : Prop := x = y ∨ Γ.collinearGraph.Adj x y

/-- Definitional unfolding of `CollinearOrEq`. -/
theorem collinearOrEq_def (x y : P) :
    Γ.CollinearOrEq x y ↔ x = y ∨ Γ.collinearGraph.Adj x y := Iff.rfl

/-- Unfolding characterization of `CollinearOrEq`. -/
@[grind =]
theorem collinearOrEq_iff {x y : P} :
    Γ.CollinearOrEq x y ↔ x = y ∨ Γ.collinearGraph.Adj x y := Iff.rfl

@[simp]
theorem collinearOrEq_refl (x : P) : Γ.CollinearOrEq x x := Or.inl rfl

theorem CollinearOrEq.symm {Γ : PointLineGeometry P} {x y : P} (h : Γ.CollinearOrEq x y) :
    Γ.CollinearOrEq y x :=
  h.elim (fun hxy ↦ Or.inl hxy.symm) (fun hadj ↦ Or.inr hadj.symm)

theorem collinearOrEq_comm {x y : P} : Γ.CollinearOrEq x y ↔ Γ.CollinearOrEq y x :=
  ⟨CollinearOrEq.symm, CollinearOrEq.symm⟩

theorem collinearOrEq_iff_eq_or_exists_line {x y : P} :
    Γ.CollinearOrEq x y ↔ x = y ∨ ∃ ℓ ∈ Γ.lines, x ∈ ℓ ∧ y ∈ ℓ := by
  by_cases hxy : x = y <;> simp [CollinearOrEq, hxy]

/-- The collinearity graph of any `PointLineGeometry` is connected. -/
theorem connected_collinearGraph : Γ.collinearGraph.Connected where
  preconnected x y := by
    induction Γ.connected x y with
    | refl => exact SimpleGraph.Reachable.refl x
    | tail _ hadj ih => exact ih.trans (SimpleGraph.Adj.reachable hadj)
  nonempty := Γ.nonempty_points

/-- If `P` is nontrivial, every point of `P` lies on at least one line of `Γ`. -/
theorem exists_line_mem [Nontrivial P] (x : P) : ∃ ℓ ∈ Γ.lines, x ∈ ℓ := by
  obtain ⟨y, hyx⟩ := exists_ne x
  cases hconn : Γ.connected x y with
  | refl => exact (hyx rfl).elim
  | tail hxz hzy =>
    clear hyx hconn
    induction hxz generalizing y with
    | refl => rcases hzy with ⟨_, ℓ, hℓ, hx, _⟩; exact ⟨ℓ, hℓ, hx⟩
    | tail _ hstep ih => exact ih _ hstep

/-- A subset `S ⊆ P` is a subspace of `Γ` if every line meeting `S` in at least two distinct points
is contained in `S`. -/
def IsSubspace (S : Set P) : Prop :=
  ∀ ℓ ∈ Γ.lines, (∃ x ∈ ℓ ∩ S, ∃ y ∈ ℓ ∩ S, x ≠ y) → ℓ ⊆ S

/-- Definitional unfolding of `IsSubspace`. -/
theorem isSubspace_def (S : Set P) :
    Γ.IsSubspace S ↔ ∀ ℓ ∈ Γ.lines, (∃ x ∈ ℓ ∩ S, ∃ y ∈ ℓ ∩ S, x ≠ y) → ℓ ⊆ S := Iff.rfl

theorem IsSubspace.line_subset {Γ : PointLineGeometry P} {S ℓ : Set P} (hS : Γ.IsSubspace S)
    (hℓ : ℓ ∈ Γ.lines) {x y : P} (hxℓ : x ∈ ℓ) (hxS : x ∈ S) (hyℓ : y ∈ ℓ) (hyS : y ∈ S)
    (hxy : x ≠ y) : ℓ ⊆ S :=
  hS ℓ hℓ ⟨x, ⟨hxℓ, hxS⟩, y, ⟨hyℓ, hyS⟩, hxy⟩

@[simp]
theorem isSubspace_empty : Γ.IsSubspace ∅ := fun _ _ ⟨_, hx, _⟩ ↦ False.elim hx.2

@[simp]
theorem isSubspace_univ : Γ.IsSubspace Set.univ := fun _ _ _ _ _ ↦ Set.mem_univ _

@[simp]
theorem isSubspace_singleton (p : P) : Γ.IsSubspace {p} := by
  rintro _ _ ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, hne⟩; exact (hne rfl).elim

theorem IsSubspace.inter {Γ : PointLineGeometry P} {S T : Set P}
    (hS : Γ.IsSubspace S) (hT : Γ.IsSubspace T) : Γ.IsSubspace (S ∩ T) := by
  rintro ℓ hℓ ⟨x, ⟨hxℓ, hxS, hxT⟩, y, ⟨hyℓ, hyS, hyT⟩, hxy⟩ z hz
  exact ⟨hS.line_subset hℓ hxℓ hxS hyℓ hyS hxy hz, hT.line_subset hℓ hxℓ hxT hyℓ hyT hxy hz⟩

theorem isSubspace_sInter {ℱ : Set (Set P)} (hℱ : ∀ S ∈ ℱ, Γ.IsSubspace S) :
    Γ.IsSubspace (⋂₀ ℱ) := by
  rintro ℓ hℓ ⟨x, ⟨hxℓ, hxℱ⟩, y, ⟨hyℓ, hyℱ⟩, hxy⟩ z hz S hS
  exact (hℱ S hS).line_subset hℓ hxℓ (hxℱ S hS) hyℓ (hyℱ S hS) hxy hz

theorem isSubspace_iInter {ι : Sort*} {f : ι → Set P} (hf : ∀ i, Γ.IsSubspace (f i)) :
    Γ.IsSubspace (⋂ i, f i) := by
  rw [← Set.sInter_range]; exact Γ.isSubspace_sInter (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Bundled subspace of a point-line geometry `Γ`. -/
@[ext]
structure Subspace where
  /-- Underlying point set of the subspace. -/
  carrier : Set P
  /-- Closure under lines meeting the set in at least two distinct points. -/
  isSubspace' : Γ.IsSubspace carrier

namespace Subspace

variable {Γ}

instance instSetLike : SetLike Γ.Subspace P where
  coe := carrier
  coe_injective S T h := by cases S; cases T; congr

instance instPartialOrder : PartialOrder Γ.Subspace := .ofSetLike Γ.Subspace

@[simp] theorem mem_carrier {S : Γ.Subspace} {x : P} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl
@[simp] theorem coe_mk (s : Set P) (hs : Γ.IsSubspace s) :
    ((⟨s, hs⟩ : Γ.Subspace) : Set P) = s := rfl
theorem isSubspace (S : Γ.Subspace) : Γ.IsSubspace (S : Set P) := S.isSubspace'

/-- The subspace spanned by `X ⊆ P`, defined as the intersection of all subspaces containing `X`. -/
def span (Γ : PointLineGeometry P) (X : Set P) : Γ.Subspace where
  carrier := ⋂₀ {S : Set P | Γ.IsSubspace S ∧ X ⊆ S}
  isSubspace' := Γ.isSubspace_sInter fun _ hS ↦ hS.1

/-- Membership in `Subspace.span Γ X` holds iff the point belongs to every subspace containing
`X`. -/
theorem mem_span_iff {X : Set P} {x : P} :
    x ∈ span Γ X ↔ ∀ S : Set P, Γ.IsSubspace S → X ⊆ S → x ∈ S :=
  Set.mem_sInter.trans ⟨fun h S hS hXS ↦ h S ⟨hS, hXS⟩, fun h S ⟨hS, hXS⟩ ↦ h S hS hXS⟩

theorem subset_span (X : Set P) : X ⊆ (span Γ X : Set P) :=
  fun _ hx ↦ mem_span_iff.mpr fun _ _ hXS ↦ hXS hx

@[simp, grind =]
theorem span_le_iff {X : Set P} {S : Γ.Subspace} : span Γ X ≤ S ↔ X ⊆ (S : Set P) :=
  ⟨Set.Subset.trans (subset_span X), fun h _ hx ↦ mem_span_iff.mp hx S S.isSubspace h⟩

/-- Galois insertion between `Set P` and `Γ.Subspace` given by `Subspace.span Γ`. -/
def gi (Γ : PointLineGeometry P) : GaloisInsertion (span Γ) (SetLike.coe : Γ.Subspace → Set P) where
  choice X hX := ⟨X, Set.Subset.antisymm hX (subset_span X) ▸ (span Γ X).isSubspace⟩
  gc _ _ := span_le_iff
  le_l_u _ := subset_span _
  choice_eq X hX := SetLike.coe_injective (Set.Subset.antisymm hX (subset_span X)).symm

instance instCompleteLattice : CompleteLattice Γ.Subspace := (gi Γ).liftCompleteLattice

@[simp, grind =] theorem coe_top : ((⊤ : Γ.Subspace) : Set P) = Set.univ := rfl

@[simp, grind =]
theorem coe_bot : ((⊥ : Γ.Subspace) : Set P) = ∅ := by
  have hbot : (⊥ : Γ.Subspace) = span Γ (∅ : Set P) := ((gi Γ).gc.l_bot).symm
  rw [hbot]
  exact Set.Subset.antisymm
    (fun _ hx ↦ mem_span_iff.mp hx ∅ Γ.isSubspace_empty (Set.empty_subset _)) (Set.empty_subset _)

@[simp, grind =]
theorem coe_inf (S T : Γ.Subspace) : ((S ⊓ T : Γ.Subspace) : Set P) = (S : Set P) ∩ T := rfl

@[simp, grind =]
theorem coe_sInf (𝒜 : Set Γ.Subspace) :
    ((sInf 𝒜 : Γ.Subspace) : Set P) = ⋂ S ∈ 𝒜, (S : Set P) := by
  let I : Γ.Subspace := ⟨⋂ S ∈ 𝒜, (S : Set P),
    Γ.isSubspace_iInter fun S ↦ Γ.isSubspace_iInter fun _ ↦ S.isSubspace⟩
  have hI : I = sInf 𝒜 :=
    le_antisymm (le_sInf fun S hS _ hx ↦ Set.mem_iInter₂.mp hx S hS)
      (fun _ hx ↦ Set.mem_iInter₂.mpr fun S hS ↦ sInf_le hS hx)
  exact congrArg SetLike.coe hI.symm

@[simp] theorem mem_top (x : P) : x ∈ (⊤ : Γ.Subspace) := trivial

@[simp]
theorem notMem_bot (x : P) : x ∉ (⊥ : Γ.Subspace) := by
  rw [← SetLike.mem_coe, coe_bot]; exact Set.notMem_empty x

@[simp, grind =]
theorem mem_inf_iff {S T : Γ.Subspace} {x : P} : x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

@[simp] theorem span_coe (S : Γ.Subspace) : span Γ (S : Set P) = S := (gi Γ).l_u_eq S
@[simp] theorem span_empty : span Γ (∅ : Set P) = ⊥ := (gi Γ).gc.l_bot

@[simp]
theorem span_univ : span Γ (Set.univ : Set P) = ⊤ :=
  SetLike.coe_injective (Set.eq_univ_of_univ_subset (subset_span Set.univ))

@[gcongr, mono]
theorem span_mono {X Y : Set P} (hXY : X ⊆ Y) : span Γ X ≤ span Γ Y := (gi Γ).gc.monotone_l hXY

theorem span_union (X Y : Set P) : span Γ (X ∪ Y) = span Γ X ⊔ span Γ Y := (gi Γ).gc.l_sup

theorem span_eq_of_isSubspace {S : Set P} (hS : Γ.IsSubspace S) : (span Γ S : Set P) = S :=
  Set.Subset.antisymm (span_le_iff (S := ⟨S, hS⟩).mpr Set.Subset.rfl) (subset_span S)

theorem span_eq_top_iff {X : Set P} :
    span Γ X = ⊤ ↔ ∀ S : Set P, Γ.IsSubspace S → X ⊆ S → S = Set.univ := by
  rw [← SetLike.coe_set_eq, coe_top, Set.eq_univ_iff_forall]
  refine ⟨fun h S hS hXS ↦ Set.eq_univ_iff_forall.mpr fun x ↦ mem_span_iff.mp (h x) S hS hXS,
    fun h x ↦ mem_span_iff.mpr fun S hS hXS ↦ ?_⟩
  rw [h S hS hXS]; trivial

end Subspace

/-- Maximal proper subspace of a point-line geometry `Γ`. -/
def IsMaximalSubspace (S : Set P) : Prop :=
  Γ.IsSubspace S ∧ S ≠ Set.univ ∧ ∀ T : Set P, Γ.IsSubspace T → S ⊂ T → T = Set.univ

/-- Definitional unfolding of `IsMaximalSubspace`. -/
theorem isMaximalSubspace_def (S : Set P) :
    Γ.IsMaximalSubspace S ↔
      Γ.IsSubspace S ∧ S ≠ Set.univ ∧ ∀ T : Set P, Γ.IsSubspace T → S ⊂ T → T = Set.univ :=
  Iff.rfl

@[simp, grind =]
theorem isMaximalSubspace_iff {S : Set P} :
    Γ.IsMaximalSubspace S ↔
      Γ.IsSubspace S ∧ S ≠ Set.univ ∧ ∀ T : Set P, Γ.IsSubspace T → S ⊂ T → T = Set.univ :=
  Iff.rfl

/-- A bundled subspace `S : Γ.Subspace` is a coatom iff its carrier is a maximal subspace of `Γ`. -/
theorem isCoatom_subspace_iff {S : Γ.Subspace} :
    IsCoatom S ↔ Γ.IsMaximalSubspace (S : Set P) := by
  rw [IsCoatom, isMaximalSubspace_def]
  have hne_iff : S ≠ ⊤ ↔ (S : Set P) ≠ Set.univ := by
    rw [ne_eq, ← SetLike.coe_set_eq, Subspace.coe_top]
  rw [hne_iff]
  refine ⟨fun ⟨hne, hmax⟩ ↦
      ⟨S.isSubspace, hne, fun T hT hST ↦ congrArg SetLike.coe (hmax ⟨T, hT⟩ hST)⟩,
    fun ⟨_, hne, hmax⟩ ↦ ⟨hne, fun T hST ↦ SetLike.coe_injective (hmax T T.isSubspace hST)⟩⟩

/-- If `S` is a maximal subspace of `Γ` and `x ∉ S`, then `insert x S` generates `Γ`. -/
theorem IsMaximalSubspace.span_insert_eq_top {Γ : PointLineGeometry P} {S : Set P}
    (hS : Γ.IsMaximalSubspace S) {x : P} (hx : x ∉ S) :
    Subspace.span Γ (insert x S) = ⊤ :=
  Subspace.span_eq_top_iff.mpr fun T hT hins ↦
    hS.2.2 T hT ⟨Set.Subset.trans (Set.subset_insert x S) hins,
      fun hTS ↦ hx (hTS (hins (Set.mem_insert x S)))⟩

/-- A proper subspace `H` of `Γ` is a geometric hyperplane if every line of `Γ` meets `H`
nontrivially. -/
def IsGeometricHyperplane (H : Set P) : Prop :=
  Γ.IsSubspace H ∧ H ≠ Set.univ ∧ ∀ ℓ ∈ Γ.lines, (ℓ ∩ H).Nonempty

/-- Definitional unfolding of `IsGeometricHyperplane`. -/
theorem isGeometricHyperplane_def (H : Set P) :
    Γ.IsGeometricHyperplane H ↔
      Γ.IsSubspace H ∧ H ≠ Set.univ ∧ ∀ ℓ ∈ Γ.lines, (ℓ ∩ H).Nonempty := Iff.rfl

@[simp, grind =]
theorem isGeometricHyperplane_iff {H : Set P} :
    Γ.IsGeometricHyperplane H ↔
      Γ.IsSubspace H ∧ H ≠ Set.univ ∧ ∀ ℓ ∈ Γ.lines, (ℓ ∩ H).Nonempty := Iff.rfl

/-- `H` is a geometric hyperplane iff `H ≠ Set.univ` and every line is either contained in `H` or
meets `H` in a unique point. -/
theorem isGeometricHyperplane_iff_forall_subset_or_existsUnique {H : Set P} :
    Γ.IsGeometricHyperplane H ↔
      H ≠ Set.univ ∧ ∀ ℓ ∈ Γ.lines, ℓ ⊆ H ∨ ∃! x, x ∈ ℓ ∩ H := by
  refine ⟨fun ⟨hsub, hne, hinter⟩ ↦ ⟨hne, fun ℓ hℓ ↦ ?_⟩, fun ⟨hne, hℓH⟩ ↦ ⟨?_, hne, ?_⟩⟩
  · by_cases hsubℓ : ℓ ⊆ H
    · exact Or.inl hsubℓ
    · obtain ⟨x, hx⟩ := hinter ℓ hℓ
      refine Or.inr ⟨x, hx, fun y hy ↦ by_contra fun hyx ↦ ?_⟩
      exact hsubℓ (hsub ℓ hℓ ⟨x, hx, y, hy, Ne.symm hyx⟩)
  · rintro ℓ hℓ ⟨x, hx, y, hy, hxy⟩
    rcases hℓH ℓ hℓ with hsub | ⟨_, _, huniq⟩
    · exact hsub
    · exact False.elim (hxy ((huniq x hx).trans (huniq y hy).symm))
  · intro ℓ hℓ
    rcases hℓH ℓ hℓ with hsub | ⟨x, hx, _⟩
    · obtain ⟨x, hxℓ, _⟩ := Γ.two_le_line ℓ hℓ; exact ⟨x, hxℓ, hsub hxℓ⟩
    · exact ⟨x, hx⟩

/-- **Shult's maximality criterion**: a geometric hyperplane `H` whose complement `Hᶜ` is connected
under the induced collinearity relation is a maximal subspace of `Γ`. -/
theorem isMaximalSubspace_of_isGeometricHyperplane_of_compl_connected {H : Set P}
    (hH : Γ.IsGeometricHyperplane H)
    (hConn : ∀ x ∈ Hᶜ, ∀ y ∈ Hᶜ,
      Relation.ReflTransGen (fun a b ↦ a ∈ Hᶜ ∧ b ∈ Hᶜ ∧ Γ.collinearGraph.Adj a b) x y) :
    Γ.IsMaximalSubspace H := by
  refine ⟨hH.1, hH.2.1, fun T hT hHT ↦ ?_⟩
  obtain ⟨x₀, hx₀T, hx₀H⟩ := Set.exists_of_ssubset hHT
  rw [Set.eq_univ_iff_forall]; intro y
  by_cases hyH : y ∈ H
  · exact hHT.1 hyH
  · have hwalk := hConn x₀ hx₀H y hyH; clear hyH
    induction hwalk with
    | refl => exact hx₀T
    | @tail u v _ huv ih =>
      rcases huv with ⟨huH, _, _, ℓ, hℓ, huℓ, hvℓ⟩
      obtain ⟨z, hzℓ, hzH⟩ := hH.2.2 ℓ hℓ
      exact hT.line_subset hℓ hzℓ (hHT.1 hzH) huℓ ih (fun hEq ↦ huH (hEq ▸ hzH)) hvℓ

/-! ### Induced point-line geometry on a connected subspace -/

theorem reflTransGen_subset_lines_of_isSubspace {S : Set P} (hS : Γ.IsSubspace S) {x y : S}
    (hwalk : Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y) :
    Relation.ReflTransGen
      (fun a b : S ↦ a ≠ b ∧ ∃ ℓ ∈ Γ.lines, ℓ ⊆ S ∧ a.1 ∈ ℓ ∧ b.1 ∈ ℓ) x y := by
  induction hwalk with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ huv ih =>
    rcases huv with ⟨hne, ℓ, hℓ, huℓ, hvℓ⟩
    exact ih.tail ⟨Subtype.coe_ne_coe.mp hne, ℓ, hℓ,
      hS.line_subset hℓ huℓ u.2 hvℓ v.2 hne, huℓ, hvℓ⟩

/-- Induced point-line geometry on a nonempty subspace `S` of `Γ` whose induced collinearity graph
is connected. -/
def subspaceGeometry (S : Set P) (hSub : Γ.IsSubspace S) (hNe : S.Nonempty)
    (hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y) :
    PointLineGeometry S where
  lines := {L : Set S | ∃ ℓ ∈ Γ.lines, ℓ ⊆ S ∧ L = Subtype.val ⁻¹' ℓ}
  nonempty_points := hNe.to_subtype
  two_le_line := by
    rintro L ⟨ℓ, hℓ, hℓS, rfl⟩
    obtain ⟨x, hxℓ, y, hyℓ, hxy⟩ := Γ.two_le_line ℓ hℓ
    exact ⟨⟨x, hℓS hxℓ⟩, hxℓ, ⟨y, hℓS hyℓ⟩, hyℓ, fun hEq ↦ hxy (congrArg Subtype.val hEq)⟩
  connected x y := by
    induction Γ.reflTransGen_subset_lines_of_isSubspace hSub (hConn x y) with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      rcases huv with ⟨hne, ℓ, hℓ, hℓS, huℓ, hvℓ⟩
      exact ih.tail ⟨hne, Subtype.val ⁻¹' ℓ, ⟨ℓ, hℓ, hℓS, rfl⟩, huℓ, hvℓ⟩

@[simp, grind =]
theorem mem_subspaceGeometry_lines_iff {S : Set P} {hSub : Γ.IsSubspace S} {hNe : S.Nonempty}
    {hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y}
    {L : Set S} :
    L ∈ (Γ.subspaceGeometry S hSub hNe hConn).lines ↔
      ∃ ℓ ∈ Γ.lines, ℓ ⊆ S ∧ L = Subtype.val ⁻¹' ℓ := Iff.rfl

@[grind =]
theorem subspaceGeometry_collinearGraph_adj {S : Set P} {hSub : Γ.IsSubspace S} {hNe : S.Nonempty}
    {hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y}
    {x y : S} :
    (Γ.subspaceGeometry S hSub hNe hConn).collinearGraph.Adj x y ↔
      Γ.collinearGraph.Adj x.1 y.1 := by
  simp only [collinearGraph_adj, mem_subspaceGeometry_lines_iff]
  refine ⟨fun ⟨hne, _, ⟨ℓ, hℓ, _, rfl⟩, hx, hy⟩ ↦ ⟨Subtype.coe_ne_coe.mpr hne, ℓ, hℓ, hx, hy⟩,
    fun ⟨hne, ℓ, hℓ, hx, hy⟩ ↦ ⟨Subtype.coe_ne_coe.mp hne, Subtype.val ⁻¹' ℓ,
      ⟨ℓ, hℓ, hSub.line_subset hℓ hx x.2 hy y.2 hne, rfl⟩, hx, hy⟩⟩

/-- Subspaces of `Γ.subspaceGeometry S ...` correspond via `Subtype.val '' ·` to subspaces of `Γ`
contained in `S`. -/
theorem isSubspace_subspaceGeometry_iff {S : Set P} {hSub : Γ.IsSubspace S} {hNe : S.Nonempty}
    {hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y}
    {K : Set S} :
    (Γ.subspaceGeometry S hSub hNe hConn).IsSubspace K ↔ Γ.IsSubspace (Subtype.val '' K) := by
  refine ⟨?_, ?_⟩
  · rintro hK ℓ hℓ ⟨x, ⟨hxℓ, ⟨x', hx'K, rfl⟩⟩, y, ⟨hyℓ, ⟨y', hy'K, rfl⟩⟩, hxy⟩
    have hℓS : ℓ ⊆ S := hSub.line_subset hℓ hxℓ x'.2 hyℓ y'.2 hxy
    have hpre : Subtype.val ⁻¹' ℓ ⊆ K :=
      hK (Subtype.val ⁻¹' ℓ) ⟨ℓ, hℓ, hℓS, rfl⟩
        ⟨x', ⟨hxℓ, hx'K⟩, y', ⟨hyℓ, hy'K⟩, fun hEq ↦ hxy (congrArg Subtype.val hEq)⟩
    exact fun z hzℓ ↦ ⟨⟨z, hℓS hzℓ⟩, hpre hzℓ, rfl⟩
  · rintro hK L ⟨ℓ, hℓ, hℓS, rfl⟩ ⟨x, ⟨hxℓ, hxK⟩, y, ⟨hyℓ, hyK⟩, hxy⟩ z hzℓ
    rcases hK.line_subset hℓ hxℓ ⟨x, hxK, rfl⟩ hyℓ ⟨y, hyK, rfl⟩
        (Subtype.coe_ne_coe.mpr hxy) hzℓ with ⟨z', hz'K, hz'eq⟩
    exact Subtype.ext hz'eq ▸ hz'K

/-- For `K ⊆ S`, `Subtype.val ⁻¹' K` is a subspace of `Γ.subspaceGeometry S ...` iff `K` is a
subspace of `Γ`. -/
theorem isSubspace_preimage_subspaceGeometry_iff {S : Set P} {hSub : Γ.IsSubspace S}
    {hNe : S.Nonempty}
    {hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y}
    {K : Set P} (hKS : K ⊆ S) :
    (Γ.subspaceGeometry S hSub hNe hConn).IsSubspace (Subtype.val ⁻¹' K) ↔ Γ.IsSubspace K := by
  rw [Γ.isSubspace_subspaceGeometry_iff, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hKS]

/-- For `K ⊆ S`, `Subtype.val ⁻¹' K` is a maximal subspace of `Γ.subspaceGeometry S ...` iff `K` is
a proper subspace of `S` maximal among subspaces of `Γ` strictly contained in `S`. -/
theorem isMaximalSubspace_preimage_subspaceGeometry_iff {S : Set P} {hSub : Γ.IsSubspace S}
    {hNe : S.Nonempty}
    {hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y}
    {K : Set P} (hKS : K ⊆ S) :
    (Γ.subspaceGeometry S hSub hNe hConn).IsMaximalSubspace (Subtype.val ⁻¹' K) ↔
      Γ.IsSubspace K ∧ K ≠ S ∧ ∀ T : Set P, Γ.IsSubspace T → T ⊆ S → K ⊂ T → T = S := by
  have hne_iff : (Subtype.val : S → P) ⁻¹' K ≠ Set.univ ↔ K ≠ S := by
    rw [ne_eq, ne_eq, Set.eq_univ_iff_forall]
    exact not_congr ⟨fun h ↦ Set.Subset.antisymm hKS fun x hxS ↦ h ⟨x, hxS⟩,
      fun h ⟨x, hxS⟩ ↦ h ▸ hxS⟩
  rw [isMaximalSubspace_def, Γ.isSubspace_preimage_subspaceGeometry_iff hKS, hne_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hmax T hT hTS hKT ↦ ?_,
    fun hmax T' hT' hKT' ↦ ?_⟩
  · have hssub : (Subtype.val : S → P) ⁻¹' K ⊂ Subtype.val ⁻¹' T :=
      ⟨Set.preimage_mono hKT.1, fun hsub ↦ hKT.2 fun x hxT ↦
        hsub (show (⟨x, hTS hxT⟩ : S) ∈ Subtype.val ⁻¹' T from hxT)⟩
    have huniv := hmax (Subtype.val ⁻¹' T)
      ((Γ.isSubspace_preimage_subspaceGeometry_iff hTS).mpr hT) hssub
    exact Set.Subset.antisymm hTS fun x hxS ↦ Set.eq_univ_iff_forall.mp huniv ⟨x, hxS⟩
  · have hTimg : Γ.IsSubspace (Subtype.val '' T') :=
      (Γ.isSubspace_subspaceGeometry_iff (hSub := hSub)).mp hT'
    have hTS : Subtype.val '' T' ⊆ S := by rintro _ ⟨z, _, rfl⟩; exact z.2
    have hKTimg : K ⊂ Subtype.val '' T' :=
      ⟨fun x hxK ↦ ⟨⟨x, hKS hxK⟩, hKT'.1 hxK, rfl⟩,
        fun hsub ↦ hKT'.2 fun z hzT' ↦ hsub ⟨z, hzT', rfl⟩⟩
    have hEq := hmax (Subtype.val '' T') hTimg hTS hKTimg
    rw [Set.eq_univ_iff_forall]; intro z
    have hz : (z : P) ∈ Subtype.val '' T' := by rw [hEq]; exact z.2
    rcases hz with ⟨z', hz'T', hz'eq⟩
    exact Subtype.ext hz'eq ▸ hz'T'

/-- If `S` is a subspace of `Γ` and `H` is a geometric hyperplane of `Γ` not containing `S`, then
`S ∩ H` (pulled back to `S`) is a geometric hyperplane of `Γ.subspaceGeometry S ...`. -/
theorem isGeometricHyperplane_inter_subspaceGeometry {S : Set P} {hSub : Γ.IsSubspace S}
    {hNe : S.Nonempty}
    {hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y}
    {H : Set P} (hH : Γ.IsGeometricHyperplane H) (hnot : ¬ S ⊆ H) :
    (Γ.subspaceGeometry S hSub hNe hConn).IsGeometricHyperplane (Subtype.val ⁻¹' (S ∩ H)) := by
  refine ⟨(Γ.isSubspace_preimage_subspaceGeometry_iff Set.inter_subset_left).mpr
      (hSub.inter hH.1), fun huniv ↦ hnot fun x hxS ↦ (Set.eq_univ_iff_forall.mp huniv ⟨x, hxS⟩).2,
      ?_⟩
  rintro L ⟨ℓ, hℓ, hℓS, rfl⟩
  obtain ⟨x, hxℓ, hxH⟩ := hH.2.2 ℓ hℓ
  exact ⟨⟨x, hℓS hxℓ⟩, hxℓ, hℓS hxℓ, hxH⟩

/-! ### Generating rank -/

/-- The generating rank `grk(Γ)` of a point-line geometry `Γ` in `ℕ∞`. -/
noncomputable def generatingRank : ℕ∞ :=
  ⨅ (X : Set P) (_ : Subspace.span Γ X = ⊤), X.encard

/-- Definitional unfolding of `generatingRank`. -/
theorem generatingRank_def :
    Γ.generatingRank = ⨅ (X : Set P) (_ : Subspace.span Γ X = ⊤), X.encard := rfl

theorem generatingRank_le_of_span_eq_top {X : Set P} (hX : Subspace.span Γ X = ⊤) :
    Γ.generatingRank ≤ X.encard := iInf₂_le X hX

theorem generatingRank_le_encard_univ : Γ.generatingRank ≤ (Set.univ : Set P).encard :=
  Γ.generatingRank_le_of_span_eq_top Subspace.span_univ

theorem exists_span_eq_top_and_encard_eq_generatingRank :
    ∃ X : Set P, Subspace.span Γ X = ⊤ ∧ X.encard = Γ.generatingRank := by
  have : Nonempty {X : Set P // Subspace.span Γ X = ⊤} := ⟨⟨Set.univ, Subspace.span_univ⟩⟩
  have hEq : Γ.generatingRank = ⨅ X : {X : Set P // Subspace.span Γ X = ⊤}, X.1.encard := by
    rw [generatingRank_def, iInf_subtype]
  obtain ⟨⟨X, hX⟩, hmin⟩ := ENat.exists_eq_iInf (fun X : {X : Set P // Subspace.span Γ X = ⊤} ↦
    X.1.encard)
  exact ⟨X, hX, hmin.trans hEq.symm⟩

theorem one_le_generatingRank : 1 ≤ Γ.generatingRank := by
  obtain ⟨X, hX, hcard⟩ := Γ.exists_span_eq_top_and_encard_eq_generatingRank
  rw [← hcard]
  refine Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero.mpr (by_contra fun hXe ↦ ?_))
  rw [Set.not_nonempty_iff_eq_empty.mp hXe, Subspace.span_empty] at hX
  obtain ⟨p⟩ := Γ.nonempty_points
  exact Subspace.notMem_bot p (hX.symm ▸ Subspace.mem_top p)

end PointLineGeometry

/-! ### Desarguesian projective lines, projective hyperplanes, and projective embeddings -/

/-- A subset `L ⊆ ℙ D W` is a projective line if `L = Projectivization.joinLine p q` for `p ≠ q`. -/
def IsProjLine (D : Type v) [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (L : Set (ℙ D W)) : Prop :=
  ∃ p q : ℙ D W, p ≠ q ∧ L = (Projectivization.joinLine p q : Set (ℙ D W))

section ProjectiveLinesAndHyperplanes

variable {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]

theorem isProjLine_def (L : Set (ℙ D W)) :
    IsProjLine D L ↔
      ∃ p q : ℙ D W, p ≠ q ∧ L = (Projectivization.joinLine p q : Set (ℙ D W)) := Iff.rfl

theorem isProjLine_iff_exists_submodule_finrank_eq_two {L : Set (ℙ D W)} :
    IsProjLine D L ↔
      ∃ U : Submodule D W, Module.Finite D U ∧ Module.finrank D U = 2 ∧
        L = (U.projectivization : Set (ℙ D W)) := by
  refine ⟨fun ⟨p, q, hpq, hL⟩ ↦ ⟨(Projectivization.joinLine p q).submodule, inferInstance,
      Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpq,
      by rw [hL, Projectivization.Subspace.submodule.symm_apply_apply]⟩,
    fun ⟨U, hfin, hU2, hL⟩ ↦ ?_⟩
  have : Module.Finite D U := hfin
  let b : Module.Basis (Fin 2) D U := Module.finBasisOfFinrankEq D U hU2
  have hb0 : (b 0 : W) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
  have hb1 : (b 1 : W) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
  let p : ℙ D W := Projectivization.mk D (b 0 : W) hb0
  let q : ℙ D W := Projectivization.mk D (b 1 : W) hb1
  have hpq : p ≠ q := by
    intro hEq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D _ _ hb0 hb1).mp hEq
    have hcU : c • b 1 = b 0 := Subtype.ext hc
    have hrepr := congrArg (fun x ↦ b.repr x 0) hcU
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same] at hrepr
    rw [Finsupp.single_eq_of_ne (by decide), mul_zero] at hrepr
    exact one_ne_zero hrepr.symm
  have hle : (Projectivization.joinLine p q).submodule ≤ U :=
    Projectivization.Subspace.submodule.le_symm_apply.mp (Projectivization.joinLine_le_iff.mpr
      ⟨(Submodule.mk_mem_projectivization_iff U hb0).mpr (b 0).2,
       (Submodule.mk_mem_projectivization_iff U hb1).mpr (b 1).2⟩)
  have hEqSub : (Projectivization.joinLine p q).submodule = U :=
    Submodule.eq_of_le_of_finrank_eq hle
      ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpq).trans hU2.symm)
  exact ⟨p, q, hpq, by rw [hL, ← hEqSub, Projectivization.Subspace.submodule.symm_apply_apply]⟩

theorem isProjLine_iff_exists_subspace_finrank_eq_two {L : Set (ℙ D W)} :
    IsProjLine D L ↔
      ∃ S : Projectivization.Subspace D W,
        Module.Finite D S.submodule ∧ Module.finrank D S.submodule = 2 ∧
          L = (S : Set (ℙ D W)) := by
  rw [isProjLine_iff_exists_submodule_finrank_eq_two]
  refine ⟨fun ⟨U, hfin, h2, hL⟩ ↦ ⟨U.projectivization,
      by rwa [Projectivization.Subspace.submodule.apply_symm_apply],
      by rwa [Projectivization.Subspace.submodule.apply_symm_apply], hL⟩,
    fun ⟨S, hfin, h2, hL⟩ ↦ ⟨S.submodule, hfin, h2,
      by rw [hL, Projectivization.Subspace.submodule.symm_apply_apply]⟩⟩

theorem span_eq_of_isProjLine {L : Set (ℙ D W)} (hL : IsProjLine D L) :
    ((Projectivization.Subspace.span L : Projectivization.Subspace D W) : Set (ℙ D W)) = L := by
  rcases hL with ⟨_, _, _, rfl⟩; rw [Projectivization.Subspace.span_coe]

/-- A projective subspace `H` of `ℙ D W` is a projective hyperplane if it is a coatom in
`Projectivization.Subspace D W`. -/
def IsProjHyperplane (H : Projectivization.Subspace D W) : Prop := IsCoatom H

theorem isProjHyperplane_def (H : Projectivization.Subspace D W) :
    IsProjHyperplane H ↔ IsCoatom H := Iff.rfl

@[simp, grind =]
theorem isProjHyperplane_iff_isCoatom_submodule {H : Projectivization.Subspace D W} :
    IsProjHyperplane H ↔ IsCoatom H.submodule :=
  (OrderIso.isCoatom_iff Projectivization.Subspace.submodule H).symm

theorem isCoatom_submodule_iff_finrank_quotient_eq_one {M : Submodule D W} :
    IsCoatom M ↔ Module.finrank D (W ⧸ M) = 1 := by
  refine ⟨fun hM ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨v, hv⟩ : ∃ v : W, v ∉ M := by
      by_contra! hall; exact hM.1 (eq_top_iff.mpr fun x _ ↦ hall x)
    have hq0 : Submodule.Quotient.mk (p := M) v ≠ 0 := (Submodule.Quotient.mk_eq_zero M).not.mpr hv
    have hspan : (D ∙ Submodule.Quotient.mk (p := M) v) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨w⟩ _
      have hsup : M ⊔ (D ∙ v) = ⊤ :=
        hM.2 _ (lt_of_le_of_ne le_sup_left fun hEq ↦
          hv (hEq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
      obtain ⟨m, hm, u, hu, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : w ∈ _)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      exact Submodule.mem_span_singleton.mpr ⟨c, by
        change c • M.mkQ v = M.mkQ (m + c • v)
        have hm0 : M.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hm
        rw [map_add, map_smul, hm0, zero_add]⟩
    rw [← finrank_top, ← hspan, finrank_span_singleton hq0]
  · refine ⟨fun htop ↦ ?_, fun N hMN ↦ ?_⟩
    · subst htop
      have h0 : Module.finrank D (W ⧸ (⊤ : Submodule D W)) = 0 :=
        Module.finrank_zero_of_subsingleton
      omega
    · have : FiniteDimensional D (W ⧸ M) := Module.finite_of_finrank_eq_succ h1
      obtain ⟨v, hvN, hvM⟩ := IsConcreteLE.exists_of_lt hMN
      have hq0 : M.mkQ v ≠ 0 := (Submodule.Quotient.mk_eq_zero M).not.mpr hvM
      have hle : (D ∙ M.mkQ v) ≤ N.map M.mkQ :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨v, hvN, rfl⟩
      have h1le : 1 ≤ Module.finrank D (N.map M.mkQ) := by
        rw [← finrank_span_singleton (K := D) hq0]
        exact Submodule.finrank_mono hle
      have hmap_top : N.map M.mkQ = ⊤ :=
        Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (h1 ▸ h1le))
      rw [eq_top_iff]; intro w _
      obtain ⟨n, hnN, hnw⟩ := Submodule.mem_map.mp (hmap_top.symm ▸ Submodule.mem_top : M.mkQ w ∈ _)
      simpa using N.add_mem (hMN.le ((Submodule.Quotient.eq M).mp hnw.symm)) hnN

theorem isProjHyperplane_iff_finrank_quotient_eq_one {H : Projectivization.Subspace D W} :
    IsProjHyperplane H ↔ Module.finrank D (W ⧸ H.submodule) = 1 :=
  isProjHyperplane_iff_isCoatom_submodule.trans isCoatom_submodule_iff_finrank_quotient_eq_one

theorem IsProjHyperplane.ne_top {H : Projectivization.Subspace D W} (hH : IsProjHyperplane H) :
    H ≠ ⊤ := hH.1

theorem IsProjHyperplane.eq_top_of_lt {H M : Projectivization.Subspace D W}
    (hH : IsProjHyperplane H) (hHM : H < M) : M = ⊤ := hH.2 M hHM

theorem IsProjHyperplane.inter_joinLine_nonempty {H : Projectivization.Subspace D W}
    (hH : IsProjHyperplane H) {p q : ℙ D W} (hpq : p ≠ q) :
    ((H : Set (ℙ D W)) ∩ Projectivization.joinLine p q).Nonempty := by
  have hinter :=
    Projectivization.Subspace.nonempty_inter_projectivization_of_finrank_quotient_eq_one
      (isProjHyperplane_iff_finrank_quotient_eq_one.mp hH)
      (Projectivization.mem_joinLine_left p q) (Projectivization.mem_joinLine_right p q) hpq
  rwa [Projectivization.Subspace.submodule.symm_apply_apply] at hinter

theorem IsProjHyperplane.sup_span_singleton_eq_top {H : Projectivization.Subspace D W}
    (hH : IsProjHyperplane H) {p : ℙ D W} (hp : p ∉ H) :
    H ⊔ Projectivization.Subspace.span {p} = ⊤ := by
  refine hH.2 _ (lt_of_le_of_ne le_sup_left fun hEq ↦ hp ?_)
  have hpS : p ∈ H ⊔ Projectivization.Subspace.span {p} :=
    (@le_sup_right (Projectivization.Subspace D W) _ H _)
      (Projectivization.Subspace.subset_span {p} rfl)
  rwa [← hEq] at hpS

end ProjectiveLinesAndHyperplanes

/-! ### Projective embeddings and vector/projective dimension -/

/-- A projective embedding `ε : Γ → ℙ D W` of a connected point-line geometry `Γ` into `ℙ D W`. -/
structure ProjEmbedding {P : Type u} (Γ : PointLineGeometry P) (D : Type v) [DivisionRing D]
    (W : Type w) [AddCommGroup W] [Module D W] where
  /-- Point map `P → ℙ D W`. -/
  toFun : P → ℙ D W
  /-- The point map is injective. -/
  injective : Function.Injective toFun
  /-- The image of `P` spans `ℙ D W`. -/
  span_range : Projectivization.Subspace.span (Set.range toFun) = ⊤
  /-- Every line of `Γ` maps onto a projective line of `ℙ D W`. -/
  map_line : ∀ ℓ ∈ Γ.lines, IsProjLine D (toFun '' ℓ)

namespace ProjEmbedding

variable {P : Type u} {Γ : PointLineGeometry P}
variable {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]

instance instFunLike : CoeFun (ProjEmbedding Γ D W) (fun _ ↦ P → ℙ D W) := ⟨toFun⟩

@[ext]
theorem ext {ε₁ ε₂ : ProjEmbedding Γ D W} (h : ∀ p, ε₁ p = ε₂ p) : ε₁ = ε₂ := by
  cases ε₁; cases ε₂; simp only [mk.injEq]; ext p; exact h p

@[simp]
theorem coe_mk (f : P → ℙ D W) (hinj hspan hline) :
    ((⟨f, hinj, hspan, hline⟩ : ProjEmbedding Γ D W) : P → ℙ D W) = f := rfl

theorem nonempty_proj (ε : ProjEmbedding Γ D W) : Nonempty (ℙ D W) := Γ.nonempty_points.map ε

theorem nontrivial_module (ε : ProjEmbedding Γ D W) : Nontrivial W := by
  obtain ⟨q⟩ := ε.nonempty_proj; exact ⟨⟨q.rep, 0, q.rep_ne_zero⟩⟩

theorem image_line_eq_joinLine (ε : ProjEmbedding Γ D W) {ℓ : Set P} (hℓ : ℓ ∈ Γ.lines)
    {p q : P} (hp : p ∈ ℓ) (hq : q ∈ ℓ) (hpq : p ≠ q) :
    ε '' ℓ = (Projectivization.joinLine (ε p) (ε q) : Set (ℙ D W)) := by
  obtain ⟨r, s, hrs, hEq⟩ := ε.map_line ℓ hℓ
  have hpL : ε p ∈ Projectivization.joinLine r s := SetLike.mem_coe.mp (hEq ▸ ⟨p, hp, rfl⟩)
  have hqL : ε q ∈ Projectivization.joinLine r s := SetLike.mem_coe.mp (hEq ▸ ⟨q, hq, rfl⟩)
  have hle : Projectivization.joinLine (ε p) (ε q) ≤ Projectivization.joinLine r s :=
    Projectivization.joinLine_le_iff.mpr ⟨hpL, hqL⟩
  have hsubEq : (Projectivization.joinLine (ε p) (ε q)).submodule =
      (Projectivization.joinLine r s).submodule :=
    Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle)
      ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr (ε.injective.ne hpq)).trans
        (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hrs).symm)
  rw [hEq, Projectivization.Subspace.submodule.injective hsubEq]

theorem span_rep_range_eq_top (ε : ProjEmbedding Γ D W) :
    Submodule.span D (Set.range fun p : P ↦ (ε p).rep) = ⊤ := by
  have htop : (Projectivization.Subspace.span (Set.range ε)).submodule = ⊤ := by
    rw [ε.span_range, Projectivization.Subspace.submodule.map_top]
  rwa [Projectivization.Subspace.submodule_span_eq_span_rep, ← Set.range_comp] at htop

/-- Vector rank `dim(ε) + 1` of an embedding `ε : ProjEmbedding Γ D W` in `ℕ∞`. -/
noncomputable def vectorRank (_ε : ProjEmbedding Γ D W) : ℕ∞ := (Module.rank D W).toENat

theorem vectorRank_def (ε : ProjEmbedding Γ D W) : ε.vectorRank = (Module.rank D W).toENat := rfl

/-- Projective dimension `finrank D W - 1` of a finite-dimensional projective embedding. -/
noncomputable def projDim (_ε : ProjEmbedding Γ D W) : ℕ := Module.finrank D W - 1

theorem projDim_def (ε : ProjEmbedding Γ D W) : ε.projDim = Module.finrank D W - 1 := rfl

theorem vectorRank_eq_finrank (ε : ProjEmbedding Γ D W) [Module.Finite D W] :
    ε.vectorRank = (Module.finrank D W : ℕ∞) := by
  rw [vectorRank_def, ← Module.finrank_eq_rank D W, Cardinal.toENat_nat]

theorem projDim_add_one_eq_finrank (ε : ProjEmbedding Γ D W) [Module.Finite D W] :
    ε.projDim + 1 = Module.finrank D W := by
  have : Nontrivial W := ε.nontrivial_module
  have hpos : 0 < Module.finrank D W := Module.finrank_pos
  rw [projDim_def]; omega

theorem coe_projDim_add_one_eq_vectorRank (ε : ProjEmbedding Γ D W) [Module.Finite D W] :
    (ε.projDim : ℕ∞) + 1 = ε.vectorRank := by
  rw [ε.vectorRank_eq_finrank, ← ε.projDim_add_one_eq_finrank, Nat.cast_add, Nat.cast_one]

theorem isSubspace_preimage (ε : ProjEmbedding Γ D W) (S : Projectivization.Subspace D W) :
    Γ.IsSubspace (ε ⁻¹' (S : Set (ℙ D W))) := by
  rw [PointLineGeometry.isSubspace_def]
  rintro ℓ hℓ ⟨x, ⟨hxℓ, hxS⟩, y, ⟨hyℓ, hyS⟩, hxy⟩ z hzℓ
  have hzJ : ε z ∈ Projectivization.joinLine (ε x) (ε y) :=
    SetLike.mem_coe.mp (ε.image_line_eq_joinLine hℓ hxℓ hyℓ hxy ▸ ⟨z, hzℓ, rfl⟩)
  exact (Projectivization.joinLine_le_iff.mpr ⟨hxS, hyS⟩) hzJ

theorem image_span_subset_proj_span (ε : ProjEmbedding Γ D W) (X : Set P) :
    ε '' (PointLineGeometry.Subspace.span Γ X : Set P) ⊆
      (Projectivization.Subspace.span (ε '' X) : Set (ℙ D W)) := by
  rintro _ ⟨p, hp, rfl⟩
  exact PointLineGeometry.Subspace.mem_span_iff.mp hp _ (ε.isSubspace_preimage _)
    fun x hx ↦ Projectivization.Subspace.subset_span (ε '' X) ⟨x, hx, rfl⟩

theorem span_image_eq_top_of_span_eq_top (ε : ProjEmbedding Γ D W) {X : Set P}
    (hX : PointLineGeometry.Subspace.span Γ X = ⊤) :
    Projectivization.Subspace.span (ε '' X) = ⊤ := by
  rw [eq_top_iff, ← ε.span_range, Projectivization.Subspace.span_le_subspace_iff]
  rintro _ ⟨p, rfl⟩
  exact ε.image_span_subset_proj_span X
    ⟨p, by rw [hX]; exact PointLineGeometry.Subspace.mem_top p, rfl⟩

/-- Bound `dim(ε) + 1 ≤ grk(Γ)`: the vector rank of any projective embedding of `Γ` is at most
`Γ.generatingRank`. -/
theorem vectorRank_le_generatingRank (ε : ProjEmbedding Γ D W) :
    ε.vectorRank ≤ Γ.generatingRank := by
  rw [PointLineGeometry.generatingRank_def]
  refine le_iInf₂ fun X hX ↦ ?_
  have htop : (Projectivization.Subspace.span (ε '' X)).submodule = ⊤ := by
    rw [ε.span_image_eq_top_of_span_eq_top hX, Projectivization.Subspace.submodule.map_top]
  rw [Projectivization.Subspace.submodule_span_eq_span_rep, ← Set.image_comp] at htop
  let g : P → W := Projectivization.rep ∘ ε
  have hrank : Module.rank D W ≤ Cardinal.mk (g '' X) := by
    rw [← rank_top D W, ← htop]; exact rank_span_le (g '' X)
  have hencard1 : ε.vectorRank ≤ (g '' X).encard := by
    rw [vectorRank_def, ← Set.toENat_cardinalMk]
    exact OrderHomClass.mono (Cardinal.toENat : Cardinal.{w} →+*o ℕ∞) hrank
  exact hencard1.trans (Set.encard_image_le g X)

end ProjEmbedding

/-! ### Semilinear morphisms of Desarguesian projective spaces -/

/-- A morphism of Desarguesian projective spaces `ℙ D₁ W₁ → ℙ D₂ W₂`, consisting of its kernel
subspace `ker` and partial point map `{x : ℙ D₁ W₁ // x ∉ ker} → ℙ D₂ W₂` induced by a semilinear
map over a ring isomorphism `D₁ ≃+* D₂`. -/
@[ext]
structure ProjSpaceHom (D₁ : Type v) [DivisionRing D₁] (W₁ : Type w) [AddCommGroup W₁]
    [Module D₁ W₁] (D₂ : Type v') [DivisionRing D₂] (W₂ : Type w') [AddCommGroup W₂]
    [Module D₂ W₂] where
  /-- Projectivized kernel where the morphism is undefined. -/
  ker : Projectivization.Subspace D₁ W₁
  /-- Action on points outside `ker`. -/
  toPartialFun : {x : ℙ D₁ W₁ // x ∉ ker} → ℙ D₂ W₂
  /-- Existence of a ring isomorphism `σ : D₁ ≃+* D₂` and a `σ`-semilinear lift representing `ker`
  and `toPartialFun`. -/
  exists_semilinear :
    ∃ (σ : D₁ ≃+* D₂) (f : W₁ →ₛₗ[σ.toRingHom] W₂),
      ker.submodule = LinearMap.ker f ∧
        ∀ (v : W₁) (hv : v ≠ 0) (hfv : f v ≠ 0) (hx : Projectivization.mk D₁ v hv ∉ ker),
          toPartialFun ⟨Projectivization.mk D₁ v hv, hx⟩ = Projectivization.mk D₂ (f v) hfv

namespace ProjSpaceHom

section Basic

variable {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
variable {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]
variable {D₃ : Type v₃} [DivisionRing D₃] {W₃ : Type w₃} [AddCommGroup W₃] [Module D₃ W₃]

/-- Construct a `ProjSpaceHom` from `σ : D₁ ≃+* D₂` and `f : W₁ →ₛₗ[σ.toRingHom] W₂`. -/
noncomputable def ofSemilinear (σ : D₁ ≃+* D₂) (f : W₁ →ₛₗ[σ.toRingHom] W₂) :
    ProjSpaceHom D₁ W₁ D₂ W₂ where
  ker := (LinearMap.ker f).projectivization
  toPartialFun x :=
    Projectivization.mk D₂ (f x.1.rep) fun h0 ↦ by
      have hmem : Projectivization.mk D₁ x.1.rep x.1.rep_ne_zero ∈
          (LinearMap.ker f).projectivization :=
        (Submodule.mk_mem_projectivization_iff (LinearMap.ker f) x.1.rep_ne_zero).mpr h0
      rw [x.1.mk_rep] at hmem
      exact x.2 hmem
  exists_semilinear := by
    refine ⟨σ, f, Projectivization.Subspace.submodule.apply_symm_apply _, fun v hv hfv _ ↦ ?_⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep D₁ v hv
    exact (Projectivization.mk_eq_mk_iff' D₂ _ _ _ hfv).mpr
      ⟨σ (a : D₁), by rw [← ha, Units.smul_def, f.map_smulₛₗ]; rfl⟩

@[simp]
theorem ker_ofSemilinear (σ : D₁ ≃+* D₂) (f : W₁ →ₛₗ[σ.toRingHom] W₂) :
    (ofSemilinear σ f).ker = (LinearMap.ker f).projectivization := rfl

@[simp]
theorem ofSemilinear_mk (σ : D₁ ≃+* D₂) (f : W₁ →ₛₗ[σ.toRingHom] W₂)
    {v : W₁} (hv : v ≠ 0) (hfv : f v ≠ 0)
    (hx : Projectivization.mk D₁ v hv ∉ (ofSemilinear σ f).ker) :
    (ofSemilinear σ f).toPartialFun ⟨Projectivization.mk D₁ v hv, hx⟩ =
      Projectivization.mk D₂ (f v) hfv := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep D₁ v hv
  exact (Projectivization.mk_eq_mk_iff' D₂ _ _ _ hfv).mpr
    ⟨σ (a : D₁), by rw [← ha, Units.smul_def, f.map_smulₛₗ]; rfl⟩

/-- Identity morphism on `ℙ D₁ W₁`. -/
noncomputable def id : ProjSpaceHom D₁ W₁ D₁ W₁ where
  ker := ⊥
  toPartialFun x := x.1
  exists_semilinear := ⟨RingEquiv.refl D₁, LinearMap.id,
    by rw [Projectivization.Subspace.submodule.map_bot]; rfl, fun _ _ _ _ ↦ rfl⟩

@[simp] theorem ker_id : (ProjSpaceHom.id : ProjSpaceHom D₁ W₁ D₁ W₁).ker = ⊥ := rfl

@[simp]
theorem id_apply (x : {p : ℙ D₁ W₁ // p ∉ (ProjSpaceHom.id : ProjSpaceHom D₁ W₁ D₁ W₁).ker}) :
    (ProjSpaceHom.id : ProjSpaceHom D₁ W₁ D₁ W₁).toPartialFun x = x.1 := rfl

private lemma comp_ker_iff (ψ : ProjSpaceHom D₂ W₂ D₃ W₃) (ϕ : ProjSpaceHom D₁ W₁ D₂ W₂)
    {σ₁ : D₁ ≃+* D₂} {f₁ : W₁ →ₛₗ[σ₁.toRingHom] W₂} (hker₁ : ϕ.ker.submodule = LinearMap.ker f₁)
    (hf₁ : ∀ (v : W₁) (hv : v ≠ 0) (hfv : f₁ v ≠ 0) (hx : Projectivization.mk D₁ v hv ∉ ϕ.ker),
      ϕ.toPartialFun ⟨Projectivization.mk D₁ v hv, hx⟩ = Projectivization.mk D₂ (f₁ v) hfv)
    {σ₂ : D₂ ≃+* D₃} {f₂ : W₂ →ₛₗ[σ₂.toRingHom] W₃} (hker₂ : ψ.ker.submodule = LinearMap.ker f₂)
    {u : W₁} (hu : u ≠ 0) :
    (∀ hx : Projectivization.mk D₁ u hu ∉ ϕ.ker,
      ϕ.toPartialFun ⟨Projectivization.mk D₁ u hu, hx⟩ ∈ ψ.ker) ↔ f₂ (f₁ u) = 0 := by
  by_cases hfu : f₁ u = 0
  · have hx_in : Projectivization.mk D₁ u hu ∈ ϕ.ker := by
      rw [← Projectivization.Subspace.mem_submodule_iff _ hu, hker₁]; exact hfu
    exact ⟨fun _ ↦ by rw [hfu, map_zero], fun _ hx ↦ (hx hx_in).elim⟩
  · have hx_out : Projectivization.mk D₁ u hu ∉ ϕ.ker := by
      rw [← Projectivization.Subspace.mem_submodule_iff _ hu, hker₁]; exact hfu
    refine ⟨fun h ↦ ?_, fun h _ ↦ ?_⟩
    · have hψ := h hx_out
      rwa [hf₁ u hu hfu hx_out, ← Projectivization.Subspace.mem_submodule_iff _ hfu, hker₂] at hψ
    · rw [hf₁ u hu hfu hx_out, ← Projectivization.Subspace.mem_submodule_iff _ hfu, hker₂]
      exact h

/-- Composition of projective space morphisms. -/
@[no_expose]
noncomputable def comp (ψ : ProjSpaceHom D₂ W₂ D₃ W₃) (ϕ : ProjSpaceHom D₁ W₁ D₂ W₂) :
    ProjSpaceHom D₁ W₁ D₃ W₃ := by
  let kerComp : Projectivization.Subspace D₁ W₁ :=
    { carrier := {x : ℙ D₁ W₁ | ∀ hx : x ∉ ϕ.ker, ϕ.toPartialFun ⟨x, hx⟩ ∈ ψ.ker}
      mem_add' := fun v w hv hw hvw hvK hwK ↦ by
        obtain ⟨σ₁, f₁, hker₁, hf₁⟩ := ϕ.exists_semilinear
        obtain ⟨σ₂, f₂, hker₂, _⟩ := ψ.exists_semilinear
        exact (comp_ker_iff ψ ϕ hker₁ hf₁ hker₂ hvw).mpr <| by
          rw [map_add, map_add, (comp_ker_iff ψ ϕ hker₁ hf₁ hker₂ hv).mp hvK,
            (comp_ker_iff ψ ϕ hker₁ hf₁ hker₂ hw).mp hwK, add_zero] }
  refine
    { ker := kerComp
      toPartialFun := fun ⟨x, hx⟩ ↦
        ψ.toPartialFun ⟨ϕ.toPartialFun ⟨x, fun h ↦ hx fun h' ↦ (h' h).elim⟩,
          fun h ↦ hx fun _ ↦ h⟩
      exists_semilinear := ?_ }
  obtain ⟨σ₁, f₁, hker₁, hf₁⟩ := ϕ.exists_semilinear
  obtain ⟨σ₂, f₂, hker₂, hf₂⟩ := ψ.exists_semilinear
  let σ₁₃ : D₁ ≃+* D₃ := σ₁.trans σ₂
  have : RingHomCompTriple σ₁.toRingHom σ₂.toRingHom σ₁₃.toRingHom := ⟨rfl⟩
  refine ⟨σ₁₃, f₂.comp f₁, ?_, fun v hv hfv hx ↦ ?_⟩
  · ext u
    by_cases hu : u = 0
    · subst hu; simp
    · rw [Projectivization.Subspace.mem_submodule_iff kerComp hu]
      exact comp_ker_iff ψ ϕ hker₁ hf₁ hker₂ hu
  · have hfv₁ : f₁ v ≠ 0 := fun h0 ↦ hfv (by rw [LinearMap.comp_apply, h0, map_zero])
    have hx₁ : Projectivization.mk D₁ v hv ∉ ϕ.ker := fun h ↦ hx fun h' ↦ (h' h).elim
    have hx₂ : ϕ.toPartialFun ⟨Projectivization.mk D₁ v hv, hx₁⟩ ∉ ψ.ker := fun h ↦ hx fun _ ↦ h
    have hEq₁ := hf₁ v hv hfv₁ hx₁
    have hx₂' : Projectivization.mk D₂ (f₁ v) hfv₁ ∉ ψ.ker := hEq₁ ▸ hx₂
    have hsub : (⟨ϕ.toPartialFun ⟨Projectivization.mk D₁ v hv, hx₁⟩, hx₂⟩ : {y // y ∉ ψ.ker}) =
        ⟨Projectivization.mk D₂ (f₁ v) hfv₁, hx₂'⟩ := Subtype.ext hEq₁
    change ψ.toPartialFun ⟨ϕ.toPartialFun ⟨Projectivization.mk D₁ v hv, hx₁⟩, hx₂⟩ = _
    rw [hsub]; exact hf₂ (f₁ v) hfv₁ hfv hx₂'

theorem mem_comp_ker_iff (ψ : ProjSpaceHom D₂ W₂ D₃ W₃) (ϕ : ProjSpaceHom D₁ W₁ D₂ W₂)
    {x : ℙ D₁ W₁} :
    x ∈ (ψ.comp ϕ).ker ↔ ∀ hx : x ∉ ϕ.ker, ϕ.toPartialFun ⟨x, hx⟩ ∈ ψ.ker := by
  unfold comp; rfl

theorem notMem_comp_ker_iff (ψ : ProjSpaceHom D₂ W₂ D₃ W₃) (ϕ : ProjSpaceHom D₁ W₁ D₂ W₂)
    {x : ℙ D₁ W₁} :
    x ∉ (ψ.comp ϕ).ker ↔ ∃ hx : x ∉ ϕ.ker, ϕ.toPartialFun ⟨x, hx⟩ ∉ ψ.ker := by
  rw [mem_comp_ker_iff]; push Not; rfl

theorem comp_apply (ψ : ProjSpaceHom D₂ W₂ D₃ W₃) (ϕ : ProjSpaceHom D₁ W₁ D₂ W₂)
    {x : ℙ D₁ W₁} (hx₁ : x ∉ ϕ.ker) (hx₂ : ϕ.toPartialFun ⟨x, hx₁⟩ ∉ ψ.ker) :
    (ψ.comp ϕ).toPartialFun ⟨x, (notMem_comp_ker_iff ψ ϕ).mpr ⟨hx₁, hx₂⟩⟩ =
      ψ.toPartialFun ⟨ϕ.toPartialFun ⟨x, hx₁⟩, hx₂⟩ := by
  unfold comp; rfl

end Basic

end ProjSpaceHom

/-! ### Morphisms of projective embeddings and their uniqueness -/

/-- A morphism `ϕ : ε₁ → ε₂` of projective embeddings of `Γ`. -/
@[ext]
structure EmbeddingHom {P : Type u} {Γ : PointLineGeometry P}
    {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
    {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]
    (ε₁ : ProjEmbedding Γ D₁ W₁) (ε₂ : ProjEmbedding Γ D₂ W₂) extends
    ProjSpaceHom D₁ W₁ D₂ W₂ where
  /-- Every embedded point `ε₁ p` lies outside `ker` and maps to `ε₂ p`. -/
  map_point : ∀ p : P, ∃ hp : ε₁ p ∉ ker, toPartialFun ⟨ε₁ p, hp⟩ = ε₂ p

namespace EmbeddingHom

section Properties

variable {P : Type u} {Γ : PointLineGeometry P}
variable {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
variable {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]
variable {D₃ : Type v₃} [DivisionRing D₃] {W₃ : Type w₃} [AddCommGroup W₃] [Module D₃ W₃]

theorem notMem_ker {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (ϕ : EmbeddingHom ε₁ ε₂) (p : P) : ε₁ p ∉ ϕ.ker := (ϕ.map_point p).choose

@[simp]
theorem apply_point {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (ϕ : EmbeddingHom ε₁ ε₂) (p : P) :
    ϕ.toPartialFun ⟨ε₁ p, ϕ.notMem_ker p⟩ = ε₂ p := (ϕ.map_point p).choose_spec

/-- Identity morphism on a projective embedding `ε`. -/
noncomputable def id (ε : ProjEmbedding Γ D₁ W₁) : EmbeddingHom ε ε where
  __ := (ProjSpaceHom.id : ProjSpaceHom D₁ W₁ D₁ W₁)
  map_point _ := ⟨by rw [ProjSpaceHom.ker_id, ← SetLike.mem_coe,
    Projectivization.Subspace.bot_coe]; exact Set.notMem_empty _, rfl⟩

@[simp]
theorem ker_id (ε : ProjEmbedding Γ D₁ W₁) : (EmbeddingHom.id ε).ker = ⊥ := rfl

/-- Composition of morphisms of projective embeddings. -/
noncomputable def comp {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    {ε₃ : ProjEmbedding Γ D₃ W₃} (ψ : EmbeddingHom ε₂ ε₃) (ϕ : EmbeddingHom ε₁ ε₂) :
    EmbeddingHom ε₁ ε₃ where
  __ := ψ.toProjSpaceHom.comp ϕ.toProjSpaceHom
  map_point p := by
    have hp₁ := ϕ.notMem_ker p
    have hp₂ : ϕ.toPartialFun ⟨ε₁ p, hp₁⟩ ∉ ψ.ker := by rw [ϕ.apply_point p]; exact ψ.notMem_ker p
    refine ⟨(ProjSpaceHom.notMem_comp_ker_iff _ _).mpr ⟨hp₁, hp₂⟩, ?_⟩
    rw [ProjSpaceHom.comp_apply _ _ hp₁ hp₂,
      show (⟨ϕ.toPartialFun ⟨ε₁ p, hp₁⟩, hp₂⟩ : {y // y ∉ ψ.ker}) = ⟨ε₂ p, ψ.notMem_ker p⟩ from
        Subtype.ext (ϕ.apply_point p), ψ.apply_point p]

/-- Action of a semilinear lift `(σ, f)` of `ϕ : EmbeddingHom ε₁ ε₂` on `(ε₁ p).rep`. -/
theorem lift_mk_rep_eq {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (ϕ : EmbeddingHom ε₁ ε₂) {σ : D₁ ≃+* D₂} {f : W₁ →ₛₗ[σ.toRingHom] W₂}
    (hker : ϕ.ker.submodule = LinearMap.ker f)
    (hf : ∀ (v : W₁) (hv : v ≠ 0) (hfv : f v ≠ 0) (hx : Projectivization.mk D₁ v hv ∉ ϕ.ker),
      ϕ.toPartialFun ⟨Projectivization.mk D₁ v hv, hx⟩ = Projectivization.mk D₂ (f v) hfv)
    (p : P) :
    ∃ hfv : f (ε₁ p).rep ≠ 0, Projectivization.mk D₂ (f (ε₁ p).rep) hfv = ε₂ p := by
  have hp : Projectivization.mk D₁ (ε₁ p).rep (ε₁ p).rep_ne_zero ∉ ϕ.ker := by
    rw [Projectivization.mk_rep]; exact ϕ.notMem_ker p
  have hfv : f (ε₁ p).rep ≠ 0 := by
    rwa [← Projectivization.Subspace.mem_submodule_iff _ (ε₁ p).rep_ne_zero, hker] at hp
  refine ⟨hfv, ?_⟩
  rw [← hf (ε₁ p).rep (ε₁ p).rep_ne_zero hfv hp,
    show (⟨Projectivization.mk D₁ (ε₁ p).rep (ε₁ p).rep_ne_zero, hp⟩ : {x // x ∉ ϕ.ker}) =
      ⟨ε₁ p, ϕ.notMem_ker p⟩ from Subtype.ext (Projectivization.mk_rep (ε₁ p)), ϕ.apply_point p]

/-- Any semilinear lift `(σ, f)` of `ϕ : EmbeddingHom ε₁ ε₂` is surjective onto `W₂`. -/
theorem surjective_semilinear_lift {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (ϕ : EmbeddingHom ε₁ ε₂) (σ : D₁ ≃+* D₂) (f : W₁ →ₛₗ[σ.toRingHom] W₂)
    (hker : ϕ.ker.submodule = LinearMap.ker f)
    (hf : ∀ (v : W₁) (hv : v ≠ 0) (hfv : f v ≠ 0) (hx : Projectivization.mk D₁ v hv ∉ ϕ.ker),
      ϕ.toPartialFun ⟨Projectivization.mk D₁ v hv, hx⟩ = Projectivization.mk D₂ (f v) hfv) :
    Function.Surjective f := by
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  rw [← LinearMap.range_eq_top]
  have hle : (⊤ : Projectivization.Subspace D₂ W₂) ≤ (LinearMap.range f).projectivization := by
    rw [← ε₂.span_range, Projectivization.Subspace.span_le_subspace_iff]
    rintro _ ⟨p, rfl⟩
    obtain ⟨hfv, hEq⟩ := lift_mk_rep_eq ϕ hker hf p
    rw [← hEq]
    exact (Submodule.mk_mem_projectivization_iff (LinearMap.range f) hfv).mpr ⟨(ε₁ p).rep, rfl⟩
  have hsub := Projectivization.Subspace.submodule.le_symm_apply.mp hle
  rw [Projectivization.Subspace.submodule.map_top] at hsub
  exact top_unique hsub

/-- Every morphism `ϕ : EmbeddingHom ε₁ ε₂` is surjective on projective points. -/
theorem surjective_toPartialFun {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (ϕ : EmbeddingHom ε₁ ε₂) : Function.Surjective ϕ.toPartialFun := by
  obtain ⟨σ, f, hker, hf⟩ := ϕ.exists_semilinear
  have hsurj := ϕ.surjective_semilinear_lift σ f hker hf
  intro y; induction y using Projectivization.ind with | h w hw =>
  obtain ⟨v, rfl⟩ := hsurj w
  have hv : v ≠ 0 := by rintro rfl; exact hw (map_zero f)
  have hx : Projectivization.mk D₁ v hv ∉ ϕ.ker := by
    rw [← Projectivization.Subspace.mem_submodule_iff _ hv, hker]; exact hw
  exact ⟨⟨Projectivization.mk D₁ v hv, hx⟩, hf v hv hw hx⟩

private lemma collinear_scale_sync
    {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (ϕ₁ ϕ₂ : EmbeddingHom ε₁ ε₂)
    (σ₁ : D₁ ≃+* D₂) (f₁ : W₁ →ₛₗ[σ₁.toRingHom] W₂) (hker₁ : ϕ₁.ker.submodule = LinearMap.ker f₁)
    (hf₁ : ∀ (v : W₁) (hv : v ≠ 0) (hfv : f₁ v ≠ 0) (hx : Projectivization.mk D₁ v hv ∉ ϕ₁.ker),
      ϕ₁.toPartialFun ⟨Projectivization.mk D₁ v hv, hx⟩ = Projectivization.mk D₂ (f₁ v) hfv)
    (σ₂ : D₁ ≃+* D₂) (f₂ : W₁ →ₛₗ[σ₂.toRingHom] W₂) (hker₂ : ϕ₂.ker.submodule = LinearMap.ker f₂)
    (hf₂ : ∀ (v : W₁) (hv : v ≠ 0) (hfv : f₂ v ≠ 0) (hx : Projectivization.mk D₁ v hv ∉ ϕ₂.ker),
      ϕ₂.toPartialFun ⟨Projectivization.mk D₁ v hv, hx⟩ = Projectivization.mk D₂ (f₂ v) hfv)
    {p q : P} (hadj : Γ.collinearGraph.Adj p q) {c_p c_q : D₂ˣ}
    (hp : f₂ (ε₁ p).rep = (c_p : D₂) • f₁ (ε₁ p).rep)
    (hq : f₂ (ε₁ q).rep = (c_q : D₂) • f₁ (ε₁ q).rep) :
    c_p = c_q ∧ ∀ t : D₁, σ₂ t = (c_p : D₂) * σ₁ t * (↑c_p⁻¹ : D₂) := by
  rcases (Γ.collinearGraph_adj).mp hadj with ⟨hpq, ℓ, hℓ, hpℓ, hqℓ⟩
  have himg₁ := ε₁.image_line_eq_joinLine hℓ hpℓ hqℓ hpq
  let vp := (ε₁ p).rep; let vq := (ε₁ q).rep
  obtain ⟨hf₁p0, hmk₁p⟩ := lift_mk_rep_eq ϕ₁ hker₁ hf₁ p
  obtain ⟨hf₁q0, hmk₁q⟩ := lift_mk_rep_eq ϕ₁ hker₁ hf₁ q
  have hli : LinearIndependent D₂ ![f₁ vp, f₁ vq] := by
    rw [LinearIndependent.pair_iff' hf₁p0]; intro a ha
    exact ε₂.injective.ne hpq <| hmk₁p ▸ hmk₁q ▸
      ((Projectivization.mk_eq_mk_iff' D₂ _ _ hf₁q0 hf₁p0).mpr ⟨a, ha⟩).symm
  have hsync : ∀ t : D₁, t ≠ 0 → (c_p : D₂) * σ₁ t = σ₂ t * (c_q : D₂) := by
    intro t _
    have hsum0 : vp + t • vq ≠ 0 := fun h0 ↦ ε₁.injective.ne hpq <| by
      rw [← (ε₁ p).mk_rep, ← (ε₁ q).mk_rep]
      exact (Projectivization.mk_eq_mk_iff' D₁ vp vq (ε₁ p).rep_ne_zero (ε₁ q).rep_ne_zero).mpr
        ⟨-t, by rw [neg_smul, ← eq_neg_iff_add_eq_zero.mpr h0]⟩
    have hmemJ : Projectivization.mk D₁ (vp + t • vq) hsum0 ∈
        (Projectivization.joinLine (ε₁ p) (ε₁ q) : Set (ℙ D₁ W₁)) := by
      rw [SetLike.mem_coe, ← Projectivization.Subspace.mem_submodule_iff _ hsum0,
        Projectivization.submodule_joinLine, Projectivization.submodule_eq (ε₁ p),
        Projectivization.submodule_eq (ε₁ q)]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self vp))
        (Submodule.mem_sup_right (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self vq)))
    obtain ⟨r, _, hεr⟩ : ∃ r ∈ ℓ, ε₁ r = Projectivization.mk D₁ (vp + t • vq) hsum0 := by
      rwa [← himg₁] at hmemJ
    have hx₁ : Projectivization.mk D₁ (vp + t • vq) hsum0 ∉ ϕ₁.ker := hεr ▸ ϕ₁.notMem_ker r
    have hx₂ : Projectivization.mk D₁ (vp + t • vq) hsum0 ∉ ϕ₂.ker := hεr ▸ ϕ₂.notMem_ker r
    have hfv₁ : f₁ (vp + t • vq) ≠ 0 := by
      rwa [← Projectivization.Subspace.mem_submodule_iff _ hsum0, hker₁] at hx₁
    have hfv₂ : f₂ (vp + t • vq) ≠ 0 := by
      rwa [← Projectivization.Subspace.mem_submodule_iff _ hsum0, hker₂] at hx₂
    have hEq_proj : Projectivization.mk D₂ (f₂ (vp + t • vq)) hfv₂ =
        Projectivization.mk D₂ (f₁ (vp + t • vq)) hfv₁ := by
      rw [← hf₂ _ hsum0 hfv₂ hx₂, ← hf₁ _ hsum0 hfv₁ hx₁,
        show (⟨Projectivization.mk D₁ (vp + t • vq) hsum0, hx₂⟩ : {x // x ∉ ϕ₂.ker}) =
          ⟨ε₁ r, ϕ₂.notMem_ker r⟩ from Subtype.ext hεr.symm,
        show (⟨Projectivization.mk D₁ (vp + t • vq) hsum0, hx₁⟩ : {x // x ∉ ϕ₁.ker}) =
          ⟨ε₁ r, ϕ₁.notMem_ker r⟩ from Subtype.ext hεr.symm,
        ϕ₂.apply_point r, ϕ₁.apply_point r]
    obtain ⟨d, hd⟩ := (Projectivization.mk_eq_mk_iff' D₂ _ _ hfv₂ hfv₁).mp hEq_proj
    have hd' : d • f₁ vp + (d * σ₁ t) • f₁ vq =
        (c_p : D₂) • f₁ vp + (σ₂ t * (c_q : D₂)) • f₁ vq := by
      calc d • f₁ vp + (d * σ₁ t) • f₁ vq
          = d • (f₁ vp + σ₁.toRingHom t • f₁ vq) := by rw [smul_add, mul_smul]; rfl
        _ = d • f₁ (vp + t • vq) := by rw [map_add, f₁.map_smulₛₗ]
        _ = f₂ (vp + t • vq) := hd
        _ = f₂ vp + σ₂.toRingHom t • f₂ vq := by rw [map_add, f₂.map_smulₛₗ]
        _ = (c_p : D₂) • f₁ vp + (σ₂ t * (c_q : D₂)) • f₁ vq := by rw [hp, hq, ← mul_smul]; rfl
    have hexp : (d - (c_p : D₂)) • f₁ vp + (d * σ₁ t - σ₂ t * (c_q : D₂)) • f₁ vq = 0 := by
      calc (d - (c_p : D₂)) • f₁ vp + (d * σ₁ t - σ₂ t * (c_q : D₂)) • f₁ vq
          = (d • f₁ vp + (d * σ₁ t) • f₁ vq) -
              ((c_p : D₂) • f₁ vp + (σ₂ t * (c_q : D₂)) • f₁ vq) := by
              rw [sub_smul, sub_smul, sub_add_sub_comm]
        _ = 0 := by rw [hd', sub_self]
    have hcoeff := (LinearIndependent.pair_iff.mp hli) _ _ hexp
    exact sub_eq_zero.mp ((sub_eq_zero.mp hcoeff.1) ▸ hcoeff.2)
  have hcpq : c_p = c_q := Units.ext <| by
    simpa only [map_one, mul_one, one_mul] using hsync 1 one_ne_zero
  refine ⟨hcpq, fun t ↦ ?_⟩
  by_cases ht : t = 0
  · subst ht; simp
  · have h := hsync t ht
    rw [← hcpq] at h
    calc σ₂ t = (σ₂ t * (c_p : D₂)) * (↑c_p⁻¹ : D₂) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (c_p : D₂) * σ₁ t * (↑c_p⁻¹ : D₂) := by rw [h]

/-- **Uniqueness of morphisms of projective embeddings**: there is at most one morphism
`EmbeddingHom ε₁ ε₂`. -/
instance instSubsingleton (ε₁ : ProjEmbedding Γ D₁ W₁) (ε₂ : ProjEmbedding Γ D₂ W₂) :
    Subsingleton (EmbeddingHom ε₁ ε₂) := by
  classical
  refine ⟨fun ϕ₁ ϕ₂ ↦ ?_⟩
  by_cases hN : Nontrivial P
  · obtain ⟨σ₁, f₁, hker₁, hf₁⟩ := ϕ₁.exists_semilinear
    obtain ⟨σ₂, f₂, hker₂, hf₂⟩ := ϕ₂.exists_semilinear
    have hex_unit : ∀ p : P, ∃ c : D₂ˣ, f₂ (ε₁ p).rep = (c : D₂) • f₁ (ε₁ p).rep := fun p ↦ by
      obtain ⟨hfv₁, hmk₁⟩ := lift_mk_rep_eq ϕ₁ hker₁ hf₁ p
      obtain ⟨hfv₂, hmk₂⟩ := lift_mk_rep_eq ϕ₂ hker₂ hf₂ p
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff D₂ _ _ hfv₂ hfv₁).mp (hmk₂.trans hmk₁.symm)
      exact ⟨c, by rw [← Units.smul_def, hc]⟩
    choose c hc using hex_unit
    obtain ⟨p₀⟩ := Γ.nonempty_points
    obtain ⟨ℓ₀, hℓ₀, hp₀ℓ⟩ := Γ.exists_line_mem p₀
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Γ.two_le_line ℓ₀ hℓ₀
    have hadj₀ : Γ.collinearGraph.Adj p₀ (if p₀ = a₀ then b₀ else a₀) := by
      rw [Γ.collinearGraph_adj]
      split_ifs with hpa
      · exact hpa ▸ ⟨hab₀, ℓ₀, hℓ₀, ha₀, hb₀⟩
      · exact ⟨hpa, ℓ₀, hℓ₀, hp₀ℓ, ha₀⟩
    have hσ : ∀ t : D₁, σ₂ t = (c p₀ : D₂) * σ₁ t * (↑(c p₀)⁻¹ : D₂) :=
      (collinear_scale_sync ϕ₁ ϕ₂ σ₁ f₁ hker₁ hf₁ σ₂ f₂ hker₂ hf₂ hadj₀ (hc p₀) (hc _)).2
    have hc_const : ∀ q : P, c q = c p₀ := fun q ↦ by
      induction Γ.connected p₀ q with
      | refl => rfl
      | @tail u v _ huv ih =>
        exact (collinear_scale_sync ϕ₁ ϕ₂ σ₁ f₁ hker₁ hf₁ σ₂ f₂ hker₂ hf₂
          ((Γ.collinearGraph_adj).mpr huv) (hc u) (hc v)).1.symm.trans ih
    have hf_eq : ∀ w : W₁, f₂ w = (c p₀ : D₂) • f₁ w := fun w ↦ by
      have hw : w ∈ Submodule.span D₁ (Set.range fun p : P ↦ (ε₁ p).rep) := by
        rw [ε₁.span_rep_range_eq_top]; trivial
      induction hw using Submodule.span_induction with
      | mem _ hx => rcases hx with ⟨p, rfl⟩; rw [hc p, hc_const p]
      | zero => rw [map_zero, map_zero, smul_zero]
      | add _ _ _ _ ihx ihy => rw [map_add, map_add, ihx, ihy, smul_add]
      | smul t x _ ihx =>
        rw [f₂.map_smulₛₗ, f₁.map_smulₛₗ, ihx]
        change σ₂ t • (c p₀ : D₂) • f₁ x = (c p₀ : D₂) • σ₁ t • f₁ x
        rw [hσ t, Units.val_inv_eq_inv_val, mul_assoc, mul_smul, mul_smul,
          inv_smul_smul₀ (Units.ne_zero (c p₀))]
    have hkerEq : ϕ₁.ker = ϕ₂.ker := by
      apply Projectivization.Subspace.submodule.injective
      rw [hker₁, hker₂]; ext w
      simp only [LinearMap.mem_ker, hf_eq w, smul_eq_zero, Units.ne_zero, false_or]
    rcases ϕ₁ with ⟨⟨k₁, g₁, ex₁⟩, mp₁⟩
    rcases ϕ₂ with ⟨⟨k₂, g₂, ex₂⟩, mp₂⟩
    change k₁ = k₂ at hkerEq
    subst hkerEq
    congr 1; congr 1
    funext ⟨x, hx⟩; induction x using Projectivization.ind with | h v hv =>
    have hfv₁ : f₁ v ≠ 0 := by
      rwa [← Projectivization.Subspace.mem_submodule_iff _ hv, hker₁] at hx
    have hfv₂ : f₂ v ≠ 0 := by
      rwa [← Projectivization.Subspace.mem_submodule_iff _ hv, hker₂] at hx
    change ({ ker := k₁, toPartialFun := g₁, exists_semilinear := ex₁ } :
        ProjSpaceHom D₁ W₁ D₂ W₂).toPartialFun ⟨Projectivization.mk D₁ v hv, hx⟩ =
      ({ ker := k₁, toPartialFun := g₂, exists_semilinear := ex₂ } :
        ProjSpaceHom D₁ W₁ D₂ W₂).toPartialFun ⟨Projectivization.mk D₁ v hv, hx⟩
    rw [hf₁ v hv hfv₁ hx, hf₂ v hv hfv₂ hx]
    exact (Projectivization.mk_eq_mk_iff D₂ _ _ hfv₁ hfv₂).mpr
      ⟨(c p₀)⁻¹, by rw [Units.smul_def, hf_eq v, Units.val_inv_eq_inv_val,
        inv_smul_smul₀ (Units.ne_zero (c p₀))]⟩
  · rw [not_nontrivial_iff_subsingleton] at hN
    obtain ⟨p₀⟩ := Γ.nonempty_points
    have hss₁ : Subsingleton (ℙ D₁ W₁) := by
      have hrange : Set.range ε₁ = {ε₁ p₀} :=
        Set.Subset.antisymm (by rintro _ ⟨p, rfl⟩; exact congrArg ε₁ (Subsingleton.elim p p₀))
          (Set.singleton_subset_iff.mpr ⟨p₀, rfl⟩)
      have htop : (⊤ : Projectivization.Subspace D₁ W₁) =
          Projectivization.Subspace.span {ε₁ p₀} := by rw [← ε₁.span_range, hrange]
      have hmem : ∀ z : ℙ D₁ W₁, z.submodule = (ε₁ p₀).submodule := fun z ↦ by
        have hz : z ∈ (ε₁ p₀).submodule.projectivization := by
          rw [← Projectivization.Subspace.submodule_span_singleton,
            Projectivization.Subspace.submodule.symm_apply_apply, ← htop]
          exact (@le_top (Projectivization.Subspace D₁ W₁) _ _)
            (Projectivization.Subspace.subset_span {z} rfl)
        exact Submodule.eq_of_le_of_finrank_eq
          ((Submodule.mem_projectivization_iff_submodule_le _ z).mp hz)
          (z.finrank_submodule.trans (ε₁ p₀).finrank_submodule.symm)
      exact ⟨fun x y ↦ Projectivization.submodule_injective ((hmem x).trans (hmem y).symm)⟩
    have hss₂ : Subsingleton (ℙ D₂ W₂) := by
      have hrange : Set.range ε₂ = {ε₂ p₀} :=
        Set.Subset.antisymm (by rintro _ ⟨p, rfl⟩; exact congrArg ε₂ (Subsingleton.elim p p₀))
          (Set.singleton_subset_iff.mpr ⟨p₀, rfl⟩)
      have htop : (⊤ : Projectivization.Subspace D₂ W₂) =
          Projectivization.Subspace.span {ε₂ p₀} := by rw [← ε₂.span_range, hrange]
      have hmem : ∀ z : ℙ D₂ W₂, z.submodule = (ε₂ p₀).submodule := fun z ↦ by
        have hz : z ∈ (ε₂ p₀).submodule.projectivization := by
          rw [← Projectivization.Subspace.submodule_span_singleton,
            Projectivization.Subspace.submodule.symm_apply_apply, ← htop]
          exact (@le_top (Projectivization.Subspace D₂ W₂) _ _)
            (Projectivization.Subspace.subset_span {z} rfl)
        exact Submodule.eq_of_le_of_finrank_eq
          ((Submodule.mem_projectivization_iff_submodule_le _ z).mp hz)
          (z.finrank_submodule.trans (ε₂ p₀).finrank_submodule.symm)
      exact ⟨fun x y ↦ Projectivization.submodule_injective ((hmem x).trans (hmem y).symm)⟩
    have hker₁ : ϕ₁.ker = ⊥ := by
      rw [← SetLike.coe_set_eq, Projectivization.Subspace.bot_coe, Set.eq_empty_iff_forall_notMem]
      intro x; rw [Subsingleton.elim x (ε₁ p₀)]; exact ϕ₁.notMem_ker p₀
    have hker₂ : ϕ₂.ker = ⊥ := by
      rw [← SetLike.coe_set_eq, Projectivization.Subspace.bot_coe, Set.eq_empty_iff_forall_notMem]
      intro x; rw [Subsingleton.elim x (ε₁ p₀)]; exact ϕ₂.notMem_ker p₀
    have hkerEq : ϕ₁.ker = ϕ₂.ker := hker₁.trans hker₂.symm
    rcases ϕ₁ with ⟨⟨k₁, g₁, ex₁⟩, mp₁⟩
    rcases ϕ₂ with ⟨⟨k₂, g₂, ex₂⟩, mp₂⟩
    change k₁ = k₂ at hkerEq
    subst hkerEq
    congr 1; congr 1
    funext _; exact Subsingleton.elim _ _

/-- `ϕ.toPartialFun` is injective iff `ϕ.ker = ⊥`. -/
theorem injective_toPartialFun_iff_ker_eq_bot
    {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂} (ϕ : EmbeddingHom ε₁ ε₂) :
    Function.Injective ϕ.toPartialFun ↔ ϕ.ker = ⊥ := by
  obtain ⟨σ, f, hker, hf⟩ := ϕ.exists_semilinear
  refine ⟨fun hinj ↦ ?_, fun hbot ↦ ?_⟩
  · apply Projectivization.Subspace.submodule.injective
    rw [hker, Projectivization.Subspace.submodule.map_bot, Submodule.eq_bot_iff]
    intro u hu; by_contra hu0
    obtain ⟨p₀⟩ := Γ.nonempty_points
    let v := (ε₁ p₀).rep
    have hv0 : v ≠ 0 := (ε₁ p₀).rep_ne_zero
    have hxv : Projectivization.mk D₁ v hv0 ∉ ϕ.ker := by
      rw [Projectivization.mk_rep]; exact ϕ.notMem_ker p₀
    have hfv : f v ≠ 0 := by
      rwa [← Projectivization.Subspace.mem_submodule_iff _ hv0, hker] at hxv
    have hvpu0 : v + u ≠ 0 := fun h0 ↦
      hfv (by rw [eq_neg_of_add_eq_zero_left h0, map_neg, LinearMap.mem_ker.mp hu, neg_zero])
    have hfvpu : f (v + u) ≠ 0 := by rw [map_add, LinearMap.mem_ker.mp hu, add_zero]; exact hfv
    have hxvpu : Projectivization.mk D₁ (v + u) hvpu0 ∉ ϕ.ker := by
      rw [← Projectivization.Subspace.mem_submodule_iff _ hvpu0, hker]; exact hfvpu
    have himgEq : ϕ.toPartialFun ⟨Projectivization.mk D₁ (v + u) hvpu0, hxvpu⟩ =
        ϕ.toPartialFun ⟨Projectivization.mk D₁ v hv0, hxv⟩ := by
      rw [hf (v + u) hvpu0 hfvpu hxvpu, hf v hv0 hfv hxv]
      exact (Projectivization.mk_eq_mk_iff' D₂ _ _ hfvpu hfv).mpr
        ⟨1, by rw [one_smul, map_add, LinearMap.mem_ker.mp hu, add_zero]⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' D₁ _ _ hvpu0 hv0).mp
      (congrArg Subtype.val (hinj himgEq))
    have hfa : σ a • f v = f v := by
      calc σ a • f v = f (a • v) := (f.map_smulₛₗ a v).symm
        _ = f (v + u) := by rw [ha]
        _ = f v := by rw [map_add, LinearMap.mem_ker.mp hu, add_zero]
    have hsub : (σ a - 1) • f v = 0 := by rw [sub_smul, one_smul, hfa, sub_self]
    have ha1 : a = 1 := σ.injective
      ((sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hfv)).trans σ.map_one.symm)
    rw [ha1, one_smul] at ha
    exact hu0 (add_eq_left.mp ha.symm)
  · have hfinj : Function.Injective f := LinearMap.ker_eq_bot.mp
      (by rw [← hker, hbot, Projectivization.Subspace.submodule.map_bot])
    intro ⟨x, hx⟩ ⟨y, hy⟩ hEq; apply Subtype.ext
    induction x using Projectivization.ind with | h u hu =>
    induction y using Projectivization.ind with | h v hv =>
    have hfu : f u ≠ 0 := map_zero f ▸ hfinj.ne hu
    have hfv : f v ≠ 0 := map_zero f ▸ hfinj.ne hv
    rw [hf u hu hfu hx, hf v hv hfv hy] at hEq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D₂ _ _ hfu hfv).mp hEq
    refine (Projectivization.mk_eq_mk_iff' D₁ u v hu hv).mpr ⟨σ.symm c, hfinj ?_⟩
    rw [f.map_smulₛₗ]; change σ (σ.symm c) • f v = f u; rw [σ.apply_symm_apply, hc]

/-- Inverse morphism of `ϕ : EmbeddingHom ε₁ ε₂` when `ϕ.ker = ⊥`. -/
@[no_expose]
noncomputable def symmOfKerEqBot {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (ϕ : EmbeddingHom ε₁ ε₂) (hbot : ϕ.ker = ⊥) : EmbeddingHom ε₂ ε₁ := by
  choose σ f hker hf using ϕ.exists_semilinear
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, ← hker, hbot, Projectivization.Subspace.submodule.map_bot]
  let e : W₁ ≃+ W₂ := AddEquiv.ofBijective f.toAddMonoidHom
    ⟨hfinj, ϕ.surjective_semilinear_lift σ f hker hf⟩
  have he : ∀ z, f (e.symm z) = z := e.apply_symm_apply
  let g : W₂ →ₛₗ[σ.symm.toRingHom] W₁ :=
    { toFun := e.symm
      map_add' := e.symm.map_add
      map_smul' := fun r w ↦ hfinj <| by
        change f (e.symm (r • w)) = f (σ.symm r • e.symm w)
        rw [he, f.map_smulₛₗ]; change r • w = σ (σ.symm r) • f (e.symm w)
        rw [σ.apply_symm_apply, he] }
  have hgker : (ProjSpaceHom.ofSemilinear σ.symm g).ker = ⊥ := by
    rw [ProjSpaceHom.ker_ofSemilinear, LinearMap.ker_eq_bot.mpr e.symm.injective,
      Submodule.projectivization.map_bot]
  refine { __ := ProjSpaceHom.ofSemilinear σ.symm g, map_point := fun p ↦ ?_ }
  have hp₂ : ε₂ p ∉ (ProjSpaceHom.ofSemilinear σ.symm g).ker := by
    rw [hgker, ← SetLike.mem_coe, Projectivization.Subspace.bot_coe]; exact Set.notMem_empty _
  refine ⟨hp₂, ?_⟩
  obtain ⟨hfv, hmk⟩ := lift_mk_rep_eq ϕ hker hf p
  have hgf : g (f (ε₁ p).rep) = (ε₁ p).rep := e.symm_apply_apply (ε₁ p).rep
  have hgf0 : g (f (ε₁ p).rep) ≠ 0 := by rw [hgf]; exact (ε₁ p).rep_ne_zero
  have hx₂ : Projectivization.mk D₂ (f (ε₁ p).rep) hfv ∉
      (ProjSpaceHom.ofSemilinear σ.symm g).ker := hmk.symm ▸ hp₂
  rw [show (⟨ε₂ p, hp₂⟩ : {y // y ∉ (ProjSpaceHom.ofSemilinear σ.symm g).ker}) =
      ⟨Projectivization.mk D₂ (f (ε₁ p).rep) hfv, hx₂⟩ from Subtype.ext hmk.symm,
    ProjSpaceHom.ofSemilinear_mk σ.symm g hfv hgf0 hx₂]
  conv_rhs => rw [← (ε₁ p).mk_rep]
  exact (Projectivization.mk_eq_mk_iff' D₁ _ _ hgf0 (ε₁ p).rep_ne_zero).mpr
    ⟨1, by rw [one_smul, hgf]⟩

end Properties

end EmbeddingHom

end Papers.arxiv_2306_17079
