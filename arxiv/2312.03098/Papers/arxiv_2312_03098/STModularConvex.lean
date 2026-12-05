module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Emamy-K., Gustavo A. Melendez Rios,
   "ST-Distributive and ST-Modular Lattices", arXiv:2312.03098 (v1),
   https://arxiv.org/abs/2312.03098. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2312_03098.STDistributive

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# $ST$-Modular Lattices and Applications to Convex Sets and Polytopes

This module formalizes Section 3 (Subsections 3.1 and 3.2) of M. R. Emamy-K. and
Gustavo A. Meléndez Ríos, *"ST-Distributive and ST-Modular Lattices"* (`arXiv:2312.03098v1`),
under standard Lean axioms.

## Main declarations

- `IsSTMeetModular`, `IsSTJoinModular`, `IsSTModular`: relative meet-, join-, and full
  $ST$-modularity of a lattice `L` for subsets `S, T : Set L`, with `_def` and `@[simp, grind =]`
  `_iff` characterizations, subset anti-monotonicity, empty-set and singleton lemmas, `OrderDual`
  duality, and equivalence with `IsModularLattice L` at `S = T = Set.univ`.
- `IsSTMeetDistrib.isSTMeetModular`, `IsSTJoinDistrib.isSTJoinModular`,
  `IsSTDistrib.isSTModular`, `pentagonN5_isSTModular_example`: implication from
  $ST$-distributivity to $ST$-modularity and the resulting $\mathbf{N}_5$ witness.
- `counterexLattice_isSTModular_not_distrib`, `counterexLattice_isSTJoinModular_not_meet`,
  `counterexLattice_isSTModular_not_symm`: separation counterexamples on the seven-element lattice
  `CounterexLattice` showing that $ST$-modularity does not imply $ST$-distributivity, $ST$-meet
  and $ST$-join modularity are inequivalent, and `(S, T)` is ordered.
- `ConvexSet`, `EuclideanConvexSet`, `convexSet_not_isModularLattice`,
  `euclideanConvexSet_not_isModularLattice`: the complete lattice of convex subsets ordered by
  inclusion (`⊓` as intersection, `⊔` as convex hull of the union) and its non-modularity in
  nontrivial real vector spaces and `ℝ^d` (`1 ≤ d`).
- `affine_inter_convexHull_union`, `euclidean_affine_inter_convexHull_union`, `affineConvexSets`,
  `convexSet_isSTMeetModular_affine`, `euclideanConvexSet_isSTMeetModular_affine`,
  `convexSet_not_isSTJoinModular_affine`, `convexSet_not_isSTModular_affine`: the affine
  intersection identity `A ∩ \mathrm{conv}(B ∪ C) = \mathrm{conv}((A ∩ B) ∪ C)` for `C ⊆ A`,
  resulting $ST$-meet modularity of `ConvexSet E` with respect to `S = affineConvexSets E` and
  `T = Set.univ`, and sharpness showing failure of $ST$-join modularity.
- `IsSupportingHyperplaneFace`, `IsPolytopeVertex`, `IsSupportingHyperplaneVertex`,
  `hyperplane_inter_convexHull_eq_of_subset_supportingHalfspace`,
  `polytope_supportingHyperplaneFaces_finite_and_isPolytope`,
  `polytope_faces_finite_and_isPolytope`,
  `polytope_eq_convexHull_supportingHyperplaneVertices`,
  `polytope_eq_convexHull_vertices`: supporting-hyperplane faces and vertices, equivalence bridges
  to `Convex.IsFace` and `Convex.IsKFace P 0`, and proofs via $ST$-meet modularity and geometric
  Hahn–Banach separation that every convex polytope has finitely many faces, each face is a convex
  polytope, and every convex polytope equals the convex hull of its vertices, together with a
  concrete two-dimensional triangle witness `standardTriangle2D`.

## Source correspondence

In `ST-distr_and_ST-mod_paper_v3.tex` (`arXiv:2312.03098v1`):
- Subsection 3.1 (`\label{basic-def-st-mod}`, lines 1206–1340):
  - Definition of $ST$-meet, $ST$-join, and $ST$-modular lattices (lines 1212–1228) and line 1250:
    `IsSTMeetModular`, `IsSTJoinModular`, `IsSTModular`,
    `isModularLattice_iff_isSTMeetModular_univ`, `isModularLattice_iff_isSTJoinModular_univ`,
    `isModularLattice_iff_isSTModular_univ`.
  - Proposition 8 (`\label{st-distr-implies-mod}`, lines 1252–1271):
    `IsSTMeetDistrib.isSTMeetModular`, `IsSTJoinDistrib.isSTJoinModular`,
    `IsSTDistrib.isSTModular`, `pentagonN5_isSTModular_example`.
  - Figure 10 and Examples 9–11 (`\label{st-mod-not-st-distr}`, lines 1273–1340):
    `counterexLattice_isSTModular_not_distrib`, `counterexLattice_isSTJoinModular_not_meet`,
    `counterexLattice_isSTModular_not_symm`.
- Subsection 3.2 (`\label{conv_app}`, lines 1341–1450):
  - Definition of the lattice of convex sets and non-modularity (lines 1347–1355):
    `ConvexSet`, `EuclideanConvexSet`, `convexSet_not_isModularLattice`,
    `euclideanConvexSet_not_isModularLattice`.
  - Proposition 9 (`\label{conv_hull_ident}`, lines 1359–1377):
    `affine_inter_convexHull_union`, `euclidean_affine_inter_convexHull_union`.
  - Corollary 2 (lines 1383–1388): `affineConvexSets`, `convexSet_isSTMeetModular_affine`,
    `euclideanConvexSet_isSTMeetModular_affine`, `convexSet_not_isSTJoinModular_affine`.
  - Polytope faces and vertices, Theorem 2 (lines 1394–1420), and Theorem 3 (lines 1422–1447):
    `IsSupportingHyperplaneFace`, `IsPolytopeVertex`, `IsSupportingHyperplaneVertex`,
    `hyperplane_inter_convexHull_eq_of_subset_supportingHalfspace`,
    `polytope_supportingHyperplaneFaces_finite_and_isPolytope`,
    `polytope_faces_finite_and_isPolytope`,
    `polytope_eq_convexHull_supportingHyperplaneVertices`, `polytope_eq_convexHull_vertices`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_03098

/-! ### 1. Basic Definitions and Examples of $ST$-Modular Lattices (Subsection 3.1) -/

section BasicSTModular
variable {L : Type*} [Lattice L]

/-- A lattice `L` is $ST$-meet modular with respect to subsets `S, T : Set L` if for all `s ∈ S`
and `t₁, t₂ ∈ T` with `t₂ ≤ s`, the modular identity `s ⊓ (t₁ ⊔ t₂) = (s ⊓ t₁) ⊔ t₂` holds. -/
def IsSTMeetModular (S T : Set L) : Prop :=
  ∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₂ ≤ s → s ⊓ (t₁ ⊔ t₂) = (s ⊓ t₁) ⊔ t₂

/-- Definitional equality for `IsSTMeetModular`. -/
theorem isSTMeetModular_def (S T : Set L) :
    IsSTMeetModular S T =
      (∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₂ ≤ s → s ⊓ (t₁ ⊔ t₂) = (s ⊓ t₁) ⊔ t₂) := rfl

/-- Pointwise characterization of `IsSTMeetModular`. -/
@[simp, grind =] theorem isSTMeetModular_iff {S T : Set L} :
    IsSTMeetModular S T ↔
      ∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₂ ≤ s → s ⊓ (t₁ ⊔ t₂) = (s ⊓ t₁) ⊔ t₂ := Iff.rfl

/-- A lattice `L` is $ST$-join modular with respect to subsets `S, T : Set L` if for all `s ∈ S`
and `t₁, t₂ ∈ T` with `s ≤ t₂`, the modular identity `s ⊔ (t₁ ⊓ t₂) = (s ⊔ t₁) ⊓ t₂` holds. -/
def IsSTJoinModular (S T : Set L) : Prop :=
  ∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s ≤ t₂ → s ⊔ (t₁ ⊓ t₂) = (s ⊔ t₁) ⊓ t₂

/-- Definitional equality for `IsSTJoinModular`. -/
theorem isSTJoinModular_def (S T : Set L) :
    IsSTJoinModular S T =
      (∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s ≤ t₂ → s ⊔ (t₁ ⊓ t₂) = (s ⊔ t₁) ⊓ t₂) := rfl

/-- Pointwise characterization of `IsSTJoinModular`. -/
@[simp, grind =] theorem isSTJoinModular_iff {S T : Set L} :
    IsSTJoinModular S T ↔
      ∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T, s ≤ t₂ → s ⊔ (t₁ ⊓ t₂) = (s ⊔ t₁) ⊓ t₂ := Iff.rfl

/-- A lattice `L` is $ST$-modular with respect to subsets `S, T : Set L` if it is both
$ST$-meet modular and $ST$-join modular. -/
def IsSTModular (S T : Set L) : Prop := IsSTMeetModular S T ∧ IsSTJoinModular S T

/-- Definitional equality for `IsSTModular`. -/
theorem isSTModular_def (S T : Set L) :
    IsSTModular S T = (IsSTMeetModular S T ∧ IsSTJoinModular S T) := rfl

/-- Conjunction characterization of `IsSTModular`. -/
@[simp, grind =] theorem isSTModular_iff {S T : Set L} :
    IsSTModular S T ↔ IsSTMeetModular S T ∧ IsSTJoinModular S T := Iff.rfl

/-- Subset anti-monotonicity of `IsSTMeetModular` in both subset arguments. -/
theorem IsSTMeetModular.mono {S₁ S₂ T₁ T₂ : Set L} (h : IsSTMeetModular S₂ T₂)
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) : IsSTMeetModular S₁ T₁ :=
  fun s hs t₁ ht₁ t₂ ht₂ hle ↦ h s (hS hs) t₁ (hT ht₁) t₂ (hT ht₂) hle

/-- Subset anti-monotonicity of `IsSTJoinModular` in both subset arguments. -/
theorem IsSTJoinModular.mono {S₁ S₂ T₁ T₂ : Set L} (h : IsSTJoinModular S₂ T₂)
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) : IsSTJoinModular S₁ T₁ :=
  fun s hs t₁ ht₁ t₂ ht₂ hle ↦ h s (hS hs) t₁ (hT ht₁) t₂ (hT ht₂) hle

/-- Subset anti-monotonicity of `IsSTModular` in both subset arguments. -/
theorem IsSTModular.mono {S₁ S₂ T₁ T₂ : Set L} (h : IsSTModular S₂ T₂)
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) : IsSTModular S₁ T₁ :=
  ⟨h.1.mono hS hT, h.2.mono hS hT⟩

/-- Every lattice is vacuously $\emptyset T$-meet modular for any subset `T`. -/
theorem isSTMeetModular_empty_left (T : Set L) : IsSTMeetModular (∅ : Set L) T :=
  fun _ h ↦ False.elim h

/-- Every lattice is vacuously $\emptyset T$-join modular for any subset `T`. -/
theorem isSTJoinModular_empty_left (T : Set L) : IsSTJoinModular (∅ : Set L) T :=
  fun _ h ↦ False.elim h

/-- Every lattice is vacuously $\emptyset T$-modular for any subset `T`. -/
theorem isSTModular_empty_left (T : Set L) : IsSTModular (∅ : Set L) T :=
  ⟨isSTMeetModular_empty_left T, isSTJoinModular_empty_left T⟩

/-- Every lattice is vacuously $S\emptyset$-meet modular for any subset `S`. -/
theorem isSTMeetModular_empty_right (S : Set L) : IsSTMeetModular S (∅ : Set L) :=
  fun _ _ _ h ↦ False.elim h

/-- Every lattice is vacuously $S\emptyset$-join modular for any subset `S`. -/
theorem isSTJoinModular_empty_right (S : Set L) : IsSTJoinModular S (∅ : Set L) :=
  fun _ _ _ h ↦ False.elim h

/-- Every lattice is vacuously $S\emptyset$-modular for any subset `S`. -/
theorem isSTModular_empty_right (S : Set L) : IsSTModular S (∅ : Set L) :=
  ⟨isSTMeetModular_empty_right S, isSTJoinModular_empty_right S⟩

/-- Under order duality `Lᵒᵈ`, $ST$-meet modularity swaps with $ST$-join modularity. -/
theorem isSTMeetModular_dual_iff {S T : Set L} :
    IsSTMeetModular (OrderDual.ofDual ⁻¹' S) (OrderDual.ofDual ⁻¹' T) ↔ IsSTJoinModular S T :=
  Iff.rfl

/-- Under order duality `Lᵒᵈ`, $ST$-join modularity swaps with $ST$-meet modularity. -/
theorem isSTJoinModular_dual_iff {S T : Set L} :
    IsSTJoinModular (OrderDual.ofDual ⁻¹' S) (OrderDual.ofDual ⁻¹' T) ↔ IsSTMeetModular S T :=
  Iff.rfl

/-- Preservation and reflection of $ST$-modularity on the dual lattice `Lᵒᵈ`. -/
theorem isSTModular_dual_iff {S T : Set L} :
    IsSTModular (OrderDual.ofDual ⁻¹' S) (OrderDual.ofDual ⁻¹' T) ↔ IsSTModular S T :=
  and_comm

/-- A lattice `L` is modular (`IsModularLattice L`) if and only if `L` is $LL$-meet modular
(`IsSTMeetModular Set.univ Set.univ`). -/
theorem isModularLattice_iff_isSTMeetModular_univ :
    IsModularLattice L ↔ IsSTMeetModular (Set.univ : Set L) Set.univ := by
  refine ⟨fun h s _ t₁ _ t₂ _ hle ↦ (@inf_sup_assoc_of_le L _ h _ t₁ _ hle).symm, fun h ↦ ⟨?_⟩⟩
  intro x y z hxz
  have heq := h z trivial y trivial x trivial hxz
  rw [inf_comm z (y ⊔ x), sup_comm y x, inf_comm z y, sup_comm (y ⊓ z) x] at heq
  exact heq.le

/-- A lattice `L` is modular (`IsModularLattice L`) if and only if `L` is $LL$-join modular
(`IsSTJoinModular Set.univ Set.univ`). -/
theorem isModularLattice_iff_isSTJoinModular_univ :
    IsModularLattice L ↔ IsSTJoinModular (Set.univ : Set L) Set.univ := by
  refine ⟨fun h s _ t₁ _ t₂ _ hle ↦ (@sup_inf_assoc_of_le L _ h _ t₁ _ hle).symm, fun h ↦ ⟨?_⟩⟩
  intro x y z hxz
  exact (h x trivial y trivial z trivial hxz).symm.le

/-- A lattice `L` is modular (`IsModularLattice L`) if and only if `L` is $LL$-modular
(`IsSTModular Set.univ Set.univ`). -/
theorem isModularLattice_iff_isSTModular_univ :
    IsModularLattice L ↔ IsSTModular (Set.univ : Set L) Set.univ :=
  ⟨fun h ↦ ⟨isModularLattice_iff_isSTMeetModular_univ.mp h,
      isModularLattice_iff_isSTJoinModular_univ.mp h⟩,
    fun h ↦ isModularLattice_iff_isSTMeetModular_univ.mpr h.1⟩

/-- Every modular lattice is $ST$-modular for all subsets `S, T : Set L`. -/
theorem isSTModular_of_isModularLattice [IsModularLattice L] (S T : Set L) : IsSTModular S T :=
  (isModularLattice_iff_isSTModular_univ.mp ‹_›).mono (Set.subset_univ S) (Set.subset_univ T)

/-- Every $ST$-meet distributive lattice is $ST$-meet modular: when `t₂ ≤ s`, `s ⊓ t₂ = t₂`, so
`s ⊓ (t₁ ⊔ t₂) = (s ⊓ t₁) ⊔ (s ⊓ t₂) = (s ⊓ t₁) ⊔ t₂`. -/
theorem IsSTMeetDistrib.isSTMeetModular {S T : Set L} (h : IsSTMeetDistrib S T) :
    IsSTMeetModular S T := by
  intro s hs t₁ ht₁ t₂ ht₂ hle
  rw [h s hs t₁ ht₁ t₂ ht₂, inf_eq_right.mpr hle]

/-- Every $ST$-join distributive lattice is $ST$-join modular: when `s ≤ t₂`, `s ⊔ t₂ = t₂`, so
`s ⊔ (t₁ ⊓ t₂) = (s ⊔ t₁) ⊓ (s ⊔ t₂) = (s ⊔ t₁) ⊓ t₂`. -/
theorem IsSTJoinDistrib.isSTJoinModular {S T : Set L} (h : IsSTJoinDistrib S T) :
    IsSTJoinModular S T := by
  intro s hs t₁ ht₁ t₂ ht₂ hle
  rw [h s hs t₁ ht₁ t₂ ht₂, sup_eq_right.mpr hle]

/-- Every $ST$-distributive lattice is $ST$-modular. -/
theorem IsSTDistrib.isSTModular {S T : Set L} (h : IsSTDistrib S T) : IsSTModular S T :=
  ⟨h.1.isSTMeetModular, h.2.isSTJoinModular⟩

/-- Every lattice is $S\{t\}$-modular for any subset `S` and singleton `{t}`. -/
theorem isSTModular_singleton_right (S : Set L) (t : L) : IsSTModular S ({t} : Set L) :=
  (isSTDistrib_singleton_right S t).isSTModular

end BasicSTModular

section CounterexExamples

/-- In the non-modular pentagon lattice `PentagonN5`, the $ST$-distributive pair `S = {.b, .a}`
and `T = {.c, .bot}` is also $ST$-modular. -/
theorem pentagonN5_isSTModular_example :
    IsSTModular ({.b, .a} : Set PentagonN5) {.c, .bot} :=
  pentagonN5_isSTDistrib_example.isSTModular

/-- In `CounterexLattice`, `S = {.b, .d}` and `T = {.a, .c}` make the lattice $ST$-modular but
not $ST$-distributive, showing that the class of $ST$-modular lattices strictly extends that of
$ST$-distributive lattices. -/
theorem counterexLattice_isSTModular_not_distrib :
    IsSTModular ({.b, .d} : Set CounterexLattice) {.a, .c} ∧
      ¬ IsSTDistrib ({.b, .d} : Set CounterexLattice) {.a, .c} := by
  refine ⟨⟨?_, ?_⟩, fun h ↦ absurd (h.1 .b (Or.inl rfl) .a (Or.inl rfl) .c (Or.inr rfl))
    (by decide)⟩
  · rintro s (rfl | rfl) t₁ (rfl | rfl) t₂ (rfl | rfl) <;> decide
  · rintro s (rfl | rfl) t₁ (rfl | rfl) t₂ (rfl | rfl) <;> decide

/-- In `CounterexLattice`, `S = {⊥, .b}` and `T = {.c, .d}` make the lattice $ST$-join modular
but not $ST$-meet modular, showing that `IsSTMeetModular` and `IsSTJoinModular` are
inequivalent. -/
theorem counterexLattice_isSTJoinModular_not_meet :
    IsSTJoinModular ({⊥, .b} : Set CounterexLattice) {.c, .d} ∧
      ¬ IsSTMeetModular ({⊥, .b} : Set CounterexLattice) {.c, .d} := by
  refine ⟨?_, fun h ↦ absurd
    (h .b (Or.inr rfl) .c (Or.inl rfl) .d (Or.inr rfl) (by decide)) (by decide)⟩
  rintro s (rfl | rfl) t₁ (rfl | rfl) t₂ (rfl | rfl) <;> decide

/-- In `CounterexLattice`, `S = {.b, .c}` and `T = {.a, .d}` make the lattice $ST$-modular while
failing $TS$-modularity, showing that `(S, T)` is an ordered pair for $ST$-modularity. -/
theorem counterexLattice_isSTModular_not_symm :
    IsSTModular ({.b, .c} : Set CounterexLattice) {.a, .d} ∧
      ¬ IsSTModular ({.a, .d} : Set CounterexLattice) {.b, .c} := by
  refine ⟨⟨?_, ?_⟩, fun h ↦ absurd
    (h.2 .d (Or.inr rfl) .c (Or.inr rfl) .b (Or.inl rfl) (by decide)) (by decide)⟩
  · rintro s (rfl | rfl) t₁ (rfl | rfl) t₂ (rfl | rfl) <;> decide
  · rintro s (rfl | rfl) t₁ (rfl | rfl) t₂ (rfl | rfl) <;> decide

end CounterexExamples

/-! ### 2. The Lattice of Convex Sets and Non-Modularity (Subsection 3.2) -/

/-- The lattice of convex subsets of a real vector space `E`, ordered by set inclusion with
set intersection `A ∩ B` as meet and convex hull `\mathrm{conv}(A ∪ B)` as join. -/
structure ConvexSet (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- Underlying subset of `E`. -/
  carrier : Set E
  /-- Proof that `carrier` is convex over `ℝ`. -/
  convex' : Convex ℝ carrier

namespace ConvexSet
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `SetLike` coercion sending an element of `ConvexSet E` to its underlying subset of `E`. -/
instance instSetLike : SetLike (ConvexSet E) E where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Pointwise extensionality for `ConvexSet E`. -/
@[ext] theorem ext {A B : ConvexSet E} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  SetLike.ext h

/-- Every `A : ConvexSet E` is convex over `ℝ`. -/
protected theorem convex (A : ConvexSet E) : Convex ℝ (A : Set E) := A.convex'

/-- Underlying `.carrier` projection coincides with the `SetLike` coercion. -/
theorem carrier_eq_coe (A : ConvexSet E) : A.carrier = (A : Set E) := rfl

@[simp] theorem mem_carrier {A : ConvexSet E} {x : E} : x ∈ A.carrier ↔ x ∈ A := Iff.rfl

@[simp, norm_cast] theorem coe_mk (s : Set E) (hs : Convex ℝ s) :
    ((⟨s, hs⟩ : ConvexSet E) : Set E) = s := rfl

@[simp] theorem mem_mk {s : Set E} {hs : Convex ℝ s} {x : E} :
    x ∈ (⟨s, hs⟩ : ConvexSet E) ↔ x ∈ s := Iff.rfl

/-- Partial order on `ConvexSet E` induced by set inclusion. -/
instance instPartialOrder : PartialOrder (ConvexSet E) :=
  PartialOrder.ofSetLike (ConvexSet E)

/-- Characterization of the order on `ConvexSet E` as set inclusion. -/
theorem le_iff_subset {A B : ConvexSet E} : A ≤ B ↔ (A : Set E) ⊆ B := Iff.rfl

/-- Binary join on `ConvexSet E` given by the convex hull of the union. -/
instance instMax : Max (ConvexSet E) where
  max A B := ⟨convexHull ℝ ((A : Set E) ∪ B), by exact convex_convexHull ℝ _⟩

/-- Binary meet on `ConvexSet E` given by set intersection. -/
instance instMin : Min (ConvexSet E) where
  min A B := ⟨(A : Set E) ∩ B, by exact A.convex.inter B.convex⟩

/-- Least element `∅` of `ConvexSet E`. -/
instance instBot : Bot (ConvexSet E) where
  bot := ⟨∅, by exact convex_empty⟩

/-- Greatest element `Set.univ` of `ConvexSet E`. -/
instance instTop : Top (ConvexSet E) where
  top := ⟨Set.univ, by exact convex_univ⟩

/-- Arbitrary supremum on `ConvexSet E` given by the convex hull of the set union. -/
instance instSupSet : SupSet (ConvexSet E) where
  sSup 𝒜 := ⟨convexHull ℝ (⋃ A ∈ 𝒜, (A : Set E)), by exact convex_convexHull ℝ _⟩

/-- Arbitrary infimum on `ConvexSet E` given by set-theoretic intersection. -/
instance instInfSet : InfSet (ConvexSet E) where
  sInf 𝒜 := ⟨⋂ A ∈ 𝒜, (A : Set E), by exact convex_iInter₂ fun A _ ↦ A.convex⟩

@[simp] theorem coe_sup (A B : ConvexSet E) :
    ((A ⊔ B : ConvexSet E) : Set E) = convexHull ℝ ((A : Set E) ∪ B) := rfl

@[simp, norm_cast] theorem coe_inf (A B : ConvexSet E) :
    ((A ⊓ B : ConvexSet E) : Set E) = (A : Set E) ∩ B := rfl

@[simp, norm_cast] theorem coe_bot : ((⊥ : ConvexSet E) : Set E) = ∅ := rfl

@[simp, norm_cast] theorem coe_top : ((⊤ : ConvexSet E) : Set E) = Set.univ := rfl

@[simp] theorem coe_sSup (𝒜 : Set (ConvexSet E)) :
    ((sSup 𝒜 : ConvexSet E) : Set E) = convexHull ℝ (⋃ A ∈ 𝒜, (A : Set E)) := rfl

@[simp, norm_cast] theorem coe_sInf (𝒜 : Set (ConvexSet E)) :
    ((sInf 𝒜 : ConvexSet E) : Set E) = ⋂ A ∈ 𝒜, (A : Set E) := rfl

/-- Complete lattice structure on `ConvexSet E` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (ConvexSet E) where
  __ := instPartialOrder
  sup := (· ⊔ ·)
  le_sup_left _ _ := Set.subset_union_left.trans (subset_convexHull ℝ _)
  le_sup_right _ _ := Set.subset_union_right.trans (subset_convexHull ℝ _)
  sup_le _ _ C hAC hBC := convexHull_min (Set.union_subset hAC hBC) C.convex
  inf := (· ⊓ ·)
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ hAB hAC := Set.subset_inter hAB hAC
  sSup := sSup
  isLUB_sSup _ :=
    ⟨fun _ hA ↦ (Set.subset_biUnion_of_mem hA).trans (subset_convexHull ℝ _),
      fun B hB ↦ convexHull_min (Set.iUnion₂_subset hB) B.convex⟩
  sInf := sInf
  isGLB_sInf _ :=
    ⟨fun _ hA ↦ Set.biInter_subset_of_mem hA, fun _ hB ↦ Set.subset_iInter₂ hB⟩
  top := ⊤
  le_top _ := Set.subset_univ _
  bot := ⊥
  bot_le _ := Set.empty_subset _

/-- An affine subspace of `E` viewed as an element of `ConvexSet E`. -/
def ofAffineSubspace (H : AffineSubspace ℝ E) : ConvexSet E :=
  ⟨(H : Set E), by exact H.convex⟩

@[simp] theorem coe_ofAffineSubspace (H : AffineSubspace ℝ E) :
    ((ofAffineSubspace H : ConvexSet E) : Set E) = (H : Set E) := rfl

@[simp] theorem mem_ofAffineSubspace_iff {H : AffineSubspace ℝ E} {x : E} :
    x ∈ ofAffineSubspace H ↔ x ∈ H := Iff.rfl

end ConvexSet

/-- The lattice of convex subsets of Euclidean space `ℝ^d` (`EuclideanSpace ℝ (Fin d)`). -/
abbrev EuclideanConvexSet (d : ℕ) : Type := ConvexSet (EuclideanSpace ℝ (Fin d))

private lemma two_smul_notMem_segment_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : E} (hv : v ≠ 0) : (2 : ℝ) • v ∉ segment ℝ (0 : E) v := by
  rintro ⟨a, b, ha, hb, hab, heq⟩
  rw [smul_zero, zero_add] at heq
  have hsub : (b - 2) • v = 0 := by rw [sub_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with hb2 | rfl
  · linarith
  · exact hv rfl

/-- Over any nontrivial real vector space `E`, the lattice `ConvexSet E` is not modular: for
`v ≠ 0`, `A = segment ℝ 0 v`, `B = {2 • v}`, and `C = {0}`, one has `C ≤ A` while
`A ⊓ (B ⊔ C)` contains `v` whereas `(A ⊓ B) ⊔ C = {0}`. -/
theorem convexSet_not_isModularLattice {E : Type*} [AddCommGroup E] [Module ℝ E] [Nontrivial E] :
    ¬ IsModularLattice (ConvexSet E) := by
  intro hmod
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let A : ConvexSet E := ⟨segment ℝ 0 v, by exact convex_segment 0 v⟩
  let B : ConvexSet E := ⟨{(2 : ℝ) • v}, by exact convex_singleton _⟩
  let C : ConvexSet E := ⟨{0}, by exact convex_singleton 0⟩
  have hCA : C ≤ A := Set.singleton_subset_iff.mpr (left_mem_segment ℝ 0 v)
  have hmod_eq : A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ C :=
    (@inf_sup_assoc_of_le (ConvexSet E) _ hmod A B C hCA).symm
  have hAB_empty : (A : Set E) ∩ B = ∅ := by
    ext x; simp only [A, B, ConvexSet.coe_mk, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, rfl⟩
    exact two_smul_notMem_segment_zero hv hx
  have hv_lhs : v ∈ ((A ⊓ (B ⊔ C) : ConvexSet E) : Set E) := by
    refine ⟨right_mem_segment ℝ 0 v, ?_⟩
    have hv_seg : v ∈ segment ℝ ((2 : ℝ) • v) (0 : E) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [smul_smul]⟩
    exact segment_subset_convexHull (Set.mem_union_left _ rfl) (Set.mem_union_right _ rfl) hv_seg
  rw [hmod_eq, ConvexSet.coe_sup, ConvexSet.coe_inf, hAB_empty, Set.empty_union,
    show (C : Set E) = {0} from rfl, convexHull_singleton, Set.mem_singleton_iff] at hv_lhs
  exact hv hv_lhs

/-- For every `d ≥ 1`, the lattice `EuclideanConvexSet d` of convex subsets of `ℝ^d` is not
modular. -/
theorem euclideanConvexSet_not_isModularLattice {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsModularLattice (EuclideanConvexSet d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact convexSet_not_isModularLattice

/-! ### 3. Intersection of an Affine Set and a Convex Hull, and $ST$-Meet Modularity -/

/-- If `A` is an affine subspace of a real vector space `E`, `B` and `C` are convex subsets of `E`,
and `C ⊆ A`, then `(A : Set E) ∩ \mathrm{conv}(B ∪ C) = \mathrm{conv}(((A : Set E) ∩ B) ∪ C)`. -/
theorem affine_inter_convexHull_union {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : AffineSubspace ℝ E) {B C : Set E} (hB : Convex ℝ B) (hC : Convex ℝ C)
    (hCA : C ⊆ (A : Set E)) :
    (A : Set E) ∩ convexHull ℝ (B ∪ C) = convexHull ℝ (((A : Set E) ∩ B) ∪ C) := by
  refine Set.Subset.antisymm ?_ ?_
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · simp only [Set.empty_union, Set.inter_empty, hC.convexHull_eq]
      exact Set.inter_subset_right
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · simp only [Set.union_empty, hB.convexHull_eq, (A.convex.inter hB).convexHull_eq]
      exact Set.Subset.rfl
    rintro x ⟨hxA, hx⟩
    rw [hB.convexHull_union hC hBne hCne, mem_convexJoin] at hx
    obtain ⟨b, hbB, c, hcC, hx_seg⟩ := hx
    have hx_seg' : x ∈ segment ℝ b c := hx_seg
    rw [segment_eq_image_lineMap] at hx_seg
    obtain ⟨α, ⟨hα0, hα1⟩, hline⟩ := hx_seg
    rcases eq_or_lt_of_le hα0 with rfl | hα0_pos
    · simp only [AffineMap.lineMap_apply_zero] at hline
      subst hline
      exact subset_convexHull ℝ _ (Set.mem_union_left _ ⟨hxA, hbB⟩)
    rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
    · simp only [AffineMap.lineMap_apply_one] at hline
      subst hline
      exact subset_convexHull ℝ _ (Set.mem_union_right _ hcC)
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1_lt.ne'
    have hb_eq : b = AffineMap.lineMap x c (-α / (1 - α)) := by
      rw [← hline, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      simp only [smul_add, smul_smul]
      have hc1 : (1 - -α / (1 - α)) * (1 - α) = 1 := by field_simp; ring
      have hc2 : (1 - -α / (1 - α)) * α + -α / (1 - α) = 0 := by field_simp; ring
      rw [add_assoc, ← add_smul, hc1, hc2, one_smul, zero_smul, add_zero]
    have hbA : b ∈ (A : Set E) := by
      rw [hb_eq]
      exact AffineMap.lineMap_mem (-α / (1 - α)) hxA (hCA hcC)
    have hbAB : b ∈ ((A : Set E) ∩ B) ∪ C := Set.mem_union_left C ⟨hbA, hbB⟩
    have hcAB : c ∈ ((A : Set E) ∩ B) ∪ C := Set.mem_union_right ((A : Set E) ∩ B) hcC
    exact segment_subset_convexHull hbAB hcAB hx_seg'
  · refine convexHull_min (Set.union_subset ?_ ?_) (A.convex.inter (convex_convexHull ℝ (B ∪ C)))
    · exact Set.inter_subset_inter_right _ (Set.subset_union_left.trans (subset_convexHull ℝ _))
    · exact Set.subset_inter hCA (Set.subset_union_right.trans (subset_convexHull ℝ _))

/-- Specialization of `affine_inter_convexHull_union` to Euclidean space `ℝ^d`. -/
theorem euclidean_affine_inter_convexHull_union {d : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    {B C : Set (EuclideanSpace ℝ (Fin d))} (hB : Convex ℝ B) (hC : Convex ℝ C)
    (hCA : C ⊆ (A : Set (EuclideanSpace ℝ (Fin d)))) :
    (A : Set (EuclideanSpace ℝ (Fin d))) ∩ convexHull ℝ (B ∪ C) =
      convexHull ℝ (((A : Set (EuclideanSpace ℝ (Fin d))) ∩ B) ∪ C) :=
  affine_inter_convexHull_union A hB hC hCA

/-- The subset `S ⊆ ConvexSet E` consisting of all affine subspaces of `E` viewed as convex sets. -/
def affineConvexSets (E : Type*) [AddCommGroup E] [Module ℝ E] : Set (ConvexSet E) :=
  {A : ConvexSet E | ∃ H : AffineSubspace ℝ E, (H : Set E) = A}

/-- Definitional equality for `affineConvexSets`. -/
theorem affineConvexSets_def (E : Type*) [AddCommGroup E] [Module ℝ E] :
    affineConvexSets E = {A : ConvexSet E | ∃ H : AffineSubspace ℝ E, (H : Set E) = A} := rfl

/-- Membership characterization for `affineConvexSets E`. -/
@[simp, grind =] theorem mem_affineConvexSets_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : ConvexSet E} :
    A ∈ affineConvexSets E ↔ ∃ H : AffineSubspace ℝ E, (H : Set E) = A := Iff.rfl

/-- Every `ConvexSet.ofAffineSubspace H` belongs to `affineConvexSets E`. -/
theorem ConvexSet.ofAffineSubspace_mem_affineConvexSets {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : AffineSubspace ℝ E) : ConvexSet.ofAffineSubspace H ∈ affineConvexSets E :=
  ⟨H, rfl⟩

/-- The lattice `ConvexSet E` of convex subsets of a real vector space `E` is $ST$-meet modular
with respect to `S = affineConvexSets E` and `T = Set.univ`. -/
theorem convexSet_isSTMeetModular_affine (E : Type*) [AddCommGroup E] [Module ℝ E] :
    IsSTMeetModular (affineConvexSets E) (Set.univ : Set (ConvexSet E)) := by
  rintro A ⟨H, hH⟩ B _ C _ hCA
  apply SetLike.coe_injective
  simp only [ConvexSet.coe_inf, ConvexSet.coe_sup, ← hH]
  exact affine_inter_convexHull_union H B.convex C.convex (hH.symm ▸ hCA)

/-- In Euclidean space `ℝ^d`, the lattice `EuclideanConvexSet d` of convex sets is $ST$-meet
modular with respect to `S = affineConvexSets (EuclideanSpace ℝ (Fin d))` and `T = Set.univ`. -/
theorem euclideanConvexSet_isSTMeetModular_affine (d : ℕ) :
    IsSTMeetModular (affineConvexSets (EuclideanSpace ℝ (Fin d))) Set.univ :=
  convexSet_isSTMeetModular_affine (EuclideanSpace ℝ (Fin d))

/-- Sharpness of $ST$-meet modularity in `ConvexSet E`: over any nontrivial real vector space `E`,
`ConvexSet E` fails to be $ST$-join modular for `S = affineConvexSets E` and `T = Set.univ`. -/
theorem convexSet_not_isSTJoinModular_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] :
    ¬ IsSTJoinModular (affineConvexSets E) (Set.univ : Set (ConvexSet E)) := by
  intro hjoin
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let H₀ : AffineSubspace ℝ E :=
    { carrier := {0}
      smul_vsub_vadd_mem' := by rintro c _ _ _ rfl rfl rfl; simp }
  let A : ConvexSet E := ConvexSet.ofAffineSubspace H₀
  let B : ConvexSet E := ⟨{(2 : ℝ) • v}, by exact convex_singleton _⟩
  let C : ConvexSet E := ⟨segment ℝ 0 v, by exact convex_segment 0 v⟩
  have hAC : A ≤ C := Set.singleton_subset_iff.mpr (left_mem_segment ℝ 0 v)
  have heq := hjoin A ⟨H₀, rfl⟩ B trivial C trivial hAC
  have hBC_empty : (B : Set E) ∩ C = ∅ := by
    ext x; simp only [B, C, ConvexSet.coe_mk, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hx⟩
    exact two_smul_notMem_segment_zero hv hx
  have hv_rhs : v ∈ (((A ⊔ B) ⊓ C : ConvexSet E) : Set E) := by
    refine ⟨?_, right_mem_segment ℝ 0 v⟩
    have hv_seg : v ∈ segment ℝ (0 : E) ((2 : ℝ) • v) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [smul_smul]⟩
    exact segment_subset_convexHull
      (Set.mem_union_left _ (show (0 : E) ∈ (A : Set E) from rfl))
      (Set.mem_union_right _ rfl) hv_seg
  rw [← heq, ConvexSet.coe_sup, ConvexSet.coe_inf, hBC_empty, Set.union_empty,
    show (A : Set E) = {0} from rfl, convexHull_singleton, Set.mem_singleton_iff] at hv_rhs
  exact hv hv_rhs

/-- Over any nontrivial real vector space `E`, `ConvexSet E` is not full $ST$-modular for
`S = affineConvexSets E` and `T = Set.univ`. -/
theorem convexSet_not_isSTModular_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] :
    ¬ IsSTModular (affineConvexSets E) (Set.univ : Set (ConvexSet E)) :=
  fun h ↦ convexSet_not_isSTJoinModular_affine h.2

/-- For every `d ≥ 1`, `EuclideanConvexSet d` is not $ST$-join modular for
`S = affineConvexSets (EuclideanSpace ℝ (Fin d))` and `T = Set.univ`. -/
theorem euclideanConvexSet_not_isSTJoinModular_affine {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsSTJoinModular (affineConvexSets (EuclideanSpace ℝ (Fin d))) Set.univ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact convexSet_not_isSTJoinModular_affine

/-- For every `d ≥ 1`, `EuclideanConvexSet d` is not full $ST$-modular for
`S = affineConvexSets (EuclideanSpace ℝ (Fin d))` and `T = Set.univ`. -/
theorem euclideanConvexSet_not_isSTModular_affine {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsSTModular (affineConvexSets (EuclideanSpace ℝ (Fin d))) Set.univ :=
  fun h ↦ euclideanConvexSet_not_isSTJoinModular_affine hd h.2

/-! ### 4. Supporting-Hyperplane Faces, Vertices, and Polytope Theorems -/

section SupportingHyperplaneDefs
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A subset `F` is a supporting-hyperplane face of `P` if there exist a nonzero continuous linear
functional `f : StrongDual ℝ E` and `c : ℝ` such that `P` lies in the closed half-space
`f.supportingHalfspace c = {x | f x ≤ c}` and `F = P ∩ {x | f x = c}`. Note that negating `(f, c)`
to `(-f, -c)` covers both half-space orientations of the hyperplane `{x | f x = c}`. -/
def IsSupportingHyperplaneFace (P F : Set E) : Prop :=
  ∃ (f : StrongDual ℝ E) (c : ℝ),
    f ≠ 0 ∧ P ⊆ f.supportingHalfspace c ∧ F = P ∩ {x | f x = c}

/-- Definitional equality for `IsSupportingHyperplaneFace`. -/
theorem isSupportingHyperplaneFace_def (P F : Set E) :
    IsSupportingHyperplaneFace P F =
      (∃ (f : StrongDual ℝ E) (c : ℝ),
        f ≠ 0 ∧ P ⊆ f.supportingHalfspace c ∧ F = P ∩ {x | f x = c}) := rfl

/-- Existential characterization of `IsSupportingHyperplaneFace`. -/
@[simp, grind =] theorem isSupportingHyperplaneFace_iff {P F : Set E} :
    IsSupportingHyperplaneFace P F ↔
      ∃ (f : StrongDual ℝ E) (c : ℝ),
        f ≠ 0 ∧ P ⊆ f.supportingHalfspace c ∧ F = P ∩ {x | f x = c} := Iff.rfl

/-- In a topological vector space, `{x | f x = c}` for `f ≠ 0` is the frontier of
`f.supportingHalfspace c`, so `IsSupportingHyperplaneFace` equivalently cuts out `F` by
`frontier (f.supportingHalfspace c)`. -/
theorem isSupportingHyperplaneFace_iff_frontier [ContinuousAdd E] [ContinuousSMul ℝ E]
    {P F : Set E} :
    IsSupportingHyperplaneFace P F ↔
      ∃ (f : StrongDual ℝ E) (c : ℝ),
        f ≠ 0 ∧ P ⊆ f.supportingHalfspace c ∧ F = P ∩ frontier (f.supportingHalfspace c) := by
  refine exists_congr fun f ↦ exists_congr fun c ↦ and_congr_right fun hf ↦
    and_congr_right fun _ ↦ ?_
  rw [ContinuousLinearMap.frontier_supportingHalfspace hf c]

/-- Every supporting-hyperplane face of `P` is a subset of `P`. -/
theorem IsSupportingHyperplaneFace.subset {P F : Set E} (hF : IsSupportingHyperplaneFace P F) :
    F ⊆ P := by
  obtain ⟨_, _, _, _, rfl⟩ := hF
  exact Set.inter_subset_left

/-- Every supporting-hyperplane face of `P` is an exposed face (`Convex.IsFace P F`). -/
theorem IsSupportingHyperplaneFace.isFace {P F : Set E} (hF : IsSupportingHyperplaneFace P F) :
    Convex.IsFace P F := by
  rintro ⟨x₀, hx₀⟩
  obtain ⟨f, c, _, hsub, rfl⟩ := hF
  refine ⟨f, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxP, hfx⟩
    exact ⟨hxP, fun y hyP ↦ hfx ▸ hsub hyP⟩
  · rintro x ⟨hxP, hmax⟩
    exact ⟨hxP, le_antisymm (hsub hxP) (hx₀.2 ▸ hmax x₀ hx₀.1)⟩

/-- Conversely, every nonempty proper exposed face (`Convex.IsFace P F` with `F.Nonempty` and
`F ≠ P`) is a supporting-hyperplane face. -/
theorem isSupportingHyperplaneFace_of_isFace_nonempty_ne {P F : Set E}
    (hF : Convex.IsFace P F) (hne : F.Nonempty) (hneP : F ≠ P) :
    IsSupportingHyperplaneFace P F := by
  obtain ⟨f, hf_eq⟩ := hF hne
  obtain ⟨x₀, hx₀⟩ := hne
  have hf_ne : f ≠ 0 := by
    rintro rfl
    exact hneP (by rw [hf_eq]; ext x; simp)
  rw [hf_eq] at hx₀
  refine ⟨f, f x₀, hf_ne, fun y hyP ↦ hx₀.2 y hyP, ?_⟩
  rw [hf_eq]
  ext x
  exact and_congr_right fun hxP ↦
    ⟨fun hmax ↦ le_antisymm (hx₀.2 x hxP) (hmax x₀ hx₀.1), fun heq y hyP ↦ heq ▸ hx₀.2 y hyP⟩

/-- For any nonempty proper subset `F` of `P`, `IsSupportingHyperplaneFace P F` and
`Convex.IsFace P F` coincide. -/
theorem isSupportingHyperplaneFace_iff_isFace_of_nonempty_ne {P F : Set E}
    (hne : F.Nonempty) (hneP : F ≠ P) :
    IsSupportingHyperplaneFace P F ↔ Convex.IsFace P F :=
  ⟨IsSupportingHyperplaneFace.isFace, fun hF ↦
    isSupportingHyperplaneFace_of_isFace_nonempty_ne hF hne hneP⟩

/-- A point `v : E` is a vertex of `P` in the graded-face sense if `{v}` is a `0`-dimensional
exposed face (`Convex.IsKFace P 0 {v}`). -/
def IsPolytopeVertex (P : Set E) (v : E) : Prop :=
  Convex.IsKFace P 0 {v}

/-- Definitional equality for `IsPolytopeVertex`. -/
theorem isPolytopeVertex_def (P : Set E) (v : E) :
    IsPolytopeVertex P v = Convex.IsKFace P 0 {v} := rfl

/-- Characterization of `IsPolytopeVertex` via `Convex.IsKFace`. -/
@[simp, grind =] theorem isPolytopeVertex_iff {P : Set E} {v : E} :
    IsPolytopeVertex P v ↔ Convex.IsKFace P 0 {v} := Iff.rfl

/-- Since `{v}` is always nonempty of affine dimension `0`, `IsPolytopeVertex P v` is equivalent
to `Convex.IsFace P {v}`. -/
theorem isPolytopeVertex_iff_isFace_singleton {P : Set E} {v : E} :
    IsPolytopeVertex P v ↔ Convex.IsFace P {v} := by
  simp [IsPolytopeVertex]

/-- Every vertex `v` of `P` lies in `P`. -/
theorem IsPolytopeVertex.mem {P : Set E} {v : E} (hv : IsPolytopeVertex P v) : v ∈ P :=
  hv.1.subset (Set.mem_singleton v)

/-- A point `v : E` is a supporting-hyperplane vertex of `P` if `{v}` is a supporting-hyperplane
face of `P`. -/
def IsSupportingHyperplaneVertex (P : Set E) (v : E) : Prop :=
  IsSupportingHyperplaneFace P {v}

/-- Definitional equality for `IsSupportingHyperplaneVertex`. -/
theorem isSupportingHyperplaneVertex_def (P : Set E) (v : E) :
    IsSupportingHyperplaneVertex P v = IsSupportingHyperplaneFace P {v} := rfl

/-- Characterization of `IsSupportingHyperplaneVertex`. -/
@[simp, grind =] theorem isSupportingHyperplaneVertex_iff {P : Set E} {v : E} :
    IsSupportingHyperplaneVertex P v ↔ IsSupportingHyperplaneFace P {v} := Iff.rfl

/-- Every supporting-hyperplane vertex of `P` is a graded `0`-face vertex (`IsPolytopeVertex`) and
belongs to `P`. -/
theorem IsSupportingHyperplaneVertex.isPolytopeVertex {P : Set E} {v : E}
    (hv : IsSupportingHyperplaneVertex P v) : IsPolytopeVertex P v :=
  isPolytopeVertex_iff_isFace_singleton.mpr hv.isFace

/-- Every supporting-hyperplane vertex `v` of `P` lies in `P`. -/
theorem IsSupportingHyperplaneVertex.mem {P : Set E} {v : E}
    (hv : IsSupportingHyperplaneVertex P v) : v ∈ P :=
  hv.isPolytopeVertex.mem

/-- The affine hyperplane `{x : E | f x = c}` as an `AffineSubspace ℝ E`. -/
def hyperplaneAffineSubspace (f : StrongDual ℝ E) (c : ℝ) : AffineSubspace ℝ E where
  carrier := {x : E | f x = c}
  smul_vsub_vadd_mem' r {_ _ _} hp₁ hp₂ hp₃ := by
    change f (r • (_ - _) + _) = c
    rw [map_add, map_smul, map_sub, hp₁, hp₂, hp₃, sub_self, smul_zero, zero_add]

@[simp, norm_cast] theorem coe_hyperplaneAffineSubspace (f : StrongDual ℝ E) (c : ℝ) :
    ((hyperplaneAffineSubspace f c : AffineSubspace ℝ E) : Set E) = {x : E | f x = c} := rfl

@[simp] theorem mem_hyperplaneAffineSubspace_iff {f : StrongDual ℝ E} {c : ℝ} {x : E} :
    x ∈ hyperplaneAffineSubspace f c ↔ f x = c := Iff.rfl

/-- Core $ST$-meet-modularity key lemma: if `P = \mathrm{conv}(S)` for a finite set `S : Finset E`
lies in `f.supportingHalfspace c`, then intersecting `P` with the affine hyperplane
`{x | f x = c}` yields `\mathrm{conv}(\{x ∈ S \mid f x = c\})`. -/
theorem hyperplane_inter_convexHull_eq_of_subset_supportingHalfspace
    (S : Finset E) (f : StrongDual ℝ E) (c : ℝ)
    (hsub : convexHull ℝ (S : Set E) ⊆ f.supportingHalfspace c) :
    {x : E | f x = c} ∩ convexHull ℝ (S : Set E) =
      convexHull ℝ {x ∈ (S : Set E) | f x = c} := by
  classical
  let S₀ : Finset E := S.filter (fun x ↦ f x = c)
  let S₁ : Finset E := S.filter (fun x ↦ f x < c)
  have hS_split : (S : Set E) = (S₁ : Set E) ∪ (S₀ : Set E) := by
    ext x
    simp only [S₀, S₁, Finset.coe_filter, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun hxS ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hle : f x ≤ c := hsub (subset_convexHull ℝ (S : Set E) hxS)
    exact (lt_or_eq_of_le hle).imp (fun hlt ↦ ⟨hxS, hlt⟩) (fun heq ↦ ⟨hxS, heq⟩)
  let H_conv : ConvexSet E := ConvexSet.ofAffineSubspace (hyperplaneAffineSubspace f c)
  let B_conv : ConvexSet E := ⟨convexHull ℝ (S₁ : Set E), by exact convex_convexHull ℝ _⟩
  let C_conv : ConvexSet E := ⟨convexHull ℝ (S₀ : Set E), by exact convex_convexHull ℝ _⟩
  have hCH : C_conv ≤ H_conv := by
    refine convexHull_min ?_ H_conv.convex
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hBC : ((B_conv ⊔ C_conv : ConvexSet E) : Set E) = convexHull ℝ (S : Set E) := by
    change convexHull ℝ (convexHull ℝ (S₁ : Set E) ∪ convexHull ℝ (S₀ : Set E)) = _
    rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right, ← hS_split]
  have hmod := convexSet_isSTMeetModular_affine E H_conv
    (ConvexSet.ofAffineSubspace_mem_affineConvexSets _) B_conv trivial C_conv trivial hCH
  have hmod_coe := congrArg (fun X : ConvexSet E ↦ (X : Set E)) hmod
  simp only [ConvexSet.coe_inf, ConvexSet.coe_sup, hBC, H_conv, B_conv, C_conv,
    ConvexSet.coe_ofAffineSubspace, coe_hyperplaneAffineSubspace, ConvexSet.coe_mk] at hmod_coe
  have hHB_empty : {x : E | f x = c} ∩ convexHull ℝ (S₁ : Set E) = ∅ := by
    have hS₁_lt : convexHull ℝ (S₁ : Set E) ⊆ {x : E | f x < c} :=
      convexHull_min (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        ((convex_Iio c).linear_preimage f.toLinearMap)
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨heq, hx⟩
    exact (hS₁_lt hx).ne heq
  rw [hmod_coe, hHB_empty, Set.empty_union, (convex_convexHull ℝ (S₀ : Set E)).convexHull_eq]
  congr 1
  ext x
  simp [S₀]

end SupportingHyperplaneDefs

/-! ### 5. Euclidean Bridges and Polytope Face and Vertex Theorems -/

section EuclideanPolytopes

private noncomputable def coordCLM {d : ℕ} (i : Fin d) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
  innerSL ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)

@[simp] private lemma coordCLM_apply {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordCLM i x = x i := by
  rw [coordCLM, innerSL_apply_apply, EuclideanSpace.basisFun_inner]

private lemma coordCLM_ne_zero {d : ℕ} (i : Fin d) : coordCLM i ≠ 0 := by
  intro h0
  have hev := DFunLike.congr_fun h0 (EuclideanSpace.single i (1 : ℝ))
  simp [coordCLM_apply] at hev

/-- In finite-dimensional Euclidean space `ℝ^d`, `v` is a supporting-hyperplane vertex of `P` if
and only if `v` belongs to a nonempty `0`-dimensional supporting-hyperplane face of `P`. -/
theorem isSupportingHyperplaneVertex_iff_exists_zero_affineDim {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d)} :
    IsSupportingHyperplaneVertex P v ↔
      ∃ F, IsSupportingHyperplaneFace P F ∧ F.Nonempty ∧ Convex.affineDim F = 0 ∧ v ∈ F := by
  refine ⟨fun hv ↦ ⟨{v}, hv, Set.singleton_nonempty v, Convex.affineDim_singleton v, rfl⟩, ?_⟩
  rintro ⟨F, hF, _, hdim, hvF⟩
  have hsub : F.Subsingleton := Convex.affineDim_eq_zero_iff_subsingleton.mp hdim
  have hFeq : F = {v} := Set.Subset.antisymm
    (fun x hx ↦ Set.mem_singleton_iff.mpr (hsub hx hvF)) (Set.singleton_subset_iff.mpr hvF)
  rw [isSupportingHyperplaneVertex_iff, ← hFeq]
  exact hF

/-- In finite-dimensional Euclidean space `ℝ^d`, `v` is a graded `0`-face vertex
(`IsPolytopeVertex P v`) if and only if `v` belongs to a `0`-face (`Convex.IsKFace P 0 F`). -/
theorem isPolytopeVertex_iff_exists_isKFace_zero {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d)} :
    IsPolytopeVertex P v ↔ ∃ F, Convex.IsKFace P 0 F ∧ v ∈ F := by
  refine ⟨fun hv ↦ ⟨{v}, hv, rfl⟩, ?_⟩
  rintro ⟨F, ⟨hF, _, hdim⟩, hvF⟩
  have hsub : F.Subsingleton := Convex.affineDim_eq_zero_iff_subsingleton.mp hdim
  have hFeq : F = {v} := Set.Subset.antisymm
    (fun x hx ↦ Set.mem_singleton_iff.mpr (hsub hx hvF)) (Set.singleton_subset_iff.mpr hvF)
  exact isPolytopeVertex_iff_isFace_singleton.mpr (hFeq ▸ hF)

/-- For `d ≥ 1` on `EuclideanSpace ℝ (Fin d)`, supporting-hyperplane vertices and graded `0`-face
vertices coincide for every subset `P`. -/
theorem isSupportingHyperplaneVertex_iff_isPolytopeVertex {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d)} :
    IsSupportingHyperplaneVertex P v ↔ IsPolytopeVertex P v := by
  refine ⟨IsSupportingHyperplaneVertex.isPolytopeVertex, fun hv ↦ ?_⟩
  have hF : Convex.IsFace P {v} := isPolytopeVertex_iff_isFace_singleton.mp hv
  by_cases hneP : ({v} : Set (EuclideanSpace ℝ (Fin d))) = P
  · let i₀ : Fin d := ⟨0, hd⟩
    refine ⟨coordCLM i₀, v i₀, coordCLM_ne_zero i₀, ?_, ?_⟩
    · rw [← hneP]
      rintro x rfl
      simp
    · rw [← hneP]
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, coordCLM_apply]
      exact ⟨fun h ↦ ⟨h, congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i₀) h⟩, And.left⟩
  · exact isSupportingHyperplaneFace_of_isFace_nonempty_ne hF (Set.singleton_nonempty v) hneP

/-- On `EuclideanSpace ℝ (Fin d)`, every supporting-hyperplane face of `P` is a `Convex.IsFace` of
`P`, and every nonempty proper `Convex.IsFace` of `P` is a supporting-hyperplane face of `P`. -/
theorem euclidean_supportingHyperplaneFace_and_isFace_bridge {d : ℕ}
    (P F : Set (EuclideanSpace ℝ (Fin d))) :
    (IsSupportingHyperplaneFace P F → Convex.IsFace P F) ∧
      (Convex.IsFace P F → F.Nonempty → F ≠ P → IsSupportingHyperplaneFace P F) :=
  ⟨IsSupportingHyperplaneFace.isFace, isSupportingHyperplaneFace_of_isFace_nonempty_ne⟩

/-- Every convex polytope `P` in `ℝ^d` has only finitely many supporting-hyperplane faces, and
each supporting-hyperplane face of `P` is again a convex polytope, proved via $ST$-meet modularity
of `ConvexSet`. -/
theorem polytope_supportingHyperplaneFaces_finite_and_isPolytope {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsPolytope P) :
    {F | IsSupportingHyperplaneFace P F}.Finite ∧
      ∀ F, IsSupportingHyperplaneFace P F → Convex.IsPolytope F := by
  classical
  obtain ⟨S, rfl⟩ := hP
  have hsub_face :
      ∀ F, IsSupportingHyperplaneFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) F →
        ∃ S₀ ∈ S.powerset, convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin d))) = F := by
    rintro F ⟨f, c, _, hsub, rfl⟩
    let S₀ : Finset (EuclideanSpace ℝ (Fin d)) := S.filter (fun x ↦ f x = c)
    refine ⟨S₀, Finset.mem_powerset.mpr (Finset.filter_subset _ S), ?_⟩
    rw [Set.inter_comm, hyperplane_inter_convexHull_eq_of_subset_supportingHalfspace S f c hsub]
    congr 1
    ext x
    simp [S₀]
  refine ⟨?_, fun F hF ↦ by obtain ⟨S₀, _, hS₀⟩ := hsub_face F hF; exact ⟨S₀, hS₀⟩⟩
  refine ((S.powerset.finite_toSet).image
    (fun S₀ : Finset (EuclideanSpace ℝ (Fin d)) ↦
      convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin d))))).subset ?_
  intro F hF
  obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := hsub_face F hF
  exact ⟨S₀, hS₀_mem, hS₀_eq⟩

/-- Every convex polytope `P` in `ℝ^d` has only finitely many exposed faces (`Convex.IsFace`), and
each face of `P` is again a convex polytope, proved via the $ST$-meet modularity hyperplane
identity. -/
theorem polytope_faces_finite_and_isPolytope {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsPolytope P) :
    {F | Convex.IsFace P F}.Finite ∧
      ∀ F, Convex.IsFace P F → Convex.IsPolytope F := by
  classical
  obtain ⟨S, rfl⟩ := hP
  have hsub_face :
      ∀ F, Convex.IsFace (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) F →
        ∃ S₀ ∈ S.powerset, convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin d))) = F := by
    intro F hF
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · exact ⟨∅, Finset.empty_mem_powerset S, by simp⟩
    · obtain ⟨x₀, hx₀⟩ := hFne
      obtain ⟨f, hf_eq⟩ := hF ⟨x₀, hx₀⟩
      rw [hf_eq] at hx₀
      let c : ℝ := f x₀
      have hsub : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ⊆
          f.supportingHalfspace c := fun y hy ↦ hx₀.2 y hy
      have hFeq : F = {x | f x = c} ∩ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [hf_eq]
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        exact ⟨fun ⟨hxP, hmax⟩ ↦ ⟨le_antisymm (hx₀.2 x hxP) (hmax x₀ hx₀.1), hxP⟩,
          fun ⟨heq, hxP⟩ ↦ ⟨hxP, fun y hyP ↦ heq ▸ hx₀.2 y hyP⟩⟩
      let S₀ : Finset (EuclideanSpace ℝ (Fin d)) := S.filter (fun x ↦ f x = c)
      refine ⟨S₀, Finset.mem_powerset.mpr (Finset.filter_subset _ S), ?_⟩
      rw [hFeq, hyperplane_inter_convexHull_eq_of_subset_supportingHalfspace S f c hsub]
      congr 1
      ext x
      simp [S₀]
  refine ⟨?_, fun F hF ↦ by obtain ⟨S₀, _, hS₀⟩ := hsub_face F hF; exact ⟨S₀, hS₀⟩⟩
  refine ((S.powerset.finite_toSet).image
    (fun S₀ : Finset (EuclideanSpace ℝ (Fin d)) ↦
      convexHull ℝ (S₀ : Set (EuclideanSpace ℝ (Fin d))))).subset ?_
  intro F hF
  obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := hsub_face F hF
  exact ⟨S₀, hS₀_mem, hS₀_eq⟩

private lemma exists_minimal_finset_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {P : Set E} (hP : Convex.IsPolytope P) :
    ∃ S : Finset E, convexHull ℝ (S : Set E) = P ∧
      ∀ x ∈ S, convexHull ℝ ((S.erase x : Finset E) : Set E) ≠ P := by
  classical
  obtain ⟨S₀, hS₀⟩ := hP
  suffices ∀ n : ℕ, ∀ S : Finset E, S.card = n → convexHull ℝ (S : Set E) = P →
      ∃ S' : Finset E, convexHull ℝ (S' : Set E) = P ∧
        ∀ x ∈ S', convexHull ℝ ((S'.erase x : Finset E) : Set E) ≠ P from
    this S₀.card S₀ rfl hS₀
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hcard hSP
    by_cases hmin : ∀ x ∈ S, convexHull ℝ ((S.erase x : Finset E) : Set E) ≠ P
    · exact ⟨S, hSP, hmin⟩
    · push Not at hmin
      obtain ⟨x, hxS, hx_eq⟩ := hmin
      exact ih (S.erase x).card (hcard ▸ Finset.card_erase_lt_of_mem hxS) (S.erase x) rfl hx_eq

/-- For `d ≥ 1`, every convex polytope `P` in `ℝ^d` equals the convex hull of its
supporting-hyperplane vertices, proved from a minimal finite generating presentation via
`geometric_hahn_banach_point_closed` and `convexSet_isSTMeetModular_affine`. -/
theorem polytope_eq_convexHull_supportingHyperplaneVertices {d : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsPolytope P) :
    P = convexHull ℝ {v | IsSupportingHyperplaneVertex P v} := by
  classical
  obtain ⟨S', hS'_eq, hS'_min⟩ := exists_minimal_finset_convexHull hP
  have hS'_verts : (S' : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {v | IsSupportingHyperplaneVertex P v} := by
    intro xi hxi
    let Si : Set (EuclideanSpace ℝ (Fin d)) :=
      convexHull ℝ ((S'.erase xi : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d)))
    have hP_decomp : P = convexHull ℝ (Si ∪ {xi}) := by
      have hS'_union : (S' : Set (EuclideanSpace ℝ (Fin d))) =
          ((S'.erase xi : Finset (EuclideanSpace ℝ (Fin d))) :
            Set (EuclideanSpace ℝ (Fin d))) ∪ {xi} := by
        ext z
        simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun hz ↦ (eq_or_ne z xi).elim Or.inr (fun hne ↦ Or.inl ⟨hne, hz⟩),
          fun h ↦ h.elim And.right (fun h ↦ h ▸ hxi)⟩
      rw [← hS'_eq, hS'_union, ← convexHull_convexHull_union_left]
    have hSi_conv : Convex ℝ Si := convex_convexHull ℝ _
    have hxi_notMem : xi ∉ Si := by
      intro hmem
      refine hS'_min xi hxi ?_
      refine Set.Subset.antisymm (hS'_eq ▸ convexHull_mono (Finset.erase_subset xi S')) ?_
      rw [hP_decomp]
      exact convexHull_min (Set.union_subset Set.Subset.rfl (Set.singleton_subset_iff.mpr hmem))
        hSi_conv
    have hSi_closed : IsClosed Si :=
      (Convex.IsPolytope.isCompact ⟨S'.erase xi, rfl⟩).isClosed
    have hex_sep : ∃ (f : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) (c : ℝ),
        f ≠ 0 ∧ f xi = c ∧ ∀ y ∈ Si, f y < c := by
      rcases Si.eq_empty_or_nonempty with hSi_emp | hSi_ne
      · let i₀ : Fin d := ⟨0, hd⟩
        refine ⟨coordCLM i₀, xi i₀, coordCLM_ne_zero i₀, coordCLM_apply i₀ xi, ?_⟩
        rw [hSi_emp]
        rintro _ ⟨⟩
      · obtain ⟨g, u, hg_xi, hg_Si⟩ :=
          geometric_hahn_banach_point_closed hSi_conv hSi_closed hxi_notMem
        refine ⟨-g, (-g) xi, ?_, rfl, fun y hy ↦ by
          simp only [neg_apply, neg_lt_neg_iff]
          exact hg_xi.trans (hg_Si y hy)⟩
        obtain ⟨y₀, hy₀⟩ := hSi_ne
        intro h0
        have heq : (-g) y₀ = (-g) xi := by simp [h0]
        simp only [neg_apply, neg_inj] at heq
        exact (hg_xi.trans (hg_Si y₀ hy₀)).ne heq.symm
    obtain ⟨f, c, hf_ne, hf_xi, hf_Si⟩ := hex_sep
    let H_conv : ConvexSet (EuclideanSpace ℝ (Fin d)) :=
      ConvexSet.ofAffineSubspace (hyperplaneAffineSubspace f c)
    let B_conv : ConvexSet (EuclideanSpace ℝ (Fin d)) := ⟨Si, hSi_conv⟩
    let C_conv : ConvexSet (EuclideanSpace ℝ (Fin d)) :=
      ⟨{xi}, by exact convex_singleton xi⟩
    have hCH : C_conv ≤ H_conv := Set.singleton_subset_iff.mpr hf_xi
    have hmod := euclideanConvexSet_isSTMeetModular_affine d H_conv
      (ConvexSet.ofAffineSubspace_mem_affineConvexSets _) B_conv trivial C_conv trivial hCH
    have hmod_coe := congrArg
      (fun X : EuclideanConvexSet d ↦ (X : Set (EuclideanSpace ℝ (Fin d)))) hmod
    simp only [ConvexSet.coe_inf, ConvexSet.coe_sup, H_conv, B_conv, C_conv,
      ConvexSet.coe_ofAffineSubspace, coe_hyperplaneAffineSubspace, ConvexSet.coe_mk,
      ← hP_decomp] at hmod_coe
    have hHSi_empty : {x : EuclideanSpace ℝ (Fin d) | f x = c} ∩ Si = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨heq, hx⟩
      exact (hf_Si x hx).ne heq
    have h_inter : P ∩ {x : EuclideanSpace ℝ (Fin d) | f x = c} = {xi} := by
      rw [Set.inter_comm, hmod_coe, hHSi_empty, Set.empty_union, convexHull_singleton]
    have hP_sub : P ⊆ f.supportingHalfspace c := by
      rw [hP_decomp]
      refine convexHull_min (Set.union_subset ?_ ?_) (f.convex_supportingHalfspace c)
      · exact fun y hy ↦ (hf_Si y hy).le
      · exact Set.singleton_subset_iff.mpr hf_xi.le
    exact ⟨f, c, hf_ne, hP_sub, h_inter.symm⟩
  refine Set.Subset.antisymm ?_ ?_
  · exact hS'_eq.symm.trans_subset (convexHull_mono hS'_verts)
  · exact convexHull_min (fun _ hv ↦ hv.mem) hP.convex

/-- Every convex polytope `P` in `ℝ^d` (for arbitrary `d : ℕ`, including `d = 0`) equals the
convex hull of its vertices (`IsPolytopeVertex P v`). -/
theorem polytope_eq_convexHull_vertices {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsPolytope P) :
    P = convexHull ℝ {v | IsPolytopeVertex P v} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · have hemp : {v : EuclideanSpace ℝ (Fin 0) | IsPolytopeVertex ∅ v} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hv ↦ hv.mem
      rw [hemp, convexHull_empty]
    · have hsub : P = {x₀} := Set.Subset.antisymm
        (fun x _ ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim x x₀))
        (Set.singleton_subset_iff.mpr hx₀)
      subst hsub
      have hvert : {v : EuclideanSpace ℝ (Fin 0) | IsPolytopeVertex {x₀} v} = {x₀} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun hv ↦ hv.mem, ?_⟩
        rintro rfl
        exact isPolytopeVertex_iff_isFace_singleton.mpr (Convex.isFace_self {v})
      rw [hvert, convexHull_singleton]
  · have hset : {v : EuclideanSpace ℝ (Fin d) | IsPolytopeVertex P v} =
        {v | IsSupportingHyperplaneVertex P v} := by
      ext v
      exact (isSupportingHyperplaneVertex_iff_isPolytopeVertex hd).symm
    rw [hset]
    exact polytope_eq_convexHull_supportingHyperplaneVertices hd hP

/-- For any convex polytope `P` in `ℝ^d`, `IsPolytopeVertex P v` coincides with membership in
`P.extremePoints ℝ`. -/
theorem isPolytopeVertex_iff_mem_extremePoints {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP : Convex.IsPolytope P)
    {v : EuclideanSpace ℝ (Fin d)} :
    IsPolytopeVertex P v ↔ v ∈ P.extremePoints ℝ := by
  rw [isPolytopeVertex_iff_isFace_singleton, hP.isFace_iff_isExtreme (convex_singleton v),
    isExtreme_singleton]

/-- Sharpness of the `1 ≤ d` hypothesis in `polytope_eq_convexHull_supportingHyperplaneVertices`:
in `ℝ^0`, `StrongDual ℝ (EuclideanSpace ℝ (Fin 0))` has no nonzero functionals, so the singleton
polytope `{0}` has no supporting-hyperplane vertices. -/
theorem not_isSupportingHyperplaneVertex_fin_zero
    (P : Set (EuclideanSpace ℝ (Fin 0))) (v : EuclideanSpace ℝ (Fin 0)) :
    ¬ IsSupportingHyperplaneVertex P v := by
  rintro ⟨f, _, hf_ne, _, _⟩
  exact hf_ne (ContinuousLinearMap.ext fun x ↦ by
    rw [Subsingleton.elim x 0, map_zero, zero_apply])

/-! ### 6. Concrete Non-Degenerate Intended-Domain Witness in `ℝ²` -/

/-- The standard two-dimensional triangle `\mathrm{conv}(\{0, e_0, e_1\})` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def standardTriangle2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1} :
    Set (EuclideanSpace ℝ (Fin 2)))

/-- `standardTriangle2D` is a convex polytope in `EuclideanSpace ℝ (Fin 2)`. -/
theorem standardTriangle2D_isPolytope : Convex.IsPolytope standardTriangle2D := by
  classical
  refine ⟨{0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1}, ?_⟩
  simp [standardTriangle2D]

/-- The hypotenuse segment connecting `e_0` and `e_1` is a nonempty supporting-hyperplane face of
`standardTriangle2D`, and `0`, `e_0`, `e_1` are supporting-hyperplane (and graded `0`-face)
vertices of `standardTriangle2D`. -/
theorem standardTriangle2D_faces_and_vertices :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    IsSupportingHyperplaneFace standardTriangle2D (segment ℝ e₀ e₁) ∧
      {v | IsSupportingHyperplaneVertex standardTriangle2D v} = {0, e₀, e₁} ∧
      {v | IsPolytopeVertex standardTriangle2D v} = {0, e₀, e₁} := by
  classical
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀, e₁}
  have hS_coe : (S : Set (EuclideanSpace ℝ (Fin 2))) = {0, e₀, e₁} := by simp [S]
  have hP_eq : standardTriangle2D = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [standardTriangle2D, hS_coe]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  let f_hyp : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := coordCLM 0 + coordCLM 1
  have hf_hyp_ne : f_hyp ≠ 0 := fun h0 ↦ by
    have := DFunLike.congr_fun h0 e₀
    simp [f_hyp, he₀_0, he₀_1] at this
  have hsub_hyp : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      f_hyp.supportingHalfspace 1 := by
    refine convexHull_min ?_ (f_hyp.convex_supportingHalfspace 1)
    rw [hS_coe]
    rintro x (rfl | rfl | rfl) <;>
      simp [f_hyp, ContinuousLinearMap.mem_supportingHalfspace_iff, he₀_0, he₀_1, he₁_0, he₁_1]
  have hface_hyp : IsSupportingHyperplaneFace standardTriangle2D (segment ℝ e₀ e₁) := by
    refine ⟨f_hyp, 1, hf_hyp_ne, hP_eq ▸ hsub_hyp, ?_⟩
    rw [hP_eq, Set.inter_comm,
      hyperplane_inter_convexHull_eq_of_subset_supportingHalfspace S f_hyp 1 hsub_hyp]
    have hfilt : {x ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) | f_hyp x = 1} = {e₀, e₁} := by
      rw [hS_coe]
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨rfl | rfl | rfl, hfx⟩
        · simp [f_hyp] at hfx
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by simp [f_hyp, he₀_0, he₀_1]⟩
        · exact ⟨Or.inr (Or.inr rfl), by simp [f_hyp, he₁_0, he₁_1]⟩
    rw [hfilt, convexHull_pair]
  have hv_0 : IsSupportingHyperplaneVertex standardTriangle2D 0 := by
    let f₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := -f_hyp
    have hf₀_ne : f₀ ≠ 0 := neg_ne_zero.mpr hf_hyp_ne
    have hsub₀ : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        f₀.supportingHalfspace 0 := by
      refine convexHull_min ?_ (f₀.convex_supportingHalfspace 0)
      rw [hS_coe]
      rintro x (rfl | rfl | rfl) <;>
        simp [f₀, f_hyp, ContinuousLinearMap.mem_supportingHalfspace_iff,
          he₀_0, he₀_1, he₁_0, he₁_1]
    refine ⟨f₀, 0, hf₀_ne, hP_eq ▸ hsub₀, ?_⟩
    rw [hP_eq, Set.inter_comm,
      hyperplane_inter_convexHull_eq_of_subset_supportingHalfspace S f₀ 0 hsub₀]
    have hfilt : {x ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) | f₀ x = 0} = {0} := by
      rw [hS_coe]
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, by rintro rfl; exact ⟨Or.inl rfl, by simp [f₀, f_hyp]⟩⟩
      rintro ⟨rfl | rfl | rfl, hfx⟩
      · rfl
      · simp [f₀, f_hyp, he₀_0, he₀_1] at hfx
      · simp [f₀, f_hyp, he₁_0, he₁_1] at hfx
    rw [hfilt, convexHull_singleton]
  have hv_e₀ : IsSupportingHyperplaneVertex standardTriangle2D e₀ := by
    have hsub_e₀ : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (coordCLM 0).supportingHalfspace 1 := by
      refine convexHull_min ?_ ((coordCLM 0).convex_supportingHalfspace 1)
      rw [hS_coe]
      rintro x (rfl | rfl | rfl) <;>
        simp [ContinuousLinearMap.mem_supportingHalfspace_iff, he₀_0, he₁_0]
    refine ⟨coordCLM 0, 1, coordCLM_ne_zero 0, hP_eq ▸ hsub_e₀, ?_⟩
    rw [hP_eq, Set.inter_comm,
      hyperplane_inter_convexHull_eq_of_subset_supportingHalfspace S (coordCLM 0) 1 hsub_e₀]
    have hfilt : {x ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) | coordCLM 0 x = 1} = {e₀} := by
      rw [hS_coe]
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, coordCLM_apply]
      refine ⟨?_, by rintro rfl; exact ⟨Or.inr (Or.inl rfl), he₀_0⟩⟩
      rintro ⟨rfl | rfl | rfl, hfx⟩
      · simp at hfx
      · rfl
      · simp [he₁_0] at hfx
    rw [hfilt, convexHull_singleton]
  have hv_e₁ : IsSupportingHyperplaneVertex standardTriangle2D e₁ := by
    have hsub_e₁ : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (coordCLM 1).supportingHalfspace 1 := by
      refine convexHull_min ?_ ((coordCLM 1).convex_supportingHalfspace 1)
      rw [hS_coe]
      rintro x (rfl | rfl | rfl) <;>
        simp [ContinuousLinearMap.mem_supportingHalfspace_iff, he₀_1, he₁_1]
    refine ⟨coordCLM 1, 1, coordCLM_ne_zero 1, hP_eq ▸ hsub_e₁, ?_⟩
    rw [hP_eq, Set.inter_comm,
      hyperplane_inter_convexHull_eq_of_subset_supportingHalfspace S (coordCLM 1) 1 hsub_e₁]
    have hfilt : {x ∈ (S : Set (EuclideanSpace ℝ (Fin 2))) | coordCLM 1 x = 1} = {e₁} := by
      rw [hS_coe]
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, coordCLM_apply]
      refine ⟨?_, by rintro rfl; exact ⟨Or.inr (Or.inr rfl), he₁_1⟩⟩
      rintro ⟨rfl | rfl | rfl, hfx⟩
      · simp at hfx
      · simp [he₀_1] at hfx
      · rfl
    rw [hfilt, convexHull_singleton]
  have hverts_sub : {v | IsSupportingHyperplaneVertex standardTriangle2D v} ⊆ {0, e₀, e₁} := by
    intro v hv
    have hextr : v ∈ standardTriangle2D.extremePoints ℝ :=
      (isPolytopeVertex_iff_mem_extremePoints standardTriangle2D_isPolytope).mp hv.isPolytopeVertex
    rw [standardTriangle2D] at hextr
    exact extremePoints_convexHull_subset hextr
  have hverts_eq : {v | IsSupportingHyperplaneVertex standardTriangle2D v} = {0, e₀, e₁} := by
    refine Set.Subset.antisymm hverts_sub ?_
    rintro v (rfl | rfl | rfl)
    exacts [hv_0, hv_e₀, hv_e₁]
  have hpoly_verts_eq : {v | IsPolytopeVertex standardTriangle2D v} = {0, e₀, e₁} := by
    rw [← hverts_eq]
    ext v
    exact (isSupportingHyperplaneVertex_iff_isPolytopeVertex (by decide : 1 ≤ 2)).symm
  exact ⟨hface_hyp, hverts_eq, hpoly_verts_eq⟩

end EuclideanPolytopes

end Papers.arxiv_2312_03098
