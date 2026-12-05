module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kira Adaricheva, Arav Agarwal, and Na'ama Nevo, "Representation of convex geometries of convex
dimension 3 by spheres", arXiv:2308.07384, https://arxiv.org/abs/2308.07384. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.ConvexGeometry.Defs
public import PaperLib.Combinatorics.ConvexGeometry.JoinDimension
public import PaperLib.Combinatorics.ConvexGeometry.ShapeHull
public import PaperLib.Order.Dimension.Containment.Basic
public import PaperLib.Order.Dimension.Containment.Defs

import PaperLib.Order.Dimension.Containment.FelsnerFishburnTrotter
import Mathlib.Order.Birkhoff

/-!
# Terminology, Known Results, and Sphere-Order Bridge (`arXiv:2308.07384`, Sections 1–2)

This module formalizes the mathematical statements, questions, open hypothesis, examples, and
foundational results in Sections 1 and 2 of Kira Adaricheva, Arav Agarwal, and Na'ama Nevo,
*Representation of convex geometries of convex dimension 3 by spheres* (`arXiv:2308.07384`,
`main.tex`).

## Main declarations

- **Section 1 & Section 2 questions and open hypothesis**:
  `Papers.arxiv_2308_07384.PolymathPlaneCircleQuestion`,
  `Papers.arxiv_2308_07384.SixElementPlaneCircleHypothesis`,
  `Papers.arxiv_2308_07384.sixElementPlaneCircleHypothesis_iff`,
  `Papers.arxiv_2308_07384.BrightwellWinklerDimThreeQuestion`.
- **Closure systems, closure spaces, and anti-exchange convex geometries**:
  `Papers.arxiv_2308_07384.closureOperatorEquivClosureSpace`,
  `Papers.arxiv_2308_07384.isConvexGeometry_iff_upward`,
  `Papers.arxiv_2308_07384.monotoneClosure_isConvexGeometry_iff_ncard`,
  `Papers.arxiv_2308_07384.linearOrderEquivLinearGeometry`,
  `Papers.arxiv_2308_07384.edelmanJamison_join`,
  `Papers.arxiv_2308_07384.edelmanJamison_monotone_join_decomposition`,
  `Papers.arxiv_2308_07384.convexHullClosureOperator`,
  `Papers.arxiv_2308_07384.sphereHullClosureOperator`.
- **Posets, down-set inclusion representation, and Birkhoff's theorem**:
  `Papers.arxiv_2308_07384.downSetInclusionRep`,
  `Papers.arxiv_2308_07384.lowerSetDistribLattice`,
  `Papers.arxiv_2308_07384.birkhoffRepresentation`,
  `Papers.arxiv_2308_07384.isConvexGeometry_downSetClosure`,
  `Papers.arxiv_2308_07384.finiteDistribLattice_convexGeometry`.
- **Join-irreducible sphere-order bridge and chain-product non-sphere-orders**:
  `Papers.arxiv_2308_07384.supIrred_isSphereOrderIn_of_representedBySpheresIn`,
  `Papers.arxiv_2308_07384.supIrred_isSphereOrder_of_representedBySpheres`,
  `Papers.arxiv_2308_07384.ChainProd`,
  `Papers.arxiv_2308_07384.mem_chainProd_le_iff`,
  `Papers.arxiv_2308_07384.chainProdThreeEquiv`,
  `Papers.arxiv_2308_07384.posetDim_chainProdThree`,
  `Papers.arxiv_2308_07384.orderDim_chainProdThree`,
  `Papers.arxiv_2308_07384.felsnerFishburnTrotter_chainProdThree`,
  `Papers.arxiv_2308_07384.not_brightwellWinklerDimThreeQuestion`.

## Source correspondence

Source: `main.tex` (`arXiv:2308.07384`), Sections 1–2:
- Question 1.1 `\label{cdim3}` (`lines 122–124`):
  `Papers.arxiv_2308_07384.PolymathPlaneCircleQuestion`.
- Hypothesis 1.2 (`lines 148–150`):
  `Papers.arxiv_2308_07384.SixElementPlaneCircleHypothesis`,
  `Papers.arxiv_2308_07384.sixElementPlaneCircleHypothesis_iff`.
- Definitions 2.1–2.2 `\label{def:closure}` & `\label{def:alignment}` (`lines 160–184`):
  `Papers.arxiv_2308_07384.closureOperatorEquivClosureSpace`.
- Definitions 2.3–2.4 `\label{def:cg}` & `\label{cg_alignment}` (`lines 185–205`):
  `Papers.arxiv_2308_07384.isConvexGeometry_iff_upward`.
- Definition 2.5 & Remark 2.6 `\label{def:mon}` & `\label{rem:linearCG}` (`lines 209–216`):
  `Papers.arxiv_2308_07384.monotoneClosure_isConvexGeometry_iff_ncard`,
  `Papers.arxiv_2308_07384.linearOrderEquivLinearGeometry`.
- Definition 2.7, Theorem 2.8, & Definition 2.9 `\label{join}`, & `\label{cdim}`
  (`lines 218–240`): `Papers.arxiv_2308_07384.edelmanJamison_join`,
  `Papers.arxiv_2308_07384.edelmanJamison_monotone_join_decomposition`.
- Definitions 2.10–2.11 (`lines 248–266`):
  `Papers.arxiv_2308_07384.convexHullClosureOperator`,
  `Papers.arxiv_2308_07384.sphereHullClosureOperator`.
- Definitions 2.12–2.14 `\label{def:chain}`, order dimension, & inclusion representation
  (`lines 302–316`) and Definition 2.17 (`lines 344–346`): re-exported via
  `PaperLib.Order.Containment` (`Order.posetDim`, `Order.orderDim`, `Order.IsInclusionRep`,
  `Order.IsSphereOrder`).
- Example 2.15 `\label{exam:down_set}` (`lines 320–330`):
  `Papers.arxiv_2308_07384.downSetInclusionRep`.
- Theorem 2.16 `\label{thm:birkhoff}` (`lines 334–339`):
  `Papers.arxiv_2308_07384.lowerSetDistribLattice`,
  `Papers.arxiv_2308_07384.birkhoffRepresentation`,
  `Papers.arxiv_2308_07384.isConvexGeometry_downSetClosure`,
  `Papers.arxiv_2308_07384.finiteDistribLattice_convexGeometry`.
- Proposition 2.18 `\label{bridge}` (`lines 350–365`):
  `Papers.arxiv_2308_07384.supIrred_isSphereOrderIn_of_representedBySpheresIn`,
  `Papers.arxiv_2308_07384.supIrred_isSphereOrder_of_representedBySpheres`.
- Question 2.19 (`lines 371–373`):
  `Papers.arxiv_2308_07384.BrightwellWinklerDimThreeQuestion`,
  `Papers.arxiv_2308_07384.not_brightwellWinklerDimThreeQuestion`.
- Definition 2.20 `\label{def:n_poset}` & Theorem 2.21 `\label{thm:FFT_poset}` (`lines 379–390`):
  `Papers.arxiv_2308_07384.ChainProd`, `Papers.arxiv_2308_07384.chainProdThreeEquiv`,
  `Papers.arxiv_2308_07384.posetDim_chainProdThree`,
  `Papers.arxiv_2308_07384.felsnerFishburnTrotter_chainProdThree`.

## Formalization notes

None in Sections 1–2.
-/

public section

open Function Metric Set PaperLib

namespace Papers.arxiv_2308_07384

/-! ### Questions and Open Hypothesis -/

section QuestionsAndHypotheses

/-- **Polymath REU-2020 Question**: whether every finite convex geometry of convex dimension `3` is
representable by circles in the Euclidean plane `ℝ²` (`k = 2`) under the sphere convex-hull
operator. -/
@[expose] def PolymathPlaneCircleQuestion : Prop :=
  ∀ (α : Type) (_ : Fintype α) (c : ClosureOperator (Set α)),
    c.IsConvexGeometry → c.convexDim = 3 → c.IsRepresentedBySpheresIn 2

/-- Definitional equality for `Papers.arxiv_2308_07384.PolymathPlaneCircleQuestion`. -/
theorem polymathPlaneCircleQuestion_def :
    PolymathPlaneCircleQuestion =
      ∀ (α : Type) (_ : Fintype α) (c : ClosureOperator (Set α)),
        c.IsConvexGeometry → c.convexDim = 3 → c.IsRepresentedBySpheresIn 2 :=
  rfl

/-- Logical characterization of `Papers.arxiv_2308_07384.PolymathPlaneCircleQuestion`. -/
@[grind =]
theorem polymathPlaneCircleQuestion_iff :
    PolymathPlaneCircleQuestion ↔
      ∀ (α : Type) (_ : Fintype α) (c : ClosureOperator (Set α)),
        c.IsConvexGeometry → c.convexDim = 3 → c.IsRepresentedBySpheresIn 2 :=
  Iff.rfl

/-- **Six-Element Circle Representation Hypothesis** (Adaricheva, Agarwal, and Nevo, 2023): every
convex geometry of convex dimension `3` on a 6-element ground set is representable by circles in the
plane `ℝ²`. -/
abbrev SixElementPlaneCircleHypothesis : Prop :=
  ClosureOperator.SixElementCdimThreeCircleHypothesis

/-- Characterization of `Papers.arxiv_2308_07384.SixElementPlaneCircleHypothesis` over `Fin 6`. -/
theorem sixElementPlaneCircleHypothesis_iff :
    SixElementPlaneCircleHypothesis ↔
      ∀ c : ClosureOperator (Set (Fin 6)),
        c.IsConvexGeometry → c.convexDim = 3 → c.IsRepresentedBySpheresIn 2 :=
  ClosureOperator.sixElementCdimThreeCircleHypothesis_iff

/-- **Brightwell–Winkler Question** (Brightwell and Winkler, 1989): whether every finite partially
ordered set of Dushnik–Miller order dimension `3` is a sphere order in some `ℝ^k`. -/
@[expose] def BrightwellWinklerDimThreeQuestion : Prop :=
  ∀ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
    Order.posetDim P = 3 → Order.IsSphereOrder P

/-- Definitional equality for `Papers.arxiv_2308_07384.BrightwellWinklerDimThreeQuestion`. -/
theorem brightwellWinklerDimThreeQuestion_def :
    BrightwellWinklerDimThreeQuestion =
      ∀ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
        Order.posetDim P = 3 → Order.IsSphereOrder P :=
  rfl

/-- Logical characterization of `Papers.arxiv_2308_07384.BrightwellWinklerDimThreeQuestion`. -/
@[grind =]
theorem brightwellWinklerDimThreeQuestion_iff :
    BrightwellWinklerDimThreeQuestion ↔
      ∀ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
        Order.posetDim P = 3 → Order.IsSphereOrder P :=
  Iff.rfl

end QuestionsAndHypotheses

/-! ### Closure Systems, Closure Spaces, Monotone Geometries, and Joins -/

section ClosureAndConvexGeometries

/-- Bijective duality between closure systems `ClosureOperator (Set X)` and closure spaces
`{F : Set (Set X) // Set.IsClosureSpace F}` on a finite ground type `X`. -/
def closureOperatorEquivClosureSpace (X : Type*) [Finite X] :
    ClosureOperator (Set X) ≃ {F : Set (Set X) // Set.IsClosureSpace F} :=
  ClosureOperator.equivClosureSpace X

/-- Equivalence on a finite ground set `X` between anti-exchange convex geometry operators and the
one-point upward extension property on the associated closure space. -/
theorem isConvexGeometry_iff_upward {X : Type*} [Finite X] (φ : ClosureOperator (Set X)) :
    φ.IsConvexGeometry ↔ Set.HasUpwardExtension φ.closedSetFamily :=
  φ.isConvexGeometry_iff_hasUpwardExtension

/-- On a finite ground set `X`, a monotone closure space `F` is a convex geometry if and only if
`F` has exactly `|X| + 1` subsets. -/
theorem monotoneClosure_isConvexGeometry_iff_ncard {X : Type*} [Finite X] {F : Set (Set X)}
    (hF : Set.IsMonotoneClosureSpace F) :
    Set.IsConvexGeometryFamily F ↔ F.ncard = Nat.card X + 1 :=
  hF.isConvexGeometryFamily_iff_ncard_eq

/-- Bijective correspondence between linear orders on a finite set `X` and monotone (linear) convex
geometries on `X`. -/
noncomputable def linearOrderEquivLinearGeometry (X : Type*) [Finite X] :
    LinearOrder X ≃ {F : Set (Set X) // Set.IsMonotoneConvexGeometry F} :=
  Set.linearOrderEquivMonotoneConvexGeometry X

/-- **Edelman–Jamison Join Theorem, Part (1)** (Edelman and Jamison, 1985): on a finite ground set
`X`, the closure join `Set.closureJoin F K` of two convex geometries `F` and `K` is again a convex
geometry. -/
theorem edelmanJamison_join {X : Type*} [Finite X] {F K : Set (Set X)}
    (hF : Set.IsConvexGeometryFamily F) (hK : Set.IsConvexGeometryFamily K) :
    Set.IsConvexGeometryFamily (Set.closureJoin F K) :=
  hF.closureJoin hK

/-- **Edelman–Jamison Join Theorem, Part (2)** (Edelman and Jamison, 1985): every convex geometry
`F` on a finite ground set `X` is the join of a finite collection of monotone convex geometries on
`X`. -/
theorem edelmanJamison_monotone_join_decomposition {X : Type*} [Finite X] {F : Set (Set X)}
    (hF : Set.IsConvexGeometryFamily F) :
    ∃ (k : ℕ) (M : Fin k → Set (Set X)),
      (∀ i, Set.IsMonotoneConvexGeometry (M i)) ∧ F = Set.closureJoinFam M :=
  hF.exists_eq_closureJoinFam_monotone

/-- The Euclidean convex-hull operator `S ↦ convexHull ℝ S` on subsets of `ℝ^k`, bundled as a
`ClosureOperator`. -/
@[expose]
def convexHullClosureOperator (k : ℕ) : ClosureOperator (Set (EuclideanSpace ℝ (Fin k))) :=
  convexHull ℝ

theorem convexHullClosureOperator_apply (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin k))) :
    convexHullClosureOperator k S = convexHull ℝ S :=
  rfl

/-- Czédli's convex-hull operator on an indexed family of subsets (spheres)
`F : X → Set (EuclideanSpace ℝ (Fin k))`, sending `Y : Set X` to
`{x : X | F x ⊆ convexHull ℝ (⋃ y ∈ Y, F y)}`. -/
@[expose] def sphereHullClosureOperator {X : Type*} {k : ℕ}
    (F : X → Set (EuclideanSpace ℝ (Fin k))) : ClosureOperator (Set X) :=
  Convex.shapeHull F

theorem sphereHullClosureOperator_apply {X : Type*} {k : ℕ}
    (F : X → Set (EuclideanSpace ℝ (Fin k))) (Y : Set X) :
    sphereHullClosureOperator F Y = {x : X | F x ⊆ convexHull ℝ (⋃ y ∈ Y, F y)} :=
  rfl

end ClosureAndConvexGeometries

/-! ### Down-Set Inclusion Representations and Birkhoff's Theorem -/

section BirkhoffAndDownSets

/-- **Principal Down-Set Inclusion Representation**: on any preordered set `P`, the assignment
`x ↦ Set.Iic x = {y : P | y ≤ x}` is an inclusion representation
(`a ≤ b ↔ Set.Iic a ⊆ Set.Iic b`). -/
theorem downSetInclusionRep (P : Type*) [Preorder P] :
    Order.IsInclusionRep (fun x : P ↦ Set.Iic x) :=
  Order.isInclusionRep_Iic

/-- **Distributivity of the Lattice of Down-Sets**: for any preordered set `P`, the lattice
`LowerSet P` of down-sets of `P` is a distributive lattice. -/
@[instance_reducible]
def lowerSetDistribLattice (P : Type*) [Preorder P] : DistribLattice (LowerSet P) :=
  inferInstance

/-- **Birkhoff's Representation Theorem** (Birkhoff, 1937): any finite bounded distributive lattice
`L` is order-isomorphic to the lattice `LowerSet {a : L // SupIrred a}` of down-sets of its poset
of join-irreducible elements. -/
noncomputable def birkhoffRepresentation (L : Type*) [DistribLattice L] [Finite L]
    [OrderBot L] : L ≃o LowerSet {a : L // SupIrred a} := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  exact OrderIso.lowerSetSupIrred

/-- On any partially ordered set `P`, the down-set closure operator `Y ↦ {x : P | ∃ y ∈ Y, x ≤ y}`
satisfies the anti-exchange property and forms a convex geometry. -/
theorem isConvexGeometry_downSetClosure (P : Type*) [PartialOrder P] :
    (Order.downClosure P).IsConvexGeometry :=
  Order.isConvexGeometry_downClosure P

/-- Every finite bounded distributive lattice `L` is order-isomorphic to the closed-set lattice of
an anti-exchange convex geometry on its join-irreducible elements. -/
theorem finiteDistribLattice_convexGeometry (L : Type*) [DistribLattice L] [Finite L]
    [OrderBot L] :
    (Order.downClosure {a : L // SupIrred a}).IsConvexGeometry ∧
      Nonempty (L ≃o (Order.downClosure {a : L // SupIrred a}).Closeds) := by
  refine ⟨Order.isConvexGeometry_downClosure _, ?_⟩
  exact ⟨(birkhoffRepresentation L).trans
    (Order.downClosureClosedsOrderIsoLowerSet {a : L // SupIrred a}).symm⟩

end BirkhoffAndDownSets

/-! ### Join-Irreducible Bridge and Felsner–Fishburn–Trotter Theorem -/

section BridgeAndFFT

/-- **Sphere-Representation Bridge in Fixed Dimension**: if a finite convex geometry `(X, φ)` is
represented by spheres in `ℝ^k`, then the poset `{S : φ.Closeds // SupIrred S}` of join-irreducible
closed sets of `φ` is a sphere order in `ℝ^k`. -/
theorem supIrred_isSphereOrderIn_of_representedBySpheresIn {X : Type*} [Finite X]
    {φ : ClosureOperator (Set X)} (hφ : φ.IsConvexGeometry) {k : ℕ}
    (hrep : φ.IsRepresentedBySpheresIn k) :
    Order.IsSphereOrderIn k {S : φ.Closeds // SupIrred S} :=
  hφ.isSphereOrderIn_supIrred_of_spheres hrep

/-- **Sphere-Representation Bridge**: if a finite convex geometry `(X, φ)` is represented by
spheres in some `ℝ^k` (`k ≥ 1`), then its poset of join-irreducible closed sets is a sphere
order. -/
theorem supIrred_isSphereOrder_of_representedBySpheres {X : Type*} [Finite X]
    {φ : ClosureOperator (Set X)} (hφ : φ.IsConvexGeometry) (hrep : φ.IsRepresentedBySpheres) :
    Order.IsSphereOrder {S : φ.Closeds // SupIrred S} :=
  hφ.isSphereOrder_supIrred_of_spheres hrep

/-- **Cartesian Chain Product `n^t`**: the `t`-fold Cartesian product `Fin t → Fin n` of the
`n`-element chain `0 < 1 < ⋯ < n - 1` equipped with the coordinatewise partial order
`a ≤ b ↔ ∀ i, a i ≤ b i`. -/
abbrev ChainProd (n t : ℕ) : Type :=
  Fin t → Fin n

/-- Coordinatewise order characterization on `Papers.arxiv_2308_07384.ChainProd n t`. -/
theorem mem_chainProd_le_iff {n t : ℕ} {a b : ChainProd n t} :
    a ≤ b ↔ ∀ i : Fin t, a i ≤ b i :=
  Iff.rfl

/-- Canonical order isomorphism `(Fin 3 → Fin n) ≃o Fin n × Fin n × Fin n` between the 3-fold
chain-product function space `ChainProd n 3` and the triple product `Fin n × Fin n × Fin n`. -/
def chainProdThreeEquiv (n : ℕ) : ChainProd n 3 ≃o Fin n × Fin n × Fin n :=
  Order.piFinThreeOrderIsoProd (Fin n)

/-- Exact Dushnik–Miller order dimension `Order.posetDim (ChainProd n 3) = 3` whenever `2 ≤ n`. -/
theorem posetDim_chainProdThree {n : ℕ} (hn : 2 ≤ n) :
    Order.posetDim (ChainProd n 3) = 3 :=
  Order.posetDim_pi_fin hn 3

/-- Extended `ℕ∞` Dushnik–Miller order dimension `Order.orderDim (ChainProd n 3) = 3` whenever
`2 ≤ n`. -/
theorem orderDim_chainProdThree {n : ℕ} (hn : 2 ≤ n) :
    Order.orderDim (ChainProd n 3) = 3 :=
  Order.orderDim_pi_fin hn 3

/-- **Felsner–Fishburn–Trotter Theorem** (Felsner, Fishburn, and Trotter, 1999): there exists an
integer `n₀` (`3 ≤ n₀`) such that for every `n ≥ n₀`, the finite 3-dimensional chain product
`ChainProd n 3` is not a sphere order. -/
theorem felsnerFishburnTrotter_chainProdThree :
    ∃ n₀ ≥ 3, ∀ n ≥ n₀, ¬ Order.IsSphereOrder (ChainProd n 3) :=
  Order.exists_not_isSphereOrder_pi_fin_three

/-- **Negative Resolution of the Brightwell–Winkler Question**: not every finite poset of order
dimension `3` is a sphere order. -/
theorem not_brightwellWinklerDimThreeQuestion : ¬ BrightwellWinklerDimThreeQuestion := by
  intro hBW
  obtain ⟨P, hPO, hFin, hdim, hnot⟩ := Order.exists_finite_posetDim_eq_three_not_isSphereOrder
  exact hnot (hBW P hPO hFin hdim)

end BridgeAndFFT

end Papers.arxiv_2308_07384
