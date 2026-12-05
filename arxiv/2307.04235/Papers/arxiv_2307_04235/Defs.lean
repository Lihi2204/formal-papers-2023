module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukáš Holík, Jiří Šimáček, "Optimizing an
   LTS-Simulation Algorithm (Technical Report)", arXiv:2307.04235,
   https://arxiv.org/abs/2307.04235. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Cslib.Foundations.Semantics.LTS.Reverse
public import Cslib.Foundations.Semantics.LTS.SetImage
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Order.Partition.Finpartition

import Mathlib.Data.Finset.Card

/-!
# Preliminaries for LRT and OLRT LTS-Simulation Algorithms

This module formalizes the foundational definitions and preliminary results of Section 2 and
Section 4 of Holík and Šimáček (`arXiv:2307.04235`):

- **Partition-relation pairs** (`PartitionRelPair S`) over a finite state space `S` using
  `Finpartition (Finset.univ : Finset S)`, their induced binary relations (`inducedRel`), and the
  coarsest partition-relation pair characterization (`IsCoarsestInducing`, `coarsestPairOfRel`),
  including the remark (`main.tex:366-368`) that for a preorder `ρ`, the coarsest partition is
  formed by the equivalence classes of `ρ ∩ ρ⁻¹` and the block relation is a partial order.
- **Preorder-bounded maximal simulation** (`maxSim T I`, denoted `∼_I` in `main.tex:387-390`) on
  an upstream `Cslib.LTS S L`, proved to be the unique maximal `Cslib.LTS.IsHomSimulation` included
  in `I`, a preorder whenever `I` is a preorder, and equal to `Cslib.LTS.HomSimilarity T` when
  `I = ⊤`.
- **Input/output label sets, pre/post images, and the output preorder** (`inLabels`, `outLabels`,
  `preImage`, `postImage`, `outputPreorder`), bridged to `Cslib.LTS.outgoingLabels` and
  `Cslib.LTS.reverse`, together with the invariance `maxSim T (I ∩ Out) = maxSim T I`
  (`main.tex:481-497`).
- **Partition splitting** (`splitPartition P R`, denoted `Split(P, R)` in `main.tex:450-452`) built
  via `P ⊓ Finpartition.bipartition R` and `Finpartition.refinementParent`, including the key
  splitting lemma (`main.tex:548-551`) and the incremental construction of `⟨P_{I ∩ Out}, Rel_{I ∩
  Out}⟩` (`main.tex:692-700`).
-/

public section

namespace Papers.arxiv_2307_04235

open Cslib

section PartitionRelPair

/-- A partition-relation pair `⟨P, Rel⟩` over a finite set `S` consists of a partition `P` of `S`
into nonempty pairwise-disjoint blocks (`Finpartition Finset.univ`) and a binary relation
`Rel ⊆ P × P` on its blocks (`main.tex:353-358`). -/
@[ext]
structure PartitionRelPair (S : Type*) [Fintype S] [DecidableEq S] where
  /-- The partition `P` of `S` into nonempty pairwise-disjoint blocks. -/
  partition : Finpartition (Finset.univ : Finset S)
  /-- The block relation `Rel ⊆ P × P`. -/
  rel : Finset (Finset S × Finset S)
  /-- Every related pair consists of blocks belonging to `partition.parts`. -/
  rel_subset : rel ⊆ partition.parts ×ˢ partition.parts

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- If `(B, C) ∈ pr.rel`, then `B ∈ pr.partition.parts`. -/
theorem PartitionRelPair.mem_parts_left {pr : PartitionRelPair S} {B C : Finset S}
    (h : (B, C) ∈ pr.rel) : B ∈ pr.partition.parts :=
  (Finset.mem_product.mp (pr.rel_subset h)).1

/-- If `(B, C) ∈ pr.rel`, then `C ∈ pr.partition.parts`. -/
theorem PartitionRelPair.mem_parts_right {pr : PartitionRelPair S} {B C : Finset S}
    (h : (B, C) ∈ pr.rel) : C ∈ pr.partition.parts :=
  (Finset.mem_product.mp (pr.rel_subset h)).2

/-- The binary relation on `S` induced by a partition-relation pair `⟨P, Rel⟩`:
`ρ = ⋃_{(B, C) ∈ Rel} B × C` (`main.tex:358-360`). -/
def PartitionRelPair.inducedRel (pr : PartitionRelPair S) (x y : S) : Prop :=
  (pr.partition.part x, pr.partition.part y) ∈ pr.rel

/-- Characterization of `pr.inducedRel x y` via the blocks containing `x` and `y`. -/
theorem PartitionRelPair.inducedRel_iff (pr : PartitionRelPair S) (x y : S) :
    pr.inducedRel x y ↔ (pr.partition.part x, pr.partition.part y) ∈ pr.rel :=
  Iff.rfl

/-- Characterization of `inducedRel` as the union `⋃_{(B, C) ∈ Rel} B × C`. -/
theorem PartitionRelPair.inducedRel_iff_exists (pr : PartitionRelPair S) (x y : S) :
    pr.inducedRel x y ↔ ∃ B C, (B, C) ∈ pr.rel ∧ x ∈ B ∧ y ∈ C := by
  constructor
  · intro h
    exact ⟨pr.partition.part x, pr.partition.part y, h,
      pr.partition.mem_part_self.mpr (Finset.mem_univ x),
      pr.partition.mem_part_self.mpr (Finset.mem_univ y)⟩
  · rintro ⟨B, C, hBC, hxB, hyC⟩
    have hBx := pr.partition.part_eq_of_mem (pr.mem_parts_left hBC) hxB
    have hCy := pr.partition.part_eq_of_mem (pr.mem_parts_right hBC) hyC
    unfold PartitionRelPair.inducedRel
    rw [hBx, hCy]
    exact hBC

/-- For blocks `B, C ∈ pr.partition.parts`, `(B, C) ∈ pr.rel` iff every `(x, y) ∈ B × C` lies in
`pr.inducedRel`. -/
theorem PartitionRelPair.mem_rel_iff_forall (pr : PartitionRelPair S) {B C : Finset S}
    (hB : B ∈ pr.partition.parts) (hC : C ∈ pr.partition.parts) :
    (B, C) ∈ pr.rel ↔ ∀ x ∈ B, ∀ y ∈ C, pr.inducedRel x y := by
  constructor
  · intro hBC x hx y hy
    exact (pr.inducedRel_iff_exists x y).mpr ⟨B, C, hBC, hx, hy⟩
  · intro h
    obtain ⟨x, hx⟩ := pr.partition.nonempty_of_mem_parts hB
    obtain ⟨y, hy⟩ := pr.partition.nonempty_of_mem_parts hC
    have hxy := h x hx y hy
    unfold PartitionRelPair.inducedRel at hxy
    rwa [pr.partition.part_eq_of_mem hB hx, pr.partition.part_eq_of_mem hC hy] at hxy

/-- The set of blocks above `B` with respect to `Rel`: `Rel(B) = {C ∈ P | (B, C) ∈ Rel}`. -/
def PartitionRelPair.relAbove (pr : PartitionRelPair S) (B : Finset S) : Finset (Finset S) :=
  pr.partition.parts.filter (fun C ↦ (B, C) ∈ pr.rel)

/-- Membership in `pr.relAbove B`. -/
@[simp]
theorem PartitionRelPair.mem_relAbove (pr : PartitionRelPair S) (B C : Finset S) :
    C ∈ pr.relAbove B ↔ (B, C) ∈ pr.rel := by
  simp only [PartitionRelPair.relAbove, Finset.mem_filter, and_iff_right_iff_imp]
  exact pr.mem_parts_right

/-- The union of all blocks above `B`, denoted `⋃ Rel(B)` in `main.tex:89, 421`. -/
def PartitionRelPair.relUnion (pr : PartitionRelPair S) (B : Finset S) : Finset S :=
  (pr.relAbove B).biUnion id

/-- Membership in `⋃ Rel(B)`. -/
theorem PartitionRelPair.mem_relUnion (pr : PartitionRelPair S) (B : Finset S) (w : S) :
    w ∈ pr.relUnion B ↔ (B, pr.partition.part w) ∈ pr.rel := by
  simp only [PartitionRelPair.relUnion, Finset.mem_biUnion, id_eq, PartitionRelPair.mem_relAbove]
  constructor
  · rintro ⟨C, hBC, hwC⟩
    rwa [pr.partition.part_eq_of_mem (pr.mem_parts_right hBC) hwC]
  · intro h
    exact ⟨pr.partition.part w, h, pr.partition.mem_part_self.mpr (Finset.mem_univ w)⟩

/-- For any state `x ∈ B` with `B ∈ pr.partition.parts`, `w ∈ ⋃ Rel(B)` iff `pr.inducedRel x w`. -/
theorem PartitionRelPair.mem_relUnion_iff_inducedRel (pr : PartitionRelPair S) {B : Finset S}
    {x : S} (hB : B ∈ pr.partition.parts) (hx : x ∈ B) (w : S) :
    w ∈ pr.relUnion B ↔ pr.inducedRel x w := by
  rw [pr.mem_relUnion, PartitionRelPair.inducedRel, pr.partition.part_eq_of_mem hB hx]

/-- `⟨P, Rel⟩` is the coarsest partition-relation pair inducing `ρ` iff `pr.inducedRel = ρ` and two
states share a block of `P` iff they have the same `ρ`-successors and `ρ`-predecessors
(`main.tex:360-362`). -/
structure PartitionRelPair.IsCoarsestInducing (pr : PartitionRelPair S)
    (ρ : S → S → Prop) : Prop where
  /-- The relation induced by `pr` coincides with `ρ`. -/
  inducedRel_iff : ∀ x y, pr.inducedRel x y ↔ ρ x y
  /-- Two states lie in the same block iff they have the same `ρ`-rows and `ρ`-columns. -/
  part_eq_iff : ∀ x y, pr.partition.part x = pr.partition.part y ↔
    (∀ z, ρ x z ↔ ρ y z) ∧ (∀ z, ρ z x ↔ ρ z y)

/-- Two coarsest partition-relation pairs inducing the same binary relation are equal. -/
theorem PartitionRelPair.IsCoarsestInducing.unique {pr₁ pr₂ : PartitionRelPair S}
    {ρ : S → S → Prop} (h₁ : pr₁.IsCoarsestInducing ρ) (h₂ : pr₂.IsCoarsestInducing ρ) :
    pr₁ = pr₂ := by
  have hpart : ∀ x, pr₁.partition.part x = pr₂.partition.part x := by
    intro x
    ext y
    rw [pr₁.partition.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
      pr₂.partition.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
      h₁.2 y x, h₂.2 y x]
  have hP : pr₁.partition = pr₂.partition := by
    ext B
    constructor
    · intro hB
      obtain ⟨x, hx⟩ := pr₁.partition.nonempty_of_mem_parts hB
      have hBx := pr₁.partition.part_eq_of_mem hB hx
      rw [← hBx, hpart x]
      exact pr₂.partition.part_mem.mpr (Finset.mem_univ x)
    · intro hB
      obtain ⟨x, hx⟩ := pr₂.partition.nonempty_of_mem_parts hB
      have hBx := pr₂.partition.part_eq_of_mem hB hx
      rw [← hBx, ← hpart x]
      exact pr₁.partition.part_mem.mpr (Finset.mem_univ x)
  apply PartitionRelPair.ext hP
  ext ⟨B, C⟩
  constructor
  · intro hBC
    have hB₁ := pr₁.mem_parts_left hBC
    have hC₁ := pr₁.mem_parts_right hBC
    have hB₂ : B ∈ pr₂.partition.parts := hP ▸ hB₁
    have hC₂ : C ∈ pr₂.partition.parts := hP ▸ hC₁
    rw [pr₂.mem_rel_iff_forall hB₂ hC₂]
    intro x hx y hy
    exact (h₂.1 x y).mpr ((h₁.1 x y).mp ((pr₁.mem_rel_iff_forall hB₁ hC₁).mp hBC x hx y hy))
  · intro hBC
    have hB₂ := pr₂.mem_parts_left hBC
    have hC₂ := pr₂.mem_parts_right hBC
    have hB₁ : B ∈ pr₁.partition.parts := hP.symm ▸ hB₂
    have hC₁ : C ∈ pr₁.partition.parts := hP.symm ▸ hC₂
    rw [pr₁.mem_rel_iff_forall hB₁ hC₁]
    intro x hx y hy
    exact (h₁.1 x y).mpr ((h₂.1 x y).mp ((pr₂.mem_rel_iff_forall hB₂ hC₂).mp hBC x hx y hy))

/-- The equivalence relation on `S` equating states with identical `ρ`-rows and `ρ`-columns. -/
def rowColSetoid (ρ : S → S → Prop) : Setoid S where
  r x y := (∀ z, ρ x z ↔ ρ y z) ∧ (∀ z, ρ z x ↔ ρ z y)
  iseqv :=
    { refl := fun _ ↦ ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
      symm := fun ⟨h₁, h₂⟩ ↦ ⟨fun z ↦ (h₁ z).symm, fun z ↦ (h₂ z).symm⟩
      trans := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦
        ⟨fun z ↦ (h₁ z).trans (h₃ z), fun z ↦ (h₂ z).trans (h₄ z)⟩ }

/-- The canonical coarsest partition-relation pair inducing an arbitrary binary relation `ρ`. -/
noncomputable def coarsestPairOfRel (ρ : S → S → Prop) : PartitionRelPair S := by
  classical
  let P := Finpartition.ofSetoid (rowColSetoid ρ)
  exact
    { partition := P
      rel := (P.parts ×ˢ P.parts).filter (fun BC ↦ ∀ x ∈ BC.1, ∀ y ∈ BC.2, ρ x y)
      rel_subset := Finset.filter_subset _ _ }

/-- `coarsestPairOfRel ρ` is the coarsest partition-relation pair inducing `ρ`. -/
theorem coarsestPairOfRel_isCoarsestInducing (ρ : S → S → Prop) :
    (coarsestPairOfRel ρ).IsCoarsestInducing ρ := by
  classical
  set P := Finpartition.ofSetoid (rowColSetoid ρ)
  have hpart : ∀ x y, (coarsestPairOfRel ρ).partition.part x =
      (coarsestPairOfRel ρ).partition.part y ↔
      (∀ z, ρ x z ↔ ρ y z) ∧ (∀ z, ρ z x ↔ ρ z y) := by
    intro x y
    change P.part x = P.part y ↔ (rowColSetoid ρ).r x y
    rw [← P.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ y),
      Finpartition.mem_part_ofSetoid_iff_rel]
    exact ⟨fun h ↦ (rowColSetoid ρ).symm h, fun h ↦ (rowColSetoid ρ).symm h⟩
  refine ⟨?_, hpart⟩
  intro x y
  unfold PartitionRelPair.inducedRel coarsestPairOfRel
  simp only [Finset.mem_filter, Finset.mem_product,
    Finpartition.part_mem, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h x (P.mem_part_self.mpr (Finset.mem_univ x))
      y (P.mem_part_self.mpr (Finset.mem_univ y))
  · intro hxy x' hx' y' hy'
    have hx'r : (rowColSetoid ρ).r x x' :=
      Finpartition.mem_part_ofSetoid_iff_rel.mp hx'
    have hy'r : (rowColSetoid ρ).r y y' :=
      Finpartition.mem_part_ofSetoid_iff_rel.mp hy'
    exact (hy'r.2 x').mp ((hx'r.1 y).mp hxy)

/-- For any partition-relation pair `pr` inducing `ρ`, `pr.partition` refines the coarsest
partition `(coarsestPairOfRel ρ).partition`. -/
theorem PartitionRelPair.le_coarsest_of_inducing {pr : PartitionRelPair S} {ρ : S → S → Prop}
    (hind : ∀ x y, pr.inducedRel x y ↔ ρ x y) :
    pr.partition ≤ (coarsestPairOfRel ρ).partition := by
  intro B hB
  obtain ⟨x, hxB⟩ := pr.partition.nonempty_of_mem_parts hB
  refine ⟨(coarsestPairOfRel ρ).partition.part x,
    (coarsestPairOfRel ρ).partition.part_mem.mpr (Finset.mem_univ x), ?_⟩
  intro y hyB
  have hxy : pr.partition.part x = pr.partition.part y := by
    rw [pr.partition.part_eq_of_mem hB hxB, pr.partition.part_eq_of_mem hB hyB]
  rw [(coarsestPairOfRel ρ).partition.mem_part_iff_part_eq_part
    (Finset.mem_univ y) (Finset.mem_univ x)]
  rw [(coarsestPairOfRel_isCoarsestInducing ρ).2 y x]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [← hind y z, ← hind x z, PartitionRelPair.inducedRel, PartitionRelPair.inducedRel, hxy]
  · rw [← hind z y, ← hind z x, PartitionRelPair.inducedRel, PartitionRelPair.inducedRel, hxy]

/-- The equivalence relation `ρ ∩ ρ⁻¹` induced by a preorder `ρ`. -/
def preorderEquivSetoid (ρ : S → S → Prop) [IsPreorder S ρ] : Setoid S where
  r x y := ρ x y ∧ ρ y x
  iseqv :=
    { refl := fun x ↦ ⟨refl_of ρ x, refl_of ρ x⟩
      symm := fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩
      trans := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦ ⟨trans_of ρ h₁ h₃, trans_of ρ h₄ h₂⟩ }

/-- Preliminary remark (`main.tex:366-368`, part 1): when `ρ` is a preorder and `⟨P, Rel⟩` is the
coarsest partition-relation pair inducing `ρ`, two states share a block of `P` iff they are
equivalent under `ρ ∩ ρ⁻¹`. -/
theorem PartitionRelPair.IsCoarsestInducing.part_eq_iff_preorder_equiv
    {pr : PartitionRelPair S} {ρ : S → S → Prop} [IsPreorder S ρ]
    (hc : pr.IsCoarsestInducing ρ) (x y : S) :
    pr.partition.part x = pr.partition.part y ↔ ρ x y ∧ ρ y x := by
  rw [hc.2 x y]
  constructor
  · rintro ⟨h₁, _⟩
    exact ⟨(h₁ y).mpr (refl_of ρ y), (h₁ x).mp (refl_of ρ x)⟩
  · rintro ⟨hxy, hyx⟩
    exact ⟨fun z ↦ ⟨fun hxz ↦ trans_of ρ hyx hxz, fun hyz ↦ trans_of ρ hxy hyz⟩,
      fun z ↦ ⟨fun hzx ↦ trans_of ρ hzx hxy, fun hzy ↦ trans_of ρ hzy hyx⟩⟩

/-- Preliminary remark (`main.tex:366-368`, part 2): when `ρ` is a preorder and `⟨P, Rel⟩` is the
coarsest partition-relation pair inducing `ρ`, the block relation `Rel` is a partial order on the
blocks of `P`. -/
theorem PartitionRelPair.IsCoarsestInducing.isPartialOrder_rel
    {pr : PartitionRelPair S} {ρ : S → S → Prop} [IsPreorder S ρ]
    (hc : pr.IsCoarsestInducing ρ) :
    IsPartialOrder pr.partition.parts (fun B C ↦ (B.1, C.1) ∈ pr.rel) where
  refl := fun B ↦ by
    rw [pr.mem_rel_iff_forall B.2 B.2]
    intro x hx y hy
    have hxy : pr.partition.part x = pr.partition.part y := by
      rw [pr.partition.part_eq_of_mem B.2 hx, pr.partition.part_eq_of_mem B.2 hy]
    exact (hc.1 x y).mpr ((hc.part_eq_iff_preorder_equiv x y).mp hxy).1
  trans := fun B C D hBC hCD ↦ by
    rw [pr.mem_rel_iff_forall B.2 D.2]
    intro x hx z hz
    obtain ⟨y, hy⟩ := pr.partition.nonempty_of_mem_parts C.2
    have hxy := (hc.1 x y).mp ((pr.mem_rel_iff_forall B.2 C.2).mp hBC x hx y hy)
    have hyz := (hc.1 y z).mp ((pr.mem_rel_iff_forall C.2 D.2).mp hCD y hy z hz)
    exact (hc.1 x z).mpr (trans_of ρ hxy hyz)
  antisymm := fun B C hBC hCB ↦ by
    apply Subtype.ext
    obtain ⟨x, hx⟩ := pr.partition.nonempty_of_mem_parts B.2
    obtain ⟨y, hy⟩ := pr.partition.nonempty_of_mem_parts C.2
    have hxy := (hc.1 x y).mp ((pr.mem_rel_iff_forall B.2 C.2).mp hBC x hx y hy)
    have hyx := (hc.1 y x).mp ((pr.mem_rel_iff_forall C.2 B.2).mp hCB y hy x hx)
    have hpart := (hc.part_eq_iff_preorder_equiv x y).mpr ⟨hxy, hyx⟩
    rwa [pr.partition.part_eq_of_mem B.2 hx, pr.partition.part_eq_of_mem C.2 hy] at hpart

/-- For any preorder `ρ`, the coarsest partition `(coarsestPairOfRel ρ).partition` equals
`Finpartition.ofSetoid (preorderEquivSetoid ρ)`. -/
theorem coarsestPairOfRel_partition_eq_ofSetoid (ρ : S → S → Prop) [IsPreorder S ρ]
    [DecidableRel (preorderEquivSetoid ρ).r] :
    (coarsestPairOfRel ρ).partition = Finpartition.ofSetoid (preorderEquivSetoid ρ) := by
  have hc := coarsestPairOfRel_isCoarsestInducing ρ
  set Q := Finpartition.ofSetoid (preorderEquivSetoid ρ)
  have hpart : ∀ x, (coarsestPairOfRel ρ).partition.part x = Q.part x := by
    intro x
    ext y
    rw [(coarsestPairOfRel ρ).partition.mem_part_iff_part_eq_part
      (Finset.mem_univ y) (Finset.mem_univ x),
      hc.part_eq_iff_preorder_equiv y x,
      Finpartition.mem_part_ofSetoid_iff_rel]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩⟩
  ext B
  constructor
  · intro hB
    obtain ⟨x, hx⟩ := (coarsestPairOfRel ρ).partition.nonempty_of_mem_parts hB
    rw [← (coarsestPairOfRel ρ).partition.part_eq_of_mem hB hx, hpart x]
    exact Q.part_mem.mpr (Finset.mem_univ x)
  · intro hB
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hB
    rw [← Q.part_eq_of_mem hB hx, ← hpart x]
    exact (coarsestPairOfRel ρ).partition.part_mem.mpr (Finset.mem_univ x)

end PartitionRelPair

section MaxSimulation

variable {S L : Type*}

/-- The maximal simulation `∼_I` on an LTS `T` included in an initial relation `I`
(`main.tex:387-390`). -/
def maxSim (T : LTS S L) (I : S → S → Prop) (u v : S) : Prop :=
  ∃ ρ : S → S → Prop, (∀ x y, ρ x y → I x y) ∧ T.IsHomSimulation ρ ∧ ρ u v

/-- Every simulation included in `I` is included in `maxSim T I`. -/
theorem le_maxSim {T : LTS S L} {I ρ : S → S → Prop}
    (hI : ∀ x y, ρ x y → I x y) (hsim : T.IsHomSimulation ρ) {u v : S} (h : ρ u v) :
    maxSim T I u v :=
  ⟨ρ, hI, hsim, h⟩

/-- `maxSim T I` is included in `I`. -/
theorem maxSim_subset {T : LTS S L} {I : S → S → Prop} {u v : S} (h : maxSim T I u v) :
    I u v := by
  obtain ⟨ρ, hI, _, huv⟩ := h
  exact hI u v huv

/-- `maxSim T I` is itself a simulation on `T`. -/
theorem maxSim_isHomSimulation (T : LTS S L) (I : S → S → Prop) :
    T.IsHomSimulation (maxSim T I) := by
  rintro u v ⟨ρ, hI, hsim, huv⟩ a u' htr
  obtain ⟨v', htr', hρ'⟩ := hsim huv a u' htr
  exact ⟨v', htr', ρ, hI, hsim, hρ'⟩

/-- Uniqueness of the maximal simulation included in `I` (`main.tex:387-389`). -/
theorem eq_maxSim_of_greatest {T : LTS S L} {I R : S → S → Prop}
    (hI : ∀ x y, R x y → I x y) (hsim : T.IsHomSimulation R)
    (hmax : ∀ ρ : S → S → Prop, (∀ x y, ρ x y → I x y) → T.IsHomSimulation ρ →
      ∀ x y, ρ x y → R x y) :
    ∀ u v, R u v ↔ maxSim T I u v := by
  intro u v
  exact ⟨fun h ↦ le_maxSim hI hsim h, fun ⟨ρ, hρI, hρsim, hρuv⟩ ↦ hmax ρ hρI hρsim u v hρuv⟩

/-- Whenever `I` is a preorder on `S`, `maxSim T I` is a preorder on `S` (`main.tex:389-390`). -/
instance maxSim_isPreorder (T : LTS S L) (I : S → S → Prop) [IsPreorder S I] :
    IsPreorder S (maxSim T I) where
  refl := fun s ↦
    ⟨Eq, fun _ _ h ↦ h ▸ refl_of I _, fun _ _ h _ _ htr ↦ ⟨_, h ▸ htr, rfl⟩, rfl⟩
  trans := fun x y z hxy hyz ↦ by
    refine ⟨Relation.Comp (maxSim T I) (maxSim T I), ?_,
      LTS.IsSimulation.comp _ _ (maxSim_isHomSimulation T I) (maxSim_isHomSimulation T I),
      y, hxy, hyz⟩
    rintro u w ⟨v, huv, hvw⟩
    exact trans_of I (maxSim_subset huv) (maxSim_subset hvw)

/-- When the initial preorder is the universal relation, `maxSim` coincides with upstream
`Cslib.LTS.HomSimilarity`. -/
theorem maxSim_top_iff_homSimilarity (T : LTS S L) (u v : S) :
    maxSim T (fun _ _ ↦ True) u v ↔ T.HomSimilarity u v := by
  constructor
  · rintro ⟨ρ, _, hsim, huv⟩
    exact ⟨ρ, huv, hsim⟩
  · rintro ⟨ρ, huv, hsim⟩
    exact ⟨ρ, fun _ _ _ ↦ trivial, hsim, huv⟩

/-- Monotonicity of `maxSim` in the initial relation `I`. -/
theorem maxSim_mono {T : LTS S L} {I J : S → S → Prop} (hIJ : ∀ x y, I x y → J x y)
    {u v : S} (h : maxSim T I u v) : maxSim T J u v := by
  obtain ⟨ρ, hI, hsim, huv⟩ := h
  exact ⟨ρ, fun x y hr ↦ hIJ x y (hI x y hr), hsim, huv⟩

/-- The output preorder `Out`: `(u, v) ∈ Out` iff `out(u) ⊆ out(v)` (`main.tex:484-486`). -/
def outputPreorder (T : LTS S L) (u v : S) : Prop :=
  ∀ a : L, T.HasOutLabel u a → T.HasOutLabel v a

/-- Semantic characterization of `outputPreorder`. -/
theorem outputPreorder_iff (T : LTS S L) (u v : S) :
    outputPreorder T u v ↔ ∀ a : L, T.HasOutLabel u a → T.HasOutLabel v a :=
  Iff.rfl

/-- `outputPreorder T` is a preorder on `S` (`main.tex:492-493`). -/
instance outputPreorder_isPreorder (T : LTS S L) : IsPreorder S (outputPreorder T) where
  refl := fun _ _ h ↦ h
  trans := fun _ _ _ h₁ h₂ a ha ↦ h₂ a (h₁ a ha)

/-- The intersection `I ∩ Out` of an initial relation `I` with the output preorder. -/
def interOut (T : LTS S L) (I : S → S → Prop) (u v : S) : Prop :=
  I u v ∧ outputPreorder T u v

/-- Semantic characterization of `interOut`. -/
theorem interOut_iff (T : LTS S L) (I : S → S → Prop) (u v : S) :
    interOut T I u v ↔ I u v ∧ outputPreorder T u v :=
  Iff.rfl

/-- Whenever `I` is a preorder, `I ∩ Out` is also a preorder (`main.tex:492-493`). -/
instance interOut_isPreorder (T : LTS S L) (I : S → S → Prop) [IsPreorder S I] :
    IsPreorder S (interOut T I) where
  refl := fun x ↦ ⟨refl_of I x, refl_of (outputPreorder T) x⟩
  trans := fun _ _ _ h₁ h₂ ↦ ⟨trans_of I h₁.1 h₂.1, trans_of (outputPreorder T) h₁.2 h₂.2⟩

/-- Every simulation on `T` is included in `outputPreorder T` (`main.tex:494-495`). -/
theorem isHomSimulation_subset_outputPreorder {T : LTS S L} {ρ : S → S → Prop}
    (hsim : T.IsHomSimulation ρ) {u v : S} (huv : ρ u v) : outputPreorder T u v := by
  rintro a ⟨u', htr⟩
  obtain ⟨v', htr', _⟩ := hsim huv a u' htr
  exact ⟨v', htr'⟩

/-- Replacing `I` by `I ∩ Out` leaves the maximal simulation unchanged: `∼_{I ∩ Out} = ∼_I`
(`main.tex:493-497`). -/
theorem maxSim_interOut_iff (T : LTS S L) (I : S → S → Prop) (u v : S) :
    maxSim T (interOut T I) u v ↔ maxSim T I u v := by
  constructor
  · exact maxSim_mono (fun _ _ h ↦ h.1)
  · rintro ⟨ρ, hI, hsim, huv⟩
    exact ⟨ρ, fun x y hr ↦ ⟨hI x y hr, isHomSimulation_subset_outputPreorder hsim hr⟩, hsim, huv⟩

end MaxSimulation

section ImagesAndLabels

section StateImages

variable {S L : Type*} [Fintype S]

/-- The `a`-post-image `δ_a(v) = {w ∈ S | T.Tr v a w}` (`main.tex:39-40, 373`). -/
noncomputable def postImage (T : LTS S L) (a : L) (v : S) : Finset S := by
  classical exact Finset.univ.filter (fun w ↦ T.Tr v a w)

/-- Membership in `postImage T a v`. -/
@[simp]
theorem mem_postImage (T : LTS S L) (a : L) (v w : S) :
    w ∈ postImage T a v ↔ T.Tr v a w := by
  classical
  simp [postImage]

/-- Coercion of `postImage T a v` to `Set S` agrees with `Cslib.LTS.image`. -/
theorem coe_postImage_eq_image (T : LTS S L) (a : L) (v : S) :
    (postImage T a v : Set S) = T.image v a := by
  ext w
  exact mem_postImage T a v w

/-- The `a`-pre-image `δ_a⁻¹(X) = {u ∈ S | ∃ w ∈ X, T.Tr u a w}` (`main.tex:39, 352`). -/
noncomputable def preImage (T : LTS S L) (a : L) (X : Finset S) : Finset S := by
  classical exact Finset.univ.filter (fun u ↦ ∃ w ∈ X, T.Tr u a w)

/-- Membership in `preImage T a X`. -/
theorem mem_preImage (T : LTS S L) (a : L) (X : Finset S) (u : S) :
    u ∈ preImage T a X ↔ ∃ w ∈ X, T.Tr u a w := by
  classical
  simp [preImage]

/-- Coercion of `preImage T a X` to `Set S` agrees with `T.reverse.setImage`. -/
theorem coe_preImage_eq_reverse_setImage (T : LTS S L) (a : L) (X : Finset S) :
    (preImage T a X : Set S) = T.reverse.setImage (X : Set S) a := by
  ext u
  simp [mem_preImage, LTS.mem_setImage, LTS.reverse_tr]

/-- Monotonicity of `preImage T a`. -/
@[gcongr]
theorem preImage_mono (T : LTS S L) (a : L) {X Y : Finset S} (hXY : X ⊆ Y) :
    preImage T a X ⊆ preImage T a Y := by
  intro u hu
  obtain ⟨w, hwX, htr⟩ := (mem_preImage T a X u).mp hu
  exact (mem_preImage T a Y u).mpr ⟨w, hXY hwX, htr⟩

/-- `preImage T a ∅ = ∅`. -/
@[simp]
theorem preImage_empty (T : LTS S L) (a : L) : preImage T a ∅ = ∅ := by
  ext u
  simp [mem_preImage]

/-- `preImage` distributes over binary unions. -/
@[simp]
theorem preImage_union [DecidableEq S] (T : LTS S L) (a : L) (X Y : Finset S) :
    preImage T a (X ∪ Y) = preImage T a X ∪ preImage T a Y := by
  ext u
  simp only [mem_preImage, Finset.mem_union]
  constructor
  · rintro ⟨w, hw | hw, htr⟩
    · exact Or.inl ⟨w, hw, htr⟩
    · exact Or.inr ⟨w, hw, htr⟩
  · rintro (⟨w, hw, htr⟩ | ⟨w, hw, htr⟩)
    · exact ⟨w, Or.inl hw, htr⟩
    · exact ⟨w, Or.inr hw, htr⟩

/-- A state `v` lies in `δ_a⁻¹(S)` iff `T.HasOutLabel v a`. -/
theorem mem_preImage_univ_iff_hasOutLabel (T : LTS S L) (a : L) (v : S) :
    v ∈ preImage T a Finset.univ ↔ T.HasOutLabel v a := by
  rw [mem_preImage]
  exact ⟨fun ⟨w, _, h⟩ ↦ ⟨w, h⟩, fun ⟨w, h⟩ ↦ ⟨w, Finset.mem_univ w, h⟩⟩

/-- The literal formula `⋂_{a ∈ Σ} δ_a⁻¹(S) × δ_a⁻¹(S)` appearing on `main.tex:485`, recorded
separately to document the notational typo against `main.tex:486`. -/
def literalOutFormula (T : LTS S L) (u v : S) : Prop :=
  ∀ a : L, u ∈ preImage T a Finset.univ ∧ v ∈ preImage T a Finset.univ

/-- Counterexample for Formalization Note 2 (`main.tex:485` vs `main.tex:486`): on a 2-state,
1-label LTS with one transition `0 -0-> 0` and sink state `1`, `literalOutFormula` is not
reflexive at `1` and disagrees with `outputPreorder`. -/
theorem literalOutFormula_ne_outputPreorder :
    ∃ (T : LTS (Fin 2) (Fin 1)) (u v : Fin 2),
      outputPreorder T u v ∧ ¬literalOutFormula T u v := by
  let T : LTS (Fin 2) (Fin 1) := { Tr := fun s _ t ↦ s = 0 ∧ t = 0 }
  refine ⟨T, 1, 1, refl_of (outputPreorder T) 1, ?_⟩
  intro h
  obtain ⟨w, htr⟩ := (mem_preImage_univ_iff_hasOutLabel T 0 1).mp (h 0).1
  exact (by decide : (1 : Fin 2) ≠ 0) htr.1

end StateImages

section LabelSets

variable {S L : Type*} [Fintype L]

/-- The set of input labels `in(v) = {a ∈ Σ | δ_a⁻¹(v) ≠ ∅}` of a state `v` (`main.tex:481-482`).
-/
noncomputable def inLabels (T : LTS S L) (v : S) : Finset L := by
  classical exact Finset.univ.filter (fun a ↦ ∃ u, T.Tr u a v)

/-- Membership in `inLabels T v` coincides with `T.reverse.HasOutLabel v a`. -/
theorem mem_inLabels (T : LTS S L) (v : S) (a : L) :
    a ∈ inLabels T v ↔ T.reverse.HasOutLabel v a := by
  classical
  simp [inLabels, LTS.reverse_hasOutLabel]

/-- The set of input labels `in(B) = {a ∈ Σ | δ_a⁻¹(B) ≠ ∅}` of a set of states `B`. -/
noncomputable def inLabelsBlock (T : LTS S L) (B : Finset S) : Finset L := by
  classical exact Finset.univ.filter (fun a ↦ ∃ u, ∃ w ∈ B, T.Tr u a w)

/-- Membership in `inLabelsBlock T B`. -/
theorem mem_inLabelsBlock (T : LTS S L) (B : Finset S) (a : L) :
    a ∈ inLabelsBlock T B ↔ ∃ u, ∃ w ∈ B, T.Tr u a w := by
  classical
  simp [inLabelsBlock]

/-- Equivalence between `a ∈ inLabelsBlock T B` and `(preImage T a B).Nonempty`. -/
theorem mem_inLabelsBlock_iff_preImage_nonempty [Fintype S] (T : LTS S L) (B : Finset S) (a : L) :
    a ∈ inLabelsBlock T B ↔ (preImage T a B).Nonempty := by
  simp only [mem_inLabelsBlock, Finset.Nonempty, mem_preImage]

/-- `inLabelsBlock T B` is the union of `inLabels T v` over `v ∈ B`. -/
theorem inLabelsBlock_eq_biUnion [DecidableEq L] (T : LTS S L) (B : Finset S) :
    inLabelsBlock T B = B.biUnion (inLabels T) := by
  ext a
  simp only [mem_inLabelsBlock, Finset.mem_biUnion, mem_inLabels, LTS.reverse_hasOutLabel]
  exact ⟨fun ⟨u, w, hw, htr⟩ ↦ ⟨w, hw, u, htr⟩, fun ⟨w, hw, u, htr⟩ ↦ ⟨u, w, hw, htr⟩⟩

/-- Monotonicity of `inLabelsBlock`. -/
@[gcongr]
theorem inLabelsBlock_mono (T : LTS S L) {B C : Finset S} (hBC : B ⊆ C) :
    inLabelsBlock T B ⊆ inLabelsBlock T C := by
  intro a ha
  obtain ⟨u, w, hwB, htr⟩ := (mem_inLabelsBlock T B a).mp ha
  exact (mem_inLabelsBlock T C a).mpr ⟨u, w, hBC hwB, htr⟩

/-- The set of output labels `out(v) = {a ∈ Σ | δ_a(v) ≠ ∅}` of a state `v` (`main.tex:483-484`).
-/
noncomputable def outLabels (T : LTS S L) (v : S) : Finset L := by
  classical exact Finset.univ.filter (fun a ↦ T.HasOutLabel v a)

/-- Membership in `outLabels T v`. -/
@[simp]
theorem mem_outLabels (T : LTS S L) (v : S) (a : L) :
    a ∈ outLabels T v ↔ T.HasOutLabel v a := by
  classical
  simp [outLabels]

/-- Coercion of `outLabels T v` to `Set L` coincides with `Cslib.LTS.outgoingLabels`. -/
theorem coe_outLabels_eq_outgoingLabels (T : LTS S L) (v : S) :
    (outLabels T v : Set L) = T.outgoingLabels v := by
  ext a
  exact mem_outLabels T v a

/-- `outputPreorder T u v` holds iff `outLabels T u ⊆ outLabels T v` (`main.tex:486`). -/
theorem outputPreorder_iff_outLabels_subset (T : LTS S L) (u v : S) :
    outputPreorder T u v ↔ outLabels T u ⊆ outLabels T v := by
  simp only [outputPreorder, Finset.subset_iff, mem_outLabels]

/-- A state `v` has output label `a` iff `v ∈ δ_a⁻¹(S)`. -/
theorem mem_preImage_univ_iff_mem_outLabels [Fintype S] (T : LTS S L) (a : L) (v : S) :
    v ∈ preImage T a Finset.univ ↔ a ∈ outLabels T v := by
  rw [mem_preImage_univ_iff_hasOutLabel, mem_outLabels]

end LabelSets

end ImagesAndLabels

section SplitOperation

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The partition-splitting operator `Split(P, R)` (`main.tex:450-452`), implemented canonically
as `P ⊓ Finpartition.bipartition R`. -/
noncomputable def splitPartition (P : Finpartition (Finset.univ : Finset S)) (R : Finset S) :
    Finpartition (Finset.univ : Finset S) :=
  P ⊓ Finpartition.bipartition R

/-- `Split(P, R)` refines `P`. -/
theorem splitPartition_le (P : Finpartition (Finset.univ : Finset S)) (R : Finset S) :
    splitPartition P R ≤ P :=
  inf_le_left

/-- Explicit membership characterization of `splitPartition P R` (`main.tex:451-452`): its blocks
are the nonempty sets of the form `B ∩ R` or `B \ R` for `B ∈ P.parts`. -/
theorem mem_splitPartition_parts (P : Finpartition (Finset.univ : Finset S)) (R C : Finset S) :
    C ∈ (splitPartition P R).parts ↔
      C.Nonempty ∧ ∃ B ∈ P.parts, C = B ∩ R ∨ C = B \ R := by
  simp only [splitPartition, Finpartition.parts_inf, Finpartition.parts_bipartition,
    Finset.mem_erase, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton, Finset.bot_eq_empty, Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨hCne, ⟨B, A⟩, ⟨hB, _, hA | hA⟩, rfl⟩
    · subst hA
      exact ⟨hCne, B, hB, Or.inl rfl⟩
    · subst hA
      refine ⟨hCne, B, hB, Or.inr ?_⟩
      ext x
      simp [Finset.mem_sdiff]
  · rintro ⟨hCne, B, hB, rfl | rfl⟩
    · have hRne : R ≠ ∅ := by
        intro hR
        rw [hR, Finset.inter_empty] at hCne
        exact hCne rfl
      exact ⟨hCne, (B, R), ⟨hB, hRne, Or.inl rfl⟩, rfl⟩
    · have hRcne : Rᶜ ≠ ∅ := by
        intro hRc
        apply hCne
        ext x
        simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
        intro _
        by_contra hxR
        have hxRc : x ∈ Rᶜ := Finset.mem_compl.mpr hxR
        rw [hRc] at hxRc
        exact Finset.notMem_empty x hxRc
      refine ⟨hCne, (B, Rᶜ), ⟨hB, hRcne, Or.inr rfl⟩, ?_⟩
      ext x
      simp [Finset.mem_sdiff]

/-- Every block `C` of `Split(P, R)` is either contained in `R` or disjoint from `R`. -/
theorem subset_or_disjoint_of_mem_splitPartition
    {P : Finpartition (Finset.univ : Finset S)} {R C : Finset S}
    (hC : C ∈ (splitPartition P R).parts) : C ⊆ R ∨ Disjoint C R := by
  obtain ⟨_, B, _, rfl | rfl⟩ := (mem_splitPartition_parts P R C).mp hC
  · exact Or.inl Finset.inter_subset_right
  · exact Or.inr Finset.sdiff_disjoint

/-- Characterization of `(splitPartition P R).part x`: it equals `P.part x ∩ R` if `x ∈ R` and
`P.part x \ R` if `x ∉ R`. -/
theorem part_splitPartition (P : Finpartition (Finset.univ : Finset S)) (R : Finset S) (x : S) :
    (splitPartition P R).part x = if x ∈ R then P.part x ∩ R else P.part x \ R := by
  have hmem := (splitPartition P R).part_mem.mpr (Finset.mem_univ x)
  have hx := (splitPartition P R).mem_part_self.mpr (Finset.mem_univ x)
  obtain ⟨_, B, hB, hEq | hEq⟩ := (mem_splitPartition_parts P R _).mp hmem
  · have hxB : x ∈ B := (Finset.mem_inter.mp (hEq ▸ hx)).1
    have hxR : x ∈ R := (Finset.mem_inter.mp (hEq ▸ hx)).2
    simp [hxR, P.part_eq_of_mem hB hxB, hEq]
  · have hxB : x ∈ B := (Finset.mem_sdiff.mp (hEq ▸ hx)).1
    have hxR : x ∉ R := (Finset.mem_sdiff.mp (hEq ▸ hx)).2
    simp [hxR, P.part_eq_of_mem hB hxB, hEq]

/-- Two states lie in the same block of `Split(P, R)` iff they lie in the same block of `P` and
agree on membership in `R`. -/
theorem part_splitPartition_eq_iff (P : Finpartition (Finset.univ : Finset S)) (R : Finset S)
    (x y : S) :
    (splitPartition P R).part x = (splitPartition P R).part y ↔
      P.part x = P.part y ∧ (x ∈ R ↔ y ∈ R) := by
  constructor
  · intro h
    have hx : x ∈ (splitPartition P R).part y := by
      rw [← h]
      exact (splitPartition P R).mem_part_self.mpr (Finset.mem_univ x)
    rw [part_splitPartition] at hx
    by_cases hyR : y ∈ R
    · simp only [hyR, ↓reduceIte, Finset.mem_inter] at hx
      exact ⟨(P.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ y)).mp hx.1,
        ⟨fun _ ↦ hyR, fun _ ↦ hx.2⟩⟩
    · simp only [hyR, ↓reduceIte, Finset.mem_sdiff] at hx
      exact ⟨(P.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ y)).mp hx.1,
        ⟨fun h' ↦ (hx.2 h').elim, fun h' ↦ (hyR h').elim⟩⟩
  · rintro ⟨hP, hR⟩
    rw [part_splitPartition, part_splitPartition, hP]
    by_cases hxR : x ∈ R
    · simp [hxR, hR.mp hxR]
    · simp [hxR, mt hR.mpr hxR]

/-- `Split(P, R) = P` iff every block of `P` is either contained in `R` or disjoint from `R`. -/
theorem splitPartition_eq_self_iff (P : Finpartition (Finset.univ : Finset S)) (R : Finset S) :
    splitPartition P R = P ↔ ∀ B ∈ P.parts, B ⊆ R ∨ Disjoint B R := by
  constructor
  · intro h B hB
    rw [← h] at hB
    exact subset_or_disjoint_of_mem_splitPartition hB
  · intro h
    apply le_antisymm (splitPartition_le P R)
    intro B hB
    refine ⟨B, ?_, le_rfl⟩
    rw [mem_splitPartition_parts]
    refine ⟨P.nonempty_of_mem_parts hB, B, hB, ?_⟩
    rcases h B hB with hsub | hdisj
    · exact Or.inl (Finset.inter_eq_left.mpr hsub).symm
    · exact Or.inr (Finset.sdiff_eq_self_of_disjoint hdisj).symm

/-- Splitting by the empty set leaves any partition unchanged. -/
@[simp]
theorem splitPartition_empty (P : Finpartition (Finset.univ : Finset S)) :
    splitPartition P ∅ = P :=
  (splitPartition_eq_self_iff P ∅).mpr (fun _ _ ↦ Or.inr (Finset.disjoint_empty_right _))

/-- Key partition-splitting lemma (`main.tex:548-551`): if `Split(Q, Y) = Q` and `Y ⊆ Z`, then
`Split(Q, Z) = Split(Q, Z \ Y)`. -/
theorem splitPartition_sdiff_eq {Q : Finpartition (Finset.univ : Finset S)} {Y Z : Finset S}
    (hQ : splitPartition Q Y = Q) (hYZ : Y ⊆ Z) :
    splitPartition Q Z = splitPartition Q (Z \ Y) := by
  have hsplit := (splitPartition_eq_self_iff Q Y).mp hQ
  have hpart : ∀ x, (splitPartition Q Z).part x = (splitPartition Q (Z \ Y)).part x := by
    intro x
    ext y
    rw [(splitPartition Q Z).mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
      (splitPartition Q (Z \ Y)).mem_part_iff_part_eq_part
        (Finset.mem_univ y) (Finset.mem_univ x),
      part_splitPartition_eq_iff, part_splitPartition_eq_iff]
    constructor
    · rintro ⟨hQeq, hZ⟩
      refine ⟨hQeq, ?_⟩
      rcases hsplit (Q.part x) (Q.part_mem.mpr (Finset.mem_univ x)) with hsub | hdisj
      · have hxY : x ∈ Y := hsub (Q.mem_part_self.mpr (Finset.mem_univ x))
        have hyY : y ∈ Y := hsub ((Q.mem_part_iff_part_eq_part
          (Finset.mem_univ y) (Finset.mem_univ x)).mpr hQeq)
        simp [Finset.mem_sdiff, hxY, hyY]
      · have hxY : x ∉ Y := Finset.disjoint_left.mp hdisj
          (Q.mem_part_self.mpr (Finset.mem_univ x))
        have hyY : y ∉ Y := Finset.disjoint_left.mp hdisj
          ((Q.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x)).mpr hQeq)
        simp [Finset.mem_sdiff, hxY, hyY, hZ]
    · rintro ⟨hQeq, hZY⟩
      refine ⟨hQeq, ?_⟩
      rcases hsplit (Q.part x) (Q.part_mem.mpr (Finset.mem_univ x)) with hsub | hdisj
      · have hxY : x ∈ Y := hsub (Q.mem_part_self.mpr (Finset.mem_univ x))
        have hyY : y ∈ Y := hsub ((Q.mem_part_iff_part_eq_part
          (Finset.mem_univ y) (Finset.mem_univ x)).mpr hQeq)
        exact ⟨fun _ ↦ hYZ hxY, fun _ ↦ hYZ hyY⟩
      · have hxY : x ∉ Y := Finset.disjoint_left.mp hdisj
          (Q.mem_part_self.mpr (Finset.mem_univ x))
        have hyY : y ∉ Y := Finset.disjoint_left.mp hdisj
          ((Q.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x)).mpr hQeq)
        simpa [Finset.mem_sdiff, hxY, hyY] using hZY
  ext B
  constructor
  · intro hB
    obtain ⟨x, hx⟩ := (splitPartition Q Z).nonempty_of_mem_parts hB
    rw [← (splitPartition Q Z).part_eq_of_mem hB hx, hpart x]
    exact (splitPartition Q (Z \ Y)).part_mem.mpr (Finset.mem_univ x)
  · intro hB
    obtain ⟨x, hx⟩ := (splitPartition Q (Z \ Y)).nonempty_of_mem_parts hB
    rw [← (splitPartition Q (Z \ Y)).part_eq_of_mem hB hx, ← hpart x]
    exact (splitPartition Q Z).part_mem.mpr (Finset.mem_univ x)

/-- Lifting the block relation `Rel` across a refinement `P' ≤ P` (`main.tex:100`):
`{(C, D) ∈ P' × P' | (C_prev, D_prev) ∈ Rel}`. -/
noncomputable def liftRel (pr : PartitionRelPair S) (P' : Finpartition (Finset.univ : Finset S))
    (hle : P' ≤ pr.partition) : PartitionRelPair S where
  partition := P'
  rel := (P'.parts ×ˢ P'.parts).filter (fun CD ↦
    ∃ hC : CD.1 ∈ P'.parts, ∃ hD : CD.2 ∈ P'.parts,
      ((Finpartition.refinementParent hle ⟨CD.1, hC⟩).1,
       (Finpartition.refinementParent hle ⟨CD.2, hD⟩).1) ∈ pr.rel)
  rel_subset := Finset.filter_subset _ _

/-- The underlying partition of `liftRel pr P' hle` is `P'`. -/
@[simp]
theorem liftRel_partition (pr : PartitionRelPair S) (P' : Finpartition (Finset.univ : Finset S))
    (hle : P' ≤ pr.partition) : (liftRel pr P' hle).partition = P' := by
  rfl

/-- Membership characterization of `(liftRel pr P' hle).rel`. -/
theorem mem_liftRel {pr : PartitionRelPair S} {P' : Finpartition (Finset.univ : Finset S)}
    (hle : P' ≤ pr.partition) {C D : Finset S} (hC : C ∈ P'.parts) (hD : D ∈ P'.parts) :
    (C, D) ∈ (liftRel pr P' hle).rel ↔
      ((Finpartition.refinementParent hle ⟨C, hC⟩).1,
       (Finpartition.refinementParent hle ⟨D, hD⟩).1) ∈ pr.rel := by
  simp [liftRel, hC, hD]

/-- Lifting `Rel` to a refinement does not change the induced relation on states (`main.tex:457`).
-/
theorem inducedRel_liftRel (pr : PartitionRelPair S)
    (P' : Finpartition (Finset.univ : Finset S)) (hle : P' ≤ pr.partition) (x y : S) :
    (liftRel pr P' hle).inducedRel x y ↔ pr.inducedRel x y := by
  have hx : P'.part x ∈ P'.parts := P'.part_mem.mpr (Finset.mem_univ x)
  have hy : P'.part y ∈ P'.parts := P'.part_mem.mpr (Finset.mem_univ y)
  unfold PartitionRelPair.inducedRel
  rw [liftRel_partition, mem_liftRel hle hx hy,
    ← Finpartition.part_eq_refinementParent hle ⟨P'.part x, hx⟩
      (P'.mem_part_self.mpr (Finset.mem_univ x)),
    ← Finpartition.part_eq_refinementParent hle ⟨P'.part y, hy⟩
      (P'.mem_part_self.mpr (Finset.mem_univ y))]

/-- Lifting `Rel` preserves `relUnion` on each child block: `⋃ Rel'(C) = ⋃ Rel(C_prev)`. -/
theorem relUnion_liftRel (pr : PartitionRelPair S)
    (P' : Finpartition (Finset.univ : Finset S)) (hle : P' ≤ pr.partition)
    {C : Finset S} (hC : C ∈ P'.parts) :
    (liftRel pr P' hle).relUnion C =
      pr.relUnion (Finpartition.refinementParent hle ⟨C, hC⟩).1 := by
  obtain ⟨x, hxC⟩ := P'.nonempty_of_mem_parts hC
  have hxP : x ∈ (Finpartition.refinementParent hle ⟨C, hC⟩).1 :=
    Finpartition.le_refinementParent hle ⟨C, hC⟩ hxC
  ext w
  rw [(liftRel pr P' hle).mem_relUnion_iff_inducedRel hC hxC w,
    pr.mem_relUnion_iff_inducedRel (Finpartition.refinementParent hle ⟨C, hC⟩).2 hxP w,
    inducedRel_liftRel]

end SplitOperation

section IncrementalOutInit

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- One step of the incremental initialization of `⟨P_{I ∩ Out}, Rel_{I ∩ Out}⟩`
(`main.tex:692-700`): split `P` by `δ_a⁻¹(S)` and remove all pairs `(C, D)` with `C ⊆ δ_a⁻¹(S)`
and `Disjoint D (δ_a⁻¹(S))`. -/
noncomputable def refineByOutLabel (T : LTS S L) (pr : PartitionRelPair S) (a : L) :
    PartitionRelPair S := by
  classical
  let R := preImage T a Finset.univ
  let lifted := liftRel pr (splitPartition pr.partition R) (splitPartition_le pr.partition R)
  exact
    { partition := lifted.partition
      rel := lifted.rel.filter (fun CD ↦ ¬(CD.1 ⊆ R ∧ Disjoint CD.2 R))
      rel_subset := (Finset.filter_subset _ _).trans lifted.rel_subset }

/-- The underlying partition of `refineByOutLabel T pr a` is `splitPartition pr.partition R`. -/
@[simp]
theorem refineByOutLabel_partition (T : LTS S L) (pr : PartitionRelPair S) (a : L) :
    (refineByOutLabel T pr a).partition =
      splitPartition pr.partition (preImage T a Finset.univ) := by
  classical
  rfl

/-- Effect of `refineByOutLabel T pr a` on the induced relation. -/
theorem inducedRel_refineByOutLabel (T : LTS S L) (pr : PartitionRelPair S) (a : L) (x y : S) :
    (refineByOutLabel T pr a).inducedRel x y ↔
      pr.inducedRel x y ∧ (T.HasOutLabel x a → T.HasOutLabel y a) := by
  classical
  set R := preImage T a Finset.univ
  set P' := splitPartition pr.partition R
  set lifted := liftRel pr P' (splitPartition_le pr.partition R)
  have hxP : P'.part x ∈ P'.parts := P'.part_mem.mpr (Finset.mem_univ x)
  have hyP : P'.part y ∈ P'.parts := P'.part_mem.mpr (Finset.mem_univ y)
  have hmem : (refineByOutLabel T pr a).inducedRel x y ↔
      lifted.inducedRel x y ∧ ¬(P'.part x ⊆ R ∧ Disjoint (P'.part y) R) := by
    unfold PartitionRelPair.inducedRel
    rw [refineByOutLabel_partition, liftRel_partition]
    simp [refineByOutLabel, lifted, P', R]
  rw [hmem, inducedRel_liftRel]
  have hsub_iff : P'.part x ⊆ R ↔ x ∈ R := by
    constructor
    · intro h; exact h (P'.mem_part_self.mpr (Finset.mem_univ x))
    · intro hxR
      rcases subset_or_disjoint_of_mem_splitPartition hxP with hsub | hdisj
      · exact hsub
      · exact (Finset.disjoint_left.mp hdisj (P'.mem_part_self.mpr (Finset.mem_univ x)) hxR).elim
  have hdisj_iff : Disjoint (P'.part y) R ↔ y ∉ R := by
    constructor
    · intro h; exact Finset.disjoint_left.mp h (P'.mem_part_self.mpr (Finset.mem_univ y))
    · intro hyR
      rcases subset_or_disjoint_of_mem_splitPartition hyP with hsub | hdisj
      · exact (hyR (hsub (P'.mem_part_self.mpr (Finset.mem_univ y)))).elim
      · exact hdisj
  rw [hsub_iff, hdisj_iff, mem_preImage_univ_iff_hasOutLabel, mem_preImage_univ_iff_hasOutLabel]
  tauto

/-- Effect of `refineByOutLabel T pr a` on partition blocks. -/
theorem part_refineByOutLabel_eq_iff (T : LTS S L) (pr : PartitionRelPair S) (a : L) (x y : S) :
    (refineByOutLabel T pr a).partition.part x = (refineByOutLabel T pr a).partition.part y ↔
      pr.partition.part x = pr.partition.part y ∧ (T.HasOutLabel x a ↔ T.HasOutLabel y a) := by
  rw [refineByOutLabel_partition, part_splitPartition_eq_iff,
    mem_preImage_univ_iff_hasOutLabel, mem_preImage_univ_iff_hasOutLabel]

/-- Folding `refineByOutLabel` over a list of labels. -/
noncomputable def refineByOutLabels (T : LTS S L) (pr : PartitionRelPair S) (as : List L) :
    PartitionRelPair S :=
  as.foldl (refineByOutLabel T) pr

/-- Folding `refineByOutLabel` over a list `as` intersects the induced relation with output
inclusion on `as`. -/
theorem inducedRel_refineByOutLabels (T : LTS S L) (pr : PartitionRelPair S) (as : List L)
    (x y : S) :
    (refineByOutLabels T pr as).inducedRel x y ↔
      pr.inducedRel x y ∧ ∀ a ∈ as, T.HasOutLabel x a → T.HasOutLabel y a := by
  induction as generalizing pr with
  | nil => simp [refineByOutLabels]
  | cons a rest ih =>
    change (refineByOutLabels T (refineByOutLabel T pr a) rest).inducedRel x y ↔ _
    rw [ih (refineByOutLabel T pr a), inducedRel_refineByOutLabel]
    simp only [List.mem_cons]
    aesop

/-- Folding `refineByOutLabel` over a list `as` refines the partition by agreement on all labels
in `as`. -/
theorem part_refineByOutLabels_eq_iff (T : LTS S L) (pr : PartitionRelPair S) (as : List L)
    (x y : S) :
    (refineByOutLabels T pr as).partition.part x = (refineByOutLabels T pr as).partition.part y ↔
      pr.partition.part x = pr.partition.part y ∧
        ∀ a ∈ as, (T.HasOutLabel x a ↔ T.HasOutLabel y a) := by
  induction as generalizing pr with
  | nil => simp [refineByOutLabels]
  | cons a rest ih =>
    change (refineByOutLabels T (refineByOutLabel T pr a) rest).partition.part x =
      (refineByOutLabels T (refineByOutLabel T pr a) rest).partition.part y ↔ _
    rw [ih (refineByOutLabel T pr a), part_refineByOutLabel_eq_iff]
    simp only [List.mem_cons]
    aesop

/-- Correctness of the incremental initialization procedure (`main.tex:692-700`): starting from
the coarsest partition-relation pair inducing a preorder `I`, folding `refineByOutLabel` over any
list containing every label in `L` produces the exact coarsest partition-relation pair inducing
`I ∩ Out`. -/
theorem refineByOutLabels_isCoarsestInducing (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {pr : PartitionRelPair S} (hc : pr.IsCoarsestInducing I) {as : List L}
    (has : ∀ a : L, a ∈ as) :
    (refineByOutLabels T pr as).IsCoarsestInducing (interOut T I) := by
  have hind : ∀ x y, (refineByOutLabels T pr as).inducedRel x y ↔ interOut T I x y := by
    intro x y
    rw [inducedRel_refineByOutLabels, hc.1 x y, interOut, outputPreorder]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun a ↦ h2 a (has a)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun a _ ↦ h2 a⟩⟩
  refine ⟨hind, fun x y ↦ ?_⟩
  rw [part_refineByOutLabels_eq_iff, hc.part_eq_iff_preorder_equiv x y]
  have hIO_equiv :
      (∀ z, interOut T I x z ↔ interOut T I y z) ∧
      (∀ z, interOut T I z x ↔ interOut T I z y) ↔
      interOut T I x y ∧ interOut T I y x := by
    constructor
    · rintro ⟨h1, _⟩
      exact ⟨(h1 y).mpr (refl_of (interOut T I) y), (h1 x).mp (refl_of (interOut T I) x)⟩
    · rintro ⟨hxy, hyx⟩
      exact ⟨fun z ↦ ⟨fun h ↦ trans_of (interOut T I) hyx h,
        fun h ↦ trans_of (interOut T I) hxy h⟩,
        fun z ↦ ⟨fun h ↦ trans_of (interOut T I) h hxy,
        fun h ↦ trans_of (interOut T I) h hyx⟩⟩
  rw [hIO_equiv]
  simp only [interOut, outputPreorder]
  constructor
  · rintro ⟨⟨hxy, hyx⟩, hout⟩
    exact ⟨⟨hxy, fun a h ↦ (hout a (has a)).mp h⟩, ⟨hyx, fun a h ↦ (hout a (has a)).mpr h⟩⟩
  · rintro ⟨⟨hxy, hout1⟩, ⟨hyx, hout2⟩⟩
    exact ⟨⟨hxy, hyx⟩, fun a _ ↦ ⟨hout1 a, hout2 a⟩⟩

end IncrementalOutInit

end Papers.arxiv_2307_04235
