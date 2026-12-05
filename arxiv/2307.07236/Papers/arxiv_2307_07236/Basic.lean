module

/- Source paper attribution (adapted work):
   Adapted from: Pavel S. Gevorgyan, A. A. Nazaryan, "On Orbits and
   Bi-invariant Subsets of Binary G-Spaces", arXiv:2307.07236 (2023-07-14),
   https://arxiv.org/abs/2307.07236 (DOI: 10.1134/S0001434621010053;
   Math. Notes 109:1 (2021), 38-45). Copyright (c) 2021/2023 Pavel S.
   Gevorgyan and A. A. Nazaryan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/; legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization
   adapted from the source paper; no endorsement by the original authors is
   implied.
-/

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction

import TauCeti.GroupTheory.GroupAction.Effective

/-!
# Basic Notions and Notation for Binary $G$-Spaces

This module formalizes Section 2 (*Basic Notions And Notation*) of Pavel S. Gevorgyan and
A. A. Nazaryan, *"On Orbits and Bi-invariant Subsets of Binary $G$-Spaces"* (`arXiv:2307.07236`),
building directly on canonical group-action, subgroup, and binary-action types (`MulAction`,
`ContinuousSMul`, `BinaryMulAction`, `BinaryMulAction.IsContinuous`, `Subgroup.normalizer`, and
`_root_.commutator`).

## Main declarations

- **Action kernel and effectiveness**:
  `BinaryGSpace.actionKernel`, `BinaryGSpace.actionKernel_def`,
  `BinaryGSpace.mem_actionKernel_iff`, `BinaryGSpace.actionKernel_eq_bot_iff_faithfulSMul`.
- **Binary actions from axioms**:
  `BinaryGSpace.ofBinaryActionAxioms`, `BinaryGSpace.ofBinaryActionAxioms_act`,
  `BinaryGSpace.isContinuous_ofBinaryActionAxioms`.
- **Bi-invariant subsets and binary subspaces**:
  `BinaryGSpace.binarySubspace`, `BinaryGSpace.binarySubspace_def`,
  `BinaryGSpace.binarySubspace_act`, `BinaryGSpace.isContinuous_binarySubspace`.
- **Binary orbits and distributivity**:
  `BinaryGSpace.orbit_minimal_biInvariant`, `BinaryGSpace.pointImage_self_subset_orbit`,
  `BinaryGSpace.isDistributive_binaryAction_iff`.
- **Normalizer and commutator subgroup**:
  `BinaryGSpace.mem_normalizer_iff_inv_mul_conj_image_eq`,
  `BinaryGSpace.le_normalizer_iff_normal_subgroupOf`, `BinaryGSpace.normalizer_eq_top_of_normal`,
  `BinaryGSpace.commutator_eq_closure_inv_commutator`, `BinaryGSpace.commutator_normal`,
  `BinaryGSpace.commutator_eq_bot_iff_isMulCommutative`.

## Source correspondence

`gevorgyan_nazaryan.tex` (Section 2, lines 52--118):
- **Lines 54--60 ($G$-spaces and continuous actions)**: canonical `[Group G]`, `[MulAction G X]`,
  `[TopologicalSpace G]`, `[TopologicalSpace X]`, and `[ContinuousSMul G X]`.
- **Lines 62--65 (action kernel $\mathrm{Ker}\,\alpha$ and effectiveness)**:
  `BinaryGSpace.actionKernel`, `BinaryGSpace.actionKernel_def`,
  `BinaryGSpace.mem_actionKernel_iff`, `BinaryGSpace.actionKernel_eq_bot_iff_faithfulSMul`.
- **Definition 1 (`\label{def1}`, lines 67--79)**:
  `BinaryMulAction`, `BinaryMulAction.IsContinuous`, `BinaryGSpace.ofBinaryActionAxioms`,
  `BinaryGSpace.ofBinaryActionAxioms_act`, `BinaryGSpace.isContinuous_ofBinaryActionAxioms`.
- **Lines 81--89 (binary images $g(A, A)$, $K(A, A)$, bi-invariance, binary $G$-subspace)**:
  `BinaryMulAction.elemImage`, `BinaryMulAction.setImage`, `BinaryMulAction.fullImage`,
  `BinaryMulAction.IsBiInvariant`, `BinaryGSpace.binarySubspace`,
  `BinaryGSpace.binarySubspace_def`, `BinaryGSpace.binarySubspace_act`,
  `BinaryGSpace.isContinuous_binarySubspace`.
- **Definition 2 (`\label{def-orbita}`, lines 91--96)**:
  `BinaryMulAction.orbit`, `BinaryGSpace.orbit_minimal_biInvariant`,
  `BinaryGSpace.pointImage_self_subset_orbit`.
- **Definition 3 (`\label{eq1-1}`, lines 98--104)**:
  `BinaryMulAction.IsDistributive`, `BinaryGSpace.isDistributive_binaryAction_iff`.
- **Lines 108--114 (normalizer $N_G(H)$ and commutator subgroup $G' = [G, G]$)**:
  `Subgroup.normalizer`, `BinaryGSpace.mem_normalizer_iff_inv_mul_conj_image_eq`,
  `BinaryGSpace.le_normalizer_iff_normal_subgroupOf`, `BinaryGSpace.normalizer_eq_top_of_normal`,
  `_root_.commutator`, `BinaryGSpace.commutator_eq_closure_inv_commutator`,
  `BinaryGSpace.commutator_normal`, `BinaryGSpace.commutator_eq_bot_iff_isMulCommutative`.

## Formalization Notes

None.
-/

@[expose] public section

/-- A binary monoid action of `G` on `X`. -/
structure BinaryMulAction (G X : Type*) [Monoid G] where
  /-- The binary action map `(g, x₁, x₂) ↦ act g x₁ x₂`. -/
  act : G → X → X → X
  /-- Multiplicativity in the first argument: `act (g * h) x₁ x₂ = act g x₁ (act h x₁ x₂)`. -/
  mul_act : ∀ (g h : G) (x₁ x₂ : X), act (g * h) x₁ x₂ = act g x₁ (act h x₁ x₂)
  /-- Identity law: `act 1 x₁ x₂ = x₂`. -/
  one_act : ∀ x₁ x₂ : X, act 1 x₁ x₂ = x₂

namespace BinaryMulAction

attribute [simp] one_act

/-- Joint continuity of a binary action on `G × X × X`. -/
def IsContinuous {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    (α : BinaryMulAction G X) : Prop :=
  Continuous fun p : G × X × X ↦ α.act p.1 p.2.1 p.2.2

theorem isContinuous_iff {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    {α : BinaryMulAction G X} :
    α.IsContinuous ↔ Continuous fun p : G × X × X ↦ α.act p.1 p.2.1 p.2.2 :=
  Iff.rfl

/-- Bi-invariance of a subset `A ⊆ X` under a binary action `α`. -/
def IsBiInvariant {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (A : Set X) : Prop :=
  ∀ g : G, ∀ x₁ ∈ A, ∀ x₂ ∈ A, α.act g x₁ x₂ ∈ A

theorem isBiInvariant_iff {G X : Type*} [Monoid G] {α : BinaryMulAction G X} {A : Set X} :
    α.IsBiInvariant A ↔ ∀ g : G, ∀ x₁ ∈ A, ∀ x₂ ∈ A, α.act g x₁ x₂ ∈ A :=
  Iff.rfl

/-- Restriction of a binary action `α` to a bi-invariant subset `A`. -/
def restrict {G X : Type*} [Monoid G] (α : BinaryMulAction G X) {A : Set X}
    (hA : α.IsBiInvariant A) : BinaryMulAction G A where
  act g x₁ x₂ := ⟨α.act g x₁.1 x₂.1, hA g x₁.1 x₁.2 x₂.1 x₂.2⟩
  mul_act g h x₁ x₂ := Subtype.ext (α.mul_act g h x₁.1 x₂.1)
  one_act x₁ x₂ := Subtype.ext (α.one_act x₁.1 x₂.1)

theorem IsContinuous.restrict {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    {α : BinaryMulAction G X} (hα : α.IsContinuous) {A : Set X} (hA : α.IsBiInvariant A) :
    (α.restrict hA).IsContinuous := by
  refine Continuous.subtype_mk ?_ _
  exact hα.comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))

/-- Single-step pointwise image `G(x₁, x₂)` of a pair `(x₁, x₂)`. -/
def pointImage {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x₁ x₂ : X) : Set X :=
  {y | ∃ g : G, α.act g x₁ x₂ = y}

theorem mem_pointImage_iff {G X : Type*} [Monoid G] {α : BinaryMulAction G X} {x₁ x₂ y : X} :
    y ∈ α.pointImage x₁ x₂ ↔ ∃ g : G, α.act g x₁ x₂ = y :=
  Iff.rfl

/-- Full binary image `G(A, B)` of two subsets `A, B ⊆ X`. -/
def fullImage {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (A B : Set X) : Set X :=
  {y | ∃ g : G, ∃ a ∈ A, ∃ b ∈ B, α.act g a b = y}

theorem mem_fullImage_iff {G X : Type*} [Monoid G] {α : BinaryMulAction G X} {A B : Set X} {y : X} :
    y ∈ α.fullImage A B ↔ ∃ g : G, ∃ a ∈ A, ∃ b ∈ B, α.act g a b = y :=
  Iff.rfl

/-- The binary orbit of `x`, defined as the intersection of all bi-invariant subsets containing
`x`. -/
def orbit {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) : Set X :=
  ⋂₀ {A : Set X | α.IsBiInvariant A ∧ x ∈ A}

theorem isBiInvariant_sInter {G X : Type*} [Monoid G] (α : BinaryMulAction G X)
    {S : Set (Set X)} (hS : ∀ A ∈ S, α.IsBiInvariant A) : α.IsBiInvariant (⋂₀ S) :=
  fun g x₁ hx₁ x₂ hx₂ A hA ↦ hS A hA g x₁ (hx₁ A hA) x₂ (hx₂ A hA)

theorem isBiInvariant_inter {G X : Type*} [Monoid G] (α : BinaryMulAction G X)
    {A B : Set X} (hA : α.IsBiInvariant A) (hB : α.IsBiInvariant B) : α.IsBiInvariant (A ∩ B) :=
  fun g x₁ hx₁ x₂ hx₂ ↦ ⟨hA g x₁ hx₁.1 x₂ hx₂.1, hB g x₁ hx₁.2 x₂ hx₂.2⟩

theorem isBiInvariant_iInter {G X : Type*} [Monoid G] (α : BinaryMulAction G X)
    {ι : Sort*} {A : ι → Set X} (hA : ∀ i, α.IsBiInvariant (A i)) : α.IsBiInvariant (⋂ i, A i) :=
  fun g x₁ hx₁ x₂ hx₂ ↦
    Set.mem_iInter.mpr fun i ↦ hA i g x₁ (Set.mem_iInter.mp hx₁ i) x₂ (Set.mem_iInter.mp hx₂ i)

theorem isBiInvariant_orbit {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) :
    α.IsBiInvariant (α.orbit x) :=
  α.isBiInvariant_sInter fun _ hA ↦ hA.1

theorem mem_orbit_self {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) :
    x ∈ α.orbit x :=
  fun _ hA ↦ hA.2

theorem orbit_subset_of_isBiInvariant {G X : Type*} [Monoid G] (α : BinaryMulAction G X)
    {x : X} {A : Set X} (hA : α.IsBiInvariant A) (hx : x ∈ A) : α.orbit x ⊆ A :=
  Set.sInter_subset_of_mem ⟨hA, hx⟩

theorem pointImage_subset_orbit {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) :
    α.pointImage x x ⊆ α.orbit x := by
  rintro _ ⟨g, rfl⟩
  exact α.isBiInvariant_orbit x g x (α.mem_orbit_self x) x (α.mem_orbit_self x)

/-- Distributivity of a binary action `α`. -/
def IsDistributive {G X : Type*} [Monoid G] (α : BinaryMulAction G X) : Prop :=
  ∀ (g h : G) (x x' x'' : X),
    α.act g (α.act h x x') (α.act h x x'') = α.act h x (α.act g x' x'')

theorem isDistributive_iff {G X : Type*} [Monoid G] {α : BinaryMulAction G X} :
    α.IsDistributive ↔
      ∀ (g h : G) (x x' x'' : X),
        α.act g (α.act h x x') (α.act h x x'') = α.act h x (α.act g x' x'') :=
  Iff.rfl

/-- Natural `G`-square action `g • (x₁, x₂) = (x₁, α.act g x₁ x₂)` on `X × X`. -/
@[instance_reducible]
def naturalSquare {G X : Type*} [Monoid G] (α : BinaryMulAction G X) : MulAction G (X × X) where
  smul g p := (p.1, α.act g p.1 p.2)
  one_smul p := Prod.ext rfl (α.one_act p.1 p.2)
  mul_smul g h p := Prod.ext rfl (α.mul_act g h p.1 p.2)

theorem naturalSquare_smul {G X : Type*} [Monoid G] {α : BinaryMulAction G X}
    (g : G) (p : X × X) :
    @SMul.smul G (X × X) α.naturalSquare.toSMul g p = (p.1, α.act g p.1 p.2) :=
  rfl

theorem continuousSMul_naturalSquare {G X : Type*} [Monoid G]
    [TopologicalSpace G] [TopologicalSpace X] {α : BinaryMulAction G X}
    (hα : α.IsContinuous) :
    @ContinuousSMul G (X × X) α.naturalSquare.toSMul _ _ := by
  let _ : SMul G (X × X) := α.naturalSquare.toSMul
  exact ⟨(continuous_fst.comp continuous_snd).prodMk hα⟩

theorem isBiInvariant_iff_naturalSquare_invariant {G X : Type*} [Monoid G]
    (α : BinaryMulAction G X) (A : Set X) :
    α.IsBiInvariant A ↔ ∀ g : G, ∀ p ∈ A ×ˢ A, (p.1, α.act g p.1 p.2) ∈ A ×ˢ A := by
  constructor
  · intro hA g p hp
    exact ⟨hp.1, hA g p.1 hp.1 p.2 hp.2⟩
  · intro h g x₁ hx₁ x₂ hx₂
    exact (h g (x₁, x₂) ⟨hx₁, hx₂⟩).2

/-- Induced binary action of a unary monoid action: `act g x₁ x₂ = g • x₂`. -/
def induced (G X : Type*) [Monoid G] [MulAction G X] : BinaryMulAction G X where
  act g _ x₂ := g • x₂
  mul_act g h _ x₂ := mul_smul g h x₂
  one_act _ x₂ := one_smul G x₂

theorem isContinuous_induced {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] :
    (induced G X).IsContinuous :=
  continuous_smul.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))

theorem isBiInvariant_induced_iff {G X : Type*} [Monoid G] [MulAction G X] {A : Set X} :
    (induced G X).IsBiInvariant A ↔ ∀ g : G, ∀ a ∈ A, g • a ∈ A :=
  ⟨fun h g a ha ↦ h g a ha a ha, fun h g _ _ a ha ↦ h g a ha⟩

theorem isBiInvariant_pointImage_induced {G X : Type*} [Monoid G] [MulAction G X] (x : X) :
    (induced G X).IsBiInvariant ((induced G X).pointImage x x) := by
  rw [isBiInvariant_induced_iff]
  rintro g _ ⟨h, rfl⟩
  exact ⟨g * h, mul_smul g h x⟩

theorem isDistributive_induced_iff_commutator_le_ker {G X : Type*} [Group G] [MulAction G X] :
    (induced G X).IsDistributive ↔ _root_.commutator G ≤ (MulAction.toPermHom G X).ker := by
  rw [_root_.commutator_eq_closure, Subgroup.closure_le]
  constructor
  · rintro hd _ ⟨g, h, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Equiv.Perm.ext_iff]
    intro x
    simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply,
      commutatorElement_def, mul_smul]
    have hcomm : g • h • (g⁻¹ • h⁻¹ • x) = h • g • (g⁻¹ • h⁻¹ • x) := hd g h x x _
    rw [hcomm, ← mul_smul, ← mul_smul]
    simp
  · intro hker g h _ _ x''
    have hmem : g * h * g⁻¹ * h⁻¹ ∈ (MulAction.toPermHom G X).ker :=
      hker ⟨g, h, commutatorElement_def g h⟩
    rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff] at hmem
    have hx := hmem (h • g • x'')
    simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply,
      mul_smul] at hx
    simpa [induced, ← mul_smul, mul_assoc] using hx

theorem fullImage_pointImage_eq_of_isDistributive {G X : Type*} [Group G]
    {α : BinaryMulAction G X} (hα : α.IsDistributive) (x x' : X) :
    α.fullImage (α.pointImage x x) (α.pointImage x x') = α.pointImage x x' := by
  ext y
  rw [mem_fullImage_iff, mem_pointImage_iff]
  constructor
  · rintro ⟨g, _, ⟨h₁, rfl⟩, _, ⟨h₂, rfl⟩, rfl⟩
    have hrewrite : α.act h₂ x x' = α.act h₁ x (α.act (h₁⁻¹ * h₂) x x') := by
      rw [← α.mul_act, mul_inv_cancel_left]
    rw [hrewrite, hα, ← α.mul_act, ← α.mul_act]
    exact ⟨h₁ * g * (h₁⁻¹ * h₂), rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨1, x, ⟨1, α.one_act x x⟩, α.act h x x', ⟨h, rfl⟩, α.one_act _ _⟩

theorem isBiInvariant_pointImage_of_isDistributive {G X : Type*} [Group G]
    {α : BinaryMulAction G X} (hα : α.IsDistributive) (x : X) :
    α.IsBiInvariant (α.pointImage x x) := by
  intro g a ha b hb
  rw [← fullImage_pointImage_eq_of_isDistributive hα x x]
  exact ⟨g, a, ha, b, hb, rfl⟩

theorem orbit_eq_pointImage_of_isDistributive {G X : Type*} [Group G]
    {α : BinaryMulAction G X} (hα : α.IsDistributive) (x : X) :
    α.orbit x = α.pointImage x x :=
  Set.Subset.antisymm
    (α.orbit_subset_of_isBiInvariant (isBiInvariant_pointImage_of_isDistributive hα x)
      ⟨1, α.one_act x x⟩)
    (α.pointImage_subset_orbit x)

theorem orbit_eq_of_mem_orbit_of_isDistributive {G X : Type*} [Group G]
    {α : BinaryMulAction G X} (hα : α.IsDistributive) {x y : X} (hy : y ∈ α.orbit x) :
    α.orbit y = α.orbit x := by
  rw [orbit_eq_pointImage_of_isDistributive hα x] at hy ⊢
  rw [orbit_eq_pointImage_of_isDistributive hα y]
  obtain ⟨h, rfl⟩ := hy
  ext z
  simp only [mem_pointImage_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rw [hα, ← α.mul_act]
    exact ⟨h * g, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨h⁻¹ * g, ?_⟩
    rw [hα, ← α.mul_act, mul_inv_cancel_left]

theorem orbit_disjoint_or_eq_of_isDistributive {G X : Type*} [Group G]
    {α : BinaryMulAction G X} (hα : α.IsDistributive) (x x' : X) :
    Disjoint (α.orbit x) (α.orbit x') ∨ α.orbit x = α.orbit x' := by
  by_cases h : (α.orbit x ∩ α.orbit x').Nonempty
  · obtain ⟨y, hyx, hyx'⟩ := h
    exact Or.inr ((orbit_eq_of_mem_orbit_of_isDistributive hα hyx).symm.trans
      (orbit_eq_of_mem_orbit_of_isDistributive hα hyx'))
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- Left-conjugation binary action of `H ≤ G` on `G`: `act h x₁ x₂ = x₁⁻¹ * h * x₁ * x₂`. -/
def leftConj {G : Type*} [Group G] (H : Subgroup G) : BinaryMulAction H G where
  act h x₁ x₂ := x₁⁻¹ * (h : G) * x₁ * x₂
  mul_act g h x₁ x₂ := by simp [mul_assoc]
  one_act x₁ x₂ := by simp

theorem leftConj_act {G : Type*} [Group G] (H : Subgroup G) (h : H) (x₁ x₂ : G) :
    (leftConj H).act h x₁ x₂ = x₁⁻¹ * (h : G) * x₁ * x₂ :=
  rfl

theorem isContinuous_leftConj {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : (leftConj H).IsContinuous := by
  have hc1 : Continuous fun p : H × G × G ↦ p.2.1 := continuous_fst.comp continuous_snd
  have hc2 : Continuous fun p : H × G × G ↦ p.2.2 := continuous_snd.comp continuous_snd
  have hch : Continuous fun p : H × G × G ↦ (p.1 : G) := continuous_subtype_val.comp continuous_fst
  exact (((hc1.inv.mul hch).mul hc1).mul hc2)

theorem isBiInvariant_pointImage_leftConj_iff {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    (leftConj H).IsBiInvariant ((leftConj H).pointImage x x) ↔
      ∀ h ∈ H, x⁻¹ * h * x ∈ Subgroup.normalizer (H : Set G) := by
  constructor
  · intro hbi h hh
    rw [Subgroup.mem_normalizer_iff]
    intro k
    have ha1 : x⁻¹ * h * x * x ∈ (leftConj H).pointImage x x := ⟨⟨h, hh⟩, rfl⟩
    have ha1' : x⁻¹ * h⁻¹ * x * x ∈ (leftConj H).pointImage x x :=
      ⟨⟨h⁻¹, H.inv_mem hh⟩, rfl⟩
    have ha2 : x⁻¹ * 1 * x * x ∈ (leftConj H).pointImage x x := ⟨1, rfl⟩
    constructor
    · intro hk
      obtain ⟨⟨m, hm⟩, hm_eq⟩ := hbi ⟨k, hk⟩ _ ha1' _ ha2
      simp only [leftConj_act] at hm_eq
      have heq : (x⁻¹ * h * x) * k * (x⁻¹ * h * x)⁻¹ = m := by
        have := congrArg (fun z ↦ x * z * x⁻¹ * x⁻¹) hm_eq
        simpa [mul_assoc] using this.symm
      exact heq ▸ hm
    · intro hconj
      obtain ⟨⟨m, hm⟩, hm_eq⟩ :=
        hbi ⟨(x⁻¹ * h * x) * k * (x⁻¹ * h * x)⁻¹, hconj⟩ _ ha1 _ ha2
      simp only [leftConj_act] at hm_eq
      have heq : k = m := by
        have := congrArg (fun z ↦ x * z * x⁻¹ * x⁻¹) hm_eq
        simpa [mul_assoc] using this.symm
      exact heq ▸ hm
  · rintro hnorm k _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩
    have hmem : (x⁻¹ * (h₁ : G) * x)⁻¹ * (k : G) * (x⁻¹ * (h₁ : G) * x) ∈ H :=
      (Subgroup.mem_set_normalizer_iff''.mp (hnorm h₁.1 h₁.2) k.1).mp k.2
    refine ⟨⟨_, H.mul_mem hmem h₂.2⟩, ?_⟩
    simp [leftConj_act, mul_assoc]

theorem isBiInvariant_pointImage_leftConj_of_normal {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (x : G) :
    (leftConj H).IsBiInvariant ((leftConj H).pointImage x x) := by
  rw [isBiInvariant_pointImage_leftConj_iff]
  intro h _
  rw [Subgroup.normalizer_eq_top H]
  trivial

/-- Right-conjugation binary action of `H ≤ G` on `G`: `act h x₁ x₂ = x₁ * h * x₁⁻¹ * x₂`. -/
def rightConj {G : Type*} [Group G] (H : Subgroup G) : BinaryMulAction H G where
  act h x₁ x₂ := x₁ * (h : G) * x₁⁻¹ * x₂
  mul_act g h x₁ x₂ := by simp [mul_assoc]
  one_act x₁ x₂ := by simp

theorem rightConj_act {G : Type*} [Group G] (H : Subgroup G) (h : H) (x₁ x₂ : G) :
    (rightConj H).act h x₁ x₂ = x₁ * (h : G) * x₁⁻¹ * x₂ :=
  rfl

theorem isContinuous_rightConj {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : (rightConj H).IsContinuous := by
  have hc1 : Continuous fun p : H × G × G ↦ p.2.1 := continuous_fst.comp continuous_snd
  have hc2 : Continuous fun p : H × G × G ↦ p.2.2 := continuous_snd.comp continuous_snd
  have hch : Continuous fun p : H × G × G ↦ (p.1 : G) := continuous_subtype_val.comp continuous_fst
  exact (((hc1.mul hch).mul hc1.inv).mul hc2)

theorem isDistributive_rightConj {G : Type*} [Group G] (H : Subgroup G) :
    (rightConj H).IsDistributive := by
  intro g h x x' x''
  simp [rightConj_act, mul_assoc]

theorem orbit_rightConj_eq_leftCoset {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    (rightConj H).orbit x = (fun h : G ↦ x * h) '' (H : Set G) := by
  rw [orbit_eq_pointImage_of_isDistributive (isDistributive_rightConj H) x]
  ext y
  simp only [mem_pointImage_iff, rightConj_act, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨h, hh⟩, rfl⟩
    exact ⟨h, hh, by simp [mul_assoc]⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, by simp [mul_assoc]⟩

/-- Recursive orbit stages `O_0(x) = {x}`, `O_{n+1}(x) = G(O_n(x), O_n(x))`. -/
def orbitStage {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) : ℕ → Set X
  | 0 => {x}
  | n + 1 => α.fullImage (α.orbitStage x n) (α.orbitStage x n)

theorem orbitStage_zero {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) :
    α.orbitStage x 0 = {x} :=
  rfl

theorem orbitStage_succ {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) (n : ℕ) :
    α.orbitStage x (n + 1) = α.fullImage (α.orbitStage x n) (α.orbitStage x n) :=
  rfl

theorem orbitStage_one {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) :
    α.orbitStage x 1 = α.pointImage x x := by
  ext y
  simp [orbitStage_succ, orbitStage_zero, mem_fullImage_iff, mem_pointImage_iff]

theorem orbitStage_subset_succ {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X)
    (n : ℕ) : α.orbitStage x n ⊆ α.orbitStage x (n + 1) :=
  fun y hy ↦ ⟨1, y, hy, y, hy, α.one_act y y⟩

theorem orbitStage_mono {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) :
    Monotone (α.orbitStage x) :=
  monotone_nat_of_le_succ (α.orbitStage_subset_succ x)

theorem mem_orbitStage_self {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) :
    ∀ n : ℕ, x ∈ α.orbitStage x n
  | 0 => rfl
  | n + 1 => α.orbitStage_subset_succ x n (α.mem_orbitStage_self x n)

theorem orbitStage_eq_of_isBiInvariant {G X : Type*} [Monoid G] (α : BinaryMulAction G X)
    {x : X} {n : ℕ} (hbi : α.IsBiInvariant (α.orbitStage x n)) :
    ∀ {k : ℕ}, n ≤ k → α.orbitStage x k = α.orbitStage x n := by
  intro k hnk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, orbitStage_succ, ih (Nat.le_add_right n d)]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨g, a, ha, b, hb, rfl⟩
      exact hbi g a ha b hb
    · intro y hy
      exact ⟨1, y, hy, y, hy, α.one_act y y⟩

theorem iUnion_orbitStage_succ_eq_of_isBiInvariant {G X : Type*} [Monoid G]
    (α : BinaryMulAction G X) {x : X} {n : ℕ} (hbi : α.IsBiInvariant (α.orbitStage x n)) :
    (⋃ i : ℕ, α.orbitStage x (i + 1)) = α.orbitStage x n := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.iUnion_subset fun i ↦ ?_
    rcases le_total (i + 1) n with hle | hge
    · exact α.orbitStage_mono x hle
    · rw [α.orbitStage_eq_of_isBiInvariant hbi hge]
  · exact Set.subset_iUnion_of_subset n (α.orbitStage_subset_succ x n)

theorem isBiInvariant_iUnion_orbitStage_succ {G X : Type*} [Monoid G]
    (α : BinaryMulAction G X) (x : X) :
    α.IsBiInvariant (⋃ i : ℕ, α.orbitStage x (i + 1)) := by
  intro g a ha b hb
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
  let m := max i j
  have ha' : a ∈ α.orbitStage x (m + 1) :=
    α.orbitStage_mono x (Nat.succ_le_succ (le_max_left i j)) hi
  have hb' : b ∈ α.orbitStage x (m + 1) :=
    α.orbitStage_mono x (Nat.succ_le_succ (le_max_right i j)) hj
  exact Set.mem_iUnion.mpr ⟨m + 1, g, a, ha', b, hb', rfl⟩

theorem orbitStage_subset_orbit {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) :
    ∀ n : ℕ, α.orbitStage x n ⊆ α.orbit x
  | 0 => Set.singleton_subset_iff.mpr (α.mem_orbit_self x)
  | n + 1 => by
    rintro _ ⟨g, a, ha, b, hb, rfl⟩
    exact α.isBiInvariant_orbit x g a (α.orbitStage_subset_orbit x n ha)
      b (α.orbitStage_subset_orbit x n hb)

theorem orbit_eq_iUnion_orbitStage_succ {G X : Type*} [Monoid G]
    (α : BinaryMulAction G X) (x : X) :
    α.orbit x = ⋃ i : ℕ, α.orbitStage x (i + 1) :=
  Set.Subset.antisymm
    (α.orbit_subset_of_isBiInvariant (α.isBiInvariant_iUnion_orbitStage_succ x)
      (Set.mem_iUnion.mpr ⟨0, α.mem_orbitStage_self x 1⟩))
    (Set.iUnion_subset fun i ↦ α.orbitStage_subset_orbit x (i + 1))

/-- A binary orbit is finitely generated if it stabilizes at some positive stage `n ≥ 1`. -/
def IsFinitelyGeneratedOrbit {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ α.orbit x = α.orbitStage x n

theorem isFinitelyGeneratedOrbit_iff {G X : Type*} [Monoid G] {α : BinaryMulAction G X} {x : X} :
    α.IsFinitelyGeneratedOrbit x ↔ ∃ n : ℕ, 1 ≤ n ∧ α.orbit x = α.orbitStage x n :=
  Iff.rfl

end BinaryMulAction

namespace BinaryGSpace

/-! ### Action Kernel and Effectiveness -/

section ActionKernel

/-- The *kernel* of a group action `MulAction G X`, defined as the kernel of the induced
permutation representation `MulAction.toPermHom G X : G →* Equiv.Perm X`. -/
def actionKernel (G X : Type*) [Group G] [MulAction G X] : Subgroup G :=
  (MulAction.toPermHom G X).ker

/-- Definitional unfolding of `actionKernel G X`. -/
theorem actionKernel_def (G X : Type*) [Group G] [MulAction G X] :
    actionKernel G X = (MulAction.toPermHom G X).ker := rfl

/-- An element `g : G` belongs to `actionKernel G X` if and only if it fixes every `x : X`. -/
@[simp, grind =]
theorem mem_actionKernel_iff {G X : Type*} [Group G] [MulAction G X] {g : G} :
    g ∈ actionKernel G X ↔ ∀ x : X, g • x = x := by
  rw [actionKernel_def, MonoidHom.mem_ker, Equiv.Perm.ext_iff]
  simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply]

/-- A left group action is effective (`FaithfulSMul G X`) if and only if its kernel
`actionKernel G X` is trivial. -/
theorem actionKernel_eq_bot_iff_faithfulSMul {G X : Type*} [Group G] [MulAction G X] :
    actionKernel G X = ⊥ ↔ FaithfulSMul G X := by
  constructor
  · intro h
    rw [faithfulSMul_iff]
    intro g hg
    rw [← mem_actionKernel_iff (G := G) (X := X), h, Subgroup.mem_bot] at hg
    exact hg
  · intro _
    rw [actionKernel_def]
    exact MulAction.ker_toPermHom_eq_bot G X

end ActionKernel

/-! ### Binary Actions and Continuity -/

section BinaryActionAxioms

/-- Construct a `BinaryMulAction G X` from an action map `act : G → X → X → X` satisfying
multiplicativity `(g * h, x₁, x₂) ↦ act g x₁ (act h x₁ x₂)` and identity projection
`(1, x₁, x₂) ↦ x₂`. -/
def ofBinaryActionAxioms {G X : Type*} [Monoid G] (act : G → X → X → X)
    (h_mul : ∀ (g h : G) (x₁ x₂ : X), act (g * h) x₁ x₂ = act g x₁ (act h x₁ x₂))
    (h_one : ∀ x₁ x₂ : X, act 1 x₁ x₂ = x₂) :
    BinaryMulAction G X where
  act := act
  mul_act := h_mul
  one_act := h_one

/-- Evaluating `(ofBinaryActionAxioms act h_mul h_one).act g x₁ x₂` returns `act g x₁ x₂`. -/
@[simp, grind =]
theorem ofBinaryActionAxioms_act {G X : Type*} [Monoid G] (act : G → X → X → X)
    (h_mul : ∀ (g h : G) (x₁ x₂ : X), act (g * h) x₁ x₂ = act g x₁ (act h x₁ x₂))
    (h_one : ∀ x₁ x₂ : X, act 1 x₁ x₂ = x₂) (g : G) (x₁ x₂ : X) :
    (ofBinaryActionAxioms act h_mul h_one).act g x₁ x₂ = act g x₁ x₂ := rfl

/-- A binary action constructed via `ofBinaryActionAxioms` is jointly continuous whenever
`(g, x₁, x₂) ↦ act g x₁ x₂` is continuous on `G × X × X`. -/
theorem isContinuous_ofBinaryActionAxioms {G X : Type*} [Monoid G]
    [TopologicalSpace G] [TopologicalSpace X] {act : G → X → X → X}
    {h_mul : ∀ (g h : G) (x₁ x₂ : X), act (g * h) x₁ x₂ = act g x₁ (act h x₁ x₂)}
    {h_one : ∀ x₁ x₂ : X, act 1 x₁ x₂ = x₂}
    (h_cont : Continuous fun p : G × X × X ↦ act p.1 p.2.1 p.2.2) :
    (ofBinaryActionAxioms act h_mul h_one).IsContinuous :=
  BinaryMulAction.isContinuous_iff.mpr h_cont

end BinaryActionAxioms

/-! ### Bi-Invariant Subsets and Binary Subspaces -/

section BinarySubspace

/-- A bi-invariant subset `A ⊆ X` of a binary monoid action `α` carries an induced binary
action `binarySubspace α hA : BinaryMulAction G A`. -/
def binarySubspace {G X : Type*} [Monoid G] (α : BinaryMulAction G X) {A : Set X}
    (hA : α.IsBiInvariant A) : BinaryMulAction G A :=
  α.restrict hA

/-- Definitional unfolding of `binarySubspace α hA`. -/
theorem binarySubspace_def {G X : Type*} [Monoid G] (α : BinaryMulAction G X) {A : Set X}
    (hA : α.IsBiInvariant A) : binarySubspace α hA = α.restrict hA := rfl

/-- Coercing `(binarySubspace α hA).act g x₁ x₂` to `X` yields `α.act g x₁.1 x₂.1`. -/
@[simp, grind =]
theorem binarySubspace_act {G X : Type*} [Monoid G] (α : BinaryMulAction G X) {A : Set X}
    (hA : α.IsBiInvariant A) (g : G) (x₁ x₂ : A) :
    ((binarySubspace α hA).act g x₁ x₂ : X) = α.act g x₁.1 x₂.1 := rfl

/-- Restricting a continuous binary action to a bi-invariant subset yields a continuous binary
action on the subspace. -/
theorem isContinuous_binarySubspace {G X : Type*} [Monoid G]
    [TopologicalSpace G] [TopologicalSpace X] {α : BinaryMulAction G X}
    (hα : α.IsContinuous) {A : Set X} (hA : α.IsBiInvariant A) :
    (binarySubspace α hA).IsContinuous := by
  rw [binarySubspace_def]
  exact hα.restrict hA

end BinarySubspace

/-! ### Binary Orbits and Distributivity -/

section OrbitsAndDistributivity

/-- The binary orbit `α.orbit x` is the minimal bi-invariant subset of `X` containing `x`. -/
theorem orbit_minimal_biInvariant {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) :
    α.IsBiInvariant (α.orbit x) ∧ x ∈ α.orbit x ∧
      ∀ A : Set X, α.IsBiInvariant A → x ∈ A → α.orbit x ⊆ A :=
  ⟨α.isBiInvariant_orbit x, α.mem_orbit_self x,
    fun _ hA hx ↦ α.orbit_subset_of_isBiInvariant hA hx⟩

/-- The single-step pointwise image `α.pointImage x x` is contained in the binary orbit
`α.orbit x`. -/
theorem pointImage_self_subset_orbit {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) :
    α.pointImage x x ⊆ α.orbit x :=
  α.pointImage_subset_orbit x

/-- A binary action `α` is distributive if and only if
`α.act g (α.act h x x') (α.act h x x'') = α.act h x (α.act g x' x'')` for all `x, x', x'' : X`
and `g, h : G`. -/
theorem isDistributive_binaryAction_iff {G X : Type*} [Monoid G] {α : BinaryMulAction G X} :
    α.IsDistributive ↔
      ∀ (x x' x'' : X) (g h : G),
        α.act g (α.act h x x') (α.act h x x'') = α.act h x (α.act g x' x'') := by
  rw [BinaryMulAction.isDistributive_iff]
  exact ⟨fun h x x' x'' g h' ↦ h g h' x x' x'', fun h g h' x x' x'' ↦ h x x' x'' g h'⟩

end OrbitsAndDistributivity

/-! ### Normalizer and Commutator Subgroup -/

section GroupPrerequisites

/-- An element `g : G` belongs to the normalizer `Subgroup.normalizer (H : Set G)` if and only if
conjugation `h ↦ g⁻¹ * h * g` maps `(H : Set G)` onto `(H : Set G)`. -/
theorem mem_normalizer_iff_inv_mul_conj_image_eq {G : Type*} [Group G] {H : Subgroup G}
    {g : G} :
    g ∈ Subgroup.normalizer (H : Set G) ↔
      (fun h : G ↦ g⁻¹ * h * g) '' (H : Set G) = (H : Set G) := by
  rw [← Subgroup.inv_mem_iff, Subgroup.mem_normalizer_iff_conj_image_eq]
  simp only [Set.ext_iff, Set.mem_image, SetLike.mem_coe, MulAut.conj_apply, inv_inv]

/-- For subgroups `H ≤ K` of `G`, `H` is normal in `K` (`(H.subgroupOf K).Normal`) if and only if
`K ≤ Subgroup.normalizer (H : Set G)`. Thus `Subgroup.normalizer (H : Set G)` is the largest
subgroup of `G` containing `H` as a normal subgroup. -/
theorem le_normalizer_iff_normal_subgroupOf {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) :
    (H.subgroupOf K).Normal ↔ K ≤ Subgroup.normalizer (H : Set G) :=
  Subgroup.normal_subgroupOf_iff_le_normalizer hHK

/-- If `H` is a normal subgroup of `G`, then its normalizer `Subgroup.normalizer (H : Set G)` is
all of `G`. -/
theorem normalizer_eq_top_of_normal {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    Subgroup.normalizer (H : Set G) = ⊤ :=
  Subgroup.normalizer_eq_top H

open scoped commutatorElement in
/-- The commutator subgroup `_root_.commutator G` equals the subgroup generated by all
commutators `g⁻¹ * h⁻¹ * g * h`. -/
theorem commutator_eq_closure_inv_commutator {G : Type*} [Group G] :
    _root_.commutator G = Subgroup.closure {c : G | ∃ g h : G, g⁻¹ * h⁻¹ * g * h = c} := by
  rw [_root_.commutator_eq_closure]
  congr 1
  ext c
  simp only [mem_commutatorSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, h, rfl⟩
    refine ⟨g⁻¹, h⁻¹, ?_⟩
    simp only [inv_inv, commutatorElement_def]
  · rintro ⟨g, h, rfl⟩
    refine ⟨g⁻¹, h⁻¹, ?_⟩
    simp only [commutatorElement_def, inv_inv]

/-- The commutator subgroup `_root_.commutator G` is a normal subgroup of `G`. -/
theorem commutator_normal {G : Type*} [Group G] : (_root_.commutator G).Normal :=
  inferInstance

/-- The commutator subgroup `_root_.commutator G` is trivial if and only if `G` is commutative. -/
theorem commutator_eq_bot_iff_isMulCommutative {G : Type*} [Group G] :
    _root_.commutator G = ⊥ ↔ IsMulCommutative G :=
  _root_.commutator_eq_bot_iff G

end GroupPrerequisites

end BinaryGSpace
