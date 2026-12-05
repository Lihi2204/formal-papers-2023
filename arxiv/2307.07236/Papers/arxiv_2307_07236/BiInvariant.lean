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

public import PaperLib.RepresentationTheory.LocallyAnalytic.Defs.OppositeBorel
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2307_07236.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat

import Mathlib.Tactic.FinCases

/-!
# Bi-Invariant Subsets of Binary $G$-Spaces

This module formalizes Section 3 (*Bi-Invariant Subsets Of A Binary $G$-Space*) of Pavel S.
Gevorgyan and A. A. Nazaryan, *"On Orbits and Bi-invariant Subsets of Binary $G$-Spaces"*
(`arXiv:2307.07236`), covering intersection closure of bi-invariant subsets, the natural $G$-square,
induced binary actions, distributivity, conjugation binary actions, the commutator characterization
of distributivity for induced actions, the negative solution to the single-step bi-invariance
problem, and the explicit $\mathrm{GL}_2(\mathbb{R})$ upper-unipotent non-bi-invariance example.

## Main declarations

- **Intersection closure**:
  `BinaryGSpace.inter_isBiInvariant_of_isBiInvariant`,
  `BinaryGSpace.iInter_isBiInvariant_of_isBiInvariant`,
  `BinaryGSpace.sInter_isBiInvariant_of_isBiInvariant`.
- **Natural $G$-square and induced binary actions**:
  `BinaryGSpace.continuousSMul_naturalSquare_space`,
  `BinaryGSpace.isBiInvariant_iff_naturalSquare_invariant`,
  `BinaryGSpace.isContinuous_induced_space`,
  `BinaryGSpace.isBiInvariant_induced_iff_invariant`.
- **Distributivity and single-step images**:
  `BinaryGSpace.fullImage_pointImage_of_isDistributive`,
  `BinaryGSpace.isBiInvariant_pointImage_of_isDistributive`.
- **Conjugation binary actions and normalizer criterion**:
  `BinaryGSpace.leftConj_act_eq`,
  `BinaryGSpace.leftConj_isContinuous_topologicalGroup`,
  `BinaryGSpace.isBiInvariant_pointImage_leftConj_iff`,
  `BinaryGSpace.isBiInvariant_pointImage_leftConj_of_normal`.
- **Distributivity of induced actions and negative solution of Problem 1**:
  `BinaryGSpace.isDistributive_induced_iff_commutator_le_actionKernel`,
  `BinaryGSpace.isDistributive_induced_iff_isMulCommutative_of_faithful`,
  `BinaryGSpace.problem1_negative_general`,
  `BinaryGSpace.problem1_negative_topological_gl2Real`,
  `BinaryGSpace.problem1_negative_permFinThree`,
  `BinaryGSpace.exists_continuous_nonDistributive_biInvariant_pointImages`.
- **Upper-unipotent conjugation example in $\mathrm{GL}_2(\mathbb{R})$**:
  `BinaryGSpace.example2_subgroup`,
  `BinaryGSpace.example2_conj_element`,
  `BinaryGSpace.example2_double_conj_element`,
  `BinaryGSpace.example2_conj_notMem_normalizer`,
  `BinaryGSpace.example2_not_isBiInvariant_pointImage`.

## Source correspondence

`gevorgyan_nazaryan.tex` (Section 3, lines 122--340):
- **Proposition 1 (`\label{prop-0}`, lines 124--132)**:
  `BinaryGSpace.inter_isBiInvariant_of_isBiInvariant`,
  `BinaryGSpace.iInter_isBiInvariant_of_isBiInvariant`,
  `BinaryGSpace.sInter_isBiInvariant_of_isBiInvariant`.
  (Line 134 remarks in passing that unions of bi-invariant subsets need not be bi-invariant.)
- **Natural $G$-square and Proposition 2 (lines 136--151)**:
  `BinaryMulAction.naturalSquare`, `BinaryGSpace.continuousSMul_naturalSquare_space`,
  `BinaryGSpace.isBiInvariant_iff_naturalSquare_invariant`.
- **Induced binary action and Proposition 3 (`\label{prop_1}`, lines 153--163)**:
  `BinaryMulAction.induced`, `BinaryGSpace.isContinuous_induced_space`,
  `BinaryGSpace.isBiInvariant_induced_iff_invariant`.
- **Proposition 4 (lines 167--182)**:
  `BinaryGSpace.fullImage_pointImage_of_isDistributive`.
- **Theorem 1 (`\label{th-9}`, lines 186--188)**:
  `BinaryGSpace.isBiInvariant_pointImage_of_isDistributive`.
- **Example 1 (`\label{ex-(H,G)}`, lines 198--210)**:
  `BinaryMulAction.leftConj`, `BinaryGSpace.leftConj_act_eq`,
  `BinaryGSpace.leftConj_isContinuous_topologicalGroup`.
- **Proposition 5 (`\label{prop-1}`, lines 212--240)**:
  `BinaryGSpace.isBiInvariant_pointImage_leftConj_iff`.
- **Corollary 1 (lines 242--244)**:
  `BinaryGSpace.isBiInvariant_pointImage_leftConj_of_normal`.
- **Theorem 2 (lines 246--263)**:
  `BinaryGSpace.isDistributive_induced_iff_commutator_le_actionKernel`.
- **Corollary 2 (`\label{cor-1}`, lines 265--267)**:
  `BinaryGSpace.isDistributive_induced_iff_isMulCommutative_of_faithful`.
- **Solution of Problem 1 (`\label{prob-1}`, lines 192--194, 269--270)**:
  `BinaryGSpace.problem1_negative_general`,
  `BinaryGSpace.problem1_negative_topological_gl2Real`,
  `BinaryGSpace.problem1_negative_permFinThree`,
  `BinaryGSpace.exists_continuous_nonDistributive_biInvariant_pointImages`.
- **Example 2 (`\label{ex-1}`, lines 273--339)**:
  `BinaryGSpace.example2_subgroup`,
  `BinaryGSpace.example2_conj_element`,
  `BinaryGSpace.example2_double_conj_element`,
  `BinaryGSpace.example2_conj_notMem_normalizer`,
  `BinaryGSpace.example2_not_isBiInvariant_pointImage`.

## Formalization Notes

None.
-/

@[expose] public section

namespace BinaryGSpace

/-! ### Intersection Closure of Bi-Invariant Subsets -/

section Intersections

/-- The binary intersection of two bi-invariant subsets of a binary monoid action is
bi-invariant. -/
theorem inter_isBiInvariant_of_isBiInvariant {G X : Type*} [Monoid G]
    {α : BinaryMulAction G X} {A B : Set X}
    (hA : α.IsBiInvariant A) (hB : α.IsBiInvariant B) :
    α.IsBiInvariant (A ∩ B) :=
  α.isBiInvariant_inter hA hB

/-- An arbitrary indexed intersection of bi-invariant subsets of a binary monoid action is
bi-invariant. -/
theorem iInter_isBiInvariant_of_isBiInvariant {G X : Type*} [Monoid G]
    {α : BinaryMulAction G X} {ι : Sort*} {A : ι → Set X}
    (hA : ∀ i, α.IsBiInvariant (A i)) :
    α.IsBiInvariant (⋂ i, A i) :=
  α.isBiInvariant_iInter hA

/-- The intersection of any family of bi-invariant subsets of a binary monoid action is
bi-invariant. -/
theorem sInter_isBiInvariant_of_isBiInvariant {G X : Type*} [Monoid G]
    {α : BinaryMulAction G X} {S : Set (Set X)}
    (hS : ∀ A ∈ S, α.IsBiInvariant A) :
    α.IsBiInvariant (⋂₀ S) :=
  α.isBiInvariant_sInter hS

end Intersections

/-! ### Natural $G$-Square and Induced Binary Actions -/

section NaturalSquareAndInduced

/-- If a binary monoid action `α` is jointly continuous, then its natural $G$-square action
`α.naturalSquare` on `X × X` is jointly continuous. -/
theorem continuousSMul_naturalSquare_space {G X : Type*} [Monoid G]
    [TopologicalSpace G] [TopologicalSpace X] {α : BinaryMulAction G X}
    (hα : α.IsContinuous) :
    @ContinuousSMul G (X × X) α.naturalSquare.toSMul _ _ :=
  BinaryMulAction.continuousSMul_naturalSquare hα

/-- A subset `A ⊆ X` is bi-invariant under `α` if and only if `A ×ˢ A` is invariant under the
natural $G$-square action `α.naturalSquare`. -/
theorem isBiInvariant_iff_naturalSquare_invariant {G X : Type*} [Monoid G]
    (α : BinaryMulAction G X) (A : Set X) :
    α.IsBiInvariant A ↔
      ∀ g : G, ∀ p ∈ A ×ˢ A,
        @SMul.smul G (X × X) α.naturalSquare.toSMul g p ∈ A ×ˢ A := by
  simpa only [BinaryMulAction.naturalSquare_smul] using
    α.isBiInvariant_iff_naturalSquare_invariant A

/-- If a unary monoid action `MulAction G X` is jointly continuous, then the induced binary action
`BinaryMulAction.induced G X` is jointly continuous. -/
theorem isContinuous_induced_space {G X : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] :
    (BinaryMulAction.induced G X).IsContinuous :=
  BinaryMulAction.isContinuous_induced

/-- A subset `A ⊆ X` is bi-invariant under the induced binary action `BinaryMulAction.induced G X`
if and only if `A` is invariant under the underlying unary action `MulAction G X`. -/
theorem isBiInvariant_induced_iff_invariant {G X : Type*} [Monoid G] [MulAction G X]
    {A : Set X} :
    (BinaryMulAction.induced G X).IsBiInvariant A ↔ ∀ g : G, ∀ a ∈ A, g • a ∈ A :=
  BinaryMulAction.isBiInvariant_induced_iff

end NaturalSquareAndInduced

/-! ### Distributivity and Single-Step Pointwise Images -/

section DistributivityImages

/-- Under a distributive binary group action `α`, $G(G(x, x), G(x, x')) = G(x, x')$ for all
`x, x' : X`. -/
theorem fullImage_pointImage_of_isDistributive {G X : Type*} [Group G]
    {α : BinaryMulAction G X} (hα : α.IsDistributive) (x x' : X) :
    α.fullImage (α.pointImage x x) (α.pointImage x x') = α.pointImage x x' :=
  BinaryMulAction.fullImage_pointImage_eq_of_isDistributive hα x x'

/-- Under a distributive binary group action `α`, every single-step pointwise image
`α.pointImage x x` is bi-invariant. -/
theorem isBiInvariant_pointImage_of_isDistributive {G X : Type*} [Group G]
    {α : BinaryMulAction G X} (hα : α.IsDistributive) (x : X) :
    α.IsBiInvariant (α.pointImage x x) :=
  BinaryMulAction.isBiInvariant_pointImage_of_isDistributive hα x

end DistributivityImages

/-! ### Left-Conjugation Binary Action and Normalizer Criterion -/

section LeftConjugation

/-- Evaluation formula for the left-conjugation binary action of a subgroup `H ≤ G` on `G`:
`(BinaryMulAction.leftConj H).act h x₁ x₂ = x₁⁻¹ * (h : G) * x₁ * x₂`. -/
theorem leftConj_act_eq {G : Type*} [Group G] (H : Subgroup G) (h : H) (x₁ x₂ : G) :
    (BinaryMulAction.leftConj H).act h x₁ x₂ = x₁⁻¹ * (h : G) * x₁ * x₂ :=
  BinaryMulAction.leftConj_act H h x₁ x₂

/-- For any subgroup `H` of a topological group `G`, the left-conjugation binary action
`BinaryMulAction.leftConj H` is jointly continuous. -/
theorem leftConj_isContinuous_topologicalGroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    (BinaryMulAction.leftConj H).IsContinuous :=
  BinaryMulAction.isContinuous_leftConj H

/-- For a subgroup `H ≤ G` and `x : G`, the single-step image `(leftConj H).pointImage x x` is
bi-invariant under `BinaryMulAction.leftConj H` if and only if `x⁻¹ * h * x` lies in
`Subgroup.normalizer (H : Set G)` for every `h ∈ H`. -/
theorem isBiInvariant_pointImage_leftConj_iff {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    (BinaryMulAction.leftConj H).IsBiInvariant
        ((BinaryMulAction.leftConj H).pointImage x x) ↔
      ∀ h ∈ H, x⁻¹ * h * x ∈ Subgroup.normalizer (H : Set G) :=
  BinaryMulAction.isBiInvariant_pointImage_leftConj_iff H x

/-- If `H` is a normal subgroup of `G`, then `(leftConj H).pointImage x x` is bi-invariant for
every `x : G`. -/
theorem isBiInvariant_pointImage_leftConj_of_normal {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (x : G) :
    (BinaryMulAction.leftConj H).IsBiInvariant
        ((BinaryMulAction.leftConj H).pointImage x x) :=
  BinaryMulAction.isBiInvariant_pointImage_leftConj_of_normal H x

end LeftConjugation

/-! ### Distributivity of Induced Actions and Negative Solution of Problem 1 -/

section InducedDistributivity

/-- For a left group action `MulAction G X`, the induced binary action
`BinaryMulAction.induced G X` is distributive if and only if the commutator subgroup
`_root_.commutator G` is contained in `actionKernel G X`. -/
theorem isDistributive_induced_iff_commutator_le_actionKernel {G X : Type*} [Group G]
    [MulAction G X] :
    (BinaryMulAction.induced G X).IsDistributive ↔ _root_.commutator G ≤ actionKernel G X := by
  rw [actionKernel_def]
  exact BinaryMulAction.isDistributive_induced_iff_commutator_le_ker

/-- For an effective left group action `MulAction G X` (`FaithfulSMul G X`), the induced binary
action `BinaryMulAction.induced G X` is distributive if and only if `G` is commutative. -/
theorem isDistributive_induced_iff_isMulCommutative_of_faithful {G X : Type*} [Group G]
    [MulAction G X] [FaithfulSMul G X] :
    (BinaryMulAction.induced G X).IsDistributive ↔ IsMulCommutative G := by
  rw [isDistributive_induced_iff_commutator_le_actionKernel,
    actionKernel_eq_bot_iff_faithfulSMul.mpr inferInstance, le_bot_iff,
    commutator_eq_bot_iff_isMulCommutative]

/-- Any non-commutative group `G` acting effectively on `X` yields an induced binary action
whose single-step images `pointImage x x` are all bi-invariant while distributivity fails. -/
theorem problem1_negative_general {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]
    (hnc : ¬ IsMulCommutative G) :
    (∀ x : X, (BinaryMulAction.induced G X).IsBiInvariant
        ((BinaryMulAction.induced G X).pointImage x x)) ∧
      ¬ (BinaryMulAction.induced G X).IsDistributive := by
  refine ⟨fun x ↦ BinaryMulAction.isBiInvariant_pointImage_induced x, fun hd ↦ ?_⟩
  exact hnc (isDistributive_induced_iff_isMulCommutative_of_faithful.mp hd)

private lemma gl2Real_not_isMulCommutative : ¬ IsMulCommutative (GL (Fin 2) ℝ) := by
  intro hcomm
  let x : GL (Fin 2) ℝ := TauCeti.GL2WeylElement ℝ
  let h : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ)
  have hmul : x * h = h * x := hcomm.is_comm.comm x h
  have h00 : (x * h).val 0 0 = (h * x).val 0 0 :=
    congrArg (fun g : GL (Fin 2) ℝ ↦ g.val 0 0) hmul
  simp only [x, h, Units.val_mul, TauCeti.coe_gl2WeylElement,
    Matrix.GeneralLinearGroup.upperRightHom_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, add_zero, zero_add] at h00
  exact zero_ne_one h00

/-- Concrete topological witness for non-distributivity despite bi-invariant single-step images:
the topological group `GL (Fin 2) ℝ` acting continuously and faithfully on itself by left
multiplication induces a continuous binary action whose single-step images are all bi-invariant
yet fails distributivity. -/
theorem problem1_negative_topological_gl2Real :
    IsTopologicalGroup (GL (Fin 2) ℝ) ∧
      ContinuousSMul (GL (Fin 2) ℝ) (GL (Fin 2) ℝ) ∧
      FaithfulSMul (GL (Fin 2) ℝ) (GL (Fin 2) ℝ) ∧
      (BinaryMulAction.induced (GL (Fin 2) ℝ) (GL (Fin 2) ℝ)).IsContinuous ∧
      (∀ x : GL (Fin 2) ℝ,
        (BinaryMulAction.induced (GL (Fin 2) ℝ) (GL (Fin 2) ℝ)).IsBiInvariant
          ((BinaryMulAction.induced (GL (Fin 2) ℝ) (GL (Fin 2) ℝ)).pointImage x x)) ∧
      ¬ (BinaryMulAction.induced (GL (Fin 2) ℝ) (GL (Fin 2) ℝ)).IsDistributive := by
  obtain ⟨hbi, hnd⟩ := problem1_negative_general (X := GL (Fin 2) ℝ) gl2Real_not_isMulCommutative
  exact ⟨inferInstance, inferInstance, inferInstance, isContinuous_induced_space, hbi, hnd⟩

/-- Concrete discrete finite witness for non-distributivity despite bi-invariant single-step
images: `Equiv.Perm (Fin 3)` (with the discrete topology) acting continuously and faithfully on
`Fin 3` induces a continuous binary action whose single-step images are all bi-invariant yet fails
distributivity. -/
theorem problem1_negative_permFinThree :
    (let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥;
      ContinuousSMul (Equiv.Perm (Fin 3)) (Fin 3) ∧
        (BinaryMulAction.induced (Equiv.Perm (Fin 3)) (Fin 3)).IsContinuous) ∧
      FaithfulSMul (Equiv.Perm (Fin 3)) (Fin 3) ∧
      (∀ x : Fin 3,
        (BinaryMulAction.induced (Equiv.Perm (Fin 3)) (Fin 3)).IsBiInvariant
          ((BinaryMulAction.induced (Equiv.Perm (Fin 3)) (Fin 3)).pointImage x x)) ∧
      ¬ (BinaryMulAction.induced (Equiv.Perm (Fin 3)) (Fin 3)).IsDistributive := by
  have hnc : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
    intro hcomm
    have hmul := hcomm.is_comm.comm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
    have h0 := Equiv.Perm.ext_iff.mp hmul 0
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0
  obtain ⟨hbi, hnd⟩ := problem1_negative_general (X := Fin 3) hnc
  refine ⟨?_, inferInstance, hbi, hnd⟩
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have : ContinuousSMul (Equiv.Perm (Fin 3)) (Fin 3) := ⟨continuous_of_discreteTopology⟩
  exact ⟨inferInstance, isContinuous_induced_space⟩

/-- Existential summary of a continuous non-distributive binary action of a topological group
for which every single-step pointwise image `α.pointImage x x` is bi-invariant. -/
theorem exists_continuous_nonDistributive_biInvariant_pointImages :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : TopologicalSpace X) (α : BinaryMulAction G X),
      α.IsContinuous ∧ (∀ x : X, α.IsBiInvariant (α.pointImage x x)) ∧ ¬ α.IsDistributive :=
  ⟨GL (Fin 2) ℝ, GL (Fin 2) ℝ, inferInstance, inferInstance,
    problem1_negative_topological_gl2Real.1, inferInstance,
    BinaryMulAction.induced (GL (Fin 2) ℝ) (GL (Fin 2) ℝ),
    problem1_negative_topological_gl2Real.2.2.2.1,
    problem1_negative_topological_gl2Real.2.2.2.2.1,
    problem1_negative_topological_gl2Real.2.2.2.2.2⟩

end InducedDistributivity

/-! ### Explicit Non-Bi-Invariant Single-Step Image in `GL (Fin 2) ℝ` -/

section UpperUnipotentExample

/-- The upper unipotent subgroup `Matrix.GeneralLinearGroup.upperUnipotentSubgroup ℝ ≤ GL (Fin 2) ℝ`
consists precisely of the matrices `Matrix.GeneralLinearGroup.upperRightHom h` (`h : ℝ`), and its
left-conjugation binary action on `GL (Fin 2) ℝ` is jointly continuous. -/
theorem example2_subgroup :
    (∀ g : GL (Fin 2) ℝ,
      g ∈ Matrix.GeneralLinearGroup.upperUnipotentSubgroup ℝ ↔
        ∃ h : ℝ, g = Matrix.GeneralLinearGroup.upperRightHom h) ∧
      (BinaryMulAction.leftConj
        (Matrix.GeneralLinearGroup.upperUnipotentSubgroup ℝ)).IsContinuous := by
  refine ⟨fun g ↦ ?_, leftConj_isContinuous_topologicalGroup _⟩
  rw [Matrix.GeneralLinearGroup.mem_upperUnipotentSubgroup_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- Conjugation of `h = upperRightHom (1 : ℝ)` by the Weyl matrix `x = GL2WeylElement ℝ` yields
the lower unipotent matrix `Matrix.of ![![1, 0], ![1, 1]]`. -/
theorem example2_conj_element :
    let x : GL (Fin 2) ℝ := TauCeti.GL2WeylElement ℝ
    let h : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ)
    (x⁻¹ * h * x).val = Matrix.of ![![1, 0], ![1, 1]] := by
  intro x h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [x, h, Matrix.mul_apply, Fin.sum_univ_two]

/-- Iterated conjugation of `h = upperRightHom (1 : ℝ)` by `x⁻¹ * h * x` yields
`Matrix.of ![![2, 1], ![-1, 0]]`. -/
theorem example2_double_conj_element :
    let x : GL (Fin 2) ℝ := TauCeti.GL2WeylElement ℝ
    let h : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ)
    ((x⁻¹ * h * x)⁻¹ * h * (x⁻¹ * h * x)).val = Matrix.of ![![2, 1], ![-1, 0]] := by
  intro x h
  have hinv_h : (h⁻¹ : GL (Fin 2) ℝ) = Matrix.GeneralLinearGroup.upperRightHom (-1 : ℝ) := by
    change (Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ))⁻¹ = _
    exact (AddChar.map_neg_eq_inv Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ)).symm
  have hinv_conj : (x⁻¹ * h * x)⁻¹ = x * h⁻¹ * x := by
    simp [x, mul_assoc]
  rw [hinv_conj, hinv_h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [x, h, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- The conjugate `x⁻¹ * h * x` does not belong to the normalizer of
`Matrix.GeneralLinearGroup.upperUnipotentSubgroup ℝ` in `GL (Fin 2) ℝ`. -/
theorem example2_conj_notMem_normalizer :
    let x : GL (Fin 2) ℝ := TauCeti.GL2WeylElement ℝ
    let h : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ)
    x⁻¹ * h * x ∉ Subgroup.normalizer
      (Matrix.GeneralLinearGroup.upperUnipotentSubgroup ℝ : Set (GL (Fin 2) ℝ)) := by
  intro x h hnorm
  have hh : h ∈ Matrix.GeneralLinearGroup.upperUnipotentSubgroup ℝ :=
    Matrix.GeneralLinearGroup.mem_upperUnipotentSubgroup_iff.mpr ⟨1, rfl⟩
  have hconj : (x⁻¹ * h * x)⁻¹ * h * (x⁻¹ * h * x) ∈
      Matrix.GeneralLinearGroup.upperUnipotentSubgroup ℝ :=
    (Subgroup.mem_set_normalizer_iff''.mp hnorm h).mp hh
  obtain ⟨t, ht⟩ := Matrix.GeneralLinearGroup.mem_upperUnipotentSubgroup_iff.mp hconj
  have h10 : ((x⁻¹ * h * x)⁻¹ * h * (x⁻¹ * h * x)).val 1 0 = 0 := by
    rw [← ht]
    simp
  have hval := congrFun (congrFun example2_double_conj_element 1) 0
  rw [hval] at h10
  norm_num at h10

/-- For `x = TauCeti.GL2WeylElement ℝ`, the single-step pointwise image
`(BinaryMulAction.leftConj (upperUnipotentSubgroup ℝ)).pointImage x x` is not bi-invariant. -/
theorem example2_not_isBiInvariant_pointImage :
    let x : GL (Fin 2) ℝ := TauCeti.GL2WeylElement ℝ
    ¬ (BinaryMulAction.leftConj
        (Matrix.GeneralLinearGroup.upperUnipotentSubgroup ℝ)).IsBiInvariant
      ((BinaryMulAction.leftConj
        (Matrix.GeneralLinearGroup.upperUnipotentSubgroup ℝ)).pointImage x x) := by
  intro x hbi
  have hnorm := (isBiInvariant_pointImage_leftConj_iff
    (Matrix.GeneralLinearGroup.upperUnipotentSubgroup ℝ) x).mp hbi
  have hh : Matrix.GeneralLinearGroup.upperRightHom (1 : ℝ) ∈
      Matrix.GeneralLinearGroup.upperUnipotentSubgroup ℝ :=
    Matrix.GeneralLinearGroup.mem_upperUnipotentSubgroup_iff.mpr ⟨1, rfl⟩
  exact example2_conj_notMem_normalizer (hnorm _ hh)

end UpperUnipotentExample

end BinaryGSpace
