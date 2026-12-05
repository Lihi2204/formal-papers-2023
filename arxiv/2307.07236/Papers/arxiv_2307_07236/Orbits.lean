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

public import Papers.arxiv_2307_07236.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
public import TauCeti.Algebra.Group.Subgroup.ZPowers

import Mathlib.Tactic.FinCases

/-!
# Orbits of a Binary $G$-Space

This module formalizes Section 4 (*Orbits Of A Binary $G$-Space*) of Pavel S. Gevorgyan and
A. A. Nazaryan, *"On Orbits and Bi-invariant Subsets of Binary $G$-Spaces"* (`arXiv:2307.07236`).

## Main declarations

- **Intersecting orbits in $\mathrm{GL}(2, \mathbb{R})$**:
  `BinaryGSpace.example3Weyl`, `BinaryGSpace.example3Subgroup`,
  `BinaryGSpace.coe_example3Subgroup`, `BinaryGSpace.isContinuous_leftConj_example3Subgroup`,
  `BinaryGSpace.orbit_leftConj_example3Weyl`, `BinaryGSpace.example3Matrix`,
  `BinaryGSpace.example3Matrix_notMem_orbit_example3Weyl`,
  `BinaryGSpace.leftConj_example3Weyl_example3Matrix_self`,
  `BinaryGSpace.example3Weyl_mem_inter_orbits`, `BinaryGSpace.nonempty_inter_orbits_example3`,
  `BinaryGSpace.orbit_example3Matrix_ne_orbit_example3Weyl`,
  `BinaryGSpace.orbit_example3Weyl_ssubset_orbit_example3Matrix`.
- **Distributive orbit partition**:
  `BinaryGSpace.orbit_eq_of_mem_orbit_of_isDistributive`,
  `BinaryGSpace.orbit_disjoint_or_eq_of_isDistributive`.
- **Right conjugation binary action and coset orbits**:
  `BinaryGSpace.rightConj_isContinuous_topologicalGroup`, `BinaryGSpace.rightConj_isDistributive`,
  `BinaryGSpace.orbit_rightConj_eq_pointImage`, `BinaryGSpace.pointImage_rightConj_eq_leftCoset`,
  `BinaryGSpace.orbit_rightConj_eq_leftCoset`.
- **Recursive orbit stages and finite generation**:
  `BinaryGSpace.orbitStage_mem_one_and_mono`,
  `BinaryGSpace.orbitStage_stabilizes_of_isBiInvariant`,
  `BinaryGSpace.iUnion_pos_orbitStage_eq_of_isBiInvariant`,
  `BinaryGSpace.isBiInvariant_iUnion_pos_orbitStage`,
  `BinaryGSpace.orbit_eq_iUnion_pos_orbitStage`,
  `BinaryGSpace.isFinitelyGeneratedOrbit_iff_exists_pos`.
- **Infinitely generated binary orbits**:
  `BinaryGSpace.dihedral_infinitelyGenerated_orbit_criterion`,
  `BinaryGSpace.theorem3MatH`, `BinaryGSpace.theorem3MatH_sq`,
  `BinaryGSpace.theorem3MatX`, `BinaryGSpace.theorem3MatX_sq`,
  `BinaryGSpace.theorem3MatProd_val_pow`, `BinaryGSpace.theorem3MatProd_pow_ne_one`,
  `BinaryGSpace.theorem3_orbitStage_one`, `BinaryGSpace.theorem3_orbitStage_two`,
  `BinaryGSpace.theorem3_infinitelyGenerated_orbit`,
  `BinaryGSpace.exists_continuous_binaryAction_infinitelyGenerated_orbit`.

## Source correspondence

`gevorgyan_nazaryan.tex` (Section 4, lines 345--550):
- **Example 3 (lines 349--397)**: `BinaryGSpace.example3Weyl`, `BinaryGSpace.example3Subgroup`,
  `BinaryGSpace.coe_example3Subgroup`, `BinaryGSpace.isContinuous_leftConj_example3Subgroup`,
  `BinaryGSpace.orbit_leftConj_example3Weyl`, `BinaryGSpace.example3Matrix`,
  `BinaryGSpace.example3Matrix_notMem_orbit_example3Weyl`,
  `BinaryGSpace.leftConj_example3Weyl_example3Matrix_self`,
  `BinaryGSpace.example3Weyl_mem_inter_orbits`, `BinaryGSpace.nonempty_inter_orbits_example3`,
  `BinaryGSpace.orbit_example3Matrix_ne_orbit_example3Weyl`,
  `BinaryGSpace.orbit_example3Weyl_ssubset_orbit_example3Matrix`.
- **Proposition 6 (lines 399--418)**: `BinaryGSpace.orbit_eq_of_mem_orbit_of_isDistributive`,
  `BinaryGSpace.orbit_disjoint_or_eq_of_isDistributive` (with `[x] = G(x, x)` via
  `BinaryMulAction.orbit_eq_pointImage_of_isDistributive`).
- **Example 4 (lines 420--444)**: `BinaryGSpace.rightConj_isContinuous_topologicalGroup`,
  `BinaryGSpace.rightConj_isDistributive`, `BinaryGSpace.orbit_rightConj_eq_pointImage`,
  `BinaryGSpace.pointImage_rightConj_eq_leftCoset`, `BinaryGSpace.orbit_rightConj_eq_leftCoset`.
- **Recursive orbit stages and Properties (1)--(3) (lines 446--457)**:
  `BinaryMulAction.orbitStage`, `BinaryGSpace.orbitStage_mem_one_and_mono`,
  `BinaryGSpace.orbitStage_stabilizes_of_isBiInvariant`,
  `BinaryGSpace.iUnion_pos_orbitStage_eq_of_isBiInvariant`,
  `BinaryGSpace.isBiInvariant_iUnion_pos_orbitStage`.
- **Proposition 7 (lines 461--467)**: `BinaryGSpace.orbit_eq_iUnion_pos_orbitStage`.
- **Definition 4 (lines 469--471)**: `BinaryMulAction.IsFinitelyGeneratedOrbit`,
  `BinaryGSpace.isFinitelyGeneratedOrbit_iff_exists_pos`.
- **Theorem 3 (lines 475--550)**: `BinaryGSpace.dihedral_infinitelyGenerated_orbit_criterion`,
  `BinaryGSpace.theorem3MatH`, `BinaryGSpace.theorem3MatH_sq`,
  `BinaryGSpace.theorem3MatX`, `BinaryGSpace.theorem3MatX_sq`,
  `BinaryGSpace.theorem3MatProd_val_pow`, `BinaryGSpace.theorem3MatProd_pow_ne_one`,
  `BinaryGSpace.theorem3_orbitStage_one`, `BinaryGSpace.theorem3_orbitStage_two`,
  `BinaryGSpace.theorem3_infinitelyGenerated_orbit`,
  `BinaryGSpace.exists_continuous_binaryAction_infinitelyGenerated_orbit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace BinaryGSpace

private lemma inv_eq_self_of_sq_eq_one {G : Type*} [Group G] {a : G} (ha : a ^ 2 = 1) :
    a⁻¹ = a :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using ha)

private lemma mul_self_of_sq_eq_one {G : Type*} [Group G] {a : G} (ha : a ^ 2 = 1) :
    a * a = 1 := by
  simpa [sq] using ha

/-! ### Intersecting Binary Orbits in `GL(2, ℝ)` -/

section IntersectingOrbits

/-- The order-two permutation matrix $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ in
$\mathrm{GL}(2, \mathbb{R})$. -/
def example3Weyl : GL (Fin 2) ℝ := TauCeti.GL2WeylElement ℝ

/-- Definitional unfolding of `example3Weyl`. -/
theorem example3Weyl_def : example3Weyl = TauCeti.GL2WeylElement ℝ := rfl

/-- The underlying `2 × 2` real matrix of `example3Weyl`. -/
@[simp, grind =]
theorem coe_example3Weyl :
    (example3Weyl : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, 1], ![1, 0]] := by
  rw [example3Weyl_def, TauCeti.coe_gl2WeylElement]

/-- `example3Weyl` has square `1` in `GL (Fin 2) ℝ`. -/
theorem example3Weyl_sq : example3Weyl ^ 2 = 1 := by
  rw [sq, example3Weyl_def, TauCeti.gl2WeylElement_mul_self]

/-- `example3Weyl` is nontrivial in `GL (Fin 2) ℝ`. -/
theorem example3Weyl_ne_one : example3Weyl ≠ 1 := by
  intro h
  have h01 : (example3Weyl : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
    rw [h]
  simp at h01

/-- The two-element subgroup of `GL (Fin 2) ℝ` generated by `example3Weyl`. -/
def example3Subgroup : Subgroup (GL (Fin 2) ℝ) := Subgroup.zpowers example3Weyl

/-- Definitional unfolding of `example3Subgroup`. -/
theorem example3Subgroup_def : example3Subgroup = Subgroup.zpowers example3Weyl := rfl

/-- Membership characterization for `example3Subgroup`. -/
@[simp, grind =]
theorem mem_example3Subgroup_iff {g : GL (Fin 2) ℝ} :
    g ∈ example3Subgroup ↔ g = 1 ∨ g = example3Weyl := by
  rw [example3Subgroup_def]
  exact Subgroup.mem_zpowers_iff_of_sq_eq_one example3Weyl_sq

/-- As a subset of `GL (Fin 2) ℝ`, `example3Subgroup` equals `{1, example3Weyl}`. -/
theorem coe_example3Subgroup : (example3Subgroup : Set (GL (Fin 2) ℝ)) = {1, example3Weyl} := by
  ext g
  simp

/-- The left-conjugation binary action of `example3Subgroup` on `GL (Fin 2) ℝ` is continuous. -/
theorem isContinuous_leftConj_example3Subgroup :
    (BinaryMulAction.leftConj example3Subgroup).IsContinuous :=
  BinaryMulAction.isContinuous_leftConj example3Subgroup

/-- Under `BinaryMulAction.leftConj example3Subgroup`, the binary orbit of `example3Weyl`
coincides with `{1, example3Weyl}`. -/
theorem orbit_leftConj_example3Weyl :
    (BinaryMulAction.leftConj example3Subgroup).orbit example3Weyl = {1, example3Weyl} := by
  have hsubBi : (BinaryMulAction.leftConj example3Subgroup).IsBiInvariant
      (example3Subgroup : Set (GL (Fin 2) ℝ)) := by
    rw [BinaryMulAction.isBiInvariant_iff]
    intro g a₁ ha₁ a₂ ha₂
    rw [BinaryMulAction.leftConj_act]
    exact example3Subgroup.mul_mem
      (example3Subgroup.mul_mem (example3Subgroup.mul_mem (example3Subgroup.inv_mem ha₁) g.2) ha₁)
      ha₂
  have hmin := orbit_minimal_biInvariant (BinaryMulAction.leftConj example3Subgroup) example3Weyl
  refine Set.Subset.antisymm ?_ ?_
  · rw [← coe_example3Subgroup]
    exact hmin.2.2 (example3Subgroup : Set (GL (Fin 2) ℝ)) hsubBi (Subgroup.mem_zpowers _)
  · intro y hy
    rcases hy with rfl | rfl
    · have hact : (BinaryMulAction.leftConj example3Subgroup).act
          ⟨example3Weyl, Subgroup.mem_zpowers _⟩ example3Weyl example3Weyl = 1 := by
        rw [BinaryMulAction.leftConj_act]
        dsimp only
        rw [inv_mul_cancel, one_mul, mul_self_of_sq_eq_one example3Weyl_sq]
      rw [← hact]
      exact (BinaryMulAction.isBiInvariant_iff.mp hmin.1) _ _ hmin.2.1 _ hmin.2.1
    · exact hmin.2.1

/-- The invertible matrix $\begin{bmatrix} 0 & -1 \\ 1 & -1 \end{bmatrix}$ in
$\mathrm{GL}(2, \mathbb{R})$. -/
noncomputable def example3Matrix : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![0, (-1 : ℝ)], ![1, -1]])
    (by rw [Matrix.det_fin_two]; norm_num)

/-- Definitional unfolding of `example3Matrix`. -/
theorem example3Matrix_def :
    example3Matrix = Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of ![![0, (-1 : ℝ)], ![1, -1]]) (by rw [Matrix.det_fin_two]; norm_num) := rfl

/-- The underlying `2 × 2` real matrix of `example3Matrix`. -/
@[simp, grind =]
theorem coe_example3Matrix :
    (example3Matrix : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, (-1 : ℝ)], ![1, -1]] :=
  rfl

/-- The matrix `example3Matrix` does not belong to the binary orbit of `example3Weyl`. -/
theorem example3Matrix_notMem_orbit_example3Weyl :
    example3Matrix ∉ (BinaryMulAction.leftConj example3Subgroup).orbit example3Weyl := by
  rw [orbit_leftConj_example3Weyl, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h)
  · have h00 : (example3Matrix : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
        ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
      rw [h]
    simp at h00
  · have h01 : (example3Matrix : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
        (example3Weyl : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
      rw [h]
    simp only [coe_example3Matrix, coe_example3Weyl, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h01
    norm_num at h01

/-- Under left conjugation by `example3Subgroup`, applying `example3Weyl` to the pair
`(example3Matrix, example3Matrix)` yields `example3Weyl`. -/
theorem leftConj_example3Weyl_example3Matrix_self :
    (BinaryMulAction.leftConj example3Subgroup).act
      ⟨example3Weyl, Subgroup.mem_zpowers _⟩ example3Matrix example3Matrix = example3Weyl := by
  rw [BinaryMulAction.leftConj_act]
  dsimp only
  rw [mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `example3Weyl` belongs to the intersection of the binary orbits of `example3Matrix` and
`example3Weyl`. -/
theorem example3Weyl_mem_inter_orbits :
    example3Weyl ∈
      (BinaryMulAction.leftConj example3Subgroup).orbit example3Matrix ∩
        (BinaryMulAction.leftConj example3Subgroup).orbit example3Weyl := by
  refine ⟨?_, (BinaryMulAction.leftConj example3Subgroup).mem_orbit_self example3Weyl⟩
  refine pointImage_self_subset_orbit (BinaryMulAction.leftConj example3Subgroup) example3Matrix ?_
  exact ⟨⟨example3Weyl, Subgroup.mem_zpowers _⟩, leftConj_example3Weyl_example3Matrix_self⟩

/-- The binary orbits of `example3Matrix` and `example3Weyl` have nonempty intersection. -/
theorem nonempty_inter_orbits_example3 :
    ((BinaryMulAction.leftConj example3Subgroup).orbit example3Matrix ∩
      (BinaryMulAction.leftConj example3Subgroup).orbit example3Weyl).Nonempty :=
  ⟨example3Weyl, example3Weyl_mem_inter_orbits⟩

/-- The binary orbits of `example3Matrix` and `example3Weyl` do not coincide. -/
theorem orbit_example3Matrix_ne_orbit_example3Weyl :
    (BinaryMulAction.leftConj example3Subgroup).orbit example3Matrix ≠
      (BinaryMulAction.leftConj example3Subgroup).orbit example3Weyl := by
  intro heq
  apply example3Matrix_notMem_orbit_example3Weyl
  rw [← heq]
  exact (BinaryMulAction.leftConj example3Subgroup).mem_orbit_self example3Matrix

/-- The binary orbit of `example3Weyl` is strictly contained in the binary orbit of
`example3Matrix`. -/
theorem orbit_example3Weyl_ssubset_orbit_example3Matrix :
    (BinaryMulAction.leftConj example3Subgroup).orbit example3Weyl ⊂
      (BinaryMulAction.leftConj example3Subgroup).orbit example3Matrix := by
  refine ⟨?_, ?_⟩
  · exact (BinaryMulAction.leftConj example3Subgroup).orbit_subset_of_isBiInvariant
      ((BinaryMulAction.leftConj example3Subgroup).isBiInvariant_orbit example3Matrix)
      example3Weyl_mem_inter_orbits.1
  · intro hsub
    exact example3Matrix_notMem_orbit_example3Weyl
      (hsub ((BinaryMulAction.leftConj example3Subgroup).mem_orbit_self example3Matrix))

end IntersectingOrbits

/-! ### Distributive Binary Actions and Orbit Partition -/

section DistributiveOrbits

/-- In a distributive binary group action, if `y` lies in the binary orbit of `x`, then the
binary orbits of `y` and `x` coincide. -/
theorem orbit_eq_of_mem_orbit_of_isDistributive {G X : Type*} [Group G]
    {α : BinaryMulAction G X} (hα : α.IsDistributive) {x y : X} (hy : y ∈ α.orbit x) :
    α.orbit y = α.orbit x :=
  BinaryMulAction.orbit_eq_of_mem_orbit_of_isDistributive hα hy

/-- Two orbits of a distributive binary group action are either disjoint or coincide. -/
theorem orbit_disjoint_or_eq_of_isDistributive {G X : Type*} [Group G]
    {α : BinaryMulAction G X} (hα : α.IsDistributive) (x x' : X) :
    Disjoint (α.orbit x) (α.orbit x') ∨ α.orbit x = α.orbit x' :=
  BinaryMulAction.orbit_disjoint_or_eq_of_isDistributive hα x x'

end DistributiveOrbits

/-! ### Right Conjugation Binary Action and Coset Orbits -/

section RightConjugation

/-- When `G` is a topological group and `H ≤ G` carries the subspace topology, the
right-conjugation binary action `BinaryMulAction.rightConj H` is continuous. -/
theorem rightConj_isContinuous_topologicalGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) :
    (BinaryMulAction.rightConj H).IsContinuous :=
  BinaryMulAction.isContinuous_rightConj H

/-- The right-conjugation binary action `BinaryMulAction.rightConj H` is distributive. -/
theorem rightConj_isDistributive {G : Type*} [Group G] (H : Subgroup G) :
    (BinaryMulAction.rightConj H).IsDistributive :=
  BinaryMulAction.isDistributive_rightConj H

/-- Every orbit of `BinaryMulAction.rightConj H` equals the single-step pointwise image
`(BinaryMulAction.rightConj H).pointImage x x`. -/
theorem orbit_rightConj_eq_pointImage {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    (BinaryMulAction.rightConj H).orbit x = (BinaryMulAction.rightConj H).pointImage x x :=
  BinaryMulAction.orbit_eq_pointImage_of_isDistributive (rightConj_isDistributive H) x

/-- The single-step pointwise image `(BinaryMulAction.rightConj H).pointImage x x` equals the
left coset `(fun h : G ↦ x * h) '' (H : Set G)`. -/
theorem pointImage_rightConj_eq_leftCoset {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    (BinaryMulAction.rightConj H).pointImage x x = (fun h : G ↦ x * h) '' (H : Set G) := by
  rw [← orbit_rightConj_eq_pointImage]
  exact BinaryMulAction.orbit_rightConj_eq_leftCoset H x

/-- Every binary orbit of `BinaryMulAction.rightConj H` coincides with the left coset
`(fun h : G ↦ x * h) '' (H : Set G)`. -/
theorem orbit_rightConj_eq_leftCoset {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    (BinaryMulAction.rightConj H).orbit x = (fun h : G ↦ x * h) '' (H : Set G) :=
  BinaryMulAction.orbit_rightConj_eq_leftCoset H x

end RightConjugation

/-! ### Recursive Orbit Stages and Finite Generation -/

section OrbitStages

/-- The element `x` lies in stage `1` of its recursive orbit, and the sequence of orbit stages
`n ↦ α.orbitStage x n` is monotone under set inclusion. -/
theorem orbitStage_mem_one_and_mono {G X : Type*} [Monoid G] (α : BinaryMulAction G X) (x : X) :
    x ∈ α.orbitStage x 1 ∧ ∀ n : ℕ, α.orbitStage x n ⊆ α.orbitStage x (n + 1) :=
  ⟨α.mem_orbitStage_self x 1, α.orbitStage_subset_succ x⟩

/-- If an orbit stage `α.orbitStage x n` is bi-invariant, then every later stage `α.orbitStage x k`
with `n ≤ k` equals `α.orbitStage x n`. -/
theorem orbitStage_stabilizes_of_isBiInvariant {G X : Type*} [Monoid G]
    (α : BinaryMulAction G X) {x : X} {n : ℕ} (hbi : α.IsBiInvariant (α.orbitStage x n)) :
    ∀ k : ℕ, n ≤ k → α.orbitStage x k = α.orbitStage x n :=
  fun _ hnk ↦ α.orbitStage_eq_of_isBiInvariant hbi hnk

/-- If an orbit stage `α.orbitStage x n` is bi-invariant, then the positive-index union
`⋃ i : ℕ, α.orbitStage x (i + 1)` equals `α.orbitStage x n`. -/
theorem iUnion_pos_orbitStage_eq_of_isBiInvariant {G X : Type*} [Monoid G]
    (α : BinaryMulAction G X) {x : X} {n : ℕ} (hbi : α.IsBiInvariant (α.orbitStage x n)) :
    (⋃ i : ℕ, α.orbitStage x (i + 1)) = α.orbitStage x n :=
  α.iUnion_orbitStage_succ_eq_of_isBiInvariant hbi

/-- The positive-index union `⋃ i : ℕ, α.orbitStage x (i + 1)` of recursive orbit stages is
bi-invariant. -/
theorem isBiInvariant_iUnion_pos_orbitStage {G X : Type*} [Monoid G]
    (α : BinaryMulAction G X) (x : X) :
    α.IsBiInvariant (⋃ i : ℕ, α.orbitStage x (i + 1)) :=
  α.isBiInvariant_iUnion_orbitStage_succ x

/-- For any element `x` of a binary monoid action, the binary orbit `α.orbit x` equals the
positive-index union `⋃ i : ℕ, α.orbitStage x (i + 1)`. -/
theorem orbit_eq_iUnion_pos_orbitStage {G X : Type*} [Monoid G]
    (α : BinaryMulAction G X) (x : X) :
    α.orbit x = ⋃ i : ℕ, α.orbitStage x (i + 1) :=
  α.orbit_eq_iUnion_orbitStage_succ x

/-- The binary orbit `α.orbit x` is finitely generated if and only if `α.orbit x = α.orbitStage x n`
for some positive integer `n ≥ 1`. -/
theorem isFinitelyGeneratedOrbit_iff_exists_pos {G X : Type*} [Monoid G]
    (α : BinaryMulAction G X) (x : X) :
    α.IsFinitelyGeneratedOrbit x ↔ ∃ n : ℕ, 1 ≤ n ∧ α.orbit x = α.orbitStage x n :=
  BinaryMulAction.isFinitelyGeneratedOrbit_iff

end OrbitStages

/-! ### Infinitely Generated Binary Orbits -/

section InfinitelyGeneratedOrbits

private def dihedralVal {G : Type*} [Group G] (h x : G) (m : ℤ) (b : Bool) : G :=
  (x * h) ^ m * if b then x else 1

private lemma dihedral_conj_x {G : Type*} [Group G] {h x : G} (hh : h ^ 2 = 1) (hx : x ^ 2 = 1)
    (m : ℤ) : x * (x * h) ^ m * x = (x * h) ^ (-m) := by
  have hinvx : x⁻¹ = x := inv_eq_self_of_sq_eq_one hx
  have hinvh : h⁻¹ = h := inv_eq_self_of_sq_eq_one hh
  have hstep : (MulAut.conj x) (x * h) = (x * h)⁻¹ := by
    rw [MulAut.conj_apply, hinvx, ← mul_assoc, mul_self_of_sq_eq_one hx, one_mul,
      mul_inv_rev, hinvh, hinvx]
  have hpow := map_zpow (MulAut.conj x) (x * h) m
  rw [MulAut.conj_apply, hinvx, hstep, inv_zpow, ← zpow_neg] at hpow
  exact hpow

private lemma dihedral_x_mul_zpow {G : Type*} [Group G] {h x : G} (hh : h ^ 2 = 1)
    (hx : x ^ 2 = 1) (m : ℤ) : x * (x * h) ^ m = (x * h) ^ (-m) * x := by
  have h1 := congrArg (· * x) (dihedral_conj_x hh hx m)
  simpa [mul_assoc, mul_self_of_sq_eq_one hx] using h1

private lemma dihedralVal_injective {G : Type*} [Group G] {h x : G} (hh : h ^ 2 = 1)
    (hx : x ^ 2 = 1) (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) :
    Function.Injective fun p : ℤ × Bool ↦ dihedralVal h x p.1 p.2 := by
  have hx_ne : x ≠ 1 := by
    intro hx1
    apply hxh 2 (by omega)
    rw [hx1, one_mul, hh]
  have hzpow_ne : ∀ m : ℤ, m ≠ 0 → (x * h) ^ m ≠ 1 := by
    intro m hm heq
    rcases Int.natAbs_eq m with hpos | hneg
    · have hne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
      rw [hpos, zpow_natCast] at heq
      exact hxh m.natAbs (Nat.one_le_iff_ne_zero.mpr hne) heq
    · have hne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
      rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at heq
      exact hxh m.natAbs (Nat.one_le_iff_ne_zero.mpr hne) heq
  rintro ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ heq
  dsimp only [dihedralVal] at heq
  cases b₁ <;> cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at heq
    have hsub : (x * h) ^ (m₁ - m₂) = 1 := by
      rw [zpow_sub, heq, mul_inv_cancel]
    have hm : m₁ - m₂ = 0 := by
      by_contra hne
      exact hzpow_ne _ hne hsub
    exact Prod.ext (sub_eq_zero.mp hm) rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at heq
    have hsub : (x * h) ^ (m₁ - m₂) = x := by
      have hmul := congrArg (((x * h) ^ m₂)⁻¹ * ·) heq
      rw [inv_mul_cancel_left, ← zpow_neg, ← zpow_add, add_comm, ← sub_eq_add_neg] at hmul
      exact hmul
    have hsq : ((x * h) ^ (m₁ - m₂)) ^ 2 = 1 := by rw [hsub, hx]
    rw [← zpow_natCast, ← zpow_mul] at hsq
    have h0 : (m₁ - m₂) * 2 = 0 := by
      by_contra hne
      exact hzpow_ne _ hne hsq
    have hm : m₁ - m₂ = 0 := by omega
    rw [hm, zpow_zero] at hsub
    exact False.elim (hx_ne hsub.symm)
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at heq
    have hsub : (x * h) ^ (m₂ - m₁) = x := by
      have hmul := congrArg (((x * h) ^ m₁)⁻¹ * ·) heq
      rw [inv_mul_cancel_left, ← zpow_neg, ← zpow_add, add_comm, ← sub_eq_add_neg] at hmul
      exact hmul.symm
    have hsq : ((x * h) ^ (m₂ - m₁)) ^ 2 = 1 := by rw [hsub, hx]
    rw [← zpow_natCast, ← zpow_mul] at hsq
    have h0 : (m₂ - m₁) * 2 = 0 := by
      by_contra hne
      exact hzpow_ne _ hne hsq
    have hm : m₂ - m₁ = 0 := by omega
    rw [hm, zpow_zero] at hsub
    exact False.elim (hx_ne hsub.symm)
  · simp only [↓reduceIte] at heq
    have h1 : (x * h) ^ m₁ = (x * h) ^ m₂ := mul_right_cancel heq
    have hsub : (x * h) ^ (m₁ - m₂) = 1 := by rw [zpow_sub, h1, mul_inv_cancel]
    have hm : m₁ - m₂ = 0 := by
      by_contra hne
      exact hzpow_ne _ hne hsub
    exact Prod.ext (sub_eq_zero.mp hm) rfl

private lemma dihedralVal_leftConj_h {G : Type*} [Group G] {h x : G} (hh : h ^ 2 = 1)
    (hx : x ^ 2 = 1) (m₁ m₂ : ℤ) (b₁ b₂ : Bool) :
    (dihedralVal h x m₁ b₁)⁻¹ * h * dihedralVal h x m₁ b₁ * dihedralVal h x m₂ b₂ =
      dihedralVal h x (if b₁ then 2 * m₁ + 1 - m₂ else -2 * m₁ - 1 - m₂) (!b₂) := by
  have hinvx : x⁻¹ = x := inv_eq_self_of_sq_eq_one hx
  have hinvh : h⁻¹ = h := inv_eq_self_of_sq_eq_one hh
  have hh_eq : h = (x * h) ^ (-1 : ℤ) * x := by
    rw [zpow_neg, zpow_one, mul_inv_rev, hinvh, hinvx, mul_assoc, mul_self_of_sq_eq_one hx, mul_one]
  have hconj : (dihedralVal h x m₁ b₁)⁻¹ * h * dihedralVal h x m₁ b₁ =
      (x * h) ^ (if b₁ then 2 * m₁ + 1 else -2 * m₁ - 1) * x := by
    cases b₁
    · simp only [dihedralVal, Bool.false_eq_true, ↓reduceIte, mul_one, ← zpow_neg]
      calc
        (x * h) ^ (-m₁) * h * (x * h) ^ m₁
          = (x * h) ^ (-m₁) * ((x * h) ^ (-1 : ℤ) * x) * (x * h) ^ m₁ := by
              conv_lhs => arg 1; arg 2; rw [hh_eq]
        _ = (x * h) ^ (-m₁) * (x * h) ^ (-1 : ℤ) * (x * (x * h) ^ m₁) := by
              simp only [mul_assoc]
        _ = (x * h) ^ (-m₁) * (x * h) ^ (-1 : ℤ) * ((x * h) ^ (-m₁) * x) := by
              rw [dihedral_x_mul_zpow hh hx m₁]
        _ = (x * h) ^ (-m₁ + -1 + -m₁) * x := by
              simp only [← mul_assoc, ← zpow_add]
        _ = (x * h) ^ (-2 * m₁ - 1) * x := by congr 2; omega
    · simp only [dihedralVal, ↓reduceIte, mul_inv_rev, hinvx, ← zpow_neg]
      calc
        x * (x * h) ^ (-m₁) * h * ((x * h) ^ m₁ * x)
          = x * (x * h) ^ (-m₁) * ((x * h) ^ (-1 : ℤ) * x) * ((x * h) ^ m₁ * x) := by
              conv_lhs => arg 1; arg 2; rw [hh_eq]
        _ = x * ((x * h) ^ (-m₁) * (x * h) ^ (-1 : ℤ)) * (x * (x * h) ^ m₁ * x) := by
              simp only [mul_assoc]
        _ = x * (x * h) ^ (-m₁ + -1) * (x * h) ^ (-m₁) := by
              rw [← zpow_add, dihedral_conj_x hh hx m₁]
        _ = x * (x * h) ^ (-2 * m₁ - 1) := by
              rw [mul_assoc, ← zpow_add]; congr 2; omega
        _ = (x * h) ^ (2 * m₁ + 1) * x := by
              rw [dihedral_x_mul_zpow hh hx]; congr 2; omega
  rw [hconj]
  set c : ℤ := if b₁ then 2 * m₁ + 1 else -2 * m₁ - 1
  cases b₂
  · simp only [dihedralVal, Bool.false_eq_true, ↓reduceIte, mul_one, Bool.not_false]
    rw [mul_assoc, dihedral_x_mul_zpow hh hx m₂, ← mul_assoc, ← zpow_add]
    congr 2
    dsimp only [c]
    split_ifs <;> omega
  · simp only [dihedralVal, ↓reduceIte, Bool.not_true, Bool.false_eq_true, mul_one]
    calc
      (x * h) ^ c * x * ((x * h) ^ m₂ * x)
        = (x * h) ^ c * (x * (x * h) ^ m₂ * x) := by simp only [mul_assoc]
      _ = (x * h) ^ c * (x * h) ^ (-m₂) := by rw [dihedral_conj_x hh hx m₂]
      _ = (x * h) ^ (c - m₂) := by rw [← zpow_add, sub_eq_add_neg]
      _ = (x * h) ^ (if b₁ then 2 * m₁ + 1 - m₂ else -2 * m₁ - 1 - m₂) := by
            congr 1; dsimp only [c]; split_ifs <;> rfl

private lemma orbitStage_leftConj_dihedral_mem_rep {G : Type*} [Group G] {h x : G}
    (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) :
    ∀ (n : ℕ) {y : G}, y ∈ (BinaryMulAction.leftConj (Subgroup.zpowers h)).orbitStage x n →
      ∃ m : ℤ, y = dihedralVal h x m (decide (m % 4 = 0)) ∧
        (m % 4 = 0 ∨ m % 4 = 1) ∧ 2 * m.natAbs + 1 ≤ 3 ^ n
  | 0, y, hy => by
    rw [BinaryMulAction.orbitStage_zero, Set.mem_singleton_iff] at hy
    refine ⟨0, ?_, Or.inl (by decide), by norm_num⟩
    simp [dihedralVal, hy]
  | n + 1, y, hy => by
    rw [BinaryMulAction.orbitStage_succ, BinaryMulAction.mem_fullImage_iff] at hy
    obtain ⟨g, a, ha, b, hb, rfl⟩ := hy
    obtain ⟨m₁, rfl, hm₁, hb₁⟩ := orbitStage_leftConj_dihedral_mem_rep hh hx n ha
    obtain ⟨m₂, rfl, hm₂, hb₂⟩ := orbitStage_leftConj_dihedral_mem_rep hh hx n hb
    rcases (Subgroup.mem_zpowers_iff_of_sq_eq_one hh).mp g.2 with hg | hg
    · rw [BinaryMulAction.leftConj_act, hg, mul_one, inv_mul_cancel, one_mul]
      refine ⟨m₂, rfl, hm₂, hb₂.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩
    · rw [BinaryMulAction.leftConj_act, hg, dihedralVal_leftConj_h hh hx]
      set m' : ℤ :=
        if decide (m₁ % 4 = 0) then 2 * m₁ + 1 - m₂ else -2 * m₁ - 1 - m₂
      have hm'_mod : (m' % 4 = 0 ∨ m' % 4 = 1) ∧
          (!decide (m₂ % 4 = 0)) = decide (m' % 4 = 0) := by
        rcases hm₁ with h1 | h1 <;> rcases hm₂ with h2 | h2 <;>
          simp only [m', h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
            Bool.not_true, Bool.not_false, one_ne_zero]
        · have hmod : (2 * m₁ + 1 - m₂) % 4 = 1 := by omega
          exact ⟨Or.inr hmod, by rw [hmod]; decide⟩
        · have hmod : (2 * m₁ + 1 - m₂) % 4 = 0 := by omega
          exact ⟨Or.inl hmod, by rw [hmod]; decide⟩
        · have hmod : (-2 * m₁ - 1 - m₂) % 4 = 1 := by omega
          exact ⟨Or.inr hmod, by rw [hmod]; decide⟩
        · have hmod : (-2 * m₁ - 1 - m₂) % 4 = 0 := by omega
          exact ⟨Or.inl hmod, by rw [hmod]; decide⟩
      refine ⟨m', by rw [hm'_mod.2], hm'_mod.1, ?_⟩
      have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ']
      have habs : m'.natAbs ≤ 2 * m₁.natAbs + 1 + m₂.natAbs := by
        dsimp only [m']
        split_ifs <;> omega
      omega

private lemma dihedralVal_four_forms_eq {G : Type*} [Group G] {h x : G} (hh : h ^ 2 = 1)
    (hx : x ^ 2 = 1) (p : Fin 4 × ℕ) (hp : 1 ≤ p.2) :
    (match p.1 with
      | 0 => (x * h) ^ p.2
      | 1 => (x * h) ^ p.2 * x
      | 2 => h * (x * h) ^ p.2
      | 3 => h * (x * h) ^ p.2 * x) =
      match p.1 with
      | 0 => dihedralVal h x (p.2 : ℤ) false
      | 1 => dihedralVal h x (p.2 : ℤ) true
      | 2 => dihedralVal h x (-(p.2 + 1 : ℤ)) true
      | 3 => dihedralVal h x (-(p.2 + 1 : ℤ)) false := by
  have hinvx : x⁻¹ = x := inv_eq_self_of_sq_eq_one hx
  have hinvh : h⁻¹ = h := inv_eq_self_of_sq_eq_one hh
  have hh_eq : h = (x * h) ^ (-1 : ℤ) * x := by
    rw [zpow_neg, zpow_one, mul_inv_rev, hinvh, hinvx, mul_assoc, mul_self_of_sq_eq_one hx, mul_one]
  rcases p with ⟨i, k⟩
  fin_cases i
  · simp [dihedralVal]
  · simp [dihedralVal]
  · dsimp only
    calc
      h * (x * h) ^ k
        = ((x * h) ^ (-1 : ℤ) * x) * (x * h) ^ (k : ℤ) := by
            rw [← zpow_natCast]; conv_lhs => arg 1; rw [hh_eq]
      _ = (x * h) ^ (-1 : ℤ) * (x * (x * h) ^ (k : ℤ)) := by simp only [mul_assoc]
      _ = (x * h) ^ (-1 : ℤ) * ((x * h) ^ (-(k : ℤ)) * x) := by
            rw [dihedral_x_mul_zpow hh hx]
      _ = (x * h) ^ (-(k + 1 : ℤ)) * x := by
            rw [← mul_assoc, ← zpow_add]; congr 2; omega
      _ = dihedralVal h x (-(k + 1 : ℤ)) true := by simp [dihedralVal]
  · dsimp only
    calc
      h * (x * h) ^ k * x
        = ((x * h) ^ (-1 : ℤ) * x) * (x * h) ^ (k : ℤ) * x := by
            rw [← zpow_natCast]; conv_lhs => arg 1; arg 1; rw [hh_eq]
      _ = (x * h) ^ (-1 : ℤ) * (x * (x * h) ^ (k : ℤ) * x) := by simp only [mul_assoc]
      _ = (x * h) ^ (-1 : ℤ) * (x * h) ^ (-(k : ℤ)) := by
            rw [dihedral_conj_x hh hx]
      _ = (x * h) ^ (-(k + 1 : ℤ)) := by
            rw [← zpow_add]; congr 1; omega
      _ = dihedralVal h x (-(k + 1 : ℤ)) false := by simp [dihedralVal]

private lemma orbitStage_leftConj_dihedral_four_forms {G : Type*} [Group G] {h x : G}
    (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1)
    {n : ℕ} {y : G} (hy : y ∈ (BinaryMulAction.leftConj (Subgroup.zpowers h)).orbitStage x n)
    (hyx : y ≠ x) :
    ∃! p : Fin 4 × ℕ, 1 ≤ p.2 ∧
      y = match p.1 with
        | 0 => (x * h) ^ p.2
        | 1 => (x * h) ^ p.2 * x
        | 2 => h * (x * h) ^ p.2
        | 3 => h * (x * h) ^ p.2 * x := by
  obtain ⟨m, rfl, hm_mod, _⟩ := orbitStage_leftConj_dihedral_mem_rep hh hx n hy
  have hm_ne0 : m ≠ 0 := by
    rintro rfl
    apply hyx
    simp [dihedralVal]
  have hinj : ∀ {m₁ m₂ : ℤ} {b₁ b₂ : Bool},
      dihedralVal h x m₁ b₁ = dihedralVal h x m₂ b₂ → m₁ = m₂ ∧ b₁ = b₂ :=
    fun heq ↦ Prod.mk.inj (dihedralVal_injective hh hx hxh (a₁ := (_, _)) (a₂ := (_, _)) heq)
  have huniq : ∀ p₁ p₂ : Fin 4 × ℕ, 1 ≤ p₁.2 → 1 ≤ p₂.2 →
      (match p₁.1 with
        | 0 => (x * h) ^ p₁.2
        | 1 => (x * h) ^ p₁.2 * x
        | 2 => h * (x * h) ^ p₁.2
        | 3 => h * (x * h) ^ p₁.2 * x) =
      (match p₂.1 with
        | 0 => (x * h) ^ p₂.2
        | 1 => (x * h) ^ p₂.2 * x
        | 2 => h * (x * h) ^ p₂.2
        | 3 => h * (x * h) ^ p₂.2 * x) → p₁ = p₂ := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hk₁ hk₂ heq
    rw [dihedralVal_four_forms_eq hh hx ⟨i₁, k₁⟩ hk₁,
      dihedralVal_four_forms_eq hh hx ⟨i₂, k₂⟩ hk₂] at heq
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp only at heq
    all_goals
      obtain ⟨hm, hb⟩ := hinj heq
      first | (simp at hb; done) | omega | exact Prod.ext rfl (by omega)
  have hex : ∃ p : Fin 4 × ℕ, 1 ≤ p.2 ∧
      dihedralVal h x m (decide (m % 4 = 0)) = match p.1 with
        | 0 => (x * h) ^ p.2
        | 1 => (x * h) ^ p.2 * x
        | 2 => h * (x * h) ^ p.2
        | 3 => h * (x * h) ^ p.2 * x := by
    by_cases hpos : 0 < m
    · rcases hm_mod with hm0 | hm1
      · refine ⟨(1, m.toNat), by omega, ?_⟩
        rw [dihedralVal_four_forms_eq hh hx (1, m.toNat) (by omega)]
        simp [hm0, Int.toNat_of_nonneg hpos.le]
      · refine ⟨(0, m.toNat), by omega, ?_⟩
        rw [dihedralVal_four_forms_eq hh hx (0, m.toNat) (by omega)]
        simp [hm1, Int.toNat_of_nonneg hpos.le]
    · have hle : m ≤ -3 := by omega
      let k : ℕ := (-m - 1).toNat
      have hk1 : 1 ≤ k := by omega
      have hkm : -(k + 1 : ℤ) = m := by omega
      rcases hm_mod with hm0 | hm1
      · refine ⟨(2, k), hk1, ?_⟩
        rw [dihedralVal_four_forms_eq hh hx (2, k) hk1]
        simp [hm0, hkm]
      · refine ⟨(3, k), hk1, ?_⟩
        rw [dihedralVal_four_forms_eq hh hx (3, k) hk1]
        simp [hm1, hkm]
  obtain ⟨p, hp1, hp2⟩ := hex
  exact ⟨p, ⟨hp1, hp2⟩, fun q ⟨hq1, hq2⟩ ↦ huniq q p hq1 hp1 (hq2.symm.trans hp2)⟩

private lemma orbitStage_ssubset_succ_leftConj_dihedral {G : Type*} [Group G] {h x : G}
    (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (BinaryMulAction.leftConj (Subgroup.zpowers h)).orbitStage x n ⊂
      (BinaryMulAction.leftConj (Subgroup.zpowers h)).orbitStage x (n + 1) := by
  classical
  let α := BinaryMulAction.leftConj (Subgroup.zpowers h)
  refine ⟨α.orbitStage_subset_succ x n, fun hsub ↦ ?_⟩
  let B : ℤ := (3 ^ n : ℕ)
  let S : Finset ℤ := (Finset.Icc (-B) B).filter
    fun m ↦ (m % 4 = 0 ∨ m % 4 = 1) ∧ dihedralVal h x m (decide (m % 4 = 0)) ∈ α.orbitStage x n
  have hx_mem : dihedralVal h x 0 (decide ((0 : ℤ) % 4 = 0)) ∈ α.orbitStage x n := by
    simpa [dihedralVal] using α.mem_orbitStage_self x n
  have hxh_stage1 : dihedralVal h x 1 (decide ((1 : ℤ) % 4 = 0)) ∈ α.orbitStage x 1 := by
    rw [BinaryMulAction.orbitStage_one, BinaryMulAction.mem_pointImage_iff]
    refine ⟨⟨h, Subgroup.mem_zpowers h⟩, ?_⟩
    rw [BinaryMulAction.leftConj_act]
    have hdec : decide ((1 : ℤ) % 4 = 0) = false := by decide
    rw [dihedralVal, hdec]
    simp only [zpow_one, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [inv_eq_self_of_sq_eq_one hx, mul_assoc, mul_assoc, mul_self_of_sq_eq_one hx, mul_one]
  have hxh_mem : dihedralVal h x 1 (decide ((1 : ℤ) % 4 = 0)) ∈ α.orbitStage x n :=
    α.orbitStage_mono x hn hxh_stage1
  have h1S : (1 : ℤ) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Or.inr (by decide), hxh_mem⟩
    · have : (1 : ℕ) ≤ 3 ^ n := Nat.one_le_pow n 3 (by omega)
      omega
    · have : (1 : ℕ) ≤ 3 ^ n := Nat.one_le_pow n 3 (by omega)
      omega
  obtain ⟨m₁, hm₁S, hm₁_max⟩ := Finset.exists_max_image S Int.natAbs ⟨1, h1S⟩
  have hm₁_ge1 : 1 ≤ m₁.natAbs := hm₁_max 1 h1S
  obtain ⟨_, hm₁_mod, hm₁_stage⟩ := Finset.mem_filter.mp hm₁S
  have hstep : ∀ {m₂ : ℤ},
      dihedralVal h x m₂ (decide (m₂ % 4 = 0)) ∈ α.orbitStage x n →
      let m' : ℤ := if decide (m₁ % 4 = 0) then 2 * m₁ + 1 - m₂ else -2 * m₁ - 1 - m₂
      m₁.natAbs < m'.natAbs → False := by
    intro m₂ hm₂_stage m' hgt
    have hy' : (dihedralVal h x m₁ (decide (m₁ % 4 = 0)))⁻¹ * h *
        dihedralVal h x m₁ (decide (m₁ % 4 = 0)) *
        dihedralVal h x m₂ (decide (m₂ % 4 = 0)) ∈ α.orbitStage x (n + 1) := by
      rw [BinaryMulAction.orbitStage_succ, BinaryMulAction.mem_fullImage_iff]
      exact ⟨⟨h, Subgroup.mem_zpowers h⟩, _, hm₁_stage, _, hm₂_stage, rfl⟩
    rw [dihedralVal_leftConj_h hh hx] at hy'
    have hy'_n : dihedralVal h x m' (!decide (m₂ % 4 = 0)) ∈ α.orbitStage x n := hsub hy'
    obtain ⟨m₀, hm₀_eq, hm₀_mod, hm₀_bd⟩ := orbitStage_leftConj_dihedral_mem_rep hh hx n hy'_n
    have hm₀_m' : m' = m₀ := (Prod.mk.inj (dihedralVal_injective hh hx hxh hm₀_eq)).1
    subst hm₀_m'
    have hm'_S : m' ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hm₀_mod, ?_⟩
      · omega
      · omega
      · have hbool : (!decide (m₂ % 4 = 0)) = decide (m' % 4 = 0) :=
          (Prod.mk.inj (dihedralVal_injective hh hx hxh hm₀_eq)).2
        rwa [← hbool]
    have hle := hm₁_max m' hm'_S
    omega
  by_cases hpos : 0 < m₁
  · rcases hm₁_mod with h0 | h1
    · refine hstep hx_mem ?_
      simp only [h0, decide_true, ↓reduceIte]
      omega
    · refine hstep hm₁_stage ?_
      simp only [h1, one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  · rcases hm₁_mod with h0 | h1
    · refine hstep hxh_mem ?_
      simp only [h0, decide_true, ↓reduceIte]
      omega
    · refine hstep hx_mem ?_
      simp only [h1, one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

private lemma not_isFinitelyGeneratedOrbit_leftConj_dihedral {G : Type*} [Group G] {h x : G}
    (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) :
    ¬ (BinaryMulAction.leftConj (Subgroup.zpowers h)).IsFinitelyGeneratedOrbit x := by
  rintro ⟨n, hn, horb⟩
  have hstrict := orbitStage_ssubset_succ_leftConj_dihedral hh hx hxh hn
  have hsub : (BinaryMulAction.leftConj (Subgroup.zpowers h)).orbitStage x (n + 1) ⊆
      (BinaryMulAction.leftConj (Subgroup.zpowers h)).orbitStage x n := by
    rw [← horb]
    exact (BinaryMulAction.leftConj (Subgroup.zpowers h)).orbitStage_subset_orbit x (n + 1)
  exact hstrict.2 hsub

/-- General dihedral criterion for infinitely generated binary orbits: if `G` is a topological
group and `h, x : G` are involutions whose product `x * h` has infinite order, then the
left-conjugation binary action of `Subgroup.zpowers h` on `G` is continuous, every element off `x`
in any stage admits a unique four-type reduced form, every stage inclusion for `n ≥ 1` is strict,
and the binary orbit of `x` is infinitely generated. -/
theorem dihedral_infinitelyGenerated_orbit_criterion {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {h x : G} (hh : h ^ 2 = 1) (hx : x ^ 2 = 1)
    (hxh : ∀ n : ℕ, 1 ≤ n → (x * h) ^ n ≠ 1) :
    (BinaryMulAction.leftConj (Subgroup.zpowers h)).IsContinuous ∧
      (∀ (n : ℕ) {y : G},
        y ∈ (BinaryMulAction.leftConj (Subgroup.zpowers h)).orbitStage x n → y ≠ x →
          ∃! p : Fin 4 × ℕ, 1 ≤ p.2 ∧
            y = match p.1 with
              | 0 => (x * h) ^ p.2
              | 1 => (x * h) ^ p.2 * x
              | 2 => h * (x * h) ^ p.2
              | 3 => h * (x * h) ^ p.2 * x) ∧
      (∀ n : ℕ, 1 ≤ n →
        (BinaryMulAction.leftConj (Subgroup.zpowers h)).orbitStage x n ⊂
          (BinaryMulAction.leftConj (Subgroup.zpowers h)).orbitStage x (n + 1)) ∧
      ¬ (BinaryMulAction.leftConj (Subgroup.zpowers h)).IsFinitelyGeneratedOrbit x :=
  ⟨BinaryMulAction.isContinuous_leftConj (Subgroup.zpowers h),
    fun _ _ hy hyx ↦ orbitStage_leftConj_dihedral_four_forms hh hx hxh hy hyx,
    fun _ hn ↦ orbitStage_ssubset_succ_leftConj_dihedral hh hx hxh hn,
    not_isFinitelyGeneratedOrbit_leftConj_dihedral hh hx hxh⟩

/-- The involution matrix $h = \begin{bmatrix} 1 & 0 \\ 0 & -1 \end{bmatrix}$ in
$\mathrm{GL}(2, \mathbb{R})$. -/
noncomputable def theorem3MatH : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![1, (0 : ℝ)], ![0, -1]])
    (by rw [Matrix.det_fin_two]; norm_num)

/-- Definitional unfolding of `theorem3MatH`. -/
theorem theorem3MatH_def :
    theorem3MatH = Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of ![![1, (0 : ℝ)], ![0, -1]]) (by rw [Matrix.det_fin_two]; norm_num) := rfl

/-- The underlying `2 × 2` real matrix of `theorem3MatH`. -/
@[simp, grind =]
theorem coe_theorem3MatH :
    (theorem3MatH : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![0, -1]] :=
  rfl

/-- `theorem3MatH` has square `1` in `GL (Fin 2) ℝ`. -/
theorem theorem3MatH_sq : theorem3MatH ^ 2 = 1 := by
  rw [sq]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The involution matrix $x = \begin{bmatrix} -1 & 0 \\ 1 & 1 \end{bmatrix}$ in
$\mathrm{GL}(2, \mathbb{R})$. -/
noncomputable def theorem3MatX : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(-1 : ℝ), 0], ![1, 1]])
    (by rw [Matrix.det_fin_two]; norm_num)

/-- Definitional unfolding of `theorem3MatX`. -/
theorem theorem3MatX_def :
    theorem3MatX = Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of ![![(-1 : ℝ), 0], ![1, 1]]) (by rw [Matrix.det_fin_two]; norm_num) := rfl

/-- The underlying `2 × 2` real matrix of `theorem3MatX`. -/
@[simp, grind =]
theorem coe_theorem3MatX :
    (theorem3MatX : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![-1, 0], ![1, 1]] :=
  rfl

/-- `theorem3MatX` has square `1` in `GL (Fin 2) ℝ`. -/
theorem theorem3MatX_sq : theorem3MatX ^ 2 = 1 := by
  rw [sq]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Closed-form formula for the `k`-th power of the matrix `(theorem3MatX * theorem3MatH).val`:
`(-1 : ℝ) ^ k • Matrix.of ![![1, 0], ![-(k : ℝ), 1]]`. -/
theorem theorem3MatProd_val_pow (k : ℕ) :
    (theorem3MatX * theorem3MatH).val ^ k =
      (-1 : ℝ) ^ k • Matrix.of ![![1, 0], ![-(k : ℝ), 1]] := by
  have hbase :
      (theorem3MatX * theorem3MatH).val = (-1 : ℝ) • Matrix.of ![![1, (0 : ℝ)], ![-1, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, hbase, smul_mul_smul_comm, ← pow_succ]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_add, Nat.cast_one]; ring

/-- Every positive power `(theorem3MatX * theorem3MatH) ^ k` (`1 ≤ k`) differs from `1`, so
`theorem3MatX * theorem3MatH` has infinite order in `GL (Fin 2) ℝ`. -/
theorem theorem3MatProd_pow_ne_one :
    ∀ k : ℕ, 1 ≤ k → (theorem3MatX * theorem3MatH) ^ k ≠ 1 := by
  intro k hk heq
  have h10 : ((theorem3MatX * theorem3MatH) ^ k).val 1 0 = (1 : GL (Fin 2) ℝ).val 1 0 := by
    rw [heq]
  rw [Units.val_pow_eq_pow_val, theorem3MatProd_val_pow] at h10
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    smul_eq_mul, Units.val_one, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact (mul_ne_zero hpow (neg_ne_zero.mpr hkpos)) h10

private lemma orbitStage_leftConj_one_of_sq {G : Type*} [Group G] {h x : G}
    (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) :
    (BinaryMulAction.leftConj (Subgroup.zpowers h)).orbitStage x 1 = {x, x * h} := by
  ext y
  rw [BinaryMulAction.orbitStage_one, BinaryMulAction.mem_pointImage_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rcases (Subgroup.mem_zpowers_iff_of_sq_eq_one hh).mp g.2 with hg | hg
    · left
      rw [BinaryMulAction.leftConj_act, hg, mul_one, inv_mul_cancel, one_mul]
    · right
      rw [BinaryMulAction.leftConj_act, hg, inv_eq_self_of_sq_eq_one hx, mul_assoc, mul_assoc,
        mul_self_of_sq_eq_one hx, mul_one]
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · refine ⟨⟨h, Subgroup.mem_zpowers h⟩, ?_⟩
      rw [BinaryMulAction.leftConj_act]
      dsimp only
      rw [inv_eq_self_of_sq_eq_one hx, mul_assoc, mul_assoc, mul_self_of_sq_eq_one hx, mul_one]

private lemma leftConj_involution_xh_x {G : Type*} [Group G] {h x : G}
    (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) :
    (x * h)⁻¹ * h * (x * h) * x = h * (x * h) ^ 2 * x := by
  calc
    (x * h)⁻¹ * h * (x * h) * x
      = h⁻¹ * x⁻¹ * h * (x * h) * x := by rw [mul_inv_rev]
    _ = h * x * h * (x * h) * x := by
        rw [inv_eq_self_of_sq_eq_one hh, inv_eq_self_of_sq_eq_one hx]
    _ = h * ((x * h) * (x * h)) * x := by simp only [mul_assoc]
    _ = h * (x * h) ^ 2 * x := by rw [← sq]

private lemma leftConj_involution_xh_xh {G : Type*} [Group G] {h x : G}
    (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) :
    (x * h)⁻¹ * h * (x * h) * (x * h) = h * (x * h) ^ 3 := by
  calc
    (x * h)⁻¹ * h * (x * h) * (x * h)
      = h⁻¹ * x⁻¹ * h * (x * h) * (x * h) := by rw [mul_inv_rev]
    _ = h * x * h * (x * h) * (x * h) := by
        rw [inv_eq_self_of_sq_eq_one hh, inv_eq_self_of_sq_eq_one hx]
    _ = h * ((x * h) * (x * h) * (x * h)) := by simp only [mul_assoc]
    _ = h * (x * h) ^ 3 := by rw [pow_succ, sq]

private lemma orbitStage_leftConj_two_of_sq {G : Type*} [Group G] {h x : G}
    (hh : h ^ 2 = 1) (hx : x ^ 2 = 1) :
    (BinaryMulAction.leftConj (Subgroup.zpowers h)).orbitStage x 2 =
      {x, x * h, h * (x * h) ^ 2 * x, h * (x * h) ^ 3} := by
  ext y
  rw [BinaryMulAction.orbitStage_succ, orbitStage_leftConj_one_of_sq hh hx,
    BinaryMulAction.mem_fullImage_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, a, ha, b, hb, rfl⟩
    rcases (Subgroup.mem_zpowers_iff_of_sq_eq_one hh).mp g.2 with hg | hg
    · rw [BinaryMulAction.leftConj_act, hg, mul_one, inv_mul_cancel, one_mul]
      rcases hb with rfl | rfl <;> simp
    · rw [BinaryMulAction.leftConj_act, hg]
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · right; left
        rw [ha, hb, inv_eq_self_of_sq_eq_one hx, mul_assoc, mul_assoc,
          mul_self_of_sq_eq_one hx, mul_one]
      · left
        rw [ha, hb, inv_eq_self_of_sq_eq_one hx]
        calc
          x * h * x * (x * h) = x * h * (x * x) * h := by simp only [mul_assoc]
          _ = x * (h * h) := by rw [mul_self_of_sq_eq_one hx, mul_one, mul_assoc]
          _ = x := by rw [mul_self_of_sq_eq_one hh, mul_one]
      · right; right; left
        rw [ha, hb]
        exact leftConj_involution_xh_x hh hx
      · right; right; right
        rw [ha, hb]
        exact leftConj_involution_xh_xh hh hx
  · rintro (hy | hy | hy | hy)
    · exact ⟨1, x, Or.inl rfl, x, Or.inl rfl, by simp [hy]⟩
    · exact ⟨1, x, Or.inl rfl, x * h, Or.inr rfl, by simp [hy]⟩
    · refine ⟨⟨h, Subgroup.mem_zpowers h⟩, x * h, Or.inr rfl, x, Or.inl rfl, ?_⟩
      rw [BinaryMulAction.leftConj_act, hy]
      exact leftConj_involution_xh_x hh hx
    · refine ⟨⟨h, Subgroup.mem_zpowers h⟩, x * h, Or.inr rfl, x * h, Or.inr rfl, ?_⟩
      rw [BinaryMulAction.leftConj_act, hy]
      exact leftConj_involution_xh_xh hh hx

/-- Explicit description of stage `1` of the left-conjugation orbit of `theorem3MatX` under
`Subgroup.zpowers theorem3MatH`: `{theorem3MatX, theorem3MatX * theorem3MatH}`. -/
theorem theorem3_orbitStage_one :
    (BinaryMulAction.leftConj (Subgroup.zpowers theorem3MatH)).orbitStage theorem3MatX 1 =
      {theorem3MatX, theorem3MatX * theorem3MatH} :=
  orbitStage_leftConj_one_of_sq theorem3MatH_sq theorem3MatX_sq

/-- Explicit description of stage `2` of the left-conjugation orbit of `theorem3MatX` under
`Subgroup.zpowers theorem3MatH`. -/
theorem theorem3_orbitStage_two :
    (BinaryMulAction.leftConj (Subgroup.zpowers theorem3MatH)).orbitStage theorem3MatX 2 =
      {theorem3MatX, theorem3MatX * theorem3MatH,
        theorem3MatH * (theorem3MatX * theorem3MatH) ^ 2 * theorem3MatX,
        theorem3MatH * (theorem3MatX * theorem3MatH) ^ 3} :=
  orbitStage_leftConj_two_of_sq theorem3MatH_sq theorem3MatX_sq

/-- Concrete `GL (Fin 2) ℝ` instantiation of the infinitely generated orbit criterion at
`theorem3MatH` and `theorem3MatX`. -/
theorem theorem3_infinitelyGenerated_orbit :
    (BinaryMulAction.leftConj (Subgroup.zpowers theorem3MatH)).IsContinuous ∧
      (∀ (n : ℕ) {y : GL (Fin 2) ℝ},
        y ∈ (BinaryMulAction.leftConj (Subgroup.zpowers theorem3MatH)).orbitStage theorem3MatX n →
          y ≠ theorem3MatX →
          ∃! p : Fin 4 × ℕ, 1 ≤ p.2 ∧
            y = match p.1 with
              | 0 => (theorem3MatX * theorem3MatH) ^ p.2
              | 1 => (theorem3MatX * theorem3MatH) ^ p.2 * theorem3MatX
              | 2 => theorem3MatH * (theorem3MatX * theorem3MatH) ^ p.2
              | 3 => theorem3MatH * (theorem3MatX * theorem3MatH) ^ p.2 * theorem3MatX) ∧
      (∀ n : ℕ, 1 ≤ n →
        (BinaryMulAction.leftConj (Subgroup.zpowers theorem3MatH)).orbitStage theorem3MatX n ⊂
          (BinaryMulAction.leftConj (Subgroup.zpowers theorem3MatH)).orbitStage theorem3MatX
            (n + 1)) ∧
      ¬ (BinaryMulAction.leftConj (Subgroup.zpowers theorem3MatH)).IsFinitelyGeneratedOrbit
        theorem3MatX :=
  dihedral_infinitelyGenerated_orbit_criterion theorem3MatH_sq theorem3MatX_sq
    theorem3MatProd_pow_ne_one

/-- There exist a topological group `G`, a topological space `X`, and a continuous binary action
`α : BinaryMulAction G X` admitting a point `x : X` whose binary orbit is infinitely generated. -/
theorem exists_continuous_binaryAction_infinitelyGenerated_orbit :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : TopologicalSpace X) (α : BinaryMulAction G X) (x : X),
      α.IsContinuous ∧ ¬ α.IsFinitelyGeneratedOrbit x :=
  ⟨↥(Subgroup.zpowers theorem3MatH), GL (Fin 2) ℝ, inferInstance, inferInstance, inferInstance,
    inferInstance, BinaryMulAction.leftConj (Subgroup.zpowers theorem3MatH), theorem3MatX,
    theorem3_infinitelyGenerated_orbit.1, theorem3_infinitelyGenerated_orbit.2.2.2⟩

end InfinitelyGeneratedOrbits

end BinaryGSpace
