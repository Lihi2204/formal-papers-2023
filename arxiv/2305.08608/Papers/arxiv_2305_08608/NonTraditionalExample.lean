module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Jiawei He, Zhiman Wu, "Schur
   rings over infinite dihedral group", arXiv:2305.08608, https://arxiv.org/abs/2305.08608, DOI:
   https://doi.org/10.1080/00927872.2024.2302085. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.SchurRing.Traditional
public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2305_08608.InfiniteDihedral

/-!
# A Nontraditional Schur Ring Over the Infinite Dihedral Group

This module formalizes Theorem 1.3 of Chen--He--Wu (`arXiv:2305.08608`), constructing an explicit
nontraditional Schur ring over the infinite dihedral group `DihedralGroup 0` in which the rotation
subgroup `rotSubgroup = ⟨z⟩` is not an `A`-subgroup, together with rational non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2305_08608.nonTraditionalPartition`: the partition of `DihedralGroup 0` into
  `{z^i, z^{-i}, z^i s, z^{-i} s}` for odd `i` and `{z^i, z^{-i}}`, `{z^i s, z^{-i} s}` for even
  `i`.
* `Papers.arxiv_2305_08608.nonTraditionalSchurRing`: the Schur ring
  `SchurRing F (DihedralGroup 0)` over any field `F` with basic sets `nonTraditionalPartition`.
* `Papers.arxiv_2305_08608.nonTraditionalSchurRing_basicSets`,
  `Papers.arxiv_2305_08608.nonTraditionalSchurRing_toSubmodule`: basic-set and submodule-span
  identifications for `nonTraditionalSchurRing F`.
* `Papers.arxiv_2305_08608.not_isASubgroup_rotSubgroup_nonTraditional`: `rotSubgroup` is not an
  `A`-subgroup of `nonTraditionalSchurRing F`.
* `Papers.arxiv_2305_08608.not_isTraditional_nonTraditional`: over any field `F`,
  `nonTraditionalSchurRing F` is not traditional.
* `Papers.arxiv_2305_08608.nonTraditionalSchurRing_rat_witness`,
  `Papers.arxiv_2305_08608.discreteSchurRing_rat_witness`: intended-domain non-vacuity
  witnesses over `ℚ`.

## Source correspondence

* `main.tex` (`arXiv:2305.08608`):
  - Section 1 (`Introduction`), Theorem `\label{2305b}` (lines 288–300).
  - Section 3 (`Proof of the main Results`), Proof of Theorem `\label{2305b}` (lines 719–776).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08608

open Algebra Algebra.SchurRing MonoidAlgebra DihedralGroup

/-! ### 1. Partition Definition -/

section Definitions

/-- The Chen--He--Wu partition of `DihedralGroup 0` producing a nontraditional Schur ring. -/
def nonTraditionalPartition : Set (Finset (DihedralGroup 0)) :=
  {D | ∃ i : ℤ, Odd i ∧
      D = {rotGen ^ i, rotGen ^ (-i), rotGen ^ i * reflGen, rotGen ^ (-i) * reflGen}} ∪
    {D | ∃ i : ℤ, Even i ∧
      (D = {rotGen ^ i, rotGen ^ (-i)} ∨
        D = {rotGen ^ i * reflGen, rotGen ^ (-i) * reflGen})}

/-- Defining equation for `nonTraditionalPartition`. -/
theorem nonTraditionalPartition_def :
    nonTraditionalPartition =
      {D | ∃ i : ℤ, Odd i ∧
          D = {rotGen ^ i, rotGen ^ (-i), rotGen ^ i * reflGen, rotGen ^ (-i) * reflGen}} ∪
        {D | ∃ i : ℤ, Even i ∧
          (D = {rotGen ^ i, rotGen ^ (-i)} ∨
            D = {rotGen ^ i * reflGen, rotGen ^ (-i) * reflGen})} := by
  rfl

/-- Membership characterization for `nonTraditionalPartition`. -/
@[simp]
theorem mem_nonTraditionalPartition_iff {D : Finset (DihedralGroup 0)} :
    D ∈ nonTraditionalPartition ↔
      (∃ i : ℤ, Odd i ∧
        D = {rotGen ^ i, rotGen ^ (-i), rotGen ^ i * reflGen, rotGen ^ (-i) * reflGen}) ∨
      (∃ i : ℤ, Even i ∧
        (D = {rotGen ^ i, rotGen ^ (-i)} ∨
          D = {rotGen ^ i * reflGen, rotGen ^ (-i) * reflGen})) := by
  rfl

end Definitions

/-! ### 2. Partition Verification and Multiplication Closure -/

section SchurPartition

private def oddBlock (i : ℤ) : Finset (DihedralGroup 0) :=
  {rotGen ^ i, rotGen ^ (-i), rotGen ^ i * reflGen, rotGen ^ (-i) * reflGen}

private def evenRotBlock (i : ℤ) : Finset (DihedralGroup 0) :=
  {rotGen ^ i, rotGen ^ (-i)}

private def evenReflBlock (i : ℤ) : Finset (DihedralGroup 0) :=
  {rotGen ^ i * reflGen, rotGen ^ (-i) * reflGen}

private lemma oddBlock_neg (i : ℤ) : oddBlock (-i) = oddBlock i := by
  ext g
  simp only [oddBlock, neg_neg, Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma evenRotBlock_neg (i : ℤ) : evenRotBlock (-i) = evenRotBlock i := by
  ext g
  simp only [evenRotBlock, neg_neg, Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma evenReflBlock_neg (i : ℤ) : evenReflBlock (-i) = evenReflBlock i := by
  ext g
  simp only [evenReflBlock, neg_neg, Finset.mem_insert, Finset.mem_singleton]
  tauto

private def ntBlock : DihedralGroup 0 → Finset (DihedralGroup 0)
  | r k =>
      let i : ℤ := ZMod.cast k
      if Odd i then oddBlock i else evenRotBlock i
  | sr k =>
      let i : ℤ := ZMod.cast (-k)
      if Odd i then oddBlock i else evenReflBlock i

private lemma ntBlock_rotGen_zpow (i : ℤ) :
    ntBlock (rotGen ^ i) = if Odd i then oddBlock i else evenRotBlock i := by
  rw [rotGen_zpow_eq_r]
  dsimp only [ntBlock]
  simp

private lemma ntBlock_refl (i : ℤ) :
    ntBlock (rotGen ^ i * reflGen) = if Odd i then oddBlock i else evenReflBlock i := by
  rw [rotGen_zpow_mul_reflGen]
  dsimp only [ntBlock]
  simp

private lemma eq_ntBlock_of_mem {D : Finset (DihedralGroup 0)} {g : DihedralGroup 0}
    (hD : D ∈ nonTraditionalPartition) (hg : g ∈ D) : D = ntBlock g := by
  have odd_neg_of : ∀ {i : ℤ}, Odd i → Odd (-i) := fun ⟨k, hk⟩ ↦ ⟨-k - 1, by omega⟩
  have even_neg_of : ∀ {i : ℤ}, Even i → Even (-i) := fun ⟨k, hk⟩ ↦ ⟨-k, by omega⟩
  rw [mem_nonTraditionalPartition_iff] at hD
  rcases hD with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · rw [ntBlock_rotGen_zpow, ite_eq_left_iff.mpr fun h ↦ absurd hi h]; rfl
    · rw [ntBlock_rotGen_zpow, ite_eq_left_iff.mpr fun h ↦ absurd (odd_neg_of hi) h, oddBlock_neg]
      rfl
    · rw [ntBlock_refl, ite_eq_left_iff.mpr fun h ↦ absurd hi h]; rfl
    · rw [ntBlock_refl, ite_eq_left_iff.mpr fun h ↦ absurd (odd_neg_of hi) h, oddBlock_neg]; rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · rw [ntBlock_rotGen_zpow,
        ite_eq_right_iff.mpr fun h ↦ absurd hi (Int.not_even_iff_odd.mpr h)]
      rfl
    · rw [ntBlock_rotGen_zpow,
        ite_eq_right_iff.mpr fun h ↦ absurd (even_neg_of hi) (Int.not_even_iff_odd.mpr h),
        evenRotBlock_neg]
      rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · rw [ntBlock_refl,
        ite_eq_right_iff.mpr fun h ↦ absurd hi (Int.not_even_iff_odd.mpr h)]
      rfl
    · rw [ntBlock_refl,
        ite_eq_right_iff.mpr fun h ↦ absurd (even_neg_of hi) (Int.not_even_iff_odd.mpr h),
        evenReflBlock_neg]
      rfl

private lemma nonempty_of_mem_nonTraditionalPartition {D : Finset (DihedralGroup 0)}
    (hD : D ∈ nonTraditionalPartition) : D.Nonempty := by
  rw [mem_nonTraditionalPartition_iff] at hD
  rcases hD with ⟨i, _, rfl⟩ | ⟨i, _, rfl | rfl⟩
  · exact ⟨rotGen ^ i, by simp⟩
  · exact ⟨rotGen ^ i, by simp⟩
  · exact ⟨rotGen ^ i * reflGen, by simp⟩

private lemma pairwiseDisjoint_nonTraditionalPartition :
    nonTraditionalPartition.PairwiseDisjoint (fun D ↦ (D : Set (DihedralGroup 0))) := by
  intro D₁ hD₁ D₂ hD₂ hne
  exact Set.disjoint_left.mpr fun g hg₁ hg₂ ↦
    hne ((eq_ntBlock_of_mem hD₁ hg₁).trans (eq_ntBlock_of_mem hD₂ hg₂).symm)

private lemma exists_mem_nonTraditionalPartition (g : DihedralGroup 0) :
    ∃ D ∈ nonTraditionalPartition, g ∈ D := by
  rcases eq_rotGen_zpow_or_refl g with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases Int.even_or_odd i with hi | hi
    · exact ⟨evenRotBlock i, mem_nonTraditionalPartition_iff.mpr (Or.inr ⟨i, hi, Or.inl rfl⟩),
        by simp [evenRotBlock]⟩
    · exact ⟨oddBlock i, mem_nonTraditionalPartition_iff.mpr (Or.inl ⟨i, hi, rfl⟩),
        by simp [oddBlock]⟩
  · rcases Int.even_or_odd i with hi | hi
    · exact ⟨evenReflBlock i, mem_nonTraditionalPartition_iff.mpr (Or.inr ⟨i, hi, Or.inr rfl⟩),
        by simp [evenReflBlock]⟩
    · exact ⟨oddBlock i, mem_nonTraditionalPartition_iff.mpr (Or.inl ⟨i, hi, rfl⟩),
        by simp [oddBlock]⟩

private lemma dual_eq_self_of_mem_nonTraditionalPartition {D : Finset (DihedralGroup 0)}
    (hD : D ∈ nonTraditionalPartition) : dual D = D := by
  rw [mem_nonTraditionalPartition_iff] at hD
  ext g
  rw [mem_dual]
  rcases hD with ⟨i, _, rfl⟩ | ⟨i, _, rfl | rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩ <;> rintro (h | h | h | h)
    · exact Or.inr (Or.inl (by rw [← inv_inv g, h, ← zpow_neg]))
    · exact Or.inl (by rw [← inv_inv g, h, ← zpow_neg, neg_neg])
    · exact Or.inr (Or.inr (Or.inl (by rw [← inv_inv g, h, refl_inv])))
    · exact Or.inr (Or.inr (Or.inr (by rw [← inv_inv g, h, refl_inv])))
    · exact Or.inr (Or.inl (by rw [h, ← zpow_neg]))
    · exact Or.inl (by rw [h, ← zpow_neg, neg_neg])
    · exact Or.inr (Or.inr (Or.inl (by rw [h, refl_inv])))
    · exact Or.inr (Or.inr (Or.inr (by rw [h, refl_inv])))
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩ <;> rintro (h | h)
    · exact Or.inr (by rw [← inv_inv g, h, ← zpow_neg])
    · exact Or.inl (by rw [← inv_inv g, h, ← zpow_neg, neg_neg])
    · exact Or.inr (by rw [h, ← zpow_neg])
    · exact Or.inl (by rw [h, ← zpow_neg, neg_neg])
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩ <;> rintro (h | h)
    · exact Or.inl (by rw [← inv_inv g, h, refl_inv])
    · exact Or.inr (by rw [← inv_inv g, h, refl_inv])
    · exact Or.inl (by rw [h, refl_inv])
    · exact Or.inr (by rw [h, refl_inv])

private noncomputable def rotPair (i : ℤ) : MonoidAlgebra ℤ (DihedralGroup 0) :=
  single (rotGen ^ i) (1 : ℤ) + single (rotGen ^ (-i)) (1 : ℤ)

private noncomputable def reflUnit : MonoidAlgebra ℤ (DihedralGroup 0) :=
  (1 : MonoidAlgebra ℤ (DihedralGroup 0)) + single reflGen (1 : ℤ)

private lemma single_reflGen_mul_self :
    single reflGen (1 : ℤ) * single reflGen (1 : ℤ) = 1 := by
  rw [single_mul_single, reflGen_mul_self, mul_one, ← MonoidAlgebra.one_def]

private lemma reflUnit_mul_single_reflGen :
    reflUnit * single reflGen (1 : ℤ) = reflUnit := by
  rw [reflUnit, add_mul, one_mul, single_reflGen_mul_self, add_comm]

private lemma single_reflGen_mul_reflUnit :
    single reflGen (1 : ℤ) * reflUnit = reflUnit := by
  rw [reflUnit, mul_add, mul_one, single_reflGen_mul_self, add_comm]

private lemma reflUnit_mul_reflUnit :
    reflUnit * reflUnit = (2 : ℤ) • reflUnit := by
  rw [reflUnit, add_mul, one_mul, mul_add, mul_one, single_reflGen_mul_self, two_zsmul]
  abel

private lemma commute_rotPair_single_reflGen (i : ℤ) :
    rotPair i * single reflGen (1 : ℤ) = single reflGen (1 : ℤ) * rotPair i := by
  rw [rotPair, add_mul, mul_add]
  simp only [single_mul_single, mul_one, reflGen_mul_rotGen_zpow, neg_neg]
  rw [add_comm]

private lemma commute_rotPair_reflUnit (i : ℤ) :
    rotPair i * reflUnit = reflUnit * rotPair i := by
  rw [reflUnit, mul_add, add_mul, mul_one, one_mul, commute_rotPair_single_reflGen]

private lemma rotPair_mul_rotPair (i j : ℤ) :
    rotPair i * rotPair j = rotPair (i + j) + rotPair (i - j) := by
  rw [rotPair, rotPair, add_mul, mul_add, mul_add]
  simp only [single_mul_single, mul_one, ← zpow_add]
  rw [rotPair, rotPair]
  have h1 : -i + j = -(i - j) := by ring
  have h2 : i + -j = i - j := by ring
  have h3 : -i + -j = -(i + j) := by ring
  rw [h1, h2, h3]
  abel

private lemma simpleQuantity_oddBlock {i : ℤ} (hi : Odd i) :
    simpleQuantity ℤ (oddBlock i) = rotPair i * reflUnit := by
  have hne_i : i ≠ -i := by rcases hi with ⟨k, rfl⟩; omega
  have h1 : rotGen ^ i ∉ ({rotGen ^ (-i), rotGen ^ i * reflGen,
      rotGen ^ (-i) * reflGen} : Finset (DihedralGroup 0)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, rotGen_zpow_eq_rotGen_zpow_iff]
    rintro (h | h | h)
    · exact hne_i h
    · exact rotGen_zpow_ne_refl i i h
    · exact rotGen_zpow_ne_refl i (-i) h
  have h2 : rotGen ^ (-i) ∉ ({rotGen ^ i * reflGen,
      rotGen ^ (-i) * reflGen} : Finset (DihedralGroup 0)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact rotGen_zpow_ne_refl (-i) i h
    · exact rotGen_zpow_ne_refl (-i) (-i) h
  have h3 : rotGen ^ i * reflGen ≠ rotGen ^ (-i) * reflGen := fun h ↦
    hne_i (refl_inj.mp h)
  rw [oddBlock, simpleQuantity_def, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert (Finset.notMem_singleton.mpr h3), Finset.sum_singleton, rotPair, reflUnit,
    add_mul, mul_add, mul_add, mul_one, mul_one, single_mul_single, single_mul_single, mul_one]
  abel

private lemma simpleQuantity_evenRotBlock_of_ne_zero {i : ℤ} (hi : i ≠ 0) :
    simpleQuantity ℤ (evenRotBlock i) = rotPair i := by
  have hne : rotGen ^ i ≠ rotGen ^ (-i) := fun h ↦ by
    rw [rotGen_zpow_eq_rotGen_zpow_iff] at h; omega
  rw [evenRotBlock, simpleQuantity_def, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
    Finset.sum_singleton, rotPair]

private lemma simpleQuantity_evenRotBlock_zero :
    simpleQuantity ℤ (evenRotBlock 0) = 1 := by
  have h : evenRotBlock 0 = {1} := by simp [evenRotBlock]
  rw [h, simpleQuantity_one]

private lemma simpleQuantity_evenReflBlock_of_ne_zero {i : ℤ} (hi : i ≠ 0) :
    simpleQuantity ℤ (evenReflBlock i) = rotPair i * single reflGen (1 : ℤ) := by
  have hne : rotGen ^ i * reflGen ≠ rotGen ^ (-i) * reflGen := fun h ↦ by
    rw [refl_inj] at h; omega
  rw [evenReflBlock, simpleQuantity_def, Finset.sum_insert (Finset.notMem_singleton.mpr hne),
    Finset.sum_singleton, rotPair, add_mul, single_mul_single, single_mul_single, mul_one]

private lemma simpleQuantity_evenReflBlock_zero :
    simpleQuantity ℤ (evenReflBlock 0) = single reflGen (1 : ℤ) := by
  have h : evenReflBlock 0 = {reflGen} := by simp [evenReflBlock]
  rw [h, simpleQuantity_singleton]

private lemma simpleQuantity_mem_span_int {D : Finset (DihedralGroup 0)}
    (hD : D ∈ nonTraditionalPartition) :
    simpleQuantity ℤ D ∈ Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) :=
  Submodule.subset_span ⟨D, hD, rfl⟩

private lemma odd_mul_mem_nonTraditional {i : ℤ} (hi : Odd i) :
    rotPair i * reflUnit ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  rw [← simpleQuantity_oddBlock hi]
  exact simpleQuantity_mem_span_int (mem_nonTraditionalPartition_iff.mpr (Or.inl ⟨i, hi, rfl⟩))

private lemma evenRot_mem_nonTraditional {i : ℤ} (hi : Even i) :
    rotPair i ∈ Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : (1 : MonoidAlgebra ℤ (DihedralGroup 0)) ∈
        Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
      rw [← simpleQuantity_evenRotBlock_zero]
      exact simpleQuantity_mem_span_int
        (mem_nonTraditionalPartition_iff.mpr (Or.inr ⟨0, hi, Or.inl rfl⟩))
    have h2 : rotPair 0 = (2 : ℤ) • (1 : MonoidAlgebra ℤ (DihedralGroup 0)) := by
      rw [rotPair, neg_zero, zpow_zero, ← MonoidAlgebra.one_def, two_zsmul]
    rw [h2]
    exact Submodule.smul_mem _ _ h1
  · rw [← simpleQuantity_evenRotBlock_of_ne_zero hi0]
    exact simpleQuantity_mem_span_int
      (mem_nonTraditionalPartition_iff.mpr (Or.inr ⟨i, hi, Or.inl rfl⟩))

private lemma evenRefl_mem_nonTraditional {i : ℤ} (hi : Even i) :
    rotPair i * single reflGen (1 : ℤ) ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : single reflGen (1 : ℤ) ∈
        Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
      rw [← simpleQuantity_evenReflBlock_zero]
      exact simpleQuantity_mem_span_int
        (mem_nonTraditionalPartition_iff.mpr (Or.inr ⟨0, hi, Or.inr rfl⟩))
    have h2 : rotPair 0 * single reflGen (1 : ℤ) = (2 : ℤ) • single reflGen (1 : ℤ) := by
      rw [rotPair, neg_zero, zpow_zero, ← MonoidAlgebra.one_def, add_mul, one_mul, two_zsmul]
    rw [h2]
    exact Submodule.smul_mem _ _ h1
  · rw [← simpleQuantity_evenReflBlock_of_ne_zero hi0]
    exact simpleQuantity_mem_span_int
      (mem_nonTraditionalPartition_iff.mpr (Or.inr ⟨i, hi, Or.inr rfl⟩))

private lemma even_add_of_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) : Even (a + b) := by
  rcases ha with ⟨k, rfl⟩; rcases hb with ⟨m, rfl⟩; exact ⟨k + m + 1, by ring⟩

private lemma even_sub_of_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) : Even (a - b) := by
  rcases ha with ⟨k, rfl⟩; rcases hb with ⟨m, rfl⟩; exact ⟨k - m, by ring⟩

private lemma odd_add_of_odd_even {a b : ℤ} (ha : Odd a) (hb : Even b) : Odd (a + b) := by
  rcases ha with ⟨k, rfl⟩; rcases hb with ⟨m, rfl⟩; exact ⟨k + m, by ring⟩

private lemma odd_sub_of_odd_even {a b : ℤ} (ha : Odd a) (hb : Even b) : Odd (a - b) := by
  rcases ha with ⟨k, rfl⟩; rcases hb with ⟨m, rfl⟩; exact ⟨k - m, by ring⟩

private lemma odd_add_of_even_odd {a b : ℤ} (ha : Even a) (hb : Odd b) : Odd (a + b) := by
  rw [add_comm]; exact odd_add_of_odd_even hb ha

private lemma odd_sub_of_even_odd {a b : ℤ} (ha : Even a) (hb : Odd b) : Odd (a - b) := by
  rcases ha with ⟨k, rfl⟩; rcases hb with ⟨m, rfl⟩; exact ⟨k - m - 1, by ring⟩

private lemma even_add_of_even {a b : ℤ} (ha : Even a) (hb : Even b) : Even (a + b) := by
  rcases ha with ⟨k, rfl⟩; rcases hb with ⟨m, rfl⟩; exact ⟨k + m, by ring⟩

private lemma even_sub_of_even {a b : ℤ} (ha : Even a) (hb : Even b) : Even (a - b) := by
  rcases ha with ⟨k, rfl⟩; rcases hb with ⟨m, rfl⟩; exact ⟨k - m, by ring⟩

private lemma mul_evenRot_evenRot_mem {i j : ℤ} (hi : Even i) (hj : Even j) :
    rotPair i * rotPair j ∈ Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  rw [rotPair_mul_rotPair]
  exact Submodule.add_mem _ (evenRot_mem_nonTraditional (even_add_of_even hi hj))
    (evenRot_mem_nonTraditional (even_sub_of_even hi hj))

private lemma mul_evenRot_evenRefl_mem {i j : ℤ} (hi : Even i) (hj : Even j) :
    rotPair i * (rotPair j * single reflGen (1 : ℤ)) ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  rw [← mul_assoc, rotPair_mul_rotPair, add_mul]
  exact Submodule.add_mem _ (evenRefl_mem_nonTraditional (even_add_of_even hi hj))
    (evenRefl_mem_nonTraditional (even_sub_of_even hi hj))

private lemma mul_evenRefl_evenRot_mem {i j : ℤ} (hi : Even i) (hj : Even j) :
    (rotPair i * single reflGen (1 : ℤ)) * rotPair j ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  rw [mul_assoc, ← commute_rotPair_single_reflGen j]
  exact mul_evenRot_evenRefl_mem hi hj

private lemma mul_evenRefl_evenRefl_mem {i j : ℤ} (hi : Even i) (hj : Even j) :
    (rotPair i * single reflGen (1 : ℤ)) * (rotPair j * single reflGen (1 : ℤ)) ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  rw [mul_assoc (rotPair i), ← mul_assoc (single reflGen 1), ← commute_rotPair_single_reflGen j,
    mul_assoc (rotPair j), single_reflGen_mul_self, mul_one]
  exact mul_evenRot_evenRot_mem hi hj

private lemma mul_odd_odd_mem {i j : ℤ} (hi : Odd i) (hj : Odd j) :
    (rotPair i * reflUnit) * (rotPair j * reflUnit) ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  rw [mul_assoc (rotPair i), ← mul_assoc reflUnit, ← commute_rotPair_reflUnit j,
    mul_assoc (rotPair j), reflUnit_mul_reflUnit, ← mul_assoc, mul_smul_comm]
  refine Submodule.smul_mem _ (2 : ℤ) ?_
  rw [rotPair_mul_rotPair, reflUnit, mul_add, mul_one, add_mul]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (evenRot_mem_nonTraditional (even_add_of_odd hi hj))
      (evenRot_mem_nonTraditional (even_sub_of_odd hi hj)))
    (Submodule.add_mem _ (evenRefl_mem_nonTraditional (even_add_of_odd hi hj))
      (evenRefl_mem_nonTraditional (even_sub_of_odd hi hj)))

private lemma mul_odd_evenRot_mem {i j : ℤ} (hi : Odd i) (hj : Even j) :
    (rotPair i * reflUnit) * rotPair j ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  rw [mul_assoc, ← commute_rotPair_reflUnit j, ← mul_assoc, rotPair_mul_rotPair, add_mul]
  exact Submodule.add_mem _ (odd_mul_mem_nonTraditional (odd_add_of_odd_even hi hj))
    (odd_mul_mem_nonTraditional (odd_sub_of_odd_even hi hj))

private lemma mul_evenRot_odd_mem {i j : ℤ} (hi : Even i) (hj : Odd j) :
    rotPair i * (rotPair j * reflUnit) ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  rw [← mul_assoc, rotPair_mul_rotPair, add_mul]
  exact Submodule.add_mem _ (odd_mul_mem_nonTraditional (odd_add_of_even_odd hi hj))
    (odd_mul_mem_nonTraditional (odd_sub_of_even_odd hi hj))

private lemma mul_odd_evenRefl_mem {i j : ℤ} (hi : Odd i) (hj : Even j) :
    (rotPair i * reflUnit) * (rotPair j * single reflGen (1 : ℤ)) ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  rw [mul_assoc (rotPair i), ← mul_assoc reflUnit, ← commute_rotPair_reflUnit j,
    mul_assoc (rotPair j), reflUnit_mul_single_reflGen, commute_rotPair_reflUnit j, ← mul_assoc]
  exact mul_odd_evenRot_mem hi hj

private lemma mul_evenRefl_odd_mem {i j : ℤ} (hi : Even i) (hj : Odd j) :
    (rotPair i * single reflGen (1 : ℤ)) * (rotPair j * reflUnit) ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  rw [mul_assoc (rotPair i), ← mul_assoc (single reflGen 1), ← commute_rotPair_single_reflGen j,
    mul_assoc (rotPair j), single_reflGen_mul_reflUnit]
  exact mul_evenRot_odd_mem hi hj

private lemma single_reflGen_mul_simpleQuantity_mem {D : Finset (DihedralGroup 0)}
    (hD : D ∈ nonTraditionalPartition) :
    single reflGen (1 : ℤ) * simpleQuantity ℤ D ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  rw [mem_nonTraditionalPartition_iff] at hD
  rcases hD with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl | rfl⟩
  · change single reflGen 1 * simpleQuantity ℤ (oddBlock j) ∈ _
    rw [simpleQuantity_oddBlock hj, ← mul_assoc, ← commute_rotPair_single_reflGen j,
      mul_assoc, single_reflGen_mul_reflUnit]
    exact odd_mul_mem_nonTraditional hj
  · by_cases hj0 : j = 0
    · subst hj0
      change single reflGen 1 * simpleQuantity ℤ (evenRotBlock 0) ∈ _
      rw [simpleQuantity_evenRotBlock_zero, mul_one, ← simpleQuantity_evenReflBlock_zero]
      exact simpleQuantity_mem_span_int
        (mem_nonTraditionalPartition_iff.mpr (Or.inr ⟨0, hj, Or.inr rfl⟩))
    · change single reflGen 1 * simpleQuantity ℤ (evenRotBlock j) ∈ _
      rw [simpleQuantity_evenRotBlock_of_ne_zero hj0, ← commute_rotPair_single_reflGen j]
      exact evenRefl_mem_nonTraditional hj
  · by_cases hj0 : j = 0
    · subst hj0
      change single reflGen 1 * simpleQuantity ℤ (evenReflBlock 0) ∈ _
      rw [simpleQuantity_evenReflBlock_zero, single_reflGen_mul_self,
        ← simpleQuantity_evenRotBlock_zero]
      exact simpleQuantity_mem_span_int
        (mem_nonTraditionalPartition_iff.mpr (Or.inr ⟨0, hj, Or.inl rfl⟩))
    · change single reflGen 1 * simpleQuantity ℤ (evenReflBlock j) ∈ _
      rw [simpleQuantity_evenReflBlock_of_ne_zero hj0, ← mul_assoc,
        ← commute_rotPair_single_reflGen j, mul_assoc, single_reflGen_mul_self, mul_one]
      exact evenRot_mem_nonTraditional hj

private lemma simpleQuantity_mul_single_reflGen_mem {C : Finset (DihedralGroup 0)}
    (hC : C ∈ nonTraditionalPartition) :
    simpleQuantity ℤ C * single reflGen (1 : ℤ) ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  rw [mem_nonTraditionalPartition_iff] at hC
  rcases hC with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl⟩
  · change simpleQuantity ℤ (oddBlock i) * single reflGen 1 ∈ _
    rw [simpleQuantity_oddBlock hi, mul_assoc, reflUnit_mul_single_reflGen]
    exact odd_mul_mem_nonTraditional hi
  · by_cases hi0 : i = 0
    · subst hi0
      change simpleQuantity ℤ (evenRotBlock 0) * single reflGen 1 ∈ _
      rw [simpleQuantity_evenRotBlock_zero, one_mul, ← simpleQuantity_evenReflBlock_zero]
      exact simpleQuantity_mem_span_int
        (mem_nonTraditionalPartition_iff.mpr (Or.inr ⟨0, hi, Or.inr rfl⟩))
    · change simpleQuantity ℤ (evenRotBlock i) * single reflGen 1 ∈ _
      rw [simpleQuantity_evenRotBlock_of_ne_zero hi0]
      exact evenRefl_mem_nonTraditional hi
  · by_cases hi0 : i = 0
    · subst hi0
      change simpleQuantity ℤ (evenReflBlock 0) * single reflGen 1 ∈ _
      rw [simpleQuantity_evenReflBlock_zero, single_reflGen_mul_self,
        ← simpleQuantity_evenRotBlock_zero]
      exact simpleQuantity_mem_span_int
        (mem_nonTraditionalPartition_iff.mpr (Or.inr ⟨0, hi, Or.inl rfl⟩))
    · change simpleQuantity ℤ (evenReflBlock i) * single reflGen 1 ∈ _
      rw [simpleQuantity_evenReflBlock_of_ne_zero hi0, mul_assoc, single_reflGen_mul_self,
        mul_one]
      exact evenRot_mem_nonTraditional hi

private lemma mul_mem_span_int {C D : Finset (DihedralGroup 0)}
    (hC : C ∈ nonTraditionalPartition) (hD : D ∈ nonTraditionalPartition) :
    simpleQuantity ℤ C * simpleQuantity ℤ D ∈
      Submodule.span ℤ (simpleQuantity ℤ '' nonTraditionalPartition) := by
  have hC' := mem_nonTraditionalPartition_iff.mp hC
  have hD' := mem_nonTraditionalPartition_iff.mp hD
  rcases hC' with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl | rfl⟩
  · change simpleQuantity ℤ (oddBlock i) * simpleQuantity ℤ D ∈ _
    rcases hD' with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl | rfl⟩
    · change simpleQuantity ℤ (oddBlock i) * simpleQuantity ℤ (oddBlock j) ∈ _
      rw [simpleQuantity_oddBlock hi, simpleQuantity_oddBlock hj]
      exact mul_odd_odd_mem hi hj
    · by_cases hj0 : j = 0
      · subst hj0
        change simpleQuantity ℤ (oddBlock i) * simpleQuantity ℤ (evenRotBlock 0) ∈ _
        rw [simpleQuantity_evenRotBlock_zero, mul_one]
        exact simpleQuantity_mem_span_int hC
      · change simpleQuantity ℤ (oddBlock i) * simpleQuantity ℤ (evenRotBlock j) ∈ _
        rw [simpleQuantity_oddBlock hi, simpleQuantity_evenRotBlock_of_ne_zero hj0]
        exact mul_odd_evenRot_mem hi hj
    · by_cases hj0 : j = 0
      · subst hj0
        change simpleQuantity ℤ (oddBlock i) * simpleQuantity ℤ (evenReflBlock 0) ∈ _
        rw [simpleQuantity_evenReflBlock_zero]
        exact simpleQuantity_mul_single_reflGen_mem hC
      · change simpleQuantity ℤ (oddBlock i) * simpleQuantity ℤ (evenReflBlock j) ∈ _
        rw [simpleQuantity_oddBlock hi, simpleQuantity_evenReflBlock_of_ne_zero hj0]
        exact mul_odd_evenRefl_mem hi hj
  · by_cases hi0 : i = 0
    · subst hi0
      change simpleQuantity ℤ (evenRotBlock 0) * simpleQuantity ℤ D ∈ _
      rw [simpleQuantity_evenRotBlock_zero, one_mul]
      exact simpleQuantity_mem_span_int hD
    · change simpleQuantity ℤ (evenRotBlock i) * simpleQuantity ℤ D ∈ _
      rcases hD' with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl | rfl⟩
      · change simpleQuantity ℤ (evenRotBlock i) * simpleQuantity ℤ (oddBlock j) ∈ _
        rw [simpleQuantity_evenRotBlock_of_ne_zero hi0, simpleQuantity_oddBlock hj]
        exact mul_evenRot_odd_mem hi hj
      · by_cases hj0 : j = 0
        · subst hj0
          change simpleQuantity ℤ (evenRotBlock i) * simpleQuantity ℤ (evenRotBlock 0) ∈ _
          rw [simpleQuantity_evenRotBlock_zero, mul_one]
          exact simpleQuantity_mem_span_int hC
        · change simpleQuantity ℤ (evenRotBlock i) * simpleQuantity ℤ (evenRotBlock j) ∈ _
          rw [simpleQuantity_evenRotBlock_of_ne_zero hi0,
            simpleQuantity_evenRotBlock_of_ne_zero hj0]
          exact mul_evenRot_evenRot_mem hi hj
      · by_cases hj0 : j = 0
        · subst hj0
          change simpleQuantity ℤ (evenRotBlock i) * simpleQuantity ℤ (evenReflBlock 0) ∈ _
          rw [simpleQuantity_evenReflBlock_zero]
          exact simpleQuantity_mul_single_reflGen_mem hC
        · change simpleQuantity ℤ (evenRotBlock i) * simpleQuantity ℤ (evenReflBlock j) ∈ _
          rw [simpleQuantity_evenRotBlock_of_ne_zero hi0,
            simpleQuantity_evenReflBlock_of_ne_zero hj0]
          exact mul_evenRot_evenRefl_mem hi hj
  · by_cases hi0 : i = 0
    · subst hi0
      change simpleQuantity ℤ (evenReflBlock 0) * simpleQuantity ℤ D ∈ _
      rw [simpleQuantity_evenReflBlock_zero]
      exact single_reflGen_mul_simpleQuantity_mem hD
    · change simpleQuantity ℤ (evenReflBlock i) * simpleQuantity ℤ D ∈ _
      rcases hD' with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl | rfl⟩
      · change simpleQuantity ℤ (evenReflBlock i) * simpleQuantity ℤ (oddBlock j) ∈ _
        rw [simpleQuantity_evenReflBlock_of_ne_zero hi0, simpleQuantity_oddBlock hj]
        exact mul_evenRefl_odd_mem hi hj
      · by_cases hj0 : j = 0
        · subst hj0
          change simpleQuantity ℤ (evenReflBlock i) * simpleQuantity ℤ (evenRotBlock 0) ∈ _
          rw [simpleQuantity_evenRotBlock_zero, mul_one]
          exact simpleQuantity_mem_span_int hC
        · change simpleQuantity ℤ (evenReflBlock i) * simpleQuantity ℤ (evenRotBlock j) ∈ _
          rw [simpleQuantity_evenReflBlock_of_ne_zero hi0,
            simpleQuantity_evenRotBlock_of_ne_zero hj0]
          exact mul_evenRefl_evenRot_mem hi hj
      · by_cases hj0 : j = 0
        · subst hj0
          change simpleQuantity ℤ (evenReflBlock i) * simpleQuantity ℤ (evenReflBlock 0) ∈ _
          rw [simpleQuantity_evenReflBlock_zero]
          exact simpleQuantity_mul_single_reflGen_mem hC
        · change simpleQuantity ℤ (evenReflBlock i) * simpleQuantity ℤ (evenReflBlock j) ∈ _
          rw [simpleQuantity_evenReflBlock_of_ne_zero hi0,
            simpleQuantity_evenReflBlock_of_ne_zero hj0]
          exact mul_evenRefl_evenRefl_mem hi hj

/-- The Chen--He--Wu nontraditional Schur ring over `DihedralGroup 0` for any field `F`. -/
def nonTraditionalSchurRing (F : Type*) [Field F] : SchurRing F (DihedralGroup 0) where
  basicSets := nonTraditionalPartition
  nonempty_of_mem _ hD := nonempty_of_mem_nonTraditionalPartition hD
  pairwiseDisjoint := pairwiseDisjoint_nonTraditionalPartition
  exists_mem_basicSets := exists_mem_nonTraditionalPartition
  one_mem_basicSets := mem_nonTraditionalPartition_iff.mpr (Or.inr ⟨0, ⟨0, rfl⟩, Or.inl (by simp)⟩)
  dual_mem_basicSets D hD := by
    rw [dual_eq_self_of_mem_nonTraditionalPartition hD]
    exact hD
  mul_mem_span D₁ hD₁ D₂ hD₂ := by
    let φ : MonoidAlgebra ℤ (DihedralGroup 0) →+* MonoidAlgebra F (DihedralGroup 0) :=
      MonoidAlgebra.mapRingHom (DihedralGroup 0) (Int.castRingHom F)
    have hφ_sq : ∀ D : Finset (DihedralGroup 0), φ (simpleQuantity ℤ D) = simpleQuantity F D :=
      fun D ↦ by simp [φ, simpleQuantity_def, map_sum]
    rw [← hφ_sq D₁, ← hφ_sq D₂, ← map_mul]
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ by rw [map_zsmul]; exact zsmul_mem ha c)
      (mul_mem_span_int hD₁ hD₂)
    rintro _ ⟨D, hD, rfl⟩
    rw [hφ_sq]
    exact Submodule.subset_span ⟨D, hD, rfl⟩

/-- The basic sets of `nonTraditionalSchurRing F` equal `nonTraditionalPartition`. -/
@[simp]
theorem nonTraditionalSchurRing_basicSets (F : Type*) [Field F] :
    (nonTraditionalSchurRing F).basicSets = nonTraditionalPartition := by
  rfl

/-- The underlying submodule of `nonTraditionalSchurRing F` is the `F`-span of simple quantities
of `nonTraditionalPartition`. -/
theorem nonTraditionalSchurRing_toSubmodule (F : Type*) [Field F] :
    (nonTraditionalSchurRing F).toSubmodule =
      Submodule.span F (simpleQuantity F '' nonTraditionalPartition) := by
  rw [toSubmodule_def, nonTraditionalSchurRing_basicSets]

end SchurPartition

/-! ### 3. Theorem 1.3 and Rational Non-Vacuity Witnesses -/

section TheoremOneThree

/-- Over any field `F`, `rotSubgroup` is not an `A`-subgroup of `nonTraditionalSchurRing F`. -/
theorem not_isASubgroup_rotSubgroup_nonTraditional (F : Type*) [Field F] :
    ¬ (nonTraditionalSchurRing F).IsASubgroup rotSubgroup := by
  intro hsub
  let D : Finset (DihedralGroup 0) := oddBlock 1
  have hD_mem : D ∈ (nonTraditionalSchurRing F).basicSets := by
    rw [nonTraditionalSchurRing_basicSets, mem_nonTraditionalPartition_iff]
    exact Or.inl ⟨1, odd_one, rfl⟩
  have hD_sub : (D : Set (DihedralGroup 0)) ⊆ rotSubgroup :=
    (isASubgroup_iff_forall_mem_basicSets _ _).mp hsub D hD_mem
      ⟨rotGen ^ (1 : ℤ), by simp [D, oddBlock], rotGen_zpow_mem_rotSubgroup 1⟩
  have hrefl : rotGen ^ (1 : ℤ) * reflGen ∈ rotSubgroup :=
    hD_sub (by simp [D, oddBlock])
  exact refl_notMem_rotSubgroup 1 hrefl

/-- Over any field `F`, `nonTraditionalSchurRing F` is not a traditional Schur ring. -/
theorem not_isTraditional_nonTraditional {F : Type*} [Field F] :
    ¬ (nonTraditionalSchurRing F).IsTraditional := by
  intro htrad
  rw [isTraditional_def] at htrad
  rcases htrad with htriv | horb | htens | hwedge
  · exact (nonTraditionalSchurRing F).not_isTrivial_of_infinite htriv
  · rcases horb with ⟨K, _, hEq⟩
    have hD_mem : oddBlock 1 ∈ (orbit F K).basicSets := by
      rw [← hEq, nonTraditionalSchurRing_basicSets, mem_nonTraditionalPartition_iff]
      exact Or.inl ⟨1, odd_one, rfl⟩
    obtain ⟨g, hg⟩ := (mem_orbit_basicSets F K (oddBlock 1)).mp hD_mem
    obtain ⟨σ₁, _, hσ₁⟩ := (hg (rotGen ^ (1 : ℤ))).mp (by simp [oddBlock])
    obtain ⟨σ₂, _, hσ₂⟩ := (hg (rotGen ^ (1 : ℤ) * reflGen)).mp (by simp [oddBlock])
    have hη : (σ₂ * σ₁⁻¹) (rotGen ^ (1 : ℤ)) = rotGen ^ (1 : ℤ) * reflGen := by
      conv_lhs => rw [← hσ₁]
      rw [MulAut.mul_apply]
      change σ₂ (σ₁.symm (σ₁ g)) = _
      rw [σ₁.symm_apply_apply, hσ₂]
    exact mulAut_rotGen_zpow_ne_refl one_ne_zero 1 (σ₂ * σ₁⁻¹) hη
  · rcases htens with ⟨H, K, _, _, e, hHne, hKne, he, _⟩
    have hComm : ∀ h ∈ H, ∀ k ∈ K, Commute h k := fun h hh k hk ↦ by
      have happ : e (⟨h, hh⟩, (1 : K)) * e ((1 : H), ⟨k, hk⟩) =
          e ((1 : H), ⟨k, hk⟩) * e (⟨h, hh⟩, (1 : K)) := by
        rw [← map_mul, ← map_mul]
        congr 1
        exact Prod.ext (by simp) (by simp)
      rw [he, he] at happ
      simp only [Subgroup.coe_one, mul_one, one_mul] at happ
      exact happ
    have hSup : H ⊔ K = ⊤ := by
      rw [_root_.eq_top_iff]
      intro g _
      obtain ⟨⟨h, k⟩, hgk⟩ := e.surjective g
      rw [← hgk, he h k]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h.2) (Subgroup.mem_sup_right k.2)
    rcases eq_bot_or_eq_bot_of_sup_eq_top_of_commute hSup hComm with rfl | rfl
    · exact hHne rfl
    · exact hKne rfl
  · rcases hwedge with ⟨K, H, hW⟩
    have : Finite K := (nonTraditionalSchurRing F).finite_of_isWedgeDecomposition hW
    have : K.Normal := hW.2.2.2.1
    exact hW.1 (eq_bot_of_normal_of_finite K)

/-- Intended-domain witness over `ℚ`: `rotSubgroup` is not an `A`-subgroup of
`nonTraditionalSchurRing ℚ` and `nonTraditionalSchurRing ℚ` is not traditional. -/
theorem nonTraditionalSchurRing_rat_witness :
    ¬ (nonTraditionalSchurRing ℚ).IsASubgroup rotSubgroup ∧
      ¬ (nonTraditionalSchurRing ℚ).IsTraditional :=
  ⟨not_isASubgroup_rotSubgroup_nonTraditional ℚ, not_isTraditional_nonTraditional⟩

/-- Intended-domain witness over `ℚ`: `rotSubgroup` is an `A`-subgroup of the discrete Schur
ring `discrete ℚ (DihedralGroup 0)`, which is traditional. -/
theorem discreteSchurRing_rat_witness :
    (discrete ℚ (DihedralGroup 0)).IsASubgroup rotSubgroup ∧
      (discrete ℚ (DihedralGroup 0)).IsTraditional :=
  ⟨fun _ hg _ hx ↦ by
    rw [discrete_basicSet, Finset.mem_coe, Finset.mem_singleton] at hx
    exact hx ▸ hg,
    isTraditional_discrete ℚ (DihedralGroup 0)⟩

end TheoremOneThree

end Papers.arxiv_2305_08608

end
