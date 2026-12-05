module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov,
   "Classification of Frobenius algebra structures on two-dimensional vector space over any base
   field", arXiv:2308.05246, https://arxiv.org/abs/2308.05246. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Papers.arxiv_2308_05246.CanonicalModels
public import Papers.arxiv_2308_05246.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Associativity Characterizations, Canonical Model Properties, and Disjointness

Characterization of associative and unital two-dimensional structure-constants algebras,
canonical model properties across all characteristics, parameter isomorphism criteria, and
pairwise non-isomorphism of the canonical families, proved under standard Lean axioms.

## Main declarations

- Associativity and unitality helpers: `isAssocStruct_iff_mul_basis`, `isAssocStruct_iff_eqs`,
  `isAssocStruct_congr`, `isAssocStruct_changeBasis_iff`, `isTwoSidedUnit_map_iff`,
  `isUnitalAlg_congr`, `hasLeftUnit_congr`, `isUnitalAlg_changeBasis_iff`,
  `isTwoSidedUnit_alg_iff`, `isCommutative_congr`.
- Canonical model properties (`IsAssocStruct`, `IsNonZeroMul`, `IsUnitalAlg`, `IsTwoSidedUnit`,
  `HasLeftUnit`) for `algA3_100` through `algA3_3_2a42`.
- Parameter equivalences (`algEquiv_algA3_half_a4_half_iff`, `algEquiv_algA3_3_2a42_iff`,
  `algEquiv_algA4_2_iff`, `algEquiv_algA11_2_iff`) and pairwise disjointness
  (`pairwise_disjoint_charNe2`, `pairwise_disjoint_char2`, `pairwise_disjoint_char3`).

## Source correspondence

- `main.tex` Section 2 (`Char0`, `Char2`, `Char3`).
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2308_05246

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

/-! ### Associativity and unitality characterization lemmas -/

section Associativity
variable {R : Type*} [CommRing R]

/-- `IsAssocStruct M` holds iff associativity holds on all eight basis triples of `M.Alg`. -/
theorem isAssocStruct_iff_mul_basis (M : StructMatrix R) :
    IsAssocStruct M ↔
      ((M.e₁ * M.e₁) * M.e₁ = M.e₁ * (M.e₁ * M.e₁) ∧ (M.e₁ * M.e₁) * M.e₂ = M.e₁ * (M.e₁ * M.e₂) ∧
       (M.e₁ * M.e₂) * M.e₁ = M.e₁ * (M.e₂ * M.e₁) ∧ (M.e₁ * M.e₂) * M.e₂ = M.e₁ * (M.e₂ * M.e₂) ∧
       (M.e₂ * M.e₁) * M.e₁ = M.e₂ * (M.e₁ * M.e₁) ∧ (M.e₂ * M.e₁) * M.e₂ = M.e₂ * (M.e₁ * M.e₂) ∧
       (M.e₂ * M.e₂) * M.e₁ = M.e₂ * (M.e₂ * M.e₁) ∧
       (M.e₂ * M.e₂) * M.e₂ = M.e₂ * (M.e₂ * M.e₂)) := by
  rw [isAssocStruct_iff]
  refine ⟨fun h ↦ ⟨h _ _ _, h _ _ _, h _ _ _, h _ _ _, h _ _ _, h _ _ _, h _ _ _, h _ _ _⟩,
    fun ⟨h111, h112, h121, h122, h211, h212, h221, h222⟩ x y z ↦ ?_⟩
  have hdec : ∀ u : M.Alg, u = u.fst • M.e₁ + u.snd • M.e₂ := fun u ↦ by ext <;> simp
  conv_lhs => rw [hdec x, hdec y, hdec z]
  conv_rhs => rw [hdec x, hdec y, hdec z]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
    h111, h112, h121, h122, h211, h212, h221, h222]

/-- Explicit polynomial equations on the eight structure constants characterizing
`IsAssocStruct`. -/
theorem isAssocStruct_iff_eqs (M : StructMatrix R) :
    IsAssocStruct M ↔
      (M.β₁ * M.α₃ = M.β₁ * M.α₂ ∧ M.β₁ * M.β₃ = M.β₁ * M.β₂ ∧
       M.α₁ * M.α₂ + M.β₁ * M.α₄ = M.α₂ * M.α₁ + M.β₂ * M.α₂ ∧
       M.α₁ * M.β₂ + M.β₁ * M.β₄ = M.α₂ * M.β₁ + M.β₂ * M.β₂ ∧
       M.α₂ * M.α₁ + M.β₂ * M.α₃ = M.α₃ * M.α₁ + M.β₃ * M.α₂ ∧
       M.α₂ * M.β₁ + M.β₂ * M.β₃ = M.α₃ * M.β₁ + M.β₃ * M.β₂ ∧
       M.α₂ * M.α₂ + M.β₂ * M.α₄ = M.α₄ * M.α₁ + M.β₄ * M.α₂ ∧
       M.α₂ * M.β₂ + M.β₂ * M.β₄ = M.α₄ * M.β₁ + M.β₄ * M.β₂ ∧
       M.α₃ * M.α₁ + M.β₃ * M.α₃ = M.α₁ * M.α₃ + M.β₁ * M.α₄ ∧
       M.α₃ * M.β₁ + M.β₃ * M.β₃ = M.α₁ * M.β₃ + M.β₁ * M.β₄ ∧
       M.α₃ * M.α₂ + M.β₃ * M.α₄ = M.α₂ * M.α₃ + M.β₂ * M.α₄ ∧
       M.α₃ * M.β₂ + M.β₃ * M.β₄ = M.α₂ * M.β₃ + M.β₂ * M.β₄ ∧
       M.α₄ * M.α₁ + M.β₄ * M.α₃ = M.α₃ * M.α₃ + M.β₃ * M.α₄ ∧
       M.α₄ * M.β₁ + M.β₄ * M.β₃ = M.α₃ * M.β₃ + M.β₃ * M.β₄ ∧
       M.α₄ * M.α₂ = M.α₄ * M.α₃ ∧ M.α₄ * M.β₂ = M.α₄ * M.β₃) := by
  rw [isAssocStruct_iff_mul_basis]
  simp only [Alg.ext_iff, mul_fst, mul_snd, e₁_fst, e₁_snd, e₂_fst, e₂_snd,
    mul_one, mul_zero, add_zero, zero_add]
  refine ⟨fun ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, ⟨a6, b6⟩, ⟨a7, b7⟩, ⟨a8, b8⟩⟩ ↦
      ⟨by linear_combination a1, by linear_combination b1, by linear_combination a2,
       by linear_combination b2, by linear_combination a3, by linear_combination b3,
       by linear_combination a4, by linear_combination b4, by linear_combination a5,
       by linear_combination b5, by linear_combination a6, by linear_combination b6,
       by linear_combination a7, by linear_combination b7, by linear_combination a8,
       by linear_combination b8⟩,
    fun ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ ↦
      ⟨⟨by linear_combination e1, by linear_combination e2⟩,
       ⟨by linear_combination e3, by linear_combination e4⟩,
       ⟨by linear_combination e5, by linear_combination e6⟩,
       ⟨by linear_combination e7, by linear_combination e8⟩,
       ⟨by linear_combination e9, by linear_combination e10⟩,
       ⟨by linear_combination e11, by linear_combination e12⟩,
       ⟨by linear_combination e13, by linear_combination e14⟩,
       ⟨by linear_combination e15, by linear_combination e16⟩⟩⟩
end Associativity

section AssociativityField
variable {F : Type*} [Field F]
/-- Associativity of `M.Alg` is preserved under non-unital algebra equivalence. -/
theorem isAssocStruct_congr {M N : StructMatrix F} (e : M.Alg ≃ₙₐ[F] N.Alg) :
    IsAssocStruct M ↔ IsAssocStruct N := by
  simp only [isAssocStruct_iff]
  refine ⟨fun h x y z ↦ e.symm.injective ?_, fun h x y z ↦ e.injective ?_⟩
  · have h' := h (e.symm x) (e.symm y) (e.symm z); simp_rw [← map_mul e.symm] at h'; exact h'
  · have h' := h (e x) (e y) (e z); simp_rw [← map_mul e] at h'; exact h'
/-- Associativity of `M.Alg` is invariant under `GL (Fin 2) F` change of basis. -/
theorem isAssocStruct_changeBasis_iff (M : StructMatrix F) (g : GL (Fin 2) F) :
    IsAssocStruct (M.changeBasis g) ↔ IsAssocStruct M :=
  (isAssocStruct_congr (M.changeBasisAlgEquiv g)).symm
end AssociativityField

section Unitality
/-- Mapping an element along a non-unital algebra equivalence preserves two-sided unitality. -/
theorem isTwoSidedUnit_map_iff {R A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [SMul R A] [SMul R B] (e : A ≃ₙₐ[R] B) (u : A) :
    IsTwoSidedUnit (e u) ↔ IsTwoSidedUnit u := by
  simp only [isTwoSidedUnit_iff]
  refine ⟨fun hu x ↦ ?_, fun hu y ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hu (e x); rw [← map_mul e] at h1 h2; exact ⟨e.injective h1, e.injective h2⟩
  · obtain ⟨h1, h2⟩ := hu (e.symm y)
    have h1' := congrArg e h1; have h2' := congrArg e h2
    rw [map_mul, e.apply_symm_apply] at h1' h2'; exact ⟨h1', h2'⟩
/-- Existence of a two-sided unit is invariant under `NonUnitalAlgEquiv`. -/
theorem isUnitalAlg_congr {R A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [SMul R A] [SMul R B] (e : A ≃ₙₐ[R] B) :
    IsUnitalAlg A ↔ IsUnitalAlg B := by
  simp only [isUnitalAlg_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨e u, (isTwoSidedUnit_map_iff e u).mpr hu⟩,
    fun ⟨v, hv⟩ ↦ ⟨e.symm v, (isTwoSidedUnit_map_iff e (e.symm v)).mp
      (by rwa [e.apply_symm_apply])⟩⟩
/-- Existence of a left unit is invariant under `NonUnitalAlgEquiv`. -/
theorem hasLeftUnit_congr {R A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [SMul R A] [SMul R B] (e : A ≃ₙₐ[R] B) :
    HasLeftUnit A ↔ HasLeftUnit B := by
  simp only [hasLeftUnit_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨e u, fun y ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ⟨e.symm v, fun x ↦ ?_⟩⟩
  · have h := congrArg e (hu (e.symm y)); rw [map_mul, e.apply_symm_apply] at h; exact h
  · have h := congrArg e.symm (hv (e x)); rw [map_mul, e.symm_apply_apply] at h; exact h
/-- Unitality of `M.Alg` is invariant under `changeBasis`. -/
theorem isUnitalAlg_changeBasis_iff {F : Type*} [Field F] (M : StructMatrix F)
    (g : GL (Fin 2) F) : IsUnitalAlg (M.changeBasis g).Alg ↔ IsUnitalAlg M.Alg :=
  (isUnitalAlg_congr (M.changeBasisAlgEquiv g)).symm
/-- An element `u : M.Alg` is a two-sided unit iff it acts as a unit on `M.e₁` and `M.e₂`. -/
theorem isTwoSidedUnit_alg_iff {R : Type*} [CommRing R] (M : StructMatrix R) (u : M.Alg) :
    IsTwoSidedUnit u ↔
      (u * M.e₁ = M.e₁ ∧ M.e₁ * u = M.e₁ ∧ u * M.e₂ = M.e₂ ∧ M.e₂ * u = M.e₂) := by
  rw [isTwoSidedUnit_iff]
  refine ⟨fun hu ↦ ⟨(hu M.e₁).1, (hu M.e₁).2, (hu M.e₂).1, (hu M.e₂).2⟩,
    fun ⟨h1l, h1r, h2l, h2r⟩ x ↦ ?_⟩
  have hx : x = x.fst • M.e₁ + x.snd • M.e₂ := by ext <;> simp
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  exact ⟨by rw [mul_add, mul_smul_comm, mul_smul_comm, h1l, h2l],
    by rw [add_mul, smul_mul_assoc, smul_mul_assoc, h1r, h2r]⟩

/-- Commutativity of `A` is invariant under `NonUnitalAlgEquiv`. -/
theorem isCommutative_congr {R A B : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [SMul R A] [SMul R B] (e : A ≃ₙₐ[R] B) :
    (∀ x y : A, x * y = y * x) ↔ (∀ x y : B, x * y = y * x) := by
  refine ⟨fun hc x y ↦ e.symm.injective ?_, fun hc x y ↦ e.injective ?_⟩
  · have h := hc (e.symm x) (e.symm y); simp_rw [← map_mul e.symm] at h; exact h
  · have h := hc (e x) (e y); simp_rw [← map_mul e] at h; exact h
end Unitality

/-! ### Canonical algebra model properties -/

section Properties
variable {F : Type*} [Field F]

theorem isAssocStruct_algA3_100 : IsAssocStruct (algA3_100 F) := by
  rw [isAssocStruct_iff_eqs]; simp [algA3_100_entries]
theorem isAssocStruct_algA3_101 : IsAssocStruct (algA3_101 F) := by
  rw [isAssocStruct_iff_eqs]; simp [algA3_101_entries]
theorem isAssocStruct_algA3_half00 : IsAssocStruct (algA3_half00 F) := by
  rw [isAssocStruct_iff_eqs]; simp [algA3_half00_entries]
theorem isAssocStruct_algA3_half_a4_half (α₄ : F) : IsAssocStruct (algA3_half_a4_half α₄) := by
  rw [isAssocStruct_iff_eqs]; simp [algA3_half_a4_half_entries, mul_comm]
theorem isAssocStruct_algA13 : IsAssocStruct (algA13 F) := by
  rw [isAssocStruct_iff_eqs]; simp [algA13_entries]
theorem isAssocStruct_algA4_2 (β₁ : F) : IsAssocStruct (algA4_2 β₁) := by
  rw [isAssocStruct_iff_eqs]; simp [algA4_2_entries, mul_comm]
theorem isAssocStruct_algA6_2 : IsAssocStruct (algA6_2 F) := by
  rw [isAssocStruct_iff_eqs]; simp [algA6_2_entries]
theorem isAssocStruct_algA11_2 (β₁ : F) : IsAssocStruct (algA11_2 β₁) := by
  rw [isAssocStruct_iff_eqs]; simp [algA11_2_entries, mul_comm]
theorem isAssocStruct_algA3_3_200 : IsAssocStruct (algA3_3_200 F) := by
  rw [isAssocStruct_iff_eqs]; simp [algA3_3_200_entries]
theorem isAssocStruct_algA3_3_2a42 (α₄ : F) : IsAssocStruct (algA3_3_2a42 α₄) := by
  rw [isAssocStruct_iff_eqs]; simp [algA3_3_2a42_entries, mul_comm]

theorem isNonZeroMul_algA3_100 : NonAssocAlgebra.IsNonZeroMul (algA3_100 F).Alg := by
  rw [isNonZeroMul_alg_iff]; simp [algA3_100_entries]
theorem isNonZeroMul_algA3_101 : NonAssocAlgebra.IsNonZeroMul (algA3_101 F).Alg := by
  rw [isNonZeroMul_alg_iff]; simp [algA3_101_entries]
theorem isNonZeroMul_algA3_half00 (h2 : (2 : F) ≠ 0) :
    NonAssocAlgebra.IsNonZeroMul (algA3_half00 F).Alg := by
  rw [isNonZeroMul_alg_iff]; simp [algA3_half00_entries, h2]
theorem isNonZeroMul_algA3_half_a4_half (h2 : (2 : F) ≠ 0) (α₄ : F) :
    NonAssocAlgebra.IsNonZeroMul (algA3_half_a4_half α₄).Alg := by
  rw [isNonZeroMul_alg_iff]; simp [algA3_half_a4_half_entries, h2]
theorem isNonZeroMul_algA13 : NonAssocAlgebra.IsNonZeroMul (algA13 F).Alg := by
  rw [isNonZeroMul_alg_iff]; simp [algA13_entries]
theorem isNonZeroMul_algA4_2 (β₁ : F) : NonAssocAlgebra.IsNonZeroMul (algA4_2 β₁).Alg := by
  rw [isNonZeroMul_alg_iff]; simp [algA4_2_entries]
theorem isNonZeroMul_algA6_2 : NonAssocAlgebra.IsNonZeroMul (algA6_2 F).Alg := by
  rw [isNonZeroMul_alg_iff]; simp [algA6_2_entries]
theorem isNonZeroMul_algA11_2 (β₁ : F) : NonAssocAlgebra.IsNonZeroMul (algA11_2 β₁).Alg := by
  rw [isNonZeroMul_alg_iff]; simp [algA11_2_entries]
theorem isNonZeroMul_algA3_3_200 (h3 : (3 : F) = 0) :
    NonAssocAlgebra.IsNonZeroMul (algA3_3_200 F).Alg := by
  rw [isNonZeroMul_alg_iff]; simp [algA3_3_200_entries, two_ne_zero_of_three_eq_zero h3]
theorem isNonZeroMul_algA3_3_2a42 (h3 : (3 : F) = 0) (α₄ : F) :
    NonAssocAlgebra.IsNonZeroMul (algA3_3_2a42 α₄).Alg := by
  rw [isNonZeroMul_alg_iff]; simp [algA3_3_2a42_entries, two_ne_zero_of_three_eq_zero h3]

theorem not_isUnitalAlg_algA3_100 : ¬ IsUnitalAlg (algA3_100 F).Alg := by
  rw [isUnitalAlg_iff]; rintro ⟨u, hu⟩; rw [isTwoSidedUnit_iff] at hu
  have h := congrArg Alg.snd (hu (algA3_100 F).e₂).1; simp [algA3_100_entries] at h
theorem not_isUnitalAlg_algA3_101 : ¬ IsUnitalAlg (algA3_101 F).Alg := by
  rw [isUnitalAlg_iff]; rintro ⟨u, hu⟩; rw [isTwoSidedUnit_iff] at hu
  have h := congrArg Alg.snd (hu (algA3_101 F).e₂).2; simp [algA3_101_entries] at h
theorem not_isUnitalAlg_algA3_half00 : ¬ IsUnitalAlg (algA3_half00 F).Alg := by
  rw [isUnitalAlg_iff]; rintro ⟨u, hu⟩; rw [isTwoSidedUnit_iff] at hu
  have h := congrArg Alg.snd (hu (algA3_half00 F).e₂).1; simp [algA3_half00_entries] at h
theorem not_isUnitalAlg_algA13 : ¬ IsUnitalAlg (algA13 F).Alg := by
  rw [isUnitalAlg_iff]; rintro ⟨u, hu⟩; rw [isTwoSidedUnit_iff] at hu
  have h := congrArg Alg.fst (hu (algA13 F).e₁).1; simp [algA13_entries] at h
theorem not_isUnitalAlg_algA6_2 : ¬ IsUnitalAlg (algA6_2 F).Alg := by
  rw [isUnitalAlg_iff]; rintro ⟨u, hu⟩; rw [isTwoSidedUnit_iff] at hu
  have h := congrArg Alg.snd (hu (algA6_2 F).e₂).1; simp [algA6_2_entries] at h
theorem not_isUnitalAlg_algA3_3_200 : ¬ IsUnitalAlg (algA3_3_200 F).Alg := by
  rw [isUnitalAlg_iff]; rintro ⟨u, hu⟩; rw [isTwoSidedUnit_iff] at hu
  have h := congrArg Alg.snd (hu (algA3_3_200 F).e₂).1; simp [algA3_3_200_entries] at h

theorem isTwoSidedUnit_algA3_half_a4_half (h2 : (2 : F) ≠ 0) (α₄ : F) :
    IsTwoSidedUnit ((algA3_half_a4_half α₄).mkVec 2 0) := by
  rw [isTwoSidedUnit_alg_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [algA3_half_a4_half_entries, inv_mul_cancel₀ h2]
theorem isUnitalAlg_algA3_half_a4_half (h2 : (2 : F) ≠ 0) (α₄ : F) :
    IsUnitalAlg (algA3_half_a4_half α₄).Alg := by
  rw [isUnitalAlg_iff]; exact ⟨_, isTwoSidedUnit_algA3_half_a4_half h2 α₄⟩
theorem isTwoSidedUnit_algA4_2 (β₁ : F) : IsTwoSidedUnit ((algA4_2 β₁).mkVec 0 1) := by
  rw [isTwoSidedUnit_alg_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [algA4_2_entries]
theorem isUnitalAlg_algA4_2 (β₁ : F) : IsUnitalAlg (algA4_2 β₁).Alg := by
  rw [isUnitalAlg_iff]; exact ⟨_, isTwoSidedUnit_algA4_2 β₁⟩
theorem isTwoSidedUnit_algA11_2 (β₁ : F) : IsTwoSidedUnit ((algA11_2 β₁).mkVec 0 1) := by
  rw [isTwoSidedUnit_alg_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [algA11_2_entries]
theorem isUnitalAlg_algA11_2 (β₁ : F) : IsUnitalAlg (algA11_2 β₁).Alg := by
  rw [isUnitalAlg_iff]; exact ⟨_, isTwoSidedUnit_algA11_2 β₁⟩
theorem isTwoSidedUnit_algA3_3_2a42 (h3 : (3 : F) = 0) (α₄ : F) :
    IsTwoSidedUnit ((algA3_3_2a42 α₄).mkVec 2 0) := by
  rw [algA3_3_2a42_eq_algA3_half_a4_half h3]
  exact isTwoSidedUnit_algA3_half_a4_half (two_ne_zero_of_three_eq_zero h3) α₄
theorem isUnitalAlg_algA3_3_2a42 (h3 : (3 : F) = 0) (α₄ : F) :
    IsUnitalAlg (algA3_3_2a42 α₄).Alg := by
  rw [isUnitalAlg_iff]; exact ⟨_, isTwoSidedUnit_algA3_3_2a42 h3 α₄⟩

theorem hasLeftUnit_algA3_101 : HasLeftUnit (algA3_101 F).Alg := by
  rw [hasLeftUnit_iff]; exact ⟨(algA3_101 F).e₁, fun x ↦ by ext <;> simp [algA3_101_entries]⟩
theorem not_hasLeftUnit_algA3_half00 : ¬ HasLeftUnit (algA3_half00 F).Alg := by
  rw [hasLeftUnit_iff]; rintro ⟨u, hu⟩
  have h := congrArg Alg.snd (hu (algA3_half00 F).e₂); simp [algA3_half00_entries] at h
theorem not_hasLeftUnit_algA6_2 : ¬ HasLeftUnit (algA6_2 F).Alg := by
  rw [hasLeftUnit_iff]; rintro ⟨u, hu⟩
  have h := congrArg Alg.snd (hu (algA6_2 F).e₂); simp [algA6_2_entries] at h
theorem not_hasLeftUnit_algA3_3_200 : ¬ HasLeftUnit (algA3_3_200 F).Alg := by
  rw [hasLeftUnit_iff]; rintro ⟨u, hu⟩
  have h := congrArg Alg.snd (hu (algA3_3_200 F).e₂); simp [algA3_3_200_entries] at h

end Properties

/-! ### Parameter equivalences and pairwise disjointness -/

section ClassificationProperties
variable {F : Type*} [Field F]

/-- Parameter equivalence for `algA3_half_a4_half` when `2 ≠ 0` in `F`. -/
theorem algEquiv_algA3_half_a4_half_iff (h2 : (2 : F) ≠ 0) (α₄ α'₄ : F) :
    Nonempty ((algA3_half_a4_half α₄).Alg ≃ₙₐ[F] (algA3_half_a4_half α'₄).Alg) ↔
      ∃ r : F, r ≠ 0 ∧ α'₄ = r ^ 2 * α₄ := by
  constructor
  · rintro ⟨e⟩
    have heu : e ((algA3_half_a4_half α₄).mkVec 2 0) = (algA3_half_a4_half α'₄).mkVec 2 0 :=
      eq_of_isTwoSidedUnit
        ((isTwoSidedUnit_map_iff e _).mpr (isTwoSidedUnit_algA3_half_a4_half h2 α₄))
        (isTwoSidedUnit_algA3_half_a4_half h2 α'₄)
    have he1 : e (algA3_half_a4_half α₄).e₁ = (algA3_half_a4_half α'₄).e₁ := by
      have hsc : (algA3_half_a4_half α₄).e₁ = (2 : F)⁻¹ • (algA3_half_a4_half α₄).mkVec 2 0 := by
        ext <;> simp [inv_mul_cancel₀ h2]
      rw [hsc, map_smul, heu]; ext <;> simp [inv_mul_cancel₀ h2]
    obtain ⟨b, d, hbd⟩ : ∃ b d : F,
        e (algA3_half_a4_half α₄).e₂ = (algA3_half_a4_half α'₄).mkVec b d :=
      ⟨_, _, by ext <;> rfl⟩
    have hd0 : d ≠ 0 := fun hd ↦ by
      have hv : e (algA3_half_a4_half α₄).e₂ = e (b • (algA3_half_a4_half α₄).e₁) := by
        rw [map_smul, he1, hbd]; ext <;> simp [hd]
      have h0 := congrArg Alg.snd (e.injective hv); simp at h0
    have hsq := congrArg e (algA3_half_a4_half α₄).e₂_mul_e₂
    have hsm : (algA3_half_a4_half α₄).mkVec (algA3_half_a4_half α₄).α₄
        (algA3_half_a4_half α₄).β₄ = α₄ • (algA3_half_a4_half α₄).e₁ := by
      ext <;> simp [algA3_half_a4_half_entries]
    rw [hsm, map_mul, map_smul, he1, hbd] at hsq
    have hfst := congrArg Alg.fst hsq; have hsnd := congrArg Alg.snd hsq
    simp only [mul_fst, mul_snd, smul_fst, smul_snd, e₁_fst, e₁_snd, mkVec_fst, mkVec_snd,
      algA3_half_a4_half_entries α'₄, mul_one, mul_zero] at hfst hsnd
    have hb0 : b = 0 := by
      have : (2⁻¹ * 2) * (b * d) = 0 := by linear_combination hsnd
      rw [inv_mul_cancel₀ h2, one_mul, mul_eq_zero] at this; exact this.resolve_right hd0
    rw [hb0] at hfst; refine ⟨d⁻¹, inv_ne_zero hd0, ?_⟩
    have hmul : α'₄ * d * d = α₄ := by linear_combination hfst
    calc α'₄ = (α'₄ * d * d) * (d⁻¹ * d⁻¹) := by field_simp [hd0]
      _ = d⁻¹ ^ 2 * α₄ := by rw [hmul]; ring
  · rintro ⟨r, hr, rfl⟩
    have hcb : (algA3_half_a4_half α₄).changeBasis (gl2Mk 1 0 0 r (by simp [hr])) =
        algA3_half_a4_half (r ^ 2 * α₄) := by
      ext <;>
        (simp only [changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃,
          changeBasis_gl2Mk_α₄, changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂,
          changeBasis_gl2Mk_β₃, changeBasis_gl2Mk_β₄, algA3_half_a4_half_entries]
         field_simp [hr]; ring)
    rw [← hcb]; exact ⟨(algA3_half_a4_half α₄).changeBasisAlgEquiv (gl2Mk 1 0 0 r (by simp [hr]))⟩

/-- Parameter equivalence for `algA3_3_2a42` when `3 = 0` in `F`. -/
theorem algEquiv_algA3_3_2a42_iff (h3 : (3 : F) = 0) (α₄ α'₄ : F) :
    Nonempty ((algA3_3_2a42 α₄).Alg ≃ₙₐ[F] (algA3_3_2a42 α'₄).Alg) ↔
      ∃ r : F, r ≠ 0 ∧ α'₄ = r ^ 2 * α₄ := by
  rw [algA3_3_2a42_eq_algA3_half_a4_half h3, algA3_3_2a42_eq_algA3_half_a4_half h3]
  exact algEquiv_algA3_half_a4_half_iff (two_ne_zero_of_three_eq_zero h3) α₄ α'₄

/-- Parameter equivalence for `algA4_2` when `2 = 0` in `F`. -/
theorem algEquiv_algA4_2_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) :
    Nonempty ((algA4_2 β₁).Alg ≃ₙₐ[F] (algA4_2 β'₁).Alg) ↔
      ∃ r : F, β'₁ = β₁ + r + r ^ 2 := by
  constructor
  · rintro ⟨e⟩
    have he2 : e (algA4_2 β₁).e₂ = (algA4_2 β'₁).e₂ :=
      eq_of_isTwoSidedUnit ((isTwoSidedUnit_map_iff e _).mpr (isTwoSidedUnit_algA4_2 β₁))
        (isTwoSidedUnit_algA4_2 β'₁)
    obtain ⟨p, r, hpr⟩ : ∃ p r : F, e (algA4_2 β₁).e₁ = (algA4_2 β'₁).mkVec p r :=
      ⟨_, _, by ext <;> rfl⟩
    have hp0 : p ≠ 0 := fun hp ↦ by
      have hv : e (algA4_2 β₁).e₁ = e (r • (algA4_2 β₁).e₂) := by
        rw [map_smul, he2, hpr]; ext <;> simp [hp]
      have h0 := congrArg Alg.fst (e.injective hv); simp at h0
    have hsq := congrArg e (algA4_2 β₁).e₁_mul_e₁
    have hsm : (algA4_2 β₁).mkVec (algA4_2 β₁).α₁ (algA4_2 β₁).β₁ =
        (algA4_2 β₁).e₁ + β₁ • (algA4_2 β₁).e₂ := by ext <;> simp [algA4_2_entries]
    rw [hsm, map_mul, map_add, map_smul, he2, hpr] at hsq
    have hfst := congrArg Alg.fst hsq; have hsnd := congrArg Alg.snd hsq
    simp only [mul_fst, mul_snd, add_fst, add_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd,
      e₂_fst, e₂_snd, algA4_2_entries β'₁, mul_one, mul_zero, add_zero] at hfst hsnd
    have hp1 : p = 1 :=
      mul_left_cancel₀ hp0 (by linear_combination hfst - (p * r) * h2 + mul_one p)
    rw [hp1] at hsnd; exact ⟨r, by linear_combination hsnd - r ^ 2 * h2⟩
  · rintro ⟨r, rfl⟩
    have hcb : (algA4_2 β₁).changeBasis (gl2Mk 1 0 r 1 (by simp)) =
        algA4_2 (β₁ + r + r ^ 2) := by
      ext
      · simp [changeBasis_gl2Mk_α₁, algA4_2_entries]; linear_combination r * h2
      · simp [changeBasis_gl2Mk_α₂, algA4_2_entries]
      · simp [changeBasis_gl2Mk_α₃, algA4_2_entries]
      · simp [changeBasis_gl2Mk_α₄, algA4_2_entries]
      · simp [changeBasis_gl2Mk_β₁, algA4_2_entries]; linear_combination -(r + r ^ 2) * h2
      · simp [changeBasis_gl2Mk_β₂, algA4_2_entries]
      · simp [changeBasis_gl2Mk_β₃, algA4_2_entries]
      · simp [changeBasis_gl2Mk_β₄, algA4_2_entries]
    rw [← hcb]; exact ⟨(algA4_2 β₁).changeBasisAlgEquiv (gl2Mk 1 0 r 1 (by simp))⟩

/-- Parameter equivalence for `algA11_2` when `2 = 0` in `F`. -/
theorem algEquiv_algA11_2_iff (h2 : (2 : F) = 0) (β₁ β'₁ : F) :
    Nonempty ((algA11_2 β₁).Alg ≃ₙₐ[F] (algA11_2 β'₁).Alg) ↔
      ∃ q r : F, q ≠ 0 ∧ β'₁ = q ^ 2 * β₁ + r ^ 2 := by
  constructor
  · rintro ⟨e⟩
    have he2 : e (algA11_2 β₁).e₂ = (algA11_2 β'₁).e₂ :=
      eq_of_isTwoSidedUnit ((isTwoSidedUnit_map_iff e _).mpr (isTwoSidedUnit_algA11_2 β₁))
        (isTwoSidedUnit_algA11_2 β'₁)
    obtain ⟨q, r, hqr⟩ : ∃ q r : F, e (algA11_2 β₁).e₁ = (algA11_2 β'₁).mkVec q r :=
      ⟨_, _, by ext <;> rfl⟩
    have hq0 : q ≠ 0 := fun hq ↦ by
      have hv : e (algA11_2 β₁).e₁ = e (r • (algA11_2 β₁).e₂) := by
        rw [map_smul, he2, hqr]; ext <;> simp [hq]
      have h0 := congrArg Alg.fst (e.injective hv); simp at h0
    have hsq := congrArg e (algA11_2 β₁).e₁_mul_e₁
    have hsm : (algA11_2 β₁).mkVec (algA11_2 β₁).α₁ (algA11_2 β₁).β₁ =
        β₁ • (algA11_2 β₁).e₂ := by ext <;> simp [algA11_2_entries]
    rw [hsm, map_mul, map_smul, he2, hqr] at hsq
    have hsnd := congrArg Alg.snd hsq
    simp only [mul_snd, smul_snd, mkVec_fst, mkVec_snd, e₂_snd, algA11_2_entries β'₁] at hsnd
    refine ⟨q⁻¹, q⁻¹ * r, inv_ne_zero hq0, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hq0); field_simp [hq0]
    linear_combination hsnd - r ^ 2 * h2
  · rintro ⟨q, r, hq, rfl⟩
    have hcb : (algA11_2 β₁).changeBasis (gl2Mk q 0 r 1 (by simp [hq])) =
        algA11_2 (q ^ 2 * β₁ + r ^ 2) := by
      ext
      · simp only [changeBasis_gl2Mk_α₁, algA11_2_entries]; field_simp [hq]
        linear_combination q * r * h2
      · simp only [changeBasis_gl2Mk_α₂, algA11_2_entries]; field_simp [hq]; ring
      · simp only [changeBasis_gl2Mk_α₃, algA11_2_entries]; field_simp [hq]; ring
      · simp [changeBasis_gl2Mk_α₄, algA11_2_entries]
      · simp only [changeBasis_gl2Mk_β₁, algA11_2_entries]; field_simp [hq]
        linear_combination -(q * r ^ 2) * h2
      · simp only [changeBasis_gl2Mk_β₂, algA11_2_entries]; field_simp [hq]; ring
      · simp only [changeBasis_gl2Mk_β₃, algA11_2_entries]; field_simp [hq]; ring
      · simp only [changeBasis_gl2Mk_β₄, algA11_2_entries]; field_simp [hq]; ring
    rw [← hcb]; exact ⟨(algA11_2 β₁).changeBasisAlgEquiv (gl2Mk q 0 r 1 (by simp [hq]))⟩

private theorem not_algEquiv_of_unital_ne {M N : StructMatrix F}
    (hM : IsUnitalAlg M.Alg) (hN : ¬ IsUnitalAlg N.Alg) : ¬ Nonempty (M.Alg ≃ₙₐ[F] N.Alg) :=
  fun ⟨e⟩ ↦ hN ((isUnitalAlg_congr e).mp hM)
private theorem not_algEquiv_of_unital_ne' {M N : StructMatrix F}
    (hM : ¬ IsUnitalAlg M.Alg) (hN : IsUnitalAlg N.Alg) : ¬ Nonempty (M.Alg ≃ₙₐ[F] N.Alg) :=
  fun ⟨e⟩ ↦ not_algEquiv_of_unital_ne hN hM ⟨e.symm⟩
private theorem not_algEquiv_of_comm_ne {M N : StructMatrix F}
    (hM : ∀ x y : M.Alg, x * y = y * x) (hN : ¬ ∀ x y : N.Alg, x * y = y * x) :
    ¬ Nonempty (M.Alg ≃ₙₐ[F] N.Alg) := fun ⟨e⟩ ↦ hN ((isCommutative_congr e).mp hM)
private theorem not_algEquiv_of_comm_ne' {M N : StructMatrix F}
    (hM : ¬ ∀ x y : M.Alg, x * y = y * x) (hN : ∀ x y : N.Alg, x * y = y * x) :
    ¬ Nonempty (M.Alg ≃ₙₐ[F] N.Alg) := fun ⟨e⟩ ↦ not_algEquiv_of_comm_ne hN hM ⟨e.symm⟩
private theorem not_algEquiv_of_leftUnit_ne {M N : StructMatrix F}
    (hM : HasLeftUnit M.Alg) (hN : ¬ HasLeftUnit N.Alg) : ¬ Nonempty (M.Alg ≃ₙₐ[F] N.Alg) :=
  fun ⟨e⟩ ↦ hN ((hasLeftUnit_congr e).mp hM)
private theorem not_algEquiv_of_traces_ne {M N : StructMatrix F}
    (hM : ¬ (M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0 ∧ M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0))
    (hN : N.leftTrace₁ = 0 ∧ N.leftTrace₂ = 0 ∧ N.rightTrace₁ = 0 ∧ N.rightTrace₂ = 0) :
    ¬ Nonempty (M.Alg ≃ₙₐ[F] N.Alg) := fun ⟨e⟩ ↦ hM ((traces_eq_zero_congr e).mpr hN)

/-- Pairwise non-isomorphism among the five canonical families in `Char ≠ 2`. -/
theorem pairwise_disjoint_charNe2 (h2 : (2 : F) ≠ 0) (α₄ : F) :
    ¬ Nonempty ((algA3_100 F).Alg ≃ₙₐ[F] (algA3_101 F).Alg) ∧
    ¬ Nonempty ((algA3_100 F).Alg ≃ₙₐ[F] (algA3_half00 F).Alg) ∧
    ¬ Nonempty ((algA3_100 F).Alg ≃ₙₐ[F] (algA3_half_a4_half α₄).Alg) ∧
    ¬ Nonempty ((algA3_100 F).Alg ≃ₙₐ[F] (algA13 F).Alg) ∧
    ¬ Nonempty ((algA3_101 F).Alg ≃ₙₐ[F] (algA3_half00 F).Alg) ∧
    ¬ Nonempty ((algA3_101 F).Alg ≃ₙₐ[F] (algA3_half_a4_half α₄).Alg) ∧
    ¬ Nonempty ((algA3_101 F).Alg ≃ₙₐ[F] (algA13 F).Alg) ∧
    ¬ Nonempty ((algA3_half00 F).Alg ≃ₙₐ[F] (algA3_half_a4_half α₄).Alg) ∧
    ¬ Nonempty ((algA3_half00 F).Alg ≃ₙₐ[F] (algA13 F).Alg) ∧
    ¬ Nonempty ((algA3_half_a4_half α₄).Alg ≃ₙₐ[F] (algA13 F).Alg) := by
  have hc100 : ∀ x y : (algA3_100 F).Alg, x * y = y * x :=
    (isCommutative_alg_iff _).mpr (by simp [algA3_100_entries])
  have hc13 : ∀ x y : (algA13 F).Alg, x * y = y * x :=
    (isCommutative_alg_iff _).mpr (by simp [algA13_entries])
  have hnc101 : ¬ ∀ x y : (algA3_101 F).Alg, x * y = y * x := by
    rw [isCommutative_alg_iff]; simp [algA3_101_entries]
  have hnchalf : ¬ ∀ x y : (algA3_half00 F).Alg, x * y = y * x := by
    rw [isCommutative_alg_iff]; simp only [algA3_half00_entries]
    exact fun ⟨_, h⟩ ↦ inv_ne_zero h2 h.symm
  have hu := isUnitalAlg_algA3_half_a4_half h2 α₄
  have htr13 : (algA13 F).leftTrace₁ = 0 ∧ (algA13 F).leftTrace₂ = 0 ∧
      (algA13 F).rightTrace₁ = 0 ∧ (algA13 F).rightTrace₂ = 0 := by
    simp [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, algA13_entries]
  refine ⟨not_algEquiv_of_comm_ne hc100 hnc101, not_algEquiv_of_comm_ne hc100 hnchalf,
    not_algEquiv_of_unital_ne' not_isUnitalAlg_algA3_100 hu,
    not_algEquiv_of_traces_ne (by simp [leftTrace₁_def, algA3_100_entries]) htr13,
    not_algEquiv_of_leftUnit_ne hasLeftUnit_algA3_101 not_hasLeftUnit_algA3_half00,
    not_algEquiv_of_unital_ne' not_isUnitalAlg_algA3_101 hu,
    not_algEquiv_of_comm_ne' hnc101 hc13,
    not_algEquiv_of_unital_ne' not_isUnitalAlg_algA3_half00 hu,
    not_algEquiv_of_comm_ne' hnchalf hc13, not_algEquiv_of_unital_ne hu not_isUnitalAlg_algA13⟩

/-- Pairwise non-isomorphism among the six canonical families in `Char = 2`. -/
theorem pairwise_disjoint_char2 (h2 : (2 : F) = 0) (β₁ β'₁ : F) :
    ¬ Nonempty ((algA3_2_100 F).Alg ≃ₙₐ[F] (algA3_2_101 F).Alg) ∧
    ¬ Nonempty ((algA3_2_100 F).Alg ≃ₙₐ[F] (algA4_2 β₁).Alg) ∧
    ¬ Nonempty ((algA3_2_100 F).Alg ≃ₙₐ[F] (algA6_2 F).Alg) ∧
    ¬ Nonempty ((algA3_2_100 F).Alg ≃ₙₐ[F] (algA11_2 β'₁).Alg) ∧
    ¬ Nonempty ((algA3_2_100 F).Alg ≃ₙₐ[F] (algA12_2 F).Alg) ∧
    ¬ Nonempty ((algA3_2_101 F).Alg ≃ₙₐ[F] (algA4_2 β₁).Alg) ∧
    ¬ Nonempty ((algA3_2_101 F).Alg ≃ₙₐ[F] (algA6_2 F).Alg) ∧
    ¬ Nonempty ((algA3_2_101 F).Alg ≃ₙₐ[F] (algA11_2 β'₁).Alg) ∧
    ¬ Nonempty ((algA3_2_101 F).Alg ≃ₙₐ[F] (algA12_2 F).Alg) ∧
    ¬ Nonempty ((algA4_2 β₁).Alg ≃ₙₐ[F] (algA6_2 F).Alg) ∧
    ¬ Nonempty ((algA4_2 β₁).Alg ≃ₙₐ[F] (algA11_2 β'₁).Alg) ∧
    ¬ Nonempty ((algA4_2 β₁).Alg ≃ₙₐ[F] (algA12_2 F).Alg) ∧
    ¬ Nonempty ((algA6_2 F).Alg ≃ₙₐ[F] (algA11_2 β'₁).Alg) ∧
    ¬ Nonempty ((algA6_2 F).Alg ≃ₙₐ[F] (algA12_2 F).Alg) ∧
    ¬ Nonempty ((algA11_2 β'₁).Alg ≃ₙₐ[F] (algA12_2 F).Alg) := by
  have hc100 : ∀ x y : (algA3_2_100 F).Alg, x * y = y * x :=
    (isCommutative_alg_iff _).mpr (by simp [algA3_100_entries])
  have hc12 : ∀ x y : (algA12_2 F).Alg, x * y = y * x :=
    (isCommutative_alg_iff _).mpr (by simp [algA13_entries])
  have hnc101 : ¬ ∀ x y : (algA3_2_101 F).Alg, x * y = y * x := by
    rw [isCommutative_alg_iff]; simp [algA3_101_entries]
  have hnc6 : ¬ ∀ x y : (algA6_2 F).Alg, x * y = y * x := by
    rw [isCommutative_alg_iff]; simp [algA6_2_entries]
  have hu4 := isUnitalAlg_algA4_2 (F := F) β₁; have hu11 := isUnitalAlg_algA11_2 (F := F) β'₁
  have htr11 : (algA11_2 β'₁).leftTrace₁ = 0 ∧ (algA11_2 β'₁).leftTrace₂ = 0 ∧
      (algA11_2 β'₁).rightTrace₁ = 0 ∧ (algA11_2 β'₁).rightTrace₂ = 0 := by
    simp only [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, algA11_2_entries]
    exact ⟨by norm_num, by linear_combination h2, by norm_num, by linear_combination h2⟩
  have htr13 : (algA12_2 F).leftTrace₁ = 0 ∧ (algA12_2 F).leftTrace₂ = 0 ∧
      (algA12_2 F).rightTrace₁ = 0 ∧ (algA12_2 F).rightTrace₂ = 0 := by
    simp [leftTrace₁_def, leftTrace₂_def, rightTrace₁_def, rightTrace₂_def, algA13_entries]
  refine ⟨not_algEquiv_of_comm_ne hc100 hnc101,
    not_algEquiv_of_unital_ne' not_isUnitalAlg_algA3_100 hu4,
    not_algEquiv_of_comm_ne hc100 hnc6, not_algEquiv_of_unital_ne' not_isUnitalAlg_algA3_100 hu11,
    not_algEquiv_of_traces_ne (by simp [leftTrace₁_def, algA3_100_entries]) htr13,
    not_algEquiv_of_unital_ne' not_isUnitalAlg_algA3_101 hu4,
    not_algEquiv_of_leftUnit_ne hasLeftUnit_algA3_101 not_hasLeftUnit_algA6_2,
    not_algEquiv_of_unital_ne' not_isUnitalAlg_algA3_101 hu11,
    not_algEquiv_of_comm_ne' hnc101 hc12, not_algEquiv_of_unital_ne hu4 not_isUnitalAlg_algA6_2,
    not_algEquiv_of_traces_ne (by simp [leftTrace₁_def, algA4_2_entries]) htr11,
    not_algEquiv_of_unital_ne hu4 not_isUnitalAlg_algA13,
    not_algEquiv_of_unital_ne' not_isUnitalAlg_algA6_2 hu11, not_algEquiv_of_comm_ne' hnc6 hc12,
    not_algEquiv_of_unital_ne hu11 not_isUnitalAlg_algA13⟩

/-- Pairwise non-isomorphism among the five canonical families in `Char = 3`. -/
theorem pairwise_disjoint_char3 (h3 : (3 : F) = 0) (α₄ : F) :
    ¬ Nonempty ((algA3_3_100 F).Alg ≃ₙₐ[F] (algA3_3_101 F).Alg) ∧
    ¬ Nonempty ((algA3_3_100 F).Alg ≃ₙₐ[F] (algA3_3_200 F).Alg) ∧
    ¬ Nonempty ((algA3_3_100 F).Alg ≃ₙₐ[F] (algA3_3_2a42 α₄).Alg) ∧
    ¬ Nonempty ((algA3_3_100 F).Alg ≃ₙₐ[F] (algA13_3 F).Alg) ∧
    ¬ Nonempty ((algA3_3_101 F).Alg ≃ₙₐ[F] (algA3_3_200 F).Alg) ∧
    ¬ Nonempty ((algA3_3_101 F).Alg ≃ₙₐ[F] (algA3_3_2a42 α₄).Alg) ∧
    ¬ Nonempty ((algA3_3_101 F).Alg ≃ₙₐ[F] (algA13_3 F).Alg) ∧
    ¬ Nonempty ((algA3_3_200 F).Alg ≃ₙₐ[F] (algA3_3_2a42 α₄).Alg) ∧
    ¬ Nonempty ((algA3_3_200 F).Alg ≃ₙₐ[F] (algA13_3 F).Alg) ∧
    ¬ Nonempty ((algA3_3_2a42 α₄).Alg ≃ₙₐ[F] (algA13_3 F).Alg) := by
  rw [algA3_3_200_eq_algA3_half00 h3, algA3_3_2a42_eq_algA3_half_a4_half h3]
  exact pairwise_disjoint_charNe2 (two_ne_zero_of_three_eq_zero h3) α₄

end ClassificationProperties

end Papers.arxiv_2308_05246
