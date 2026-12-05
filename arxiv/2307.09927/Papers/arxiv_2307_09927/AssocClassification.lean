module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. S. Rakhimov, "Complete classification of
   two-dimensional associative and diassociative algebras over any basic field",
   arXiv:2307.09927v1, https://arxiv.org/abs/2307.09927v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Papers.arxiv_2307_09927.Algebras2DChar0Reps
public import Papers.arxiv_2307_09927.Algebras2DChar2Reps
public import Papers.arxiv_2307_09927.Algebras2DChar3Reps
public import Papers.arxiv_2307_09927.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2307_09927.Algebras2DChar0
import Papers.arxiv_2307_09927.Algebras2DChar0Unique
import Papers.arxiv_2307_09927.Algebras2DChar2
import Papers.arxiv_2307_09927.Algebras2DChar2Unique
import Papers.arxiv_2307_09927.Algebras2DChar3
import Papers.arxiv_2307_09927.Algebras2DChar3Unique

/-!
# Classification of Two-Dimensional Associative Algebras over Arbitrary Fields

This module formalizes Section 2 (`\ref{char0Asso}`, `\ref{char2Asso}`, and `\ref{char3Asso}`,
`main.tex`, lines 560–1071) unconditionally under standard Lean
axioms. Every non-trivial two-dimensional associative algebra over an arbitrary field `F` is
classified up to non-unital `F`-algebra isomorphism (`≃ₙₐ[F]`) according to the characteristic of
`F`:

- **Characteristic not 2, 3** (`\ref{char0Asso}`, lines 688–718): 5 disjoint families
  `As0_1`..`As0_5` (`As0Tag`), with orbit criterion `as0_5_equiv_iff`, rigidity of `As0_1`..`As0_4`,
  disjointness `as0_tag_unique`, matrix reduction `char0Asso_exists`, and coordinate-free
  classification `char0Asso_classification`.
- **Characteristic 2** (`\ref{char2Asso}`, lines 804–861): 6 disjoint families `As2_1`..`As2_6`
  (`As2Tag`), with orbit criteria `as2_2_equiv_iff` and `as2_4_equiv_iff`, rigidity of
  `As2_1, As2_3, As2_5, As2_6`, disjointness `as2_tag_unique`, matrix reduction `char2Asso_exists`,
  and coordinate-free classification `char2Asso_classification`.
- **Characteristic 3** (`\ref{char3Asso}`, lines 988–1018): 5 disjoint families `As3_1`..`As3_5`
  (`As3Tag`), with orbit criterion `as3_5_equiv_iff`, rigidity of `As3_1`..`As3_4`, disjointness
  `as3_tag_unique`, matrix reduction `char3Asso_exists`, and coordinate-free classification
  `char3Asso_classification`.
-/

public section

namespace Papers.arxiv_2307_09927

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

section SharedHelpers

private theorem structMatrix_ne_zero_of_exists_mul_ne_zero {F : Type*} [Field F]
    {V : Type*} [NonUnitalNonAssocRing V] [Module F V]
    {A : StructMatrix F} (e : V ≃ₙₐ[F] A.Alg) (hnt : ∃ x y : V, x * y ≠ 0) :
    A ≠ StructMatrix.zero F := by
  rw [← structMatrix_isNonZeroMul_iff_ne_zero]
  exact (NonAssocAlgebra.isNonZeroMul_congr e).mp ((NonAssocAlgebra.isNonZeroMul_iff V).mpr hnt)

private theorem isAssocMSC_of_nonUnitalRing_equiv {F : Type*} [Field F]
    {V : Type*} [NonUnitalRing V] [Module F V]
    {A : StructMatrix F} (e : V ≃ₙₐ[F] A.Alg) : IsAssocMSC A := by
  intro x y z
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  obtain ⟨c, rfl⟩ := e.surjective z
  simp only [← map_mul, mul_assoc]

private theorem structMatrix_ne_zero_of_α₁ {F : Type*} [Field F] {B : StructMatrix F}
    (h : B.α₁ ≠ 0) : B ≠ StructMatrix.zero F :=
  fun h0 ↦ h ((structMatrix_eq_zero_iff B).mp h0).1

private theorem structMatrix_ne_zero_of_α₂ {F : Type*} [Field F] {B : StructMatrix F}
    (h : B.α₂ ≠ 0) : B ≠ StructMatrix.zero F :=
  fun h0 ↦ h ((structMatrix_eq_zero_iff B).mp h0).2.1

private theorem structMatrix_ne_zero_of_β₁ {F : Type*} [Field F] {B : StructMatrix F}
    (h : B.β₁ ≠ 0) : B ≠ StructMatrix.zero F :=
  fun h0 ↦ h ((structMatrix_eq_zero_iff B).mp h0).2.2.2.2.1

private theorem classification_of_exists_changeBasis {F Tag : Type*} [Field F]
    {InFam : Tag → StructMatrix F → Prop} {V : Type*} [NonUnitalNonAssocRing V] [Module F V]
    {A B : StructMatrix F} {g : GL (Fin 2) F} {t : Tag}
    (eVA : V ≃ₙₐ[F] A.Alg) (hg : A.changeBasis g = B) (ht : InFam t B)
    (hunique : ∀ {t₁ t₂ : Tag} {B₁ B₂ : StructMatrix F} {g : GL (Fin 2) F},
      InFam t₁ B₁ → InFam t₂ B₂ → B₁.changeBasis g = B₂ → t₁ = t₂) :
    ∃! t : Tag, ∃ B : StructMatrix F, InFam t B ∧ Nonempty (V ≃ₙₐ[F] B.Alg) := by
  obtain ⟨eAB⟩ := (A.nonempty_algEquiv_iff_exists_changeBasis B).mpr ⟨g, hg⟩
  refine ⟨t, ⟨B, ht, ⟨eVA.trans eAB⟩⟩, ?_⟩
  rintro t' ⟨B', ht', ⟨eVB'⟩⟩
  obtain ⟨g', hg'⟩ :=
    (B.nonempty_algEquiv_iff_exists_changeBasis B').mp ⟨(eVA.trans eAB).symm.trans eVB'⟩
  exact (hunique ht ht' hg').symm

end SharedHelpers

section Char0Assoc

variable {F : Type*} [Field F]

private theorem one_sub_two_inv [NeZero (2 : F)] : (1 - (2⁻¹ : F)) = (2⁻¹ : F) := by
  have h2inv : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ (NeZero.ne (2 : F))
  linear_combination -h2inv

private theorem two_inv_ne_one [NeZero (2 : F)] : (2⁻¹ : F) ≠ 1 := fun h ↦ by
  have h2inv : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ (NeZero.ne (2 : F))
  exact one_ne_zero (by linear_combination h2inv - 2 * h : (1 : F) = 0)

/-- First associative normal form in characteristic not 2, 3: `[[0, 0, 0, 0], [1, 0, 0, 0]]`. -/
def As0_1 : StructMatrix F := A13_0

/-- Second associative normal form in characteristic not 2, 3: `[[1, 0, 0, 0], [0, 0, 0, 0]]`. -/
def As0_2 : StructMatrix F := A3_0 1 0 0

/-- Third associative normal form in characteristic not 2, 3: `[[1, 0, 0, 0], [0, 1, 0, 0]]`. -/
def As0_3 : StructMatrix F := A3_0 1 0 1

/-- Fourth associative normal form in characteristic not 2, 3:
`[[1/2, 0, 0, 0], [0, 0, 1/2, 0]]`. -/
def As0_4 : StructMatrix F := A3_0 (2⁻¹ : F) 0 0

/-- Fifth associative normal-form family in characteristic not 2, 3:
`[[1/2, 0, 0, a₄], [0, 1/2, 1/2, 0]]`. -/
def As0_5 (a₄ : F) : StructMatrix F := A3_0 (2⁻¹ : F) a₄ (2⁻¹ : F)

theorem As0_1_def : (As0_1 : StructMatrix F) = A13_0 := by rfl
theorem As0_2_def : (As0_2 : StructMatrix F) = A3_0 1 0 0 := by rfl
theorem As0_3_def : (As0_3 : StructMatrix F) = A3_0 1 0 1 := by rfl
theorem As0_4_def : (As0_4 : StructMatrix F) = A3_0 (2⁻¹ : F) 0 0 := by rfl
theorem As0_5_def (a₄ : F) : (As0_5 a₄ : StructMatrix F) = A3_0 (2⁻¹ : F) a₄ (2⁻¹ : F) := by rfl

theorem As0_1_eq_structMatrix : (As0_1 : StructMatrix F) = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := by
  rw [As0_1_def, A13_0_def]

theorem As0_2_eq_structMatrix : (As0_2 : StructMatrix F) = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ := by
  rw [As0_2_def, A3_0_def, sub_self]

theorem As0_3_eq_structMatrix : (As0_3 : StructMatrix F) = ⟨1, 0, 0, 0, 0, 1, 0, 0⟩ := by
  rw [As0_3_def, A3_0_def, sub_self]

theorem As0_4_eq_structMatrix [NeZero (2 : F)] :
    (As0_4 : StructMatrix F) = ⟨(2⁻¹ : F), 0, 0, 0, 0, 0, (2⁻¹ : F), 0⟩ := by
  rw [As0_4_def, A3_0_def, one_sub_two_inv]

theorem As0_5_eq_structMatrix [NeZero (2 : F)] (a₄ : F) :
    (As0_5 a₄ : StructMatrix F) = ⟨(2⁻¹ : F), 0, 0, a₄, 0, (2⁻¹ : F), (2⁻¹ : F), 0⟩ := by
  rw [As0_5_def, A3_0_def, one_sub_two_inv]

/-- Family tags for the 5 associative normal-form classes in characteristic not 2, 3. -/
inductive As0Tag
  | as1 | as2 | as3 | as4 | as5
  deriving DecidableEq

/-- Membership of `B : StructMatrix F` in the `t`-th associative normal-form family over a field
of characteristic not 2, 3. -/
def InAs0Family (t : As0Tag) (B : StructMatrix F) : Prop :=
  match t with
  | .as1 => B = As0_1
  | .as2 => B = As0_2
  | .as3 => B = As0_3
  | .as4 => B = As0_4
  | .as5 => ∃ a₄, B = As0_5 a₄

@[simp] theorem inAs0Family_as1 (B : StructMatrix F) :
    InAs0Family .as1 B ↔ B = As0_1 := by rfl
@[simp] theorem inAs0Family_as2 (B : StructMatrix F) :
    InAs0Family .as2 B ↔ B = As0_2 := by rfl
@[simp] theorem inAs0Family_as3 (B : StructMatrix F) :
    InAs0Family .as3 B ↔ B = As0_3 := by rfl
@[simp] theorem inAs0Family_as4 (B : StructMatrix F) :
    InAs0Family .as4 B ↔ B = As0_4 := by rfl
@[simp] theorem inAs0Family_as5 (B : StructMatrix F) :
    InAs0Family .as5 B ↔ ∃ a₄, B = As0_5 a₄ := by rfl

/-- Predicate stating that `B : StructMatrix F` is one of the 5 associative normal forms in
characteristic not 2, 3. -/
def IsAs0NormalForm (B : StructMatrix F) : Prop :=
  B = As0_1 ∨ B = As0_2 ∨ B = As0_3 ∨ B = As0_4 ∨ ∃ a₄, B = As0_5 a₄

/-- Equivalence expressing `IsAs0NormalForm B` via `As0Tag`. -/
theorem isAs0NormalForm_iff (B : StructMatrix F) :
    IsAs0NormalForm B ↔ ∃ t : As0Tag, InAs0Family t B := by
  constructor
  · rintro (h | h | h | h | h)
    · exact ⟨.as1, h⟩
    · exact ⟨.as2, h⟩
    · exact ⟨.as3, h⟩
    · exact ⟨.as4, h⟩
    · exact ⟨.as5, h⟩
  · rintro ⟨t, ht⟩; cases t <;> simp_all [IsAs0NormalForm]

/-- Every representative in `InAs0Family t B` is associative when `2 ≠ 0` in `F`. -/
theorem isAssocMSC_inAs0Family [NeZero (2 : F)] {t : As0Tag} {B : StructMatrix F}
    (h : InAs0Family t B) : IsAssocMSC B := by
  cases t
  · rw [inAs0Family_as1] at h; rw [h, As0_1_def]; exact isAssocMSC_A13_0
  · rw [inAs0Family_as2] at h; rw [h, As0_2_def, isAssocMSC_A3_0_iff]; exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [inAs0Family_as3] at h; rw [h, As0_3_def, isAssocMSC_A3_0_iff]
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · rw [inAs0Family_as4] at h; rw [h, As0_4_def, isAssocMSC_A3_0_iff]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · rw [inAs0Family_as5] at h; rcases h with ⟨a₄, rfl⟩; rw [As0_5_def, isAssocMSC_A3_0_iff]
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Every representative in `InAs0Family t B` has non-trivial multiplication when `2 ≠ 0` in `F`. -/
theorem ne_zero_of_inAs0Family [NeZero (2 : F)] {t : As0Tag} {B : StructMatrix F}
    (h : InAs0Family t B) : B ≠ StructMatrix.zero F := by
  cases t
  · rw [inAs0Family_as1] at h; rw [h, As0_1_eq_structMatrix]
    exact structMatrix_ne_zero_of_β₁ one_ne_zero
  · rw [inAs0Family_as2] at h; rw [h, As0_2_eq_structMatrix]
    exact structMatrix_ne_zero_of_α₁ one_ne_zero
  · rw [inAs0Family_as3] at h; rw [h, As0_3_eq_structMatrix]
    exact structMatrix_ne_zero_of_α₁ one_ne_zero
  · rw [inAs0Family_as4] at h; rw [h, As0_4_eq_structMatrix]
    exact structMatrix_ne_zero_of_α₁ (inv_ne_zero (NeZero.ne (2 : F)))
  · rw [inAs0Family_as5] at h; rcases h with ⟨a₄, rfl⟩; rw [As0_5_eq_structMatrix]
    exact structMatrix_ne_zero_of_α₁ (inv_ne_zero (NeZero.ne (2 : F)))

/-- Intra-family isomorphism criterion for `As0_5`: `As0_5 a₄` and `As0_5 a₄'` are equivalent if
and only if `a₄' = a ^ 2 * a₄` for some `a ≠ 0`. -/
theorem as0_5_equiv_iff (a₄ a₄' : F) :
    (∃ g : GL (Fin 2) F, (As0_5 a₄).changeBasis g = As0_5 a₄') ↔
      ∃ a : F, a ≠ 0 ∧ a₄' = a ^ 2 * a₄ := by
  rw [As0_5_def, As0_5_def, char0_orbit_A3]; simp

/-- Each of the parameter-free classes `As0_1`, `As0_2`, `As0_3`, and `As0_4` is a rigid single
normal form. -/
theorem as0_eq_of_inAs0Family_ne_as5 {t : As0Tag} (ht : t ≠ .as5) {B₁ B₂ : StructMatrix F}
    (h₁ : InAs0Family t B₁) (h₂ : InAs0Family t B₂) : B₁ = B₂ := by
  cases t <;> first | exact h₁.trans h₂.symm | exact absurd rfl ht

/-- Specialization of `as0_5_equiv_iff` when `a₄` is a nonzero square in `F`. -/
theorem as0_5_equiv_one_of_isSquare {a₄ : F} (ha₄ : a₄ ≠ 0) (hsq : IsSquare a₄) :
    ∃ g : GL (Fin 2) F, (As0_5 a₄).changeBasis g = As0_5 1 := by
  rcases hsq with ⟨r, rfl⟩
  have hr : r ≠ 0 := fun hr0 ↦ ha₄ (by simp [hr0])
  rw [as0_5_equiv_iff]; refine ⟨r⁻¹, inv_ne_zero hr, ?_⟩
  have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr
  calc (1 : F) = (r⁻¹ * r) * (r⁻¹ * r) := by rw [hrr, mul_one]
    _ = r⁻¹ ^ 2 * (r * r) := by ring

private def as0ToChar0Tag : As0Tag → Char0Tag
  | .as1 => .a13 | .as2 => .a3 | .as3 => .a3 | .as4 => .a3 | .as5 => .a3

private theorem inChar0Family_of_inAs0Family {t : As0Tag} {B : StructMatrix F}
    (h : InAs0Family t B) : InChar0Family (as0ToChar0Tag t) B := by
  cases t <;> simp only [as0ToChar0Tag, inAs0Family_as1, inAs0Family_as2, inAs0Family_as3,
    inAs0Family_as4, inAs0Family_as5, inChar0Family_a13, inChar0Family_a3] at h ⊢
  · exact h.trans As0_1_def
  · exact ⟨1, 0, 0, h.trans As0_2_def⟩
  · exact ⟨1, 0, 1, h.trans As0_3_def⟩
  · exact ⟨2⁻¹, 0, 0, h.trans As0_4_def⟩
  · rcases h with ⟨a₄, rfl⟩; exact ⟨2⁻¹, a₄, 2⁻¹, As0_5_def a₄⟩

private def as0A1 : As0Tag → F
  | .as1 => 0 | .as2 => 1 | .as3 => 1 | .as4 => 2⁻¹ | .as5 => 2⁻¹

private def as0B2 : As0Tag → F
  | .as1 => 0 | .as2 => 0 | .as3 => 1 | .as4 => 0 | .as5 => 2⁻¹

private theorem exists_A3_0_of_inAs0Family {t : As0Tag} (ht : t ≠ .as1) {B : StructMatrix F}
    (h : InAs0Family t B) : ∃ a₄ : F, B = A3_0 (as0A1 (F := F) t) a₄ (as0B2 (F := F) t) := by
  cases t
  · exact absurd rfl ht
  · exact ⟨0, h.trans As0_2_def⟩
  · exact ⟨0, h.trans As0_3_def⟩
  · exact ⟨0, h.trans As0_4_def⟩
  · rcases h with ⟨a₄, rfl⟩; exact ⟨a₄, As0_5_def a₄⟩

/-- Pairwise disjointness of the 5 associative normal-form families in characteristic not 2, 3. -/
theorem as0_tag_unique [NeZero (2 : F)] [NeZero (3 : F)] {t₁ t₂ : As0Tag}
    {B₁ B₂ : StructMatrix F} {g : GL (Fin 2) F}
    (h₁ : InAs0Family t₁ B₁) (h₂ : InAs0Family t₂ B₂) (hg : B₁.changeBasis g = B₂) :
    t₁ = t₂ := by
  have hct := char0_tag_unique (inChar0Family_of_inAs0Family h₁)
    (inChar0Family_of_inAs0Family h₂) hg
  by_cases ht₁ : t₁ = .as1
  · subst ht₁; cases t₂ <;> first | rfl | exact absurd hct (by decide)
  · by_cases ht₂ : t₂ = .as1
    · subst ht₂; cases t₁ <;> first | rfl | exact absurd hct (by decide)
    · obtain ⟨a₄₁, rfl⟩ := exists_A3_0_of_inAs0Family ht₁ h₁
      obtain ⟨a₄₂, rfl⟩ := exists_A3_0_of_inAs0Family ht₂ h₂
      have horb := (char0_orbit_A3 (as0A1 (F := F) t₁) a₄₁ (as0B2 (F := F) t₁)
        (as0A1 (F := F) t₂) a₄₂ (as0B2 (F := F) t₂)).mp ⟨g, hg⟩
      have ha₁ : as0A1 (F := F) t₂ = as0A1 (F := F) t₁ := horb.1
      have hb₂ : as0B2 (F := F) t₂ = as0B2 (F := F) t₁ := horb.2.1
      have h2inv0 : (2⁻¹ : F) ≠ 0 := inv_ne_zero (NeZero.ne (2 : F))
      have h2inv1 : (2⁻¹ : F) ≠ 1 := two_inv_ne_one
      cases t₁ <;> cases t₂ <;> simp only [as0A1, as0B2] at ha₁ hb₂
      all_goals first
        | rfl | exact absurd rfl ht₁ | exact absurd rfl ht₂
        | exact absurd ha₁ h2inv1 | exact absurd ha₁.symm h2inv1
        | exact absurd hb₂ one_ne_zero | exact absurd hb₂ zero_ne_one
        | exact absurd hb₂ h2inv0 | exact absurd hb₂.symm h2inv0

/-- Every nonzero associative structure-constant matrix `A : StructMatrix F` over a field of
characteristic not 2, 3 is `GL (Fin 2) F`-equivalent to one of `As0_1`..`As0_5`. -/
theorem char0Asso_exists [NeZero (2 : F)] [NeZero (3 : F)] {A : StructMatrix F}
    (hA : A ≠ StructMatrix.zero F) (hAssoc : IsAssocMSC A) :
    ∃ B : StructMatrix F, IsAs0NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  obtain ⟨B, hBnf, g, hg⟩ := char0_exists_normalForm hA
  have hBAssoc : IsAssocMSC B := hg ▸ (isAssocMSC_changeBasis_iff g A).mpr hAssoc
  obtain ⟨t, ht⟩ := (isChar0NormalForm_iff B).mp hBnf
  cases t
  · rcases (inChar0Family_a1 B).mp ht with ⟨a₁, a₂, a₄, b₁, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A1_0 a₁ a₂ a₄ b₁)
  · rcases (inChar0Family_a2 B).mp ht with ⟨a₁, a₄, b₂, ha₄, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A2_0 a₁ a₄ b₂ ha₄)
  · rcases (inChar0Family_a3 B).mp ht with ⟨a₁, a₄, b₂, rfl⟩
    rcases (isAssocMSC_A3_0_iff a₁ a₄ b₂).mp hBAssoc with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨As0_2, (isAs0NormalForm_iff _).mpr ⟨.as2, rfl⟩, g, hg⟩
    · exact ⟨As0_3, (isAs0NormalForm_iff _).mpr ⟨.as3, rfl⟩, g, hg⟩
    · exact ⟨As0_4, (isAs0NormalForm_iff _).mpr ⟨.as4, rfl⟩, g, hg⟩
    · exact ⟨As0_5 a₄, (isAs0NormalForm_iff _).mpr ⟨.as5, ⟨a₄, rfl⟩⟩, g, hg⟩
  · rcases (inChar0Family_a4 B).mp ht with ⟨b₁, b₂, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A4_0 b₁ b₂)
  · rcases (inChar0Family_a5 B).mp ht with ⟨a₁, rfl⟩; exact absurd hBAssoc (not_isAssocMSC_A5_0 a₁)
  · rcases (inChar0Family_a6 B).mp ht with ⟨a₁, a₄, ha₄, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A6_0 a₁ a₄ ha₄)
  · rcases (inChar0Family_a7 B).mp ht with ⟨a₁, a₄, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A7_0 a₁ a₄)
  · rcases (inChar0Family_a8 B).mp ht with ⟨b₁, rfl⟩; exact absurd hBAssoc (not_isAssocMSC_A8_0 b₁)
  · rw [inChar0Family_a9] at ht; subst ht; exact absurd hBAssoc not_isAssocMSC_A9_0
  · rcases (inChar0Family_a10 B).mp ht with ⟨b₁, _, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A10_0 b₁)
  · rcases (inChar0Family_a11 B).mp ht with ⟨b₁, hc, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A11_0 b₁ ((a11_0Cond_iff b₁).mp hc).1)
  · rcases (inChar0Family_a12 B).mp ht with ⟨b₁, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A12_0 b₁)
  · rw [inChar0Family_a13] at ht; subst ht
    exact ⟨As0_1, (isAs0NormalForm_iff _).mpr ⟨.as1, rfl⟩, g, hg⟩

/-- Complete classification of non-trivial two-dimensional associative algebras over any field `F`
with `char F ≠ 2, 3`: every such algebra is isomorphic (`≃ₙₐ[F]`) to `B.Alg` for a unique family
tag `t : As0Tag` among `As0_1`..`As0_5`. -/
theorem char0Asso_classification [NeZero (2 : F)] [NeZero (3 : F)]
    (V : Type*) [NonUnitalRing V] [Module F V]
    [IsScalarTower F V V] [SMulCommClass F V V]
    (hdim : Module.finrank F V = 2) (hnt : ∃ x y : V, x * y ≠ 0) :
    ∃! t : As0Tag, ∃ B : StructMatrix F, InAs0Family t B ∧ Nonempty (V ≃ₙₐ[F] B.Alg) := by
  obtain ⟨A, ⟨eVA⟩⟩ := exists_algEquiv_structMatrix (F := F) (A := V) hdim
  obtain ⟨B, hB, g, hg⟩ := char0Asso_exists
    (structMatrix_ne_zero_of_exists_mul_ne_zero eVA hnt) (isAssocMSC_of_nonUnitalRing_equiv eVA)
  obtain ⟨t, ht⟩ := (isAs0NormalForm_iff B).mp hB
  exact classification_of_exists_changeBasis eVA hg ht (fun h₁ h₂ hg' ↦ as0_tag_unique h₁ h₂ hg')

end Char0Assoc

section Char2Assoc

variable {F : Type*} [Field F]

private theorem one_add_one_char2 [CharP F 2] : (1 + 1 : F) = 0 := by
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  linear_combination h2

/-- First associative normal form in characteristic 2: `[[0, 0, 0, 0], [1, 0, 0, 0]]`. -/
def As2_1 : StructMatrix F := A12_2

/-- Second associative normal-form family in characteristic 2:
`[[0, 1, 1, 0], [b₁, 0, 0, 1]]`. -/
def As2_2 (b₁ : F) : StructMatrix F := A11_2 b₁

/-- Third associative normal form in characteristic 2: `[[1, 0, 0, 0], [0, 0, 1, 0]]`. -/
def As2_3 : StructMatrix F := A6_2 1 0

/-- Fourth associative normal-form family in characteristic 2:
`[[1, 1, 1, 0], [b₁, 0, 0, 1]]`. -/
def As2_4 (b₁ : F) : StructMatrix F := A4_2 1 b₁ 0

/-- Fifth associative normal form in characteristic 2: `[[1, 0, 0, 0], [0, 0, 0, 0]]`. -/
def As2_5 : StructMatrix F := A3_2 1 0 0

/-- Sixth associative normal form in characteristic 2: `[[1, 0, 0, 0], [0, 1, 0, 0]]`. -/
def As2_6 : StructMatrix F := A3_2 1 0 1

theorem As2_1_def : (As2_1 : StructMatrix F) = A12_2 := by rfl
theorem As2_2_def (b₁ : F) : (As2_2 b₁ : StructMatrix F) = A11_2 b₁ := by rfl
theorem As2_3_def : (As2_3 : StructMatrix F) = A6_2 1 0 := by rfl
theorem As2_4_def (b₁ : F) : (As2_4 b₁ : StructMatrix F) = A4_2 1 b₁ 0 := by rfl
theorem As2_5_def : (As2_5 : StructMatrix F) = A3_2 1 0 0 := by rfl
theorem As2_6_def : (As2_6 : StructMatrix F) = A3_2 1 0 1 := by rfl

theorem As2_1_eq_structMatrix : (As2_1 : StructMatrix F) = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := by
  rw [As2_1_def, A12_2_def]

theorem As2_2_eq_structMatrix (b₁ : F) :
    (As2_2 b₁ : StructMatrix F) = ⟨0, 1, 1, 0, b₁, 0, 0, 1⟩ := by
  rw [As2_2_def, A11_2_def]

theorem As2_3_eq_structMatrix [CharP F 2] :
    (As2_3 : StructMatrix F) = ⟨1, 0, 0, 0, 0, 0, 1, 0⟩ := by
  rw [As2_3_def, A6_2_def, one_add_one_char2]

theorem As2_4_eq_structMatrix [CharP F 2] (b₁ : F) :
    (As2_4 b₁ : StructMatrix F) = ⟨1, 1, 1, 0, b₁, 0, 0, 1⟩ := by
  rw [As2_4_def, A4_2_def, one_add_one_char2]

theorem As2_5_eq_structMatrix [CharP F 2] :
    (As2_5 : StructMatrix F) = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ := by
  rw [As2_5_def, A3_2_def, one_add_one_char2]

theorem As2_6_eq_structMatrix [CharP F 2] :
    (As2_6 : StructMatrix F) = ⟨1, 0, 0, 0, 0, 1, 0, 0⟩ := by
  rw [As2_6_def, A3_2_def, one_add_one_char2]

/-- Family tags for the 6 associative normal-form classes in characteristic 2. -/
inductive As2Tag
  | as1 | as2 | as3 | as4 | as5 | as6
  deriving DecidableEq

/-- Membership of `B : StructMatrix F` in the `t`-th associative normal-form family over a field
of characteristic 2. -/
def InAs2Family (t : As2Tag) (B : StructMatrix F) : Prop :=
  match t with
  | .as1 => B = As2_1
  | .as2 => ∃ b₁, B = As2_2 b₁
  | .as3 => B = As2_3
  | .as4 => ∃ b₁, B = As2_4 b₁
  | .as5 => B = As2_5
  | .as6 => B = As2_6

@[simp] theorem inAs2Family_as1 (B : StructMatrix F) :
    InAs2Family .as1 B ↔ B = As2_1 := by rfl
@[simp] theorem inAs2Family_as2 (B : StructMatrix F) :
    InAs2Family .as2 B ↔ ∃ b₁, B = As2_2 b₁ := by rfl
@[simp] theorem inAs2Family_as3 (B : StructMatrix F) :
    InAs2Family .as3 B ↔ B = As2_3 := by rfl
@[simp] theorem inAs2Family_as4 (B : StructMatrix F) :
    InAs2Family .as4 B ↔ ∃ b₁, B = As2_4 b₁ := by rfl
@[simp] theorem inAs2Family_as5 (B : StructMatrix F) :
    InAs2Family .as5 B ↔ B = As2_5 := by rfl
@[simp] theorem inAs2Family_as6 (B : StructMatrix F) :
    InAs2Family .as6 B ↔ B = As2_6 := by rfl

/-- Predicate stating that `B : StructMatrix F` is one of the 6 associative normal forms in
characteristic 2. -/
def IsAs2NormalForm (B : StructMatrix F) : Prop :=
  B = As2_1 ∨ (∃ b₁, B = As2_2 b₁) ∨ B = As2_3 ∨ (∃ b₁, B = As2_4 b₁) ∨ B = As2_5 ∨ B = As2_6

/-- Equivalence expressing `IsAs2NormalForm B` via `As2Tag`. -/
theorem isAs2NormalForm_iff (B : StructMatrix F) :
    IsAs2NormalForm B ↔ ∃ t : As2Tag, InAs2Family t B := by
  constructor
  · rintro (h | h | h | h | h | h)
    · exact ⟨.as1, h⟩
    · exact ⟨.as2, h⟩
    · exact ⟨.as3, h⟩
    · exact ⟨.as4, h⟩
    · exact ⟨.as5, h⟩
    · exact ⟨.as6, h⟩
  · rintro ⟨t, ht⟩; cases t <;> simp_all [IsAs2NormalForm]

/-- Every representative in `InAs2Family t B` is associative in characteristic 2. -/
theorem isAssocMSC_inAs2Family [CharP F 2] {t : As2Tag} {B : StructMatrix F}
    (h : InAs2Family t B) : IsAssocMSC B := by
  cases t
  · rw [inAs2Family_as1] at h; rw [h, As2_1_def]; exact isAssocMSC_A12_2
  · rw [inAs2Family_as2] at h; rcases h with ⟨b₁, rfl⟩; rw [As2_2_def]; exact isAssocMSC_A11_2 b₁
  · rw [inAs2Family_as3] at h; rw [h, As2_3_def, isAssocMSC_A6_2_iff]; exact ⟨rfl, rfl⟩
  · rw [inAs2Family_as4] at h; rcases h with ⟨b₁, rfl⟩
    rw [As2_4_def, isAssocMSC_A4_2_iff]; exact ⟨rfl, rfl⟩
  · rw [inAs2Family_as5] at h; rw [h, As2_5_def, isAssocMSC_A3_2_iff]; exact ⟨rfl, rfl, Or.inl rfl⟩
  · rw [inAs2Family_as6] at h; rw [h, As2_6_def, isAssocMSC_A3_2_iff]; exact ⟨rfl, rfl, Or.inr rfl⟩

/-- Every representative in `InAs2Family t B` has non-trivial multiplication. -/
theorem ne_zero_of_inAs2Family {t : As2Tag} {B : StructMatrix F}
    (h : InAs2Family t B) : B ≠ StructMatrix.zero F := by
  cases t
  · rw [inAs2Family_as1] at h; rw [h, As2_1_eq_structMatrix]
    exact structMatrix_ne_zero_of_β₁ one_ne_zero
  · rw [inAs2Family_as2] at h; rcases h with ⟨b₁, rfl⟩; rw [As2_2_eq_structMatrix]
    exact structMatrix_ne_zero_of_α₂ one_ne_zero
  · rw [inAs2Family_as3] at h; rw [h, As2_3_def, A6_2_def]
    exact structMatrix_ne_zero_of_α₁ one_ne_zero
  · rw [inAs2Family_as4] at h; rcases h with ⟨b₁, rfl⟩; rw [As2_4_def, A4_2_def]
    exact structMatrix_ne_zero_of_α₁ one_ne_zero
  · rw [inAs2Family_as5] at h; rw [h, As2_5_def, A3_2_def]
    exact structMatrix_ne_zero_of_α₁ one_ne_zero
  · rw [inAs2Family_as6] at h; rw [h, As2_6_def, A3_2_def]
    exact structMatrix_ne_zero_of_α₁ one_ne_zero

/-- Intra-family isomorphism criterion for `As2_2` in characteristic 2:
`As2_2 b₁` and `As2_2 b₁'` are equivalent if and only if `b₁' = b ^ 2 * (b₁ + a ^ 2)` for some
`a, b ∈ F` with `b ≠ 0`. -/
theorem as2_2_equiv_iff [CharP F 2] (b₁ b₁' : F) :
    (∃ g : GL (Fin 2) F, (As2_2 b₁).changeBasis g = As2_2 b₁') ↔
      ∃ a b : F, b ≠ 0 ∧ b₁' = b ^ 2 * (b₁ + a ^ 2) := by
  rw [As2_2_def, As2_2_def]; exact char2_A11_2_equiv_iff b₁ b₁'

/-- Intra-family isomorphism criterion for `As2_4` in characteristic 2:
`As2_4 b₁` and `As2_4 b₁'` are equivalent if and only if `b₁' = b₁ + a + a ^ 2` for some
`a ∈ F`. -/
theorem as2_4_equiv_iff [CharP F 2] (b₁ b₁' : F) :
    (∃ g : GL (Fin 2) F, (As2_4 b₁).changeBasis g = As2_4 b₁') ↔
      ∃ a : F, b₁' = b₁ + a + a ^ 2 := by
  rw [As2_4_def, As2_4_def, char2_A4_2_equiv_iff]; simp

/-- Each of the parameter-free classes `As2_1`, `As2_3`, `As2_5`, and `As2_6` is a rigid single
normal form. -/
theorem as2_eq_of_inAs2Family_singleton {t : As2Tag} (ht2 : t ≠ .as2) (ht4 : t ≠ .as4)
    {B₁ B₂ : StructMatrix F} (h₁ : InAs2Family t B₁) (h₂ : InAs2Family t B₂) : B₁ = B₂ := by
  cases t <;> first | exact h₁.trans h₂.symm | exact absurd rfl ht2 | exact absurd rfl ht4

private def as2ToChar2Tag : As2Tag → Char2Tag
  | .as1 => .a12 | .as2 => .a11 | .as3 => .a6 | .as4 => .a4 | .as5 => .a3 | .as6 => .a3

private theorem inChar2Family_of_inAs2Family {t : As2Tag} {B : StructMatrix F}
    (h : InAs2Family t B) : InChar2Family (as2ToChar2Tag t) B := by
  cases t <;> simp only [as2ToChar2Tag, inAs2Family_as1, inAs2Family_as2, inAs2Family_as3,
    inAs2Family_as4, inAs2Family_as5, inAs2Family_as6, inChar2Family_a12, inChar2Family_a11,
    inChar2Family_a6, inChar2Family_a4, inChar2Family_a3] at h ⊢
  · exact h.trans As2_1_def
  · rcases h with ⟨b₁, rfl⟩; exact ⟨b₁, As2_2_def b₁⟩
  · exact ⟨1, 0, h.trans As2_3_def⟩
  · rcases h with ⟨b₁, rfl⟩; exact ⟨1, b₁, 0, As2_4_def b₁⟩
  · exact ⟨1, 0, 0, h.trans As2_5_def⟩
  · exact ⟨1, 0, 1, h.trans As2_6_def⟩

/-- Pairwise disjointness of the 6 associative normal-form families in characteristic 2. -/
theorem as2_tag_unique [CharP F 2] {t₁ t₂ : As2Tag} {B₁ B₂ : StructMatrix F} {g : GL (Fin 2) F}
    (h₁ : InAs2Family t₁ B₁) (h₂ : InAs2Family t₂ B₂) (hg : B₁.changeBasis g = B₂) :
    t₁ = t₂ := by
  have hct := char2_tag_unique (inChar2Family_of_inAs2Family h₁)
    (inChar2Family_of_inAs2Family h₂) hg
  cases t₁ <;> cases t₂
  all_goals try exact absurd hct (by decide)
  all_goals try rfl
  · rw [inAs2Family_as5] at h₁; rw [inAs2Family_as6] at h₂
    have hg' : (A3_2 (1 : F) 0 0).changeBasis g = A3_2 1 0 1 := by
      rw [← As2_5_def, ← As2_6_def, ← h₁, ← h₂]; exact hg
    exact absurd ((char2_A3_2_equiv_iff (1 : F) 0 0 1 0 1).mp ⟨g, hg'⟩).2.1 one_ne_zero
  · rw [inAs2Family_as6] at h₁; rw [inAs2Family_as5] at h₂
    have hg' : (A3_2 (1 : F) 0 1).changeBasis g = A3_2 1 0 0 := by
      rw [← As2_6_def, ← As2_5_def, ← h₁, ← h₂]; exact hg
    exact absurd ((char2_A3_2_equiv_iff (1 : F) 0 1 1 0 0).mp ⟨g, hg'⟩).2.1 zero_ne_one

/-- Every nonzero associative structure-constant matrix `A : StructMatrix F` over a field of
characteristic 2 is `GL (Fin 2) F`-equivalent to one of `As2_1`..`As2_6`. -/
theorem char2Asso_exists [CharP F 2] {A : StructMatrix F}
    (hA : A ≠ StructMatrix.zero F) (hAssoc : IsAssocMSC A) :
    ∃ B : StructMatrix F, IsAs2NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  obtain ⟨B, hBnf, g, hg⟩ := char2_exists_normalForm A hA
  have hBAssoc : IsAssocMSC B := hg ▸ (isAssocMSC_changeBasis_iff g A).mpr hAssoc
  obtain ⟨t, ht⟩ := (isChar2NormalForm_iff B).mp hBnf
  cases t
  · rcases (inChar2Family_a1 B).mp ht with ⟨a₁, a₂, a₄, b₁, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A1_2 a₁ a₂ a₄ b₁)
  · rcases (inChar2Family_a2 B).mp ht with ⟨a₁, a₄, b₂, ha₄, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A2_2_ne a₁ a₄ b₂ ha₄)
  · rcases (inChar2Family_a2_01 B).mp ht with ⟨a₁, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A2_2_01 a₁)
  · rcases (inChar2Family_a3 B).mp ht with ⟨a₁, a₄, b₂, rfl⟩
    rcases (isAssocMSC_A3_2_iff a₁ a₄ b₂).mp hBAssoc with ⟨rfl, rfl, rfl | rfl⟩
    · exact ⟨As2_5, (isAs2NormalForm_iff _).mpr ⟨.as5, rfl⟩, g, hg⟩
    · exact ⟨As2_6, (isAs2NormalForm_iff _).mpr ⟨.as6, rfl⟩, g, hg⟩
  · rcases (inChar2Family_a4 B).mp ht with ⟨a₁, b₁, b₂, rfl⟩
    rcases (isAssocMSC_A4_2_iff a₁ b₁ b₂).mp hBAssoc with ⟨rfl, rfl⟩
    exact ⟨As2_4 b₁, (isAs2NormalForm_iff _).mpr ⟨.as4, ⟨b₁, rfl⟩⟩, g, hg⟩
  · rcases (inChar2Family_a5 B).mp ht with ⟨a₁, a₄, ha₄, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A5_2_ne a₁ a₄ ha₄)
  · rw [inChar2Family_a5_10] at ht; subst ht; exact absurd hBAssoc not_isAssocMSC_A5_2_10
  · rcases (inChar2Family_a6 B).mp ht with ⟨a₁, a₄, rfl⟩
    rcases (isAssocMSC_A6_2_iff a₁ a₄).mp hBAssoc with ⟨rfl, rfl⟩
    exact ⟨As2_3, (isAs2NormalForm_iff _).mpr ⟨.as3, rfl⟩, g, hg⟩
  · rcases (inChar2Family_a7 B).mp ht with ⟨a₁, b₁, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A7_2 a₁ b₁)
  · rcases (inChar2Family_a8 B).mp ht with ⟨b₁, hc, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A8_2 b₁ hc)
  · rcases (inChar2Family_a9 B).mp ht with ⟨b₁, hc, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A9_2 b₁ hc)
  · rcases (inChar2Family_a10 B).mp ht with ⟨b₁, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A10_2 b₁)
  · rcases (inChar2Family_a11 B).mp ht with ⟨b₁, rfl⟩
    exact ⟨As2_2 b₁, (isAs2NormalForm_iff _).mpr ⟨.as2, ⟨b₁, rfl⟩⟩, g, hg⟩
  · rw [inChar2Family_a12] at ht; subst ht
    exact ⟨As2_1, (isAs2NormalForm_iff _).mpr ⟨.as1, rfl⟩, g, hg⟩

/-- Complete classification of non-trivial two-dimensional associative algebras over any field `F`
of characteristic 2: every such algebra is isomorphic (`≃ₙₐ[F]`) to `B.Alg` for a unique family
tag `t : As2Tag` among `As2_1`..`As2_6`. -/
theorem char2Asso_classification [CharP F 2]
    (V : Type*) [NonUnitalRing V] [Module F V]
    [IsScalarTower F V V] [SMulCommClass F V V]
    (hdim : Module.finrank F V = 2) (hnt : ∃ x y : V, x * y ≠ 0) :
    ∃! t : As2Tag, ∃ B : StructMatrix F, InAs2Family t B ∧ Nonempty (V ≃ₙₐ[F] B.Alg) := by
  obtain ⟨A, ⟨eVA⟩⟩ := exists_algEquiv_structMatrix (F := F) (A := V) hdim
  obtain ⟨B, hB, g, hg⟩ := char2Asso_exists
    (structMatrix_ne_zero_of_exists_mul_ne_zero eVA hnt) (isAssocMSC_of_nonUnitalRing_equiv eVA)
  obtain ⟨t, ht⟩ := (isAs2NormalForm_iff B).mp hB
  exact classification_of_exists_changeBasis eVA hg ht (fun h₁ h₂ hg' ↦ as2_tag_unique h₁ h₂ hg')

end Char2Assoc

section Char3Assoc

variable {F : Type*} [Field F]

private theorem one_sub_two_char3 [CharP F 3] : (1 - 2 : F) = 2 := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  linear_combination -h3

private theorem two_ne_zero_char3 [CharP F 3] : (2 : F) ≠ 0 := fun h ↦ by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  exact one_ne_zero (by linear_combination h3 - h : (1 : F) = 0)

private theorem two_ne_one_char3 : (2 : F) ≠ 1 := fun h ↦
  one_ne_zero (by linear_combination h : (1 : F) = 0)

/-- First associative normal form in characteristic 3: `[[0, 0, 0, 0], [1, 0, 0, 0]]`. -/
def As3_1 : StructMatrix F := A13_3

/-- Second associative normal form in characteristic 3: `[[1, 0, 0, 0], [0, 0, 0, 0]]`. -/
def As3_2 : StructMatrix F := A3_3 1 0 0

/-- Third associative normal form in characteristic 3: `[[1, 0, 0, 0], [0, 1, 0, 0]]`. -/
def As3_3 : StructMatrix F := A3_3 1 0 1

/-- Fourth associative normal form in characteristic 3: `[[2, 0, 0, 0], [0, 0, 2, 0]]`. -/
def As3_4 : StructMatrix F := A3_3 2 0 0

/-- Fifth associative normal-form family in characteristic 3:
`[[2, 0, 0, a₄], [0, 2, 2, 0]]`. -/
def As3_5 (a₄ : F) : StructMatrix F := A3_3 2 a₄ 2

theorem As3_1_def : (As3_1 : StructMatrix F) = A13_3 := by rfl
theorem As3_2_def : (As3_2 : StructMatrix F) = A3_3 1 0 0 := by rfl
theorem As3_3_def : (As3_3 : StructMatrix F) = A3_3 1 0 1 := by rfl
theorem As3_4_def : (As3_4 : StructMatrix F) = A3_3 2 0 0 := by rfl
theorem As3_5_def (a₄ : F) : (As3_5 a₄ : StructMatrix F) = A3_3 2 a₄ 2 := by rfl

theorem As3_1_eq_structMatrix : (As3_1 : StructMatrix F) = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := by
  rw [As3_1_def, A13_3_def]

theorem As3_2_eq_structMatrix : (As3_2 : StructMatrix F) = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ := by
  rw [As3_2_def, A3_3_def, sub_self]

theorem As3_3_eq_structMatrix : (As3_3 : StructMatrix F) = ⟨1, 0, 0, 0, 0, 1, 0, 0⟩ := by
  rw [As3_3_def, A3_3_def, sub_self]

theorem As3_4_eq_structMatrix [CharP F 3] :
    (As3_4 : StructMatrix F) = ⟨2, 0, 0, 0, 0, 0, 2, 0⟩ := by
  rw [As3_4_def, A3_3_def, one_sub_two_char3]

theorem As3_5_eq_structMatrix [CharP F 3] (a₄ : F) :
    (As3_5 a₄ : StructMatrix F) = ⟨2, 0, 0, a₄, 0, 2, 2, 0⟩ := by
  rw [As3_5_def, A3_3_def, one_sub_two_char3]

/-- Family tags for the 5 associative normal-form classes in characteristic 3. -/
inductive As3Tag
  | as1 | as2 | as3 | as4 | as5
  deriving DecidableEq

/-- Membership of `B : StructMatrix F` in the `t`-th associative normal-form family over a field
of characteristic 3. -/
def InAs3Family (t : As3Tag) (B : StructMatrix F) : Prop :=
  match t with
  | .as1 => B = As3_1
  | .as2 => B = As3_2
  | .as3 => B = As3_3
  | .as4 => B = As3_4
  | .as5 => ∃ a₄, B = As3_5 a₄

@[simp] theorem inAs3Family_as1 (B : StructMatrix F) :
    InAs3Family .as1 B ↔ B = As3_1 := by rfl
@[simp] theorem inAs3Family_as2 (B : StructMatrix F) :
    InAs3Family .as2 B ↔ B = As3_2 := by rfl
@[simp] theorem inAs3Family_as3 (B : StructMatrix F) :
    InAs3Family .as3 B ↔ B = As3_3 := by rfl
@[simp] theorem inAs3Family_as4 (B : StructMatrix F) :
    InAs3Family .as4 B ↔ B = As3_4 := by rfl
@[simp] theorem inAs3Family_as5 (B : StructMatrix F) :
    InAs3Family .as5 B ↔ ∃ a₄, B = As3_5 a₄ := by rfl

/-- Predicate stating that `B : StructMatrix F` is one of the 5 associative normal forms in
characteristic 3. -/
def IsAs3NormalForm (B : StructMatrix F) : Prop :=
  B = As3_1 ∨ B = As3_2 ∨ B = As3_3 ∨ B = As3_4 ∨ ∃ a₄, B = As3_5 a₄

/-- Equivalence expressing `IsAs3NormalForm B` via `As3Tag`. -/
theorem isAs3NormalForm_iff (B : StructMatrix F) :
    IsAs3NormalForm B ↔ ∃ t : As3Tag, InAs3Family t B := by
  constructor
  · rintro (h | h | h | h | h)
    · exact ⟨.as1, h⟩
    · exact ⟨.as2, h⟩
    · exact ⟨.as3, h⟩
    · exact ⟨.as4, h⟩
    · exact ⟨.as5, h⟩
  · rintro ⟨t, ht⟩; cases t <;> simp_all [IsAs3NormalForm]

/-- Every representative in `InAs3Family t B` is associative in characteristic 3. -/
theorem isAssocMSC_inAs3Family [CharP F 3] {t : As3Tag} {B : StructMatrix F}
    (h : InAs3Family t B) : IsAssocMSC B := by
  cases t
  · rw [inAs3Family_as1] at h; rw [h, As3_1_def]; exact isAssocMSC_A13_3
  · rw [inAs3Family_as2] at h; rw [h, As3_2_def, isAssocMSC_A3_3_iff]; exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [inAs3Family_as3] at h; rw [h, As3_3_def, isAssocMSC_A3_3_iff]
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · rw [inAs3Family_as4] at h; rw [h, As3_4_def, isAssocMSC_A3_3_iff]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · rw [inAs3Family_as5] at h; rcases h with ⟨a₄, rfl⟩; rw [As3_5_def, isAssocMSC_A3_3_iff]
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Every representative in `InAs3Family t B` has non-trivial multiplication in characteristic 3. -/
theorem ne_zero_of_inAs3Family [CharP F 3] {t : As3Tag} {B : StructMatrix F}
    (h : InAs3Family t B) : B ≠ StructMatrix.zero F := by
  cases t
  · rw [inAs3Family_as1] at h; rw [h, As3_1_eq_structMatrix]
    exact structMatrix_ne_zero_of_β₁ one_ne_zero
  · rw [inAs3Family_as2] at h; rw [h, As3_2_eq_structMatrix]
    exact structMatrix_ne_zero_of_α₁ one_ne_zero
  · rw [inAs3Family_as3] at h; rw [h, As3_3_eq_structMatrix]
    exact structMatrix_ne_zero_of_α₁ one_ne_zero
  · rw [inAs3Family_as4] at h; rw [h, As3_4_eq_structMatrix]
    exact structMatrix_ne_zero_of_α₁ two_ne_zero_char3
  · rw [inAs3Family_as5] at h; rcases h with ⟨a₄, rfl⟩; rw [As3_5_eq_structMatrix]
    exact structMatrix_ne_zero_of_α₁ two_ne_zero_char3

/-- Intra-family isomorphism criterion for `As3_5`: `As3_5 a₄` and `As3_5 a₄'` are equivalent if
and only if `a₄' = a ^ 2 * a₄` for some `a ≠ 0`. -/
theorem as3_5_equiv_iff (a₄ a₄' : F) :
    (∃ g : GL (Fin 2) F, (As3_5 a₄).changeBasis g = As3_5 a₄') ↔
      ∃ a : F, a ≠ 0 ∧ a₄' = a ^ 2 * a₄ := by
  rw [As3_5_def, As3_5_def, char3_orbit_A3]; simp

/-- Each of the parameter-free classes `As3_1`, `As3_2`, `As3_3`, and `As3_4` is a rigid single
normal form. -/
theorem as3_eq_of_inAs3Family_ne_as5 {t : As3Tag} (ht : t ≠ .as5) {B₁ B₂ : StructMatrix F}
    (h₁ : InAs3Family t B₁) (h₂ : InAs3Family t B₂) : B₁ = B₂ := by
  cases t <;> first | exact h₁.trans h₂.symm | exact absurd rfl ht

private def as3ToChar3Tag : As3Tag → Char3Tag
  | .as1 => .a13 | .as2 => .a3 | .as3 => .a3 | .as4 => .a3 | .as5 => .a3

private theorem inChar3Family_of_inAs3Family {t : As3Tag} {B : StructMatrix F}
    (h : InAs3Family t B) : InChar3Family (as3ToChar3Tag t) B := by
  cases t <;> simp only [as3ToChar3Tag, inAs3Family_as1, inAs3Family_as2, inAs3Family_as3,
    inAs3Family_as4, inAs3Family_as5, inChar3Family_a13, inChar3Family_a3] at h ⊢
  · exact h.trans As3_1_def
  · exact ⟨1, 0, 0, h.trans As3_2_def⟩
  · exact ⟨1, 0, 1, h.trans As3_3_def⟩
  · exact ⟨2, 0, 0, h.trans As3_4_def⟩
  · rcases h with ⟨a₄, rfl⟩; exact ⟨2, a₄, 2, As3_5_def a₄⟩

private def as3A1 : As3Tag → F
  | .as1 => 0 | .as2 => 1 | .as3 => 1 | .as4 => 2 | .as5 => 2

private def as3B2 : As3Tag → F
  | .as1 => 0 | .as2 => 0 | .as3 => 1 | .as4 => 0 | .as5 => 2

private theorem exists_A3_3_of_inAs3Family {t : As3Tag} (ht : t ≠ .as1) {B : StructMatrix F}
    (h : InAs3Family t B) : ∃ a₄ : F, B = A3_3 (as3A1 (F := F) t) a₄ (as3B2 (F := F) t) := by
  cases t
  · exact absurd rfl ht
  · exact ⟨0, h.trans As3_2_def⟩
  · exact ⟨0, h.trans As3_3_def⟩
  · exact ⟨0, h.trans As3_4_def⟩
  · rcases h with ⟨a₄, rfl⟩; exact ⟨a₄, As3_5_def a₄⟩

/-- Pairwise disjointness of the 5 associative normal-form families in characteristic 3. -/
theorem as3_tag_unique [CharP F 3] {t₁ t₂ : As3Tag} {B₁ B₂ : StructMatrix F} {g : GL (Fin 2) F}
    (h₁ : InAs3Family t₁ B₁) (h₂ : InAs3Family t₂ B₂) (hg : B₁.changeBasis g = B₂) :
    t₁ = t₂ := by
  have hct := char3_tag_unique (inChar3Family_of_inAs3Family h₁)
    (inChar3Family_of_inAs3Family h₂) hg
  by_cases ht₁ : t₁ = .as1
  · subst ht₁; cases t₂ <;> first | rfl | exact absurd hct (by decide)
  · by_cases ht₂ : t₂ = .as1
    · subst ht₂; cases t₁ <;> first | rfl | exact absurd hct (by decide)
    · obtain ⟨a₄₁, rfl⟩ := exists_A3_3_of_inAs3Family ht₁ h₁
      obtain ⟨a₄₂, rfl⟩ := exists_A3_3_of_inAs3Family ht₂ h₂
      have horb := (char3_orbit_A3 (a₁ := as3A1 (F := F) t₁) (a₄ := a₄₁) (b₂ := as3B2 (F := F) t₁)
        (a₁' := as3A1 (F := F) t₂) (a₄' := a₄₂) (b₂' := as3B2 (F := F) t₂)).mp ⟨g, hg⟩
      have ha₁ : as3A1 (F := F) t₂ = as3A1 (F := F) t₁ := horb.1
      have hb₂ : as3B2 (F := F) t₂ = as3B2 (F := F) t₁ := horb.2.1
      have h20 : (2 : F) ≠ 0 := two_ne_zero_char3
      have h21 : (2 : F) ≠ 1 := two_ne_one_char3
      cases t₁ <;> cases t₂ <;> simp only [as3A1, as3B2] at ha₁ hb₂
      all_goals first
        | rfl | exact absurd rfl ht₁ | exact absurd rfl ht₂
        | exact absurd ha₁ h21 | exact absurd ha₁.symm h21
        | exact absurd hb₂ one_ne_zero | exact absurd hb₂ zero_ne_one
        | exact absurd hb₂ h20 | exact absurd hb₂.symm h20

/-- Every nonzero associative structure-constant matrix `A : StructMatrix F` over a field of
characteristic 3 is `GL (Fin 2) F`-equivalent to one of `As3_1`..`As3_5`. -/
theorem char3Asso_exists [CharP F 3] {A : StructMatrix F}
    (hA : A ≠ StructMatrix.zero F) (hAssoc : IsAssocMSC A) :
    ∃ B : StructMatrix F, IsAs3NormalForm B ∧ ∃ g : GL (Fin 2) F, A.changeBasis g = B := by
  obtain ⟨B, hBnf, g, hg⟩ := char3_exists_normalForm A hA
  have hBAssoc : IsAssocMSC B := hg ▸ (isAssocMSC_changeBasis_iff g A).mpr hAssoc
  obtain ⟨t, ht⟩ := (isChar3NormalForm_iff B).mp hBnf
  cases t
  · rcases (inChar3Family_a1 B).mp ht with ⟨a₁, a₂, a₄, b₁, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A1_3 a₁ a₂ a₄ b₁)
  · rcases (inChar3Family_a2 B).mp ht with ⟨a₁, a₄, b₂, ha₄, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A2_3 a₁ a₄ b₂ ha₄)
  · rcases (inChar3Family_a3 B).mp ht with ⟨a₁, a₄, b₂, rfl⟩
    rcases (isAssocMSC_A3_3_iff a₁ a₄ b₂).mp hBAssoc with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨As3_2, (isAs3NormalForm_iff _).mpr ⟨.as2, rfl⟩, g, hg⟩
    · exact ⟨As3_3, (isAs3NormalForm_iff _).mpr ⟨.as3, rfl⟩, g, hg⟩
    · exact ⟨As3_4, (isAs3NormalForm_iff _).mpr ⟨.as4, rfl⟩, g, hg⟩
    · exact ⟨As3_5 a₄, (isAs3NormalForm_iff _).mpr ⟨.as5, ⟨a₄, rfl⟩⟩, g, hg⟩
  · rcases (inChar3Family_a4 B).mp ht with ⟨b₁, b₂, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A4_3 b₁ b₂)
  · rcases (inChar3Family_a5 B).mp ht with ⟨a₁, rfl⟩; exact absurd hBAssoc (not_isAssocMSC_A5_3 a₁)
  · rcases (inChar3Family_a6 B).mp ht with ⟨a₁, a₄, ha₄, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A6_3 a₁ a₄ ha₄)
  · rcases (inChar3Family_a7 B).mp ht with ⟨a₁, a₄, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A7_3 a₁ a₄)
  · rcases (inChar3Family_a8 B).mp ht with ⟨b₁, rfl⟩; exact absurd hBAssoc (not_isAssocMSC_A8_3 b₁)
  · rcases (inChar3Family_a9 B).mp ht with ⟨b₁, _, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A9_3 b₁)
  · rcases (inChar3Family_a10 B).mp ht with ⟨b₁, hc, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A10_3 b₁ ((a10_3Cond_iff b₁).mp hc).1)
  · rcases (inChar3Family_a11 B).mp ht with ⟨b₁, rfl⟩
    exact absurd hBAssoc (not_isAssocMSC_A11_3 b₁)
  · rw [inChar3Family_a12] at ht; subst ht; exact absurd hBAssoc not_isAssocMSC_A12_3
  · rw [inChar3Family_a13] at ht; subst ht
    exact ⟨As3_1, (isAs3NormalForm_iff _).mpr ⟨.as1, rfl⟩, g, hg⟩

/-- Complete classification of non-trivial two-dimensional associative algebras over any field `F`
of characteristic 3: every such algebra is isomorphic (`≃ₙₐ[F]`) to `B.Alg` for a unique family
tag `t : As3Tag` among `As3_1`..`As3_5`. -/
theorem char3Asso_classification [CharP F 3]
    (V : Type*) [NonUnitalRing V] [Module F V]
    [IsScalarTower F V V] [SMulCommClass F V V]
    (hdim : Module.finrank F V = 2) (hnt : ∃ x y : V, x * y ≠ 0) :
    ∃! t : As3Tag, ∃ B : StructMatrix F, InAs3Family t B ∧ Nonempty (V ≃ₙₐ[F] B.Alg) := by
  obtain ⟨A, ⟨eVA⟩⟩ := exists_algEquiv_structMatrix (F := F) (A := V) hdim
  obtain ⟨B, hB, g, hg⟩ := char3Asso_exists
    (structMatrix_ne_zero_of_exists_mul_ne_zero eVA hnt) (isAssocMSC_of_nonUnitalRing_equiv eVA)
  obtain ⟨t, ht⟩ := (isAs3NormalForm_iff B).mp hB
  exact classification_of_exists_changeBasis eVA hg ht (fun h₁ h₂ hg' ↦ as3_tag_unique h₁ h₂ hg')

end Char3Assoc

end Papers.arxiv_2307_09927
