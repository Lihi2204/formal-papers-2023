module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov, "A
   Complete classification of two-dimensional endo-commutative algebras over an arbitrary
   field", arXiv:2304.00491, https://arxiv.org/abs/2304.00491v3. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00491.Prerequisites.Algebra.NonAssociative.StructConst2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Canonical Structure Constant Matrices and Isomorphism Classes

Defines the normal-form $2 \times 4$ matrices of structure constants (MSC) appearing in
Theorems 1–3 of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`) across the three characteristic
regimes ($\mathrm{Char}(\mathbb{F}) \neq 2, 3$; $\mathrm{Char}(\mathbb{F}) = 2$; and
$\mathrm{Char}(\mathbb{F}) = 3$), proves explicit `NonUnitalAlgEquiv` witnesses for all
parameter equivalences listed in Theorems 1–3, and packages the canonical catalogs
`CatalogChar0`, `CatalogChar2`, and `CatalogChar3` together with their parameter equivalence
relations `EquivChar0`, `EquivChar2`, and `EquivChar3`.
-/

public section

namespace Papers.arxiv_2304_00491

open NonAssocRing

section CharacteristicNeTwoThree

/-! ### 1. Structure constant families for $\mathrm{Char}(\mathbb{F}) \neq 2, 3$ (Theorem 1) -/

/-- Algebra $A_9$ in Theorem 1. -/
@[expose] def matA9 (F : Type*) [Field F] : StructConst2 F :=
  ⟨(3 : F)⁻¹, 0, 0, 0, 1, 2 * (3 : F)⁻¹, -(3 : F)⁻¹, 0⟩

/-- Algebra $A_{13}$ in Theorem 1. -/
@[expose] def matA13 (F : Type*) [Field F] : StructConst2 F :=
  ⟨0, 0, 0, 0, 1, 0, 0, 0⟩

variable {F : Type*} [Field F]

/-- Family $A_1(\alpha_1, \alpha_2, \alpha_4, \beta_1)$ in Theorem 1. -/
@[expose] def matA1 (α₁ α₂ α₄ β₁ : F) : StructConst2 F :=
  ⟨α₁, α₂, 1 + α₂, α₄, β₁, -α₁, 1 - α₁, -α₂⟩

/-- Family $A_2(\alpha_1, \alpha_4, \beta_2)$ ($\alpha_4 \neq 0$) in Theorem 1. -/
@[expose] def matA2 (α₁ α₄ β₂ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, α₄, 1, β₂, 1 - α₁, 0⟩

/-- Family $A_3(\alpha_1, \alpha_4, \beta_2)$ in Theorem 1. -/
@[expose] def matA3 (α₁ α₄ β₂ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, α₄, 0, β₂, 1 - α₁, 0⟩

/-- Family $A_4(\beta_1, \beta_2)$ in Theorem 1. -/
@[expose] def matA4 (β₁ β₂ : F) : StructConst2 F :=
  ⟨0, 1, 1, 0, β₁, β₂, 1, -1⟩

/-- Family $A_5(\alpha_1)$ in Theorem 1. -/
@[expose] def matA5 (α₁ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, 0, 1, 2 * α₁ - 1, 1 - α₁, 0⟩

/-- Family $A_6(\alpha_1, \alpha_4)$ ($\alpha_4 \neq 0$) in Theorem 1. -/
@[expose] def matA6 (α₁ α₄ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, α₄, 1, 1 - α₁, -α₁, 0⟩

/-- Family $A_7(\alpha_1, \alpha_4)$ in Theorem 1. -/
@[expose] def matA7 (α₁ α₄ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, α₄, 0, 1 - α₁, -α₁, 0⟩

/-- Family $A_8(\beta_1)$ in Theorem 1. -/
@[expose] def matA8 (β₁ : F) : StructConst2 F :=
  ⟨0, 1, 1, 0, β₁, 1, 0, -1⟩

/-- Family $A_{10}(\beta_1)$ in Theorem 1. -/
@[expose] def matA10 (β₁ : F) : StructConst2 F :=
  ⟨0, 1, 1, 1, β₁, 0, 0, -1⟩

/-- Family $A_{11}(\beta_1)$ ($\beta_1 \neq 0$) in Theorem 1. -/
@[expose] def matA11 (β₁ : F) : StructConst2 F :=
  ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩

/-- Family $A_{12}(\beta_1)$ in Theorem 1. -/
@[expose] def matA12 (β₁ : F) : StructConst2 F :=
  ⟨0, 1, 1, 0, β₁, 0, 0, -1⟩

/-- Rational transformation $\beta_1'(t)$ in Theorem 1 for $A_{10}(\beta_1)$. -/
@[expose] def beta1Prime0 (β₁ t : F) : F :=
  (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) ^ 2 /
    (β₁ * t ^ 2 + β₁ * t + 1) ^ 3

/-- No-root condition on $\beta_1$ for $A_{10}(\beta_1)$ in Theorem 1. -/
@[expose] def NoRootA10 (β₁ : F) : Prop :=
  ∀ t : F,
    (β₁ * t ^ 3 - 3 * t - 1) * (β₁ * t ^ 2 + β₁ * t + 1) *
      (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) ≠ 0

/-- No-root condition on $\beta_1$ for $A_{11}(\beta_1)$ in Theorem 1. -/
@[expose] def NoRootA11 (β₁ : F) : Prop :=
  ∀ t : F, β₁ - t ^ 3 ≠ 0

theorem iso_matA3_sq (α₁ α₄ β₂ a : F) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA3 α₁ α₄ β₂))
      (StructConst2Alg (matA3 α₁ (a ^ 2 * α₄) β₂))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨1, 0, 0, a, by simpa using ha, ?_⟩
  simp only [matA3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem iso_matA7_sq (α₁ α₄ a : F) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA7 α₁ α₄))
      (StructConst2Alg (matA7 α₁ (a ^ 2 * α₄)))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨1, 0, 0, a, by simpa using ha, ?_⟩
  simp only [matA7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem iso_matA10_prime {β₁ : F} (hβ₁ : NoRootA10 β₁) (a : F) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA10 β₁))
      (StructConst2Alg (matA10 (beta1Prime0 β₁ a)))) := by
  have ha := hβ₁ a
  have hK : β₁ * a ^ 3 - 3 * a - 1 ≠ 0 := fun h ↦ ha (by simp [h])
  have hD : β₁ * a ^ 2 + β₁ * a + 1 ≠ 0 := fun h ↦ ha (by simp [h])
  have hN : β₁ ^ 2 * a ^ 3 + 6 * β₁ * a ^ 2 + 3 * β₁ * a + β₁ - 2 ≠ 0 :=
    fun h ↦ ha (by simp [h])
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  simp only [matA10, beta1Prime0]
  generalize hD_eq : β₁ * a ^ 2 + β₁ * a + 1 = D at hD ⊢
  generalize hN_eq : β₁ ^ 2 * a ^ 3 + 6 * β₁ * a ^ 2 + 3 * β₁ * a + β₁ - 2 = N at hN ⊢
  refine ⟨a * (N / D ^ 2), N / D ^ 2, (2 * a + 1) / D, (β₁ * a ^ 2 - 1) / D, ?_, ?_⟩
  · intro hdet
    have hdet' : N * (β₁ * a ^ 3 - 3 * a - 1) / D ^ 3 = 0 := by
      field_simp [hD] at hdet ⊢
      linear_combination hdet
    rcases div_eq_zero_iff.mp hdet' with hnum | hden
    · rcases mul_eq_zero.mp hnum with h1 | h2
      · exact hN h1
      · exact hK h2
    · exact pow_ne_zero 3 hD hden
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · field_simp [hD]
      rw [← hN_eq, ← hD_eq]
      ring

theorem iso_matA11_cube (β₁ a : F) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA11 β₁))
      (StructConst2Alg (matA11 (a ^ 3 * β₁)))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨a ^ 2, 0, 0, a, by simp [ha], ?_⟩
  simp only [matA11]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem iso_matA11_inv (β₁ a : F) (hβ₁ : β₁ ≠ 0) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA11 β₁))
      (StructConst2Alg (matA11 (a ^ 3 * β₁⁻¹)))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨0, a ^ 2 * β₁⁻¹, a * β₁⁻¹, 0, ?_, ?_⟩
  · simp [ha, hβ₁]
  · simp only [matA11]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · field_simp [hβ₁]
      ring

theorem iso_matA12_sq (β₁ a : F) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA12 β₁))
      (StructConst2Alg (matA12 (a ^ 2 * β₁)))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨a, 0, 0, 1, by simpa using ha, ?_⟩
  simp only [matA12]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Canonical catalog of normal forms in Theorem 1 ($\mathrm{Char}(F) \neq 2, 3$). -/
inductive CatalogChar0 (K : Type*) [Field K] where
  | a1 (α₁ α₂ α₄ β₁ : K)
  | a2 (α₁ α₄ β₂ : K) (hα₄ : α₄ ≠ 0)
  | a3 (α₁ α₄ β₂ : K)
  | a4 (β₁ β₂ : K)
  | a5 (α₁ : K)
  | a6 (α₁ α₄ : K) (hα₄ : α₄ ≠ 0)
  | a7 (α₁ α₄ : K)
  | a8 (β₁ : K)
  | a9
  | a10 (β₁ : K) (hβ₁ : NoRootA10 β₁)
  | a11 (β₁ : K) (hβ₁0 : β₁ ≠ 0) (hβ₁ : NoRootA11 β₁)
  | a12 (β₁ : K)
  | a13

/-- Structure constant matrix associated to a catalog entry in Theorem 1. -/
@[expose] def CatalogChar0.matrix : CatalogChar0 F → StructConst2 F
  | .a1 α₁ α₂ α₄ β₁ => matA1 α₁ α₂ α₄ β₁
  | .a2 α₁ α₄ β₂ _ => matA2 α₁ α₄ β₂
  | .a3 α₁ α₄ β₂ => matA3 α₁ α₄ β₂
  | .a4 β₁ β₂ => matA4 β₁ β₂
  | .a5 α₁ => matA5 α₁
  | .a6 α₁ α₄ _ => matA6 α₁ α₄
  | .a7 α₁ α₄ => matA7 α₁ α₄
  | .a8 β₁ => matA8 β₁
  | .a9 => matA9 F
  | .a10 β₁ _ => matA10 β₁
  | .a11 β₁ _ _ => matA11 β₁
  | .a12 β₁ => matA12 β₁
  | .a13 => matA13 F

/-- Parameter equivalence relation listed in Theorem 1. -/
@[expose] def EquivChar0 : CatalogChar0 F → CatalogChar0 F → Prop
  | .a1 α₁ α₂ α₄ β₁, .a1 α₁' α₂' α₄' β₁' =>
      α₁ = α₁' ∧ α₂ = α₂' ∧ α₄ = α₄' ∧ β₁ = β₁'
  | .a2 α₁ α₄ β₂ _, .a2 α₁' α₄' β₂' _ =>
      α₁ = α₁' ∧ α₄ = α₄' ∧ β₂ = β₂'
  | .a3 α₁ α₄ β₂, .a3 α₁' α₄' β₂' =>
      α₁ = α₁' ∧ β₂ = β₂' ∧ ∃ a : F, a ≠ 0 ∧ α₄' = a ^ 2 * α₄
  | .a4 β₁ β₂, .a4 β₁' β₂' =>
      β₁ = β₁' ∧ β₂ = β₂'
  | .a5 α₁, .a5 α₁' =>
      α₁ = α₁'
  | .a6 α₁ α₄ _, .a6 α₁' α₄' _ =>
      α₁ = α₁' ∧ α₄ = α₄'
  | .a7 α₁ α₄, .a7 α₁' α₄' =>
      α₁ = α₁' ∧ ∃ a : F, a ≠ 0 ∧ α₄' = a ^ 2 * α₄
  | .a8 β₁, .a8 β₁' =>
      β₁ = β₁'
  | .a9, .a9 => True
  | .a10 β₁ _, .a10 β₁' _ =>
      β₁' = β₁ ∨ ∃ a : F, β₁' = beta1Prime0 β₁ a
  | .a11 β₁ _ _, .a11 β₁' _ _ =>
      ∃ a : F, a ≠ 0 ∧ (β₁' = a ^ 3 * β₁ ∨ β₁' = a ^ 3 * β₁⁻¹)
  | .a12 β₁, .a12 β₁' =>
      ∃ a : F, a ≠ 0 ∧ β₁' = a ^ 2 * β₁
  | .a13, .a13 => True
  | _, _ => False

theorem CatalogChar0.nontrivialMul (c : CatalogChar0 F) :
    ∃ x y : StructConst2Alg c.matrix, x * y ≠ 0 := by
  rw [StructConst2Alg.nontrivialMul_iff]
  cases c with
  | a1 _ _ _ _ =>
    intro h
    have h1 := congrArg StructConst2.a₂ h
    have h2 := congrArg StructConst2.a₃ h
    simp only [CatalogChar0.matrix, matA1, StructConst2.zero_a₂, StructConst2.zero_a₃] at h1 h2
    exact one_ne_zero (by linear_combination h2 - h1 : (1 : F) = 0)
  | a2 _ _ _ _ | a5 _ | a6 _ _ _ | a9 | a13 =>
    intro h
    have h1 := congrArg StructConst2.b₁ h
    simp [CatalogChar0.matrix, matA2, matA5, matA6, matA9, matA13] at h1
  | a3 α₁ _ β₂ =>
    intro h
    have h1 := congrArg StructConst2.a₁ h
    have h2 := congrArg StructConst2.b₃ h
    simp only [CatalogChar0.matrix, matA3, StructConst2.zero_a₁, StructConst2.zero_b₃] at h1 h2
    exact one_ne_zero (by linear_combination h1 + h2 : (1 : F) = 0)
  | a4 _ _ | a8 _ | a10 _ _ | a12 _ =>
    intro h
    have h1 := congrArg StructConst2.a₂ h
    simp [CatalogChar0.matrix, matA4, matA8, matA10, matA12] at h1
  | a7 α₁ _ =>
    intro h
    have h1 := congrArg StructConst2.a₁ h
    have h2 := congrArg StructConst2.b₂ h
    simp only [CatalogChar0.matrix, matA7, StructConst2.zero_a₁, StructConst2.zero_b₂] at h1 h2
    exact one_ne_zero (by linear_combination h1 + h2 : (1 : F) = 0)
  | a11 _ _ _ =>
    intro h
    have h1 := congrArg StructConst2.a₄ h
    simp [CatalogChar0.matrix, matA11] at h1

theorem EquivChar0.nonempty_iso {c₁ c₂ : CatalogChar0 F} (h : EquivChar0 c₁ c₂) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg c₁.matrix) (StructConst2Alg c₂.matrix)) := by
  cases c₁ <;> cases c₂ <;> simp only [EquivChar0] at h
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rcases h with ⟨rfl, rfl, a, ha, rfl⟩; exact iso_matA3_sq _ _ _ a ha
  · rcases h with ⟨rfl, rfl⟩; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · subst h; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rcases h with ⟨rfl, a, ha, rfl⟩; exact iso_matA7_sq _ _ a ha
  · subst h; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rename_i β₁ hβ₁ β₁' _
    rcases h with rfl | ⟨a, rfl⟩
    · exact ⟨NonUnitalAlgEquiv.refl F _⟩
    · exact iso_matA10_prime hβ₁ a
  · rename_i β₁ hβ₁0 _ β₁' _ _
    rcases h with ⟨a, ha, rfl | rfl⟩
    · exact iso_matA11_cube β₁ a ha
    · exact iso_matA11_inv β₁ a hβ₁0 ha
  · rcases h with ⟨a, ha, rfl⟩; exact iso_matA12_sq _ a ha
  · exact ⟨NonUnitalAlgEquiv.refl F _⟩

end CharacteristicNeTwoThree

section CharacteristicTwo

/-! ### 2. Structure constant families for $\mathrm{Char}(\mathbb{F}) = 2$ (Theorem 2) -/

/-- Algebra $A_{12,2}$ in Theorem 2. -/
@[expose] def matA12_2 (F : Type*) [Field F] : StructConst2 F :=
  ⟨0, 0, 0, 0, 1, 0, 0, 0⟩

variable {F : Type*} [Field F]

/-- Family $A_{1,2}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$ in Theorem 2. -/
@[expose] def matA1_2 (α₁ α₂ α₄ β₁ : F) : StructConst2 F :=
  ⟨α₁, α₂, 1 + α₂, α₄, β₁, α₁, 1 + α₁, α₂⟩

/-- Family $A_{2,2}(\alpha_1, \alpha_4, \beta_2)$ in Theorem 2. -/
@[expose] def matA2_2 (α₁ α₄ β₂ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, α₄, 1, β₂, 1 + α₁, 0⟩

/-- Family $A_{3,2}(\alpha_1, \alpha_4, \beta_2)$ in Theorem 2. -/
@[expose] def matA3_2 (α₁ α₄ β₂ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, α₄, 0, β₂, 1 + α₁, 0⟩

/-- Family $A_{4,2}(\alpha_1, \beta_1, \beta_2)$ in Theorem 2. -/
@[expose] def matA4_2 (α₁ β₁ β₂ : F) : StructConst2 F :=
  ⟨α₁, 1, 1, 0, β₁, β₂, 1 + α₁, 1⟩

/-- Family $A_{5,2}(\alpha_1, \alpha_4)$ in Theorem 2. -/
@[expose] def matA5_2 (α₁ α₄ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, α₄, 1, 1 + α₁, α₁, 0⟩

/-- Family $A_{6,2}(\alpha_1, \alpha_4)$ in Theorem 2. -/
@[expose] def matA6_2 (α₁ α₄ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, α₄, 0, 1 + α₁, α₁, 0⟩

/-- Family $A_{7,2}(\alpha_1, \beta_1)$ in Theorem 2. -/
@[expose] def matA7_2 (α₁ β₁ : F) : StructConst2 F :=
  ⟨α₁, 1, 1, 0, β₁, 1 + α₁, α₁, 1⟩

/-- Family $A_{8,2}(\beta_1)$ in Theorem 2. -/
@[expose] def matA8_2 (β₁ : F) : StructConst2 F :=
  ⟨0, 1, 1, 1, β₁, 0, 0, 1⟩

/-- Family $A_{9,2}(\beta_1)$ ($\beta_1 \neq 0$) in Theorem 2. -/
@[expose] def matA9_2 (β₁ : F) : StructConst2 F :=
  ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩

/-- Family $A_{10,2}(\beta_1)$ in Theorem 2. -/
@[expose] def matA10_2 (β₁ : F) : StructConst2 F :=
  ⟨1, 1, 1, 0, β₁, 1, 1, 1⟩

/-- Family $A_{11,2}(\beta_1)$ in Theorem 2. -/
@[expose] def matA11_2 (β₁ : F) : StructConst2 F :=
  ⟨0, 1, 1, 0, β₁, 0, 0, 1⟩

/-- Rational transformation $\beta_1'(t)$ in Theorem 2 for $A_{8,2}(\beta_1)$. -/
@[expose] def beta1Prime2 (β₁ t : F) : F :=
  (β₁ ^ 2 * t ^ 3 + β₁ * t + β₁) ^ 2 / (β₁ * t ^ 2 + β₁ * t + 1) ^ 3

/-- No-root condition on $\beta_1$ for $A_{8,2}(\beta_1)$ in Theorem 2. -/
@[expose] def NoRootA8_2 (β₁ : F) : Prop :=
  ∀ t : F, (β₁ * t ^ 3 + t + 1) * (β₁ * t ^ 2 + β₁ * t + 1) ≠ 0

/-- No-root condition on $\beta_1$ for $A_{9,2}(\beta_1)$ in Theorem 2. -/
@[expose] def NoRootA9_2 (β₁ : F) : Prop :=
  ∀ t : F, β₁ + t ^ 3 ≠ 0

theorem iso_matA3_2_sq (α₁ α₄ β₂ a : F) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA3_2 α₁ α₄ β₂))
      (StructConst2Alg (matA3_2 α₁ (a ^ 2 * α₄) β₂))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨1, 0, 0, a, by simpa using ha, ?_⟩
  simp only [matA3_2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem iso_matA4_2_shift (h2 : (2 : F) = 0) (α₁ β₁ β₂ a : F) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA4_2 α₁ β₁ β₂))
      (StructConst2Alg (matA4_2 α₁ (β₁ + (1 + β₂) * a + a ^ 2) β₂))) := by
  have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨1, a, 0, 1, by simp, ?_⟩
  simp only [matA4_2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h11]
  all_goals ring

theorem iso_matA6_2_sq (α₁ α₄ a : F) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA6_2 α₁ α₄))
      (StructConst2Alg (matA6_2 α₁ (a ^ 2 * α₄)))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨1, 0, 0, a, by simpa using ha, ?_⟩
  simp only [matA6_2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem iso_matA7_2_shift (h2 : (2 : F) = 0) (α₁ β₁ a : F) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA7_2 α₁ β₁))
      (StructConst2Alg (matA7_2 α₁ (β₁ + a * α₁ + a + a ^ 2)))) := by
  have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨1, a, 0, 1, by simp, ?_⟩
  simp only [matA7_2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h11]
  all_goals ring

theorem iso_matA8_2_prime (h2 : (2 : F) = 0) {β₁ : F} (hβ₁ : NoRootA8_2 β₁) (a : F) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA8_2 β₁))
      (StructConst2Alg (matA8_2 (beta1Prime2 β₁ a)))) := by
  have ha := hβ₁ a
  have hM : β₁ * a ^ 3 + a + 1 ≠ 0 := fun h ↦ ha (by simp [h])
  have hD : β₁ * a ^ 2 + β₁ * a + 1 ≠ 0 := fun h ↦ ha (by simp [h])
  have hβ₁0 : β₁ ≠ 0 := by
    intro h0
    have h1 := hβ₁ 1
    simp only [h0, zero_mul, zero_add] at h1
    exact h1 (by linear_combination h2)
  have hN : β₁ ^ 2 * a ^ 3 + β₁ * a + β₁ ≠ 0 := by
    intro h
    apply mul_ne_zero hβ₁0 hM
    linear_combination h
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  simp only [matA8_2, beta1Prime2]
  generalize hD_eq : β₁ * a ^ 2 + β₁ * a + 1 = D at hD ⊢
  generalize hN_eq : β₁ ^ 2 * a ^ 3 + β₁ * a + β₁ = N at hN ⊢
  refine ⟨a * (N / D ^ 2), N / D ^ 2, 1 / D, (β₁ * a ^ 2 + 1) / D, ?_, ?_⟩
  · intro hdet
    have hdet' : N * (β₁ * a ^ 3 + a + 1) / D ^ 3 = 0 := by
      field_simp [hD] at hdet ⊢
      linear_combination hdet + N * h2
    rcases div_eq_zero_iff.mp hdet' with hnum | hden
    · rcases mul_eq_zero.mp hnum with h1 | h2''
      · exact hN h1
      · exact hM h2''
    · exact pow_ne_zero 3 hD hden
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]
      linear_combination -(a * β₁ + a ^ 2 * β₁ + a ^ 4 * β₁ ^ 2) * h2
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]; ring
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]
      linear_combination -(β₁ + a * β₁ + a ^ 3 * β₁ ^ 2) * h2
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]; ring
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]
      linear_combination -(β₁ + a * β₁ + a ^ 3 * β₁ ^ 2) * h2
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]; ring
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]
      linear_combination -(1 - a * β₁ + a ^ 2 * β₁) * h2
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]
      linear_combination (a * β₁ + a ^ 3 * β₁ ^ 2) * h2

theorem iso_matA9_2_cube (β₁ a : F) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA9_2 β₁))
      (StructConst2Alg (matA9_2 (a ^ 3 * β₁)))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨a ^ 2, 0, 0, a, by simp [ha], ?_⟩
  simp only [matA9_2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem iso_matA9_2_inv (β₁ a : F) (hβ₁ : β₁ ≠ 0) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA9_2 β₁))
      (StructConst2Alg (matA9_2 (a ^ 3 * β₁⁻¹)))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨0, a ^ 2 * β₁⁻¹, a * β₁⁻¹, 0, ?_, ?_⟩
  · simp [ha, hβ₁]
  · simp only [matA9_2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · field_simp [hβ₁]
      ring

theorem iso_matA10_2_shift (h2 : (2 : F) = 0) (β₁ a : F) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA10_2 β₁))
      (StructConst2Alg (matA10_2 (β₁ + a + a ^ 2)))) := by
  have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨1, a, 0, 1, by simp, ?_⟩
  simp only [matA10_2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h11]
  all_goals ring
  simp [h2]

theorem iso_matA11_2_aff (h2 : (2 : F) = 0) (β₁ a b : F) (hb : b ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA11_2 β₁))
      (StructConst2Alg (matA11_2 (b ^ 2 * (β₁ + a ^ 2))))) := by
  have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨b, b * a, 0, 1, by simpa using hb, ?_⟩
  simp only [matA11_2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h11]
  ring

/-- Canonical catalog of normal forms in Theorem 2 ($\mathrm{Char}(F) = 2$). -/
inductive CatalogChar2 (K : Type*) [Field K] where
  | a1 (α₁ α₂ α₄ β₁ : K)
  | a2 (α₁ α₄ β₂ : K) (hα₄ : α₄ ≠ 0)
  | a2Zero (α₁ : K)
  | a3 (α₁ α₄ β₂ : K)
  | a4 (α₁ β₁ β₂ : K)
  | a5 (α₁ α₄ : K) (hα₄ : α₄ ≠ 0)
  | a5OneZero
  | a6 (α₁ α₄ : K)
  | a7 (α₁ β₁ : K)
  | a8 (β₁ : K) (hβ₁ : NoRootA8_2 β₁)
  | a9 (β₁ : K) (hβ₁0 : β₁ ≠ 0) (hβ₁ : NoRootA9_2 β₁)
  | a10 (β₁ : K)
  | a11 (β₁ : K)
  | a12

/-- Structure constant matrix associated to a catalog entry in Theorem 2. -/
@[expose] def CatalogChar2.matrix : CatalogChar2 F → StructConst2 F
  | .a1 α₁ α₂ α₄ β₁ => matA1_2 α₁ α₂ α₄ β₁
  | .a2 α₁ α₄ β₂ _ => matA2_2 α₁ α₄ β₂
  | .a2Zero α₁ => matA2_2 α₁ 0 1
  | .a3 α₁ α₄ β₂ => matA3_2 α₁ α₄ β₂
  | .a4 α₁ β₁ β₂ => matA4_2 α₁ β₁ β₂
  | .a5 α₁ α₄ _ => matA5_2 α₁ α₄
  | .a5OneZero => matA5_2 1 0
  | .a6 α₁ α₄ => matA6_2 α₁ α₄
  | .a7 α₁ β₁ => matA7_2 α₁ β₁
  | .a8 β₁ _ => matA8_2 β₁
  | .a9 β₁ _ _ => matA9_2 β₁
  | .a10 β₁ => matA10_2 β₁
  | .a11 β₁ => matA11_2 β₁
  | .a12 => matA12_2 F

/-- Parameter equivalence relation listed in Theorem 2. -/
@[expose] def EquivChar2 : CatalogChar2 F → CatalogChar2 F → Prop
  | .a1 α₁ α₂ α₄ β₁, .a1 α₁' α₂' α₄' β₁' =>
      α₁ = α₁' ∧ α₂ = α₂' ∧ α₄ = α₄' ∧ β₁ = β₁'
  | .a2 α₁ α₄ β₂ _, .a2 α₁' α₄' β₂' _ =>
      α₁ = α₁' ∧ α₄ = α₄' ∧ β₂ = β₂'
  | .a2Zero α₁, .a2Zero α₁' => α₁ = α₁'
  | .a3 α₁ α₄ β₂, .a3 α₁' α₄' β₂' =>
      α₁ = α₁' ∧ β₂ = β₂' ∧ ∃ a : F, a ≠ 0 ∧ α₄' = a ^ 2 * α₄
  | .a4 α₁ β₁ β₂, .a4 α₁' β₁' β₂' =>
      α₁ = α₁' ∧ β₂ = β₂' ∧ ∃ a : F, β₁' = β₁ + (1 + β₂) * a + a ^ 2
  | .a5 α₁ α₄ _, .a5 α₁' α₄' _ => α₁ = α₁' ∧ α₄ = α₄'
  | .a5OneZero, .a5OneZero => True
  | .a6 α₁ α₄, .a6 α₁' α₄' =>
      α₁ = α₁' ∧ ∃ a : F, a ≠ 0 ∧ α₄' = a ^ 2 * α₄
  | .a7 α₁ β₁, .a7 α₁' β₁' =>
      α₁ = α₁' ∧ ∃ a : F, β₁' = β₁ + a * α₁ + a + a ^ 2
  | .a8 β₁ _, .a8 β₁' _ =>
      β₁' = β₁ ∨ ∃ a : F, β₁' = beta1Prime2 β₁ a
  | .a9 β₁ _ _, .a9 β₁' _ _ =>
      ∃ a : F, a ≠ 0 ∧ (β₁' = a ^ 3 * β₁ ∨ β₁' = a ^ 3 * β₁⁻¹)
  | .a10 β₁, .a10 β₁' =>
      ∃ a : F, β₁' = β₁ + a + a ^ 2
  | .a11 β₁, .a11 β₁' =>
      ∃ a b : F, b ≠ 0 ∧ β₁' = b ^ 2 * (β₁ + a ^ 2)
  | .a12, .a12 => True
  | _, _ => False

theorem CatalogChar2.nontrivialMul (c : CatalogChar2 F) :
    ∃ x y : StructConst2Alg c.matrix, x * y ≠ 0 := by
  rw [StructConst2Alg.nontrivialMul_iff]
  cases c with
  | a1 _ _ _ _ =>
    intro h
    have h1 := congrArg StructConst2.a₂ h
    have h2 := congrArg StructConst2.a₃ h
    simp only [CatalogChar2.matrix, matA1_2, StructConst2.zero_a₂, StructConst2.zero_a₃] at h1 h2
    exact one_ne_zero (by linear_combination h2 - h1 : (1 : F) = 0)
  | a2 _ _ _ _ | a2Zero _ | a5 _ _ _ | a5OneZero | a12 =>
    intro h
    have h1 := congrArg StructConst2.b₁ h
    simp [CatalogChar2.matrix, matA2_2, matA5_2, matA12_2] at h1
  | a3 α₁ _ β₂ =>
    intro h
    have h1 := congrArg StructConst2.a₁ h
    have h2 := congrArg StructConst2.b₃ h
    simp only [CatalogChar2.matrix, matA3_2, StructConst2.zero_a₁, StructConst2.zero_b₃] at h1 h2
    exact one_ne_zero (by linear_combination h2 - h1 : (1 : F) = 0)
  | a4 _ _ _ | a7 _ _ | a8 _ _ | a10 _ | a11 _ =>
    intro h
    have h1 := congrArg StructConst2.a₂ h
    simp [CatalogChar2.matrix, matA4_2, matA7_2, matA8_2, matA10_2, matA11_2] at h1
  | a6 α₁ _ =>
    intro h
    have h1 := congrArg StructConst2.a₁ h
    have h2 := congrArg StructConst2.b₂ h
    simp only [CatalogChar2.matrix, matA6_2, StructConst2.zero_a₁, StructConst2.zero_b₂] at h1 h2
    exact one_ne_zero (by linear_combination h2 - h1 : (1 : F) = 0)
  | a9 _ _ _ =>
    intro h
    have h1 := congrArg StructConst2.a₄ h
    simp [CatalogChar2.matrix, matA9_2] at h1

theorem EquivChar2.nonempty_iso (h2 : (2 : F) = 0) {c₁ c₂ : CatalogChar2 F} (h : EquivChar2 c₁ c₂) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg c₁.matrix) (StructConst2Alg c₂.matrix)) := by
  cases c₁ <;> cases c₂ <;> simp only [EquivChar2] at h
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · subst h; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rcases h with ⟨rfl, rfl, a, ha, rfl⟩; exact iso_matA3_2_sq _ _ _ a ha
  · rcases h with ⟨rfl, rfl, a, rfl⟩; exact iso_matA4_2_shift h2 _ _ _ a
  · rcases h with ⟨rfl, rfl⟩; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rcases h with ⟨rfl, a, ha, rfl⟩; exact iso_matA6_2_sq _ _ a ha
  · rcases h with ⟨rfl, a, rfl⟩; exact iso_matA7_2_shift h2 _ _ a
  · rename_i β₁ hβ₁ β₁' _
    rcases h with rfl | ⟨a, rfl⟩
    · exact ⟨NonUnitalAlgEquiv.refl F _⟩
    · exact iso_matA8_2_prime h2 hβ₁ a
  · rename_i β₁ hβ₁0 _ β₁' _ _
    rcases h with ⟨a, ha, rfl | rfl⟩
    · exact iso_matA9_2_cube β₁ a ha
    · exact iso_matA9_2_inv β₁ a hβ₁0 ha
  · rcases h with ⟨a, rfl⟩; exact iso_matA10_2_shift h2 _ a
  · rcases h with ⟨a, b, hb, rfl⟩; exact iso_matA11_2_aff h2 _ a b hb
  · exact ⟨NonUnitalAlgEquiv.refl F _⟩

end CharacteristicTwo

section CharacteristicThree

/-! ### 3. Structure constant families for $\mathrm{Char}(\mathbb{F}) = 3$ (Theorem 3) -/

/-- Algebra $A_{12,3}$ in Theorem 3. -/
@[expose] def matA12_3 (F : Type*) [Field F] : StructConst2 F :=
  ⟨1, 0, 0, 0, 1, -1, -1, 0⟩

/-- Algebra $A_{13,3}$ in Theorem 3. -/
@[expose] def matA13_3 (F : Type*) [Field F] : StructConst2 F :=
  ⟨0, 0, 0, 0, 1, 0, 0, 0⟩

variable {F : Type*} [Field F]

/-- Family $A_{1,3}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$ in Theorem 3. -/
@[expose] def matA1_3 (α₁ α₂ α₄ β₁ : F) : StructConst2 F :=
  ⟨α₁, α₂, α₂ + 1, α₄, β₁, -α₁, 1 - α₁, -α₂⟩

/-- Family $A_{2,3}(\alpha_1, \alpha_4, \beta_2)$ ($\alpha_4 \neq 0$) in Theorem 3. -/
@[expose] def matA2_3 (α₁ α₄ β₂ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, α₄, 1, β₂, 1 - α₁, 0⟩

/-- Family $A_{3,3}(\alpha_1, \alpha_4, \beta_2)$ in Theorem 3. -/
@[expose] def matA3_3 (α₁ α₄ β₂ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, α₄, 0, β₂, 1 - α₁, 0⟩

/-- Family $A_{4,3}(\beta_1, \beta_2)$ in Theorem 3. -/
@[expose] def matA4_3 (β₁ β₂ : F) : StructConst2 F :=
  ⟨0, 1, 1, 0, β₁, β₂, 1, -1⟩

/-- Family $A_{5,3}(\alpha_1)$ in Theorem 3. -/
@[expose] def matA5_3 (α₁ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, 0, 1, 2 * α₁ - 1, 1 - α₁, 0⟩

/-- Family $A_{6,3}(\alpha_1, \alpha_4)$ ($\alpha_4 \neq 0$) in Theorem 3. -/
@[expose] def matA6_3 (α₁ α₄ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, α₄, 1, 1 - α₁, -α₁, 0⟩

/-- Family $A_{7,3}(\alpha_1, \alpha_4)$ in Theorem 3. -/
@[expose] def matA7_3 (α₁ α₄ : F) : StructConst2 F :=
  ⟨α₁, 0, 0, α₄, 0, 1 - α₁, -α₁, 0⟩

/-- Family $A_{8,3}(\beta_1)$ in Theorem 3. -/
@[expose] def matA8_3 (β₁ : F) : StructConst2 F :=
  ⟨0, 1, 1, 0, β₁, 1, 0, -1⟩

/-- Family $A_{9,3}(\beta_1)$ in Theorem 3. -/
@[expose] def matA9_3 (β₁ : F) : StructConst2 F :=
  ⟨0, 1, 1, 1, β₁, 0, 0, -1⟩

/-- Family $A_{10,3}(\beta_1)$ ($\beta_1 \neq 0$) in Theorem 3. -/
@[expose] def matA10_3 (β₁ : F) : StructConst2 F :=
  ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩

/-- Family $A_{11,3}(\beta_1)$ in Theorem 3. -/
@[expose] def matA11_3 (β₁ : F) : StructConst2 F :=
  ⟨0, 1, 1, 0, β₁, 0, 0, -1⟩

/-- Rational transformation $\beta_1'(t)$ in Theorem 3 for $A_{9,3}(\beta_1)$. -/
@[expose] def beta1Prime3 (β₁ t : F) : F :=
  (β₁ ^ 2 * t ^ 3 + β₁ - 2) ^ 2 / (β₁ * t ^ 2 + β₁ * t + 1) ^ 3

/-- No-root condition on $\beta_1$ for $A_{9,3}(\beta_1)$ in Theorem 3. -/
@[expose] def NoRootA9_3 (β₁ : F) : Prop :=
  ∀ t : F, (β₁ - t ^ 3) * (β₁ * t ^ 2 + β₁ * t + 1) * (β₁ ^ 2 * t ^ 3 + β₁ - 2) ≠ 0

/-- No-root condition on $\beta_1$ for $A_{10,3}(\beta_1)$ in Theorem 3. -/
@[expose] def NoRootA10_3 (β₁ : F) : Prop :=
  ∀ t : F, β₁ - t ^ 3 ≠ 0

theorem iso_matA3_3_sq (α₁ α₄ β₂ a : F) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA3_3 α₁ α₄ β₂))
      (StructConst2Alg (matA3_3 α₁ (a ^ 2 * α₄) β₂))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨1, 0, 0, a, by simpa using ha, ?_⟩
  simp only [matA3_3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem iso_matA7_3_sq (α₁ α₄ a : F) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA7_3 α₁ α₄))
      (StructConst2Alg (matA7_3 α₁ (a ^ 2 * α₄)))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨1, 0, 0, a, by simpa using ha, ?_⟩
  simp only [matA7_3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem iso_matA9_3_prime (h3 : (3 : F) = 0) {β₁ : F} (hβ₁ : NoRootA9_3 β₁) (a : F) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA9_3 β₁))
      (StructConst2Alg (matA9_3 (beta1Prime3 β₁ a)))) := by
  have ha := hβ₁ a
  have hD : β₁ * a ^ 2 + β₁ * a + 1 ≠ 0 := fun h ↦ ha (by simp [h])
  have hN : β₁ ^ 2 * a ^ 3 + β₁ - 2 ≠ 0 := fun h ↦ ha (by simp [h])
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  simp only [matA9_3, beta1Prime3]
  generalize hD_eq : β₁ * a ^ 2 + β₁ * a + 1 = D at hD ⊢
  generalize hN_eq : β₁ ^ 2 * a ^ 3 + β₁ - 2 = N at hN ⊢
  refine ⟨a * (N / D ^ 2), N / D ^ 2, (2 * a + 1) / D, (β₁ * a ^ 2 - 1) / D, ?_, ?_⟩
  · intro hdet
    have hdet' : N * (β₁ * a ^ 3 - 1) / D ^ 3 = 0 := by
      field_simp [hD] at hdet ⊢
      linear_combination hdet + a * N * h3
    rcases div_eq_zero_iff.mp hdet' with hnum | hden
    · rcases mul_eq_zero.mp hnum with h1 | h2'
      · exact hN h1
      · have ha0 : a ≠ 0 := by rintro rfl; simp at h2'
        have hinv : β₁ - a⁻¹ ^ 3 = 0 := by
          field_simp [ha0]
          linear_combination h2'
        exact hβ₁ a⁻¹ (by simp only [hinv, zero_mul])
    · exact pow_ne_zero 3 hD hden
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]; ring
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]; ring
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]; ring
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]; ring
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]; ring
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]; ring
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]
      linear_combination -(a ^ 2 * β₁ + 2 * a ^ 3 * β₁) * h3
    · field_simp [hD]; rw [← hN_eq, ← hD_eq]
      linear_combination -(a * β₁ + 2 * a ^ 2 * β₁) * h3

theorem iso_matA10_3_cube (β₁ a : F) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA10_3 β₁))
      (StructConst2Alg (matA10_3 (a ^ 3 * β₁)))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨a ^ 2, 0, 0, a, by simp [ha], ?_⟩
  simp only [matA10_3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem iso_matA10_3_inv (β₁ a : F) (hβ₁ : β₁ ≠ 0) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA10_3 β₁))
      (StructConst2Alg (matA10_3 (a ^ 3 * β₁⁻¹)))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨0, a ^ 2 * β₁⁻¹, a * β₁⁻¹, 0, ?_, ?_⟩
  · simp [ha, hβ₁]
  · simp only [matA10_3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · field_simp [hβ₁]
      ring

theorem iso_matA11_3_sq (β₁ a : F) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA11_3 β₁))
      (StructConst2Alg (matA11_3 (a ^ 2 * β₁)))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨a, 0, 0, 1, by simpa using ha, ?_⟩
  simp only [matA11_3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Canonical catalog of normal forms in Theorem 3 ($\mathrm{Char}(F) = 3$). -/
inductive CatalogChar3 (K : Type*) [Field K] where
  | a1 (α₁ α₂ α₄ β₁ : K)
  | a2 (α₁ α₄ β₂ : K) (hα₄ : α₄ ≠ 0)
  | a3 (α₁ α₄ β₂ : K)
  | a4 (β₁ β₂ : K)
  | a5 (α₁ : K)
  | a6 (α₁ α₄ : K) (hα₄ : α₄ ≠ 0)
  | a7 (α₁ α₄ : K)
  | a8 (β₁ : K)
  | a9 (β₁ : K) (hβ₁ : NoRootA9_3 β₁)
  | a10 (β₁ : K) (hβ₁0 : β₁ ≠ 0) (hβ₁ : NoRootA10_3 β₁)
  | a11 (β₁ : K)
  | a12
  | a13

/-- Structure constant matrix associated to a catalog entry in Theorem 3. -/
@[expose] def CatalogChar3.matrix : CatalogChar3 F → StructConst2 F
  | .a1 α₁ α₂ α₄ β₁ => matA1_3 α₁ α₂ α₄ β₁
  | .a2 α₁ α₄ β₂ _ => matA2_3 α₁ α₄ β₂
  | .a3 α₁ α₄ β₂ => matA3_3 α₁ α₄ β₂
  | .a4 β₁ β₂ => matA4_3 β₁ β₂
  | .a5 α₁ => matA5_3 α₁
  | .a6 α₁ α₄ _ => matA6_3 α₁ α₄
  | .a7 α₁ α₄ => matA7_3 α₁ α₄
  | .a8 β₁ => matA8_3 β₁
  | .a9 β₁ _ => matA9_3 β₁
  | .a10 β₁ _ _ => matA10_3 β₁
  | .a11 β₁ => matA11_3 β₁
  | .a12 => matA12_3 F
  | .a13 => matA13_3 F

/-- Parameter equivalence relation listed in Theorem 3. -/
@[expose] def EquivChar3 : CatalogChar3 F → CatalogChar3 F → Prop
  | .a1 α₁ α₂ α₄ β₁, .a1 α₁' α₂' α₄' β₁' =>
      α₁ = α₁' ∧ α₂ = α₂' ∧ α₄ = α₄' ∧ β₁ = β₁'
  | .a2 α₁ α₄ β₂ _, .a2 α₁' α₄' β₂' _ =>
      α₁ = α₁' ∧ α₄ = α₄' ∧ β₂ = β₂'
  | .a3 α₁ α₄ β₂, .a3 α₁' α₄' β₂' =>
      α₁ = α₁' ∧ β₂ = β₂' ∧ ∃ a : F, a ≠ 0 ∧ α₄' = a ^ 2 * α₄
  | .a4 β₁ β₂, .a4 β₁' β₂' =>
      β₁ = β₁' ∧ β₂ = β₂'
  | .a5 α₁, .a5 α₁' =>
      α₁ = α₁'
  | .a6 α₁ α₄ _, .a6 α₁' α₄' _ =>
      α₁ = α₁' ∧ α₄ = α₄'
  | .a7 α₁ α₄, .a7 α₁' α₄' =>
      α₁ = α₁' ∧ ∃ a : F, a ≠ 0 ∧ α₄' = a ^ 2 * α₄
  | .a8 β₁, .a8 β₁' =>
      β₁ = β₁'
  | .a9 β₁ _, .a9 β₁' _ =>
      β₁' = β₁ ∨ ∃ a : F, β₁' = beta1Prime3 β₁ a
  | .a10 β₁ _ _, .a10 β₁' _ _ =>
      ∃ a : F, a ≠ 0 ∧ (β₁' = a ^ 3 * β₁ ∨ β₁' = a ^ 3 * β₁⁻¹)
  | .a11 β₁, .a11 β₁' =>
      ∃ a : F, a ≠ 0 ∧ β₁' = a ^ 2 * β₁
  | .a12, .a12 => True
  | .a13, .a13 => True
  | _, _ => False

theorem CatalogChar3.nontrivialMul (c : CatalogChar3 F) :
    ∃ x y : StructConst2Alg c.matrix, x * y ≠ 0 := by
  rw [StructConst2Alg.nontrivialMul_iff]
  cases c with
  | a1 _ _ _ _ =>
    intro h
    have h1 := congrArg StructConst2.a₂ h
    have h2 := congrArg StructConst2.a₃ h
    simp only [CatalogChar3.matrix, matA1_3, StructConst2.zero_a₂, StructConst2.zero_a₃] at h1 h2
    exact one_ne_zero (by linear_combination h2 - h1 : (1 : F) = 0)
  | a2 _ _ _ _ | a5 _ | a6 _ _ _ | a12 | a13 =>
    intro h
    have h1 := congrArg StructConst2.b₁ h
    simp [CatalogChar3.matrix, matA2_3, matA5_3, matA6_3, matA12_3, matA13_3] at h1
  | a3 α₁ _ β₂ =>
    intro h
    have h1 := congrArg StructConst2.a₁ h
    have h2 := congrArg StructConst2.b₃ h
    simp only [CatalogChar3.matrix, matA3_3, StructConst2.zero_a₁, StructConst2.zero_b₃] at h1 h2
    exact one_ne_zero (by linear_combination h1 + h2 : (1 : F) = 0)
  | a4 _ _ | a8 _ | a9 _ _ | a11 _ =>
    intro h
    have h1 := congrArg StructConst2.a₂ h
    simp [CatalogChar3.matrix, matA4_3, matA8_3, matA9_3, matA11_3] at h1
  | a7 α₁ _ =>
    intro h
    have h1 := congrArg StructConst2.a₁ h
    have h2 := congrArg StructConst2.b₂ h
    simp only [CatalogChar3.matrix, matA7_3, StructConst2.zero_a₁, StructConst2.zero_b₂] at h1 h2
    exact one_ne_zero (by linear_combination h1 + h2 : (1 : F) = 0)
  | a10 _ _ _ =>
    intro h
    have h1 := congrArg StructConst2.a₄ h
    simp [CatalogChar3.matrix, matA10_3] at h1

theorem EquivChar3.nonempty_iso (h3 : (3 : F) = 0) {c₁ c₂ : CatalogChar3 F} (h : EquivChar3 c₁ c₂) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg c₁.matrix) (StructConst2Alg c₂.matrix)) := by
  cases c₁ <;> cases c₂ <;> simp only [EquivChar3] at h
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rcases h with ⟨rfl, rfl, a, ha, rfl⟩; exact iso_matA3_3_sq _ _ _ a ha
  · rcases h with ⟨rfl, rfl⟩; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · subst h; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rcases h with ⟨rfl, a, ha, rfl⟩; exact iso_matA7_3_sq _ _ a ha
  · subst h; exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · rename_i β₁ hβ₁ β₁' _
    rcases h with rfl | ⟨a, rfl⟩
    · exact ⟨NonUnitalAlgEquiv.refl F _⟩
    · exact iso_matA9_3_prime h3 hβ₁ a
  · rename_i β₁ hβ₁0 _ β₁' _ _
    rcases h with ⟨a, ha, rfl | rfl⟩
    · exact iso_matA10_3_cube β₁ a ha
    · exact iso_matA10_3_inv β₁ a hβ₁0 ha
  · rcases h with ⟨a, ha, rfl⟩; exact iso_matA11_3_sq _ a ha
  · exact ⟨NonUnitalAlgEquiv.refl F _⟩
  · exact ⟨NonUnitalAlgEquiv.refl F _⟩

end CharacteristicThree

end Papers.arxiv_2304_00491
