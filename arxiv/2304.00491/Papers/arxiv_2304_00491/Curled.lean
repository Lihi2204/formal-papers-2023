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

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2304_00491.GeneralClassificationChar0
public import Papers.arxiv_2304_00491.GeneralClassificationChar2
public import Papers.arxiv_2304_00491.GeneralClassificationChar3

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Curled and Endo-Commutative Curled Algebras

Formalizes Sections 4 and 5 of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`, lines 1071–1418)
under standard Lean axioms:
- Definition 2 (`NonAssocRing.IsCurled`) and zeropotent algebras (`NonAssocRing.IsZeropotent`).
- **Theorems 7–10**: complete classification of non-trivial two-dimensional curled algebras over
  an arbitrary field `F` across all characteristic regimes (`Char(F) ≠ 2, 3`; `F ≄ ZMod 2` with
  `Char(F) = 2`; `F = ZMod 2`; and `Char(F) = 3`), including the repaired 9-class list over
  `ZMod 2` in Theorem 9 and a formal counterexample (`counterexample_theorem9_omitted_A1_2_zero`)
  showing that `A_{1,2}(0, 0, 0, 0)` is curled and omitted from the printed 8-class list.
- **Theorems 11–14**: complete classification of non-trivial two-dimensional endo-commutative
  curled algebras over an arbitrary field `F` across all characteristic regimes, including
  explicit reconciliation lemmas `not_iso_matA4_2_000_010` and `not_iso_matA4_2_100_110` for the
  printed matrices and labels in Theorem 13.
-/

public section

namespace Papers.arxiv_2304_00491

open NonAssocRing

section MatrixEquations

private theorem matA1_eq {K : Type*} [Field K] (α₁ α₂ α₄ β₁ : K) :
    matA1 α₁ α₂ α₄ β₁ = ⟨α₁, α₂, 1 + α₂, α₄, β₁, -α₁, 1 - α₁, -α₂⟩ := rfl

private theorem matA3_eq {K : Type*} [Field K] (α₁ α₄ β₂ : K) :
    matA3 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 0, β₂, 1 - α₁, 0⟩ := rfl

private theorem matA4_eq {K : Type*} [Field K] (β₁ β₂ : K) :
    matA4 β₁ β₂ = ⟨0, 1, 1, 0, β₁, β₂, 1, -1⟩ := rfl

private theorem matA7_eq {K : Type*} [Field K] (α₁ α₄ : K) :
    matA7 α₁ α₄ = ⟨α₁, 0, 0, α₄, 0, 1 - α₁, -α₁, 0⟩ := rfl

private theorem matA8_eq {K : Type*} [Field K] (β₁ : K) :
    matA8 β₁ = ⟨0, 1, 1, 0, β₁, 1, 0, -1⟩ := rfl

private theorem matA12_eq {K : Type*} [Field K] (β₁ : K) :
    matA12 β₁ = ⟨0, 1, 1, 0, β₁, 0, 0, -1⟩ := rfl

private theorem matA1_2_eq {K : Type*} [Field K] (α₁ α₂ α₄ β₁ : K) :
    matA1_2 α₁ α₂ α₄ β₁ = ⟨α₁, α₂, 1 + α₂, α₄, β₁, α₁, 1 + α₁, α₂⟩ := rfl

private theorem matA3_2_eq {K : Type*} [Field K] (α₁ α₄ β₂ : K) :
    matA3_2 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 0, β₂, 1 + α₁, 0⟩ := rfl

private theorem matA4_2_eq {K : Type*} [Field K] (α₁ β₁ β₂ : K) :
    matA4_2 α₁ β₁ β₂ = ⟨α₁, 1, 1, 0, β₁, β₂, 1 + α₁, 1⟩ := rfl

private theorem matA6_2_eq {K : Type*} [Field K] (α₁ α₄ : K) :
    matA6_2 α₁ α₄ = ⟨α₁, 0, 0, α₄, 0, 1 + α₁, α₁, 0⟩ := rfl

private theorem matA7_2_eq {K : Type*} [Field K] (α₁ β₁ : K) :
    matA7_2 α₁ β₁ = ⟨α₁, 1, 1, 0, β₁, 1 + α₁, α₁, 1⟩ := rfl

private theorem matA10_2_eq {K : Type*} [Field K] (β₁ : K) :
    matA10_2 β₁ = ⟨1, 1, 1, 0, β₁, 1, 1, 1⟩ := rfl

private theorem matA11_2_eq {K : Type*} [Field K] (β₁ : K) :
    matA11_2 β₁ = ⟨0, 1, 1, 0, β₁, 0, 0, 1⟩ := rfl

private theorem matA1_3_eq {K : Type*} [Field K] (α₁ α₂ α₄ β₁ : K) :
    matA1_3 α₁ α₂ α₄ β₁ = ⟨α₁, α₂, α₂ + 1, α₄, β₁, -α₁, 1 - α₁, -α₂⟩ := rfl

private theorem matA3_3_eq {K : Type*} [Field K] (α₁ α₄ β₂ : K) :
    matA3_3 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 0, β₂, 1 - α₁, 0⟩ := rfl

private theorem matA4_3_eq {K : Type*} [Field K] (β₁ β₂ : K) :
    matA4_3 β₁ β₂ = ⟨0, 1, 1, 0, β₁, β₂, 1, -1⟩ := rfl

private theorem matA7_3_eq {K : Type*} [Field K] (α₁ α₄ : K) :
    matA7_3 α₁ α₄ = ⟨α₁, 0, 0, α₄, 0, 1 - α₁, -α₁, 0⟩ := rfl

private theorem matA8_3_eq {K : Type*} [Field K] (β₁ : K) :
    matA8_3 β₁ = ⟨0, 1, 1, 0, β₁, 1, 0, -1⟩ := rfl

private theorem matA11_3_eq {K : Type*} [Field K] (β₁ : K) :
    matA11_3 β₁ = ⟨0, 1, 1, 0, β₁, 0, 0, -1⟩ := rfl

end MatrixEquations

/-! ### 1. Curled algebras for $\mathrm{Char}(\mathbb{F}) \neq 2, 3$ (Theorem 7) -/

/-- Canonical normal-form catalog of non-trivial two-dimensional curled algebras over a field `K`
with $\mathrm{Char}(K) \neq 2, 3$ (Theorem 7). -/
inductive CurledCatalogChar0 (K : Type*) [Field K] where
  | a1Special
  | a3Param (α₁ : K)
  | a7Special

/-- Structure constant matrix associated to an entry of `CurledCatalogChar0`. -/
@[expose]
def CurledCatalogChar0.matrix {K : Type*} [Field K] : CurledCatalogChar0 K → StructConst2 K
  | .a1Special => matA1 (3 : K)⁻¹ (-(3 : K)⁻¹) 0 0
  | .a3Param α₁ => matA3 α₁ 0 (2 * α₁ - 1)
  | .a7Special => matA7 (3 : K)⁻¹ 0

private def CurledCatalogChar0.toCatalog {K : Type*} [Field K] :
    CurledCatalogChar0 K → CatalogChar0 K
  | .a1Special => .a1 (3 : K)⁻¹ (-(3 : K)⁻¹) 0 0
  | .a3Param α₁ => .a3 α₁ 0 (2 * α₁ - 1)
  | .a7Special => .a7 (3 : K)⁻¹ 0

private theorem CurledCatalogChar0.toCatalog_matrix {K : Type*} [Field K]
    (c : CurledCatalogChar0 K) : c.toCatalog.matrix = c.matrix := by
  cases c <;> rfl

private theorem CurledCatalogChar0.eq_of_equivChar0 {K : Type*} [Field K]
    {c₁ c₂ : CurledCatalogChar0 K} (h : EquivChar0 c₁.toCatalog c₂.toCatalog) : c₁ = c₂ := by
  cases c₁ <;> cases c₂
  all_goals first | rfl | exact False.elim h | (rcases h with ⟨rfl, _⟩; rfl)

private theorem CurledCatalogChar0.isCurled {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (c : CurledCatalogChar0 F) :
    IsCurled F (StructConst2Alg c.matrix) := by
  have hc : ∃ x : F, x ≠ 0 ∧ x ≠ 1 :=
    ⟨2, h2, fun h ↦ one_ne_zero (by linear_combination h : (1 : F) = 0)⟩
  have h3inv : (3 : F) * (3 : F)⁻¹ = 1 := mul_inv_cancel₀ h3
  rw [StructConst2Alg.isCurled_iff_of_exists_ne_zero_one hc]
  cases c with
  | a1Special =>
    rw [show CurledCatalogChar0.matrix (K := F) .a1Special =
      matA1 (3 : F)⁻¹ (-(3 : F)⁻¹) 0 0 from rfl, matA1_eq]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> linear_combination h3inv
  | a3Param α₁ =>
    rw [show CurledCatalogChar0.matrix (K := F) (.a3Param α₁) =
      matA3 α₁ 0 (2 * α₁ - 1) from rfl, matA3_eq]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> ring
  | a7Special =>
    rw [show CurledCatalogChar0.matrix (K := F) .a7Special =
      matA7 (3 : F)⁻¹ 0 from rfl, matA7_eq]
    refine ⟨rfl, rfl, by linear_combination h3inv, by ring⟩

private theorem exists_curledCatalogChar0_of_catalog {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (c₀ : CatalogChar0 F)
    (hcurled : IsCurled F (StructConst2Alg c₀.matrix)) :
    ∃ c : CurledCatalogChar0 F, c₀ = c.toCatalog := by
  have hc : ∃ x : F, x ≠ 0 ∧ x ≠ 1 :=
    ⟨2, h2, fun h ↦ one_ne_zero (by linear_combination h : (1 : F) = 0)⟩
  rw [StructConst2Alg.isCurled_iff_of_exists_ne_zero_one hc] at hcurled
  rcases hcurled with ⟨ha4, hb1, ha1, hb4⟩
  have h3inv : (3 : F) * (3 : F)⁻¹ = 1 := mul_inv_cancel₀ h3
  cases c₀ with
  | a1 α₁ α₂ α₄ β₁ =>
    rw [show (CatalogChar0.a1 α₁ α₂ α₄ β₁).matrix = matA1 α₁ α₂ α₄ β₁ from rfl,
      matA1_eq] at ha4 hb1 ha1 hb4
    dsimp only at ha4 hb1 ha1 hb4
    subst ha4 hb1
    have hα₁ : α₁ = (3 : F)⁻¹ :=
      mul_left_cancel₀ h3 (by linear_combination ha1 - h3inv)
    have hα₂ : α₂ = -(3 : F)⁻¹ :=
      mul_left_cancel₀ h3 (by linear_combination -hb4 + h3inv)
    subst hα₁ hα₂
    exact ⟨.a1Special, rfl⟩
  | a2 _ _ _ _ | a5 _ | a6 _ _ _ | a9 | a13 =>
    exact absurd hb1 one_ne_zero
  | a3 α₁ α₄ β₂ =>
    rw [show (CatalogChar0.a3 α₁ α₄ β₂).matrix = matA3 α₁ α₄ β₂ from rfl,
      matA3_eq] at ha4 ha1
    dsimp only at ha4 ha1
    subst ha4
    have hβ₂ : β₂ = 2 * α₁ - 1 := by linear_combination -ha1
    subst hβ₂
    exact ⟨.a3Param α₁, rfl⟩
  | a4 _ _ =>
    rw [show (CatalogChar0.a4 _ _).matrix = matA4 _ _ from rfl, matA4_eq] at hb4
    dsimp only at hb4
    exact absurd (by linear_combination -hb4 : (3 : F) = 0) h3
  | a7 α₁ α₄ =>
    rw [show (CatalogChar0.a7 α₁ α₄).matrix = matA7 α₁ α₄ from rfl, matA7_eq] at ha4 ha1
    dsimp only at ha4 ha1
    subst ha4
    have hα₁ : α₁ = (3 : F)⁻¹ :=
      mul_left_cancel₀ h3 (by linear_combination ha1 - h3inv)
    subst hα₁
    exact ⟨.a7Special, rfl⟩
  | a8 _ =>
    rw [show (CatalogChar0.a8 _).matrix = matA8 _ from rfl, matA8_eq] at hb4
    dsimp only at hb4
    exact absurd (by linear_combination -hb4 : (3 : F) = 0) h3
  | a10 _ _ | a11 _ _ _ =>
    exact absurd ha4 one_ne_zero
  | a12 _ =>
    rw [show (CatalogChar0.a12 _).matrix = matA12 _ from rfl, matA12_eq] at hb4
    dsimp only at hb4
    exact absurd (by linear_combination -hb4 : (3 : F) = 0) h3

/-- **Theorem 7** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`, Section 4): classification of
non-trivial two-dimensional curled algebras over an arbitrary field `F` with
$\mathrm{Char}(\mathbb{F}) \neq 2, 3$, and identification of the unique zeropotent member. -/
theorem classification_curled_char_ne_two_three {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    (IsCurled F A ↔ ∃! c : CurledCatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c.matrix))) ∧
    (∀ c : CurledCatalogChar0 F,
      IsZeropotent (StructConst2Alg c.matrix) ↔ c = .a3Param 0) := by
  have h3inv_ne : (3 : F)⁻¹ ≠ 0 := inv_ne_zero h3
  refine ⟨?_, ?_⟩
  · constructor
    · intro hcurled
      obtain ⟨⟨c₀, ⟨e₀⟩⟩, huniq⟩ := classification_char_ne_two_three h2 h3 A hdim hnontriv
      have hc₀_curled : IsCurled F (StructConst2Alg c₀.matrix) :=
        (isCurled_iff_of_nonUnitalAlgEquiv e₀).mp hcurled
      obtain ⟨c, rfl⟩ := exists_curledCatalogChar0_of_catalog h2 h3 c₀ hc₀_curled
      rw [CurledCatalogChar0.toCatalog_matrix] at e₀
      refine ⟨c, ⟨e₀⟩, fun c' ⟨e'⟩ ↦ ?_⟩
      rw [← CurledCatalogChar0.toCatalog_matrix] at e₀ e'
      exact CurledCatalogChar0.eq_of_equivChar0 (huniq c'.toCatalog c.toCatalog ⟨e'⟩ ⟨e₀⟩)
    · rintro ⟨c, ⟨e⟩, _⟩
      exact (isCurled_iff_of_nonUnitalAlgEquiv e).mpr (c.isCurled h2 h3)
  · intro c
    rw [StructConst2Alg.isZeropotent_iff]
    cases c with
    | a1Special =>
      rw [show CurledCatalogChar0.matrix (K := F) .a1Special =
        matA1 (3 : F)⁻¹ (-(3 : F)⁻¹) 0 0 from rfl, matA1_eq]
      simp [h3inv_ne]
    | a3Param α₁ =>
      rw [show CurledCatalogChar0.matrix (K := F) (.a3Param α₁) =
        matA3 α₁ 0 (2 * α₁ - 1) from rfl, matA3_eq]
      dsimp only
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · intro h; cases h; refine ⟨rfl, ?_, rfl, rfl, ?_, rfl⟩ <;> ring
    | a7Special =>
      rw [show CurledCatalogChar0.matrix (K := F) .a7Special =
        matA7 (3 : F)⁻¹ 0 from rfl, matA7_eq]
      simp [h3inv_ne]

/-! ### 2. Curled algebras for $\mathbb{F} \not\simeq \mathbb{Z}_2$ (Theorem 8) -/

/-- Canonical normal-form catalog of non-trivial two-dimensional curled algebras over a field `K`
of characteristic `2` with `K ≄ ZMod 2` (Theorem 8). -/
inductive CurledCatalogChar2 (K : Type*) [Field K] where
  | a1Special
  | a3Param (α₁ : K)
  | a6Special

/-- Structure constant matrix associated to an entry of `CurledCatalogChar2`. -/
@[expose]
def CurledCatalogChar2.matrix {K : Type*} [Field K] : CurledCatalogChar2 K → StructConst2 K
  | .a1Special => matA1_2 1 1 0 0
  | .a3Param α₁ => matA3_2 α₁ 0 1
  | .a6Special => matA6_2 1 0

private def CurledCatalogChar2.toCatalog {K : Type*} [Field K] :
    CurledCatalogChar2 K → CatalogChar2 K
  | .a1Special => .a1 1 1 0 0
  | .a3Param α₁ => .a3 α₁ 0 1
  | .a6Special => .a6 1 0

private theorem CurledCatalogChar2.toCatalog_matrix {K : Type*} [Field K]
    (c : CurledCatalogChar2 K) : c.toCatalog.matrix = c.matrix := by
  cases c <;> rfl

private theorem CurledCatalogChar2.eq_of_equivChar2 {K : Type*} [Field K]
    {c₁ c₂ : CurledCatalogChar2 K} (h : EquivChar2 c₁.toCatalog c₂.toCatalog) : c₁ = c₂ := by
  cases c₁ <;> cases c₂
  all_goals first | rfl | exact False.elim h | (rcases h with ⟨rfl, _⟩; rfl)

private theorem CurledCatalogChar2.isCurled {F : Type*} [Field F]
    (h2 : (2 : F) = 0) (hc : ∃ x : F, x ≠ 0 ∧ x ≠ 1) (c : CurledCatalogChar2 F) :
    IsCurled F (StructConst2Alg c.matrix) := by
  have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  rw [StructConst2Alg.isCurled_iff_of_exists_ne_zero_one hc]
  cases c with
  | a1Special =>
    rw [show CurledCatalogChar2.matrix (K := F) .a1Special =
      matA1_2 1 1 0 0 from rfl, matA1_2_eq]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> linear_combination -h11
  | a3Param α₁ =>
    rw [show CurledCatalogChar2.matrix (K := F) (.a3Param α₁) =
      matA3_2 α₁ 0 1 from rfl, matA3_2_eq]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · linear_combination -h11
    · ring
  | a6Special =>
    rw [show CurledCatalogChar2.matrix (K := F) .a6Special = matA6_2 1 0 from rfl, matA6_2_eq]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · linear_combination -h11
    · ring

private theorem exists_curledCatalogChar2_of_catalog {F : Type*} [Field F]
    (h2 : (2 : F) = 0) (hc : ∃ x : F, x ≠ 0 ∧ x ≠ 1) (c₀ : CatalogChar2 F)
    (hcurled : IsCurled F (StructConst2Alg c₀.matrix)) :
    ∃ c : CurledCatalogChar2 F, c₀ = c.toCatalog := by
  rw [StructConst2Alg.isCurled_iff_of_exists_ne_zero_one hc] at hcurled
  rcases hcurled with ⟨ha4, hb1, ha1, hb4⟩
  cases c₀ with
  | a1 α₁ α₂ α₄ β₁ =>
    rw [show (CatalogChar2.a1 α₁ α₂ α₄ β₁).matrix = matA1_2 α₁ α₂ α₄ β₁ from rfl,
      matA1_2_eq] at ha4 hb1 ha1 hb4
    dsimp only at ha4 hb1 ha1 hb4
    subst ha4 hb1
    have hα₁ : α₁ = 1 := by linear_combination -ha1 - h2
    have hα₂ : α₂ = 1 := by linear_combination -hb4 - h2
    subst hα₁ hα₂
    exact ⟨.a1Special, rfl⟩
  | a2 _ _ _ _ | a2Zero _ | a5 _ _ _ | a5OneZero | a12 =>
    exact absurd hb1 one_ne_zero
  | a3 α₁ α₄ β₂ =>
    rw [show (CatalogChar2.a3 α₁ α₄ β₂).matrix = matA3_2 α₁ α₄ β₂ from rfl,
      matA3_2_eq] at ha4 ha1
    dsimp only at ha4 ha1
    subst ha4
    have hβ₂ : β₂ = 1 := by linear_combination -ha1 - h2
    subst hβ₂
    exact ⟨.a3Param α₁, rfl⟩
  | a4 _ _ _ =>
    rw [show (CatalogChar2.a4 _ _ _).matrix = matA4_2 _ _ _ from rfl, matA4_2_eq] at hb4
    dsimp only at hb4
    exact absurd (by linear_combination hb4 + h2 : (1 : F) = 0) one_ne_zero
  | a6 α₁ α₄ =>
    rw [show (CatalogChar2.a6 α₁ α₄).matrix = matA6_2 α₁ α₄ from rfl, matA6_2_eq] at ha4 ha1
    dsimp only at ha4 ha1
    subst ha4
    have hα₁ : α₁ = 1 := by linear_combination -ha1 - h2
    subst hα₁
    exact ⟨.a6Special, rfl⟩
  | a7 _ _ =>
    rw [show (CatalogChar2.a7 _ _).matrix = matA7_2 _ _ from rfl, matA7_2_eq] at hb4
    dsimp only at hb4
    exact absurd (by linear_combination hb4 + h2 : (1 : F) = 0) one_ne_zero
  | a8 _ _ | a9 _ _ _ =>
    exact absurd ha4 one_ne_zero
  | a10 _ =>
    rw [show (CatalogChar2.a10 _).matrix = matA10_2 _ from rfl, matA10_2_eq] at hb4
    dsimp only at hb4
    exact absurd (by linear_combination hb4 + h2 : (1 : F) = 0) one_ne_zero
  | a11 _ =>
    rw [show (CatalogChar2.a11 _).matrix = matA11_2 _ from rfl, matA11_2_eq] at hb4
    dsimp only at hb4
    exact absurd (by linear_combination hb4 + h2 : (1 : F) = 0) one_ne_zero

/-- **Theorem 8** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`, Section 4): classification of
non-trivial two-dimensional curled algebras over a field `F ≄ ZMod 2` of characteristic `2`, and
identification of the unique zeropotent member. -/
theorem classification_curled_char_eq_two_ne_zmod2 {F : Type*} [Field F]
    (h2 : (2 : F) = 0) (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    (IsCurled F A ↔ ∃! c : CurledCatalogChar2 F,
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c.matrix))) ∧
    (∀ c : CurledCatalogChar2 F,
      IsZeropotent (StructConst2Alg c.matrix) ↔ c = .a3Param 0) := by
  have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  refine ⟨?_, ?_⟩
  · constructor
    · intro hcurled
      obtain ⟨⟨c₀, ⟨e₀⟩⟩, huniq⟩ := classification_char_eq_two h2 A hdim hnontriv
      have hc₀_curled : IsCurled F (StructConst2Alg c₀.matrix) :=
        (isCurled_iff_of_nonUnitalAlgEquiv e₀).mp hcurled
      obtain ⟨c, rfl⟩ := exists_curledCatalogChar2_of_catalog h2 hc c₀ hc₀_curled
      rw [CurledCatalogChar2.toCatalog_matrix] at e₀
      refine ⟨c, ⟨e₀⟩, fun c' ⟨e'⟩ ↦ ?_⟩
      rw [← CurledCatalogChar2.toCatalog_matrix] at e₀ e'
      exact CurledCatalogChar2.eq_of_equivChar2 (huniq c'.toCatalog c.toCatalog ⟨e'⟩ ⟨e₀⟩)
    · rintro ⟨c, ⟨e⟩, _⟩
      exact (isCurled_iff_of_nonUnitalAlgEquiv e).mpr (c.isCurled h2 hc)
  · intro c
    rw [StructConst2Alg.isZeropotent_iff]
    cases c with
    | a1Special =>
      rw [show CurledCatalogChar2.matrix (K := F) .a1Special =
        matA1_2 1 1 0 0 from rfl, matA1_2_eq]
      simp
    | a3Param α₁ =>
      rw [show CurledCatalogChar2.matrix (K := F) (.a3Param α₁) =
        matA3_2 α₁ 0 1 from rfl, matA3_2_eq]
      dsimp only
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · intro h; cases h; refine ⟨rfl, by ring, rfl, rfl, ?_, rfl⟩
        simpa using h11
    | a6Special =>
      rw [show CurledCatalogChar2.matrix (K := F) .a6Special = matA6_2 1 0 from rfl, matA6_2_eq]
      simp

/-! ### 3. Curled algebras over $\mathbb{F} = \mathbb{Z}_2$ (Theorem 9 and Counterexample) -/

/-- Repaired 9-class canonical catalog of non-trivial two-dimensional curled algebras over
`ZMod 2` (Theorem 9 of Asrorov–Bekbaev–Rakhimov, restoring `A_{1,2}(0, 0, 0, 0)`). -/
inductive CurledCatalogZMod2 where
  | a1_0000
  | a1_1100
  | a3_001
  | a3_101
  | a4_000
  | a4_100
  | a6_10
  | a7_00
  | a10_0
  deriving DecidableEq

/-- Structure constant matrix associated to an entry of `CurledCatalogZMod2`. -/
@[expose]
def CurledCatalogZMod2.matrix : CurledCatalogZMod2 → StructConst2 (ZMod 2)
  | .a1_0000 => matA1_2 0 0 0 0
  | .a1_1100 => matA1_2 1 1 0 0
  | .a3_001 => matA3_2 0 0 1
  | .a3_101 => matA3_2 1 0 1
  | .a4_000 => matA4_2 0 0 0
  | .a4_100 => matA4_2 1 0 0
  | .a6_10 => matA6_2 1 0
  | .a7_00 => matA7_2 0 0
  | .a10_0 => matA10_2 0

private def CurledCatalogZMod2.toCatalog : CurledCatalogZMod2 → CatalogChar2 (ZMod 2)
  | .a1_0000 => .a1 0 0 0 0
  | .a1_1100 => .a1 1 1 0 0
  | .a3_001 => .a3 0 0 1
  | .a3_101 => .a3 1 0 1
  | .a4_000 => .a4 0 0 0
  | .a4_100 => .a4 1 0 0
  | .a6_10 => .a6 1 0
  | .a7_00 => .a7 0 0
  | .a10_0 => .a10 0

private theorem CurledCatalogZMod2.toCatalog_matrix (c : CurledCatalogZMod2) :
    c.toCatalog.matrix = c.matrix := by
  cases c <;> rfl

private theorem CurledCatalogZMod2.eq_of_equivChar2 {c₁ c₂ : CurledCatalogZMod2}
    (h : EquivChar2 c₁.toCatalog c₂.toCatalog) : c₁ = c₂ := by
  cases c₁ <;> cases c₂
  all_goals first | rfl | exact False.elim h | (rcases h with ⟨h0, _⟩; cases h0)

private theorem CurledCatalogZMod2.isCurled (c : CurledCatalogZMod2) :
    IsCurled (ZMod 2) (StructConst2Alg c.matrix) := by
  rw [StructConst2Alg.isCurled_iff_zmod2]
  cases c <;> decide

private theorem exists_curledCatalogZMod2_of_catalog (c₀ : CatalogChar2 (ZMod 2))
    (hcurled : IsCurled (ZMod 2) (StructConst2Alg c₀.matrix)) :
    ∃ c : CurledCatalogZMod2, c₀ = c.toCatalog := by
  rw [StructConst2Alg.isCurled_iff_zmod2] at hcurled
  rcases hcurled with ⟨ha4, hb1, hsum⟩
  cases c₀ with
  | a1 α₁ α₂ α₄ β₁ =>
    rw [show (CatalogChar2.a1 α₁ α₂ α₄ β₁).matrix = matA1_2 α₁ α₂ α₄ β₁ from rfl,
      matA1_2_eq] at ha4 hb1 hsum
    dsimp only at ha4 hb1 hsum
    subst ha4 hb1
    fin_cases α₁ <;> fin_cases α₂ <;>
      first | exact absurd hsum (by decide) | exact ⟨.a1_0000, rfl⟩ | exact ⟨.a1_1100, rfl⟩
  | a2 _ _ _ _ | a2Zero _ | a5 _ _ _ | a5OneZero | a12 =>
    exact absurd hb1 one_ne_zero
  | a3 α₁ α₄ β₂ =>
    rw [show (CatalogChar2.a3 α₁ α₄ β₂).matrix = matA3_2 α₁ α₄ β₂ from rfl,
      matA3_2_eq] at ha4 hsum
    dsimp only at ha4 hsum
    subst ha4
    fin_cases α₁ <;> fin_cases β₂ <;>
      first | exact absurd hsum (by decide) | exact ⟨.a3_001, rfl⟩ | exact ⟨.a3_101, rfl⟩
  | a4 α₁ β₁ β₂ =>
    rw [show (CatalogChar2.a4 α₁ β₁ β₂).matrix = matA4_2 α₁ β₁ β₂ from rfl,
      matA4_2_eq] at hb1 hsum
    dsimp only at hb1 hsum
    subst hb1
    fin_cases α₁ <;> fin_cases β₂ <;>
      first | exact absurd hsum (by decide) | exact ⟨.a4_000, rfl⟩ | exact ⟨.a4_100, rfl⟩
  | a6 α₁ α₄ =>
    rw [show (CatalogChar2.a6 α₁ α₄).matrix = matA6_2 α₁ α₄ from rfl,
      matA6_2_eq] at ha4 hsum
    dsimp only at ha4 hsum
    subst ha4
    fin_cases α₁ <;> first | exact absurd hsum (by decide) | exact ⟨.a6_10, rfl⟩
  | a7 α₁ β₁ =>
    rw [show (CatalogChar2.a7 α₁ β₁).matrix = matA7_2 α₁ β₁ from rfl,
      matA7_2_eq] at hb1 hsum
    dsimp only at hb1 hsum
    subst hb1
    fin_cases α₁ <;> first | exact absurd hsum (by decide) | exact ⟨.a7_00, rfl⟩
  | a8 _ _ | a9 _ _ _ =>
    exact absurd ha4 one_ne_zero
  | a10 β₁ =>
    subst hb1
    exact ⟨.a10_0, rfl⟩
  | a11 β₁ =>
    rw [show (CatalogChar2.a11 β₁).matrix = matA11_2 β₁ from rfl, matA11_2_eq] at hsum
    dsimp only at hsum
    fin_cases β₁ <;> exact absurd hsum (by decide)

/-- **Theorem 9** (repaired 9-class statement) of Asrorov–Bekbaev–Rakhimov
(`arXiv:2304.00491v3`, Section 4): complete classification of non-trivial two-dimensional curled
algebras over `ZMod 2`, and identification of the unique zeropotent member `A_{3,2}(0, 0, 1)`. -/
theorem classification_curled_zmod2
    (A : Type*) [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    [IsScalarTower (ZMod 2) A A] [SMulCommClass (ZMod 2) A A] [FiniteDimensional (ZMod 2) A]
    (hdim : Module.finrank (ZMod 2) A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    (IsCurled (ZMod 2) A ↔ ∃! c : CurledCatalogZMod2,
      Nonempty (NonUnitalAlgEquiv (ZMod 2) A (StructConst2Alg c.matrix))) ∧
    (∀ c : CurledCatalogZMod2,
      IsZeropotent (StructConst2Alg c.matrix) ↔ c = .a3_001) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hcurled
      obtain ⟨⟨c₀, ⟨e₀⟩⟩, huniq⟩ := classification_char_eq_two rfl A hdim hnontriv
      have hc₀_curled : IsCurled (ZMod 2) (StructConst2Alg c₀.matrix) :=
        (isCurled_iff_of_nonUnitalAlgEquiv e₀).mp hcurled
      obtain ⟨c, rfl⟩ := exists_curledCatalogZMod2_of_catalog c₀ hc₀_curled
      rw [CurledCatalogZMod2.toCatalog_matrix] at e₀
      refine ⟨c, ⟨e₀⟩, fun c' ⟨e'⟩ ↦ ?_⟩
      rw [← CurledCatalogZMod2.toCatalog_matrix] at e₀ e'
      exact CurledCatalogZMod2.eq_of_equivChar2 (huniq c'.toCatalog c.toCatalog ⟨e'⟩ ⟨e₀⟩)
    · rintro ⟨c, ⟨e⟩, _⟩
      exact (isCurled_iff_of_nonUnitalAlgEquiv e).mpr c.isCurled
  · intro c
    rw [StructConst2Alg.isZeropotent_iff]
    cases c <;> decide

/-- Counterexample showing that the printed 8-class list in Theorem 9 (`arXiv:2304.00491v3`,
lines 1213–1258) omits the curled two-dimensional `ZMod 2`-algebra
`StructConst2Alg (matA1_2 (0 : ZMod 2) 0 0 0)`: it has `finrank = 2`, non-trivial multiplication,
satisfies `IsCurled`, and is non-isomorphic to every other member of `CurledCatalogZMod2`. -/
theorem counterexample_theorem9_omitted_A1_2_zero :
    Module.finrank (ZMod 2) (StructConst2Alg (matA1_2 (0 : ZMod 2) 0 0 0)) = 2 ∧
    (∃ x y : StructConst2Alg (matA1_2 (0 : ZMod 2) 0 0 0), x * y ≠ 0) ∧
    IsCurled (ZMod 2) (StructConst2Alg (matA1_2 (0 : ZMod 2) 0 0 0)) ∧
    ∀ c : CurledCatalogZMod2, c ≠ .a1_0000 →
      IsEmpty (NonUnitalAlgEquiv (ZMod 2)
        (StructConst2Alg (matA1_2 (0 : ZMod 2) 0 0 0))
        (StructConst2Alg c.matrix)) := by
  have hfin : FiniteDimensional (ZMod 2) (StructConst2Alg (matA1_2 (0 : ZMod 2) 0 0 0)) :=
    LinearEquiv.finiteDimensional
      (StructConst2Alg.linearEquiv (M := matA1_2 (0 : ZMod 2) 0 0 0))
  have hdim : Module.finrank (ZMod 2) (StructConst2Alg (matA1_2 (0 : ZMod 2) 0 0 0)) = 2 := by
    rw [← LinearEquiv.finrank_eq
      (StructConst2Alg.linearEquiv (M := matA1_2 (0 : ZMod 2) 0 0 0)),
      Module.finrank_prod, Module.finrank_self]
  have hnontriv : ∃ x y : StructConst2Alg (matA1_2 (0 : ZMod 2) 0 0 0), x * y ≠ 0 :=
    (CurledCatalogZMod2.toCatalog .a1_0000).nontrivialMul
  refine ⟨hdim, hnontriv, CurledCatalogZMod2.isCurled .a1_0000, fun c hc ↦ ⟨fun e ↦ hc ?_⟩⟩
  rw [← c.toCatalog_matrix] at e
  have huniq := (classification_char_eq_two rfl
    (StructConst2Alg (matA1_2 (0 : ZMod 2) 0 0 0)) hdim hnontriv).2
  have heq : EquivChar2
      (CurledCatalogZMod2.toCatalog .a1_0000) (CurledCatalogZMod2.toCatalog c) :=
    huniq _ _ ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩ ⟨e⟩
  exact (CurledCatalogZMod2.eq_of_equivChar2 heq).symm

/-! ### 4. Curled algebras for $\mathrm{Char}(\mathbb{F}) = 3$ (Theorem 10) -/

/-- Canonical normal-form catalog of non-trivial two-dimensional curled algebras over a field `K`
of characteristic `3` (Theorem 10). -/
inductive CurledCatalogChar3 (K : Type*) [Field K] where
  | a3Param (α₁ : K)
  | a4Special
  | a11Special

/-- Structure constant matrix associated to an entry of `CurledCatalogChar3`. -/
@[expose]
def CurledCatalogChar3.matrix {K : Type*} [Field K] : CurledCatalogChar3 K → StructConst2 K
  | .a3Param α₁ => matA3_3 α₁ 0 (2 + 2 * α₁)
  | .a4Special => matA4_3 0 2
  | .a11Special => matA11_3 0

private def CurledCatalogChar3.toCatalog {K : Type*} [Field K] :
    CurledCatalogChar3 K → CatalogChar3 K
  | .a3Param α₁ => .a3 α₁ 0 (2 + 2 * α₁)
  | .a4Special => .a4 0 2
  | .a11Special => .a11 0

private theorem CurledCatalogChar3.toCatalog_matrix {K : Type*} [Field K]
    (c : CurledCatalogChar3 K) : c.toCatalog.matrix = c.matrix := by
  cases c <;> rfl

private theorem CurledCatalogChar3.eq_of_equivChar3 {K : Type*} [Field K]
    {c₁ c₂ : CurledCatalogChar3 K} (h : EquivChar3 c₁.toCatalog c₂.toCatalog) : c₁ = c₂ := by
  cases c₁ <;> cases c₂
  all_goals first | rfl | exact False.elim h | (rcases h with ⟨rfl, _⟩; rfl)

private theorem exists_ne_zero_one_of_char_three {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    ∃ x : F, x ≠ 0 ∧ x ≠ 1 :=
  ⟨2, fun h2 ↦ one_ne_zero (by linear_combination h3 - h2 : (1 : F) = 0),
    fun h21 ↦ one_ne_zero (by linear_combination h21 : (1 : F) = 0)⟩

private theorem CurledCatalogChar3.isCurled {F : Type*} [Field F]
    (h3 : (3 : F) = 0) (c : CurledCatalogChar3 F) :
    IsCurled F (StructConst2Alg c.matrix) := by
  rw [StructConst2Alg.isCurled_iff_of_exists_ne_zero_one (exists_ne_zero_one_of_char_three h3)]
  cases c with
  | a3Param α₁ =>
    rw [show CurledCatalogChar3.matrix (K := F) (.a3Param α₁) =
      matA3_3 α₁ 0 (2 + 2 * α₁) from rfl, matA3_3_eq]
    refine ⟨rfl, rfl, ?_, by ring⟩
    linear_combination -h3
  | a4Special =>
    rw [show CurledCatalogChar3.matrix (K := F) .a4Special = matA4_3 0 2 from rfl, matA4_3_eq]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> linear_combination -h3
  | a11Special =>
    rw [show CurledCatalogChar3.matrix (K := F) .a11Special = matA11_3 0 from rfl, matA11_3_eq]
    refine ⟨rfl, rfl, by ring, ?_⟩
    linear_combination -h3

private theorem exists_curledCatalogChar3_of_catalog {F : Type*} [Field F]
    (h3 : (3 : F) = 0) (c₀ : CatalogChar3 F)
    (hcurled : IsCurled F (StructConst2Alg c₀.matrix)) :
    ∃ c : CurledCatalogChar3 F, c₀ = c.toCatalog := by
  rw [StructConst2Alg.isCurled_iff_of_exists_ne_zero_one
    (exists_ne_zero_one_of_char_three h3)] at hcurled
  rcases hcurled with ⟨ha4, hb1, ha1, _⟩
  cases c₀ with
  | a1 α₁ _ _ _ =>
    rw [show (CatalogChar3.a1 α₁ _ _ _).matrix = matA1_3 α₁ _ _ _ from rfl, matA1_3_eq] at ha1
    dsimp only at ha1
    exact absurd (by linear_combination -ha1 + α₁ * h3 : (1 : F) = 0) one_ne_zero
  | a2 _ _ _ _ | a5 _ | a6 _ _ _ | a12 | a13 =>
    exact absurd hb1 one_ne_zero
  | a3 α₁ α₄ β₂ =>
    rw [show (CatalogChar3.a3 α₁ α₄ β₂).matrix = matA3_3 α₁ α₄ β₂ from rfl,
      matA3_3_eq] at ha4 ha1
    dsimp only at ha4 ha1
    subst ha4
    have hβ₂ : β₂ = 2 + 2 * α₁ := by linear_combination -ha1 - h3
    subst hβ₂
    exact ⟨.a3Param α₁, rfl⟩
  | a4 β₁ β₂ =>
    rw [show (CatalogChar3.a4 β₁ β₂).matrix = matA4_3 β₁ β₂ from rfl, matA4_3_eq] at hb1 ha1
    dsimp only at hb1 ha1
    subst hb1
    have hβ₂ : β₂ = 2 := by linear_combination -ha1 - h3
    subst hβ₂
    exact ⟨.a4Special, rfl⟩
  | a7 α₁ _ =>
    rw [show (CatalogChar3.a7 α₁ _).matrix = matA7_3 α₁ _ from rfl, matA7_3_eq] at ha1
    dsimp only at ha1
    exact absurd (by linear_combination -ha1 + α₁ * h3 : (1 : F) = 0) one_ne_zero
  | a8 _ =>
    rw [show (CatalogChar3.a8 _).matrix = matA8_3 _ from rfl, matA8_3_eq] at ha1
    dsimp only at ha1
    exact absurd (by linear_combination -ha1 : (1 : F) = 0) one_ne_zero
  | a9 _ _ | a10 _ _ _ =>
    exact absurd ha4 one_ne_zero
  | a11 β₁ =>
    subst hb1
    exact ⟨.a11Special, rfl⟩

/-- **Theorem 10** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`, Section 4): classification of
non-trivial two-dimensional curled algebras over an arbitrary field `F` of characteristic `3`, and
identification of the unique zeropotent member `A_{3,3}(0, 0, 2)`. -/
theorem classification_curled_char_eq_three {F : Type*} [Field F]
    (h3 : (3 : F) = 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    (IsCurled F A ↔ ∃! c : CurledCatalogChar3 F,
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c.matrix))) ∧
    (∀ c : CurledCatalogChar3 F,
      IsZeropotent (StructConst2Alg c.matrix) ↔ c = .a3Param 0) := by
  have h2ne : (2 : F) ≠ 0 := fun h2 ↦ one_ne_zero (by linear_combination h3 - h2 : (1 : F) = 0)
  refine ⟨?_, ?_⟩
  · constructor
    · intro hcurled
      obtain ⟨⟨c₀, ⟨e₀⟩⟩, huniq⟩ := classification_char_eq_three h3 A hdim hnontriv
      have hc₀_curled : IsCurled F (StructConst2Alg c₀.matrix) :=
        (isCurled_iff_of_nonUnitalAlgEquiv e₀).mp hcurled
      obtain ⟨c, rfl⟩ := exists_curledCatalogChar3_of_catalog h3 c₀ hc₀_curled
      rw [CurledCatalogChar3.toCatalog_matrix] at e₀
      refine ⟨c, ⟨e₀⟩, fun c' ⟨e'⟩ ↦ ?_⟩
      rw [← CurledCatalogChar3.toCatalog_matrix] at e₀ e'
      exact CurledCatalogChar3.eq_of_equivChar3 (huniq c'.toCatalog c.toCatalog ⟨e'⟩ ⟨e₀⟩)
    · rintro ⟨c, ⟨e⟩, _⟩
      exact (isCurled_iff_of_nonUnitalAlgEquiv e).mpr (c.isCurled h3)
  · intro c
    rw [StructConst2Alg.isZeropotent_iff]
    cases c with
    | a3Param α₁ =>
      rw [show CurledCatalogChar3.matrix (K := F) (.a3Param α₁) =
        matA3_3 α₁ 0 (2 + 2 * α₁) from rfl, matA3_3_eq]
      dsimp only
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · intro h; cases h; refine ⟨rfl, by ring, rfl, rfl, ?_, rfl⟩
        linear_combination h3
    | a4Special =>
      rw [show CurledCatalogChar3.matrix (K := F) .a4Special = matA4_3 0 2 from rfl, matA4_3_eq]
      simp [one_add_one_eq_two, h2ne]
    | a11Special =>
      rw [show CurledCatalogChar3.matrix (K := F) .a11Special = matA11_3 0 from rfl, matA11_3_eq]
      simp [one_add_one_eq_two, h2ne]

/-! ### 5. Endo-commutative curled algebras across all characteristics (Theorems 11–14) -/

private theorem endoCurled_classification_of_curled
    {F : Type*} [Field F]
    {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    {CurledCat EndoCat : Type*}
    {curledMat : CurledCat → StructConst2 F}
    {endoMat : EndoCat → StructConst2 F}
    {zeroCurled : CurledCat} {zeroEndo : EndoCat}
    (toCurled : EndoCat → CurledCat)
    (hinj : Function.Injective toCurled)
    (hmat : ∀ c : EndoCat, curledMat (toCurled c) = endoMat c)
    (hzeroEq : toCurled zeroEndo = zeroCurled)
    (hcurled_iff : IsCurled F A ↔
      ∃! c : CurledCat, Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg (curledMat c))))
    (hzero_iff : ∀ c : CurledCat, IsZeropotent (StructConst2Alg (curledMat c)) ↔ c = zeroCurled)
    (hendo_endocat : ∀ c : EndoCat, IsEndoCommutative (StructConst2Alg (endoMat c)))
    (hcurled_endocat : ∀ c : EndoCat, IsCurled F (StructConst2Alg (endoMat c)))
    (hsplit : ∀ c₀ : CurledCat, IsEndoCommutative (StructConst2Alg (curledMat c₀)) →
      ∃ c : EndoCat, toCurled c = c₀) :
    ((IsEndoCommutative A ∧ IsCurled F A) ↔
      ∃! c : EndoCat, Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg (endoMat c)))) ∧
    (∀ c : EndoCat, IsZeropotent (StructConst2Alg (endoMat c)) ↔ c = zeroEndo) := by
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨hendo, hcurled⟩
      obtain ⟨c₀, ⟨e₀⟩, huniq⟩ := hcurled_iff.mp hcurled
      have hc₀_endo : IsEndoCommutative (StructConst2Alg (curledMat c₀)) :=
        (isEndoCommutative_iff_of_mulEquiv e₀.toMulEquiv).mp hendo
      obtain ⟨c, rfl⟩ := hsplit c₀ hc₀_endo
      rw [hmat c] at e₀
      refine ⟨c, ⟨e₀⟩, fun c' ⟨e'⟩ ↦ ?_⟩
      rw [← hmat c'] at e'
      exact hinj (huniq (toCurled c') ⟨e'⟩)
    · rintro ⟨c, ⟨e⟩, _⟩
      exact ⟨(isEndoCommutative_iff_of_mulEquiv e.toMulEquiv).mpr (hendo_endocat c),
        (isCurled_iff_of_nonUnitalAlgEquiv e).mpr (hcurled_endocat c)⟩
  · intro c
    have h0 := hzero_iff (toCurled c)
    rw [hmat c, ← hzeroEq] at h0
    exact h0.trans ⟨fun h ↦ hinj h, congrArg toCurled⟩

/-- Canonical normal-form catalog of non-trivial two-dimensional endo-commutative curled algebras
over a field `K` with $\mathrm{Char}(K) \neq 2, 3$ (Theorem 11). -/
inductive EndoCurledCatalogChar0 (K : Type*) [Field K] where
  | a3Param (α₁ : K)
  | a7Special

/-- Structure constant matrix associated to an entry of `EndoCurledCatalogChar0`. -/
@[expose]
def EndoCurledCatalogChar0.matrix {K : Type*} [Field K] :
    EndoCurledCatalogChar0 K → StructConst2 K
  | .a3Param α₁ => matA3 α₁ 0 (2 * α₁ - 1)
  | .a7Special => matA7 (3 : K)⁻¹ 0

private def EndoCurledCatalogChar0.toCurled {K : Type*} [Field K] :
    EndoCurledCatalogChar0 K → CurledCatalogChar0 K
  | .a3Param α₁ => .a3Param α₁
  | .a7Special => .a7Special

private theorem EndoCurledCatalogChar0.toCurled_matrix {K : Type*} [Field K]
    (c : EndoCurledCatalogChar0 K) : c.toCurled.matrix = c.matrix := by
  cases c <;> rfl

private theorem EndoCurledCatalogChar0.toCurled_injective {K : Type*} [Field K] :
    Function.Injective (@EndoCurledCatalogChar0.toCurled K _)
  | .a3Param _, .a3Param _, h => by cases h; rfl
  | .a7Special, .a7Special, _ => rfl

private theorem EndoCurledCatalogChar0.isEndoCommutative {F : Type*} [Field F]
    (c : EndoCurledCatalogChar0 F) : IsEndoCommutative (StructConst2Alg c.matrix) := by
  rw [StructConst2Alg.isEndoCommutative_iff_poly]
  cases c with
  | a3Param α₁ =>
    rw [show EndoCurledCatalogChar0.matrix (K := F) (.a3Param α₁) =
      matA3 α₁ 0 (2 * α₁ - 1) from rfl, matA3_eq]
    simp
  | a7Special =>
    rw [show EndoCurledCatalogChar0.matrix (K := F) .a7Special =
      matA7 (3 : F)⁻¹ 0 from rfl, matA7_eq]
    simp

/-- **Theorem 11** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`, Section 5): classification
of non-trivial two-dimensional endo-commutative curled algebras over an arbitrary field `F` with
$\mathrm{Char}(\mathbb{F}) \neq 2, 3$, and identification of the unique zeropotent member. -/
theorem classification_endoCommutative_curled_char_ne_two_three {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    ((IsEndoCommutative A ∧ IsCurled F A) ↔
      ∃! c : EndoCurledCatalogChar0 F,
        Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c.matrix))) ∧
    (∀ c : EndoCurledCatalogChar0 F,
      IsZeropotent (StructConst2Alg c.matrix) ↔ c = .a3Param 0) := by
  obtain ⟨hcurled_iff, hzero_iff⟩ :=
    classification_curled_char_ne_two_three h2 h3 A hdim hnontriv
  have h3inv : (3 : F) * (3 : F)⁻¹ = 1 := mul_inv_cancel₀ h3
  refine endoCurled_classification_of_curled EndoCurledCatalogChar0.toCurled
    EndoCurledCatalogChar0.toCurled_injective EndoCurledCatalogChar0.toCurled_matrix rfl
    hcurled_iff hzero_iff EndoCurledCatalogChar0.isEndoCommutative
    (fun c ↦ by rw [← c.toCurled_matrix]; exact c.toCurled.isCurled h2 h3) ?_
  intro c₀ hc₀_endo
  cases c₀ with
  | a1Special =>
    exfalso
    rw [StructConst2Alg.isEndoCommutative_iff_poly,
      show CurledCatalogChar0.matrix (K := F) .a1Special =
        matA1 (3 : F)⁻¹ (-(3 : F)⁻¹) 0 0 from rfl, matA1_eq] at hc₀_endo
    rcases hc₀_endo with ⟨heq1, _⟩
    dsimp only at heq1
    have h3sq : (3 : F) ^ 2 * (3 : F)⁻¹ ^ 2 = 1 := by
      linear_combination (3 * (3 : F)⁻¹ + 1) * h3inv
    have h9 : (9 : F) * ((3 : F)⁻¹ ^ 2 * (1 + -(3 : F)⁻¹) +
        (3 : F)⁻¹ * -(3 : F)⁻¹ * (1 - (3 : F)⁻¹) +
        (1 + -(3 : F)⁻¹) ^ 2 * 0 + 0 * 0 * (1 - (3 : F)⁻¹) -
        ((3 : F)⁻¹ ^ 2 * -(3 : F)⁻¹ + (-(3 : F)⁻¹) ^ 2 * 0 +
        (3 : F)⁻¹ * (1 + -(3 : F)⁻¹) * -(3 : F)⁻¹ + 0 * 0 * -(3 : F)⁻¹)) = 0 := by
      linear_combination 9 * heq1
    have h9' : (9 : F) * ((3 : F)⁻¹ ^ 2 * (1 + -(3 : F)⁻¹) +
        (3 : F)⁻¹ * -(3 : F)⁻¹ * (1 - (3 : F)⁻¹) +
        (1 + -(3 : F)⁻¹) ^ 2 * 0 + 0 * 0 * (1 - (3 : F)⁻¹) -
        ((3 : F)⁻¹ ^ 2 * -(3 : F)⁻¹ + (-(3 : F)⁻¹) ^ 2 * 0 +
        (3 : F)⁻¹ * (1 + -(3 : F)⁻¹) * -(3 : F)⁻¹ + 0 * 0 * -(3 : F)⁻¹)) = 1 := by
      linear_combination h3sq
    exact one_ne_zero (h9'.symm.trans h9)
  | a3Param α₁ => exact ⟨.a3Param α₁, rfl⟩
  | a7Special => exact ⟨.a7Special, rfl⟩

/-- Canonical normal-form catalog of non-trivial two-dimensional endo-commutative curled algebras
over a field `K` of characteristic `2` with `K ≄ ZMod 2` (Theorem 12). -/
inductive EndoCurledCatalogChar2 (K : Type*) [Field K] where
  | a3Param (α₁ : K)
  | a6Special

/-- Structure constant matrix associated to an entry of `EndoCurledCatalogChar2`. -/
@[expose]
def EndoCurledCatalogChar2.matrix {K : Type*} [Field K] :
    EndoCurledCatalogChar2 K → StructConst2 K
  | .a3Param α₁ => matA3_2 α₁ 0 1
  | .a6Special => matA6_2 1 0

private def EndoCurledCatalogChar2.toCurled {K : Type*} [Field K] :
    EndoCurledCatalogChar2 K → CurledCatalogChar2 K
  | .a3Param α₁ => .a3Param α₁
  | .a6Special => .a6Special

private theorem EndoCurledCatalogChar2.toCurled_matrix {K : Type*} [Field K]
    (c : EndoCurledCatalogChar2 K) : c.toCurled.matrix = c.matrix := by
  cases c <;> rfl

private theorem EndoCurledCatalogChar2.toCurled_injective {K : Type*} [Field K] :
    Function.Injective (@EndoCurledCatalogChar2.toCurled K _)
  | .a3Param _, .a3Param _, h => by cases h; rfl
  | .a6Special, .a6Special, _ => rfl

private theorem EndoCurledCatalogChar2.isEndoCommutative {F : Type*} [Field F]
    (c : EndoCurledCatalogChar2 F) : IsEndoCommutative (StructConst2Alg c.matrix) := by
  rw [StructConst2Alg.isEndoCommutative_iff_poly]
  cases c with
  | a3Param α₁ =>
    rw [show EndoCurledCatalogChar2.matrix (K := F) (.a3Param α₁) =
      matA3_2 α₁ 0 1 from rfl, matA3_2_eq]
    simp
  | a6Special =>
    rw [show EndoCurledCatalogChar2.matrix (K := F) .a6Special = matA6_2 1 0 from rfl, matA6_2_eq]
    simp

/-- **Theorem 12** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`, Section 5): classification
of non-trivial two-dimensional endo-commutative curled algebras over a field `F ≄ ZMod 2` of
characteristic `2`, and identification of the unique zeropotent member. -/
theorem classification_endoCommutative_curled_char_eq_two_ne_zmod2 {F : Type*} [Field F]
    (h2 : (2 : F) = 0) (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    ((IsEndoCommutative A ∧ IsCurled F A) ↔
      ∃! c : EndoCurledCatalogChar2 F,
        Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c.matrix))) ∧
    (∀ c : EndoCurledCatalogChar2 F,
      IsZeropotent (StructConst2Alg c.matrix) ↔ c = .a3Param 0) := by
  obtain ⟨hcurled_iff, hzero_iff⟩ :=
    classification_curled_char_eq_two_ne_zmod2 h2 hc A hdim hnontriv
  refine endoCurled_classification_of_curled EndoCurledCatalogChar2.toCurled
    EndoCurledCatalogChar2.toCurled_injective EndoCurledCatalogChar2.toCurled_matrix rfl
    hcurled_iff hzero_iff EndoCurledCatalogChar2.isEndoCommutative
    (fun c ↦ by rw [← c.toCurled_matrix]; exact c.toCurled.isCurled h2 hc) ?_
  intro c₀ hc₀_endo
  cases c₀ with
  | a1Special =>
    exfalso
    rw [StructConst2Alg.isEndoCommutative_iff_poly,
      show CurledCatalogChar2.matrix (K := F) .a1Special = matA1_2 1 1 0 0 from rfl,
      matA1_2_eq] at hc₀_endo
    rcases hc₀_endo with ⟨heq1, _⟩
    dsimp only at heq1
    exact one_ne_zero (by linear_combination heq1 : (1 : F) = 0)
  | a3Param α₁ => exact ⟨.a3Param α₁, rfl⟩
  | a6Special => exact ⟨.a6Special, rfl⟩

/-- Canonical 7-class catalog of non-trivial two-dimensional endo-commutative curled algebras over
`ZMod 2` (Theorem 13). -/
inductive EndoCurledCatalogZMod2 where
  | a3_001
  | a3_101
  | a4_000
  | a4_100
  | a6_10
  | a7_00
  | a10_0
  deriving DecidableEq

/-- Structure constant matrix associated to an entry of `EndoCurledCatalogZMod2`. -/
@[expose]
def EndoCurledCatalogZMod2.matrix : EndoCurledCatalogZMod2 → StructConst2 (ZMod 2)
  | .a3_001 => matA3_2 0 0 1
  | .a3_101 => matA3_2 1 0 1
  | .a4_000 => matA4_2 0 0 0
  | .a4_100 => matA4_2 1 0 0
  | .a6_10 => matA6_2 1 0
  | .a7_00 => matA7_2 0 0
  | .a10_0 => matA10_2 0

private def EndoCurledCatalogZMod2.toCurled : EndoCurledCatalogZMod2 → CurledCatalogZMod2
  | .a3_001 => .a3_001
  | .a3_101 => .a3_101
  | .a4_000 => .a4_000
  | .a4_100 => .a4_100
  | .a6_10 => .a6_10
  | .a7_00 => .a7_00
  | .a10_0 => .a10_0

private theorem EndoCurledCatalogZMod2.toCurled_matrix (c : EndoCurledCatalogZMod2) :
    c.toCurled.matrix = c.matrix := by
  cases c <;> rfl

private theorem EndoCurledCatalogZMod2.toCurled_injective :
    Function.Injective EndoCurledCatalogZMod2.toCurled
  | .a3_001, .a3_001, _ => rfl
  | .a3_101, .a3_101, _ => rfl
  | .a4_000, .a4_000, _ => rfl
  | .a4_100, .a4_100, _ => rfl
  | .a6_10, .a6_10, _ => rfl
  | .a7_00, .a7_00, _ => rfl
  | .a10_0, .a10_0, _ => rfl

private theorem EndoCurledCatalogZMod2.isEndoCommutative (c : EndoCurledCatalogZMod2) :
    IsEndoCommutative (StructConst2Alg c.matrix) := by
  rw [StructConst2Alg.isEndoCommutative_iff_poly]
  cases c <;> decide

/-- Reconciles the printed matrix in Theorem 13 (`\label{13}`, item 3) with its printed label
`A_{4,2}(0, 1, 0)`: the printed matrix equals `matA4_2 0 0 0` (which is curled), whereas
`matA4_2 0 1 0` has `b₁ = 1 ≠ 0`, so it is not curled and not isomorphic to `matA4_2 0 0 0`. -/
theorem not_iso_matA4_2_000_010 :
    matA4_2 (0 : ZMod 2) 0 0 = ⟨0, 1, 1, 0, 0, 0, 1, 1⟩ ∧
    ¬IsCurled (ZMod 2) (StructConst2Alg (matA4_2 (0 : ZMod 2) 1 0)) ∧
    IsEmpty (NonUnitalAlgEquiv (ZMod 2)
      (StructConst2Alg (matA4_2 (0 : ZMod 2) 0 0))
      (StructConst2Alg (matA4_2 (0 : ZMod 2) 1 0))) := by
  refine ⟨by ext <;> decide, ?_, ⟨fun e ↦ ?_⟩⟩
  · rw [StructConst2Alg.isCurled_iff_zmod2]; decide
  · have h0 : IsCurled (ZMod 2) (StructConst2Alg (matA4_2 (0 : ZMod 2) 0 0)) := by
      rw [StructConst2Alg.isCurled_iff_zmod2]; decide
    have h1 := (isCurled_iff_of_nonUnitalAlgEquiv e).mp h0
    rw [StructConst2Alg.isCurled_iff_zmod2] at h1
    revert h1; decide

/-- Reconciles the printed matrix in Theorem 13 (`\label{13}`, item 4) with its printed label
`A_{4,2}(1, 1, 0)`: the printed matrix equals `matA4_2 1 0 0` (which is curled), whereas
`matA4_2 1 1 0` has `b₁ = 1 ≠ 0`, so it is not curled and not isomorphic to `matA4_2 1 0 0`. -/
theorem not_iso_matA4_2_100_110 :
    matA4_2 (1 : ZMod 2) 0 0 = ⟨1, 1, 1, 0, 0, 0, 0, 1⟩ ∧
    ¬IsCurled (ZMod 2) (StructConst2Alg (matA4_2 (1 : ZMod 2) 1 0)) ∧
    IsEmpty (NonUnitalAlgEquiv (ZMod 2)
      (StructConst2Alg (matA4_2 (1 : ZMod 2) 0 0))
      (StructConst2Alg (matA4_2 (1 : ZMod 2) 1 0))) := by
  refine ⟨by ext <;> decide, ?_, ⟨fun e ↦ ?_⟩⟩
  · rw [StructConst2Alg.isCurled_iff_zmod2]; decide
  · have h0 : IsCurled (ZMod 2) (StructConst2Alg (matA4_2 (1 : ZMod 2) 0 0)) := by
      rw [StructConst2Alg.isCurled_iff_zmod2]; decide
    have h1 := (isCurled_iff_of_nonUnitalAlgEquiv e).mp h0
    rw [StructConst2Alg.isCurled_iff_zmod2] at h1
    revert h1; decide

/-- **Theorem 13** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`, Section 5):
complete 7-class classification of non-trivial two-dimensional endo-commutative curled algebras
over `ZMod 2`, and identification of the unique zeropotent member `A_{3,2}(0, 0, 1)`. -/
theorem classification_endoCommutative_curled_zmod2
    (A : Type*) [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    [IsScalarTower (ZMod 2) A A] [SMulCommClass (ZMod 2) A A] [FiniteDimensional (ZMod 2) A]
    (hdim : Module.finrank (ZMod 2) A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    ((IsEndoCommutative A ∧ IsCurled (ZMod 2) A) ↔
      ∃! c : EndoCurledCatalogZMod2,
        Nonempty (NonUnitalAlgEquiv (ZMod 2) A (StructConst2Alg c.matrix))) ∧
    (∀ c : EndoCurledCatalogZMod2,
      IsZeropotent (StructConst2Alg c.matrix) ↔ c = .a3_001) := by
  obtain ⟨hcurled_iff, hzero_iff⟩ := classification_curled_zmod2 A hdim hnontriv
  refine endoCurled_classification_of_curled EndoCurledCatalogZMod2.toCurled
    EndoCurledCatalogZMod2.toCurled_injective EndoCurledCatalogZMod2.toCurled_matrix rfl
    hcurled_iff hzero_iff EndoCurledCatalogZMod2.isEndoCommutative
    (fun c ↦ by rw [← c.toCurled_matrix]; exact c.toCurled.isCurled) ?_
  intro c₀ hc₀_endo
  rw [StructConst2Alg.isEndoCommutative_iff_poly] at hc₀_endo
  cases c₀ with
  | a1_0000 | a1_1100 => exfalso; revert hc₀_endo; decide
  | a3_001 => exact ⟨.a3_001, rfl⟩
  | a3_101 => exact ⟨.a3_101, rfl⟩
  | a4_000 => exact ⟨.a4_000, rfl⟩
  | a4_100 => exact ⟨.a4_100, rfl⟩
  | a6_10 => exact ⟨.a6_10, rfl⟩
  | a7_00 => exact ⟨.a7_00, rfl⟩
  | a10_0 => exact ⟨.a10_0, rfl⟩

/-- Canonical normal-form catalog of non-trivial two-dimensional endo-commutative curled algebras
over a field `K` of characteristic `3` (Theorem 14). -/
inductive EndoCurledCatalogChar3 (K : Type*) [Field K] where
  | a3Param (α₁ : K)
  | a11Special

/-- Structure constant matrix associated to an entry of `EndoCurledCatalogChar3`. -/
@[expose]
def EndoCurledCatalogChar3.matrix {K : Type*} [Field K] :
    EndoCurledCatalogChar3 K → StructConst2 K
  | .a3Param α₁ => matA3_3 α₁ 0 (2 * α₁ - 1)
  | .a11Special => matA11_3 0

private def EndoCurledCatalogChar3.toCurled {K : Type*} [Field K] :
    EndoCurledCatalogChar3 K → CurledCatalogChar3 K
  | .a3Param α₁ => .a3Param α₁
  | .a11Special => .a11Special

private theorem EndoCurledCatalogChar3.toCurled_matrix {F : Type*} [Field F]
    (h3 : (3 : F) = 0) (c : EndoCurledCatalogChar3 F) : c.toCurled.matrix = c.matrix := by
  cases c with
  | a3Param α₁ =>
    rw [show EndoCurledCatalogChar3.toCurled (.a3Param α₁) =
      CurledCatalogChar3.a3Param α₁ from rfl,
      show CurledCatalogChar3.matrix (K := F) (.a3Param α₁) =
        matA3_3 α₁ 0 (2 + 2 * α₁) from rfl,
      show EndoCurledCatalogChar3.matrix (K := F) (.a3Param α₁) =
        matA3_3 α₁ 0 (2 * α₁ - 1) from rfl,
      matA3_3_eq, matA3_3_eq]
    congr 1
    linear_combination h3
  | a11Special => rfl

private theorem EndoCurledCatalogChar3.toCurled_injective {K : Type*} [Field K] :
    Function.Injective (@EndoCurledCatalogChar3.toCurled K _)
  | .a3Param _, .a3Param _, h => by cases h; rfl
  | .a11Special, .a11Special, _ => rfl

private theorem EndoCurledCatalogChar3.isEndoCommutative {F : Type*} [Field F]
    (c : EndoCurledCatalogChar3 F) : IsEndoCommutative (StructConst2Alg c.matrix) := by
  rw [StructConst2Alg.isEndoCommutative_iff_poly]
  cases c with
  | a3Param α₁ =>
    rw [show EndoCurledCatalogChar3.matrix (K := F) (.a3Param α₁) =
      matA3_3 α₁ 0 (2 * α₁ - 1) from rfl, matA3_3_eq]
    simp
  | a11Special =>
    rw [show EndoCurledCatalogChar3.matrix (K := F) .a11Special = matA11_3 0 from rfl, matA11_3_eq]
    simp

/-- **Theorem 14** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`, Section 5): classification
of non-trivial two-dimensional endo-commutative curled algebras over an arbitrary field `F` of
characteristic `3`, and identification of the unique zeropotent member `A_{3,3}(0, 0, -1)`. -/
theorem classification_endoCommutative_curled_char_eq_three {F : Type*} [Field F]
    (h3 : (3 : F) = 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    ((IsEndoCommutative A ∧ IsCurled F A) ↔
      ∃! c : EndoCurledCatalogChar3 F,
        Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c.matrix))) ∧
    (∀ c : EndoCurledCatalogChar3 F,
      IsZeropotent (StructConst2Alg c.matrix) ↔ c = .a3Param 0) := by
  have h2ne : (2 : F) ≠ 0 := fun h2 ↦ one_ne_zero (by linear_combination h3 - h2 : (1 : F) = 0)
  obtain ⟨hcurled_iff, hzero_iff⟩ := classification_curled_char_eq_three h3 A hdim hnontriv
  refine endoCurled_classification_of_curled EndoCurledCatalogChar3.toCurled
    EndoCurledCatalogChar3.toCurled_injective (EndoCurledCatalogChar3.toCurled_matrix h3) rfl
    hcurled_iff hzero_iff EndoCurledCatalogChar3.isEndoCommutative
    (fun c ↦ by rw [← c.toCurled_matrix h3]; exact c.toCurled.isCurled h3) ?_
  intro c₀ hc₀_endo
  cases c₀ with
  | a3Param α₁ => exact ⟨.a3Param α₁, rfl⟩
  | a4Special =>
    exfalso
    rw [StructConst2Alg.isEndoCommutative_iff_poly,
      show CurledCatalogChar3.matrix (K := F) .a4Special = matA4_3 0 2 from rfl,
      matA4_3_eq] at hc₀_endo
    rcases hc₀_endo with ⟨_, _, _, heq4, _⟩
    dsimp only at heq4
    exact h2ne (by linear_combination -heq4 : (2 : F) = 0)
  | a11Special => exact ⟨.a11Special, rfl⟩

end Papers.arxiv_2304_00491
