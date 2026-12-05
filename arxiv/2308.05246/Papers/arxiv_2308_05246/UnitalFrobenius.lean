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
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2308_05246.AssocProperties
public import Papers.arxiv_2308_05246.CanonicalModels
public import Papers.arxiv_2308_05246.Defs
public import Papers.arxiv_2308_05246.FrobeniusClassification
public import Papers.arxiv_2308_05246.FrobeniusSolve
public import Papers.arxiv_2308_05246.FrobeniusTFAE
public import Papers.arxiv_2308_05246.MatrixForms
public import TauCeti.Algebra.Algebra.Frobenius.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unital Frobenius Algebra Bridges and Complete Bidirectional Classifications

Unital Frobenius algebra bridges (`FrobeniusPairEquiv.map_one`, `FrobeniusPairEquiv.toAlgEquiv`,
`FrobeniusPairEquiv.ofAlgEquiv`, `FrobeniusPairEquiv.equivAlgEquiv`,
`isFrobeniusPair_of_isFrobeniusFunctional`, `isFrobeniusFunctional_of_isFrobeniusPair`,
`compr₂_flip_one_eq_self`, `exists_isFrobeniusPair_iff_exists_isFrobeniusFunctional`), the fixed-`0`
characteristic-`3` pair-equivalence criterion (`pairEquiv_algA3_3_2_0_2_iff`), bidirectional (`↔`)
classifications of nontrivial two-dimensional associative Frobenius pairs and two-dimensional unital
Frobenius algebras over arbitrary base fields (`isFrobeniusPair_2d_any_field_iff`,
`unital_frobenius_classification_char3_unified`, `unital_frobenius_classification_any_field`),
full-list Section 4 errata counterexamples over `ZMod 2` and `ZMod 3`, and concrete non-vacuity
witnesses (`ex_unital_frob_rat_prod`, `ex_tfae_matrix_fin2_rat`), proved under standard Lean axioms
(see `FrobeniusQuotients` for canonical isomorphism-class quotients).
-/

public section

namespace Papers.arxiv_2308_05246

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

/-! ### Unital Frobenius algebra bridges -/

section UnitalBridges

namespace FrobeniusPairEquiv

variable {F A B : Type*} [CommRing F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]
  {σ : LinearMap.BilinForm F A} {τ : LinearMap.BilinForm F B}

/-- Any Frobenius pair isomorphism between unital `F`-algebras preserves `1`. -/
@[simp]
theorem map_one (e : σ ≃ₚ[F] τ) : e 1 = 1 := by
  calc e 1 = e 1 * 1 := (mul_one (e 1)).symm
    _ = e 1 * e (e.symm 1) := by rw [e.apply_symm_apply]
    _ = e (1 * e.symm 1) := (e.map_mul 1 (e.symm 1)).symm
    _ = 1 := by rw [one_mul, e.apply_symm_apply]

/-- Upgrade a Frobenius pair isomorphism between unital `F`-algebras to an `F`-algebra
equivalence `A ≃ₐ[F] B`. -/
def toAlgEquiv (e : σ ≃ₚ[F] τ) : A ≃ₐ[F] B where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_mul' := e.map_mul
  map_add' := e.map_add
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, e.map_smul, e.map_one]

@[simp, grind =]
theorem toAlgEquiv_apply (e : σ ≃ₚ[F] τ) (x : A) : e.toAlgEquiv x = e x := by
  simp [toAlgEquiv]

@[simp, grind =]
theorem toAlgEquiv_symm_apply (e : σ ≃ₚ[F] τ) (y : B) : e.toAlgEquiv.symm y = e.symm y := by
  simp [toAlgEquiv]

/-- Construct a Frobenius pair isomorphism `σ ≃ₚ[F] τ` on unital `F`-algebras from a
form-preserving `F`-algebra equivalence `e : A ≃ₐ[F] B`. -/
def ofAlgEquiv (e : A ≃ₐ[F] B) (h : ∀ x y : A, σ x y = τ (e x) (e y)) : σ ≃ₚ[F] τ where
  toNonUnitalAlgEquiv :=
    { toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_mul' := e.map_mul
      map_add' := e.map_add
      map_smul' := fun r x ↦ _root_.map_smul e r x }
  map_form' := h

@[simp, grind =]
theorem ofAlgEquiv_apply (e : A ≃ₐ[F] B) (h : ∀ x y : A, σ x y = τ (e x) (e y)) (x : A) :
    ofAlgEquiv e h x = e x := by rfl

@[simp, grind =]
theorem ofAlgEquiv_symm_apply (e : A ≃ₐ[F] B) (h : ∀ x y : A, σ x y = τ (e x) (e y)) (y : B) :
    (ofAlgEquiv e h).symm y = e.symm y := by
  rw [symm_apply]; rfl

/-- Equivalence between Frobenius pair isomorphisms `σ ≃ₚ[F] τ` on unital `F`-algebras and
form-preserving `F`-algebra isomorphisms `A ≃ₐ[F] B`. -/
def equivAlgEquiv :
    (σ ≃ₚ[F] τ) ≃ { e : A ≃ₐ[F] B // ∀ x y : A, σ x y = τ (e x) (e y) } where
  toFun e := ⟨e.toAlgEquiv, fun x y ↦ e.map_form x y⟩
  invFun e := ofAlgEquiv e.1 e.2
  left_inv _ := by ext x; simp
  right_inv _ := by ext x; simp

@[simp]
theorem equivAlgEquiv_apply_coe (e : σ ≃ₚ[F] τ) :
    (equivAlgEquiv e : A ≃ₐ[F] B) = e.toAlgEquiv := by rfl

@[simp]
theorem equivAlgEquiv_symm_apply_apply
    (e : { e : A ≃ₐ[F] B // ∀ x y : A, σ x y = τ (e x) (e y) }) (x : A) :
    equivAlgEquiv.symm e x = e.1 x := by
  simp [equivAlgEquiv]

@[simp]
theorem equivAlgEquiv_symm_symm_apply
    (e : { e : A ≃ₐ[F] B // ∀ x y : A, σ x y = τ (e x) (e y) }) (y : B) :
    (equivAlgEquiv.symm e).symm y = e.1.symm y := by
  simp [equivAlgEquiv]

end FrobeniusPairEquiv

/-- A Frobenius functional `φ : A →ₗ[F] F` induces an associative Frobenius pair
`(x, y) ↦ φ (x * y)` on any unital `F`-algebra `A`. -/
theorem isFrobeniusPair_of_isFrobeniusFunctional {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {φ : A →ₗ[F] F} (hφ : φ.IsFrobeniusFunctional) :
    IsFrobeniusPair ((LinearMap.mul F A).compr₂ φ) := by
  rw [isFrobeniusPair_iff_of_nonUnitalRing]
  exact ⟨⟨fun a ha ↦ hφ.eq_zero_of_forall_left fun b ↦ ha b,
    fun b hb ↦ hφ.eq_zero_of_forall_right fun a ↦ hb a⟩,
    fun x y z ↦ by simp [mul_assoc]⟩

/-- Evaluating a Frobenius bilinear form `σ` at `1` on the right yields a Frobenius functional
`σ.flip 1 : A →ₗ[F] F`. -/
theorem isFrobeniusFunctional_of_isFrobeniusPair {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {σ : LinearMap.BilinForm F A} (hσ : IsFrobeniusPair σ) :
    (σ.flip 1).IsFrobeniusFunctional := by
  rw [LinearMap.isFrobeniusFunctional_iff]
  refine ⟨fun a ha ↦ hσ.nondegenerate.1 a fun b ↦ ?_,
    fun b hb ↦ hσ.nondegenerate.2 b fun a ↦ ?_⟩
  · rw [← mul_one b, ← hσ.frobenius_mul]; simpa using ha b
  · rw [← mul_one b, ← hσ.frobenius_mul]; simpa using hb a

/-- Every Frobenius bilinear form `σ` on a unital `F`-algebra is recovered from `σ.flip 1` via
`(x, y) ↦ (σ.flip 1) (x * y)`. -/
theorem compr₂_flip_one_eq_self {F A : Type*} [Field F] [Ring A] [Algebra F A]
    {σ : LinearMap.BilinForm F A} (hσ : IsFrobeniusPair σ) :
    (LinearMap.mul F A).compr₂ (σ.flip 1) = σ := by
  ext x y
  simp [hσ.frobenius_mul x y 1]

/-- A unital `F`-algebra admits a Frobenius bilinear form if and only if it admits a Frobenius
functional. -/
theorem exists_isFrobeniusPair_iff_exists_isFrobeniusFunctional {F A : Type*} [Field F] [Ring A]
    [Algebra F A] :
    (∃ σ : LinearMap.BilinForm F A, IsFrobeniusPair σ) ↔
      ∃ φ : A →ₗ[F] F, φ.IsFrobeniusFunctional :=
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.flip 1, isFrobeniusFunctional_of_isFrobeniusPair hσ⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨(LinearMap.mul F A).compr₂ φ, isFrobeniusPair_of_isFrobeniusFunctional hφ⟩⟩

end UnitalBridges

/-! ### Fixed-parameter `Char = 3` equivalence criterion and bidirectional classifications -/

section BidirectionalClassifications

/-- Exact `FrobeniusPairEquiv` criterion on `(A_{3,3}(2, 0, 2), mat2 a 1 1 0)` in
characteristic `3`. -/
theorem pairEquiv_algA3_3_2_0_2_iff {F : Type*} [Field F] (h3 : (3 : F) = 0) (a a' : F) :
    Nonempty (bilinOfMatrix (algA3_3_2a42 (0 : F)) (mat2 a 1 1 0) ≃ₚ[F]
      bilinOfMatrix (algA3_3_2a42 (0 : F)) (mat2 a' 1 1 0)) ↔ a' = a := by
  rw [algA3_3_2a42_eq_algA3_half_a4_half h3]
  exact pairEquiv_algA3_half_0_half_iff (two_ne_zero_of_three_eq_zero h3) a a'

private theorem isFrobeniusPair_of_pairEquiv {F A B : Type*} [CommRing F]
    [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B] [Module F A] [Module F B]
    {σ : LinearMap.BilinForm F A} {τ : LinearMap.BilinForm F B}
    (h : Nonempty (σ ≃ₚ[F] τ)) (hτ : IsFrobeniusPair τ) : IsFrobeniusPair σ := by
  obtain ⟨e⟩ := h
  exact (FrobeniusPairEquiv.isFrobeniusPair_congr e).mpr hτ

/-- Bidirectional classification of nontrivial two-dimensional associative Frobenius pairs in
characteristic `≠ 2`. -/
theorem isFrobeniusPair_2d_charNe2_iff {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) ≠ 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    (σ : LinearMap.BilinForm F A) :
    IsFrobeniusPair σ ↔
      (∃ a d : F, a * d ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_100 F) (mat2 a 0 0 d))) ∨
      (∃ a : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half (0 : F)) (mat2 a 1 1 0))) ∨
      (∃ α₄ a b : F, α₄ ≠ 0 ∧ 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half α₄) (mat2 a b b (2 * α₄ * a)))) ∨
      (∃ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13 F) (mat2 0 b b 0))) := by
  refine ⟨frobenius_classification_charNe2 h2 hdim hnz, ?_⟩
  rintro (⟨a, d, had, h⟩ | ⟨a, h⟩ | ⟨α₄, a, b, _, hdet, h⟩ | ⟨b, hb, h⟩)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA3_100 had)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA3_half_0_half h2 a)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA3_half_a4_half h2 hdet)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA13 hb)

/-- Bidirectional classification of nontrivial two-dimensional associative Frobenius pairs in
characteristic `2`. -/
theorem isFrobeniusPair_2d_char2_iff {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    (σ : LinearMap.BilinForm F A) :
    IsFrobeniusPair σ ↔
      (∃ a d : F, a * d ≠ 0 ∧
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_2_100 F) (mat2 a 0 0 d))) ∨
      (∃ β₁ d : F, β₁ * d ≠ 0 ∧
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∨
      (∃ β₁ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) (mat2 b b b 0))) ∨
      (∃ β₁ d : F, β₁ ≠ 0 ∧ d ≠ 0 ∧
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∨
      (∃ β₁ : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) (mat2 0 1 1 0))) ∨
      (∃ a b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA12_2 F) (mat2 a b b 0))) := by
  refine ⟨frobenius_classification_char2 h2 hdim hnz, ?_⟩
  rintro (⟨a, d, had, h⟩ | ⟨β₁, d, hβd, h⟩ | ⟨β₁, b, hb, h⟩ |
    ⟨β₁, d, hβ, hd, h⟩ | ⟨β₁, h⟩ | ⟨a, b, hb, h⟩)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA3_2_100 had)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA4_2_diag hβd)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA4_2_antidiag β₁ hb)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA11_2_diag hβ hd)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA11_2_antidiag β₁)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA12_2 a hb)

/-- Bidirectional classification of nontrivial two-dimensional associative Frobenius pairs in
characteristic `3`. -/
theorem isFrobeniusPair_2d_char3_iff {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (h3 : (3 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    (σ : LinearMap.BilinForm F A) :
    IsFrobeniusPair σ ↔
      (∃ a d : F, a * d ≠ 0 ∧
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_100 F) (mat2 a 0 0 d))) ∨
      (∃ a : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 (0 : F)) (mat2 a 1 1 0))) ∨
      (∃ α₄ a b : F, α₄ ≠ 0 ∧ 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) (mat2 a b b (2 * α₄ * a)))) ∨
      (∃ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13_3 F) (mat2 0 b b 0))) := by
  refine ⟨frobenius_classification_char3 h3 hdim hnz, ?_⟩
  rintro (⟨a, d, had, h⟩ | ⟨a, h⟩ | ⟨α₄, a, b, _, hdet, h⟩ | ⟨b, hb, h⟩)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA3_100 had)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA3_3_2_0_2 h3 a one_ne_zero)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA3_3_2a42 h3 hdet)
  · exact isFrobeniusPair_of_pairEquiv h (isFrobeniusPair_algA13 hb)

/-- Bidirectional classification of nontrivial two-dimensional associative Frobenius pairs over an
arbitrary base field `F`. -/
theorem isFrobeniusPair_2d_any_field_iff {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (hdim : Module.finrank F A = 2)
    (hnz : NonAssocAlgebra.IsNonZeroMul A) (σ : LinearMap.BilinForm F A) :
    IsFrobeniusPair σ ↔
      ((2 : F) = 0 ∧
        ((∃ a d : F, a * d ≠ 0 ∧
          Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_2_100 F) (mat2 a 0 0 d))) ∨
         (∃ β₁ d : F, β₁ * d ≠ 0 ∧
           Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∨
         (∃ β₁ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) (mat2 b b b 0))) ∨
         (∃ β₁ d : F, β₁ ≠ 0 ∧ d ≠ 0 ∧
           Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∨
         (∃ β₁ : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) (mat2 0 1 1 0))) ∨
         (∃ a b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA12_2 F) (mat2 a b b 0))))) ∨
      ((3 : F) = 0 ∧
        ((∃ a d : F, a * d ≠ 0 ∧
          Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_100 F) (mat2 a 0 0 d))) ∨
         (∃ a : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 (0 : F)) (mat2 a 1 1 0))) ∨
         (∃ α₄ a b : F, α₄ ≠ 0 ∧ 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
           Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) (mat2 a b b (2 * α₄ * a)))) ∨
         (∃ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13_3 F) (mat2 0 b b 0))))) ∨
      (((2 : F) ≠ 0 ∧ (3 : F) ≠ 0) ∧
        ((∃ a d : F, a * d ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_100 F) (mat2 a 0 0 d))) ∨
         (∃ a : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half (0 : F)) (mat2 a 1 1 0))) ∨
         (∃ α₄ a b : F, α₄ ≠ 0 ∧ 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
           Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half α₄) (mat2 a b b (2 * α₄ * a)))) ∨
         (∃ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA13 F) (mat2 0 b b 0))))) := by
  constructor
  · intro hFrob
    by_cases h2 : (2 : F) = 0
    · exact Or.inl ⟨h2, (isFrobeniusPair_2d_char2_iff h2 hdim hnz σ).mp hFrob⟩
    · by_cases h3 : (3 : F) = 0
      · exact Or.inr (Or.inl ⟨h3, (isFrobeniusPair_2d_char3_iff h3 hdim hnz σ).mp hFrob⟩)
      · exact Or.inr (Or.inr ⟨⟨h2, h3⟩, (isFrobeniusPair_2d_charNe2_iff h2 hdim hnz σ).mp hFrob⟩)
  · rintro (⟨h2, h⟩ | ⟨h3, h⟩ | ⟨⟨h2, _⟩, h⟩)
    · exact (isFrobeniusPair_2d_char2_iff h2 hdim hnz σ).mpr h
    · exact (isFrobeniusPair_2d_char3_iff h3 hdim hnz σ).mpr h
    · exact (isFrobeniusPair_2d_charNe2_iff h2 hdim hnz σ).mpr h

end BidirectionalClassifications

/-! ### Unital two-dimensional Frobenius algebra classifications -/

section UnitalClassifications

private theorem isNonZeroMul_of_finrank_eq_two {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hdim : Module.finrank F A = 2) : NonAssocAlgebra.IsNonZeroMul A := by
  refine ⟨1, 1, fun h1 ↦ ?_⟩
  rw [one_mul] at h1
  have : Subsingleton A := ⟨fun x y ↦ by rw [← one_mul x, ← one_mul y, h1, zero_mul, zero_mul]⟩
  have : Module.finrank F A = 0 := Module.finrank_zero_of_subsingleton
  omega

private theorem isUnitalAlg_of_ring (A : Type*) [Ring A] : IsUnitalAlg A := by
  rw [isUnitalAlg_iff]
  refine ⟨1, ?_⟩
  rw [isTwoSidedUnit_iff]
  exact fun x ↦ ⟨one_mul x, mul_one x⟩

private theorem not_pairEquiv_of_not_isUnitalAlg {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (σ : LinearMap.BilinForm F A) {M : StructMatrix F} (hnu : ¬ IsUnitalAlg M.Alg)
    (S : Matrix (Fin 2) (Fin 2) F) :
    ¬ Nonempty (σ ≃ₚ[F] bilinOfMatrix M S) := by
  rintro ⟨e⟩
  exact hnu ((isUnitalAlg_congr e.toNonUnitalAlgEquiv).mp (isUnitalAlg_of_ring A))

/-- Complete classification of two-dimensional unital Frobenius algebras over a field `F` of
characteristic `≠ 2`. -/
theorem unital_frobenius_classification_charNe2 {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F A = 2) {σ : LinearMap.BilinForm F A} :
    IsFrobeniusPair σ ↔
      (∃ a : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half (0 : F)) (mat2 a 1 1 0))) ∨
      (∃ α₄ a b : F, α₄ ≠ 0 ∧ 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half α₄) (mat2 a b b (2 * α₄ * a)))) := by
  rw [isFrobeniusPair_2d_charNe2_iff h2 hdim (isNonZeroMul_of_finrank_eq_two hdim) σ]
  constructor
  · rintro (⟨_, _, _, h⟩ | h | h | ⟨_, _, h⟩)
    · exact absurd h (not_pairEquiv_of_not_isUnitalAlg σ not_isUnitalAlg_algA3_100 _)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (not_pairEquiv_of_not_isUnitalAlg σ not_isUnitalAlg_algA13 _)
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

/-- Unified single-family classification of two-dimensional unital Frobenius algebras over a field
`F` of characteristic `≠ 2`. -/
theorem unital_frobenius_classification_charNe2_unified {F A : Type*} [Field F] [Ring A]
    [Algebra F A] (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F A = 2)
    {σ : LinearMap.BilinForm F A} :
    IsFrobeniusPair σ ↔
      ∃ α₄ a b : F, 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half α₄) (mat2 a b b (2 * α₄ * a))) := by
  rw [unital_frobenius_classification_charNe2 h2 hdim]
  constructor
  · rintro (⟨a, ⟨e⟩⟩ | ⟨α₄, a, b, _, hdet, h⟩)
    · have hmat : mat2 a (1 : F) 1 (2 * (0 : F) * a) = mat2 a 1 1 0 := by simp
      exact ⟨0, a, 1, by norm_num, ⟨hmat ▸ e⟩⟩
    · exact ⟨α₄, a, b, hdet, h⟩
  · rintro ⟨α₄, a, b, hdet, ⟨e⟩⟩
    by_cases hα : α₄ = 0
    · subst hα
      have hb : b ≠ 0 := fun hb0 ↦ hdet (by simp [hb0])
      obtain ⟨e'⟩ := (algPairOrbit_iff_nonempty_pairEquiv _ _ _).mp
        (algPairOrbit_algA3_half_0_half_reduce h2 a hb)
      have hmat : mat2 a b b (2 * (0 : F) * a) = mat2 a b b 0 := by simp
      exact Or.inl ⟨a, ⟨(hmat ▸ e).trans e'⟩⟩
    · exact Or.inr ⟨α₄, a, b, hα, hdet, ⟨e⟩⟩

/-- Complete classification of two-dimensional unital Frobenius algebras over a field `F` of
characteristic `2`. -/
theorem unital_frobenius_classification_char2 {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (h2 : (2 : F) = 0) (hdim : Module.finrank F A = 2) {σ : LinearMap.BilinForm F A} :
    IsFrobeniusPair σ ↔
      (∃ β₁ d : F, β₁ * d ≠ 0 ∧
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∨
      (∃ β₁ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) (mat2 b b b 0))) ∨
      (∃ β₁ d : F, β₁ ≠ 0 ∧ d ≠ 0 ∧
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∨
      (∃ β₁ : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) (mat2 0 1 1 0))) := by
  rw [isFrobeniusPair_2d_char2_iff h2 hdim (isNonZeroMul_of_finrank_eq_two hdim) σ]
  constructor
  · rintro (⟨_, _, _, h⟩ | h | h | h | h | ⟨_, _, _, h⟩)
    · exact absurd h (not_pairEquiv_of_not_isUnitalAlg σ not_isUnitalAlg_algA3_100 _)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h (not_pairEquiv_of_not_isUnitalAlg σ not_isUnitalAlg_algA13 _)
  · rintro (h | h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- Complete classification of two-dimensional unital Frobenius algebras over a field `F` of
characteristic `3`. -/
theorem unital_frobenius_classification_char3 {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (h3 : (3 : F) = 0) (hdim : Module.finrank F A = 2) {σ : LinearMap.BilinForm F A} :
    IsFrobeniusPair σ ↔
      (∃ a : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 (0 : F)) (mat2 a 1 1 0))) ∨
      (∃ α₄ a b : F, α₄ ≠ 0 ∧ 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) (mat2 a b b (2 * α₄ * a)))) := by
  rw [isFrobeniusPair_2d_char3_iff h3 hdim (isNonZeroMul_of_finrank_eq_two hdim) σ]
  constructor
  · rintro (⟨_, _, _, h⟩ | h | h | ⟨_, _, h⟩)
    · exact absurd h (not_pairEquiv_of_not_isUnitalAlg σ not_isUnitalAlg_algA3_100 _)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (not_pairEquiv_of_not_isUnitalAlg σ not_isUnitalAlg_algA13 _)
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

/-- Unified single-family classification of two-dimensional unital Frobenius algebras over a field
`F` of characteristic `3`. -/
theorem unital_frobenius_classification_char3_unified {F A : Type*} [Field F] [Ring A]
    [Algebra F A] (h3 : (3 : F) = 0) (hdim : Module.finrank F A = 2)
    {σ : LinearMap.BilinForm F A} :
    IsFrobeniusPair σ ↔
      ∃ α₄ a b : F, 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
        Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) (mat2 a b b (2 * α₄ * a))) := by
  have hfn : (algA3_3_2a42 (F := F)) = algA3_half_a4_half :=
    funext (algA3_3_2a42_eq_algA3_half_a4_half h3)
  rw [hfn]
  exact unital_frobenius_classification_charNe2_unified (two_ne_zero_of_three_eq_zero h3) hdim

/-- Complete classification of two-dimensional unital Frobenius algebras over an arbitrary base
field `F`. -/
theorem unital_frobenius_classification_any_field {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (hdim : Module.finrank F A = 2) {σ : LinearMap.BilinForm F A} :
    IsFrobeniusPair σ ↔
      ((2 : F) = 0 ∧
        ((∃ β₁ d : F, β₁ * d ≠ 0 ∧
          Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∨
         (∃ β₁ b : F, b ≠ 0 ∧ Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA4_2 β₁) (mat2 b b b 0))) ∨
         (∃ β₁ d : F, β₁ ≠ 0 ∧ d ≠ 0 ∧
           Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∨
         (∃ β₁ : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA11_2 β₁) (mat2 0 1 1 0))))) ∨
      ((3 : F) = 0 ∧
        ((∃ a : F, Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 (0 : F)) (mat2 a 1 1 0))) ∨
         (∃ α₄ a b : F, α₄ ≠ 0 ∧ 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
           Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_3_2a42 α₄) (mat2 a b b (2 * α₄ * a)))))) ∨
      (((2 : F) ≠ 0 ∧ (3 : F) ≠ 0) ∧
        ((∃ a : F,
           Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half (0 : F)) (mat2 a 1 1 0))) ∨
         (∃ α₄ a b : F, α₄ ≠ 0 ∧ 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0 ∧
           Nonempty (σ ≃ₚ[F] bilinOfMatrix (algA3_half_a4_half α₄) (mat2 a b b (2 * α₄ * a))))))
    := by
  constructor
  · intro hFrob
    by_cases h2 : (2 : F) = 0
    · exact Or.inl ⟨h2, (unital_frobenius_classification_char2 h2 hdim).mp hFrob⟩
    · by_cases h3 : (3 : F) = 0
      · exact Or.inr (Or.inl ⟨h3, (unital_frobenius_classification_char3 h3 hdim).mp hFrob⟩)
      · exact Or.inr (Or.inr ⟨⟨h2, h3⟩, (unital_frobenius_classification_charNe2 h2 hdim).mp hFrob⟩)
  · rintro (⟨h2, h⟩ | ⟨h3, h⟩ | ⟨⟨h2, _⟩, h⟩)
    · exact (unital_frobenius_classification_char2 h2 hdim).mpr h
    · exact (unital_frobenius_classification_char3 h3 hdim).mpr h
    · exact (unital_frobenius_classification_charNe2 h2 hdim).mpr h

end UnitalClassifications

/-! ### Full-list Section 4 errata counterexamples over `ZMod 2` and `ZMod 3` -/

section FullSection4Counterexamples

private theorem not_pairEquiv_symm {F : Type*} [Field F] {M N : StructMatrix F}
    (h : ¬ Nonempty (M.Alg ≃ₙₐ[F] N.Alg)) {S T : Matrix (Fin 2) (Fin 2) F} :
    ¬ Nonempty (bilinOfMatrix N T ≃ₚ[F] bilinOfMatrix M S) :=
  fun ⟨e⟩ ↦ h ⟨e.symm.toNonUnitalAlgEquiv⟩

/-- Over `ZMod 2`, `(A_{12,2}, mat2 1 1 1 0)` is a Frobenius pair yet is not pair-isomorphic to
any of the eight source items listed for characteristic `2`. -/
theorem frob_char2_a12_2_missed_all_zmod2 :
    IsFrobeniusPair (bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 1 1 1 0)) ∧
    (∀ a d : ZMod 2, ¬ Nonempty (bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 1 1 1 0) ≃ₚ[ZMod 2]
      bilinOfMatrix (algA3_2_100 (ZMod 2)) (mat2 a 0 0 d))) ∧
    ¬ Nonempty (bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 1 1 1 0) ≃ₚ[ZMod 2]
      bilinOfMatrix (algA4_2 (0 : ZMod 2)) (mat2 1 1 (-1) 0)) ∧
    (∀ β₁ d : ZMod 2, ¬ Nonempty (bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 1 1 1 0) ≃ₚ[ZMod 2]
      bilinOfMatrix (algA4_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∧
    (∀ β₁ b : ZMod 2, ¬ Nonempty (bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 1 1 1 0) ≃ₚ[ZMod 2]
      bilinOfMatrix (algA4_2 β₁) (mat2 b b (-b) 0))) ∧
    (∀ β₁ d : ZMod 2, ¬ Nonempty (bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 1 1 1 0) ≃ₚ[ZMod 2]
      bilinOfMatrix (algA11_2 β₁) (mat2 (β₁ * d) 0 0 d))) ∧
    (∀ β₁ d : ZMod 2, ¬ Nonempty (bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 1 1 1 0) ≃ₚ[ZMod 2]
      bilinOfMatrix (algA11_2 β₁) (mat2 (β₁ * d) (-β₁ * d) (-β₁ * d) d))) ∧
    (∀ β₁ : ZMod 2, ¬ Nonempty (bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 1 1 1 0) ≃ₚ[ZMod 2]
      bilinOfMatrix (algA11_2 β₁) (mat2 0 1 1 0))) ∧
    (∀ b : ZMod 2, ¬ Nonempty (bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 1 1 1 0) ≃ₚ[ZMod 2]
      bilinOfMatrix (algA12_2 (ZMod 2)) (mat2 0 b b 0))) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  refine ⟨frob_char2_a12_2_missed_zmod2.1,
    fun a d ↦ not_pairEquiv_symm (pairwise_disjoint_char2 h2 0 0).2.2.2.2.1,
    not_pairEquiv_symm (pairwise_disjoint_char2 h2 0 0).2.2.2.2.2.2.2.2.2.2.2.1,
    fun β₁ d ↦ not_pairEquiv_symm (pairwise_disjoint_char2 h2 β₁ 0).2.2.2.2.2.2.2.2.2.2.2.1,
    fun β₁ b ↦ not_pairEquiv_symm (pairwise_disjoint_char2 h2 β₁ 0).2.2.2.2.2.2.2.2.2.2.2.1,
    fun β₁ d ↦
      not_pairEquiv_symm (pairwise_disjoint_char2 h2 0 β₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun β₁ d ↦
      not_pairEquiv_symm (pairwise_disjoint_char2 h2 0 β₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun β₁ ↦
      not_pairEquiv_symm (pairwise_disjoint_char2 h2 0 β₁).2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    frob_char2_a12_2_missed_zmod2.2⟩

/-- Over `ZMod 3`, `(A_{3,3}(2, 1, 2), mat2 1 1 1 2)` is a Frobenius pair yet is not
pair-isomorphic to any of the five source items listed for characteristic `3`. -/
theorem frob_char3_a3_3_2a42_missed_all_zmod3 :
    IsFrobeniusPair (bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 1 1 1 2)) ∧
    (∀ a d : ZMod 3,
      ¬ Nonempty (bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 1 1 1 2) ≃ₚ[ZMod 3]
        bilinOfMatrix (algA3_3_100 (ZMod 3)) (mat2 a 0 0 d))) ∧
    (∀ a b : ZMod 3,
      ¬ Nonempty (bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 1 1 1 2) ≃ₚ[ZMod 3]
        bilinOfMatrix (algA3_3_2a42 (0 : ZMod 3)) (mat2 a b b 0))) ∧
    (∀ α'₄ a' : ZMod 3,
      ¬ Nonempty (bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 1 1 1 2) ≃ₚ[ZMod 3]
        bilinOfMatrix (algA3_3_2a42 α'₄) (mat2 a' 0 0 (2 * α'₄ * a')))) ∧
    (∀ α'₄ b' : ZMod 3,
      ¬ Nonempty (bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 1 1 1 2) ≃ₚ[ZMod 3]
        bilinOfMatrix (algA3_3_2a42 α'₄) (mat2 0 b' b' 0))) ∧
    (∀ b : ZMod 3,
      ¬ Nonempty (bilinOfMatrix (algA3_3_2a42 (1 : ZMod 3)) (mat2 1 1 1 2) ≃ₚ[ZMod 3]
        bilinOfMatrix (algA13_3 (ZMod 3)) (mat2 0 b b 0))) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hd := pairwise_disjoint_pairEquiv_char3 h3 (one_ne_zero (α := ZMod 3))
  refine ⟨frob_char3_a3_3_2a42_erratum_zmod3.1.1,
    fun a d ⟨e⟩ ↦ (hd (mat2 a 0 0 d) 1 (mat2 1 1 1 2) 1).2.1 ⟨e.symm⟩,
    fun a b ⟨e⟩ ↦ (hd 1 (mat2 a b b 0) (mat2 1 1 1 2) 1).2.2.2.1 ⟨e.symm⟩,
    frob_char3_a3_3_2a42_erratum_zmod3.1.2.1,
    frob_char3_a3_3_2a42_erratum_zmod3.1.2.2,
    fun b ⟨e⟩ ↦ (hd 1 1 (mat2 1 1 1 2) (mat2 0 b b 0)).2.2.2.2.2 ⟨e⟩⟩

end FullSection4Counterexamples

/-! ### Non-vacuity witnesses on concrete unital algebras over `ℚ` -/

section NonVacuityWitnesses

/-- Concrete 2-dimensional unital commutative Frobenius algebra witness on `ℚ × ℚ` with
Frobenius functional `(x, y) ↦ x + y` and induced associative Frobenius bilinear form. -/
theorem ex_unital_frob_rat_prod :
    Module.finrank ℚ (ℚ × ℚ) = 2 ∧
    ∃ (φ : (ℚ × ℚ) →ₗ[ℚ] ℚ) (σ : LinearMap.BilinForm ℚ (ℚ × ℚ)),
      φ.IsFrobeniusFunctional ∧ IsFrobeniusPair σ ∧ σ = (LinearMap.mul ℚ (ℚ × ℚ)).compr₂ φ := by
  let φ : (ℚ × ℚ) →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ
  have hφ : φ.IsFrobeniusFunctional := by
    rw [LinearMap.isFrobeniusFunctional_iff]
    refine ⟨fun a ha ↦ Prod.ext ?_ ?_, fun b hb ↦ Prod.ext ?_ ?_⟩
    · simpa [φ] using ha (1, 0)
    · simpa [φ] using ha (0, 1)
    · simpa [φ] using hb (1, 0)
    · simpa [φ] using hb (0, 1)
  refine ⟨by simp [Module.finrank_prod], φ, (LinearMap.mul ℚ (ℚ × ℚ)).compr₂ φ,
    hφ, isFrobeniusPair_of_isFrobeniusFunctional hφ, rfl⟩

/-- Concrete non-commutative 4-dimensional unital Frobenius algebra witness on
`Matrix (Fin 2) (Fin 2) ℚ` satisfying all four equivalent characterizations of `frobenius_tfae`. -/
theorem ex_tfae_matrix_fin2_rat :
    Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4 ∧
    (∃ X Y : Matrix (Fin 2) (Fin 2) ℚ, X * Y ≠ Y * X) ∧
    (∃ e : Matrix (Fin 2) (Fin 2) ℚ ≃ₗ[ℚ] Module.Dual ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      ∀ a c : Matrix (Fin 2) (Fin 2) ℚ, e (a * c) = DomMulAct.mk c • e a) ∧
    (∃ σ : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      σ.Nondegenerate ∧ ∀ x y z : Matrix (Fin 2) (Fin 2) ℚ, σ (x * y) z = σ x (y * z)) ∧
    (∃ φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ,
      (∀ I : Submodule (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ),
        (I : Set (Matrix (Fin 2) (Fin 2) ℚ)) ⊆ LinearMap.ker φ → I = ⊥) ∧
      (∀ J : Submodule (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℚ),
        (J : Set (Matrix (Fin 2) (Fin 2) ℚ)) ⊆ LinearMap.ker φ → J = ⊥)) ∧
    ((∀ L : Ideal (Matrix (Fin 2) (Fin 2) ℚ),
        Ring.leftAnnihilator (Ring.rightAnnihilator
          (L : Set (Matrix (Fin 2) (Fin 2) ℚ)) : Set (Matrix (Fin 2) (Fin 2) ℚ)) = L ∧
        Module.finrank ℚ (Ring.rightAnnihilator (L : Set (Matrix (Fin 2) (Fin 2) ℚ))) +
          Module.finrank ℚ L = Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ∧
      (∀ R : Submodule (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℚ),
        Ring.rightAnnihilator (Ring.leftAnnihilator
          (R : Set (Matrix (Fin 2) (Fin 2) ℚ)) : Set (Matrix (Fin 2) (Fin 2) ℚ)) = R ∧
        Module.finrank ℚ (Ring.leftAnnihilator (R : Set (Matrix (Fin 2) (Fin 2) ℚ))) +
          Module.finrank ℚ R = Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ))) := by
  let φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ := Matrix.traceLinearMap (Fin 2) ℚ ℚ
  have hφ : φ.IsFrobeniusFunctional := by
    rw [LinearMap.isFrobeniusFunctional_iff]
    refine ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
    · ext i j
      have h := hX (Matrix.single j i 1)
      simp only [φ, Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.single_apply] at h
      rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at h
      simpa using h
    · ext i j
      have h := hX (Matrix.single j i 1)
      simp only [φ, Matrix.traceLinearMap_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.single_apply] at h
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)] at h
      simpa using h
  have hσ : IsFrobeniusPair ((LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)).compr₂ φ) :=
    isFrobeniusPair_of_isFrobeniusFunctional hφ
  have hc2 : ∃ σ : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      σ.Nondegenerate ∧ ∀ x y z : Matrix (Fin 2) (Fin 2) ℚ, σ (x * y) z = σ x (y * z) :=
    ⟨_, hσ.nondegenerate, hσ.frobenius_mul⟩
  have htfae := frobenius_tfae (F := ℚ) (A := Matrix (Fin 2) (Fin 2) ℚ)
  refine ⟨by rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self],
    ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩,
    (htfae.out 2 1).mp hc2, hc2, (htfae.out 2 3).mp hc2, (htfae.out 2 4).mp hc2⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

end NonVacuityWitnesses

end Papers.arxiv_2308_05246
