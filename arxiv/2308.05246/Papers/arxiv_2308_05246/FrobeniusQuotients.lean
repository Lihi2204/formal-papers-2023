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
public import Papers.arxiv_2308_05246.AssocProperties
public import Papers.arxiv_2308_05246.CanonicalModels
public import Papers.arxiv_2308_05246.Defs
public import Papers.arxiv_2308_05246.FrobeniusClassification
public import Papers.arxiv_2308_05246.FrobeniusSolve
public import Papers.arxiv_2308_05246.UnitalFrobenius

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Canonical Isomorphism-Class Quotients for Two-Dimensional Frobenius Algebras

Canonical parameter families, equivalence-class quotients, exact within-quotient
`FrobeniusPairEquiv` criteria, and unique-class (`∃!`) classification theorems for nontrivial
two-dimensional associative Frobenius pairs and two-dimensional unital Frobenius algebras across
all characteristics (`FrobClassCharNe2`, `FrobClassChar2`, `FrobClassChar3`,
`UnitalFrobClassCharNe2`, `UnitalFrobClassChar2`, `UnitalFrobClassChar3`), proved under standard
Lean axioms (`main.tex` Section 4).
-/

public section

namespace Papers.arxiv_2308_05246

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

/-! ### Canonical isomorphism-class quotients and unique-class theorems -/

section QuotientClassifications

private theorem existsUnique_frobQuotient {F A α : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] {σ : LinearMap.BilinForm F A} (s : Setoid α) (mat : α → StructMatrix F)
    (form : α → Matrix (Fin 2) (Fin 2) F)
    (hex : ∃ x : α, Nonempty (σ ≃ₚ[F] bilinOfMatrix (mat x) (form x)))
    (hiff : ∀ x y : α,
      Nonempty (bilinOfMatrix (mat x) (form x) ≃ₚ[F] bilinOfMatrix (mat y) (form y)) ↔ s.r x y) :
    ∃! c : Quotient s, Nonempty (σ ≃ₚ[F] bilinOfMatrix (mat c.out) (form c.out)) := by
  obtain ⟨x, ⟨ex⟩⟩ := hex
  refine ⟨Quotient.mk s x, ?_, fun c' ⟨ec'⟩ ↦
    Quotient.out_eq c' ▸ Quotient.sound ((hiff c'.out x).mp ⟨ec'.symm.trans ex⟩)⟩
  obtain ⟨eout⟩ := (hiff x _).mpr (Quotient.exact (Quotient.out_eq (Quotient.mk s x)).symm)
  exact ⟨ex.trans eout⟩

/-- Canonical parameter family for nontrivial 2D associative Frobenius pairs (`Char(F) ≠ 2`). -/
inductive FrobParamCharNe2 (F : Type*) [Field F] where
  | a3_100 (a d : F) (had : a * d ≠ 0)
  | a3_half0 (a : F)
  | a3_half (α₄ a b : F) (hα : α₄ ≠ 0) (hdet : 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0)
  | a13 (b : F) (hb : b ≠ 0)

/-- Structure-constants matrix of a `FrobParamCharNe2` representative. -/
@[expose] def FrobParamCharNe2.toMat {F : Type*} [Field F] : FrobParamCharNe2 F → StructMatrix F
  | .a3_100 _ _ _ => algA3_100 F
  | .a3_half0 _ => algA3_half_a4_half (0 : F)
  | .a3_half α₄ _ _ _ _ => algA3_half_a4_half α₄
  | .a13 _ _ => algA13 F

/-- Bilinear-form matrix of a `FrobParamCharNe2` representative. -/
@[expose] def FrobParamCharNe2.toForm {F : Type*} [Field F] :
    FrobParamCharNe2 F → Matrix (Fin 2) (Fin 2) F
  | .a3_100 a d _ => mat2 a 0 0 d
  | .a3_half0 a => mat2 a 1 1 0
  | .a3_half α₄ a b _ _ => mat2 a b b (2 * α₄ * a)
  | .a13 b _ => mat2 0 b b 0

@[simp] theorem FrobParamCharNe2.toMat_a3_100 {F : Type*} [Field F] (a d : F) (had : a * d ≠ 0) :
    (FrobParamCharNe2.a3_100 a d had).toMat = algA3_100 F := rfl
@[simp] theorem FrobParamCharNe2.toMat_a3_half0 {F : Type*} [Field F] (a : F) :
    (FrobParamCharNe2.a3_half0 a).toMat = algA3_half_a4_half (0 : F) := rfl
@[simp] theorem FrobParamCharNe2.toMat_a3_half {F : Type*} [Field F] (α₄ a b : F) (hα : α₄ ≠ 0)
    (hdet : 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0) :
    (FrobParamCharNe2.a3_half α₄ a b hα hdet).toMat = algA3_half_a4_half α₄ := rfl
@[simp] theorem FrobParamCharNe2.toMat_a13 {F : Type*} [Field F] (b : F) (hb : b ≠ 0) :
    (FrobParamCharNe2.a13 b hb).toMat = algA13 F := rfl

@[simp] theorem FrobParamCharNe2.toForm_a3_100 {F : Type*} [Field F] (a d : F) (had : a * d ≠ 0) :
    (FrobParamCharNe2.a3_100 a d had).toForm = mat2 a 0 0 d := rfl
@[simp] theorem FrobParamCharNe2.toForm_a3_half0 {F : Type*} [Field F] (a : F) :
    (FrobParamCharNe2.a3_half0 a).toForm = mat2 a 1 1 0 := rfl
@[simp] theorem FrobParamCharNe2.toForm_a3_half {F : Type*} [Field F] (α₄ a b : F) (hα : α₄ ≠ 0)
    (hdet : 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0) :
    (FrobParamCharNe2.a3_half α₄ a b hα hdet).toForm = mat2 a b b (2 * α₄ * a) := rfl
@[simp] theorem FrobParamCharNe2.toForm_a13 {F : Type*} [Field F] (b : F) (hb : b ≠ 0) :
    (FrobParamCharNe2.a13 b hb).toForm = mat2 0 b b 0 := rfl

/-- Every `FrobParamCharNe2` representative defines a Frobenius pair when `(2 : F) ≠ 0`. -/
theorem FrobParamCharNe2.isFrobeniusPair {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (x : FrobParamCharNe2 F) : IsFrobeniusPair (bilinOfMatrix x.toMat x.toForm) := by
  rcases x with ⟨a, d, had⟩ | ⟨a⟩ | ⟨α₄, a, b, _, hdet⟩ | ⟨b, hb⟩
  · exact isFrobeniusPair_algA3_100 had
  · exact isFrobeniusPair_algA3_half_0_half h2 a
  · exact isFrobeniusPair_algA3_half_a4_half h2 hdet
  · exact isFrobeniusPair_algA13 hb

/-- Setoid identifying Frobenius-pair isomorphic `FrobParamCharNe2` parameters (`Char(F) ≠ 2`). -/
@[expose] def frobCharNe2Setoid (F : Type*) [Field F] : Setoid (FrobParamCharNe2 F) where
  r x y := ((2 : F) ≠ 0 ∧ match x, y with
    | .a3_100 a d _, .a3_100 a' d' _ => a' = a ∧ ∃ t : F, t ≠ 0 ∧ d' = t ^ 2 * d
    | .a3_half0 a, .a3_half0 a' => a' = a
    | .a3_half α₄ a b _ _, .a3_half α'₄ a' b' _ _ =>
        a' = a ∧ ∃ r : F, r ≠ 0 ∧ α'₄ = r ^ 2 * α₄ ∧ b' = r * b
    | .a13 b _, .a13 b' _ => ∃ p : F, p ≠ 0 ∧ b' = p ^ 3 * b
    | _, _ => False) ∨ ((2 : F) = 0 ∧ x = y)
  iseqv :=
    { refl := fun x ↦ (em ((2 : F) ≠ 0)).elim (fun h2 ↦ Or.inl ⟨h2, by
        rcases x with ⟨_, _, _⟩ | ⟨_⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩
        · exact ⟨rfl, 1, one_ne_zero, by ring⟩
        · exact rfl
        · exact ⟨rfl, 1, one_ne_zero, by ring, by ring⟩
        · exact ⟨1, one_ne_zero, by ring⟩⟩)
        (fun h2 ↦ Or.inr ⟨not_not.mp h2, rfl⟩)
      symm := fun {x y} h ↦ h.elim (fun ⟨h2, h⟩ ↦ Or.inl ⟨h2, by
        rcases x with ⟨_, _, _⟩ | ⟨_⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;>
          rcases y with ⟨_, _, _⟩ | ⟨_⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;>
          try exact False.elim h
        · obtain ⟨ha, t, ht, hd⟩ := h
          exact ⟨ha.symm, t⁻¹, inv_ne_zero ht, by rw [hd]; field_simp [ht]⟩
        · exact h.symm
        · obtain ⟨ha, r, hr, hα, hb⟩ := h
          exact ⟨ha.symm, r⁻¹, inv_ne_zero hr, by rw [hα]; field_simp [hr],
            by rw [hb]; field_simp [hr]⟩
        · obtain ⟨p, hp, hb⟩ := h
          exact ⟨p⁻¹, inv_ne_zero hp, by rw [hb]; field_simp [hp]⟩⟩)
        (fun ⟨h2, h⟩ ↦ Or.inr ⟨h2, h.symm⟩)
      trans := fun {x y z} h₁ h₂ ↦ by
        rcases h₁ with ⟨h2, h₁⟩ | ⟨_, rfl⟩
        · rcases h₂ with ⟨_, h₂⟩ | ⟨h2', rfl⟩
          · refine Or.inl ⟨h2, ?_⟩
            rcases x with ⟨_, _, _⟩ | ⟨_⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;>
              rcases y with ⟨_, _, _⟩ | ⟨_⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;>
              rcases z with ⟨_, _, _⟩ | ⟨_⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;>
              (try exact False.elim h₁) <;> try exact False.elim h₂
            · obtain ⟨ha₁, t₁, ht₁, hd₁⟩ := h₁; obtain ⟨ha₂, t₂, ht₂, hd₂⟩ := h₂
              exact ⟨ha₂.trans ha₁, t₂ * t₁, mul_ne_zero ht₂ ht₁, by rw [hd₂, hd₁]; ring⟩
            · exact h₂.trans h₁
            · obtain ⟨ha₁, r₁, hr₁, hα₁, hb₁⟩ := h₁
              obtain ⟨ha₂, r₂, hr₂, hα₂, hb₂⟩ := h₂
              exact ⟨ha₂.trans ha₁, r₂ * r₁, mul_ne_zero hr₂ hr₁,
                by rw [hα₂, hα₁]; ring, by rw [hb₂, hb₁]; ring⟩
            · obtain ⟨p₁, hp₁, hb₁⟩ := h₁; obtain ⟨p₂, hp₂, hb₂⟩ := h₂
              exact ⟨p₂ * p₁, mul_ne_zero hp₂ hp₁, by rw [hb₂, hb₁]; ring⟩
          · exact absurd h2' h2
        · exact h₂ }

/-- Canonical isomorphism classes of nontrivial 2D associative Frobenius pairs (`Char(F) ≠ 2`). -/
abbrev FrobClassCharNe2 (F : Type*) [Field F] := Quotient (frobCharNe2Setoid F)

/-- Exact `FrobeniusPairEquiv` criterion for `FrobParamCharNe2` when `(2 : F) ≠ 0`. -/
theorem nonempty_pairEquiv_frobParamCharNe2_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (x y : FrobParamCharNe2 F) :
    Nonempty (bilinOfMatrix x.toMat x.toForm ≃ₚ[F] bilinOfMatrix y.toMat y.toForm) ↔
      (frobCharNe2Setoid F).r x y := by
  have h2eq : ((2 : F) = 0) ↔ False := iff_false_intro h2
  have h2ne : ((2 : F) ≠ 0) ↔ True := iff_true_intro h2
  change _ ↔ ((2 : F) ≠ 0 ∧ _) ∨ ((2 : F) = 0 ∧ _)
  simp only [h2ne, h2eq, false_and, or_false, true_and]
  have d1 := pairwise_disjoint_pairEquiv_charNe2 h2 (one_ne_zero (α := F))
  let Z : Matrix (Fin 2) (Fin 2) F := 0
  rcases x with ⟨a, d, _⟩ | ⟨a⟩ | ⟨α₄, a, b, hα, _⟩ | ⟨b, _⟩ <;>
    rcases y with ⟨a', d', _⟩ | ⟨a'⟩ | ⟨α'₄, a', b', hα', _⟩ | ⟨b', _⟩
  · exact pairEquiv_algA3_100_iff a d a' d'
  · exact iff_of_false (d1 _ _ Z Z).1 id
  · exact iff_of_false ((pairwise_disjoint_pairEquiv_charNe2 h2 hα') _ Z _ Z).2.1 id
  · exact iff_of_false (d1 _ Z Z _).2.2.1 id
  · exact iff_of_false (fun ⟨e⟩ ↦ (d1 _ _ Z Z).1 ⟨e.symm⟩) id
  · exact pairEquiv_algA3_half_0_half_iff h2 a a'
  · exact iff_of_false ((pairwise_disjoint_pairEquiv_charNe2 h2 hα') Z _ _ Z).2.2.2.1 id
  · exact iff_of_false (d1 Z _ Z _).2.2.2.2.1 id
  · exact iff_of_false (fun ⟨e⟩ ↦
      ((pairwise_disjoint_pairEquiv_charNe2 h2 hα) _ Z _ Z).2.1 ⟨e.symm⟩) id
  · exact iff_of_false (fun ⟨e⟩ ↦
      ((pairwise_disjoint_pairEquiv_charNe2 h2 hα) Z _ _ Z).2.2.2.1 ⟨e.symm⟩) id
  · exact pairEquiv_algA3_half_a4_half_iff h2 α₄ α'₄ a b a' b'
  · exact iff_of_false ((pairwise_disjoint_pairEquiv_charNe2 h2 hα) Z Z _ _).2.2.2.2.2 id
  · exact iff_of_false (fun ⟨e⟩ ↦ (d1 _ Z Z _).2.2.1 ⟨e.symm⟩) id
  · exact iff_of_false (fun ⟨e⟩ ↦ (d1 Z _ Z _).2.2.2.2.1 ⟨e.symm⟩) id
  · exact iff_of_false (fun ⟨e⟩ ↦
      ((pairwise_disjoint_pairEquiv_charNe2 h2 hα') Z Z _ _).2.2.2.2.2 ⟨e.symm⟩) id
  · exact pairEquiv_algA13_iff b b'

/-- Unique-class classification of nontrivial 2D associative Frobenius pairs (`Char(F) ≠ 2`). -/
theorem existsUnique_frobClass_charNe2 {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) ≠ 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    {σ : LinearMap.BilinForm F A} (hFrob : IsFrobeniusPair σ) :
    ∃! c : FrobClassCharNe2 F,
      Nonempty (σ ≃ₚ[F] bilinOfMatrix c.out.toMat c.out.toForm) := by
  refine existsUnique_frobQuotient (frobCharNe2Setoid F) FrobParamCharNe2.toMat
    FrobParamCharNe2.toForm ?_ (nonempty_pairEquiv_frobParamCharNe2_iff h2)
  rcases frobenius_classification_charNe2 h2 hdim hnz hFrob with
    ⟨a, d, had, h⟩ | ⟨a, h⟩ | ⟨α₄, a, b, hα, hdet, h⟩ | ⟨b, hb, h⟩
  exacts [⟨.a3_100 a d had, h⟩, ⟨.a3_half0 a, h⟩, ⟨.a3_half α₄ a b hα hdet, h⟩, ⟨.a13 b hb, h⟩]

/-- Canonical parameter family for nontrivial 2D associative Frobenius pairs (`Char(F) = 2`). -/
inductive FrobParamChar2 (F : Type*) [Field F] where
  | a3_100 (a d : F) (had : a * d ≠ 0)
  | a4_diag (β₁ d : F) (hβd : β₁ * d ≠ 0)
  | a4_antidiag (β₁ b : F) (hb : b ≠ 0)
  | a11_diag (β₁ d : F) (hβ : β₁ ≠ 0) (hd : d ≠ 0)
  | a11_antidiag (β₁ : F)
  | a12 (a b : F) (hb : b ≠ 0)

/-- Structure-constants matrix of a `FrobParamChar2` representative. -/
@[expose] def FrobParamChar2.toMat {F : Type*} [Field F] : FrobParamChar2 F → StructMatrix F
  | .a3_100 _ _ _ => algA3_2_100 F
  | .a4_diag β₁ _ _ => algA4_2 β₁
  | .a4_antidiag β₁ _ _ => algA4_2 β₁
  | .a11_diag β₁ _ _ _ => algA11_2 β₁
  | .a11_antidiag β₁ => algA11_2 β₁
  | .a12 _ _ _ => algA12_2 F

/-- Bilinear-form matrix of a `FrobParamChar2` representative. -/
@[expose] def FrobParamChar2.toForm {F : Type*} [Field F] :
    FrobParamChar2 F → Matrix (Fin 2) (Fin 2) F
  | .a3_100 a d _ => mat2 a 0 0 d
  | .a4_diag β₁ d _ => mat2 (β₁ * d) 0 0 d
  | .a4_antidiag _ b _ => mat2 b b b 0
  | .a11_diag β₁ d _ _ => mat2 (β₁ * d) 0 0 d
  | .a11_antidiag _ => mat2 0 1 1 0
  | .a12 a b _ => mat2 a b b 0

@[simp] theorem FrobParamChar2.toMat_a3_100 {F : Type*} [Field F] (a d : F) (had : a * d ≠ 0) :
    (FrobParamChar2.a3_100 a d had).toMat = algA3_2_100 F := rfl
@[simp] theorem FrobParamChar2.toMat_a4_diag {F : Type*} [Field F] (β₁ d : F) (hβd : β₁ * d ≠ 0) :
    (FrobParamChar2.a4_diag β₁ d hβd).toMat = algA4_2 β₁ := rfl
@[simp] theorem FrobParamChar2.toMat_a4_antidiag {F : Type*} [Field F] (β₁ b : F) (hb : b ≠ 0) :
    (FrobParamChar2.a4_antidiag β₁ b hb).toMat = algA4_2 β₁ := rfl
@[simp] theorem FrobParamChar2.toMat_a11_diag {F : Type*} [Field F] (β₁ d : F) (hβ : β₁ ≠ 0)
    (hd : d ≠ 0) : (FrobParamChar2.a11_diag β₁ d hβ hd).toMat = algA11_2 β₁ := rfl
@[simp] theorem FrobParamChar2.toMat_a11_antidiag {F : Type*} [Field F] (β₁ : F) :
    (FrobParamChar2.a11_antidiag β₁).toMat = algA11_2 β₁ := rfl
@[simp] theorem FrobParamChar2.toMat_a12 {F : Type*} [Field F] (a b : F) (hb : b ≠ 0) :
    (FrobParamChar2.a12 a b hb).toMat = algA12_2 F := rfl

@[simp] theorem FrobParamChar2.toForm_a3_100 {F : Type*} [Field F] (a d : F) (had : a * d ≠ 0) :
    (FrobParamChar2.a3_100 a d had).toForm = mat2 a 0 0 d := rfl
@[simp] theorem FrobParamChar2.toForm_a4_diag {F : Type*} [Field F] (β₁ d : F) (hβd : β₁ * d ≠ 0) :
    (FrobParamChar2.a4_diag β₁ d hβd).toForm = mat2 (β₁ * d) 0 0 d := rfl
@[simp] theorem FrobParamChar2.toForm_a4_antidiag {F : Type*} [Field F] (β₁ b : F) (hb : b ≠ 0) :
    (FrobParamChar2.a4_antidiag β₁ b hb).toForm = mat2 b b b 0 := rfl
@[simp] theorem FrobParamChar2.toForm_a11_diag {F : Type*} [Field F] (β₁ d : F) (hβ : β₁ ≠ 0)
    (hd : d ≠ 0) : (FrobParamChar2.a11_diag β₁ d hβ hd).toForm = mat2 (β₁ * d) 0 0 d := rfl
@[simp] theorem FrobParamChar2.toForm_a11_antidiag {F : Type*} [Field F] (β₁ : F) :
    (FrobParamChar2.a11_antidiag β₁).toForm = mat2 0 1 1 0 := rfl
@[simp] theorem FrobParamChar2.toForm_a12 {F : Type*} [Field F] (a b : F) (hb : b ≠ 0) :
    (FrobParamChar2.a12 a b hb).toForm = mat2 a b b 0 := rfl

/-- Every `FrobParamChar2` representative defines a Frobenius pair. -/
theorem FrobParamChar2.isFrobeniusPair {F : Type*} [Field F] (x : FrobParamChar2 F) :
    IsFrobeniusPair (bilinOfMatrix x.toMat x.toForm) := by
  rcases x with ⟨a, d, had⟩ | ⟨β₁, d, hβd⟩ | ⟨β₁, b, hb⟩ | ⟨β₁, d, hβ, hd⟩ | ⟨β₁⟩ | ⟨a, b, hb⟩
  · exact isFrobeniusPair_algA3_2_100 had
  · exact isFrobeniusPair_algA4_2_diag hβd
  · exact isFrobeniusPair_algA4_2_antidiag β₁ hb
  · exact isFrobeniusPair_algA11_2_diag hβ hd
  · exact isFrobeniusPair_algA11_2_antidiag β₁
  · exact isFrobeniusPair_algA12_2 a hb

/-- Setoid identifying Frobenius-pair isomorphic `FrobParamChar2` parameters (`Char(F) = 2`). -/
@[expose] def frobChar2Setoid (F : Type*) [Field F] : Setoid (FrobParamChar2 F) where
  r x y := ((2 : F) = 0 ∧ match x, y with
    | .a3_100 a d _, .a3_100 a' d' _ => a' = a ∧ ∃ t : F, t ≠ 0 ∧ d' = t ^ 2 * d
    | .a4_diag β₁ d _, .a4_diag β'₁ d' _ => β'₁ = β₁ ∧ d' = d
    | .a4_antidiag β₁ b _, .a4_antidiag β'₁ b' _ => b' = b ∧ ∃ r : F, β'₁ = β₁ + r + r ^ 2
    | .a11_diag β₁ d _ _, .a11_diag β'₁ d' _ _ => d' = d ∧ ∃ q : F, q ≠ 0 ∧ β'₁ = q ^ 2 * β₁
    | .a11_antidiag β₁, .a11_antidiag β'₁ => ∃ r : F, β'₁ = β₁ + r ^ 2
    | .a12 a b _, .a12 a' b' _ => ∃ p : F, p ≠ 0 ∧ a' = p ^ 2 * a ∧ b' = p ^ 3 * b
    | _, _ => False) ∨ ((2 : F) ≠ 0 ∧ x = y)
  iseqv :=
    { refl := fun x ↦ (em ((2 : F) = 0)).elim (fun h2 ↦ Or.inl ⟨h2, by
        rcases x with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_⟩ | ⟨_, _, _⟩
        · exact ⟨rfl, 1, one_ne_zero, by ring⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, 0, by simp⟩
        · exact ⟨rfl, 1, one_ne_zero, by simp⟩
        · exact ⟨0, by simp⟩
        · exact ⟨1, one_ne_zero, by simp, by simp⟩⟩)
        (fun h2 ↦ Or.inr ⟨h2, rfl⟩)
      symm := fun {x y} h ↦ h.elim (fun ⟨h2, h⟩ ↦ Or.inl ⟨h2, by
        rcases x with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_⟩ | ⟨_, _, _⟩ <;>
          rcases y with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_⟩ | ⟨_, _, _⟩ <;>
          try exact False.elim h
        · obtain ⟨ha, t, ht, hd⟩ := h
          exact ⟨ha.symm, t⁻¹, inv_ne_zero ht, by rw [hd]; field_simp [ht]⟩
        · exact ⟨h.1.symm, h.2.symm⟩
        · obtain ⟨hb, r, hβ⟩ := h
          exact ⟨hb.symm, r, by linear_combination -hβ - r * h2 - r ^ 2 * h2⟩
        · obtain ⟨hd, q, hq, hβ⟩ := h
          exact ⟨hd.symm, q⁻¹, inv_ne_zero hq, by rw [hβ]; field_simp [hq]⟩
        · obtain ⟨r, hβ⟩ := h
          exact ⟨r, by linear_combination -hβ - r ^ 2 * h2⟩
        · obtain ⟨p, hp, ha, hb⟩ := h
          exact ⟨p⁻¹, inv_ne_zero hp, by rw [ha]; field_simp [hp],
            by rw [hb]; field_simp [hp]⟩⟩)
        (fun ⟨h2, h⟩ ↦ Or.inr ⟨h2, h.symm⟩)
      trans := fun {x y z} h₁ h₂ ↦ by
        rcases h₁ with ⟨h2, h₁⟩ | ⟨_, rfl⟩
        · rcases h₂ with ⟨_, h₂⟩ | ⟨h2', rfl⟩
          · refine Or.inl ⟨h2, ?_⟩
            rcases x with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_⟩ | ⟨_, _, _⟩ <;>
              rcases y with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_⟩ | ⟨_, _, _⟩ <;>
              rcases z with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_⟩ | ⟨_, _, _⟩ <;>
              (try exact False.elim h₁) <;> try exact False.elim h₂
            · obtain ⟨ha₁, t₁, ht₁, hd₁⟩ := h₁; obtain ⟨ha₂, t₂, ht₂, hd₂⟩ := h₂
              exact ⟨ha₂.trans ha₁, t₂ * t₁, mul_ne_zero ht₂ ht₁, by rw [hd₂, hd₁]; ring⟩
            · exact ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩
            · obtain ⟨hb₁, r₁, hβ₁⟩ := h₁; obtain ⟨hb₂, r₂, hβ₂⟩ := h₂
              exact ⟨hb₂.trans hb₁, r₁ + r₂,
                by linear_combination hβ₂ + hβ₁ - (r₁ * r₂) * h2⟩
            · obtain ⟨hd₁, q₁, hq₁, hβ₁⟩ := h₁; obtain ⟨hd₂, q₂, hq₂, hβ₂⟩ := h₂
              exact ⟨hd₂.trans hd₁, q₂ * q₁, mul_ne_zero hq₂ hq₁, by rw [hβ₂, hβ₁]; ring⟩
            · obtain ⟨r₁, hβ₁⟩ := h₁; obtain ⟨r₂, hβ₂⟩ := h₂
              exact ⟨r₁ + r₂, by linear_combination hβ₂ + hβ₁ - (r₁ * r₂) * h2⟩
            · obtain ⟨p₁, hp₁, ha₁, hb₁⟩ := h₁; obtain ⟨p₂, hp₂, ha₂, hb₂⟩ := h₂
              exact ⟨p₂ * p₁, mul_ne_zero hp₂ hp₁, by rw [ha₂, ha₁]; ring,
                by rw [hb₂, hb₁]; ring⟩
          · exact absurd h2 h2'
        · exact h₂ }

/-- Canonical isomorphism classes of nontrivial 2D associative Frobenius pairs (`Char(F) = 2`). -/
abbrev FrobClassChar2 (F : Type*) [Field F] := Quotient (frobChar2Setoid F)

private def frobParamChar2Idx {F : Type*} [Field F] : FrobParamChar2 F → ℕ
  | .a3_100 _ _ _ => 0 | .a4_diag _ _ _ => 1 | .a4_antidiag _ _ _ => 2
  | .a11_diag _ _ _ _ => 3 | .a11_antidiag _ => 4 | .a12 _ _ _ => 5

private theorem not_pairEquiv_frobParamChar2_of_lt {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {x y : FrobParamChar2 F} (hlt : frobParamChar2Idx x < frobParamChar2Idx y) :
    ¬ Nonempty (bilinOfMatrix x.toMat x.toForm ≃ₚ[F] bilinOfMatrix y.toMat y.toForm) := by
  have o1 : (1 : F) ≠ 0 := one_ne_zero
  let Z : Matrix (Fin 2) (Fin 2) F := 0
  rcases x with ⟨a, d, _⟩ | ⟨β₁, d, hβd⟩ | ⟨β₁, b, _⟩ | ⟨β₁, d, _, hd⟩ | ⟨β₁⟩ | ⟨a, b, _⟩ <;>
    rcases y with ⟨a', d', _⟩ | ⟨β'₁, d', hβd'⟩ | ⟨β'₁, b', _⟩ |
      ⟨β'₁, d', _, hd'⟩ | ⟨β'₁⟩ | ⟨a', b', _⟩ <;>
    simp only [frobParamChar2Idx] at hlt <;> try exact absurd hlt (by decide)
  · exact (pairwise_disjoint_pairEquiv_char2 h2 β'₁ 0 0 0 0 1
      (right_ne_zero_of_mul hβd') o1 _ Z).1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 0 β'₁ 0 0 b' 1 o1 o1 _ Z).2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 0 0 β'₁ 0 0 d' o1 hd' _ Z).2.2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 0 0 0 β'₁ 0 1 o1 o1 _ Z).2.2.2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 0 0 0 0 0 1 o1 o1 _ _).2.2.2.2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 β₁ β'₁ 0 0 b' 1
      (right_ne_zero_of_mul hβd) o1 Z Z).2.2.2.2.2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 β₁ 0 β'₁ 0 0 d'
      (right_ne_zero_of_mul hβd) hd' Z Z).2.2.2.2.2.2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 β₁ 0 0 β'₁ 0 1
      (right_ne_zero_of_mul hβd) o1 Z Z).2.2.2.2.2.2.2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 β₁ 0 0 0 0 1
      (right_ne_zero_of_mul hβd) o1 Z _).2.2.2.2.2.2.2.2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 0 β₁ β'₁ 0 b d' o1 hd' Z Z).2.2.2.2.2.2.2.2.2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 0 β₁ 0 β'₁ b 1 o1 o1 Z Z).2.2.2.2.2.2.2.2.2.2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 0 β₁ 0 0 b 1 o1 o1 Z _).2.2.2.2.2.2.2.2.2.2.2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 0 0 β₁ β'₁ 0 d
      (d := 1) o1 hd Z Z).2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 0 0 β₁ 0 0 d
      (d := 1) o1 hd Z _).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact (pairwise_disjoint_pairEquiv_char2 h2 0 0 0 β₁ 0 1 o1 o1 Z _).2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem not_frobChar2Setoid_of_ne_idx {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {x y : FrobParamChar2 F} (hne : frobParamChar2Idx x ≠ frobParamChar2Idx y) :
    ¬ (frobChar2Setoid F).r x y := by
  change ¬ (((2 : F) = 0 ∧ _) ∨ ((2 : F) ≠ 0 ∧ _))
  simp only [h2, ne_eq, not_true_eq_false, false_and, or_false, true_and]
  rcases x with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_⟩ | ⟨_, _, _⟩ <;>
    rcases y with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_⟩ | ⟨_, _, _⟩ <;>
    simp only [frobParamChar2Idx] at hne <;>
    first | exact absurd rfl hne | exact not_false

/-- Exact `FrobeniusPairEquiv` criterion for `FrobParamChar2` when `(2 : F) = 0`. -/
theorem nonempty_pairEquiv_frobParamChar2_iff {F : Type*} [Field F] (h2 : (2 : F) = 0)
    (x y : FrobParamChar2 F) :
    Nonempty (bilinOfMatrix x.toMat x.toForm ≃ₚ[F] bilinOfMatrix y.toMat y.toForm) ↔
      (frobChar2Setoid F).r x y := by
  rcases lt_trichotomy (frobParamChar2Idx x) (frobParamChar2Idx y) with hlt | heq | hgt
  · exact iff_of_false (not_pairEquiv_frobParamChar2_of_lt h2 hlt)
      (not_frobChar2Setoid_of_ne_idx h2 (Nat.ne_of_lt hlt))
  · change _ ↔ ((2 : F) = 0 ∧ _) ∨ ((2 : F) ≠ 0 ∧ _)
    simp only [h2, ne_eq, not_true_eq_false, false_and, or_false, true_and]
    rcases x with ⟨a, d, _⟩ | ⟨β₁, d, hβd⟩ | ⟨β₁, b, _⟩ | ⟨β₁, d, _, hd⟩ | ⟨β₁⟩ | ⟨a, b, _⟩ <;>
      rcases y with ⟨a', d', _⟩ | ⟨β'₁, d', _⟩ | ⟨β'₁, b', _⟩ |
        ⟨β'₁, d', _, _⟩ | ⟨β'₁⟩ | ⟨a', b', _⟩ <;>
      simp only [frobParamChar2Idx] at heq <;> try exact absurd heq (by decide)
    · exact pairEquiv_algA3_100_iff a d a' d'
    · exact pairEquiv_algA4_2_diag_iff h2 (right_ne_zero_of_mul hβd)
    · exact pairEquiv_algA4_2_antidiag_iff h2 β₁ β'₁ b b'
    · exact pairEquiv_algA11_2_diag_iff h2 hd
    · exact pairEquiv_algA11_2_antidiag_iff h2 β₁ β'₁
    · exact pairEquiv_algA12_2_iff h2 a b a' b'
  · exact iff_of_false (fun ⟨e⟩ ↦ not_pairEquiv_frobParamChar2_of_lt h2 hgt ⟨e.symm⟩)
      (not_frobChar2Setoid_of_ne_idx h2 (Nat.ne_of_gt hgt))

/-- Unique-class classification of nontrivial 2D associative Frobenius pairs (`Char(F) = 2`). -/
theorem existsUnique_frobClass_char2 {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (h2 : (2 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    {σ : LinearMap.BilinForm F A} (hFrob : IsFrobeniusPair σ) :
    ∃! c : FrobClassChar2 F,
      Nonempty (σ ≃ₚ[F] bilinOfMatrix c.out.toMat c.out.toForm) := by
  refine existsUnique_frobQuotient (frobChar2Setoid F) FrobParamChar2.toMat
    FrobParamChar2.toForm ?_ (nonempty_pairEquiv_frobParamChar2_iff h2)
  rcases frobenius_classification_char2 h2 hdim hnz hFrob with
    ⟨a, d, had, h⟩ | ⟨β₁, d, hβd, h⟩ | ⟨β₁, b, hb, h⟩ |
    ⟨β₁, d, hβ, hd, h⟩ | ⟨β₁, h⟩ | ⟨a, b, hb, h⟩
  exacts [⟨.a3_100 a d had, h⟩, ⟨.a4_diag β₁ d hβd, h⟩, ⟨.a4_antidiag β₁ b hb, h⟩,
    ⟨.a11_diag β₁ d hβ hd, h⟩, ⟨.a11_antidiag β₁, h⟩, ⟨.a12 a b hb, h⟩]

/-- Canonical parameter family for nontrivial 2D associative Frobenius pairs (`Char(F) = 3`). -/
abbrev FrobParamChar3 (F : Type*) [Field F] := FrobParamCharNe2 F

/-- Characteristic-`3` structure-constants matrix of a `FrobParamChar3` representative. -/
@[expose] def FrobParamChar3.toMat {F : Type*} [Field F] : FrobParamChar3 F → StructMatrix F
  | .a3_100 _ _ _ => algA3_3_100 F
  | .a3_half0 _ => algA3_3_2a42 (0 : F)
  | .a3_half α₄ _ _ _ _ => algA3_3_2a42 α₄
  | .a13 _ _ => algA13_3 F

/-- Bilinear-form matrix of a `FrobParamChar3` representative. -/
@[expose] def FrobParamChar3.toForm {F : Type*} [Field F] (x : FrobParamChar3 F) :
    Matrix (Fin 2) (Fin 2) F := FrobParamCharNe2.toForm x

theorem FrobParamChar3.toMat_eq_toMat {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (x : FrobParamChar3 F) : FrobParamChar3.toMat x = FrobParamCharNe2.toMat x := by
  rcases x with ⟨_, _, _⟩ | ⟨_⟩ | ⟨α₄, _, _, _, _⟩ | ⟨_, _⟩ <;>
    simp [FrobParamChar3.toMat, algA3_3_2a42_eq_algA3_half_a4_half h3]

/-- Every `FrobParamChar3` representative defines a Frobenius pair when `(3 : F) = 0`. -/
theorem FrobParamChar3.isFrobeniusPair {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (x : FrobParamChar3 F) :
    IsFrobeniusPair (bilinOfMatrix (FrobParamChar3.toMat x) (FrobParamChar3.toForm x)) := by
  rw [FrobParamChar3.toMat_eq_toMat h3]
  exact FrobParamCharNe2.isFrobeniusPair (two_ne_zero_of_three_eq_zero h3) x

/-- Setoid identifying Frobenius-pair isomorphic `FrobParamChar3` parameters (`Char(F) = 3`). -/
@[expose] def frobChar3Setoid (F : Type*) [Field F] : Setoid (FrobParamChar3 F) where
  r := (frobCharNe2Setoid F).r
  iseqv := (frobCharNe2Setoid F).iseqv

/-- Canonical isomorphism classes of nontrivial 2D associative Frobenius pairs (`Char(F) = 3`). -/
abbrev FrobClassChar3 (F : Type*) [Field F] := Quotient (frobChar3Setoid F)

/-- Exact `FrobeniusPairEquiv` criterion for `FrobParamChar3` when `(3 : F) = 0`. -/
theorem nonempty_pairEquiv_frobParamChar3_iff {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (x y : FrobParamChar3 F) :
    Nonempty (bilinOfMatrix (FrobParamChar3.toMat x) (FrobParamChar3.toForm x) ≃ₚ[F]
      bilinOfMatrix (FrobParamChar3.toMat y) (FrobParamChar3.toForm y)) ↔
      (frobChar3Setoid F).r x y := by
  rw [FrobParamChar3.toMat_eq_toMat h3 x, FrobParamChar3.toMat_eq_toMat h3 y]
  exact nonempty_pairEquiv_frobParamCharNe2_iff (two_ne_zero_of_three_eq_zero h3) x y

/-- Unique-class classification of nontrivial 2D associative Frobenius pairs (`Char(F) = 3`). -/
theorem existsUnique_frobClass_char3 {F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] (h3 : (3 : F) = 0)
    (hdim : Module.finrank F A = 2) (hnz : NonAssocAlgebra.IsNonZeroMul A)
    {σ : LinearMap.BilinForm F A} (hFrob : IsFrobeniusPair σ) :
    ∃! c : FrobClassChar3 F,
      Nonempty (σ ≃ₚ[F]
        bilinOfMatrix (FrobParamChar3.toMat c.out) (FrobParamChar3.toForm c.out)) := by
  refine existsUnique_frobQuotient (frobChar3Setoid F) FrobParamChar3.toMat
    FrobParamChar3.toForm ?_ (nonempty_pairEquiv_frobParamChar3_iff h3)
  rcases frobenius_classification_char3 h3 hdim hnz hFrob with
    ⟨a, d, had, h⟩ | ⟨a, h⟩ | ⟨α₄, a, b, hα, hdet, h⟩ | ⟨b, hb, h⟩
  exacts [⟨.a3_100 a d had, h⟩, ⟨.a3_half0 a, h⟩, ⟨.a3_half α₄ a b hα hdet, h⟩, ⟨.a13 b hb, h⟩]

/-- Canonical parameter family for 2D unital Frobenius algebras (`Char(F) ≠ 2`). -/
inductive UnitalFrobParamCharNe2 (F : Type*) [Field F] where
  | a3_half0 (a : F)
  | a3_half (α₄ a b : F) (hα : α₄ ≠ 0) (hdet : 2 * α₄ * a ^ 2 - b ^ 2 ≠ 0)

/-- Embed `UnitalFrobParamCharNe2` into `FrobParamCharNe2`. -/
@[expose] def UnitalFrobParamCharNe2.toFrobParam {F : Type*} [Field F] :
    UnitalFrobParamCharNe2 F → FrobParamCharNe2 F
  | .a3_half0 a => .a3_half0 a
  | .a3_half α₄ a b hα hdet => .a3_half α₄ a b hα hdet

/-- Structure-constants matrix of a `UnitalFrobParamCharNe2` representative. -/
@[expose] def UnitalFrobParamCharNe2.toMat {F : Type*} [Field F]
    (x : UnitalFrobParamCharNe2 F) : StructMatrix F := x.toFrobParam.toMat

/-- Bilinear-form matrix of a `UnitalFrobParamCharNe2` representative. -/
@[expose] def UnitalFrobParamCharNe2.toForm {F : Type*} [Field F]
    (x : UnitalFrobParamCharNe2 F) : Matrix (Fin 2) (Fin 2) F := x.toFrobParam.toForm

theorem UnitalFrobParamCharNe2.isFrobeniusPair {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (x : UnitalFrobParamCharNe2 F) : IsFrobeniusPair (bilinOfMatrix x.toMat x.toForm) :=
  x.toFrobParam.isFrobeniusPair h2

theorem UnitalFrobParamCharNe2.isUnitalAlg {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (x : UnitalFrobParamCharNe2 F) : IsUnitalAlg x.toMat.Alg := by
  rcases x with ⟨_⟩ | ⟨α₄, _, _, _, _⟩ <;> exact isUnitalAlg_algA3_half_a4_half h2 _

/-- Setoid identifying Frobenius-pair isomorphic `UnitalFrobParamCharNe2` parameters. -/
@[expose] def unitalFrobCharNe2Setoid (F : Type*) [Field F] :
    Setoid (UnitalFrobParamCharNe2 F) :=
  Setoid.comap UnitalFrobParamCharNe2.toFrobParam (frobCharNe2Setoid F)

/-- Canonical isomorphism classes of 2D unital Frobenius algebras (`Char(F) ≠ 2`). -/
abbrev UnitalFrobClassCharNe2 (F : Type*) [Field F] := Quotient (unitalFrobCharNe2Setoid F)

theorem nonempty_pairEquiv_unitalFrobParamCharNe2_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (x y : UnitalFrobParamCharNe2 F) :
    Nonempty (bilinOfMatrix x.toMat x.toForm ≃ₚ[F] bilinOfMatrix y.toMat y.toForm) ↔
      (unitalFrobCharNe2Setoid F).r x y :=
  nonempty_pairEquiv_frobParamCharNe2_iff h2 x.toFrobParam y.toFrobParam

/-- Unique-class classification of 2D unital Frobenius algebras (`Char(F) ≠ 2`). -/
theorem existsUnique_unitalFrobClass_charNe2 {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (h2 : (2 : F) ≠ 0) (hdim : Module.finrank F A = 2) {σ : LinearMap.BilinForm F A}
    (hFrob : IsFrobeniusPair σ) :
    ∃! c : UnitalFrobClassCharNe2 F,
      Nonempty (σ ≃ₚ[F] bilinOfMatrix c.out.toMat c.out.toForm) := by
  refine existsUnique_frobQuotient (unitalFrobCharNe2Setoid F) UnitalFrobParamCharNe2.toMat
    UnitalFrobParamCharNe2.toForm ?_ (nonempty_pairEquiv_unitalFrobParamCharNe2_iff h2)
  rcases (unital_frobenius_classification_charNe2 h2 hdim).mp hFrob with
    ⟨a, h⟩ | ⟨α₄, a, b, hα, hdet, h⟩
  exacts [⟨.a3_half0 a, h⟩, ⟨.a3_half α₄ a b hα hdet, h⟩]

/-- Canonical parameter family for 2D unital Frobenius algebras (`Char(F) = 2`). -/
inductive UnitalFrobParamChar2 (F : Type*) [Field F] where
  | a4_diag (β₁ d : F) (hβd : β₁ * d ≠ 0)
  | a4_antidiag (β₁ b : F) (hb : b ≠ 0)
  | a11_diag (β₁ d : F) (hβ : β₁ ≠ 0) (hd : d ≠ 0)
  | a11_antidiag (β₁ : F)

/-- Embed `UnitalFrobParamChar2` into `FrobParamChar2`. -/
@[expose] def UnitalFrobParamChar2.toFrobParam {F : Type*} [Field F] :
    UnitalFrobParamChar2 F → FrobParamChar2 F
  | .a4_diag β₁ d hβd => .a4_diag β₁ d hβd
  | .a4_antidiag β₁ b hb => .a4_antidiag β₁ b hb
  | .a11_diag β₁ d hβ hd => .a11_diag β₁ d hβ hd
  | .a11_antidiag β₁ => .a11_antidiag β₁

/-- Structure-constants matrix of a `UnitalFrobParamChar2` representative. -/
@[expose] def UnitalFrobParamChar2.toMat {F : Type*} [Field F]
    (x : UnitalFrobParamChar2 F) : StructMatrix F := x.toFrobParam.toMat

/-- Bilinear-form matrix of a `UnitalFrobParamChar2` representative. -/
@[expose] def UnitalFrobParamChar2.toForm {F : Type*} [Field F]
    (x : UnitalFrobParamChar2 F) : Matrix (Fin 2) (Fin 2) F := x.toFrobParam.toForm

theorem UnitalFrobParamChar2.isFrobeniusPair {F : Type*} [Field F]
    (x : UnitalFrobParamChar2 F) : IsFrobeniusPair (bilinOfMatrix x.toMat x.toForm) :=
  x.toFrobParam.isFrobeniusPair

theorem UnitalFrobParamChar2.isUnitalAlg {F : Type*} [Field F]
    (x : UnitalFrobParamChar2 F) : IsUnitalAlg x.toMat.Alg := by
  rcases x with ⟨β₁, _, _⟩ | ⟨β₁, _, _⟩ | ⟨β₁, _, _, _⟩ | ⟨β₁⟩
  exacts [isUnitalAlg_algA4_2 β₁, isUnitalAlg_algA4_2 β₁,
    isUnitalAlg_algA11_2 β₁, isUnitalAlg_algA11_2 β₁]

/-- Setoid identifying Frobenius-pair isomorphic `UnitalFrobParamChar2` parameters. -/
@[expose] def unitalFrobChar2Setoid (F : Type*) [Field F] :
    Setoid (UnitalFrobParamChar2 F) :=
  Setoid.comap UnitalFrobParamChar2.toFrobParam (frobChar2Setoid F)

/-- Canonical isomorphism classes of 2D unital Frobenius algebras (`Char(F) = 2`). -/
abbrev UnitalFrobClassChar2 (F : Type*) [Field F] := Quotient (unitalFrobChar2Setoid F)

theorem nonempty_pairEquiv_unitalFrobParamChar2_iff {F : Type*} [Field F] (h2 : (2 : F) = 0)
    (x y : UnitalFrobParamChar2 F) :
    Nonempty (bilinOfMatrix x.toMat x.toForm ≃ₚ[F] bilinOfMatrix y.toMat y.toForm) ↔
      (unitalFrobChar2Setoid F).r x y :=
  nonempty_pairEquiv_frobParamChar2_iff h2 x.toFrobParam y.toFrobParam

/-- Unique-class classification of 2D unital Frobenius algebras (`Char(F) = 2`). -/
theorem existsUnique_unitalFrobClass_char2 {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (h2 : (2 : F) = 0) (hdim : Module.finrank F A = 2) {σ : LinearMap.BilinForm F A}
    (hFrob : IsFrobeniusPair σ) :
    ∃! c : UnitalFrobClassChar2 F,
      Nonempty (σ ≃ₚ[F] bilinOfMatrix c.out.toMat c.out.toForm) := by
  refine existsUnique_frobQuotient (unitalFrobChar2Setoid F) UnitalFrobParamChar2.toMat
    UnitalFrobParamChar2.toForm ?_ (nonempty_pairEquiv_unitalFrobParamChar2_iff h2)
  rcases (unital_frobenius_classification_char2 h2 hdim).mp hFrob with
    ⟨β₁, d, hβd, h⟩ | ⟨β₁, b, hb, h⟩ | ⟨β₁, d, hβ, hd, h⟩ | ⟨β₁, h⟩
  exacts [⟨.a4_diag β₁ d hβd, h⟩, ⟨.a4_antidiag β₁ b hb, h⟩,
    ⟨.a11_diag β₁ d hβ hd, h⟩, ⟨.a11_antidiag β₁, h⟩]

/-- Canonical parameter family for 2D unital Frobenius algebras (`Char(F) = 3`). -/
abbrev UnitalFrobParamChar3 (F : Type*) [Field F] := UnitalFrobParamCharNe2 F

/-- Characteristic-`3` structure-constants matrix of a `UnitalFrobParamChar3` representative. -/
@[expose] def UnitalFrobParamChar3.toMat {F : Type*} [Field F]
    (x : UnitalFrobParamChar3 F) : StructMatrix F := FrobParamChar3.toMat x.toFrobParam

/-- Bilinear-form matrix of a `UnitalFrobParamChar3` representative. -/
@[expose] def UnitalFrobParamChar3.toForm {F : Type*} [Field F]
    (x : UnitalFrobParamChar3 F) : Matrix (Fin 2) (Fin 2) F := UnitalFrobParamCharNe2.toForm x

theorem UnitalFrobParamChar3.isFrobeniusPair {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (x : UnitalFrobParamChar3 F) :
    IsFrobeniusPair
      (bilinOfMatrix (UnitalFrobParamChar3.toMat x) (UnitalFrobParamChar3.toForm x)) :=
  FrobParamChar3.isFrobeniusPair h3 x.toFrobParam

theorem UnitalFrobParamChar3.isUnitalAlg {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (x : UnitalFrobParamChar3 F) : IsUnitalAlg (UnitalFrobParamChar3.toMat x).Alg := by
  rcases x with ⟨_⟩ | ⟨α₄, _, _, _, _⟩ <;> exact isUnitalAlg_algA3_3_2a42 h3 _

/-- Setoid identifying Frobenius-pair isomorphic `UnitalFrobParamChar3` parameters. -/
@[expose] def unitalFrobChar3Setoid (F : Type*) [Field F] :
    Setoid (UnitalFrobParamChar3 F) :=
  Setoid.comap UnitalFrobParamCharNe2.toFrobParam (frobChar3Setoid F)

/-- Canonical isomorphism classes of 2D unital Frobenius algebras (`Char(F) = 3`). -/
abbrev UnitalFrobClassChar3 (F : Type*) [Field F] := Quotient (unitalFrobChar3Setoid F)

theorem nonempty_pairEquiv_unitalFrobParamChar3_iff {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (x y : UnitalFrobParamChar3 F) :
    Nonempty (bilinOfMatrix (UnitalFrobParamChar3.toMat x) (UnitalFrobParamChar3.toForm x) ≃ₚ[F]
      bilinOfMatrix (UnitalFrobParamChar3.toMat y) (UnitalFrobParamChar3.toForm y)) ↔
      (unitalFrobChar3Setoid F).r x y :=
  nonempty_pairEquiv_frobParamChar3_iff h3 x.toFrobParam y.toFrobParam

/-- Unique-class classification of 2D unital Frobenius algebras (`Char(F) = 3`). -/
theorem existsUnique_unitalFrobClass_char3 {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (h3 : (3 : F) = 0) (hdim : Module.finrank F A = 2) {σ : LinearMap.BilinForm F A}
    (hFrob : IsFrobeniusPair σ) :
    ∃! c : UnitalFrobClassChar3 F,
      Nonempty (σ ≃ₚ[F]
        bilinOfMatrix (UnitalFrobParamChar3.toMat c.out) (UnitalFrobParamChar3.toForm c.out)) := by
  refine existsUnique_frobQuotient (unitalFrobChar3Setoid F) UnitalFrobParamChar3.toMat
    UnitalFrobParamChar3.toForm ?_ (nonempty_pairEquiv_unitalFrobParamChar3_iff h3)
  rcases (unital_frobenius_classification_char3 h3 hdim).mp hFrob with
    ⟨a, h⟩ | ⟨α₄, a, b, hα, hdet, h⟩
  exacts [⟨.a3_half0 a, h⟩, ⟨.a3_half α₄ a b hα hdet, h⟩]

end QuotientClassifications

end Papers.arxiv_2308_05246
