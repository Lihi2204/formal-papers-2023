module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bayer, Aleksey Gonus, Christoph
   Benzmüller, Dana S. Scott, "Category Theory in Isabelle/HOL as a Basis for Meta-logical
   Investigation", arXiv:2306.09074 (v1), https://arxiv.org/abs/2306.09074, DOI:
   https://doi.org/10.1007/978-3-031-42753-4_5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Papers.arxiv_2306_09074.MonoidalClosed

/-!
# Section 4 (Part 2): Symmetric Monoidal Closed Categories and IMLL Double Negation

Formalizes Definition 11, Figure 3 (`fig:smcc`), the right closed structure theorem, and
Propositions 1 and 2 (`prop:double_neg_in_smcc`, `prop:double_neg_as_nat_is`) of Bayer, Gonus,
Benzmüller, and Scott (`arXiv:2306.09074v1`):
- **Definition 11 (`def:smcc`, `paper.tex:346-349`) & Figure 3 (`fig:smcc`, `paper.tex:354-359`)**:
  Symmetric Monoidal Closed Categories (`FreeSMCC` and `SymmetricMonClosedCat` with distinguished
  falsehood identity morphism `FalseM` / `⊥_m`).
- **Right Closed Structure in Any SMCC (`paper.tex:329, 351`)**:
  Proves that in any SMCC, setting `A ⊸_r C := A ⊸ C`, `Φ_r(A, B, f) := Φ(A, B, f · γ_{A,B})`,
  and `Ψ_r(A, C, g) := Ψ(A, C, g) · γ_{dom g, A}` defines a valid right closed structure (both in
  the one-sorted free-logic setting and on `Mathlib`'s `[SymmetricCategory C] [MonoidalClosed C]`).
- **Proposition 1 (`prop:double_neg_in_smcc`, `paper.tex:369-372`)**:
  Existence of the double-negation morphism `δ_A : A → (A ⊸ ⊥) ⊸ ⊥` for every identity `A` in any
  SMCC, proved both in `SymmetricMonClosedCat α` and on `Mathlib`'s canonical `MonoidalClosed` +
  `SymmetricCategory` carriers.
- **Proposition 2 (`prop:double_neg_as_nat_is`, `paper.tex:378-381`)**:
  Naturality of the double-negation morphism `δ_A : A → (A ⊸ ⊥) ⊸ ⊥` in any SMCC (proved both as
  a `FreeNatTrans2` and `FreeNatTrans1` in `SymmetricMonClosedCat α` and as a
  `CategoryTheory.NatTrans (𝟭 C) (mathlibDoubleNegFunctor bot)` in `Mathlib`), together with
  sharpness theorems (`not_isIso_mathlibDeltaNatTrans_empty_bool`,
  `not_isIso_mathlibDeltaNatTrans_empty`) showing that while the proposition's bracketed heading
  mentions "Natural Isomorphism", the double-negation natural transformation stated in the
  proposition body (`paper.tex:380`) is not in general an isomorphism.

## Main declarations

- `Papers.«arxiv-2306.09074».FreeSMCC`, `SymmetricMonClosedCat`: Definition 11 (`def:smcc`) and
  Figure 3 (`fig:smcc`).
- `Papers.«arxiv-2306.09074».FreeRightClosedMonoidal`,
  `Papers.«arxiv-2306.09074».FreeSMCC.toFreeRightClosedMonoidal`,
  `Papers.«arxiv-2306.09074».mathlibRightClosedHomEquiv`: Right closed structure in any SMCC
  (`paper.tex:329, 351`).
- `Papers.«arxiv-2306.09074».SymmetricMonClosedCat.delta`,
  `Papers.«arxiv-2306.09074».SymmetricMonClosedCat.prop_double_neg_in_smcc`,
  `Papers.«arxiv-2306.09074».mathlibDelta`,
  `Papers.«arxiv-2306.09074».prop_double_neg_in_smcc_mathlib`: Proposition 1
  (`prop:double_neg_in_smcc`, `paper.tex:369-372`).
- `Papers.«arxiv-2306.09074».SymmetricMonClosedCat.delta_naturality`,
  `Papers.«arxiv-2306.09074».SymmetricMonClosedCat.deltaNatTrans2`,
  `Papers.«arxiv-2306.09074».SymmetricMonClosedCat.deltaNatTrans1`,
  `Papers.«arxiv-2306.09074».mathlibDeltaNatTrans`,
  `Papers.«arxiv-2306.09074».not_isIso_mathlibDeltaNatTrans_empty_bool`,
  `Papers.«arxiv-2306.09074».not_isIso_mathlibDeltaNatTrans_empty`: Proposition 2
  (`prop:double_neg_as_nat_is`, `paper.tex:378-381`) and sharpness.
-/

public section

namespace Papers.arxiv_2306_09074

open CategoryTheory MonoidalCategory

universe u v

/-! ### Definition 11 & Figure 3: Symmetric Monoidal Closed Category
(`def:smcc`, `fig:smcc`, `paper.tex:346-359`) -/

/-- **Definition 11 (`def:smcc`, `paper.tex:346-349`)**:
A symmetric monoidal closed category (SMCC) is a monoidal category equipped with a symmetry `γ`
and a left closed structure `⊸`. -/
class FreeSMCC (α : Type u) extends FreeSymmetricMonoidalCategory α, FreeLeftClosedMonoidal α

/-- **Figure 3 (`fig:smcc`, `paper.tex:354-359`)**:
The Isabelle/HOL locale `SymmetricMonClosedCat` combines a symmetric monoidal closed category with
a distinguished identity morphism `FalseM` (`⊥_m`) satisfying `FM : IdEx FalseM` to interpret
negation `A ⊸ ⊥_m` in IMLL (`paper.tex:366-367`). -/
class SymmetricMonClosedCat (α : Type u) extends FreeSMCC α where
  /-- Fixed identity morphism `⊥_m` (`FalseM` in Figure 3) representing `⊥` in IMLL. -/
  FalseM : α
  /-- `FM`: `IdEx (⊥_m)`. -/
  idEx_FalseM : FreeCategory.IdEx FalseM

/-! ### Right Closed Structure in Any SMCC (`paper.tex:329, 351`) -/

/-- Right Closed Monoidal Structure (`paper.tex:329, 351`):
A right closed structure on a monoidal category `α` consists of a bifunctor `⊸_r` (`ihomR`) and
3-argument functions `Φ_r, Ψ_r` establishing a natural bijection
`C(B ⊗ A, C) ≃ C(B, A ⊸_r C)`. -/
structure FreeRightClosedMonoidal (α : Type u) [FreeMonoidalCategory α] where
  /-- Right internal hom bifunctor `x ⊸_r z`. -/
  ihomR : α → α → α
  /-- Right currying map `Φ_r(A, B, f)`. -/
  phiR : α → α → α → α
  /-- Right uncurrying map `Ψ_r(A, C, g)`. -/
  psiR : α → α → α → α
  /-- `A ⊸_r C` is an existing identity when `A` and `C` are existing identities. -/
  idEx_ihomR {A C : α} :
    FreeCategory.IdEx A → FreeCategory.IdEx C → FreeCategory.IdEx (ihomR A C)
  /-- Typing of `x ⊸_r z : (A ⊸_r C) → (A' ⊸_r C')` for `x : A' → A` and `z : C → C'`. -/
  isHom_ihomR {x z A A' C C' : α} :
    FreeCategory.IsHom x A' A → FreeCategory.IsHom z C C' →
      FreeCategory.IsHom (ihomR x z) (ihomR A C) (ihomR A' C')
  /-- Contravariant-covariant functoriality of `⊸_r`:
  `(x₂ · x₁) ⊸_r (z₂ · z₁) = (x₁ ⊸_r z₂) · (x₂ ⊸_r z₁)`. -/
  ihomR_comp {x₁ x₂ z₁ z₂ A'' A' A C C' C'' : α} :
    FreeCategory.IsHom x₁ A'' A' → FreeCategory.IsHom x₂ A' A →
      FreeCategory.IsHom z₁ C C' → FreeCategory.IsHom z₂ C' C'' →
        ihomR (FreeCategory.comp x₂ x₁) (FreeCategory.comp z₂ z₁) =
          FreeCategory.comp (ihomR x₁ z₂) (ihomR x₂ z₁)
  /-- (1) `(f : B ⊗ A → C) ∧ IdEx A ∧ IdEx B → Φ_r(A, B, f) : B → (A ⊸_r C)`. -/
  phiR_isHom {A B C f : α} :
    FreeCategory.IsHom f (FreeMonoidalCategory.tensor B A) C →
      FreeCategory.IdEx A → FreeCategory.IdEx B →
      FreeCategory.IsHom (phiR A B f) B (ihomR A C)
  /-- (2) `(g : B → A ⊸_r C) ∧ IdEx A ∧ IdEx B ∧ IdEx C → Ψ_r(A, C, g) : B ⊗ A → C`. -/
  psiR_isHom {A B C g : α} :
    FreeCategory.IsHom g B (ihomR A C) →
      FreeCategory.IdEx A → FreeCategory.IdEx B → FreeCategory.IdEx C →
      FreeCategory.IsHom (psiR A C g) (FreeMonoidalCategory.tensor B A) C
  /-- (3) `(f : B ⊗ A → C) ∧ IdEx A ∧ IdEx B → Ψ_r(A, C, Φ_r(A, B, f)) ≃ f`. -/
  psiR_phiR {A B C f : α} :
    FreeCategory.IsHom f (FreeMonoidalCategory.tensor B A) C →
      FreeCategory.IdEx A → FreeCategory.IdEx B →
      exEq FreeCategory.E (psiR A C (phiR A B f)) f
  /-- (4) `(g : B → A ⊸_r C) ∧ IdEx A ∧ IdEx B ∧ IdEx C → Φ_r(A, B, Ψ_r(A, C, g)) ≃ g`. -/
  phiR_psiR {A B C g : α} :
    FreeCategory.IsHom g B (ihomR A C) →
      FreeCategory.IdEx A → FreeCategory.IdEx B → FreeCategory.IdEx C →
      exEq FreeCategory.E (phiR A B (psiR A C g)) g
  /-- (5) Naturality of `Φ_r`: for `f : B ⊗ A → C`, `x : A' → A`, `y : B' → B`, `z : C → C'`,
  `Φ_r(dom x, dom y, z · (f · (y ⊗ x))) ≃ (x ⊸_r z) · (Φ_r(A, B, f) · y)`. -/
  phiR_naturality {A B C A' B' C' f x y z : α} :
    FreeCategory.IsHom f (FreeMonoidalCategory.tensor B A) C →
      FreeCategory.IdEx A → FreeCategory.IdEx B →
      FreeCategory.IsHom x A' A → FreeCategory.IsHom y B' B → FreeCategory.IsHom z C C' →
      exEq FreeCategory.E
        (phiR (FreeCategory.dom x) (FreeCategory.dom y)
          (FreeCategory.comp z (FreeCategory.comp f (FreeMonoidalCategory.tensor y x))))
        (FreeCategory.comp (ihomR x z) (FreeCategory.comp (phiR A B f) y))

namespace FreeSMCC

variable {α : Type u} [FreeSMCC α]

/-- Right currying function `Φ_r(A, B, f) := Φ(A, B, f · γ_{A,B})` in an SMCC (`paper.tex:351`). -/
@[expose]
def phiR (A B f : α) : α :=
  FreeLeftClosedMonoidal.phi A B
    (FreeCategory.comp f (FreeBraidedMonoidalCategory.braid A B))

/-- Right uncurrying function `Ψ_r(A, C, g) := Ψ(A, C, g) · γ_{dom g, A}` in an SMCC
(`paper.tex:351`). -/
@[expose]
def psiR (A C g : α) : α :=
  FreeCategory.comp
    (FreeLeftClosedMonoidal.psi A C g)
    (FreeBraidedMonoidalCategory.braid (FreeCategory.dom g) A)

/-- **Right Closed Structure Theorem in Any SMCC (`paper.tex:351`)**:
"We proved in our formalization that in any such monoidal category there is also a right closed
structure as well... define `• ⊸_r • = • ⊸ •`, `Φ_r(f) = Φ(f · γ_{A,B})` and
`Ψ_r(g) = Ψ(g) · γ_{B,A}`." -/
def toFreeRightClosedMonoidal : FreeRightClosedMonoidal α where
  ihomR := FreeLeftClosedMonoidal.ihom
  phiR := phiR
  psiR := psiR
  idEx_ihomR hA hC := FreeLeftClosedMonoidal.idEx_ihom hA hC
  isHom_ihomR hx hz := FreeLeftClosedMonoidal.isHom_ihom hx hz
  ihomR_comp hx₁ hx₂ hz₁ hz₂ := FreeLeftClosedMonoidal.ihom_comp hx₁ hx₂ hz₁ hz₂
  phiR_isHom {A B C f} hf hA hB := by
    have hBraid := FreeBraidedMonoidalCategory.braid_isHom hA hB
    exact FreeLeftClosedMonoidal.phi_isHom (hf.comp hBraid) hA hB
  psiR_isHom {A B C g} hg hA hB hC := by
    have hPsi := FreeLeftClosedMonoidal.psi_isHom hg hA hB hC
    have hBraid := FreeBraidedMonoidalCategory.braid_isHom hB hA
    rw [psiR, hg.2.1]
    exact hPsi.comp hBraid
  psiR_phiR {A B C f} hf hA hB := by
    have hC : FreeCategory.IdEx C := hf.idEx_cod
    have hBraidAB := FreeBraidedMonoidalCategory.braid_isHom hA hB
    have hBraidBA := FreeBraidedMonoidalCategory.braid_isHom hB hA
    have hfBraid := hf.comp hBraidAB
    have hPhi := FreeLeftClosedMonoidal.phi_isHom hfBraid hA hB
    have hPsiPhi := (FreeLeftClosedMonoidal.psi_phi hfBraid hA hB).1
    have hDomPhi : FreeCategory.dom (phiR A B f) = B := hPhi.2.1
    have hL_hom :
        FreeCategory.IsHom (psiR A C (phiR A B f)) (FreeMonoidalCategory.tensor B A) C := by
      rw [psiR, hDomPhi]
      exact (FreeLeftClosedMonoidal.psi_isHom hPhi hA hB hC).comp hBraidBA
    have hEq : psiR A C (phiR A B f) = f := by
      rw [psiR, hDomPhi, phiR, hPsiPhi]
      have hAssoc :
          FreeCategory.comp (FreeCategory.comp f (FreeBraidedMonoidalCategory.braid A B))
            (FreeBraidedMonoidalCategory.braid B A) =
          FreeCategory.comp f
            (FreeCategory.comp (FreeBraidedMonoidalCategory.braid A B)
              (FreeBraidedMonoidalCategory.braid B A)) :=
        FreeCategory.comp_assoc_eq (hfBraid.comp hBraidBA).1
      rw [hAssoc, FreeSymmetricMonoidalCategory.braid_comp_braid hB hA, hf.comp_right_id]
    exact ⟨hEq, hL_hom.1, hf.1⟩
  phiR_psiR {A B C g} hg hA hB hC := by
    have hBraidAB := FreeBraidedMonoidalCategory.braid_isHom hA hB
    have hBraidBA := FreeBraidedMonoidalCategory.braid_isHom hB hA
    have hPsi := FreeLeftClosedMonoidal.psi_isHom hg hA hB hC
    have hPsiR : FreeCategory.IsHom (psiR A C g) (FreeMonoidalCategory.tensor B A) C := by
      rw [psiR, hg.2.1]
      exact hPsi.comp hBraidBA
    have hPhiR :
        FreeCategory.IsHom (phiR A B (psiR A C g)) B (FreeLeftClosedMonoidal.ihom A C) :=
      FreeLeftClosedMonoidal.phi_isHom (hPsiR.comp hBraidAB) hA hB
    have hEq : phiR A B (psiR A C g) = g := by
      rw [phiR, psiR, hg.2.1]
      have hAssoc :
          FreeCategory.comp
            (FreeCategory.comp (FreeLeftClosedMonoidal.psi A C g)
              (FreeBraidedMonoidalCategory.braid B A))
            (FreeBraidedMonoidalCategory.braid A B) =
          FreeCategory.comp (FreeLeftClosedMonoidal.psi A C g)
            (FreeCategory.comp (FreeBraidedMonoidalCategory.braid B A)
              (FreeBraidedMonoidalCategory.braid A B)) :=
        FreeCategory.comp_assoc_eq ((hPsi.comp hBraidBA).comp hBraidAB).1
      rw [hAssoc, FreeSymmetricMonoidalCategory.braid_comp_braid hA hB, hPsi.comp_right_id]
      exact (FreeLeftClosedMonoidal.phi_psi hg hA hB hC).1
    exact ⟨hEq, hPhiR.1, hg.1⟩
  phiR_naturality {A B C A' B' C' f x y z} hf hA hB hx hy hz := by
    have hA' : FreeCategory.IdEx A' := hx.idEx_dom
    have hB' : FreeCategory.IdEx B' := hy.idEx_dom
    have hBraidAB := FreeBraidedMonoidalCategory.braid_isHom hA hB
    have hBraidA'B' := FreeBraidedMonoidalCategory.braid_isHom hA' hB'
    have hfBraid :
        FreeCategory.IsHom
          (FreeCategory.comp f (FreeBraidedMonoidalCategory.braid A B))
          (FreeMonoidalCategory.tensor A B) C :=
      hf.comp hBraidAB
    have hyx :
        FreeCategory.IsHom (FreeMonoidalCategory.tensor y x)
          (FreeMonoidalCategory.tensor B' A') (FreeMonoidalCategory.tensor B A) :=
      FreeMonoidalCategory.isHom_tensor hy hx
    have hxy :
        FreeCategory.IsHom (FreeMonoidalCategory.tensor x y)
          (FreeMonoidalCategory.tensor A' B') (FreeMonoidalCategory.tensor A B) :=
      FreeMonoidalCategory.isHom_tensor hx hy
    have hBraidNat :
        FreeCategory.comp (FreeMonoidalCategory.tensor y x)
          (FreeBraidedMonoidalCategory.braid A' B') =
        FreeCategory.comp (FreeBraidedMonoidalCategory.braid A B)
          (FreeMonoidalCategory.tensor x y) :=
      FreeBraidedMonoidalCategory.braid_naturality hx hy
    have hInner :
        FreeCategory.comp
          (FreeCategory.comp z (FreeCategory.comp f (FreeMonoidalCategory.tensor y x)))
          (FreeBraidedMonoidalCategory.braid A' B') =
        FreeCategory.comp z
          (FreeCategory.comp
            (FreeCategory.comp f (FreeBraidedMonoidalCategory.braid A B))
            (FreeMonoidalCategory.tensor x y)) := by
      have h1 :
          FreeCategory.comp
            (FreeCategory.comp z (FreeCategory.comp f (FreeMonoidalCategory.tensor y x)))
            (FreeBraidedMonoidalCategory.braid A' B') =
          FreeCategory.comp z
            (FreeCategory.comp (FreeCategory.comp f (FreeMonoidalCategory.tensor y x))
              (FreeBraidedMonoidalCategory.braid A' B')) :=
        FreeCategory.comp_assoc_eq ((hz.comp (hf.comp hyx)).comp hBraidA'B').1
      have h2 :
          FreeCategory.comp (FreeCategory.comp f (FreeMonoidalCategory.tensor y x))
            (FreeBraidedMonoidalCategory.braid A' B') =
          FreeCategory.comp f
            (FreeCategory.comp (FreeMonoidalCategory.tensor y x)
              (FreeBraidedMonoidalCategory.braid A' B')) :=
        FreeCategory.comp_assoc_eq ((hf.comp hyx).comp hBraidA'B').1
      have h3 :
          FreeCategory.comp (FreeCategory.comp f (FreeBraidedMonoidalCategory.braid A B))
            (FreeMonoidalCategory.tensor x y) =
          FreeCategory.comp f
            (FreeCategory.comp (FreeBraidedMonoidalCategory.braid A B)
              (FreeMonoidalCategory.tensor x y)) :=
        FreeCategory.comp_assoc_eq (hfBraid.comp hxy).1
      rw [h1, h2, hBraidNat, ← h3]
    have hPhiNat := FreeLeftClosedMonoidal.phi_naturality hfBraid hA hB hx hy hz
    rw [phiR, hx.2.1, hy.2.1, hInner]
    rw [hx.2.1, hy.2.1] at hPhiNat
    exact hPhiNat

end FreeSMCC

/-- **Right Closed Structure on `Mathlib`'s `[SymmetricCategory C] [MonoidalClosed C]`
(`paper.tex:351`)**:
In any `Mathlib` symmetric monoidal closed category `C`, precomposing with the braiding
`β_ A B : A ⊗ B ≅ B ⊗ A` yields the right closed hom-set equivalence
`(B ⊗ A ⟶ X) ≃ (B ⟶ (ihom A).obj X)`. -/
def mathlibRightClosedHomEquiv {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory.{v} C] [MonoidalClosed.{v} C] (A B X : C) :
    (B ⊗ A ⟶ X) ≃ (B ⟶ (ihom A).obj X) where
  toFun f := MonoidalClosed.curry ((β_ A B).hom ≫ f)
  invFun g := (β_ B A).hom ≫ MonoidalClosed.uncurry g
  left_inv f := by
    simp [MonoidalClosed.uncurry_curry]
  right_inv g := by
    dsimp only
    have h : (β_ A B).hom ≫ (β_ B A).hom ≫ MonoidalClosed.uncurry g = MonoidalClosed.uncurry g := by
      rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    rw [h, MonoidalClosed.curry_uncurry]

/-! ### Propositions 1 & 2: Double Negation Morphism and Naturality in Any SMCC
(`prop:double_neg_in_smcc`, `prop:double_neg_as_nat_is`, `paper.tex:366-383`) -/

namespace SymmetricMonClosedCat

variable {α : Type u} [SymmetricMonClosedCat α]

/-- IMLL negation `A ⊸ ⊥_m` in an SMCC (`paper.tex:367`). -/
@[expose]
def negMor (x : α) : α :=
  FreeLeftClosedMonoidal.ihom x FalseM

/-- IMLL double negation `(A ⊸ ⊥_m) ⊸ ⊥_m` in an SMCC (`paper.tex:366-371`). -/
@[expose]
def doubleNegMor (x : α) : α :=
  FreeLeftClosedMonoidal.ihom (FreeLeftClosedMonoidal.ihom x FalseM) FalseM

theorem idEx_negMor {A : α} (hA : FreeCategory.IdEx A) :
    FreeCategory.IdEx (negMor A) :=
  FreeLeftClosedMonoidal.idEx_ihom hA idEx_FalseM

theorem idEx_doubleNegMor {A : α} (hA : FreeCategory.IdEx A) :
    FreeCategory.IdEx (doubleNegMor A) :=
  FreeLeftClosedMonoidal.idEx_ihom (idEx_negMor hA) idEx_FalseM

theorem isHom_negMor {f A₁ A₂ : α} (hf : FreeCategory.IsHom f A₁ A₂) :
    FreeCategory.IsHom (negMor f) (negMor A₂) (negMor A₁) :=
  FreeLeftClosedMonoidal.isHom_ihom hf idEx_FalseM.isHom_self

theorem isHom_doubleNegMor {f A₁ A₂ : α} (hf : FreeCategory.IsHom f A₁ A₂) :
    FreeCategory.IsHom (doubleNegMor f) (doubleNegMor A₁) (doubleNegMor A₂) :=
  FreeLeftClosedMonoidal.isHom_ihom (isHom_negMor hf) idEx_FalseM.isHom_self

/-- The constructed double-negation morphism
`δ_A := Φ(A ⊸ ⊥_m, A, eval_{A, ⊥_m} · γ_{A ⊸ ⊥_m, A}) : A → (A ⊸ ⊥_m) ⊸ ⊥_m`
(`paper.tex:369-372`). -/
@[expose]
def delta (A : α) : α :=
  FreeSMCC.phiR (negMor A) A (FreeLeftClosedMonoidal.evalMor A FalseM)

/-- Typing of `δ_A : A → (A ⊸ ⊥_m) ⊸ ⊥_m` for every existing identity `A`. -/
theorem delta_isHom {A : α} (hA : FreeCategory.IdEx A) :
    FreeCategory.IsHom (delta A) A (doubleNegMor A) := by
  have hNegA : FreeCategory.IdEx (negMor A) := idEx_negMor hA
  have hEval :
      FreeCategory.IsHom (FreeLeftClosedMonoidal.evalMor A FalseM)
        (FreeMonoidalCategory.tensor A (negMor A)) FalseM :=
    FreeLeftClosedMonoidal.evalMor_isHom hA idEx_FalseM
  exact FreeSMCC.toFreeRightClosedMonoidal.phiR_isHom hEval hNegA hA

/-- **Proposition 1 (`prop:double_neg_in_smcc`, `paper.tex:369-372`)**:
"There is always a morphism `δ_A : A ⟶ (A ⊸ ⊥) ⊸ ⊥` for every identity `A` in any SMCC." -/
theorem prop_double_neg_in_smcc {A : α} (hA : FreeCategory.Id A) :
    ∃ δ : α, FreeCategory.IsHom δ A (doubleNegMor A) :=
  ⟨delta A, delta_isHom hA⟩

/-- Dinaturality of evaluation: for any `f : A₁ → A₂`,
`eval_{A₁, ⊥_m} · (A₁ ⊗ (f ⊸ ⊥_m)) = eval_{A₂, ⊥_m} · (f ⊗ (A₂ ⊸ ⊥_m))`. -/
theorem evalMor_comp_tensor_negMor {f A₁ A₂ : α} (hf : FreeCategory.IsHom f A₁ A₂) :
    FreeCategory.comp (FreeLeftClosedMonoidal.evalMor A₁ FalseM)
      (FreeMonoidalCategory.tensor A₁ (negMor f)) =
    FreeCategory.comp (FreeLeftClosedMonoidal.evalMor A₂ FalseM)
      (FreeMonoidalCategory.tensor f (negMor A₂)) := by
  have hA₁ : FreeCategory.IdEx A₁ := hf.idEx_dom
  have hA₂ : FreeCategory.IdEx A₂ := hf.idEx_cod
  have hNegF : FreeCategory.IsHom (negMor f) (negMor A₂) (negMor A₁) := isHom_negMor hf
  have hL :
      FreeCategory.comp (FreeLeftClosedMonoidal.evalMor A₁ FalseM)
        (FreeMonoidalCategory.tensor A₁ (negMor f)) =
      FreeLeftClosedMonoidal.psi A₁ FalseM (negMor f) :=
    FreeLeftClosedMonoidal.evalMor_comp_tensor hA₁ idEx_FalseM hNegF
  have hNegA₂ : FreeCategory.IdEx (negMor A₂) := idEx_negMor hA₂
  have hEval₂ :
      FreeCategory.IsHom (FreeLeftClosedMonoidal.evalMor A₂ FalseM)
        (FreeMonoidalCategory.tensor A₂ (negMor A₂)) FalseM :=
    FreeLeftClosedMonoidal.evalMor_isHom hA₂ idEx_FalseM
  have hfNegA₂ :
      FreeCategory.IsHom (FreeMonoidalCategory.tensor f (negMor A₂))
        (FreeMonoidalCategory.tensor A₁ (negMor A₂))
        (FreeMonoidalCategory.tensor A₂ (negMor A₂)) :=
    FreeMonoidalCategory.isHom_tensor hf hNegA₂.isHom_self
  have hR_hom := hEval₂.comp hfNegA₂
  have hNat :=
    (FreeLeftClosedMonoidal.psi_naturality
      hNegA₂.isHom_self hA₂ hNegA₂ hf hNegA₂.isHom_self idEx_FalseM.isHom_self).1
  change FreeCategory.comp FalseM
      (FreeCategory.comp (FreeLeftClosedMonoidal.evalMor A₂ FalseM)
        (FreeMonoidalCategory.tensor f (negMor A₂))) =
    FreeLeftClosedMonoidal.psi A₁ FalseM
      (FreeCategory.comp (FreeCategory.comp (negMor f) (negMor A₂)) (negMor A₂)) at hNat
  rw [hR_hom.comp_left_id, hNegF.comp_right_id, hNegF.comp_right_id] at hNat
  exact hL.trans hNat.symm

/-- **Proposition 2 Naturality Equation (`prop:double_neg_as_nat_is`, `paper.tex:378-381`)**:
In every SMCC, for every morphism `f : A₁ → A₂`,
`((f ⊸ ⊥_m) ⊸ ⊥_m) · δ_{A₁} ≃ δ_{A₂} · f`. -/
theorem delta_naturality {f A₁ A₂ : α} (hf : FreeCategory.IsHom f A₁ A₂) :
    exEq FreeCategory.E
      (FreeCategory.comp (doubleNegMor f) (delta A₁))
      (FreeCategory.comp (delta A₂) f) := by
  have hA₁ : FreeCategory.IdEx A₁ := hf.idEx_dom
  have hA₂ : FreeCategory.IdEx A₂ := hf.idEx_cod
  have hNegA₁ : FreeCategory.IdEx (negMor A₁) := idEx_negMor hA₁
  have hNegA₂ : FreeCategory.IdEx (negMor A₂) := idEx_negMor hA₂
  have hNegF : FreeCategory.IsHom (negMor f) (negMor A₂) (negMor A₁) := isHom_negMor hf
  have hEval₁ :
      FreeCategory.IsHom (FreeLeftClosedMonoidal.evalMor A₁ FalseM)
        (FreeMonoidalCategory.tensor A₁ (negMor A₁)) FalseM :=
    FreeLeftClosedMonoidal.evalMor_isHom hA₁ idEx_FalseM
  have hEval₂ :
      FreeCategory.IsHom (FreeLeftClosedMonoidal.evalMor A₂ FalseM)
        (FreeMonoidalCategory.tensor A₂ (negMor A₂)) FalseM :=
    FreeLeftClosedMonoidal.evalMor_isHom hA₂ idEx_FalseM
  have hNat₁ :=
    FreeSMCC.toFreeRightClosedMonoidal.phiR_naturality
      hEval₁ hNegA₁ hA₁ hNegF hA₁.isHom_self idEx_FalseM.isHom_self
  have hNat₂ :=
    FreeSMCC.toFreeRightClosedMonoidal.phiR_naturality
      hEval₂ hNegA₂ hA₂ hNegA₂.isHom_self hf idEx_FalseM.isHom_self
  have hDelta₁ : FreeCategory.IsHom (delta A₁) A₁ (doubleNegMor A₁) := delta_isHom hA₁
  have hDelta₂ : FreeCategory.IsHom (delta A₂) A₂ (doubleNegMor A₂) := delta_isHom hA₂
  have hDNF : FreeCategory.IsHom (doubleNegMor f) (doubleNegMor A₁) (doubleNegMor A₂) :=
    isHom_doubleNegMor hf
  have hL_hom := hDNF.comp hDelta₁
  have hR_hom := hDelta₂.comp hf
  refine ⟨?_, hL_hom.1, hR_hom.1⟩
  have hNat₁_eq :
      FreeSMCC.phiR (negMor A₂) A₁
        (FreeCategory.comp FalseM
          (FreeCategory.comp (FreeLeftClosedMonoidal.evalMor A₁ FalseM)
            (FreeMonoidalCategory.tensor A₁ (negMor f)))) =
      FreeCategory.comp (doubleNegMor f) (delta A₁) := by
    have h := hNat₁.1
    change FreeSMCC.phiR (FreeCategory.dom (negMor f)) (FreeCategory.dom A₁)
        (FreeCategory.comp FalseM
          (FreeCategory.comp (FreeLeftClosedMonoidal.evalMor A₁ FalseM)
            (FreeMonoidalCategory.tensor A₁ (negMor f)))) =
      FreeCategory.comp (doubleNegMor f) (FreeCategory.comp (delta A₁) A₁) at h
    rw [hNegF.2.1, hA₁.2.1, hDelta₁.comp_right_id] at h
    exact h
  have hNat₂_eq :
      FreeSMCC.phiR (negMor A₂) A₁
        (FreeCategory.comp FalseM
          (FreeCategory.comp (FreeLeftClosedMonoidal.evalMor A₂ FalseM)
            (FreeMonoidalCategory.tensor f (negMor A₂)))) =
      FreeCategory.comp (delta A₂) f := by
    have hFalse_eq := hNat₂.1
    change FreeSMCC.phiR (FreeCategory.dom (negMor A₂)) (FreeCategory.dom f)
        (FreeCategory.comp FalseM
          (FreeCategory.comp (FreeLeftClosedMonoidal.evalMor A₂ FalseM)
            (FreeMonoidalCategory.tensor f (negMor A₂)))) =
      FreeCategory.comp (FreeLeftClosedMonoidal.ihom (negMor A₂) FalseM)
        (FreeCategory.comp (delta A₂) f) at hFalse_eq
    rw [hNegA₂.2.1, hf.2.1] at hFalse_eq
    have hR_left :
        FreeCategory.comp (doubleNegMor A₂) (FreeCategory.comp (delta A₂) f) =
          FreeCategory.comp (delta A₂) f :=
      hR_hom.comp_left_id
    exact hFalse_eq.trans hR_left
  rw [← hNat₁_eq, ← hNat₂_eq, evalMor_comp_tensor_negMor hf]

/-- The double-negation endofunctor `A ↦ (A ⊸ ⊥_m) ⊸ ⊥_m` as a `FreeFunctor α α`. -/
noncomputable def doubleNegFreeFunctor : FreeFunctor α α where
  toFun x :=
    by
      classical
      exact if FreeCategory.E x then doubleNegMor x else FreeCategory.nonex
  map_exists x hx := by
    classical
    split_ifs
    have hxHom := FreeCategory.isHom_self_of_exists hx
    exact (isHom_doubleNegMor hxHom).1
  map_not_exists x hx := by
    classical
    split_ifs
    exact FreeCategory.not_exists_nonex
  map_dom x := by
    classical
    by_cases hx : FreeCategory.E x
    · have hdom : FreeCategory.E (FreeCategory.dom x) :=
        (FreeCategory.exists_dom_iff x).mpr hx
      split_ifs
      intro _
      have hxHom := FreeCategory.isHom_self_of_exists hx
      exact (isHom_doubleNegMor hxHom).2.1.symm
    · have hndom : ¬ FreeCategory.E (FreeCategory.dom x) := by
        rw [FreeCategory.exists_dom_iff]
        exact hx
      split_ifs
      apply klEq_of_not_exists FreeCategory.not_exists_nonex
      rw [FreeCategory.exists_dom_iff]
      exact FreeCategory.not_exists_nonex
  map_cod x := by
    classical
    by_cases hx : FreeCategory.E x
    · have hcod : FreeCategory.E (FreeCategory.cod x) :=
        (FreeCategory.exists_cod_iff x).mpr hx
      split_ifs
      intro _
      have hxHom := FreeCategory.isHom_self_of_exists hx
      exact (isHom_doubleNegMor hxHom).2.2.symm
    · have hncod : ¬ FreeCategory.E (FreeCategory.cod x) := by
        rw [FreeCategory.exists_cod_iff]
        exact hx
      split_ifs
      apply klEq_of_not_exists FreeCategory.not_exists_nonex
      rw [FreeCategory.exists_cod_iff]
      exact FreeCategory.not_exists_nonex
  map_comp x y := by
    classical
    intro hE
    split_ifs at hE with hxy
    · have hdom_cod : exEq FreeCategory.E (FreeCategory.dom x) (FreeCategory.cod y) :=
        (FreeCategory.exists_comp_iff x y).mp hxy
      have hx : FreeCategory.E x := (FreeCategory.exists_dom_iff x).mp hdom_cod.2.1
      have hy : FreeCategory.E y := (FreeCategory.exists_cod_iff y).mp hdom_cod.2.2
      split_ifs
      have hxHom : FreeCategory.IsHom x (FreeCategory.cod y) (FreeCategory.cod x) :=
        ⟨hx, hdom_cod.1, rfl⟩
      have hyHom : FreeCategory.IsHom y (FreeCategory.dom y) (FreeCategory.cod y) :=
        FreeCategory.isHom_self_of_exists hy
      have hNegComp :
          negMor (FreeCategory.comp x y) = FreeCategory.comp (negMor y) (negMor x) := by
        have h1 :=
          FreeLeftClosedMonoidal.ihom_comp hyHom hxHom idEx_FalseM.isHom_self idEx_FalseM.isHom_self
        rw [idEx_FalseM.comp_self] at h1
        exact h1
      have hDNComp :
          doubleNegMor (FreeCategory.comp x y) =
            FreeCategory.comp (doubleNegMor x) (doubleNegMor y) := by
        change FreeLeftClosedMonoidal.ihom (negMor (FreeCategory.comp x y)) FalseM = _
        rw [hNegComp, ← idEx_FalseM.comp_self]
        exact FreeLeftClosedMonoidal.ihom_comp
          (isHom_negMor hxHom) (isHom_negMor hyHom) idEx_FalseM.isHom_self idEx_FalseM.isHom_self
      exact hDNComp
    · exact (FreeCategory.not_exists_nonex hE).elim

@[simp]
theorem doubleNegFreeFunctor_apply_of_exists {x : α} (hx : FreeCategory.E x) :
    doubleNegFreeFunctor (α := α) x = doubleNegMor x := by
  classical
  change (if FreeCategory.E x then doubleNegMor x else FreeCategory.nonex) = _
  split_ifs
  rfl

/-- **Proposition 2 (`prop:double_neg_as_nat_is`, `paper.tex:378-381`, Definition 4 form)**:
"In every SMCC the constructed morphism `δ_A` is, in fact, a natural transformation." -/
noncomputable def deltaNatTrans2 :
    FreeNatTrans2 (FreeFunctor.id α) (doubleNegFreeFunctor (α := α)) where
  app := delta
  app_isHom {A} hA := by
    change FreeCategory.IsHom (delta A) A (doubleNegFreeFunctor A)
    rw [doubleNegFreeFunctor_apply_of_exists hA.1]
    exact delta_isHom hA
  naturality x := by
    by_cases hx : FreeCategory.E x
    · intro _
      change FreeCategory.comp (doubleNegFreeFunctor x) (delta (FreeCategory.dom x)) =
        FreeCategory.comp (delta (FreeCategory.cod x)) x
      rw [doubleNegFreeFunctor_apply_of_exists hx]
      exact (delta_naturality (FreeCategory.isHom_self_of_exists hx)).1
    · apply klEq_of_not_exists
      · intro hE
        have h1 : FreeCategory.E (doubleNegFreeFunctor x) :=
          (FreeCategory.exists_dom_iff _).mp ((FreeCategory.exists_comp_iff _ _).mp hE).2.1
        exact hx ((doubleNegFreeFunctor.map_exists_iff x).mp h1)
      · intro hE
        have h2 : FreeCategory.E x :=
          (FreeCategory.exists_cod_iff x).mp ((FreeCategory.exists_comp_iff _ _).mp hE).2.2
        exact hx h2

@[simp]
theorem deltaNatTrans2_app (A : α) :
    (deltaNatTrans2 (α := α)).app A = delta A := by
  rfl

/-- **Proposition 2 (`prop:double_neg_as_nat_is`, `paper.tex:378-381`, Definition 3 form)**:
The double-negation natural transformation `δ` extended to a one-sorted `FreeNatTrans1` via
`paper.tex:188`. -/
noncomputable def deltaNatTrans1 :
    FreeNatTrans1 (FreeFunctor.id α) (doubleNegFreeFunctor (α := α)) :=
  deltaNatTrans2.toFreeNatTrans1

end SymmetricMonClosedCat

/-! ### Propositions 1 & 2 on Canonical `Mathlib` `SymmetricCategory` + `MonoidalClosed` Carriers -/

/-- Double-negation morphism `δ_A : A ⟶ ((A ⟶[C] bot) ⟶[C] bot)` in any `Mathlib` symmetric
monoidal closed category `C` (`paper.tex:369-372`). -/
@[expose]
def mathlibDelta {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory.{v} C] [MonoidalClosed.{v} C] (bot A : C) :
    A ⟶ (ihom ((ihom A).obj bot)).obj bot :=
  MonoidalClosed.curry ((β_ ((ihom A).obj bot) A).hom ≫ (ihom.ev A).app bot)

/-- **Proposition 1 on `Mathlib` Carriers (`prop:double_neg_in_smcc`, `paper.tex:369-372`)**:
In any `Mathlib` symmetric monoidal closed category `C` with chosen object `bot : C`, there exists
a canonical morphism `A ⟶ (ihom ((ihom A).obj bot)).obj bot` for every object `A : C`. -/
theorem prop_double_neg_in_smcc_mathlib {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory.{v} C] [MonoidalClosed.{v} C] (bot A : C) :
    Nonempty (A ⟶ (ihom ((ihom A).obj bot)).obj bot) :=
  ⟨mathlibDelta bot A⟩

/-- Double-negation endofunctor `A ↦ ((A ⟶[C] bot) ⟶[C] bot)` on any `Mathlib` monoidal closed
category `C`. -/
@[expose]
def mathlibDoubleNegFunctor {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [MonoidalClosed.{v} C] (bot : C) : C ⥤ C where
  obj A := (ihom ((ihom A).obj bot)).obj bot
  map f := (MonoidalClosed.pre ((MonoidalClosed.pre f).app bot)).app bot
  map_id A := by
    simp [MonoidalClosed.pre_id]
  map_comp f g := by
    simp [MonoidalClosed.pre_map]

/-- Naturality of `mathlibDelta bot` with respect to `mathlibDoubleNegFunctor bot`. -/
theorem mathlibDelta_naturality {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory.{v} C] [MonoidalClosed.{v} C] (bot : C) {A₁ A₂ : C} (f : A₁ ⟶ A₂) :
    f ≫ mathlibDelta bot A₂ = mathlibDelta bot A₁ ≫ (mathlibDoubleNegFunctor bot).map f := by
  dsimp [mathlibDelta, mathlibDoubleNegFunctor]
  rw [← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_pre_app]
  congr 1
  rw [BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc,
    MonoidalClosed.id_tensor_pre_app_comp_ev]

/-- **Proposition 2 on `Mathlib` Carriers (`prop:double_neg_as_nat_is`, `paper.tex:378-381`)**:
In any `Mathlib` symmetric monoidal closed category `C`, the double-negation family
`mathlibDelta bot` forms a natural transformation `𝟭 C ⟶ mathlibDoubleNegFunctor bot`. -/
def mathlibDeltaNatTrans {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [SymmetricCategory.{v} C] [MonoidalClosed.{v} C] (bot : C) :
    𝟭 C ⟶ mathlibDoubleNegFunctor bot where
  app A := mathlibDelta bot A
  naturality _ _ f := mathlibDelta_naturality bot f

/-! ### Sharpness of Proposition 2: Double Negation Is Not in General a Natural Isomorphism
(`paper.tex:378, 380`) -/

/-- Set-theoretic / cartesian closed double-negation map `a ↦ (fun k => k a)` with respect to
`Empty` (the concrete `Type` instance of `δ_A : A → ((A → ⊥) → ⊥)`). -/
def setDoubleNeg (bot A : Type u) (a : A) : (A → bot) → bot :=
  fun k => k a

/-- **Sharpness Theorem for Proposition 2's Bracketed Title (`paper.tex:378, 380`)**:
While the bracketed title of Proposition 2 reads `[Double Negation as a Natural Isomorphism]`, the
statement body (`paper.tex:380`) correctly asserts only that `δ_A` is a *natural transformation*.
In the symmetric monoidal closed category of sets (`Type`) with `⊥ = Empty` and `A = Bool`, the
component `(mathlibDeltaNatTrans (C := Type) Empty).app Bool` is not an isomorphism, because its
codomain `(ihom ((ihom Bool).obj Empty)).obj Empty` is a subsingleton whereas `Bool` has two
distinct elements. -/
theorem not_isIso_mathlibDeltaNatTrans_empty_bool :
    ¬ IsIso ((mathlibDeltaNatTrans (C := Type) Empty).app Bool) := by
  intro hIso
  let f := (mathlibDeltaNatTrans (C := Type) Empty).app Bool
  have hf_eq : f true = f false := by
    apply ConcreteCategory.hom_ext (C := Type) (X := Bool ⟶ Empty) (Y := Empty)
    intro k
    exact (k true).elim
  have hcomp := ConcreteCategory.congr_hom (IsIso.hom_inv_id f)
  have ht : (inv f) (f true) = true := hcomp true
  have hf : (inv f) (f false) = false := hcomp false
  rw [hf_eq] at ht
  exact Bool.noConfusion (ht.symm.trans hf)

/-- Consequently, the double-negation natural transformation
`mathlibDeltaNatTrans (C := Type) Empty` is not a natural isomorphism (`¬ IsIso`). -/
theorem not_isIso_mathlibDeltaNatTrans_empty :
    ¬ IsIso (mathlibDeltaNatTrans (C := Type) Empty) := by
  intro hIso
  exact not_isIso_mathlibDeltaNatTrans_empty_bool inferInstance

/-- Concrete function-level counterpart: `setDoubleNeg Empty Bool` is not bijective. -/
theorem not_bijective_setDoubleNeg_empty_bool :
    ¬ Function.Bijective (setDoubleNeg Empty Bool) := by
  intro hbij
  have hEq : setDoubleNeg Empty Bool true = setDoubleNeg Empty Bool false := by
    funext k
    exact (k true).elim
  exact Bool.noConfusion (hbij.1 hEq)

end Papers.arxiv_2306_09074
