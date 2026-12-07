module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bayer, Aleksey Gonus, Christoph
   Benzmüller, Dana S. Scott, "Category Theory in Isabelle/HOL as a Basis for Meta-logical
   Investigation", arXiv:2306.09074 (v2), https://arxiv.org/abs/2306.09074, DOI:
   https://doi.org/10.1007/978-3-031-42753-4_5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Papers.arxiv_2306_09074.FreeFunctorNatTrans

/-!
# Section 4 (Part 1): Monoidal, Braided, Symmetric, and Left Closed Monoidal Categories

Formalizes Definitions 5–10 and the accompanying theorems in Section 4.2 of Bayer, Gonus,
Benzmüller, and Scott (`arXiv:2306.09074v2`):
- **Definition 5 (`def:mc`, `paper.tex:245-258`)**: Monoidal Category in one-sorted free logic
  (`FreeMonoidalCategory`), with tensor bifunctor `⊗`, associator `α_{A,B,C}`, unit object `e`,
  left/right unitors `λ_A, ρ_A`, triangular identity, and pentagonal identity.
- **Definition 6 (`def:braid_mc`, `paper.tex:262-271`)**: Braided Monoidal Category
  (`FreeBraidedMonoidalCategory`), with braiding natural isomorphism `γ_{A,B} : A ⊗ B → B ⊗ A`
  satisfying the two hexagonal axioms.
- **Definition 7 (`def:sym_mc`, `paper.tex:273-276`)**: Symmetric Monoidal Category
  (`FreeSymmetricMonoidalCategory`), where `γ_{A,B} ≃ γ^{-1}_{B,A}`.
- **Definition 8 (`def:left_cs`, `paper.tex:282-289`)**: Left Closed Monoidal Category via internal
  hom bifunctor `⊸` and natural Hom-set bijection `C(A ⊗ B, C) ≃ C(B, A ⊸ C)`.
- **Definition 9 (`def:left_cs_isa`, `paper.tex:302-312`)**: Left Closed Monoidal Category in
  Isabelle/HOL (`FreeLeftClosedMonoidal`) with 3-argument currying/uncurrying maps `Φ, Ψ`
  satisfying axioms (1)–(5), together with the erratum analysis of the typographical factor
  `(z ⊸ y)` vs. `(x ⊸ z)` in axiom (5) (`paper.tex:310`) and the object guard `IdEx C` in
  axioms (2) and (4) (`paper.tex:307, 309`).
- **Naturality of `Ψ` Theorem (`paper.tex:313`)**: Proves that `Ψ` satisfies the naturality law
  `z · (Ψ(A, C, g) · (x ⊗ y)) ≃ Ψ(dom x, cod z, ((x ⊸ z) · g) · y)` for all `x : A' → A`,
  `y : B' → B`, `z : C → C'`, and `g : B → A ⊸ C`.
- **Definition 10 (`def:left_cs_isa2`, `paper.tex:320-327`) & Entailment Theorem
  (`paper.tex:329`)**: Left Closed Structure via evaluation morphism
  `eval_{A,B} : A ⊗ (A ⊸ B) → B` and its universal property
  `∀ f : A ⊗ X → B, ∃! h : X → A ⊸ B, f ≃ eval_{A,B} · (A ⊗ h)`, and the theorem that
  Definition 9 entails Definition 10.

## Main declarations

- `Papers.«arxiv-2306.09074».FreeMonoidalCategory`: Definition 5 (`def:mc`).
- `Papers.«arxiv-2306.09074».FreeBraidedMonoidalCategory`: Definition 6 (`def:braid_mc`).
- `Papers.«arxiv-2306.09074».FreeSymmetricMonoidalCategory`: Definition 7 (`def:sym_mc`).
- `Papers.«arxiv-2306.09074».FreeLeftClosedHomBijection`: Definition 8 (`def:left_cs`).
- `Papers.«arxiv-2306.09074».FreeLeftClosedMonoidal`: Definition 9 (`def:left_cs_isa`).
- `Papers.«arxiv-2306.09074».FreeLeftClosedMonoidal.psi_naturality`: Naturality of `Ψ`
  (`paper.tex:313`).
- `Papers.«arxiv-2306.09074».FreeLeftClosedEval`: Definition 10 (`def:left_cs_isa2`).
- `Papers.«arxiv-2306.09074».FreeLeftClosedMonoidal.toFreeLeftClosedEval`: Theorem that
  Definition 9 entails Definition 10 (`paper.tex:329`).
-/

public section

namespace Papers.arxiv_2306_09074

open CategoryTheory MonoidalCategory

universe u v

/-! ### Definition 5: Monoidal Category (`def:mc`, `paper.tex:245-258`) -/

/-- **Definition 5 (`def:mc`, `paper.tex:245-258`)**:
A monoidal category in one-sorted free logic is a `FreeCategory α` equipped with:
(1) a tensor product bifunctor `tensor : α → α → α` (`⊗`),
(2) a natural isomorphism `assocHom A B C : (A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)` (`α_{A,B,C}`) with inverse
    `assocInv A B C`,
(3) a unit identity morphism `unitObj` (`e`), and
(4) natural isomorphisms `leftUnitor A : e ⊗ A → A` (`λ_A`) and
    `rightUnitor A : A ⊗ e → A` (`ρ_A`),
satisfying the triangular identity (`paper.tex:253`) and pentagonal identity (`paper.tex:255-256`).
-/
class FreeMonoidalCategory (α : Type u) extends FreeCategory α where
  /-- (1) Tensor product bifunctor `x ⊗ y`. -/
  tensor : α → α → α
  /-- Existence preservation of `⊗`: `E (x ⊗ y) ↔ E x ∧ E y`. -/
  exists_tensor_iff (x y : α) : E (tensor x y) ↔ E x ∧ E y
  /-- Domain preservation of `⊗`: for existing `x, y`, `dom (x ⊗ y) = dom x ⊗ dom y`. -/
  dom_tensor {x y : α} : E x → E y → dom (tensor x y) = tensor (dom x) (dom y)
  /-- Codomain preservation of `⊗`: for existing `x, y`, `cod (x ⊗ y) = cod x ⊗ cod y`. -/
  cod_tensor {x y : α} : E x → E y → cod (tensor x y) = tensor (cod x) (cod y)
  /-- Functorial interchange law of `⊗`:
  `(x₁ · x₂) ⊗ (y₁ · y₂) = (x₁ ⊗ y₁) · (x₂ ⊗ y₂)` when both composites exist. -/
  tensor_comp {x₁ x₂ y₁ y₂ : α} :
    E (comp x₁ x₂) → E (comp y₁ y₂) →
      tensor (comp x₁ x₂) (comp y₁ y₂) = comp (tensor x₁ y₁) (tensor x₂ y₂)
  /-- (2) Associator forward component `α_{A,B,C} : (A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)`. -/
  assocHom : α → α → α → α
  /-- Associator inverse component `α^{-1}_{A,B,C} : A ⊗ (B ⊗ C) → (A ⊗ B) ⊗ C`. -/
  assocInv : α → α → α → α
  /-- Typing of `α_{A,B,C}` on objects. -/
  assocHom_isHom {A B C : α} :
    FreeCategory.Id A → FreeCategory.Id B → FreeCategory.Id C →
      FreeCategory.IsHom (assocHom A B C) (tensor (tensor A B) C) (tensor A (tensor B C))
  /-- Typing of `α^{-1}_{A,B,C}` on objects. -/
  assocInv_isHom {A B C : α} :
    FreeCategory.Id A → FreeCategory.Id B → FreeCategory.Id C →
      FreeCategory.IsHom (assocInv A B C) (tensor A (tensor B C)) (tensor (tensor A B) C)
  /-- Left inverse law for `α_{A,B,C}`. -/
  assocInv_comp_hom {A B C : α} :
    FreeCategory.Id A → FreeCategory.Id B → FreeCategory.Id C →
      comp (assocInv A B C) (assocHom A B C) = tensor (tensor A B) C
  /-- Right inverse law for `α_{A,B,C}`. -/
  assocHom_comp_inv {A B C : α} :
    FreeCategory.Id A → FreeCategory.Id B → FreeCategory.Id C →
      comp (assocHom A B C) (assocInv A B C) = tensor A (tensor B C)
  /-- Naturality of the associator `α_{A,B,C}`: for `f : A → A'`, `g : B → B'`, `h : C → C'`,
  `(f ⊗ (g ⊗ h)) · α_{A,B,C} = α_{A',B',C'} · ((f ⊗ g) ⊗ h)`. -/
  assocHom_naturality {f g h A A' B B' C C' : α} :
    FreeCategory.IsHom f A A' → FreeCategory.IsHom g B B' → FreeCategory.IsHom h C C' →
      comp (tensor f (tensor g h)) (assocHom A B C) =
        comp (assocHom A' B' C') (tensor (tensor f g) h)
  /-- (3) Unit identity morphism `e`. -/
  unitObj : α
  /-- `e` is an existing identity morphism (`Id e`). -/
  id_unitObj : FreeCategory.Id unitObj
  /-- (4) Left unitor forward component `λ_A : e ⊗ A → A` (also written `μ` in Figure 3). -/
  leftUnitor : α → α
  /-- Left unitor inverse component `λ^{-1}_A : A → e ⊗ A`. -/
  leftUnitorInv : α → α
  /-- Right unitor forward component `ρ_A : A ⊗ e → A`. -/
  rightUnitor : α → α
  /-- Right unitor inverse component `ρ^{-1}_A : A → A ⊗ e`. -/
  rightUnitorInv : α → α
  /-- Typing of `λ_A : e ⊗ A → A`. -/
  leftUnitor_isHom {A : α} :
    FreeCategory.Id A → FreeCategory.IsHom (leftUnitor A) (tensor unitObj A) A
  /-- Typing of `λ^{-1}_A : A → e ⊗ A`. -/
  leftUnitorInv_isHom {A : α} :
    FreeCategory.Id A → FreeCategory.IsHom (leftUnitorInv A) A (tensor unitObj A)
  /-- Left inverse law for `λ_A`: `λ^{-1}_A · λ_A = e ⊗ A`. -/
  leftUnitorInv_comp_hom {A : α} :
    FreeCategory.Id A → comp (leftUnitorInv A) (leftUnitor A) = tensor unitObj A
  /-- Right inverse law for `λ_A`: `λ_A · λ^{-1}_A = A`. -/
  leftUnitor_comp_inv {A : α} :
    FreeCategory.Id A → comp (leftUnitor A) (leftUnitorInv A) = A
  /-- Naturality of the left unitor `λ`: for `f : A → A'`, `f · λ_A = λ_{A'} · (e ⊗ f)`. -/
  leftUnitor_naturality {f A A' : α} :
    FreeCategory.IsHom f A A' →
      comp f (leftUnitor A) = comp (leftUnitor A') (tensor unitObj f)
  /-- Typing of `ρ_A : A ⊗ e → A`. -/
  rightUnitor_isHom {A : α} :
    FreeCategory.Id A → FreeCategory.IsHom (rightUnitor A) (tensor A unitObj) A
  /-- Typing of `ρ^{-1}_A : A → A ⊗ e`. -/
  rightUnitorInv_isHom {A : α} :
    FreeCategory.Id A → FreeCategory.IsHom (rightUnitorInv A) A (tensor A unitObj)
  /-- Left inverse law for `ρ_A`: `ρ^{-1}_A · ρ_A = A ⊗ e`. -/
  rightUnitorInv_comp_hom {A : α} :
    FreeCategory.Id A → comp (rightUnitorInv A) (rightUnitor A) = tensor A unitObj
  /-- Right inverse law for `ρ_A`: `ρ_A · ρ^{-1}_A = A`. -/
  rightUnitor_comp_inv {A : α} :
    FreeCategory.Id A → comp (rightUnitor A) (rightUnitorInv A) = A
  /-- Naturality of the right unitor `ρ`: for `f : A → A'`, `f · ρ_A = ρ_{A'} · (f ⊗ e)`. -/
  rightUnitor_naturality {f A A' : α} :
    FreeCategory.IsHom f A A' →
      comp f (rightUnitor A) = comp (rightUnitor A') (tensor f unitObj)
  /-- (4a) Triangular identity (`paper.tex:253`):
  `(C.Id A) ∧ (C.Id B) → (A ⊗ λ_B) · α_{A,e,B} ≃ ρ_A ⊗ B`. -/
  triangle_identity {A B : α} :
    FreeCategory.Id A → FreeCategory.Id B →
      exEq E
        (comp (tensor A (leftUnitor B)) (assocHom A unitObj B))
        (tensor (rightUnitor A) B)
  /-- (4b) Pentagonal identity (`paper.tex:255-256`):
  `(C.Id A) ∧ (C.Id B) ∧ (C.Id C) ∧ (C.Id D) →
   (A ⊗ α_{B,C,D}) · (α_{A,B⊗C,D} · (α_{A,B,C} ⊗ D)) ≃ α_{A,B,C⊗D} · α_{A⊗B,C,D}`. -/
  pentagon_identity {A B C D : α} :
    FreeCategory.Id A → FreeCategory.Id B → FreeCategory.Id C → FreeCategory.Id D →
      exEq E
        (comp (tensor A (assocHom B C D))
          (comp (assocHom A (tensor B C) D) (tensor (assocHom A B C) D)))
        (comp (assocHom A B (tensor C D)) (assocHom (tensor A B) C D))

namespace FreeMonoidalCategory

variable {α : Type u} [FreeMonoidalCategory α]

theorem idEx_tensor {A B : α} (hA : FreeCategory.IdEx A) (hB : FreeCategory.IdEx B) :
    FreeCategory.IdEx (tensor A B) := by
  have hE : FreeCategory.E (tensor A B) := (exists_tensor_iff A B).mpr ⟨hA.1, hB.1⟩
  refine ⟨hE, ?_, ?_⟩
  · rw [dom_tensor hA.1 hB.1, hA.2.1, hB.2.1]
  · rw [cod_tensor hA.1 hB.1, hA.2.2, hB.2.2]

theorem isHom_tensor {f g A A' B B' : α}
    (hf : FreeCategory.IsHom f A A') (hg : FreeCategory.IsHom g B B') :
    FreeCategory.IsHom (tensor f g) (tensor A B) (tensor A' B') := by
  have hE : FreeCategory.E (tensor f g) := (exists_tensor_iff f g).mpr ⟨hf.1, hg.1⟩
  refine ⟨hE, ?_, ?_⟩
  · rw [dom_tensor hf.1 hg.1, hf.2.1, hg.2.1]
  · rw [cod_tensor hf.1 hg.1, hf.2.2, hg.2.2]

end FreeMonoidalCategory

/-! ### Definition 6: Braided Monoidal Category (`def:braid_mc`, `paper.tex:262-271`) -/

/-- **Definition 6 (`def:braid_mc`, `paper.tex:262-271`)**:
A braided monoidal category is a `FreeMonoidalCategory α` equipped with a braiding natural
isomorphism `braid A B : A ⊗ B → B ⊗ A` (`γ_{A,B}`) with inverse `braidInv A B` (`γ^{-1}_{A,B}`)
satisfying naturality and the two hexagonal axioms (1) and (2). -/
class FreeBraidedMonoidalCategory (α : Type u) extends FreeMonoidalCategory α where
  /-- Braiding forward component `γ_{A,B} : A ⊗ B → B ⊗ A`. -/
  braid : α → α → α
  /-- Braiding inverse component `γ^{-1}_{A,B} : B ⊗ A → A ⊗ B`. -/
  braidInv : α → α → α
  /-- Typing of `γ_{A,B} : A ⊗ B → B ⊗ A`. -/
  braid_isHom {A B : α} :
    FreeCategory.Id A → FreeCategory.Id B →
      FreeCategory.IsHom (braid A B) (tensor A B) (tensor B A)
  /-- Typing of `γ^{-1}_{A,B} : B ⊗ A → A ⊗ B`. -/
  braidInv_isHom {A B : α} :
    FreeCategory.Id A → FreeCategory.Id B →
      FreeCategory.IsHom (braidInv A B) (tensor B A) (tensor A B)
  /-- Left inverse law: `γ^{-1}_{A,B} · γ_{A,B} = A ⊗ B`. -/
  braidInv_comp_braid {A B : α} :
    FreeCategory.Id A → FreeCategory.Id B →
      comp (braidInv A B) (braid A B) = tensor A B
  /-- Right inverse law: `γ_{A,B} · γ^{-1}_{A,B} = B ⊗ A`. -/
  braid_comp_braidInv {A B : α} :
    FreeCategory.Id A → FreeCategory.Id B →
      comp (braid A B) (braidInv A B) = tensor B A
  /-- Naturality of the braiding `γ`: for `x : A → A'` and `y : B → B'`,
  `(y ⊗ x) · γ_{A,B} = γ_{A',B'} · (x ⊗ y)`. -/
  braid_naturality {x y A A' B B' : α} :
    FreeCategory.IsHom x A A' → FreeCategory.IsHom y B B' →
      comp (tensor y x) (braid A B) = comp (braid A' B') (tensor x y)
  /-- (1) First hexagonal axiom (`paper.tex:267`):
  `(C.Id A) ∧ (C.Id B) ∧ (C.Id C) →
   α_{B,C,A} · (γ_{A,B⊗C} · α_{A,B,C}) ≃ (B ⊗ γ_{A,C}) · (α_{B,A,C} · (γ_{A,B} ⊗ C))`. -/
  hexagon_one {A B C : α} :
    FreeCategory.Id A → FreeCategory.Id B → FreeCategory.Id C →
      exEq E
        (comp (assocHom B C A) (comp (braid A (tensor B C)) (assocHom A B C)))
        (comp (tensor B (braid A C)) (comp (assocHom B A C) (tensor (braid A B) C)))
  /-- (2) Second hexagonal axiom (`paper.tex:268-269`):
  `(C.Id A) ∧ (C.Id B) ∧ (C.Id C) →
   α^{-1}_{C,A,B} · (γ_{A⊗B,C} · α^{-1}_{A,B,C}) ≃
   (γ_{A,C} ⊗ B) · (α^{-1}_{A,C,B} · (A ⊗ γ_{B,C}))`. -/
  hexagon_two {A B C : α} :
    FreeCategory.Id A → FreeCategory.Id B → FreeCategory.Id C →
      exEq E
        (comp (assocInv C A B) (comp (braid (tensor A B) C) (assocInv A B C)))
        (comp (tensor (braid A C) B) (comp (assocInv A C B) (tensor A (braid B C))))

/-! ### Definition 7: Symmetric Monoidal Category (`def:sym_mc`, `paper.tex:273-276`) -/

/-- **Definition 7 (`def:sym_mc`, `paper.tex:273-276`)**:
A symmetric monoidal category is a `FreeBraidedMonoidalCategory α` whose braiding is a symmetry:
`(C.Id A) ∧ (C.Id B) → γ_{A,B} ≃ γ^{-1}_{B,A}`. -/
class FreeSymmetricMonoidalCategory (α : Type u) extends FreeBraidedMonoidalCategory α where
  /-- Symmetry axiom (`paper.tex:275`): `(C.Id A) ∧ (C.Id B) → γ_{A,B} ≃ γ^{-1}_{B,A}`. -/
  symmetry {A B : α} :
    FreeCategory.Id A → FreeCategory.Id B →
      exEq E (braid A B) (braidInv B A)

namespace FreeSymmetricMonoidalCategory

variable {α : Type u} [FreeSymmetricMonoidalCategory α]

/-- In any `FreeSymmetricMonoidalCategory`, `γ_{A,B} = γ^{-1}_{B,A}` for existing identities
`A, B`. -/
theorem braid_eq_braidInv {A B : α} (hA : FreeCategory.Id A) (hB : FreeCategory.Id B) :
    FreeBraidedMonoidalCategory.braid A B = FreeBraidedMonoidalCategory.braidInv B A :=
  (symmetry hA hB).1

/-- Involutivity of the symmetry braiding: `γ_{B,A} · γ_{A,B} = A ⊗ B`. -/
theorem braid_comp_braid {A B : α} (hA : FreeCategory.Id A) (hB : FreeCategory.Id B) :
    FreeCategory.comp
      (FreeBraidedMonoidalCategory.braid B A)
      (FreeBraidedMonoidalCategory.braid A B) =
    FreeMonoidalCategory.tensor A B := by
  rw [braid_eq_braidInv hB hA]
  exact FreeBraidedMonoidalCategory.braidInv_comp_braid hA hB

end FreeSymmetricMonoidalCategory

/-! ### Definition 8: Left Closed Monoidal Category via Hom Bijection
(`def:left_cs`, `paper.tex:282-289`) -/

/-- **Definition 8 (`def:left_cs`, `paper.tex:282-289`)**:
A left monoidal closed category endowed with a left closed structure via:
(1) a bifunctor `⊸ : C^{op} × C → C` (`ihom`), and
(2) a bijection `C(A ⊗ B, C) ≃ C(B, A ⊸ C)` natural in `A, B, C`. -/
structure FreeLeftClosedHomBijection (α : Type u) [FreeMonoidalCategory α] where
  /-- Internal hom bifunctor `x ⊸ z` (contravariant in the first argument, covariant in the
  second). -/
  ihom : α → α → α
  /-- For existing identities `A, C`, `A ⊸ C` is an existing identity. -/
  idEx_ihom {A C : α} :
    FreeCategory.IdEx A → FreeCategory.IdEx C → FreeCategory.IdEx (ihom A C)
  /-- Typing of `x ⊸ z : (A ⊸ C) → (A' ⊸ C')` for `x : A' → A` and `z : C → C'`. -/
  isHom_ihom {x z A A' C C' : α} :
    FreeCategory.IsHom x A' A → FreeCategory.IsHom z C C' →
      FreeCategory.IsHom (ihom x z) (ihom A C) (ihom A' C')
  /-- Contravariant-covariant functoriality of `⊸`:
  `(x₂ · x₁) ⊸ (z₂ · z₁) = (x₁ ⊸ z₂) · (x₂ ⊸ z₁)`. -/
  ihom_comp {x₁ x₂ z₁ z₂ A'' A' A C C' C'' : α} :
    FreeCategory.IsHom x₁ A'' A' → FreeCategory.IsHom x₂ A' A →
      FreeCategory.IsHom z₁ C C' → FreeCategory.IsHom z₂ C' C'' →
        ihom (FreeCategory.comp x₂ x₁) (FreeCategory.comp z₂ z₁) =
          FreeCategory.comp (ihom x₁ z₂) (ihom x₂ z₁)
  /-- (2) Bijection `C(A ⊗ B, C) ≃ C(B, A ⊸ C)` for existing identities `A, B, C`. -/
  homEquiv {A B C : α} (hA : FreeCategory.IdEx A) (hB : FreeCategory.IdEx B)
    (hC : FreeCategory.IdEx C) :
    { f : α // FreeCategory.IsHom f (FreeMonoidalCategory.tensor A B) C } ≃
      { g : α // FreeCategory.IsHom g B (ihom A C) }
  /-- Naturality of the Hom-set bijection in `A, B, C` (`paper.tex:287`):
  for `f : A ⊗ B → C`, `x : A' → A`, `y : B' → B`, and `z : C → C'`,
  `homEquiv(z · (f · (x ⊗ y))) = (x ⊸ z) · (homEquiv(f) · y)`. -/
  homEquiv_naturality {A B C A' B' C' f x y z : α}
    (hf : FreeCategory.IsHom f (FreeMonoidalCategory.tensor A B) C)
    (hA : FreeCategory.IdEx A) (hB : FreeCategory.IdEx B) (hC : FreeCategory.IdEx C)
    (hx : FreeCategory.IsHom x A' A) (hy : FreeCategory.IsHom y B' B)
    (hz : FreeCategory.IsHom z C C') :
    (homEquiv hx.idEx_dom hy.idEx_dom hz.idEx_cod
      ⟨FreeCategory.comp z (FreeCategory.comp f (FreeMonoidalCategory.tensor x y)),
        hz.comp (hf.comp (FreeMonoidalCategory.isHom_tensor hx hy))⟩).1 =
      FreeCategory.comp (ihom x z) (FreeCategory.comp (homEquiv hA hB hC ⟨f, hf⟩).1 y)

/-! ### Definition 9: Left Closed Monoidal Category in Isabelle/HOL
(`def:left_cs_isa`, `paper.tex:302-312`) -/

/-- **Definition 9 (`def:left_cs_isa`, `paper.tex:302-312`)**:
A left monoidal closed category in Isabelle/HOL is a `FreeMonoidalCategory α` endowed with an
internal hom bifunctor `⊸ : C^{op} × C → C` (`ihom`) and 3-argument functions
`Φ, Ψ : α → α → α → α` satisfying axioms (1)–(5) (with the repaired contravariant/covariant
factor `x ⊸ z` in axiom (5); cf. `paper.tex:310`). -/
class FreeLeftClosedMonoidal (α : Type u) extends FreeMonoidalCategory α where
  /-- Internal hom bifunctor `x ⊸ z` (`Impl` in Figure 3). -/
  ihom : α → α → α
  /-- `A ⊸ C` is an existing identity when `A` and `C` are existing identities. -/
  idEx_ihom {A C : α} :
    FreeCategory.IdEx A → FreeCategory.IdEx C → FreeCategory.IdEx (ihom A C)
  /-- Typing of `x ⊸ z : (A ⊸ C) → (A' ⊸ C')` for `x : A' → A` and `z : C → C'`. -/
  isHom_ihom {x z A A' C C' : α} :
    FreeCategory.IsHom x A' A → FreeCategory.IsHom z C C' →
      FreeCategory.IsHom (ihom x z) (ihom A C) (ihom A' C')
  /-- Contravariant-covariant functoriality of `⊸`:
  `(x₂ · x₁) ⊸ (z₂ · z₁) = (x₁ ⊸ z₂) · (x₂ ⊸ z₁)`. -/
  ihom_comp {x₁ x₂ z₁ z₂ A'' A' A C C' C'' : α} :
    FreeCategory.IsHom x₁ A'' A' → FreeCategory.IsHom x₂ A' A →
      FreeCategory.IsHom z₁ C C' → FreeCategory.IsHom z₂ C' C'' →
        ihom (comp x₂ x₁) (comp z₂ z₁) = comp (ihom x₁ z₂) (ihom x₂ z₁)
  /-- Currying map `Φ(A, B, f)`. -/
  phi : α → α → α → α
  /-- Uncurrying map `Ψ(A, C, g)`. -/
  psi : α → α → α → α
  /-- (1) `(f : A ⊗ B → C) ∧ (C.IdEx A) ∧ (C.IdEx B) → Φ(A, B, f) : B → (A ⊸ C)`. -/
  phi_isHom {A B C f : α} :
    FreeCategory.IsHom f (tensor A B) C → FreeCategory.IdEx A → FreeCategory.IdEx B →
      FreeCategory.IsHom (phi A B f) B (ihom A C)
  /-- (2) `(g : B → A ⊸ C) ∧ (C.IdEx A) ∧ (C.IdEx B) ∧ (C.IdEx C) → Ψ(A, C, g) : A ⊗ B → C`
  (with the object guard `IdEx C` for the second object parameter `C` of `Ψ(A, C, g)`; cf.
  `paper.tex:298-300, 307`). -/
  psi_isHom {A B C g : α} :
    FreeCategory.IsHom g B (ihom A C) →
      FreeCategory.IdEx A → FreeCategory.IdEx B → FreeCategory.IdEx C →
      FreeCategory.IsHom (psi A C g) (tensor A B) C
  /-- (3) `(f : A ⊗ B → C) ∧ (C.IdEx A) ∧ (C.IdEx B) → Ψ(A, C, Φ(A, B, f)) ≃ f`. -/
  psi_phi {A B C f : α} :
    FreeCategory.IsHom f (tensor A B) C → FreeCategory.IdEx A → FreeCategory.IdEx B →
      exEq E (psi A C (phi A B f)) f
  /-- (4) `(g : B → A ⊸ C) ∧ (C.IdEx A) ∧ (C.IdEx B) ∧ (C.IdEx C) → Φ(A, B, Ψ(A, C, g)) ≃ g`. -/
  phi_psi {A B C g : α} :
    FreeCategory.IsHom g B (ihom A C) →
      FreeCategory.IdEx A → FreeCategory.IdEx B → FreeCategory.IdEx C →
      exEq E (phi A B (psi A C g)) g
  /-- (5) Naturality of `Φ` (`paper.tex:310`, repaired from literal `(z ⊸ y)` to `(x ⊸ z)`):
  For `f : A ⊗ B → C`, `x : A' → A`, `y : B' → B`, and `z : C → C'`,
  `Φ(dom x, dom y, z · (f · (x ⊗ y))) ≃ (x ⊸ z) · (Φ(A, B, f) · y)`. -/
  phi_naturality {A B C A' B' C' f x y z : α} :
    FreeCategory.IsHom f (tensor A B) C →
      FreeCategory.IdEx A → FreeCategory.IdEx B →
      FreeCategory.IsHom x A' A → FreeCategory.IsHom y B' B → FreeCategory.IsHom z C C' →
      exEq E
        (phi (dom x) (dom y) (comp z (comp f (tensor x y))))
        (comp (ihom x z) (comp (phi A B f) y))

/-- **Erratum / Obstruction Lemma for Literal Definition 9(2) Guards (`paper.tex:307`)**:
In Definition 9(2), the typing guard for `Ψ(A, C, g)` is printed as
`(g : B → A ⊸ C) ∧ (C.IdEx A) ∧ (C.IdEx B)` (repeating `IdEx B` from (1), which is already
implied by `dom g = B`, while omitting `IdEx C` for the second object parameter `C` of
`Ψ(A, C, g)`). Because `Ψ(A, C, g) : A ⊗ B → C` implies `IdEx C` (every codomain of an existing
morphism is an existing identity), no morphism `u` can satisfy `IsHom u (A ⊗ B) C` when
`¬ IdEx C`. -/
theorem not_isHom_psi_of_not_idEx {α : Type u} [FreeMonoidalCategory α]
    {A B C u : α} (hnotC : ¬ FreeCategory.IdEx C) :
    ¬ FreeCategory.IsHom u (FreeMonoidalCategory.tensor A B) C :=
  fun hu => hnotC hu.idEx_cod

/-- **Erratum / Obstruction Theorem for Literal Definition 9(5) (`paper.tex:310`)**:
In Definition 9(5), the right-hand side is printed as `(z ⊸ y) · (Φ(A, B, f) · y)` instead of
`(x ⊸ z) · (Φ(A, B, f) · y)`. Because `z : C → C'` and `y : B' → B` give
`z ⊸ y : (C' ⊸ B') → (C ⊸ B)` whereas `Φ(A, B, f) · y : B' → (A ⊸ C)`, the literal composite
`comp (ihom z y) (comp (phi A B f) y)` is not even defined (does not exist) whenever
`ihom C' B' ≠ ihom A C`. -/
theorem not_exists_literal_def9_rhs_of_ne {α : Type u} [FreeLeftClosedMonoidal α]
    {A B C B' C' f y z : α}
    (hf : FreeCategory.IsHom f (FreeMonoidalCategory.tensor A B) C)
    (hA : FreeCategory.IdEx A) (hB : FreeCategory.IdEx B)
    (hy : FreeCategory.IsHom y B' B) (hz : FreeCategory.IsHom z C C')
    (hne : FreeLeftClosedMonoidal.ihom C' B' ≠ FreeLeftClosedMonoidal.ihom A C) :
    ¬ FreeCategory.E
      (FreeCategory.comp
        (FreeLeftClosedMonoidal.ihom z y)
        (FreeCategory.comp (FreeLeftClosedMonoidal.phi A B f) y)) := by
  intro hE
  have hdom_cod :
      exEq FreeCategory.E
        (FreeCategory.dom (FreeLeftClosedMonoidal.ihom z y))
        (FreeCategory.cod (FreeCategory.comp (FreeLeftClosedMonoidal.phi A B f) y)) :=
    (FreeCategory.exists_comp_iff _ _).mp hE
  have hzy :
      FreeCategory.IsHom (FreeLeftClosedMonoidal.ihom z y)
        (FreeLeftClosedMonoidal.ihom C' B') (FreeLeftClosedMonoidal.ihom C B) :=
    FreeLeftClosedMonoidal.isHom_ihom hz hy
  have hphiy :
      FreeCategory.IsHom (FreeCategory.comp (FreeLeftClosedMonoidal.phi A B f) y)
        B' (FreeLeftClosedMonoidal.ihom A C) :=
    (FreeLeftClosedMonoidal.phi_isHom hf hA hB).comp hy
  have hEq : FreeLeftClosedMonoidal.ihom C' B' = FreeLeftClosedMonoidal.ihom A C := by
    rw [← hzy.2.1, hdom_cod.1, hphiy.2.2]
  exact hne hEq

namespace FreeLeftClosedMonoidal

variable {α : Type u} [FreeLeftClosedMonoidal α]

/-- Every `FreeLeftClosedMonoidal α` induces a `FreeLeftClosedHomBijection α` (Definition 8). -/
def toFreeLeftClosedHomBijection : FreeLeftClosedHomBijection α where
  ihom := ihom
  idEx_ihom hA hC := idEx_ihom hA hC
  isHom_ihom hx hz := isHom_ihom hx hz
  ihom_comp hx₁ hx₂ hz₁ hz₂ := ihom_comp hx₁ hx₂ hz₁ hz₂
  homEquiv {A B C} hA hB hC :=
    { toFun := fun ⟨f, hf⟩ => ⟨phi A B f, phi_isHom hf hA hB⟩
      invFun := fun ⟨g, hg⟩ => ⟨psi A C g, psi_isHom hg hA hB hC⟩
      left_inv := fun ⟨_, hf⟩ => Subtype.ext (psi_phi hf hA hB).1
      right_inv := fun ⟨_, hg⟩ => Subtype.ext (phi_psi hg hA hB hC).1 }
  homEquiv_naturality hf hA hB _ hx hy hz := by
    have hNat := (phi_naturality hf hA hB hx hy hz).1
    rw [hx.2.1, hy.2.1] at hNat
    exact hNat

/-- **Naturality of `Ψ` Theorem (`paper.tex:313`)**:
In any `FreeLeftClosedMonoidal α`, for all morphisms `x : A' → A`, `y : B' → B`, `z : C → C'`, and
`g : B → (A ⊸ C)`,
`z · (Ψ(A, C, g) · (x ⊗ y)) ≃ Ψ(A', C', ((x ⊸ z) · g) · y)`. -/
theorem psi_naturality {A B C A' B' C' g x y z : α}
    (hg : FreeCategory.IsHom g B (ihom A C))
    (hA : FreeCategory.IdEx A) (hB : FreeCategory.IdEx B)
    (hx : FreeCategory.IsHom x A' A)
    (hy : FreeCategory.IsHom y B' B)
    (hz : FreeCategory.IsHom z C C') :
    exEq FreeCategory.E
      (FreeCategory.comp z (FreeCategory.comp (psi A C g) (FreeMonoidalCategory.tensor x y)))
      (psi A' C' (FreeCategory.comp (FreeCategory.comp (ihom x z) g) y)) := by
  have hA' : FreeCategory.IdEx A' := hx.idEx_dom
  have hB' : FreeCategory.IdEx B' := hy.idEx_dom
  have hC : FreeCategory.IdEx C := hz.idEx_dom
  have hPsi : FreeCategory.IsHom (psi A C g) (FreeMonoidalCategory.tensor A B) C :=
    psi_isHom hg hA hB hC
  have hxy :
      FreeCategory.IsHom (FreeMonoidalCategory.tensor x y)
        (FreeMonoidalCategory.tensor A' B') (FreeMonoidalCategory.tensor A B) :=
    FreeMonoidalCategory.isHom_tensor hx hy
  have hL_hom :
      FreeCategory.IsHom
        (FreeCategory.comp z (FreeCategory.comp (psi A C g) (FreeMonoidalCategory.tensor x y)))
        (FreeMonoidalCategory.tensor A' B') C' :=
    hz.comp (hPsi.comp hxy)
  have hPhiNat := phi_naturality hPsi hA hB hx hy hz
  have hPhiPsi : phi A B (psi A C g) = g := (phi_psi hg hA hB hC).1
  have hPhiL_eq :
      phi A' B'
        (FreeCategory.comp z (FreeCategory.comp (psi A C g) (FreeMonoidalCategory.tensor x y))) =
      FreeCategory.comp (FreeCategory.comp (ihom x z) g) y := by
    have h1 := hPhiNat.1
    rw [hx.2.1, hy.2.1, hPhiPsi] at h1
    have hxz : FreeCategory.IsHom (ihom x z) (ihom A C) (ihom A' C') := isHom_ihom hx hz
    have hAssoc :
        FreeCategory.comp (FreeCategory.comp (ihom x z) g) y =
          FreeCategory.comp (ihom x z) (FreeCategory.comp g y) :=
      FreeCategory.comp_assoc_eq ((hxz.comp hg).comp hy).1
    exact h1.trans hAssoc.symm
  have hPsiPhiL := (psi_phi hL_hom hA' hB').1
  have hEq :
      FreeCategory.comp z (FreeCategory.comp (psi A C g) (FreeMonoidalCategory.tensor x y)) =
        psi A' C' (FreeCategory.comp (FreeCategory.comp (ihom x z) g) y) := by
    rw [← hPsiPhiL, hPhiL_eq]
  exact ⟨hEq, hL_hom.1, hEq ▸ hL_hom.1⟩

end FreeLeftClosedMonoidal

/-! ### Definition 10: Left Closed Structure via Evaluation Morphism and Entailment Theorem
(`def:left_cs_isa2`, `paper.tex:320-329`) -/

/-- **Definition 10 (`def:left_cs_isa2`, `paper.tex:320-327`)**:
A left closed structure in a monoidal category `α` is composed of:
(1) an identity morphism `A ⊸ B` (`ihomObj A B`), and
(2) a left evaluation morphism `eval_{A,B} : A ⊗ (A ⊸ B) → B` (`evalMor A B`),
for every identity morphisms `A` and `B`, satisfying the universal property:
`∀ f : A ⊗ X → B, ∃! h : X → (A ⊸ B), f ≃ eval_{A,B} · (A ⊗ h)`. -/
structure FreeLeftClosedEval (α : Type u) [FreeMonoidalCategory α] where
  /-- (1) Internal hom object `A ⊸ B` for identity morphisms `A, B`. -/
  ihomObj : α → α → α
  /-- (2) Left evaluation morphism `eval_{A,B} : A ⊗ (A ⊸ B) → B`. -/
  evalMor : α → α → α
  /-- `A ⊸ B` is an existing identity when `A` and `B` are existing identities. -/
  idEx_ihomObj {A B : α} :
    FreeCategory.IdEx A → FreeCategory.IdEx B → FreeCategory.IdEx (ihomObj A B)
  /-- `eval_{A,B} : A ⊗ (A ⊸ B) → B`. -/
  evalMor_isHom {A B : α} :
    FreeCategory.IdEx A → FreeCategory.IdEx B →
      FreeCategory.IsHom (evalMor A B) (FreeMonoidalCategory.tensor A (ihomObj A B)) B
  /-- Universal property of `eval_{A,B}` (`paper.tex:325`):
  `∀ f : A ⊗ X → B, ∃! h : X → A ⊸ B, f ≃ eval_{A,B} · (A ⊗ h)`. -/
  eval_universal {A B X f : α} :
    FreeCategory.IdEx A → FreeCategory.IdEx B → FreeCategory.IdEx X →
      FreeCategory.IsHom f (FreeMonoidalCategory.tensor A X) B →
        ∃! h : α,
          FreeCategory.IsHom h X (ihomObj A B) ∧
            exEq FreeCategory.E f
              (FreeCategory.comp (evalMor A B) (FreeMonoidalCategory.tensor A h))

namespace FreeLeftClosedMonoidal

variable {α : Type u} [FreeLeftClosedMonoidal α]

/-- Left evaluation morphism `eval_{A,B} := Ψ(A, B, A ⊸ B) : A ⊗ (A ⊸ B) → B` constructed from
Definition 9 (`paper.tex:329`). -/
@[expose]
def evalMor (A B : α) : α :=
  psi A B (ihom A B)

theorem evalMor_isHom {A B : α} (hA : FreeCategory.IdEx A) (hB : FreeCategory.IdEx B) :
    FreeCategory.IsHom (evalMor A B) (FreeMonoidalCategory.tensor A (ihom A B)) B :=
  psi_isHom (idEx_ihom hA hB).isHom_self hA (idEx_ihom hA hB) hB

/-- Key evaluation identity: for any `h : X → (A ⊸ B)`,
`eval_{A,B} · (A ⊗ h) = Ψ(A, B, h)`. -/
theorem evalMor_comp_tensor {A B X h : α}
    (hA : FreeCategory.IdEx A) (hB : FreeCategory.IdEx B)
    (hh : FreeCategory.IsHom h X (ihom A B)) :
    FreeCategory.comp (evalMor A B) (FreeMonoidalCategory.tensor A h) = psi A B h := by
  have hAB : FreeCategory.IdEx (ihom A B) := idEx_ihom hA hB
  have hEvalHom : FreeCategory.IsHom (evalMor A B) (FreeMonoidalCategory.tensor A (ihom A B)) B :=
    evalMor_isHom hA hB
  have hAh :
      FreeCategory.IsHom (FreeMonoidalCategory.tensor A h)
        (FreeMonoidalCategory.tensor A X) (FreeMonoidalCategory.tensor A (ihom A B)) :=
    FreeMonoidalCategory.isHom_tensor hA.isHom_self hh
  have hCompHom :
      FreeCategory.IsHom (FreeCategory.comp (evalMor A B) (FreeMonoidalCategory.tensor A h))
        (FreeMonoidalCategory.tensor A X) B :=
    hEvalHom.comp hAh
  have hNat :=
    (psi_naturality hAB.isHom_self hA hAB hA.isHom_self hh hB.isHom_self).1
  change FreeCategory.comp B (FreeCategory.comp (evalMor A B) (FreeMonoidalCategory.tensor A h)) =
    psi A B (FreeCategory.comp (FreeCategory.comp (ihom A B) (ihom A B)) h) at hNat
  rw [hCompHom.comp_left_id] at hNat
  have hAB_comp : FreeCategory.comp (ihom A B) (ihom A B) = ihom A B := hAB.comp_self
  rw [hAB_comp, hh.comp_left_id] at hNat
  exact hNat

/-- **Equivalence / Entailment Theorem (`paper.tex:329`)**:
"The former definition entails the latter for a left closed structure (this is formalized as a
theorem in Isabelle/HOL)."
Every `FreeLeftClosedMonoidal α` (Definition 9) canonically defines a `FreeLeftClosedEval α`
(Definition 10) via `eval_{A,B} := Ψ(A, B, A ⊸ B)` and `h := Φ(A, X, f)`. -/
def toFreeLeftClosedEval : FreeLeftClosedEval α where
  ihomObj := ihom
  evalMor := evalMor
  idEx_ihomObj hA hB := idEx_ihom hA hB
  evalMor_isHom hA hB := evalMor_isHom hA hB
  eval_universal {A B X f} hA hB hX hf := by
    let h := phi A X f
    have hh : FreeCategory.IsHom h X (ihom A B) := phi_isHom hf hA hX
    refine ⟨h, ⟨hh, ?_⟩, ?_⟩
    · have hEq :
          FreeCategory.comp (evalMor A B) (FreeMonoidalCategory.tensor A h) = f := by
        rw [evalMor_comp_tensor hA hB hh]
        exact (psi_phi hf hA hX).1
      exact ⟨hEq.symm, hf.1, hEq.symm ▸ hf.1⟩
    · rintro t ⟨ht, hft⟩
      have hPsiT : psi A B t = f := by
        rw [← evalMor_comp_tensor hA hB ht]
        exact hft.1.symm
      have hPhiPsiT : phi A X (psi A B t) = t := (phi_psi ht hA hX hB).1
      rw [← hPhiPsiT, hPsiT]

end FreeLeftClosedMonoidal

/-! ### Counterparts on Canonical `Mathlib` `MonoidalClosed` Carriers -/

/-- **Definition 10 Universal Property on `Mathlib`'s `MonoidalClosed` (`paper.tex:320-329`)**:
In any `Mathlib` monoidal closed category `C`, for every `f : A ⊗ X ⟶ B`, there exists a unique
`h : X ⟶ (ihom A).obj B` (namely `MonoidalClosed.curry f`) such that
`f = (A ◁ h) ≫ (ihom.ev A).app B`. -/
theorem mathlib_monoidalClosed_eval_universal {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [MonoidalClosed.{v} C] {A B X : C} (f : A ⊗ X ⟶ B) :
    ∃! h : X ⟶ (ihom A).obj B, f = (A ◁ h) ≫ (ihom.ev A).app B := by
  refine ⟨MonoidalClosed.curry f, by simp, ?_⟩
  intro h hh
  rw [hh, ← MonoidalClosed.uncurry_eq, MonoidalClosed.curry_uncurry]

end Papers.arxiv_2306_09074
