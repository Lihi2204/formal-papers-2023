module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Fernández Vilaboa, Ramón
   González Rodríguez, Brais Ramos Pérez, "Categorical isomorphisms for Hopf braces",
   arXiv:2311.05235 (v1), https://arxiv.org/abs/2311.05235v1, DOI:
   https://doi.org/10.15672/hujms.1511335. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05235.Defs

/-!
# Categorical Definitions of Braided Post-Hopf Algebras

This file defines post-Hopf algebras (`PostHopf C`) in a braided monoidal category `C`, together
with their morphisms, full subcategories `CocPostHopf C` and `CocPostHopfStar C`, and the canonical
endomorphism-algebra adjoint morphisms `alphaMorphism`, `alphaTilde`, `PostHopf.betaFor`,
`PostHopf.betaTilde`, `PostHopf.muHat`, and `PostHopf.lambdaHat`, formalizing the definitions of
Section 3 of `arXiv:2311.05235v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_05235.alphaMorphism`, `Papers.arxiv_2311_05235.alphaTilde`,
  `Papers.arxiv_2311_05235.isAlphaConvInvertible`
* `Papers.arxiv_2311_05235.PostHopf`, `Papers.arxiv_2311_05235.PostHopf.Hom`,
  `Papers.arxiv_2311_05235.CocPostHopf`, `Papers.arxiv_2311_05235.CocPostHopfStar`
* `Papers.arxiv_2311_05235.PostHopf.muHat`, `Papers.arxiv_2311_05235.PostHopf.betaTilde`,
  `Papers.arxiv_2311_05235.PostHopf.lambdaHat`

## Source correspondence

* `main.tex` (`arXiv:2311.05235v1`), Section 3:
  - `\label{PHopf algebra}`: `alphaMorphism`, `isAlphaConvInvertible`, `PostHopf`.
  - `\label{CondMorPHopf}`: `PostHopf.Hom`, `CocPostHopf`.
  - `\label{Th bialg subadj}`,
    `\label{property for betatilde2}`: `PostHopf.muHat`, `alphaTilde`, `PostHopf.betaTilde`,
    `PostHopf.lambdaHat`, `PostHopf.isBetaTildeComul`, `CocPostHopfStar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05235

open CategoryTheory PaperLib.CategoryTheory MonoidalCategory BraidedCategory
open MonObj ComonObj BimonObj HopfObj

universe v u

section PairingHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- Evaluation contraction `(b_H(K) ⊗ H) ∘ (H ⊗ φ) : H ⊗ H ⟶ H` of any morphism
`φ : H ⟶ D ⊗ H` against an exact pairing `(D, H)`. -/
def evalContract (D : C) {H : C} [ExactPairing D H] (φ : H ⟶ D ⊗ H) : H ⊗ H ⟶ H :=
  H ◁ φ ≫ (α_ H D H).inv ≫ ε_ D H ▷ H ≫ (λ_ H).hom

/-- Unfolding lemma for `evalContract`. -/
lemma evalContract_def (D : C) {H : C} [ExactPairing D H] (φ : H ⟶ D ⊗ H) :
    evalContract D φ = H ◁ φ ≫ (α_ H D H).inv ≫ ε_ D H ▷ H ≫ (λ_ H).hom := by
  rfl

/-- Two-sided convolution-inverse relation between `α : H ⟶ D ⊗ H` and `β : H ⟶ D ⊗ H` in the
endomorphism algebra `ExactPairing.endMonObj D H` over a comonoid `c : ComonObj H`. -/
def isEndConvInverse (D : C) {H : C} [ExactPairing D H] (c : ComonObj H)
    (α β : H ⟶ D ⊗ H) : Prop :=
  (c.comul ≫ (α ⊗ₘ β) ≫ (ExactPairing.endMonObj D H).mul = c.counit ≫ η_ D H) ∧
    (c.comul ≫ (β ⊗ₘ α) ≫ (ExactPairing.endMonObj D H).mul = c.counit ≫ η_ D H)

@[simp]
lemma isEndConvInverse_iff (D : C) {H : C} [ExactPairing D H] (c : ComonObj H)
    (α β : H ⟶ D ⊗ H) :
    isEndConvInverse D c α β ↔
      (c.comul ≫ (α ⊗ₘ β) ≫ (ExactPairing.endMonObj D H).mul = c.counit ≫ η_ D H) ∧
        (c.comul ≫ (β ⊗ₘ α) ≫ (ExactPairing.endMonObj D H).mul = c.counit ≫ η_ D H) := by
  rfl

end PairingHelpers

section AlphaHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- For an exact pairing `(D, H)` (`D = H^*`) and a binary morphism `m : H ⊗ H ⟶ H`, the adjoint
morphism `α_H := (H^* ⊗ m) ∘ (c_{H, H^*} ⊗ H) ∘ (H ⊗ a_H(K)) : H ⟶ D ⊗ H`. -/
def alphaMorphism (D : C) {H : C} [ExactPairing D H] (m : H ⊗ H ⟶ H) : H ⟶ D ⊗ H :=
  (ρ_ H).inv ≫ H ◁ η_ D H ≫ (α_ H D H).inv ≫ (β_ H D).hom ▷ H ≫ (α_ D H H).hom ≫ D ◁ m

/-- Unfolding lemma for `alphaMorphism`. -/
lemma alphaMorphism_def (D : C) {H : C} [ExactPairing D H] (m : H ⊗ H ⟶ H) :
    alphaMorphism D m =
      (ρ_ H).inv ≫ H ◁ η_ D H ≫ (α_ H D H).inv ≫ (β_ H D).hom ▷ H ≫
        (α_ D H H).hom ≫ D ◁ m := by
  rfl

/-- The morphism `\widetilde{α}_H := (b_H(K) ⊗ H) ∘ (H ⊗ α_H) : H ⊗ H ⟶ H`. -/
def alphaTilde (D : C) {H : C} [ExactPairing D H] (m : H ⊗ H ⟶ H) : H ⊗ H ⟶ H :=
  evalContract D (alphaMorphism D m)

/-- Unfolding lemma for `alphaTilde`. -/
lemma alphaTilde_def (D : C) {H : C} [ExactPairing D H] (m : H ⊗ H ⟶ H) :
    alphaTilde D m = evalContract D (alphaMorphism D m) := by
  rfl

/-- Convolution invertibility of `alphaMorphism D m` in `Hom(H, D ⊗ H)`. -/
def isAlphaConvInvertible (D : C) {H : C} [ExactPairing D H] (c : ComonObj H)
    (m : H ⊗ H ⟶ H) : Prop :=
  ∃ β : H ⟶ D ⊗ H, isEndConvInverse D c (alphaMorphism D m) β

@[simp]
lemma isAlphaConvInvertible_iff (D : C) {H : C} [ExactPairing D H] (c : ComonObj H)
    (m : H ⊗ H ⟶ H) :
    isAlphaConvInvertible D c m ↔
      ∃ β : H ⟶ D ⊗ H, isEndConvInverse D c (alphaMorphism D m) β := by
  rfl

end AlphaHelpers

/-- A post-Hopf algebra `(H, m_H)` in a braided monoidal category `C`: a finite Hopf object `H`
together with a coalgebra morphism `postMul : H ⊗ H ⟶ H` satisfying weighted associativity,
module-multiplication compatibility, and convolution invertibility of `α_H`. -/
structure PostHopf (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : Type (max u v) where
  /-- The underlying object in `C`. -/
  X : C
  /-- The underlying Hopf algebra structure `(H, η_H, μ_H, ε_H, δ_H, λ_H)`. -/
  hopf : HopfObj X
  /-- The binary post-Hopf operation `m_H : H ⊗ H ⟶ H`. -/
  postMul : X ⊗ X ⟶ X
  /-- Finiteness of the underlying object `H` (`HasLeftDual X`). -/
  isFinite : IsFiniteObj X
  /-- Condition (i): `m_H` is a coalgebra morphism (`(i.1)` and `(i.2)`). -/
  isComonHom_postMul :
    let _ : ComonObj X := hopf.toComonObj
    IsComonHom postMul
  /-- Condition (ii): weighted associativity
  `m_H ∘ (H ⊗ m_H) = m_H ∘ ((μ_H ∘ (H ⊗ m_H) ∘ (δ_H ⊗ H)) ⊗ H)`. -/
  postMul_assoc :
    X ◁ postMul ≫ postMul =
      (α_ X X X).inv ≫
        (hopf.comul ▷ X ≫ (α_ X X X).hom ≫ X ◁ postMul ≫ hopf.mul) ▷ X ≫ postMul
  /-- Condition (iii): `m_H ∘ (H ⊗ μ_H) = μ_H ∘ (m_H ⊗ m_H) ∘ (H ⊗ c ⊗ H) ∘ (δ_H ⊗ H ⊗ H)`. -/
  postMul_mul :
    X ◁ hopf.mul ≫ postMul =
      hopf.comul ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (postMul ⊗ₘ postMul) ≫ hopf.mul
  /-- Condition (iv): for every left dual `(D, X)` of `X`, `α_H : X ⟶ D ⊗ X` is convolution
  invertible in `Hom(X, D ⊗ X)`. -/
  isAlphaConvInvertible_postMul :
    ∀ (D : C) [ExactPairing D X], isAlphaConvInvertible D hopf.toComonObj postMul

namespace PostHopf

section BasicAPI

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Extensionality for `PostHopf C` when the underlying object and data fields match. -/
theorem ext_of_heq {H B : PostHopf C} (hX : H.X = B.X) (hhopf : H.hopf ≍ B.hopf)
    (hm : H.postMul ≍ B.postMul) : H = B := by
  cases H; cases B; cases hX; cases hhopf; cases hm; rfl

/-- Condition (i.1): `δ_H ∘ m_H = (m_H ⊗ m_H) ∘ tensorμ ∘ (δ_H ⊗ δ_H)`. -/
@[reassoc]
theorem postMul_comul (H : PostHopf C) :
    H.postMul ≫ H.hopf.comul =
      (H.hopf.comul ⊗ₘ H.hopf.comul) ≫ tensorμ H.X H.X H.X H.X ≫
        (H.postMul ⊗ₘ H.postMul) := by
  let hC : ComonObj H.X := H.hopf.toComonObj
  have hm : @IsComonHom C _ _ (H.X ⊗ H.X) H.X _ hC H.postMul := H.isComonHom_postMul
  have hc := @IsComonHom.hom_comul C _ _ (H.X ⊗ H.X) H.X _ hC H.postMul hm
  rwa [@Comon.tensorObj_comul C _ _ _ H.X H.X hC hC, Category.assoc] at hc

/-- Condition (i.2): `ε_H ∘ m_H = (ε_H ⊗ ε_H) ≫ λ_`. -/
@[reassoc]
theorem postMul_counit (H : PostHopf C) :
    H.postMul ≫ H.hopf.counit = (H.hopf.counit ⊗ₘ H.hopf.counit) ≫ (λ_ (𝟙_ C)).hom := by
  let hC : ComonObj H.X := H.hopf.toComonObj
  have hm : @IsComonHom C _ _ (H.X ⊗ H.X) H.X _ hC H.postMul := H.isComonHom_postMul
  have hc := @IsComonHom.hom_counit C _ _ (H.X ⊗ H.X) H.X _ hC H.postMul hm
  rwa [@Comon.tensorObj_counit C _ _ _ H.X H.X hC hC] at hc

/-- Subadjacent multiplication `\widehat{μ}_H := μ_H ∘ (H ⊗ m_H) ∘ (δ_H ⊗ H)`. -/
def muHat (H : PostHopf C) : H.X ⊗ H.X ⟶ H.X :=
  H.hopf.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.postMul ≫ H.hopf.mul

/-- Unfolding lemma for `PostHopf.muHat`. -/
lemma muHat_def (H : PostHopf C) :
    H.muHat = H.hopf.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.postMul ≫ H.hopf.mul := by
  rfl

/-- The convolution inverse `β_H : H.X ⟶ D ⊗ H.X` of `alphaMorphism D H.postMul` for any chosen
left dual `(D, H.X)`. -/
noncomputable def betaFor (H : PostHopf C) (D : C) [ExactPairing D H.X] : H.X ⟶ D ⊗ H.X :=
  (H.isAlphaConvInvertible_postMul D).choose

/-- Right convolution-inverse identity `α_H * β_H = ε_H ⊗ a_H(K)` for `H.betaFor D`. -/
@[reassoc]
theorem alpha_mul_betaFor (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    H.hopf.comul ≫ (alphaMorphism D H.postMul ⊗ₘ H.betaFor D) ≫
        (ExactPairing.endMonObj D H.X).mul =
      H.hopf.counit ≫ η_ D H.X :=
  (H.isAlphaConvInvertible_postMul D).choose_spec.1

/-- Left convolution-inverse identity `β_H * α_H = ε_H ⊗ a_H(K)` for `H.betaFor D`. -/
@[reassoc]
theorem betaFor_mul_alpha (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    H.hopf.comul ≫ (H.betaFor D ⊗ₘ alphaMorphism D H.postMul) ≫
        (ExactPairing.endMonObj D H.X).mul =
      H.hopf.counit ≫ η_ D H.X :=
  (H.isAlphaConvInvertible_postMul D).choose_spec.2

/-- `\widetilde{β}_H : H.X ⊗ H.X ⟶ H.X` computed with respect to an exact pairing `(D, H.X)`. -/
noncomputable def betaTildeFor (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    H.X ⊗ H.X ⟶ H.X :=
  evalContract D (H.betaFor D)

/-- Unfolding lemma for `PostHopf.betaTildeFor`. -/
lemma betaTildeFor_def (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    H.betaTildeFor D =
      H.X ◁ H.betaFor D ≫ (α_ H.X D H.X).inv ≫ ε_ D H.X ▷ H.X ≫ (λ_ H.X).hom := by
  rfl

/-- `\widehat{λ}_H : H.X ⟶ H.X` computed with respect to an exact pairing `(D, H.X)`, matching
`(b_H(K) ⊗ H) ∘ (c_{H^*, H} ⊗ H) ∘ (H^* ⊗ c_{H, H}) ∘ (β_H ⊗ λ_H) ∘ δ_H`. -/
noncomputable def lambdaHatFor (H : PostHopf C) (D : C) [ExactPairing D H.X] : H.X ⟶ H.X :=
  H.hopf.comul ≫ (H.betaFor D ⊗ₘ H.hopf.antipode) ≫ (α_ D H.X H.X).hom ≫
    D ◁ (β_ H.X H.X).hom ≫ (α_ D H.X H.X).inv ≫ (β_ D H.X).hom ▷ H.X ≫
    ε_ D H.X ▷ H.X ≫ (λ_ H.X).hom

/-- Unfolding lemma for `PostHopf.lambdaHatFor`. -/
lemma lambdaHatFor_def (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    H.lambdaHatFor D =
      H.hopf.comul ≫ (H.betaFor D ⊗ₘ H.hopf.antipode) ≫ (α_ D H.X H.X).hom ≫
        D ◁ (β_ H.X H.X).hom ≫ (α_ D H.X H.X).inv ≫ (β_ D H.X).hom ▷ H.X ≫
        ε_ D H.X ▷ H.X ≫ (λ_ H.X).hom := by
  rfl

/-- Canonical morphism `\widetilde{β}_H : H.X ⊗ H.X ⟶ H.X` (proved independent of the dual choice
in `PostHopf.lean`). -/
noncomputable def betaTilde (H : PostHopf C) : H.X ⊗ H.X ⟶ H.X :=
  let _ : HasLeftDual H.X := H.isFinite.hasLeftDual
  H.betaTildeFor (ᘁH.X)

/-- Unfolding lemma for `PostHopf.betaTilde` on the canonical dual witness. -/
lemma betaTilde_def (H : PostHopf C) :
    H.betaTilde =
      let _ : HasLeftDual H.X := H.isFinite.hasLeftDual
      H.betaTildeFor (ᘁH.X) := by
  rfl

/-- Canonical subadjacent antipode candidate `\widehat{λ}_H : H.X ⟶ H.X` (proved independent of
the dual choice in `PostHopf.lean`). -/
noncomputable def lambdaHat (H : PostHopf C) : H.X ⟶ H.X :=
  let _ : HasLeftDual H.X := H.isFinite.hasLeftDual
  H.lambdaHatFor (ᘁH.X)

/-- Unfolding lemma for `PostHopf.lambdaHat` on the canonical dual witness. -/
lemma lambdaHat_def (H : PostHopf C) :
    H.lambdaHat =
      let _ : HasLeftDual H.X := H.isFinite.hasLeftDual
      H.lambdaHatFor (ᘁH.X) := by
  rfl

/-- A morphism of post-Hopf algebras `f : H ⟶ B` is a Hopf algebra morphism intertwining
`postMul`. -/
@[ext]
structure Hom (H B : PostHopf C) : Type v where
  /-- The underlying morphism in `C`. -/
  hom : H.X ⟶ B.X
  /-- `hom` is a Hopf algebra (bialgebra) morphism. -/
  isBimonHom :
    let _ : BimonObj H.X := H.hopf.toBimonObj
    let _ : BimonObj B.X := B.hopf.toBimonObj
    IsBimonHom hom
  /-- Compatibility with `postMul`: `m_H ≫ f = (f ⊗ₘ f) ≫ m_B`. -/
  postMul_hom : H.postMul ≫ hom = (hom ⊗ₘ hom) ≫ B.postMul

attribute [reassoc] Hom.postMul_hom

/-- Category structure on `PostHopf C` (`\sf{Post}\textnormal{-}\sf{Hopf}`). -/
instance instCategory : Category.{v} (PostHopf C) where
  Hom := Hom
  id H :=
    { hom := 𝟙 H.X
      isBimonHom := by
        let _ : BimonObj H.X := H.hopf.toBimonObj
        exact { toIsMonHom := inferInstance, toIsComonHom := inferInstance }
      postMul_hom := by simp }
  comp {H B K} f g :=
    { hom := f.hom ≫ g.hom
      isBimonHom := by
        let _ : BimonObj H.X := H.hopf.toBimonObj
        let _ : BimonObj B.X := B.hopf.toBimonObj
        let _ : BimonObj K.X := K.hopf.toBimonObj
        let _ : IsBimonHom f.hom := f.isBimonHom
        let _ : IsBimonHom g.hom := g.isBimonHom
        exact { toIsMonHom := inferInstance, toIsComonHom := inferInstance }
      postMul_hom := by
        rw [← Category.assoc, f.postMul_hom, Category.assoc, g.postMul_hom,
          tensorHom_comp_tensorHom_assoc] }

@[simp]
lemma id_hom (H : PostHopf C) : (𝟙 H : H ⟶ H).hom = 𝟙 H.X := by rfl

@[simp, reassoc]
lemma comp_hom {H B K : PostHopf C} (f : H ⟶ B) (g : B ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl

@[ext]
lemma hom_ext {H B : PostHopf C} {f g : H ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Underlying morphism of `eqToHom` in `PostHopf C`. -/
lemma eqToHom_hom {H B : PostHopf C} (h : H = B) :
    (eqToHom h).hom = eqToHom (congrArg PostHopf.X h) := by
  cases h; simp

/-- A post-Hopf algebra `H` is cocommutative if its underlying Hopf algebra is cocommutative. -/
def isCocommutative (H : PostHopf C) : Prop :=
  @IsCommComonObj C _ _ _ H.X H.hopf.toComonObj

@[simp]
lemma isCocommutative_iff (H : PostHopf C) :
    H.isCocommutative ↔ @IsCommComonObj C _ _ _ H.X H.hopf.toComonObj := by rfl

/-- Comultiplicativity condition `\delta_H \circ \widetilde{\beta}_H =
(\widetilde{\beta}_H \otimes \widetilde{\beta}_H) \circ (H \otimes c_{H,H} \otimes H) \circ
(\delta_H \otimes \delta_H)` (`\eqref{property for betatilde2}`). -/
def isBetaTildeComul (H : PostHopf C) : Prop :=
  H.betaTilde ≫ H.hopf.comul =
    (H.hopf.comul ⊗ₘ H.hopf.comul) ≫ tensorμ H.X H.X H.X H.X ≫
      (H.betaTilde ⊗ₘ H.betaTilde)

@[simp]
lemma isBetaTildeComul_iff (H : PostHopf C) :
    H.isBetaTildeComul ↔
      H.betaTilde ≫ H.hopf.comul =
        (H.hopf.comul ⊗ₘ H.hopf.comul) ≫ tensorμ H.X H.X H.X H.X ≫
          (H.betaTilde ⊗ₘ H.betaTilde) := by
  rfl

/-- Predicate selecting objects of `\sf{cocPost}\textnormal{-}\sf{Hopf}^{\star}`: cocommutative
post-Hopf algebras satisfying `isBetaTildeComul`. -/
def isCocommutativeStar (H : PostHopf C) : Prop :=
  H.isCocommutative ∧ H.isBetaTildeComul

@[simp]
lemma isCocommutativeStar_iff (H : PostHopf C) :
    H.isCocommutativeStar ↔ H.isCocommutative ∧ H.isBetaTildeComul := by rfl

end BasicAPI

/-- `ObjectProperty` for cocommutative post-Hopf algebras. -/
def isCocommutativeProp (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : ObjectProperty (PostHopf C) :=
  isCocommutative

/-- `ObjectProperty` for `\sf{cocPost}\textnormal{-}\sf{Hopf}^{\star}`. -/
def isCocommutativeStarProp (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : ObjectProperty (PostHopf C) :=
  isCocommutativeStar

section PropApply

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

@[simp]
lemma isCocommutativeProp_apply (H : PostHopf C) :
    isCocommutativeProp C H ↔ H.isCocommutative := by rfl

@[simp]
lemma isCocommutativeStarProp_apply (H : PostHopf C) :
    isCocommutativeStarProp C H ↔ H.isCocommutativeStar := by rfl

end PropApply

end PostHopf

/-- The full subcategory `\sf{cocPost}\textnormal{-}\sf{Hopf}` of cocommutative post-Hopf algebras
in `C`. -/
abbrev CocPostHopf (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : Type (max u v) :=
  (PostHopf.isCocommutativeProp C).FullSubcategory

/-- The full subcategory `\sf{cocPost}\textnormal{-}\sf{Hopf}^{\star}` of cocommutative post-Hopf
algebras in `C` satisfying `\eqref{property for betatilde2}`. -/
abbrev CocPostHopfStar (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory C] : Type (max u v) :=
  (PostHopf.isCocommutativeStarProp C).FullSubcategory

end Papers.arxiv_2311_05235
