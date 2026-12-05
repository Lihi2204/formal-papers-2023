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

public import Papers.arxiv_2311_05235.PostHopfDefs

/-!
# Basic Properties of Braided Post-Hopf Algebras

This file develops the basic theory of post-Hopf algebras (`PostHopf C`) in a braided monoidal
category `C`, proving dual-choice independence and convolution-inverse uniqueness for
`PostHopf.betaFor`, `PostHopf.betaTilde`, and `PostHopf.lambdaHat`, together with the right- and
left-unit identities and `alphaTilde` contraction identities for `postMul`, formalizing the
first half of Section 3 of `arXiv:2311.05235v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_05235.isEndConvInverse_unique`,
  `Papers.arxiv_2311_05235.isEndConvInverse_comp_leftDualIso_hom`,
  `Papers.arxiv_2311_05235.alphaMorphism_comp_leftDualIso_hom`,
  `Papers.arxiv_2311_05235.isAlphaConvInvertible_of_exactPairing`
* `Papers.arxiv_2311_05235.PostHopf.mkOfExactPairing`,
  `Papers.arxiv_2311_05235.PostHopf.betaFor_eq_of_isEndConvInverse`,
  `Papers.arxiv_2311_05235.PostHopf.betaFor_comp_leftDualIso_hom`,
  `Papers.arxiv_2311_05235.PostHopf.betaTilde_eq_betaTildeFor`,
  `Papers.arxiv_2311_05235.PostHopf.lambdaHatFor_eq_comul_braiding_betaTildeFor`,
  `Papers.arxiv_2311_05235.PostHopf.lambdaHat_eq_comul_braiding_betaTilde`,
  `Papers.arxiv_2311_05235.PostHopf.lambdaHat_eq_lambdaHatFor`
* `Papers.arxiv_2311_05235.PostHopf.postMul_one`,
  `Papers.arxiv_2311_05235.alphaTilde_eq_braiding_inv_comp`,
  `Papers.arxiv_2311_05235.braiding_hom_comp_alphaTilde`,
  `Papers.arxiv_2311_05235.PostHopf.alphaTilde_postMul`,
  `Papers.arxiv_2311_05235.PostHopf.braiding_hom_comp_alphaTilde_postMul`,
  `Papers.arxiv_2311_05235.PostHopf.one_comp_alphaMorphism`,
  `Papers.arxiv_2311_05235.PostHopf.one_postMul`

## Source correspondence

* `main.tex` (`arXiv:2311.05235v1`), Section 3:
  - `\label{PHopf algebra}`: `alphaMorphism_comp_leftDualIso_hom`, `isEndConvInverse_unique`,
    `isAlphaConvInvertible_of_exactPairing`, `PostHopf.mkOfExactPairing`,
    `PostHopf.betaTilde_eq_betaTildeFor`, `PostHopf.lambdaHat_eq_lambdaHatFor`.
  - `\label{oldeq3}`: `PostHopf.postMul_one`.
  - `\label{Propiedades1PHA}`, `\label{eq2}`: `alphaTilde_eq_braiding_inv_comp`,
    `braiding_hom_comp_alphaTilde`, `PostHopf.alphaTilde_postMul`,
    `PostHopf.braiding_hom_comp_alphaTilde_postMul`.
  - `\label{Propiedades2PHA}`, `\label{proofequal}`:
    `PostHopf.one_comp_alphaMorphism`, `PostHopf.one_postMul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05235

open CategoryTheory PaperLib.CategoryTheory MonoidalCategory BraidedCategory
open MonObj ComonObj BimonObj HopfObj ModObj

universe v u

/-! ### Internal contraction helpers -/

section ContractionHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

private def endAct (D : C) {P Z : C} [ExactPairing D P] (Φ : Z ⟶ D ⊗ P) : P ⊗ Z ⟶ P :=
  P ◁ Φ ≫ (α_ P D P).inv ≫ ε_ D P ▷ P ≫ (λ_ P).hom

private lemma endAct_def (D : C) {P Z : C} [ExactPairing D P] (Φ : Z ⟶ D ⊗ P) :
    endAct D Φ = P ◁ Φ ≫ (α_ P D P).inv ≫ ε_ D P ▷ P ≫ (λ_ P).hom :=
  rfl

private lemma evalContract_eq_endAct (D : C) {P : C} [ExactPairing D P] (φ : P ⟶ D ⊗ P) :
    evalContract D φ = endAct D φ := by
  rw [evalContract_def, endAct_def]

@[reassoc]
private lemma whiskerLeft_comp_endAct (D : C) {P Z₁ Z₂ : C} [ExactPairing D P]
    (f : Z₁ ⟶ Z₂) (Φ : Z₂ ⟶ D ⊗ P) :
    P ◁ f ≫ endAct D Φ = endAct D (f ≫ Φ) := by
  rw [endAct_def, endAct_def, MonoidalCategory.whiskerLeft_comp_assoc]

private lemma endAct_coevaluation (D P : C) [ExactPairing D P] :
    endAct D (η_ D P) = (ρ_ P).hom := by
  rw [endAct_def, ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id, Category.comp_id]

private lemma endAct_id_mul (D P : C) [ExactPairing D P] :
    (α_ P (D ⊗ P) (D ⊗ P)).inv ≫ endAct D (𝟙 (D ⊗ P)) ▷ (D ⊗ P) ≫ endAct D (𝟙 (D ⊗ P)) =
      endAct D (ExactPairing.endMonObj D P).mul := by
  simp only [endAct_def, whiskerLeft_id, Category.id_comp, ExactPairing.endMonObj_mul]
  calc
    (α_ P (D ⊗ P) (D ⊗ P)).inv ≫ ((α_ P D P).inv ≫ ε_ D P ▷ P ≫ (λ_ P).hom) ▷ (D ⊗ P) ≫
        ((α_ P D P).inv ≫ ε_ D P ▷ P ≫ (λ_ P).hom)
      = 𝟙 _ ⊗≫ (ε_ D P ▷ (P ⊗ D) ≫ (𝟙_ C) ◁ ε_ D P) ▷ P ⊗≫ 𝟙 P := by monoidal
    _ = 𝟙 _ ⊗≫ ((P ⊗ D) ◁ ε_ D P ≫ ε_ D P ▷ (𝟙_ C)) ▷ P ⊗≫ 𝟙 P := by
        rw [← whisker_exchange]
    _ = P ◁ ((α_ (D ⊗ P) D P).inv ≫ (α_ D P D).hom ▷ P ≫ (D ◁ ε_ D P) ▷ P ≫ (ρ_ D).hom ▷ P) ≫
        (α_ P D P).inv ≫ ε_ D P ▷ P ≫ (λ_ P).hom := by monoidal

private lemma endAct_comp_endAct (D : C) {P Z₁ Z₂ : C} [ExactPairing D P]
    (Φ : Z₁ ⟶ D ⊗ P) (Ψ : Z₂ ⟶ D ⊗ P) :
    (α_ P Z₁ Z₂).inv ≫ endAct D Φ ▷ Z₂ ≫ endAct D Ψ =
      endAct D ((Φ ⊗ₘ Ψ) ≫ (ExactPairing.endMonObj D P).mul) := by
  rw [← whiskerLeft_comp_endAct D (Φ ⊗ₘ Ψ), ← endAct_id_mul D P]
  have h1 :
      P ◁ (Φ ⊗ₘ Ψ) ≫ (α_ P (D ⊗ P) (D ⊗ P)).inv =
        (α_ P Z₁ Z₂).inv ≫ (P ◁ Φ) ▷ Z₂ ≫ (P ⊗ (D ⊗ P)) ◁ Ψ := by
    rw [← id_tensorHom, associator_inv_naturality (𝟙 P) Φ Ψ, tensorHom_def]
    simp only [id_tensorHom]
  rw [reassoc_of% h1]
  congr 1
  slice_rhs 2 3 => rw [whisker_exchange]
  simp only [Category.assoc, ← comp_whiskerRight_assoc, whiskerLeft_comp_endAct, Category.comp_id]

private lemma endAct_comp_leftDualIso_hom {D₁ D₂ P Z : C}
    (p₁ : ExactPairing D₁ P) (p₂ : ExactPairing D₂ P) (Φ : Z ⟶ D₁ ⊗ P) :
    @endAct C _ _ D₂ P Z p₂ (Φ ≫ (leftDualIso p₁ p₂).hom ▷ P) =
      @endAct C _ _ D₁ P Z p₁ Φ := by
  rw [@endAct_def C _ _ D₂ P Z p₂, @endAct_def C _ _ D₁ P Z p₁,
    MonoidalCategory.whiskerLeft_comp_assoc]
  congr 1
  slice_lhs 1 2 => rw [associator_inv_naturality_middle]
  rw [Category.assoc, Category.assoc, ← comp_whiskerRight_assoc,
    whiskerLeft_leftDualIso_hom_comp_evaluation p₁ p₂]

private def unitMate (D : C) {P : C} [ExactPairing D P] (f : 𝟙_ C ⟶ D ⊗ P) : P ⟶ P :=
  (ρ_ P).inv ≫ endAct D f

private lemma unitMate_def (D : C) {P : C} [ExactPairing D P] (f : 𝟙_ C ⟶ D ⊗ P) :
    unitMate D f = (ρ_ P).inv ≫ endAct D f :=
  rfl

private lemma unitMate_coevaluation (D P : C) [ExactPairing D P] :
    unitMate D (η_ D P) = 𝟙 P := by
  rw [unitMate_def, endAct_coevaluation, Iso.inv_hom_id]

private lemma unitMate_endMul (D : C) {P : C} [ExactPairing D P] (f g : 𝟙_ C ⟶ D ⊗ P) :
    unitMate D ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (ExactPairing.endMonObj D P).mul) =
      unitMate D f ≫ unitMate D g := by
  rw [unitMate_def, unitMate_def, unitMate_def, ← whiskerLeft_comp_endAct D (λ_ (𝟙_ C)).inv,
    ← Category.assoc (ρ_ P).inv, ← endAct_comp_endAct]
  have hcoh :
      (ρ_ P).inv ≫ P ◁ (λ_ (𝟙_ C)).inv ≫ (α_ P (𝟙_ C) (𝟙_ C)).inv =
        (ρ_ P).inv ≫ (ρ_ P).inv ▷ (𝟙_ C) := by
    monoidal
  rw [Category.assoc (ρ_ P).inv]
  slice_lhs 1 3 => rw [hcoh]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ← rightUnitor_inv_naturality_assoc, Category.assoc]

private lemma coevaluation_whiskerLeft_unitMate (D : C) {P : C} [ExactPairing D P]
    (f : 𝟙_ C ⟶ D ⊗ P) :
    η_ D P ≫ D ◁ unitMate D f = f := by
  let _ : MonObj (D ⊗ P) := ExactPairing.endMonObj D P
  have hcoh :
      D ◁ unitMate D f =
        (ρ_ (D ⊗ P)).inv ≫ (D ⊗ P) ◁ f ≫ (ExactPairing.endMonObj D P).mul := by
    rw [unitMate_def, endAct_def, ExactPairing.endMonObj_mul,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
    have h1 :
        D ◁ (ρ_ P).inv ≫ D ◁ (P ◁ f) =
          (ρ_ (D ⊗ P)).inv ≫ (D ⊗ P) ◁ f ≫ (α_ D P (D ⊗ P)).hom := by
      rw [associator_naturality_right D P f, ← Category.assoc]
      congr 1
      monoidal
    rw [← Category.assoc (D ◁ (ρ_ P).inv), h1]
    simp only [Category.assoc]
    congr 2
    monoidal
  rw [hcoh, rightUnitor_inv_naturality_assoc]
  change (ρ_ (𝟙_ C)).inv ≫ η[D ⊗ P] ▷ (𝟙_ C) ≫ (D ⊗ P) ◁ f ≫ μ[D ⊗ P] = f
  rw [← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality]
  monoidal

end ContractionHelpers

/-! ### Dual-choice independence and convolution-inverse uniqueness -/

section DualIndependence

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- Two-sided convolution inverses in `ExactPairing.endMonObj D H` over a comonoid `c` are
unique. -/
theorem isEndConvInverse_unique {D H : C} [ExactPairing D H] (c : ComonObj H)
    {α β₁ β₂ : H ⟶ D ⊗ H} (h₁ : isEndConvInverse D c α β₁)
    (h₂ : isEndConvInverse D c α β₂) : β₁ = β₂ := by
  let _ : ComonObj H := c
  let _ : MonObj (D ⊗ H) := ExactPairing.endMonObj D H
  rw [isEndConvInverse_iff] at h₁ h₂
  have hleft : Conv.ofHom β₂ * Conv.ofHom α = (1 : Conv H (D ⊗ H)) := by
    ext
    rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom, Conv.asHom_ofHom, Conv.asHom_one]
    exact h₂.2
  have hright : Conv.ofHom α * Conv.ofHom β₁ = (1 : Conv H (D ⊗ H)) := by
    ext
    rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom, Conv.asHom_ofHom, Conv.asHom_one]
    exact h₁.1
  exact Conv.ofHom.injective (left_inv_eq_right_inv hleft hright).symm

/-- Canonical left-dual isomorphisms transport two-sided convolution inverses in the internal
endomorphism algebra. -/
theorem isEndConvInverse_comp_leftDualIso_hom {D₁ D₂ H : C} (p₁ : ExactPairing D₁ H)
    (p₂ : ExactPairing D₂ H) (c : ComonObj H) {α₁ β₁ : H ⟶ D₁ ⊗ H}
    (h₁ : @isEndConvInverse C _ _ D₁ H p₁ c α₁ β₁) :
    @isEndConvInverse C _ _ D₂ H p₂ c (α₁ ≫ (leftDualIso p₁ p₂).hom ▷ H)
      (β₁ ≫ (leftDualIso p₁ p₂).hom ▷ H) := by
  let hk := isMonHom_leftDualIso_whiskerRight p₁ p₂
  have hmul :
      ((leftDualIso p₁ p₂).hom ▷ H ⊗ₘ (leftDualIso p₁ p₂).hom ▷ H) ≫
          (@ExactPairing.endMonObj C _ _ D₂ H p₂).mul =
        (@ExactPairing.endMonObj C _ _ D₁ H p₁).mul ≫ (leftDualIso p₁ p₂).hom ▷ H :=
    (@IsMonHom.mul_hom C _ _ (D₁ ⊗ H) (D₂ ⊗ H)
      (@ExactPairing.endMonObj C _ _ D₁ H p₁) (@ExactPairing.endMonObj C _ _ D₂ H p₂)
      ((leftDualIso p₁ p₂).hom ▷ H) hk).symm
  rw [@isEndConvInverse_iff C _ _ D₁ H p₁] at h₁
  rw [@isEndConvInverse_iff C _ _ D₂ H p₂]
  refine ⟨?_, ?_⟩
  · rw [← tensorHom_comp_tensorHom, Category.assoc, hmul]
    slice_lhs 1 3 => rw [h₁.1]
    rw [Category.assoc, coevaluation_comp_leftDualIso_hom p₁ p₂]
  · rw [← tensorHom_comp_tensorHom, Category.assoc, hmul]
    slice_lhs 1 3 => rw [h₁.2]
    rw [Category.assoc, coevaluation_comp_leftDualIso_hom p₁ p₂]

variable [BraidedCategory C]

/-- Canonical left-dual isomorphisms intertwine `alphaMorphism`. -/
@[reassoc]
theorem alphaMorphism_comp_leftDualIso_hom {D₁ D₂ H : C} (p₁ : ExactPairing D₁ H)
    (p₂ : ExactPairing D₂ H) (m : H ⊗ H ⟶ H) :
    @alphaMorphism C _ _ _ D₁ H p₁ m ≫ (leftDualIso p₁ p₂).hom ▷ H =
      @alphaMorphism C _ _ _ D₂ H p₂ m := by
  rw [@alphaMorphism_def C _ _ _ D₁ H p₁ m, @alphaMorphism_def C _ _ _ D₂ H p₂ m]
  simp only [Category.assoc]
  congr 1
  rw [whisker_exchange (leftDualIso p₁ p₂).hom m]
  slice_lhs 4 5 => rw [← associator_naturality_left]
  slice_lhs 3 4 => rw [← comp_whiskerRight, ← braiding_naturality_right, comp_whiskerRight]
  slice_lhs 2 3 => rw [← associator_inv_naturality_middle]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, coevaluation_comp_leftDualIso_hom p₁ p₂]

/-- Convolution invertibility of `alphaMorphism` for one exact pairing `(D₀, H)` implies
convolution invertibility for every exact pairing `(D, H)`. -/
theorem isAlphaConvInvertible_of_exactPairing {D₀ H : C} (p₀ : ExactPairing D₀ H)
    (c : ComonObj H) (m : H ⊗ H ⟶ H)
    (h₀ : @isAlphaConvInvertible C _ _ _ D₀ H p₀ c m) :
    ∀ (D : C) [ExactPairing D H], isAlphaConvInvertible D c m := by
  intro D p
  obtain ⟨β₀, hβ₀⟩ := (@isAlphaConvInvertible_iff C _ _ _ D₀ H p₀ c m).mp h₀
  refine (@isAlphaConvInvertible_iff C _ _ _ D H p c m).mpr
    ⟨β₀ ≫ (leftDualIso p₀ p).hom ▷ H, ?_⟩
  have htr := isEndConvInverse_comp_leftDualIso_hom p₀ p c hβ₀
  rwa [alphaMorphism_comp_leftDualIso_hom p₀ p m] at htr

namespace PostHopf

/-- Convenience constructor building a `PostHopf C` object from a single exact pairing `(D₀, X)`
and an explicit convolution inverse `β₀` of `alphaMorphism D₀ postMul`. -/
@[expose]
def mkOfExactPairing {D₀ X : C} [p₀ : ExactPairing D₀ X] (hopf : HopfObj X)
    (postMul : X ⊗ X ⟶ X) (β₀ : X ⟶ D₀ ⊗ X)
    (hComon :
      let _ : ComonObj X := hopf.toComonObj
      IsComonHom postMul)
    (hAssoc :
      X ◁ postMul ≫ postMul =
        (α_ X X X).inv ≫
          (hopf.comul ▷ X ≫ (α_ X X X).hom ≫ X ◁ postMul ≫ hopf.mul) ▷ X ≫ postMul)
    (hMul :
      X ◁ hopf.mul ≫ postMul =
        hopf.comul ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (postMul ⊗ₘ postMul) ≫ hopf.mul)
    (hInv : isEndConvInverse D₀ hopf.toComonObj (alphaMorphism D₀ postMul) β₀) :
    PostHopf C where
  X := X
  hopf := hopf
  postMul := postMul
  isFinite := (isFiniteObj_iff X).mpr ⟨{ leftDual := D₀, exact := p₀ }⟩
  isComonHom_postMul := hComon
  postMul_assoc := hAssoc
  postMul_mul := hMul
  isAlphaConvInvertible_postMul :=
    isAlphaConvInvertible_of_exactPairing p₀ hopf.toComonObj postMul
      ((isAlphaConvInvertible_iff D₀ hopf.toComonObj postMul).mpr ⟨β₀, hInv⟩)

/-- Underlying object of `PostHopf.mkOfExactPairing`. -/
@[simp]
theorem mkOfExactPairing_X {D₀ X : C} [ExactPairing D₀ X] (hopf : HopfObj X)
    (postMul : X ⊗ X ⟶ X) (β₀ : X ⟶ D₀ ⊗ X)
    (hComon :
      let _ : ComonObj X := hopf.toComonObj
      IsComonHom postMul)
    (hAssoc :
      X ◁ postMul ≫ postMul =
        (α_ X X X).inv ≫
          (hopf.comul ▷ X ≫ (α_ X X X).hom ≫ X ◁ postMul ≫ hopf.mul) ▷ X ≫ postMul)
    (hMul :
      X ◁ hopf.mul ≫ postMul =
        hopf.comul ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (postMul ⊗ₘ postMul) ≫ hopf.mul)
    (hInv : isEndConvInverse D₀ hopf.toComonObj (alphaMorphism D₀ postMul) β₀) :
    (mkOfExactPairing hopf postMul β₀ hComon hAssoc hMul hInv).X = X :=
  rfl

/-- Underlying Hopf algebra structure of `PostHopf.mkOfExactPairing`. -/
@[simp]
theorem mkOfExactPairing_hopf {D₀ X : C} [ExactPairing D₀ X] (hopf : HopfObj X)
    (postMul : X ⊗ X ⟶ X) (β₀ : X ⟶ D₀ ⊗ X)
    (hComon :
      let _ : ComonObj X := hopf.toComonObj
      IsComonHom postMul)
    (hAssoc :
      X ◁ postMul ≫ postMul =
        (α_ X X X).inv ≫
          (hopf.comul ▷ X ≫ (α_ X X X).hom ≫ X ◁ postMul ≫ hopf.mul) ▷ X ≫ postMul)
    (hMul :
      X ◁ hopf.mul ≫ postMul =
        hopf.comul ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (postMul ⊗ₘ postMul) ≫ hopf.mul)
    (hInv : isEndConvInverse D₀ hopf.toComonObj (alphaMorphism D₀ postMul) β₀) :
    (mkOfExactPairing hopf postMul β₀ hComon hAssoc hMul hInv).hopf = hopf :=
  rfl

/-- Binary operation `postMul` of `PostHopf.mkOfExactPairing`. -/
@[simp]
theorem mkOfExactPairing_postMul {D₀ X : C} [ExactPairing D₀ X] (hopf : HopfObj X)
    (postMul : X ⊗ X ⟶ X) (β₀ : X ⟶ D₀ ⊗ X)
    (hComon :
      let _ : ComonObj X := hopf.toComonObj
      IsComonHom postMul)
    (hAssoc :
      X ◁ postMul ≫ postMul =
        (α_ X X X).inv ≫
          (hopf.comul ▷ X ≫ (α_ X X X).hom ≫ X ◁ postMul ≫ hopf.mul) ▷ X ≫ postMul)
    (hMul :
      X ◁ hopf.mul ≫ postMul =
        hopf.comul ▷ (X ⊗ X) ≫ tensorμ X X X X ≫ (postMul ⊗ₘ postMul) ≫ hopf.mul)
    (hInv : isEndConvInverse D₀ hopf.toComonObj (alphaMorphism D₀ postMul) β₀) :
    (mkOfExactPairing hopf postMul β₀ hComon hAssoc hMul hInv).postMul = postMul :=
  rfl

/-- Any two-sided convolution inverse `β` of `alphaMorphism D H.postMul` coincides with
`H.betaFor D`. -/
theorem betaFor_eq_of_isEndConvInverse (H : PostHopf C) (D : C) [ExactPairing D H.X]
    {β : H.X ⟶ D ⊗ H.X}
    (hβ : isEndConvInverse D H.hopf.toComonObj (alphaMorphism D H.postMul) β) :
    H.betaFor D = β :=
  isEndConvInverse_unique H.hopf.toComonObj
    ((isEndConvInverse_iff D H.hopf.toComonObj _ _).mpr
      ⟨H.alpha_mul_betaFor D, H.betaFor_mul_alpha D⟩)
    hβ

/-- Canonical left-dual isomorphisms intertwine `PostHopf.betaFor`. -/
@[reassoc]
theorem betaFor_comp_leftDualIso_hom (H : PostHopf C) {D₁ D₂ : C}
    (p₁ : ExactPairing D₁ H.X) (p₂ : ExactPairing D₂ H.X) :
    @PostHopf.betaFor C _ _ _ H D₁ p₁ ≫ (leftDualIso p₁ p₂).hom ▷ H.X =
      @PostHopf.betaFor C _ _ _ H D₂ p₂ := by
  symm
  refine @betaFor_eq_of_isEndConvInverse C _ _ _ H D₂ p₂ _ ?_
  have h₁ :
      @isEndConvInverse C _ _ D₁ H.X p₁ H.hopf.toComonObj
        (@alphaMorphism C _ _ _ D₁ H.X p₁ H.postMul)
        (@PostHopf.betaFor C _ _ _ H D₁ p₁) :=
    (@isEndConvInverse_iff C _ _ D₁ H.X p₁ H.hopf.toComonObj _ _).mpr
      ⟨@alpha_mul_betaFor C _ _ _ H D₁ p₁, @betaFor_mul_alpha C _ _ _ H D₁ p₁⟩
  have htr := isEndConvInverse_comp_leftDualIso_hom p₁ p₂ H.hopf.toComonObj h₁
  rwa [alphaMorphism_comp_leftDualIso_hom p₁ p₂ H.postMul] at htr

/-- `H.betaTilde` is independent of the choice of left dual `(D, H.X)`. -/
theorem betaTilde_eq_betaTildeFor (H : PostHopf C) (D : C) [p : ExactPairing D H.X] :
    H.betaTilde = H.betaTildeFor D := by
  rw [H.betaTilde_def]
  let hfin : HasLeftDual H.X := H.isFinite.hasLeftDual
  let p₀ : ExactPairing (ᘁH.X) H.X := hfin.exact
  change @betaTildeFor C _ _ _ H (ᘁH.X) p₀ = @betaTildeFor C _ _ _ H D p
  rw [@betaTildeFor_def C _ _ _ H (ᘁH.X) p₀, @betaTildeFor_def C _ _ _ H D p,
    ← @endAct_def C _ _ (ᘁH.X) H.X H.X p₀, ← @endAct_def C _ _ D H.X H.X p,
    ← H.betaFor_comp_leftDualIso_hom p₀ p, endAct_comp_leftDualIso_hom p₀ p]

/-- For any exact pairing `(D, H.X)`, `H.lambdaHatFor D` factors through `H.betaTildeFor D` and
the braiding. -/
theorem lambdaHatFor_eq_comul_braiding_betaTildeFor (H : PostHopf C) (D : C)
    [ExactPairing D H.X] :
    H.lambdaHatFor D =
      H.hopf.comul ≫ H.X ◁ H.hopf.antipode ≫ (β_ H.X H.X).hom ≫ H.betaTildeFor D := by
  rw [H.lambdaHatFor_def, H.betaTildeFor_def]
  have hbr :
      (α_ D H.X H.X).hom ≫ D ◁ (β_ H.X H.X).hom ≫ (α_ D H.X H.X).inv ≫
          (β_ D H.X).hom ▷ H.X =
        (β_ (D ⊗ H.X) H.X).hom ≫ (α_ H.X D H.X).inv := by
    rw [braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [tensorHom_def'_assoc]
  slice_lhs 4 7 => rw [hbr]
  slice_lhs 3 4 => rw [braiding_naturality_left]
  simp only [Category.assoc]

/-- For any post-Hopf algebra `H`, `H.lambdaHat` factors through `H.betaTilde` and the braiding. -/
@[reassoc]
theorem lambdaHat_eq_comul_braiding_betaTilde (H : PostHopf C) :
    H.lambdaHat =
      H.hopf.comul ≫ H.X ◁ H.hopf.antipode ≫ (β_ H.X H.X).hom ≫ H.betaTilde := by
  rw [H.lambdaHat_def, H.betaTilde_def]
  let _ : HasLeftDual H.X := H.isFinite.hasLeftDual
  exact H.lambdaHatFor_eq_comul_braiding_betaTildeFor (ᘁH.X)

/-- `H.lambdaHat` is independent of the choice of left dual `(D, H.X)`. -/
theorem lambdaHat_eq_lambdaHatFor (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    H.lambdaHat = H.lambdaHatFor D := by
  rw [H.lambdaHat_eq_comul_braiding_betaTilde,
    H.lambdaHatFor_eq_comul_braiding_betaTildeFor D, H.betaTilde_eq_betaTildeFor D]

end PostHopf

end DualIndependence

/-! ### Basic properties of post-Hopf algebras -/

section BasicProperties

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Right-unit compatibility `m_H ∘ (H ⊗ η_H) = ε_H ⊗ η_H` for a post-Hopf algebra `H`. -/
@[reassoc]
theorem PostHopf.postMul_one (H : PostHopf C) :
    H.X ◁ H.hopf.one ≫ H.postMul = (ρ_ H.X).hom ≫ H.hopf.counit ≫ H.hopf.one := by
  let _ : HopfObj H.X := H.hopf
  let _ : IsComonHom H.postMul := H.isComonHom_postMul
  exact smul_one_of_smul_mul_of_isComonHom H.postMul H.postMul_mul

/-- Evaluation contraction of `alphaMorphism D m` recovers `(β_ H H).inv ≫ m`. -/
@[reassoc]
theorem alphaTilde_eq_braiding_inv_comp (D : C) {H : C} [ExactPairing D H] (m : H ⊗ H ⟶ H) :
    alphaTilde D m = (β_ H H).inv ≫ m := by
  have hpre : alphaMorphism D m =
      (λ_ H).inv ≫ η_ D H ▷ H ≫ (α_ D H H).hom ≫ D ◁ ((β_ H H).inv ≫ m) := by
    rw [alphaMorphism_def, braiding_whiskerRight_comp_coevaluation_assoc D H,
      MonoidalCategory.whiskerLeft_comp]
  rw [alphaTilde_def, evalContract_def, hpre]
  let g : H ⊗ H ⟶ H := (β_ H H).inv ≫ m
  have hg :
      H ◁ ((λ_ H).inv ≫ η_ D H ▷ H ≫ (α_ D H H).hom ≫ D ◁ g) ≫
          (α_ H D H).inv ≫ ε_ D H ▷ H ≫ (λ_ H).hom =
        (H ◁ ((λ_ H).inv ≫ η_ D H ▷ H ≫ (α_ D H H).hom) ≫
          (α_ H D (H ⊗ H)).inv ≫ ε_ D H ▷ (H ⊗ H) ≫ (λ_ (H ⊗ H)).hom) ≫ g := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 3
    rw [associator_inv_naturality_right_assoc]
    slice_lhs 2 3 => rw [whisker_exchange]
    rw [Category.assoc, leftUnitor_naturality]
  have hsnake :
      H ◁ ((λ_ H).inv ≫ η_ D H ▷ H ≫ (α_ D H H).hom) ≫
          (α_ H D (H ⊗ H)).inv ≫ ε_ D H ▷ (H ⊗ H) ≫ (λ_ (H ⊗ H)).hom =
        𝟙 (H ⊗ H) := by
    calc
      H ◁ ((λ_ H).inv ≫ η_ D H ▷ H ≫ (α_ D H H).hom) ≫
          (α_ H D (H ⊗ H)).inv ≫ ε_ D H ▷ (H ⊗ H) ≫ (λ_ (H ⊗ H)).hom
        = 𝟙 _ ⊗≫ (H ◁ η_ D H ≫ (α_ H D H).inv ≫ ε_ D H ▷ H) ▷ H ⊗≫ 𝟙 (H ⊗ H) := by monoidal
      _ = 𝟙 _ ⊗≫ ((ρ_ H).hom ≫ (λ_ H).inv) ▷ H ⊗≫ 𝟙 (H ⊗ H) := by
          rw [ExactPairing.coevaluation_evaluation]
      _ = 𝟙 (H ⊗ H) := by monoidal
  change H ◁ ((λ_ H).inv ≫ η_ D H ▷ H ≫ (α_ D H H).hom ≫ D ◁ g) ≫
      (α_ H D H).inv ≫ ε_ D H ▷ H ≫ (λ_ H).hom = g
  rw [hg, hsnake, Category.id_comp]

/-- Precomposing `alphaTilde D m` with the braiding `(β_ H H).hom` recovers `m`. -/
@[reassoc]
theorem braiding_hom_comp_alphaTilde (D : C) {H : C} [ExactPairing D H] (m : H ⊗ H ⟶ H) :
    (β_ H H).hom ≫ alphaTilde D m = m := by
  rw [alphaTilde_eq_braiding_inv_comp, Iso.hom_inv_id_assoc]

namespace PostHopf

/-- Specialization of `alphaTilde_eq_braiding_inv_comp` to `H.postMul`. -/
@[reassoc]
theorem alphaTilde_postMul (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    alphaTilde D H.postMul = (β_ H.X H.X).inv ≫ H.postMul :=
  alphaTilde_eq_braiding_inv_comp D H.postMul

/-- Specialization of `braiding_hom_comp_alphaTilde` to `H.postMul`. -/
@[reassoc]
theorem braiding_hom_comp_alphaTilde_postMul (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    (β_ H.X H.X).hom ≫ alphaTilde D H.postMul = H.postMul :=
  braiding_hom_comp_alphaTilde D H.postMul

private lemma one_tensor_one_muHat (H : PostHopf C) :
    (H.hopf.one ⊗ₘ H.hopf.one) ≫ H.muHat = (λ_ (𝟙_ C)).hom ≫ H.hopf.one := by
  let _ : HopfObj H.X := H.hopf
  rw [H.muHat_def]
  have h0 :
      (η[H.X] ⊗ₘ η[H.X]) ≫ Δ[H.X] ▷ H.X =
        ((λ_ (𝟙_ C)).inv ≫ (η[H.X] ⊗ₘ η[H.X])) ⊗ₘ η[H.X] := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Bimon.one_comul]
  rw [reassoc_of% h0]
  have h1 :
      (((λ_ (𝟙_ C)).inv ≫ (η[H.X] ⊗ₘ η[H.X])) ⊗ₘ η[H.X]) ≫ (α_ H.X H.X H.X).hom =
        (λ_ (𝟙_ C)).inv ▷ (𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
          (η[H.X] ⊗ₘ (η[H.X] ⊗ₘ η[H.X])) := by
    rw [← Category.id_comp η[H.X], ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
      Category.id_comp, associator_naturality]
  slice_lhs 1 2 => rw [h1]
  have hpm : (η[H.X] ⊗ₘ η[H.X]) ≫ H.postMul = (ρ_ (𝟙_ C)).hom ≫ η[H.X] := by
    rw [tensorHom_def_assoc, H.postMul_one, rightUnitor_naturality_assoc,
      BimonObj.one_counit_assoc]
  have hm : (η[H.X] ⊗ₘ η[H.X]) ≫ μ[H.X] = (λ_ (𝟙_ C)).hom ≫ η[H.X] := by
    rw [tensorHom_def'_assoc, MonObj.one_mul, leftUnitor_naturality]
  simp only [Category.assoc]
  rw [← id_tensorHom H.X H.postMul, tensorHom_comp_tensorHom_assoc, Category.comp_id, hpm]
  have h2 :
      (η[H.X] ⊗ₘ ((ρ_ (𝟙_ C)).hom ≫ η[H.X])) ≫ μ[H.X] =
        (𝟙_ C) ◁ (ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom ≫ η[H.X] := by
    nth_rw 1 [← Category.id_comp η[H.X]]
    rw [← tensorHom_comp_tensorHom_assoc, id_tensorHom, hm]
  rw [h2]
  simp only [← Category.assoc _ _ η[H.X]]
  congr 1
  monoidal

private lemma idempotent_leftUnit_postMul (H : PostHopf C) :
    ((λ_ H.X).inv ≫ H.hopf.one ▷ H.X ≫ H.postMul) ≫
        ((λ_ H.X).inv ≫ H.hopf.one ▷ H.X ≫ H.postMul) =
      (λ_ H.X).inv ≫ H.hopf.one ▷ H.X ≫ H.postMul := by
  let e : H.X ⟶ H.X := (λ_ H.X).inv ≫ H.hopf.one ▷ H.X ≫ H.postMul
  change e ≫ e = e
  have hlhs :
      e ≫ e =
        (λ_ H.X).inv ≫ (𝟙_ C) ◁ (λ_ H.X).inv ≫
          (H.hopf.one ⊗ₘ (H.hopf.one ▷ H.X)) ≫ H.X ◁ H.postMul ≫ H.postMul := by
    rw [tensorHom_def'_assoc]
    slice_rhs 4 5 => rw [← whisker_exchange]
    slice_rhs 3 4 => rw [← MonoidalCategory.whiskerLeft_comp]
    slice_rhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    change e ≫ e = (λ_ H.X).inv ≫ (𝟙_ C) ◁ e ≫ H.hopf.one ▷ H.X ≫ H.postMul
    rw [← leftUnitor_inv_naturality_assoc]
  rw [hlhs, H.postMul_assoc, ← H.muHat_def]
  have hassoc :
      (H.hopf.one ⊗ₘ (H.hopf.one ▷ H.X)) ≫ (α_ H.X H.X H.X).inv =
        (α_ (𝟙_ C) (𝟙_ C) H.X).inv ≫ (H.hopf.one ⊗ₘ H.hopf.one) ▷ H.X := by
    rw [← tensorHom_id, associator_inv_naturality H.hopf.one H.hopf.one (𝟙 H.X), tensorHom_id]
  slice_lhs 3 4 => rw [hassoc]
  rw [Category.assoc, Category.assoc, ← comp_whiskerRight_assoc, H.one_tensor_one_muHat,
    comp_whiskerRight_assoc]
  dsimp only [e]
  simp only [← Category.assoc _ _ H.postMul, ← Category.assoc _ _ (H.hopf.one ▷ H.X)]
  congr 2
  monoidal

private lemma unitMate_one_comp_alphaMorphism (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    unitMate D (H.hopf.one ≫ alphaMorphism D H.postMul) =
      (λ_ H.X).inv ≫ H.hopf.one ▷ H.X ≫ H.postMul := by
  rw [unitMate_def, ← whiskerLeft_comp_endAct, ← evalContract_eq_endAct, ← alphaTilde_def,
    alphaTilde_eq_braiding_inv_comp]
  slice_lhs 2 3 => rw [braiding_inv_naturality_right]
  have hbr : (ρ_ H.X).inv ≫ (β_ (𝟙_ C) H.X).inv = (λ_ H.X).inv := by
    rw [braiding_inv_tensorUnit_left, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← Category.assoc, hbr, Category.assoc]

/-- Precomposing `alphaMorphism D H.postMul` with the unit `H.hopf.one` yields the coevaluation
`η_ D H.X`. -/
@[reassoc]
theorem one_comp_alphaMorphism (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    H.hopf.one ≫ alphaMorphism D H.postMul = η_ D H.X := by
  let _ : HopfObj H.X := H.hopf
  let _ : ComonObj (𝟙_ C) := ComonObj.instTensorUnit C
  let _ : MonObj (D ⊗ H.X) := ExactPairing.endMonObj D H.X
  let _ : IsComonHom H.hopf.one :=
    { hom_counit := BimonObj.one_counit H.X
      hom_comul := Bimon.one_comul H.X }
  let f : 𝟙_ C ⟶ D ⊗ H.X := H.hopf.one ≫ alphaMorphism D H.postMul
  have hmate_f : unitMate D f = (λ_ H.X).inv ≫ H.hopf.one ▷ H.X ≫ H.postMul :=
    H.unitMate_one_comp_alphaMorphism D
  have hsq : (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ f) ≫ (ExactPairing.endMonObj D H.X).mul = f := by
    rw [← coevaluation_whiskerLeft_unitMate D
        ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ f) ≫ (ExactPairing.endMonObj D H.X).mul),
      unitMate_endMul, hmate_f, H.idempotent_leftUnit_postMul, ← hmate_f,
      coevaluation_whiskerLeft_unitMate]
  let φ := Conv.mapLeft H.hopf.one (D ⊗ H.X)
  let u : Conv (𝟙_ C) (D ⊗ H.X) := φ (Conv.ofHom (alphaMorphism D H.postMul))
  let v : Conv (𝟙_ C) (D ⊗ H.X) := φ (Conv.ofHom (H.betaFor D))
  have hvu : v * u = 1 := by
    rw [← φ.map_mul]
    have hba : Conv.ofHom (H.betaFor D) * Conv.ofHom (alphaMorphism D H.postMul) =
        (1 : Conv H.X (D ⊗ H.X)) := by
      ext
      rw [Conv.asHom_mul_eq_tensorHom, Conv.asHom_ofHom, Conv.asHom_ofHom, Conv.asHom_one]
      exact H.betaFor_mul_alpha D
    rw [hba, φ.map_one]
  have huu : u * u = u := by
    ext
    rw [Conv.asHom_mul_eq_tensorHom]
    exact hsq
  have hu1 : u = 1 := by
    calc
      u = 1 * u := (_root_.one_mul u).symm
      _ = (v * u) * u := by rw [hvu]
      _ = v * (u * u) := mul_assoc v u u
      _ = v * u := by rw [huu]
      _ = 1 := hvu
  have has := congrArg Conv.asHom hu1
  change f = 𝟙 (𝟙_ C) ≫ η_ D H.X at has
  rwa [Category.id_comp] at has

/-- Left-unit identity `m_H ∘ (η_H ⊗ H) = λ_H` for any post-Hopf algebra `H`. -/
@[reassoc (attr := simp)]
theorem one_postMul (H : PostHopf C) :
    H.hopf.one ▷ H.X ≫ H.postMul = (λ_ H.X).hom := by
  let _ : HasLeftDual H.X := H.isFinite.hasLeftDual
  let D : C := ᘁH.X
  have hmate := H.unitMate_one_comp_alphaMorphism D
  rw [H.one_comp_alphaMorphism D, unitMate_coevaluation] at hmate
  have h := (Iso.inv_comp_eq (λ_ H.X)).mp hmate.symm
  rwa [Category.comp_id] at h

end PostHopf

end BasicProperties

end Papers.arxiv_2311_05235
