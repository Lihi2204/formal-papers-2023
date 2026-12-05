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

public import Papers.arxiv_2311_05235.PostHopf

/-!
# The Subadjacent Hopf Algebra and Hopf Brace of a Cocommutative Post-Hopf Algebra

This file constructs the subadjacent bialgebra, left module (co)algebra structure, subadjacent
cocommutative Hopf algebra, subadjacent finite cocommutative Hopf brace, and the functor
`cocPostHopfStarToCocHopfBraceFinite : CocPostHopfStar C ⥤ CocHopfBraceFinite C`, formalizing the
second half of Section 3 (`\label{Th bialg subadj}` through the definition of `Q`) of
`arXiv:2311.05235v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_05235.PostHopf.subadjacentBimonObj`,
  `Papers.arxiv_2311_05235.PostHopf.subadjacentModObj`,
  `Papers.arxiv_2311_05235.PostHopf.isModAlgebra_subadjacent`,
  `Papers.arxiv_2311_05235.PostHopf.isModCoalgebra_subadjacent`
* `Papers.arxiv_2311_05235.PostHopf.lambdaHatFor_eq_of_isCocommutative`,
  `Papers.arxiv_2311_05235.PostHopf.lambdaHat_eq_of_isCocommutative`,
  `Papers.arxiv_2311_05235.PostHopf.comul_whiskerLeft_lambdaHat_postMul`,
  `Papers.arxiv_2311_05235.PostHopf.comul_whiskerLeft_lambdaHat_muHat`
* `Papers.arxiv_2311_05235.PostHopf.alphaTilde_counit`,
  `Papers.arxiv_2311_05235.PostHopf.isComonHom_alphaTilde`,
  `Papers.arxiv_2311_05235.PostHopf.betaTildeFor_counit`,
  `Papers.arxiv_2311_05235.PostHopf.betaTilde_counit`,
  `Papers.arxiv_2311_05235.PostHopf.isComonHom_betaTilde_of_isBetaTildeComul`
* `Papers.arxiv_2311_05235.PostHopf.lambdaHat_counit`,
  `Papers.arxiv_2311_05235.PostHopf.lambdaHat_comul`,
  `Papers.arxiv_2311_05235.PostHopf.isComonHom_lambdaHat`,
  `Papers.arxiv_2311_05235.PostHopf.lambdaHat_comp_lambdaHat`,
  `Papers.arxiv_2311_05235.PostHopf.comul_whiskerRight_lambdaHat_muHat`
* `Papers.arxiv_2311_05235.PostHopf.subadjacentHopfObj`,
  `Papers.arxiv_2311_05235.PostHopf.hopfBraceGamma_subadjacentHopfObj`,
  `Papers.arxiv_2311_05235.PostHopf.toHopfBrace`,
  `Papers.arxiv_2311_05235.PostHopf.toCocHopfBraceFinite`,
  `Papers.arxiv_2311_05235.cocPostHopfStarToCocHopfBraceFinite`

## Source correspondence

* `main.tex` (`arXiv:2311.05235v1`), Section 3:
  - `\label{Th bialg subadj}` and Corollary: `PostHopf.subadjacentBimonObj`,
    `PostHopf.subadjacentModObj`, `PostHopf.subadjacentModObj_smul_one`,
    `PostHopf.subadjacentModObj_smul_mul`, `PostHopf.subadjacentModObj_smul_counit`,
    `PostHopf.subadjacentModObj_smul_comul`, `PostHopf.isComonHom_subadjacentModObj_smul`,
    `PostHopf.isModAlgebra_subadjacent`, `PostHopf.isModCoalgebra_subadjacent`.
  - `\label{lambdatr cocom}`: `PostHopf.lambdaHatFor_eq_of_isCocommutative`,
    `PostHopf.lambdaHatFor_eq_comul_antipode_betaTildeFor`,
    `PostHopf.lambdaHat_eq_of_isCocommutative`.
  - `\label{relation lambdaH y lambdaHhat}`, `\label{convolution1}`:
    `PostHopf.comul_whiskerLeft_lambdaHat_postMul`, `PostHopf.comul_whiskerLeft_lambdaHat_muHat`.
  - `\label{tildealpha de coalgebras}`, `\label{mHdeltaHc}`: `PostHopf.alphaTilde_counit`,
    `PostHopf.braiding_hom_comp_postMul_comul`, `PostHopf.alphaTilde_comul`,
    `PostHopf.isComonHom_alphaTilde`.
  - `\label{property for betatilde1}` and `\label{property for betatilde2}`:
    `PostHopf.betaTildeFor_counit`, `PostHopf.betaTilde_counit`,
    `PostHopf.isComonHom_betaTilde_of_isBetaTildeComul`.
  - `\label{Lema prop widetildelambda}`, `\label{other conv}`: `PostHopf.lambdaHat_counit`,
    `PostHopf.lambdaHat_comul`, `PostHopf.isComonHom_lambdaHat`,
    `PostHopf.lambdaHat_comp_lambdaHat`, `PostHopf.comul_whiskerRight_lambdaHat_muHat`.
  - `\label{HHatHA}`: `PostHopf.subadjacentHopfObj`, `PostHopf.isCommComonObj_subadjacentHopfObj`.
  - `\label{Hhat brace}`, and functor `Q`:
    `PostHopf.hopfBraceGamma_subadjacentHopfObj`, `PostHopf.toHopfBrace`,
    `PostHopf.toCocHopfBraceFinite`, `PostHopf.Hom.muHat_hom`, `PostHopf.Hom.toHopfBraceHom`,
    `cocPostHopfStarToCocHopfBraceFinite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05235

open CategoryTheory PaperLib.CategoryTheory MonoidalCategory BraidedCategory
open MonObj ComonObj BimonObj HopfObj ModObj

universe v u

/-! ### Internal contraction and cocommutative braiding helpers -/

section Helpers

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

private lemma evalContract_comp_evalContract (D : C) {P : C} [ExactPairing D P]
    (Φ Ψ : P ⟶ D ⊗ P) :
    (α_ P P P).inv ≫ evalContract D Φ ▷ P ≫ evalContract D Ψ =
      endAct D ((Φ ⊗ₘ Ψ) ≫ (ExactPairing.endMonObj D P).mul) := by
  rw [evalContract_eq_endAct, evalContract_eq_endAct,
    ← whiskerLeft_comp_endAct D (Φ ⊗ₘ Ψ), ← endAct_id_mul D P]
  have h1 :
      P ◁ (Φ ⊗ₘ Ψ) ≫ (α_ P (D ⊗ P) (D ⊗ P)).inv =
        (α_ P P P).inv ≫ (P ◁ Φ) ▷ P ≫ (P ⊗ (D ⊗ P)) ◁ Ψ := by
    rw [← id_tensorHom, associator_inv_naturality (𝟙 P) Φ Ψ, tensorHom_def]
    simp only [id_tensorHom]
  rw [reassoc_of% h1]
  congr 1
  slice_rhs 2 3 => rw [whisker_exchange]
  simp only [Category.assoc, ← comp_whiskerRight_assoc, whiskerLeft_comp_endAct, Category.comp_id]

private lemma associator_whiskerLeft_eval (D P : C) [ExactPairing D P] :
    (α_ D P (D ⊗ P)).hom ≫ D ◁ ((α_ P D P).inv ≫ ε_ D P ▷ P ≫ (λ_ P).hom) =
      (ExactPairing.endMonObj D P).mul := by
  rw [ExactPairing.endMonObj_mul]
  monoidal

private lemma comul_tensor_comul_comp_tensorμ [BraidedCategory C] (X : C) [ComonObj X]
    [IsCommComonObj X] :
    Δ[X] ≫ (Δ[X] ⊗ₘ Δ[X]) ≫ tensorμ X X X X = Δ[X] ≫ (Δ[X] ⊗ₘ Δ[X]) := by
  have hassoc : Δ[X] ≫ Δ[X] ▷ X = Δ[X] ≫ X ◁ Δ[X] ≫ (α_ X X X).inv :=
    ComonObj.comul_assoc_flip X
  have h1 :
      Δ[X] ≫ (Δ[X] ⊗ₘ Δ[X]) ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv =
        Δ[X] ≫ X ◁ (Δ[X] ≫ Δ[X] ▷ X) := by
    rw [tensorHom_def, Category.assoc]
    slice_lhs 1 2 => rw [hassoc]
    simp only [Category.assoc]
    slice_lhs 4 5 => rw [associator_naturality_right]
    slice_lhs 3 4 => rw [Iso.inv_hom_id]
    rw [Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
    congr 2
    simp only [ComonObj.comul_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h2 :
      Δ[X] ≫ X ◁ (Δ[X] ≫ Δ[X] ▷ X) ≫ X ◁ ((β_ X X).hom ▷ X) =
        Δ[X] ≫ X ◁ (Δ[X] ≫ Δ[X] ▷ X) := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, ← comp_whiskerRight,
      IsCommComonObj.comul_comm]
  calc
    Δ[X] ≫ (Δ[X] ⊗ₘ Δ[X]) ≫ tensorμ X X X X
      = (Δ[X] ≫ (Δ[X] ⊗ₘ Δ[X]) ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv) ≫
          X ◁ ((β_ X X).hom ▷ X) ≫ X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv := by
        simp only [tensorμ, Category.assoc]
    _ = (Δ[X] ≫ X ◁ (Δ[X] ≫ Δ[X] ▷ X) ≫ X ◁ ((β_ X X).hom ▷ X)) ≫
          X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv := by
        rw [h1]
        simp only [Category.assoc]
    _ = (Δ[X] ≫ X ◁ (Δ[X] ≫ Δ[X] ▷ X)) ≫ X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv := by
        rw [h2]
    _ = (Δ[X] ≫ (Δ[X] ⊗ₘ Δ[X]) ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv) ≫
          X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv := by
        rw [h1]
    _ = Δ[X] ≫ (Δ[X] ⊗ₘ Δ[X]) := by
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
          whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]

private lemma braid_four_two [BraidedCategory C] (H : C) :
    (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).hom ≫ (𝟙 (H ⊗ H) ⊗ₘ tensorμ H H H H) ≫
        tensorμ H H (H ⊗ H) (H ⊗ H) =
      (tensorμ H H H H ⊗ₘ 𝟙 (H ⊗ H)) ≫ tensorμ (H ⊗ H) (H ⊗ H) H H ≫
        ((α_ H H H).hom ⊗ₘ (α_ H H H).hom) := by
  let f₁ : H ⊗ (H ⊗ H) ⟶ H ⊗ (H ⊗ H) := H ◁ (β_ H H).hom
  let g₁ : (H ⊗ H) ⊗ H ⟶ (H ⊗ H) ⊗ H := (β_ H H).hom ▷ H
  let h₃ : (H ⊗ H) ⊗ ((H ⊗ H) ⊗ (H ⊗ H)) ⟶ (H ⊗ H) ⊗ ((H ⊗ H) ⊗ (H ⊗ H)) :=
    (H ⊗ H) ◁ ((β_ H H).hom ▷ (H ⊗ H))
  have hex : (H ⊗ (H ⊗ H)) ◁ g₁ ≫ f₁ ▷ ((H ⊗ H) ⊗ H) =
      f₁ ▷ ((H ⊗ H) ⊗ H) ≫ (H ⊗ (H ⊗ H)) ◁ g₁ :=
    whisker_exchange f₁ g₁
  have hLHS :
      (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).hom ≫ (𝟙 (H ⊗ H) ⊗ₘ tensorμ H H H H) ≫
          tensorμ H H (H ⊗ H) (H ⊗ H) =
        (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).hom ≫
          (H ⊗ H) ◁ (α_ H H (H ⊗ H)).hom ≫
          (H ⊗ H) ◁ (H ◁ (α_ H H H).inv) ≫
          (α_ (H ⊗ H) H ((H ⊗ H) ⊗ H)).inv ≫
          (α_ H H H).hom ▷ ((H ⊗ H) ⊗ H) ≫
          ((H ⊗ (H ⊗ H)) ◁ g₁ ≫ f₁ ▷ ((H ⊗ H) ⊗ H)) ≫
          (α_ H H H).inv ▷ ((H ⊗ H) ⊗ H) ≫
          (α_ (H ⊗ H) H ((H ⊗ H) ⊗ H)).hom ≫
          (H ⊗ H) ◁ (H ◁ (α_ H H H).hom) ≫
          (H ⊗ H) ◁ (α_ H H (H ⊗ H)).inv ≫
          h₃ ≫
          (H ⊗ H) ◁ (α_ H H (H ⊗ H)).hom ≫
          (α_ (H ⊗ H) H (H ⊗ (H ⊗ H))).inv ≫
          (α_ H H H).hom ▷ (H ⊗ (H ⊗ H)) := by
    simp only [tensorμ, id_tensorHom, braiding_tensor_right_hom, f₁, g₁, h₃]
    monoidal
  have hRHS :
      (tensorμ H H H H ⊗ₘ 𝟙 (H ⊗ H)) ≫ tensorμ (H ⊗ H) (H ⊗ H) H H ≫
          ((α_ H H H).hom ⊗ₘ (α_ H H H).hom) =
        (α_ (H ⊗ H) (H ⊗ H) (H ⊗ H)).hom ≫
          (H ⊗ H) ◁ (α_ H H (H ⊗ H)).hom ≫
          (H ⊗ H) ◁ (H ◁ (α_ H H H).inv) ≫
          (α_ (H ⊗ H) H ((H ⊗ H) ⊗ H)).inv ≫
          (α_ H H H).hom ▷ ((H ⊗ H) ⊗ H) ≫
          (f₁ ▷ ((H ⊗ H) ⊗ H) ≫ (H ⊗ (H ⊗ H)) ◁ g₁) ≫
          (α_ H H H).inv ▷ ((H ⊗ H) ⊗ H) ≫
          (α_ (H ⊗ H) H ((H ⊗ H) ⊗ H)).hom ≫
          (H ⊗ H) ◁ (H ◁ (α_ H H H).hom) ≫
          (H ⊗ H) ◁ (α_ H H (H ⊗ H)).inv ≫
          h₃ ≫
          (H ⊗ H) ◁ (α_ H H (H ⊗ H)).hom ≫
          (α_ (H ⊗ H) H (H ⊗ (H ⊗ H))).inv ≫
          (α_ H H H).hom ▷ (H ⊗ (H ⊗ H)) := by
    simp only [tensorμ, tensorHom_def, braiding_tensor_left_hom, f₁, g₁, h₃]
    monoidal
  rw [hLHS, hRHS, hex]

end Helpers

/-! ### Subadjacent bialgebra and left module (co)algebra -/

section SubadjacentBialgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

namespace PostHopf

/-- Left-unit law `η_H ▷ H ≫ \widehat{\mu}_H = (λ_H).hom` for `muHat`. -/
@[reassoc]
theorem one_muHat (H : PostHopf C) :
    H.hopf.one ▷ H.X ≫ H.muHat = (λ_ H.X).hom := by
  let _ : HopfObj H.X := H.hopf
  rw [H.muHat_def, ← comp_whiskerRight_assoc, Bimon.one_comul, comp_whiskerRight_assoc]
  have hassoc :
      (η[H.X] ⊗ₘ η[H.X]) ▷ H.X ≫ (α_ H.X H.X H.X).hom =
        (α_ (𝟙_ C) (𝟙_ C) H.X).hom ≫ (η[H.X] ⊗ₘ (η[H.X] ▷ H.X)) := by
    rw [← tensorHom_id, associator_naturality η[H.X] η[H.X] (𝟙 H.X), tensorHom_id]
  slice_lhs 2 3 => rw [hassoc]
  rw [Category.assoc, Category.assoc]
  slice_lhs 3 4 =>
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, H.one_postMul]
  have h1 :
      (η[H.X] ⊗ₘ (λ_ H.X).hom) ≫ μ[H.X] =
        (𝟙_ C) ◁ (λ_ H.X).hom ≫ (λ_ H.X).hom := by
    rw [tensorHom_def'_assoc, MonObj.one_mul]
  rw [h1]
  monoidal

/-- Right-unit law `H ◁ η_H ≫ \widehat{\mu}_H = (ρ_H).hom` for `muHat`. -/
@[reassoc]
theorem muHat_one (H : PostHopf C) :
    H.X ◁ H.hopf.one ≫ H.muHat = (ρ_ H.X).hom := by
  let _ : HopfObj H.X := H.hopf
  rw [H.muHat_def, whisker_exchange_assoc]
  slice_lhs 2 3 => rw [associator_naturality_right]
  rw [Category.assoc]
  slice_lhs 3 4 => rw [← MonoidalCategory.whiskerLeft_comp, H.postMul_one]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hcoh :
      Δ[H.X] ▷ (𝟙_ C) ≫ (α_ H.X H.X (𝟙_ C)).hom ≫ H.X ◁ (ρ_ H.X).hom =
        (ρ_ H.X).hom ≫ Δ[H.X] := by
    rw [← rightUnitor_naturality Δ[H.X]]
    congr 1
    monoidal
  slice_lhs 1 3 => rw [hcoh]
  simp only [Category.assoc]
  rw [ComonObj.comul_counit_assoc, Iso.hom_inv_id_assoc, MonObj.mul_one]

/-- Counit compatibility `\widehat{\mu}_H ≫ ε_H = (ε_H ⊗ₘ ε_H) ≫ (λ_{𝟙_ C}).hom`. -/
@[reassoc]
theorem muHat_counit (H : PostHopf C) :
    H.muHat ≫ H.hopf.counit = (H.hopf.counit ⊗ₘ H.hopf.counit) ≫ (λ_ (𝟙_ C)).hom := by
  let _ : HopfObj H.X := H.hopf
  rw [H.muHat_def, Category.assoc, Category.assoc, Category.assoc, Bimon.mul_counit]
  slice_lhs 3 4 =>
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, H.postMul_counit]
  rw [tensorHom_def, Category.assoc]
  slice_lhs 2 3 => rw [← associator_naturality_left]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ComonObj.counit_comul]
  have hcoh :
      (λ_ H.X).inv ▷ H.X ≫ (α_ (𝟙_ C) H.X H.X).hom ≫
          (𝟙_ C) ◁ ((ε[H.X] ⊗ₘ ε[H.X]) ≫ (λ_ (𝟙_ C)).hom) ≫ (λ_ (𝟙_ C)).hom =
        (ε[H.X] ⊗ₘ ε[H.X]) ≫ (λ_ (𝟙_ C)).hom := by
    have h1 :
        (λ_ H.X).inv ▷ H.X ≫ (α_ (𝟙_ C) H.X H.X).hom = (λ_ (H.X ⊗ H.X)).inv := by
      monoidal
    rw [reassoc_of% h1, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  exact hcoh

/-- Comultiplication compatibility `\widehat{\mu}_H ≫ δ_H =
(δ_H ⊗ₘ δ_H) ≫ tensorμ H H H H ≫ (\widehat{\mu}_H ⊗ₘ \widehat{\mu}_H)` when `H` is
cocommutative. -/
@[reassoc]
theorem muHat_comul (H : PostHopf C) (hcoc : H.isCocommutative) :
    H.muHat ≫ H.hopf.comul =
      (H.hopf.comul ⊗ₘ H.hopf.comul) ≫ tensorμ H.X H.X H.X H.X ≫ (H.muHat ⊗ₘ H.muHat) := by
  let _ : HopfObj H.X := H.hopf
  let _ : IsCommComonObj H.X := H.isCocommutative_iff.mp hcoc
  nth_rw 1 [H.muHat_def]
  simp only [Category.assoc]
  rw [BimonObj.mul_comul]
  slice_lhs 3 4 =>
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, H.postMul_comul]
  have hLHS :
      Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
          (Δ[H.X] ⊗ₘ ((Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫
            (H.postMul ⊗ₘ H.postMul))) ≫
          tensorμ H.X H.X H.X H.X ≫ (μ[H.X] ⊗ₘ μ[H.X]) =
        ((Δ[H.X] ≫ (Δ[H.X] ⊗ₘ Δ[H.X])) ⊗ₘ Δ[H.X]) ≫
          (α_ (H.X ⊗ H.X) (H.X ⊗ H.X) (H.X ⊗ H.X)).hom ≫
          (𝟙 (H.X ⊗ H.X) ⊗ₘ tensorμ H.X H.X H.X H.X) ≫
          tensorμ H.X H.X (H.X ⊗ H.X) (H.X ⊗ H.X) ≫
          (H.X ◁ H.postMul ≫ μ[H.X] ⊗ₘ H.X ◁ H.postMul ≫ μ[H.X]) := by
    have hnat :
        ((𝟙 H.X ⊗ₘ 𝟙 H.X) ⊗ₘ (H.postMul ⊗ₘ H.postMul)) ≫ tensorμ H.X H.X H.X H.X =
          tensorμ H.X H.X (H.X ⊗ H.X) (H.X ⊗ H.X) ≫ (H.X ◁ H.postMul ⊗ₘ H.X ◁ H.postMul) := by
      simpa only [id_tensorHom] using tensorμ_natural (𝟙 H.X) (𝟙 H.X) H.postMul H.postMul
    have hsplit :
        (Δ[H.X] ⊗ₘ ((Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫
            (H.postMul ⊗ₘ H.postMul))) =
          (Δ[H.X] ⊗ₘ (Δ[H.X] ⊗ₘ Δ[H.X])) ≫ (𝟙 (H.X ⊗ H.X) ⊗ₘ tensorμ H.X H.X H.X H.X) ≫
            ((𝟙 H.X ⊗ₘ 𝟙 H.X) ⊗ₘ (H.postMul ⊗ₘ H.postMul)) := by
      simp only [tensorHom_comp_tensorHom, Category.comp_id, tensorHom_id, id_whiskerRight]
    rw [hsplit]
    simp only [Category.assoc]
    slice_lhs 5 6 => rw [hnat]
    slice_lhs 6 7 => rw [tensorHom_comp_tensorHom]
    have hpre :
        Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ (Δ[H.X] ⊗ₘ (Δ[H.X] ⊗ₘ Δ[H.X])) =
          ((Δ[H.X] ≫ (Δ[H.X] ⊗ₘ Δ[H.X])) ⊗ₘ Δ[H.X]) ≫
            (α_ (H.X ⊗ H.X) (H.X ⊗ H.X) (H.X ⊗ H.X)).hom := by
      rw [tensorHom_def Δ[H.X] (Δ[H.X] ⊗ₘ Δ[H.X]), tensorHom_def Δ[H.X] Δ[H.X]]
      calc
        Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ Δ[H.X] ▷ (H.X ⊗ H.X) ≫
            (H.X ⊗ H.X) ◁ (Δ[H.X] ▷ H.X ≫ (H.X ⊗ H.X) ◁ Δ[H.X])
          = (Δ[H.X] ≫ Δ[H.X] ▷ H.X) ▷ H.X ≫ (α_ (H.X ⊗ H.X) H.X H.X).hom ≫
              (H.X ⊗ H.X) ◁ (Δ[H.X] ▷ H.X) ≫ (H.X ⊗ H.X) ◁ ((H.X ⊗ H.X) ◁ Δ[H.X]) := by
            rw [← associator_naturality_left_assoc, comp_whiskerRight_assoc,
              MonoidalCategory.whiskerLeft_comp]
        _ = (Δ[H.X] ≫ Δ[H.X] ▷ H.X ≫ (H.X ⊗ H.X) ◁ Δ[H.X]) ▷ H.X ≫
              (α_ (H.X ⊗ H.X) (H.X ⊗ H.X) H.X).hom ≫
              (H.X ⊗ H.X) ◁ ((H.X ⊗ H.X) ◁ Δ[H.X]) := by
            simp only [comp_whiskerRight, Category.assoc]
            congr 1
            rw [← associator_naturality_middle_assoc]
        _ = ((Δ[H.X] ≫ Δ[H.X] ▷ H.X ≫ (H.X ⊗ H.X) ◁ Δ[H.X]) ▷ H.X ≫
              ((H.X ⊗ H.X) ⊗ (H.X ⊗ H.X)) ◁ Δ[H.X]) ≫
              (α_ (H.X ⊗ H.X) (H.X ⊗ H.X) (H.X ⊗ H.X)).hom := by
            rw [Category.assoc, associator_naturality_right]
        _ = _ := by
            rw [← tensorHom_def Δ[H.X] Δ[H.X],
              ← tensorHom_def (Δ[H.X] ≫ (Δ[H.X] ⊗ₘ Δ[H.X])) Δ[H.X]]
    slice_lhs 1 3 => rw [hpre]
    simp only [Category.assoc]
  have hRHS :
      (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫ (H.muHat ⊗ₘ H.muHat) =
        ((Δ[H.X] ≫ (Δ[H.X] ⊗ₘ Δ[H.X])) ⊗ₘ Δ[H.X]) ≫
          (tensorμ H.X H.X H.X H.X ⊗ₘ 𝟙 (H.X ⊗ H.X)) ≫
          tensorμ (H.X ⊗ H.X) (H.X ⊗ H.X) H.X H.X ≫
          ((α_ H.X H.X H.X).hom ⊗ₘ (α_ H.X H.X H.X).hom) ≫
          (H.X ◁ H.postMul ≫ μ[H.X] ⊗ₘ H.X ◁ H.postMul ≫ μ[H.X]) := by
    rw [H.muHat_def]
    have hm2 :
        (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.postMul ≫ μ[H.X]) ⊗ₘ
            (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.postMul ≫ μ[H.X]) =
          (Δ[H.X] ▷ H.X ⊗ₘ Δ[H.X] ▷ H.X) ≫ ((α_ H.X H.X H.X).hom ⊗ₘ (α_ H.X H.X H.X).hom) ≫
            (H.X ◁ H.postMul ≫ μ[H.X] ⊗ₘ H.X ◁ H.postMul ≫ μ[H.X]) := by
      simp only [tensorHom_comp_tensorHom]
    have hnatμ :
        tensorμ H.X H.X H.X H.X ≫ (Δ[H.X] ▷ H.X ⊗ₘ Δ[H.X] ▷ H.X) =
          (Δ[H.X] ⊗ₘ Δ[H.X]) ▷ (H.X ⊗ H.X) ≫
            tensorμ (H.X ⊗ H.X) (H.X ⊗ H.X) H.X H.X :=
      (tensorμ_natural_left Δ[H.X] Δ[H.X] H.X H.X).symm
    have hsplit2 :
        ((Δ[H.X] ≫ (Δ[H.X] ⊗ₘ Δ[H.X])) ⊗ₘ Δ[H.X]) =
          ((Δ[H.X] ≫ (Δ[H.X] ⊗ₘ Δ[H.X])) ⊗ₘ Δ[H.X]) ≫
            (tensorμ H.X H.X H.X H.X ⊗ₘ 𝟙 (H.X ⊗ H.X)) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id, Category.assoc,
        comul_tensor_comul_comp_tensorμ H.X]
    rw [hm2]
    slice_lhs 2 3 => rw [hnatμ]
    rw [← tensorHom_id]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, Category.comp_id]
    nth_rw 1 [hsplit2]
    rw [Category.assoc]
  simp only [Category.assoc] at hLHS hRHS ⊢
  rw [hLHS, hRHS]
  congr 1
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  exact braid_four_two H.X

/-- Associativity `\widehat{\mu}_H ▷ H ≫ \widehat{\mu}_H =
(α_H).hom ≫ H ◁ \widehat{\mu}_H ≫ \widehat{\mu}_H` when `H` is cocommutative. -/
@[reassoc]
theorem muHat_assoc (H : PostHopf C) (hcoc : H.isCocommutative) :
    H.muHat ▷ H.X ≫ H.muHat = (α_ H.X H.X H.X).hom ≫ H.X ◁ H.muHat ≫ H.muHat := by
  let _ : HopfObj H.X := H.hopf
  let X := H.X
  let m3 : X ⊗ (X ⊗ X) ⟶ X := X ◁ H.postMul ≫ H.postMul
  have hm3 : H.muHat ▷ X ≫ H.postMul = (α_ X X X).hom ≫ m3 := by
    dsimp only [m3]
    rw [H.muHat_def, H.postMul_assoc, ← H.muHat_def, Iso.hom_inv_id_assoc]
  have hLHS :
      H.muHat ▷ X ≫ H.muHat =
        ((Δ[X] ⊗ₘ Δ[X]) ▷ X) ≫ (tensorμ X X X X ▷ X) ≫ (α_ (X ⊗ X) (X ⊗ X) X).hom ≫
          (Δ[X] ▷ X) ▷ ((X ⊗ X) ⊗ X) ≫ (α_ X X X).hom ▷ ((X ⊗ X) ⊗ X) ≫
          (X ⊗ (X ⊗ X)) ◁ (α_ X X X).hom ≫ (X ◁ H.postMul ⊗ₘ m3) ≫ μ[X] ▷ X ≫ μ[X] := by
    nth_rw 2 [H.muHat_def]
    rw [← comp_whiskerRight_assoc, H.muHat_comul hcoc, comp_whiskerRight_assoc,
      comp_whiskerRight_assoc]
    have hassoc :
        (H.muHat ⊗ₘ H.muHat) ▷ X ≫ (α_ X X X).hom ≫ X ◁ H.postMul ≫ μ[X] =
          (α_ (X ⊗ X) (X ⊗ X) X).hom ≫ H.muHat ▷ ((X ⊗ X) ⊗ X) ≫
            X ◁ ((α_ X X X).hom ≫ m3) ≫ μ[X] := by
      rw [← tensorHom_id, associator_naturality_assoc H.muHat H.muHat (𝟙 X), tensorHom_id]
      congr 1
      rw [tensorHom_def_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hm3]
    rw [hassoc]
    nth_rw 1 [H.muHat_def]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 7 8 => rw [← whisker_exchange]
    slice_lhs 8 9 => rw [← whisker_exchange]
    slice_lhs 6 7 => rw [← whisker_exchange]
    slice_lhs 7 8 => rw [← tensorHom_def]
    simp only [Category.assoc]
    dsimp only [X]
  have hRHS :
      (α_ X X X).hom ≫ X ◁ H.muHat ≫ H.muHat =
        (α_ X X X).hom ≫ Δ[X] ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫
          X ◁ (X ◁ (Δ[X] ▷ X)) ≫ X ◁ (X ◁ (α_ X X X).hom) ≫
          X ◁ (Δ[X] ▷ (X ⊗ (X ⊗ X))) ≫ X ◁ tensorμ X X X (X ⊗ X) ≫
          X ◁ (H.postMul ⊗ₘ m3) ≫ X ◁ μ[X] ≫ μ[X] := by
    nth_rw 2 [H.muHat_def]
    rw [whisker_exchange_assoc]
    slice_lhs 3 4 => rw [associator_naturality_right]
    rw [Category.assoc, Category.assoc]
    slice_lhs 4 5 => rw [← MonoidalCategory.whiskerLeft_comp]
    nth_rw 1 [H.muHat_def]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 7 8 => rw [← MonoidalCategory.whiskerLeft_comp, H.postMul_mul]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 6 7 => rw [← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hnat :
        (X ⊗ X) ◁ (X ◁ H.postMul) ≫ tensorμ X X X X =
          tensorμ X X X (X ⊗ X) ≫ (𝟙 (X ⊗ X) ⊗ₘ X ◁ H.postMul) := by
      simpa only [id_tensorHom, whiskerLeft_id] using
        tensorμ_natural_right X X (𝟙 X) H.postMul
    slice_lhs 7 8 => rw [← MonoidalCategory.whiskerLeft_comp, hnat]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 8 9 =>
      rw [← MonoidalCategory.whiskerLeft_comp, tensorHom_comp_tensorHom, Category.id_comp]
    simp only [Category.assoc]
    dsimp only [X, m3]
  have hmul :
      (X ◁ H.postMul ⊗ₘ m3) ≫ μ[X] ▷ X ≫ μ[X] =
        (α_ X (X ⊗ X) (X ⊗ (X ⊗ X))).hom ≫
          X ◁ (H.postMul ⊗ₘ m3) ≫ X ◁ μ[X] ≫ μ[X] := by
    have ha :
        (X ◁ H.postMul ⊗ₘ m3) ≫ (α_ X X X).hom =
          (α_ X (X ⊗ X) (X ⊗ (X ⊗ X))).hom ≫ X ◁ (H.postMul ⊗ₘ m3) := by
      rw [← id_tensorHom, associator_naturality (𝟙 X) H.postMul m3, id_tensorHom]
    rw [MonObj.mul_assoc, reassoc_of% ha, ← MonoidalCategory.whiskerLeft_comp_assoc]
  have hcomul :
      ((Δ[X] ⊗ₘ Δ[X]) ▷ X) ≫ (tensorμ X X X X ▷ X) ≫ (α_ (X ⊗ X) (X ⊗ X) X).hom ≫
          (Δ[X] ▷ X) ▷ ((X ⊗ X) ⊗ X) ≫ (α_ X X X).hom ▷ ((X ⊗ X) ⊗ X) ≫
          (X ⊗ (X ⊗ X)) ◁ (α_ X X X).hom ≫ (α_ X (X ⊗ X) (X ⊗ (X ⊗ X))).hom =
        (α_ X X X).hom ≫ Δ[X] ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫
          X ◁ (X ◁ (Δ[X] ▷ X)) ≫ X ◁ (X ◁ (α_ X X X).hom) ≫
          X ◁ (Δ[X] ▷ (X ⊗ (X ⊗ X))) ≫ X ◁ tensorμ X X X (X ⊗ X) := by
    have hL :
        ((Δ[X] ⊗ₘ Δ[X]) ▷ X) ≫ (tensorμ X X X X ▷ X) ≫ (α_ (X ⊗ X) (X ⊗ X) X).hom ≫
            (Δ[X] ▷ X) ▷ ((X ⊗ X) ⊗ X) =
          (((Δ[X] ≫ X ◁ Δ[X]) ⊗ₘ Δ[X]) ▷ X) ≫
            (((α_ X X X).inv ▷ (X ⊗ X)) ▷ X) ≫ (tensorμ (X ⊗ X) X X X ▷ X) ≫
            (α_ ((X ⊗ X) ⊗ X) (X ⊗ X) X).hom := by
      slice_lhs 3 4 => rw [← associator_naturality_left]
      slice_lhs 2 3 => rw [← comp_whiskerRight]
      have hnatμ :
          tensorμ X X X X ≫ (Δ[X] ▷ X) ▷ (X ⊗ X) =
            ((Δ[X] ▷ X) ▷ (X ⊗ X)) ≫ tensorμ (X ⊗ X) X X X := by
        simpa only [tensorHom_id, id_tensorHom, id_whiskerRight] using
          (tensorμ_natural Δ[X] (𝟙 X) (𝟙 X) (𝟙 X)).symm
      have h3 :
          (Δ[X] ⊗ₘ Δ[X]) ≫ (Δ[X] ▷ X) ▷ (X ⊗ X) =
            ((Δ[X] ≫ X ◁ Δ[X]) ⊗ₘ Δ[X]) ≫ (α_ X X X).inv ▷ (X ⊗ X) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
          ComonObj.comul_assoc_flip]
        rw [← tensorHom_id (α_ X X X).inv (X ⊗ X), tensorHom_comp_tensorHom, Category.comp_id,
          Category.assoc]
      rw [hnatμ, comp_whiskerRight_assoc, ← Category.assoc, ← comp_whiskerRight, h3,
        comp_whiskerRight_assoc]
    have hR :
        (α_ X X X).hom ≫ Δ[X] ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫
            X ◁ (X ◁ (Δ[X] ▷ X)) ≫ X ◁ (X ◁ (α_ X X X).hom) ≫
            X ◁ (Δ[X] ▷ (X ⊗ (X ⊗ X))) =
          (((Δ[X] ≫ X ◁ Δ[X]) ⊗ₘ Δ[X]) ▷ X) ≫
            (α_ (X ⊗ (X ⊗ X)) (X ⊗ X) X).hom ≫
            (X ⊗ (X ⊗ X)) ◁ (α_ X X X).hom ≫
            (α_ X (X ⊗ X) (X ⊗ (X ⊗ X))).hom := by
      let h23 : X ⊗ X ⟶ X ⊗ (X ⊗ X) := Δ[X] ▷ X ≫ (α_ X X X).hom
      slice_lhs 4 5 => rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
      change (α_ X X X).hom ≫ Δ[X] ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ (X ◁ h23) ≫
          X ◁ (Δ[X] ▷ (X ⊗ (X ⊗ X))) = _
      slice_lhs 3 4 => rw [← associator_naturality_right]
      slice_lhs 2 3 => rw [← whisker_exchange]
      slice_lhs 1 2 =>
        dsimp only [h23]
        rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← associator_naturality_middle]
      simp only [Category.assoc]
      slice_lhs 3 4 => rw [whisker_exchange]
      slice_lhs 2 3 => rw [← associator_naturality_left]
      slice_lhs 5 6 => rw [← associator_naturality_middle]
      slice_lhs 4 5 => rw [whisker_exchange]
      slice_lhs 3 4 => rw [← associator_naturality_left]
      slice_lhs 1 2 => rw [← comp_whiskerRight, ← tensorHom_def']
      simp only [Category.assoc]
      have h12 : (Δ[X] ⊗ₘ Δ[X]) ≫ (X ◁ Δ[X]) ▷ (X ⊗ X) = (Δ[X] ≫ X ◁ Δ[X]) ⊗ₘ Δ[X] := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      rw [← comp_whiskerRight_assoc, h12]
    slice_lhs 1 4 => rw [hL]
    slice_rhs 1 6 => rw [hR]
    simp only [Category.assoc]
    congr 1
    simp only [tensorμ]
    monoidal
  calc
    H.muHat ▷ X ≫ H.muHat
      = ((Δ[X] ⊗ₘ Δ[X]) ▷ X) ≫ (tensorμ X X X X ▷ X) ≫ (α_ (X ⊗ X) (X ⊗ X) X).hom ≫
          (Δ[X] ▷ X) ▷ ((X ⊗ X) ⊗ X) ≫ (α_ X X X).hom ▷ ((X ⊗ X) ⊗ X) ≫
          (X ⊗ (X ⊗ X)) ◁ (α_ X X X).hom ≫
          ((X ◁ H.postMul ⊗ₘ m3) ≫ μ[X] ▷ X ≫ μ[X]) := by
        rw [hLHS]
    _ = (((Δ[X] ⊗ₘ Δ[X]) ▷ X) ≫ (tensorμ X X X X ▷ X) ≫ (α_ (X ⊗ X) (X ⊗ X) X).hom ≫
          (Δ[X] ▷ X) ▷ ((X ⊗ X) ⊗ X) ≫ (α_ X X X).hom ▷ ((X ⊗ X) ⊗ X) ≫
          (X ⊗ (X ⊗ X)) ◁ (α_ X X X).hom ≫ (α_ X (X ⊗ X) (X ⊗ (X ⊗ X))).hom) ≫
          X ◁ (H.postMul ⊗ₘ m3) ≫ X ◁ μ[X] ≫ μ[X] := by
        rw [hmul]
        simp only [Category.assoc]
    _ = ((α_ X X X).hom ≫ Δ[X] ▷ (X ⊗ X) ≫ (α_ X X (X ⊗ X)).hom ≫
          X ◁ (X ◁ (Δ[X] ▷ X)) ≫ X ◁ (X ◁ (α_ X X X).hom) ≫
          X ◁ (Δ[X] ▷ (X ⊗ (X ⊗ X))) ≫ X ◁ tensorμ X X X (X ⊗ X)) ≫
          X ◁ (H.postMul ⊗ₘ m3) ≫ X ◁ μ[X] ≫ μ[X] := by
        rw [hcomul]
    _ = (α_ X X X).hom ≫ X ◁ H.muHat ≫ H.muHat := by
        rw [hRHS]
        simp only [Category.assoc]

/-- Theorem: for any cocommutative post-Hopf algebra `H`,
`(H.X, η_H, \widehat{\mu}_H, ε_H, δ_H)` is a bialgebra (`BimonObj H.X`) sharing the underlying
coalgebra `H.hopf.toComonObj`. -/
@[expose, instance_reducible]
def subadjacentBimonObj (H : PostHopf C) (hcoc : H.isCocommutative) : BimonObj H.X :=
  let m : MonObj H.X :=
    { one := H.hopf.one
      mul := H.muHat
      one_mul := H.one_muHat
      mul_one := H.muHat_one
      mul_assoc := H.muHat_assoc hcoc }
  { toMonObj := m
    toComonObj := H.hopf.toComonObj
    mul_comul := by
      let _ : MonObj H.X := m
      let _ : ComonObj H.X := H.hopf.toComonObj
      change H.muHat ≫ H.hopf.comul =
        (H.hopf.comul ⊗ₘ H.hopf.comul) ≫ tensorμ H.X H.X H.X H.X ≫ (H.muHat ⊗ₘ H.muHat)
      exact H.muHat_comul hcoc
    one_comul := H.hopf.one_comul
    mul_counit := by
      let _ : MonObj H.X := m
      let _ : ComonObj H.X := H.hopf.toComonObj
      change H.muHat ≫ ε[H.X] = ε[H.X ⊗ H.X]
      rw [Comon.tensorObj_counit H.X H.X]
      exact H.muHat_counit
    one_counit := H.hopf.one_counit }

/-- Unit of `H.subadjacentBimonObj hcoc` equals `H.hopf.one`. -/
@[simp]
lemma subadjacentBimonObj_one (H : PostHopf C) (hcoc : H.isCocommutative) :
    (H.subadjacentBimonObj hcoc).one = H.hopf.one := rfl

/-- Multiplication of `H.subadjacentBimonObj hcoc` equals `H.muHat`. -/
@[simp]
lemma subadjacentBimonObj_mul (H : PostHopf C) (hcoc : H.isCocommutative) :
    (H.subadjacentBimonObj hcoc).mul = H.muHat := rfl

/-- Counit of `H.subadjacentBimonObj hcoc` equals `H.hopf.counit`. -/
@[simp]
lemma subadjacentBimonObj_counit (H : PostHopf C) (hcoc : H.isCocommutative) :
    (H.subadjacentBimonObj hcoc).counit = H.hopf.counit := rfl

/-- Comultiplication of `H.subadjacentBimonObj hcoc` equals `H.hopf.comul`. -/
@[simp]
lemma subadjacentBimonObj_comul (H : PostHopf C) (hcoc : H.isCocommutative) :
    (H.subadjacentBimonObj hcoc).comul = H.hopf.comul := rfl

/-- Underlying comonoid of `H.subadjacentBimonObj hcoc` agrees with `H.hopf.toComonObj`. -/
lemma subadjacentBimonObj_toComonObj (H : PostHopf C) (hcoc : H.isCocommutative) :
    (H.subadjacentBimonObj hcoc).toComonObj = H.hopf.toComonObj := rfl

/-- Left `\widehat{H}`-module structure on `H.X` induced by `H.postMul` (Corollary after
`\label{Th bialg subadj}`). -/
@[expose, instance_reducible]
def subadjacentModObj (H : PostHopf C) (hcoc : H.isCocommutative) :
    let _ : MonObj H.X := (H.subadjacentBimonObj hcoc).toMonObj
    ModObj H.X H.X :=
  let _ : MonObj H.X := (H.subadjacentBimonObj hcoc).toMonObj
  { smul := H.postMul
    one_smul := H.one_postMul
    mul_smul := by
      change H.muHat ▷ H.X ≫ H.postMul = (α_ H.X H.X H.X).hom ≫ H.X ◁ H.postMul ≫ H.postMul
      rw [H.postMul_assoc, ← H.muHat_def, Iso.hom_inv_id_assoc] }

/-- Action morphism of `H.subadjacentModObj hcoc` equals `H.postMul`. -/
@[simp]
lemma subadjacentModObj_smul (H : PostHopf C) (hcoc : H.isCocommutative) :
    (H.subadjacentModObj hcoc).smul = H.postMul := rfl

/-- Bialgebra-level left module unit compatibility `\eta_H` is a left `\widehat{H}`-module
morphism (`\eqref{oldeq3}`). -/
@[reassoc]
theorem subadjacentModObj_smul_one (H : PostHopf C) :
    H.X ◁ H.hopf.one ≫ H.postMul = (ρ_ H.X).hom ≫ H.hopf.counit ≫ H.hopf.one :=
  H.postMul_one

/-- Bialgebra-level left module multiplication compatibility `\mu_H` is a left
`\widehat{H}`-module morphism (`(iii)` of Definition `\ref{PHopf algebra}`). -/
@[reassoc]
theorem subadjacentModObj_smul_mul (H : PostHopf C) (hcoc : H.isCocommutative) :
    H.X ◁ H.hopf.mul ≫ H.postMul =
      (H.subadjacentBimonObj hcoc).comul ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
        (H.postMul ⊗ₘ H.postMul) ≫ H.hopf.mul :=
  H.postMul_mul

/-- Bialgebra-level left module counit compatibility (`(i.2)` of Definition
`\ref{PHopf algebra}`). -/
@[reassoc]
theorem subadjacentModObj_smul_counit (H : PostHopf C) :
    H.postMul ≫ H.hopf.counit = (H.hopf.counit ⊗ₘ H.hopf.counit) ≫ (λ_ (𝟙_ C)).hom :=
  H.postMul_counit

/-- Bialgebra-level left module comultiplication compatibility (`(i.1)` of Definition
`\ref{PHopf algebra}`). -/
@[reassoc]
theorem subadjacentModObj_smul_comul (H : PostHopf C) :
    H.postMul ≫ H.hopf.comul =
      (H.hopf.comul ⊗ₘ H.hopf.comul) ≫ tensorμ H.X H.X H.X H.X ≫ (H.postMul ⊗ₘ H.postMul) :=
  H.postMul_comul

/-- Bialgebra-level left `\widehat{H}`-module coalgebra property: `H.postMul` is a comonoid
morphism over `(H.subadjacentBimonObj hcoc).toComonObj ⊗ H.hopf.toComonObj`. -/
theorem isComonHom_subadjacentModObj_smul (H : PostHopf C) (hcoc : H.isCocommutative) :
    let _ : ComonObj H.X := (H.subadjacentBimonObj hcoc).toComonObj
    @IsComonHom C _ _ (H.X ⊗ H.X) H.X _ H.hopf.toComonObj H.postMul := by
  let _ : ComonObj H.X := (H.subadjacentBimonObj hcoc).toComonObj
  refine
    { hom_counit := by
        rw [Comon.tensorObj_counit H.X H.X]
        exact H.postMul_counit
      hom_comul := by
        rw [Comon.tensorObj_comul H.X H.X, Category.assoc]
        exact H.postMul_comul }

end PostHopf

end SubadjacentBialgebra

/-! ### Properties of `\widehat{λ}_H`, `\widetilde{α}_H`, and `\widetilde{β}_H` -/

section LambdaHatProperties

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

namespace PostHopf

private lemma betaTildeFor_eq_evalContract (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    H.betaTildeFor D = evalContract D (H.betaFor D) := by
  rw [H.betaTildeFor_def, evalContract_def]

/-- Remark: when `H` is cocommutative, `H.lambdaHatFor D` simplifies
to `δ_H ≫ λ_H ▷ H ≫ H.betaTildeFor D`. -/
theorem lambdaHatFor_eq_comul_antipode_betaTildeFor (H : PostHopf C) (hcoc : H.isCocommutative)
    (D : C) [ExactPairing D H.X] :
    H.lambdaHatFor D = H.hopf.comul ≫ H.hopf.antipode ▷ H.X ≫ H.betaTildeFor D := by
  let _ : HopfObj H.X := H.hopf
  let _ : IsCommComonObj H.X := H.isCocommutative_iff.mp hcoc
  rw [H.lambdaHatFor_eq_comul_braiding_betaTildeFor D]
  slice_lhs 2 3 => rw [braiding_naturality_right]
  rw [← Category.assoc, IsCommComonObj.comul_comm_assoc, Category.assoc]

/-- Remark: explicit pairing form
`\widehat{λ}_H = (b_H(K) ⊗ H) ∘ (λ_H ⊗ β_H) ∘ δ_H` for cocommutative `H`. -/
theorem lambdaHatFor_eq_of_isCocommutative (H : PostHopf C) (hcoc : H.isCocommutative)
    (D : C) [ExactPairing D H.X] :
    H.lambdaHatFor D =
      H.hopf.comul ≫ (H.hopf.antipode ⊗ₘ H.betaFor D) ≫ (α_ H.X D H.X).inv ≫
        ε_ D H.X ▷ H.X ≫ (λ_ H.X).hom := by
  rw [H.lambdaHatFor_eq_comul_antipode_betaTildeFor hcoc D, H.betaTildeFor_def,
    ← tensorHom_def_assoc]

/-- Canonical form of `\eqref{lambdatr cocom}` for `H.lambdaHat`:
`\widehat{λ}_H = \widetilde{β}_H ∘ (λ_H ⊗ H) ∘ δ_H`. -/
@[reassoc]
theorem lambdaHat_eq_of_isCocommutative (H : PostHopf C) (hcoc : H.isCocommutative) :
    H.lambdaHat = H.hopf.comul ≫ H.hopf.antipode ▷ H.X ≫ H.betaTilde := by
  let _ : HasLeftDual H.X := H.isFinite.hasLeftDual
  rw [H.lambdaHat_def, H.betaTilde_def]
  exact H.lambdaHatFor_eq_comul_antipode_betaTildeFor hcoc (ᘁH.X)

/-- Lemma (`\label{relation lambdaH y lambdaHhat}`, `\eqref{prop lambdatr 1}`):
for cocommutative `H`, `m_H ∘ (H ⊗ \widehat{λ}_H) ∘ δ_H = λ_H`. -/
@[reassoc]
theorem comul_whiskerLeft_lambdaHat_postMul (H : PostHopf C) (hcoc : H.isCocommutative) :
    H.hopf.comul ≫ H.X ◁ H.lambdaHat ≫ H.postMul = H.hopf.antipode := by
  let _ : HopfObj H.X := H.hopf
  let _ : IsCommComonObj H.X := H.isCocommutative_iff.mp hcoc
  let _ : HasLeftDual H.X := H.isFinite.hasLeftDual
  let D : C := ᘁH.X
  rw [H.lambdaHat_eq_of_isCocommutative hcoc, H.betaTilde_eq_betaTildeFor D,
    H.betaTildeFor_eq_evalContract D, ← H.braiding_hom_comp_alphaTilde_postMul D,
    alphaTilde_def]
  have h1 :
      H.X ◁ (Δ[H.X] ≫ 𝒮[H.X] ▷ H.X ≫ evalContract D (H.betaFor D)) ≫ (β_ H.X H.X).hom =
        (β_ H.X H.X).hom ≫ (Δ[H.X] ≫ 𝒮[H.X] ▷ H.X ≫ evalContract D (H.betaFor D)) ▷ H.X :=
    braiding_naturality_right H.X _
  rw [reassoc_of% h1, IsCommComonObj.comul_comm_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  slice_lhs 1 2 => rw [ComonObj.comul_assoc_flip]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← associator_inv_naturality_left]
  slice_lhs 2 3 => rw [whisker_exchange]
  slice_lhs 4 6 => rw [evalContract_comp_evalContract]
  rw [whiskerLeft_comp_endAct, H.betaFor_mul_alpha D]
  have hend : endAct D (ε[H.X] ≫ η_ D H.X) = H.X ◁ ε[H.X] ≫ (ρ_ H.X).hom := by
    rw [endAct_def, MonoidalCategory.whiskerLeft_comp_assoc,
      ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hend]
  slice_lhs 2 3 => rw [← whisker_exchange]
  simp only [Category.assoc]
  rw [ComonObj.comul_counit_assoc, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Lemma (`\label{relation lambdaH y lambdaHhat}`, `\eqref{convolution1}`):
for cocommutative `H`, `id_H \hat{\ast} \widehat{λ}_H = ε_H ≫ η_H`. -/
@[reassoc]
theorem comul_whiskerLeft_lambdaHat_muHat (H : PostHopf C) (hcoc : H.isCocommutative) :
    H.hopf.comul ≫ H.X ◁ H.lambdaHat ≫ H.muHat = H.hopf.counit ≫ H.hopf.one := by
  let _ : HopfObj H.X := H.hopf
  rw [H.muHat_def, whisker_exchange_assoc]
  slice_lhs 3 4 => rw [associator_naturality_right]
  simp only [Category.assoc]
  rw [← ComonObj.comul_assoc_assoc]
  slice_lhs 2 4 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      H.comul_whiskerLeft_lambdaHat_postMul hcoc]
  exact HopfObj.antipode_right H.X

/-- Counit compatibility of `\widetilde{α}_H` for any post-Hopf algebra `H`:
`ε_H ∘ \widetilde{α}_H = ε_H ⊗ ε_H` (used in Lemma L854). -/
@[reassoc]
theorem alphaTilde_counit (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    alphaTilde D H.postMul ≫ H.hopf.counit =
      (H.hopf.counit ⊗ₘ H.hopf.counit) ≫ (λ_ (𝟙_ C)).hom := by
  let _ : HopfObj H.X := H.hopf
  rw [H.alphaTilde_postMul D, Category.assoc, H.postMul_counit, ← Category.assoc,
    ← braiding_inv_naturality, Category.assoc, braiding_inv_tensorUnit_left]
  congr 1
  monoidal

/-- Braided post-Hopf coalgebra identity `\eqref{mHdeltaHc}` for cocommutative `H`:
`m_H ∘ c_{H, H}` is a comonoid morphism `H ⊗ H ⟶ H`. -/
@[reassoc]
theorem braiding_hom_comp_postMul_comul (H : PostHopf C) (hcoc : H.isCocommutative) :
    ((β_ H.X H.X).hom ≫ H.postMul) ≫ H.hopf.comul =
      (H.hopf.comul ⊗ₘ H.hopf.comul) ≫ tensorμ H.X H.X H.X H.X ≫
        (((β_ H.X H.X).hom ≫ H.postMul) ⊗ₘ ((β_ H.X H.X).hom ≫ H.postMul)) := by
  let _ : HopfObj H.X := H.hopf
  let _ : IsCommComonObj H.X := H.isCocommutative_iff.mp hcoc
  rw [Category.assoc, H.postMul_comul, ← Category.assoc, ← braiding_naturality]
  simp only [Category.assoc]
  congr 1
  rw [← tensorHom_comp_tensorHom]
  have hsq : tensorμ H.X H.X H.X H.X ≫ tensorμ H.X H.X H.X H.X =
      𝟙 ((H.X ⊗ H.X) ⊗ (H.X ⊗ H.X)) := by
    have hbb := braiding_comp_braiding_eq_id_of_isCommComonObj H.X
    simp only [tensorμ, Category.assoc, Iso.inv_hom_id_assoc]
    slice_lhs 4 5 => rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
    simp only [Category.id_comp]
    slice_lhs 3 4 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, hbb, id_whiskerRight,
        whiskerLeft_id]
    simp only [Category.id_comp]
    slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
    simp only [Category.id_comp, Iso.hom_inv_id]
  have hbr :
      (β_ (H.X ⊗ H.X) (H.X ⊗ H.X)).hom =
        tensorμ H.X H.X H.X H.X ≫ ((β_ H.X H.X).hom ⊗ₘ (β_ H.X H.X).hom) ≫
          tensorμ H.X H.X H.X H.X := by
    simp only [tensorμ, tensorHom_def, braiding_tensor_left_hom, braiding_tensor_right_hom]
    monoidal
  rw [hbr]
  simp only [Category.assoc, reassoc_of% hsq]

/-- Comultiplication compatibility for `\widetilde{α}_H` when `H` is cocommutative. -/
@[reassoc]
theorem alphaTilde_comul (H : PostHopf C) (hcoc : H.isCocommutative) (D : C)
    [ExactPairing D H.X] :
    alphaTilde D H.postMul ≫ H.hopf.comul =
      (H.hopf.comul ⊗ₘ H.hopf.comul) ≫ tensorμ H.X H.X H.X H.X ≫
        (alphaTilde D H.postMul ⊗ₘ alphaTilde D H.postMul) := by
  let _ : HopfObj H.X := H.hopf
  let _ : IsCommComonObj H.X := H.isCocommutative_iff.mp hcoc
  rw [H.alphaTilde_postMul D, ← braiding_hom_eq_inv_of_isCommComonObj H.X]
  exact H.braiding_hom_comp_postMul_comul hcoc

/-- Lemma: for any cocommutative post-Hopf algebra `H`,
`\widetilde{α}_H : H ⊗ H ⟶ H` is a coalgebra morphism. -/
theorem isComonHom_alphaTilde (H : PostHopf C) (hcoc : H.isCocommutative) (D : C)
    [ExactPairing D H.X] :
    let _ : ComonObj H.X := H.hopf.toComonObj
    IsComonHom (alphaTilde D H.postMul) := by
  let _ : ComonObj H.X := H.hopf.toComonObj
  refine
    { hom_counit := by
        rw [Comon.tensorObj_counit H.X H.X]
        exact H.alphaTilde_counit D
      hom_comul := by
        rw [Comon.tensorObj_comul H.X H.X, Category.assoc]
        exact H.alphaTilde_comul hcoc D }

/-- Counit identity `\eqref{property for betatilde1}` for `H.betaTildeFor D`, holding for ANY
post-Hopf algebra `H` (without cocommutativity): `ε_H ∘ \widetilde{β}_H = ε_H ⊗ ε_H`. -/
@[reassoc]
theorem betaTildeFor_counit (H : PostHopf C) (D : C) [ExactPairing D H.X] :
    H.betaTildeFor D ≫ H.hopf.counit =
      (H.hopf.counit ⊗ₘ H.hopf.counit) ≫ (λ_ (𝟙_ C)).hom := by
  let _ : HopfObj H.X := H.hopf
  let f : H.X ⊗ H.X ⟶ 𝟙_ C := H.betaTildeFor D ≫ ε[H.X]
  have hstep1 :
      f = H.X ◁ Δ[H.X] ≫ (α_ H.X H.X H.X).inv ≫ f ▷ H.X ≫ (λ_ H.X).hom ≫ ε[H.X] := by
    symm
    calc
      H.X ◁ Δ[H.X] ≫ (α_ H.X H.X H.X).inv ≫ f ▷ H.X ≫ (λ_ H.X).hom ≫ ε[H.X]
        = H.X ◁ Δ[H.X] ≫ (α_ H.X H.X H.X).inv ≫ f ▷ H.X ≫
            (𝟙_ C) ◁ ε[H.X] ≫ (λ_ (𝟙_ C)).hom := by
          rw [← leftUnitor_naturality ε[H.X]]
      _ = H.X ◁ Δ[H.X] ≫ (α_ H.X H.X H.X).inv ≫ (H.X ⊗ H.X) ◁ ε[H.X] ≫
            f ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
          slice_lhs 3 4 => rw [← whisker_exchange]
          simp only [Category.assoc]
      _ = H.X ◁ (Δ[H.X] ≫ H.X ◁ ε[H.X]) ≫ (α_ H.X H.X (𝟙_ C)).inv ≫
            f ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
          slice_lhs 2 3 => rw [← associator_inv_naturality_right]
          simp only [Category.assoc]
          rw [← MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (ρ_ (H.X ⊗ H.X)).inv ≫ f ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
          rw [ComonObj.comul_counit]
          have ha : H.X ◁ (ρ_ H.X).inv ≫ (α_ H.X H.X (𝟙_ C)).inv = (ρ_ (H.X ⊗ H.X)).inv := by
            monoidal
          rw [reassoc_of% ha]
      _ = f := by
          rw [← rightUnitor_inv_naturality_assoc]
          monoidal
  have hstep2 :
      f ▷ H.X ≫ (λ_ H.X).hom ≫ ε[H.X] =
        H.betaTildeFor D ▷ H.X ≫ alphaTilde D H.postMul ≫ ε[H.X] := by
    rw [H.alphaTilde_counit D]
    dsimp only [f]
    rw [comp_whiskerRight_assoc, ← leftUnitor_naturality ε[H.X],
      ← Category.assoc _ ((𝟙_ C) ◁ ε[H.X]), ← tensorHom_def]
  change f = (ε[H.X] ⊗ₘ ε[H.X]) ≫ (λ_ (𝟙_ C)).hom
  rw [hstep1, hstep2]
  slice_lhs 2 4 =>
    rw [H.betaTildeFor_eq_evalContract D, alphaTilde_def, evalContract_comp_evalContract]
  rw [whiskerLeft_comp_endAct_assoc, H.betaFor_mul_alpha D, endAct_def,
    MonoidalCategory.whiskerLeft_comp_assoc, ExactPairing.coevaluation_evaluation_assoc,
    Iso.inv_hom_id, Category.comp_id, Category.assoc, ← rightUnitor_naturality ε[H.X],
    ← Category.assoc (H.X ◁ ε[H.X]), ← tensorHom_def']
  congr 1
  monoidal

/-- Counit identity `\eqref{property for betatilde1}` for `H.betaTilde`, holding for ANY
post-Hopf algebra `H` (without cocommutativity): `ε_H ∘ \widetilde{β}_H = ε_H ⊗ ε_H`. -/
@[reassoc]
theorem betaTilde_counit (H : PostHopf C) :
    H.betaTilde ≫ H.hopf.counit =
      (H.hopf.counit ⊗ₘ H.hopf.counit) ≫ (λ_ (𝟙_ C)).hom := by
  let _ : HasLeftDual H.X := H.isFinite.hasLeftDual
  rw [H.betaTilde_def]
  exact H.betaTildeFor_counit (ᘁH.X)

/-- If `\eqref{property for betatilde2}` (`H.isBetaTildeComul`) holds, then `H.betaTilde` is a
coalgebra morphism `H ⊗ H ⟶ H`. -/
theorem isComonHom_betaTilde_of_isBetaTildeComul (H : PostHopf C) (hstar : H.isBetaTildeComul) :
    let _ : ComonObj H.X := H.hopf.toComonObj
    IsComonHom H.betaTilde := by
  let _ : ComonObj H.X := H.hopf.toComonObj
  refine
    { hom_counit := by
        rw [Comon.tensorObj_counit H.X H.X]
        exact H.betaTilde_counit
      hom_comul := by
        rw [Comon.tensorObj_comul H.X H.X, Category.assoc]
        exact H.isBetaTildeComul_iff.mp hstar }

/-- Lemma (`\label{Lema prop widetildelambda}`, `\eqref{prop lambdatr3}`): for any cocommutative
post-Hopf algebra `H`, `ε_H ∘ \widehat{λ}_H = ε_H` (no `\eqref{property for betatilde2}` needed). -/
@[reassoc]
theorem lambdaHat_counit (H : PostHopf C) (hcoc : H.isCocommutative) :
    H.lambdaHat ≫ H.hopf.counit = H.hopf.counit := by
  let _ : HopfObj H.X := H.hopf
  rw [H.lambdaHat_eq_of_isCocommutative hcoc, Category.assoc, Category.assoc, H.betaTilde_counit,
    tensorHom_def_assoc, ← comp_whiskerRight_assoc, HopfObj.antipode_counit,
    leftUnitor_naturality ε[H.X], ComonObj.counit_comul_assoc, Iso.inv_hom_id_assoc]

/-- Lemma (`\label{Lema prop widetildelambda}`, `\eqref{prop lambdatr2}`): under `hcoc` and
`hstar : H.isBetaTildeComul`, `δ_H ∘ \widehat{λ}_H = (\widehat{λ}_H ⊗ \widehat{λ}_H) ∘ δ_H`. -/
@[reassoc]
theorem lambdaHat_comul (H : PostHopf C) (hcoc : H.isCocommutative) (hstar : H.isBetaTildeComul) :
    H.lambdaHat ≫ H.hopf.comul = H.hopf.comul ≫ (H.lambdaHat ⊗ₘ H.lambdaHat) := by
  let _ : HopfObj H.X := H.hopf
  let _ : IsCommComonObj H.X := H.isCocommutative_iff.mp hcoc
  rw [H.lambdaHat_eq_of_isCocommutative hcoc, Category.assoc, Category.assoc,
    H.isBetaTildeComul_iff.mp hstar]
  slice_lhs 2 3 =>
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
      (isComonHom_antipode_of_isCommComonObj H.X).hom_comul]
  have hnat :
      ((Δ[H.X] ≫ (𝒮[H.X] ⊗ₘ 𝒮[H.X])) ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X =
        (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫
          (𝒮[H.X] ▷ H.X ⊗ₘ 𝒮[H.X] ▷ H.X) := by
    have hn := tensorμ_natural 𝒮[H.X] 𝒮[H.X] (𝟙 H.X) (𝟙 H.X)
    simp only [tensorHom_id, id_whiskerRight] at hn
    conv_lhs => arg 1; arg 2; rw [← Category.comp_id Δ[H.X]]
    rw [← tensorHom_comp_tensorHom_assoc, tensorHom_id, hn]
  slice_lhs 2 3 => rw [hnat]
  slice_lhs 1 3 => rw [comul_tensor_comul_comp_tensorμ H.X]
  simp only [Category.assoc, tensorHom_comp_tensorHom]

/-- Under `hcoc` and `hstar : H.isBetaTildeComul`, `H.lambdaHat` is a coalgebra morphism
(Lemma `\label{Lema prop widetildelambda}`). -/
theorem isComonHom_lambdaHat (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    let _ : ComonObj H.X := H.hopf.toComonObj
    IsComonHom H.lambdaHat := by
  let _ : ComonObj H.X := H.hopf.toComonObj
  exact
    { hom_counit := H.lambdaHat_counit hcoc
      hom_comul := H.lambdaHat_comul hcoc hstar }

/-- Lemma (`\label{Lema prop widetildelambda}`, `\eqref{prop lambdatr4}`): under `hcoc` and
`hstar : H.isBetaTildeComul`, `\widehat{λ}_H ∘ \widehat{λ}_H = id_H`. -/
@[reassoc]
theorem lambdaHat_comp_lambdaHat (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    H.lambdaHat ≫ H.lambdaHat = 𝟙 H.X := by
  let _ : ComonObj H.X := H.hopf.toComonObj
  let _ : MonObj H.X := (H.subadjacentBimonObj hcoc).toMonObj
  let _ : IsComonHom H.lambdaHat := H.isComonHom_lambdaHat hcoc hstar
  let idC : Conv H.X H.X := Conv.ofHom (𝟙 H.X)
  let lam : Conv H.X H.X := Conv.ofHom H.lambdaHat
  let lam2 : Conv H.X H.X := Conv.ofHom (H.lambdaHat ≫ H.lambdaHat)
  have hid_lam : idC * lam = 1 := by
    ext
    rw [Conv.asHom_mul, Conv.asHom_ofHom, Conv.asHom_ofHom, Conv.asHom_one, id_whiskerRight,
      Category.id_comp, subadjacentBimonObj_one, subadjacentBimonObj_mul]
    exact H.comul_whiskerLeft_lambdaHat_muHat hcoc
  have hlam_lam2 : lam * lam2 = 1 := by
    calc
      lam * lam2
        = Conv.mapLeft H.lambdaHat H.X idC * Conv.mapLeft H.lambdaHat H.X lam := by
          simp only [idC, lam, lam2, Conv.mapLeft_ofHom, Category.comp_id]
      _ = Conv.mapLeft H.lambdaHat H.X (idC * lam) := (map_mul _ _ _).symm
      _ = 1 := by rw [hid_lam, map_one]
  have hlam2_eq : lam2 = idC := by
    calc
      lam2 = 1 * lam2 := (_root_.one_mul lam2).symm
      _ = (idC * lam) * lam2 := by rw [hid_lam]
      _ = idC * (lam * lam2) := mul_assoc idC lam lam2
      _ = idC := by rw [hlam_lam2, _root_.mul_one]
  exact congrArg Conv.asHom hlam2_eq

/-- Lemma (`\label{Lema prop widetildelambda}`, `\eqref{other conv}`): under `hcoc` and
`hstar : H.isBetaTildeComul`, `\widehat{λ}_H \hat{\ast} id_H = ε_H ≫ η_H`. -/
@[reassoc]
theorem comul_whiskerRight_lambdaHat_muHat (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    H.hopf.comul ≫ H.lambdaHat ▷ H.X ≫ H.muHat = H.hopf.counit ≫ H.hopf.one := by
  let _ : ComonObj H.X := H.hopf.toComonObj
  let _ : MonObj H.X := (H.subadjacentBimonObj hcoc).toMonObj
  let _ : IsComonHom H.lambdaHat := H.isComonHom_lambdaHat hcoc hstar
  let idC : Conv H.X H.X := Conv.ofHom (𝟙 H.X)
  let lam : Conv H.X H.X := Conv.ofHom H.lambdaHat
  have hid_lam : idC * lam = 1 := by
    ext
    rw [Conv.asHom_mul, Conv.asHom_ofHom, Conv.asHom_ofHom, Conv.asHom_one, id_whiskerRight,
      Category.id_comp, subadjacentBimonObj_one, subadjacentBimonObj_mul]
    exact H.comul_whiskerLeft_lambdaHat_muHat hcoc
  have hconv : lam * idC = 1 := by
    calc
      lam * idC
        = Conv.mapLeft H.lambdaHat H.X idC * Conv.mapLeft H.lambdaHat H.X lam := by
          simp only [idC, lam, Conv.mapLeft_ofHom, Category.comp_id,
            H.lambdaHat_comp_lambdaHat hcoc hstar]
      _ = Conv.mapLeft H.lambdaHat H.X (idC * lam) := (map_mul _ _ _).symm
      _ = 1 := by rw [hid_lam, map_one]
  have has := congrArg Conv.asHom hconv
  simpa only [lam, idC, Conv.asHom_mul, Conv.asHom_ofHom, Conv.asHom_one, whiskerLeft_id,
    Category.id_comp, subadjacentBimonObj_one, subadjacentBimonObj_mul] using has

end PostHopf

end LambdaHatProperties

/-! ### Subadjacent Hopf algebra, left `\widehat{H}`-module (co)algebra, and Hopf brace -/

section SubadjacentHopfAndBrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

namespace PostHopf

/-- Theorem: for any cocommutative post-Hopf algebra `H` satisfying
`\eqref{property for betatilde2}` (`hstar : H.isBetaTildeComul`),
`\widehat{H} = (H, η_H, \widehat{\mu}_H, ε_H, δ_H, \widehat{λ}_H)` is a Hopf algebra
(`HopfObj H.X`). -/
@[expose, instance_reducible]
noncomputable def subadjacentHopfObj (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) : HopfObj H.X where
  toBimonObj := H.subadjacentBimonObj hcoc
  antipode := H.lambdaHat
  antipode_left := H.comul_whiskerRight_lambdaHat_muHat hcoc hstar
  antipode_right := H.comul_whiskerLeft_lambdaHat_muHat hcoc

/-- Unit of `H.subadjacentHopfObj hcoc hstar` equals `H.hopf.one`. -/
@[simp]
lemma subadjacentHopfObj_one (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    (H.subadjacentHopfObj hcoc hstar).one = H.hopf.one := rfl

/-- Multiplication of `H.subadjacentHopfObj hcoc hstar` equals `H.muHat`. -/
@[simp]
lemma subadjacentHopfObj_mul (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    (H.subadjacentHopfObj hcoc hstar).mul = H.muHat := rfl

/-- Counit of `H.subadjacentHopfObj hcoc hstar` equals `H.hopf.counit`. -/
@[simp]
lemma subadjacentHopfObj_counit (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    (H.subadjacentHopfObj hcoc hstar).counit = H.hopf.counit := rfl

/-- Comultiplication of `H.subadjacentHopfObj hcoc hstar` equals `H.hopf.comul`. -/
@[simp]
lemma subadjacentHopfObj_comul (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    (H.subadjacentHopfObj hcoc hstar).comul = H.hopf.comul := rfl

/-- Antipode of `H.subadjacentHopfObj hcoc hstar` equals `H.lambdaHat`. -/
@[simp]
lemma subadjacentHopfObj_antipode (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    (H.subadjacentHopfObj hcoc hstar).antipode = H.lambdaHat := rfl

/-- Underlying bimonoid of `H.subadjacentHopfObj hcoc hstar` is `H.subadjacentBimonObj hcoc`. -/
lemma subadjacentHopfObj_toBimonObj (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    (H.subadjacentHopfObj hcoc hstar).toBimonObj = H.subadjacentBimonObj hcoc := rfl

/-- Underlying comonoid of `H.subadjacentHopfObj hcoc hstar` agrees with `H.hopf.toComonObj`. -/
lemma subadjacentHopfObj_toComonObj (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    (H.subadjacentHopfObj hcoc hstar).toComonObj = H.hopf.toComonObj := rfl

/-- The subadjacent Hopf algebra `H.subadjacentHopfObj hcoc hstar` is cocommutative. -/
theorem isCommComonObj_subadjacentHopfObj (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    @IsCommComonObj C _ _ _ H.X (H.subadjacentHopfObj hcoc hstar).toComonObj :=
  H.isCocommutative_iff.mp hcoc

/-- Corollary (after `\label{Th bialg subadj}`): `(H.X, H.postMul)` is a left `\widehat{H}`-module
algebra. Since `IsModAlgebra` in `Basic.lean` requires `[HopfObj]` on the acting algebra, this
instance uses `H.subadjacentHopfObj hcoc hstar`; the bialgebra-level identities hold under `hcoc`
alone via `subadjacentModObj_smul_one` and `subadjacentModObj_smul_mul`. -/
theorem isModAlgebra_subadjacent (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    @IsModAlgebra C _ _ _ H.X H.X
      (H.subadjacentHopfObj hcoc hstar) H.hopf.toMonObj (H.subadjacentModObj hcoc) :=
  @IsModAlgebra.mk C _ _ _ H.X H.X
    (H.subadjacentHopfObj hcoc hstar) H.hopf.toMonObj (H.subadjacentModObj hcoc)
    H.subadjacentModObj_smul_one
    (H.subadjacentModObj_smul_mul hcoc)

/-- Corollary (after `\label{Th bialg subadj}`): `(H.X, H.postMul)` is a left `\widehat{H}`-module
coalgebra. Since `IsModCoalgebra` in `Basic.lean` requires `[HopfObj]` on the acting algebra, this
instance uses `H.subadjacentHopfObj hcoc hstar`; the bialgebra-level coalgebra morphism property
holds under `hcoc` alone via `isComonHom_subadjacentModObj_smul`. -/
theorem isModCoalgebra_subadjacent (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    @IsModCoalgebra C _ _ _ H.X H.X
      (H.subadjacentHopfObj hcoc hstar) H.hopf.toComonObj (H.subadjacentModObj hcoc) :=
  @IsModCoalgebra.mk C _ _ _ H.X H.X
    (H.subadjacentHopfObj hcoc hstar) H.hopf.toComonObj (H.subadjacentModObj hcoc)
    H.subadjacentModObj_smul_counit
    H.subadjacentModObj_smul_comul

/-- Identity `\eqref{Ghat=mH}` in Theorem `\label{Hhat brace}`:
`\widehat{\Gamma}_H := μ_H ∘ (λ_H ⊗ \widehat{\mu}_H) ∘ (δ_H ⊗ H) = m_H`. -/
@[reassoc, simp]
theorem hopfBraceGamma_subadjacentHopfObj (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    hopfBraceGamma H.hopf (H.subadjacentHopfObj hcoc hstar) = H.postMul := by
  let _ : HopfObj H.X := H.hopf
  rw [hopfBraceGamma_def, subadjacentHopfObj_mul, H.muHat_def]
  have hLHS :
      Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
          (𝒮[H.X] ⊗ₘ (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.postMul ≫ μ[H.X])) ≫
          μ[H.X] =
        ((Δ[H.X] ≫ Δ[H.X] ▷ H.X) ▷ H.X) ≫ (α_ (H.X ⊗ H.X) H.X H.X).hom ≫
          ((𝒮[H.X] ▷ H.X ≫ μ[H.X]) ⊗ₘ H.postMul) ≫ μ[H.X] := by
    rw [tensorHom_def]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 7 8 => rw [MonObj.mul_assoc_flip]
    slice_lhs 6 7 => rw [associator_inv_naturality_right]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [← whisker_exchange]
    slice_lhs 4 5 => rw [← whisker_exchange]
    slice_lhs 5 6 => rw [associator_inv_naturality_left]
    slice_lhs 2 3 => rw [← associator_naturality_middle]
    simp only [Category.assoc]
    have hmid :
        (Δ[H.X] ▷ H.X ≫ (H.X ◁ Δ[H.X]) ▷ H.X) ≫ (α_ H.X (H.X ⊗ H.X) H.X).hom ≫
            H.X ◁ (α_ H.X H.X H.X).hom ≫ (α_ H.X H.X (H.X ⊗ H.X)).inv =
          (Δ[H.X] ≫ Δ[H.X] ▷ H.X) ▷ H.X ≫ (α_ (H.X ⊗ H.X) H.X H.X).hom := by
      rw [← comp_whiskerRight, ComonObj.comul_assoc, ← Category.assoc (Δ[H.X]),
        comp_whiskerRight_assoc]
      congr 1; monoidal
    slice_lhs 1 5 => rw [← Category.assoc (Δ[H.X] ▷ H.X), hmid]
    simp only [Category.assoc]
    congr 2
    rw [tensorHom_def, comp_whiskerRight_assoc]
    slice_lhs 2 3 => rw [whisker_exchange]
    simp only [Category.assoc]
  rw [hLHS]
  have hred :
      ((Δ[H.X] ≫ Δ[H.X] ▷ H.X) ▷ H.X) ≫ (α_ (H.X ⊗ H.X) H.X H.X).hom ≫
          ((𝒮[H.X] ▷ H.X ≫ μ[H.X]) ⊗ₘ H.postMul) =
        ((Δ[H.X] ≫ (ε[H.X] ≫ η[H.X]) ▷ H.X) ▷ H.X) ≫ (α_ H.X H.X H.X).hom ≫
          H.X ◁ H.postMul := by
    have hant : Δ[H.X] ≫ Δ[H.X] ▷ H.X ≫ (𝒮[H.X] ▷ H.X ≫ μ[H.X]) ▷ H.X =
        Δ[H.X] ≫ (ε[H.X] ≫ η[H.X]) ▷ H.X := by
      rw [← comp_whiskerRight, HopfObj.antipode_left]
    rw [tensorHom_def, ← associator_naturality_left_assoc]
    slice_lhs 1 2 => rw [← comp_whiskerRight, Category.assoc, hant]
    simp only [Category.assoc]
  have hη : Δ[H.X] ≫ (ε[H.X] ≫ η[H.X]) ▷ H.X = (λ_ H.X).inv ≫ η[H.X] ▷ H.X := by
    rw [comp_whiskerRight, ComonObj.counit_comul_assoc]
  rw [reassoc_of% hred, hη, comp_whiskerRight_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality]
  have hunit : (λ_ H.X).inv ▷ H.X ≫ (α_ (𝟙_ C) H.X H.X).hom ≫ (λ_ (H.X ⊗ H.X)).hom =
      𝟙 (H.X ⊗ H.X) := by monoidal
  rw [reassoc_of% hunit]

/-- Theorem: for any cocommutative post-Hopf algebra `H` satisfying
`\eqref{property for betatilde2}` (`hstar : H.isBetaTildeComul`),
`\widehat{\mathbb{H}} = (H, \widehat{H})` is a cocommutative Hopf brace in `C`. -/
@[expose]
noncomputable def toHopfBrace (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) : HopfBrace C where
  X := H.X
  hopf₁ := H.hopf
  hopf₂ := H.subadjacentHopfObj hcoc hstar
  toComonObj_eq := rfl
  mul₂_mul₁ := by
    let _ : HopfObj H.X := H.hopf
    rw [subadjacentHopfObj_mul, hopfBraceGamma_subadjacentHopfObj, H.muHat_def]
    slice_lhs 1 2 => rw [whisker_exchange]
    slice_lhs 2 3 => rw [associator_naturality_right]
    slice_lhs 3 4 => rw [← MonoidalCategory.whiskerLeft_comp, H.postMul_mul]
    have hRHS :
        Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
            ((Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.postMul ≫ μ[H.X]) ⊗ₘ H.postMul) ≫
            μ[H.X] =
          Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
            (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) ≫ (α_ H.X H.X H.X).hom ▷ (H.X ⊗ H.X) ≫
            (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X)).hom ≫
            H.X ◁ ((H.postMul ⊗ₘ H.postMul) ≫ μ[H.X]) ≫ μ[H.X] := by
      have h1 :
          ((Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.postMul ≫ μ[H.X]) ⊗ₘ H.postMul) ≫
              μ[H.X] =
            (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) ≫ (α_ H.X H.X H.X).hom ▷ (H.X ⊗ H.X) ≫
              (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X)).hom ≫
              H.X ◁ ((H.postMul ⊗ₘ H.postMul) ≫ μ[H.X]) ≫ μ[H.X] := by
        rw [tensorHom_def]
        simp only [comp_whiskerRight, Category.assoc]
        slice_lhs 4 5 => rw [← whisker_exchange]
        slice_lhs 5 6 => rw [MonObj.mul_assoc]
        slice_lhs 4 5 => rw [associator_naturality_right]
        slice_lhs 3 4 => rw [associator_naturality_middle]
        simp only [Category.assoc]
        congr 3
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, tensorHom_def]
      rw [h1]
    rw [hRHS]
    have hfront :
        Δ[H.X] ▷ (H.X ⊗ H.X) ≫ (α_ H.X H.X (H.X ⊗ H.X)).hom ≫
            H.X ◁ (Δ[H.X] ▷ (H.X ⊗ H.X)) ≫ H.X ◁ tensorμ H.X H.X H.X H.X =
          Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
            (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) ≫ (α_ H.X H.X H.X).hom ▷ (H.X ⊗ H.X) ≫
            (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X)).hom := by
      have hnatμ :
          tensorμ H.X H.X H.X H.X ≫ (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) =
            (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) ≫ tensorμ (H.X ⊗ H.X) H.X H.X H.X := by
        simpa only [tensorHom_id, id_tensorHom, id_whiskerRight] using
          (tensorμ_natural Δ[H.X] (𝟙 H.X) (𝟙 H.X) (𝟙 H.X)).symm
      slice_rhs 2 3 => rw [hnatμ]
      slice_rhs 1 2 => rw [← comp_whiskerRight, ComonObj.comul_assoc_flip]
      slice_lhs 2 3 => rw [← associator_naturality_middle]
      slice_lhs 1 2 => rw [← comp_whiskerRight]
      simp only [comp_whiskerRight, Category.assoc]
      congr 2
      let g : H.X ⊗ (H.X ⊗ H.X) ⟶ H.X ⊗ (H.X ⊗ H.X) :=
        (α_ H.X H.X H.X).inv ≫ (β_ H.X H.X).hom ▷ H.X ≫ (α_ H.X H.X H.X).hom
      have hμL :
          tensorμ H.X H.X H.X H.X =
            (α_ H.X H.X (H.X ⊗ H.X)).hom ≫ H.X ◁ g ≫ (α_ H.X H.X (H.X ⊗ H.X)).inv := by
        simp only [tensorμ, g, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      have hμR :
          tensorμ (H.X ⊗ H.X) H.X H.X H.X =
            (α_ (H.X ⊗ H.X) H.X (H.X ⊗ H.X)).hom ≫
              (H.X ⊗ H.X) ◁ g ≫ (α_ (H.X ⊗ H.X) H.X (H.X ⊗ H.X)).inv := by
        simp only [tensorμ, g, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      have hwhisk :
          (H.X ⊗ H.X) ◁ g =
            (α_ H.X H.X (H.X ⊗ (H.X ⊗ H.X))).hom ≫
              H.X ◁ (H.X ◁ g) ≫ (α_ H.X H.X (H.X ⊗ (H.X ⊗ H.X))).inv := by
        rw [← associator_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
      have hpent1 :
          (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X)).hom ≫ H.X ◁ (α_ H.X H.X (H.X ⊗ H.X)).hom =
            (α_ H.X H.X H.X).inv ▷ (H.X ⊗ H.X) ≫ (α_ (H.X ⊗ H.X) H.X (H.X ⊗ H.X)).hom ≫
              (α_ H.X H.X (H.X ⊗ (H.X ⊗ H.X))).hom := by
        monoidal
      have hpent2 :
          H.X ◁ (α_ H.X H.X (H.X ⊗ H.X)).inv =
            (α_ H.X H.X (H.X ⊗ (H.X ⊗ H.X))).inv ≫
              (α_ (H.X ⊗ H.X) H.X (H.X ⊗ H.X)).inv ≫
              (α_ H.X H.X H.X).hom ▷ (H.X ⊗ H.X) ≫
              (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X)).hom := by
        monoidal
      rw [hμL, hμR, hwhisk]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      slice_lhs 1 2 => rw [hpent1]
      rw [hpent2]
      simp only [Category.assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hfront]

/-- Underlying object of `H.toHopfBrace hcoc hstar` is `H.X`. -/
@[simp]
lemma toHopfBrace_X (H : PostHopf C) (hcoc : H.isCocommutative) (hstar : H.isBetaTildeComul) :
    (H.toHopfBrace hcoc hstar).X = H.X := rfl

/-- First Hopf structure of `H.toHopfBrace hcoc hstar` is `H.hopf`. -/
@[simp]
lemma toHopfBrace_hopf₁ (H : PostHopf C) (hcoc : H.isCocommutative) (hstar : H.isBetaTildeComul) :
    (H.toHopfBrace hcoc hstar).hopf₁ = H.hopf := rfl

/-- Second Hopf structure of `H.toHopfBrace hcoc hstar` is `H.subadjacentHopfObj hcoc hstar`. -/
@[simp]
lemma toHopfBrace_hopf₂ (H : PostHopf C) (hcoc : H.isCocommutative) (hstar : H.isBetaTildeComul) :
    (H.toHopfBrace hcoc hstar).hopf₂ = H.subadjacentHopfObj hcoc hstar := rfl

/-- Brace action `gamma` of `H.toHopfBrace hcoc hstar` is `H.postMul` (`\eqref{Ghat=mH}`). -/
lemma toHopfBrace_gamma (H : PostHopf C) (hcoc : H.isCocommutative) (hstar : H.isBetaTildeComul) :
    (H.toHopfBrace hcoc hstar).gamma = H.postMul := by
  simp

/-- `H.toHopfBrace hcoc hstar` is cocommutative (Theorem `\label{Hhat brace}`). -/
theorem isCocommutative_toHopfBrace (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    (H.toHopfBrace hcoc hstar).isCocommutative := by
  rw [HopfBrace.isCocommutative_iff]
  exact H.isCocommutative_iff.mp hcoc

/-- `H.toHopfBrace hcoc hstar` is a finite cocommutative Hopf brace. -/
theorem isFiniteCocommutative_toHopfBrace (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    (H.toHopfBrace hcoc hstar).isFiniteCocommutative := by
  rw [HopfBrace.isFiniteCocommutative_iff]
  exact ⟨H.isCocommutative_toHopfBrace hcoc hstar, H.isFinite⟩

/-- View `H.toHopfBrace hcoc hstar` as an object of `CocHopfBraceFinite C`. -/
@[expose]
noncomputable def toCocHopfBraceFinite (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) : CocHopfBraceFinite C :=
  ⟨H.toHopfBrace hcoc hstar,
    (HopfBrace.isFiniteCocommutativeProp_apply _).mpr
      (H.isFiniteCocommutative_toHopfBrace hcoc hstar)⟩

/-- Underlying Hopf brace of `H.toCocHopfBraceFinite hcoc hstar`. -/
@[simp]
lemma toCocHopfBraceFinite_obj (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    (H.toCocHopfBraceFinite hcoc hstar).obj = H.toHopfBrace hcoc hstar := rfl

namespace Hom

/-- A morphism `f : H ⟶ B` of post-Hopf algebras intertwines the subadjacent multiplications:
`f ∘ \widehat{\mu}_H = \widehat{\mu}_B ∘ (f ⊗ f)`. -/
@[reassoc]
theorem muHat_hom {H B : PostHopf C} (f : H ⟶ B) :
    H.muHat ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ B.muHat := by
  let _ : BimonObj H.X := H.hopf.toBimonObj
  let _ : BimonObj B.X := B.hopf.toBimonObj
  let _ : IsBimonHom f.hom := f.isBimonHom
  rw [H.muHat_def, B.muHat_def]
  simp only [Category.assoc]
  rw [IsMonHom.mul_hom f.hom]
  have h1 :
      H.X ◁ H.postMul ≫ (f.hom ⊗ₘ f.hom) =
        (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) ≫ B.X ◁ B.postMul := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, f.postMul_hom]
    conv_lhs => lhs; rw [← Category.comp_id f.hom]
    rw [← tensorHom_comp_tensorHom, id_tensorHom]
  have h2 :
      H.hopf.comul ▷ H.X ≫ ((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) =
        (f.hom ⊗ₘ f.hom) ≫ B.hopf.comul ▷ B.X := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, ← IsComonHom.hom_comul f.hom]
    conv_lhs => rhs; rw [← Category.comp_id f.hom]
    rw [← tensorHom_comp_tensorHom, tensorHom_id]
  rw [reassoc_of% h1]
  slice_lhs 2 3 => rw [← associator_naturality f.hom f.hom f.hom]
  slice_lhs 1 2 => rw [h2]
  simp only [Category.assoc]

/-- A morphism `f : H ⟶ B` between cocommutative post-Hopf algebras is a bimonoid morphism for
the subadjacent bialgebras `\widehat{H} ⟶ \widehat{B}`. -/
theorem isBimonHom_subadjacent {H B : PostHopf C} (hcocH : H.isCocommutative)
    (hcocB : B.isCocommutative) (f : H ⟶ B) :
    let _ : BimonObj H.X := H.subadjacentBimonObj hcocH
    let _ : BimonObj B.X := B.subadjacentBimonObj hcocB
    IsBimonHom f.hom := by
  have hone : H.hopf.one ≫ f.hom = B.hopf.one := by
    let _ : BimonObj H.X := H.hopf.toBimonObj
    let _ : BimonObj B.X := B.hopf.toBimonObj
    let _ : IsBimonHom f.hom := f.isBimonHom
    exact IsMonHom.one_hom f.hom
  have hcounit : f.hom ≫ B.hopf.counit = H.hopf.counit := by
    let _ : BimonObj H.X := H.hopf.toBimonObj
    let _ : BimonObj B.X := B.hopf.toBimonObj
    let _ : IsBimonHom f.hom := f.isBimonHom
    exact IsComonHom.hom_counit f.hom
  have hcomul : f.hom ≫ B.hopf.comul = H.hopf.comul ≫ (f.hom ⊗ₘ f.hom) := by
    let _ : BimonObj H.X := H.hopf.toBimonObj
    let _ : BimonObj B.X := B.hopf.toBimonObj
    let _ : IsBimonHom f.hom := f.isBimonHom
    exact IsComonHom.hom_comul f.hom
  let _ : BimonObj H.X := H.subadjacentBimonObj hcocH
  let _ : BimonObj B.X := B.subadjacentBimonObj hcocB
  exact
    { one_hom := by rw [H.subadjacentBimonObj_one, B.subadjacentBimonObj_one]; exact hone
      mul_hom := by rw [H.subadjacentBimonObj_mul, B.subadjacentBimonObj_mul]; exact f.muHat_hom
      hom_counit := by
        rw [H.subadjacentBimonObj_counit, B.subadjacentBimonObj_counit]; exact hcounit
      hom_comul := by
        rw [H.subadjacentBimonObj_comul, B.subadjacentBimonObj_comul]; exact hcomul }

/-- A morphism `f : H ⟶ B` in `CocPostHopfStar C` intertwines the subadjacent antipodes
`\widehat{λ}`. -/
@[reassoc]
theorem lambdaHat_hom {H B : PostHopf C} (hcocH : H.isCocommutative) (hstarH : H.isBetaTildeComul)
    (hcocB : B.isCocommutative) (hstarB : B.isBetaTildeComul) (f : H ⟶ B) :
    H.lambdaHat ≫ f.hom = f.hom ≫ B.lambdaHat := by
  let _ : HopfObj H.X := H.subadjacentHopfObj hcocH hstarH
  let _ : HopfObj B.X := B.subadjacentHopfObj hcocB hstarB
  let _ : IsBimonHom f.hom := f.isBimonHom_subadjacent hcocH hcocB
  simpa only [subadjacentHopfObj_antipode] using (HopfObj.hom_antipode f.hom).symm

/-- Lift a morphism `f : H ⟶ B` of post-Hopf algebras satisfying `hcoc` and `isBetaTildeComul`
to a morphism of subadjacent Hopf braces `H.toHopfBrace ⟶ B.toHopfBrace`. -/
def toHopfBraceHom {H B : PostHopf C} (hcocH : H.isCocommutative) (hstarH : H.isBetaTildeComul)
    (hcocB : B.isCocommutative) (hstarB : B.isBetaTildeComul) (f : H ⟶ B) :
    H.toHopfBrace hcocH hstarH ⟶ B.toHopfBrace hcocB hstarB where
  hom := f.hom
  isBimonHom₁ := f.isBimonHom
  isBimonHom₂ := f.isBimonHom_subadjacent hcocH hcocB

/-- Underlying morphism in `C` of `f.toHopfBraceHom ...`. -/
@[simp]
lemma toHopfBraceHom_hom {H B : PostHopf C} (hcocH : H.isCocommutative)
    (hstarH : H.isBetaTildeComul) (hcocB : B.isCocommutative) (hstarB : B.isBetaTildeComul)
    (f : H ⟶ B) :
    (f.toHopfBraceHom hcocH hstarH hcocB hstarB).hom = f.hom := by rfl

end Hom

end PostHopf

/-- Extract cocommutativity from a `CocPostHopfStar C` object. -/
lemma cocPostHopfStar_isCocommutative (H : CocPostHopfStar C) : H.obj.isCocommutative :=
  ((PostHopf.isCocommutativeStar_iff H.obj).mp
    ((PostHopf.isCocommutativeStarProp_apply H.obj).mp H.property)).1

/-- Extract `\eqref{property for betatilde2}` from a `CocPostHopfStar C` object. -/
lemma cocPostHopfStar_isBetaTildeComul (H : CocPostHopfStar C) : H.obj.isBetaTildeComul :=
  ((PostHopf.isCocommutativeStar_iff H.obj).mp
    ((PostHopf.isCocommutativeStarProp_apply H.obj).mp H.property)).2

end SubadjacentHopfAndBrace

/-- The functor `Q : \sf{cocPost}\textnormal{-}\sf{Hopf}^{\star} ⥤ \sf{cocHBr^{f}}` mapping a
cocommutative post-Hopf algebra `(H, m_H)` satisfying `\eqref{property for betatilde2}` to its
subadjacent finite cocommutative Hopf brace `\widehat{\mathbb{H}} = (H, \widehat{H})`, and acting
as the identity on underlying morphisms. -/
@[expose]
noncomputable def cocPostHopfStarToCocHopfBraceFinite (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [BraidedCategory C] :
    CocPostHopfStar C ⥤ CocHopfBraceFinite C where
  obj H :=
    H.obj.toCocHopfBraceFinite (cocPostHopfStar_isCocommutative H)
      (cocPostHopfStar_isBetaTildeComul H)
  map {H B} f :=
    ObjectProperty.homMk
      (f.hom.toHopfBraceHom (cocPostHopfStar_isCocommutative H)
        (cocPostHopfStar_isBetaTildeComul H) (cocPostHopfStar_isCocommutative B)
        (cocPostHopfStar_isBetaTildeComul B))
  map_id _ := by apply ObjectProperty.hom_ext; apply HopfBrace.hom_ext; rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; apply HopfBrace.hom_ext; rfl

section FunctorQ

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Object action of `cocPostHopfStarToCocHopfBraceFinite`. -/
@[simp]
lemma cocPostHopfStarToCocHopfBraceFinite_obj (H : CocPostHopfStar C) :
    (cocPostHopfStarToCocHopfBraceFinite C).obj H =
      H.obj.toCocHopfBraceFinite (cocPostHopfStar_isCocommutative H)
        (cocPostHopfStar_isBetaTildeComul H) := rfl

/-- Morphism action of `cocPostHopfStarToCocHopfBraceFinite` at the `HopfBrace.Hom` level. -/
@[simp]
lemma cocPostHopfStarToCocHopfBraceFinite_map_hom {H B : CocPostHopfStar C} (f : H ⟶ B) :
    ((cocPostHopfStarToCocHopfBraceFinite C).map f).hom =
      f.hom.toHopfBraceHom (cocPostHopfStar_isCocommutative H)
        (cocPostHopfStar_isBetaTildeComul H) (cocPostHopfStar_isCocommutative B)
        (cocPostHopfStar_isBetaTildeComul B) := rfl

/-- Morphism action of `cocPostHopfStarToCocHopfBraceFinite` at the underlying `C`-morphism
level. -/
lemma cocPostHopfStarToCocHopfBraceFinite_map_hom_hom {H B : CocPostHopfStar C} (f : H ⟶ B) :
    ((cocPostHopfStarToCocHopfBraceFinite C).map f).hom.hom = f.hom.hom := by rfl

end FunctorQ

end Papers.arxiv_2311_05235
