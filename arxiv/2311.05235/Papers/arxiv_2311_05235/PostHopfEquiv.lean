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

public import Papers.arxiv_2311_05235.BraceTriples
public import Papers.arxiv_2311_05235.SubadjacentHopf
public import Papers.arxiv_2311_05235.SkewBraceExample

/-!
# Equivalence of Cocommutative Post-Hopf Algebras, Brace Triples, and Hopf Braces

This file constructs the post-Hopf algebra associated to any finite brace triple, defines the
functors `P : BraceTripleFinite C ⥤ PostHopf C` and
`P' : CocBraceTripleFinite C ⥤ CocPostHopfStar C`, proves the strict categorical isomorphisms
`CocPostHopfStar C ≅ CocBraceTripleFinite C` and `CocPostHopfStar C ≅ CocHopfBraceFinite C`,
verifies the commutativity of Figure 1, and transports the 4-dimensional non-degeneracy witnesses
on `ZMod 4` across all three finite cocommutative categories, formalizing lines 757–776,
934–973, and Figure 1 (lines 157–166) of `arXiv:2311.05235v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_05235.BraceTriple.isEndConvInverse_alphaMorphism`,
  `Papers.arxiv_2311_05235.BraceTriple.isAlphaConvInvertible`,
  `Papers.arxiv_2311_05235.BraceTriple.toPostHopf`,
  `Papers.arxiv_2311_05235.BraceTriple.betaFor_toPostHopf`,
  `Papers.arxiv_2311_05235.BraceTriple.betaFor_toPostHopf_of_isCocommutative`,
  `Papers.arxiv_2311_05235.BraceTriple.betaTilde_toPostHopf_of_isCocommutative`:
  Theorem `\label{inversebetaBT}` and the cocommutative specializations `\eqref{betaparticular}`
  and `\eqref{betatildeparticular}`.
* `Papers.arxiv_2311_05235.braceTripleFiniteToPostHopf`: functor
  `P : BraceTripleFinite C ⥤ PostHopf C`.
* `Papers.arxiv_2311_05235.BraceTriple.isBetaTildeComul_toPostHopf`,
  `Papers.arxiv_2311_05235.cocBraceTripleFiniteToBraceTripleFinite`,
  `Papers.arxiv_2311_05235.cocBraceTripleFiniteToCocPostHopfStar`: well-definedness of
  `P' : CocBraceTripleFinite C ⥤ CocPostHopfStar C` and compatibility with subcategory inclusions.
* `Papers.arxiv_2311_05235.BraceTriple.muHat_toPostHopf_eq_mulBT`,
  `Papers.arxiv_2311_05235.BraceTriple.lambdaHat_toPostHopf_eq_braceAntipode`,
  `Papers.arxiv_2311_05235.cocPostHopfStar_comp_cocBraceTripleFinite`,
  `Papers.arxiv_2311_05235.cocBraceTripleFinite_comp_cocPostHopfStar`,
  `Papers.arxiv_2311_05235.cocPostHopfStarIsoCocBraceTripleFinite`:
  Theorem `\label{iso2}`, establishing the strict categorical isomorphism
  `CocPostHopfStar C ≅ CocBraceTripleFinite C`.
* `cocBraceTripleFiniteToCocPostHopfStar_comp_cocPostHopfStarToCocHopfBraceFinite`,
  `Papers.arxiv_2311_05235.cocPostHopfStarIsoCocHopfBraceFinite`:
  Corollary L968 and Figure 1 commutativity (`P' ⋙ Q = F''`) completing the triple isomorphism
  `CocBraceTripleFinite C ≅ CocHopfBraceFinite C ≅ CocPostHopfStar C`.
* `Papers.arxiv_2311_05235.zmod4RatPostHopfStar`,
  `Papers.arxiv_2311_05235.zmod4RatHopfBraceFinite`,
  `Papers.arxiv_2311_05235.zmod4RatPostHopfStar_mul_ne_muHat`,
  `Papers.arxiv_2311_05235.zmod4RatPostHopfStar_antipode_ne_lambdaHat`,
  `Papers.arxiv_2311_05235.zmod4RatHopfBraceFinite_mul₁_ne_mul₂`:
  simultaneous Figure 1 non-degeneracy witnesses in `ModuleCat.{0} ℚ`.

## Source correspondence

* `main.tex` (`arXiv:2311.05235v1`):
  - Introduction, Figure 1 (L157–166): functorial diagram commutativity and inclusions.
  - Section 3, Theorem `\label{inversebetaBT}` and functor `P` (L757–776):
    `BraceTriple.isEndConvInverse_alphaMorphism`, `BraceTriple.isAlphaConvInvertible`,
    `BraceTriple.toPostHopf`, `BraceTriple.betaFor_toPostHopf`, `braceTripleFiniteToPostHopf`.
  - Section 3, Theorem `\label{iso2}`, `\eqref{betaparticular}`, `\eqref{betatildeparticular}`,
    and Corollary L968 (L934–973): `BraceTriple.betaFor_toPostHopf_of_isCocommutative`,
    `BraceTriple.betaTilde_toPostHopf_of_isCocommutative`,
    `BraceTriple.isBetaTildeComul_toPostHopf`, `cocBraceTripleFiniteToCocPostHopfStar`,
    `BraceTriple.lambdaHat_toPostHopf_eq_braceAntipode`,
    `cocPostHopfStarIsoCocBraceTripleFinite`, `cocPostHopfStarIsoCocHopfBraceFinite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05235

open CategoryTheory PaperLib.CategoryTheory MonoidalCategory BraidedCategory
open MonObj ComonObj BimonObj HopfObj

universe v u

/-! ### Internal contraction helpers for Theorem `\label{inversebetaBT}` -/

section InverseBetaHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

private lemma associator_whiskerLeft_eval (D P : C) [ExactPairing D P] :
    (α_ D P (D ⊗ P)).hom ≫ D ◁ ((α_ P D P).inv ≫ ε_ D P ▷ P ≫ (λ_ P).hom) =
      (ExactPairing.endMonObj D P).mul := by
  rw [ExactPairing.endMonObj_mul]
  monoidal

private lemma tensorHom_comp_endMonObj_mul (D P : C) [ExactPairing D P] (φ ψ : P ⟶ D ⊗ P) :
    (φ ⊗ₘ ψ) ≫ (ExactPairing.endMonObj D P).mul =
      φ ▷ P ≫ (α_ D P P).hom ≫ D ◁ evalContract D ψ := by
  rw [← associator_whiskerLeft_eval D P, tensorHom_def_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, evalContract_def]

variable [BraidedCategory C]

private lemma alphaMorphism_eq_leftUnitor_inv (D : C) {H : C} [ExactPairing D H]
    (m : H ⊗ H ⟶ H) :
    alphaMorphism D m =
      (λ_ H).inv ≫ η_ D H ▷ H ≫ (α_ D H H).hom ≫ D ◁ ((β_ H H).inv ≫ m) := by
  rw [alphaMorphism_def, braiding_whiskerRight_comp_coevaluation_assoc D H,
    MonoidalCategory.whiskerLeft_comp]

private lemma evalContract_alphaMorphism (D : C) {H : C} [ExactPairing D H] (m : H ⊗ H ⟶ H) :
    evalContract D (alphaMorphism D m) = (β_ H H).inv ≫ m := by
  rw [← alphaTilde_def, alphaTilde_eq_braiding_inv_comp]

private lemma alphaMorphism_tensor_alphaMorphism_mul (D : C) {H : C} [ExactPairing D H]
    (m : H ⊗ H ⟶ H) :
    (alphaMorphism D m ⊗ₘ alphaMorphism D m) ≫ (ExactPairing.endMonObj D H).mul =
      (λ_ (H ⊗ H)).inv ≫ η_ D H ▷ (H ⊗ H) ≫ (α_ D H (H ⊗ H)).hom ≫
        D ◁ ((α_ H H H).inv ≫ ((β_ H H).inv ≫ m) ▷ H ≫ (β_ H H).inv ≫ m) := by
  rw [tensorHom_comp_endMonObj_mul, evalContract_alphaMorphism]
  nth_rw 1 [alphaMorphism_eq_leftUnitor_inv]
  simp only [comp_whiskerRight, Category.assoc]
  slice_lhs 4 5 => rw [associator_naturality_middle]
  have hpref :
      (λ_ H).inv ▷ H ≫ (η_ D H ▷ H) ▷ H ≫ (α_ D H H).hom ▷ H ≫ (α_ D (H ⊗ H) H).hom =
        (λ_ (H ⊗ H)).inv ≫ η_ D H ▷ (H ⊗ H) ≫ (α_ D H (H ⊗ H)).hom ≫ D ◁ (α_ H H H).inv := by
    have h1 : (λ_ H).inv ▷ H = (λ_ (H ⊗ H)).inv ≫ (α_ (𝟙_ C) H H).inv := by monoidal
    have h2 : (α_ (𝟙_ C) H H).inv ≫ (η_ D H ▷ H) ▷ H =
        η_ D H ▷ (H ⊗ H) ≫ (α_ (D ⊗ H) H H).inv := by
      rw [associator_inv_naturality_left]
    have h3 :
        (α_ (D ⊗ H) H H).inv ≫ (α_ D H H).hom ▷ H ≫ (α_ D (H ⊗ H) H).hom =
          (α_ D H (H ⊗ H)).hom ≫ D ◁ (α_ H H H).inv := by
      monoidal
    rw [h1, Category.assoc]
    slice_lhs 2 3 => rw [h2]
    rw [Category.assoc, Category.assoc, h3]
  slice_lhs 1 4 => rw [hpref]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]

private lemma assoc_inv_braid_gamma_braid_gamma (H : BraceTriple C) :
    (α_ H.X H.X H.X).inv ≫ ((β_ H.X H.X).inv ≫ H.gamma) ▷ H.X ≫
        (β_ H.X H.X).inv ≫ H.gamma =
      H.X ◁ ((β_ H.X H.X).inv ≫ H.mulBT) ≫ (β_ H.X H.X).inv ≫ H.gamma := by
  rw [comp_whiskerRight, Category.assoc]
  slice_lhs 3 4 => rw [braiding_inv_naturality_left]
  rw [Category.assoc (β_ H.X (H.X ⊗ H.X)).inv, H.gamma_gamma, ← H.mulBT_def]
  have hyb := @yang_baxter C _ _ (reverseBraiding C) H.X H.X H.X
  have hyb' :
      (α_ H.X H.X H.X).inv ≫ (β_ H.X H.X).inv ▷ H.X ≫ (β_ H.X (H.X ⊗ H.X)).inv ≫
          (α_ H.X H.X H.X).inv =
        H.X ◁ (β_ H.X H.X).inv ≫ (β_ (H.X ⊗ H.X) H.X).inv := by
    rw [braiding_tensor_right_inv, braiding_tensor_left_inv]
    change (α_ H.X H.X H.X).inv ≫ (β_ H.X H.X).inv ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
        H.X ◁ (β_ H.X H.X).inv ≫ (α_ H.X H.X H.X).inv ≫ (β_ H.X H.X).inv ▷ H.X ≫
        (α_ H.X H.X H.X).hom =
      H.X ◁ (β_ H.X H.X).inv ≫ (α_ H.X H.X H.X).inv ≫ (β_ H.X H.X).inv ▷ H.X ≫
        (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).inv at hyb
    have hcomp := congrArg (· ≫ (α_ H.X H.X H.X).inv) hyb
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hcomp
  slice_lhs 1 4 => rw [hyb']
  slice_lhs 2 3 => rw [← braiding_inv_naturality_right]
  rw [Category.assoc (H.X ◁ H.mulBT), ← Category.assoc (H.X ◁ (β_ H.X H.X).inv),
    ← MonoidalCategory.whiskerLeft_comp]

private lemma comul_comp_alphaMorphism_endMul (H : BraceTriple C) (D : C)
    [ExactPairing D H.X] (f g : H.X ⟶ H.X) :
    H.hopf.comul ≫ ((f ≫ alphaMorphism D H.gamma) ⊗ₘ (g ≫ alphaMorphism D H.gamma)) ≫
        (ExactPairing.endMonObj D H.X).mul =
      (λ_ H.X).inv ≫ η_ D H.X ▷ H.X ≫ (α_ D H.X H.X).hom ≫
        D ◁ (H.X ◁ (H.hopf.comul ≫ (f ⊗ₘ g) ≫ (β_ H.X H.X).inv ≫ H.mulBT) ≫
          (β_ H.X H.X).inv ≫ H.gamma) := by
  rw [← tensorHom_comp_tensorHom_assoc, alphaMorphism_tensor_alphaMorphism_mul,
    assoc_inv_braid_gamma_braid_gamma, ← Category.assoc H.hopf.comul (f ⊗ₘ g),
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc]

private lemma coeval_counit_one_gamma (H : BraceTriple C) (D : C) [ExactPairing D H.X] :
    (λ_ H.X).inv ≫ η_ D H.X ▷ H.X ≫ (α_ D H.X H.X).hom ≫
        D ◁ (H.X ◁ (H.hopf.counit ≫ H.hopf.one) ≫ (β_ H.X H.X).inv ≫ H.gamma) =
      H.hopf.counit ≫ η_ D H.X := by
  have hmid :
      H.X ◁ (H.hopf.counit ≫ H.hopf.one) ≫ (β_ H.X H.X).inv ≫ H.gamma =
        H.X ◁ H.hopf.counit ≫ (ρ_ H.X).hom := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      braiding_inv_naturality_right_assoc, H.one_gamma, braiding_inv_tensorUnit_left_assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [hmid, MonoidalCategory.whiskerLeft_comp]
  have hρ : (α_ D H.X (𝟙_ C)).hom ≫ D ◁ (ρ_ H.X).hom = (ρ_ (D ⊗ H.X)).hom := by monoidal
  slice_lhs 3 4 => rw [← associator_naturality_right]
  rw [Category.assoc]
  slice_lhs 4 5 => rw [hρ]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  have hunit : (λ_ (𝟙_ C)).inv ≫ η_ D H.X ▷ (𝟙_ C) ≫ (ρ_ (D ⊗ H.X)).hom = η_ D H.X := by
    have hlr : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv := by monoidal
    rw [hlr, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [hunit]

private lemma comul_id_tensor_inv_mulBT (H : BraceTriple C) :
    let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
    H.hopf.comul ≫ (𝟙 H.X ⊗ₘ inv H.braceAntipode) ≫ (β_ H.X H.X).inv ≫ H.mulBT =
      H.hopf.counit ≫ H.hopf.one := by
  let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
  let _ : HopfObj H.X := H.toHopfObjBT
  change H.hopf.comul ≫ (𝟙 H.X ⊗ₘ inv H.braceAntipode) ≫ (β_ H.X H.X).inv ≫ H.mulBT =
    H.hopf.counit ≫ H.hopf.one
  rw [id_tensorHom, braiding_inv_naturality_right_assoc]
  have hcoop := @coop_antipode_left C _ _ _ H.X H.toHopfObjBT H.isIso_braceAntipode
  change (H.hopf.comul ≫ (β_ H.X H.X).inv) ≫ inv H.braceAntipode ▷ H.X ≫ H.mulBT =
    H.hopf.counit ≫ H.hopf.one at hcoop
  rwa [Category.assoc] at hcoop

private lemma comul_inv_tensor_id_mulBT (H : BraceTriple C) :
    let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
    H.hopf.comul ≫ (inv H.braceAntipode ⊗ₘ 𝟙 H.X) ≫ (β_ H.X H.X).inv ≫ H.mulBT =
      H.hopf.counit ≫ H.hopf.one := by
  let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
  let _ : HopfObj H.X := H.toHopfObjBT
  change H.hopf.comul ≫ (inv H.braceAntipode ⊗ₘ 𝟙 H.X) ≫ (β_ H.X H.X).inv ≫ H.mulBT =
    H.hopf.counit ≫ H.hopf.one
  rw [tensorHom_id, braiding_inv_naturality_left_assoc]
  have hcoop := @coop_antipode_right C _ _ _ H.X H.toHopfObjBT H.isIso_braceAntipode
  change (H.hopf.comul ≫ (β_ H.X H.X).inv) ≫ H.X ◁ inv H.braceAntipode ≫ H.mulBT =
    H.hopf.counit ≫ H.hopf.one at hcoop
  rwa [Category.assoc] at hcoop

end InverseBetaHelpers

/-! ### Theorem `\label{inversebetaBT}` and Functor `P : BT^f ⥤ Post-Hopf` -/

section InverseBetaBT

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

namespace BraceTriple

/-- Theorem: for any brace triple `H` and exact pairing `(D, H.X)`,
`T_H⁻¹ ≫ α_H` is the two-sided convolution inverse of `α_H` in `ExactPairing.endMonObj D H.X`
over `H.hopf.toComonObj`. -/
theorem isEndConvInverse_alphaMorphism (H : BraceTriple C) (D : C) [ExactPairing D H.X] :
    let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
    isEndConvInverse D H.hopf.toComonObj (alphaMorphism D H.gamma)
      (inv H.braceAntipode ≫ alphaMorphism D H.gamma) := by
  let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
  rw [isEndConvInverse_iff]
  refine ⟨?_, ?_⟩
  · have hid : 𝟙 H.X ≫ alphaMorphism D H.gamma = alphaMorphism D H.gamma := Category.id_comp _
    nth_rw 1 [← hid]
    rw [comul_comp_alphaMorphism_endMul, comul_id_tensor_inv_mulBT, coeval_counit_one_gamma]
  · have hid : 𝟙 H.X ≫ alphaMorphism D H.gamma = alphaMorphism D H.gamma := Category.id_comp _
    nth_rw 2 [← hid]
    rw [comul_comp_alphaMorphism_endMul, comul_inv_tensor_id_mulBT, coeval_counit_one_gamma]

/-- For any brace triple `H` and exact pairing `(D, H.X)`, `alphaMorphism D H.gamma` is
convolution invertible over `H.hopf.toComonObj`. -/
theorem isAlphaConvInvertible (H : BraceTriple C) (D : C) [ExactPairing D H.X] :
    isAlphaConvInvertible D H.hopf.toComonObj H.gamma := by
  let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
  exact (isAlphaConvInvertible_iff D H.hopf.toComonObj H.gamma).mpr
    ⟨inv H.braceAntipode ≫ alphaMorphism D H.gamma, H.isEndConvInverse_alphaMorphism D⟩

/-- The post-Hopf algebra `(H, γ_H)` induced by any finite brace triple `(H, γ_H, T_H)`
(Theorem `\label{inversebetaBT}`). -/
@[expose]
noncomputable def toPostHopf (H : BraceTriple C) (hfin : H.isFinite) : PostHopf C :=
  let _ : HasLeftDual H.X := ((BraceTriple.isFinite_iff H).mp hfin).hasLeftDual
  let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
  PostHopf.mkOfExactPairing H.hopf H.gamma
    (inv H.braceAntipode ≫ alphaMorphism (ᘁH.X) H.gamma)
    (by
      let _ : ComonObj H.X := H.hopf.toComonObj
      refine
        { hom_counit := by
            rw [Comon.tensorObj_counit H.X H.X]
            exact H.gamma_counit
          hom_comul := by
            rw [Comon.tensorObj_comul H.X H.X, Category.assoc]
            exact H.gamma_comul })
    H.gamma_gamma
    H.gamma_mul
    (H.isEndConvInverse_alphaMorphism (ᘁH.X))

/-- Underlying object of `H.toPostHopf hfin` is `H.X`. -/
@[simp]
theorem toPostHopf_X (H : BraceTriple C) (hfin : H.isFinite) :
    (H.toPostHopf hfin).X = H.X := rfl

/-- Underlying Hopf algebra structure of `H.toPostHopf hfin` is `H.hopf`. -/
@[simp]
theorem toPostHopf_hopf (H : BraceTriple C) (hfin : H.isFinite) :
    (H.toPostHopf hfin).hopf = H.hopf := rfl

/-- Binary post-Hopf operation `postMul` of `H.toPostHopf hfin` is `H.gamma`. -/
@[simp]
theorem toPostHopf_postMul (H : BraceTriple C) (hfin : H.isFinite) :
    (H.toPostHopf hfin).postMul = H.gamma := rfl

/-- Characterization of `PostHopf.betaFor` on `H.toPostHopf hfin` for any exact pairing
`(D, H.X)`. -/
theorem betaFor_toPostHopf (H : BraceTriple C) (hfin : H.isFinite) (D : C)
    [p : ExactPairing D H.X] :
    let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
    @PostHopf.betaFor C _ _ _ (H.toPostHopf hfin) D p =
      inv H.braceAntipode ≫ alphaMorphism D H.gamma := by
  let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
  exact @PostHopf.betaFor_eq_of_isEndConvInverse C _ _ _ (H.toPostHopf hfin) D p _
    (H.isEndConvInverse_alphaMorphism D)

/-- Equation `\eqref{betaparticular}`: when `H` is finite and cocommutative,
`(H.toPostHopf hfin).betaFor D = T_H ≫ α_H`. -/
theorem betaFor_toPostHopf_of_isCocommutative (H : BraceTriple C) (hfin : H.isFinite)
    (hcoc : H.isCocommutative) (D : C) [p : ExactPairing D H.X] :
    @PostHopf.betaFor C _ _ _ (H.toPostHopf hfin) D p =
      H.braceAntipode ≫ alphaMorphism D H.gamma := by
  let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
  rw [H.betaFor_toPostHopf hfin D, H.inv_braceAntipode_of_isCocommutative hcoc]

/-- Equation `\eqref{betatildeparticular}`: when `H` is finite and cocommutative,
`(H.toPostHopf hfin).betaTilde = (H ◁ T_H) ≫ \widetilde{α}_H` for any exact pairing
`(D, H.X)`. -/
theorem betaTilde_toPostHopf_of_isCocommutative (H : BraceTriple C) (hfin : H.isFinite)
    (hcoc : H.isCocommutative) (D : C) [p : ExactPairing D H.X] :
    (H.toPostHopf hfin).betaTilde = H.X ◁ H.braceAntipode ≫ alphaTilde D H.gamma := by
  rw [@PostHopf.betaTilde_eq_betaTildeFor C _ _ _ (H.toPostHopf hfin) D p,
    @PostHopf.betaTildeFor_def C _ _ _ (H.toPostHopf hfin) D p,
    H.betaFor_toPostHopf_of_isCocommutative hfin hcoc D]
  change H.X ◁ (H.braceAntipode ≫ alphaMorphism D H.gamma) ≫
      (α_ H.X D H.X).inv ≫ ε_ D H.X ▷ H.X ≫ (λ_ H.X).hom = _
  rw [MonoidalCategory.whiskerLeft_comp_assoc, alphaTilde_def, evalContract_def]

end BraceTriple

end InverseBetaBT

section FunctorP

/-- Functor `P : \sf{BT^f} ⥤ \sf{Post}\textnormal{-}\sf{Hopf}` mapping `(H, γ_H, T_H)` to
`(H, γ_H)` and acting as the identity on underlying morphisms. -/
noncomputable def braceTripleFiniteToPostHopf (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] [BraidedCategory C] : BraceTripleFinite C ⥤ PostHopf C where
  obj H := H.obj.toPostHopf ((BraceTriple.isFiniteProp_apply H.obj).mp H.property)
  map f :=
    { hom := f.hom.hom
      isBimonHom := f.hom.isBimonHom
      postMul_hom := f.hom.gamma_hom }
  map_id _ := by apply PostHopf.hom_ext; rfl
  map_comp _ _ := by apply PostHopf.hom_ext; rfl

section FunctorPAPI

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Object action of `braceTripleFiniteToPostHopf`. -/
@[simp]
theorem braceTripleFiniteToPostHopf_obj (H : BraceTripleFinite C) :
    (braceTripleFiniteToPostHopf C).obj H =
      H.obj.toPostHopf ((BraceTriple.isFiniteProp_apply H.obj).mp H.property) := by rfl

/-- Morphism action of `braceTripleFiniteToPostHopf` on underlying morphisms. -/
@[simp]
theorem braceTripleFiniteToPostHopf_map {H B : BraceTripleFinite C} (f : H ⟶ B) :
    ((braceTripleFiniteToPostHopf C).map f).hom =
      eqToHom ((congrArg PostHopf.X (braceTripleFiniteToPostHopf_obj H)).trans
        (BraceTriple.toPostHopf_X H.obj _)) ≫
        f.hom.hom ≫
        eqToHom ((congrArg PostHopf.X (braceTripleFiniteToPostHopf_obj B)).trans
          (BraceTriple.toPostHopf_X B.obj _)).symm := by
  change f.hom.hom = eqToHom rfl ≫ f.hom.hom ≫ eqToHom rfl; simp

end FunctorPAPI

end FunctorP

/-! ### Functor `P' : \sf{cocBT^f} ⥤ \sf{cocPost}\textnormal{-}\sf{Hopf}^{\star}` -/

section FunctorPPrime

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

namespace BraceTriple

/-- `H.toPostHopf hfin` is cocommutative whenever `H` is a cocommutative brace triple. -/
theorem isCocommutative_toPostHopf (H : BraceTriple C) (hfin : H.isFinite)
    (hcoc : H.isCocommutative) : (H.toPostHopf hfin).isCocommutative := by
  rw [PostHopf.isCocommutative_iff]
  exact H.isCocommutative_iff.mp hcoc

/-- For any finite cocommutative brace triple `H`, `(H.toPostHopf hfin)` satisfies condition
`\eqref{property for betatilde2}` (`PostHopf.isBetaTildeComul`). -/
theorem isBetaTildeComul_toPostHopf (H : BraceTriple C) (hfin : H.isFinite)
    (hcoc : H.isCocommutative) : (H.toPostHopf hfin).isBetaTildeComul := by
  let _ : HasLeftDual H.X := ((BraceTriple.isFinite_iff H).mp hfin).hasLeftDual
  let _ : ComonObj H.X := H.hopf.toComonObj
  let hcocP : (H.toPostHopf hfin).isCocommutative := H.isCocommutative_toPostHopf hfin hcoc
  let p : ExactPairing (ᘁH.X) (H.toPostHopf hfin).X := inferInstanceAs (ExactPairing (ᘁH.X) H.X)
  let _ : IsComonHom (alphaTilde (ᘁH.X) H.gamma) :=
    @PostHopf.isComonHom_alphaTilde C _ _ _ (H.toPostHopf hfin) hcocP (ᘁH.X) p
  have hα :
      alphaTilde (ᘁH.X) H.gamma ≫ H.hopf.comul =
        (H.hopf.comul ⊗ₘ H.hopf.comul) ≫ tensorμ H.X H.X H.X H.X ≫
          (alphaTilde (ᘁH.X) H.gamma ⊗ₘ alphaTilde (ᘁH.X) H.gamma) :=
    @PostHopf.alphaTilde_comul C _ _ _ (H.toPostHopf hfin) hcocP (ᘁH.X) p
  rw [PostHopf.isBetaTildeComul_iff,
    H.betaTilde_toPostHopf_of_isCocommutative hfin hcoc (ᘁH.X)]
  change (H.X ◁ H.braceAntipode ≫ alphaTilde (ᘁH.X) H.gamma) ≫ H.hopf.comul =
    (H.hopf.comul ⊗ₘ H.hopf.comul) ≫ tensorμ H.X H.X H.X H.X ≫
      ((H.X ◁ H.braceAntipode ≫ alphaTilde (ᘁH.X) H.gamma) ⊗ₘ
        (H.X ◁ H.braceAntipode ≫ alphaTilde (ᘁH.X) H.gamma))
  rw [Category.assoc, hα]
  have h1 :
      H.X ◁ H.braceAntipode ≫ (H.hopf.comul ⊗ₘ H.hopf.comul) =
        (H.hopf.comul ⊗ₘ H.hopf.comul) ≫
          ((𝟙 H.X ⊗ₘ 𝟙 H.X) ⊗ₘ (H.braceAntipode ⊗ₘ H.braceAntipode)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      H.braceAntipode_comul_of_isCocommutative hcoc]
    nth_rw 1 [← Category.comp_id H.hopf.comul]
    rw [← tensorHom_comp_tensorHom, tensorHom_id, id_whiskerRight]
  have hnat :
      ((𝟙 H.X ⊗ₘ 𝟙 H.X) ⊗ₘ (H.braceAntipode ⊗ₘ H.braceAntipode)) ≫
          tensorμ H.X H.X H.X H.X =
        tensorμ H.X H.X H.X H.X ≫
          (H.X ◁ H.braceAntipode ⊗ₘ H.X ◁ H.braceAntipode) := by
    simpa only [id_tensorHom] using
      tensorμ_natural (𝟙 H.X) (𝟙 H.X) H.braceAntipode H.braceAntipode
  slice_lhs 1 2 => rw [h1]
  slice_lhs 2 3 => rw [hnat]
  simp only [Category.assoc, tensorHom_comp_tensorHom]

/-- For any finite cocommutative brace triple `H`, `H.toPostHopf hfin` lies in
`CocPostHopfStar C`. -/
theorem isCocommutativeStar_toPostHopf (H : BraceTriple C) (hfin : H.isFinite)
    (hcoc : H.isCocommutative) : (H.toPostHopf hfin).isCocommutativeStar :=
  (PostHopf.isCocommutativeStar_iff _).mpr
    ⟨H.isCocommutative_toPostHopf hfin hcoc, H.isBetaTildeComul_toPostHopf hfin hcoc⟩

end BraceTriple

end FunctorPPrime

section FunctorPPrimeDefs

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Full subcategory inclusion `\sf{cocBT^f} ⥤ \sf{BT^f}`. -/
def cocBraceTripleFiniteToBraceTripleFinite :
    CocBraceTripleFinite C ⥤ BraceTripleFinite C :=
  ObjectProperty.ιOfLE fun H h =>
    (BraceTriple.isFiniteProp_apply H).mpr
      ((BraceTriple.isFiniteCocommutative_iff H).mp
        ((BraceTriple.isFiniteCocommutativeProp_apply H).mp h)).2

/-- Functor `P' : \sf{cocBT^f} ⥤ \sf{cocPost}\textnormal{-}\sf{Hopf}^{\star}` restricting
`P : \sf{BT^f} ⥤ \sf{Post}\textnormal{-}\sf{Hopf}` to cocommutative finite brace triples. -/
noncomputable def cocBraceTripleFiniteToCocPostHopfStar :
    CocBraceTripleFinite C ⥤ CocPostHopfStar C :=
  ObjectProperty.lift (PostHopf.isCocommutativeStarProp C)
    (cocBraceTripleFiniteToBraceTripleFinite C ⋙ braceTripleFiniteToPostHopf C)
    fun H => by
      have hH := (BraceTriple.isFiniteCocommutative_iff H.obj).mp
        ((BraceTriple.isFiniteCocommutativeProp_apply H.obj).mp H.property)
      rw [PostHopf.isCocommutativeStarProp_apply]
      exact H.obj.isCocommutativeStar_toPostHopf hH.2 hH.1

end FunctorPPrimeDefs

section FunctorPPrimeAPI

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

@[simp]
theorem cocBraceTripleFiniteToBraceTripleFinite_obj (H : CocBraceTripleFinite C) :
    ((cocBraceTripleFiniteToBraceTripleFinite C).obj H).obj = H.obj := by rfl

@[simp]
theorem cocBraceTripleFiniteToBraceTripleFinite_map {H B : CocBraceTripleFinite C}
    (f : H ⟶ B) :
    ((cocBraceTripleFiniteToBraceTripleFinite C).map f).hom =
      eqToHom (cocBraceTripleFiniteToBraceTripleFinite_obj H) ≫ f.hom ≫
        eqToHom (cocBraceTripleFiniteToBraceTripleFinite_obj B).symm := by
  change f.hom = eqToHom rfl ≫ f.hom ≫ eqToHom rfl; simp

@[simp]
theorem cocBraceTripleFiniteToCocPostHopfStar_obj (H : CocBraceTripleFinite C) :
    ((cocBraceTripleFiniteToCocPostHopfStar C).obj H).obj =
      H.obj.toPostHopf ((BraceTriple.isFiniteCocommutative_iff H.obj).mp
        ((BraceTriple.isFiniteCocommutativeProp_apply H.obj).mp H.property)).2 := by rfl

@[simp]
theorem cocBraceTripleFiniteToCocPostHopfStar_map {H B : CocBraceTripleFinite C} (f : H ⟶ B) :
    ((cocBraceTripleFiniteToCocPostHopfStar C).map f).hom.hom =
      eqToHom ((congrArg PostHopf.X (cocBraceTripleFiniteToCocPostHopfStar_obj H)).trans
        (BraceTriple.toPostHopf_X H.obj _)) ≫
        f.hom.hom ≫
        eqToHom ((congrArg PostHopf.X (cocBraceTripleFiniteToCocPostHopfStar_obj B)).trans
          (BraceTriple.toPostHopf_X B.obj _)).symm := by
  change f.hom.hom = eqToHom rfl ≫ f.hom.hom ≫ eqToHom rfl; simp

end FunctorPPrimeAPI

section FunctorPPrimeComp

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Commutativity of `P'` with the subcategory inclusions into `\sf{BT^f}` and
`\sf{Post}\textnormal{-}\sf{Hopf}` (left vertical square of Figure 1). -/
@[simp]
theorem cocBraceTripleFiniteToCocPostHopfStar_comp_ι :
    cocBraceTripleFiniteToCocPostHopfStar C ⋙ (PostHopf.isCocommutativeStarProp C).ι =
      cocBraceTripleFiniteToBraceTripleFinite C ⋙ braceTripleFiniteToPostHopf C := by
  rfl

/-- Commutativity of the subcategory inclusions `cocBT^f ↪ BT^f ↪ BT` and
`cocBT^f ↪ cocBT ↪ BT` (Figure 1). -/
@[simp]
theorem cocBraceTripleFiniteToBraceTripleFinite_comp_ι :
    cocBraceTripleFiniteToBraceTripleFinite C ⋙ (BraceTriple.isFiniteProp C).ι =
      cocBraceTripleFiniteToCocBraceTriple C ⋙ (BraceTriple.isCocommutativeProp C).ι := by
  refine CategoryTheory.Functor.ext (fun _ => by simp) (fun {H B} f => BraceTriple.hom_ext ?_)
  simp [BraceTriple.eqToHom_hom]

end FunctorPPrimeComp

/-! ### Theorem `\label{iso2}`: Strict Isomorphism `cocPost-Hopf★ ≅ cocBT^f` -/

section IsoTwo

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

namespace BraceTriple

/-- For any finite brace triple `H`, the subadjacent multiplication `\widehat{\mu}_H` of
`H.toPostHopf hfin` equals `H.mulBT`. -/
theorem muHat_toPostHopf_eq_mulBT (H : BraceTriple C) (hfin : H.isFinite) :
    (H.toPostHopf hfin).muHat = H.mulBT := by
  rw [PostHopf.muHat_def, H.mulBT_def]
  rfl

/-- Equation L960: for any finite cocommutative brace triple `H`,
`(H.toPostHopf hfin).lambdaHat = γ_H ∘ (T_H ⊗ λ_H) ∘ δ_H`. -/
theorem lambdaHat_toPostHopf_eq_comul_braceAntipode_antipode_gamma (H : BraceTriple C)
    (hfin : H.isFinite) (hcoc : H.isCocommutative) :
    (H.toPostHopf hfin).lambdaHat =
      H.hopf.comul ≫ (H.braceAntipode ⊗ₘ H.hopf.antipode) ≫ H.gamma := by
  let _ : HasLeftDual H.X := ((BraceTriple.isFinite_iff H).mp hfin).hasLeftDual
  let _ : HopfObj H.X := H.hopf
  let _ : IsCommComonObj H.X := H.isCocommutative_iff.mp hcoc
  rw [PostHopf.lambdaHat_eq_of_isCocommutative (H.toPostHopf hfin)
      (H.isCocommutative_toPostHopf hfin hcoc)]
  change H.hopf.comul ≫ H.hopf.antipode ▷ H.X ≫ (H.toPostHopf hfin).betaTilde = _
  rw [H.betaTilde_toPostHopf_of_isCocommutative hfin hcoc (ᘁH.X),
    alphaTilde_eq_braiding_inv_comp]
  change H.hopf.comul ≫ H.hopf.antipode ▷ H.X ≫ H.X ◁ H.braceAntipode ≫
      (β_ H.X H.X).inv ≫ H.gamma = _
  have hcomul : H.hopf.comul ≫ (β_ H.X H.X).inv = H.hopf.comul :=
    (Iso.comp_inv_eq (β_ H.X H.X)).mpr (IsCommComonObj.comul_comm H.X).symm
  rw [← tensorHom_def_assoc, braiding_inv_naturality_assoc, ← Category.assoc H.hopf.comul,
    hcomul]

/-- Lines 963–965: for any finite cocommutative brace triple `H`,
`id_H *_{BT} \widehat{λ}_H = ε_H ≫ η_H`. -/
theorem comul_whiskerLeft_lambdaHat_toPostHopf_mulBT (H : BraceTriple C)
    (hfin : H.isFinite) (hcoc : H.isCocommutative) :
    H.hopf.comul ≫ H.X ◁ (H.toPostHopf hfin).lambdaHat ≫ H.mulBT =
      H.hopf.counit ≫ H.hopf.one := by
  have hconv := (H.toPostHopf hfin).comul_whiskerLeft_lambdaHat_muHat
    (H.isCocommutative_toPostHopf hfin hcoc)
  change H.hopf.comul ≫ H.X ◁ (H.toPostHopf hfin).lambdaHat ≫ (H.toPostHopf hfin).muHat =
    H.hopf.counit ≫ H.hopf.one at hconv
  rwa [H.muHat_toPostHopf_eq_mulBT hfin] at hconv

/-- Lines 959–966: for any finite cocommutative brace triple `H`,
`(H.toPostHopf hfin).lambdaHat = H.braceAntipode`. -/
theorem lambdaHat_toPostHopf_eq_braceAntipode (H : BraceTriple C) (hfin : H.isFinite)
    (hcoc : H.isCocommutative) :
    (H.toPostHopf hfin).lambdaHat = H.braceAntipode := by
  let _ : HopfObj H.X := H.toHopfObjBT
  have hleft : Conv.ofHom H.braceAntipode * Conv.ofHom (𝟙 H.X) = (1 : Conv H.X H.X) :=
    (Conv.unitOfHopfObj H.X).inv_val
  have hright :
      Conv.ofHom (𝟙 H.X) * Conv.ofHom (show H.X ⟶ H.X from (H.toPostHopf hfin).lambdaHat) =
        (1 : Conv H.X H.X) := by
    ext
    rw [Conv.asHom_mul, Conv.asHom_ofHom, Conv.asHom_ofHom, Conv.asHom_one,
      id_whiskerRight, Category.id_comp]
    exact H.comul_whiskerLeft_lambdaHat_toPostHopf_mulBT hfin hcoc
  exact Conv.ofHom.injective (left_inv_eq_right_inv hleft hright).symm

/-- Pointwise round-trip `(G'' ∘ Q) (P' H) = H` for any `H : CocBraceTripleFinite C`. -/
theorem toPostHopf_toHopfBrace_toBraceTriple (H : CocBraceTripleFinite C) :
    (cocHopfBraceFiniteToCocBraceTripleFinite C).obj
        ((cocPostHopfStarToCocHopfBraceFinite C).obj
          ((cocBraceTripleFiniteToCocPostHopfStar C).obj H)) =
      H := by
  have hH := (BraceTriple.isFiniteCocommutative_iff H.obj).mp
    ((BraceTriple.isFiniteCocommutativeProp_apply H.obj).mp H.property)
  let P0 := H.obj.toPostHopf hH.2
  have hcoc : P0.isCocommutative := H.obj.isCocommutative_toPostHopf hH.2 hH.1
  have hstar : P0.isBetaTildeComul := H.obj.isBetaTildeComul_toPostHopf hH.2 hH.1
  let HS : SHopfBrace C :=
    ⟨P0.toHopfBrace hcoc hstar,
      (HopfBrace.isSHopfBraceObjProp_apply _).mpr
        ((P0.toHopfBrace hcoc hstar).isSHopfBrace_of_isCocommutative
          (P0.isCocommutative_toHopfBrace hcoc hstar))⟩
  have hS :
      (cocHopfBraceToSHopfBrace C).obj
          ((cocHopfBraceFiniteToCocHopfBrace C).obj
            ((cocPostHopfStarToCocHopfBraceFinite C).obj
              ((cocBraceTripleFiniteToCocPostHopfStar C).obj H))) =
        HS := by
    refine ObjectProperty.FullSubcategory.ext ?_
    simp [HS, P0]
  refine ObjectProperty.FullSubcategory.ext ?_
  rw [cocHopfBraceFiniteToCocBraceTripleFinite_obj, hS]
  refine BraceTriple.ext_of_heq rfl HEq.rfl ?_ ?_
  · apply heq_of_eq
    change (P0.toHopfBrace hcoc hstar).gamma = H.obj.gamma
    rw [PostHopf.toHopfBrace_gamma]
    rfl
  · apply heq_of_eq
    change P0.lambdaHat = H.obj.braceAntipode
    exact H.obj.lambdaHat_toPostHopf_eq_braceAntipode hH.2 hH.1

end BraceTriple

namespace PostHopf

/-- Pointwise round-trip on `PostHopf`: constructing the subadjacent Hopf brace from
`H.subadjacentHopfObj hcoc hstar`, passing to `BraceTriple` via `SHopfBrace.toBraceTriple`, and
converting back via `BraceTriple.toPostHopf` recovers `H` (using `\eqref{Ghat=mH}`). -/
theorem toHopfBrace_toBraceTriple_toPostHopf (H : PostHopf C) (hcoc : H.isCocommutative)
    (hstar : H.isBetaTildeComul) :
    let HB := H.toHopfBrace hcoc hstar
    let HS : SHopfBrace C :=
      ⟨HB, (HopfBrace.isSHopfBraceObjProp_apply HB).mpr
        (HB.isSHopfBrace_of_isCocommutative (H.isCocommutative_toHopfBrace hcoc hstar))⟩
    HS.toBraceTriple.toPostHopf ((BraceTriple.isFinite_iff _).mpr H.isFinite) = H := by
  refine PostHopf.ext_of_heq rfl HEq.rfl (heq_of_eq ?_)
  rw [BraceTriple.toPostHopf_postMul, SHopfBrace.toBraceTriple_gamma,
    HopfBrace.gamma_eq_hopfBraceGamma, toHopfBrace_hopf₁, toHopfBrace_hopf₂]
  exact H.hopfBraceGamma_subadjacentHopfObj hcoc hstar

end PostHopf

private lemma BraceTriple.toPostHopf_congr {H₁ H₂ : BraceTriple C} (h : H₁ = H₂)
    (hfin₁ : H₁.isFinite) (hfin₂ : H₂.isFinite) :
    H₁.toPostHopf hfin₁ = H₂.toPostHopf hfin₂ := by
  subst h; rfl

private lemma eqToHom_sub_ph_hom {P : ObjectProperty (PostHopf C)}
    {A B : P.FullSubcategory} (h : A = B) :
    (eqToHom h).hom.hom = eqToHom (congrArg (fun Z : P.FullSubcategory => Z.obj.X) h) := by
  cases h; simp

private lemma eqToHom_sub_bt_hom {P : ObjectProperty (BraceTriple C)}
    {A B : P.FullSubcategory} (h : A = B) :
    (eqToHom h).hom.hom = eqToHom (congrArg (fun Z : P.FullSubcategory => Z.obj.X) h) := by
  cases h; simp

private lemma cocPostHopfStarToCocHopfBraceFinite_map_hom_hom_eq {H B : CocPostHopfStar C}
    (f : H ⟶ B) :
    ((cocPostHopfStarToCocHopfBraceFinite C).map f).hom.hom =
      eqToHom ((congrArg (fun Z : CocHopfBraceFinite C => Z.obj.X)
          (cocPostHopfStarToCocHopfBraceFinite_obj H)).trans
        ((congrArg HopfBrace.X (PostHopf.toCocHopfBraceFinite_obj H.obj _ _)).trans
          (PostHopf.toHopfBrace_X H.obj _ _))) ≫
        f.hom.hom ≫
        eqToHom ((congrArg (fun Z : CocHopfBraceFinite C => Z.obj.X)
            (cocPostHopfStarToCocHopfBraceFinite_obj B)).trans
          ((congrArg HopfBrace.X (PostHopf.toCocHopfBraceFinite_obj B.obj _ _)).trans
            (PostHopf.toHopfBrace_X B.obj _ _))).symm := by
  have hr :
      eqToHom ((congrArg (fun Z : CocHopfBraceFinite C => Z.obj.X)
          (cocPostHopfStarToCocHopfBraceFinite_obj H)).trans
        ((congrArg HopfBrace.X (PostHopf.toCocHopfBraceFinite_obj H.obj _ _)).trans
          (PostHopf.toHopfBrace_X H.obj _ _))) ≫
        f.hom.hom ≫
        eqToHom ((congrArg (fun Z : CocHopfBraceFinite C => Z.obj.X)
            (cocPostHopfStarToCocHopfBraceFinite_obj B)).trans
          ((congrArg HopfBrace.X (PostHopf.toCocHopfBraceFinite_obj B.obj _ _)).trans
            (PostHopf.toHopfBrace_X B.obj _ _))).symm =
        f.hom.hom := by
    change eqToHom rfl ≫ f.hom.hom ≫ eqToHom rfl = f.hom.hom
    simp
  exact (cocPostHopfStarToCocHopfBraceFinite_map_hom_hom f).trans hr.symm

end IsoTwo

section IsoTwoFunctors

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Theorem `\label{iso2}` (part 1): `(Q ⋙ G'') ⋙ P' = 𝟭 (CocPostHopfStar C)`. -/
@[simp]
theorem cocPostHopfStar_comp_cocBraceTripleFinite :
    (cocPostHopfStarToCocHopfBraceFinite C ⋙ cocHopfBraceFiniteToCocBraceTripleFinite C) ⋙
        cocBraceTripleFiniteToCocPostHopfStar C =
      𝟭 (CocPostHopfStar C) := by
  refine CategoryTheory.Functor.ext (fun H => ObjectProperty.FullSubcategory.ext ?_)
    (fun {H B} f => ObjectProperty.hom_ext _ (PostHopf.hom_ext ?_))
  · have hcoc := cocPostHopfStar_isCocommutative H
    have hstar := cocPostHopfStar_isBetaTildeComul H
    have hpt := H.obj.toHopfBrace_toBraceTriple_toPostHopf hcoc hstar
    let HB := H.obj.toHopfBrace hcoc hstar
    let HS : SHopfBrace C :=
      ⟨HB, (HopfBrace.isSHopfBraceObjProp_apply HB).mpr
        (HB.isSHopfBrace_of_isCocommutative (H.obj.isCocommutative_toHopfBrace hcoc hstar))⟩
    have hS :
        (cocHopfBraceToSHopfBrace C).obj
            ((cocHopfBraceFiniteToCocHopfBrace C).obj
              ((cocPostHopfStarToCocHopfBraceFinite C).obj H)) =
          HS :=
      ObjectProperty.FullSubcategory.ext (by simp [HS, HB])
    have hBT :
        ((cocHopfBraceFiniteToCocBraceTripleFinite C).obj
            ((cocPostHopfStarToCocHopfBraceFinite C).obj H)).obj =
          HS.toBraceTriple := by
      rw [cocHopfBraceFiniteToCocBraceTripleFinite_obj, hS]
    refine Eq.trans ?_ hpt
    exact (cocBraceTripleFiniteToCocPostHopfStar_obj _).trans
      (BraceTriple.toPostHopf_congr hBT _ _)
  · rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      PostHopf.comp_hom, PostHopf.comp_hom, Functor.comp_map, Functor.comp_map, Functor.id_map,
      cocBraceTripleFiniteToCocPostHopfStar_map, cocHopfBraceFiniteToCocBraceTripleFinite_map,
      cocPostHopfStarToCocHopfBraceFinite_map_hom_hom_eq,
      eqToHom_sub_ph_hom, eqToHom_sub_ph_hom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Theorem `\label{iso2}` (part 2): `P' ⋙ (Q ⋙ G'') = 𝟭 (CocBraceTripleFinite C)`. -/
@[simp]
theorem cocBraceTripleFinite_comp_cocPostHopfStar :
    cocBraceTripleFiniteToCocPostHopfStar C ⋙
        (cocPostHopfStarToCocHopfBraceFinite C ⋙ cocHopfBraceFiniteToCocBraceTripleFinite C) =
      𝟭 (CocBraceTripleFinite C) := by
  refine CategoryTheory.Functor.ext
    (fun H => BraceTriple.toPostHopf_toHopfBrace_toBraceTriple H)
    (fun {H B} f => ObjectProperty.hom_ext _ (BraceTriple.hom_ext ?_))
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    BraceTriple.comp_hom, BraceTriple.comp_hom, Functor.comp_map, Functor.comp_map,
    Functor.id_map, cocHopfBraceFiniteToCocBraceTripleFinite_map,
    cocPostHopfStarToCocHopfBraceFinite_map_hom_hom_eq,
    cocBraceTripleFiniteToCocPostHopfStar_map,
    eqToHom_sub_bt_hom, eqToHom_sub_bt_hom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Theorem `\label{iso2}`: strict categorical isomorphism
`\sf{cocPost}\textnormal{-}\sf{Hopf}^{\star} ≅ \sf{cocBT^f}` in `Cat`. -/
noncomputable def cocPostHopfStarIsoCocBraceTripleFinite :
    Cat.of (CocPostHopfStar C) ≅ Cat.of (CocBraceTripleFinite C) where
  hom :=
    (cocPostHopfStarToCocHopfBraceFinite C ⋙
      cocHopfBraceFiniteToCocBraceTripleFinite C).toCatHom
  inv := (cocBraceTripleFiniteToCocPostHopfStar C).toCatHom
  hom_inv_id := Cat.ext (cocPostHopfStar_comp_cocBraceTripleFinite C)
  inv_hom_id := Cat.ext (cocBraceTripleFinite_comp_cocPostHopfStar C)

@[simp]
lemma cocPostHopfStarIsoCocBraceTripleFinite_hom :
    (cocPostHopfStarIsoCocBraceTripleFinite C).hom =
      (cocPostHopfStarToCocHopfBraceFinite C ⋙
        cocHopfBraceFiniteToCocBraceTripleFinite C).toCatHom := by rfl

@[simp]
lemma cocPostHopfStarIsoCocBraceTripleFinite_inv :
    (cocPostHopfStarIsoCocBraceTripleFinite C).inv =
      (cocBraceTripleFiniteToCocPostHopfStar C).toCatHom := by rfl

end IsoTwoFunctors

/-! ### Corollary L968 and Figure 1 Commutativity -/

section CorollaryAndFigure1

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Diagram L940–943 and Figure 1 triangle commutativity: `P' ⋙ Q = F''`. -/
@[simp]
theorem cocBraceTripleFiniteToCocPostHopfStar_comp_cocPostHopfStarToCocHopfBraceFinite :
    cocBraceTripleFiniteToCocPostHopfStar C ⋙ cocPostHopfStarToCocHopfBraceFinite C =
      cocBraceTripleFiniteToCocHopfBraceFinite C := by
  calc
    cocBraceTripleFiniteToCocPostHopfStar C ⋙ cocPostHopfStarToCocHopfBraceFinite C
      = (cocBraceTripleFiniteToCocPostHopfStar C ⋙ cocPostHopfStarToCocHopfBraceFinite C) ⋙
          𝟭 (CocHopfBraceFinite C) := (Functor.comp_id _).symm
    _ = (cocBraceTripleFiniteToCocPostHopfStar C ⋙ cocPostHopfStarToCocHopfBraceFinite C) ⋙
          (cocHopfBraceFiniteToCocBraceTripleFinite C ⋙
            cocBraceTripleFiniteToCocHopfBraceFinite C) := by
          rw [cocHopfBraceFiniteToCocBraceTripleFinite_comp_inv]
    _ = (cocBraceTripleFiniteToCocPostHopfStar C ⋙
            (cocPostHopfStarToCocHopfBraceFinite C ⋙
              cocHopfBraceFiniteToCocBraceTripleFinite C)) ⋙
          cocBraceTripleFiniteToCocHopfBraceFinite C := rfl
    _ = 𝟭 (CocBraceTripleFinite C) ⋙ cocBraceTripleFiniteToCocHopfBraceFinite C := by
          rw [cocBraceTripleFinite_comp_cocPostHopfStar]
    _ = cocBraceTripleFiniteToCocHopfBraceFinite C := Functor.id_comp _

/-- Figure 1 triangle factorization for `Q`: `Q = (Q ⋙ G'') ⋙ F''`. -/
theorem cocPostHopfStarToCocHopfBraceFinite_eq_comp :
    cocPostHopfStarToCocHopfBraceFinite C =
      (cocPostHopfStarToCocHopfBraceFinite C ⋙ cocHopfBraceFiniteToCocBraceTripleFinite C) ⋙
        cocBraceTripleFiniteToCocHopfBraceFinite C := by
  calc
    cocPostHopfStarToCocHopfBraceFinite C
      = cocPostHopfStarToCocHopfBraceFinite C ⋙ 𝟭 (CocHopfBraceFinite C) :=
          (Functor.comp_id _).symm
    _ = cocPostHopfStarToCocHopfBraceFinite C ⋙
          (cocHopfBraceFiniteToCocBraceTripleFinite C ⋙
            cocBraceTripleFiniteToCocHopfBraceFinite C) := by
          rw [cocHopfBraceFiniteToCocBraceTripleFinite_comp_inv]
    _ = (cocPostHopfStarToCocHopfBraceFinite C ⋙
            cocHopfBraceFiniteToCocBraceTripleFinite C) ⋙
          cocBraceTripleFiniteToCocHopfBraceFinite C := rfl

/-- Figure 1 triangle factorization for `P'`: `P' = F'' ⋙ (G'' ⋙ P')`. -/
theorem cocBraceTripleFiniteToCocPostHopfStar_eq_comp :
    cocBraceTripleFiniteToCocPostHopfStar C =
      cocBraceTripleFiniteToCocHopfBraceFinite C ⋙
        (cocHopfBraceFiniteToCocBraceTripleFinite C ⋙
          cocBraceTripleFiniteToCocPostHopfStar C) := by
  calc
    cocBraceTripleFiniteToCocPostHopfStar C
      = 𝟭 (CocBraceTripleFinite C) ⋙ cocBraceTripleFiniteToCocPostHopfStar C :=
          (Functor.id_comp _).symm
    _ = (cocBraceTripleFiniteToCocHopfBraceFinite C ⋙
            cocHopfBraceFiniteToCocBraceTripleFinite C) ⋙
          cocBraceTripleFiniteToCocPostHopfStar C := by
          rw [cocBraceTripleFiniteToCocHopfBraceFinite_comp_inv]
    _ = cocBraceTripleFiniteToCocHopfBraceFinite C ⋙
          (cocHopfBraceFiniteToCocBraceTripleFinite C ⋙
            cocBraceTripleFiniteToCocPostHopfStar C) := rfl

/-- Strict round-trip `Q ⋙ (G'' ⋙ P') = 𝟭 (CocPostHopfStar C)` (Corollary L968). -/
@[simp]
theorem cocPostHopfStarToCocHopfBraceFinite_comp_inv :
    cocPostHopfStarToCocHopfBraceFinite C ⋙
        (cocHopfBraceFiniteToCocBraceTripleFinite C ⋙
          cocBraceTripleFiniteToCocPostHopfStar C) =
      𝟭 (CocPostHopfStar C) := by
  exact cocPostHopfStar_comp_cocBraceTripleFinite C

/-- Strict round-trip `(G'' ⋙ P') ⋙ Q = 𝟭 (CocHopfBraceFinite C)` (Corollary L968). -/
@[simp]
theorem cocHopfBraceFinite_comp_cocPostHopfStarToCocHopfBraceFinite :
    (cocHopfBraceFiniteToCocBraceTripleFinite C ⋙
        cocBraceTripleFiniteToCocPostHopfStar C) ⋙
      cocPostHopfStarToCocHopfBraceFinite C =
      𝟭 (CocHopfBraceFinite C) := by
  calc
    (cocHopfBraceFiniteToCocBraceTripleFinite C ⋙
          cocBraceTripleFiniteToCocPostHopfStar C) ⋙
        cocPostHopfStarToCocHopfBraceFinite C
      = cocHopfBraceFiniteToCocBraceTripleFinite C ⋙
          (cocBraceTripleFiniteToCocPostHopfStar C ⋙
            cocPostHopfStarToCocHopfBraceFinite C) := rfl
    _ = cocHopfBraceFiniteToCocBraceTripleFinite C ⋙
          cocBraceTripleFiniteToCocHopfBraceFinite C := by
          rw [cocBraceTripleFiniteToCocPostHopfStar_comp_cocPostHopfStarToCocHopfBraceFinite]
    _ = 𝟭 (CocHopfBraceFinite C) := cocHopfBraceFiniteToCocBraceTripleFinite_comp_inv C

/-- Corollary L968: strict categorical isomorphism
`\sf{cocPost}\textnormal{-}\sf{Hopf}^{\star} ≅ \sf{cocHBr^f}` in `Cat`, completing the triple
isomorphism `\sf{cocBT^f} ≅ \sf{cocHBr^f} ≅ \sf{cocPost}\textnormal{-}\sf{Hopf}^{\star}`. -/
noncomputable def cocPostHopfStarIsoCocHopfBraceFinite :
    Cat.of (CocPostHopfStar C) ≅ Cat.of (CocHopfBraceFinite C) where
  hom := (cocPostHopfStarToCocHopfBraceFinite C).toCatHom
  inv :=
    (cocHopfBraceFiniteToCocBraceTripleFinite C ⋙
      cocBraceTripleFiniteToCocPostHopfStar C).toCatHom
  hom_inv_id := Cat.ext (cocPostHopfStarToCocHopfBraceFinite_comp_inv C)
  inv_hom_id := Cat.ext (cocHopfBraceFinite_comp_cocPostHopfStarToCocHopfBraceFinite C)

@[simp]
lemma cocPostHopfStarIsoCocHopfBraceFinite_hom :
    (cocPostHopfStarIsoCocHopfBraceFinite C).hom =
      (cocPostHopfStarToCocHopfBraceFinite C).toCatHom := by rfl

@[simp]
lemma cocPostHopfStarIsoCocHopfBraceFinite_inv :
    (cocPostHopfStarIsoCocHopfBraceFinite C).inv =
      (cocHopfBraceFiniteToCocBraceTripleFinite C ⋙
        cocBraceTripleFiniteToCocPostHopfStar C).toCatHom := by rfl

end CorollaryAndFigure1

/-! ### Simultaneous Figure 1 Non-Degeneracy Witnesses in `ModuleCat.{0} ℚ` -/

section NonDegeneracyWitnesses

/-- The 4-dimensional linearized `ZMod 4` skew brace transported along `P'` into
`CocPostHopfStar (ModuleCat.{0} ℚ)`. -/
noncomputable def zmod4RatPostHopfStar : CocPostHopfStar (ModuleCat.{0} ℚ) :=
  (cocBraceTripleFiniteToCocPostHopfStar (ModuleCat.{0} ℚ)).obj zmod4RatCocBraceTripleFinite

@[simp]
lemma zmod4RatPostHopfStar_obj :
    zmod4RatPostHopfStar.obj = zmod4RatBraceTriple.toPostHopf zmod4RatBraceTriple_isFinite :=
  (cocBraceTripleFiniteToCocPostHopfStar_obj zmod4RatCocBraceTripleFinite).trans
    (BraceTriple.toPostHopf_congr zmod4RatCocBraceTripleFinite_obj _ _)

/-- The 4-dimensional linearized `ZMod 4` skew brace transported along `Q ∘ P'` into
`CocHopfBraceFinite (ModuleCat.{0} ℚ)`. -/
noncomputable def zmod4RatHopfBraceFinite : CocHopfBraceFinite (ModuleCat.{0} ℚ) :=
  (cocPostHopfStarToCocHopfBraceFinite (ModuleCat.{0} ℚ)).obj zmod4RatPostHopfStar

@[simp]
lemma zmod4RatHopfBraceFinite_obj :
    zmod4RatHopfBraceFinite.obj =
      zmod4RatPostHopfStar.obj.toHopfBrace
        (cocPostHopfStar_isCocommutative zmod4RatPostHopfStar)
        (cocPostHopfStar_isBetaTildeComul zmod4RatPostHopfStar) := by
  rfl

/-- Simultaneous separation witness in `CocPostHopfStar (ModuleCat.{0} ℚ)`: the underlying
Hopf multiplication `hopf.mul` is distinct from the subadjacent multiplication `muHat`. -/
theorem zmod4RatPostHopfStar_mul_ne_muHat :
    zmod4RatPostHopfStar.obj.hopf.mul ≠ zmod4RatPostHopfStar.obj.muHat := by
  rw [zmod4RatPostHopfStar_obj]
  change zmod4RatBraceTriple.hopf.mul ≠
    (zmod4RatBraceTriple.toPostHopf zmod4RatBraceTriple_isFinite).muHat
  rw [BraceTriple.muHat_toPostHopf_eq_mulBT]
  exact zmod4RatBraceTriple_mul_ne_mulBT

/-- Simultaneous separation witness in `CocPostHopfStar (ModuleCat.{0} ℚ)`: the underlying
Hopf antipode `hopf.antipode` is distinct from the subadjacent antipode `lambdaHat`. -/
theorem zmod4RatPostHopfStar_antipode_ne_lambdaHat :
    zmod4RatPostHopfStar.obj.hopf.antipode ≠ zmod4RatPostHopfStar.obj.lambdaHat := by
  rw [zmod4RatPostHopfStar_obj]
  change zmod4RatBraceTriple.hopf.antipode ≠
    (zmod4RatBraceTriple.toPostHopf zmod4RatBraceTriple_isFinite).lambdaHat
  rw [BraceTriple.lambdaHat_toPostHopf_eq_braceAntipode zmod4RatBraceTriple
    zmod4RatBraceTriple_isFinite zmod4RatBraceTriple_isCocommutative]
  exact zmod4RatBraceTriple_antipode_ne_braceAntipode

/-- Simultaneous separation witness in `CocHopfBraceFinite (ModuleCat.{0} ℚ)`: the two Hopf
multiplications `hopf₁.mul` and `hopf₂.mul` are distinct. -/
theorem zmod4RatHopfBraceFinite_mul₁_ne_mul₂ :
    zmod4RatHopfBraceFinite.obj.hopf₁.mul ≠ zmod4RatHopfBraceFinite.obj.hopf₂.mul := by
  rw [zmod4RatHopfBraceFinite_obj]
  change zmod4RatPostHopfStar.obj.hopf.mul ≠
    (zmod4RatPostHopfStar.obj.subadjacentHopfObj
      (cocPostHopfStar_isCocommutative zmod4RatPostHopfStar)
      (cocPostHopfStar_isBetaTildeComul zmod4RatPostHopfStar)).mul
  rw [PostHopf.subadjacentHopfObj_mul]
  exact zmod4RatPostHopfStar_mul_ne_muHat

/-- Simultaneous separation witness in `CocHopfBraceFinite (ModuleCat.{0} ℚ)`: the two Hopf
antipodes `hopf₁.antipode` and `hopf₂.antipode` are distinct. -/
theorem zmod4RatHopfBraceFinite_antipode₁_ne_antipode₂ :
    zmod4RatHopfBraceFinite.obj.hopf₁.antipode ≠
      zmod4RatHopfBraceFinite.obj.hopf₂.antipode := by
  rw [zmod4RatHopfBraceFinite_obj]
  change zmod4RatPostHopfStar.obj.hopf.antipode ≠
    (zmod4RatPostHopfStar.obj.subadjacentHopfObj
      (cocPostHopfStar_isCocommutative zmod4RatPostHopfStar)
      (cocPostHopfStar_isBetaTildeComul zmod4RatPostHopfStar)).antipode
  rw [PostHopf.subadjacentHopfObj_antipode]
  exact zmod4RatPostHopfStar_antipode_ne_lambdaHat

/-- Simultaneous non-triviality witness in `CocPostHopfStar (ModuleCat.{0} ℚ)`: `postMul` is
distinct from the trivial counit action. -/
theorem zmod4RatPostHopfStar_postMul_ne_trivial :
    zmod4RatPostHopfStar.obj.postMul ≠
      (zmod4RatPostHopfStar.obj.hopf.counit ▷ zmod4RatPostHopfStar.obj.X) ≫
        (λ_ zmod4RatPostHopfStar.obj.X).hom := by
  rw [zmod4RatPostHopfStar_obj]
  exact zmod4RatBraceTriple_gamma_ne_trivial

end NonDegeneracyWitnesses

end Papers.arxiv_2311_05235
