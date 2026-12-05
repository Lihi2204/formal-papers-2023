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

public import Mathlib.CategoryTheory.Category.Cat
public import Papers.arxiv_2311_05235.HopfBraces

/-!
# Brace Triples and the Categorical Isomorphism with `s`-Hopf Braces

This file formalizes Section 2 of `arXiv:2311.05235v1` under standard Lean axioms, establishing
the structural properties of brace triples and the strict categorical isomorphisms between brace
triples and `s`-Hopf braces (together with their cocommutative and finite cocommutative
subcategories).

## Main declarations

* `Papers.arxiv_2311_05235.BraceTriple.gamma_one`: unit compatibility
  `γ_H ∘ (H ⊗ η_H) = ε_H ⊗ η_H`.
* `Papers.arxiv_2311_05235.BraceTriple.comul_whiskerRight_braceAntipode_gamma_iff`: equivalence
  of `(vi.5)` with `γ_H ∘ (H ⊗ T_H⁻¹) ∘ c_{H,H}⁻¹ ∘ δ_H = λ_H⁻¹`.
* `Papers.arxiv_2311_05235.BraceTriple.toHopfObjBT`,
  `Papers.arxiv_2311_05235.BraceTriple.hopfBraceGamma_toHopfObjBT`,
  `Papers.arxiv_2311_05235.BraceTriple.toHopfBrace`,
  `Papers.arxiv_2311_05235.BraceTriple.toSHopfBrace`: associated `s`-Hopf brace `(H, H_BT)`.
* `Papers.arxiv_2311_05235.BraceTriple.modObj`,
  `Papers.arxiv_2311_05235.BraceTriple.isModAlgebra`: left `H_BT`-module algebra structure.
* `Papers.arxiv_2311_05235.BraceTriple.braceAntipode_comp_braceAntipode_of_isCocommutative`,
  `Papers.arxiv_2311_05235.BraceTriple.Hom.braceAntipode_hom`: involutivity of `T_H` in the
  cocommutative case and compatibility of `T_H` with morphisms.
* `Papers.arxiv_2311_05235.SHopfBrace.toBraceTriple`: brace triple `(H₁, Γ_{H₁}, λ_H²)` from an
  `s`-Hopf brace.
* `Papers.arxiv_2311_05235.braceTripleToSHopfBrace`,
  `Papers.arxiv_2311_05235.sHopfBraceToBraceTriple`,
  `Papers.arxiv_2311_05235.braceTripleIsoSHopfBrace`,
  `Papers.arxiv_2311_05235.cocBraceTripleIsoCocHopfBrace`,
  `Papers.arxiv_2311_05235.cocBraceTripleFiniteIsoCocHopfBraceFinite`: strict categorical
  isomorphisms in `Cat`.

## Source correspondence

* `main.tex` (`arXiv:2311.05235v1`), Section 2, L464–668:
  - Remark `\label{olde6}`: `BraceTriple.gamma_one`.
  - Remark `\label{olde75}`: `BraceTriple.comul_whiskerRight_braceAntipode_gamma_iff`,
    `BraceTriple.comul_braiding_inv_whiskerLeft_inv_braceAntipode_gamma`.
  - Remark `\label{TB-cocTB}`: `BraceTriple.gamma_braiding_comul_of_isCommComonObj`,
    `BraceTriple.braceAntipode_comul_of_isCocommutative`,
    `BraceTriple.isComonHom_braceAntipode_of_isCocommutative`,
    `BraceTriple.mul_gamma_braceAntipode_comul_of_isCommComonObj`,
    `BraceTriple.inv_antipode_of_isCocommutative`,
    `BraceTriple.comul_whiskerRight_braceAntipode_gamma_of_isCocommutative`,
    `BraceTriple.inv_braceAntipode_comul_whiskerRight_gamma_of_isCocommutative`,
    `BraceTriple.comul_whiskerLeft_eq_inv_whiskerRight_of_isCocommutative`.
  - Theorem `\label{Prop Brace TB}` and `\eqref{Gbt=gamma}`: `BraceTriple.toHopfObjBT`,
    `BraceTriple.hopfBraceGamma_toHopfObjBT`, `BraceTriple.toHopfBrace`,
    `BraceTriple.isSHopfBrace_toHopfBrace`, `BraceTriple.toSHopfBrace`.
  - Corollary L590 and Remark L596: `BraceTriple.modObj`, `BraceTriple.isModAlgebra`,
    `BraceTriple.cocommutativityClass`.
  - Corollary `\label{TH2=ID}`: `BraceTriple.braceAntipode_comp_braceAntipode_of_isCocommutative`,
    `BraceTriple.inv_braceAntipode_of_isCocommutative`,
    `BraceTriple.comul_whiskerLeft_iff_whiskerRight_of_isCommComonObj`.
  - Corollary `\label{compat ant}`: `BraceTriple.Hom.mulBT_hom`,
    `BraceTriple.Hom.isBimonHomBT`, `BraceTriple.Hom.braceAntipode_hom`.
  - Theorem `\label{sHB to BT}` and Theorem `\label{iso1}`: `SHopfBrace.toBraceTriple`,
    `braceTripleToSHopfBrace`, `sHopfBraceToBraceTriple`, `braceTripleIsoSHopfBrace`.
  - Corollary `\label{Cor iso cocHB cocTB}` and finite restrictions:
    `cocBraceTripleToCocHopfBrace`, `cocHopfBraceToCocBraceTriple`,
    `cocBraceTripleIsoCocHopfBrace`, `cocBraceTripleFiniteToCocHopfBraceFinite`,
    `cocHopfBraceFiniteToCocBraceTripleFinite`, `cocBraceTripleFiniteIsoCocHopfBraceFinite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_05235

open CategoryTheory MonoidalCategory BraidedCategory
open MonObj ComonObj BimonObj HopfObj ModObj

universe v u

namespace BraceTriple

section Remarks

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Remark `\label{olde6}`: for any brace triple `H`, `γ_H ∘ (H ⊗ η_H) = ε_H ⊗ η_H`. -/
@[reassoc]
theorem gamma_one (H : BraceTriple C) :
    H.X ◁ H.hopf.one ≫ H.gamma = (ρ_ H.X).hom ≫ H.hopf.counit ≫ H.hopf.one := by
  let _ : HopfObj H.X := H.hopf
  let _ : IsComonHom H.gamma := H.isComonHom_gamma
  exact smul_one_of_smul_mul_of_isComonHom H.gamma H.gamma_mul

/-- Remark `\label{olde75}`: under `(vi.1)` and invertibility of `λ_H` and `T_H`, condition
`(vi.5)` (`γ_H ∘ (T_H ⊗ H) ∘ δ_H = λ_H⁻¹ ∘ T_H`) is equivalent to
`γ_H ∘ (H ⊗ T_H⁻¹) ∘ c_{H,H}⁻¹ ∘ δ_H = λ_H⁻¹`. -/
theorem comul_whiskerRight_braceAntipode_gamma_iff {X : C} (hopf : HopfObj X)
    (gamma : X ⊗ X ⟶ X) (T : X ⟶ X) [IsIso hopf.antipode] [IsIso T]
    (hT_comul : T ≫ hopf.comul = hopf.comul ≫ (T ⊗ₘ T) ≫ (β_ X X).hom) :
    hopf.comul ≫ T ▷ X ≫ gamma = T ≫ inv hopf.antipode ↔
      hopf.comul ≫ (β_ X X).inv ≫ X ◁ inv T ≫ gamma = inv hopf.antipode := by
  constructor
  · intro h
    have hinv : inv T ≫ hopf.comul = hopf.comul ≫ (β_ X X).inv ≫ (inv T ⊗ₘ inv T) := by
      rw [← cancel_epi T, IsIso.hom_inv_id_assoc]
      slice_rhs 1 2 => rw [hT_comul]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [tensorHom_comp_tensorHom, IsIso.hom_inv_id, tensorHom_id, id_whiskerRight,
        Category.comp_id]
    have hswap : X ◁ inv T = (inv T ⊗ₘ inv T) ≫ T ▷ X := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, IsIso.inv_hom_id,
        Category.comp_id, id_tensorHom]
    rw [hswap, Category.assoc]
    have h1 : hopf.comul ≫ (β_ X X).inv ≫ (inv T ⊗ₘ inv T) ≫ T ▷ X ≫ gamma =
        (hopf.comul ≫ (β_ X X).inv ≫ (inv T ⊗ₘ inv T)) ≫ T ▷ X ≫ gamma := by
      simp only [Category.assoc]
    rw [h1, ← hinv, Category.assoc, h, IsIso.inv_hom_id_assoc]
  · intro h
    have hswap : T ▷ X = (T ⊗ₘ T) ≫ X ◁ inv T := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        IsIso.hom_inv_id, tensorHom_id]
    rw [hswap, Category.assoc, ← Iso.hom_inv_id_assoc (β_ X X) (X ◁ inv T ≫ gamma)]
    have h1 : hopf.comul ≫ (T ⊗ₘ T) ≫ (β_ X X).hom ≫ (β_ X X).inv ≫ X ◁ inv T ≫ gamma =
        (hopf.comul ≫ (T ⊗ₘ T) ≫ (β_ X X).hom) ≫ (β_ X X).inv ≫ X ◁ inv T ≫ gamma := by
      simp only [Category.assoc]
    rw [h1, ← hT_comul, Category.assoc, h]

/-- Equation `\eqref{olde75}` for a brace triple `H`:
`γ_H ∘ (H ⊗ T_H⁻¹) ∘ c_{H,H}⁻¹ ∘ δ_H = λ_H⁻¹`. -/
@[reassoc]
theorem comul_braiding_inv_whiskerLeft_inv_braceAntipode_gamma (H : BraceTriple C) :
    let _ : IsIso H.hopf.antipode := H.isIso_antipode
    let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
    H.hopf.comul ≫ (β_ H.X H.X).inv ≫ H.X ◁ inv H.braceAntipode ≫ H.gamma =
      inv H.hopf.antipode := by
  let _ : IsIso H.hopf.antipode := H.isIso_antipode
  let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
  exact (comul_whiskerRight_braceAntipode_gamma_iff H.hopf H.gamma H.braceAntipode
    H.braceAntipode_comul).mp H.comul_whiskerRight_braceAntipode_gamma

/-- Remark `\label{TB-cocTB}` (part 1): condition `(i)` of Definition `\label{BTdef}` holds
automatically whenever the underlying Hopf algebra is cocommutative. -/
theorem gamma_braiding_comul_of_isCommComonObj {X : C} (hopf : HopfObj X)
    (gamma : X ⊗ X ⟶ X) (hcoc : @IsCommComonObj C _ _ _ X hopf.toComonObj) :
    hopf.comul ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ gamma ▷ X =
      (hopf.comul ≫ (β_ X X).hom) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫
        (α_ X X X).inv ≫ gamma ▷ X := by
  rw [@IsCommComonObj.comul_comm C _ _ _ X hopf.toComonObj hcoc]

/-- Remark `\label{TB-cocTB}` (part 2): in a cocommutative brace triple, axiom `(vi.1)` simplifies
to `δ_H ∘ T_H = (T_H ⊗ T_H) ∘ δ_H`. -/
@[reassoc]
theorem braceAntipode_comul_of_isCocommutative (H : BraceTriple C) (hcoc : H.isCocommutative) :
    H.braceAntipode ≫ H.hopf.comul =
      H.hopf.comul ≫ (H.braceAntipode ⊗ₘ H.braceAntipode) := by
  rw [H.braceAntipode_comul, braiding_naturality, ← Category.assoc,
    @IsCommComonObj.comul_comm C _ _ _ H.X H.hopf.toComonObj (H.isCocommutative_iff.mp hcoc)]

/-- Remark `\label{TB-cocTB}` (part 2'): in a cocommutative brace triple, `T_H` is a coalgebra
morphism. -/
theorem isComonHom_braceAntipode_of_isCocommutative (H : BraceTriple C) (hcoc : H.isCocommutative) :
    @IsComonHom C _ _ H.X H.X H.hopf.toComonObj H.hopf.toComonObj H.braceAntipode :=
  @IsComonHom.mk C _ _ H.X H.X H.hopf.toComonObj H.hopf.toComonObj H.braceAntipode
    H.braceAntipode_counit (H.braceAntipode_comul_of_isCocommutative hcoc)

/-- Remark `\label{TB-cocTB}` (part 3): condition `(vi.3)` holds automatically in the
cocommutative setting under `(vi.1)`. -/
theorem mul_gamma_braceAntipode_comul_of_isCommComonObj {X : C} (hopf : HopfObj X)
    (gamma : X ⊗ X ⟶ X) (T : X ⟶ X)
    (hcoc : @IsCommComonObj C _ _ _ X hopf.toComonObj)
    (hT_comul : T ≫ hopf.comul = hopf.comul ≫ (T ⊗ₘ T) ≫ (β_ X X).hom) :
    (T ≫ hopf.comul) ▷ X ≫ (α_ X X X).hom ≫ X ◁ gamma ≫ hopf.mul =
      (hopf.comul ≫ (T ⊗ₘ T)) ▷ X ≫ (α_ X X X).hom ≫ X ◁ gamma ≫ hopf.mul := by
  rw [hT_comul, braiding_naturality, ← Category.assoc hopf.comul,
    @IsCommComonObj.comul_comm C _ _ _ X hopf.toComonObj hcoc]

/-- Remark `\label{TB-cocTB}` (part 4): for a cocommutative brace triple, `λ_H⁻¹ = λ_H`. -/
theorem inv_antipode_of_isCocommutative (H : BraceTriple C) (hcoc : H.isCocommutative) :
    let _ : IsIso H.hopf.antipode := H.isIso_antipode
    inv H.hopf.antipode = H.hopf.antipode := by
  let _ : IsIso H.hopf.antipode := H.isIso_antipode
  exact IsIso.inv_eq_of_hom_inv_id
    (@HopfObj.antipode_antipode_of_isCommComonObj C _ _ _ H.X H.hopf
      (H.isCocommutative_iff.mp hcoc))

/-- Remark `\label{TB-cocTB}` (part 5): for a cocommutative brace triple, condition `(vi.5)`
becomes `γ_H ∘ (T_H ⊗ H) ∘ δ_H = λ_H ∘ T_H`. -/
@[reassoc]
theorem comul_whiskerRight_braceAntipode_gamma_of_isCocommutative (H : BraceTriple C)
    (hcoc : H.isCocommutative) :
    H.hopf.comul ≫ H.braceAntipode ▷ H.X ≫ H.gamma = H.braceAntipode ≫ H.hopf.antipode := by
  let _ : IsIso H.hopf.antipode := H.isIso_antipode
  rw [H.comul_whiskerRight_braceAntipode_gamma, H.inv_antipode_of_isCocommutative hcoc]

/-- Remark `\label{TB-cocTB}` (part 6): for a cocommutative brace triple,
`γ_H ∘ (T_H ⊗ H) ∘ δ_H ∘ T_H⁻¹ = λ_H`. -/
@[reassoc]
theorem inv_braceAntipode_comul_whiskerRight_gamma_of_isCocommutative (H : BraceTriple C)
    (hcoc : H.isCocommutative) :
    let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
    inv H.braceAntipode ≫ H.hopf.comul ≫ H.braceAntipode ▷ H.X ≫ H.gamma = H.hopf.antipode := by
  dsimp only
  let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
  rw [H.comul_whiskerRight_braceAntipode_gamma_of_isCocommutative hcoc, IsIso.inv_hom_id_assoc]

/-- Remark `\label{TB-cocTB}` (part 7): for a cocommutative brace triple,
`γ_H ∘ (H ⊗ T_H) ∘ δ_H = γ_H ∘ (T_H ⊗ H) ∘ δ_H ∘ T_H⁻¹`. -/
theorem comul_whiskerLeft_eq_inv_whiskerRight_of_isCocommutative (H : BraceTriple C)
    (hcoc : H.isCocommutative) :
    let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
    H.hopf.comul ≫ H.X ◁ H.braceAntipode ≫ H.gamma =
      inv H.braceAntipode ≫ H.hopf.comul ≫ H.braceAntipode ▷ H.X ≫ H.gamma := by
  dsimp only
  let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
  rw [H.comul_whiskerLeft_braceAntipode_gamma,
    H.inv_braceAntipode_comul_whiskerRight_gamma_of_isCocommutative hcoc]

end Remarks

section PropBraceTB

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Left unit law for `H.mulBT`. -/
theorem one_mulBT (H : BraceTriple C) :
    H.hopf.one ▷ H.X ≫ H.mulBT = (λ_ H.X).hom := by
  let _ : HopfObj H.X := H.hopf
  rw [H.mulBT_def, ← comp_whiskerRight_assoc, Bimon.one_comul, comp_whiskerRight_assoc,
    tensorHom_def, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, H.one_gamma]
  have hη : (λ_ (𝟙_ C)).inv ≫ η[H.X] ▷ 𝟙_ C = η[H.X] ≫ (ρ_ H.X).inv := by
    have hlr : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv := by monoidal
    rw [hlr, rightUnitor_inv_naturality]
  rw [← comp_whiskerRight_assoc, hη, comp_whiskerRight_assoc]
  have htri : (ρ_ H.X).inv ▷ H.X ≫ (α_ H.X (𝟙_ C) H.X).hom ≫ H.X ◁ (λ_ H.X).hom = 𝟙 _ := by
    monoidal
  slice_lhs 2 4 => rw [htri]
  rw [Category.id_comp, MonObj.one_mul]

/-- Right unit law for `H.mulBT`. -/
theorem mulBT_one (H : BraceTriple C) :
    H.X ◁ H.hopf.one ≫ H.mulBT = (ρ_ H.X).hom := by
  let _ : HopfObj H.X := H.hopf
  rw [H.mulBT_def, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, H.gamma_one,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    MonObj.mul_one]
  have h1 :
      Δ[H.X] ▷ 𝟙_ C ≫ (α_ H.X H.X (𝟙_ C)).hom ≫ H.X ◁ (ρ_ H.X).hom ≫ H.X ◁ ε[H.X] =
        (ρ_ H.X).hom ≫ Δ[H.X] ≫ H.X ◁ ε[H.X] := by
    have h2 : (α_ H.X H.X (𝟙_ C)).hom ≫ H.X ◁ (ρ_ H.X).hom = (ρ_ (H.X ⊗ H.X)).hom := by monoidal
    rw [← Category.assoc (α_ H.X H.X (𝟙_ C)).hom, h2, ← rightUnitor_naturality_assoc]
  slice_lhs 1 4 => rw [h1]
  rw [ComonObj.comul_counit, Iso.hom_inv_id, Category.id_comp]

/-- Counit compatibility for `H.mulBT`. -/
theorem mulBT_counit (H : BraceTriple C) :
    H.mulBT ≫ H.hopf.counit = (H.hopf.counit ⊗ₘ H.hopf.counit) ≫ (λ_ (𝟙_ C)).hom := by
  let _ : HopfObj H.X := H.hopf
  rw [H.mulBT_def, Category.assoc, Category.assoc, Category.assoc, Bimon.mul_counit,
    ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, H.gamma_counit,
    tensorHom_def_assoc, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ComonObj.counit_comul]
  simp only [Category.assoc, tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  have hpush :
      (λ_ H.X).inv ▷ H.X ≫ (α_ (𝟙_ C) H.X H.X).hom ≫ 𝟙_ C ◁ (ε[H.X] ▷ H.X) =
        (ε[H.X] ▷ H.X) ≫ (λ_ (𝟙_ C ⊗ H.X)).inv := by
    rw [leftUnitor_inv_naturality, ← Category.assoc]; congr 1; monoidal
  slice_lhs 1 3 => rw [hpush]
  simp only [Category.assoc]
  rw [← leftUnitor_inv_naturality_assoc]
  monoidal

/-- Comultiplication compatibility for `H.mulBT` (bimonoid axiom for `H_BT`). -/
theorem mulBT_comul (H : BraceTriple C) :
    H.mulBT ≫ H.hopf.comul =
      (H.hopf.comul ⊗ₘ H.hopf.comul) ≫ tensorμ H.X H.X H.X H.X ≫ (H.mulBT ⊗ₘ H.mulBT) := by
  let _ : HopfObj H.X := H.hopf
  let D : H.X ⟶ H.X ⊗ H.X ⊗ H.X := Δ[H.X] ≫ H.X ◁ Δ[H.X]
  let G_R : H.X ⊗ H.X ⟶ (H.X ⊗ H.X) ⊗ H.X :=
    Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).hom ≫ (α_ H.X H.X H.X).inv
  let G_L : H.X ⊗ H.X ⟶ (H.X ⊗ H.X) ⊗ H.X :=
    (Δ[H.X] ≫ (β_ H.X H.X).hom) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).hom ≫
      (α_ H.X H.X H.X).inv
  let swap5 : (H.X ⊗ H.X ⊗ H.X) ⊗ H.X ⊗ H.X ⟶ H.X ⊗ (H.X ⊗ H.X) ⊗ H.X ⊗ H.X :=
    (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X)).hom ≫ H.X ◁ tensorμ H.X H.X H.X H.X
  let finish : H.X ⊗ (H.X ⊗ H.X) ⊗ H.X ⟶ (H.X ⊗ H.X) ⊗ H.X ⊗ H.X :=
    H.X ◁ (α_ H.X H.X H.X).hom ≫ (α_ H.X H.X (H.X ⊗ H.X)).inv
  let Δ₃ : H.X ⟶ (H.X ⊗ H.X) ⊗ H.X ⊗ H.X := Δ[H.X] ≫ (Δ[H.X] ⊗ₘ Δ[H.X])
  have hΔ₃_D : D ≫ H.X ◁ (Δ[H.X] ▷ H.X) =
      Δ₃ ≫ (α_ (H.X ⊗ H.X) H.X H.X).inv ≫ (α_ H.X H.X H.X).hom ▷ H.X ≫
        (α_ H.X (H.X ⊗ H.X) H.X).hom := by
    simp only [D, Δ₃, tensorHom_def', Category.assoc]
    slice_rhs 1 2 => rw [ComonObj.comul_assoc]
    slice_rhs 3 4 => rw [← associator_naturality_left]
    slice_lhs 1 2 => rw [ComonObj.comul_assoc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    slice_lhs 3 4 => rw [← associator_naturality_middle]
    rw [← comp_whiskerRight_assoc, ComonObj.comul_assoc, comp_whiskerRight_assoc,
      comp_whiskerRight_assoc]
  have hpull_Δ :
      (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X)).hom ≫ H.X ◁ tensorμ H.X H.X H.X H.X ≫
          H.X ◁ (Δ[H.X] ▷ H.X ▷ (H.X ⊗ H.X)) =
        (H.X ◁ (Δ[H.X] ▷ H.X)) ▷ (H.X ⊗ H.X) ≫
          (α_ H.X ((H.X ⊗ H.X) ⊗ H.X) (H.X ⊗ H.X)).hom ≫
          H.X ◁ tensorμ (H.X ⊗ H.X) H.X H.X H.X := by
    have hnat_Δ : tensorμ H.X H.X H.X H.X ≫ (Δ[H.X] ▷ H.X ▷ (H.X ⊗ H.X)) =
        (Δ[H.X] ▷ H.X ▷ (H.X ⊗ H.X)) ≫ tensorμ (H.X ⊗ H.X) H.X H.X H.X := by
      simpa only [tensorHom_id, id_whiskerRight, Category.id_comp] using
        (tensorμ_natural Δ[H.X] (𝟙 H.X) (𝟙 H.X) (𝟙 H.X)).symm
    rw [← MonoidalCategory.whiskerLeft_comp, hnat_Δ, MonoidalCategory.whiskerLeft_comp,
      ← associator_naturality_middle_assoc]
  have hfront_D :
      (D ⊗ₘ Δ[H.X]) ≫ (H.X ◁ (Δ[H.X] ▷ H.X)) ▷ (H.X ⊗ H.X) =
        (Δ₃ ⊗ₘ Δ[H.X]) ≫
          ((α_ (H.X ⊗ H.X) H.X H.X).inv ≫ (α_ H.X H.X H.X).hom ▷ H.X ≫
            (α_ H.X (H.X ⊗ H.X) H.X).hom) ▷ (H.X ⊗ H.X) := by
    rw [← tensorHom_id (H.X ◁ (Δ[H.X] ▷ H.X)), tensorHom_comp_tensorHom, Category.comp_id,
      hΔ₃_D, ← tensorHom_id ((α_ _ _ _).inv ≫ _), tensorHom_comp_tensorHom, Category.comp_id]
  have hpull_tail : ∀ (G : H.X ⊗ H.X ⟶ (H.X ⊗ H.X) ⊗ H.X),
      H.X ◁ ((G ≫ H.gamma ▷ H.X) ⊗ₘ H.gamma) ≫ finish ≫ (μ[H.X] ⊗ₘ μ[H.X]) =
        H.X ◁ (G ▷ (H.X ⊗ H.X)) ≫
          (H.X ◁ (α_ (H.X ⊗ H.X) H.X (H.X ⊗ H.X)).hom ≫
            (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X ⊗ H.X)).inv) ≫
          (H.X ◁ H.gamma ⊗ₘ H.X ◁ H.gamma) ≫ (μ[H.X] ⊗ₘ μ[H.X]) := by
    intro G
    have h1 : ((G ≫ H.gamma ▷ H.X) ⊗ₘ H.gamma) = G ▷ (H.X ⊗ H.X) ≫ (H.gamma ▷ H.X ⊗ₘ H.gamma) := by
      rw [← tensorHom_id G, tensorHom_comp_tensorHom, Category.id_comp]
    have h2 : (H.gamma ▷ H.X ⊗ₘ H.gamma) ≫ (α_ H.X H.X H.X).hom =
        (α_ (H.X ⊗ H.X) H.X (H.X ⊗ H.X)).hom ≫ (H.gamma ⊗ₘ H.X ◁ H.gamma) := by
      rw [tensorHom_def, tensorHom_def, Category.assoc, associator_naturality_right,
        ← associator_naturality_left_assoc]
    have h3 : H.X ◁ (H.gamma ⊗ₘ H.X ◁ H.gamma) ≫ (α_ H.X H.X (H.X ⊗ H.X)).inv =
        (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X ⊗ H.X)).inv ≫ (H.X ◁ H.gamma ⊗ₘ H.X ◁ H.gamma) := by
      rw [tensorHom_def, tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_right, associator_inv_naturality_middle_assoc]
    simp only [finish, h1, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 1
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h2, MonoidalCategory.whiskerLeft_comp_assoc]
    slice_lhs 2 3 => rw [h3]
    simp only [Category.assoc]
  have hStepL :
      H.mulBT ≫ Δ[H.X] =
        (D ⊗ₘ Δ[H.X]) ≫ swap5 ≫ H.X ◁ ((G_L ≫ H.gamma ▷ H.X) ⊗ₘ H.gamma) ≫
          finish ≫ (μ[H.X] ⊗ₘ μ[H.X]) := by
    rw [hpull_tail G_L, H.mulBT_def, Category.assoc, Category.assoc, Category.assoc,
      BimonObj.mul_comul, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      H.gamma_comul]
    simp only [Category.assoc]
    have hsplitL :
        (Δ[H.X] ⊗ₘ (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫ (H.gamma ⊗ₘ H.gamma)) ≫
            tensorμ H.X H.X H.X H.X =
          (Δ[H.X] ⊗ₘ (Δ[H.X] ⊗ₘ Δ[H.X])) ≫ ((H.X ⊗ H.X) ◁ tensorμ H.X H.X H.X H.X) ≫
            tensorμ H.X H.X (H.X ⊗ H.X) (H.X ⊗ H.X) ≫ (H.X ◁ H.gamma ⊗ₘ H.X ◁ H.gamma) := by
      have hnat : ((H.X ⊗ H.X) ◁ (H.gamma ⊗ₘ H.gamma)) ≫ tensorμ H.X H.X H.X H.X =
          tensorμ H.X H.X (H.X ⊗ H.X) (H.X ⊗ H.X) ≫ (H.X ◁ H.gamma ⊗ₘ H.X ◁ H.gamma) := by
        simpa only [id_tensorHom, tensorHom_id, id_whiskerRight] using
          tensorμ_natural (𝟙 H.X) (𝟙 H.X) H.gamma H.gamma
      rw [← hnat]
      simp only [← Category.assoc]
      congr 1
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, Category.comp_id, Category.assoc]
    conv_lhs => rw [← Category.assoc (Δ[H.X] ⊗ₘ _), hsplitL]
    simp only [Category.assoc]
    have hfrontL : Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ (Δ[H.X] ⊗ₘ (Δ[H.X] ⊗ₘ Δ[H.X])) =
        (Δ₃ ⊗ₘ Δ[H.X]) ≫ (α_ (H.X ⊗ H.X) (H.X ⊗ H.X) (H.X ⊗ H.X)).hom := by
      rw [← associator_naturality, ← tensorHom_id Δ[H.X], tensorHom_comp_tensorHom_assoc,
        Category.id_comp]
    slice_lhs 1 3 => rw [hfrontL]
    simp only [G_L, swap5, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_rhs 2 4 => rw [hpull_Δ]
    slice_rhs 1 2 => rw [hfront_D]
    simp only [Category.assoc]; congr 1; simp only [← Category.assoc]; congr 2
    · simp only [tensorμ, braiding_tensor_right_hom, Category.assoc]; monoidal
    · simp only [id_tensorHom]
  have hStepR :
      (D ⊗ₘ Δ[H.X]) ≫ swap5 ≫ H.X ◁ ((G_R ≫ H.gamma ▷ H.X) ⊗ₘ H.gamma) ≫
          finish ≫ (μ[H.X] ⊗ₘ μ[H.X]) =
        (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫ (H.mulBT ⊗ₘ H.mulBT) := by
    rw [hpull_tail G_R]
    have hRHS_clean :
        (Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫ (H.mulBT ⊗ₘ H.mulBT) =
          (Δ₃ ⊗ₘ Δ[H.X]) ≫ tensorμ (H.X ⊗ H.X) (H.X ⊗ H.X) H.X H.X ≫
            ((α_ H.X H.X H.X).hom ⊗ₘ (α_ H.X H.X H.X).hom) ≫
            (H.X ◁ H.gamma ⊗ₘ H.X ◁ H.gamma) ≫ (μ[H.X] ⊗ₘ μ[H.X]) := by
      rw [H.mulBT_def, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
        ← tensorHom_comp_tensorHom]
      have hnat : tensorμ H.X H.X H.X H.X ≫ (Δ[H.X] ▷ H.X ⊗ₘ Δ[H.X] ▷ H.X) =
          ((Δ[H.X] ⊗ₘ Δ[H.X]) ⊗ₘ (𝟙 H.X ⊗ₘ 𝟙 H.X)) ≫
            tensorμ (H.X ⊗ H.X) (H.X ⊗ H.X) H.X H.X := by
        simpa only [tensorHom_id] using (tensorμ_natural Δ[H.X] Δ[H.X] (𝟙 H.X) (𝟙 H.X)).symm
      slice_lhs 2 3 => rw [hnat]
      simp only [Category.assoc]
      slice_lhs 1 2 =>
        rw [tensorHom_id, id_whiskerRight, tensorHom_comp_tensorHom, Category.comp_id]
      simp only [Category.assoc, Δ₃]
    rw [hRHS_clean]
    simp only [G_R, swap5, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 2 4 => rw [hpull_Δ]
    slice_lhs 1 2 => rw [hfront_D]
    simp only [Category.assoc]; congr 1; simp only [← Category.assoc]; congr 2
    simp only [tensorμ, tensorHom_def, braiding_tensor_left_hom, Category.assoc]; monoidal
  rw [hStepL]
  have hγ : G_R ≫ H.gamma ▷ H.X = G_L ≫ H.gamma ▷ H.X := by
    simpa only [G_R, G_L, Category.assoc] using H.gamma_braiding_comul
  rw [← hγ]
  exact hStepR

/-- Associativity of `H.mulBT`. -/
theorem mulBT_assoc (H : BraceTriple C) :
    H.mulBT ▷ H.X ≫ H.mulBT = (α_ H.X H.X H.X).hom ≫ H.X ◁ H.mulBT ≫ H.mulBT := by
  let _ : HopfObj H.X := H.hopf
  let Δ₂ : H.X ⟶ (H.X ⊗ H.X) ⊗ H.X := Δ[H.X] ≫ Δ[H.X] ▷ H.X
  let tail3 : H.X ⊗ (H.X ⊗ H.X) ⊗ H.X ⊗ H.X ⊗ H.X ⟶ H.X :=
    H.X ◁ ((H.X ⊗ H.X) ◁ (H.X ◁ H.gamma)) ≫ H.X ◁ (H.gamma ⊗ₘ H.gamma) ≫
      H.X ◁ μ[H.X] ≫ μ[H.X]
  have hγ4 : H.mulBT ▷ H.X ≫ H.gamma = (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.gamma := by
    have h := H.gamma_gamma; rw [← H.mulBT_def] at h; rw [h, Iso.hom_inv_id_assoc]
  have hLHS :
      H.mulBT ▷ H.X ≫ H.mulBT =
        (Δ₂ ⊗ₘ Δ[H.X]) ▷ H.X ≫ tensorμ (H.X ⊗ H.X) H.X H.X H.X ▷ H.X ≫
          (α_ ((H.X ⊗ H.X) ⊗ H.X) (H.X ⊗ H.X) H.X).hom ≫
          ((α_ H.X H.X H.X).hom ⊗ₘ (α_ H.X H.X H.X).hom) ≫
          (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X ⊗ H.X)).hom ≫ tail3 := by
    calc
      H.mulBT ▷ H.X ≫ H.mulBT =
        (H.mulBT ≫ Δ[H.X]) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ μ[H.X] := by
        rw [H.mulBT_def, ← comp_whiskerRight_assoc]
      _ = ((Δ[H.X] ⊗ₘ Δ[H.X]) ≫ tensorμ H.X H.X H.X H.X ≫ (H.mulBT ⊗ₘ H.mulBT)) ▷ H.X ≫
            (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ μ[H.X] := by rw [H.mulBT_comul]
      _ = (Δ[H.X] ⊗ₘ Δ[H.X]) ▷ H.X ≫ tensorμ H.X H.X H.X H.X ▷ H.X ≫
            (α_ (H.X ⊗ H.X) (H.X ⊗ H.X) H.X).hom ≫
            (H.mulBT ⊗ₘ ((α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.gamma)) ≫ μ[H.X] := by
        simp only [comp_whiskerRight, Category.assoc]; congr 2
        rw [tensorHom_def, comp_whiskerRight_assoc]
        slice_lhs 2 3 => rw [associator_naturality_middle]
        slice_lhs 1 2 => rw [associator_naturality_left]
        rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          tensorHom_def, Category.assoc, Category.assoc, hγ4]
      _ = _ := by
        rw [H.mulBT_def]
        have hstep1 :
            ((Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ μ[H.X]) ⊗ₘ
                ((α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.gamma)) =
              (Δ[H.X] ▷ H.X ⊗ₘ 𝟙 ((H.X ⊗ H.X) ⊗ H.X)) ≫
                ((α_ H.X H.X H.X).hom ⊗ₘ (α_ H.X H.X H.X).hom) ≫
                ((H.X ◁ H.gamma ≫ μ[H.X]) ⊗ₘ (H.X ◁ H.gamma ≫ H.gamma)) := by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
        have hstep2 :
            ((H.X ◁ H.gamma ≫ μ[H.X]) ⊗ₘ (H.X ◁ H.gamma ≫ H.gamma)) ≫ μ[H.X] =
              (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X ⊗ H.X)).hom ≫ tail3 := by
          rw [← tensorHom_comp_tensorHom_assoc, tensorHom_def'_assoc μ[H.X] H.gamma,
            MonObj.mul_assoc]
          simp only [tail3, ← Category.assoc]; congr 2; simp only [Category.assoc]
          rw [tensorHom_def_assoc, associator_naturality_right]
          slice_lhs 2 3 => rw [associator_naturality_right]
          slice_lhs 1 2 => rw [associator_naturality_middle]
          simp only [Category.assoc]; congr 1
          rw [tensorHom_def H.gamma H.gamma, MonoidalCategory.whiskerLeft_comp H.X]
          simp only [← MonoidalCategory.whiskerLeft_comp]; congr 1
          rw [MonoidalCategory.whiskerLeft_comp H.X (H.X ◁ H.gamma) H.gamma,
            ← whisker_exchange_assoc]
        rw [hstep1, Category.assoc, Category.assoc, hstep2]
        have hpull_Δ :
            tensorμ H.X H.X H.X H.X ▷ H.X ≫ (α_ (H.X ⊗ H.X) (H.X ⊗ H.X) H.X).hom ≫
                (Δ[H.X] ▷ H.X ⊗ₘ 𝟙 ((H.X ⊗ H.X) ⊗ H.X)) =
              ((Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X)) ▷ H.X ≫
                tensorμ (H.X ⊗ H.X) H.X H.X H.X ▷ H.X ≫
                (α_ ((H.X ⊗ H.X) ⊗ H.X) (H.X ⊗ H.X) H.X).hom := by
          rw [tensorHom_id, ← associator_naturality_left]
          have hnat : tensorμ H.X H.X H.X H.X ≫ (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) =
              (Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X) ≫ tensorμ (H.X ⊗ H.X) H.X H.X H.X := by
            simpa only [tensorHom_id, id_whiskerRight, Category.id_comp] using
              (tensorμ_natural Δ[H.X] (𝟙 H.X) (𝟙 H.X) (𝟙 H.X)).symm
          rw [← comp_whiskerRight_assoc, hnat, comp_whiskerRight_assoc]
        slice_lhs 2 4 => rw [hpull_Δ]
        have hfront : (Δ[H.X] ⊗ₘ Δ[H.X]) ▷ H.X ≫ ((Δ[H.X] ▷ H.X) ▷ (H.X ⊗ H.X)) ▷ H.X =
            (Δ₂ ⊗ₘ Δ[H.X]) ▷ H.X := by
          rw [← comp_whiskerRight, ← tensorHom_id (Δ[H.X] ▷ H.X), tensorHom_comp_tensorHom,
            Category.comp_id]
        slice_lhs 1 2 => rw [hfront]
        simp only [Category.assoc]; rfl
  have hRHS :
      (α_ H.X H.X H.X).hom ≫ H.X ◁ H.mulBT ≫ H.mulBT =
        (Δ₂ ⊗ₘ Δ[H.X]) ▷ H.X ≫
          (α_ ((H.X ⊗ H.X) ⊗ H.X) (H.X ⊗ H.X) H.X).hom ≫
          (α_ (H.X ⊗ H.X) H.X ((H.X ⊗ H.X) ⊗ H.X)).hom ≫
          (α_ H.X H.X (H.X ⊗ (H.X ⊗ H.X) ⊗ H.X)).hom ≫
          H.X ◁ (H.X ◁ (H.X ◁ (α_ H.X H.X H.X).hom)) ≫
          H.X ◁ (α_ H.X H.X (H.X ⊗ H.X ⊗ H.X)).inv ≫
          H.X ◁ tensorμ H.X H.X H.X (H.X ⊗ H.X) ≫ tail3 := by
    rw [H.mulBT_def, whisker_exchange_assoc, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 7 8 => rw [← MonoidalCategory.whiskerLeft_comp, H.gamma_mul]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hinner :
        H.X ◁ (Δ[H.X] ▷ H.X) ≫ H.X ◁ (α_ H.X H.X H.X).hom ≫ H.X ◁ (H.X ◁ H.gamma) ≫
            Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X =
          Δ[H.X] ▷ (H.X ⊗ H.X) ≫ (H.X ⊗ H.X) ◁ (Δ[H.X] ▷ H.X) ≫
            (H.X ⊗ H.X) ◁ (α_ H.X H.X H.X).hom ≫ tensorμ H.X H.X H.X (H.X ⊗ H.X) ≫
            ((H.X ⊗ H.X) ◁ (H.X ◁ H.gamma)) := by
      have h4 : (H.X ⊗ H.X) ◁ (H.X ◁ H.gamma) ≫ tensorμ H.X H.X H.X H.X =
          tensorμ H.X H.X H.X (H.X ⊗ H.X) ≫ ((H.X ⊗ H.X) ◁ (H.X ◁ H.gamma)) := by
        simpa only [tensorHom_id, id_tensorHom, id_whiskerRight] using
          tensorμ_natural (𝟙 H.X) (𝟙 H.X) (𝟙 H.X) H.gamma
      slice_lhs 3 4 => rw [whisker_exchange]
      slice_lhs 2 3 => rw [whisker_exchange]
      slice_lhs 1 2 => rw [whisker_exchange]
      simp only [Category.assoc]
      slice_lhs 4 5 => rw [h4]
    slice_lhs 4 8 =>
      simp only [← MonoidalCategory.whiskerLeft_comp]
      rw [hinner]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hfrontR :
        (α_ H.X H.X H.X).hom ≫ Δ[H.X] ▷ (H.X ⊗ H.X) ≫ (α_ H.X H.X (H.X ⊗ H.X)).hom ≫
            H.X ◁ (Δ[H.X] ▷ (H.X ⊗ H.X)) ≫ H.X ◁ ((H.X ⊗ H.X) ◁ (Δ[H.X] ▷ H.X)) =
          (Δ₂ ⊗ₘ Δ[H.X]) ▷ H.X ≫
            (α_ ((H.X ⊗ H.X) ⊗ H.X) (H.X ⊗ H.X) H.X).hom ≫
            (α_ (H.X ⊗ H.X) H.X ((H.X ⊗ H.X) ⊗ H.X)).hom ≫
            (α_ H.X H.X (H.X ⊗ (H.X ⊗ H.X) ⊗ H.X)).hom ≫
            H.X ◁ (α_ H.X H.X ((H.X ⊗ H.X) ⊗ H.X)).inv := by
      have hco1 :
          Δ[H.X] ▷ (H.X ⊗ H.X) ≫ (α_ H.X H.X (H.X ⊗ H.X)).hom ≫ H.X ◁ (Δ[H.X] ▷ (H.X ⊗ H.X)) =
            (Δ₂ ▷ (H.X ⊗ H.X)) ≫ (α_ H.X H.X H.X).hom ▷ (H.X ⊗ H.X) ≫
              (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X)).hom := by
        dsimp only [Δ₂]
        rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, ComonObj.comul_assoc,
          comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc]
      slice_lhs 2 4 => rw [hco1]
      slice_lhs 1 2 => rw [← associator_naturality_left]
      slice_lhs 4 5 => rw [← associator_naturality_right]
      slice_lhs 3 4 => rw [← whisker_exchange]
      slice_lhs 2 3 => rw [← associator_naturality_middle]
      slice_lhs 1 2 => rw [← comp_whiskerRight, ← tensorHom_def]
      simp only [Category.assoc]; congr 1; monoidal
    slice_lhs 1 5 => rw [hfrontR]
    simp only [Category.assoc]; congr 4
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← associator_inv_naturality_right,
      MonoidalCategory.whiskerLeft_comp_assoc]
  rw [hLHS, hRHS]; congr 1; simp only [← Category.assoc]; congr 1
  simp only [tensorμ, tensorHom_def, Category.assoc]; monoidal

/-- Right antipode law for `H.toHopfObjBT`: `Δ ≫ H ◁ T ≫ μ_BT = ε ≫ η`. -/
theorem antipode_right_BT (H : BraceTriple C) :
    H.hopf.comul ≫ H.X ◁ H.braceAntipode ≫ H.mulBT = H.hopf.counit ≫ H.hopf.one := by
  let _ : HopfObj H.X := H.hopf
  rw [H.mulBT_def, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  slice_lhs 1 2 => rw [ComonObj.comul_assoc_flip]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    H.comul_whiskerLeft_braceAntipode_gamma]
  exact HopfObj.antipode_right H.X

/-- Left antipode law for `H.toHopfObjBT`: `Δ ≫ T ▷ H ≫ μ_BT = ε ≫ η`. -/
theorem antipode_left_BT (H : BraceTriple C) :
    H.hopf.comul ≫ H.braceAntipode ▷ H.X ≫ H.mulBT = H.hopf.counit ≫ H.hopf.one := by
  let _ : HopfObj H.X := H.hopf
  let _ : IsIso H.hopf.antipode := H.isIso_antipode
  rw [H.mulBT_def, ← comp_whiskerRight_assoc, H.mul_gamma_braceAntipode_comul,
    comp_whiskerRight_assoc]
  slice_lhs 1 2 => rw [ComonObj.comul_assoc_flip]
  simp only [Category.assoc]
  have hpush :
      (α_ H.X H.X H.X).inv ≫ (H.braceAntipode ⊗ₘ H.braceAntipode) ▷ H.X ≫
          (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma =
        H.braceAntipode ⊗ₘ (H.braceAntipode ▷ H.X ≫ H.gamma) := by
    rw [← tensorHom_id (H.braceAntipode ⊗ₘ H.braceAntipode), ← associator_inv_naturality_assoc,
      Iso.inv_hom_id_assoc, tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id]
  slice_lhs 3 6 => rw [hpush]
  have hmerge :
      H.X ◁ Δ[H.X] ≫ (H.braceAntipode ⊗ₘ (H.braceAntipode ▷ H.X ≫ H.gamma)) =
        H.braceAntipode ⊗ₘ (Δ[H.X] ≫ H.braceAntipode ▷ H.X ≫ H.gamma) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  slice_lhs 2 3 => rw [hmerge]
  rw [H.comul_whiskerRight_braceAntipode_gamma]
  have hsplit : (H.braceAntipode ⊗ₘ (H.braceAntipode ≫ inv 𝒮[H.X])) =
      (H.braceAntipode ⊗ₘ H.braceAntipode) ≫ H.X ◁ inv 𝒮[H.X] := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [hsplit]
  have hT_inv : Δ[H.X] ≫ (H.braceAntipode ⊗ₘ H.braceAntipode) =
      H.braceAntipode ≫ Δ[H.X] ≫ (β_ H.X H.X).inv := by
    rw [← Category.assoc H.braceAntipode, Iso.eq_comp_inv, Category.assoc, H.braceAntipode_comul]
  slice_lhs 1 2 => rw [hT_inv]
  simp only [Category.assoc]
  rw [← Category.assoc Δ[H.X] (β_ H.X H.X).inv, coop_antipode_right, ← Category.assoc,
    H.braceAntipode_counit]

/-- Theorem `\label{Prop Brace TB}` (part 1): the Hopf algebra structure
`H_BT = (H, η_H, μ_H^{BT}, ε_H, δ_H, T_H)` induced by a brace triple `(H, γ_H, T_H)`. -/
@[expose, instance_reducible]
def toHopfObjBT (H : BraceTriple C) : HopfObj H.X where
  one := H.hopf.one
  mul := H.mulBT
  one_mul := H.one_mulBT
  mul_one := H.mulBT_one
  mul_assoc := H.mulBT_assoc
  counit := H.hopf.counit
  comul := H.hopf.comul
  counit_comul := H.hopf.counit_comul
  comul_counit := H.hopf.comul_counit
  comul_assoc := H.hopf.comul_assoc
  mul_comul := H.mulBT_comul
  one_comul := H.hopf.one_comul
  mul_counit := H.mulBT_counit
  one_counit := H.hopf.one_counit
  antipode := H.braceAntipode
  antipode_left := H.antipode_left_BT
  antipode_right := H.antipode_right_BT

@[simp]
lemma toHopfObjBT_one (H : BraceTriple C) : H.toHopfObjBT.one = H.hopf.one := rfl

@[simp]
lemma toHopfObjBT_mul (H : BraceTriple C) : H.toHopfObjBT.mul = H.mulBT := rfl

@[simp]
lemma toHopfObjBT_counit (H : BraceTriple C) : H.toHopfObjBT.counit = H.hopf.counit := rfl

@[simp]
lemma toHopfObjBT_comul (H : BraceTriple C) : H.toHopfObjBT.comul = H.hopf.comul := rfl

@[simp]
lemma toHopfObjBT_toComonObj (H : BraceTriple C) :
    H.toHopfObjBT.toComonObj = H.hopf.toComonObj := rfl

@[simp]
lemma toHopfObjBT_antipode (H : BraceTriple C) :
    H.toHopfObjBT.antipode = H.braceAntipode := rfl

/-- Equation `\eqref{Gbt=gamma}`: the Hopf brace action `Γ_H^{BT}` associated to
`(H, H_BT)` coincides with `γ_H`. -/
@[simp]
theorem hopfBraceGamma_toHopfObjBT (H : BraceTriple C) :
    hopfBraceGamma H.hopf H.toHopfObjBT = H.gamma := by
  let _ : HopfObj H.X := H.hopf
  rw [hopfBraceGamma_def, toHopfObjBT_mul, H.mulBT_def]
  have hsplit :
      (𝒮[H.X] ⊗ₘ (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ μ[H.X])) ≫ μ[H.X] =
        H.X ◁ (Δ[H.X] ▷ H.X) ≫ H.X ◁ (α_ H.X H.X H.X).hom ≫
          (α_ H.X H.X (H.X ⊗ H.X)).inv ≫ ((𝒮[H.X] ▷ H.X ≫ μ[H.X]) ⊗ₘ H.gamma) ≫ μ[H.X] := by
    have h1 : (𝒮[H.X] ⊗ₘ (Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ μ[H.X])) =
        H.X ◁ (Δ[H.X] ▷ H.X) ≫ H.X ◁ (α_ H.X H.X H.X).hom ≫
          (𝒮[H.X] ⊗ₘ H.X ◁ H.gamma) ≫ H.X ◁ μ[H.X] := by
      rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc]
      congr 2; slice_lhs 2 3 => rw [whisker_exchange]
      rw [← Category.assoc, ← tensorHom_def']
    have hma : H.X ◁ μ[H.X] ≫ μ[H.X] = (α_ H.X H.X H.X).inv ≫ μ[H.X] ▷ H.X ≫ μ[H.X] := by
      rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
    rw [h1, Category.assoc, Category.assoc, Category.assoc, hma]; congr 2
    have h2 : (𝒮[H.X] ⊗ₘ H.X ◁ H.gamma) ≫ (α_ H.X H.X H.X).inv =
        (α_ H.X H.X (H.X ⊗ H.X)).inv ≫ (𝒮[H.X] ▷ H.X ⊗ₘ H.gamma) := by
      rw [tensorHom_def, tensorHom_def, Category.assoc, associator_inv_naturality_right,
        ← associator_inv_naturality_left_assoc]
    slice_lhs 1 2 => rw [h2]
    rw [Category.assoc, Category.assoc, ← tensorHom_id μ[H.X], tensorHom_comp_tensorHom_assoc,
      Category.comp_id]
  rw [hsplit]
  have hfront :
      Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (Δ[H.X] ▷ H.X) ≫
          H.X ◁ (α_ H.X H.X H.X).hom ≫ (α_ H.X H.X (H.X ⊗ H.X)).inv =
        Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ Δ[H.X] ▷ (H.X ⊗ H.X) := by
    have hco : Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (Δ[H.X] ▷ H.X) =
        (Δ[H.X] ≫ H.X ◁ Δ[H.X]) ▷ H.X ≫ (α_ H.X (H.X ⊗ H.X) H.X).hom := by
      rw [comp_whiskerRight_assoc, associator_naturality_middle]
    slice_lhs 1 3 => rw [hco]
    rw [ComonObj.comul_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc]
    simp only [Category.assoc]
    have hassoc : (α_ H.X H.X H.X).hom ▷ H.X ≫ (α_ H.X (H.X ⊗ H.X) H.X).hom ≫
        H.X ◁ (α_ H.X H.X H.X).hom ≫ (α_ H.X H.X (H.X ⊗ H.X)).inv =
        (α_ (H.X ⊗ H.X) H.X H.X).hom := by monoidal
    slice_lhs 3 6 => rw [hassoc]
    rw [← associator_naturality_left]
  slice_lhs 1 5 => rw [hfront]
  simp only [Category.assoc]
  slice_lhs 3 4 =>
    rw [← tensorHom_id Δ[H.X], tensorHom_comp_tensorHom, Category.id_comp, HopfObj.antipode_left]
  have hunit : (ε[H.X] ≫ η[H.X]) ⊗ₘ H.gamma =
      ε[H.X] ▷ (H.X ⊗ H.X) ≫ 𝟙_ C ◁ H.gamma ≫ η[H.X] ▷ H.X := by
    rw [← tensorHom_id, ← id_tensorHom, ← tensorHom_id,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]; simp
  rw [hunit]; simp only [Category.assoc]
  rw [MonObj.one_mul, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ComonObj.counit_comul, leftUnitor_naturality]; monoidal

/-- Theorem `\label{Prop Brace TB}` (part 2): the Hopf brace `(H, H_BT)` induced by a brace
triple `H`. -/
@[expose]
def toHopfBrace (H : BraceTriple C) : HopfBrace C where
  X := H.X
  hopf₁ := H.hopf
  hopf₂ := H.toHopfObjBT
  toComonObj_eq := rfl
  mul₂_mul₁ := by
    let _ : HopfObj H.X := H.hopf
    rw [H.hopfBraceGamma_toHopfObjBT, H.toHopfObjBT_mul, H.mulBT_def,
      whisker_exchange_assoc, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, H.gamma_mul]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hRHS :
        Δ[H.X] ▷ (H.X ⊗ H.X) ≫ tensorμ H.X H.X H.X H.X ≫
            ((Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ μ[H.X]) ⊗ₘ H.gamma) ≫
            μ[H.X] =
          Δ[H.X] ▷ (H.X ⊗ H.X) ≫ (α_ H.X H.X (H.X ⊗ H.X)).hom ≫
            H.X ◁ (Δ[H.X] ▷ (H.X ⊗ H.X)) ≫ H.X ◁ tensorμ H.X H.X H.X H.X ≫
            H.X ◁ (H.gamma ⊗ₘ H.gamma) ≫ H.X ◁ μ[H.X] ≫ μ[H.X] := by
      have h1 :
          ((Δ[H.X] ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ μ[H.X]) ⊗ₘ H.gamma) ≫ μ[H.X] =
            (Δ[H.X] ▷ H.X ⊗ₘ 𝟙 (H.X ⊗ H.X)) ≫ ((α_ H.X H.X H.X).hom ⊗ₘ 𝟙 (H.X ⊗ H.X)) ≫
              (H.X ◁ H.gamma ⊗ₘ H.gamma) ≫ μ[H.X] ▷ H.X ≫ μ[H.X] := by
        rw [← tensorHom_id μ[H.X], tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.id_comp, Category.comp_id,
          Category.assoc, Category.assoc]
      rw [h1, MonObj.mul_assoc]
      have hpull : (H.X ◁ H.gamma ⊗ₘ H.gamma) ≫ (α_ H.X H.X H.X).hom =
          (α_ H.X (H.X ⊗ H.X) (H.X ⊗ H.X)).hom ≫ H.X ◁ (H.gamma ⊗ₘ H.gamma) := by
        rw [tensorHom_def, tensorHom_def, Category.assoc, associator_naturality_right,
          associator_naturality_middle_assoc, MonoidalCategory.whiskerLeft_comp]
      slice_lhs 5 6 => rw [hpull]
      have hnat_Δ : tensorμ H.X H.X H.X H.X ≫ (Δ[H.X] ▷ H.X ⊗ₘ 𝟙 (H.X ⊗ H.X)) =
          (Δ[H.X] ▷ H.X ▷ (H.X ⊗ H.X)) ≫ tensorμ (H.X ⊗ H.X) H.X H.X H.X := by
        simpa only [tensorHom_id, id_whiskerRight, Category.id_comp] using
          (tensorμ_natural Δ[H.X] (𝟙 H.X) (𝟙 H.X) (𝟙 H.X)).symm
      slice_lhs 2 3 => rw [hnat_Δ]
      simp only [← Category.assoc]; congr 2; simp only [Category.assoc]
      rw [← comp_whiskerRight_assoc, ComonObj.comul_assoc_flip, comp_whiskerRight_assoc]
      slice_rhs 1 3 => rw [← associator_naturality_middle, ← comp_whiskerRight_assoc]
      simp only [Category.assoc, comp_whiskerRight_assoc]
      refine congrArg (Δ[H.X] ▷ (H.X ⊗ H.X) ≫ ·) ?_
      simp only [tensorμ, tensorHom_def, Category.assoc]; monoidal
    exact hRHS.symm

@[simp]
lemma toHopfBrace_X (H : BraceTriple C) : H.toHopfBrace.X = H.X := rfl

@[simp]
lemma toHopfBrace_hopf₁ (H : BraceTriple C) : H.toHopfBrace.hopf₁ = H.hopf := rfl

@[simp]
lemma toHopfBrace_hopf₂ (H : BraceTriple C) : H.toHopfBrace.hopf₂ = H.toHopfObjBT := rfl

theorem toHopfBrace_gamma (H : BraceTriple C) : H.toHopfBrace.gamma = H.gamma := by
  rw [HopfBrace.gamma_eq_hopfBraceGamma]
  exact H.hopfBraceGamma_toHopfObjBT

/-- Theorem `\label{Prop Brace TB}` (part 3): the Hopf brace `H.toHopfBrace` is an `s`-Hopf
brace. -/
theorem isSHopfBrace_toHopfBrace (H : BraceTriple C) : H.toHopfBrace.isSHopfBrace := by
  rw [HopfBrace.isSHopfBrace_iff]
  refine
    { gamma_braiding_comul := ?_
      isIso_antipode₁ := H.isIso_antipode
      isIso_antipode₂ := H.isIso_braceAntipode
      mul₁_gamma_antipode₂_comul := ?_
      comul_whiskerRight_antipode₂_gamma := ?_ }
  · change H.hopf.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).hom ≫
        (α_ H.X H.X H.X).inv ≫ H.toHopfBrace.gamma ▷ H.X =
      (H.hopf.comul ≫ (β_ H.X H.X).hom) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).hom ≫
        (α_ H.X H.X H.X).inv ≫ H.toHopfBrace.gamma ▷ H.X
    rw [H.toHopfBrace_gamma]
    exact H.gamma_braiding_comul
  · change (H.braceAntipode ≫ H.hopf.comul) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
        H.X ◁ H.toHopfBrace.gamma ≫ H.hopf.mul =
      (H.hopf.comul ≫ (H.braceAntipode ⊗ₘ H.braceAntipode)) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
        H.X ◁ H.toHopfBrace.gamma ≫ H.hopf.mul
    rw [H.toHopfBrace_gamma]
    exact H.mul_gamma_braceAntipode_comul
  · change H.hopf.comul ≫ H.braceAntipode ▷ H.X ≫ H.toHopfBrace.gamma =
      H.braceAntipode ≫ @inv C _ H.X H.X H.hopf.antipode H.isIso_antipode
    rw [H.toHopfBrace_gamma]
    exact H.comul_whiskerRight_braceAntipode_gamma

/-- The `s`-Hopf brace `(H, H_BT)` associated to a brace triple `H`. -/
def toSHopfBrace (H : BraceTriple C) : SHopfBrace C :=
  ⟨H.toHopfBrace, (HopfBrace.isSHopfBraceObjProp_apply H.toHopfBrace).mpr
    H.isSHopfBrace_toHopfBrace⟩

@[simp]
lemma toSHopfBrace_obj (H : BraceTriple C) : H.toSHopfBrace.obj = H.toHopfBrace := by rfl

end PropBraceTB

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]

/-- Remark L596: in a symmetric monoidal category `C`, axiom `(i)` expresses that `(H, γ_H)` lies
in the cocommutativity class of `H_BT`. -/
theorem cocommutativityClass (H : BraceTriple C) :
    H.hopf.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).inv ≫
        (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X =
      (H.hopf.comul ≫ (β_ H.X H.X).inv) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
        H.X ◁ (β_ H.X H.X).inv ≫ (α_ H.X H.X H.X).inv ≫ H.gamma ▷ H.X := by
  have h := H.toHopfBrace.isSHopfBrace_cocommutativityClass H.isSHopfBrace_toHopfBrace
  change H.hopf.comul ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫ H.X ◁ (β_ H.X H.X).inv ≫
      (α_ H.X H.X H.X).inv ≫ H.toHopfBrace.gamma ▷ H.X =
    (H.hopf.comul ≫ (β_ H.X H.X).inv) ▷ H.X ≫ (α_ H.X H.X H.X).hom ≫
      H.X ◁ (β_ H.X H.X).inv ≫ (α_ H.X H.X H.X).inv ≫ H.toHopfBrace.gamma ▷ H.X at h
  rwa [H.toHopfBrace_gamma] at h

end Symmetric

section Corollaries

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Left `H_BT`-module structure on `H` with action `γ_H` (Corollary L590). -/
@[expose, instance_reducible]
def modObj (H : BraceTriple C) : @ModObj C _ _ C _ _ H.X H.toHopfObjBT.toMonObj H.X :=
  @ModObj.mk C _ _ C _ _ H.X H.toHopfObjBT.toMonObj H.X
    H.gamma
    H.one_gamma
    (by
      change H.mulBT ▷ H.X ≫ H.gamma = (α_ H.X H.X H.X).hom ≫ H.X ◁ H.gamma ≫ H.gamma
      have h := H.gamma_gamma
      rw [← H.mulBT_def] at h
      rw [h, Iso.hom_inv_id_assoc])

@[simp]
lemma modObj_smul (H : BraceTriple C) : H.modObj.smul = H.gamma := rfl

/-- Corollary L590: for any brace triple `(H, γ_H, T_H)`, `(H, γ_H)` is a left `H_BT`-module
algebra. -/
theorem isModAlgebra (H : BraceTriple C) :
    @IsModAlgebra C _ _ _ H.X H.X H.toHopfObjBT H.hopf.toMonObj H.modObj :=
  @IsModAlgebra.mk C _ _ _ H.X H.X H.toHopfObjBT H.hopf.toMonObj H.modObj
    H.gamma_one
    H.gamma_mul

/-- Corollary `\label{TH2=ID}`: for a cocommutative brace triple `(H, γ_H, T_H)`, the morphism
`T_H` is involutive: `T_H ∘ T_H = id_H`. -/
@[reassoc]
theorem braceAntipode_comp_braceAntipode_of_isCocommutative (H : BraceTriple C)
    (hcoc : H.isCocommutative) :
    H.braceAntipode ≫ H.braceAntipode = 𝟙 H.X := by
  exact @HopfObj.antipode_antipode_of_isCommComonObj C _ _ _ H.X H.toHopfObjBT
    (H.isCocommutative_iff.mp hcoc)

/-- Corollary `\label{TH2=ID}` (inverse form): for a cocommutative brace triple `H`,
`T_H⁻¹ = T_H`. -/
theorem inv_braceAntipode_of_isCocommutative (H : BraceTriple C) (hcoc : H.isCocommutative) :
    let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
    inv H.braceAntipode = H.braceAntipode := by
  let _ : IsIso H.braceAntipode := H.isIso_braceAntipode
  exact IsIso.inv_eq_of_hom_inv_id (H.braceAntipode_comp_braceAntipode_of_isCocommutative hcoc)

/-- Corollary `\label{TH2=ID}` (consequence): in the cocommutative setting with `T ∘ T = id_H`
and `(vi.1)`, axioms `(vi.4)` and `(vi.5)` are equivalent. -/
theorem comul_whiskerLeft_iff_whiskerRight_of_isCommComonObj {X : C} (hopf : HopfObj X)
    (gamma : X ⊗ X ⟶ X) (T : X ⟶ X)
    (hcoc : @IsCommComonObj C _ _ _ X hopf.toComonObj)
    (hT2 : T ≫ T = 𝟙 X)
    (hT_comul : T ≫ hopf.comul = hopf.comul ≫ (T ⊗ₘ T) ≫ (β_ X X).hom) :
    hopf.comul ≫ X ◁ T ≫ gamma = hopf.antipode ↔
      hopf.comul ≫ T ▷ X ≫ gamma = T ≫ hopf.antipode := by
  have hS2 : hopf.antipode ≫ hopf.antipode = 𝟙 X :=
    @HopfObj.antipode_antipode_of_isCommComonObj C _ _ _ X hopf hcoc
  let _ : IsIso hopf.antipode := ⟨⟨hopf.antipode, hS2, hS2⟩⟩
  let _ : IsIso T := ⟨⟨T, hT2, hT2⟩⟩
  have hcomul_inv : hopf.comul ≫ (β_ X X).inv = hopf.comul := by
    rw [Iso.comp_inv_eq]
    exact (@IsCommComonObj.comul_comm C _ _ _ X hopf.toComonObj hcoc).symm
  have heq := comul_whiskerRight_braceAntipode_gamma_iff hopf gamma T hT_comul
  rw [IsIso.inv_eq_of_hom_inv_id hS2, IsIso.inv_eq_of_hom_inv_id hT2,
    ← Category.assoc hopf.comul (β_ X X).inv, hcomul_inv] at heq
  exact heq.symm

/-- Any morphism of brace triples preserves `mulBT`. -/
@[reassoc]
theorem Hom.mulBT_hom {H B : BraceTriple C} (f : H ⟶ B) :
    H.mulBT ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ B.mulBT := by
  let _ : BimonObj H.X := H.hopf.toBimonObj
  let _ : BimonObj B.X := B.hopf.toBimonObj
  let _ : IsBimonHom f.hom := f.isBimonHom
  rw [H.mulBT_def, B.mulBT_def, Category.assoc, Category.assoc, Category.assoc,
    IsMonHom.mul_hom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    f.gamma_hom]
  have hf :
      (f.hom ⊗ₘ ((f.hom ⊗ₘ f.hom) ≫ B.gamma)) =
        (f.hom ⊗ₘ (f.hom ⊗ₘ f.hom)) ≫ B.X ◁ B.gamma := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have hΔ :
      Δ[H.X] ▷ H.X ≫ ((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) = (f.hom ⊗ₘ f.hom) ≫ Δ[B.X] ▷ B.X := by
    rw [← tensorHom_id Δ[H.X], ← tensorHom_id Δ[B.X], tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, IsComonHom.hom_comul]
  rw [hf, Category.assoc, ← associator_naturality_assoc, ← Category.assoc, ← Category.assoc, hΔ,
    Category.assoc, Category.assoc]

/-- Any morphism of brace triples is a Hopf algebra (bialgebra) morphism `H_BT ⟶ B_BT`. -/
theorem Hom.isBimonHomBT {H B : BraceTriple C} (f : H ⟶ B) :
    let _ : BimonObj H.X := H.toHopfObjBT.toBimonObj
    let _ : BimonObj B.X := B.toHopfObjBT.toBimonObj
    IsBimonHom f.hom := by
  let _ : BimonObj H.X := H.hopf.toBimonObj
  let _ : BimonObj B.X := B.hopf.toBimonObj
  let hB : IsBimonHom f.hom := f.isBimonHom
  exact
    @IsBimonHom.mk C _ _ _ H.X B.X H.toHopfObjBT.toBimonObj B.toHopfObjBT.toBimonObj f.hom
      (@IsMonHom.mk C _ _ H.X B.X H.toHopfObjBT.toMonObj B.toHopfObjBT.toMonObj f.hom
        hB.toIsMonHom.one_hom f.mulBT_hom)
      hB.toIsComonHom

/-- Corollary `\label{compat ant}`: every morphism of brace triples `f : H ⟶ B` commutes with the
brace antipodes: `f ∘ T_H = T_B ∘ f` (written `f.hom ≫ B.braceAntipode = H.braceAntipode ≫ f.hom`
in diagrammatic order). -/
@[reassoc]
theorem Hom.braceAntipode_hom {H B : BraceTriple C} (f : H ⟶ B) :
    f.hom ≫ B.braceAntipode = H.braceAntipode ≫ f.hom := by
  let _ : HopfObj H.X := H.toHopfObjBT
  let _ : HopfObj B.X := B.toHopfObjBT
  let _ : IsBimonHom f.hom := f.isBimonHomBT
  exact HopfObj.hom_antipode f.hom

end Corollaries

end BraceTriple

section SHopfBraceToBT

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Theorem `\label{sHB to BT}`: every `s`-Hopf brace `H` defines a brace triple
`(H₁, Γ_{H₁}, λ_H²)`. -/
@[expose]
def SHopfBrace.toBraceTriple (H : SHopfBrace C) : BraceTriple C :=
  let hS : HopfBrace.IsSHopfBraceProp H.obj :=
    (HopfBrace.isSHopfBrace_iff H.obj).mp
      ((HopfBrace.isSHopfBraceObjProp_apply H.obj).mp H.property)
  { X := H.obj.X
    hopf := H.obj.hopf₁
    gamma := H.obj.gamma
    braceAntipode := H.obj.hopf₂.antipode
    isIso_antipode := hS.isIso_antipode₁
    gamma_braiding_comul := hS.gamma_braiding_comul
    isComonHom_gamma := H.obj.isComonHom_gamma_of_gamma_braiding_comul hS.gamma_braiding_comul
    gamma_mul := H.obj.gamma_mul₁
    gamma_gamma := by
      rw [← H.obj.mul₂_eq_mul₁_gamma, H.obj.mul₂_gamma, Iso.inv_hom_id_assoc]
    one_gamma := H.obj.one₁_gamma
    isIso_braceAntipode := hS.isIso_antipode₂
    braceAntipode_comul := by
      rw [← H.obj.hopf₂_comul, @HopfObj.antipode_comul C _ _ _ H.obj.X H.obj.hopf₂,
        H.obj.hopf₂_comul, braiding_naturality]
    braceAntipode_counit := by
      rw [← H.obj.hopf₂_counit]
      exact @HopfObj.antipode_counit C _ _ _ H.obj.X H.obj.hopf₂
    mul_gamma_braceAntipode_comul := hS.mul₁_gamma_antipode₂_comul
    comul_whiskerLeft_braceAntipode_gamma := H.obj.comul_whiskerLeft_antipode₂_gamma
    comul_whiskerRight_braceAntipode_gamma := hS.comul_whiskerRight_antipode₂_gamma }

@[simp]
lemma SHopfBrace.toBraceTriple_X (H : SHopfBrace C) : H.toBraceTriple.X = H.obj.X := rfl

@[simp]
lemma SHopfBrace.toBraceTriple_hopf (H : SHopfBrace C) :
    H.toBraceTriple.hopf = H.obj.hopf₁ := rfl

@[simp]
lemma SHopfBrace.toBraceTriple_gamma (H : SHopfBrace C) :
    H.toBraceTriple.gamma = H.obj.gamma := rfl

@[simp]
lemma SHopfBrace.toBraceTriple_braceAntipode (H : SHopfBrace C) :
    H.toBraceTriple.braceAntipode = H.obj.hopf₂.antipode := rfl

/-- Any morphism of Hopf braces intertwines `Γ_{H₁}` and `Γ_{B₁}`. -/
@[reassoc]
theorem HopfBrace.Hom.gamma_hom {H B : HopfBrace C} (f : H ⟶ B) :
    H.gamma ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ B.gamma := by
  let hB₁ : @IsBimonHom C _ _ _ H.X B.X H.hopf₁.toBimonObj B.hopf₁.toBimonObj f.hom :=
    f.isBimonHom₁
  let hB₂ : @IsBimonHom C _ _ _ H.X B.X H.hopf₂.toBimonObj B.hopf₂.toBimonObj f.hom :=
    f.isBimonHom₂
  have hmul₁ : H.hopf₁.mul ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ B.hopf₁.mul := hB₁.toIsMonHom.mul_hom
  have hmul₂ : H.hopf₂.mul ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ B.hopf₂.mul := hB₂.toIsMonHom.mul_hom
  have hcomul₁ : f.hom ≫ B.hopf₁.comul = H.hopf₁.comul ≫ (f.hom ⊗ₘ f.hom) :=
    hB₁.toIsComonHom.hom_comul
  have hant₁ : f.hom ≫ B.hopf₁.antipode = H.hopf₁.antipode ≫ f.hom :=
    @HopfObj.hom_antipode C _ _ _ H.X B.X H.hopf₁ B.hopf₁ f.hom hB₁
  rw [H.gamma_def, B.gamma_def, Category.assoc, Category.assoc, Category.assoc, hmul₁,
    tensorHom_comp_tensorHom_assoc, ← hant₁, hmul₂, ← tensorHom_comp_tensorHom_assoc,
    ← associator_naturality_assoc]
  have hΔ :
      H.hopf₁.comul ▷ H.X ≫ ((f.hom ⊗ₘ f.hom) ⊗ₘ f.hom) =
        (f.hom ⊗ₘ f.hom) ≫ B.hopf₁.comul ▷ B.X := by
    rw [← tensorHom_id H.hopf₁.comul, ← tensorHom_id B.hopf₁.comul, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, hcomul₁]
  rw [← Category.assoc, ← Category.assoc, hΔ, Category.assoc, Category.assoc]

end SHopfBraceToBT

section FunctorDefs

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Functor `F : \sf{BT} ⥤ \texttt{s}\sf{HBr}` sending `(H, γ_H, T_H)` to `(H, H_BT)` and acting
as the identity on underlying morphisms. -/
def braceTripleToSHopfBrace : BraceTriple C ⥤ SHopfBrace C where
  obj H := H.toSHopfBrace
  map f :=
    ObjectProperty.homMk
      { hom := f.hom
        isBimonHom₁ := f.isBimonHom
        isBimonHom₂ := f.isBimonHomBT }
  map_id _ := by apply ObjectProperty.hom_ext; apply HopfBrace.hom_ext; rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; apply HopfBrace.hom_ext; rfl

/-- Functor `G : \texttt{s}\sf{HBr} ⥤ \sf{BT}` sending `H` to `(H₁, Γ_{H₁}, λ_H²)` and acting
as the identity on underlying morphisms. -/
def sHopfBraceToBraceTriple : SHopfBrace C ⥤ BraceTriple C where
  obj H := H.toBraceTriple
  map f :=
    { hom := f.hom.hom
      isBimonHom := f.hom.isBimonHom₁
      gamma_hom := f.hom.gamma_hom }
  map_id _ := by apply BraceTriple.hom_ext; rfl
  map_comp _ _ := by apply BraceTriple.hom_ext; rfl

/-- Restricted functor `F' : \sf{cocBT} ⥤ \sf{cocHBr}`. -/
def cocBraceTripleToCocHopfBrace : CocBraceTriple C ⥤ CocHopfBrace C :=
  ObjectProperty.lift (HopfBrace.isCocommutativeProp C)
    ((BraceTriple.isCocommutativeProp C).ι ⋙ braceTripleToSHopfBrace C ⋙
      (HopfBrace.isSHopfBraceObjProp C).ι)
    fun H => by
      rw [HopfBrace.isCocommutativeProp_apply, HopfBrace.isCocommutative_iff]
      exact (BraceTriple.isCocommutative_iff H.obj).mp
        ((BraceTriple.isCocommutativeProp_apply H.obj).mp H.property)

/-- Restricted functor `G' : \sf{cocHBr} ⥤ \sf{cocBT}`. -/
def cocHopfBraceToCocBraceTriple : CocHopfBrace C ⥤ CocBraceTriple C :=
  ObjectProperty.lift (BraceTriple.isCocommutativeProp C)
    (cocHopfBraceToSHopfBrace C ⋙ sHopfBraceToBraceTriple C)
    fun H => by
      have hH : H.obj.isCocommutative :=
        (HopfBrace.isCocommutativeProp_apply H.obj).mp H.property
      rw [BraceTriple.isCocommutativeProp_apply, BraceTriple.isCocommutative_iff]
      change @IsCommComonObj C _ _ _ ((cocHopfBraceToSHopfBrace C).obj H).obj.X
        ((cocHopfBraceToSHopfBrace C).obj H).obj.hopf₁.toComonObj
      rw [cocHopfBraceToSHopfBrace_obj]
      exact (HopfBrace.isCocommutative_iff H.obj).mp hH

/-- Full subcategory inclusion `\sf{cocBT^f} ⥤ \sf{cocBT}`. -/
def cocBraceTripleFiniteToCocBraceTriple : CocBraceTripleFinite C ⥤ CocBraceTriple C :=
  ObjectProperty.ιOfLE fun H h =>
    (BraceTriple.isCocommutativeProp_apply H).mpr
      ((BraceTriple.isFiniteCocommutative_iff H).mp
        ((BraceTriple.isFiniteCocommutativeProp_apply H).mp h)).1

/-- Full subcategory inclusion `\sf{cocHBr^f} ⥤ \sf{cocHBr}`. -/
def cocHopfBraceFiniteToCocHopfBrace : CocHopfBraceFinite C ⥤ CocHopfBrace C :=
  ObjectProperty.ιOfLE fun H h =>
    (HopfBrace.isCocommutativeProp_apply H).mpr
      ((HopfBrace.isFiniteCocommutative_iff H).mp
        ((HopfBrace.isFiniteCocommutativeProp_apply H).mp h)).1

/-- Restricted functor `F'' : \sf{cocBT^f} ⥤ \sf{cocHBr^f}`. -/
def cocBraceTripleFiniteToCocHopfBraceFinite : CocBraceTripleFinite C ⥤ CocHopfBraceFinite C :=
  ObjectProperty.lift (HopfBrace.isFiniteCocommutativeProp C)
    (cocBraceTripleFiniteToCocBraceTriple C ⋙ cocBraceTripleToCocHopfBrace C ⋙
      (HopfBrace.isCocommutativeProp C).ι)
    fun H => by
      have hH := (BraceTriple.isFiniteCocommutative_iff H.obj).mp
        ((BraceTriple.isFiniteCocommutativeProp_apply H.obj).mp H.property)
      rw [HopfBrace.isFiniteCocommutativeProp_apply, HopfBrace.isFiniteCocommutative_iff]
      exact ⟨(HopfBrace.isCocommutative_iff _).mpr ((BraceTriple.isCocommutative_iff _).mp hH.1),
        (BraceTriple.isFinite_iff _).mp hH.2⟩

/-- Restricted functor `G'' : \sf{cocHBr^f} ⥤ \sf{cocBT^f}`. -/
def cocHopfBraceFiniteToCocBraceTripleFinite : CocHopfBraceFinite C ⥤ CocBraceTripleFinite C :=
  ObjectProperty.lift (BraceTriple.isFiniteCocommutativeProp C)
    (cocHopfBraceFiniteToCocHopfBrace C ⋙ cocHopfBraceToCocBraceTriple C ⋙
      (BraceTriple.isCocommutativeProp C).ι)
    fun H => by
      have hH := (HopfBrace.isFiniteCocommutative_iff H.obj).mp
        ((HopfBrace.isFiniteCocommutativeProp_apply H.obj).mp H.property)
      have hobj :
          ((cocHopfBraceToSHopfBrace C).obj
            ((cocHopfBraceFiniteToCocHopfBrace C).obj H)).obj = H.obj := by
        rw [cocHopfBraceToSHopfBrace_obj]; rfl
      rw [BraceTriple.isFiniteCocommutativeProp_apply, BraceTriple.isFiniteCocommutative_iff,
        BraceTriple.isCocommutative_iff, BraceTriple.isFinite_iff]
      change @IsCommComonObj C _ _ _ _ ((cocHopfBraceToSHopfBrace C).obj _).obj.hopf₁.toComonObj ∧
        IsFiniteObj ((cocHopfBraceToSHopfBrace C).obj _).obj.X
      rw [hobj]
      exact ⟨(HopfBrace.isCocommutative_iff H.obj).mp hH.1, hH.2⟩

end FunctorDefs

section FunctorAPI

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

private lemma eqToHom_sub_bt_hom {P : ObjectProperty (BraceTriple C)}
    {A B : P.FullSubcategory} (h : A = B) :
    (eqToHom h).hom.hom = eqToHom (congrArg (fun Z : P.FullSubcategory => Z.obj.X) h) := by
  cases h; simp

private lemma eqToHom_sub_hb_hom {P : ObjectProperty (HopfBrace C)}
    {A B : P.FullSubcategory} (h : A = B) :
    (eqToHom h).hom.hom = eqToHom (congrArg (fun Z : P.FullSubcategory => Z.obj.X) h) := by
  cases h; simp

@[simp]
theorem braceTripleToSHopfBrace_obj (H : BraceTriple C) :
    (braceTripleToSHopfBrace C).obj H = H.toSHopfBrace := by rfl

@[simp]
theorem braceTripleToSHopfBrace_map {H B : BraceTriple C} (f : H ⟶ B) :
    ((braceTripleToSHopfBrace C).map f).hom.hom =
      eqToHom ((congrArg (fun Z : SHopfBrace C => Z.obj.X)
          (braceTripleToSHopfBrace_obj H)).trans
        ((congrArg HopfBrace.X H.toSHopfBrace_obj).trans H.toHopfBrace_X)) ≫
        f.hom ≫
        eqToHom ((congrArg (fun Z : SHopfBrace C => Z.obj.X)
            (braceTripleToSHopfBrace_obj B)).trans
          ((congrArg HopfBrace.X B.toSHopfBrace_obj).trans B.toHopfBrace_X)).symm := by
  change f.hom = eqToHom rfl ≫ f.hom ≫ eqToHom rfl; simp

@[simp]
theorem sHopfBraceToBraceTriple_obj (H : SHopfBrace C) :
    (sHopfBraceToBraceTriple C).obj H = H.toBraceTriple := by rfl

@[simp]
theorem sHopfBraceToBraceTriple_map {H B : SHopfBrace C} (f : H ⟶ B) :
    ((sHopfBraceToBraceTriple C).map f).hom =
      eqToHom ((congrArg BraceTriple.X (sHopfBraceToBraceTriple_obj H)).trans
        H.toBraceTriple_X) ≫
        f.hom.hom ≫
        eqToHom ((congrArg BraceTriple.X (sHopfBraceToBraceTriple_obj B)).trans
          B.toBraceTriple_X).symm := by
  change f.hom.hom = eqToHom rfl ≫ f.hom.hom ≫ eqToHom rfl; simp

/-- Pointwise round-trip `G (F H) = H` for brace triples. -/
@[simp]
theorem BraceTriple.toSHopfBrace_toBraceTriple (H : BraceTriple C) :
    H.toSHopfBrace.toBraceTriple = H :=
  BraceTriple.ext_of_heq rfl HEq.rfl (heq_of_eq H.toHopfBrace_gamma) HEq.rfl

/-- Pointwise round-trip `F (G H) = H` for `s`-Hopf braces. -/
@[simp]
theorem SHopfBrace.toBraceTriple_toSHopfBrace (H : SHopfBrace C) :
    H.toBraceTriple.toSHopfBrace = H := by
  rcases H with ⟨⟨X, hopf₁, hopf₂, hcom, hmul⟩, hprop⟩
  let H₀ : SHopfBrace C := ⟨⟨X, hopf₁, hopf₂, hcom, hmul⟩, hprop⟩
  refine ObjectProperty.FullSubcategory.ext (HopfBrace.ext_of_heq rfl HEq.rfl (heq_of_eq ?_))
  change H₀.toBraceTriple.toHopfObjBT = hopf₂
  refine hopfObj_ext (bimonObj_ext (monObj_ext H₀.obj.one₁_eq_one₂ ?_) hcom) rfl
  rw [BraceTriple.toHopfObjBT_mul, BraceTriple.mulBT_def]
  exact H₀.obj.mul₂_eq_mul₁_gamma.symm

@[simp]
theorem cocBraceTripleToCocHopfBrace_obj (H : CocBraceTriple C) :
    ((cocBraceTripleToCocHopfBrace C).obj H).obj = H.obj.toHopfBrace := by rfl

@[simp]
theorem cocBraceTripleToCocHopfBrace_map {H B : CocBraceTriple C} (f : H ⟶ B) :
    ((cocBraceTripleToCocHopfBrace C).map f).hom.hom =
      eqToHom ((congrArg (fun Z : HopfBrace C => Z.X)
          (cocBraceTripleToCocHopfBrace_obj H)).trans H.obj.toHopfBrace_X) ≫
        f.hom.hom ≫
        eqToHom ((congrArg (fun Z : HopfBrace C => Z.X)
            (cocBraceTripleToCocHopfBrace_obj B)).trans B.obj.toHopfBrace_X).symm := by
  change f.hom.hom = eqToHom rfl ≫ f.hom.hom ≫ eqToHom rfl; simp

@[simp]
theorem cocHopfBraceToCocBraceTriple_obj (H : CocHopfBrace C) :
    ((cocHopfBraceToCocBraceTriple C).obj H).obj =
      ((cocHopfBraceToSHopfBrace C).obj H).toBraceTriple := by rfl

@[simp]
theorem cocHopfBraceToCocBraceTriple_map {H B : CocHopfBrace C} (f : H ⟶ B) :
    ((cocHopfBraceToCocBraceTriple C).map f).hom.hom =
      eqToHom ((congrArg (fun Z : BraceTriple C => Z.X)
          (cocHopfBraceToCocBraceTriple_obj H)).trans
        ((SHopfBrace.toBraceTriple_X _).trans
          (congrArg HopfBrace.X (cocHopfBraceToSHopfBrace_obj H)))) ≫
        f.hom.hom ≫
        eqToHom ((congrArg (fun Z : BraceTriple C => Z.X)
            (cocHopfBraceToCocBraceTriple_obj B)).trans
          ((SHopfBrace.toBraceTriple_X _).trans
            (congrArg HopfBrace.X (cocHopfBraceToSHopfBrace_obj B)))).symm := by
  have h1 := cocHopfBraceToSHopfBrace_map f
  change ((sHopfBraceToBraceTriple C).map ((cocHopfBraceToSHopfBrace C).map f)).hom = _
  rw [sHopfBraceToBraceTriple_map, h1]
  simp only [HopfBrace.comp_hom, HopfBrace.eqToHom_hom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]
  rfl

@[simp]
theorem cocBraceTripleFiniteToCocBraceTriple_obj (H : CocBraceTripleFinite C) :
    ((cocBraceTripleFiniteToCocBraceTriple C).obj H).obj = H.obj := by rfl

@[simp]
theorem cocBraceTripleFiniteToCocBraceTriple_map {H B : CocBraceTripleFinite C} (f : H ⟶ B) :
    ((cocBraceTripleFiniteToCocBraceTriple C).map f).hom =
      eqToHom (cocBraceTripleFiniteToCocBraceTriple_obj H) ≫ f.hom ≫
        eqToHom (cocBraceTripleFiniteToCocBraceTriple_obj B).symm := by
  change f.hom = eqToHom rfl ≫ f.hom ≫ eqToHom rfl; simp

@[simp]
theorem cocHopfBraceFiniteToCocHopfBrace_obj (H : CocHopfBraceFinite C) :
    ((cocHopfBraceFiniteToCocHopfBrace C).obj H).obj = H.obj := by rfl

@[simp]
theorem cocHopfBraceFiniteToCocHopfBrace_map {H B : CocHopfBraceFinite C} (f : H ⟶ B) :
    ((cocHopfBraceFiniteToCocHopfBrace C).map f).hom =
      eqToHom (cocHopfBraceFiniteToCocHopfBrace_obj H) ≫ f.hom ≫
        eqToHom (cocHopfBraceFiniteToCocHopfBrace_obj B).symm := by
  change f.hom = eqToHom rfl ≫ f.hom ≫ eqToHom rfl; simp

@[simp]
theorem cocBraceTripleFiniteToCocHopfBraceFinite_obj (H : CocBraceTripleFinite C) :
    ((cocBraceTripleFiniteToCocHopfBraceFinite C).obj H).obj = H.obj.toHopfBrace := by rfl

@[simp]
theorem cocBraceTripleFiniteToCocHopfBraceFinite_map {H B : CocBraceTripleFinite C} (f : H ⟶ B) :
    ((cocBraceTripleFiniteToCocHopfBraceFinite C).map f).hom.hom =
      eqToHom ((congrArg HopfBrace.X
          (cocBraceTripleFiniteToCocHopfBraceFinite_obj H)).trans H.obj.toHopfBrace_X) ≫
        f.hom.hom ≫
        eqToHom ((congrArg HopfBrace.X
            (cocBraceTripleFiniteToCocHopfBraceFinite_obj B)).trans B.obj.toHopfBrace_X).symm := by
  change f.hom.hom = eqToHom rfl ≫ f.hom.hom ≫ eqToHom rfl; simp

@[simp]
theorem cocHopfBraceFiniteToCocBraceTripleFinite_obj (H : CocHopfBraceFinite C) :
    ((cocHopfBraceFiniteToCocBraceTripleFinite C).obj H).obj =
      ((cocHopfBraceToSHopfBrace C).obj
        ((cocHopfBraceFiniteToCocHopfBrace C).obj H)).toBraceTriple := by rfl

@[simp]
theorem cocHopfBraceFiniteToCocBraceTripleFinite_map {H B : CocHopfBraceFinite C} (f : H ⟶ B) :
    ((cocHopfBraceFiniteToCocBraceTripleFinite C).map f).hom.hom =
      eqToHom ((congrArg BraceTriple.X
          (cocHopfBraceFiniteToCocBraceTripleFinite_obj H)).trans
        ((SHopfBrace.toBraceTriple_X _).trans
          ((congrArg HopfBrace.X (cocHopfBraceToSHopfBrace_obj _)).trans
            (congrArg HopfBrace.X (cocHopfBraceFiniteToCocHopfBrace_obj H))))) ≫
        f.hom.hom ≫
        eqToHom ((congrArg BraceTriple.X
            (cocHopfBraceFiniteToCocBraceTripleFinite_obj B)).trans
          ((SHopfBrace.toBraceTriple_X _).trans
            ((congrArg HopfBrace.X (cocHopfBraceToSHopfBrace_obj _)).trans
              (congrArg HopfBrace.X (cocHopfBraceFiniteToCocHopfBrace_obj B))))).symm := by
  have h1 := cocHopfBraceToSHopfBrace_map ((cocHopfBraceFiniteToCocHopfBrace C).map f)
  change ((sHopfBraceToBraceTriple C).map
    ((cocHopfBraceToSHopfBrace C).map ((cocHopfBraceFiniteToCocHopfBrace C).map f))).hom = _
  rw [sHopfBraceToBraceTriple_map, h1]
  simp only [HopfBrace.comp_hom, cocHopfBraceFiniteToCocHopfBrace_map, HopfBrace.eqToHom_hom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

end FunctorAPI

section FunctorIsos

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- Theorem `\label{iso1}` (part 1): `F ⋙ G = 𝟭 (BraceTriple C)`. -/
@[simp]
theorem braceTripleToSHopfBrace_comp_sHopfBraceToBraceTriple :
    braceTripleToSHopfBrace C ⋙ sHopfBraceToBraceTriple C = 𝟭 (BraceTriple C) := by
  refine CategoryTheory.Functor.ext (fun H => by simp) (fun {H B} f => BraceTriple.hom_ext ?_)
  rw [BraceTriple.comp_hom, BraceTriple.comp_hom, Functor.comp_map, Functor.id_map,
    sHopfBraceToBraceTriple_map, braceTripleToSHopfBrace_map,
    BraceTriple.eqToHom_hom, BraceTriple.eqToHom_hom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Theorem `\label{iso1}` (part 2): `G ⋙ F = 𝟭 (SHopfBrace C)`. -/
@[simp]
theorem sHopfBraceToBraceTriple_comp_braceTripleToSHopfBrace :
    sHopfBraceToBraceTriple C ⋙ braceTripleToSHopfBrace C = 𝟭 (SHopfBrace C) := by
  refine CategoryTheory.Functor.ext (fun H => by simp)
    (fun {H B} f => ObjectProperty.hom_ext _ (HopfBrace.hom_ext ?_))
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    HopfBrace.comp_hom, HopfBrace.comp_hom, Functor.comp_map, Functor.id_map,
    braceTripleToSHopfBrace_map, sHopfBraceToBraceTriple_map,
    eqToHom_sub_hb_hom, eqToHom_sub_hb_hom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Theorem `\label{iso1}`: strict categorical isomorphism `BraceTriple C ≅ SHopfBrace C` in
`Cat`. -/
def braceTripleIsoSHopfBrace : Cat.of (BraceTriple C) ≅ Cat.of (SHopfBrace C) where
  hom := (braceTripleToSHopfBrace C).toCatHom
  inv := (sHopfBraceToBraceTriple C).toCatHom
  hom_inv_id := Cat.ext (braceTripleToSHopfBrace_comp_sHopfBraceToBraceTriple C)
  inv_hom_id := Cat.ext (sHopfBraceToBraceTriple_comp_braceTripleToSHopfBrace C)

@[simp]
lemma braceTripleIsoSHopfBrace_hom :
    (braceTripleIsoSHopfBrace C).hom = (braceTripleToSHopfBrace C).toCatHom := by rfl

@[simp]
lemma braceTripleIsoSHopfBrace_inv :
    (braceTripleIsoSHopfBrace C).inv = (sHopfBraceToBraceTriple C).toCatHom := by rfl

/-- Commutativity of the right-directed square in Corollary `\label{Cor iso cocHB cocTB}`:
`F' ⋙ ι_{cocHBr ↪ sHBr} = ι_{cocBT ↪ BT} ⋙ F`. -/
@[simp]
theorem cocBraceTripleToCocHopfBrace_comp_cocHopfBraceToSHopfBrace :
    cocBraceTripleToCocHopfBrace C ⋙ cocHopfBraceToSHopfBrace C =
      (BraceTriple.isCocommutativeProp C).ι ⋙ braceTripleToSHopfBrace C := by
  refine CategoryTheory.Functor.ext (fun _ => ObjectProperty.FullSubcategory.ext (by simp))
    (fun {H B} f => ObjectProperty.hom_ext _ (HopfBrace.hom_ext ?_))
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    HopfBrace.comp_hom, HopfBrace.comp_hom, Functor.comp_map, Functor.comp_map,
    cocHopfBraceToSHopfBrace_map, ObjectProperty.ι_map]
  simp only [HopfBrace.comp_hom, cocBraceTripleToCocHopfBrace_map, braceTripleToSHopfBrace_map,
    eqToHom_sub_hb_hom, HopfBrace.eqToHom_hom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Commutativity of the left-directed square in Corollary `\label{Cor iso cocHB cocTB}`:
`G' ⋙ ι_{cocBT ↪ BT} = ι_{cocHBr ↪ sHBr} ⋙ G`. -/
@[simp]
theorem cocHopfBraceToCocBraceTriple_comp_ι :
    cocHopfBraceToCocBraceTriple C ⋙ (BraceTriple.isCocommutativeProp C).ι =
      cocHopfBraceToSHopfBrace C ⋙ sHopfBraceToBraceTriple C := by rfl

/-- Corollary `\label{Cor iso cocHB cocTB}` (part 1): `F' ⋙ G' = 𝟭 (CocBraceTriple C)`. -/
@[simp]
theorem cocBraceTripleToCocHopfBrace_comp_cocHopfBraceToCocBraceTriple :
    cocBraceTripleToCocHopfBrace C ⋙ cocHopfBraceToCocBraceTriple C = 𝟭 (CocBraceTriple C) := by
  refine CategoryTheory.Functor.ext (fun H => ObjectProperty.FullSubcategory.ext ?_)
    (fun {H B} f => ObjectProperty.hom_ext _ (BraceTriple.hom_ext ?_))
  · have h1 : (cocHopfBraceToSHopfBrace C).obj ((cocBraceTripleToCocHopfBrace C).obj H) =
        H.obj.toSHopfBrace := ObjectProperty.FullSubcategory.ext (by simp)
    simp [h1]
  · rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      BraceTriple.comp_hom, BraceTriple.comp_hom, Functor.comp_map, Functor.id_map,
      cocHopfBraceToCocBraceTriple_map, cocBraceTripleToCocHopfBrace_map,
      eqToHom_sub_bt_hom, eqToHom_sub_bt_hom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Corollary `\label{Cor iso cocHB cocTB}` (part 2): `G' ⋙ F' = 𝟭 (CocHopfBrace C)`. -/
@[simp]
theorem cocHopfBraceToCocBraceTriple_comp_cocBraceTripleToCocHopfBrace :
    cocHopfBraceToCocBraceTriple C ⋙ cocBraceTripleToCocHopfBrace C = 𝟭 (CocHopfBrace C) := by
  refine CategoryTheory.Functor.ext (fun H => ObjectProperty.FullSubcategory.ext ?_)
    (fun {H B} f => ObjectProperty.hom_ext _ (HopfBrace.hom_ext ?_))
  · have h1 := congrArg ObjectProperty.FullSubcategory.obj
      ((cocHopfBraceToSHopfBrace C).obj H).toBraceTriple_toSHopfBrace
    rwa [BraceTriple.toSHopfBrace_obj, cocHopfBraceToSHopfBrace_obj] at h1
  · rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      HopfBrace.comp_hom, HopfBrace.comp_hom, Functor.comp_map, Functor.id_map,
      cocBraceTripleToCocHopfBrace_map, cocHopfBraceToCocBraceTriple_map,
      eqToHom_sub_hb_hom, eqToHom_sub_hb_hom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Corollary `\label{Cor iso cocHB cocTB}`: strict categorical isomorphism
`CocBraceTriple C ≅ CocHopfBrace C` in `Cat`. -/
def cocBraceTripleIsoCocHopfBrace : Cat.of (CocBraceTriple C) ≅ Cat.of (CocHopfBrace C) where
  hom := (cocBraceTripleToCocHopfBrace C).toCatHom
  inv := (cocHopfBraceToCocBraceTriple C).toCatHom
  hom_inv_id := Cat.ext (cocBraceTripleToCocHopfBrace_comp_cocHopfBraceToCocBraceTriple C)
  inv_hom_id := Cat.ext (cocHopfBraceToCocBraceTriple_comp_cocBraceTripleToCocHopfBrace C)

@[simp]
lemma cocBraceTripleIsoCocHopfBrace_hom :
    (cocBraceTripleIsoCocHopfBrace C).hom = (cocBraceTripleToCocHopfBrace C).toCatHom := by rfl

@[simp]
lemma cocBraceTripleIsoCocHopfBrace_inv :
    (cocBraceTripleIsoCocHopfBrace C).inv = (cocHopfBraceToCocBraceTriple C).toCatHom := by rfl

/-- Commutativity of `F''` with the subcategory inclusions into `\sf{cocBT}` and `\sf{cocHBr}`. -/
@[simp]
theorem cocBraceTripleFiniteToCocHopfBraceFinite_comp_ι :
    cocBraceTripleFiniteToCocHopfBraceFinite C ⋙ cocHopfBraceFiniteToCocHopfBrace C =
      cocBraceTripleFiniteToCocBraceTriple C ⋙ cocBraceTripleToCocHopfBrace C := by
  refine CategoryTheory.Functor.ext (fun _ => ObjectProperty.FullSubcategory.ext rfl)
    (fun {H B} f => ObjectProperty.hom_ext _ (HopfBrace.hom_ext ?_))
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    HopfBrace.comp_hom, HopfBrace.comp_hom, Functor.comp_map, Functor.comp_map,
    cocHopfBraceFiniteToCocHopfBrace_map]
  simp only [HopfBrace.comp_hom, BraceTriple.comp_hom, BraceTriple.eqToHom_hom,
    cocBraceTripleFiniteToCocHopfBraceFinite_map,
    cocBraceTripleToCocHopfBrace_map, cocBraceTripleFiniteToCocBraceTriple_map,
    eqToHom_sub_hb_hom, HopfBrace.eqToHom_hom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Commutativity of `G''` with the subcategory inclusions into `\sf{cocHBr}` and `\sf{cocBT}`. -/
@[simp]
theorem cocHopfBraceFiniteToCocBraceTripleFinite_comp_ι :
    cocHopfBraceFiniteToCocBraceTripleFinite C ⋙ cocBraceTripleFiniteToCocBraceTriple C =
      cocHopfBraceFiniteToCocHopfBrace C ⋙ cocHopfBraceToCocBraceTriple C := by
  refine CategoryTheory.Functor.ext (fun _ => ObjectProperty.FullSubcategory.ext rfl)
    (fun {H B} f => ObjectProperty.hom_ext _ (BraceTriple.hom_ext ?_))
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    BraceTriple.comp_hom, BraceTriple.comp_hom, Functor.comp_map, Functor.comp_map,
    cocBraceTripleFiniteToCocBraceTriple_map]
  simp only [BraceTriple.comp_hom, HopfBrace.comp_hom,
    cocHopfBraceFiniteToCocBraceTripleFinite_map,
    cocHopfBraceToCocBraceTriple_map, cocHopfBraceFiniteToCocHopfBrace_map,
    eqToHom_sub_bt_hom, BraceTriple.eqToHom_hom, HopfBrace.eqToHom_hom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Strict round-trip `F'' ⋙ G'' = 𝟭 (CocBraceTripleFinite C)`. -/
@[simp]
theorem cocBraceTripleFiniteToCocHopfBraceFinite_comp_inv :
    cocBraceTripleFiniteToCocHopfBraceFinite C ⋙
        cocHopfBraceFiniteToCocBraceTripleFinite C =
      𝟭 (CocBraceTripleFinite C) := by
  refine CategoryTheory.Functor.ext (fun H => ObjectProperty.FullSubcategory.ext ?_)
    (fun {H B} f => ObjectProperty.hom_ext _ (BraceTriple.hom_ext ?_))
  · have h1 : (cocHopfBraceToSHopfBrace C).obj
        ((cocHopfBraceFiniteToCocHopfBrace C).obj
          ((cocBraceTripleFiniteToCocHopfBraceFinite C).obj H)) = H.obj.toSHopfBrace :=
      ObjectProperty.FullSubcategory.ext (by simp)
    simp [h1]
  · rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      BraceTriple.comp_hom, BraceTriple.comp_hom, Functor.comp_map, Functor.id_map,
      cocHopfBraceFiniteToCocBraceTripleFinite_map,
      cocBraceTripleFiniteToCocHopfBraceFinite_map, eqToHom_sub_bt_hom, eqToHom_sub_bt_hom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Strict round-trip `G'' ⋙ F'' = 𝟭 (CocHopfBraceFinite C)`. -/
@[simp]
theorem cocHopfBraceFiniteToCocBraceTripleFinite_comp_inv :
    cocHopfBraceFiniteToCocBraceTripleFinite C ⋙
        cocBraceTripleFiniteToCocHopfBraceFinite C =
      𝟭 (CocHopfBraceFinite C) := by
  refine CategoryTheory.Functor.ext (fun H => ObjectProperty.FullSubcategory.ext ?_)
    (fun {H B} f => ObjectProperty.hom_ext _ (HopfBrace.hom_ext ?_))
  · have h1 := congrArg ObjectProperty.FullSubcategory.obj
      ((cocHopfBraceToSHopfBrace C).obj
        ((cocHopfBraceFiniteToCocHopfBrace C).obj H)).toBraceTriple_toSHopfBrace
    rwa [BraceTriple.toSHopfBrace_obj, cocHopfBraceToSHopfBrace_obj,
      cocHopfBraceFiniteToCocHopfBrace_obj] at h1
  · rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      HopfBrace.comp_hom, HopfBrace.comp_hom, Functor.comp_map, Functor.id_map,
      cocBraceTripleFiniteToCocHopfBraceFinite_map,
      cocHopfBraceFiniteToCocBraceTripleFinite_map, eqToHom_sub_hb_hom, eqToHom_sub_hb_hom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Strict categorical isomorphism `CocBraceTripleFinite C ≅ CocHopfBraceFinite C` in `Cat`. -/
def cocBraceTripleFiniteIsoCocHopfBraceFinite :
    Cat.of (CocBraceTripleFinite C) ≅ Cat.of (CocHopfBraceFinite C) where
  hom := (cocBraceTripleFiniteToCocHopfBraceFinite C).toCatHom
  inv := (cocHopfBraceFiniteToCocBraceTripleFinite C).toCatHom
  hom_inv_id := Cat.ext (cocBraceTripleFiniteToCocHopfBraceFinite_comp_inv C)
  inv_hom_id := Cat.ext (cocHopfBraceFiniteToCocBraceTripleFinite_comp_inv C)

@[simp]
lemma cocBraceTripleFiniteIsoCocHopfBraceFinite_hom :
    (cocBraceTripleFiniteIsoCocHopfBraceFinite C).hom =
      (cocBraceTripleFiniteToCocHopfBraceFinite C).toCatHom := by rfl

@[simp]
lemma cocBraceTripleFiniteIsoCocHopfBraceFinite_inv :
    (cocBraceTripleFiniteIsoCocHopfBraceFinite C).inv =
      (cocHopfBraceFiniteToCocBraceTripleFinite C).toCatHom := by rfl

end FunctorIsos

end Papers.arxiv_2311_05235
