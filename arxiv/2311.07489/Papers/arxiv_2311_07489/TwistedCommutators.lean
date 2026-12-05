module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Shan Deval, Tim Van der Linden, "Twisted
   Commutators and Internal Crossed Modules", arXiv:2311.07489,
   https://arxiv.org/abs/2311.07489v1, DOI: https://doi.org/10.32513/asetmj/1932200824027.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.InternalAction
public import Papers.arxiv_2311_07489.MultiplicativeGraphs

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.GroupTheory.Perm.Fin

/-!
# Commutators Twisted by an Internal Action and Action Equivariance

This module formalizes Section 2.3 of Bo Shan Deval and
Tim Van der Linden, *Twisted Commutators and Internal Crossed Modules* (`arXiv:2311.07489v1`),
developing the bifunctor `(- ♭ -)`, the explicit coequalizer semidirect product split short exact
sequence `0 ⟶ X ⟶ X ⋊_ξ B ⇄ B ⟶ 0` induced by an internal action `ξ : BFlatActionObj B X`,
trivial/conjugation/subtractor actions, twisted commutativity and commutators `[f, g]_ξ`, and the
equivariance characterizations linking twisted commutativity to conjugation and action morphisms.

## Main declarations
- `Papers.arxiv_2311_07489.bFlatBimap`, `Papers.arxiv_2311_07489.semidirectObj`,
  `Papers.arxiv_2311_07489.semidirectSplitExt`,
  `Papers.arxiv_2311_07489.ofSplitExtOverCat_semidirectSplitExt`
- `Papers.arxiv_2311_07489.trivAction`, `Papers.arxiv_2311_07489.conjAction`,
  `Papers.arxiv_2311_07489.subtractorAction`, `Papers.arxiv_2311_07489.ActionCommute`,
  `Papers.arxiv_2311_07489.actionCosmashObj`, `Papers.arxiv_2311_07489.actionCommutator`,
  `Papers.arxiv_2311_07489.actionCommute_iff_actionCommutator_eq_bot`
- `Papers.arxiv_2311_07489.IsActionEquivariant`,
  `Papers.arxiv_2311_07489.isActionEquivariant_iff_exists_splitExtHom`,
  `Papers.arxiv_2311_07489.actionCommute_iff_isActionEquivariant_conjAction`,
  `Papers.arxiv_2311_07489.isActionEquivariant_conjAction_of_splitExt`,
  `Papers.arxiv_2311_07489.isActionEquivariant_iff_actionCommute`

## Source correspondence
References labels in
`Twisted_Commutators_and_Internal_Crossed_Modules.tex`:
- `\label{diagr:SES xi p}`, `\label{diagr:induced SSES}` ↔
  `Papers.arxiv_2311_07489.semidirectObj`, `Papers.arxiv_2311_07489.semidirectSplitExt`,
  `Papers.arxiv_2311_07489.ofSplitExtOverCat_semidirectSplitExt`
- `\label{ex:triv action}`, `\label{rem:triv twisted commut}` ↔
  `Papers.arxiv_2311_07489.trivAction`, `Papers.arxiv_2311_07489.conjAction`,
  `Papers.arxiv_2311_07489.actionCommute_trivAction_iff`,
  `Papers.arxiv_2311_07489.actionCommutator_trivAction`
- Section 2.3 Definitions & Subtractor Example (L616--646) ↔
  `Papers.arxiv_2311_07489.ActionCommute`, `Papers.arxiv_2311_07489.actionCommutator`,
  `Papers.arxiv_2311_07489.actionCommute_iff_actionCommutator_eq_bot`,
  `Papers.arxiv_2311_07489.subtractorAction`,
  `Papers.arxiv_2311_07489.hasSubtractorAlong_iff_actionCommute`
- `\label{lemma:equivariance => commutativity}`,
  `\label{coroll:commutativity => equivariance}` ↔
  `Papers.arxiv_2311_07489.IsActionEquivariant`,
  `Papers.arxiv_2311_07489.actionCommute_iff_isActionEquivariant_conjAction`,
  `Papers.arxiv_2311_07489.isActionEquivariant_conjAction_of_splitExt`,
  `Papers.arxiv_2311_07489.isActionEquivariant_iff_actionCommute`,
  `Papers.arxiv_2311_07489.ActionCommute.comp_of_isActionEquivariant`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2311_07489

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc equalizer.lift_ι equalizer.lift_ι_assoc
  coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc coprod.inr_desc_assoc
  Limits.prod.lift_fst Limits.prod.lift_snd Limits.prod.lift_fst_assoc Limits.prod.lift_snd_assoc

section BFlatBifunctor
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryCoproducts C] [HasKernels C]

/-- The bifunctorial map `g ♭ f : bFlatObj B X ⟶ bFlatObj B' X'` induced by `g : B ⟶ B'` and
`f : X ⟶ X'`. -/
noncomputable def bFlatBimap {B B' X X' : C} (g : B ⟶ B') (f : X ⟶ X') :
    bFlatObj B X ⟶ bFlatObj B' X' :=
  bFlatMapLeft g X ≫ bFlatMap B' f

/-- Definitional unfolding of `bFlatBimap`. -/
lemma bFlatBimap_def {B B' X X' : C} (g : B ⟶ B') (f : X ⟶ X') :
    bFlatBimap g f = bFlatMapLeft g X ≫ bFlatMap B' f := by rfl

/-- Compatibility of `bFlatBimap g f` with the canonical kernel inclusions `bFlatκ`:
`(g ♭ f) ≫ κ_{B',X'} = κ_{B,X} ≫ (g + f)`. -/
@[reassoc (attr := simp)]
lemma bFlatBimap_bFlatκ {B B' X X' : C} (g : B ⟶ B') (f : X ⟶ X') :
    bFlatBimap g f ≫ bFlatκ B' X' = bFlatκ B X ≫ coprod.map g f := by
  rw [bFlatBimap_def, assoc, bFlatMap_bFlatκ, bFlatMapLeft_bFlatκ_assoc]
  exact congrArg (bFlatκ B X ≫ ·) (coprod.hom_ext (by simp) (by simp))

@[grind =]
lemma bFlatBimap_id (B X : C) : bFlatBimap (𝟙 B) (𝟙 X) = 𝟙 (bFlatObj B X) := by
  rw [← cancel_mono (bFlatκ B X), bFlatBimap_bFlatκ, id_comp]
  have hmap : coprod.map (𝟙 B) (𝟙 X) = 𝟙 (B ⨿ X) := coprod.hom_ext (by simp) (by simp)
  rw [hmap, comp_id]

@[simp, reassoc]
lemma bFlatBimap_comp {B B' B'' X X' X'' : C} (g₁ : B ⟶ B') (g₂ : B' ⟶ B'')
    (f₁ : X ⟶ X') (f₂ : X' ⟶ X'') :
    bFlatBimap (g₁ ≫ g₂) (f₁ ≫ f₂) = bFlatBimap g₁ f₁ ≫ bFlatBimap g₂ f₂ := by
  rw [← cancel_mono (bFlatκ B'' X''), bFlatBimap_bFlatκ, assoc, bFlatBimap_bFlatκ,
    bFlatBimap_bFlatκ_assoc]
  exact congrArg (bFlatκ B X ≫ ·) (coprod.hom_ext (by simp) (by simp))

@[simp]
lemma bFlatBimap_id_left (B : C) {X X' : C} (f : X ⟶ X') :
    bFlatBimap (𝟙 B) f = bFlatMap B f := by
  rw [bFlatBimap_def, bFlatMapLeft_id, id_comp]

@[simp]
lemma bFlatBimap_id_right {B B' : C} (g : B ⟶ B') (X : C) :
    bFlatBimap g (𝟙 X) = bFlatMapLeft g X := by
  rw [← cancel_mono (bFlatκ B' X), bFlatBimap_bFlatκ, bFlatMapLeft_bFlatκ]

end BFlatBifunctor

section InducedSplitExtension
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryCoproducts C] [HasKernels C]

/-- The semidirect product object `X ⋊_ξ B` of an internal action `ξ : BFlatActionObj B X`,
constructed explicitly as the coequalizer of `bFlatκ B X` and `ξ.ξ ≫ coprod.inr`. -/
noncomputable abbrev semidirectObj {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] : C :=
  coequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)

/-- Definitional unfolding of `semidirectObj`. -/
lemma semidirectObj_def {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    semidirectObj ξ = coequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr) := rfl

/-- The canonical coequalizer projection `q : B ⨿ X ⟶ semidirectObj ξ`. -/
noncomputable def semidirectQuot {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] : B ⨿ X ⟶ semidirectObj ξ :=
  coequalizer.π (bFlatκ B X) (ξ.ξ ≫ coprod.inr)

/-- Definitional unfolding of `semidirectQuot`. -/
lemma semidirectQuot_def {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    semidirectQuot ξ = coequalizer.π (bFlatκ B X) (ξ.ξ ≫ coprod.inr) := by rfl

/-- Coequalizer relation `bFlatκ B X ≫ semidirectQuot ξ = ξ.ξ ≫ coprod.inr ≫ semidirectQuot ξ`. -/
@[reassoc]
lemma bFlatκ_semidirectQuot {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    bFlatκ B X ≫ semidirectQuot ξ = ξ.ξ ≫ coprod.inr ≫ semidirectQuot ξ :=
  (coequalizer.condition (bFlatκ B X) (ξ.ξ ≫ coprod.inr)).trans (assoc _ _ _)

/-- The canonical kernel morphism `k = ι₂ ≫ q : X ⟶ semidirectObj ξ`. -/
noncomputable def semidirectKer {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] : X ⟶ semidirectObj ξ :=
  coprod.inr ≫ semidirectQuot ξ

/-- Definitional unfolding of `semidirectKer`. -/
lemma semidirectKer_def {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    semidirectKer ξ = coprod.inr ≫ semidirectQuot ξ := by rfl

/-- The canonical section morphism `s = ι₁ ≫ q : B ⟶ semidirectObj ξ`. -/
noncomputable def semidirectSec {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] : B ⟶ semidirectObj ξ :=
  coprod.inl ≫ semidirectQuot ξ

/-- Definitional unfolding of `semidirectSec`. -/
lemma semidirectSec_def {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    semidirectSec ξ = coprod.inl ≫ semidirectQuot ξ := by rfl

/-- The canonical projection morphism `p : semidirectObj ξ ⟶ B` induced by `bFlatProj B X`. -/
noncomputable def semidirectProj {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] : semidirectObj ξ ⟶ B :=
  coequalizer.desc (bFlatProj B X) (by rw [bFlatκ_bFlatProj, assoc, inr_bFlatProj, comp_zero])

/-- Definitional unfolding of `semidirectProj`. -/
lemma semidirectProj_def {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    semidirectProj ξ = coequalizer.desc (bFlatProj B X)
      (by rw [bFlatκ_bFlatProj, assoc, inr_bFlatProj, comp_zero]) := by rfl

@[reassoc (attr := simp)]
lemma semidirectQuot_proj {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    semidirectQuot ξ ≫ semidirectProj ξ = bFlatProj B X := coequalizer.π_desc _ _

@[reassoc (attr := simp)]
lemma semidirectKer_proj {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    semidirectKer ξ ≫ semidirectProj ξ = 0 := by
  rw [semidirectKer_def, assoc, semidirectQuot_proj, inr_bFlatProj]

@[reassoc (attr := simp)]
lemma semidirectSec_proj {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    semidirectSec ξ ≫ semidirectProj ξ = 𝟙 B := by
  rw [semidirectSec_def, assoc, semidirectQuot_proj, inl_bFlatProj]

@[simp]
lemma coprod_desc_semidirectSec_ker {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    coprod.desc (semidirectSec ξ) (semidirectKer ξ) = semidirectQuot ξ :=
  coprod.hom_ext (by simp [semidirectSec_def]) (by simp [semidirectKer_def])

@[reassoc]
lemma bFlatκ_desc_semidirectSec_ker {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    bFlatκ B X ≫ coprod.desc (semidirectSec ξ) (semidirectKer ξ) = ξ.ξ ≫ semidirectKer ξ := by
  rw [coprod_desc_semidirectSec_ker, bFlatκ_semidirectQuot, semidirectKer_def]

/-- For any split extension `E : SplitExtOverCat B X` inducing `ξ` in a semi-abelian category,
the coequalizer `semidirectObj ξ` is canonically isomorphic to `E.A` compatibly with `(k, p, s)`. -/
noncomputable def semidirectIsoOfSplitExt (hC : IsSemiAbelian C) {B X : C}
    (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    (E : SplitExtOverCat B X) (hE : BFlatActionObj.ofSplitExtOverCat E = ξ) :
    semidirectObj ξ ≅ E.A := by
  have := hC.hasZeroObject; let _ := hC.regular; have := hC.isHomological.hasPullbacks
  let hN := isNormalCategory_of_isSemiAbelian hC
  let π₀ : B ⨿ X ⟶ E.A := coprod.desc E.β E.k
  have hcond : bFlatκ B X ≫ π₀ = (ξ.ξ ≫ coprod.inr) ≫ π₀ := by
    dsimp [π₀]; rw [assoc, coprod.inr_desc, ← hE, BFlatActionObj.ofSplitExtOverCat_ξ_k]
  let θ : semidirectObj ξ ⟶ E.A := coequalizer.desc π₀ hcond
  have hqθ : semidirectQuot ξ ≫ θ = π₀ := coequalizer.π_desc π₀ hcond
  have hksE : IsJointlyStronglyEpi E.β E.k :=
    (isJointlyStronglyEpi_of_splitShortExact hC.isProtomodular
      E.toSplitExtCat.toSplitShortExact).symm
  have hstrong : StrongEpi π₀ := (isJointlyStronglyEpi_iff_strongEpi_coprod_desc E.β E.k).mp hksE
  have hreg : IsRegularEpi π₀ := isRegularEpi_of_strongEpi π₀
  let hc : IsColimit (CokernelCofork.ofπ π₀ (kernel.condition π₀)) :=
    hN.isColimitCokernelCofork π₀
  have hπ₀_α : π₀ ≫ E.α = bFlatProj B X := coprod.hom_ext (by simp [π₀]) (by simp [π₀])
  have hker_proj : kernel.ι π₀ ≫ bFlatProj B X = 0 := by
    rw [← hπ₀_α, ← assoc, kernel.condition, zero_comp]
  let j : kernel π₀ ⟶ bFlatObj B X := kernel.lift (bFlatProj B X) (kernel.ι π₀) hker_proj
  have hj_κ : j ≫ bFlatκ B X = kernel.ι π₀ := kernel.lift_ι _ _ _
  have : Mono E.k := E.toSplitExtCat.mono_k
  have hj_ξ : j ≫ ξ.ξ = 0 := (cancel_mono E.k).mp (by
    rw [assoc, ← hE, BFlatActionObj.ofSplitExtOverCat_ξ_k, ← assoc, hj_κ, kernel.condition,
      zero_comp])
  have hker_q : kernel.ι π₀ ≫ semidirectQuot ξ = 0 := by
    rw [← hj_κ, assoc, bFlatκ_semidirectQuot, ← assoc, hj_ξ, zero_comp]
  let θ_inv : E.A ⟶ semidirectObj ξ := hc.desc (CokernelCofork.ofπ (semidirectQuot ξ) hker_q)
  have hπ₀_inv : π₀ ≫ θ_inv = semidirectQuot ξ := Cofork.IsColimit.π_desc hc
  have : Epi π₀ := (IsRegularEpi.getStruct π₀).epi
  exact
    { hom := θ
      inv := θ_inv
      hom_inv_id := coequalizer.hom_ext (by
        rw [← semidirectQuot_def, ← assoc, hqθ, hπ₀_inv, comp_id])
      inv_hom_id := (cancel_epi π₀).mp (by rw [← assoc, hπ₀_inv, hqθ, comp_id]) }

@[reassoc (attr := simp)]
lemma semidirectQuot_isoOfSplitExt_hom (hC : IsSemiAbelian C) {B X : C}
    (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    (E : SplitExtOverCat B X) (hE : BFlatActionObj.ofSplitExtOverCat E = ξ) :
    semidirectQuot ξ ≫ (semidirectIsoOfSplitExt hC ξ E hE).hom = coprod.desc E.β E.k :=
  coequalizer.π_desc _ _

@[reassoc (attr := simp)]
lemma semidirectKer_isoOfSplitExt_hom (hC : IsSemiAbelian C) {B X : C}
    (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    (E : SplitExtOverCat B X) (hE : BFlatActionObj.ofSplitExtOverCat E = ξ) :
    semidirectKer ξ ≫ (semidirectIsoOfSplitExt hC ξ E hE).hom = E.k := by
  rw [semidirectKer_def, assoc, semidirectQuot_isoOfSplitExt_hom, coprod.inr_desc]

@[reassoc (attr := simp)]
lemma semidirectSec_isoOfSplitExt_hom (hC : IsSemiAbelian C) {B X : C}
    (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    (E : SplitExtOverCat B X) (hE : BFlatActionObj.ofSplitExtOverCat E = ξ) :
    semidirectSec ξ ≫ (semidirectIsoOfSplitExt hC ξ E hE).hom = E.β := by
  rw [semidirectSec_def, assoc, semidirectQuot_isoOfSplitExt_hom, coprod.inl_desc]

@[reassoc (attr := simp)]
lemma semidirectIsoOfSplitExt_hom_α (hC : IsSemiAbelian C) {B X : C}
    (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    (E : SplitExtOverCat B X) (hE : BFlatActionObj.ofSplitExtOverCat E = ξ) :
    (semidirectIsoOfSplitExt hC ξ E hE).hom ≫ E.α = semidirectProj ξ := by
  refine coequalizer.hom_ext ?_
  rw [← semidirectQuot_def, ← assoc, semidirectQuot_isoOfSplitExt_hom, semidirectQuot_proj]
  exact coprod.hom_ext (by simp) (by simp)

/-- The explicit coequalizer split short exact sequence `0 ⟶ X ⟶ X ⋊_ξ B ⇄ B ⟶ 0` induced by an
internal action `ξ : BFlatActionObj B X` in a semi-abelian category `C`. -/
@[expose]
noncomputable def semidirectSplitExt (hC : IsSemiAbelian C) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] : SplitExtOverCat B X :=
  let hex : ∃ E₀ : SplitExtOverCat B X, BFlatActionObj.ofSplitExtOverCat E₀ = ξ := by
    let x₀ : SplExtObj B X := (SplExtObj.equivBFlatActionObj hC B X).symm ξ
    obtain ⟨E₀, hE₀⟩ := Quotient.exists_rep x₀
    have h1 : BFlatActionObj.ofSplExtObj x₀ = ξ :=
      (SplExtObj.equivBFlatActionObj hC B X).apply_symm_apply ξ
    rw [← SplExtObj.mk_def] at hE₀
    exact ⟨E₀, by rw [← h1, ← hE₀, BFlatActionObj.ofSplExtObj_mk]⟩
  let E₀ : SplitExtOverCat B X := Classical.choose hex
  let hE₀ : BFlatActionObj.ofSplitExtOverCat E₀ = ξ := Classical.choose_spec hex
  let e : semidirectObj ξ ≅ E₀.A := semidirectIsoOfSplitExt hC ξ E₀ hE₀
  { A := semidirectObj ξ
    k := semidirectKer ξ
    α := semidirectProj ξ
    β := semidirectSec ξ
    w := semidirectKer_proj ξ
    isKernel := KernelFork.IsLimit.ofι (semidirectKer ξ) (semidirectKer_proj ξ)
      (fun {_} u hu ↦ E₀.toSplitExtCat.lift (u ≫ e.hom)
        (by rw [assoc, semidirectIsoOfSplitExt_hom_α, hu]))
      (fun {_} u _ ↦ (cancel_mono e.hom).mp
        (by rw [assoc, semidirectKer_isoOfSplitExt_hom, E₀.toSplitExtCat.lift_k]))
      (fun {_} _ _ m hm ↦ E₀.toSplitExtCat.hom_ext_k (by
        change m ≫ E₀.k = _ ≫ E₀.k
        rw [E₀.toSplitExtCat.lift_k, ← semidirectKer_isoOfSplitExt_hom hC ξ E₀ hE₀,
          ← assoc, hm]))
    sec := semidirectSec_proj ξ }

@[simp] lemma semidirectSplitExt_A (hC : IsSemiAbelian C) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    (semidirectSplitExt hC ξ).A = semidirectObj ξ := rfl

@[simp] lemma semidirectSplitExt_k (hC : IsSemiAbelian C) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    (semidirectSplitExt hC ξ).k = semidirectKer ξ := rfl

@[simp] lemma semidirectSplitExt_α (hC : IsSemiAbelian C) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    (semidirectSplitExt hC ξ).α = semidirectProj ξ := rfl

@[simp] lemma semidirectSplitExt_β (hC : IsSemiAbelian C) {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    (semidirectSplitExt hC ξ).β = semidirectSec ξ := rfl

/-- The internal action extracted from `semidirectSplitExt hC ξ` recovers `ξ`. -/
@[simp]
theorem ofSplitExtOverCat_semidirectSplitExt (hC : IsSemiAbelian C) {B X : C}
    (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    BFlatActionObj.ofSplitExtOverCat (semidirectSplitExt hC ξ) = ξ := by
  have : Mono (semidirectSplitExt hC ξ).k := (semidirectSplitExt hC ξ).toSplitExtCat.mono_k
  ext
  rw [← cancel_mono (semidirectSplitExt hC ξ).k, BFlatActionObj.ofSplitExtOverCat_ξ_k]
  exact bFlatκ_desc_semidirectSec_ker ξ

/-- Any two split extensions `E₁, E₂ : SplitExtOverCat B X` inducing the same internal action in a
semi-abelian category admit a canonical isomorphism in `SplitExtOverCat B X`. -/
theorem nonempty_iso_of_ofSplitExtOverCat_eq (hC : IsSemiAbelian C) {B X : C}
    {E₁ E₂ : SplitExtOverCat B X}
    (h : BFlatActionObj.ofSplitExtOverCat E₁ = BFlatActionObj.ofSplitExtOverCat E₂) :
    Nonempty (E₁ ≅ E₂) := by
  rw [← SplExtObj.mk_eq_mk_iff]
  apply (SplExtObj.equivBFlatActionObj hC B X).injective
  simpa only [SplExtObj.equivBFlatActionObj_apply, BFlatActionObj.ofSplExtObj_mk] using h

end InducedSplitExtension

section SplitShortExactProjUnique
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasEqualizers C]

/-- For a jointly strongly epimorphic cospan `(k, s)`, any morphism `p : A ⟶ B` satisfying
`k ≫ p = 0` and `s ≫ p = 𝟙 B` is uniquely determined as the `(k, s)`-cooperator of `0` and `𝟙 B`.
-/
lemma splitShortExact_proj_unique {X A B : C} {k : X ⟶ A} {s : B ⟶ A}
    (hks : IsJointlyStronglyEpi k s) {p₁ p₂ : A ⟶ B}
    (h₁k : k ≫ p₁ = 0) (h₁s : s ≫ p₁ = 𝟙 B)
    (h₂k : k ≫ p₂ = 0) (h₂s : s ≫ p₂ = 𝟙 B) : p₁ = p₂ :=
  RelCommute.cooperator_unique hks h₁k h₁s h₂k h₂s

end SplitShortExactProjUnique

section TrivialConjugationAndSubtractorActions
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryProducts C]

/-- The trivial split extension `0 ⟶ X ⟶ X ⨯ B ⇄ B ⟶ 0` with kernel inclusion `(𝟙 X, 0)`,
projection `prod.snd`, and section `(0, 𝟙 B)`. -/
@[expose, simps]
noncomputable def trivSplitExt (B X : C) : SplitExtOverCat B X where
  A := X ⨯ B
  k := Limits.prod.lift (𝟙 X) 0
  α := Limits.prod.snd
  β := Limits.prod.lift 0 (𝟙 B)
  w := Limits.prod.lift_snd _ _
  isKernel := KernelFork.IsLimit.ofι _ _
    (fun {_} u _ ↦ u ≫ Limits.prod.fst)
    (fun {_} u hu ↦ Limits.prod.hom_ext (by simp) (by simp [hu]))
    (fun {_} _ _ _ hm ↦ by simpa using hm =≫ Limits.prod.fst)
  sec := Limits.prod.lift_snd _ _

/-- The conjugation split extension `0 ⟶ X ⟶ X ⨯ X ⇄ X ⟶ 0` with kernel inclusion `(𝟙 X, 0)`,
projection `prod.snd`, and diagonal section `Δ_X = (𝟙 X, 𝟙 X)`. -/
@[expose, simps]
noncomputable def conjSplitExt (X : C) : SplitExtOverCat X X where
  A := X ⨯ X
  k := Limits.prod.lift (𝟙 X) 0
  α := Limits.prod.snd
  β := Limits.prod.lift (𝟙 X) (𝟙 X)
  w := Limits.prod.lift_snd _ _
  isKernel := (trivSplitExt X X).isKernel
  sec := Limits.prod.lift_snd _ _

/-- The split extension `0 ⟶ Y ⟶ Y ⨯ X ⇄ X ⟶ 0` associated to an arbitrary morphism `f : X ⟶ Y`,
with kernel inclusion `(𝟙 Y, 0)`, projection `prod.snd`, and section `(f, 𝟙 X)`. -/
@[expose, simps]
noncomputable def subtractorSplitExt {X Y : C} (f : X ⟶ Y) : SplitExtOverCat X Y where
  A := Y ⨯ X
  k := Limits.prod.lift (𝟙 Y) 0
  α := Limits.prod.snd
  β := Limits.prod.lift f (𝟙 X)
  w := Limits.prod.lift_snd _ _
  isKernel := (trivSplitExt X Y).isKernel
  sec := Limits.prod.lift_snd _ _

@[simp]
lemma subtractorSplitExt_id (X : C) : subtractorSplitExt (𝟙 X) = conjSplitExt X := rfl

variable [HasBinaryCoproducts C] [HasKernels C]

/-- The trivial internal action `ξ = bFlatκ B X ≫ coprod.desc 0 (𝟙 X)` of `B` on `X`, defined via
its induced split extension `trivSplitExt B X`. -/
noncomputable def trivAction (B X : C) : BFlatActionObj B X :=
  BFlatActionObj.ofSplitExtOverCat (trivSplitExt B X)

/-- Explicit formula `(trivAction B X).ξ = bFlatκ B X ≫ coprod.desc 0 (𝟙 X)`. -/
@[simp]
theorem trivAction_ξ (B X : C) :
    (trivAction B X).ξ = bFlatκ B X ≫ coprod.desc 0 (𝟙 X) := by
  have hfst := BFlatActionObj.ofSplitExtOverCat_ξ_k (trivSplitExt B X) =≫ Limits.prod.fst
  change ((trivAction B X).ξ ≫ Limits.prod.lift (𝟙 X) 0) ≫ Limits.prod.fst =
    (bFlatκ B X ≫ coprod.desc (Limits.prod.lift 0 (𝟙 B)) (Limits.prod.lift (𝟙 X) 0)) ≫
      Limits.prod.fst at hfst
  have hd : coprod.desc (Limits.prod.lift 0 (𝟙 B)) (Limits.prod.lift (𝟙 X) 0) ≫ Limits.prod.fst =
      coprod.desc 0 (𝟙 X) := coprod.hom_ext (by simp) (by simp)
  rwa [assoc, Limits.prod.lift_fst, comp_id, assoc, hd] at hfst

/-- `trivSplitExt B X` induces `trivAction B X`. -/
@[simp]
lemma ofSplitExtOverCat_trivSplitExt (B X : C) :
    BFlatActionObj.ofSplitExtOverCat (trivSplitExt B X) = trivAction B X := by rfl

/-- The conjugation action `c^{X,X} : BFlatActionObj X X` of `X` on itself, defined via its induced
split extension `conjSplitExt X`. -/
noncomputable def conjAction (X : C) : BFlatActionObj X X :=
  BFlatActionObj.ofSplitExtOverCat (conjSplitExt X)

/-- Explicit formula `(conjAction X).ξ = bFlatκ X X ≫ coprod.desc (𝟙 X) (𝟙 X)`. -/
@[simp]
theorem conjAction_ξ (X : C) :
    (conjAction X).ξ = bFlatκ X X ≫ coprod.desc (𝟙 X) (𝟙 X) := by
  have hfst := BFlatActionObj.ofSplitExtOverCat_ξ_k (conjSplitExt X) =≫ Limits.prod.fst
  change ((conjAction X).ξ ≫ Limits.prod.lift (𝟙 X) 0) ≫ Limits.prod.fst =
    (bFlatκ X X ≫ coprod.desc (Limits.prod.lift (𝟙 X) (𝟙 X)) (Limits.prod.lift (𝟙 X) 0)) ≫
      Limits.prod.fst at hfst
  have hd : coprod.desc (Limits.prod.lift (𝟙 X) (𝟙 X)) (Limits.prod.lift (𝟙 X) 0) ≫
      Limits.prod.fst = coprod.desc (𝟙 X) (𝟙 X) := coprod.hom_ext (by simp) (by simp)
  rwa [assoc, Limits.prod.lift_fst, comp_id, assoc, hd] at hfst

/-- `conjSplitExt X` induces `conjAction X`. -/
@[simp]
lemma ofSplitExtOverCat_conjSplitExt (X : C) :
    BFlatActionObj.ofSplitExtOverCat (conjSplitExt X) = conjAction X := by rfl

/-- The internal action of `X` on `Y` induced by `subtractorSplitExt f` for `f : X ⟶ Y`. -/
noncomputable def subtractorAction {X Y : C} (f : X ⟶ Y) : BFlatActionObj X Y :=
  BFlatActionObj.ofSplitExtOverCat (subtractorSplitExt f)

/-- Explicit formula `(subtractorAction f).ξ = bFlatκ X Y ≫ coprod.desc f (𝟙 Y)`. -/
@[simp]
theorem subtractorAction_ξ {X Y : C} (f : X ⟶ Y) :
    (subtractorAction f).ξ = bFlatκ X Y ≫ coprod.desc f (𝟙 Y) := by
  have hfst := BFlatActionObj.ofSplitExtOverCat_ξ_k (subtractorSplitExt f) =≫ Limits.prod.fst
  change ((subtractorAction f).ξ ≫ Limits.prod.lift (𝟙 Y) 0) ≫ Limits.prod.fst =
    (bFlatκ X Y ≫ coprod.desc (Limits.prod.lift f (𝟙 X)) (Limits.prod.lift (𝟙 Y) 0)) ≫
      Limits.prod.fst at hfst
  have hd : coprod.desc (Limits.prod.lift f (𝟙 X)) (Limits.prod.lift (𝟙 Y) 0) ≫
      Limits.prod.fst = coprod.desc f (𝟙 Y) := coprod.hom_ext (by simp) (by simp)
  rwa [assoc, Limits.prod.lift_fst, comp_id, assoc, hd] at hfst

/-- `subtractorSplitExt f` induces `subtractorAction f`. -/
@[simp]
lemma ofSplitExtOverCat_subtractorSplitExt {X Y : C} (f : X ⟶ Y) :
    BFlatActionObj.ofSplitExtOverCat (subtractorSplitExt f) = subtractorAction f := by rfl

/-- When `Y = X` and `f = 𝟙 X`, `subtractorAction (𝟙 X)` recovers `conjAction X`. -/
@[simp]
lemma subtractorAction_id (X : C) : subtractorAction (𝟙 X) = conjAction X := by rfl

end TrivialConjugationAndSubtractorActions

section TwistedCommutativityAndCommutators
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryCoproducts C] [HasKernels C]

/-- Two coterminal morphisms `f : X ⟶ Y` and `g : B ⟶ Y` commute relatively to an internal action
`ξ : BFlatActionObj B X` (`ξ`-commute) if they commute relatively to the induced cospan
`(semidirectKer ξ, semidirectSec ξ)`. -/
def ActionCommute {B X Y : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (f : X ⟶ Y) (g : B ⟶ Y) : Prop :=
  RelCommute (semidirectKer ξ) (semidirectSec ξ) f g

/-- Definitional characterization of `ActionCommute`. -/
@[grind =]
lemma actionCommute_iff {B X Y : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (f : X ⟶ Y) (g : B ⟶ Y) :
    ActionCommute ξ f g ↔ RelCommute (semidirectKer ξ) (semidirectSec ξ) f g := Iff.rfl

/-- The twisted cosmash product `X ◇_ξ B` induced by an internal action `ξ`. -/
noncomputable abbrev actionCosmashObj {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] : C :=
  relCosmashObj (semidirectKer ξ) (semidirectSec ξ)

/-- Definitional unfolding of `actionCosmashObj`. -/
lemma actionCosmashObj_def {B X : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    actionCosmashObj ξ = relCosmashObj (semidirectKer ξ) (semidirectSec ξ) := rfl

/-- The commutator `[f, g]_ξ : Subobject Y` twisted by an internal action `ξ`. -/
noncomputable def actionCommutator [HasImages C] {B X Y : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (f : X ⟶ Y) (g : B ⟶ Y) : Subobject Y :=
  relCommutator (semidirectKer ξ) (semidirectSec ξ) f g

/-- Definitional unfolding of `actionCommutator`. -/
lemma actionCommutator_def [HasImages C] {B X Y : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (f : X ⟶ Y) (g : B ⟶ Y) :
    actionCommutator ξ f g = relCommutator (semidirectKer ξ) (semidirectSec ξ) f g := by rfl

/-- In a semi-abelian category, `ActionCommute ξ f g` agrees with `(E.k, E.β)`-commutativity for
any split extension `E : SplitExtOverCat B X` inducing `ξ`. -/
theorem actionCommute_iff_relCommute_of_splitExt (hC : IsSemiAbelian C) {B X Y : C}
    (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    (E : SplitExtOverCat B X) (hE : BFlatActionObj.ofSplitExtOverCat E = ξ)
    (f : X ⟶ Y) (g : B ⟶ Y) :
    ActionCommute ξ f g ↔ RelCommute E.k E.β f g := by
  let e := semidirectIsoOfSplitExt hC ξ E hE
  have hk : semidirectKer ξ ≫ e.hom = E.k := semidirectKer_isoOfSplitExt_hom hC ξ E hE
  have hs : semidirectSec ξ ≫ e.hom = E.β := semidirectSec_isoOfSplitExt_hom hC ξ E hE
  rw [actionCommute_iff, relCommute_iff, relCommute_iff]
  refine ⟨fun ⟨φ, hφk, hφs⟩ ↦ ⟨e.inv ≫ φ, ?_, ?_⟩, fun ⟨ψ, hψk, hψs⟩ ↦ ⟨e.hom ≫ ψ, ?_, ?_⟩⟩
  · rw [← hk, assoc, e.hom_inv_id_assoc, hφk]
  · rw [← hs, assoc, e.hom_inv_id_assoc, hφs]
  · rw [← assoc, hk, hψk]
  · rw [← assoc, hs, hψs]

/-- For the trivial action `trivAction B X`, `ActionCommute` recovers classical `HuqCooperate`. -/
theorem actionCommute_trivAction_iff [HasBinaryProducts C] (hC : IsSemiAbelian C)
    {B X Y : C} [HasCoequalizer (bFlatκ B X) ((trivAction B X).ξ ≫ coprod.inr)]
    (f : X ⟶ Y) (g : B ⟶ Y) :
    ActionCommute (trivAction B X) f g ↔ HuqCooperate f g := by
  rw [actionCommute_iff_relCommute_of_splitExt hC (trivAction B X) (trivSplitExt B X)
      (ofSplitExtOverCat_trivSplitExt B X), huqCooperate_iff_relCommute]
  rfl

/-- In a semi-abelian category, `f : X ⟶ Y` admits a subtractor along `g : Y ⟶ Z` if and only if
`g` and `0` commute relatively to `subtractorAction f`. -/
theorem hasSubtractorAlong_iff_actionCommute [HasBinaryProducts C] (hC : IsSemiAbelian C)
    {X Y Z : C} (f : X ⟶ Y)
    [HasCoequalizer (bFlatκ X Y) ((subtractorAction f).ξ ≫ coprod.inr)] (g : Y ⟶ Z) :
    HasSubtractorAlong f g ↔ ActionCommute (subtractorAction f) g (0 : X ⟶ Z) := by
  rw [hasSubtractorAlong_def, actionCommute_iff_relCommute_of_splitExt hC (subtractorAction f)
    (subtractorSplitExt f) (ofSplitExtOverCat_subtractorSplitExt f)]
  rfl

end TwistedCommutativityAndCommutators

section TwistedCommutatorRegular
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryCoproducts C] [Regular C]

/-- In a semi-abelian category, the twisted commutator `[f, g]_ξ` equals `relCommutator E.k E.β f g`
for every split extension `E : SplitExtOverCat B X` inducing `ξ`. -/
theorem actionCommutator_eq_relCommutator_of_splitExt (hC : IsSemiAbelian C)
    {B X Y : C} (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    (E : SplitExtOverCat B X) (hE : BFlatActionObj.ofSplitExtOverCat E = ξ)
    (f : X ⟶ Y) (g : B ⟶ Y) :
    actionCommutator ξ f g = relCommutator E.k E.β f g := by
  let e := semidirectIsoOfSplitExt hC ξ E hE
  rw [actionCommutator_def, ← semidirectKer_isoOfSplitExt_hom hC ξ E hE,
    ← semidirectSec_isoOfSplitExt_hom hC ξ E hE]
  exact (relCommutator_comp_iso (semidirectKer ξ) (semidirectSec ξ) e f g).symm

/-- In a semi-abelian category, `f` and `g` commute relatively to `ξ` if and only if `[f, g]_ξ = ⊥`.
-/
theorem actionCommute_iff_actionCommutator_eq_bot [HasZeroObject C]
    (hC : IsSemiAbelian C) {B X Y : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (f : X ⟶ Y) (g : B ⟶ Y) :
    ActionCommute ξ f g ↔ actionCommutator ξ f g = ⊥ := by
  have hks : IsJointlyStronglyEpi (semidirectKer ξ) (semidirectSec ξ) :=
    isJointlyStronglyEpi_of_splitShortExact hC.isProtomodular
      (semidirectSplitExt hC ξ).toSplitExtCat.toSplitShortExact
  rw [actionCommute_iff, actionCommutator_def]
  exact relCommute_iff_relCommutator_eq_bot (isNormalCategory_of_isSemiAbelian hC) hks f g

/-- For the trivial action `trivAction B X`, `actionCommutator` equals `higginsCommutator`. -/
theorem actionCommutator_trivAction (hC : IsSemiAbelian C)
    {B X Y : C} [HasCoequalizer (bFlatκ B X) ((trivAction B X).ξ ≫ coprod.inr)]
    (f : X ⟶ Y) (g : B ⟶ Y) :
    actionCommutator (trivAction B X) f g = higginsCommutator f g := by
  rw [higginsCommutator_def]
  exact actionCommutator_eq_relCommutator_of_splitExt hC (trivAction B X) (trivSplitExt B X)
    (ofSplitExtOverCat_trivSplitExt B X) f g

end TwistedCommutatorRegular

section ConjSplitExtHom
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryProducts C]

/-- Canonical morphism of split short exact sequences from any split extension
`E : SplitExtOverCat B X` to the conjugation split extension `conjSplitExt E.A` along `(E.k, E.β)`.
-/
theorem exists_conjSplitExt_hom_of_splitExt {B X : C} (E : SplitExtOverCat B X) :
    ∃ ψ : E.A ⟶ E.A ⨯ E.A,
      E.k ≫ ψ = E.k ≫ Limits.prod.lift (𝟙 E.A) 0 ∧
      ψ ≫ Limits.prod.snd = E.α ≫ E.β ∧
      E.β ≫ ψ = E.β ≫ Limits.prod.lift (𝟙 E.A) (𝟙 E.A) :=
  ⟨Limits.prod.lift (𝟙 E.A) (E.α ≫ E.β),
    Limits.prod.hom_ext (by simp) (by simp [E.w_assoc]),
    by simp,
    Limits.prod.hom_ext (by simp) (by simp [E.sec_assoc])⟩

end ConjSplitExtHom

section ActionEquivariance
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryCoproducts C] [HasKernels C]

/-- A pair of morphisms `f : X ⟶ X'` and `g : B ⟶ B'` is equivariant with respect to internal
actions `ξ : BFlatActionObj B X` and `ξ' : BFlatActionObj B' X'` if
`(g ♭ f) ≫ ξ'.ξ = ξ.ξ ≫ f`. -/
def IsActionEquivariant {B B' X X' : C} (ξ : BFlatActionObj B X) (ξ' : BFlatActionObj B' X')
    (f : X ⟶ X') (g : B ⟶ B') : Prop :=
  bFlatBimap g f ≫ ξ'.ξ = ξ.ξ ≫ f

/-- Definitional characterization of `IsActionEquivariant`. -/
@[simp, grind =]
lemma isActionEquivariant_iff {B B' X X' : C} (ξ : BFlatActionObj B X)
    (ξ' : BFlatActionObj B' X') (f : X ⟶ X') (g : B ⟶ B') :
    IsActionEquivariant ξ ξ' f g ↔ bFlatBimap g f ≫ ξ'.ξ = ξ.ξ ≫ f := Iff.rfl

/-- Equivalence between `IsActionEquivariant ξ ξ' f g` and the existence of a morphism of split
short exact sequences `(f, ψ, g)` between any split extensions `E` and `E'` inducing `ξ` and `ξ'`.
-/
theorem isActionEquivariant_iff_exists_splitExtHom (hC : IsSemiAbelian C)
    {B B' X X' : C} {ξ : BFlatActionObj B X} {ξ' : BFlatActionObj B' X'}
    (E : SplitExtOverCat B X) (hE : BFlatActionObj.ofSplitExtOverCat E = ξ)
    (E' : SplitExtOverCat B' X') (hE' : BFlatActionObj.ofSplitExtOverCat E' = ξ')
    (f : X ⟶ X') (g : B ⟶ B') :
    IsActionEquivariant ξ ξ' f g ↔
      ∃ ψ : E.A ⟶ E'.A, E.k ≫ ψ = f ≫ E'.k ∧ ψ ≫ E'.α = E.α ≫ g ∧ E.β ≫ ψ = g ≫ E'.β := by
  have := hC.hasCoequalizers; have := hC.isHomological.hasFiniteLimits
  have : Mono E'.k := E'.toSplitExtCat.mono_k
  rw [isActionEquivariant_iff]
  refine ⟨fun heq ↦ ?_, fun ⟨ψ, hk, _, hs⟩ ↦ ?_⟩
  · let e := semidirectIsoOfSplitExt hC ξ E hE
    have hcond : bFlatκ B X ≫ coprod.desc (g ≫ E'.β) (f ≫ E'.k) =
        (ξ.ξ ≫ coprod.inr) ≫ coprod.desc (g ≫ E'.β) (f ≫ E'.k) := by
      have hmap : coprod.desc (g ≫ E'.β) (f ≫ E'.k) = coprod.map g f ≫ coprod.desc E'.β E'.k :=
        coprod.hom_ext (by simp) (by simp)
      rw [hmap, ← bFlatBimap_bFlatκ_assoc, ← BFlatActionObj.ofSplitExtOverCat_ξ_k, hE',
        ← assoc, heq, assoc, assoc, coprod.inr_map_assoc, coprod.inr_desc]
    let ψ₀ : semidirectObj ξ ⟶ E'.A := coequalizer.desc (coprod.desc (g ≫ E'.β) (f ≫ E'.k)) hcond
    have hqψ₀ : semidirectQuot ξ ≫ ψ₀ = coprod.desc (g ≫ E'.β) (f ≫ E'.k) :=
      coequalizer.π_desc _ _
    let ψ : E.A ⟶ E'.A := e.inv ≫ ψ₀
    have hk : E.k ≫ ψ = f ≫ E'.k := by
      dsimp [ψ]
      rw [← semidirectKer_isoOfSplitExt_hom hC ξ E hE, assoc, e.hom_inv_id_assoc,
        semidirectKer_def, assoc, hqψ₀, coprod.inr_desc]
    have hs : E.β ≫ ψ = g ≫ E'.β := by
      dsimp [ψ]
      rw [← semidirectSec_isoOfSplitExt_hom hC ξ E hE, assoc, e.hom_inv_id_assoc,
        semidirectSec_def, assoc, hqψ₀, coprod.inl_desc]
    have hα : ψ ≫ E'.α = E.α ≫ g :=
      E.toSplitExtCat.toSplitShortExact.hom_ext_of_isProtomodular hC.isProtomodular
        (by change E.k ≫ ψ ≫ E'.α = E.k ≫ E.α ≫ g
            rw [← assoc, hk, assoc, E'.w, comp_zero, ← assoc, E.w, zero_comp])
        (by change E.β ≫ ψ ≫ E'.α = E.β ≫ E.α ≫ g
            rw [← assoc, hs, assoc, E'.sec, comp_id, ← assoc, E.sec, id_comp])
    exact ⟨ψ, hk, hα, hs⟩
  · refine (cancel_mono E'.k).mp ?_
    rw [assoc, ← hE', BFlatActionObj.ofSplitExtOverCat_ξ_k, bFlatBimap_bFlatκ_assoc]
    have hmap : coprod.map g f ≫ coprod.desc E'.β E'.k = coprod.desc E.β E.k ≫ ψ :=
      coprod.hom_ext (by simp [hs]) (by simp [hk])
    rw [hmap, ← assoc, ← BFlatActionObj.ofSplitExtOverCat_ξ_k, hE, assoc, hk, assoc]

/-- Two coterminal morphisms `f : X ⟶ Y` and `g : B ⟶ Y` commute relatively to an internal action
`ξ` if and only if there exists a morphism of split short exact sequences `(f, ψ, g)` from an
induced split extension `E` of `ξ` to `conjSplitExt Y`. -/
theorem actionCommute_iff_exists_conjSplitExt_hom [HasBinaryProducts C] (hC : IsSemiAbelian C)
    {B X Y : C} (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    (E : SplitExtOverCat B X) (hE : BFlatActionObj.ofSplitExtOverCat E = ξ)
    (f : X ⟶ Y) (g : B ⟶ Y) :
    ActionCommute ξ f g ↔
      ∃ ψ : E.A ⟶ Y ⨯ Y,
        E.k ≫ ψ = f ≫ Limits.prod.lift (𝟙 Y) 0 ∧
        ψ ≫ Limits.prod.snd = E.α ≫ g ∧
        E.β ≫ ψ = g ≫ Limits.prod.lift (𝟙 Y) (𝟙 Y) := by
  rw [actionCommute_iff_relCommute_of_splitExt hC ξ E hE, relCommute_iff]
  refine ⟨fun ⟨φ, hφk, hφs⟩ ↦ ⟨Limits.prod.lift φ (E.α ≫ g), ?_, by simp, ?_⟩,
    fun ⟨ψ, hk, _, hs⟩ ↦ ⟨ψ ≫ Limits.prod.fst, ?_, ?_⟩⟩
  · exact Limits.prod.hom_ext (by simp [hφk]) (by simp [E.w_assoc])
  · exact Limits.prod.hom_ext (by simp [hφs]) (by simp [E.sec_assoc])
  · simpa using hk =≫ Limits.prod.fst
  · simpa using hs =≫ Limits.prod.fst

/-- **Equivariance Characterization of Twisted Commutativity**: in a semi-abelian category,
`f : X ⟶ Y` and `g : B ⟶ Y` commute relatively to `ξ` if and only if they are equivariant with
respect to `ξ` and the conjugation action `conjAction Y`. -/
theorem actionCommute_iff_isActionEquivariant_conjAction [HasBinaryProducts C]
    (hC : IsSemiAbelian C) {B X Y : C} (ξ : BFlatActionObj B X)
    [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] (f : X ⟶ Y) (g : B ⟶ Y) :
    ActionCommute ξ f g ↔ IsActionEquivariant ξ (conjAction Y) f g := by
  rw [actionCommute_iff_exists_conjSplitExt_hom hC ξ (semidirectSplitExt hC ξ)
      (ofSplitExtOverCat_semidirectSplitExt hC ξ),
    isActionEquivariant_iff_exists_splitExtHom hC (semidirectSplitExt hC ξ)
      (ofSplitExtOverCat_semidirectSplitExt hC ξ) (conjSplitExt Y)
      (ofSplitExtOverCat_conjSplitExt Y)]
  rfl

/-- Restricting the conjugation action of the middle object `E.A` of any split extension
`E : SplitExtOverCat B X` along `(E.k, E.β)` recovers the induced internal action of `E`. -/
theorem isActionEquivariant_conjAction_of_splitExt [HasBinaryProducts C] {B X : C}
    (E : SplitExtOverCat B X) :
    IsActionEquivariant (BFlatActionObj.ofSplitExtOverCat E) (conjAction E.A) E.k E.β := by
  rw [isActionEquivariant_iff, conjAction_ξ, bFlatBimap_bFlatκ_assoc,
    BFlatActionObj.ofSplitExtOverCat_ξ_k]
  exact congrArg (bFlatκ B X ≫ ·) (coprod.hom_ext (by simp) (by simp))

/-- Specialization of `isActionEquivariant_conjAction_of_splitExt` to `semidirectSplitExt hC ξ`. -/
theorem isActionEquivariant_semidirect_conjAction [HasBinaryProducts C] (hC : IsSemiAbelian C)
    {B X : C} (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)] :
    IsActionEquivariant ξ (conjAction (semidirectObj ξ)) (semidirectKer ξ) (semidirectSec ξ) := by
  simpa only [ofSplitExtOverCat_semidirectSplitExt, semidirectSplitExt_A, semidirectSplitExt_k,
    semidirectSplitExt_β] using isActionEquivariant_conjAction_of_splitExt (semidirectSplitExt hC ξ)

/-- **Twisted Commutativity Characterization of Equivariance**: for any two internal actions
`ξ` and `ξ'` with induced split extensions `E` and `E'` in a semi-abelian category, `f : X ⟶ X'`
and `g : B ⟶ B'` are `(ξ, ξ')`-equivariant if and only if `f ≫ E'.k` and `g ≫ E'.β` commute
relatively to `ξ`. -/
theorem isActionEquivariant_iff_actionCommute (hC : IsSemiAbelian C)
    {B B' X X' : C} (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    (ξ' : BFlatActionObj B' X') (E' : SplitExtOverCat B' X')
    (hE' : BFlatActionObj.ofSplitExtOverCat E' = ξ') (f : X ⟶ X') (g : B ⟶ B') :
    IsActionEquivariant ξ ξ' f g ↔ ActionCommute ξ (f ≫ E'.k) (g ≫ E'.β) := by
  let _ := hC.regular
  have : Mono E'.k := E'.toSplitExtCat.mono_k
  rw [actionCommute_iff_isActionEquivariant_conjAction hC ξ (f ≫ E'.k) (g ≫ E'.β),
    isActionEquivariant_iff, isActionEquivariant_iff]
  have hbot : bFlatBimap E'.β E'.k ≫ (conjAction E'.A).ξ = ξ'.ξ ≫ E'.k := by
    rw [← hE']
    exact isActionEquivariant_conjAction_of_splitExt E'
  rw [bFlatBimap_comp, assoc, hbot, ← assoc, ← assoc ξ.ξ f E'.k, cancel_mono E'.k]

/-- Specialization of `isActionEquivariant_iff_actionCommute` to `semidirectKer ξ'` and
`semidirectSec ξ'`. -/
theorem isActionEquivariant_iff_actionCommute_semidirect (hC : IsSemiAbelian C) {B B' X X' : C}
    (ξ : BFlatActionObj B X) [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    (ξ' : BFlatActionObj B' X') [HasCoequalizer (bFlatκ B' X') (ξ'.ξ ≫ coprod.inr)]
    (f : X ⟶ X') (g : B ⟶ B') :
    IsActionEquivariant ξ ξ' f g ↔
      ActionCommute ξ (f ≫ semidirectKer ξ') (g ≫ semidirectSec ξ') :=
  isActionEquivariant_iff_actionCommute hC ξ ξ' (semidirectSplitExt hC ξ')
    (ofSplitExtOverCat_semidirectSplitExt hC ξ') f g

/-- Precomposition law for twisted commutativity: if `(x, y)` is `(ξ', ξ)`-equivariant and
`ActionCommute ξ f g`, then `ActionCommute ξ' (x ≫ f) (y ≫ g)`. -/
theorem ActionCommute.comp_of_isActionEquivariant (hC : IsSemiAbelian C)
    {B B' X X' Y : C}
    {ξ' : BFlatActionObj B' X'} [HasCoequalizer (bFlatκ B' X') (ξ'.ξ ≫ coprod.inr)]
    {ξ : BFlatActionObj B X} [HasCoequalizer (bFlatκ B X) (ξ.ξ ≫ coprod.inr)]
    {x : X' ⟶ X} {y : B' ⟶ B} {f : X ⟶ Y} {g : B ⟶ Y}
    (hxy : IsActionEquivariant ξ' ξ x y) (hfg : ActionCommute ξ f g) :
    ActionCommute ξ' (x ≫ f) (y ≫ g) := by
  have hrel := (isActionEquivariant_iff_actionCommute_semidirect hC ξ' ξ x y).mp hxy
  rw [actionCommute_iff] at hrel hfg ⊢
  exact hrel.comp_left hfg

end ActionEquivariance

section Witnesses

/-- Non-abelian witness in `GrpCat.{0}`: the conjugation action `conjAction S₃` is nontrivial
(`≠ trivAction S₃ S₃`), `𝟙 S₃` commutes with itself relatively to `conjAction S₃` (`[𝟙, 𝟙] = ⊥`),
whereas `[𝟙, 𝟙]_{trivAction} ≠ ⊥`. -/
theorem exists_nontrivial_conjAction_commutator :
    let _ := GrpCat.isSemiAbelian.{0}.hasZeroObject
    let _ := GrpCat.isSemiAbelian.{0}.regular
    ∃ (X : GrpCat.{0}) (_ : Nontrivial X),
      conjAction X ≠ trivAction X X ∧
      actionCommutator (conjAction X) (𝟙 X) (𝟙 X) = ⊥ ∧
      actionCommutator (trivAction X X) (𝟙 X) (𝟙 X) ≠ ⊥ := by
  let _ := GrpCat.isSemiAbelian.{0}.hasZeroObject
  let _ := GrpCat.isSemiAbelian.{0}.regular
  let S : GrpCat.{0} := GrpCat.of (Equiv.Perm (Fin 3))
  have hnt : Nontrivial S := ⟨1, Equiv.swap 0 1, by decide⟩
  have hcomm_conj : ActionCommute (conjAction S) (𝟙 S) (𝟙 S) := by
    rw [actionCommute_iff_relCommute_of_splitExt GrpCat.isSemiAbelian.{0}
      (conjAction S) (conjSplitExt S) (ofSplitExtOverCat_conjSplitExt S), relCommute_iff]
    exact ⟨Limits.prod.fst, Limits.prod.lift_fst _ _, Limits.prod.lift_fst _ _⟩
  have hbot_conj : actionCommutator (conjAction S) (𝟙 S) (𝟙 S) = ⊥ :=
    (actionCommute_iff_actionCommutator_eq_bot GrpCat.isSemiAbelian.{0}
      (conjAction S) (𝟙 S) (𝟙 S)).mp hcomm_conj
  have hne_triv : actionCommutator (trivAction S S) (𝟙 S) (𝟙 S) ≠ ⊥ := by
    intro hbot
    have hc := (actionCommute_iff_actionCommutator_eq_bot GrpCat.isSemiAbelian.{0}
      (trivAction S S) (𝟙 S) (𝟙 S)).mpr hbot
    rw [actionCommute_trivAction_iff GrpCat.isSemiAbelian.{0}] at hc
    exact not_huqCooperate_id_perm_fin_three hc
  have hact_ne : conjAction S ≠ trivAction S S := fun heq ↦ hne_triv (heq ▸ hbot_conj)
  exact ⟨S, hnt, hact_ne, hbot_conj, hne_triv⟩

end Witnesses

end Papers.arxiv_2311_07489
