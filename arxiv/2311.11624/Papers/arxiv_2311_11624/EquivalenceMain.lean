module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Zemlyanoy, "Fine shape of
   metrizable spaces as a left fraction localization", arXiv:2311.11624,
   https://arxiv.org/abs/2311.11624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Metrizable.MappingCylinder
public import PaperLib.Topology.Metrizable.PartialCylinder
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.ULift
public import Papers.arxiv_2311_11624.Equivalence

import PaperLib.Topology.InfiniteDimensionalManifolds.DeformationNegligible
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2311_11624.FdrEquivalence

/-!
# Equivalence of $\mathrm{fSh(M)}$ and $[FDR]\backslash\mathrm{hM}$: Main Theorems (§7)

This module completes the formalization of §7 and the Introduction main theorems of Vladislav
Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization* (`arXiv:2311.11624`,
`fSh_frac.tex:233-246, 2103-2199`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Theorem 7.5 (`ST_inverse`) & Introduction Theorem 1.4**: `functorS` and `functorT` are
   strict two-sided inverses (`functorT_comp_functorS`, `functorS_comp_functorT`), yielding a
   categorical equivalence `fdrLocalizationEquivFineShape` and a `Cat` isomorphism
   `fdrLocalizationCatIsoFineShape` after hom-universe alignment.
2. **Corollary 7.4 (`maps_fSh_homotopic`) & Introduction Theorem 1.5**: if two continuous maps
   `f, g : C(X, Y)` between metrizable spaces induce the same fine shape morphism
   (`inducedFineShape f = inducedFineShape g`), there exist a metrizable space `Z`, closed
   embeddings of `MetrizableCylinder f` and `MetrizableCylinder g` into `Z` (at least one — in
   fact both — a fine shape equivalence and an FDR-embedding), and an FDR-embedding
   `h : C(Y, Z)` (closed embedding and fine shape equivalence) such that `h.comp f` is homotopic
   to `h.comp g`.
3. **Genuine End-to-End Non-Vacuity Witnesses**: concrete metrizable domain spaces, additive
   deformation-negligible subsets, FDR-embeddings, non-trivial left fractions, and evaluations of
   Lemma 7.1 (including non-embedding `[j] ∈ [FDR]`), Theorem 7.3, Corollary 7.4, and Theorem 7.5.

## Main declarations

- `Papers.arxiv_2311_11624.functorT_comp_functorS`,
  `Papers.arxiv_2311_11624.functorS_comp_functorT_map_locFrac`,
  `Papers.arxiv_2311_11624.functorS_comp_functorT`,
  `Papers.arxiv_2311_11624.fdrLocalizationEquivFineShape`,
  `Papers.arxiv_2311_11624.fdrLocalizationCatIsoFineShape`,
  `Papers.arxiv_2311_11624.ST_inverse`: Theorem 7.5 and Introduction Theorem 1.4.
- `Papers.arxiv_2311_11624.isFdrEmbedding_metrizableCylinder_mkBase`,
  `Papers.arxiv_2311_11624.maps_fSh_homotopic`,
  `Papers.arxiv_2311_11624.exists_closedEmbedding_fdr_homotopic_of_inducedFineShape_eq`:
  Corollary 7.4 and Introduction Theorem 1.5.
- `Papers.arxiv_2311_11624.witness_unitInterval_additive_ar_fdr`,
  `Papers.arxiv_2311_11624.witness_bool_not_fineShape_id`,
  `Papers.arxiv_2311_11624.witness_non_trivial_left_fraction_ST`,
  `Papers.arxiv_2311_11624.witness_lemma71_and_theorem72_unitInterval`,
  `Papers.arxiv_2311_11624.witness_lemma71_non_embedding_fdrClass`,
  `Papers.arxiv_2311_11624.witness_corollary73_unitInterval`: genuine end-to-end non-vacuity
  witnesses.
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u

/-! ### 1. Theorem 7.5 (`ST_inverse`) and Introduction Theorem 1.4 -/

section Theorem75

private lemma metrizableCat_mkObj_eq (X : MetrizableCat.{u}) :
    MetrizableCat.mkObj X.obj = X := by
  cases X with | mk obj prop => cases obj; rfl

private lemma fdrWitness_approachingHomotopic_id_comp_retractCompl {A X : Type u}
    [TopologicalSpace A] [TopologicalSpace X] {i : C(A, X)} (w : FdrWitness i)
    (hi : Topology.IsClosedEmbedding i) :
    ApproachingHomotopic (ContinuousMap.id w.embX.compl)
      ((w.inclCompl hi).comp (w.retractCompl hi)) := by
  refine (approachingHomotopic_iff _ _).mpr ⟨ApproachingHomotopy.ofProd w.Phi
    ((isApproachingMap_comp_complProdUnivHomeomorph_symm_iff w.Phi).mp w.approaching_Phi)
    (fun m ↦ w.Phi_zero m) (fun m ↦ Subtype.ext ?_)⟩
  exact (w.retractCompl_apply_coe hi m).symm.trans
    (w.inclCompl_apply_coe hi (w.retractCompl hi m)).symm

/-- `functorS` and `functorT` are strict inverses on objects of `FineShapeCat`. -/
theorem functorS_obj_functorT_obj (X : FineShapeCat.{u}) :
    functorS.obj (functorT.obj X) = X := by
  rw [functorT_obj, functorS_obj, homotopyToFineShape_def, toFdrLocalization_obj,
    toHomotopyCat_def]
  cases X; rfl

/-- `functorT` and `functorS` are strict inverses on objects of `FdrLocalizationCat`. -/
theorem functorT_obj_functorS_obj (X : FdrLocalizationCat.{u}) :
    functorT.obj (functorS.obj X) = X := by
  rw [functorT_obj, functorS_obj, homotopyToFineShape_def, toFdrLocalization_obj,
    toHomotopyCat_def]
  cases X; rfl

private lemma homotopyToFineShape_obj_toHomotopyCat_obj (X : MetrizableCat.{u}) :
    homotopyToFineShape.obj (toHomotopyCat.obj X) = (⟨X⟩ : FineShapeCat.{u}) :=
  Functor.congr_obj toHomotopyCat_comp_homotopyToFineShape X

private lemma homotopyToFineShape_map_toHomotopyCat_map {X Y : MetrizableCat.{u}} (f : X ⟶ Y) :
    homotopyToFineShape.map (toHomotopyCat.map f) =
      eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj X) ≫
        (inducedFineShape f.hom.hom : (⟨X⟩ : FineShapeCat.{u}) ⟶ ⟨Y⟩) ≫
        eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj Y).symm :=
  Functor.congr_hom toHomotopyCat_comp_homotopyToFineShape f

private lemma functorS_map_eqToHom_sandwich {X Y : MetrizableCat.{u}}
    {g f : homotopyToFineShape.obj (toHomotopyCat.obj X) ⟶
      homotopyToFineShape.obj (toHomotopyCat.obj Y)}
    (hg : g = f) (m : (⟨X⟩ : FineShapeCat.{u}) ⟶ ⟨Y⟩)
    (hm : f = eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj X) ≫ m ≫
      eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj Y).symm)
    {A B : FineShapeCat.{u}}
    (hA : A = homotopyToFineShape.obj (toHomotopyCat.obj X))
    (hB : B = homotopyToFineShape.obj (toHomotopyCat.obj Y))
    (hAX : A = (⟨X⟩ : FineShapeCat.{u})) (hBY : B = (⟨Y⟩ : FineShapeCat.{u})) :
    eqToHom hA ≫ g ≫ eqToHom hB.symm = eqToHom hAX ≫ m ≫ eqToHom hBY.symm := by
  subst hAX; subst hBY; rw [hg, hm]
  simp

private lemma functorS_map_eq_sandwich {X Y : MetrizableCat.{u}}
    {g f : homotopyToFineShape.obj (toHomotopyCat.obj X) ⟶
      homotopyToFineShape.obj (toHomotopyCat.obj Y)}
    (hg : g = f) (m : (⟨X⟩ : FineShapeCat.{u}) ⟶ ⟨Y⟩)
    (hm : f = eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj X) ≫ m ≫
      eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj Y).symm)
    (hSX : functorS.obj (toFdrLocalization.obj (toHomotopyCat.obj X)) = (⟨X⟩ : FineShapeCat.{u}))
    (hSY : functorS.obj (toFdrLocalization.obj (toHomotopyCat.obj Y)) =
      (⟨Y⟩ : FineShapeCat.{u})) :
    (g : functorS.obj (toFdrLocalization.obj (toHomotopyCat.obj X)) ⟶
      functorS.obj (toFdrLocalization.obj (toHomotopyCat.obj Y))) =
      eqToHom hSX ≫ m ≫ eqToHom hSY.symm :=
  hg.trans hm

private lemma functorT_map_eqToHom_sandwich {X Y : MetrizableCat.{u}}
    {A B : FdrLocalizationCat.{u}}
    (hA : A = functorT.obj (⟨X⟩ : FineShapeCat.{u}))
    (hB : B = functorT.obj (⟨Y⟩ : FineShapeCat.{u}))
    (hAX : A = toFdrLocalization.obj (toHomotopyCat.obj X))
    (hBY : B = toFdrLocalization.obj (toHomotopyCat.obj Y))
    {m n : toFdrLocalization.obj (toHomotopyCat.obj X) ⟶
      toFdrLocalization.obj (toHomotopyCat.obj Y)}
    (hm : m = n) :
    eqToHom hA ≫
      (eqToHom (functorT_obj (⟨X⟩ : FineShapeCat.{u})) ≫ m ≫
        eqToHom (functorT_obj (⟨Y⟩ : FineShapeCat.{u})).symm) ≫
      eqToHom hB.symm =
    eqToHom hAX ≫ n ≫ eqToHom hBY.symm := by
  subst hAX; subst hBY; subst hm
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- **Theorem 7.5 (`ST_inverse`, part 1)**: `functorT ⋙ functorS = 𝟭 FineShapeCat`. -/
theorem functorT_comp_functorS :
    functorT.{u} ⋙ functorS.{u} = 𝟭 FineShapeCat.{u} := by
  refine CategoryTheory.Functor.ext functorS_obj_functorT_obj fun X Y f ↦ ?_
  cases X with | mk Xa => cases Y with | mk Ya =>
  obtain ⟨E_X, haddX⟩ := AmbientArEmbedding.exists_additive Xa.obj
  obtain ⟨E_Y⟩ := AmbientArEmbedding.exists Ya.obj
  obtain ⟨φ, hφ, rfl⟩ := exists_rep_with_ambient f E_X E_Y
  let wX := AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible haddX
  let f_dom : Xa ⟶ MetrizableCat.mkObj (FineShapeCylinder φ wX) :=
    MetrizableCat.ofHom (inclDomFC_emb E_X E_Y φ wX)
  let f_cod : Ya ⟶ MetrizableCat.mkObj (FineShapeCylinder φ wX) :=
    MetrizableCat.ofHom (inclCodFC_emb E_X E_Y φ wX)
  let phiHom : (⟨Xa⟩ : FineShapeCat.{u}) ⟶ ⟨Ya⟩ :=
    FineShapeHom.mk ⟨E_X, E_Y, φ, hφ⟩
  have hT := functorT_map_eq_locFrac_cat (X := (⟨Xa⟩ : FineShapeCat.{u}))
    (Y := (⟨Ya⟩ : FineShapeCat.{u})) E_X E_Y wX φ hφ
  have hS := functorS_map_locFrac (X := Xa) (Y := Ya)
    (Z := MetrizableCat.mkObj (FineShapeCylinder φ wX))
    (inclDomFC_emb E_X E_Y φ wX) (inclCodFC_emb E_X E_Y φ wX)
    (isFdrEmbedding_inclCodFC_emb E_X E_Y φ hφ wX)
  let : IsIso (homotopyToFineShape.map (toHomotopyCat.map f_cod)) :=
    fdrClass_isInvertedBy_homotopyToFineShape _
      (fdrClass_of_isFdrEmbedding (isFdrEmbedding_inclCodFC_emb E_X E_Y φ hφ wX))
  have hfc_comp : phiHom ≫ (inducedFineShape f_cod.hom.hom :
      (⟨Ya⟩ : FineShapeCat.{u}) ⟶ ⟨MetrizableCat.mkObj (FineShapeCylinder φ wX)⟩) =
      (inducedFineShape f_dom.hom.hom :
        (⟨Xa⟩ : FineShapeCat.{u}) ⟶ ⟨MetrizableCat.mkObj (FineShapeCylinder φ wX)⟩) := by
    rw [FineShapeCat.comp_eq, MetrizableCat.ofHom_hom_hom, MetrizableCat.ofHom_hom_hom]
    exact fineShapeHom_inclCodFC_emb_comp E_X E_Y φ hφ wX
  have hdom_inv : homotopyToFineShape.map (toHomotopyCat.map f_dom) ≫
      inv (homotopyToFineShape.map (toHomotopyCat.map f_cod)) =
      eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj Xa) ≫
        phiHom ≫
        eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj Ya).symm := by
    rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc,
      homotopyToFineShape_map_toHomotopyCat_map f_dom,
      homotopyToFineShape_map_toHomotopyCat_map f_cod,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Category.assoc phiHom _ _, hfc_comp]
  change functorS.map (functorT.map phiHom) =
    eqToHom (functorS_obj_functorT_obj ⟨Xa⟩) ≫ phiHom ≫
      eqToHom (functorS_obj_functorT_obj ⟨Ya⟩).symm
  rw [hT, functorS.map_comp, functorS.map_comp, eqToHom_map, eqToHom_map]
  exact functorS_map_eqToHom_sandwich hS phiHom hdom_inv
    (congrArg functorS.obj (functorT_obj (⟨Xa⟩ : FineShapeCat.{u})))
    (congrArg functorS.obj (functorT_obj (⟨Ya⟩ : FineShapeCat.{u})))
    (functorS_obj_functorT_obj ⟨Xa⟩) (functorS_obj_functorT_obj ⟨Ya⟩)

/-- Explicit action of `functorS ⋙ functorT` on any left fraction `locFrac u i hi`
(following the approaching homotopy `(m, t) ↦ Ψ_t(φ(m))` in `fSh_frac.tex:2174-2198`). -/
theorem functorS_comp_functorT_map_locFrac {X Y Z : MetrizableCat.{u}}
    (u : C(X.obj, Z.obj)) (i : C(Y.obj, Z.obj)) (hi : IsFdrEmbedding i) :
    functorT.map (functorS.map (locFrac u i hi)) =
      eqToHom (functorT_obj_functorS_obj _) ≫ locFrac u i hi ≫
        eqToHom (functorT_obj_functorS_obj _).symm := by
  obtain ⟨E_X, haddX⟩ := AmbientArEmbedding.exists_additive X.obj
  let wX := AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible haddX
  obtain ⟨w, haddY⟩ := exists_fdrWitness_additive_sub hi
  have hce : Topology.IsClosedEmbedding i := hi.isClosedEmbedding
  have hY_add : IsAdditiveDeformationNegligible (Set.range (w.embA hce).incl) := by
    rw [w.embA_incl, w.range_inclA]; exact haddY
  obtain ⟨uBar, hu_pre, hu_ext⟩ := E_X.exists_extension_map w.embX u
  let φ : C(E_X.compl, w.embX.compl) := restrictComplOfPreimage uBar hu_pre
  have hφ := isApproachingMap_restrictComplOfPreimage uBar hu_pre
  let ψ : C(E_X.compl, (w.embA hce).compl) := (w.retractCompl hce).comp φ
  have hψ : IsApproachingMap (Set.range E_X.incl) (Set.range (w.embA hce).incl) ψ :=
    (w.isApproachingMap_retractCompl hce).comp hφ
  have hSX : functorS.obj (toFdrLocalization.obj (toHomotopyCat.obj X)) =
      (⟨X⟩ : FineShapeCat.{u}) := by
    rw [functorS_obj]; exact homotopyToFineShape_obj_toHomotopyCat_obj X
  have hSY : functorS.obj (toFdrLocalization.obj (toHomotopyCat.obj Y)) =
      (⟨Y⟩ : FineShapeCat.{u}) := by
    rw [functorS_obj]; exact homotopyToFineShape_obj_toHomotopyCat_obj Y
  let u_hom : X ⟶ Z := MetrizableCat.ofHom u
  let i_hom : Y ⟶ Z := MetrizableCat.ofHom i
  let ret : (⟨Z⟩ : FineShapeCat.{u}) ⟶ ⟨Y⟩ := w.retractFineShapeHom hce
  let psiHom : (⟨X⟩ : FineShapeCat.{u}) ⟶ ⟨Y⟩ :=
    FineShapeHom.mk ⟨E_X, w.embA hce, ψ, hψ⟩
  let : IsIso (homotopyToFineShape.map (toHomotopyCat.map i_hom)) :=
    fdrClass_isInvertedBy_homotopyToFineShape _ (fdrClass_of_isFdrEmbedding hi)
  have hinv : inv (homotopyToFineShape.map (toHomotopyCat.map i_hom)) =
      eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj Z) ≫
        ret ≫
        eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj Y).symm := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [homotopyToFineShape_map_toHomotopyCat_map i_hom]
    have hcomp : (inducedFineShape i_hom.hom.hom : (⟨Y⟩ : FineShapeCat.{u}) ⟶ ⟨Z⟩) ≫ ret =
        𝟙 (⟨Y⟩ : FineShapeCat.{u}) := by
      rw [FineShapeCat.comp_eq, FineShapeCat.id_eq, MetrizableCat.ofHom_hom_hom]
      exact w.retractFineShapeHom_comp_induced hce
    simp only [Category.assoc]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Category.assoc _ ret _, hcomp]
    simp
  have hret_eq : w.retractFineShapeHom hce = FineShapeHom.mk
      ⟨w.embX, w.embA hce, w.retractCompl hce, w.isApproachingMap_retractCompl hce⟩ := by
    let incl_i := restrictComplOfPreimage ⟨Subtype.val, continuous_subtype_val⟩
      w.subtypeVal_preimage_range_inclX
    let ret' : FineShapeHom Z.obj Y.obj := FineShapeHom.mk
      ⟨w.embX, w.embA hce, w.retractCompl hce, w.isApproachingMap_retractCompl hce⟩
    have hi_ind : inducedFineShape i = FineShapeHom.mk ⟨w.embA hce, w.embX, incl_i,
        isApproachingMap_restrictComplOfPreimage ⟨Subtype.val, continuous_subtype_val⟩
          w.subtypeVal_preimage_range_inclX⟩ :=
      inducedFineShape_eq_mk_of_extends i (w.embA hce) w.embX
        ⟨Subtype.val, continuous_subtype_val⟩ (fun y ↦ w.inclA_apply_coe y)
        w.subtypeVal_preimage_range_inclX
    have hcomp_id : (w.retractCompl hce).comp incl_i = ContinuousMap.id (w.embA hce).compl := by
      ext z
      have hcoe : ((incl_i z : w.embX.compl) : w.ambient) = z.1.1 :=
        restrictComplOfPreimage_apply_coe _ _ z
      have hfix := w.Phi_fixed (incl_i z) 1 (hcoe.symm ▸ z.1.2)
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, w.retractCompl_apply_coe]
      exact (congrArg Subtype.val hfix).trans hcoe
    have hret'_comp : FineShapeHom.comp ret' (inducedFineShape i) = FineShapeHom.id Y.obj := by
      rw [hi_ind, FineShapeHom.comp_mk_same_mid]
      have hmk : FineShapeHom.mk ⟨w.embA hce, w.embA hce, (w.retractCompl hce).comp incl_i,
          (w.isApproachingMap_retractCompl hce).comp
            (isApproachingMap_restrictComplOfPreimage _ _)⟩ =
          FineShapeHom.mk ⟨w.embA hce, w.embA hce, ContinuousMap.id (w.embA hce).compl,
            isApproachingMap_id _⟩ := by
        congr 2
      exact hmk.trans (FineShapeHom.mk_id_compl (w.embA hce))
    calc w.retractFineShapeHom hce
      _ = FineShapeHom.comp (FineShapeHom.id Y.obj) (w.retractFineShapeHom hce) :=
          (FineShapeHom.id_comp _).symm
      _ = FineShapeHom.comp (FineShapeHom.comp ret' (inducedFineShape i))
            (w.retractFineShapeHom hce) := by rw [hret'_comp]
      _ = FineShapeHom.comp ret'
            (FineShapeHom.comp (inducedFineShape i) (w.retractFineShapeHom hce)) :=
          FineShapeHom.comp_assoc _ _ _
      _ = FineShapeHom.comp ret' (FineShapeHom.id Z.obj) := by
          rw [w.induced_comp_retractFineShapeHom hce]
      _ = ret' := FineShapeHom.comp_id _
  have hcomp_u : (inducedFineShape u_hom.hom.hom : (⟨X⟩ : FineShapeCat.{u}) ⟶ ⟨Z⟩) ≫ ret =
      psiHom := by
    rw [FineShapeCat.comp_eq, MetrizableCat.ofHom_hom_hom,
      inducedFineShape_eq_mk_of_extends u E_X w.embX uBar hu_ext hu_pre]
    dsimp only [ret]
    rw [hret_eq]
    exact FineShapeHom.comp_mk_same_mid hφ (w.isApproachingMap_retractCompl hce)
  have hu_inv : homotopyToFineShape.map (toHomotopyCat.map u_hom) ≫
      inv (homotopyToFineShape.map (toHomotopyCat.map i_hom)) =
      eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj X) ≫ psiHom ≫
        eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj Y).symm := by
    rw [homotopyToFineShape_map_toHomotopyCat_map u_hom, hinv]
    simp only [Category.assoc]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc _ ret _, hcomp_u]
  have hS : functorS.map (locFrac u i hi) = eqToHom hSX ≫ psiHom ≫ eqToHom hSY.symm :=
    functorS_map_eq_sandwich (functorS_map_locFrac u i hi) psiHom hu_inv hSX hSY
  rw [hS, functorT.map_comp, functorT.map_comp, eqToHom_map, eqToHom_map]
  have hT := functorT_map_eqToHom_sandwich (X := X) (Y := Y)
    (congrArg functorT.obj hSX) (congrArg functorT.obj hSY)
    (functorT_obj_functorS_obj _) (functorT_obj_functorS_obj _)
    (m := locFrac (X := X) (Y := Y)
      (Z := MetrizableCat.mkObj (FineShapeCylinder ψ wX))
      (inclDomFC_emb E_X (w.embA hce) ψ wX) (inclCodFC_emb E_X (w.embA hce) ψ wX)
      (isFdrEmbedding_inclCodFC_emb E_X (w.embA hce) ψ hψ wX))
    (n := locFrac u i hi) ?_
  · have hTeq := functorT_map_eq_locFrac_cat (X := (⟨X⟩ : FineShapeCat.{u}))
      (Y := (⟨Y⟩ : FineShapeCat.{u})) E_X (w.embA hce) wX ψ hψ
    rw [hTeq]
    exact hT
  · have hincl_eq : w.inclCompl hce = restrictComplOfPreimage
        ⟨Subtype.val, continuous_subtype_val⟩ w.subtypeVal_preimage_range_inclX := by
      ext1 z; apply Subtype.ext
      exact (w.inclCompl_apply_coe hce z).trans
        (restrictComplOfPreimage_apply_coe ⟨Subtype.val, continuous_subtype_val⟩
          w.subtypeVal_preimage_range_inclX z).symm
    have hΩ : ApproachingHomotopic φ
        ((restrictComplOfPreimage ⟨Subtype.val, continuous_subtype_val⟩
          w.subtypeVal_preimage_range_inclX).comp ψ) := by
      rw [← hincl_eq]
      have h1 := (fdrWitness_approachingHomotopic_id_comp_retractCompl w hce).compRight hφ
      simpa [φ, ψ, ContinuousMap.comp_assoc] using h1
    have hfeq := fraction_equiv_ambient E_X (w.embA hce) w.embX wX hY_add ψ hψ u i
      (fdrClass_of_isFdrEmbedding hi) uBar hu_pre hu_ext ⟨Subtype.val, continuous_subtype_val⟩
      w.subtypeVal_preimage_range_inclX (fun y ↦ w.inclA_apply_coe y) hΩ
    have hXeq := metrizableCat_mkObj_eq X
    have hYeq := metrizableCat_mkObj_eq Y
    have hZeq := metrizableCat_mkObj_eq Z
    cases hXeq; cases hYeq; cases hZeq
    rw [locFracOfClass_of_isFdrEmbedding] at hfeq
    exact hfeq.symm

private lemma toHomotopyCat_obj_as (X : MetrizableHomotopyCat.{u}) :
    toHomotopyCat.obj X.as = X := by
  rw [toHomotopyCat_def]; cases X; rfl

/-- **Theorem 7.5 (`ST_inverse`, part 2)**: `functorS ⋙ functorT = 𝟭 FdrLocalizationCat`. -/
theorem functorS_comp_functorT :
    functorS.{u} ⋙ functorT.{u} = 𝟭 FdrLocalizationCat.{u} := by
  rw [show functorS.{u} ⋙ functorT.{u} = (functorS.{u} ⋙ functorT.{u}) from rfl]
  apply MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.uniq
    (W := fdrClass.{u})
  refine CategoryTheory.Functor.ext (fun X ↦ functorT_obj_functorS_obj _) fun X Y f ↦ ?_
  let f' : toHomotopyCat.obj X.as ⟶ toHomotopyCat.obj Y.as :=
    eqToHom (toHomotopyCat_obj_as X) ≫ f ≫ eqToHom (toHomotopyCat_obj_as Y).symm
  obtain ⟨f₀, hf₀⟩ := toHomotopyCat.map_surjective f'
  have hf_eq : f = eqToHom (toHomotopyCat_obj_as X).symm ≫ toHomotopyCat.map f₀ ≫
      eqToHom (toHomotopyCat_obj_as Y) := by
    simp [f', hf₀]
  have hf_loc : toFdrLocalization.map (toHomotopyCat.map f₀) =
      locFrac f₀.hom.hom (ContinuousMap.id _) (isFdrEmbedding_id _) := by
    rw [toFdrLocalization_map, locFrac_def]
    apply MorphismProperty.LeftFraction.Localization.homMk_eq_of_leftFractionRel
    refine ⟨toHomotopyCat.obj Y.as, 𝟙 _, 𝟙 _, ?_, ?_, ?_⟩
    · dsimp [MorphismProperty.LeftFraction.ofHom]
      rw [MetrizableCat.ofHom_id, toHomotopyCat.map_id]
    · dsimp [MorphismProperty.LeftFraction.ofHom]
      rw [MetrizableCat.ofHom_hom_hom_self]
    · dsimp [MorphismProperty.LeftFraction.ofHom]
      rw [Category.comp_id]
      exact fdrClass.{u}.id_mem _
  change functorT.map (functorS.map (toFdrLocalization.map f)) =
    eqToHom (functorT_obj_functorS_obj _) ≫ toFdrLocalization.map f ≫
      eqToHom (functorT_obj_functorS_obj _).symm
  rw [hf_eq, toFdrLocalization.map_comp, toFdrLocalization.map_comp, functorS.map_comp,
    functorS.map_comp, functorT.map_comp, functorT.map_comp, hf_loc,
    functorS_comp_functorT_map_locFrac]
  simp [eqToHom_map]

/-- Explicit equivalence of categories $S : [FDR]\backslash\mathrm{hM} \simeq
\mathrm{fSh(M)} : T$ with identity unit and counit (Theorem 7.5). -/
noncomputable def fdrLocalizationEquivFineShape :
    FdrLocalizationCat.{u} ≌ FineShapeCat.{u} where
  functor := functorS.{u}
  inverse := functorT.{u}
  unitIso := eqToIso functorS_comp_functorT.symm
  counitIso := eqToIso functorT_comp_functorS
  functor_unitIso_comp X := by
    simp [eqToHom_app, eqToHom_map]

/-- Strict category isomorphism in `Cat.{u + 1, u + 1}` between `ULiftHom FdrLocalizationCat` and
`FineShapeCat` (Theorem 7.5). -/
noncomputable def fdrLocalizationCatIsoFineShape :
    Cat.of (ULiftHom.{u + 1} FdrLocalizationCat.{u}) ≅ Cat.of FineShapeCat.{u} where
  hom := (ULiftHom.down.{u + 1} ⋙ functorS.{u}).toCatHom
  inv := (functorT.{u} ⋙ ULiftHom.up.{u + 1}).toCatHom
  hom_inv_id := by
    apply Cat.ext
    rw [Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor]
    change (ULiftHom.down.{u + 1} ⋙ functorS.{u}) ⋙ (functorT.{u} ⋙ ULiftHom.up.{u + 1}) = _
    have hid : ULiftHom.down.{u + 1} ⋙ ULiftHom.up.{u + 1} =
        𝟭 (ULiftHom.{u + 1} FdrLocalizationCat.{u}) := rfl
    rw [Functor.assoc, ← Functor.assoc functorS.{u}, functorS_comp_functorT, Functor.id_comp, hid]
    rfl
  inv_hom_id := by
    apply Cat.ext
    rw [Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor]
    change (functorT.{u} ⋙ ULiftHom.up.{u + 1}) ⋙ (ULiftHom.down.{u + 1} ⋙ functorS.{u}) = _
    have hid : ULiftHom.up.{u + 1} ⋙ ULiftHom.down.{u + 1} = 𝟭 FdrLocalizationCat.{u} := rfl
    rw [Functor.assoc, ← Functor.assoc ULiftHom.up.{u + 1}, hid, Functor.id_comp]
    exact functorT_comp_functorS

/-- **Theorem 7.5 (`ST_inverse`, `fSh_frac.tex:2161-2199`) and Introduction Theorem 1.4
(`fSh_frac.tex:233-237`)**: `functorS` and `functorT` are strict two-sided inverses fixing
underlying metrizable objects, establishing the category isomorphism
`[FDR]\backslash\mathrm{hM} ≅ \mathrm{fSh(M)}`. -/
theorem ST_inverse :
    (∀ X : FdrLocalizationCat.{u}, (functorS.obj X).as = X.as) ∧
    (∀ X : FineShapeCat.{u}, (functorT.obj X).as = X.as) ∧
    (functorT.{u} ⋙ functorS.{u} = 𝟭 FineShapeCat.{u}) ∧
    (functorS.{u} ⋙ functorT.{u} = 𝟭 FdrLocalizationCat.{u}) ∧
    Nonempty (Cat.of (ULiftHom.{u + 1} FdrLocalizationCat.{u}) ≅ Cat.of FineShapeCat.{u}) :=
  ⟨functorS_obj_as, functorT_obj_as, functorT_comp_functorS, functorS_comp_functorT,
    ⟨fdrLocalizationCatIsoFineShape⟩⟩

/-- **Introduction Theorem 1.4 (`fSh_frac.tex:233-237`)**: the category of left fractions
`FdrLocalizationCat` exists (`fdrClass.HasLeftCalculusOfFractions`) and is isomorphic to
`FineShapeCat`. -/
theorem localization_iso_fineShapeCat :
    fdrClass.{u}.HasLeftCalculusOfFractions ∧
    Nonempty (FdrLocalizationCat.{u} ≌ FineShapeCat.{u}) ∧
    Nonempty (Cat.of (ULiftHom.{u + 1} FdrLocalizationCat.{u}) ≅ Cat.of FineShapeCat.{u}) :=
  ⟨instHasLeftCalculusOfFractionsFdrClass, ⟨fdrLocalizationEquivFineShape⟩,
    ⟨fdrLocalizationCatIsoFineShape⟩⟩

end Theorem75

/-! ### 2. Corollary 7.4 (`maps_fSh_homotopic`) and Introduction Theorem 1.5 -/

section Corollary74

private lemma continuous_of_closed_cover_eq {Z N : Type*} [TopologicalSpace Z]
    [TopologicalSpace N] {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : A ∪ B = Set.univ) {g : Z → N} (hgA : ContinuousOn g A) (hgB : ContinuousOn g B) :
    Continuous g := by
  rw [continuous_iff_isClosed]; intro K hK
  have heq : g ⁻¹' K = (A ∩ g ⁻¹' K) ∪ (B ∩ g ⁻¹' K) := by
    rw [← union_inter_distrib_right, hcov, univ_inter]
  exact heq ▸ (hgA.preimage_isClosed_of_isClosed hA hK).union
    (hgB.preimage_isClosed_of_isClosed hB hK)

/-- For any continuous map `f : C(X, Y)` between metrizable spaces, the base inclusion
`mkBase : Y ↪ MetrizableCylinder f` is an FDR-embedding (by Theorem 3.15 and Remark 6.6). -/
theorem isFdrEmbedding_metrizableCylinder_mkBase {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [MetrizableSpace X] [MetrizableSpace Y] (f : C(X, Y)) :
    IsFdrEmbedding (⟨MetrizableCylinder.mkBase (f := f),
      MetrizableCylinder.continuous_mkBase⟩ : C(Y, MetrizableCylinder f)) :=
  (isFdrEmbedding_iff_isClosedEmbedding_and_isFineShapeEquiv _).mpr
    ⟨MetrizableCylinder.isClosedEmbedding_mkBase, isFineShapeEquiv_metrizableCylinder_mkBase f⟩

private lemma closedGluing_cylinders_homotopyEquiv {M₁ M₂ P : Type u}
    [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace P]
    [MetrizableSpace M₁] [MetrizableSpace M₂] [MetrizableSpace P]
    (a : C(M₁, P)) (b : C(M₂, P))
    [MetrizableSpace (ClosedGluing (MetrizableCylinder.mkBase (f := a))
      (MetrizableCylinder.mkBase (f := b)))] :
    IsFineShapeEquiv (⟨ClosedGluing.inl ∘ MetrizableCylinder.mkBase (f := a),
      ClosedGluing.continuous_inl.comp MetrizableCylinder.continuous_mkBase⟩ :
        C(P, ClosedGluing (MetrizableCylinder.mkBase (f := a))
          (MetrizableCylinder.mkBase (f := b)))) := by
  classical
  let Z := ClosedGluing (MetrizableCylinder.mkBase (f := a))
    (MetrizableCylinder.mkBase (f := b))
  let ι : C(P, Z) := ⟨ClosedGluing.inl ∘ MetrizableCylinder.mkBase (f := a),
    ClosedGluing.continuous_inl.comp MetrizableCylinder.continuous_mkBase⟩
  let i₁ : P → MetrizableCylinder a := MetrizableCylinder.mkBase (f := a)
  let i₂ : P → MetrizableCylinder b := MetrizableCylinder.mkBase (f := b)
  have hi₁ : Topology.IsClosedEmbedding i₁ := MetrizableCylinder.isClosedEmbedding_mkBase
  have hi₂ : Topology.IsClosedEmbedding i₂ := MetrizableCylinder.isClosedEmbedding_mkBase
  have hinl_ce := ClosedGluing.isClosedEmbedding_inl hi₁ hi₂
  have hinr_ce := ClosedGluing.isClosedEmbedding_inr hi₁ hi₂
  let projZ : C(Z, P) := ClosedGluing.lift (MetrizableCylinder.proj a)
    (MetrizableCylinder.proj b) fun p ↦ by simp
  have hleft : projZ.comp ι = ContinuousMap.id P := by
    ext p; change projZ (ClosedGluing.inl (MetrizableCylinder.mkBase p)) = p
    rw [ClosedGluing.lift_inl]; simp
  let eInl := hinl_ce.isEmbedding.toHomeomorph
  let eInr := hinr_ce.isEmbedding.toHomeomorph
  let Hfun : unitInterval × Z → Z := fun p ↦
    if h : p.2 ∈ Set.range (ClosedGluing.inl (i₁ := i₁) (i₂ := i₂)) then
      ClosedGluing.inl (MetrizableCylinder.deformation a (eInl.symm ⟨p.2, h⟩, p.1))
    else
      ClosedGluing.inr (MetrizableCylinder.deformation b (eInr.symm ⟨p.2,
        (ClosedGluing.range_inl_union_range_inr.ge (mem_univ p.2)).resolve_left h⟩, p.1))
  have hH_inl : ∀ (t : unitInterval) (c₁ : MetrizableCylinder a),
      Hfun (t, ClosedGluing.inl c₁) =
        ClosedGluing.inl (MetrizableCylinder.deformation a (c₁, t)) := fun t c₁ ↦ by
    dsimp only [Hfun]
    split_ifs with h
    · congr 1
      exact congrArg (fun x ↦ MetrizableCylinder.deformation a (x, t))
        (eInl.symm_apply_apply c₁)
    · exact absurd (mem_range_self c₁) h
  have hH_inr : ∀ (t : unitInterval) (c₂ : MetrizableCylinder b),
      Hfun (t, ClosedGluing.inr c₂) =
        ClosedGluing.inr (MetrizableCylinder.deformation b (c₂, t)) := fun t c₂ ↦ by
    dsimp only [Hfun]
    split_ifs with h
    · obtain ⟨c₁, hc₁⟩ := h
      obtain ⟨p, rfl, rfl⟩ :=
        (ClosedGluing.inl_eq_inr_iff hi₁.injective hi₂.injective).mp hc₁
      have he1 : eInl.symm ⟨ClosedGluing.inr (i₂ p), ⟨i₁ p, hc₁⟩⟩ =
          MetrizableCylinder.mkBase p := by
        apply eInl.injective
        rw [eInl.apply_symm_apply]
        exact Subtype.ext hc₁.symm
      rw [he1, MetrizableCylinder.deformation_mkBase, MetrizableCylinder.deformation_mkBase]
      exact ClosedGluing.inl_apply_eq_inr_apply p
    · have he2 : eInr.symm ⟨ClosedGluing.inr c₂, _⟩ = c₂ := eInr.symm_apply_apply c₂
      rw [he2]
  let A_cov : Set (unitInterval × Z) :=
    (Set.univ : Set unitInterval) ×ˢ Set.range (ClosedGluing.inl (i₁ := i₁) (i₂ := i₂))
  let B_cov : Set (unitInterval × Z) :=
    (Set.univ : Set unitInterval) ×ˢ Set.range (ClosedGluing.inr (i₁ := i₁) (i₂ := i₂))
  have hA_cl : IsClosed A_cov := isClosed_univ.prod hinl_ce.isClosed_range
  have hB_cl : IsClosed B_cov := isClosed_univ.prod hinr_ce.isClosed_range
  have hcov : A_cov ∪ B_cov = Set.univ := by
    rw [← prod_union, ClosedGluing.range_inl_union_range_inr, univ_prod_univ]
  have hgA : ContinuousOn Hfun A_cov := continuousOn_iff_continuous_domRestrict.mpr <| by
    let mapA : C(↥A_cov, Z) :=
      ⟨fun q ↦ ClosedGluing.inl (MetrizableCylinder.deformation a
          (eInl.symm ⟨q.1.2, q.2.2⟩, q.1.1)),
        ClosedGluing.continuous_inl.comp ((MetrizableCylinder.deformation a).continuous.comp
          ((eInl.symm.continuous.comp
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).prodMk
            (continuous_fst.comp continuous_subtype_val)))⟩
    exact mapA.continuous.congr fun q ↦ by
      change ClosedGluing.inl (MetrizableCylinder.deformation a
        (eInl.symm ⟨q.1.2, q.2.2⟩, q.1.1)) = Hfun q.1
      dsimp only [Hfun]
      split_ifs with h
      · rfl
      · exact absurd q.2.2 h
  have hgB : ContinuousOn Hfun B_cov := continuousOn_iff_continuous_domRestrict.mpr <| by
    let mapB : C(↥B_cov, Z) :=
      ⟨fun q ↦ ClosedGluing.inr (MetrizableCylinder.deformation b
          (eInr.symm ⟨q.1.2, q.2.2⟩, q.1.1)),
        ClosedGluing.continuous_inr.comp ((MetrizableCylinder.deformation b).continuous.comp
          ((eInr.symm.continuous.comp
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).prodMk
            (continuous_fst.comp continuous_subtype_val)))⟩
    exact mapB.continuous.congr fun q ↦ by
      have hq : q.1.2 = ClosedGluing.inr (eInr.symm ⟨q.1.2, q.2.2⟩) :=
        (congrArg Subtype.val (eInr.apply_symm_apply ⟨q.1.2, q.2.2⟩)).symm
      exact ((congrArg (fun x ↦ Hfun (q.1.1, x)) hq).trans
        (hH_inr q.1.1 (eInr.symm ⟨q.1.2, q.2.2⟩))).symm
  have hH_cont : Continuous Hfun :=
    continuous_of_closed_cover_eq hA_cl hB_cl hcov hgA hgB
  let H : ContinuousMap.Homotopy (ContinuousMap.id Z) (ι.comp projZ) :=
    { toFun := Hfun
      continuous_toFun := hH_cont
      map_zero_left := fun z ↦ by
        induction z using ClosedGluing.ind with
        | h₁ c₁ => rw [hH_inl, MetrizableCylinder.deformation_zero]; rfl
        | h₂ c₂ => rw [hH_inr, MetrizableCylinder.deformation_zero]; rfl
      map_one_left := fun z ↦ by
        induction z using ClosedGluing.ind with
        | h₁ c₁ =>
          rw [hH_inl, MetrizableCylinder.deformation_one]
          change ClosedGluing.inl (MetrizableCylinder.mkBase (MetrizableCylinder.proj a c₁)) =
            ι (projZ (ClosedGluing.inl c₁))
          rw [ClosedGluing.lift_inl]; rfl
        | h₂ c₂ =>
          rw [hH_inr, MetrizableCylinder.deformation_one]
          change ClosedGluing.inr (MetrizableCylinder.mkBase (MetrizableCylinder.proj b c₂)) =
            ι (projZ (ClosedGluing.inr c₂))
          rw [ClosedGluing.lift_inr, ← ClosedGluing.inl_apply_eq_inr_apply]
          rfl }
  exact IsFineShapeEquiv.of_homotopyEquiv
    { toFun := ι
      invFun := projZ
      left_inv := by rw [hleft]
      right_inv := ⟨H.symm⟩ }

private lemma functorS_map_mcFrac {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] (f : C(X, Y)) :
    let mkTop_f : C(X, MetrizableCylinder f) :=
      ⟨MetrizableCylinder.mkTop, MetrizableCylinder.continuous_mkTop⟩
    let mkBase_f : C(Y, MetrizableCylinder f) :=
      ⟨MetrizableCylinder.mkBase, MetrizableCylinder.continuous_mkBase⟩
    let frac_f := locFrac (X := MetrizableCat.mkObj X) (Y := MetrizableCat.mkObj Y)
      (Z := MetrizableCat.mkObj (MetrizableCylinder f))
      mkTop_f mkBase_f (isFdrEmbedding_metrizableCylinder_mkBase f)
    ∃ (hX : functorS.obj (toFdrLocalization.obj (toHomotopyCat.obj (MetrizableCat.mkObj X))) =
        (⟨MetrizableCat.mkObj X⟩ : FineShapeCat.{u}))
      (hY : functorS.obj (toFdrLocalization.obj (toHomotopyCat.obj (MetrizableCat.mkObj Y))) =
        (⟨MetrizableCat.mkObj Y⟩ : FineShapeCat.{u})),
      functorS.map frac_f =
        eqToHom hX ≫ (inducedFineShape f : (⟨MetrizableCat.mkObj X⟩ : FineShapeCat.{u}) ⟶
          ⟨MetrizableCat.mkObj Y⟩) ≫ eqToHom hY.symm := by
  intro mkTop_f mkBase_f frac_f
  let Xm := MetrizableCat.mkObj X
  let Ym := MetrizableCat.mkObj Y
  let MCm := MetrizableCat.mkObj (MetrizableCylinder f)
  have hX : functorS.obj (toFdrLocalization.obj (toHomotopyCat.obj Xm)) =
      (⟨Xm⟩ : FineShapeCat.{u}) := by
    rw [functorS_obj]; exact homotopyToFineShape_obj_toHomotopyCat_obj Xm
  have hY : functorS.obj (toFdrLocalization.obj (toHomotopyCat.obj Ym)) =
      (⟨Ym⟩ : FineShapeCat.{u}) := by
    rw [functorS_obj]; exact homotopyToFineShape_obj_toHomotopyCat_obj Ym
  refine ⟨hX, hY, ?_⟩
  let u_hom : Xm ⟶ MCm := MetrizableCat.ofHom mkTop_f
  let i_hom : Ym ⟶ MCm := MetrizableCat.ofHom mkBase_f
  let : IsIso (homotopyToFineShape.map (toHomotopyCat.map i_hom)) :=
    fdrClass_isInvertedBy_homotopyToFineShape _
      (fdrClass_of_isFdrEmbedding (isFdrEmbedding_metrizableCylinder_mkBase f))
  have hm_eq : homotopyToFineShape.map (toHomotopyCat.map u_hom) ≫
      inv (homotopyToFineShape.map (toHomotopyCat.map i_hom)) =
      eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj Xm) ≫
        (inducedFineShape f : (⟨Xm⟩ : FineShapeCat.{u}) ⟶ ⟨Ym⟩) ≫
        eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj Ym).symm := by
    rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc,
      homotopyToFineShape_map_toHomotopyCat_map u_hom,
      homotopyToFineShape_map_toHomotopyCat_map i_hom,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    dsimp only [u_hom, i_hom]
    rw [MetrizableCat.ofHom_hom_hom, MetrizableCat.ofHom_hom_hom]
    congr 1
    rw [← Category.assoc _ _ (eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj MCm).symm)]
    congr 1
    rw [FineShapeCat.comp_eq]
    exact (fineShapeHom_metrizableCylinder_mkBase_comp f).symm
  dsimp only [u_hom, i_hom] at hm_eq
  exact functorS_map_eq_sandwich
    (functorS_map_locFrac (X := Xm) (Y := Ym) (Z := MCm) mkTop_f mkBase_f _)
    (inducedFineShape f : (⟨Xm⟩ : FineShapeCat.{u}) ⟶ ⟨Ym⟩) hm_eq hX hY

/-- **Corollary 7.4 (`maps_fSh_homotopic`, `fSh_frac.tex:2105-2157`)**:
if two continuous maps `f, g : C(X, Y)` between metrizable spaces induce the same fine shape
morphism (`inducedFineShape f = inducedFineShape g`), there exist a metrizable space `Z`, a closed
embedding `h : C(Y, Z)` which is an FDR-embedding (and fine shape equivalence) such that
`h.comp f` is homotopic to `h.comp g`, together with closed embeddings `e₁ : MC(f) ↪ Z` and
`e₂ : MC(g) ↪ Z` that are both fine shape equivalences (and FDR-embeddings) compatible with `h`
and the top-face inclusions. -/
theorem maps_fSh_homotopic {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] {f g : C(X, Y)}
    (hfg : inducedFineShape f = inducedFineShape g) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MetrizableSpace Z) (h : C(Y, Z))
      (e₁ : C(MetrizableCylinder f, Z)) (e₂ : C(MetrizableCylinder g, Z)),
      Topology.IsClosedEmbedding h ∧ IsFineShapeEquiv h ∧ IsFdrEmbedding h ∧
      ContinuousMap.Homotopic (h.comp f) (h.comp g) ∧
      Topology.IsClosedEmbedding e₁ ∧ Topology.IsClosedEmbedding e₂ ∧
      IsFineShapeEquiv e₁ ∧ IsFineShapeEquiv e₂ ∧
      ContinuousMap.Homotopic
        (e₁.comp ⟨MetrizableCylinder.mkBase, MetrizableCylinder.continuous_mkBase⟩) h ∧
      ContinuousMap.Homotopic
        (e₂.comp ⟨MetrizableCylinder.mkBase, MetrizableCylinder.continuous_mkBase⟩) h ∧
      ContinuousMap.Homotopic
        (e₁.comp ⟨MetrizableCylinder.mkTop, MetrizableCylinder.continuous_mkTop⟩)
        (e₂.comp ⟨MetrizableCylinder.mkTop, MetrizableCylinder.continuous_mkTop⟩) := by
  let mkTop_f : C(X, MetrizableCylinder f) :=
    ⟨MetrizableCylinder.mkTop, MetrizableCylinder.continuous_mkTop⟩
  let mkBase_f : C(Y, MetrizableCylinder f) :=
    ⟨MetrizableCylinder.mkBase, MetrizableCylinder.continuous_mkBase⟩
  let mkTop_g : C(X, MetrizableCylinder g) :=
    ⟨MetrizableCylinder.mkTop, MetrizableCylinder.continuous_mkTop⟩
  let mkBase_g : C(Y, MetrizableCylinder g) :=
    ⟨MetrizableCylinder.mkBase, MetrizableCylinder.continuous_mkBase⟩
  let frac_f := locFrac (X := MetrizableCat.mkObj X) (Y := MetrizableCat.mkObj Y)
    (Z := MetrizableCat.mkObj (MetrizableCylinder f))
    mkTop_f mkBase_f (isFdrEmbedding_metrizableCylinder_mkBase f)
  let frac_g := locFrac (X := MetrizableCat.mkObj X) (Y := MetrizableCat.mkObj Y)
    (Z := MetrizableCat.mkObj (MetrizableCylinder g))
    mkTop_g mkBase_g (isFdrEmbedding_metrizableCylinder_mkBase g)
  obtain ⟨hXf, hYf, hSf⟩ := functorS_map_mcFrac f
  obtain ⟨hXg, hYg, hSg⟩ := functorS_map_mcFrac g
  have hS_eq : functorS.map frac_f = functorS.map frac_g := by
    rw [hSf, hSg, hfg]
  have hTS_eq := congrArg functorT.map hS_eq
  rw [functorS_comp_functorT_map_locFrac, functorS_comp_functorT_map_locFrac] at hTS_eq
  have hfrac_eq : frac_f = frac_g :=
    (cancel_mono (eqToHom (functorT_obj_functorS_obj _).symm)).mp
      ((cancel_epi (eqToHom (functorT_obj_functorS_obj _))).mp hTS_eq)
  dsimp only [frac_f, frac_g] at hfrac_eq
  rw [locFrac_def, locFrac_def,
    MorphismProperty.LeftFraction.Localization.homMk_eq_iff_leftFractionRel] at hfrac_eq
  rcases hfrac_eq with ⟨P₀, t₁, t₂, hs_eq, hf_eq, hf_fdr⟩
  obtain ⟨Pa, hPa⟩ : ∃ Pa : MetrizableCat.{u}, toHomotopyCat.obj Pa = P₀ :=
    ⟨P₀.as, toHomotopyCat_obj_as P₀⟩
  subst hPa
  obtain ⟨a_hom, ha_hom⟩ := toHomotopyCat.map_surjective t₁
  obtain ⟨b_hom, hb_hom⟩ := toHomotopyCat.map_surjective t₂
  let P := Pa.obj
  let a : C(MetrizableCylinder f, P) := a_hom.hom.hom
  let b : C(MetrizableCylinder g, P) := b_hom.hom.hom
  have ha_eq : toHomotopyCat.map (MetrizableCat.ofHom a) = t₁ := by
    rw [MetrizableCat.ofHom_hom_hom_self]; exact ha_hom
  have hb_eq : toHomotopyCat.map (MetrizableCat.ofHom b) = t₂ := by
    rw [MetrizableCat.ofHom_hom_hom_self]; exact hb_hom
  have hab_base : ContinuousMap.Homotopic (a.comp mkBase_f) (b.comp mkBase_g) := by
    dsimp at hs_eq
    rw [← ha_eq, ← hb_eq, ← toHomotopyCat.map_comp, ← toHomotopyCat.map_comp,
      toHomotopyCat_map_eq_iff] at hs_eq
    simpa [MetrizableCat.comp_hom_hom] using hs_eq
  have hab_top : ContinuousMap.Homotopic (a.comp mkTop_f) (b.comp mkTop_g) := by
    dsimp at hf_eq
    rw [← ha_eq, ← hb_eq, ← toHomotopyCat.map_comp, ← toHomotopyCat.map_comp,
      toHomotopyCat_map_eq_iff] at hf_eq
    simpa [MetrizableCat.comp_hom_hom] using hf_eq
  have hfdr_ab : fdrClass (toHomotopyCat.map
      (MetrizableCat.ofHom (X := MetrizableCat.mkObj Y) (Y := Pa) (a.comp mkBase_f))) := by
    dsimp at hf_fdr
    rw [← ha_eq, ← toHomotopyCat.map_comp, ← MetrizableCat.ofHom_comp] at hf_fdr
    exact hf_fdr
  obtain ⟨i', hi'_fdr, hi'_hom⟩ := (fdrClass_toHomotopyCat_map_iff _).mp hfdr_ab
  rw [MetrizableCat.ofHom_hom_hom] at hi'_hom
  let Z := ClosedGluing (MetrizableCylinder.mkBase (f := a))
    (MetrizableCylinder.mkBase (f := b))
  have hi₁ : Topology.IsClosedEmbedding (MetrizableCylinder.mkBase (f := a)) :=
    MetrizableCylinder.isClosedEmbedding_mkBase
  have hi₂ : Topology.IsClosedEmbedding (MetrizableCylinder.mkBase (f := b)) :=
    MetrizableCylinder.isClosedEmbedding_mkBase
  let : MetrizableSpace Z := ClosedGluing.metrizableSpace hi₁ hi₂
  have hinl_ce := ClosedGluing.isClosedEmbedding_inl hi₁ hi₂
  have hinr_ce := ClosedGluing.isClosedEmbedding_inr hi₁ hi₂
  let inlC : C(MetrizableCylinder a, Z) := ⟨ClosedGluing.inl, ClosedGluing.continuous_inl⟩
  let inrC : C(MetrizableCylinder b, Z) := ⟨ClosedGluing.inr, ClosedGluing.continuous_inr⟩
  let ι : C(P, Z) := ⟨ClosedGluing.inl ∘ MetrizableCylinder.mkBase (f := a),
    ClosedGluing.continuous_inl.comp MetrizableCylinder.continuous_mkBase⟩
  have hι_ce : Topology.IsClosedEmbedding ι := hinl_ce.comp hi₁
  have hι_fsh : IsFineShapeEquiv ι := closedGluing_cylinders_homotopyEquiv a b
  have hι_fdr : IsFdrEmbedding ι :=
    (isFdrEmbedding_iff_isClosedEmbedding_and_isFineShapeEquiv ι).mpr ⟨hι_ce, hι_fsh⟩
  let h : C(Y, Z) := ι.comp i'
  have hh_ce : Topology.IsClosedEmbedding h := hι_ce.comp hi'_fdr.isClosedEmbedding
  have hh_fsh : IsFineShapeEquiv h := hi'_fdr.isFineShapeEquiv.comp hι_fsh
  have hh_fdr : IsFdrEmbedding h := hi'_fdr.comp hι_fdr
  let mkTop_a : C(MetrizableCylinder f, MetrizableCylinder a) :=
    ⟨MetrizableCylinder.mkTop, MetrizableCylinder.continuous_mkTop⟩
  let mkBase_a : C(P, MetrizableCylinder a) :=
    ⟨MetrizableCylinder.mkBase, MetrizableCylinder.continuous_mkBase⟩
  let mkTop_b : C(MetrizableCylinder g, MetrizableCylinder b) :=
    ⟨MetrizableCylinder.mkTop, MetrizableCylinder.continuous_mkTop⟩
  let mkBase_b : C(P, MetrizableCylinder b) :=
    ⟨MetrizableCylinder.mkBase, MetrizableCylinder.continuous_mkBase⟩
  let e₁ : C(MetrizableCylinder f, Z) := inlC.comp mkTop_a
  let e₂ : C(MetrizableCylinder g, Z) := inrC.comp mkTop_b
  have he₁_ce : Topology.IsClosedEmbedding e₁ :=
    hinl_ce.comp MetrizableCylinder.isClosedEmbedding_mkTop
  have he₂_ce : Topology.IsClosedEmbedding e₂ :=
    hinr_ce.comp MetrizableCylinder.isClosedEmbedding_mkTop
  have hι_inr_eq : inrC.comp mkBase_b = ι := by
    ext p; exact (ClosedGluing.inl_apply_eq_inr_apply p).symm
  have he₁_hom : ContinuousMap.Homotopic e₁ (ι.comp a) :=
    (ContinuousMap.Homotopic.refl inlC).comp (MetrizableCylinder.mkTop_homotopic_mkBase_comp a)
  have he₂_hom : ContinuousMap.Homotopic e₂ (ι.comp b) := by
    have h1 := (ContinuousMap.Homotopic.refl inrC).comp
      (MetrizableCylinder.mkTop_homotopic_mkBase_comp b)
    rwa [← ContinuousMap.comp_assoc, hι_inr_eq] at h1
  have ha_fsh : IsFineShapeEquiv a := by
    have hab_fsh : IsFineShapeEquiv (a.comp mkBase_f) :=
      hi'_fdr.isFineShapeEquiv.of_homotopic hi'_hom
    exact (isFineShapeEquiv_metrizableCylinder_mkBase f).of_comp_left hab_fsh
  have hb_fsh : IsFineShapeEquiv b := by
    have hbb_fsh : IsFineShapeEquiv (b.comp mkBase_g) :=
      (hi'_fdr.isFineShapeEquiv.of_homotopic hi'_hom).of_homotopic hab_base
    exact (isFineShapeEquiv_metrizableCylinder_mkBase g).of_comp_left hbb_fsh
  have he₁_fsh : IsFineShapeEquiv e₁ := (ha_fsh.comp hι_fsh).of_homotopic he₁_hom.symm
  have he₂_fsh : IsFineShapeEquiv e₂ := (hb_fsh.comp hι_fsh).of_homotopic he₂_hom.symm
  have hιa_base : ContinuousMap.Homotopic (ι.comp (a.comp mkBase_f)) h :=
    (ContinuousMap.Homotopic.refl ι).comp hi'_hom.symm
  have hιb_base : ContinuousMap.Homotopic (ι.comp (b.comp mkBase_g)) h :=
    ((ContinuousMap.Homotopic.refl ι).comp hab_base.symm).trans hιa_base
  have he₁_base : ContinuousMap.Homotopic (e₁.comp mkBase_f) h :=
    ((he₁_hom.comp (ContinuousMap.Homotopic.refl mkBase_f)).trans
      (by rw [ContinuousMap.comp_assoc]; exact hιa_base))
  have he₂_base : ContinuousMap.Homotopic (e₂.comp mkBase_g) h :=
    ((he₂_hom.comp (ContinuousMap.Homotopic.refl mkBase_g)).trans
      (by rw [ContinuousMap.comp_assoc]; exact hιb_base))
  have he₁_top : ContinuousMap.Homotopic (e₁.comp mkTop_f) (e₂.comp mkTop_g) := by
    have h1 := he₁_hom.comp (ContinuousMap.Homotopic.refl mkTop_f)
    have h2 := he₂_hom.comp (ContinuousMap.Homotopic.refl mkTop_g)
    have hmid := (ContinuousMap.Homotopic.refl ι).comp hab_top
    rw [ContinuousMap.comp_assoc] at h1 h2
    exact (h1.trans hmid).trans h2.symm
  have hhf_hg : ContinuousMap.Homotopic (h.comp f) (h.comp g) := by
    have h1 : ContinuousMap.Homotopic (h.comp f) (ι.comp (a.comp (mkBase_f.comp f))) :=
      (hιa_base.symm.comp (ContinuousMap.Homotopic.refl f))
    have h2 : ContinuousMap.Homotopic (ι.comp (a.comp (mkBase_f.comp f)))
        (ι.comp (a.comp mkTop_f)) :=
      (ContinuousMap.Homotopic.refl (ι.comp a)).comp
        (MetrizableCylinder.mkTop_homotopic_mkBase_comp f).symm
    have h3 : ContinuousMap.Homotopic (ι.comp (a.comp mkTop_f))
        (ι.comp (b.comp mkTop_g)) :=
      (ContinuousMap.Homotopic.refl ι).comp hab_top
    have h4 : ContinuousMap.Homotopic (ι.comp (b.comp mkTop_g))
        (ι.comp (b.comp (mkBase_g.comp g))) :=
      (ContinuousMap.Homotopic.refl (ι.comp b)).comp
        (MetrizableCylinder.mkTop_homotopic_mkBase_comp g)
    have h5 : ContinuousMap.Homotopic (ι.comp (b.comp (mkBase_g.comp g))) (h.comp g) :=
      hιb_base.comp (ContinuousMap.Homotopic.refl g)
    exact (((h1.trans h2).trans h3).trans h4).trans h5
  exact ⟨Z, inferInstance, inferInstance, h, e₁, e₂, hh_ce, hh_fsh, hh_fdr, hhf_hg,
    he₁_ce, he₂_ce, he₁_fsh, he₂_fsh, he₁_base, he₂_base, he₁_top⟩

/-- **Introduction Theorem 1.5 (`fSh_frac.tex:241-246`)**: if `f, g : C(X, Y)` induce the same
fine shape morphism, there exist a metrizable space `Z` and a closed embedding `h : C(Y, Z)` which
is a fine shape equivalence (and FDR-embedding) such that `h.comp f` is homotopic to
`h.comp g`. -/
theorem exists_closedEmbedding_fdr_homotopic_of_inducedFineShape_eq {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    {f g : C(X, Y)} (hfg : inducedFineShape f = inducedFineShape g) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MetrizableSpace Z) (h : C(Y, Z)),
      Topology.IsClosedEmbedding h ∧ IsFineShapeEquiv h ∧ IsFdrEmbedding h ∧
      ContinuousMap.Homotopic (h.comp f) (h.comp g) := by
  obtain ⟨Z, _, _, h, _, _, hh_ce, hh_fsh, hh_fdr, hhf_hg, -⟩ := maps_fSh_homotopic hfg
  exact ⟨Z, inferInstance, inferInstance, h, hh_ce, hh_fsh, hh_fdr, hhf_hg⟩

end Corollary74

/-! ### 3. Genuine End-to-End Non-Vacuity Witnesses -/

section NonVacuity

private lemma isFdrEmbedding_const_zero_unitInterval :
    IsFdrEmbedding (ContinuousMap.const PUnit (0 : unitInterval)) := by
  let f : C(PUnit, unitInterval) := ContinuousMap.const PUnit (0 : unitInterval)
  have hf_ce : Topology.IsClosedEmbedding f :=
    f.continuous.isClosedEmbedding (fun _ _ _ ↦ Subsingleton.elim _ _)
  have hf_fsh : IsFineShapeEquiv f :=
    IsFineShapeEquiv.of_homotopyEquiv
      { toFun := f
        invFun := ContinuousMap.const unitInterval PUnit.unit
        left_inv := ContinuousMap.Homotopic.refl _
        right_inv := ⟨⟨⟨fun p ↦ ⟨(p.1 : ℝ) * (p.2 : ℝ),
            mul_nonneg p.1.2.1 p.2.2.1,
            (mul_le_of_le_one_left p.2.2.1 p.1.2.2).trans p.2.2.2⟩,
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩,
          fun x ↦ Subtype.ext (by simp [f]), fun x ↦ Subtype.ext (by simp)⟩⟩ }
  exact (isFdrEmbedding_iff_isClosedEmbedding_and_isFineShapeEquiv f).mpr ⟨hf_ce, hf_fsh⟩

/-- Concrete positive witness for the standing domain hypotheses: `unitInterval` is a nontrivial
absolute retract with additively deformation-negligible `{0}`, `inclProdZero unitInterval` is a
non-surjective FDR-embedding into `unitInterval × unitInterval`, and `const 0 : PUnit → [0, 1]`
is a non-surjective FDR-embedding. -/
theorem witness_unitInterval_additive_ar_fdr :
    Nontrivial unitInterval ∧
    IsAbsoluteRetractForMetrizable unitInterval ∧
    IsAdditiveDeformationNegligible ({(0 : unitInterval)} : Set unitInterval) ∧
    Nonempty (AdditiveNegligibleWitness ({(0 : unitInterval)} : Set unitInterval)) ∧
    IsFdrEmbedding (inclProdZero unitInterval) ∧
    ¬ Function.Surjective (inclProdZero unitInterval) ∧
    IsFdrEmbedding (ContinuousMap.const PUnit (0 : unitInterval)) ∧
    ¬ Function.Surjective (ContinuousMap.const PUnit (0 : unitInterval)) := by
  refine ⟨inferInstance, isAbsoluteRetractForMetrizable_unitInterval,
    isAdditiveDeformationNegligible_singleton_zero_unitInterval,
    ⟨AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible
      isAdditiveDeformationNegligible_singleton_zero_unitInterval⟩,
    isFdrEmbedding_prod_zero unitInterval, ?_, isFdrEmbedding_const_zero_unitInterval, ?_⟩
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj ((0 : unitInterval), (1 : unitInterval))
    have h01 := congrArg Prod.snd hx
    simp only [inclProdZero_apply] at h01
    exact zero_ne_one h01
  · intro hsurj
    obtain ⟨_, hx⟩ := hsurj (1 : unitInterval)
    exact zero_ne_one hx

/-- Concrete non-triviality of `FineShapeCat.{0}`: the involution `Bool.not` on `Bool` does not
induce the identity morphism `inducedFineShape (ContinuousMap.id Bool)`. -/
theorem witness_bool_not_fineShape_id :
    inducedFineShape (⟨Bool.not, continuous_of_discreteTopology⟩ : C(Bool, Bool)) ≠
      inducedFineShape (ContinuousMap.id Bool) := by
  let notBool : C(Bool, Bool) := ⟨Bool.not, continuous_of_discreteTopology⟩
  let eB : C(Bool, unitInterval × unitInterval) :=
    ⟨fun b ↦ (if b then 1 else 0, 0), continuous_of_discreteTopology⟩
  have heB_inj : Function.Injective eB := by
    intro a b h
    have h1 := congrArg (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ)) h
    cases a <;> cases b <;> first | rfl | (norm_num [eB] at h1)
  have heB_ce : Topology.IsClosedEmbedding eB := eB.continuous.isClosedEmbedding heB_inj
  have hrng_eB : Set.range eB =
      ({(0 : unitInterval), 1} : Set unitInterval) ×ˢ
        ({(0 : unitInterval)} : Set unitInterval) := by
    ext ⟨x, y⟩
    simp only [Set.mem_range, Bool.exists_bool, Set.mem_prod, Set.mem_insert_iff,
      Set.mem_singleton_iff, eB, ContinuousMap.coe_mk]
    constructor
    · rintro (h | h) <;> cases h
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr rfl, rfl⟩
    · rintro ⟨rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hneg_eB : IsDeformationNegligible (Set.range eB) := by
    rw [hrng_eB]
    have hcl01 : IsClosed ({(0 : unitInterval), 1} : Set unitInterval) :=
      (Set.finite_singleton (1 : unitInterval) |>.insert 0).isClosed
    exact IsDeformationNegligible.isClosed_prod hcl01
      isAdditiveDeformationNegligible_singleton_zero_unitInterval.isDeformationNegligible
  let E_B : AmbientArEmbedding Bool :=
    { ambient := unitInterval × unitInterval
      isAr := isAbsoluteRetractForMetrizable_unitInterval.prod
        isAbsoluteRetractForMetrizable_unitInterval
      incl := eB
      isClosedEmbedding_incl := heB_ce
      negligible := hneg_eB }
  let notBar : C(unitInterval × unitInterval, unitInterval × unitInterval) :=
    ⟨fun p ↦ (⟨1 - (p.1 : ℝ), sub_nonneg.mpr p.1.2.2, sub_le_self 1 p.1.2.1⟩, p.2),
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
        continuous_snd⟩
  have hcoe0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have hcoe1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  have hnot_pre : notBar ⁻¹' Set.range E_B.incl = Set.range E_B.incl := by
    change notBar ⁻¹' Set.range eB = Set.range eB
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, hrng_eB, Set.mem_prod, Set.mem_insert_iff,
      Set.mem_singleton_iff, notBar, ContinuousMap.coe_mk, Subtype.ext_iff, hcoe0, hcoe1]
    constructor
    · rintro ⟨h1 | h1, hy⟩
      · exact ⟨Or.inr (by linarith), hy⟩
      · exact ⟨Or.inl (by linarith), hy⟩
    · rintro ⟨h1 | h1, hy⟩
      · exact ⟨Or.inr (by linarith), hy⟩
      · exact ⟨Or.inl (by linarith), hy⟩
  have hnot_ext : ∀ b : Bool, notBar (E_B.incl b) = E_B.incl (notBool b) := by
    intro b
    cases b <;> apply Prod.ext <;> apply Subtype.ext <;> norm_num [notBar, E_B, eB, notBool]
  have hid_pre : ContinuousMap.id E_B.ambient ⁻¹' Set.range E_B.incl = Set.range E_B.incl := rfl
  intro heq
  rw [inducedFineShape_eq_mk_of_extends notBool E_B E_B notBar hnot_ext hnot_pre,
    inducedFineShape_eq_mk_of_extends (ContinuousMap.id Bool) E_B E_B
      (ContinuousMap.id _) (fun _ ↦ rfl) hid_pre,
    FineShapeHom.mk_eq_mk_iff, sameFineShapeClass_same_ambient_iff] at heq
  obtain ⟨H⟩ := (approachingHomotopic_iff _ _).mp heq
  let p : ℕ → E_B.compl := fun k ↦
    ⟨(⟨1 / ((k : ℝ) + 5), by positivity,
        div_le_one_of_le₀ (by linarith) (by positivity)⟩, 0),
      fun hk ↦ by
        change (⟨1 / ((k : ℝ) + 5), _⟩, (0 : unitInterval)) ∈ Set.range eB at hk
        rw [hrng_eB, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
        rcases hk with ⟨hx | hx, -⟩
        · have hxv : (1 / ((k : ℝ) + 5) : ℝ) = 0 := by
            simpa [hcoe0] using congrArg (fun q : unitInterval ↦ (q : ℝ)) hx
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 5) := by positivity
          linarith
        · have hxv : (1 / ((k : ℝ) + 5) : ℝ) = 1 := by
            simpa [hcoe1] using congrArg (fun q : unitInterval ↦ (q : ℝ)) hx
          have hk5 : (5 : ℝ) ≤ (k : ℝ) + 5 := by linarith
          have hlt : 1 / ((k : ℝ) + 5) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          linarith⟩
  have ht_ex : ∀ k : ℕ, ∃ t : unitInterval,
      ((H.toProd (p k, t) : unitInterval × unitInterval).1 : ℝ) = 1 / 2 := fun k ↦ by
    let gk : ℝ → ℝ := fun s ↦
      ((H.toProd (p k, Set.projIcc 0 1 zero_le_one s) : unitInterval × unitInterval).1 : ℝ)
    have hgk_cont : ContinuousOn gk (Set.Icc 0 1) :=
      (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
        (H.toProd.continuous.comp (continuous_const.prodMk continuous_projIcc))))).continuousOn
    have hk5 : (5 : ℝ) ≤ (k : ℝ) + 5 := by linarith
    have hgk0 : gk 0 = 1 - 1 / ((k : ℝ) + 5) := by
      have hp0 : Set.projIcc 0 1 zero_le_one 0 = (0 : unitInterval) :=
        Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
      dsimp only [gk]
      rw [hp0, H.toProd_zero, restrictComplOfPreimage_apply_coe]
      rfl
    have hgk1 : gk 1 = 1 / ((k : ℝ) + 5) := by
      have hp1 : Set.projIcc 0 1 zero_le_one 1 = (1 : unitInterval) :=
        Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
      dsimp only [gk]
      rw [hp1, H.toProd_one, restrictComplOfPreimage_apply_coe]
      rfl
    have h12_mem : (1 / 2 : ℝ) ∈ Set.Icc (gk 1) (gk 0) := by
      rw [hgk0, hgk1]
      have hle : 1 / ((k : ℝ) + 5) ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num) hk5
      constructor <;> linarith
    obtain ⟨s, hs_icc, hs_eq⟩ := intermediate_value_Icc' zero_le_one hgk_cont h12_mem
    refine ⟨⟨s, hs_icc.1, hs_icc.2⟩, ?_⟩
    have hps : Set.projIcc 0 1 zero_le_one s = (⟨s, hs_icc.1, hs_icc.2⟩ : unitInterval) :=
      Set.projIcc_of_mem zero_le_one hs_icc
    dsimp only [gk] at hs_eq; rwa [hps] at hs_eq
  choose t ht using ht_ex
  have hp_tend : Tendsto (fun k ↦ (p k : unitInterval × unitInterval)) atTop (𝓝 ((0, 0))) := by
    rw [Prod.tendsto_iff]
    refine ⟨tendsto_subtype_rng.mpr ?_, tendsto_const_nhds⟩
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((k + 4 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 4)
    refine h1.congr fun k ↦ ?_
    change (1 : ℝ) / (((k + 4 : ℕ) : ℝ) + 1) = 1 / ((k : ℝ) + 5)
    push_cast; ring
  have h00_mem : ((0 : unitInterval), (0 : unitInterval)) ∈ Set.range E_B.incl := ⟨false, rfl⟩
  obtain ⟨y, hy_mem, ns, _, hlim⟩ := H.exists_subseq_tendsto_toProd t h00_mem hp_tend
  have hlim_fst : Tendsto
      (fun k ↦ ((H.toProd (p (ns k), t (ns k)) : unitInterval × unitInterval).1 : ℝ))
      atTop (𝓝 (y.1 : ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hlim
  have hconst : (fun k ↦ ((H.toProd (p (ns k), t (ns k)) : unitInterval × unitInterval).1 : ℝ)) =
      fun _ ↦ (1 / 2 : ℝ) := funext fun k ↦ ht (ns k)
  rw [hconst] at hlim_fst
  have hy_half : (y.1 : ℝ) = 1 / 2 := (tendsto_const_nhds_iff.mp hlim_fst).symm
  change y ∈ Set.range eB at hy_mem
  rw [hrng_eB, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
  rcases hy_mem.1 with h0 | h1
  · rw [h0] at hy_half; norm_num [hcoe0] at hy_half
  · rw [h1] at hy_half; norm_num [hcoe1] at hy_half

/-- Concrete non-trivial left fraction on `Bool × unitInterval` with disjoint
numerator/denominator images, evaluated explicitly under `functorS` and `functorT` (`Theorem 7.5`
non-vacuity): both `α` and `functorS.map α` are non-identity morphisms, and
`functorT.map (functorS.map α)` recovers `α`. -/
theorem witness_non_trivial_left_fraction_ST :
    let notBool : C(Bool, Bool) := ⟨Bool.not, continuous_of_discreteTopology⟩
    let iB : C(Bool, Bool × unitInterval) := inclProdZero Bool
    let uB : C(Bool, Bool × unitInterval) :=
      ⟨fun b ↦ (Bool.not b, 1), continuous_of_discreteTopology⟩
    let Bm := MetrizableCat.mkObj Bool
    let Zm := MetrizableCat.mkObj (Bool × unitInterval)
    let α : toFdrLocalization.obj (toHomotopyCat.obj Bm) ⟶
        toFdrLocalization.obj (toHomotopyCat.obj Bm) :=
      locFrac (X := Bm) (Y := Bm) (Z := Zm) uB iB (isFdrEmbedding_prod_zero Bool)
    ∃ (hB : functorS.obj (toFdrLocalization.obj (toHomotopyCat.obj Bm)) =
        (⟨Bm⟩ : FineShapeCat.{0})),
      Disjoint (Set.range uB) (Set.range iB) ∧
      functorS.map α = eqToHom hB ≫ (inducedFineShape notBool : (⟨Bm⟩ : FineShapeCat.{0}) ⟶
        ⟨Bm⟩) ≫ eqToHom hB.symm ∧
      functorS.map α ≠ 𝟙 _ ∧
      α ≠ 𝟙 _ ∧
      functorT.map (functorS.map α) =
        eqToHom (functorT_obj_functorS_obj _) ≫ α ≫
          eqToHom (functorT_obj_functorS_obj _).symm := by
  intro notBool iB uB Bm Zm α
  have hB : functorS.obj (toFdrLocalization.obj (toHomotopyCat.obj Bm)) =
      (⟨Bm⟩ : FineShapeCat.{0}) := by
    rw [functorS_obj]; exact homotopyToFineShape_obj_toHomotopyCat_obj Bm
  have hS_not : functorS.map α = eqToHom hB ≫
      (inducedFineShape notBool : (⟨Bm⟩ : FineShapeCat.{0}) ⟶ ⟨Bm⟩) ≫ eqToHom hB.symm := by
    have hu_hom : ContinuousMap.Homotopic uB (iB.comp notBool) :=
      ⟨⟨⟨fun q ↦ (Bool.not q.2, unitInterval.symm q.1),
          (continuous_of_discreteTopology.comp continuous_snd).prodMk
            (unitInterval.continuous_symm.comp continuous_fst)⟩,
        fun _ ↦ by simp [uB], fun _ ↦ by simp [iB, notBool]⟩⟩
    have hu_eq : toHomotopyCat.map (MetrizableCat.ofHom (X := Bm) (Y := Zm) uB) =
        toHomotopyCat.map (MetrizableCat.ofHom (X := Bm) (Y := Zm) (iB.comp notBool)) :=
      (toHomotopyCat_map_eq_iff (MetrizableCat.ofHom (X := Bm) (Y := Zm) uB)
        (MetrizableCat.ofHom (X := Bm) (Y := Zm) (iB.comp notBool))).mpr (by
          rw [MetrizableCat.ofHom_hom_hom, MetrizableCat.ofHom_hom_hom]; exact hu_hom)
    let : IsIso (homotopyToFineShape.map
        (toHomotopyCat.map (MetrizableCat.ofHom (X := Bm) (Y := Zm) iB))) :=
      fdrClass_isInvertedBy_homotopyToFineShape _
        (fdrClass_of_isFdrEmbedding (isFdrEmbedding_prod_zero Bool))
    have hmap : homotopyToFineShape.map
          (toHomotopyCat.map (MetrizableCat.ofHom (X := Bm) (Y := Zm) uB)) ≫
        inv (homotopyToFineShape.map
          (toHomotopyCat.map (MetrizableCat.ofHom (X := Bm) (Y := Zm) iB))) =
        eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj Bm) ≫
          (inducedFineShape notBool : (⟨Bm⟩ : FineShapeCat.{0}) ⟶ ⟨Bm⟩) ≫
          eqToHom (homotopyToFineShape_obj_toHomotopyCat_obj Bm).symm := by
      rw [hu_eq, MetrizableCat.ofHom_comp (X := Bm) (Y := Bm) (Z := Zm) notBool iB,
        toHomotopyCat.map_comp, homotopyToFineShape.map_comp, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id, homotopyToFineShape_map_toHomotopyCat_map
          (MetrizableCat.ofHom (X := Bm) (Y := Bm) notBool),
        MetrizableCat.ofHom_hom_hom]
    exact functorS_map_eq_sandwich (functorS_map_locFrac (X := Bm) (Y := Bm) (Z := Zm) uB iB _)
      (inducedFineShape notBool : (⟨Bm⟩ : FineShapeCat.{0}) ⟶ ⟨Bm⟩) hmap hB hB
  have hS_ne : functorS.map α ≠ 𝟙 _ := by
    intro hS_id
    have hEq := hS_id.symm.trans hS_not
    have hind : inducedFineShape notBool = inducedFineShape (ContinuousMap.id Bool) := by
      have h1 := congrArg (fun m ↦ eqToHom hB.symm ≫ m ≫ eqToHom hB) hEq
      have h2 : (inducedFineShape notBool : (⟨Bm⟩ : FineShapeCat.{0}) ⟶ ⟨Bm⟩) =
          (inducedFineShape (ContinuousMap.id Bool) : (⟨Bm⟩ : FineShapeCat.{0}) ⟶ ⟨Bm⟩) := by
        have h2' : (inducedFineShape notBool : (⟨Bm⟩ : FineShapeCat.{0}) ⟶ ⟨Bm⟩) =
            𝟙 (⟨Bm⟩ : FineShapeCat.{0}) := by simpa using h1.symm
        refine h2'.trans ?_
        rw [FineShapeCat.id_eq, FineShapeHom.id_def]
      exact h2
    exact witness_bool_not_fineShape_id hind
  refine ⟨hB, ?_, hS_not, hS_ne, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    rintro p ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by
      simpa [uB, iB] using (congrArg (fun q : Bool × unitInterval ↦ (q.2 : ℝ)) hb).symm)
  · intro hα
    exact hS_ne (by rw [hα, functorS.map_id])
  · exact functorS_comp_functorT_map_locFrac (X := Bm) (Y := Bm) (Z := Zm) uB iB
      (isFdrEmbedding_prod_zero Bool)

/-- Concrete end-to-end instantiation of **Lemma 7.1 (`fraction_equiv_ambient`)** and
**Theorem 7.3 (`functorT_map_eq_locFrac`)** on `unitInterval` embedded as
`[0, 1] × {0} ⊆ [0, 1] × [0, 1]`. -/
theorem witness_lemma71_and_theorem72_unitInterval :
    ∃ (E : AmbientArEmbedding unitInterval)
      (w : AdditiveNegligibleWitness (Set.range E.incl)),
      let φ : C(E.compl, E.compl) := ContinuousMap.id E.compl
      let hφ := isApproachingMap_id (Set.range E.incl)
      E.ambient = (unitInterval × unitInterval) ∧
      HEq E.incl (inclProdZero unitInterval) ∧
      locFrac (X := MetrizableCat.mkObj unitInterval) (Y := MetrizableCat.mkObj unitInterval)
          (Z := MetrizableCat.mkObj unitInterval)
          (ContinuousMap.id unitInterval) (ContinuousMap.id unitInterval)
          (isFdrEmbedding_id unitInterval) =
        locFrac (X := MetrizableCat.mkObj unitInterval) (Y := MetrizableCat.mkObj unitInterval)
          (Z := MetrizableCat.mkObj (FineShapeCylinder φ w))
          (inclDomFC_emb E E φ w) (inclCodFC_emb E E φ w)
          (isFdrEmbedding_inclCodFC_emb E E φ hφ w) ∧
      functorT.map (X := FineShapeCat.of unitInterval) (Y := FineShapeCat.of unitInterval)
          (FineShapeHom.mk ⟨E, E, φ, hφ⟩) =
        eqToHom (functorT_obj (FineShapeCat.of unitInterval)) ≫
          locFrac (X := MetrizableCat.mkObj unitInterval) (Y := MetrizableCat.mkObj unitInterval)
            (Z := MetrizableCat.mkObj (FineShapeCylinder φ w))
            (inclDomFC_emb E E φ w) (inclCodFC_emb E E φ w)
            (isFdrEmbedding_inclCodFC_emb E E φ hφ w) ≫
          eqToHom (functorT_obj (FineShapeCat.of unitInterval)).symm := by
  have hadd : IsAdditiveDeformationNegligible (Set.range (inclProdZero unitInterval)) := by
    have hr : Set.range (inclProdZero unitInterval) =
        Set.range (fun x : unitInterval ↦ (id x, (0 : unitInterval))) := by
      ext p; simp [inclProdZero_apply]
    rw [hr]
    exact isAdditiveDeformationNegligible_prod_unitInterval_zero
      (Topology.IsClosedEmbedding.id (X := unitInterval))
  let E : AmbientArEmbedding unitInterval :=
    { ambient := unitInterval × unitInterval
      isAr := isAbsoluteRetractForMetrizable_unitInterval.prod
        isAbsoluteRetractForMetrizable_unitInterval
      incl := inclProdZero unitInterval
      isClosedEmbedding_incl := (isFdrEmbedding_prod_zero unitInterval).isClosedEmbedding
      negligible := hadd.isDeformationNegligible }
  let w := AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible hadd
  have hid_pre : ContinuousMap.id E.ambient ⁻¹' Set.range E.incl = Set.range E.incl := rfl
  have hfeq := fraction_equiv_ambient E E E w hadd (ContinuousMap.id _) (isApproachingMap_id _)
    (ContinuousMap.id unitInterval) (ContinuousMap.id unitInterval)
    (fdrClass_of_isFdrEmbedding (isFdrEmbedding_id unitInterval)) (ContinuousMap.id _) hid_pre
    (fun _ ↦ rfl) (ContinuousMap.id _) hid_pre (fun _ ↦ rfl)
    (ApproachingHomotopic.refl (isApproachingMap_restrictComplOfPreimage
      (ContinuousMap.id E.ambient) hid_pre))
  have hloc := locFracOfClass_of_isFdrEmbedding (X := MetrizableCat.mkObj unitInterval)
    (Y := MetrizableCat.mkObj unitInterval) (Z := MetrizableCat.mkObj unitInterval)
    (ContinuousMap.id unitInterval) (ContinuousMap.id unitInterval)
    (isFdrEmbedding_id unitInterval)
  rw [hloc] at hfeq
  exact ⟨E, w, rfl, HEq.rfl, hfeq,
    functorT_map_eq_locFrac E E w (ContinuousMap.id _) (isApproachingMap_id _)⟩

/-- Concrete non-vacuity witness for **Lemma 7.1 (`fraction_equiv_ambient`) and Remark 7.2**
with `[j] ∈ [FDR]` where `j := const 0 : [0, 1] → [0, 1]` is homotopic to `id` (hence in
`fdrClass`) yet NOT injective (hence `¬ IsFdrEmbedding j`). -/
theorem witness_lemma71_non_embedding_fdrClass :
    let v : C(unitInterval, unitInterval) := ContinuousMap.id unitInterval
    let j : C(unitInterval, unitInterval) := ContinuousMap.const unitInterval (0 : unitInterval)
    ∃ (E : AmbientArEmbedding unitInterval)
      (w : AdditiveNegligibleWitness (Set.range E.incl))
      (hj : fdrClass (toHomotopyCat.map (MetrizableCat.mkHom j))),
      let φ : C(E.compl, E.compl) := ContinuousMap.id E.compl
      let hφ := isApproachingMap_id (Set.range E.incl)
      ¬ IsFdrEmbedding j ∧
      locFracOfClass (X := MetrizableCat.mkObj unitInterval) (Y := MetrizableCat.mkObj unitInterval)
          (Z := MetrizableCat.mkObj unitInterval) v j hj =
        locFrac (X := MetrizableCat.mkObj unitInterval) (Y := MetrizableCat.mkObj unitInterval)
          (Z := MetrizableCat.mkObj (FineShapeCylinder φ w))
          (inclDomFC_emb E E φ w) (inclCodFC_emb E E φ w)
          (isFdrEmbedding_inclCodFC_emb E E φ hφ w) := by
  intro v j
  have hadd : IsAdditiveDeformationNegligible (Set.range (inclProdZero unitInterval)) := by
    have hr : Set.range (inclProdZero unitInterval) =
        Set.range (fun x : unitInterval ↦ (id x, (0 : unitInterval))) := by
      ext p; simp [inclProdZero_apply]
    rw [hr]
    exact isAdditiveDeformationNegligible_prod_unitInterval_zero
      (Topology.IsClosedEmbedding.id (X := unitInterval))
  let E : AmbientArEmbedding unitInterval :=
    { ambient := unitInterval × unitInterval
      isAr := isAbsoluteRetractForMetrizable_unitInterval.prod
        isAbsoluteRetractForMetrizable_unitInterval
      incl := inclProdZero unitInterval
      isClosedEmbedding_incl := (isFdrEmbedding_prod_zero unitInterval).isClosedEmbedding
      negligible := hadd.isDeformationNegligible }
  let w := AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible hadd
  have hvj : ContinuousMap.Homotopic v j :=
    ⟨⟨⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) * (p.2 : ℝ),
        mul_nonneg (sub_nonneg.mpr p.1.2.2) p.2.2.1,
        (mul_le_of_le_one_left p.2.2.1 (sub_le_self 1 p.1.2.1)).trans p.2.2.2⟩,
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩,
      fun x ↦ Subtype.ext (by simp [v]), fun x ↦ Subtype.ext (by simp [j])⟩⟩
  have hj : fdrClass (toHomotopyCat.map (MetrizableCat.mkHom j)) := by
    rw [fdrClass_toHomotopyCat_map_iff, MetrizableCat.ofHom_hom_hom]
    exact ⟨v, isFdrEmbedding_id unitInterval, hvj⟩
  have hnot : ¬ IsFdrEmbedding j := fun h ↦
    zero_ne_one (h.isClosedEmbedding.injective (rfl : j (0 : unitInterval) = j (1 : unitInterval)))
  let vBar : C(E.ambient, E.ambient) := ContinuousMap.id _
  let jBar : C(E.ambient, E.ambient) := ⟨fun p ↦ ((0 : unitInterval), p.2),
    continuous_const.prodMk continuous_snd⟩
  have hv_pre : vBar ⁻¹' Set.range E.incl = Set.range E.incl := rfl
  have hj_pre : jBar ⁻¹' Set.range E.incl = Set.range E.incl := by
    ext ⟨x, s⟩
    change ((0 : unitInterval), s) ∈ Set.range (inclProdZero unitInterval) ↔
      (x, s) ∈ Set.range (inclProdZero unitInterval)
    simp [Set.mem_range, inclProdZero_apply]
  let Φ : C(E.compl × unitInterval, E.compl) :=
    ⟨fun q ↦ ⟨(⟨(1 - (q.2 : ℝ)) * (q.1.1.1 : ℝ),
        mul_nonneg (sub_nonneg.mpr q.2.2.2) q.1.1.1.2.1,
        (mul_le_of_le_one_left q.1.1.1.2.1 (sub_le_self 1 q.2.2.1)).trans
          q.1.1.1.2.2⟩, q.1.1.2), fun hmem ↦ q.1.2 <| by
        change (_, q.1.1.2) ∈ Set.range (inclProdZero unitInterval) at hmem
        obtain ⟨y, hy⟩ := hmem
        rw [inclProdZero_apply] at hy
        have hs0 : q.1.1.2 = 0 := (congrArg Prod.snd hy).symm
        exact ⟨q.1.1.1, by
          change inclProdZero unitInterval q.1.1.1 = q.1.1
          rw [inclProdZero_apply]
          exact Prod.ext rfl hs0.symm⟩⟩,
      (((((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_subtype_val.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_fst)))).subtype_mk _).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _)⟩
  have hΦ_appr : ∀ (m : ℕ → E.compl) (t : ℕ → unitInterval) (x : E.ambient),
      x ∈ Set.range E.incl → Tendsto (fun k ↦ (m k : E.ambient)) atTop (𝓝 x) →
      ∃ y ∈ Set.range E.incl, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (Φ (m (ns k), t (ns k)) : E.ambient)) atTop (𝓝 y) := by
    intro m t x hx hm
    obtain ⟨t₀, ns, hns, ht₀⟩ := CompactSpace.tendsto_subseq t
    obtain ⟨x₀, rfl⟩ := hx
    let y : E.ambient :=
      (⟨(1 - (t₀ : ℝ)) * (x₀ : ℝ), mul_nonneg (sub_nonneg.mpr t₀.2.2) x₀.2.1,
        (mul_le_of_le_one_left x₀.2.1 (sub_le_self 1 t₀.2.1)).trans x₀.2.2⟩, 0)
    refine ⟨y, ⟨⟨(1 - (t₀ : ℝ)) * (x₀ : ℝ), mul_nonneg (sub_nonneg.mpr t₀.2.2) x₀.2.1,
      (mul_le_of_le_one_left x₀.2.1 (sub_le_self 1 t₀.2.1)).trans x₀.2.2⟩,
      inclProdZero_apply _⟩, ns, hns, ?_⟩
    rw [Prod.tendsto_iff]
    refine ⟨tendsto_subtype_rng.mpr ?_, ?_⟩
    · have hm1 : Tendsto (fun k ↦ ((m (ns k) : unitInterval × unitInterval).1 : ℝ))
          atTop (𝓝 (x₀ : ℝ)) := by
        have h := (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp
          (hm.comp hns.tendsto_atTop)
        have hx1 : (Subtype.val ∘ Prod.fst) (E.incl x₀) = (x₀ : ℝ) :=
          congrArg Subtype.val (congrArg Prod.fst (inclProdZero_apply x₀))
        rwa [hx1] at h
      have ht1 : Tendsto (fun k ↦ ((t (ns k) : unitInterval) : ℝ)) atTop (𝓝 (t₀ : ℝ)) :=
        continuous_subtype_val.continuousAt.tendsto.comp ht₀
      exact (tendsto_const_nhds.sub ht1).mul hm1
    · have hm2 : Tendsto (fun k ↦ (m (ns k) : unitInterval × unitInterval).2)
          atTop (𝓝 (0 : unitInterval)) := by
        have h := continuous_snd.continuousAt.tendsto.comp (hm.comp hns.tendsto_atTop)
        have hx2 : (E.incl x₀).2 = (0 : unitInterval) :=
          congrArg Prod.snd (inclProdZero_apply x₀)
        rwa [hx2] at h
      exact hm2.congr fun _ ↦ rfl
  have hΩ : ApproachingHomotopic (restrictComplOfPreimage vBar hv_pre)
      ((restrictComplOfPreimage jBar hj_pre).comp (ContinuousMap.id E.compl)) := by
    refine (approachingHomotopic_iff _ _).mpr ⟨ApproachingHomotopy.ofProd Φ hΦ_appr ?_ ?_⟩
    · intro m; apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; dsimp [Φ, vBar]
        rw [restrictComplOfPreimage_apply_coe]; simp
      · dsimp [Φ, vBar]
        rw [restrictComplOfPreimage_apply_coe]; rfl
    · intro m; apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; dsimp [Φ, jBar]
        rw [restrictComplOfPreimage_apply_coe]; simp
      · dsimp [Φ, jBar]
        rw [restrictComplOfPreimage_apply_coe]; rfl
  exact ⟨E, w, hj, hnot, fraction_equiv_ambient E E E w hadd (ContinuousMap.id _)
    (isApproachingMap_id _) v j hj vBar hv_pre (fun _ ↦ rfl) jBar hj_pre
    (fun _ ↦ by dsimp only [E, jBar]; rw [inclProdZero_apply, inclProdZero_apply]; rfl) hΩ⟩

/-- Concrete end-to-end instantiation of **Corollary 7.4 (`maps_fSh_homotopic`)** and
**Introduction Theorem 1.5** on the distinct homotopic maps `ContinuousMap.id unitInterval` and
`ContinuousMap.const unitInterval (0 : unitInterval)`. -/
theorem witness_corollary73_unitInterval :
    let f : C(unitInterval, unitInterval) := ContinuousMap.id unitInterval
    let g : C(unitInterval, unitInterval) := ContinuousMap.const unitInterval (0 : unitInterval)
    f ≠ g ∧
    inducedFineShape f = inducedFineShape g ∧
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MetrizableSpace Z) (h : C(unitInterval, Z))
      (e₁ : C(MetrizableCylinder f, Z)) (e₂ : C(MetrizableCylinder g, Z)),
      Topology.IsClosedEmbedding h ∧ IsFineShapeEquiv h ∧ IsFdrEmbedding h ∧
      ContinuousMap.Homotopic (h.comp f) (h.comp g) ∧
      Topology.IsClosedEmbedding e₁ ∧ Topology.IsClosedEmbedding e₂ ∧
      IsFineShapeEquiv e₁ ∧ IsFineShapeEquiv e₂ ∧
      ContinuousMap.Homotopic
        (e₁.comp ⟨MetrizableCylinder.mkBase, MetrizableCylinder.continuous_mkBase⟩) h ∧
      ContinuousMap.Homotopic
        (e₂.comp ⟨MetrizableCylinder.mkBase, MetrizableCylinder.continuous_mkBase⟩) h ∧
      ContinuousMap.Homotopic
        (e₁.comp ⟨MetrizableCylinder.mkTop, MetrizableCylinder.continuous_mkTop⟩)
        (e₂.comp ⟨MetrizableCylinder.mkTop, MetrizableCylinder.continuous_mkTop⟩) := by
  intro f g
  have hne : f ≠ g := fun heq ↦ one_ne_zero (DFunLike.congr_fun heq (1 : unitInterval))
  have hhom : ContinuousMap.Homotopic f g :=
    ⟨⟨⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) * (p.2 : ℝ),
        mul_nonneg (sub_nonneg.mpr p.1.2.2) p.2.2.1,
        (mul_le_of_le_one_left p.2.2.1 (sub_le_self 1 p.1.2.1)).trans p.2.2.2⟩,
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩,
      fun x ↦ Subtype.ext (by simp [f]), fun x ↦ Subtype.ext (by simp [g])⟩⟩
  have hfg : inducedFineShape f = inducedFineShape g := inducedFineShape_eq_of_homotopic hhom
  exact ⟨hne, hfg, maps_fSh_homotopic hfg⟩

end NonVacuity

end Papers.arxiv_2311_11624
