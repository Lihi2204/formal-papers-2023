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
public import Papers.arxiv_2311_11624.Approaching
public import Papers.arxiv_2311_11624.ApproachingCylinder
public import Papers.arxiv_2311_11624.ApproachingCylinderProps
public import Papers.arxiv_2311_11624.FdrComposition
public import Papers.arxiv_2311_11624.FdrEmbedding
public import Papers.arxiv_2311_11624.FineShape
public import Papers.arxiv_2311_11624.FineShapeCylinder
public import Papers.arxiv_2311_11624.FineShapeCylinderExtend
public import Papers.arxiv_2311_11624.FineShapeCylinderProps
public import Papers.arxiv_2311_11624.Localization

import PaperLib.Topology.InfiniteDimensionalManifolds.DeformationNegligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences
import Papers.arxiv_2311_11624.ApproachingCylinderGluing

/-!
# Equivalence of $\mathrm{fSh(M)}$ and $[FDR]\backslash\mathrm{hM}$: Functor $T$ (§7)

This module formalizes the first half of §7 (*The T functor*: Lemma 7.1 `fraction_equiv`,
Remark 7.2 `fraction_equiv_remark`, and Theorem 7.3 `define_T`) of Vladislav Zemlyanoy, *Fine
shape of metrizable spaces as a left fraction localization* (`arXiv:2311.11624`, `fSh_frac.tex`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Corollary 7.4, Theorem
7.5, Introduction Theorems 1.4–1.5, and end-to-end non-vacuity checks live in
`Papers.arxiv_2311_11624.EquivalenceMain`.

## Main declarations

- `Papers.arxiv_2311_11624.fraction_equiv`,
  `Papers.arxiv_2311_11624.fraction_equiv_ambient`: Lemma 7.1 (`fraction_equiv`) and
  Remark 7.2 (`fraction_equiv_remark`).
- `Papers.arxiv_2311_11624.functorT`, `Papers.arxiv_2311_11624.functorT_unique`,
  `Papers.arxiv_2311_11624.define_T`: Theorem 7.3 (`define_T`).
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u

/-! ### 1. Lemma 7.1 (`fraction_equiv`, `fSh_frac.tex:1920-1959`) -/

section Lemma71

private lemma extendsOnSubspace_of_ambient_ext {M L : Type*} [TopologicalSpace M]
    [TopologicalSpace L] {X : Set M} {Z : Set L}
    (vBar : C(M, L)) (hv_pre : vBar ⁻¹' Z = X)
    (v : C(↥X, ↥Z)) (hv_ext : ∀ x : ↥X, vBar x.1 = (v x).1) :
    ExtendsOnSubspace X (restrictComplOfPreimage vBar hv_pre) X v := by
  rw [extendsOnSubspace_iff]
  refine ⟨vBar.comp ⟨Subtype.val, continuous_subtype_val⟩, fun m ↦ ?_, fun x ↦ ?_⟩
  · change vBar m.1 = (restrictComplOfPreimage vBar hv_pre m).1
    rw [restrictComplOfPreimage_apply_coe]
  · exact hv_ext x

private noncomputable def fineShapeCylinderEquivSub {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) :
    FineShapeCylinder φ w ≃ₜ ↥(fineShapeSub φ w) :=
  FineShapeCylinder.isEmbedding_toAC.toHomeomorph.trans
    (Homeomorph.setCongr FineShapeCylinder.range_toAC)

private lemma coe_fineShapeCylinderEquivSub_apply {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) (z : FineShapeCylinder φ w) :
    (fineShapeCylinderEquivSub φ w z : ApproachingCylinder φ w) = z.1 :=
  (FineShapeCylinder.toAC_def z).symm

private lemma fraction_equiv_cospan {M N L : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace L] [MetrizableSpace M] [MetrizableSpace N] [MetrizableSpace L]
    (hM : IsAbsoluteRetractForMetrizable M) (hN : IsAbsoluteRetractForMetrizable N)
    (hL : IsAbsoluteRetractForMetrizable L)
    {X : Set M} {Y : Set N} {Z : Set L}
    (wX : AdditiveNegligibleWitness X) (hY : IsAdditiveDeformationNegligible Y)
    (hZ : IsDeformationNegligible Z)
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (_hφ : IsApproachingMap X Y φ)
    (vBar : C(M, L)) (hv_pre : vBar ⁻¹' Z = X)
    (v : C(↥X, ↥Z)) (hv_ext : ∀ x : ↥X, vBar x.1 = (v x).1)
    (jBar : C(N, L)) (hj_pre : jBar ⁻¹' Z = Y)
    (j : C(↥Y, ↥Z)) (hj_ext : ∀ y : ↥Y, jBar y.1 = (j y).1)
    (Ω : ApproachingHomotopy (restrictComplOfPreimage vBar hv_pre)
      ((restrictComplOfPreimage jBar hj_pre).comp φ)) :
    ∃ (P : Type u) (_ : TopologicalSpace P) (_ : MetrizableSpace P)
      (f : C(FineShapeCylinder φ wX, P)) (g : C(↥Z, P)),
      IsClosedEmbedding f ∧ IsClosedEmbedding g ∧ IsFdrEmbedding g ∧
      ContinuousMap.Homotopic (f.comp (inclDomFC φ wX)) (g.comp v) ∧
      ContinuousMap.Homotopic (f.comp (inclCodFC φ wX)) (g.comp j) := by
  let ψ := restrictComplOfPreimage vBar hv_pre
  let χ := restrictComplOfPreimage jBar hj_pre
  have hχ : IsApproachingMap Y Z χ := isApproachingMap_restrictComplOfPreimage jBar hj_pre
  let ω := acExtendMap φ wX ψ χ Ω.symm
  have hω : IsApproachingMap (fineShapeSub φ wX) Z ω :=
    isApproachingMap_acExtendMap φ wX ψ χ Ω.symm hχ
  have hFC_add : IsAdditiveDeformationNegligible (fineShapeSub φ wX) :=
    isAdditiveDeformationNegligible_fineShapeSub φ wX hY
  let wFC : AdditiveNegligibleWitness (fineShapeSub φ wX) :=
    AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible hFC_add
  let P := FineShapeCylinder ω wFC
  let eFC := fineShapeCylinderEquivSub φ wX
  let f : C(FineShapeCylinder φ wX, P) :=
    (inclDomFC ω wFC).comp (eFC : C(FineShapeCylinder φ wX, ↥(fineShapeSub φ wX)))
  let g : C(↥Z, P) := inclCodFC ω wFC
  have hf_cl : IsClosedEmbedding f := (isClosedEmbedding_inclDomFC ω wFC).comp eFC.isClosedEmbedding
  have hg_cl : IsClosedEmbedding g := isClosedEmbedding_inclCodFC ω wFC hZ.isClosed
  have hAC_ar : IsAbsoluteRetractForMetrizable (ApproachingCylinder φ wX) :=
    isAbsoluteRetract_approachingCylinder hM hN hY.isDeformationNegligible φ wX
  have hg_fdr : IsFdrEmbedding g :=
    isFdrEmbedding_inclCodFC hAC_ar hL hZ ω hω wFC
  have hv_eos : ExtendsOnSubspace X ψ X v :=
    extendsOnSubspace_of_ambient_ext vBar hv_pre v hv_ext
  have hj_eos : ExtendsOnSubspace Y χ Y j :=
    extendsOnSubspace_of_ambient_ext jBar hj_pre j hj_ext
  obtain ⟨v', hv'_eq, hv'_ext⟩ :=
    extendsOnSubspace_acExtendMap_dom φ wX ψ χ Ω.symm hY.isDeformationNegligible subset_rfl v hv_eos
  obtain ⟨j', hj'_eq, hj'_ext⟩ :=
    extendsOnSubspace_acExtendMap_cod φ wX ψ χ Ω.symm hY.isDeformationNegligible subset_rfl j hj_eos
  have hsubX : inclDomAC φ wX '' X ⊆ fineShapeSub φ wX := by
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_fineShapeSub_of_toJoin_left φ wX (toJoin_inclDomAC φ wX x)).mpr hx
  have hsubY : inclCodAC φ wX '' Y ⊆ fineShapeSub φ wX := by
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_fineShapeSub_of_toJoin_right φ wX (toJoin_inclCodAC φ wX y)).mpr hy
  let toImgX : C(↥X, ↥(inclDomAC φ wX '' X)) :=
    ⟨fun x ↦ ⟨inclDomAC φ wX x.1, mem_image_of_mem _ x.2⟩,
      ((inclDomAC φ wX).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let toImgY : C(↥Y, ↥(inclCodAC φ wX '' Y)) :=
    ⟨fun y ↦ ⟨inclCodAC φ wX y.1, mem_image_of_mem _ y.2⟩,
      ((inclCodAC φ wX).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hhom_v :=
    (homotopic_inclCodFC_comp_inclDomFC_restrict ω wFC hsubX v' hv'_ext).comp
      (ContinuousMap.Homotopic.refl toImgX)
  have hgv_eq : (g.comp v').comp toImgX = g.comp v := by
    ext x; dsimp [ContinuousMap.comp_apply, toImgX]; rw [hv'_eq x]
  have hfu_eq : ((inclDomFC ω wFC).comp (⟨fun a ↦ ⟨a.1, hsubX a.2⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(↥(inclDomAC φ wX '' X),
        ↥(fineShapeSub φ wX)))).comp toImgX = f.comp (inclDomFC φ wX) := by
    ext1 x; refine congrArg (inclDomFC ω wFC) (Subtype.ext ?_)
    exact (coe_fineShapeCylinderEquivSub_apply φ wX (inclDomFC φ wX x)).trans
      (coe_inclDomFC φ wX x) |>.symm
  rw [hgv_eq, hfu_eq] at hhom_v
  have hhom_j :=
    (homotopic_inclCodFC_comp_inclDomFC_restrict ω wFC hsubY j' hj'_ext).comp
      (ContinuousMap.Homotopic.refl toImgY)
  have hgj_eq : (g.comp j').comp toImgY = g.comp j := by
    ext y; dsimp [ContinuousMap.comp_apply, toImgY]; rw [hj'_eq y]
  have hfi_eq : ((inclDomFC ω wFC).comp (⟨fun b ↦ ⟨b.1, hsubY b.2⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(↥(inclCodAC φ wX '' Y),
        ↥(fineShapeSub φ wX)))).comp toImgY = f.comp (inclCodFC φ wX) := by
    ext1 y; refine congrArg (inclDomFC ω wFC) (Subtype.ext ?_)
    exact (coe_fineShapeCylinderEquivSub_apply φ wX (inclCodFC φ wX y)).trans
      (coe_inclCodFC φ wX y) |>.symm
  rw [hgj_eq, hfi_eq] at hhom_j
  exact ⟨P, inferInstance, inferInstance, f, g, hf_cl, hg_cl, hg_fdr,
    hhom_v.symm, hhom_j.symm⟩

/-- **Lemma 7.1 (`fraction_equiv`, subset form)** (`fSh_frac.tex:1920-1959`):
given an approaching map `φ : C(↥(Xᶜ), ↥(Yᶜ))`, ambient extensions `vBar : C(M, L)` and
`jBar : C(N, L)` with `vBar⁻¹(Z) = X`, `jBar⁻¹(Z) = Y`, `[j] ∈ [FDR]`, and an approaching
homotopy `Ω` from `vBar|_{M \ X}` to `jBar|_{N \ Y} ∘ φ`, the left fractions `[j]\backslash [v]`
and `[i]\backslash [u]` are equal in `FdrLocalizationCat.{u}`. (Note `Z` need not be additively
deformation-negligible in `L`, matching Remark 7.2 `fraction_equiv_remark`.) -/
theorem fraction_equiv {M N L : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace L] [MetrizableSpace M] [MetrizableSpace N] [MetrizableSpace L]
    (hM : IsAbsoluteRetractForMetrizable M) (hN : IsAbsoluteRetractForMetrizable N)
    (hL : IsAbsoluteRetractForMetrizable L)
    {X : Set M} {Y : Set N} {Z : Set L}
    (wX : AdditiveNegligibleWitness X) (hY : IsAdditiveDeformationNegligible Y)
    (hZ : IsDeformationNegligible Z)
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (hφ : IsApproachingMap X Y φ)
    (vBar : C(M, L)) (hv_pre : vBar ⁻¹' Z = X)
    (v : C(↥X, ↥Z)) (hv_ext : ∀ x : ↥X, vBar x.1 = (v x).1)
    (jBar : C(N, L)) (hj_pre : jBar ⁻¹' Z = Y)
    (j : C(↥Y, ↥Z)) (hj_ext : ∀ y : ↥Y, jBar y.1 = (j y).1)
    (hj : fdrClass (toHomotopyCat.map (MetrizableCat.mkHom j)))
    (Ω : ApproachingHomotopy (restrictComplOfPreimage vBar hv_pre)
      ((restrictComplOfPreimage jBar hj_pre).comp φ)) :
    locFracOfClass (X := MetrizableCat.mkObj ↥X) (Y := MetrizableCat.mkObj ↥Y)
        (Z := MetrizableCat.mkObj ↥Z) v j hj =
      locFrac (X := MetrizableCat.mkObj ↥X) (Y := MetrizableCat.mkObj ↥Y)
        (Z := MetrizableCat.mkObj (FineShapeCylinder φ wX))
        (inclDomFC φ wX) (inclCodFC φ wX)
        (isFdrEmbedding_inclCodFC hM hN hY.isDeformationNegligible φ hφ wX) := by
  obtain ⟨P, _, _, f, g, _, _, hg, hfu, hfi⟩ :=
    fraction_equiv_cospan hM hN hL wX hY hZ φ hφ vBar hv_pre v hv_ext jBar hj_pre j hj_ext Ω
  rw [← locFracOfClass_of_isFdrEmbedding]
  refine locFracOfClass_eq_of_homotopic (P := MetrizableCat.mkObj P) hj
    (fdrClass_of_isFdrEmbedding (isFdrEmbedding_inclCodFC hM hN hY.isDeformationNegligible φ hφ wX))
    g f hfu.symm hfi.symm ?_
  rw [MetrizableCat.ofHom_comp (Y := MetrizableCat.mkObj ↥Z), toHomotopyCat.map_comp]
  exact fdrClass.comp_mem _ _ hj (fdrClass_of_isFdrEmbedding hg)

/-- **Lemma 7.1 (`fraction_equiv`, ambient AR form)** (`fSh_frac.tex:1920-1959`):
ambient-embedding formulation directly matching `inclDomFC_emb` and `inclCodFC_emb` for spaces
`X, Y, Z : Type u`. -/
theorem fraction_equiv_ambient {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [MetrizableSpace X] [MetrizableSpace Y] [MetrizableSpace Z]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y) (E_Z : AmbientArEmbedding Z)
    (wX : AdditiveNegligibleWitness (Set.range E_X.incl))
    (hY : IsAdditiveDeformationNegligible (Set.range E_Y.incl))
    (φ : C(E_X.compl, E_Y.compl))
    (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ)
    (v : C(X, Z)) (j : C(Y, Z)) (hj : fdrClass (toHomotopyCat.map (MetrizableCat.mkHom j)))
    (vBar : C(E_X.ambient, E_Z.ambient))
    (hv_pre : vBar ⁻¹' Set.range E_Z.incl = Set.range E_X.incl)
    (hv_ext : ∀ x : X, vBar (E_X.incl x) = E_Z.incl (v x))
    (jBar : C(E_Y.ambient, E_Z.ambient))
    (hj_pre : jBar ⁻¹' Set.range E_Z.incl = Set.range E_Y.incl)
    (hj_ext : ∀ y : Y, jBar (E_Y.incl y) = E_Z.incl (j y))
    (hΩ : ApproachingHomotopic (restrictComplOfPreimage vBar hv_pre)
      ((restrictComplOfPreimage jBar hj_pre).comp φ)) :
    locFracOfClass (X := MetrizableCat.mkObj X) (Y := MetrizableCat.mkObj Y)
        (Z := MetrizableCat.mkObj Z) v j hj =
      locFrac (X := MetrizableCat.mkObj X) (Y := MetrizableCat.mkObj Y)
        (Z := MetrizableCat.mkObj (FineShapeCylinder φ wX))
        (inclDomFC_emb E_X E_Y φ wX) (inclCodFC_emb E_X E_Y φ wX)
        (isFdrEmbedding_inclCodFC_emb E_X E_Y φ hφ wX) := by
  obtain ⟨Ω⟩ := (approachingHomotopic_iff _ _).mp hΩ
  let eX : X ≃ₜ ↥(Set.range E_X.incl) := E_X.isClosedEmbedding_incl.isEmbedding.toHomeomorph
  let eY : Y ≃ₜ ↥(Set.range E_Y.incl) := E_Y.isClosedEmbedding_incl.isEmbedding.toHomeomorph
  let eZ : Z ≃ₜ ↥(Set.range E_Z.incl) := E_Z.isClosedEmbedding_incl.isEmbedding.toHomeomorph
  let v' : C(↥(Set.range E_X.incl), ↥(Set.range E_Z.incl)) :=
    (eZ : C(Z, ↥(Set.range E_Z.incl))).comp (v.comp (eX.symm : C(↥(Set.range E_X.incl), X)))
  let j' : C(↥(Set.range E_Y.incl), ↥(Set.range E_Z.incl)) :=
    (eZ : C(Z, ↥(Set.range E_Z.incl))).comp (j.comp (eY.symm : C(↥(Set.range E_Y.incl), Y)))
  have hv'_ext : ∀ x : ↥(Set.range E_X.incl), vBar x.1 = (v' x).1 := fun x ↦ by
    obtain ⟨x₀, hx₀⟩ := x.2; change vBar x.1 = E_Z.incl (v (eX.symm x))
    rw [eX.symm_apply_eq.mpr (Subtype.ext hx₀.symm), ← hx₀, hv_ext x₀]
  have hj'_ext : ∀ y : ↥(Set.range E_Y.incl), jBar y.1 = (j' y).1 := fun y ↦ by
    obtain ⟨y₀, hy₀⟩ := y.2; change jBar y.1 = E_Z.incl (j (eY.symm y))
    rw [eY.symm_apply_eq.mpr (Subtype.ext hy₀.symm), ← hy₀, hj_ext y₀]
  obtain ⟨P, _, _, f, g', _, hg'_cl, hg'_fdr, hfu', hfi'⟩ :=
    fraction_equiv_cospan E_X.isAr E_Y.isAr E_Z.isAr wX hY E_Z.negligible φ hφ
      vBar hv_pre v' hv'_ext jBar hj_pre j' hj'_ext Ω
  let g : C(Z, P) := g'.comp (eZ : C(Z, ↥(Set.range E_Z.incl)))
  have hg_fdr : IsFdrEmbedding g := (IsFdrEmbedding.of_homeomorph eZ).comp hg'_fdr
  have hfu : ContinuousMap.Homotopic (f.comp (inclDomFC_emb E_X E_Y φ wX)) (g.comp v) := by
    have h1 := hfu'.comp (ContinuousMap.Homotopic.refl (eX : C(X, ↥(Set.range E_X.incl))))
    have hL : (f.comp (inclDomFC φ wX)).comp (eX : C(X, ↥(Set.range E_X.incl))) =
        f.comp (inclDomFC_emb E_X E_Y φ wX) := by
      ext x; dsimp [ContinuousMap.comp_apply]; rw [inclDomFC_emb_apply]; rfl
    have hR : (g'.comp v').comp (eX : C(X, ↥(Set.range E_X.incl))) = g.comp v := by
      ext x; dsimp [v', g, ContinuousMap.comp_apply]; rw [eX.symm_apply_apply]
    rwa [hL, hR] at h1
  have hfi : ContinuousMap.Homotopic (f.comp (inclCodFC_emb E_X E_Y φ wX)) (g.comp j) := by
    have h1 := hfi'.comp (ContinuousMap.Homotopic.refl (eY : C(Y, ↥(Set.range E_Y.incl))))
    have hL : (f.comp (inclCodFC φ wX)).comp (eY : C(Y, ↥(Set.range E_Y.incl))) =
        f.comp (inclCodFC_emb E_X E_Y φ wX) := by
      ext y; dsimp [ContinuousMap.comp_apply]; rw [inclCodFC_emb_apply]; rfl
    have hR : (g'.comp j').comp (eY : C(Y, ↥(Set.range E_Y.incl))) = g.comp j := by
      ext y; dsimp [j', g, ContinuousMap.comp_apply]; rw [eY.symm_apply_apply]
    rwa [hL, hR] at h1
  rw [← locFracOfClass_of_isFdrEmbedding]
  refine locFracOfClass_eq_of_homotopic (P := MetrizableCat.mkObj P) hj
    (fdrClass_of_isFdrEmbedding (isFdrEmbedding_inclCodFC_emb E_X E_Y φ hφ wX))
    g f hfu.symm hfi.symm ?_
  rw [MetrizableCat.ofHom_comp (Y := MetrizableCat.mkObj Z), toHomotopyCat.map_comp]
  exact fdrClass.comp_mem _ _ hj (fdrClass_of_isFdrEmbedding hg_fdr)

end Lemma71

/-! ### 2. Theorem 7.3 (`define_T`, `fSh_frac.tex:1976-2101`) -/

section Theorem73

private noncomputable def unitClamp (x : ℝ) : unitInterval :=
  ⟨max 0 (min x 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma continuous_unitClamp : Continuous unitClamp :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

private lemma unitClamp_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    unitClamp x = ⟨x, h0, h1⟩ :=
  Subtype.ext (by dsimp [unitClamp]; rw [min_eq_left h1, max_eq_right h0])

private lemma unitClamp_eq_zero {x : ℝ} (hx : x ≤ 0) : unitClamp x = 0 :=
  Subtype.ext (by dsimp [unitClamp]; rw [min_eq_left (hx.trans zero_le_one), max_eq_left hx])

private lemma unitClamp_eq_one {x : ℝ} (hx : 1 ≤ x) : unitClamp x = 1 :=
  Subtype.ext (by dsimp [unitClamp]; rw [min_eq_right hx, max_eq_right zero_le_one])

private lemma functorT_rep_indep_homotopy {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X E_X' : AmbientArEmbedding X) (E_Y E_Y' : AmbientArEmbedding Y)
    (wX' : AdditiveNegligibleWitness (Set.range E_X'.incl))
    {φ : C(E_X.compl, E_Y.compl)} {ψ : C(E_X'.compl, E_Y'.compl)}
    (hψ : IsApproachingMap (Set.range E_X'.incl) (Set.range E_Y'.incl) ψ)
    (idXBar : C(E_X.ambient, E_X'.ambient))
    (hx_pre : idXBar ⁻¹' Set.range E_X'.incl = Set.range E_X.incl)
    (idYBar : C(E_Y.ambient, E_Y'.ambient))
    (hy_pre : idYBar ⁻¹' Set.range E_Y'.incl = Set.range E_Y.incl)
    (Ψ : ApproachingHomotopy ((restrictComplOfPreimage idYBar hy_pre).comp φ)
      (ψ.comp (restrictComplOfPreimage idXBar hx_pre))) :
    let vBar' : C(E_X.ambient, ApproachingCylinder ψ wX') := (inclDomAC ψ wX').comp idXBar
    let jBar' : C(E_Y.ambient, ApproachingCylinder ψ wX') := (inclCodAC ψ wX').comp idYBar
    have hv_pre' : vBar' ⁻¹' fineShapeSub ψ wX' = Set.range E_X.incl := by
      dsimp only [vBar']
      rw [ContinuousMap.coe_comp, Set.preimage_comp, preimage_inclDomAC_fineShapeSub, hx_pre]
    have hj_pre' : jBar' ⁻¹' fineShapeSub ψ wX' = Set.range E_Y.incl := by
      dsimp only [jBar']
      rw [ContinuousMap.coe_comp, Set.preimage_comp, preimage_inclCodAC_fineShapeSub, hy_pre]
    ApproachingHomotopic (restrictComplOfPreimage vBar' hv_pre')
      ((restrictComplOfPreimage jBar' hj_pre').comp φ) := by
  classical
  intro vBar' jBar' hv_pre' hj_pre'
  let idX := restrictComplOfPreimage idXBar hx_pre
  let idY := restrictComplOfPreimage idYBar hy_pre
  let gC := complHomeomorphGluingProd ψ wX'
  let br₁ : C(E_X.compl × unitInterval, ↥((fineShapeSub ψ wX')ᶜ)) :=
    ⟨fun p ↦ ⟨inclCodAC ψ wX' (Ψ.toProd (p.1, unitClamp (2 * (p.2 : ℝ)))).1,
        mem_compl_fineShapeSub_of_inclCodAC ψ wX' (Ψ.toProd _).2⟩,
      ((inclCodAC ψ wX').continuous.comp (continuous_subtype_val.comp
        (Ψ.toProd.continuous.comp (continuous_fst.prodMk (continuous_unitClamp.comp
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))))).subtype_mk _⟩
  let br₂ : C(E_X.compl × unitInterval, ↥((fineShapeSub ψ wX')ᶜ)) :=
    ⟨fun p ↦ gC.symm (ClosedGluing.inr (MetrizableCylinder.mkPair (f := sndComplMap)
        (idX p.1, ψ (idX p.1)) (unitClamp (4 * (p.2 : ℝ) - 2)))),
      gC.symm.continuous.comp (ClosedGluing.continuous_inr.comp
        (MetrizableCylinder.continuous_mkPair.comp
          (((idX.continuous.comp continuous_fst).prodMk
            (ψ.continuous.comp (idX.continuous.comp continuous_fst))).prodMk
            (continuous_unitClamp.comp ((continuous_const.mul
              (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))))⟩
  let br₃ : C(E_X.compl × unitInterval, ↥((fineShapeSub ψ wX')ᶜ)) :=
    ⟨fun p ↦ gC.symm (ClosedGluing.inl (MetrizableCylinder.mkPair (f := graphMap ψ)
        (idX p.1) (unitClamp (4 * (p.2 : ℝ) - 3)))),
      gC.symm.continuous.comp (ClosedGluing.continuous_inl.comp
        (MetrizableCylinder.continuous_mkPair.comp
          ((idX.continuous.comp continuous_fst).prodMk
            (continuous_unitClamp.comp ((continuous_const.mul
              (continuous_subtype_val.comp continuous_snd)).sub continuous_const)))))⟩
  have hcont₂₃ : Continuous fun p : E_X.compl × unitInterval ↦
      if (p.2 : ℝ) ≤ 3 / 4 then br₂ p else br₃ p := by
    refine Continuous.if_le br₂.continuous br₃.continuous
      (continuous_subtype_val.comp continuous_snd) continuous_const fun p hp ↦ ?_
    dsimp only [br₂, br₃, ContinuousMap.coe_mk]
    have hc1 : unitClamp (4 * (p.2 : ℝ) - 2) = 1 := unitClamp_eq_one (by linarith)
    have hc0 : unitClamp (4 * (p.2 : ℝ) - 3) = 0 := unitClamp_eq_zero (by linarith)
    rw [hc1, hc0, MetrizableCylinder.mkPair_one, MetrizableCylinder.mkPair_zero, graphMap_apply]
    exact congrArg gC.symm (ClosedGluing.inl_apply_eq_inr_apply
      (i₁ := MetrizableCylinder.mkBase (f := graphMap ψ))
      (i₂ := MetrizableCylinder.mkTop (f := sndComplMap)) (idX p.1, ψ (idX p.1))).symm
  let Φfun : E_X.compl × unitInterval → ↥((fineShapeSub ψ wX')ᶜ) := fun p ↦
    if (p.2 : ℝ) ≤ 1 / 2 then br₁ p else if (p.2 : ℝ) ≤ 3 / 4 then br₂ p else br₃ p
  have hΦ_cont : Continuous Φfun := by
    refine Continuous.if_le br₁.continuous hcont₂₃
      (continuous_subtype_val.comp continuous_snd) continuous_const fun p hp ↦ ?_
    have hle34 : (p.2 : ℝ) ≤ 3 / 4 := by linarith
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle34 hn]
    dsimp only [br₁, br₂, ContinuousMap.coe_mk]
    have hc1 : unitClamp (2 * (p.2 : ℝ)) = 1 := unitClamp_eq_one (by linarith)
    have hc0 : unitClamp (4 * (p.2 : ℝ) - 2) = 0 := unitClamp_eq_zero (by linarith)
    rw [hc1, hc0, Ψ.toProd_one, MetrizableCylinder.mkPair_zero, sndComplMap_apply]
    exact Subtype.ext (complHomeomorphGluingProd_symm_inr_mkBase ψ wX' (ψ (idX p.1))).symm
  let Φ : C(E_X.compl × unitInterval, ↥((fineShapeSub ψ wX')ᶜ)) := ⟨Φfun, hΦ_cont⟩
  have hΦ_appr : ∀ (m : ℕ → E_X.compl) (s : ℕ → unitInterval) (x : E_X.ambient),
      x ∈ Set.range E_X.incl → Tendsto (fun k ↦ (m k : E_X.ambient)) atTop (𝓝 x) →
      ∃ z ∈ fineShapeSub ψ wX', ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (Φ (m (ns k), s (ns k)) : ApproachingCylinder ψ wX')) atTop (𝓝 z) := by
    intro m s x hx hm
    by_cases h1 : ∃ᶠ k in atTop, (s k : ℝ) ≤ 1 / 2
    · obtain ⟨ns₁, hns₁, hs₁⟩ := extraction_of_frequently_atTop h1
      let t₁ : ℕ → unitInterval := fun k ↦ unitClamp (2 * (s (ns₁ k) : ℝ))
      obtain ⟨y', hy', ns₂, hns₂, hy_lim⟩ :=
        Ψ.exists_subseq_tendsto_toProd t₁ hx (hm.comp hns₁.tendsto_atTop)
      refine ⟨inclCodAC ψ wX' y',
        (mem_fineShapeSub_of_toJoin_right ψ wX' (toJoin_inclCodAC ψ wX' y')).mpr hy',
        ns₁ ∘ ns₂, hns₁.comp hns₂, ?_⟩
      refine ((inclCodAC ψ wX').continuous.continuousAt.tendsto.comp hy_lim).congr fun k ↦ ?_
      dsimp only [Function.comp_apply, Φ, Φfun, ContinuousMap.coe_mk]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hs₁ (ns₂ k)) hn]; rfl
    · have hev1 : ∀ᶠ k in atTop, (1 : ℝ) / 2 < (s k : ℝ) :=
        (not_frequently.mp h1).mono fun _ ↦ lt_of_not_ge
      have hm'_lim : Tendsto (fun k ↦ (idX (m k) : E_X'.ambient)) atTop (𝓝 (idXBar x)) :=
        (idXBar.continuous.continuousAt.tendsto.comp hm).congr fun k ↦
          (restrictComplOfPreimage_apply_coe idXBar hx_pre (m k)).symm
      have hx' : idXBar x ∈ Set.range E_X'.incl := by rwa [← mem_preimage, hx_pre]
      by_cases h2 : ∃ᶠ k in atTop, (s k : ℝ) ≤ 3 / 4
      · obtain ⟨ns₁, hns₁, hs₁⟩ := extraction_of_frequently_atTop (hev1.and_frequently h2)
        let t₂ : ℕ → unitInterval := fun k ↦ unitClamp (4 * (s (ns₁ k) : ℝ) - 2)
        obtain ⟨t₀, ns₂, hns₂, ht₀⟩ := CompactSpace.tendsto_subseq t₂
        obtain ⟨y', hy', ns₃, hns₃, hy_lim⟩ := (isApproachingMap_iff _ _ ψ).mp hψ
          (fun k ↦ idX (m (ns₁ (ns₂ k)))) (idXBar x) hx'
          ((hm'_lim.comp hns₁.tendsto_atTop).comp hns₂.tendsto_atTop)
        let ns := ns₁ ∘ ns₂ ∘ ns₃
        have ht₂_pos : ∀ k, 0 < (t₂ (ns₂ (ns₃ k)) : ℝ) := fun k ↦ by
          have hs_gt : (1 : ℝ) / 2 < (s (ns k) : ℝ) := (hs₁ (ns₂ (ns₃ k))).1
          have hs_le : (s (ns k) : ℝ) ≤ 3 / 4 := (hs₁ (ns₂ (ns₃ k))).2
          dsimp only [t₂, ns, Function.comp_apply] at hs_gt hs_le ⊢
          rw [unitClamp_of_mem (by linarith) (by linarith)]
          dsimp only; linarith
        have hbr₂ : ∀ k, (Φ (m (ns k), s (ns k)) : ApproachingCylinder ψ wX') =
            mkLowerAC ψ wX' (idX (m (ns k))).1
              ⟨(t₂ (ns₂ (ns₃ k)) : ℝ) - 1, mem_Ioc.mpr
                ⟨by linarith [ht₂_pos k], by linarith [unitInterval.le_one (t₂ (ns₂ (ns₃ k)))]⟩⟩
              (ψ (idX (m (ns k)))).1
              (Or.inl ⟨(idX (m (ns k))).2, (ψ (idX (m (ns k)))).2⟩) := fun k ↦ by
          have hs_gt : (1 : ℝ) / 2 < (s (ns k) : ℝ) := (hs₁ (ns₂ (ns₃ k))).1
          have hs_le : (s (ns k) : ℝ) ≤ 3 / 4 := (hs₁ (ns₂ (ns₃ k))).2
          dsimp only [Φ, Φfun, ContinuousMap.coe_mk, ns]
          rw [ite_eq_right_iff.mpr fun hn ↦ absurd hs_gt (not_lt.mpr hn),
            ite_eq_left_iff.mpr fun hn ↦ absurd hs_le hn]
          dsimp only [br₂, ContinuousMap.coe_mk]
          have hmk : MetrizableCylinder.mkPair (f := sndComplMap)
              (idX (m ((ns₁ ∘ ns₂ ∘ ns₃) k)), ψ (idX (m ((ns₁ ∘ ns₂ ∘ ns₃) k))))
              (unitClamp (4 * (s ((ns₁ ∘ ns₂ ∘ ns₃) k) : ℝ) - 2)) =
              MetrizableCylinder.mkPair (f := sndComplMap)
                (idX (m (ns k)), ψ (idX (m (ns k)))) (t₂ (ns₂ (ns₃ k))) := rfl
          rw [hmk, MetrizableCylinder.mkPair_of_pos _ (ht₂_pos k),
            complHomeomorphGluingProd_symm_inr_mkCyl]
        have ht₀_lim : Tendsto (fun k ↦ ((t₂ (ns₂ (ns₃ k)) : unitInterval) : ℝ)) atTop
            (𝓝 (t₀ : ℝ)) :=
          (continuous_subtype_val.continuousAt.tendsto.comp ht₀).comp hns₃.tendsto_atTop
        rcases eq_or_lt_of_le t₀.2.1 with ht0 | ht_pos
        · refine ⟨inclCodAC ψ wX' y',
            (mem_fineShapeSub_of_toJoin_right ψ wX' (toJoin_inclCodAC ψ wX' y')).mpr hy',
            ns, hns₁.comp (hns₂.comp hns₃), ?_⟩
          rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_inclCodAC,
            MetrizableJoin.tendsto_right_iff_seq]
          refine ⟨?_, hy_lim.congr fun k ↦ ?_⟩
          · have hsub : Tendsto (fun k ↦ ((t₂ (ns₂ (ns₃ k)) : unitInterval) : ℝ) - 1) atTop
                (𝓝 (-1 : ℝ)) := by
              simpa [← ht0] using ht₀_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))
            exact hsub.congr fun k ↦ by
              dsimp only [Function.comp_apply]
              rw [hbr₂ k, toJoin_mkLowerAC, MetrizableJoin.coord_mid]; rfl
          · dsimp only [Function.comp_apply]
            change (ψ (idX (m (ns k)))).1 =
              (Φ (m (ns k), s (ns k)) : ApproachingCylinder ψ wX').toJoin.rightProj y'
            rw [hbr₂ k, toJoin_mkLowerAC, MetrizableJoin.rightProj_mid]
        · let c₀ : Set.Ioc (-1 : ℝ) 0 := ⟨(t₀ : ℝ) - 1, by linarith, by linarith [t₀.2.2]⟩
          refine ⟨mkLowerAC ψ wX' (idXBar x) c₀ y' (Or.inr ⟨hx', hy'⟩),
            (mkLowerAC_mem_fineShapeSub_iff ψ wX' _ _ _ _).mpr hx',
            ns, hns₁.comp (hns₂.comp hns₃), ?_⟩
          rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_mkLowerAC,
            MetrizableJoin.tendsto_mid_iff_seq]
          refine ⟨(ht₀_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).congr fun k ↦ ?_,
            ((hm'_lim.comp hns₁.tendsto_atTop).comp
              (hns₂.comp hns₃).tendsto_atTop).congr fun k ↦ ?_,
            hy_lim.congr fun k ↦ ?_⟩
          · dsimp only [Function.comp_apply]
            rw [hbr₂ k, toJoin_mkLowerAC, MetrizableJoin.coord_mid]; rfl
          · dsimp only [Function.comp_apply]
            rw [hbr₂ k, toJoin_mkLowerAC, MetrizableJoin.leftProj_mid]; rfl
          · change (ψ (idX (m (ns k)))).1 =
              (Φ (m (ns k), s (ns k)) : ApproachingCylinder ψ wX').toJoin.rightProj y'
            rw [hbr₂ k, toJoin_mkLowerAC, MetrizableJoin.rightProj_mid]
      · have hev2 : ∀ᶠ k in atTop, (3 : ℝ) / 4 < (s k : ℝ) :=
          (not_frequently.mp h2).mono fun _ ↦ lt_of_not_ge
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev1.and hev2)
        let shift : ℕ → ℕ := fun k ↦ k + N₀
        have hshift : StrictMono shift := strictMono_id.add_const N₀
        let t₃ : ℕ → unitInterval := fun k ↦ unitClamp (4 * (s (shift k) : ℝ) - 3)
        obtain ⟨t₀, ns₂, hns₂, ht₀⟩ := CompactSpace.tendsto_subseq t₃
        have ht₃_pos : ∀ k, 0 < (t₃ k : ℝ) := fun k ↦ by
          have hs_gt : (3 : ℝ) / 4 < (s (shift k) : ℝ) := (hN₀ (shift k) (Nat.le_add_left N₀ k)).2
          have hs_le : (s (shift k) : ℝ) ≤ 1 := (s (shift k)).2.2
          dsimp only [t₃]
          rw [unitClamp_of_mem (by linarith) (by linarith)]
          dsimp only; linarith
        let s₃ : ℕ → Set.Ioc (0 : ℝ) 1 := fun k ↦ ⟨(t₃ k : ℝ), ht₃_pos k, (t₃ k).2.2⟩
        have hbr₃ : ∀ k, (Φ (m (shift k), s (shift k)) : ApproachingCylinder ψ wX') =
            mkUpperAC ψ wX' (idX (m (shift k))).1 (s₃ k) := fun k ↦ by
          have hs_1 : (1 : ℝ) / 2 < (s (shift k) : ℝ) := (hN₀ (shift k) (Nat.le_add_left N₀ k)).1
          have hs_34 : (3 : ℝ) / 4 < (s (shift k) : ℝ) := (hN₀ (shift k) (Nat.le_add_left N₀ k)).2
          dsimp only [Φ, Φfun, ContinuousMap.coe_mk]
          rw [ite_eq_right_iff.mpr fun hn ↦ absurd hs_1 (not_lt.mpr hn),
            ite_eq_right_iff.mpr fun hn ↦ absurd hs_34 (not_lt.mpr hn)]
          dsimp only [br₃, ContinuousMap.coe_mk]
          rw [MetrizableCylinder.mkPair_of_pos _ (ht₃_pos k),
            complHomeomorphGluingProd_symm_inl_mkCyl]
        have ht₀_lim : Tendsto (fun k ↦ ((s₃ (ns₂ k) : Set.Ioc (0 : ℝ) 1) : ℝ)) atTop
            (𝓝 (t₀ : ℝ)) :=
          continuous_subtype_val.continuousAt.tendsto.comp ht₀
        rcases eq_or_lt_of_le t₀.2.1 with ht0 | ht_pos
        · have hs₃_lim0 :
              Tendsto (fun k ↦ iocPosToIcc (s₃ (ns₂ k))) atTop (𝓝 (0 : unitInterval)) :=
            tendsto_subtype_rng.mpr (by simpa [← ht0] using ht₀_lim)
          let q : ℕ → E_X'.compl := fun k ↦
            ⟨wX'.homotopy ((idX (m (shift (ns₂ k)))).1, iocPosToIcc (s₃ (ns₂ k))),
              wX'.notMem_of_pos _ _ (mem_Ioc.mp (s₃ (ns₂ k)).2).1⟩
          have hq_lim : Tendsto (fun k ↦ (q k : E_X'.ambient)) atTop (𝓝 (idXBar x)) := by
            have hp : Tendsto (fun k ↦ ((idX (m (shift (ns₂ k)))).1, iocPosToIcc (s₃ (ns₂ k))))
                atTop (𝓝 (idXBar x, (0 : unitInterval))) := by
              rw [nhds_prod_eq]
              exact ((hm'_lim.comp hshift.tendsto_atTop).comp hns₂.tendsto_atTop).prodMk hs₃_lim0
            have hq1 := wX'.homotopy.continuous.continuousAt.tendsto.comp hp
            rw [wX'.apply_zero (idXBar x)] at hq1
            exact hq1.congr fun _ ↦ rfl
          obtain ⟨y', hy', ns₃, hns₃, hy_lim⟩ :=
            (isApproachingMap_iff _ _ ψ).mp hψ q (idXBar x) hx' hq_lim
          let ns := shift ∘ ns₂ ∘ ns₃
          refine ⟨mkLowerAC ψ wX' (idXBar x) ⟨0, by norm_num, le_rfl⟩ y' (Or.inr ⟨hx', hy'⟩),
            (mkLowerAC_mem_fineShapeSub_iff ψ wX' _ _ _ _).mpr hx',
            ns, hshift.comp (hns₂.comp hns₃), ?_⟩
          rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_mkLowerAC,
            MetrizableJoin.tendsto_mid_iff_seq]
          have hs_lt1 : ∀ᶠ k in atTop, (s₃ (ns₂ (ns₃ k))).1 < 1 :=
            (ht₀_lim.comp hns₃.tendsto_atTop).eventually
              (Iio_mem_nhds (by rw [← ht0]; norm_num : (t₀ : ℝ) < 1))
          have h0_lim : Tendsto (fun k ↦ ((s₃ (ns₂ (ns₃ k)) : Set.Ioc (0 : ℝ) 1) : ℝ))
              atTop (𝓝 (0 : ℝ)) := by
            rw [← ht0] at ht₀_lim
            exact (ht₀_lim.comp hns₃.tendsto_atTop).congr fun _ ↦ rfl
          refine ⟨?_, ?_, ?_⟩
          · exact h0_lim.congr fun k ↦ by
              dsimp only [Function.comp_apply, ns]
              rw [hbr₃ (ns₂ (ns₃ k)), toJoin_mkUpperAC_coord]
          · exact (((hm'_lim.comp hshift.tendsto_atTop).comp hns₂.tendsto_atTop).comp
                hns₃.tendsto_atTop).congr fun k ↦ by
              dsimp only [Function.comp_apply, ns]
              rw [hbr₃ (ns₂ (ns₃ k)), toJoin_mkUpperAC_leftProj]
          · exact hy_lim.congr' (hs_lt1.mono fun k hk ↦ by
              dsimp only [Function.comp_apply, ns]
              rw [hbr₃ (ns₂ (ns₃ k)), toJoin_mkUpperAC_of_lt ψ wX' _ hk,
                MetrizableJoin.rightProj_mid])
        · let s₀ : Set.Ioc (0 : ℝ) 1 := ⟨t₀.1, ht_pos, t₀.2.2⟩
          refine ⟨mkUpperAC ψ wX' (idXBar x) s₀,
            (mkUpperAC_mem_fineShapeSub_iff ψ wX' _ _).mpr hx',
            shift ∘ ns₂, hshift.comp hns₂, ?_⟩
          have hpair : Tendsto (fun k ↦ ((idX (m (shift (ns₂ k)))).1, s₃ (ns₂ k))) atTop
              (𝓝 (idXBar x, s₀)) := by
            rw [nhds_prod_eq]
            exact ((hm'_lim.comp hshift.tendsto_atTop).comp hns₂.tendsto_atTop).prodMk
              (tendsto_subtype_rng.mpr ht₀_lim)
          have hup : Tendsto
              (fun k ↦ ((upperHalfHomeomorph ψ wX').symm
                ((idX (m (shift (ns₂ k)))).1, s₃ (ns₂ k))).1)
              atTop (𝓝 ((upperHalfHomeomorph ψ wX').symm (idXBar x, s₀)).1) :=
            (continuous_subtype_val.comp
              (upperHalfHomeomorph ψ wX').symm.continuous).continuousAt.tendsto.comp hpair
          rw [coe_upperHalfHomeomorph_symm_apply] at hup
          exact hup.congr fun k ↦ by
            dsimp only [Function.comp_apply]
            rw [coe_upperHalfHomeomorph_symm_apply, hbr₃ (ns₂ k)]
  refine (approachingHomotopic_iff _ _).mpr ⟨(ApproachingHomotopy.ofProd Φ hΦ_appr ?_ ?_).symm⟩
  · intro m
    apply Subtype.ext
    dsimp only [Φ, Φfun, ContinuousMap.coe_mk]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 2) hn]
    dsimp only [br₁, ContinuousMap.coe_mk]
    rw [show unitClamp (2 * ((0 : unitInterval) : ℝ)) = 0 from unitClamp_eq_zero (by norm_num),
      Ψ.toProd_zero]
    exact (congrArg (inclCodAC ψ wX') (restrictComplOfPreimage_apply_coe idYBar hy_pre (φ m))).trans
      (restrictComplOfPreimage_apply_coe jBar' hj_pre' (φ m)).symm
  · intro m
    apply Subtype.ext
    dsimp only [Φ, Φfun, ContinuousMap.coe_mk]
    have hnot1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    have hnot2 : ¬ ((1 : unitInterval) : ℝ) ≤ 3 / 4 := by norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
    dsimp only [br₃, ContinuousMap.coe_mk]
    rw [show unitClamp (4 * ((1 : unitInterval) : ℝ) - 3) = 1 from unitClamp_eq_one (by norm_num),
      MetrizableCylinder.mkPair_one, complHomeomorphGluingProd_symm_inl_mkTop]
    exact (congrArg (inclDomAC ψ wX') (restrictComplOfPreimage_apply_coe idXBar hx_pre m)).trans
      (restrictComplOfPreimage_apply_coe vBar' hv_pre' m).symm

private noncomputable def ambientArEmbedding_fineShapeCylinder {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl))
    (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    AmbientArEmbedding (FineShapeCylinder φ w) where
  ambient := ApproachingCylinder φ w
  isAr := isAbsoluteRetract_approachingCylinder E_X.isAr E_Y.isAr E_Y.negligible φ w
  incl := ⟨FineShapeCylinder.toAC, FineShapeCylinder.isEmbedding_toAC.continuous⟩
  isClosedEmbedding_incl :=
    ⟨FineShapeCylinder.isEmbedding_toAC, by
      change IsClosed (Set.range (FineShapeCylinder.toAC (φ := φ) (w := w)))
      rw [FineShapeCylinder.range_toAC]
      exact isClosed_fineShapeSub φ w E_Y.negligible.isClosed⟩
  negligible := by
    change IsDeformationNegligible (Set.range (FineShapeCylinder.toAC (φ := φ) (w := w)))
    rw [FineShapeCylinder.range_toAC]
    exact isDeformationNegligible_fineShapeSub φ w E_Y.negligible

private def toEmbFCAmbient {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl)) (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    C(ApproachingCylinder φ w, (ambientArEmbedding_fineShapeCylinder E_X E_Y φ w).ambient) :=
  ⟨id, continuous_id⟩

private lemma preimage_toEmbFCAmbient_range {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl)) (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    toEmbFCAmbient E_X E_Y φ w ⁻¹'
        Set.range (ambientArEmbedding_fineShapeCylinder E_X E_Y φ w).incl =
      fineShapeSub φ w := by
  ext z
  change z ∈ Set.range (FineShapeCylinder.toAC (φ := φ) (w := w)) ↔ z ∈ fineShapeSub φ w
  rw [FineShapeCylinder.range_toAC]

private lemma preimage_toEmb_inclDomAC {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl)) (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    (toEmbFCAmbient E_X E_Y φ w).comp (inclDomAC φ w) ⁻¹'
        Set.range (ambientArEmbedding_fineShapeCylinder E_X E_Y φ w).incl =
      Set.range E_X.incl := by
  rw [ContinuousMap.coe_comp, Set.preimage_comp, preimage_toEmbFCAmbient_range,
    preimage_inclDomAC_fineShapeSub]

private lemma preimage_toEmb_inclCodAC {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl)) (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    (toEmbFCAmbient E_X E_Y φ w).comp (inclCodAC φ w) ⁻¹'
        Set.range (ambientArEmbedding_fineShapeCylinder E_X E_Y φ w).incl =
      Set.range E_Y.incl := by
  rw [ContinuousMap.coe_comp, Set.preimage_comp, preimage_toEmbFCAmbient_range,
    preimage_inclCodAC_fineShapeSub]

private def fineShapeComplEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl)) (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    ↥((fineShapeSub φ w)ᶜ) ≃ₜ (ambientArEmbedding_fineShapeCylinder E_X E_Y φ w).compl where
  toFun z := ⟨toEmbFCAmbient E_X E_Y φ w z.1, fun hz ↦ z.2 <| by
    change z.1 ∈ Set.range (FineShapeCylinder.toAC (φ := φ) (w := w)) at hz
    rwa [FineShapeCylinder.range_toAC] at hz⟩
  invFun z := ⟨z.1, fun hz ↦ z.2 <| by
    change z.1 ∈ Set.range (FineShapeCylinder.toAC (φ := φ) (w := w))
    rwa [FineShapeCylinder.range_toAC]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((toEmbFCAmbient E_X E_Y φ w).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

private lemma fineShapeComplEquiv_symm_eq_of_eq {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl)) (w : AdditiveNegligibleWitness (Set.range E_X.incl))
    (z : (ambientArEmbedding_fineShapeCylinder E_X E_Y φ w).compl)
    (y : ↥((fineShapeSub φ w)ᶜ))
    (hy : (z : (ambientArEmbedding_fineShapeCylinder E_X E_Y φ w).ambient) =
      toEmbFCAmbient E_X E_Y φ w y.1) :
    (fineShapeComplEquiv E_X E_Y φ w).symm z = y := by
  apply (fineShapeComplEquiv E_X E_Y φ w).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext hy

private lemma restrictComplOfPreimage_comp_eq {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {S : Set A} {T : Set B} {U : Set C}
    (g : ContinuousMap B C) (f : ContinuousMap A B)
    (hg : g ⁻¹' U = T) (hf : f ⁻¹' T = S) (hgf : g.comp f ⁻¹' U = S) :
    (restrictComplOfPreimage g hg).comp (restrictComplOfPreimage f hf) =
      restrictComplOfPreimage (g.comp f) hgf := by
  ext1 a; apply Subtype.ext
  exact (restrictComplOfPreimage_apply_coe g hg _).trans
    ((congrArg g (restrictComplOfPreimage_apply_coe f hf a)).trans
      (restrictComplOfPreimage_apply_coe (g.comp f) hgf a).symm)

private lemma approachingHomotopic_inclDomAC_inclCodAC_emb {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl))
    (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ)
    (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    let t := toEmbFCAmbient E_X E_Y φ w
    ApproachingHomotopic
      (restrictComplOfPreimage (t.comp (inclDomAC φ w)) (preimage_toEmb_inclDomAC E_X E_Y φ w))
      ((restrictComplOfPreimage (t.comp (inclCodAC φ w))
        (preimage_toEmb_inclCodAC E_X E_Y φ w)).comp φ) := by
  intro t
  let embFC := ambientArEmbedding_fineShapeCylinder E_X E_Y φ w
  let hpre_dom := preimage_toEmb_inclDomAC E_X E_Y φ w
  let hpre_cod := preimage_toEmb_inclCodAC E_X E_Y φ w
  let eCompl := fineShapeComplEquiv E_X E_Y φ w
  let domCompl : C(E_X.compl, ↥((fineShapeSub φ w)ᶜ)) :=
    ⟨fun m ↦ ⟨inclDomAC φ w m.1, mem_compl_fineShapeSub_of_inclDomAC φ w m.2⟩,
      ((inclDomAC φ w).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let Φ : C(E_X.compl × unitInterval, embFC.compl) :=
    (eCompl : C(↥((fineShapeSub φ w)ᶜ), embFC.compl)).comp
      ((acRetractDeform φ w).comp (domCompl.prodMap (ContinuousMap.id unitInterval)))
  refine (approachingHomotopic_iff _ _).mpr ⟨ApproachingHomotopy.ofProd Φ ?_ ?_ ?_⟩
  · intro m t₀ x hx hm
    have hu_lim : Tendsto (fun k ↦ (domCompl (m k) : ApproachingCylinder φ w)) atTop
        (𝓝 (inclDomAC φ w x)) :=
      (inclDomAC φ w).continuous.continuousAt.tendsto.comp hm
    have hx_fc : inclDomAC φ w x ∈ fineShapeSub φ w :=
      (mem_fineShapeSub_of_toJoin_left φ w (toJoin_inclDomAC φ w x)).mpr hx
    obtain ⟨z₁, hz₁, ns, hns, hlim⟩ := ((isApproachingMap_comp_complProdUnivHomeomorph_symm_iff
      (acRetractDeform φ w)).mp (isApproachingMap_acRetractDeform φ w hφ))
      (fun k ↦ domCompl (m k)) t₀ (inclDomAC φ w x) hx_fc hu_lim
    refine ⟨t z₁, ?_, ns, hns, (t.continuous.continuousAt.tendsto.comp hlim).congr fun _ ↦ rfl⟩
    change z₁ ∈ Set.range (FineShapeCylinder.toAC (φ := φ) (w := w))
    rwa [FineShapeCylinder.range_toAC]
  · intro m
    exact Subtype.ext <|
      (congrArg t (congrArg Subtype.val (acRetractDeform_zero φ w (domCompl m)))).trans
        (restrictComplOfPreimage_apply_coe (t.comp (inclDomAC φ w)) hpre_dom m).symm
  · intro m
    exact Subtype.ext <| (congrArg t (acRetractDeform_inclDomAC_one φ w m)).trans
      (restrictComplOfPreimage_apply_coe (t.comp (inclCodAC φ w)) hpre_cod (φ m)).symm

private lemma functorT_rep_indep {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] {r₁ r₂ : FineShapeRep X Y}
    (w₁ : AdditiveNegligibleWitness (Set.range r₁.domEmb.incl))
    (w₂ : AdditiveNegligibleWitness (Set.range r₂.domEmb.incl))
    (hY₁ : IsAdditiveDeformationNegligible (Set.range r₁.codEmb.incl))
    (hr : SameFineShapeClass r₁ r₂) :
    locFrac (X := MetrizableCat.mkObj X) (Y := MetrizableCat.mkObj Y)
        (Z := MetrizableCat.mkObj (FineShapeCylinder r₁.map w₁))
        (inclDomFC_emb r₁.domEmb r₁.codEmb r₁.map w₁)
        (inclCodFC_emb r₁.domEmb r₁.codEmb r₁.map w₁)
        (isFdrEmbedding_inclCodFC_emb r₁.domEmb r₁.codEmb r₁.map r₁.approaching w₁) =
      locFrac (X := MetrizableCat.mkObj X) (Y := MetrizableCat.mkObj Y)
        (Z := MetrizableCat.mkObj (FineShapeCylinder r₂.map w₂))
        (inclDomFC_emb r₂.domEmb r₂.codEmb r₂.map w₂)
        (inclCodFC_emb r₂.domEmb r₂.codEmb r₂.map w₂)
        (isFdrEmbedding_inclCodFC_emb r₂.domEmb r₂.codEmb r₂.map r₂.approaching w₂) := by
  obtain ⟨idXBar, idYBar, hx_pre, hy_pre, hx_ext, hy_ext, hΨ⟩ :=
    (sameFineShapeClass_iff r₁ r₂).mp hr
  obtain ⟨Ψ⟩ := (approachingHomotopic_iff _ _).mp hΨ
  let embFC₂ := ambientArEmbedding_fineShapeCylinder r₂.domEmb r₂.codEmb r₂.map w₂
  let t₂ := toEmbFCAmbient r₂.domEmb r₂.codEmb r₂.map w₂
  let vBar' : C(r₁.domEmb.ambient, embFC₂.ambient) := t₂.comp ((inclDomAC r₂.map w₂).comp idXBar)
  let jBar' : C(r₁.codEmb.ambient, embFC₂.ambient) := t₂.comp ((inclCodAC r₂.map w₂).comp idYBar)
  have hv_pre0 : (inclDomAC r₂.map w₂).comp idXBar ⁻¹' fineShapeSub r₂.map w₂ =
      Set.range r₁.domEmb.incl := by
    rw [ContinuousMap.coe_comp, Set.preimage_comp, preimage_inclDomAC_fineShapeSub, hx_pre]
  have hj_pre0 : (inclCodAC r₂.map w₂).comp idYBar ⁻¹' fineShapeSub r₂.map w₂ =
      Set.range r₁.codEmb.incl := by
    rw [ContinuousMap.coe_comp, Set.preimage_comp, preimage_inclCodAC_fineShapeSub, hy_pre]
  have hv_pre' : vBar' ⁻¹' Set.range embFC₂.incl = Set.range r₁.domEmb.incl := by
    dsimp only [vBar']
    rw [ContinuousMap.coe_comp, Set.preimage_comp, preimage_toEmbFCAmbient_range, hv_pre0]
  have hj_pre' : jBar' ⁻¹' Set.range embFC₂.incl = Set.range r₁.codEmb.incl := by
    dsimp only [jBar']
    rw [ContinuousMap.coe_comp, Set.preimage_comp, preimage_toEmbFCAmbient_range, hj_pre0]
  have hhom := functorT_rep_indep_homotopy r₁.domEmb r₂.domEmb r₁.codEmb r₂.codEmb w₂
    r₂.approaching idXBar hx_pre idYBar hy_pre Ψ
  have hhom' : ApproachingHomotopic (restrictComplOfPreimage vBar' hv_pre')
      ((restrictComplOfPreimage jBar' hj_pre').comp r₁.map) := by
    rw [approachingHomotopic_iff] at hhom ⊢
    obtain ⟨H⟩ := hhom
    let eCompl := fineShapeComplEquiv r₂.domEmb r₂.codEmb r₂.map w₂
    have he_appr : IsApproachingMap (fineShapeSub r₂.map w₂) (Set.range embFC₂.incl)
        (eCompl : C(↥((fineShapeSub r₂.map w₂)ᶜ), embFC₂.compl)) := by
      have h_eq : (eCompl : C(↥((fineShapeSub r₂.map w₂)ᶜ), embFC₂.compl)) =
          restrictComplOfPreimage t₂ (preimage_toEmbFCAmbient_range _ _ _ _) := by
        ext1 z; exact Subtype.ext (restrictComplOfPreimage_apply_coe _ _ z).symm
      rw [h_eq]
      exact isApproachingMap_restrictComplOfPreimage t₂ (preimage_toEmbFCAmbient_range _ _ _ _)
    have hL : (eCompl : C(↥((fineShapeSub r₂.map w₂)ᶜ), embFC₂.compl)).comp
        (restrictComplOfPreimage ((inclDomAC r₂.map w₂).comp idXBar) hv_pre0) =
        restrictComplOfPreimage vBar' hv_pre' := by
      ext1 m; apply Subtype.ext
      exact (congrArg t₂ (restrictComplOfPreimage_apply_coe _ hv_pre0 m)).trans
        (restrictComplOfPreimage_apply_coe vBar' hv_pre' m).symm
    have hR : (eCompl : C(↥((fineShapeSub r₂.map w₂)ᶜ), embFC₂.compl)).comp
        (restrictComplOfPreimage ((inclCodAC r₂.map w₂).comp idYBar) hj_pre0) =
        restrictComplOfPreimage jBar' hj_pre' := by
      ext1 n; apply Subtype.ext
      exact (congrArg t₂ (restrictComplOfPreimage_apply_coe _ hj_pre0 n)).trans
        (restrictComplOfPreimage_apply_coe jBar' hj_pre' n).symm
    have hH := H.compLeft he_appr
    rw [hL, ← ContinuousMap.comp_assoc, hR] at hH
    exact ⟨hH⟩
  have hfeq := fraction_equiv_ambient r₁.domEmb r₁.codEmb embFC₂ w₁ hY₁ r₁.map r₁.approaching
    (inclDomFC_emb r₂.domEmb r₂.codEmb r₂.map w₂)
    (inclCodFC_emb r₂.domEmb r₂.codEmb r₂.map w₂)
    (fdrClass_of_isFdrEmbedding
      (isFdrEmbedding_inclCodFC_emb r₂.domEmb r₂.codEmb r₂.map r₂.approaching w₂))
    vBar' hv_pre' (fun x ↦ by
      dsimp only [vBar', ContinuousMap.comp_apply]; rw [hx_ext x]
      have hux := congrArg Subtype.val (inclDomFC_emb_apply r₂.domEmb r₂.codEmb r₂.map w₂ x).symm
      rw [(coe_inclDomFC r₂.map w₂ _).symm.trans hux]; rfl)
    jBar' hj_pre' (fun y ↦ by
      dsimp only [jBar', ContinuousMap.comp_apply]; rw [hy_ext y]
      have hjy := congrArg Subtype.val (inclCodFC_emb_apply r₂.domEmb r₂.codEmb r₂.map w₂ y).symm
      rw [(coe_inclCodFC r₂.map w₂ _).symm.trans hjy]; rfl)
    hhom'
  rw [locFracOfClass_of_isFdrEmbedding] at hfeq; exact hfeq.symm

private noncomputable def stdAddEmb (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    AmbientArEmbedding X :=
  Classical.choose (AmbientArEmbedding.exists_additive X)

private lemma stdAddEmb_additive (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    IsAdditiveDeformationNegligible (Set.range (stdAddEmb X).incl) :=
  Classical.choose_spec (AmbientArEmbedding.exists_additive X)

private noncomputable def stdAddWitness (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    AdditiveNegligibleWitness (Set.range (stdAddEmb X).incl) :=
  AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible (stdAddEmb_additive X)

private noncomputable def functorTMap {X Y : FineShapeCat.{u}} (c : X ⟶ Y) :
    toFdrLocalization.obj (toHomotopyCat.obj X.as) ⟶
      toFdrLocalization.obj (toHomotopyCat.obj Y.as) :=
  let hex := exists_rep_with_ambient c (stdAddEmb X.obj) (stdAddEmb Y.obj)
  locFrac (X := X.as) (Y := Y.as)
    (Z := MetrizableCat.mkObj (FineShapeCylinder hex.choose (stdAddWitness X.obj)))
    (inclDomFC_emb (stdAddEmb X.obj) (stdAddEmb Y.obj) hex.choose (stdAddWitness X.obj))
    (inclCodFC_emb (stdAddEmb X.obj) (stdAddEmb Y.obj) hex.choose (stdAddWitness X.obj))
    (isFdrEmbedding_inclCodFC_emb (stdAddEmb X.obj) (stdAddEmb Y.obj) hex.choose
      hex.choose_spec.choose (stdAddWitness X.obj))

private lemma functorTMap_eq_locFrac_cat {X Y : FineShapeCat.{u}}
    (E_X : AmbientArEmbedding X.obj) (E_Y : AmbientArEmbedding Y.obj)
    (wX : AdditiveNegligibleWitness (Set.range E_X.incl))
    (φ : C(E_X.compl, E_Y.compl))
    (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ)
    (c : X ⟶ Y) (hc : c = FineShapeHom.mk ⟨E_X, E_Y, φ, hφ⟩) :
    functorTMap c =
      locFrac (X := X.as) (Y := Y.as)
        (Z := MetrizableCat.mkObj (FineShapeCylinder φ wX))
        (inclDomFC_emb E_X E_Y φ wX) (inclCodFC_emb E_X E_Y φ wX)
        (isFdrEmbedding_inclCodFC_emb E_X E_Y φ hφ wX) := by
  subst hc
  dsimp only [functorTMap]
  set hex := exists_rep_with_ambient (FineShapeHom.mk ⟨E_X, E_Y, φ, hφ⟩)
    (stdAddEmb X.obj) (stdAddEmb Y.obj)
  have hsame : SameFineShapeClass ⟨stdAddEmb X.obj, stdAddEmb Y.obj, hex.choose,
      hex.choose_spec.choose⟩ ⟨E_X, E_Y, φ, hφ⟩ :=
    FineShapeHom.mk_eq_mk_iff.mp hex.choose_spec.choose_spec
  exact functorT_rep_indep (stdAddWitness X.obj) wX (stdAddEmb_additive Y.obj) hsame

private lemma functorTMap_id (X : FineShapeCat.{u}) :
    functorTMap (𝟙 X) = 𝟙 (toFdrLocalization.obj (toHomotopyCat.obj X.as)) := by
  let E := stdAddEmb X.obj
  let w := stdAddWitness X.obj
  let φ := ContinuousMap.id E.compl
  have hφ : IsApproachingMap (Set.range E.incl) (Set.range E.incl) φ :=
    isApproachingMap_id (Set.range E.incl)
  have hid : (𝟙 X : X ⟶ X) = FineShapeHom.mk ⟨E, E, φ, hφ⟩ :=
    (FineShapeCat.id_eq X).trans (FineShapeHom.mk_id_compl E).symm
  rw [functorTMap_eq_locFrac_cat E E w φ hφ (𝟙 X) hid]
  have hext : ExtendsOnSubspace (Set.range E.incl) φ (Set.range E.incl)
      (ContinuousMap.id ↥(Set.range E.incl)) := by
    rw [extendsOnSubspace_iff]
    exact ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hhom_sub := homotopic_inclCodFC_comp_inclDomFC φ w
    (ContinuousMap.id ↥(Set.range E.incl)) hext
  let eX : X.obj ≃ₜ ↥(Set.range E.incl) := E.isClosedEmbedding_incl.isEmbedding.toHomeomorph
  have hhom : ContinuousMap.Homotopic (inclCodFC_emb E E φ w) (inclDomFC_emb E E φ w) := by
    have h1 := hhom_sub.comp (ContinuousMap.Homotopic.refl (eX : C(X.obj, ↥(Set.range E.incl))))
    rwa [show ((inclCodFC φ w).comp (ContinuousMap.id _)).comp
        (eX : C(X.obj, ↥(Set.range E.incl))) = inclCodFC_emb E E φ w from by
      ext y; dsimp [ContinuousMap.comp_apply]; rw [inclCodFC_emb_apply]; rfl,
      show (inclDomFC φ w).comp (eX : C(X.obj, ↥(Set.range E.incl))) =
        inclDomFC_emb E E φ w from by
      ext x; dsimp [ContinuousMap.comp_apply]; rw [inclDomFC_emb_apply]; rfl] at h1
  have hi := isFdrEmbedding_inclCodFC_emb E E φ hφ w
  have hid_eq : locFrac (X := X.as) (Y := X.as) (Z := MetrizableCat.mkObj (FineShapeCylinder φ w))
        (inclDomFC_emb E E φ w) (inclCodFC_emb E E φ w) hi =
      locFrac (X := X.as) (Y := X.as) (Z := X.as)
        (ContinuousMap.id X.obj) (ContinuousMap.id X.obj) (isFdrEmbedding_id X.obj) :=
    locFrac_eq_of_homotopic (X := X.as) (Y := X.as)
      (Z := MetrizableCat.mkObj (FineShapeCylinder φ w)) (W := X.as)
      (P := MetrizableCat.mkObj (FineShapeCylinder φ w)) hi (isFdrEmbedding_id X.obj)
      (ContinuousMap.id (FineShapeCylinder φ w)) (inclCodFC_emb E E φ w)
      (by rw [ContinuousMap.id_comp, ContinuousMap.comp_id]; exact hhom.symm)
      (by rw [ContinuousMap.id_comp, ContinuousMap.comp_id])
      (fdrClass_of_isFdrEmbedding (X := X.as) (Y := MetrizableCat.mkObj (FineShapeCylinder φ w))
        (i := (ContinuousMap.id _).comp (inclCodFC_emb E E φ w))
        (by rw [ContinuousMap.id_comp]; exact hi))
  rw [hid_eq, locFrac_def]
  change MorphismProperty.LeftFraction.Localization.homMk _ =
    toFdrLocalization.map (𝟙 (toHomotopyCat.obj X.as))
  rw [toFdrLocalization_map]
  apply MorphismProperty.LeftFraction.Localization.homMk_eq_of_leftFractionRel
  refine ⟨toHomotopyCat.obj X.as, 𝟙 _, 𝟙 _, ?_, ?_, ?_⟩
  · dsimp [MorphismProperty.LeftFraction.ofHom]; simp
  · dsimp [MorphismProperty.LeftFraction.ofHom]; simp
  · simpa using fdrClass.{u}.id_mem _

private noncomputable def retractN {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) :
    C(↥((fineShapeSub φ w)ᶜ), ↥(Yᶜ)) :=
  (ClosedGluing.lift
    (i₁ := MetrizableCylinder.mkBase (f := graphMap φ))
    (i₂ := MetrizableCylinder.mkTop (f := sndComplMap))
    ⟨fun c ↦ (MetrizableCylinder.proj (graphMap φ) c).2,
      continuous_snd.comp (MetrizableCylinder.proj (graphMap φ)).continuous⟩
    (MetrizableCylinder.proj (sndComplMap (X := X) (Y := Y)))
    (fun p ↦ by
      simp only [ContinuousMap.coe_mk, MetrizableCylinder.proj_mkBase,
        MetrizableCylinder.proj_mkTop, sndComplMap_apply])).comp
    ⟨fun z ↦ complHomeomorphGluingProd φ w z, (complHomeomorphGluingProd φ w).continuous⟩

private lemma retractN_inclDomAC {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) (m : ↥(Xᶜ)) :
    retractN φ w ⟨inclDomAC φ w m.1, mem_compl_fineShapeSub_of_inclDomAC φ w m.2⟩ = φ m := by
  have he : complHomeomorphGluingProd φ w
      ⟨inclDomAC φ w m.1, mem_compl_fineShapeSub_of_inclDomAC φ w m.2⟩ =
      ClosedGluing.inl (MetrizableCylinder.mkTop (f := graphMap φ) m) := by
    apply (complHomeomorphGluingProd φ w).symm.injective
    rw [(complHomeomorphGluingProd φ w).symm_apply_apply]
    exact Subtype.ext (complHomeomorphGluingProd_symm_inl_mkTop φ w m).symm
  dsimp only [retractN, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [he, ClosedGluing.lift_inl]
  simp [MetrizableCylinder.proj_mkTop, graphMap_apply]

private lemma retractN_mkUpperAC {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1) :
    retractN φ w ⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩ = φ m := by
  have he : complHomeomorphGluingProd φ w
      ⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩ =
      ClosedGluing.inl (MetrizableCylinder.mkCyl (f := graphMap φ) m s) := by
    apply (complHomeomorphGluingProd φ w).symm.injective
    rw [(complHomeomorphGluingProd φ w).symm_apply_apply]
    exact Subtype.ext (complHomeomorphGluingProd_symm_inl_mkCyl φ w m s).symm
  dsimp only [retractN, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [he, ClosedGluing.lift_inl]
  simp [MetrizableCylinder.proj_mkCyl, graphMap_apply]

private lemma retractN_inclCodAC {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) (n : ↥(Yᶜ)) :
    retractN φ w ⟨inclCodAC φ w n.1, mem_compl_fineShapeSub_of_inclCodAC φ w n.2⟩ = n := by
  have he : complHomeomorphGluingProd φ w
      ⟨inclCodAC φ w n.1, mem_compl_fineShapeSub_of_inclCodAC φ w n.2⟩ =
      ClosedGluing.inr (MetrizableCylinder.mkBase (f := sndComplMap) n) := by
    apply (complHomeomorphGluingProd φ w).symm.injective
    rw [(complHomeomorphGluingProd φ w).symm_apply_apply]
    exact Subtype.ext (complHomeomorphGluingProd_symm_inr_mkBase φ w n).symm
  dsimp only [retractN, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [he, ClosedGluing.lift_inr]
  simp [MetrizableCylinder.proj_mkBase]

private lemma retractN_mkLowerAC {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    (m : ↥(Xᶜ)) (s : Set.Ioc (-1 : ℝ) 0) (n : ↥(Yᶜ)) :
    retractN φ w ⟨mkLowerAC φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
      mem_compl_fineShapeSub_of_mkLower φ w m s n⟩ = n := by
  have he : complHomeomorphGluingProd φ w
      ⟨mkLowerAC φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w m s n⟩ =
      ClosedGluing.inr (MetrizableCylinder.mkCyl (f := sndComplMap) (m, n)
        ⟨s.1 + 1, by linarith [(mem_Ioc.mp s.2).1], by linarith [(mem_Ioc.mp s.2).2]⟩) := by
    apply (complHomeomorphGluingProd φ w).symm.injective
    rw [(complHomeomorphGluingProd φ w).symm_apply_apply]
    refine Subtype.ext ?_
    rw [complHomeomorphGluingProd_symm_inr_mkCyl]
    apply ApproachingCylinder.ext
    rw [toJoin_mkLowerAC, toJoin_mkLowerAC]
    congr 1; ext; dsimp; ring
  dsimp only [retractN, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [he, ClosedGluing.lift_inr]
  simp [MetrizableCylinder.proj_mkCyl, sndComplMap_apply]

private lemma retractN_nonpos_coe {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    {z : ↥((fineShapeSub φ w)ᶜ)} (hz : z.1.toJoin.coord ≤ 0) (y₀ : N) :
    (retractN φ w z : N) = z.1.toJoin.rightProj y₀ := by
  rcases (mem_compl_fineShapeSub_iff φ w).mp z.2 with
    ⟨m, _, h⟩ | ⟨n, hn, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, h⟩
  · exfalso; rw [h, MetrizableJoin.coord_left] at hz; linarith
  · have hz_eq : z = ⟨inclCodAC φ w n, mem_compl_fineShapeSub_of_inclCodAC φ w hn⟩ :=
      Subtype.ext (ApproachingCylinder.ext (h.trans (toJoin_inclCodAC φ w n).symm))
    subst hz_eq
    rw [retractN_inclCodAC φ w ⟨n, hn⟩, toJoin_inclCodAC, MetrizableJoin.rightProj_right]
  · exfalso; rw [h, MetrizableJoin.coord_mid] at hz
    have hpos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := (mem_Ioo.mp s.2).1
    linarith
  · have hz_eq : z = ⟨mkLowerAC φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w m s n⟩ :=
      Subtype.ext (ApproachingCylinder.ext (h.trans (toJoin_mkLowerAC φ w _ _ _ _).symm))
    subst hz_eq
    rw [retractN_mkLowerAC φ w m s n, toJoin_mkLowerAC, MetrizableJoin.rightProj_mid]

private lemma exists_mkUpper_of_coord_pos' {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {X : Set M} {Y : Set N} {φ : C(↥(Xᶜ), ↥(Yᶜ))} {w : AdditiveNegligibleWitness X}
    {z : ↥((fineShapeSub φ w)ᶜ)} (hz : 0 < z.1.toJoin.coord) :
    ∃ (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1),
      z = ⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩ := by
  rcases (mem_compl_fineShapeSub_iff φ w).mp z.2 with
    ⟨m, hm, h⟩ | ⟨_, _, h⟩ | ⟨m, s, h⟩ | ⟨_, s, _, h⟩
  · exact ⟨⟨m, hm⟩, ⟨1, zero_lt_one, le_rfl⟩,
      Subtype.ext (ApproachingCylinder.ext (h.trans (toJoin_mkUpperAC_one φ w m).symm))⟩
  · exfalso; rw [h, MetrizableJoin.coord_right] at hz; linarith
  · refine ⟨m, ⟨s.1, (mem_Ioo.mp s.2).1, (mem_Ioo.mp s.2).2.le⟩,
      Subtype.ext (ApproachingCylinder.ext ?_)⟩
    rw [toJoin_mkUpperAC_of_lt φ w m.1 (mem_Ioo.mp s.2).2, h]; rfl
  · exfalso; rw [h, MetrizableJoin.coord_mid, coe_iocNegToIoo] at hz
    linarith [(mem_Ioc.mp s.2).2]

private lemma isApproachingMap_retractN {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (hφ : IsApproachingMap X Y φ) (w : AdditiveNegligibleWitness X) :
    IsApproachingMap (fineShapeSub φ w) Y (retractN φ w) := by
  rw [isApproachingMap_iff]
  intro u z₀ hz₀ hu
  have hjoin := ApproachingCylinder.isEmbedding_toJoin.continuous.continuousAt.tendsto.comp hu
  have upper_case : ∀ {x : M} (_ : x ∈ X) (ns₀ : ℕ → ℕ) (_ : StrictMono ns₀)
      (_ : ∀ k, 0 < (u (ns₀ k)).1.toJoin.coord)
      (_ : Tendsto (fun k ↦ (u (ns₀ k)).1.toJoin.leftProj x) atTop (𝓝 x)),
      ∃ y ∈ Y, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (retractN φ w (u (ns k)) : N)) atTop (𝓝 y) := by
    intro x hx ns₀ hns₀ hpos hm_lim
    have hex : ∀ k, ∃ (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1),
        u (ns₀ k) = ⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩ :=
      fun k ↦ exists_mkUpper_of_coord_pos' (hpos k)
    choose mSeq sSeq hSeq using hex
    have hm' : Tendsto (fun k ↦ (mSeq k : M)) atTop (𝓝 x) :=
      hm_lim.congr fun k ↦ by rw [hSeq k, toJoin_mkUpperAC_leftProj]
    obtain ⟨y, hy, ns₁, hns₁, hy_lim⟩ := (isApproachingMap_iff X Y φ).mp hφ mSeq x hx hm'
    refine ⟨y, hy, ns₀ ∘ ns₁, hns₀.comp hns₁, hy_lim.congr fun k ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [hSeq (ns₁ k), retractN_mkUpperAC]
  rcases (mem_fineShapeSub_iff φ w).mp hz₀ with
    ⟨x, hx, hz_eq⟩ | ⟨y, hy, hz_eq⟩ | ⟨x, s₀, hz_eq⟩ | ⟨x, s₀, y, hz_eq⟩
  · rw [hz_eq, MetrizableJoin.tendsto_left_iff_seq] at hjoin
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hjoin.1.eventually (Ioi_mem_nhds zero_lt_one))
    let shift : ℕ → ℕ := fun k ↦ k + N₀
    exact upper_case hx shift (strictMono_id.add_const N₀)
      (fun k ↦ hN₀ (shift k) (Nat.le_add_left N₀ k))
      (hjoin.2.comp (strictMono_id.add_const N₀).tendsto_atTop)
  · rw [hz_eq, MetrizableJoin.tendsto_right_iff_seq] at hjoin
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hjoin.1.eventually (Iic_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
    let shift : ℕ → ℕ := fun k ↦ k + N₀
    refine ⟨y, hy, shift, strictMono_id.add_const N₀, ?_⟩
    exact (hjoin.2.comp (strictMono_id.add_const N₀).tendsto_atTop).congr fun k ↦
      (retractN_nonpos_coe φ w (hN₀ (shift k) (Nat.le_add_left N₀ k)) y).symm
  · rw [hz_eq, MetrizableJoin.tendsto_mid_iff_seq] at hjoin
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hjoin.1.eventually (Ioi_mem_nhds (mem_Ioo.mp s₀.2).1))
    let shift : ℕ → ℕ := fun k ↦ k + N₀
    exact upper_case x.2 shift (strictMono_id.add_const N₀)
      (fun k ↦ hN₀ (shift k) (Nat.le_add_left N₀ k))
      (hjoin.2.1.comp (strictMono_id.add_const N₀).tendsto_atTop)
  · rw [hz_eq, MetrizableJoin.tendsto_mid_iff_seq] at hjoin
    by_cases hfreq : ∃ᶠ k in atTop, 0 < (u k).1.toJoin.coord
    · obtain ⟨ns₀, hns₀, hpos⟩ := Filter.extraction_of_frequently_atTop hfreq
      exact upper_case x.2 ns₀ hns₀ hpos (hjoin.2.1.comp hns₀.tendsto_atTop)
    · rw [Filter.not_frequently] at hfreq
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hfreq.mono fun _ hk ↦ le_of_not_gt hk)
      let shift : ℕ → ℕ := fun k ↦ k + N₀
      refine ⟨y.1, y.2, shift, strictMono_id.add_const N₀, ?_⟩
      exact (hjoin.2.2.comp (strictMono_id.add_const N₀).tendsto_atTop).congr fun k ↦
        (retractN_nonpos_coe φ w (hN₀ (shift k) (Nat.le_add_left N₀ k)) y.1).symm

private lemma rightProj_tendsto_of_nonpos {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {y₀ : N}
    {u : ℕ → { p : MetrizableJoin M N // p.coord ≤ 0 }}
    {p : { p : MetrizableJoin M N // p.coord ≤ 0 }}
    (hu : Tendsto (fun k ↦ (u k).1) atTop (𝓝 p.1)) :
    Tendsto (fun k ↦ (u k).1.rightProj y₀) atTop (𝓝 (p.1.rightProj y₀)) := by
  have hlt1 : ∀ (q : { q : MetrizableJoin M N // q.coord ≤ 0 }) (n : N),
      q.1.rightProj y₀ = q.1.rightProj n := fun q n ↦ by
    rcases q with ⟨_ | ⟨_, _, _⟩ | _, hq⟩
    · exfalso; rw [MetrizableJoin.coord_left] at hq; linarith
    · rw [MetrizableJoin.rightProj_mid, MetrizableJoin.rightProj_mid]
    · rw [MetrizableJoin.rightProj_right, MetrizableJoin.rightProj_right]
  rcases hp : p.1 with m | ⟨m, s, n⟩ | n
  · exfalso; have hq := p.2; rw [hp, MetrizableJoin.coord_left] at hq; linarith
  · rw [hp, MetrizableJoin.tendsto_mid_iff_seq] at hu
    rw [MetrizableJoin.rightProj_mid]
    exact hu.2.2.congr fun k ↦ (hlt1 (u k) n).symm
  · rw [hp, MetrizableJoin.tendsto_right_iff_seq] at hu
    rw [MetrizableJoin.rightProj_right]
    exact hu.2.congr fun k ↦ (hlt1 (u k) n).symm

private lemma functorTMap_comp {X Y Z : FineShapeCat.{u}} (c₁ : X ⟶ Y) (c₂ : Y ⟶ Z) :
    functorTMap (c₁ ≫ c₂) = functorTMap c₁ ≫ functorTMap c₂ := by
  classical
  let E_X := stdAddEmb X.obj
  let E_Y := stdAddEmb Y.obj
  let E_Z := stdAddEmb Z.obj
  let wX := stdAddWitness X.obj
  let wY := stdAddWitness Y.obj
  let hY := stdAddEmb_additive Y.obj
  obtain ⟨φ, hφ, hc₁⟩ := exists_rep_with_ambient c₁ E_X E_Y
  obtain ⟨ψ, hψ, hc₂⟩ := exists_rep_with_ambient c₂ E_Y E_Z
  have hcomp : c₁ ≫ c₂ = FineShapeHom.mk ⟨E_X, E_Z, ψ.comp φ, hψ.comp hφ⟩ := by
    rw [← hc₁, ← hc₂, FineShapeCat.comp_eq, FineShapeHom.comp_mk_same_mid]
  rw [functorTMap_eq_locFrac_cat E_X E_Z wX (ψ.comp φ) (hψ.comp hφ) (c₁ ≫ c₂) hcomp,
    functorTMap_eq_locFrac_cat E_X E_Y wX φ hφ c₁ hc₁.symm,
    functorTMap_eq_locFrac_cat E_Y E_Z wY ψ hψ c₂ hc₂.symm]
  let embFCφ := ambientArEmbedding_fineShapeCylinder E_X E_Y φ wX
  let embFCψ := ambientArEmbedding_fineShapeCylinder E_Y E_Z ψ wY
  let tφ := toEmbFCAmbient E_X E_Y φ wX
  let tψ := toEmbFCAmbient E_Y E_Z ψ wY
  have hFCφ_add : IsAdditiveDeformationNegligible (Set.range embFCφ.incl) := by
    change IsAdditiveDeformationNegligible
      (Set.range (FineShapeCylinder.toAC (φ := φ) (w := wX)))
    rw [FineShapeCylinder.range_toAC]
    exact isAdditiveDeformationNegligible_fineShapeSub φ wX hY
  let wFCφ : AdditiveNegligibleWitness (Set.range embFCφ.incl) :=
    AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible hFCφ_add
  let eComplφ := fineShapeComplEquiv E_X E_Y φ wX
  let eComplψ := fineShapeComplEquiv E_Y E_Z ψ wY
  let χ_raw : C(↥((fineShapeSub φ wX)ᶜ), ↥((fineShapeSub ψ wY)ᶜ)) :=
    (⟨fun n ↦ ⟨inclDomAC ψ wY n.1, mem_compl_fineShapeSub_of_inclDomAC ψ wY n.2⟩,
      ((inclDomAC ψ wY).continuous.comp continuous_subtype_val).subtype_mk _⟩ :
      C(E_Y.compl, ↥((fineShapeSub ψ wY)ᶜ))).comp (retractN φ wX)
  let χ : C(embFCφ.compl, embFCψ.compl) :=
    (eComplψ : C(↥((fineShapeSub ψ wY)ᶜ), embFCψ.compl)).comp
      (χ_raw.comp (eComplφ.symm : C(embFCφ.compl, ↥((fineShapeSub φ wX)ᶜ))))
  have hχ_appr : IsApproachingMap (Set.range embFCφ.incl) (Set.range embFCψ.incl) χ := by
    rw [isApproachingMap_iff]
    intro m z₀ hz₀ hm
    have h1 := isApproachingMap_restrictComplOfPreimage (inclDomAC ψ wY)
      (preimage_inclDomAC_fineShapeSub ψ wY)
    have hχ_raw_appr : IsApproachingMap (fineShapeSub φ wX) (fineShapeSub ψ wY) χ_raw := by
      rw [show χ_raw = (restrictComplOfPreimage (inclDomAC ψ wY)
          (preimage_inclDomAC_fineShapeSub ψ wY)).comp (retractN φ wX) from by
        ext1 n; apply Subtype.ext
        exact (restrictComplOfPreimage_apply_coe (inclDomAC ψ wY)
          (preimage_inclDomAC_fineShapeSub ψ wY) (retractN φ wX n)).symm]
      exact h1.comp (isApproachingMap_retractN φ hφ wX)
    have hz₀' : z₀ ∈ fineShapeSub φ wX := by
      change z₀ ∈ Set.range (FineShapeCylinder.toAC (φ := φ) (w := wX)) at hz₀
      rwa [FineShapeCylinder.range_toAC] at hz₀
    obtain ⟨w₀, hw₀, ns, hns, hlim⟩ := (isApproachingMap_iff (fineShapeSub φ wX)
        (fineShapeSub ψ wY) χ_raw).mp hχ_raw_appr
      (fun k ↦ eComplφ.symm (m k)) z₀ hz₀' hm
    refine ⟨tψ w₀, ?_, ns, hns, (tψ.continuous.continuousAt.tendsto.comp hlim).congr fun _ ↦ rfl⟩
    change w₀ ∈ Set.range (FineShapeCylinder.toAC (φ := ψ) (w := wY))
    rwa [FineShapeCylinder.range_toAC]
  let P := FineShapeCylinder χ wFCφ
  let u : C(X.obj, FineShapeCylinder φ wX) := inclDomFC_emb E_X E_Y φ wX
  let i : C(Y.obj, FineShapeCylinder φ wX) := inclCodFC_emb E_X E_Y φ wX
  let v : C(Y.obj, FineShapeCylinder ψ wY) := inclDomFC_emb E_Y E_Z ψ wY
  let j : C(Z.obj, FineShapeCylinder ψ wY) := inclCodFC_emb E_Y E_Z ψ wY
  let f : C(FineShapeCylinder φ wX, FineShapeCylinder χ wFCφ) := inclDomFC_emb embFCφ embFCψ χ wFCφ
  let g : C(FineShapeCylinder ψ wY, FineShapeCylinder χ wFCφ) := inclCodFC_emb embFCφ embFCψ χ wFCφ
  have hi : IsFdrEmbedding i := isFdrEmbedding_inclCodFC_emb E_X E_Y φ hφ wX
  have hj : IsFdrEmbedding j := isFdrEmbedding_inclCodFC_emb E_Y E_Z ψ hψ wY
  have hg : IsFdrEmbedding g := isFdrEmbedding_inclCodFC_emb embFCφ embFCψ χ hχ_appr wFCφ
  have hgv_fi : ContinuousMap.Homotopic (g.comp v) (f.comp i) := by
    by_cases hY_empty : IsEmpty Y.obj
    · have heq : g.comp v = f.comp i := by ext y; exact (IsEmpty.false y).elim
      rw [heq]
    · rw [not_isEmpty_iff] at hY_empty
      let y₀ : E_Y.ambient := E_Y.incl (Classical.arbitrary Y.obj)
      let S : Set (ApproachingCylinder φ wX) :=
        (fineShapeSub φ wX)ᶜ ∪ (inclCodAC φ wX '' Set.range E_Y.incl)
      let rFun : ↥S → E_Y.ambient := fun z ↦
        if hz : z.1 ∈ (fineShapeSub φ wX)ᶜ then (retractN φ wX ⟨z.1, hz⟩).1
        else z.1.toJoin.rightProj y₀
      have hr_cont : Continuous rFun := by
        let A₁ : Set ↥S := { z | 0 ≤ z.1.toJoin.coord }
        let A₂ : Set ↥S := { z | z.1.toJoin.coord ≤ 0 }
        have hc : Continuous fun z : ↥S ↦ z.1.toJoin.coord := MetrizableJoin.continuous_coord.comp
          (ApproachingCylinder.isEmbedding_toJoin.continuous.comp continuous_subtype_val)
        have hcov : A₁ ∪ A₂ = Set.univ := Set.eq_univ_of_forall fun z ↦ le_total 0 z.1.toJoin.coord
        rw [← continuousOn_univ, ← hcov]
        refine ContinuousOn.union_of_isClosed ?_ ?_
          (isClosed_le continuous_const hc) (isClosed_le hc continuous_const) <;>
          rw [continuousOn_iff_continuous_domRestrict]
        · have hmem₁ : ∀ q : ↥A₁, q.1.1 ∈ (fineShapeSub φ wX)ᶜ := fun q ↦ by
            rcases q.1.2 with hc' | ⟨n, _, hnc⟩
            · exact hc'
            · exfalso; have h0 : 0 ≤ q.1.1.toJoin.coord := q.2
              rw [← hnc, toJoin_inclCodAC, MetrizableJoin.coord_right] at h0; linarith
          rw [show A₁.domRestrict rFun = fun q : ↥A₁ ↦ (retractN φ wX ⟨q.1.1, hmem₁ q⟩).1 from by
            ext q; dsimp only [Set.domRestrict, rFun]; rw [dite_eq_left (hmem₁ q)]]
          exact continuous_subtype_val.comp ((retractN φ wX).continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
        · rw [show A₂.domRestrict rFun = fun q : ↥A₂ ↦ q.1.1.toJoin.rightProj y₀ from by
            ext q; dsimp only [Set.domRestrict, rFun]
            split_ifs with hc'
            · exact retractN_nonpos_coe φ wX q.2 y₀
            · rfl]
          exact SeqContinuous.continuous fun uSeq q huSeq ↦ rightProj_tendsto_of_nonpos
            (u := fun k ↦ ⟨(uSeq k).1.1.toJoin, (uSeq k).2⟩) (p := ⟨q.1.1.toJoin, q.2⟩)
            (ApproachingCylinder.isEmbedding_toJoin.continuous.continuousAt.tendsto.comp
              ((continuous_subtype_val.comp continuous_subtype_val).continuousAt.tendsto.comp
                huSeq))
      let A_i : Set embFCφ.ambient := Set.range (embFCφ.incl.comp i)
      have hA_i_sub : A_i ⊆ Set.range embFCφ.incl := by rintro _ ⟨y, rfl⟩; exact mem_range_self _
      have hSA_eq : ∀ a ∈ A_i, a ∈ inclCodAC φ wX '' Set.range E_Y.incl := by
        rintro _ ⟨y, rfl⟩; refine ⟨E_Y.incl y, mem_range_self y, ?_⟩
        change inclCodAC φ wX (E_Y.incl y) = (i y).1; rw [inclCodFC_emb_apply, coe_inclCodFC]
      have hsubS : (Set.range embFCφ.incl)ᶜ ∪ A_i ⊆ S := by
        rintro a (ha | ha)
        · have ha' : (a : ApproachingCylinder φ wX) ∉
              Set.range (FineShapeCylinder.toAC (φ := φ) (w := wX)) := ha
          rw [FineShapeCylinder.range_toAC] at ha'; exact Or.inl ha'
        · exact Or.inr (hSA_eq a ha)
      let eEmb_i : Y.obj ≃ₜ ↥A_i :=
        (embFCφ.isClosedEmbedding_incl.comp hi.isClosedEmbedding).isEmbedding.toHomeomorph
      let eSub_Y : FineShapeCylinder ψ wY ≃ₜ ↥(Set.range embFCψ.incl) :=
        embFCψ.isClosedEmbedding_incl.isEmbedding.toHomeomorph
      let v_sub : C(↥A_i, ↥(Set.range embFCψ.incl)) :=
        (eSub_Y : C(FineShapeCylinder ψ wY, ↥(Set.range embFCψ.incl))).comp
          (v.comp (eEmb_i.symm : C(↥A_i, Y.obj)))
      have hv_sub_ext : ExtendsOnSubspace (Set.range embFCφ.incl) χ A_i v_sub := by
        rw [extendsOnSubspace_iff]
        let gExt : C(↥((Set.range embFCφ.incl)ᶜ ∪ A_i), embFCψ.ambient) :=
          tψ.comp ((inclDomAC ψ wY).comp ⟨fun z ↦ rFun ⟨z.1, hsubS z.2⟩,
            hr_cont.comp (continuous_subtype_val.subtype_mk _)⟩)
        refine ⟨gExt, fun m ↦ ?_, fun a ↦ ?_⟩
        · have hm' : (m.1 : ApproachingCylinder φ wX) ∈ (fineShapeSub φ wX)ᶜ := by
            have hm2 : (m.1 : ApproachingCylinder φ wX) ∉
                Set.range (FineShapeCylinder.toAC (φ := φ) (w := wX)) := m.2
            rwa [FineShapeCylinder.range_toAC] at hm2
          change tψ (inclDomAC ψ wY (rFun ⟨m.1, hsubS (Or.inl m.2)⟩)) = (χ m).1
          dsimp only [rFun]; split_ifs with hz
          · rfl
          · exact absurd hm' hz
        · have ha_not : (a.1 : ApproachingCylinder φ wX) ∉ (fineShapeSub φ wX)ᶜ := by
            intro hc'
            have hmem : (a.1 : ApproachingCylinder φ wX) ∈
                Set.range (FineShapeCylinder.toAC (φ := φ) (w := wX)) := hA_i_sub a.2
            rw [FineShapeCylinder.range_toAC] at hmem; exact absurd hmem hc'
          change tψ (inclDomAC ψ wY (rFun ⟨a.1, hsubS (Or.inr a.2)⟩)) = (v_sub a).1
          dsimp only [rFun]; split_ifs with hz
          · exact absurd hz ha_not
          · have hae : (a.1 : ApproachingCylinder φ wX) =
                inclCodAC φ wX (E_Y.incl (eEmb_i.symm a)) := by
              have h1 := congrArg Subtype.val (eEmb_i.apply_symm_apply a)
              have h2 : embFCφ.incl (i (eEmb_i.symm a)) =
                  inclCodAC φ wX (E_Y.incl (eEmb_i.symm a)) := by
                change (i (eEmb_i.symm a)).1 = _; rw [inclCodFC_emb_apply, coe_inclCodFC]
              exact h1.symm.trans h2
            rw [hae, toJoin_inclCodAC, MetrizableJoin.rightProj_right]
            have hv1 : inclDomAC ψ wY (E_Y.incl (eEmb_i.symm a)) = (v (eEmb_i.symm a)).1 := by
              rw [inclDomFC_emb_apply, coe_inclDomFC]
            rw [hv1]; rfl
      have hhom_sub := homotopic_inclCodFC_comp_inclDomFC_restrict χ wFCφ hA_i_sub v_sub hv_sub_ext
      have h1 := hhom_sub.comp (ContinuousMap.Homotopic.refl (eEmb_i : C(Y.obj, ↥A_i)))
      have hL : ((inclCodFC χ wFCφ).comp v_sub).comp (eEmb_i : C(Y.obj, ↥A_i)) = g.comp v := by
        ext y; dsimp [ContinuousMap.comp_apply, v_sub]
        rw [eEmb_i.symm_apply_apply, inclCodFC_emb_apply]; rfl
      have hR : ((inclDomFC χ wFCφ).comp (⟨fun a ↦ ⟨a.1, hA_i_sub a.2⟩,
          continuous_subtype_val.subtype_mk _⟩ : C(↥A_i, ↥(Set.range embFCφ.incl)))).comp
          (eEmb_i : C(Y.obj, ↥A_i)) = f.comp i := by
        ext y; dsimp [ContinuousMap.comp_apply]; rw [inclDomFC_emb_apply]; rfl
      rwa [hL, hR] at h1
  let FCφ := FineShapeCylinder φ wX
  let FCψ := FineShapeCylinder ψ wY
  let z₁ := MorphismProperty.LeftFraction.mk
    (toHomotopyCat.map (MetrizableCat.ofHom (X := X.as) (Y := MetrizableCat.mkObj FCφ) u))
    (toHomotopyCat.map (MetrizableCat.ofHom (X := Y.as) (Y := MetrizableCat.mkObj FCφ) i))
    (fdrClass_of_isFdrEmbedding (X := Y.as) (Y := MetrizableCat.mkObj FCφ) (i := i) hi)
  let z₂ := MorphismProperty.LeftFraction.mk
    (toHomotopyCat.map (MetrizableCat.ofHom (X := Y.as) (Y := MetrizableCat.mkObj FCψ) v))
    (toHomotopyCat.map (MetrizableCat.ofHom (X := Z.as) (Y := MetrizableCat.mkObj FCψ) j))
    (fdrClass_of_isFdrEmbedding (X := Z.as) (Y := MetrizableCat.mkObj FCψ) (i := j) hj)
  let z₃ := MorphismProperty.LeftFraction.mk
    (toHomotopyCat.map (MetrizableCat.ofHom (X := MetrizableCat.mkObj FCφ)
      (Y := MetrizableCat.mkObj P) f))
    (toHomotopyCat.map (MetrizableCat.ofHom (X := MetrizableCat.mkObj FCψ)
      (Y := MetrizableCat.mkObj P) g))
    (fdrClass_of_isFdrEmbedding (X := MetrizableCat.mkObj FCψ) (Y := MetrizableCat.mkObj P)
      (i := g) hg)
  have hcomm : z₂.f ≫ z₃.s = z₁.s ≫ z₃.f := by
    dsimp only [z₁, z₂, z₃]
    rw [← toHomotopyCat.map_comp, ← toHomotopyCat.map_comp, toHomotopyCat_map_eq_iff,
      MetrizableCat.comp_hom_hom, MetrizableCat.comp_hom_hom, MetrizableCat.ofHom_hom_hom,
      MetrizableCat.ofHom_hom_hom, MetrizableCat.ofHom_hom_hom, MetrizableCat.ofHom_hom_hom]
    exact hgv_fi
  have hloc_comp : locFrac (X := X.as) (Y := Y.as) (Z := MetrizableCat.mkObj FCφ) u i hi ≫
      locFrac (X := Y.as) (Y := Z.as) (Z := MetrizableCat.mkObj FCψ) v j hj =
      locFrac (X := X.as) (Y := Z.as) (Z := MetrizableCat.mkObj P)
        (f.comp u) (g.comp j) (hj.comp hg) := by
    rw [locFrac_def, locFrac_def,
      MorphismProperty.LeftFraction.Localization.homMk_comp_homMk z₁ z₂ z₃ hcomm, locFrac_def]
    apply MorphismProperty.LeftFraction.Localization.homMk_eq_of_leftFractionRel
    refine ⟨toHomotopyCat.obj (MetrizableCat.mkObj P), 𝟙 _, 𝟙 _, ?_, ?_, ?_⟩ <;>
      dsimp only [MorphismProperty.LeftFraction.comp₀, z₁, z₂, z₃]
    · rw [Category.comp_id, Category.comp_id, ← toHomotopyCat.map_comp, ← MetrizableCat.ofHom_comp]
    · rw [Category.comp_id, Category.comp_id, ← toHomotopyCat.map_comp, ← MetrizableCat.ofHom_comp]
    · rw [Category.comp_id, ← toHomotopyCat.map_comp, ← MetrizableCat.ofHom_comp]
      exact fdrClass_of_isFdrEmbedding (X := Z.as) (Y := MetrizableCat.mkObj P)
        (i := g.comp j) (hj.comp hg)
  rw [hloc_comp]
  let embFCχ := ambientArEmbedding_fineShapeCylinder embFCφ embFCψ χ wFCφ
  let tχ := toEmbFCAmbient embFCφ embFCψ χ wFCφ
  let vBar : C(E_X.ambient, embFCχ.ambient) :=
    tχ.comp ((inclDomAC χ wFCφ).comp (tφ.comp (inclDomAC φ wX)))
  let jBar : C(E_Z.ambient, embFCχ.ambient) :=
    tχ.comp ((inclCodAC χ wFCφ).comp (tψ.comp (inclCodAC ψ wY)))
  let hpre_domφ := preimage_toEmb_inclDomAC E_X E_Y φ wX
  let hpre_domχ := preimage_toEmb_inclDomAC embFCφ embFCψ χ wFCφ
  let hpre_codχ := preimage_toEmb_inclCodAC embFCφ embFCψ χ wFCφ
  let hpre_domψ := preimage_toEmb_inclDomAC E_Y E_Z ψ wY
  let hpre_codψ := preimage_toEmb_inclCodAC E_Y E_Z ψ wY
  have hv_pre : vBar ⁻¹' Set.range embFCχ.incl = Set.range E_X.incl := by
    change ((tχ.comp (inclDomAC χ wFCφ)).comp (tφ.comp (inclDomAC φ wX))) ⁻¹'
      Set.range embFCχ.incl = _
    rw [ContinuousMap.coe_comp, Set.preimage_comp, hpre_domχ, hpre_domφ]
  have hj_pre : jBar ⁻¹' Set.range embFCχ.incl = Set.range E_Z.incl := by
    change ((tχ.comp (inclCodAC χ wFCφ)).comp (tψ.comp (inclCodAC ψ wY))) ⁻¹'
      Set.range embFCχ.incl = _
    rw [ContinuousMap.coe_comp, Set.preimage_comp, hpre_codχ, hpre_codψ]
  have h1 := (approachingHomotopic_inclDomAC_inclCodAC_emb embFCφ embFCψ χ hχ_appr wFCφ).compRight
    (isApproachingMap_restrictComplOfPreimage (tφ.comp (inclDomAC φ wX)) hpre_domφ)
  have h2 := ((approachingHomotopic_inclDomAC_inclCodAC_emb E_Y E_Z ψ hψ wY).compLeft
    (isApproachingMap_restrictComplOfPreimage (tχ.comp (inclCodAC χ wFCφ)) hpre_codχ)).compRight hφ
  have heq_mid : (restrictComplOfPreimage (tχ.comp (inclCodAC χ wFCφ)) hpre_codχ).comp
      (χ.comp (restrictComplOfPreimage (tφ.comp (inclDomAC φ wX)) hpre_domφ)) =
      (restrictComplOfPreimage (tχ.comp (inclCodAC χ wFCφ)) hpre_codχ).comp
        ((restrictComplOfPreimage (tψ.comp (inclDomAC ψ wY)) hpre_domψ).comp φ) := by
    ext1 m
    refine congrArg (restrictComplOfPreimage (tχ.comp (inclCodAC χ wFCφ)) hpre_codχ)
      (Subtype.ext ?_)
    have hdm : eComplφ.symm (restrictComplOfPreimage (tφ.comp (inclDomAC φ wX)) hpre_domφ m) =
        ⟨inclDomAC φ wX m.1, mem_compl_fineShapeSub_of_inclDomAC φ wX m.2⟩ :=
      fineShapeComplEquiv_symm_eq_of_eq E_X E_Y φ wX _ _
        (restrictComplOfPreimage_apply_coe (tφ.comp (inclDomAC φ wX)) hpre_domφ m)
    have hχm : (χ (restrictComplOfPreimage (tφ.comp (inclDomAC φ wX)) hpre_domφ m)).1 =
        tψ (χ_raw ⟨inclDomAC φ wX m.1, mem_compl_fineShapeSub_of_inclDomAC φ wX m.2⟩).1 := by
      change (eComplψ (χ_raw (eComplφ.symm
        (restrictComplOfPreimage (tφ.comp (inclDomAC φ wX)) hpre_domφ m)))).1 = _
      rw [hdm]; rfl
    have hχraw : (χ_raw ⟨inclDomAC φ wX m.1, mem_compl_fineShapeSub_of_inclDomAC φ wX m.2⟩).1 =
        inclDomAC ψ wY (φ m).1 := by
      dsimp only [χ_raw, ContinuousMap.comp_apply, ContinuousMap.coe_mk]; rw [retractN_inclDomAC]
    exact hχm.trans ((congrArg tψ hχraw).trans
      (restrictComplOfPreimage_apply_coe (tψ.comp (inclDomAC ψ wY)) hpre_domψ (φ m)).symm)
  have hcomp_v := restrictComplOfPreimage_comp_eq (tχ.comp (inclDomAC χ wFCφ))
    (tφ.comp (inclDomAC φ wX)) hpre_domχ hpre_domφ hv_pre
  have hcomp_j := restrictComplOfPreimage_comp_eq (tχ.comp (inclCodAC χ wFCφ))
    (tψ.comp (inclCodAC ψ wY)) hpre_codχ hpre_codψ hj_pre
  have hΩ : ApproachingHomotopic (restrictComplOfPreimage vBar hv_pre)
      ((restrictComplOfPreimage jBar hj_pre).comp (ψ.comp φ)) := by
    change ApproachingHomotopic (restrictComplOfPreimage
        ((tχ.comp (inclDomAC χ wFCφ)).comp (tφ.comp (inclDomAC φ wX))) hv_pre)
      ((restrictComplOfPreimage
        ((tχ.comp (inclCodAC χ wFCφ)).comp (tψ.comp (inclCodAC ψ wY))) hj_pre).comp (ψ.comp φ))
    rw [← hcomp_v, ← hcomp_j]
    have h1' := h1; rw [ContinuousMap.comp_assoc, heq_mid] at h1'
    have h2' := h2
    rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
      ← ContinuousMap.comp_assoc (f := restrictComplOfPreimage _ hpre_codχ)] at h2'
    exact h1'.trans h2'
  have hfeq := fraction_equiv_ambient E_X E_Z embFCχ wX (stdAddEmb_additive Z.obj) (ψ.comp φ)
    (hψ.comp hφ) (f.comp u) (g.comp j) (fdrClass_of_isFdrEmbedding (hj.comp hg))
    vBar hv_pre (fun x ↦ by
      dsimp only [vBar, ContinuousMap.comp_apply]
      have h1x : inclDomAC φ wX (E_X.incl x) = (u x).1 := (coe_inclDomFC φ wX _).symm.trans
        (congrArg Subtype.val (inclDomFC_emb_apply E_X E_Y φ wX x).symm)
      have h2x : inclDomAC χ wFCφ (embFCφ.incl (u x)) = (f (u x)).1 :=
        (coe_inclDomFC χ wFCφ _).symm.trans
          (congrArg Subtype.val (inclDomFC_emb_apply embFCφ embFCψ χ wFCφ (u x)).symm)
      rw [h1x]; change tχ (inclDomAC χ wFCφ (embFCφ.incl (u x))) = _; rw [h2x]; rfl)
    jBar hj_pre (fun z ↦ by
      dsimp only [jBar, ContinuousMap.comp_apply]
      have h1z : inclCodAC ψ wY (E_Z.incl z) = (j z).1 := (coe_inclCodFC ψ wY _).symm.trans
        (congrArg Subtype.val (inclCodFC_emb_apply E_Y E_Z ψ wY z).symm)
      have h2z : inclCodAC χ wFCφ (embFCψ.incl (j z)) = (g (j z)).1 :=
        (coe_inclCodFC χ wFCφ _).symm.trans
          (congrArg Subtype.val (inclCodFC_emb_apply embFCφ embFCψ χ wFCφ (j z)).symm)
      rw [h1z]; change tχ (inclCodAC χ wFCφ (embFCψ.incl (j z))) = _; rw [h2z]; rfl)
    hΩ
  rw [locFracOfClass_of_isFdrEmbedding] at hfeq; exact hfeq.symm

/-- **Theorem 7.3 (`define_T`, `fSh_frac.tex:1976-2101`)**: the functor
$T : \mathrm{fSh(M)} \to [FDR]\backslash\mathrm{hM}$ sending every object `X` to
`toFdrLocalization.obj (toHomotopyCat.obj X.as)` and every fine shape class `[φ]` to
`[i]\backslash [u]` in `FC(φ)`. -/
noncomputable def functorT : FineShapeCat.{u} ⥤ FdrLocalizationCat.{u} where
  obj X := toFdrLocalization.obj (toHomotopyCat.obj X.as)
  map f := functorTMap f
  map_id X := functorTMap_id X
  map_comp f g := functorTMap_comp f g

/-- `functorT` is constant on objects (`Theorem 7.3(1)`). -/
@[simp] theorem functorT_obj (X : FineShapeCat.{u}) :
    functorT.obj X = toFdrLocalization.obj (toHomotopyCat.obj X.as) := by rfl

/-- Underlying `MetrizableCat` object of `functorT.obj X`. -/
theorem functorT_obj_as (X : FineShapeCat.{u}) :
    (functorT.obj X).as = X.as := by
  rw [functorT_obj, toFdrLocalization_obj, toHomotopyCat_def]; rfl

/-- Categorical left-fraction action of `functorT` on any additive AR representation
(`Theorem 7.3(2)`). -/
theorem functorT_map_eq_locFrac_cat {X Y : FineShapeCat.{u}}
    (E_X : AmbientArEmbedding X.obj) (E_Y : AmbientArEmbedding Y.obj)
    (wX : AdditiveNegligibleWitness (Set.range E_X.incl))
    (φ : C(E_X.compl, E_Y.compl))
    (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ) :
    functorT.map (X := X) (Y := Y) (FineShapeHom.mk ⟨E_X, E_Y, φ, hφ⟩) =
      eqToHom (functorT_obj X) ≫
        locFrac (X := X.as) (Y := Y.as)
          (Z := MetrizableCat.mkObj (FineShapeCylinder φ wX))
          (inclDomFC_emb E_X E_Y φ wX) (inclCodFC_emb E_X E_Y φ wX)
          (isFdrEmbedding_inclCodFC_emb E_X E_Y φ hφ wX) ≫
        eqToHom (functorT_obj Y).symm := by
  have h := functorTMap_eq_locFrac_cat E_X E_Y wX φ hφ (FineShapeHom.mk ⟨E_X, E_Y, φ, hφ⟩) rfl
  refine h.trans ?_
  change _ = eqToHom (rfl : toFdrLocalization.obj (toHomotopyCat.obj X.as) = _) ≫ _ ≫
    eqToHom (rfl : toFdrLocalization.obj (toHomotopyCat.obj Y.as) = _)
  simp

/-- Explicit left-fraction action of `functorT` on any additive AR representation
(`Theorem 7.3(2)`). -/
theorem functorT_map_eq_locFrac {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (wX : AdditiveNegligibleWitness (Set.range E_X.incl))
    (φ : C(E_X.compl, E_Y.compl))
    (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ) :
    functorT.map (X := FineShapeCat.of X) (Y := FineShapeCat.of Y)
        (FineShapeHom.mk ⟨E_X, E_Y, φ, hφ⟩) =
      eqToHom (functorT_obj (FineShapeCat.of X)) ≫
        locFrac (X := MetrizableCat.mkObj X) (Y := MetrizableCat.mkObj Y)
          (Z := MetrizableCat.mkObj (FineShapeCylinder φ wX))
          (inclDomFC_emb E_X E_Y φ wX) (inclCodFC_emb E_X E_Y φ wX)
          (isFdrEmbedding_inclCodFC_emb E_X E_Y φ hφ wX) ≫
        eqToHom (functorT_obj (FineShapeCat.of Y)).symm :=
  functorT_map_eq_locFrac_cat (X := FineShapeCat.of X) (Y := FineShapeCat.of Y) E_X E_Y wX φ hφ

/-- Uniqueness of `functorT` (`Theorem 7.3`, `fSh_frac.tex:1976-1996`): any functor
`T' : FineShapeCat ⥤ FdrLocalizationCat` constant on objects and sending every additive-AR fine
shape representative `φ` to the left fraction of `FC(φ)` equals `functorT`. -/
theorem functorT_unique (T' : FineShapeCat.{u} ⥤ FdrLocalizationCat.{u})
    (hobj : ∀ X : FineShapeCat.{u},
      T'.obj X = toFdrLocalization.obj (toHomotopyCat.obj X.as))
    (hmap : ∀ ⦃X Y : Type u⦄ [TopologicalSpace X] [TopologicalSpace Y]
      [MetrizableSpace X] [MetrizableSpace Y]
      (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
      (wX : AdditiveNegligibleWitness (Set.range E_X.incl))
      (_hY : IsAdditiveDeformationNegligible (Set.range E_Y.incl))
      (φ : C(E_X.compl, E_Y.compl))
      (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ),
      T'.map (X := FineShapeCat.of X) (Y := FineShapeCat.of Y)
          (FineShapeHom.mk ⟨E_X, E_Y, φ, hφ⟩) =
        eqToHom (hobj (FineShapeCat.of X)) ≫
          locFrac (X := MetrizableCat.mkObj X) (Y := MetrizableCat.mkObj Y)
            (Z := MetrizableCat.mkObj (FineShapeCylinder φ wX))
            (inclDomFC_emb E_X E_Y φ wX) (inclCodFC_emb E_X E_Y φ wX)
            (isFdrEmbedding_inclCodFC_emb E_X E_Y φ hφ wX) ≫
          eqToHom (hobj (FineShapeCat.of Y)).symm) :
    T' = functorT.{u} := by
  refine CategoryTheory.Functor.ext hobj fun X Y f ↦ ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_rep_with_ambient f (stdAddEmb X.obj) (stdAddEmb Y.obj)
  change T'.map (X := FineShapeCat.of X.obj) (Y := FineShapeCat.of Y.obj)
      (FineShapeHom.mk ⟨stdAddEmb X.obj, stdAddEmb Y.obj, φ, hφ⟩) =
    eqToHom (hobj (FineShapeCat.of X.obj)) ≫
      functorT.map (X := FineShapeCat.of X.obj) (Y := FineShapeCat.of Y.obj)
        (FineShapeHom.mk ⟨stdAddEmb X.obj, stdAddEmb Y.obj, φ, hφ⟩) ≫
      eqToHom (hobj (FineShapeCat.of Y.obj)).symm
  rw [hmap (stdAddEmb X.obj) (stdAddEmb Y.obj) (stdAddWitness X.obj) (stdAddEmb_additive Y.obj)
    φ hφ, functorT_map_eq_locFrac (stdAddEmb X.obj) (stdAddEmb Y.obj) (stdAddWitness X.obj) φ hφ]
  change eqToHom (hobj _) ≫ _ ≫ eqToHom (hobj _).symm =
    eqToHom (hobj _) ≫ (eqToHom (rfl : toFdrLocalization.obj (toHomotopyCat.obj
        (MetrizableCat.mkObj X.obj)) = _) ≫ _ ≫
      eqToHom (rfl : toFdrLocalization.obj (toHomotopyCat.obj
        (MetrizableCat.mkObj Y.obj)) = _)) ≫ eqToHom (hobj _).symm
  simp

/-- **Theorem 7.3 (`define_T`, `fSh_frac.tex:1976-1990`)**: existence and uniqueness of the
functor `T : FineShapeCat ⥤ FdrLocalizationCat` characterized by properties (1) and (2). -/
theorem define_T :
    ∃! T : FineShapeCat.{u} ⥤ FdrLocalizationCat.{u},
      ∃ hobj : ∀ X : FineShapeCat.{u},
          T.obj X = toFdrLocalization.obj (toHomotopyCat.obj X.as),
        ∀ ⦃X Y : Type u⦄ [TopologicalSpace X] [TopologicalSpace Y]
          [MetrizableSpace X] [MetrizableSpace Y]
          (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
          (wX : AdditiveNegligibleWitness (Set.range E_X.incl))
          (_hY : IsAdditiveDeformationNegligible (Set.range E_Y.incl))
          (φ : C(E_X.compl, E_Y.compl))
          (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ),
          T.map (X := FineShapeCat.of X) (Y := FineShapeCat.of Y)
              (FineShapeHom.mk ⟨E_X, E_Y, φ, hφ⟩) =
            eqToHom (hobj (FineShapeCat.of X)) ≫
              locFrac (X := MetrizableCat.mkObj X) (Y := MetrizableCat.mkObj Y)
                (Z := MetrizableCat.mkObj (FineShapeCylinder φ wX))
                (inclDomFC_emb E_X E_Y φ wX) (inclCodFC_emb E_X E_Y φ wX)
                (isFdrEmbedding_inclCodFC_emb E_X E_Y φ hφ wX) ≫
              eqToHom (hobj (FineShapeCat.of Y)).symm :=
  ⟨functorT.{u},
    ⟨fun _ ↦ rfl, fun _ _ _ _ _ _ E_X E_Y wX _ φ hφ ↦
      functorT_map_eq_locFrac E_X E_Y wX φ hφ⟩,
    fun T' ⟨hobj, hmap⟩ ↦ functorT_unique T' hobj hmap⟩

end Theorem73

end Papers.arxiv_2311_11624
