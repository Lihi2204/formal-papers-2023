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

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetractGluing
public import PaperLib.Topology.Metrizable.CylinderDeformation
public import PaperLib.Topology.Metrizable.PartialCylinder
public import Papers.arxiv_2311_11624.Approaching
public import Papers.arxiv_2311_11624.ApproachingCylinder
public import Papers.arxiv_2311_11624.ApproachingCylinderGluing
public import Papers.arxiv_2311_11624.ApproachingCylinderIso
public import Papers.arxiv_2311_11624.ApproachingCylinderProps
public import Papers.arxiv_2311_11624.FdrEmbedding
public import Papers.arxiv_2311_11624.FineShape
public import Papers.arxiv_2311_11624.FineShapeCylinder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Fine Shape Mapping Cylinder: Comparison and Partial Cylinder Embedding (§6 Part 2b)

This module formalizes Remark 6.6 and Proposition 6.7 of Vladislav Zemlyanoy, *Fine shape of
metrizable spaces as a left fraction
localization* (`arXiv:2311.11624`, `fSh_frac.tex:1812-1855`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Remark 6.6 (`FC_equiv_to_MC`)**: for `f : C(X, Y)`, ambient AR embeddings `E_X`, `E_Y`, and
   extension `fBar : M → N` with `fBar ⁻¹' Y = X`, `MetrizableCylinder f` embeds as a closed
   deformation-negligible subset of `MetrizableCylinder fBar`
   (`ambientArEmbedding_metrizableCylinder`), is fine shape isomorphic to `Y`
   (`metrizableCylinderFineShapeIsoBase`), and hence fine shape isomorphic to
   `FineShapeCylinder (restrictComplOfPreimage fBar hpre) w` (`metrizableCylinderFineShapeIsoFC`).
2. **Proposition 6.7 (`embed_MC`)**: if `φ : C(↥(Xᶜ), ↥(Yᶜ))` extends on `A ⊆ X` by
   `f : C(↥A, ↥Y)`, then `MC_X(f)` embeds into `FC(φ, w)` (`embedPartialCylinder`,
   `isEmbedding_embedPartialCylinder`), yielding `inclCodFC ∘ f ≃ inclDomFC|_A`
   (`homotopic_inclCodFC_comp_inclDomFC_restrict`), and specializing at `A = X` to
   `embedMappingCylinder` and `homotopic_inclCodFC_comp_inclDomFC`.

Proposition 6.8 is formalized in
`Papers.arxiv_2311_11624.FineShapeCylinderExtend`.
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u v w

/-! ### 1. Remark 6.6 (`FC_equiv_to_MC`): Consistency with the Metrizable Mapping Cylinder -/

section Remark66

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MetrizableSpace X] [MetrizableSpace Y]

/-- **Remark 6.6 (`FC_equiv_to_MC`, ambient AR embedding)** (`fSh_frac.tex:1813-1819`):
for any `f : C(X, Y)`, ambient AR embeddings `E_X`, `E_Y`, and extension `fBar : M → N` of `f`
with `fBar ⁻¹' Y = X`, `MC(f)` embeds as a closed deformation-negligible subset of `MC(fBar)`. -/
def ambientArEmbedding_metrizableCylinder (f : C(X, Y))
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (fBar : C(E_X.ambient, E_Y.ambient))
    (hf_ext : ∀ x : X, fBar (E_X.incl x) = E_Y.incl (f x))
    (hpre : fBar ⁻¹' Set.range E_Y.incl = Set.range E_X.incl) :
    AmbientArEmbedding (MetrizableCylinder f) := by
  have hsq : E_Y.incl.comp f = fBar.comp E_X.incl := by ext x; exact (hf_ext x).symm
  refine
    { ambient := MetrizableCylinder fBar
      isAr := MetrizableCylinder.isAbsoluteRetractForMetrizable E_X.isAr E_Y.isAr fBar
      incl := MetrizableCylinder.map E_X.incl E_Y.incl hsq
      isClosedEmbedding_incl :=
        MetrizableCylinder.isClosedEmbedding_map hsq
          E_X.isClosedEmbedding_incl E_Y.isClosedEmbedding_incl
      negligible := ?_ }
  have hfSubMem : ∀ x : ↥(Set.range E_X.incl), fBar x.1 ∈ Set.range E_Y.incl := fun x ↦ by
    rw [← mem_preimage, hpre]; exact x.2
  let fSub : C(↥(Set.range E_X.incl), ↥(Set.range E_Y.incl)) :=
    ⟨fun x ↦ ⟨fBar x.1, hfSubMem x⟩,
      (fBar.continuous.comp continuous_subtype_val).subtype_mk hfSubMem⟩
  have hsqSub :
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Set.range E_Y.incl), E_Y.ambient)).comp fSub =
        fBar.comp ⟨Subtype.val, continuous_subtype_val⟩ := by ext x; rfl
  have hneg := isDeformationNegligible_cylinder_subspaceMap E_X.negligible E_Y.negligible
    fBar hpre
  have hrng : Set.range (MetrizableCylinder.map E_X.incl E_Y.incl hsq) =
      Set.range (MetrizableCylinder.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Set.range E_X.incl), E_X.ambient))
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Set.range E_Y.incl), E_Y.ambient))
        hsqSub) := by
    ext z; constructor
    · rintro ⟨c, rfl⟩
      induction c using MetrizableCylinder.ind with
      | base y =>
        refine ⟨MetrizableCylinder.mkBase ⟨E_Y.incl y, mem_range_self y⟩, ?_⟩
        rw [MetrizableCylinder.map_mkBase, MetrizableCylinder.map_mkBase]; rfl
      | cyl x s =>
        refine ⟨MetrizableCylinder.mkCyl ⟨E_X.incl x, mem_range_self x⟩ s, ?_⟩
        rw [MetrizableCylinder.map_mkCyl, MetrizableCylinder.map_mkCyl]; rfl
    · rintro ⟨c, rfl⟩
      induction c using MetrizableCylinder.ind with
      | base y =>
        rcases y.2 with ⟨y₀, hy₀⟩
        refine ⟨MetrizableCylinder.mkBase y₀, ?_⟩
        rw [MetrizableCylinder.map_mkBase, MetrizableCylinder.map_mkBase, hy₀]; rfl
      | cyl x s =>
        rcases x.2 with ⟨x₀, hx₀⟩
        refine ⟨MetrizableCylinder.mkCyl x₀ s, ?_⟩
        rw [MetrizableCylinder.map_mkCyl, MetrizableCylinder.map_mkCyl, hx₀]; rfl
  rw [hrng]; exact hneg

/-- The base inclusion `Y ↪ MC(f)` is a fine shape equivalence (Remark 6.6). -/
theorem isFineShapeEquiv_metrizableCylinder_mkBase (f : C(X, Y)) :
    IsFineShapeEquiv (⟨MetrizableCylinder.mkBase (f := f),
      MetrizableCylinder.continuous_mkBase⟩ : C(Y, MetrizableCylinder f)) := by
  have he := IsFineShapeEquiv.of_homotopyEquiv (MetrizableCylinder.homotopyEquiv f).symm
  change IsFineShapeEquiv (MetrizableCylinder.homotopyEquiv f).invFun at he
  rwa [MetrizableCylinder.homotopyEquiv_invFun] at he

/-- The projection `MC(f) → Y` is a fine shape equivalence (Remark 6.6). -/
theorem isFineShapeEquiv_metrizableCylinder_proj (f : C(X, Y)) :
    IsFineShapeEquiv (MetrizableCylinder.proj f) := by
  have he := IsFineShapeEquiv.of_homotopyEquiv (MetrizableCylinder.homotopyEquiv f)
  rwa [MetrizableCylinder.homotopyEquiv_toFun] at he

/-- On `MC(f)`, the induced fine shape classes satisfy `[mkBase]_{fSh} ∘ [f]_{fSh} = [mkTop]_{fSh}`
(Remark 6.6). -/
theorem fineShapeHom_metrizableCylinder_mkBase_comp (f : C(X, Y)) :
    FineShapeHom.comp
      (inducedFineShape (⟨MetrizableCylinder.mkBase (f := f),
        MetrizableCylinder.continuous_mkBase⟩ : C(Y, MetrizableCylinder f)))
      (inducedFineShape f) =
      inducedFineShape (⟨MetrizableCylinder.mkTop (f := f),
        MetrizableCylinder.continuous_mkTop⟩ : C(X, MetrizableCylinder f)) := by
  rw [← inducedFineShape_comp]
  exact inducedFineShape_eq_of_homotopic ⟨(MetrizableCylinder.mkTopHomotopy f).symm⟩

/-- **Remark 6.6 (`FC_equiv_to_MC`, isomorphism with `Y`)** (`fSh_frac.tex:1820-1823`):
explicit isomorphism `MC(f) ≅ Y` in `FineShapeCat`. -/
noncomputable def metrizableCylinderFineShapeIsoBase (f : C(X, Y)) :
    FineShapeCat.of (MetrizableCylinder f) ≅ FineShapeCat.of Y :=
  @asIso _ _ _ _ (toFineShape.map (MetrizableCat.mkHom (MetrizableCylinder.proj f)))
    ((isFineShapeEquiv_iff_isIso _).mp (isFineShapeEquiv_metrizableCylinder_proj f))

/-- Homomorphism of `metrizableCylinderFineShapeIsoBase` equals `toFineShape.map` of `proj f`. -/
@[simp] theorem metrizableCylinderFineShapeIsoBase_hom (f : C(X, Y)) :
    (metrizableCylinderFineShapeIsoBase f).hom =
      toFineShape.map (MetrizableCat.mkHom (MetrizableCylinder.proj f)) := by
  rfl

/-- Inverse morphism of `metrizableCylinderFineShapeIsoBase` equals `toFineShape.map` of
`mkBase`. -/
@[simp] theorem metrizableCylinderFineShapeIsoBase_inv (f : C(X, Y)) :
    (metrizableCylinderFineShapeIsoBase f).inv =
      toFineShape.map (MetrizableCat.mkHom
        (⟨MetrizableCylinder.mkBase (f := f), MetrizableCylinder.continuous_mkBase⟩ :
          C(Y, MetrizableCylinder f))) := by
  let : IsIso (toFineShape.map (MetrizableCat.mkHom (MetrizableCylinder.proj f))) :=
    (isFineShapeEquiv_iff_isIso _).mp (isFineShapeEquiv_metrizableCylinder_proj f)
  change inv (toFineShape.map (MetrizableCat.mkHom (MetrizableCylinder.proj f))) = _
  rw [IsIso.inv_eq_of_hom_inv_id]
  rw [← toFineShape.map_comp, ← MetrizableCat.ofHom_comp, ← toFineShape.map_id,
    ← MetrizableCat.ofHom_id, toFineShape_map, toFineShape_map, MetrizableCat.ofHom_hom_hom,
    MetrizableCat.ofHom_hom_hom]
  have hl := (MetrizableCylinder.homotopyEquiv f).left_inv
  rw [MetrizableCylinder.homotopyEquiv_invFun, MetrizableCylinder.homotopyEquiv_toFun] at hl
  exact inducedFineShape_eq_of_homotopic hl

/-- **Remark 6.6 (`FC_equiv_to_MC`, isomorphism with `FC`)** (`fSh_frac.tex:1822-1825`):
for any extension `fBar : M → N` of `f : X → Y` with `fBar ⁻¹' Y = X` and additive witness `w` on
`X ⊆ M`, `MC(f)` is isomorphic in `FineShapeCat` to `FC(fBar|_{M \ X}, w)`. -/
noncomputable def metrizableCylinderFineShapeIsoFC (f : C(X, Y))
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (fBar : C(E_X.ambient, E_Y.ambient))
    (hpre : fBar ⁻¹' Set.range E_Y.incl = Set.range E_X.incl)
    (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    FineShapeCat.of (MetrizableCylinder f) ≅
      FineShapeCat.of (FineShapeCylinder (restrictComplOfPreimage fBar hpre) w) := by
  have hi_eq : IsFineShapeEquiv (inclCodFC_emb E_X E_Y (restrictComplOfPreimage fBar hpre) w) :=
    (isFdrEmbedding_inclCodFC_emb E_X E_Y (restrictComplOfPreimage fBar hpre)
      (isApproachingMap_restrictComplOfPreimage fBar hpre) w).isFineShapeEquiv
  have hi_iso : IsIso (toFineShape.map (MetrizableCat.mkHom
      (inclCodFC_emb E_X E_Y (restrictComplOfPreimage fBar hpre) w))) :=
    (isFineShapeEquiv_iff_isIso _).mp hi_eq
  exact (metrizableCylinderFineShapeIsoBase f).trans
    (@asIso _ _ _ _ (toFineShape.map (MetrizableCat.mkHom
      (inclCodFC_emb E_X E_Y (restrictComplOfPreimage fBar hpre) w))) hi_iso)

end Remark66

/-! ### 2. Proposition 6.7 (`embed_MC`): Embedding `MC_X(f)` into `FC(φ, w)` -/

section Prop67

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  [MetrizableSpace M] [MetrizableSpace N]
  {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)

omit [MetrizableSpace M] [MetrizableSpace N] in
/-- Pull back a continuous map `f : C(↥A, ↥Y)` to the subtype `↥(Subtype.val ⁻¹' A : Set ↥X)`. -/
def restrictMapToPreimage {A : Set M} (f : C(↥A, ↥Y)) :
    C(↥(Subtype.val ⁻¹' A : Set ↥X), ↥Y) :=
  ⟨fun a ↦ f ⟨a.1.1, a.2⟩,
    f.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun a ↦ a.2)⟩

omit [MetrizableSpace M] [MetrizableSpace N] in
/-- Pointwise evaluation of `restrictMapToPreimage`. -/
@[simp] theorem restrictMapToPreimage_apply {A : Set M} (f : C(↥A, ↥Y))
    (a : ↥(Subtype.val ⁻¹' A : Set ↥X)) :
    restrictMapToPreimage (X := X) f a = f ⟨a.1.1, a.2⟩ := by rfl

private noncomputable def embedPartialCylinderFun {A : Set M} (f : C(↥A, ↥Y))
    (z : PartialMetrizableCylinder (Subtype.val ⁻¹' A : Set ↥X)
      (restrictMapToPreimage (X := X) f)) : FineShapeCylinder φ w :=
  match z.toJoin with
  | MetrizableJoin.left x => inclDomFC φ w x
  | MetrizableJoin.right y => inclCodFC φ w y
  | MetrizableJoin.mid x s y =>
    if hs : 0 < s.1 then
      ⟨mkUpperAC φ w x.1 ⟨s.1, hs, (mem_Ioo.mp s.2).2.le⟩,
        (mkUpperAC_mem_fineShapeSub_iff φ w x.1 _).mpr x.2⟩
    else
      ⟨mkLowerAC φ w x.1 ⟨s.1, (mem_Ioo.mp s.2).1, not_lt.mp hs⟩ y.1 (Or.inr ⟨x.2, y.2⟩),
        (mkLowerAC_mem_fineShapeSub_iff φ w x.1 _ _ _).mpr x.2⟩

private lemma embedPartialCylinderFun_mkTop {A : Set M} (f : C(↥A, ↥Y)) (x : ↥X) :
    embedPartialCylinderFun φ w f (PartialMetrizableCylinder.mkTop x) = inclDomFC φ w x := by
  dsimp [embedPartialCylinderFun]; rw [PartialMetrizableCylinder.toJoin_mkTop]

private lemma embedPartialCylinderFun_mkBase {A : Set M} (f : C(↥A, ↥Y)) (y : ↥Y) :
    embedPartialCylinderFun φ w f (PartialMetrizableCylinder.mkBase y) = inclCodFC φ w y := by
  dsimp [embedPartialCylinderFun]; rw [PartialMetrizableCylinder.toJoin_mkBase]

private lemma embedPartialCylinderFun_mkCyl_pos {A : Set M} (f : C(↥A, ↥Y))
    (a : ↥(Subtype.val ⁻¹' A : Set ↥X)) {t : Set.Ioc (0 : ℝ) 1} (ht : t.1 < 1)
    (hpos : 0 < 2 * t.1 - 1) :
    (embedPartialCylinderFun φ w f (PartialMetrizableCylinder.mkCyl a t)).1 =
      mkUpperAC φ w a.1.1 ⟨2 * t.1 - 1, hpos, by linarith⟩ := by
  dsimp only [embedPartialCylinderFun]
  rw [PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht]
  simp only [hpos, ↓reduceDIte]

private lemma embedPartialCylinderFun_mkCyl_nonpos {A : Set M} (f : C(↥A, ↥Y))
    (a : ↥(Subtype.val ⁻¹' A : Set ↥X)) {t : Set.Ioc (0 : ℝ) 1} (ht : t.1 < 1)
    (hnonpos : 2 * t.1 - 1 ≤ 0) :
    (embedPartialCylinderFun φ w f (PartialMetrizableCylinder.mkCyl a t)).1 =
      mkLowerAC φ w a.1.1 ⟨2 * t.1 - 1, by linarith [(mem_Ioc.mp t.2).1], hnonpos⟩
        (restrictMapToPreimage (X := X) f a).1
        (Or.inr ⟨a.1.2, (restrictMapToPreimage (X := X) f a).2⟩) := by
  dsimp only [embedPartialCylinderFun]
  rw [PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht]
  have hnot : ¬ (0 < 2 * t.1 - 1) := not_lt.mpr hnonpos
  simp only [hnot, ↓reduceDIte]

private lemma embedPartialCylinderFun_coord {A : Set M} (f : C(↥A, ↥Y))
    (z : PartialMetrizableCylinder (Subtype.val ⁻¹' A : Set ↥X)
      (restrictMapToPreimage (X := X) f)) :
    (embedPartialCylinderFun φ w f z).1.toJoin.coord = z.toJoin.coord := by
  induction z using PartialMetrizableCylinder.ind with
  | top x =>
    rw [embedPartialCylinderFun_mkTop, coe_inclDomFC, toJoin_inclDomAC,
      PartialMetrizableCylinder.toJoin_mkTop, MetrizableJoin.coord_left, MetrizableJoin.coord_left]
  | base y =>
    rw [embedPartialCylinderFun_mkBase, coe_inclCodFC, toJoin_inclCodAC,
      PartialMetrizableCylinder.toJoin_mkBase, MetrizableJoin.coord_right,
      MetrizableJoin.coord_right]
  | cyl a t ht =>
    rw [PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht, MetrizableJoin.coord_mid]
    by_cases hpos : 0 < 2 * t.1 - 1
    · rw [embedPartialCylinderFun_mkCyl_pos φ w f a ht hpos, toJoin_mkUpperAC_coord]
    · rw [embedPartialCylinderFun_mkCyl_nonpos φ w f a ht (not_lt.mp hpos), toJoin_mkLowerAC,
        MetrizableJoin.coord_mid, coe_iocNegToIoo]

private lemma embedPartialCylinderFun_leftProj {A : Set M} (f : C(↥A, ↥Y))
    (z : PartialMetrizableCylinder (Subtype.val ⁻¹' A : Set ↥X)
      (restrictMapToPreimage (X := X) f)) (x₀ : ↥X) :
    (embedPartialCylinderFun φ w f z).1.toJoin.leftProj x₀.1 = (z.toJoin.leftProj x₀).1 := by
  induction z using PartialMetrizableCylinder.ind with
  | top x =>
    rw [embedPartialCylinderFun_mkTop, coe_inclDomFC, toJoin_inclDomAC,
      PartialMetrizableCylinder.toJoin_mkTop, MetrizableJoin.leftProj_left,
      MetrizableJoin.leftProj_left]
  | base y =>
    rw [embedPartialCylinderFun_mkBase, coe_inclCodFC, toJoin_inclCodAC,
      PartialMetrizableCylinder.toJoin_mkBase, MetrizableJoin.leftProj_right,
      MetrizableJoin.leftProj_right]
  | cyl a t ht =>
    rw [PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht, MetrizableJoin.leftProj_mid]
    by_cases hpos : 0 < 2 * t.1 - 1
    · rw [embedPartialCylinderFun_mkCyl_pos φ w f a ht hpos, toJoin_mkUpperAC_leftProj]
    · rw [embedPartialCylinderFun_mkCyl_nonpos φ w f a ht (not_lt.mp hpos), toJoin_mkLowerAC,
        MetrizableJoin.leftProj_mid]

private lemma embedPartialCylinderFun_rightProj_of_nonpos {A : Set M} (f : C(↥A, ↥Y))
    {z : PartialMetrizableCylinder (Subtype.val ⁻¹' A : Set ↥X)
      (restrictMapToPreimage (X := X) f)} (hz : z.toJoin.coord ≤ 0) (y₀ : ↥Y) :
    (embedPartialCylinderFun φ w f z).1.toJoin.rightProj y₀.1 = (z.toJoin.rightProj y₀).1 := by
  induction z using PartialMetrizableCylinder.ind with
  | top x =>
    rw [PartialMetrizableCylinder.toJoin_mkTop, MetrizableJoin.coord_left] at hz; linarith
  | base y =>
    rw [embedPartialCylinderFun_mkBase, coe_inclCodFC, toJoin_inclCodAC,
      PartialMetrizableCylinder.toJoin_mkBase, MetrizableJoin.rightProj_right,
      MetrizableJoin.rightProj_right]
  | cyl a t ht =>
    rw [PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht, MetrizableJoin.coord_mid] at hz
    rw [embedPartialCylinderFun_mkCyl_nonpos φ w f a ht hz, toJoin_mkLowerAC,
      PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht, MetrizableJoin.rightProj_mid,
      MetrizableJoin.rightProj_mid]

private lemma embedPartialCylinderFun_rightProj_mkCyl {A : Set M} (f : C(↥A, ↥Y))
    (g : C(↥(Xᶜ ∪ A), N))
    (hg_compl : ∀ m : ↥(Xᶜ), g ⟨m.1, Or.inl m.2⟩ = (φ m).1)
    (hg_A : ∀ a : ↥A, g ⟨a.1, Or.inr a.2⟩ = (f a).1)
    (a : ↥(Subtype.val ⁻¹' A : Set ↥X)) {t : Set.Ioc (0 : ℝ) 1} (ht : t.1 < 1) (y₀ : ↥Y) :
    let r : unitInterval := ⟨max 0 (2 * t.1 - 1),
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [(mem_Ioc.mp t.2).2])⟩⟩
    have hmem : w.homotopy (a.1.1, r) ∈ Xᶜ ∪ A := by
      by_cases hpos : 0 < 2 * t.1 - 1
      · exact Or.inl (w.notMem_of_pos a.1.1 r (lt_max_of_lt_right hpos))
      · have hr0 : r = 0 := Subtype.ext (max_eq_left (not_lt.mp hpos))
        rw [hr0, w.apply_zero]; exact Or.inr a.2
    (embedPartialCylinderFun φ w f (PartialMetrizableCylinder.mkCyl a t)).1.toJoin.rightProj y₀.1 =
      g ⟨w.homotopy (a.1.1, r), hmem⟩ := by
  intro r hmem
  by_cases hpos : 0 < 2 * t.1 - 1
  · rw [embedPartialCylinderFun_mkCyl_pos φ w f a ht hpos]
    have hlt : (⟨2 * t.1 - 1, hpos, by linarith⟩ : Set.Ioc (0 : ℝ) 1).1 < 1 := by
      dsimp; linarith
    rw [toJoin_mkUpperAC_of_lt φ w a.1.1 hlt, MetrizableJoin.rightProj_mid]
    have hr_eq : iocPosToIcc (⟨2 * t.1 - 1, hpos, by linarith⟩ : Set.Ioc (0 : ℝ) 1) = r :=
      Subtype.ext (max_eq_right hpos.le).symm
    have hm_eq : (⟨w.homotopy (a.1.1, r), hmem⟩ : ↥(Xᶜ ∪ A)) =
        ⟨w.homotopy (a.1.1, iocPosToIcc ⟨2 * t.1 - 1, hpos, by linarith⟩),
          Or.inl (w.notMem_of_pos _ _ hpos)⟩ :=
      Subtype.ext (congrArg w.homotopy (Prod.ext rfl hr_eq.symm))
    rw [hm_eq]
    exact (hg_compl ⟨w.homotopy (a.1.1, iocPosToIcc ⟨2 * t.1 - 1, hpos, by linarith⟩),
      w.notMem_of_pos _ _ hpos⟩).symm
  · rw [embedPartialCylinderFun_mkCyl_nonpos φ w f a ht (not_lt.mp hpos), toJoin_mkLowerAC,
      MetrizableJoin.rightProj_mid]
    have hr0 : r = 0 := Subtype.ext (max_eq_left (not_lt.mp hpos))
    have hm_eq : (⟨w.homotopy (a.1.1, r), hmem⟩ : ↥(Xᶜ ∪ A)) = ⟨a.1.1, Or.inr a.2⟩ := by
      apply Subtype.ext; change w.homotopy (a.1.1, r) = a.1.1; rw [hr0, w.apply_zero]
    rw [hm_eq, hg_A ⟨a.1.1, a.2⟩]; rfl

private lemma embedPartialCylinderFun_injective {A : Set M} (f : C(↥A, ↥Y)) :
    Injective (embedPartialCylinderFun φ w f) := fun z₁ z₂ hz ↦ by
  have hcoord : z₁.toJoin.coord = z₂.toJoin.coord := by
    rw [← embedPartialCylinderFun_coord φ w f z₁, ← embedPartialCylinderFun_coord φ w f z₂, hz]
  induction z₁ using PartialMetrizableCylinder.ind with
  | top x₁ =>
    induction z₂ using PartialMetrizableCylinder.ind with
    | top x₂ =>
      have hl := congrArg (fun p : FineShapeCylinder φ w ↦ p.1.toJoin.leftProj x₁.1) hz
      rw [embedPartialCylinderFun_leftProj, embedPartialCylinderFun_leftProj,
        PartialMetrizableCylinder.toJoin_mkTop, PartialMetrizableCylinder.toJoin_mkTop,
        MetrizableJoin.leftProj_left, MetrizableJoin.leftProj_left] at hl
      exact congrArg PartialMetrizableCylinder.mkTop (Subtype.ext hl)
    | base y₂ =>
      rw [PartialMetrizableCylinder.toJoin_mkTop, PartialMetrizableCylinder.toJoin_mkBase,
        MetrizableJoin.coord_left, MetrizableJoin.coord_right] at hcoord; linarith
    | cyl a₂ t₂ ht₂ =>
      rw [PartialMetrizableCylinder.toJoin_mkTop, PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht₂,
        MetrizableJoin.coord_left, MetrizableJoin.coord_mid] at hcoord; linarith
  | base y₁ =>
    induction z₂ using PartialMetrizableCylinder.ind with
    | top x₂ =>
      rw [PartialMetrizableCylinder.toJoin_mkBase, PartialMetrizableCylinder.toJoin_mkTop,
        MetrizableJoin.coord_right, MetrizableJoin.coord_left] at hcoord; linarith
    | base y₂ =>
      have hle1 : (PartialMetrizableCylinder.mkBase (L := Subtype.val ⁻¹' A)
          (f := restrictMapToPreimage (X := X) f) y₁).toJoin.coord ≤ 0 := by
        rw [PartialMetrizableCylinder.toJoin_mkBase, MetrizableJoin.coord_right]; norm_num
      have hle2 : (PartialMetrizableCylinder.mkBase (L := Subtype.val ⁻¹' A)
          (f := restrictMapToPreimage (X := X) f) y₂).toJoin.coord ≤ 0 := by
        rw [PartialMetrizableCylinder.toJoin_mkBase, MetrizableJoin.coord_right]; norm_num
      have hr := congrArg (fun p : FineShapeCylinder φ w ↦ p.1.toJoin.rightProj y₁.1) hz
      rw [embedPartialCylinderFun_rightProj_of_nonpos φ w f hle1 y₁,
        embedPartialCylinderFun_rightProj_of_nonpos φ w f hle2 y₁,
        PartialMetrizableCylinder.toJoin_mkBase, PartialMetrizableCylinder.toJoin_mkBase,
        MetrizableJoin.rightProj_right, MetrizableJoin.rightProj_right] at hr
      exact congrArg PartialMetrizableCylinder.mkBase (Subtype.ext hr)
    | cyl a₂ t₂ ht₂ =>
      rw [PartialMetrizableCylinder.toJoin_mkBase, PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht₂,
        MetrizableJoin.coord_right, MetrizableJoin.coord_mid] at hcoord
      linarith [(mem_Ioc.mp t₂.2).1]
  | cyl a₁ t₁ ht₁ =>
    induction z₂ using PartialMetrizableCylinder.ind with
    | top x₂ =>
      rw [PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht₁, PartialMetrizableCylinder.toJoin_mkTop,
        MetrizableJoin.coord_mid, MetrizableJoin.coord_left] at hcoord; linarith
    | base y₂ =>
      rw [PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht₁, PartialMetrizableCylinder.toJoin_mkBase,
        MetrizableJoin.coord_mid, MetrizableJoin.coord_right] at hcoord
      linarith [(mem_Ioc.mp t₁.2).1]
    | cyl a₂ t₂ ht₂ =>
      rw [PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht₁,
        PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht₂,
        MetrizableJoin.coord_mid, MetrizableJoin.coord_mid] at hcoord
      have ht : t₁ = t₂ := Subtype.ext (by linarith)
      have hl := congrArg (fun p : FineShapeCylinder φ w ↦ p.1.toJoin.leftProj a₁.1.1) hz
      rw [embedPartialCylinderFun_leftProj, embedPartialCylinderFun_leftProj,
        PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht₁,
        PartialMetrizableCylinder.toJoin_mkCyl_of_lt ht₂,
        MetrizableJoin.leftProj_mid, MetrizableJoin.leftProj_mid] at hl
      have ha : a₁ = a₂ := Subtype.ext (Subtype.ext hl)
      rw [ha, ht]

private lemma continuous_embedPartialCylinderFun {A : Set M} (f : C(↥A, ↥Y))
    (hext : ExtendsOnSubspace X φ A f) :
    Continuous (embedPartialCylinderFun φ w f) := by
  obtain ⟨g, hg_compl, hg_A⟩ := (extendsOnSubspace_iff X φ A f).mp hext
  refine SeqContinuous.continuous fun u z huz ↦ ?_
  rw [FineShapeCylinder.isEmbedding_toAC.tendsto_nhds_iff,
    ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff]
  change Tendsto (fun k ↦ (embedPartialCylinderFun φ w f (u k)).1.toJoin) atTop
    (𝓝 (embedPartialCylinderFun φ w f z).1.toJoin)
  have hjoin : Tendsto (fun k ↦ (u k).toJoin) atTop (𝓝 z.toJoin) :=
    PartialMetrizableCylinder.isEmbedding_toJoin.tendsto_nhds_iff.mp huz
  induction z using PartialMetrizableCylinder.ind with
  | top x =>
    rw [embedPartialCylinderFun_mkTop, coe_inclDomFC, toJoin_inclDomAC,
      MetrizableJoin.tendsto_left_iff_seq]
    rw [PartialMetrizableCylinder.toJoin_mkTop, MetrizableJoin.tendsto_left_iff_seq] at hjoin
    refine ⟨hjoin.1.congr fun k ↦ (embedPartialCylinderFun_coord φ w f (u k)).symm, ?_⟩
    exact (continuous_subtype_val.continuousAt.tendsto.comp hjoin.2).congr
      fun k ↦ (embedPartialCylinderFun_leftProj φ w f (u k) x).symm
  | base y =>
    rw [embedPartialCylinderFun_mkBase, coe_inclCodFC, toJoin_inclCodAC,
      MetrizableJoin.tendsto_right_iff_seq]
    rw [PartialMetrizableCylinder.toJoin_mkBase, MetrizableJoin.tendsto_right_iff_seq] at hjoin
    have hnonpos : ∀ᶠ k in atTop, (u k).toJoin.coord ≤ 0 :=
      (hjoin.1.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mono fun _ hk ↦ le_of_lt hk
    refine ⟨hjoin.1.congr fun k ↦ (embedPartialCylinderFun_coord φ w f (u k)).symm, ?_⟩
    exact (continuous_subtype_val.continuousAt.tendsto.comp hjoin.2).congr'
      (hnonpos.mono fun k hk ↦ (embedPartialCylinderFun_rightProj_of_nonpos φ w f hk y).symm)
  | cyl a t ht =>
    have hseq := (PartialMetrizableCylinder.tendsto_mkCyl_iff_seq ht).mp huz
    have hcoord : Tendsto (fun k ↦ (u k).toJoin.coord) atTop (𝓝 (2 * t.1 - 1)) := by
      have hmul := (tendsto_const_nhds (x := (2 : ℝ)).mul hseq.1).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      refine hmul.congr fun k ↦ ?_
      rw [PartialMetrizableCylinder.coe_height]; ring
    have hIoo : ∀ᶠ k in atTop, ((u k).height : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      hseq.1.eventually (isOpen_Ioo.mem_nhds ⟨(mem_Ioc.mp t.2).1, ht⟩)
    let r₀ : unitInterval := ⟨max 0 (2 * t.1 - 1),
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [(mem_Ioc.mp t.2).2])⟩⟩
    have hmem₀ : w.homotopy (a.1.1, r₀) ∈ Xᶜ ∪ A := by
      by_cases hpos : 0 < 2 * t.1 - 1
      · exact Or.inl (w.notMem_of_pos a.1.1 r₀ (lt_max_of_lt_right hpos))
      · have hr0 : r₀ = 0 := Subtype.ext (max_eq_left (not_lt.mp hpos))
        rw [hr0, w.apply_zero]; exact Or.inr a.2
    let rSeq : ℕ → unitInterval := fun k ↦ ⟨max 0 (u k).toJoin.coord,
      ⟨le_max_left _ _, max_le zero_le_one (u k).toJoin.coord_le_one⟩⟩
    have hrSeq : Tendsto rSeq atTop (𝓝 r₀) :=
      tendsto_subtype_rng.mpr (tendsto_const_nhds.max hcoord)
    have hleftM : Tendsto (fun k ↦ ((u k).toJoin.leftProj a.1).1) atTop (𝓝 a.1.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hseq.2
    have hH : Tendsto (fun k ↦ w.homotopy (((u k).toJoin.leftProj a.1).1, rSeq k)) atTop
        (𝓝 (w.homotopy (a.1.1, r₀))) :=
      w.homotopy.continuous.continuousAt.tendsto.comp (hleftM.prodMk_nhds hrSeq)
    classical
    let pSeq : ℕ → ↥(Xᶜ ∪ A) := fun k ↦
      if hk : w.homotopy (((u k).toJoin.leftProj a.1).1, rSeq k) ∈ Xᶜ ∪ A then
        ⟨w.homotopy (((u k).toJoin.leftProj a.1).1, rSeq k), hk⟩
      else ⟨w.homotopy (a.1.1, r₀), hmem₀⟩
    have hpMem : ∀ᶠ k in atTop,
        w.homotopy (((u k).toJoin.leftProj a.1).1, rSeq k) ∈ Xᶜ ∪ A := by
      filter_upwards [hIoo] with k hk
      induction huk : u k using PartialMetrizableCylinder.ind with
      | top x =>
        exfalso; rw [huk, PartialMetrizableCylinder.height_mkTop, Icc.coe_one] at hk
        exact hk.2.ne rfl
      | base y =>
        exfalso; rw [huk, PartialMetrizableCylinder.height_mkBase, Icc.coe_zero] at hk
        exact hk.1.ne' rfl
      | cyl ak tk htk =>
        by_cases hpos : 0 < 2 * tk.1 - 1
        · refine Or.inl (w.notMem_of_pos _ _ ?_)
          change 0 < max 0 (u k).toJoin.coord
          rw [huk, PartialMetrizableCylinder.toJoin_mkCyl_of_lt htk, MetrizableJoin.coord_mid]
          exact lt_max_of_lt_right hpos
        · have hrk0 : rSeq k = 0 := Subtype.ext (by
            change max 0 (u k).toJoin.coord = 0
            rw [huk, PartialMetrizableCylinder.toJoin_mkCyl_of_lt htk, MetrizableJoin.coord_mid]
            exact max_eq_left (not_lt.mp hpos))
          rw [hrk0, w.apply_zero, PartialMetrizableCylinder.leftProj_mkCyl]
          exact Or.inr ak.2
    have hpLim : Tendsto pSeq atTop (𝓝 ⟨w.homotopy (a.1.1, r₀), hmem₀⟩) := by
      rw [tendsto_subtype_rng]
      refine hH.congr' (hpMem.mono fun k hk ↦ ?_)
      dsimp only [pSeq]; rw [dite_eq_left hk]
    have hgLim : Tendsto (fun k ↦ g (pSeq k)) atTop (𝓝 (g ⟨w.homotopy (a.1.1, r₀), hmem₀⟩)) :=
      g.continuous.continuousAt.tendsto.comp hpLim
    have hrightLim : Tendsto
        (fun k ↦ (embedPartialCylinderFun φ w f (u k)).1.toJoin.rightProj
          (g ⟨w.homotopy (a.1.1, r₀), hmem₀⟩)) atTop
        (𝓝 (g ⟨w.homotopy (a.1.1, r₀), hmem₀⟩)) := by
      refine hgLim.congr' ((hIoo.and hpMem).mono fun k ⟨hk, hmk⟩ ↦ ?_)
      dsimp only [pSeq]; rw [dite_eq_left hmk]
      revert hmk
      induction huk : u k using PartialMetrizableCylinder.ind with
      | top x =>
        intro _; exfalso; rw [huk, PartialMetrizableCylinder.height_mkTop, Icc.coe_one] at hk
        exact hk.2.ne rfl
      | base y =>
        intro _; exfalso; rw [huk, PartialMetrizableCylinder.height_mkBase, Icc.coe_zero] at hk
        exact hk.1.ne' rfl
      | cyl ak tk htk =>
        intro hmk
        have hright_eq := embedPartialCylinderFun_rightProj_mkCyl φ w f g hg_compl hg_A ak htk
          (restrictMapToPreimage (X := X) f a)
        have hval_eq :
            (embedPartialCylinderFun φ w f
                (PartialMetrizableCylinder.mkCyl ak tk)).1.toJoin.rightProj
              (g ⟨w.homotopy (a.1.1, r₀), hmem₀⟩) =
            (embedPartialCylinderFun φ w f
                (PartialMetrizableCylinder.mkCyl ak tk)).1.toJoin.rightProj
              (restrictMapToPreimage (X := X) f a).1 := by
          by_cases hpos : 0 < 2 * tk.1 - 1
          · rw [embedPartialCylinderFun_mkCyl_pos φ w f ak htk hpos,
              toJoin_mkUpperAC_of_lt φ w ak.1.1 (by dsimp; linarith),
              MetrizableJoin.rightProj_mid, MetrizableJoin.rightProj_mid]
          · rw [embedPartialCylinderFun_mkCyl_nonpos φ w f ak htk (not_lt.mp hpos),
              toJoin_mkLowerAC, MetrizableJoin.rightProj_mid, MetrizableJoin.rightProj_mid]
        rw [hval_eq, hright_eq]
        refine congrArg g (Subtype.ext (congrArg w.homotopy (Prod.ext ?_ (Subtype.ext ?_))))
        · rw [PartialMetrizableCylinder.leftProj_mkCyl]
        · change max 0 (u k).toJoin.coord = max 0 (2 * tk.1 - 1)
          rw [huk, PartialMetrizableCylinder.toJoin_mkCyl_of_lt htk, MetrizableJoin.coord_mid]
    have htarget : (embedPartialCylinderFun φ w f (PartialMetrizableCylinder.mkCyl a t)).1.toJoin =
        MetrizableJoin.mid a.1.1 ⟨2 * t.1 - 1, by linarith [(mem_Ioc.mp t.2).1], by linarith⟩
          (g ⟨w.homotopy (a.1.1, r₀), hmem₀⟩) := by
      have hrt := embedPartialCylinderFun_rightProj_mkCyl φ w f g hg_compl hg_A a ht
        (restrictMapToPreimage (X := X) f a)
      by_cases hpos : 0 < 2 * t.1 - 1
      · rw [embedPartialCylinderFun_mkCyl_pos φ w f a ht hpos,
          toJoin_mkUpperAC_of_lt φ w a.1.1 (by dsimp; linarith)] at hrt ⊢
        rw [MetrizableJoin.rightProj_mid] at hrt
        rw [hrt]
        exact congrArg (fun s ↦ MetrizableJoin.mid a.1.1 s _) (Subtype.ext (by simp))
      · rw [embedPartialCylinderFun_mkCyl_nonpos φ w f a ht (not_lt.mp hpos),
          toJoin_mkLowerAC] at hrt ⊢
        rw [MetrizableJoin.rightProj_mid] at hrt
        rw [hrt]
        exact congrArg (fun s ↦ MetrizableJoin.mid a.1.1 s _) (Subtype.ext (coe_iocNegToIoo _))
    rw [htarget, MetrizableJoin.tendsto_mid_iff_seq]
    exact ⟨hcoord.congr fun k ↦ (embedPartialCylinderFun_coord φ w f (u k)).symm,
      hleftM.congr fun k ↦ (embedPartialCylinderFun_leftProj φ w f (u k) a.1).symm,
      hrightLim⟩

private lemma isInducing_of_seq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MetrizableSpace B] {F : A → B} (hcont : Continuous F)
    (hseq : ∀ (u : ℕ → A) (a : A), Tendsto (F ∘ u) atTop (𝓝 (F a)) → Tendsto u atTop (𝓝 a)) :
    IsInducing F := by
  let : MetricSpace B := metrizableSpaceMetric B
  rw [isInducing_iff_nhds]
  intro a
  refine le_antisymm hcont.continuousAt.tendsto.le_comap fun U hU ↦ ?_
  by_contra hnot
  rw [mem_comap] at hnot
  push Not at hnot
  have hex : ∀ k : ℕ, ∃ x : A, dist (F x) (F a) < 1 / ((k : ℝ) + 1) ∧ x ∉ U := by
    intro k
    have hsub := hnot (Metric.ball (F a) (1 / ((k : ℝ) + 1)))
      (Metric.ball_mem_nhds (F a) (by positivity))
    obtain ⟨x, hx1, hx2⟩ := Set.not_subset.mp hsub
    exact ⟨x, Metric.mem_ball.mp hx1, hx2⟩
  choose u hu_dist hu_notU using hex
  have hFu : Tendsto (F ∘ u) atTop (𝓝 (F a)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (hinv.eventually (eventually_lt_nhds hε)).mono fun k hk ↦ (hu_dist k).trans hk
  have hu := hseq u a hFu
  obtain ⟨k, hk⟩ := (hu.eventually hU).exists
  exact hu_notU k hk

/-- **Proposition 6.7 (`embed_MC`)** (`fSh_frac.tex:1832-1855`): continuous map embedding the
partial metrizable mapping cylinder `MC_X(f)` into `FC(φ, w)` whenever `φ` extends on `A ⊆ X`
by `f : C(↥A, ↥Y)`. -/
noncomputable def embedPartialCylinder {A : Set M} (f : C(↥A, ↥Y))
    (hext : ExtendsOnSubspace X φ A f) :
    C(PartialMetrizableCylinder (Subtype.val ⁻¹' A : Set ↥X)
      (restrictMapToPreimage (X := X) f), FineShapeCylinder φ w) :=
  ⟨embedPartialCylinderFun φ w f, continuous_embedPartialCylinderFun φ w f hext⟩

/-- On top-face points `mkTop x`, `embedPartialCylinder` coincides with `inclDomFC`. -/
@[simp] theorem embedPartialCylinder_mkTop {A : Set M} (f : C(↥A, ↥Y))
    (hext : ExtendsOnSubspace X φ A f) (x : ↥X) :
    embedPartialCylinder φ w f hext (PartialMetrizableCylinder.mkTop x) = inclDomFC φ w x :=
  embedPartialCylinderFun_mkTop φ w f x

/-- On base points `mkBase y`, `embedPartialCylinder` coincides with `inclCodFC`. -/
@[simp] theorem embedPartialCylinder_mkBase {A : Set M} (f : C(↥A, ↥Y))
    (hext : ExtendsOnSubspace X φ A f) (y : ↥Y) :
    embedPartialCylinder φ w f hext (PartialMetrizableCylinder.mkBase y) = inclCodFC φ w y :=
  embedPartialCylinderFun_mkBase φ w f y

/-- **Proposition 6.7 (`embed_MC`, embedding)** (`fSh_frac.tex:1835-1837`):
`embedPartialCylinder φ w f hext` is a topological embedding of `MC_X(f)` into `FC(φ, w)`. -/
theorem isEmbedding_embedPartialCylinder {A : Set M} (f : C(↥A, ↥Y))
    (hext : ExtendsOnSubspace X φ A f) :
    IsEmbedding (embedPartialCylinder φ w f hext) := by
  refine ⟨isInducing_of_seq (embedPartialCylinder φ w f hext).continuous fun u z hu ↦ ?_,
    embedPartialCylinderFun_injective φ w f⟩
  have hjoin : Tendsto (fun k ↦ (embedPartialCylinderFun φ w f (u k)).1.toJoin) atTop
      (𝓝 (embedPartialCylinderFun φ w f z).1.toJoin) :=
    ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff.mp
      (FineShapeCylinder.isEmbedding_toAC.tendsto_nhds_iff.mp hu)
  induction z using PartialMetrizableCylinder.ind with
  | top x =>
    rw [embedPartialCylinderFun_mkTop, coe_inclDomFC, toJoin_inclDomAC,
      MetrizableJoin.tendsto_left_iff_seq] at hjoin
    rw [PartialMetrizableCylinder.tendsto_mkTop_iff_seq]
    refine ⟨?_, tendsto_subtype_rng.mpr (hjoin.2.congr fun k ↦
      embedPartialCylinderFun_leftProj φ w f (u k) x)⟩
    have hc : Tendsto (fun k ↦ (u k).toJoin.coord) atTop (𝓝 1) :=
      hjoin.1.congr fun k ↦ embedPartialCylinderFun_coord φ w f (u k)
    simpa [PartialMetrizableCylinder.coe_height] using
      (hc.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
  | base y =>
    rw [embedPartialCylinderFun_mkBase, coe_inclCodFC, toJoin_inclCodAC,
      MetrizableJoin.tendsto_right_iff_seq] at hjoin
    rw [PartialMetrizableCylinder.tendsto_mkBase_iff_seq]
    have hc : Tendsto (fun k ↦ (u k).toJoin.coord) atTop (𝓝 (-1)) :=
      hjoin.1.congr fun k ↦ embedPartialCylinderFun_coord φ w f (u k)
    have hnonpos : ∀ᶠ k in atTop, (u k).toJoin.coord ≤ 0 :=
      (hc.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mono fun _ hk ↦ le_of_lt hk
    refine ⟨by simpa [PartialMetrizableCylinder.coe_height] using
        (hc.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2,
      tendsto_subtype_rng.mpr (hjoin.2.congr' (hnonpos.mono fun k hk ↦
        embedPartialCylinderFun_rightProj_of_nonpos φ w f hk y))⟩
  | cyl a t ht =>
    rw [PartialMetrizableCylinder.tendsto_mkCyl_iff_seq ht]
    have hmid : ∃ n₀ : N, (embedPartialCylinderFun φ w f
        (PartialMetrizableCylinder.mkCyl a t)).1.toJoin =
        MetrizableJoin.mid a.1.1
          ⟨2 * t.1 - 1, by linarith [(mem_Ioc.mp t.2).1], by linarith⟩ n₀ := by
      by_cases hpos : 0 < 2 * t.1 - 1
      · rw [embedPartialCylinderFun_mkCyl_pos φ w f a ht hpos,
          toJoin_mkUpperAC_of_lt φ w a.1.1 (by dsimp; linarith)]
        exact ⟨_, rfl⟩
      · rw [embedPartialCylinderFun_mkCyl_nonpos φ w f a ht (not_lt.mp hpos), toJoin_mkLowerAC]
        exact ⟨_, congrArg (fun s ↦ MetrizableJoin.mid a.1.1 s _) (Subtype.ext (coe_iocNegToIoo _))⟩
    obtain ⟨n₀, hn₀⟩ := hmid
    rw [hn₀, MetrizableJoin.tendsto_mid_iff_seq] at hjoin
    have hc : Tendsto (fun k ↦ (u k).toJoin.coord) atTop (𝓝 (2 * t.1 - 1)) :=
      hjoin.1.congr fun k ↦ embedPartialCylinderFun_coord φ w f (u k)
    have hht : Tendsto (fun k ↦ ((u k).height : ℝ)) atTop (𝓝 t.1) := by
      have hdiv := (hc.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 2
      have ht_eq : (2 * t.1 - 1 + 1) / 2 = t.1 := by ring
      rw [ht_eq] at hdiv
      exact hdiv.congr fun k ↦ (PartialMetrizableCylinder.coe_height (u k)).symm
    exact ⟨hht, tendsto_subtype_rng.mpr (hjoin.2.1.congr fun k ↦
      embedPartialCylinderFun_leftProj φ w f (u k) a.1)⟩

/-- **Proposition 6.7 (`embed_MC`, homotopy consequence)** (`fSh_frac.tex:1837-1839`):
if `φ` extends on `A ⊆ X` by `f : C(↥A, ↥Y)`, then `inclCodFC ∘ f ≃ inclDomFC|_A` in `FC(φ, w)`.
-/
theorem homotopic_inclCodFC_comp_inclDomFC_restrict {A : Set M} (hAX : A ⊆ X) (f : C(↥A, ↥Y))
    (hext : ExtendsOnSubspace X φ A f) :
    ContinuousMap.Homotopic ((inclCodFC φ w).comp f)
      ((inclDomFC φ w).comp
        (⟨fun a : ↥A ↦ ⟨a.1, hAX a.2⟩,
          continuous_subtype_val.subtype_mk fun a ↦ hAX a.2⟩ : C(↥A, ↥X))) := by
  let e : C(↥A, ↥(Subtype.val ⁻¹' A : Set ↥X)) :=
    ⟨fun a ↦ ⟨⟨a.1, hAX a.2⟩, a.2⟩,
      (continuous_subtype_val.subtype_mk fun a ↦ hAX a.2).subtype_mk fun a ↦ a.2⟩
  obtain ⟨H⟩ := PartialMetrizableCylinder.mkTopRestrict_homotopic_mkBase_comp
    (Subtype.val ⁻¹' A : Set ↥X) (restrictMapToPreimage (X := X) f)
  refine ⟨⟨⟨fun p ↦ embedPartialCylinder φ w f hext (H.symm (p.1, e p.2)),
    (embedPartialCylinder φ w f hext).continuous.comp
      (H.symm.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))⟩,
    fun a ↦ ?_, fun a ↦ ?_⟩⟩
  · change embedPartialCylinder φ w f hext (H.symm (0, e a)) = inclCodFC φ w (f a)
    rw [H.symm.apply_zero]
    exact embedPartialCylinder_mkBase φ w f hext (f a)
  · change embedPartialCylinder φ w f hext (H.symm (1, e a)) = inclDomFC φ w ⟨a.1, hAX a.2⟩
    rw [H.symm.apply_one]
    exact embedPartialCylinder_mkTop φ w f hext ⟨a.1, hAX a.2⟩

private noncomputable def partialCylinderSetCongr {P Q : Type*} [TopologicalSpace P]
    [TopologicalSpace Q] {L₁ L₂ : Set P} (hL : L₁ = L₂) {f₁ : C(↥L₁, Q)} {f₂ : C(↥L₂, Q)}
    (hf : ∀ x (hx : x ∈ L₁), f₁ ⟨x, hx⟩ = f₂ ⟨x, hL ▸ hx⟩) :
    PartialMetrizableCylinder L₁ f₁ ≃ₜ PartialMetrizableCylinder L₂ f₂ := by
  subst hL
  have hfeq : f₁ = f₂ := by ext x; exact hf x.1 x.2
  subst hfeq
  exact Homeomorph.refl _

/-- Full-cylinder specialization (`A = X`) of Proposition 6.7: embedding `MC(f)` into `FC(φ, w)`
whenever `φ` extends on all of `X` by `f : C(↥X, ↥Y)`. -/
noncomputable def embedMappingCylinder (f : C(↥X, ↥Y)) (hext : ExtendsOnSubspace X φ X f) :
    C(MetrizableCylinder f, FineShapeCylinder φ w) := by
  let fU : C(↥(Set.univ : Set ↥X), ↥Y) :=
    f.comp (Homeomorph.Set.univ ↥X : C(↥(Set.univ : Set ↥X), ↥X))
  have hpreU : (Set.univ : Set ↥X) = (Subtype.val ⁻¹' X : Set ↥X) := by ext x; simp
  let eDom : PartialMetrizableCylinder (Set.univ : Set ↥X) fU ≃ₜ
      PartialMetrizableCylinder (Subtype.val ⁻¹' X : Set ↥X) (restrictMapToPreimage (X := X) f) :=
    partialCylinderSetCongr hpreU (fun _ _ ↦ rfl)
  exact (embedPartialCylinder φ w f hext).comp
    ((eDom : C(PartialMetrizableCylinder (Set.univ : Set ↥X) fU,
        PartialMetrizableCylinder (Subtype.val ⁻¹' X : Set ↥X)
          (restrictMapToPreimage (X := X) f))).comp
      ((PartialMetrizableCylinder.univHomeomorph f).symm :
        C(MetrizableCylinder f, PartialMetrizableCylinder (Set.univ : Set ↥X) fU)))

/-- Full-cylinder specialization of Proposition 6.7: `embedMappingCylinder` is a topological
embedding. -/
theorem isEmbedding_embedMappingCylinder (f : C(↥X, ↥Y)) (hext : ExtendsOnSubspace X φ X f) :
    IsEmbedding (embedMappingCylinder φ w f hext) := by
  let fU : C(↥(Set.univ : Set ↥X), ↥Y) :=
    f.comp (Homeomorph.Set.univ ↥X : C(↥(Set.univ : Set ↥X), ↥X))
  have hpreU : (Set.univ : Set ↥X) = (Subtype.val ⁻¹' X : Set ↥X) := by ext x; simp
  let eDom : PartialMetrizableCylinder (Set.univ : Set ↥X) fU ≃ₜ
      PartialMetrizableCylinder (Subtype.val ⁻¹' X : Set ↥X) (restrictMapToPreimage (X := X) f) :=
    partialCylinderSetCongr hpreU (fun _ _ ↦ rfl)
  exact (isEmbedding_embedPartialCylinder φ w f hext).comp
    (eDom.isEmbedding.comp (PartialMetrizableCylinder.univHomeomorph f).symm.isEmbedding)

/-- Full-cylinder specialization of Proposition 6.7: if `φ` extends on all of `X` by
`f : C(↥X, ↥Y)`, then `inclCodFC ∘ f ≃ inclDomFC` in `FC(φ, w)`. -/
theorem homotopic_inclCodFC_comp_inclDomFC (f : C(↥X, ↥Y)) (hext : ExtendsOnSubspace X φ X f) :
    ContinuousMap.Homotopic ((inclCodFC φ w).comp f) (inclDomFC φ w) := by
  obtain ⟨H⟩ := homotopic_inclCodFC_comp_inclDomFC_restrict φ w subset_rfl f hext
  exact ⟨⟨H.toContinuousMap, H.map_zero_left, fun x ↦ H.map_one_left x⟩⟩

end Prop67

end Papers.arxiv_2311_11624
