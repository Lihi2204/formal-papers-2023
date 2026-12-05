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

public import PaperLib.Topology.Metrizable.CylinderDeformation
public import PaperLib.Topology.Metrizable.PartialCylinder
public import Papers.arxiv_2311_11624.Approaching
public import Papers.arxiv_2311_11624.ApproachingCylinder
public import Papers.arxiv_2311_11624.ApproachingCylinderGluing
public import Papers.arxiv_2311_11624.ApproachingCylinderIso
public import Papers.arxiv_2311_11624.ApproachingCylinderProps
public import Papers.arxiv_2311_11624.FdrEmbedding
public import Papers.arxiv_2311_11624.FineShape

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Papers.arxiv_2311_11624.FdrComposition

/-!
# Fine Shape Mapping Cylinder: FDR Property and Fraction Representation (§6 Part 2a)

This module formalizes Proposition 6.4, Corollary 6.5,
and Introduction Theorem 1.3 of Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left
fraction localization* (`arXiv:2311.11624`, `fSh_frac.tex:193-198, 1770-1810`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-step approaching SDR (`acRetractDeform`, `isApproachingMap_acRetractDeform`)**: the
   `(FC(φ, w) × [0, 1])`-`FC(φ, w)`-approaching strong deformation retraction of
   `AC(φ, w) \ FC(φ, w)` onto `N \ Y` via the complement gluing
   `MC(p) ∪_{(M \ X) × (N \ Y)} MC(q)`.
2. **Proposition 6.4 (`FC_fdr`)**: the standard codomain inclusion `i : Y ↪ FC(φ, w)` is an
   FDR-embedding (`fdrWitness_inclCodFC`, `isFdrEmbedding_inclCodFC`, `fdrWitness_inclCodFC_emb`,
   `isFdrEmbedding_inclCodFC_emb`) and satisfies `[i]_{fSh}⁻¹ ∘ [u]_{fSh} = [φ]`
   (`fineShapeHom_inclCodFC_emb_comp`, `fineShapeCat_inclDomFC_emb_comp_inv_inclCodFC_emb`).
3. **Corollary 6.5 (`fSh_represent`) and Introduction Theorem 1.3**: every fine shape morphism
   `c : FineShapeHom X Y` is represented as `[i]_{fSh}⁻¹ ∘ [u]_{fSh}` for closed embeddings
   `u : X ↪ Z` and `i : Y ↪ Z` with `i` an FDR-embedding (hence a fine shape equivalence)
   (`exists_fSh_cospan_closedEmbedding_repr`).
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u v w

/-! ### 1. Approaching Strong Deformation Retraction of `AC(φ, w) \ FC(φ, w)` onto `N \ Y` -/

section ApproachingSDR

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  [MetrizableSpace M] [MetrizableSpace N]
  {X : Set M} {Y : Set N} (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)

private abbrev GluingProd (φ : C(↥(Xᶜ), ↥(Yᶜ))) :=
  ClosedGluing (MetrizableCylinder.mkBase (f := graphMap φ))
    (MetrizableCylinder.mkTop (f := sndComplMap))

private lemma isClosedEmbedding_gluingProd_inl :
    IsClosedEmbedding (ClosedGluing.inl (i₁ := MetrizableCylinder.mkBase (f := graphMap φ))
      (i₂ := MetrizableCylinder.mkTop (f := sndComplMap))) :=
  ClosedGluing.isClosedEmbedding_inl
    MetrizableCylinder.isClosedEmbedding_mkBase MetrizableCylinder.isClosedEmbedding_mkTop

private lemma isClosedEmbedding_gluingProd_inr :
    IsClosedEmbedding (ClosedGluing.inr (i₁ := MetrizableCylinder.mkBase (f := graphMap φ))
      (i₂ := MetrizableCylinder.mkTop (f := sndComplMap))) :=
  ClosedGluing.isClosedEmbedding_inr
    MetrizableCylinder.isClosedEmbedding_mkBase MetrizableCylinder.isClosedEmbedding_mkTop

private noncomputable def gluingStep1Retract :
    C(GluingProd φ, MetrizableCylinder (sndComplMap (X := X) (Y := Y))) :=
  ClosedGluing.lift
    ⟨fun c ↦ MetrizableCylinder.mkTop (MetrizableCylinder.proj (graphMap φ) c),
      MetrizableCylinder.continuous_mkTop.comp (MetrizableCylinder.proj (graphMap φ)).continuous⟩
    (ContinuousMap.id _)
    (fun p ↦ by simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply,
      MetrizableCylinder.proj_mkBase])

private lemma gluingStep1Retract_inl (c : MetrizableCylinder (graphMap φ)) :
    gluingStep1Retract φ (ClosedGluing.inl c) =
      MetrizableCylinder.mkTop (MetrizableCylinder.proj (graphMap φ) c) :=
  ClosedGluing.lift_inl _ _ _ c

private lemma gluingStep1Retract_inr (d : MetrizableCylinder (sndComplMap (X := X) (Y := Y))) :
    gluingStep1Retract φ (ClosedGluing.inr d) = d :=
  ClosedGluing.lift_inr _ _ _ d

private noncomputable def gluingStep1Deform : C(GluingProd φ × unitInterval, GluingProd φ) where
  toFun p :=
    ClosedGluing.lift
      ⟨fun c ↦ ClosedGluing.inl (MetrizableCylinder.deformation (graphMap φ) (c, p.2)),
        ClosedGluing.continuous_inl.comp
          ((MetrizableCylinder.deformation (graphMap φ)).continuous.comp
            (continuous_id.prodMk continuous_const))⟩
      ⟨ClosedGluing.inr, ClosedGluing.continuous_inr⟩
      (fun q ↦ by
        simp only [ContinuousMap.coe_mk, MetrizableCylinder.deformation_mkBase]
        exact ClosedGluing.inl_apply_eq_inr_apply q)
      p.1
  continuous_toFun := by
    let f : GluingProd φ × unitInterval → GluingProd φ := fun p ↦
      ClosedGluing.lift
        ⟨fun c ↦ ClosedGluing.inl (MetrizableCylinder.deformation (graphMap φ) (c, p.2)),
          ClosedGluing.continuous_inl.comp
            ((MetrizableCylinder.deformation (graphMap φ)).continuous.comp
              (continuous_id.prodMk continuous_const))⟩
        ⟨ClosedGluing.inr, ClosedGluing.continuous_inr⟩
        (fun q ↦ by
          simp only [ContinuousMap.coe_mk, MetrizableCylinder.deformation_mkBase]
          exact ClosedGluing.inl_apply_eq_inr_apply q)
        p.1
    change Continuous f
    have hcov : (Set.range (ClosedGluing.inl (i₁ := MetrizableCylinder.mkBase (f := graphMap φ))
          (i₂ := MetrizableCylinder.mkTop (f := sndComplMap))) ×ˢ (Set.univ : Set unitInterval)) ∪
        (Set.range (ClosedGluing.inr (i₁ := MetrizableCylinder.mkBase (f := graphMap φ))
          (i₂ := MetrizableCylinder.mkTop (f := sndComplMap))) ×ˢ (Set.univ : Set unitInterval)) =
        Set.univ := by
      rw [← Set.union_prod, ClosedGluing.range_inl_union_range_inr, Set.univ_prod_univ]
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((isClosedEmbedding_gluingProd_inl φ).isClosed_range.prod isClosed_univ)
      ((isClosedEmbedding_gluingProd_inr φ).isClosed_range.prod isClosed_univ) <;>
      rw [continuousOn_iff_continuous_domRestrict]
    · let eL := (isClosedEmbedding_gluingProd_inl φ).isEmbedding.toHomeomorph
      have h_eq : (Set.range (ClosedGluing.inl
            (i₁ := MetrizableCylinder.mkBase (f := graphMap φ))
            (i₂ := MetrizableCylinder.mkTop (f := sndComplMap))) ×ˢ
            (Set.univ : Set unitInterval)).domRestrict f =
          fun q ↦ ClosedGluing.inl (MetrizableCylinder.deformation (graphMap φ)
            (eL.symm ⟨q.1.1, q.2.1⟩, q.1.2)) := by
        ext ⟨⟨g, t⟩, ⟨c, hc⟩, _⟩
        dsimp only [Set.domRestrict, f]
        have hc' : ClosedGluing.inl c = g := hc
        subst hc'
        have he : eL.symm ⟨ClosedGluing.inl c, ⟨c, rfl⟩⟩ = c := eL.symm_apply_apply c
        rw [ClosedGluing.lift_inl, he]; rfl
      rw [h_eq]
      exact ClosedGluing.continuous_inl.comp
        ((MetrizableCylinder.deformation (graphMap φ)).continuous.comp
          ((eL.symm.continuous.comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.1)).prodMk
            (continuous_snd.comp continuous_subtype_val)))
    · have h_eq : (Set.range (ClosedGluing.inr
            (i₁ := MetrizableCylinder.mkBase (f := graphMap φ))
            (i₂ := MetrizableCylinder.mkTop (f := sndComplMap))) ×ˢ
            (Set.univ : Set unitInterval)).domRestrict f = fun q ↦ q.1.1 := by
        ext ⟨⟨g, t⟩, ⟨d, hd⟩, _⟩
        dsimp only [Set.domRestrict, f]
        have hd' : ClosedGluing.inr d = g := hd
        subst hd'
        rw [ClosedGluing.lift_inr]; rfl
      rw [h_eq]; exact continuous_fst.comp continuous_subtype_val

private lemma gluingStep1Deform_inl (c : MetrizableCylinder (graphMap φ)) (t : unitInterval) :
    gluingStep1Deform φ (ClosedGluing.inl c, t) =
      ClosedGluing.inl (MetrizableCylinder.deformation (graphMap φ) (c, t)) := by
  simp [gluingStep1Deform]

private lemma gluingStep1Deform_inr (d : MetrizableCylinder (sndComplMap (X := X) (Y := Y)))
    (t : unitInterval) :
    gluingStep1Deform φ (ClosedGluing.inr d, t) = ClosedGluing.inr d := by
  simp [gluingStep1Deform]

private lemma gluingStep1Deform_one (g : GluingProd φ) :
    gluingStep1Deform φ (g, 1) = ClosedGluing.inr (gluingStep1Retract φ g) := by
  induction g using ClosedGluing.ind with
  | h₁ c =>
    rw [gluingStep1Deform_inl, MetrizableCylinder.deformation_one,
      gluingStep1Retract_inl, ClosedGluing.inl_apply_eq_inr_apply]
  | h₂ d => rw [gluingStep1Deform_inr, gluingStep1Retract_inr]

private noncomputable def gluingTwoStepDeform :
    C(GluingProd φ × unitInterval, GluingProd φ) := by
  classical
  let f : GluingProd φ × unitInterval → GluingProd φ := fun p ↦
    if ht : (p.2 : ℝ) ≤ 1 / 2 then
      gluingStep1Deform φ (p.1, ⟨2 * (p.2 : ℝ),
        (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨p.2.2.1, ht⟩⟩)
    else
      ClosedGluing.inr (MetrizableCylinder.deformation sndComplMap
        (gluingStep1Retract φ p.1, ⟨2 * (p.2 : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨le_of_not_ge ht, p.2.2.2⟩⟩))
  let A : Set (GluingProd φ × unitInterval) := { p | (p.2 : ℝ) ≤ 1 / 2 }
  let B : Set (GluingProd φ × unitInterval) := { p | 1 / 2 ≤ (p.2 : ℝ) }
  have hA : IsClosed A :=
    isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have hB : IsClosed B :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  have hcov : A ∪ B = Set.univ := Set.eq_univ_of_forall fun p ↦ le_total (p.2 : ℝ) (1 / 2)
  have hcont : Continuous f := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB <;>
      rw [continuousOn_iff_continuous_domRestrict]
    · have h_eq : A.domRestrict f = fun q : ↥A ↦
          gluingStep1Deform φ (q.1.1, ⟨2 * (q.1.2 : ℝ),
            (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨q.1.2.2.1, q.2⟩⟩) := by
        ext ⟨⟨g, t⟩, ht⟩; dsimp only [Set.domRestrict, f]
        have ht' : (t : ℝ) ≤ 1 / 2 := ht
        rw [dite_eq_left ht']
      rw [h_eq]
      exact (gluingStep1Deform φ).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_const.mul (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val))).subtype_mk _))
    · have h_eq : B.domRestrict f = fun q : ↥B ↦
          ClosedGluing.inr (MetrizableCylinder.deformation sndComplMap
            (gluingStep1Retract φ q.1.1, ⟨2 * (q.1.2 : ℝ) - 1,
              unitInterval.two_mul_sub_one_mem_iff.2 ⟨q.2, q.1.2.2.2⟩⟩)) := by
        ext ⟨⟨g, t⟩, ht⟩; dsimp only [Set.domRestrict, f]
        have ht' : 1 / 2 ≤ (t : ℝ) := ht
        split_ifs with hle
        · have ht_half : (t : ℝ) = 1 / 2 := le_antisymm hle ht'
          have h1 : (⟨2 * (t : ℝ),
              (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, hle⟩⟩ : unitInterval) = 1 :=
            Subtype.ext (by dsimp; linarith)
          have h0 : (⟨2 * (t : ℝ) - 1,
              unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht', t.2.2⟩⟩ : unitInterval) = 0 :=
            Subtype.ext (by dsimp; linarith)
          rw [h1, h0, gluingStep1Deform_one, MetrizableCylinder.deformation_zero]
        · rfl
      rw [h_eq]
      exact ClosedGluing.continuous_inr.comp
        ((MetrizableCylinder.deformation sndComplMap).continuous.comp
          (((gluingStep1Retract φ).continuous.comp
            (continuous_fst.comp continuous_subtype_val)).prodMk
            (((continuous_const.mul (continuous_subtype_val.comp
              (continuous_snd.comp continuous_subtype_val))).sub continuous_const).subtype_mk _)))
  exact ⟨f, hcont⟩

private lemma gluingTwoStepDeform_of_le (g : GluingProd φ) {t : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 2) :
    gluingTwoStepDeform φ (g, t) =
      gluingStep1Deform φ (g, ⟨2 * (t : ℝ),
        (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩) := by
  dsimp [gluingTwoStepDeform]; exact dite_eq_left ht

private lemma gluingTwoStepDeform_of_ge (g : GluingProd φ) {t : unitInterval}
    (ht : 1 / 2 ≤ (t : ℝ)) :
    gluingTwoStepDeform φ (g, t) =
      ClosedGluing.inr (MetrizableCylinder.deformation sndComplMap
        (gluingStep1Retract φ g, ⟨2 * (t : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩)) := by
  dsimp [gluingTwoStepDeform]
  split_ifs with hle
  · have ht_half : (t : ℝ) = 1 / 2 := le_antisymm hle ht
    have h1 : (⟨2 * (t : ℝ),
        (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, hle⟩⟩ : unitInterval) = 1 :=
      Subtype.ext (by dsimp; linarith)
    have h0 : (⟨2 * (t : ℝ) - 1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩ : unitInterval) = 0 :=
      Subtype.ext (by dsimp; linarith)
    rw [h1, h0, gluingStep1Deform_one, MetrizableCylinder.deformation_zero]
  · rfl

/-- The two-step strong deformation retraction of `AC(φ, w) \ FC(φ, w)` onto `N \ Y`
constructed in the proof of Proposition 6.4 (`fSh_frac.tex:1789-1804`). -/
noncomputable def acRetractDeform :
    C(↥((fineShapeSub φ w)ᶜ) × unitInterval, ↥((fineShapeSub φ w)ᶜ)) :=
  ((complHomeomorphGluingProd φ w).symm : C(GluingProd φ, ↥((fineShapeSub φ w)ᶜ))).comp
    ((gluingTwoStepDeform φ).comp
      (((complHomeomorphGluingProd φ w : C(↥((fineShapeSub φ w)ᶜ), GluingProd φ)).prodMap
        (ContinuousMap.id unitInterval))))

/-- Initial condition: `acRetractDeform φ w (z, 0) = z`. -/
@[simp] theorem acRetractDeform_zero (z : ↥((fineShapeSub φ w)ᶜ)) :
    acRetractDeform φ w (z, 0) = z := by
  change (complHomeomorphGluingProd φ w).symm
    (gluingTwoStepDeform φ (complHomeomorphGluingProd φ w z, 0)) = z
  rw [gluingTwoStepDeform_of_le φ _ (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 2)]
  have h0 : (⟨2 * ((0 : unitInterval) : ℝ),
      (unitInterval.mul_pos_mem_iff zero_lt_two).2
        ⟨(0 : unitInterval).2.1, by norm_num⟩⟩ : unitInterval) = 0 := Subtype.ext (by simp)
  rw [h0]
  have hstep : gluingStep1Deform φ (complHomeomorphGluingProd φ w z, 0) =
      complHomeomorphGluingProd φ w z := by
    generalize complHomeomorphGluingProd φ w z = g
    induction g using ClosedGluing.ind with
    | h₁ c => rw [gluingStep1Deform_inl, MetrizableCylinder.deformation_zero]
    | h₂ d => rw [gluingStep1Deform_inr]
  rw [hstep, (complHomeomorphGluingProd φ w).symm_apply_apply]

/-- Terminal image of `acRetractDeform` lands in `Set.range (inclCodAC φ w)`. -/
theorem acRetractDeform_one_mem_range_inclCodAC (z : ↥((fineShapeSub φ w)ᶜ)) :
    (acRetractDeform φ w (z, 1) : ApproachingCylinder φ w) ∈ Set.range (inclCodAC φ w) := by
  change ((complHomeomorphGluingProd φ w).symm
    (gluingTwoStepDeform φ (complHomeomorphGluingProd φ w z, 1)) : ApproachingCylinder φ w) ∈ _
  rw [gluingTwoStepDeform_of_ge φ _ (by norm_num : (1 : ℝ) / 2 ≤ ((1 : unitInterval) : ℝ))]
  have h1 : (⟨2 * ((1 : unitInterval) : ℝ) - 1,
      unitInterval.two_mul_sub_one_mem_iff.2
        ⟨by norm_num, (1 : unitInterval).2.2⟩⟩ : unitInterval) = 1 :=
    Subtype.ext (by norm_num)
  rw [h1, MetrizableCylinder.deformation_one, complHomeomorphGluingProd_symm_inr_mkBase]
  exact mem_range_self _

/-- `acRetractDeform` fixes `N \ Y` pointwise for all `t ∈ [0, 1]`. -/
@[simp] theorem acRetractDeform_inclCodAC (n : ↥(Yᶜ)) (t : unitInterval) :
    acRetractDeform φ w
        (⟨inclCodAC φ w n.1, mem_compl_fineShapeSub_of_inclCodAC φ w n.2⟩, t) =
      ⟨inclCodAC φ w n.1, mem_compl_fineShapeSub_of_inclCodAC φ w n.2⟩ := by
  have he : complHomeomorphGluingProd φ w
      ⟨inclCodAC φ w n.1, mem_compl_fineShapeSub_of_inclCodAC φ w n.2⟩ =
      ClosedGluing.inr (MetrizableCylinder.mkBase (f := sndComplMap) n) := by
    apply (complHomeomorphGluingProd φ w).symm.injective
    rw [(complHomeomorphGluingProd φ w).symm_apply_apply]
    exact Subtype.ext (complHomeomorphGluingProd_symm_inr_mkBase φ w n).symm
  change (complHomeomorphGluingProd φ w).symm
    (gluingTwoStepDeform φ (complHomeomorphGluingProd φ w _, t)) = _
  rw [he]
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [gluingTwoStepDeform_of_le φ _ ht, gluingStep1Deform_inr]
    exact Subtype.ext (complHomeomorphGluingProd_symm_inr_mkBase φ w n)
  · rw [gluingTwoStepDeform_of_ge φ _ (le_of_not_ge ht), gluingStep1Retract_inr,
      MetrizableCylinder.deformation_mkBase]
    exact Subtype.ext (complHomeomorphGluingProd_symm_inr_mkBase φ w n)

/-- Terminal action of `acRetractDeform` on `inclDomAC φ w m` is `inclCodAC φ w (φ m)`. -/
@[simp] theorem acRetractDeform_inclDomAC_one (m : ↥(Xᶜ)) :
    (acRetractDeform φ w
        (⟨inclDomAC φ w m.1, mem_compl_fineShapeSub_of_inclDomAC φ w m.2⟩, 1) :
        ApproachingCylinder φ w) =
      inclCodAC φ w (φ m).1 := by
  have he : complHomeomorphGluingProd φ w
      ⟨inclDomAC φ w m.1, mem_compl_fineShapeSub_of_inclDomAC φ w m.2⟩ =
      ClosedGluing.inl (MetrizableCylinder.mkTop (f := graphMap φ) m) := by
    apply (complHomeomorphGluingProd φ w).symm.injective
    rw [(complHomeomorphGluingProd φ w).symm_apply_apply]
    exact Subtype.ext (complHomeomorphGluingProd_symm_inl_mkTop φ w m).symm
  change ((complHomeomorphGluingProd φ w).symm
    (gluingTwoStepDeform φ (complHomeomorphGluingProd φ w _, 1)) : ApproachingCylinder φ w) = _
  rw [he, gluingTwoStepDeform_of_ge φ _ (by norm_num : (1 : ℝ) / 2 ≤ ((1 : unitInterval) : ℝ))]
  have h1 : (⟨2 * ((1 : unitInterval) : ℝ) - 1,
      unitInterval.two_mul_sub_one_mem_iff.2
        ⟨by norm_num, (1 : unitInterval).2.2⟩⟩ : unitInterval) = 1 :=
    Subtype.ext (by norm_num)
  rw [h1, gluingStep1Retract_inl, MetrizableCylinder.proj_mkTop,
    MetrizableCylinder.deformation_one, MetrizableCylinder.proj_mkTop,
    complHomeomorphGluingProd_symm_inr_mkBase]
  rfl

private lemma complHomeomorphGluingProd_mkUpper (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1) :
    complHomeomorphGluingProd φ w
      ⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩ =
      ClosedGluing.inl (MetrizableCylinder.mkCyl (f := graphMap φ) m s) := by
  apply (complHomeomorphGluingProd φ w).symm.injective
  rw [(complHomeomorphGluingProd φ w).symm_apply_apply]
  exact Subtype.ext (complHomeomorphGluingProd_symm_inl_mkCyl φ w m s).symm

private lemma complHomeomorphGluingProd_mkLower (m : ↥(Xᶜ)) (s : Set.Ioc (-1 : ℝ) 0)
    (n : ↥(Yᶜ)) :
    complHomeomorphGluingProd φ w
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

private lemma acRetractDeform_mkUpper_of_le (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1)
    {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    let r : unitInterval :=
      σ ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ *
        ⟨s.1, (mem_Ioc.mp s.2).1.le, (mem_Ioc.mp s.2).2⟩
    (∀ hr : 0 < (r : ℝ), (acRetractDeform φ w
        (⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩, t) :
        ApproachingCylinder φ w) =
      mkUpperAC φ w m.1 ⟨r.1, hr, r.2.2⟩) ∧
    ((r : ℝ) = 0 → (acRetractDeform φ w
        (⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩, t) :
        ApproachingCylinder φ w) =
      mkLowerAC φ w m.1 ⟨0, by norm_num, le_rfl⟩ (φ m).1 (Or.inl ⟨m.2, (φ m).2⟩)) := by
  intro r
  have hval : (acRetractDeform φ w
      (⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩, t) :
      ApproachingCylinder φ w) =
      ((complHomeomorphGluingProd φ w).symm
        (ClosedGluing.inl (MetrizableCylinder.mkPair (f := graphMap φ) m r))).1 := by
    change ((complHomeomorphGluingProd φ w).symm
      (gluingTwoStepDeform φ (complHomeomorphGluingProd φ w _, t))).1 = _
    rw [complHomeomorphGluingProd_mkUpper, gluingTwoStepDeform_of_le φ _ ht,
      gluingStep1Deform_inl, MetrizableCylinder.deformation_mkCyl]
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · rw [hval, MetrizableCylinder.mkPair_of_pos m hr, complHomeomorphGluingProd_symm_inl_mkCyl]
  · have hr0 : r = 0 := Subtype.ext hr
    rw [hval, hr0, MetrizableCylinder.mkPair_zero, ClosedGluing.inl_apply_eq_inr_apply,
      ← MetrizableCylinder.mkCyl_one (f := sndComplMap) (graphMap φ m),
      complHomeomorphGluingProd_symm_inr_mkCyl]
    apply ApproachingCylinder.ext; rw [toJoin_mkLowerAC, toJoin_mkLowerAC]
    congr 1; ext; norm_num

private lemma acRetractDeform_mkUpper_of_ge (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1)
    {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    let q : unitInterval :=
      σ ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩
    (∀ hq : 0 < (q : ℝ), (acRetractDeform φ w
        (⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩, t) :
        ApproachingCylinder φ w) =
      mkLowerAC φ w m.1 ⟨q.1 - 1, by linarith, by linarith [q.2.2]⟩ (φ m).1
        (Or.inl ⟨m.2, (φ m).2⟩)) ∧
    ((q : ℝ) = 0 → (acRetractDeform φ w
        (⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩, t) :
        ApproachingCylinder φ w) =
      inclCodAC φ w (φ m).1) := by
  intro q
  have hval : (acRetractDeform φ w
      (⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩, t) :
      ApproachingCylinder φ w) =
      ((complHomeomorphGluingProd φ w).symm
        (ClosedGluing.inr (MetrizableCylinder.mkPair (f := sndComplMap) (m, φ m) q))).1 := by
    change ((complHomeomorphGluingProd φ w).symm
      (gluingTwoStepDeform φ (complHomeomorphGluingProd φ w _, t))).1 = _
    rw [complHomeomorphGluingProd_mkUpper, gluingTwoStepDeform_of_ge φ _ ht,
      gluingStep1Retract_inl, MetrizableCylinder.proj_mkCyl, graphMap_apply,
      MetrizableCylinder.deformation_mkTop]
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · rw [hval, MetrizableCylinder.mkPair_of_pos _ hq, complHomeomorphGluingProd_symm_inr_mkCyl]
  · have hq0 : q = 0 := Subtype.ext hq
    rw [hval, hq0, MetrizableCylinder.mkPair_zero, sndComplMap_apply,
      complHomeomorphGluingProd_symm_inr_mkBase]

private lemma acRetractDeform_mkLower_of_le (m : ↥(Xᶜ)) (s : Set.Ioc (-1 : ℝ) 0) (n : ↥(Yᶜ))
    {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    (acRetractDeform φ w
        (⟨mkLowerAC φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
          mem_compl_fineShapeSub_of_mkLower φ w m s n⟩, t) :
        ApproachingCylinder φ w) =
      mkLowerAC φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩) := by
  change ((complHomeomorphGluingProd φ w).symm
    (gluingTwoStepDeform φ (complHomeomorphGluingProd φ w _, t))).1 = _
  rw [complHomeomorphGluingProd_mkLower, gluingTwoStepDeform_of_le φ _ ht,
    gluingStep1Deform_inr, complHomeomorphGluingProd_symm_inr_mkCyl]
  apply ApproachingCylinder.ext; rw [toJoin_mkLowerAC, toJoin_mkLowerAC]
  congr 1; ext; dsimp; ring

private lemma acRetractDeform_mkLower_of_ge (m : ↥(Xᶜ)) (s : Set.Ioc (-1 : ℝ) 0) (n : ↥(Yᶜ))
    {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    let q : unitInterval :=
      σ ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.2.2⟩⟩ *
        ⟨s.1 + 1, by linarith [(mem_Ioc.mp s.2).1], by linarith [(mem_Ioc.mp s.2).2]⟩
    (∀ hq : 0 < (q : ℝ), (acRetractDeform φ w
        (⟨mkLowerAC φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
          mem_compl_fineShapeSub_of_mkLower φ w m s n⟩, t) :
        ApproachingCylinder φ w) =
      mkLowerAC φ w m.1 ⟨q.1 - 1, by linarith, by linarith [q.2.2]⟩ n.1 (Or.inl ⟨m.2, n.2⟩)) ∧
    ((q : ℝ) = 0 → (acRetractDeform φ w
        (⟨mkLowerAC φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
          mem_compl_fineShapeSub_of_mkLower φ w m s n⟩, t) :
        ApproachingCylinder φ w) =
      inclCodAC φ w n.1) := by
  intro q
  have hval : (acRetractDeform φ w
      (⟨mkLowerAC φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w m s n⟩, t) :
      ApproachingCylinder φ w) =
      ((complHomeomorphGluingProd φ w).symm
        (ClosedGluing.inr (MetrizableCylinder.mkPair (f := sndComplMap) (m, n) q))).1 := by
    change ((complHomeomorphGluingProd φ w).symm
      (gluingTwoStepDeform φ (complHomeomorphGluingProd φ w _, t))).1 = _
    rw [complHomeomorphGluingProd_mkLower, gluingTwoStepDeform_of_ge φ _ ht,
      gluingStep1Retract_inr, MetrizableCylinder.deformation_mkCyl]
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · rw [hval, MetrizableCylinder.mkPair_of_pos _ hq, complHomeomorphGluingProd_symm_inr_mkCyl]
  · have hq0 : q = 0 := Subtype.ext hq
    rw [hval, hq0, MetrizableCylinder.mkPair_zero, sndComplMap_apply,
      complHomeomorphGluingProd_symm_inr_mkBase]

private lemma acRetractDeform_nonpos_props {z : ↥((fineShapeSub φ w)ᶜ)}
    (hz : z.1.toJoin.coord ≤ 0) (t : unitInterval) (y₀ : N) :
    (acRetractDeform φ w (z, t)).1.toJoin.coord ≤ z.1.toJoin.coord ∧
      (acRetractDeform φ w (z, t)).1.toJoin.rightProj y₀ = z.1.toJoin.rightProj y₀ := by
  rcases (mem_compl_fineShapeSub_iff φ w).mp z.2 with
    ⟨m, _, h⟩ | ⟨n, hn, h⟩ | ⟨m, s, h⟩ | ⟨m, s, n, h⟩
  · exfalso; rw [h, MetrizableJoin.coord_left] at hz; linarith
  · have hz_eq : z = ⟨inclCodAC φ w n, mem_compl_fineShapeSub_of_inclCodAC φ w hn⟩ :=
      Subtype.ext (ApproachingCylinder.ext (h.trans (toJoin_inclCodAC φ w n).symm))
    subst hz_eq; rw [acRetractDeform_inclCodAC φ w ⟨n, hn⟩ t]; exact ⟨le_rfl, rfl⟩
  · exfalso; rw [h, MetrizableJoin.coord_mid] at hz
    have hpos : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := (mem_Ioo.mp s.2).1
    linarith
  · have hz_eq : z = ⟨mkLowerAC φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w m s n⟩ :=
      Subtype.ext (ApproachingCylinder.ext (h.trans (toJoin_mkLowerAC φ w _ _ _ _).symm))
    subst hz_eq
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [acRetractDeform_mkLower_of_le φ w m s n ht]; exact ⟨le_rfl, rfl⟩
    · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
      let q : unitInterval :=
        σ ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht', t.2.2⟩⟩ *
          ⟨s.1 + 1, by linarith [(mem_Ioc.mp s.2).1], by linarith [(mem_Ioc.mp s.2).2]⟩
      have hq_le : (q : ℝ) ≤ s.1 + 1 := by
        have h1 : (σ ⟨2 * (t : ℝ) - 1,
            unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht', t.2.2⟩⟩ : ℝ) ≤ 1 :=
          unitInterval.le_one _
        have h2 : (0 : ℝ) ≤ s.1 + 1 := by linarith [(mem_Ioc.mp s.2).1]
        simpa [q] using mul_le_of_le_one_left h2 h1
      rcases eq_or_lt_of_le q.2.1 with hq0 | hqpos
      · rw [(acRetractDeform_mkLower_of_ge φ w m s n ht').2 hq0.symm, toJoin_inclCodAC,
          toJoin_mkLowerAC, MetrizableJoin.coord_right, MetrizableJoin.coord_mid,
          MetrizableJoin.rightProj_right, MetrizableJoin.rightProj_mid]
        exact ⟨(mem_Ioc.mp s.2).1.le, rfl⟩
      · rw [(acRetractDeform_mkLower_of_ge φ w m s n ht').1 hqpos, toJoin_mkLowerAC,
          toJoin_mkLowerAC, MetrizableJoin.coord_mid, MetrizableJoin.coord_mid,
          MetrizableJoin.rightProj_mid, MetrizableJoin.rightProj_mid]
        have hqval : (1 - (2 * (t : ℝ) - 1)) * (s.1 + 1) = (q : ℝ) := by
          simp [q, unitInterval.coe_symm_eq]
        exact ⟨by rw [coe_iocNegToIoo, coe_iocNegToIoo]; linarith, rfl⟩

omit [MetrizableSpace M] [MetrizableSpace N] in
private lemma exists_mkUpper_of_coord_pos {z : ↥((fineShapeSub φ w)ᶜ)}
    (hz : 0 < z.1.toJoin.coord) :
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

private lemma acRetractDeform_approaching_upper (hφ : IsApproachingMap X Y φ)
    (m : ℕ → ↥(Xᶜ)) (s : ℕ → Set.Ioc (0 : ℝ) 1) (t : ℕ → unitInterval)
    {x : M} (hx : x ∈ X) {s₀ : ℝ} {t₀ : unitInterval}
    (hm : Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x))
    (hs : Tendsto (fun k ↦ (s k : ℝ)) atTop (𝓝 s₀))
    (ht : Tendsto t atTop (𝓝 t₀)) :
    ∃ z₁ ∈ fineShapeSub φ w, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun k ↦ (acRetractDeform φ w
        (⟨mkUpperAC φ w (m (ns k)).1 (s (ns k)), mem_compl_fineShapeSub_of_mkUpper φ w⟩,
          t (ns k)) : ApproachingCylinder φ w)) atTop (𝓝 z₁) := by
  by_cases hfreq : ∃ᶠ k in atTop, ((t k : unitInterval) : ℝ) ≤ 1 / 2
  · obtain ⟨ns₁, hns₁, hle⟩ := Filter.extraction_of_frequently_atTop hfreq
    have ht_sub : Tendsto (fun k ↦ ((t (ns₁ k) : unitInterval) : ℝ)) atTop (𝓝 (t₀ : ℝ)) :=
      (continuous_subtype_val.continuousAt.tendsto.comp ht).comp hns₁.tendsto_atTop
    have hm_sub : Tendsto (fun k ↦ (m (ns₁ k) : M)) atTop (𝓝 x) := hm.comp hns₁.tendsto_atTop
    have hs_sub : Tendsto (fun k ↦ (s (ns₁ k) : ℝ)) atTop (𝓝 s₀) := hs.comp hns₁.tendsto_atTop
    let r : ℕ → unitInterval := fun k ↦
      σ ⟨2 * (t (ns₁ k) : ℝ),
          (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨(t (ns₁ k)).2.1, hle k⟩⟩ *
        ⟨(s (ns₁ k)).1, (mem_Ioc.mp (s (ns₁ k)).2).1.le, (mem_Ioc.mp (s (ns₁ k)).2).2⟩
    have hr_lim : Tendsto (fun k ↦ (r k : ℝ)) atTop (𝓝 ((1 - 2 * (t₀ : ℝ)) * s₀)) := by
      have h1 : Tendsto (fun k ↦ 1 - 2 * (t (ns₁ k) : ℝ)) atTop (𝓝 (1 - 2 * (t₀ : ℝ))) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_sub)
      exact (h1.mul hs_sub).congr fun k ↦ by
        simp [r, unitInterval.coe_symm_eq]
    have hr_nonneg : 0 ≤ (1 - 2 * (t₀ : ℝ)) * s₀ :=
      ge_of_tendsto' hr_lim fun k ↦ (r k).2.1
    have hr_le_one : (1 - 2 * (t₀ : ℝ)) * s₀ ≤ 1 :=
      le_of_tendsto' hr_lim fun k ↦ (r k).2.2
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
    · have hr_zero : Tendsto (fun k ↦ (r k : ℝ)) atTop (𝓝 0) := hr0 ▸ hr_lim
      by_cases hf0 : ∃ᶠ k in atTop, (r k : ℝ) = 0
      · obtain ⟨ns₂, hns₂, hr_eq0⟩ := Filter.extraction_of_frequently_atTop hf0
        obtain ⟨y, hy, ns₃, hns₃, hy_lim⟩ :=
          (isApproachingMap_iff X Y φ).mp hφ (fun k ↦ m (ns₁ (ns₂ k))) x hx
            (hm_sub.comp hns₂.tendsto_atTop)
        let ns := ns₁ ∘ ns₂ ∘ ns₃
        refine ⟨mkLowerAC φ w x ⟨0, by norm_num, le_rfl⟩ y (Or.inr ⟨hx, hy⟩),
          (mkLowerAC_mem_fineShapeSub_iff φ w _ _ _ _).mpr hx, ns,
          hns₁.comp (hns₂.comp hns₃), ?_⟩
        rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_mkLowerAC,
          MetrizableJoin.tendsto_mid_iff_seq]
        have heq : ∀ k, (acRetractDeform φ w
            (⟨mkUpperAC φ w (m (ns k)).1 (s (ns k)), mem_compl_fineShapeSub_of_mkUpper φ w⟩,
              t (ns k)) : ApproachingCylinder φ w).toJoin =
            MetrizableJoin.mid (m (ns k)).1 (iocNegToIoo ⟨0, by norm_num, le_rfl⟩)
              (φ (m (ns k))).1 := fun k ↦ by
          dsimp only [ns, Function.comp_apply]
          rw [(acRetractDeform_mkUpper_of_le φ w (m (ns₁ (ns₂ (ns₃ k)))) (s (ns₁ (ns₂ (ns₃ k))))
            (hle (ns₂ (ns₃ k)))).2 (hr_eq0 (ns₃ k)), toJoin_mkLowerAC]
        refine ⟨(tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ ?_,
          ((hm_sub.comp hns₂.tendsto_atTop).comp hns₃.tendsto_atTop).congr fun k ↦ ?_,
          hy_lim.congr fun k ↦ ?_⟩
        · dsimp only [Function.comp_apply]; rw [heq k, MetrizableJoin.coord_mid]; rfl
        · dsimp only [Function.comp_apply]; rw [heq k, MetrizableJoin.leftProj_mid]; rfl
        · dsimp only [Function.comp_apply]; rw [heq k, MetrizableJoin.rightProj_mid]; rfl
      · rw [Filter.not_frequently] at hf0
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hf0
        let shift : ℕ → ℕ := fun k ↦ k + N₀
        have hshift : StrictMono shift := strictMono_id.add_const N₀
        have hr_pos : ∀ k, 0 < (r (shift k) : ℝ) := fun k ↦
          lt_of_le_of_ne (r (shift k)).2.1 (Ne.symm (hN₀ (shift k) (Nat.le_add_left N₀ k)))
        let hSeq : ℕ → ↥(Xᶜ) := fun k ↦
          ⟨w.homotopy ((m (ns₁ (shift k))).1, r (shift k)),
            w.notMem_of_pos _ _ (hr_pos k)⟩
        have hh_lim : Tendsto (fun k ↦ (hSeq k : M)) atTop (𝓝 x) := by
          have hpair : Tendsto (fun k ↦ ((m (ns₁ (shift k))).1, r (shift k))) atTop (𝓝 (x, 0)) := by
            rw [nhds_prod_eq]
            exact (hm_sub.comp hshift.tendsto_atTop).prodMk
              (tendsto_subtype_rng.mpr (hr_zero.comp hshift.tendsto_atTop))
          have h1 := w.homotopy.continuous.continuousAt.tendsto.comp hpair
          rw [w.apply_zero x] at h1; exact h1
        obtain ⟨y, hy, ns₂, hns₂, hy_lim⟩ := (isApproachingMap_iff X Y φ).mp hφ hSeq x hx hh_lim
        let ns := ns₁ ∘ shift ∘ ns₂
        refine ⟨mkLowerAC φ w x ⟨0, by norm_num, le_rfl⟩ y (Or.inr ⟨hx, hy⟩),
          (mkLowerAC_mem_fineShapeSub_iff φ w _ _ _ _).mpr hx, ns,
          hns₁.comp (hshift.comp hns₂), ?_⟩
        rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_mkLowerAC,
          MetrizableJoin.tendsto_mid_iff_seq]
        have hr_lt1 : ∀ᶠ k in atTop, (r (shift (ns₂ k)) : ℝ) < 1 :=
          ((hr_zero.comp hshift.tendsto_atTop).comp hns₂.tendsto_atTop).eventually
            (Iio_mem_nhds zero_lt_one)
        have hstep : ∀ k, (acRetractDeform φ w
            (⟨mkUpperAC φ w (m (ns k)).1 (s (ns k)), mem_compl_fineShapeSub_of_mkUpper φ w⟩,
              t (ns k)) : ApproachingCylinder φ w) =
            mkUpperAC φ w (m (ns k)).1
              ⟨(r (shift (ns₂ k))).1, hr_pos (ns₂ k), (r (shift (ns₂ k))).2.2⟩ := fun k ↦
          (acRetractDeform_mkUpper_of_le φ w (m (ns k)) (s (ns k))
            (hle (shift (ns₂ k)))).1 (hr_pos (ns₂ k))
        refine ⟨((hr_zero.comp hshift.tendsto_atTop).comp hns₂.tendsto_atTop).congr fun k ↦ ?_,
          ((hm_sub.comp hshift.tendsto_atTop).comp hns₂.tendsto_atTop).congr fun k ↦ ?_,
          hy_lim.congr' (hr_lt1.mono fun k hk ↦ ?_)⟩
        · dsimp only [Function.comp_apply]; rw [hstep k, toJoin_mkUpperAC_coord]
        · dsimp only [Function.comp_apply]; rw [hstep k, toJoin_mkUpperAC_leftProj]; rfl
        · dsimp only [Function.comp_apply]
          rw [hstep k, toJoin_mkUpperAC_of_lt φ w _ hk, MetrizableJoin.rightProj_mid]; rfl
    · have hev : ∀ᶠ k in atTop, 0 < (r k : ℝ) := hr_lim.eventually (Ioi_mem_nhds hrpos)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
      let shift : ℕ → ℕ := fun k ↦ k + N₀
      have hshift : StrictMono shift := strictMono_id.add_const N₀
      let r₀ : Set.Ioc (0 : ℝ) 1 := ⟨(1 - 2 * (t₀ : ℝ)) * s₀, hrpos, hr_le_one⟩
      let ns := ns₁ ∘ shift
      refine ⟨mkUpperAC φ w x r₀, (mkUpperAC_mem_fineShapeSub_iff φ w x r₀).mpr hx,
        ns, hns₁.comp hshift, ?_⟩
      let pSeq : ℕ → M × Set.Ioc (0 : ℝ) 1 := fun k ↦
        ((m (ns k)).1, ⟨(r (shift k)).1, hN₀ (shift k) (Nat.le_add_left N₀ k), (r (shift k)).2.2⟩)
      have hp_lim : Tendsto pSeq atTop (𝓝 (x, r₀)) := by
        rw [nhds_prod_eq]
        exact (hm_sub.comp hshift.tendsto_atTop).prodMk
          (tendsto_subtype_rng.mpr (hr_lim.comp hshift.tendsto_atTop))
      have hU := (continuous_subtype_val.comp
        (upperHalfHomeomorph φ w).symm.continuous).continuousAt.tendsto.comp hp_lim
      rw [Function.comp_apply, coe_upperHalfHomeomorph_symm_apply] at hU
      exact hU.congr fun k ↦ by
        dsimp only [Function.comp_apply, pSeq]
        rw [coe_upperHalfHomeomorph_symm_apply]
        exact ((acRetractDeform_mkUpper_of_le φ w (m (ns k)) (s (ns k))
          (hle (shift k))).1 (hN₀ (shift k) (Nat.le_add_left N₀ k))).symm
  · rw [Filter.not_frequently] at hfreq
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hfreq
    let shift : ℕ → ℕ := fun k ↦ k + N₀
    have hshift : StrictMono shift := strictMono_id.add_const N₀
    have hge : ∀ k, (1 : ℝ) / 2 ≤ (t (shift k) : ℝ) := fun k ↦
      le_of_not_ge (hN₀ (shift k) (Nat.le_add_left N₀ k))
    obtain ⟨y, hy, ns₂, hns₂, hy_lim⟩ :=
      (isApproachingMap_iff X Y φ).mp hφ (fun k ↦ m (shift k)) x hx (hm.comp hshift.tendsto_atTop)
    let ns := shift ∘ ns₂
    have ht_sub : Tendsto (fun k ↦ ((t (ns k) : unitInterval) : ℝ)) atTop (𝓝 (t₀ : ℝ)) :=
      (continuous_subtype_val.continuousAt.tendsto.comp ht).comp (hshift.comp hns₂).tendsto_atTop
    have ht0_ge : (1 : ℝ) / 2 ≤ (t₀ : ℝ) := ge_of_tendsto' ht_sub fun k ↦ hge (ns₂ k)
    let q : ℕ → unitInterval := fun k ↦
      σ ⟨2 * (t (ns k) : ℝ) - 1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨hge (ns₂ k), (t (ns k)).2.2⟩⟩
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 (2 - 2 * (t₀ : ℝ))) := by
      have h1 : Tendsto (fun k ↦ 1 - (2 * (t (ns k) : ℝ) - 1)) atTop
          (𝓝 (1 - (2 * (t₀ : ℝ) - 1))) :=
        tendsto_const_nhds.sub ((tendsto_const_nhds.mul ht_sub).sub tendsto_const_nhds)
      have h2 : (1 : ℝ) - (2 * (t₀ : ℝ) - 1) = 2 - 2 * (t₀ : ℝ) := by ring
      rw [h2] at h1
      exact h1.congr fun k ↦ by simp [q, unitInterval.coe_symm_eq]
    by_cases ht1 : (t₀ : ℝ) = 1
    · refine ⟨inclCodAC φ w y,
        (mem_fineShapeSub_of_toJoin_right φ w (toJoin_inclCodAC φ w y)).mpr hy,
        ns, hshift.comp hns₂, ?_⟩
      rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_inclCodAC,
        MetrizableJoin.tendsto_right_iff_seq]
      have hq0 : Tendsto (fun k ↦ (q k : ℝ) - 1) atTop (𝓝 (-1 : ℝ)) := by
        simpa [ht1] using hq_lim.sub tendsto_const_nhds
      refine ⟨hq0.congr fun k ↦ ?_, hy_lim.congr fun k ↦ ?_⟩
      · dsimp only [Function.comp_apply, ns]
        rcases eq_or_lt_of_le (q k).2.1 with hk0 | hkpos
        · rw [(acRetractDeform_mkUpper_of_ge φ w (m (shift (ns₂ k))) (s (shift (ns₂ k)))
              (hge (ns₂ k))).2 hk0.symm,
            toJoin_inclCodAC, MetrizableJoin.coord_right, ← hk0]; norm_num
        · rw [(acRetractDeform_mkUpper_of_ge φ w (m (shift (ns₂ k))) (s (shift (ns₂ k)))
              (hge (ns₂ k))).1 hkpos,
            toJoin_mkLowerAC, MetrizableJoin.coord_mid]; rfl
      · dsimp only [Function.comp_apply, ns]
        rcases eq_or_lt_of_le (q k).2.1 with hk0 | hkpos
        · rw [(acRetractDeform_mkUpper_of_ge φ w (m (shift (ns₂ k))) (s (shift (ns₂ k)))
              (hge (ns₂ k))).2 hk0.symm,
            toJoin_inclCodAC, MetrizableJoin.rightProj_right]
        · rw [(acRetractDeform_mkUpper_of_ge φ w (m (shift (ns₂ k))) (s (shift (ns₂ k)))
              (hge (ns₂ k))).1 hkpos,
            toJoin_mkLowerAC, MetrizableJoin.rightProj_mid]
    · have ht_lt1 : (t₀ : ℝ) < 1 := lt_of_le_of_ne t₀.2.2 ht1
      have hq_pos0 : (0 : ℝ) < 2 - 2 * (t₀ : ℝ) := by linarith
      have hev : ∀ᶠ k in atTop, 0 < (q k : ℝ) := hq_lim.eventually (Ioi_mem_nhds hq_pos0)
      let c₀ : Set.Ioc (-1 : ℝ) 0 := ⟨1 - 2 * (t₀ : ℝ), by linarith, by linarith⟩
      refine ⟨mkLowerAC φ w x c₀ y (Or.inr ⟨hx, hy⟩),
        (mkLowerAC_mem_fineShapeSub_iff φ w _ _ _ _).mpr hx, ns, hshift.comp hns₂, ?_⟩
      rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_mkLowerAC,
        MetrizableJoin.tendsto_mid_iff_seq]
      have hq_sub1 : Tendsto (fun k ↦ (q k : ℝ) - 1) atTop (𝓝 (1 - 2 * (t₀ : ℝ))) := by
        have h := hq_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))
        rwa [show (2 - 2 * (t₀ : ℝ)) - 1 = 1 - 2 * (t₀ : ℝ) by ring] at h
      refine ⟨hq_sub1.congr' (hev.mono fun k hk ↦ ?_),
        (hm.comp (hshift.comp hns₂).tendsto_atTop).congr' (hev.mono fun k hk ↦ ?_),
        hy_lim.congr' (hev.mono fun k hk ↦ ?_)⟩
      · dsimp only [Function.comp_apply, ns]
        rw [(acRetractDeform_mkUpper_of_ge φ w (m (shift (ns₂ k))) (s (shift (ns₂ k)))
            (hge (ns₂ k))).1 hk,
          toJoin_mkLowerAC, MetrizableJoin.coord_mid]; rfl
      · dsimp only [Function.comp_apply, ns]
        rw [(acRetractDeform_mkUpper_of_ge φ w (m (shift (ns₂ k))) (s (shift (ns₂ k)))
            (hge (ns₂ k))).1 hk,
          toJoin_mkLowerAC, MetrizableJoin.leftProj_mid]
      · dsimp only [Function.comp_apply, ns]
        rw [(acRetractDeform_mkUpper_of_ge φ w (m (shift (ns₂ k))) (s (shift (ns₂ k)))
            (hge (ns₂ k))).1 hk,
          toJoin_mkLowerAC, MetrizableJoin.rightProj_mid]

private lemma acRetractDeform_approaching_lower
    (m : ℕ → ↥(Xᶜ)) (s : ℕ → Set.Ioc (-1 : ℝ) 0) (n : ℕ → ↥(Yᶜ)) (t : ℕ → unitInterval)
    {x : M} (hx : x ∈ X) {y : N} (hy : y ∈ Y) {s₀ : Set.Ioc (-1 : ℝ) 0} {t₀ : unitInterval}
    (hm : Tendsto (fun k ↦ (m k : M)) atTop (𝓝 x))
    (hs : Tendsto (fun k ↦ (s k : ℝ)) atTop (𝓝 s₀.1))
    (hn : Tendsto (fun k ↦ (n k : N)) atTop (𝓝 y))
    (ht : Tendsto t atTop (𝓝 t₀)) :
    ∃ z₁ ∈ fineShapeSub φ w,
      Tendsto (fun k ↦ (acRetractDeform φ w
        (⟨mkLowerAC φ w (m k).1 (s k) (n k).1 (Or.inl ⟨(m k).2, (n k).2⟩),
          mem_compl_fineShapeSub_of_mkLower φ w (m k) (s k) (n k)⟩,
          t k) : ApproachingCylinder φ w)) atTop (𝓝 z₁) := by
  let c : ℕ → ℝ := fun k ↦
    if (t k : ℝ) ≤ 1 / 2 then (s k).1
    else (1 - (2 * (t k : ℝ) - 1)) * ((s k).1 + 1) - 1
  have ht_real : Tendsto (fun k ↦ (t k : ℝ)) atTop (𝓝 (t₀ : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp ht
  have hc_eq : ∀ k, (acRetractDeform φ w
      (⟨mkLowerAC φ w (m k).1 (s k) (n k).1 (Or.inl ⟨(m k).2, (n k).2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w (m k) (s k) (n k)⟩, t k) :
      ApproachingCylinder φ w).toJoin.coord = c k := fun k ↦ by
    dsimp only [c]
    split_ifs with hle
    · rw [acRetractDeform_mkLower_of_le φ w (m k) (s k) (n k) hle, toJoin_mkLowerAC,
        MetrizableJoin.coord_mid]; rfl
    · have hge : (1 : ℝ) / 2 ≤ (t k : ℝ) := le_of_not_ge hle
      let q : unitInterval :=
        σ ⟨2 * (t k : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨hge, (t k).2.2⟩⟩ *
          ⟨(s k).1 + 1, by linarith [(mem_Ioc.mp (s k).2).1],
            by linarith [(mem_Ioc.mp (s k).2).2]⟩
      rcases eq_or_lt_of_le q.2.1 with hq0 | hqpos
      · rw [(acRetractDeform_mkLower_of_ge φ w (m k) (s k) (n k) hge).2 hq0.symm,
          toJoin_inclCodAC, MetrizableJoin.coord_right]
        have hqval : (1 - (2 * (t k : ℝ) - 1)) * ((s k).1 + 1) = (q : ℝ) := by
          simp [q, unitInterval.coe_symm_eq]
        rw [hqval, ← hq0]; ring
      · rw [(acRetractDeform_mkLower_of_ge φ w (m k) (s k) (n k) hge).1 hqpos,
          toJoin_mkLowerAC, MetrizableJoin.coord_mid]
        simp [unitInterval.coe_symm_eq]
  have hright_eq : ∀ k, (acRetractDeform φ w
      (⟨mkLowerAC φ w (m k).1 (s k) (n k).1 (Or.inl ⟨(m k).2, (n k).2⟩),
        mem_compl_fineShapeSub_of_mkLower φ w (m k) (s k) (n k)⟩, t k) :
      ApproachingCylinder φ w).toJoin.rightProj y = (n k).1 := fun k ↦ by
    have hle0 : (mkLowerAC φ w (m k).1 (s k) (n k).1 (Or.inl ⟨(m k).2, (n k).2⟩)).toJoin.coord ≤
        0 := by
      rw [toJoin_mkLowerAC, MetrizableJoin.coord_mid]; exact (mem_Ioc.mp (s k).2).2
    simpa [toJoin_mkLowerAC, MetrizableJoin.rightProj_mid] using
      (acRetractDeform_nonpos_props φ w (z := ⟨_, mem_compl_fineShapeSub_of_mkLower φ w
        (m k) (s k) (n k)⟩) hle0 (t k) y).2
  have hc_lim : Tendsto c atTop (𝓝 (min 1 (2 - 2 * (t₀ : ℝ)) * (s₀.1 + 1) - 1)) := by
    have hmin : Tendsto (fun k ↦ min 1 (2 - 2 * (t k : ℝ))) atTop
        (𝓝 (min 1 (2 - 2 * (t₀ : ℝ)))) :=
      tendsto_const_nhds.min (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_real))
    have hprod :=
      (hmin.mul (hs.add (tendsto_const_nhds (x := (1 : ℝ))))).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
    refine hprod.congr fun k ↦ ?_
    dsimp only [c]
    split_ifs with hle
    · rw [min_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith)]; ring
  by_cases ht1 : (t₀ : ℝ) = 1
  · refine ⟨inclCodAC φ w y,
      (mem_fineShapeSub_of_toJoin_right φ w (toJoin_inclCodAC φ w y)).mpr hy, ?_⟩
    rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_inclCodAC,
      MetrizableJoin.tendsto_right_iff_seq]
    have hc_m1 : Tendsto c atTop (𝓝 (-1 : ℝ)) := by
      simpa [ht1] using hc_lim
    exact ⟨hc_m1.congr fun k ↦ (hc_eq k).symm, hn.congr fun k ↦ (hright_eq k).symm⟩
  · have ht_lt1 : (t₀ : ℝ) < 1 := lt_of_le_of_ne t₀.2.2 ht1
    have hmin_pos : 0 < min (1 : ℝ) (2 - 2 * (t₀ : ℝ)) := lt_min zero_lt_one (by linarith)
    have hs0_pos : 0 < s₀.1 + 1 := by linarith [(mem_Ioc.mp s₀.2).1]
    have hc0_gt : -1 < min (1 : ℝ) (2 - 2 * (t₀ : ℝ)) * (s₀.1 + 1) - 1 := by
      nlinarith
    have hc0_le : min (1 : ℝ) (2 - 2 * (t₀ : ℝ)) * (s₀.1 + 1) - 1 ≤ 0 := by
      have h1 : min (1 : ℝ) (2 - 2 * (t₀ : ℝ)) ≤ 1 := min_le_left _ _
      have h2 : s₀.1 + 1 ≤ 1 := by linarith [(mem_Ioc.mp s₀.2).2]
      nlinarith
    let c₀ : Set.Ioc (-1 : ℝ) 0 := ⟨min 1 (2 - 2 * (t₀ : ℝ)) * (s₀.1 + 1) - 1, hc0_gt, hc0_le⟩
    refine ⟨mkLowerAC φ w x c₀ y (Or.inr ⟨hx, hy⟩),
      (mkLowerAC_mem_fineShapeSub_iff φ w _ _ _ _).mpr hx, ?_⟩
    rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_mkLowerAC,
      MetrizableJoin.tendsto_mid_iff_seq]
    have hev : ∀ᶠ k in atTop, -1 < c k := hc_lim.eventually (Ioi_mem_nhds hc0_gt)
    refine ⟨hc_lim.congr fun k ↦ (hc_eq k).symm,
      hm.congr' (hev.mono fun k hk ↦ ?_), hn.congr fun k ↦ (hright_eq k).symm⟩
    dsimp only [Function.comp_apply]
    by_cases hle : (t k : ℝ) ≤ 1 / 2
    · rw [acRetractDeform_mkLower_of_le φ w (m k) (s k) (n k) hle, toJoin_mkLowerAC,
        MetrizableJoin.leftProj_mid]
    · have hge : (1 : ℝ) / 2 ≤ (t k : ℝ) := le_of_not_ge hle
      let q : unitInterval :=
        σ ⟨2 * (t k : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨hge, (t k).2.2⟩⟩ *
          ⟨(s k).1 + 1, by linarith [(mem_Ioc.mp (s k).2).1],
            by linarith [(mem_Ioc.mp (s k).2).2]⟩
      have hqpos : 0 < (q : ℝ) := by
        have hck : c k = (q : ℝ) - 1 := by
          dsimp [c, q]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h))]
        linarith
      rw [(acRetractDeform_mkLower_of_ge φ w (m k) (s k) (n k) hge).1 hqpos, toJoin_mkLowerAC,
        MetrizableJoin.leftProj_mid]

/-- **Proposition 6.4 (approaching property of the SDR)** (`fSh_frac.tex:1800-1804`):
`acRetractDeform φ w` is `(FC(φ, w) × [0, 1])`-`FC(φ, w)`-approaching. -/
theorem isApproachingMap_acRetractDeform (hφ : IsApproachingMap X Y φ) :
    IsApproachingMap ((fineShapeSub φ w) ×ˢ (Set.univ : Set unitInterval)) (fineShapeSub φ w)
      ((acRetractDeform φ w).comp ((complProdUnivHomeomorph (fineShapeSub φ w)).symm :
        C(↥(((fineShapeSub φ w) ×ˢ (Set.univ : Set unitInterval))ᶜ),
          ↥((fineShapeSub φ w)ᶜ) × unitInterval))) := by
  rw [isApproachingMap_comp_complProdUnivHomeomorph_symm_iff]
  intro u t z₀ hz₀ hu
  obtain ⟨t₀, _, ns₀, hns₀, ht₀⟩ := isCompact_univ.tendsto_subseq (fun k ↦ mem_univ (t k))
  have hu₀ : Tendsto (fun k ↦ (u (ns₀ k) : ApproachingCylinder φ w)) atTop (𝓝 z₀) :=
    hu.comp hns₀.tendsto_atTop
  have hjoin := ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff.mp hu₀
  rcases (mem_fineShapeSub_iff φ w).mp hz₀ with
    ⟨x, hx, hz_eq⟩ | ⟨y, hy, hz_eq⟩ | ⟨x, s₀, hz_eq⟩ | ⟨x, s₀, y, hz_eq⟩
  · rw [hz_eq, MetrizableJoin.tendsto_left_iff_seq] at hjoin
    have hev : ∀ᶠ k in atTop, 0 < (u (ns₀ k)).1.toJoin.coord :=
      hjoin.1.eventually (Ioi_mem_nhds zero_lt_one)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    let shift : ℕ → ℕ := fun k ↦ k + N₀
    have hshift : StrictMono shift := strictMono_id.add_const N₀
    have hex : ∀ k, ∃ (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1),
        u (ns₀ (shift k)) = ⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩ :=
      fun k ↦ exists_mkUpper_of_coord_pos φ w (hN₀ (shift k) (Nat.le_add_left N₀ k))
    choose mSeq sSeq hSeq using hex
    have hm_lim : Tendsto (fun k ↦ (mSeq k : M)) atTop (𝓝 x) :=
      (hjoin.2.comp hshift.tendsto_atTop).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [hSeq k, toJoin_mkUpperAC_leftProj]
    have hs_lim : Tendsto (fun k ↦ (sSeq k : ℝ)) atTop (𝓝 1) :=
      (hjoin.1.comp hshift.tendsto_atTop).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [hSeq k, toJoin_mkUpperAC_coord]
    obtain ⟨z₁, hz₁, ns₁, hns₁, hlim⟩ := acRetractDeform_approaching_upper φ w hφ mSeq sSeq
      (fun k ↦ t (ns₀ (shift k))) hx hm_lim hs_lim (ht₀.comp hshift.tendsto_atTop)
    refine ⟨z₁, hz₁, ns₀ ∘ shift ∘ ns₁, hns₀.comp (hshift.comp hns₁), hlim.congr fun k ↦ ?_⟩
    change (acRetractDeform φ w (_, _) : ApproachingCylinder φ w) =
      (acRetractDeform φ w (u (ns₀ (shift (ns₁ k))), _) : ApproachingCylinder φ w)
    rw [hSeq (ns₁ k)]; rfl
  · rw [hz_eq, MetrizableJoin.tendsto_right_iff_seq] at hjoin
    have hev : ∀ᶠ k in atTop, (u (ns₀ k)).1.toJoin.coord ≤ 0 :=
      hjoin.1.eventually (Iic_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    refine ⟨inclCodAC φ w y,
      (mem_fineShapeSub_of_toJoin_right φ w (toJoin_inclCodAC φ w y)).mpr hy, ns₀, hns₀, ?_⟩
    rw [ApproachingCylinder.isEmbedding_toJoin.tendsto_nhds_iff, toJoin_inclCodAC,
      MetrizableJoin.tendsto_right_iff_seq]
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hjoin.1
        (Eventually.of_forall fun k ↦ MetrizableJoin.neg_one_le_coord _)
        (hev.mono fun k hk ↦ (acRetractDeform_nonpos_props φ w hk (t (ns₀ k)) y).1),
      hjoin.2.congr' (hev.mono fun k hk ↦
        (acRetractDeform_nonpos_props φ w hk (t (ns₀ k)) y).2.symm)⟩
  · rw [hz_eq, MetrizableJoin.tendsto_mid_iff_seq] at hjoin
    have hev : ∀ᶠ k in atTop, 0 < (u (ns₀ k)).1.toJoin.coord :=
      hjoin.1.eventually (Ioi_mem_nhds (mem_Ioo.mp s₀.2).1)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    let shift : ℕ → ℕ := fun k ↦ k + N₀
    have hshift : StrictMono shift := strictMono_id.add_const N₀
    have hex : ∀ k, ∃ (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1),
        u (ns₀ (shift k)) = ⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩ :=
      fun k ↦ exists_mkUpper_of_coord_pos φ w (hN₀ (shift k) (Nat.le_add_left N₀ k))
    choose mSeq sSeq hSeq using hex
    have hm_lim : Tendsto (fun k ↦ (mSeq k : M)) atTop (𝓝 x.1) :=
      (hjoin.2.1.comp hshift.tendsto_atTop).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [hSeq k, toJoin_mkUpperAC_leftProj]
    have hs_lim : Tendsto (fun k ↦ (sSeq k : ℝ)) atTop (𝓝 s₀.1) :=
      (hjoin.1.comp hshift.tendsto_atTop).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [hSeq k, toJoin_mkUpperAC_coord]
    obtain ⟨z₁, hz₁, ns₁, hns₁, hlim⟩ := acRetractDeform_approaching_upper φ w hφ mSeq sSeq
      (fun k ↦ t (ns₀ (shift k))) x.2 hm_lim hs_lim (ht₀.comp hshift.tendsto_atTop)
    refine ⟨z₁, hz₁, ns₀ ∘ shift ∘ ns₁, hns₀.comp (hshift.comp hns₁), hlim.congr fun k ↦ ?_⟩
    change (acRetractDeform φ w (_, _) : ApproachingCylinder φ w) =
      (acRetractDeform φ w (u (ns₀ (shift (ns₁ k))), _) : ApproachingCylinder φ w)
    rw [hSeq (ns₁ k)]; rfl
  · rw [hz_eq, MetrizableJoin.tendsto_mid_iff_seq] at hjoin
    by_cases hfreq : ∃ᶠ k in atTop, 0 < (u (ns₀ k)).1.toJoin.coord
    · obtain ⟨ns₁, hns₁, hpos⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hex : ∀ k, ∃ (m : ↥(Xᶜ)) (s : Set.Ioc (0 : ℝ) 1),
          u (ns₀ (ns₁ k)) = ⟨mkUpperAC φ w m.1 s, mem_compl_fineShapeSub_of_mkUpper φ w⟩ :=
        fun k ↦ exists_mkUpper_of_coord_pos φ w (hpos k)
      choose mSeq sSeq hSeq using hex
      have hm_lim : Tendsto (fun k ↦ (mSeq k : M)) atTop (𝓝 x.1) :=
        (hjoin.2.1.comp hns₁.tendsto_atTop).congr fun k ↦ by
          dsimp only [Function.comp_apply]; rw [hSeq k, toJoin_mkUpperAC_leftProj]
      have hs_lim : Tendsto (fun k ↦ (sSeq k : ℝ)) atTop (𝓝 s₀.1) :=
        (hjoin.1.comp hns₁.tendsto_atTop).congr fun k ↦ by
          dsimp only [Function.comp_apply]; rw [hSeq k, toJoin_mkUpperAC_coord]
      obtain ⟨z₁, hz₁, ns₂, hns₂, hlim⟩ := acRetractDeform_approaching_upper φ w hφ mSeq sSeq
        (fun k ↦ t (ns₀ (ns₁ k))) x.2 hm_lim hs_lim (ht₀.comp hns₁.tendsto_atTop)
      refine ⟨z₁, hz₁, ns₀ ∘ ns₁ ∘ ns₂, hns₀.comp (hns₁.comp hns₂), hlim.congr fun k ↦ ?_⟩
      change (acRetractDeform φ w (_, _) : ApproachingCylinder φ w) =
        (acRetractDeform φ w (u (ns₀ (ns₁ (ns₂ k))), _) : ApproachingCylinder φ w)
      rw [hSeq (ns₂ k)]; rfl
    · rw [Filter.not_frequently] at hfreq
      have hev1 : ∀ᶠ k in atTop, (u (ns₀ k)).1.toJoin.coord ≤ 0 :=
        hfreq.mono fun _ hk ↦ le_of_not_gt hk
      have hev2 : ∀ᶠ k in atTop, -1 < (u (ns₀ k)).1.toJoin.coord :=
        hjoin.1.eventually (Ioi_mem_nhds (mem_Ioc.mp s₀.2).1)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev1.and hev2)
      let shift : ℕ → ℕ := fun k ↦ k + N₀
      have hshift : StrictMono shift := strictMono_id.add_const N₀
      have hex : ∀ k, ∃ (m : ↥(Xᶜ)) (s : Set.Ioc (-1 : ℝ) 0) (n : ↥(Yᶜ)),
          u (ns₀ (shift k)) = ⟨mkLowerAC φ w m.1 s n.1 (Or.inl ⟨m.2, n.2⟩),
            mem_compl_fineShapeSub_of_mkLower φ w m s n⟩ := fun k ↦ by
        obtain ⟨hle0, hgt1⟩ := hN₀ (shift k) (Nat.le_add_left N₀ k)
        rcases (mem_compl_fineShapeSub_iff φ w).mp (u (ns₀ (shift k))).2 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, s, h⟩ | ⟨m, s, n, h⟩
        · exfalso; rw [h, MetrizableJoin.coord_left] at hle0; linarith
        · exfalso; rw [h, MetrizableJoin.coord_right] at hgt1; linarith
        · exfalso; rw [h, MetrizableJoin.coord_mid] at hle0
          have hp : (0 : ℝ) < (iooPosToIoo (by norm_num) le_rfl s).1 := (mem_Ioo.mp s.2).1
          linarith
        · exact ⟨m, s, n, Subtype.ext (ApproachingCylinder.ext
            (h.trans (toJoin_mkLowerAC φ w _ _ _ _).symm))⟩
      choose mSeq sSeq nSeq hSeq using hex
      have hm_lim : Tendsto (fun k ↦ (mSeq k : M)) atTop (𝓝 x.1) :=
        (hjoin.2.1.comp hshift.tendsto_atTop).congr fun k ↦ by
          dsimp only [Function.comp_apply]
          rw [hSeq k, toJoin_mkLowerAC, MetrizableJoin.leftProj_mid]
      have hs_lim : Tendsto (fun k ↦ (sSeq k : ℝ)) atTop (𝓝 s₀.1) :=
        (hjoin.1.comp hshift.tendsto_atTop).congr fun k ↦ by
          dsimp only [Function.comp_apply]
          rw [hSeq k, toJoin_mkLowerAC, MetrizableJoin.coord_mid]; rfl
      have hn_lim : Tendsto (fun k ↦ (nSeq k : N)) atTop (𝓝 y.1) :=
        (hjoin.2.2.comp hshift.tendsto_atTop).congr fun k ↦ by
          dsimp only [Function.comp_apply]
          rw [hSeq k, toJoin_mkLowerAC, MetrizableJoin.rightProj_mid]
      obtain ⟨z₁, hz₁, hlim⟩ := acRetractDeform_approaching_lower φ w mSeq sSeq nSeq
        (fun k ↦ t (ns₀ (shift k))) x.2 y.2 hm_lim hs_lim hn_lim (ht₀.comp hshift.tendsto_atTop)
      refine ⟨z₁, hz₁, ns₀ ∘ shift, hns₀.comp hshift, hlim.congr fun k ↦ ?_⟩
      change (acRetractDeform φ w (_, _) : ApproachingCylinder φ w) =
        (acRetractDeform φ w (u (ns₀ (shift k)), _) : ApproachingCylinder φ w)
      rw [hSeq k]; rfl

end ApproachingSDR

/-! ### 2. Proposition 6.4 (`FC_fdr`) -/

section Prop64

private lemma range_toAC_comp_inclCodFC {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) :
    Set.range ((⟨FineShapeCylinder.toAC, FineShapeCylinder.isEmbedding_toAC.continuous⟩ :
        C(FineShapeCylinder φ w, ApproachingCylinder φ w)).comp (inclCodFC φ w)) =
      Set.range (inclCodAC φ w) ∩ fineShapeSub φ w := by
  ext z; simp only [mem_range, mem_inter_iff, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1, (coe_inclCodFC φ w y).symm⟩, (inclCodFC φ w y).2⟩
  · rintro ⟨⟨n, rfl⟩, hz⟩
    have hn : n ∈ Y :=
      (mem_fineShapeSub_of_toJoin_right φ w (toJoin_inclCodAC φ w n)).mp hz
    exact ⟨⟨n, hn⟩, coe_inclCodFC φ w ⟨n, hn⟩⟩

/-- **Proposition 6.4 (`FC_fdr`, subset witness)** (`fSh_frac.tex:1770-1776, 1785-1810`):
explicit `FdrWitness` realizing `inclCodFC φ w : ↥Y ↪ FineShapeCylinder φ w` as an
FDR-embedding inside `ApproachingCylinder φ w`. -/
noncomputable def fdrWitness_inclCodFC {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (hM : IsAbsoluteRetractForMetrizable M) (hN : IsAbsoluteRetractForMetrizable N)
    {X : Set M} {Y : Set N} (hY : IsDeformationNegligible Y) (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (hφ : IsApproachingMap X Y φ) (w : AdditiveNegligibleWitness X) :
    let : MetrizableSpace M := hM.metrizableSpace
    let : MetrizableSpace N := hN.metrizableSpace
    FdrWitness (inclCodFC φ w) :=
  let : MetrizableSpace M := hM.metrizableSpace
  let : MetrizableSpace N := hN.metrizableSpace
  let eCompl : ↥((Set.range (⟨FineShapeCylinder.toAC,
      FineShapeCylinder.isEmbedding_toAC.continuous⟩ :
        C(FineShapeCylinder φ w, ApproachingCylinder φ w)))ᶜ) ≃ₜ
      ↥((fineShapeSub φ w)ᶜ) :=
    Homeomorph.setCongr (congrArg compl FineShapeCylinder.range_toAC)
  let Phi : C(↥((Set.range (⟨FineShapeCylinder.toAC,
      FineShapeCylinder.isEmbedding_toAC.continuous⟩ :
        C(FineShapeCylinder φ w, ApproachingCylinder φ w)))ᶜ) × unitInterval,
      ↥((Set.range (⟨FineShapeCylinder.toAC,
        FineShapeCylinder.isEmbedding_toAC.continuous⟩ :
          C(FineShapeCylinder φ w, ApproachingCylinder φ w)))ᶜ)) :=
    (eCompl.symm : C(_, _)).comp ((acRetractDeform φ w).comp
      ((eCompl : C(_, _)).prodMap (ContinuousMap.id unitInterval)))
  have hPhi_coe : ∀ m t, (Phi (m, t) : ApproachingCylinder φ w) =
      (acRetractDeform φ w (eCompl m, t) : ApproachingCylinder φ w) := fun _ _ ↦ rfl
  { ambient := ApproachingCylinder φ w
    isAr := isAbsoluteRetract_approachingCylinder hM hN hY φ w
    inclX := ⟨FineShapeCylinder.toAC, FineShapeCylinder.isEmbedding_toAC.continuous⟩
    isClosedEmbedding_inclX := ⟨FineShapeCylinder.isEmbedding_toAC, by
      change IsClosed (Set.range (FineShapeCylinder.toAC (φ := φ) (w := w)))
      rw [FineShapeCylinder.range_toAC]; exact isClosed_fineShapeSub φ w hY.isClosed⟩
    negX := by
      change IsDeformationNegligible (Set.range (FineShapeCylinder.toAC (φ := φ) (w := w)))
      rw [FineShapeCylinder.range_toAC]; exact isDeformationNegligible_fineShapeSub φ w hY
    subAr := Set.range (inclCodAC φ w)
    isClosed_subAr := (isClosedEmbedding_inclCodAC φ w).isClosed_range
    isAr_subAr := hN.of_homeomorph (isClosedEmbedding_inclCodAC φ w).isEmbedding.toHomeomorph
    subAr_inter_range := by
      rw [range_toAC_comp_inclCodFC φ w]; change Set.range (inclCodAC φ w) ∩
        Set.range (FineShapeCylinder.toAC (φ := φ) (w := w)) = _
      rw [FineShapeCylinder.range_toAC]
    negA := by
      have himg : (isClosedEmbedding_inclCodAC φ w).isEmbedding.toHomeomorph '' Y =
          (Subtype.val ⁻¹' Set.range
            ((⟨FineShapeCylinder.toAC, FineShapeCylinder.isEmbedding_toAC.continuous⟩ :
              C(FineShapeCylinder φ w, ApproachingCylinder φ w)).comp (inclCodFC φ w)) :
            Set ↥(Set.range (inclCodAC φ w))) := by
        ext ⟨z, n, hn⟩
        simp only [mem_image, mem_preimage, range_toAC_comp_inclCodFC, mem_inter_iff]
        constructor
        · rintro ⟨y, hy, heq⟩
          have hzn : inclCodAC φ w y = z := congrArg Subtype.val heq
          refine ⟨⟨y, hzn⟩, ?_⟩
          rw [← hzn]
          exact (mem_fineShapeSub_of_toJoin_right φ w (toJoin_inclCodAC φ w y)).mpr hy
        · rintro ⟨_, hz⟩
          have hn' : n ∈ Y := by
            rw [← hn] at hz
            exact (mem_fineShapeSub_of_toJoin_right φ w (toJoin_inclCodAC φ w n)).mp hz
          exact ⟨n, hn', Subtype.ext hn⟩
      rw [← himg]
      exact hY.of_homeomorph (isClosedEmbedding_inclCodAC φ w).isEmbedding.toHomeomorph
    Phi := Phi
    approaching_Phi := by
      rw [isApproachingMap_comp_complProdUnivHomeomorph_symm_iff]
      intro u t z₀ hz₀ hu
      have hz₀' : z₀ ∈ fineShapeSub φ w := by
        rwa [← FineShapeCylinder.range_toAC (φ := φ) (w := w)]
      have hseq := (isApproachingMap_comp_complProdUnivHomeomorph_symm_iff
        (acRetractDeform φ w)).mp (isApproachingMap_acRetractDeform φ w hφ)
      obtain ⟨z₁, hz₁, ns, hns, hlim⟩ := hseq (fun k ↦ eCompl (u k)) t z₀ hz₀' hu
      refine ⟨z₁, ?_, ns, hns, hlim⟩
      change z₁ ∈ Set.range (FineShapeCylinder.toAC (φ := φ) (w := w))
      rwa [FineShapeCylinder.range_toAC (φ := φ) (w := w)]
    Phi_zero := fun m ↦ Subtype.ext <|
      (hPhi_coe m 0).trans (congrArg Subtype.val (acRetractDeform_zero φ w (eCompl m)))
    Phi_one_mem_subAr := fun m ↦
      (hPhi_coe m 1).symm ▸ acRetractDeform_one_mem_range_inclCodAC φ w (eCompl m)
    Phi_fixed := fun m t hm ↦ by
      rcases hm with ⟨n, hn⟩
      have hnY : n ∈ Yᶜ := fun hy ↦ m.2 (by
        change (m : ApproachingCylinder φ w) ∈
          Set.range (FineShapeCylinder.toAC (φ := φ) (w := w))
        rw [FineShapeCylinder.range_toAC, ← hn]
        exact (mem_fineShapeSub_of_toJoin_right φ w (toJoin_inclCodAC φ w n)).mpr hy)
      have heq : eCompl m =
          ⟨inclCodAC φ w n, mem_compl_fineShapeSub_of_inclCodAC φ w hnY⟩ :=
        Subtype.ext hn.symm
      apply Subtype.ext
      rw [hPhi_coe m t, heq, acRetractDeform_inclCodAC φ w ⟨n, hnY⟩ t]
      exact hn }

/-- **Proposition 6.4 (`FC_fdr`, subset FDR-embedding)** (`fSh_frac.tex:1770-1776`):
`inclCodFC φ w : ↥Y ↪ FineShapeCylinder φ w` is an FDR-embedding. -/
theorem isFdrEmbedding_inclCodFC {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (hM : IsAbsoluteRetractForMetrizable M) (hN : IsAbsoluteRetractForMetrizable N)
    {X : Set M} {Y : Set N} (hY : IsDeformationNegligible Y) (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (hφ : IsApproachingMap X Y φ) (w : AdditiveNegligibleWitness X) :
    let : MetrizableSpace M := hM.metrizableSpace
    let : MetrizableSpace N := hN.metrizableSpace
    IsFdrEmbedding (inclCodFC φ w) := by
  let : MetrizableSpace M := hM.metrizableSpace
  let : MetrizableSpace N := hN.metrizableSpace
  exact (isFdrEmbedding_iff _).mpr
    ⟨isClosedEmbedding_inclCodFC φ w hY.isClosed, ⟨fdrWitness_inclCodFC hM hN hY φ hφ w⟩⟩

/-- Standard domain embedding `u : X ↪ FineShapeCylinder φ w` induced by `E_X`. -/
noncomputable def inclDomFC_emb {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl)) (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    C(X, FineShapeCylinder φ w) :=
  (inclDomFC φ w).comp ⟨fun x ↦ ⟨E_X.incl x, mem_range_self x⟩,
    E_X.incl.continuous.subtype_mk _⟩

/-- Evaluation of `inclDomFC_emb`. -/
@[simp] theorem inclDomFC_emb_apply {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl)) (w : AdditiveNegligibleWitness (Set.range E_X.incl)) (x : X) :
    inclDomFC_emb E_X E_Y φ w x = inclDomFC φ w ⟨E_X.incl x, mem_range_self x⟩ := by rfl

/-- Standard codomain embedding `i : Y ↪ FineShapeCylinder φ w` induced by `E_Y`. -/
noncomputable def inclCodFC_emb {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl)) (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    C(Y, FineShapeCylinder φ w) :=
  (inclCodFC φ w).comp ⟨fun y ↦ ⟨E_Y.incl y, mem_range_self y⟩,
    E_Y.incl.continuous.subtype_mk _⟩

/-- Evaluation of `inclCodFC_emb`. -/
@[simp] theorem inclCodFC_emb_apply {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl)) (w : AdditiveNegligibleWitness (Set.range E_X.incl)) (y : Y) :
    inclCodFC_emb E_X E_Y φ w y = inclCodFC φ w ⟨E_Y.incl y, mem_range_self y⟩ := by rfl

/-- `inclDomFC_emb` is a closed embedding. -/
theorem isClosedEmbedding_inclDomFC_emb {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl)) (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    IsClosedEmbedding (inclDomFC_emb E_X E_Y φ w) :=
  (isClosedEmbedding_inclDomFC φ w).comp
    E_X.isClosedEmbedding_incl.isEmbedding.toHomeomorph.isClosedEmbedding

/-- `inclCodFC_emb` is a closed embedding. -/
theorem isClosedEmbedding_inclCodFC_emb {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl)) (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    IsClosedEmbedding (inclCodFC_emb E_X E_Y φ w) :=
  (isClosedEmbedding_inclCodFC φ w E_Y.isClosedEmbedding_incl.isClosed_range).comp
    E_Y.isClosedEmbedding_incl.isEmbedding.toHomeomorph.isClosedEmbedding

/-- Explicit `FdrWitness` for `inclCodFC_emb E_X E_Y φ w : Y ↪ FineShapeCylinder φ w`. -/
noncomputable def fdrWitness_inclCodFC_emb {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl))
    (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ)
    (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    FdrWitness (inclCodFC_emb E_X E_Y φ w) :=
  let fw := fdrWitness_inclCodFC E_X.isAr E_Y.isAr E_Y.negligible φ hφ w
  have hr : Set.range (fw.inclX.comp (inclCodFC_emb E_X E_Y φ w)) =
      Set.range (fw.inclX.comp (inclCodFC φ w)) := by
    ext z; simp only [mem_range, ContinuousMap.comp_apply, inclCodFC_emb_apply]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨E_Y.incl y, mem_range_self y⟩, hy⟩,
      fun ⟨⟨_, y, rfl⟩, hy⟩ ↦ ⟨y, hy⟩⟩
  { ambient := fw.ambient
    isAr := fw.isAr
    inclX := fw.inclX
    isClosedEmbedding_inclX := fw.isClosedEmbedding_inclX
    negX := fw.negX
    subAr := fw.subAr
    isClosed_subAr := fw.isClosed_subAr
    isAr_subAr := fw.isAr_subAr
    subAr_inter_range := hr.symm ▸ fw.subAr_inter_range
    negA := hr.symm ▸ fw.negA
    Phi := fw.Phi
    approaching_Phi := fw.approaching_Phi
    Phi_zero := fw.Phi_zero
    Phi_one_mem_subAr := fw.Phi_one_mem_subAr
    Phi_fixed := fw.Phi_fixed }

/-- **Proposition 6.4 (`FC_fdr`, FDR-embedding)** (`fSh_frac.tex:1770-1776`):
for ambient AR embeddings `E_X`, `E_Y` with `Set.range E_X.incl` additively deformation-negligible
and an approaching map `φ : E_X.compl → E_Y.compl`, `inclCodFC_emb E_X E_Y φ w` is an
FDR-embedding. -/
theorem isFdrEmbedding_inclCodFC_emb {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl))
    (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ)
    (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    IsFdrEmbedding (inclCodFC_emb E_X E_Y φ w) :=
  (isFdrEmbedding_iff _).mpr
    ⟨isClosedEmbedding_inclCodFC_emb E_X E_Y φ w, ⟨fdrWitness_inclCodFC_emb E_X E_Y φ hφ w⟩⟩

/-- **Proposition 6.4 (`FC_fdr`, commutative triangle)** (`fSh_frac.tex:1775, 1806-1809`):
`[i]_{fSh} ∘ [φ] = [u]_{fSh}` in `FineShapeHom`. -/
theorem fineShapeHom_inclCodFC_emb_comp {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl))
    (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ)
    (w : AdditiveNegligibleWitness (Set.range E_X.incl)) :
    FineShapeHom.comp (inducedFineShape (inclCodFC_emb E_X E_Y φ w))
        (FineShapeHom.mk ⟨E_X, E_Y, φ, hφ⟩) =
      inducedFineShape (inclDomFC_emb E_X E_Y φ w) := by
  let embFC : AmbientArEmbedding (FineShapeCylinder φ w) :=
    { ambient := ApproachingCylinder φ w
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
        exact isDeformationNegligible_fineShapeSub φ w E_Y.negligible }
  have hrange : Set.range embFC.incl = fineShapeSub φ w := FineShapeCylinder.range_toAC
  have hpre_u : (inclDomAC φ w) ⁻¹' (Set.range embFC.incl) = Set.range E_X.incl := by
    rw [hrange, preimage_inclDomAC_fineShapeSub]
  have hpre_i : (inclCodAC φ w) ⁻¹' (Set.range embFC.incl) = Set.range E_Y.incl := by
    rw [hrange, preimage_inclCodAC_fineShapeSub]
  have hu_eq : inducedFineShape (inclDomFC_emb E_X E_Y φ w) =
      FineShapeHom.mk ⟨E_X, embFC, restrictComplOfPreimage (inclDomAC φ w) hpre_u,
        isApproachingMap_restrictComplOfPreimage (inclDomAC φ w) hpre_u⟩ :=
    inducedFineShape_eq_mk_of_extends (inclDomFC_emb E_X E_Y φ w) E_X embFC
      (inclDomAC φ w) (fun x ↦ (coe_inclDomFC φ w ⟨E_X.incl x, mem_range_self x⟩).symm) hpre_u
  have hi_eq : inducedFineShape (inclCodFC_emb E_X E_Y φ w) =
      FineShapeHom.mk ⟨E_Y, embFC, restrictComplOfPreimage (inclCodAC φ w) hpre_i,
        isApproachingMap_restrictComplOfPreimage (inclCodAC φ w) hpre_i⟩ :=
    inducedFineShape_eq_mk_of_extends (inclCodFC_emb E_X E_Y φ w) E_Y embFC
      (inclCodAC φ w) (fun y ↦ (coe_inclCodFC φ w ⟨E_Y.incl y, mem_range_self y⟩).symm) hpre_i
  rw [hu_eq, hi_eq, FineShapeHom.comp_mk_same_mid, FineShapeHom.mk_eq_mk_iff,
    sameFineShapeClass_same_ambient_iff]
  let eCompl : ↥((fineShapeSub φ w)ᶜ) ≃ₜ embFC.compl :=
    Homeomorph.setCongr (congrArg compl hrange.symm)
  let domCompl : C(E_X.compl, ↥((fineShapeSub φ w)ᶜ)) :=
    ⟨fun m ↦ ⟨inclDomAC φ w m.1, mem_compl_fineShapeSub_of_inclDomAC φ w m.2⟩,
      ((inclDomAC φ w).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let Φ : C(E_X.compl × unitInterval, embFC.compl) :=
    (eCompl : C(↥((fineShapeSub φ w)ᶜ), embFC.compl)).comp
      ((acRetractDeform φ w).comp (domCompl.prodMap (ContinuousMap.id unitInterval)))
  have hΦ_appr : ∀ (m : ℕ → E_X.compl) (t : ℕ → unitInterval) (x : E_X.ambient),
      x ∈ Set.range E_X.incl → Tendsto (fun k ↦ (m k : E_X.ambient)) atTop (𝓝 x) →
      ∃ z ∈ Set.range embFC.incl, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun k ↦ (Φ (m (ns k), t (ns k)) : ApproachingCylinder φ w)) atTop (𝓝 z) := by
    intro m t x hx hm
    have hu_lim : Tendsto (fun k ↦ (domCompl (m k) : ApproachingCylinder φ w)) atTop
        (𝓝 (inclDomAC φ w x)) :=
      (inclDomAC φ w).continuous.continuousAt.tendsto.comp hm
    have hx_fc : inclDomAC φ w x ∈ fineShapeSub φ w :=
      (mem_fineShapeSub_of_toJoin_left φ w (toJoin_inclDomAC φ w x)).mpr hx
    have hseq := (isApproachingMap_comp_complProdUnivHomeomorph_symm_iff
      (acRetractDeform φ w)).mp (isApproachingMap_acRetractDeform φ w hφ)
    obtain ⟨z₁, hz₁, ns, hns, hlim⟩ :=
      hseq (fun k ↦ domCompl (m k)) t (inclDomAC φ w x) hx_fc hu_lim
    exact ⟨z₁, hrange.symm ▸ hz₁, ns, hns, hlim⟩
  have hΦ_coe : ∀ m t, (Φ (m, t) : ApproachingCylinder φ w) =
      (acRetractDeform φ w (domCompl m, t) : ApproachingCylinder φ w) := fun _ _ ↦ rfl
  have hhom : ApproachingHomotopic (restrictComplOfPreimage (inclDomAC φ w) hpre_u)
      ((restrictComplOfPreimage (inclCodAC φ w) hpre_i).comp φ) :=
    (approachingHomotopic_iff _ _).mpr ⟨ApproachingHomotopy.ofProd Φ hΦ_appr
      (fun m ↦ Subtype.ext <| (hΦ_coe m 0).trans <|
        (congrArg Subtype.val (acRetractDeform_zero φ w (domCompl m))).trans
          (restrictComplOfPreimage_apply_coe (inclDomAC φ w) hpre_u m).symm)
      (fun m ↦ Subtype.ext <| (hΦ_coe m 1).trans <|
        (acRetractDeform_inclDomAC_one φ w m).trans
          (restrictComplOfPreimage_apply_coe (inclCodAC φ w) hpre_i (φ m)).symm)⟩
  exact hhom.symm

/-- **Proposition 6.4 (`FC_fdr`, `FineShapeCat` inverse formula)** (`fSh_frac.tex:1775`):
in `FineShapeCat`, `[u]_{fSh} ≫ [i]_{fSh}⁻¹ = [φ]`. -/
theorem fineShapeCat_inclDomFC_emb_comp_inv_inclCodFC_emb {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    (E_X : AmbientArEmbedding X) (E_Y : AmbientArEmbedding Y)
    (φ : C(E_X.compl, E_Y.compl))
    (hφ : IsApproachingMap (Set.range E_X.incl) (Set.range E_Y.incl) φ)
    (w : AdditiveNegligibleWitness (Set.range E_X.incl))
    [IsIso (toFineShape.map (MetrizableCat.mkHom (inclCodFC_emb E_X E_Y φ w)))] :
    toFineShape.map (MetrizableCat.mkHom (inclDomFC_emb E_X E_Y φ w)) ≫
        inv (toFineShape.map (MetrizableCat.mkHom (inclCodFC_emb E_X E_Y φ w))) =
      (FineShapeHom.mk ⟨E_X, E_Y, φ, hφ⟩ :
        toFineShape.obj (MetrizableCat.mkObj X) ⟶ toFineShape.obj (MetrizableCat.mkObj Y)) := by
  rw [IsIso.comp_inv_eq, FineShapeCat.comp_eq, toFineShape_map, toFineShape_map,
    MetrizableCat.ofHom_hom_hom, MetrizableCat.ofHom_hom_hom]
  exact (fineShapeHom_inclCodFC_emb_comp E_X E_Y φ hφ w).symm

end Prop64

/-! ### 3. Corollary 6.5 (`fSh_represent`) and Introduction Theorem 1.3 -/

section Cor65

/-- **Corollary 6.5 (`fSh_represent`) and Introduction Theorem 1.3**
(`fSh_frac.tex:193-198, 1778-1783`): for any fine shape morphism `c : FineShapeHom X Y`
between metrizable spaces `X` and `Y`, there exist a metrizable space `Z` and closed embeddings
`u : C(X, Z)` and `i : C(Y, Z)` such that `i` is an FDR-embedding (hence a fine shape equivalence)
and `[i]_{fSh}⁻¹ ∘ [u]_{fSh} = c`. -/
theorem exists_fSh_cospan_closedEmbedding_repr {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [MetrizableSpace X] [MetrizableSpace Y] (c : FineShapeHom X Y) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MetrizableSpace Z)
      (u : C(X, Z)) (i : C(Y, Z)),
      IsClosedEmbedding u ∧ IsClosedEmbedding i ∧ IsFdrEmbedding i ∧ IsFineShapeEquiv i ∧
      FineShapeHom.comp (inducedFineShape i) c = inducedFineShape u ∧
      ∀ (_ : IsIso (toFineShape.map (MetrizableCat.mkHom i))),
        toFineShape.map (MetrizableCat.mkHom u) ≫
          inv (toFineShape.map (MetrizableCat.mkHom i)) =
          (c : toFineShape.obj (MetrizableCat.mkObj X) ⟶
            toFineShape.obj (MetrizableCat.mkObj Y)) := by
  obtain ⟨E_X, hadd⟩ := AmbientArEmbedding.exists_additive X
  obtain ⟨E_Y⟩ := AmbientArEmbedding.exists Y
  obtain ⟨φ, hφ, rfl⟩ := exists_rep_with_ambient c E_X E_Y
  let w := AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible hadd
  have hfdr := isFdrEmbedding_inclCodFC_emb E_X E_Y φ hφ w
  refine ⟨FineShapeCylinder φ w, inferInstance, inferInstance,
    inclDomFC_emb E_X E_Y φ w, inclCodFC_emb E_X E_Y φ w,
    isClosedEmbedding_inclDomFC_emb E_X E_Y φ w,
    isClosedEmbedding_inclCodFC_emb E_X E_Y φ w,
    hfdr, hfdr.isFineShapeEquiv,
    fineShapeHom_inclCodFC_emb_comp E_X E_Y φ hφ w, fun _ ↦ ?_⟩
  exact fineShapeCat_inclDomFC_emb_comp_inv_inclCodFC_emb E_X E_Y φ hφ w

end Cor65

end Papers.arxiv_2311_11624
