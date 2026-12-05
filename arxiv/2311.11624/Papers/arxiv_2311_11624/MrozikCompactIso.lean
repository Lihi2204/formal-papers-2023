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

public import PaperLib.Topology.Metrizable.Join
public import Papers.arxiv_2311_11624.Approaching
public import Papers.arxiv_2311_11624.ApproachingCylinder
public import Papers.arxiv_2311_11624.ApproachingCylinderIso
public import Papers.arxiv_2311_11624.MrozikCompactHomotopy
public import Papers.arxiv_2311_11624.MrozikCompactNegligible
public import Papers.arxiv_2311_11624.MrozikCylinder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences
import Papers.arxiv_2311_11624.FineShapeCylinder

/-!
# Compact-Case Equivalence of Mrozik's Cylinder and the Approaching Cylinder

This module formalizes the third part of the compact-case equivalence from the Appendix of
Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*
(`arXiv:2311.11624`, `fSh_frac.tex:2290-2296`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- Quotient collapse and compact-case isomorphism: constructing `approachingCylinderObj_iso_base`
  from `acRetractDeform`, defining `mrozikQuotientMap` and `mrozikQuotientHom` collapsing
  $C_- \cup N$ onto $N$, and deducing `mrozikCylinderIsoApproachingCylinder`,
  `mrozik_approaching_equiv_compact`, and a concrete witness on `unitInterval`.

## Main declarations

- `Papers.arxiv_2311_11624.approachingCylinderInclCodHom`,
  `Papers.arxiv_2311_11624.approachingCylinderRetractHom`,
  `Papers.arxiv_2311_11624.approachingCylinderInclCodHom_comp_retractHom`,
  `Papers.arxiv_2311_11624.approachingCylinderObj_iso_base`,
  `Papers.arxiv_2311_11624.mrozikQuotientMap`, `Papers.arxiv_2311_11624.mrozikQuotientHom`,
  `Papers.arxiv_2311_11624.mrozikCylinderIsoApproachingCylinder`,
  `Papers.arxiv_2311_11624.mrozik_approaching_equiv_compact`,
  `Papers.arxiv_2311_11624.witness_mrozik_compact_unitInterval`

## Source correspondence

- `fSh_frac.tex:2290-2296`: `approachingCylinderObj_iso_base`, `mrozikQuotientMap`,
  `mrozikQuotientHom`, `mrozikCylinderIsoApproachingCylinder`, `mrozik_approaching_equiv_compact`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_11624

open CategoryTheory Filter Function Set Topology TopologicalSpace unitInterval

universe u

/-! ### Quotient Collapse and Compact-Case Equivalence (`fSh_frac.tex:2290-2296`) -/

section QuotientAndCompactIso

private noncomputable abbrev acObjAux {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w : AdditiveNegligibleWitness A.sub) : ApproachingCat.{u} where
  ambient := ApproachingCylinder φ.toContinuousMap w
  sub := fineShapeSub φ.toContinuousMap w
  negligible := isDeformationNegligible_fineShapeSub φ.toContinuousMap w B.negligible

private noncomputable def acInclCodAux {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w : AdditiveNegligibleWitness A.sub) : B ⟶ acObjAux φ w where
  toContinuousMap := ⟨fun n ↦ ⟨inclCodAC φ.toContinuousMap w n.1,
      mem_compl_fineShapeSub_of_inclCodAC φ.toContinuousMap w n.2⟩,
    ((inclCodAC φ.toContinuousMap w).continuous.comp continuous_subtype_val).subtype_mk _⟩
  approaching := isApproachingMap_of_ambient_extension (inclCodAC φ.toContinuousMap w)
    (fun _ ↦ rfl) (fun n hn ↦ (mem_fineShapeSub_of_toJoin_right φ.toContinuousMap w
      (toJoin_inclCodAC φ.toContinuousMap w n)).mpr hn)

private noncomputable def acRetractAuxFun {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w : AdditiveNegligibleWitness A.sub) (z : (acObjAux φ w).compl) : B.compl :=
  let e := (isClosedEmbedding_inclCodAC φ.toContinuousMap w).isEmbedding.toHomeomorph
  let y := e.symm ⟨(acRetractDeform φ.toContinuousMap w (z, 1)).1,
    acRetractDeform_one_mem_range_inclCodAC φ.toContinuousMap w z⟩
  ⟨y, fun h ↦ (acRetractDeform φ.toContinuousMap w (z, 1)).2 <| by
    rw [← (congrArg Subtype.val (e.apply_symm_apply _) : inclCodAC φ.toContinuousMap w y = _)]
    exact (mem_fineShapeSub_of_toJoin_right φ.toContinuousMap w (toJoin_inclCodAC _ _ y)).mpr h⟩

private lemma inclCodAC_acRetractAuxFun {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w : AdditiveNegligibleWitness A.sub) (z : (acObjAux φ w).compl) :
    inclCodAC φ.toContinuousMap w (acRetractAuxFun φ w z).1 =
      (acRetractDeform φ.toContinuousMap w (z, 1)).1 :=
  congrArg Subtype.val
    ((isClosedEmbedding_inclCodAC φ.toContinuousMap w).isEmbedding.toHomeomorph.apply_symm_apply _)

private noncomputable def acRetractAux {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w : AdditiveNegligibleWitness A.sub) : acObjAux φ w ⟶ B where
  toContinuousMap := ⟨acRetractAuxFun φ w, Continuous.subtype_mk
    ((isClosedEmbedding_inclCodAC φ.toContinuousMap w).isEmbedding.toHomeomorph.symm
      |>.continuous.comp ((continuous_subtype_val.comp ((acRetractDeform
        φ.toContinuousMap w).continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk
        _)) _⟩
  approaching := by
    let e := (isClosedEmbedding_inclCodAC φ.toContinuousMap w).isEmbedding.toHomeomorph
    rw [isApproachingMap_iff]; intro u z₀ hz₀ hu
    obtain ⟨z₁, hz₁, ns, hns, hlim⟩ := ((isApproachingMap_comp_complProdUnivHomeomorph_symm_iff
      (acRetractDeform φ.toContinuousMap w)).mp (isApproachingMap_acRetractDeform
      φ.toContinuousMap w φ.approaching)) u (fun _ ↦ 1) z₀ hz₀ hu
    have hz₁_range : z₁ ∈ Set.range (inclCodAC φ.toContinuousMap w) :=
      (isClosedEmbedding_inclCodAC φ.toContinuousMap w).isClosed_range.mem_of_tendsto hlim
        (Eventually.of_forall fun k ↦ acRetractDeform_one_mem_range_inclCodAC _ _ (u (ns k)))
    obtain ⟨y, hy_eq⟩ := id hz₁_range
    refine ⟨y, (mem_fineShapeSub_of_toJoin_right φ.toContinuousMap w
        (toJoin_inclCodAC _ _ y)).mp (hy_eq ▸ hz₁), ns, hns, ?_⟩
    have hlim_y := e.symm.continuous.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr hlim :
      Tendsto (fun k ↦ (⟨(acRetractDeform φ.toContinuousMap w (u (ns k), 1)).1,
        acRetractDeform_one_mem_range_inclCodAC _ _ (u (ns k))⟩ : _))
        atTop (𝓝 ⟨z₁, hz₁_range⟩))
    rwa [e.symm_apply_eq.mpr (Subtype.ext hy_eq.symm)] at hlim_y

private lemma acInclCodAux_comp_acRetractAux {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w : AdditiveNegligibleWitness A.sub) : acInclCodAux φ w ≫ acRetractAux φ w = 𝟙 B := by
  apply ApproachingHom.ext; ext n; apply (isClosedEmbedding_inclCodAC φ.toContinuousMap w).injective
  rw [ApproachingObj.comp_apply, ApproachingObj.id_apply]
  exact (inclCodAC_acRetractAuxFun φ w (acInclCodAux φ w n)).trans <|
    congrArg Subtype.val (acRetractDeform_inclCodAC φ.toContinuousMap w n 1)

private noncomputable def acRetractAux_homotopy {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w : AdditiveNegligibleWitness A.sub) :
    ApproachingHomotopy (ContinuousMap.id (acObjAux φ w).compl)
      ((acInclCodAux φ w).toContinuousMap.comp (acRetractAux φ w).toContinuousMap) :=
  ApproachingHomotopy.ofProd (acRetractDeform φ.toContinuousMap w)
    ((isApproachingMap_comp_complProdUnivHomeomorph_symm_iff
      (acRetractDeform φ.toContinuousMap w)).mp
      (isApproachingMap_acRetractDeform φ.toContinuousMap w φ.approaching))
    (fun z ↦ acRetractDeform_zero φ.toContinuousMap w z)
    (fun z ↦ Subtype.ext (inclCodAC_acRetractAuxFun φ w z).symm)

/-- Canonical inclusion `B ⟶ approachingCylinderObj φ w` in `ApproachingCat`. -/
noncomputable def approachingCylinderInclCodHom {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w : AdditiveNegligibleWitness A.sub) : B ⟶ approachingCylinderObj φ w :=
  acInclCodAux φ w ≫ eqToHom (approachingCylinderObj_def φ w).symm

/-- Approaching retraction `approachingCylinderObj φ w ⟶ B` induced by `acRetractDeform`. -/
noncomputable def approachingCylinderRetractHom {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w : AdditiveNegligibleWitness A.sub) : approachingCylinderObj φ w ⟶ B :=
  eqToHom (approachingCylinderObj_def φ w) ≫ acRetractAux φ w

/-- `approachingCylinderRetractHom` is a one-sided retraction of `approachingCylinderInclCodHom`. -/
@[simp] theorem approachingCylinderInclCodHom_comp_retractHom {A B : ApproachingObj.{u}}
    (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    approachingCylinderInclCodHom φ w ≫ approachingCylinderRetractHom φ w = 𝟙 B := by
  dsimp only [approachingCylinderInclCodHom, approachingCylinderRetractHom]
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    acInclCodAux_comp_acRetractAux]

/-- Isomorphism in `ApproachingHomotopyCat` ($\mathrm{hMAppr}$) between
`(AC(φ, w), FC(φ, w))` and `B = (N, Y)` induced by `acRetractDeform`. -/
noncomputable def approachingCylinderObj_iso_base {A B : ApproachingObj.{u}} (φ : A ⟶ B)
    (w : AdditiveNegligibleWitness A.sub) :
    toApproachingHomotopyCat.obj (approachingCylinderObj φ w) ≅
      toApproachingHomotopyCat.obj B where
  hom := toApproachingHomotopyCat.map (approachingCylinderRetractHom φ w)
  inv := toApproachingHomotopyCat.map (approachingCylinderInclCodHom φ w)
  hom_inv_id := by
    dsimp only [approachingCylinderRetractHom, approachingCylinderInclCodHom]
    have h1 : toApproachingHomotopyCat.map (acRetractAux φ w ≫ acInclCodAux φ w) =
        𝟙 (toApproachingHomotopyCat.obj (acObjAux φ w)) := by
      rw [← toApproachingHomotopyCat.map_id, toApproachingHomotopyCat_map_eq_iff,
        ApproachingObj.comp_toContinuousMap, ApproachingObj.id_toContinuousMap]
      exact (approachingHomotopic_iff _ _).mpr ⟨(acRetractAux_homotopy φ w).symm⟩
    rw [← toApproachingHomotopyCat.map_comp, Category.assoc, ← Category.assoc (acRetractAux φ w),
      toApproachingHomotopyCat.map_comp, toApproachingHomotopyCat.map_comp, h1, Category.id_comp,
      ← toApproachingHomotopyCat.map_comp, eqToHom_trans, eqToHom_refl,
      toApproachingHomotopyCat.map_id]
  inv_hom_id := by
    rw [← toApproachingHomotopyCat.map_comp, approachingCylinderInclCodHom_comp_retractHom,
      toApproachingHomotopyCat.map_id]

section QuotientMapHelpers

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {X : Set M} {Y : Set N}

private noncomputable def mrozikQuotientFun (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (w : AdditiveNegligibleWitness X) (z : ApproachingCylinder φ w) :
    MrozikAmbientCylinder φ w.homotopy w.notMem_of_pos :=
  match z.toJoin with
  | .left m => mrozikLeft φ w.homotopy w.notMem_of_pos m
  | .right n => mrozikRight φ w.homotopy w.notMem_of_pos n
  | .mid m r n => if hr : 0 < r.1 then
      mrozikMid φ w.homotopy w.notMem_of_pos m ⟨r.1, hr, r.2.2⟩
    else mrozikRight φ w.homotopy w.notMem_of_pos n

private lemma mrozikQuotientFun_left (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    {z : ApproachingCylinder φ w} {m : M} (h : z.toJoin = .left m) :
    mrozikQuotientFun φ w z = mrozikLeft φ w.homotopy w.notMem_of_pos m := by
  dsimp only [mrozikQuotientFun]; rw [h]

private lemma mrozikQuotientFun_right (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    {z : ApproachingCylinder φ w} {n : N} (h : z.toJoin = .right n) :
    mrozikQuotientFun φ w z = mrozikRight φ w.homotopy w.notMem_of_pos n := by
  dsimp only [mrozikQuotientFun]; rw [h]

private lemma mrozikQuotientFun_mid_pos (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    {z : ApproachingCylinder φ w} {m : M} {r : Ioo (-1 : ℝ) 1} {n : N}
    (h : z.toJoin = .mid m r n) (hr : 0 < r.1) :
    mrozikQuotientFun φ w z = mrozikMid φ w.homotopy w.notMem_of_pos m ⟨r.1, hr, r.2.2⟩ := by
  dsimp only [mrozikQuotientFun]; rw [h]; exact dite_eq_left hr

private lemma mrozikQuotientFun_mid_nonpos (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    {z : ApproachingCylinder φ w} {m : M} {r : Ioo (-1 : ℝ) 1} {n : N}
    (h : z.toJoin = .mid m r n) (hr : ¬ 0 < r.1) :
    mrozikQuotientFun φ w z = mrozikRight φ w.homotopy w.notMem_of_pos n := by
  dsimp only [mrozikQuotientFun]; rw [h]; exact dite_eq_right hr

private lemma mrozikQuotientFun_coord (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    (z : ApproachingCylinder φ w) :
    (mrozikQuotientFun φ w z : MetrizableJoin M N).coord = 2 * max z.toJoin.coord 0 - 1 := by
  cases hz : z.toJoin with
  | left m =>
      rw [mrozikQuotientFun_left φ w hz, coe_mrozikLeft, MetrizableJoin.coord_left]; norm_num
  | right n =>
      rw [mrozikQuotientFun_right φ w hz, coe_mrozikRight, MetrizableJoin.coord_right]; norm_num
  | mid m r n =>
      by_cases hr : 0 < r.1
      · rw [mrozikQuotientFun_mid_pos φ w hz hr, coe_mrozikMid, MetrizableJoin.coord_mid,
          coe_mrozikToJoinCoord, MetrizableJoin.coord_mid, max_eq_left hr.le]
      · rw [mrozikQuotientFun_mid_nonpos φ w hz hr, coe_mrozikRight, MetrizableJoin.coord_right,
          MetrizableJoin.coord_mid, max_eq_right (le_of_not_gt hr)]; norm_num

private lemma mrozikQuotientFun_eq_insert_of_coord_pos [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X)
    {z : ApproachingCylinder φ w} (hz : 0 < z.toJoin.coord) :
    mrozikQuotientFun φ w z =
      mrozikCylinderInsert φ w.homotopy w.notMem_of_pos (upperHalfHomeomorph φ w ⟨z, hz⟩) := by
  let p := upperHalfHomeomorph φ w ⟨z, hz⟩
  have hz_eq : z = mkUpperAC φ w p.1 p.2 :=
    (congrArg Subtype.val ((upperHalfHomeomorph φ w).symm_apply_apply ⟨z, hz⟩)).symm.trans
      (coe_upperHalfHomeomorph_symm_apply φ w p.1 p.2)
  by_cases hs : (p.2 : ℝ) = 1
  · have hs1 : p.2 = ⟨1, zero_lt_one, le_rfl⟩ := Subtype.ext hs
    exact (mrozikQuotientFun_left φ w (by rw [hz_eq, hs1, toJoin_mkUpperAC_one])).trans
      ((mrozikCylinderInsert_one φ w.homotopy w.notMem_of_pos p.1).symm.trans
        (congrArg (mrozikCylinderInsert φ w.homotopy w.notMem_of_pos) (Prod.ext rfl hs1.symm)))
  · have hj := hz_eq ▸ toJoin_mkUpperAC_of_lt φ w p.1 (lt_of_le_of_ne p.2.2.2 hs)
    rw [mrozikQuotientFun_mid_pos φ w hj p.2.2.1, mrozikCylinderInsert_of_ne_one _ _ _ _ _ hs]; rfl

private lemma mrozikQuotientFun_rightProj_of_coord_lt_one (φ : C(↥(Xᶜ), ↥(Yᶜ)))
    (w : AdditiveNegligibleWitness X) {z : ApproachingCylinder φ w} (hz : z.toJoin.coord < 1)
    (n₀ : N) :
    ((mrozikQuotientFun φ w z : MrozikAmbientCylinder φ w.homotopy w.notMem_of_pos) :
        MetrizableJoin M N).rightProj n₀ = z.toJoin.rightProj n₀ := by
  have hmem := z.toJoin_mem
  cases hz_eq : z.toJoin with
  | left _ => rw [hz_eq, MetrizableJoin.coord_left] at hz; linarith
  | right n => rw [mrozikQuotientFun_right φ w hz_eq, coe_mrozikRight]
  | mid m r n =>
      by_cases hr : 0 < r.1
      · rw [mrozikQuotientFun_mid_pos φ w hz_eq hr, coe_mrozikMid, MetrizableJoin.rightProj_mid,
          MetrizableJoin.rightProj_mid]
        rcases (mem_approachingCylinderSet_iff φ w).mp (hz_eq ▸ hmem) with
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, s', h⟩ | ⟨_, s', _, _, h⟩
        · exact False.elim (MetrizableJoin.left_ne_mid _ _ _ _ h.symm)
        · exact False.elim (MetrizableJoin.right_ne_mid _ _ _ _ h.symm)
        · obtain ⟨rfl, hs', rfl⟩ := MetrizableJoin.mid_inj.mp h
          exact congrArg (fun x : ↥(Xᶜ) ↦ (φ x).1) (Subtype.ext <| congrArg
            (fun t ↦ w.homotopy (m, t)) (Subtype.ext <|
              (congrArg Subtype.val hs').trans (coe_iooPosToIoo _ _ s')))
        · obtain ⟨_, hs', _⟩ := MetrizableJoin.mid_inj.mp h
          linarith [show r.1 ≤ 0 from (congrArg Subtype.val hs').symm ▸ s'.2.2]
      · rw [mrozikQuotientFun_mid_nonpos φ w hz_eq hr, coe_mrozikRight,
          MetrizableJoin.rightProj_right, MetrizableJoin.rightProj_mid]

private lemma continuous_mrozikQuotientFun [MetrizableSpace M] [MetrizableSpace N]
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) :
    Continuous (mrozikQuotientFun φ w) := by
  refine SeqContinuous.continuous fun u z hu ↦ ?_
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  have hu_join : Tendsto (fun k ↦ (u k).toJoin) atTop (𝓝 z.toJoin) :=
    ApproachingCylinder.isEmbedding_toJoin.continuous.continuousAt.tendsto.comp hu
  have hu_coord : Tendsto (fun k ↦ (u k).toJoin.coord) atTop (𝓝 z.toJoin.coord) :=
    MetrizableJoin.continuous_coord.continuousAt.tendsto.comp hu_join
  by_cases hz_pos : 0 < z.toJoin.coord
  · have hev : ∀ᶠ k in atTop, 0 < (u k).toJoin.coord := hu_coord.eventually (Ioi_mem_nhds hz_pos)
    let uPos : ℕ → { x : ApproachingCylinder φ w // 0 < x.toJoin.coord } := fun k ↦
      if hk : 0 < (u k).toJoin.coord then ⟨u k, hk⟩ else ⟨z, hz_pos⟩
    have hcont : Tendsto (fun k ↦ (mrozikCylinderInsert φ w.homotopy w.notMem_of_pos
        (upperHalfHomeomorph φ w (uPos k)) : MetrizableJoin M N)) atTop
        (𝓝 (mrozikCylinderInsert φ w.homotopy w.notMem_of_pos
          (upperHalfHomeomorph φ w ⟨z, hz_pos⟩) : MetrizableJoin M N)) :=
      (continuous_subtype_val.comp ((continuous_mrozikCylinderInsert φ w.homotopy
        w.notMem_of_pos).comp (upperHalfHomeomorph φ w).continuous)).continuousAt.tendsto.comp
        (tendsto_subtype_rng.mpr (hu.congr' (hev.mono fun k hk ↦ by
          dsimp [uPos]; rw [dite_eq_left hk])))
    rw [← mrozikQuotientFun_eq_insert_of_coord_pos φ w hz_pos] at hcont
    exact hcont.congr' (hev.mono fun k hk ↦ by
      dsimp only [uPos]; rw [dite_eq_left hk]
      exact congrArg Subtype.val (mrozikQuotientFun_eq_insert_of_coord_pos φ w hk).symm)
  · have hz_le : z.toJoin.coord ≤ 0 := le_of_not_gt hz_pos
    have hu_lt1 : ∀ᶠ k in atTop, (u k).toJoin.coord < 1 :=
      hu_coord.eventually (Iio_mem_nhds (by linarith))
    have hcoord_lim : Tendsto (fun k ↦ (mrozikQuotientFun φ w (u k) : MetrizableJoin M N).coord)
        atTop (𝓝 (-1)) := by
      have hmax : Tendsto (fun k ↦ 2 * max (u k).toJoin.coord 0 - 1) atTop
          (𝓝 (2 * max z.toJoin.coord 0 - 1)) :=
        (tendsto_const_nhds.mul (hu_coord.max tendsto_const_nhds)).sub tendsto_const_nhds
      rw [max_eq_right hz_le] at hmax; norm_num at hmax
      exact hmax.congr fun k ↦ (mrozikQuotientFun_coord φ w (u k)).symm
    cases hz_eq : z.toJoin with
    | left m => rw [hz_eq, MetrizableJoin.coord_left] at hz_le; linarith
    | right n =>
        rw [mrozikQuotientFun_right φ w hz_eq, coe_mrozikRight,
          MetrizableJoin.tendsto_right_iff_seq]
        rw [hz_eq, MetrizableJoin.tendsto_right_iff_seq] at hu_join
        exact ⟨hcoord_lim, hu_join.2.congr' (hu_lt1.mono fun k hk ↦
          (mrozikQuotientFun_rightProj_of_coord_lt_one φ w hk n).symm)⟩
    | mid m r n =>
        rw [hz_eq, MetrizableJoin.coord_mid] at hz_le
        rw [mrozikQuotientFun_mid_nonpos φ w hz_eq (not_lt_of_ge hz_le), coe_mrozikRight,
          MetrizableJoin.tendsto_right_iff_seq]
        rw [hz_eq, MetrizableJoin.tendsto_mid_iff_seq] at hu_join
        exact ⟨hcoord_lim, hu_join.2.2.congr' (hu_lt1.mono fun k hk ↦
          (mrozikQuotientFun_rightProj_of_coord_lt_one φ w hk n).symm)⟩

end QuotientMapHelpers

/-- Quotient map `AC(φ, w) → D(φ, w.homotopy)` fixing `M ∪ C_+ ∪ C_{+,0}` and collapsing
`C_- ∪ N` onto `N` (`fSh_frac.tex:2290-2296`). -/
noncomputable def mrozikQuotientMap {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) :
    C(ApproachingCylinder φ w, MrozikAmbientCylinder φ w.homotopy w.notMem_of_pos) :=
  ⟨mrozikQuotientFun φ w, continuous_mrozikQuotientFun φ w⟩

/-- On the base `N`, `mrozikQuotientMap φ w` maps `inclCodAC φ w n` to `mrozikRight ... n`. -/
@[simp] theorem mrozikQuotientMap_inclCodAC {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [MetrizableSpace M] [MetrizableSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) (n : N) :
    mrozikQuotientMap φ w (inclCodAC φ w n) = mrozikRight φ w.homotopy w.notMem_of_pos n :=
  mrozikQuotientFun_right φ w (toJoin_inclCodAC φ w n)

/-- Preimage of Mrozik's subcylinder `C(φ, w.homotopy)` under `mrozikQuotientMap` is `FC(φ, w)`. -/
@[simp] theorem preimage_mrozikQuotientMap_mrozikSubSet {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N] {X : Set M} {Y : Set N}
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (w : AdditiveNegligibleWitness X) :
    mrozikQuotientMap φ w ⁻¹' mrozikSubSet φ w.homotopy w.notMem_of_pos = fineShapeSub φ w := by
  ext z; change mrozikQuotientFun φ w z ∈ mrozikSubSet φ w.homotopy w.notMem_of_pos ↔ _
  have hmem := z.toJoin_mem
  cases hz_eq : z.toJoin with
  | left m => rw [mrozikQuotientFun_left φ w hz_eq, mrozikLeft_mem_mrozikSubSet_iff,
      mem_fineShapeSub_of_toJoin_left φ w hz_eq]
  | right n => rw [mrozikQuotientFun_right φ w hz_eq, mrozikRight_mem_mrozikSubSet_iff,
      mem_fineShapeSub_of_toJoin_right φ w hz_eq]
  | mid m r n =>
      rw [mem_fineShapeSub_of_toJoin_mid φ w hz_eq]
      by_cases hr : 0 < r.1
      · rw [mrozikQuotientFun_mid_pos φ w hz_eq hr, mrozikMid_mem_mrozikSubSet_iff]
      · rw [mrozikQuotientFun_mid_nonpos φ w hz_eq hr, mrozikRight_mem_mrozikSubSet_iff]
        rcases (mem_approachingCylinderSet_iff φ w).mp (hz_eq ▸ hmem) with
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, s', h⟩ | ⟨m', _, n', hpair, h⟩
        · exact False.elim (MetrizableJoin.left_ne_mid _ _ _ _ h.symm)
        · exact False.elim (MetrizableJoin.right_ne_mid _ _ _ _ h.symm)
        · obtain ⟨_, hs', _⟩ := MetrizableJoin.mid_inj.mp h
          exact False.elim (hr ((congrArg Subtype.val hs').symm ▸ (mem_Ioo.mp s'.2).1))
        · obtain ⟨rfl, _, rfl⟩ := MetrizableJoin.mid_inj.mp h
          exact hpair.elim (fun ⟨hm, hn⟩ ↦ iff_of_false hn hm) (fun ⟨hx, hy⟩ ↦ iff_of_true hy hx)

private noncomputable def mrozikQuotientAux {A B : ApproachingObj.{u}} [CompactSpace A.ambient]
    (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    acObjAux φ w ⟶ mrozikApproachingObj φ w where
  toContinuousMap := restrictComplOfPreimage (mrozikQuotientMap φ.toContinuousMap w)
    (preimage_mrozikQuotientMap_mrozikSubSet φ.toContinuousMap w)
  approaching := isApproachingMap_restrictComplOfPreimage (mrozikQuotientMap φ.toContinuousMap w)
    (preimage_mrozikQuotientMap_mrozikSubSet φ.toContinuousMap w)

/-- Quotient collapse morphism `approachingCylinderObj φ w ⟶ mrozikApproachingObj φ w` in
`ApproachingCat`. -/
noncomputable def mrozikQuotientHom {A B : ApproachingObj.{u}} [CompactSpace A.ambient]
    (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    approachingCylinderObj φ w ⟶ mrozikApproachingObj φ w :=
  eqToHom (approachingCylinderObj_def φ w) ≫ mrozikQuotientAux φ w

/-- The quotient collapse sends the codomain inclusion of `AC(φ, w)` to that of `D(φ, H)`. -/
@[simp] theorem approachingCylinderInclCodHom_comp_mrozikQuotientHom {A B : ApproachingObj.{u}}
    [CompactSpace A.ambient] (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    approachingCylinderInclCodHom φ w ≫ mrozikQuotientHom φ w = mrozikInclCodHom φ w := by
  rw [show approachingCylinderInclCodHom φ w ≫ mrozikQuotientHom φ w =
      acInclCodAux φ w ≫ mrozikQuotientAux φ w from by
    dsimp only [approachingCylinderInclCodHom, mrozikQuotientHom]
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]]
  apply ApproachingHom.ext; ext n; rw [ApproachingObj.comp_apply, coe_mrozikInclCodHom]
  exact (restrictComplOfPreimage_apply_coe (mrozikQuotientMap φ.toContinuousMap w) _ _).trans
    (mrozikQuotientMap_inclCodAC φ.toContinuousMap w n.1)

/-- Isomorphism in `ApproachingHomotopyCat` ($\mathrm{hMAppr}$) between Mrozik's cylinder
`(D(φ, w.homotopy), C(φ, w.homotopy))` and `(AC(φ, w), FC(φ, w))` when `A.ambient` is compact,
with `.inv = toApproachingHomotopyCat.map (mrozikQuotientHom φ w)` (`fSh_frac.tex:2290-2296`). -/
noncomputable def mrozikCylinderIsoApproachingCylinder {A B : ApproachingObj.{u}}
    [CompactSpace A.ambient] (φ : A ⟶ B) (w : AdditiveNegligibleWitness A.sub) :
    toApproachingHomotopyCat.obj (mrozikApproachingObj φ w) ≅
      toApproachingHomotopyCat.obj (approachingCylinderObj φ w) where
  hom := toApproachingHomotopyCat.map
    (mrozikRetractionHom φ w ≫ approachingCylinderInclCodHom φ w)
  inv := toApproachingHomotopyCat.map (mrozikQuotientHom φ w)
  hom_inv_id := by
    rw [← toApproachingHomotopyCat.map_comp, Category.assoc,
      approachingCylinderInclCodHom_comp_mrozikQuotientHom, toApproachingHomotopyCat.map_comp]
    exact (mrozikApproachingObj_iso_base φ w).hom_inv_id
  inv_hom_id := by
    let e := mrozikApproachingObj_iso_base φ w ≪≫ (approachingCylinderObj_iso_base φ w).symm
    have he_hom : e.hom = toApproachingHomotopyCat.map
        (mrozikRetractionHom φ w ≫ approachingCylinderInclCodHom φ w) := by
      dsimp only [e, Iso.trans_hom, Iso.symm_hom, approachingCylinderObj_iso_base]
      rw [mrozikApproachingObj_iso_base_hom, ← toApproachingHomotopyCat.map_comp]
    have h1 : e.hom ≫ toApproachingHomotopyCat.map (mrozikQuotientHom φ w) = 𝟙 _ := by
      rw [he_hom, ← toApproachingHomotopyCat.map_comp, Category.assoc,
        approachingCylinderInclCodHom_comp_mrozikQuotientHom, toApproachingHomotopyCat.map_comp,
        ← mrozikApproachingObj_iso_base_hom, ← mrozikApproachingObj_iso_base_inv]
      exact (mrozikApproachingObj_iso_base φ w).hom_inv_id
    rw [show toApproachingHomotopyCat.map (mrozikQuotientHom φ w) = e.inv from by
        rw [← Category.id_comp (toApproachingHomotopyCat.map (mrozikQuotientHom φ w)),
          ← e.inv_hom_id, Category.assoc, h1, Category.comp_id], ← he_hom]
    exact e.inv_hom_id

/-- **Appendix compact-case equivalence (`fSh_frac.tex:2290-2296`)**: when `M` is compact and
`M`, `N` are metrizable (compactness of `N` is not required), Mrozik's cylinder `(D(φ, H), C(φ, H))`
and the approaching cylinder `(AC(φ, H), FC(φ, H))` are isomorphic objects in
`ApproachingHomotopyCat` ($\mathrm{hMAppr}$). -/
theorem mrozik_approaching_equiv_compact {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [CompactSpace M] [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} {Y : Set N} (hY : IsDeformationNegligible Y) (w : AdditiveNegligibleWitness X)
    (φ : C(↥(Xᶜ), ↥(Yᶜ))) (hφ : IsApproachingMap X Y φ) :
    let A : ApproachingObj.{u} := ⟨M, X, w.isDeformationNegligible⟩
    let B : ApproachingObj.{u} := ⟨N, Y, hY⟩
    let φHom : A ⟶ B := ⟨φ, hφ⟩
    Nonempty (toApproachingHomotopyCat.obj (mrozikApproachingObj φHom w) ≅
      toApproachingHomotopyCat.obj (approachingCylinderObj φHom w)) :=
  ⟨mrozikCylinderIsoApproachingCylinder (A := ⟨M, X, w.isDeformationNegligible⟩)
    (B := ⟨N, Y, hY⟩) ⟨φ, hφ⟩ w⟩

/-- Concrete non-vacuity witness on compact `unitInterval` with `{0} ⊆ [0, 1]`. -/
theorem witness_mrozik_compact_unitInterval :
    ∃ (w : AdditiveNegligibleWitness ({(0 : unitInterval)} : Set unitInterval))
      (φ : (⟨unitInterval, {(0 : unitInterval)}, w.isDeformationNegligible⟩ :
          ApproachingObj.{0}) ⟶
        ⟨unitInterval, {(0 : unitInterval)}, w.isDeformationNegligible⟩),
      Nontrivial (mrozikApproachingObj φ w).compl ∧
      Nonempty (toApproachingHomotopyCat.obj (mrozikApproachingObj φ w) ≅
        toApproachingHomotopyCat.obj (approachingCylinderObj φ w)) := by
  let w := AdditiveNegligibleWitness.ofIsAdditiveDeformationNegligible
    isAdditiveDeformationNegligible_singleton_zero_unitInterval
  let A : ApproachingObj.{0} := ⟨unitInterval, {(0 : unitInterval)}, w.isDeformationNegligible⟩
  refine ⟨w, 𝟙 A, ⟨⟨mrozikInclCodHom (𝟙 A) w ⟨1, fun h ↦ one_ne_zero (mem_singleton_iff.mp h)⟩,
    mrozikInclCodHom (𝟙 A) w ⟨⟨1 / 2, by norm_num, by norm_num⟩, fun h ↦ by
      have h0 := congrArg Subtype.val (mem_singleton_iff.mp h); norm_num at h0⟩,
    fun h ↦ ?_⟩⟩, ⟨mrozikCylinderIsoApproachingCylinder (𝟙 A) w⟩⟩
  have h1 := congrArg (fun z ↦ (z.1.1 : MetrizableJoin unitInterval unitInterval)) h
  simp only [coe_mrozikInclCodHom, coe_mrozikRight, MetrizableJoin.right_inj] at h1
  have h01 := congrArg Subtype.val h1; norm_num at h01

end QuotientAndCompactIso

end Papers.arxiv_2311_11624
