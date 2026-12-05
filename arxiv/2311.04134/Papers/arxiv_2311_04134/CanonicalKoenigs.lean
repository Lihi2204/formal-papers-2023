module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04134.CanonicalNormalization

import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Canonical Koenigs Data and Continuous Absorption (`arXiv:2311.04134`)

This module formalizes Definition `\label{DF_canonical}` and Remark
`\label{RM_absorption-continuous}` from `main.tex` (§2.4,
lines 483–494):

1. **Canonical model, Koenigs function, and Koenigs domain (`DF_canonical`)**:
   - `canonicalStripBounds`, `canonicalHalfPlaneSign`, `canonicalModelInterval`,
     `canonicalModelSet`, `canonicalModelOpen`, `koenigsFun`, `koenigsDom`, together with
     `isHolomorphicModel_koenigs_of_isNonElliptic` and identification lemmas equating any
     normalized model to `koenigsFun`.
2. **Continuous absorption (`RM_absorption-continuous`)**:
   - Compact absorption, continuous ray absorption `w + [N, ∞) ⊆ Ω`, and generalized absorption
     `⋃_{n ∈ ℕ} (Ω - n b) = S` for any `b > 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.04134`), Section 2.4
(`\label{DF_canonical}`, lines 483–494).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Function Metric Set Topology
open scoped ContDiff Manifold

/-! ### Canonical Model, Koenigs Function, and Koenigs Domain (`DF_canonical`) -/

section CanonicalData

/-- Normalized strip endpoints `(a, b)` with `a < 0 < b` for a hyperbolic `φ` (and `(0, 1)`
otherwise). -/
def canonicalStripBounds (φ : UnivalentSelfMap unitDisc) : ℝ × ℝ := by
  classical
  exact if hhyp : HolSelfMap.IsHyperbolic φ.toHolMap then
    Classical.choose (exists_normalized_model_horizStrip_of_isHyperbolic hhyp)
  else (0, 1)

/-- Sign selector for the canonical half-plane model of a parabolic self-map of positive
hyperbolic step (`true` for `ℍ`, `false` for `-ℍ`). -/
def canonicalHalfPlaneSign (φ : UnivalentSelfMap unitDisc) : Bool := by
  classical
  exact decide (∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
    IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
      (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
    (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0)

lemma canonicalHalfPlaneSign_eq_true_iff (φ : UnivalentSelfMap unitDisc) :
    canonicalHalfPlaneSign φ = true ↔
      ∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
        IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
          (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
        (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0 := by
  classical
  dsimp only [canonicalHalfPlaneSign]
  exact decide_eq_true_iff

lemma canonicalHalfPlaneSign_eq_false_iff (φ : UnivalentSelfMap unitDisc) :
    canonicalHalfPlaneSign φ = false ↔
      ¬ ∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
        IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
          (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
        (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0 := by
  classical
  dsimp only [canonicalHalfPlaneSign]
  exact decide_eq_false_iff_not

/-- The canonical interval `I ⊆ ℝ` determining the horizontal strip `S_I` of a non-elliptic
`φ` (and `univ` in the elliptic non-automorphism / identity fallback cases). -/
def canonicalModelInterval (φ : UnivalentSelfMap unitDisc) : Set ℝ := by
  classical
  exact if HolSelfMap.IsHyperbolic φ.toHolMap then
    Ioo (canonicalStripBounds φ).1 (canonicalStripBounds φ).2
  else if HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap then
    if canonicalHalfPlaneSign φ then Ioi 0 else Iio 0
  else univ

lemma isOpen_canonicalModelInterval (φ : UnivalentSelfMap unitDisc) :
    IsOpen (canonicalModelInterval φ) := by
  classical
  dsimp only [canonicalModelInterval]
  split_ifs <;> simp [isOpen_Ioo, isOpen_Ioi, isOpen_Iio, isOpen_univ]

/-- The canonical base domain `S ⊆ ℂ` of `φ` (`𝔻` for elliptic automorphisms, `ℂ` for elliptic
non-automorphisms and parabolic 0HS maps, `S_{(a, b)}` for hyperbolic maps, `±ℍ` for parabolic
PHS maps). -/
def canonicalModelSet (φ : UnivalentSelfMap unitDisc) : Set ℂ := by
  classical
  exact if HolSelfMap.IsEllipticAut φ.toHolMap then unitDisc
  else if HolSelfMap.IsElliptic φ.toHolMap then univ
  else horizStrip (canonicalModelInterval φ)

/-- Open base manifold `Opens ℂ` for the canonical model of a non-elliptic self-map `φ`. -/
def canonicalModelOpen (φ : UnivalentSelfMap unitDisc) : TopologicalSpace.Opens ℂ :=
  horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ)

private lemma isParabolic_zeroStep_of_not_branches {φ : UnivalentSelfMap unitDisc}
    (hell : ¬ HolSelfMap.IsElliptic φ.toHolMap)
    (hhyp : ¬ HolSelfMap.IsHyperbolic φ.toHolMap)
    (hphs : ¬ (HolSelfMap.IsParabolic φ.toHolMap ∧
      HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap)) :
    HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap := by
  have hne : HolSelfMap.IsNonElliptic φ.toHolMap := hell
  rcases hne.hyperbolic_or_parabolic.1 with hH | hP
  · exact absurd hH hhyp
  · rcases hne.positiveHyperbolicStep_or_zeroHyperbolicStep.1 with hPos | hZero
    · exact absurd ⟨hP, hPos⟩ hphs
    · exact ⟨hP, hZero⟩

/-- The canonical **Koenigs function** `h : 𝔻 → ℂ` of `φ ∈ U(𝔻) \ {id_𝔻}` (Definition
`\label{DF_canonical}`). -/
def koenigsFun (φ : UnivalentSelfMap unitDisc) : unitDisc → ℂ := by
  classical
  exact if h1 : φ = 1 then fun z ↦ (z : ℂ)
  else if haut : HolSelfMap.IsEllipticAut φ.toHolMap then
    fun z ↦ (Classical.choose (existsUnique_normalized_model_unitDisc_of_isEllipticAut haut h1) z :
      ℂ)
  else if hell : HolSelfMap.IsElliptic φ.toHolMap then
    Classical.choose (existsUnique_normalized_model_complex_of_isElliptic_not_aut hell haut)
  else if hhyp : HolSelfMap.IsHyperbolic φ.toHolMap then
    fun z ↦ (Classical.choose
      (Classical.choose_spec (exists_normalized_model_horizStrip_of_isHyperbolic hhyp)) z : ℂ)
  else if hphs : HolSelfMap.IsParabolic φ.toHolMap ∧
      HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap then
    if hpos : ∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
        IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
          (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
        (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0 then
      fun z ↦ (Classical.choose hpos z : ℂ)
    else
      fun z ↦ (Classical.choose
        ((exists_normalized_model_halfPlane_of_isParabolic_posStep hphs.1 hphs.2).resolve_left
          hpos) z : ℂ)
  else
    have hpar_zs := isParabolic_zeroStep_of_not_branches hell hhyp hphs
    Classical.choose
      (existsUnique_normalized_model_complex_of_isParabolic_zeroStep hpar_zs.1 hpar_zs.2)

/-- The canonical **Koenigs domain** `Ω := h(𝔻) ⊆ ℂ` of `φ` (Definition `\label{DF_canonical}`). -/
@[expose] def koenigsDom (φ : UnivalentSelfMap unitDisc) : Set ℂ :=
  Set.range (koenigsFun φ)

lemma koenigsDom_def (φ : UnivalentSelfMap unitDisc) :
    koenigsDom φ = Set.range (koenigsFun φ) := rfl

private lemma canonicalStripBounds_eq_choose {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) :
    canonicalStripBounds φ =
      Classical.choose (exists_normalized_model_horizStrip_of_isHyperbolic hφ) := by
  classical
  dsimp only [canonicalStripBounds]
  split_ifs
  rfl

lemma canonicalModelInterval_eq_Ioo_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) :
    canonicalModelInterval φ = Ioo (canonicalStripBounds φ).1 (canonicalStripBounds φ).2 := by
  classical
  dsimp only [canonicalModelInterval]
  split_ifs
  rfl

lemma canonicalModelInterval_eq_Ioi_of_upper {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hphs : HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap)
    (hpos : ∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
      IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
        (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
      (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0) :
    canonicalModelInterval φ = Ioi 0 := by
  classical
  have hhyp : ¬ HolSelfMap.IsHyperbolic φ.toHolMap := fun h ↦
    hpar.1.hyperbolic_or_parabolic.2 ⟨h, hpar⟩
  have htrue : canonicalHalfPlaneSign φ = true :=
    (canonicalHalfPlaneSign_eq_true_iff φ).mpr hpos
  have hpair : HolSelfMap.IsParabolic φ.toHolMap ∧
      HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap := ⟨hpar, hphs⟩
  dsimp only [canonicalModelInterval]
  split_ifs
  rfl

lemma canonicalModelInterval_eq_Iio_of_lower {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hphs : HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap)
    (hneg : ¬ ∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
      IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
        (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
      (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0) :
    canonicalModelInterval φ = Iio 0 := by
  classical
  have hhyp : ¬ HolSelfMap.IsHyperbolic φ.toHolMap := fun h ↦
    hpar.1.hyperbolic_or_parabolic.2 ⟨h, hpar⟩
  have hfalse : canonicalHalfPlaneSign φ = false :=
    (canonicalHalfPlaneSign_eq_false_iff φ).mpr hneg
  have hpair : HolSelfMap.IsParabolic φ.toHolMap ∧
      HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap := ⟨hpar, hphs⟩
  dsimp only [canonicalModelInterval]
  split_ifs with h3
  · exact absurd (hfalse.symm.trans h3) Bool.false_ne_true
  · rfl

lemma canonicalModelInterval_eq_univ_of_isParabolic_zeroStep {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hzs : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    canonicalModelInterval φ = univ := by
  classical
  have hhyp : ¬ HolSelfMap.IsHyperbolic φ.toHolMap := fun h ↦
    hpar.1.hyperbolic_or_parabolic.2 ⟨h, hpar⟩
  have hphs : ¬ (HolSelfMap.IsParabolic φ.toHolMap ∧
      HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap) := fun ⟨_, h⟩ ↦
    (hpar.1.positiveHyperbolicStep_or_zeroHyperbolicStep).2 ⟨h, hzs⟩
  dsimp only [canonicalModelInterval]
  split_ifs
  rfl

lemma canonicalStripBounds_spec_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) :
    (canonicalStripBounds φ).1 < 0 ∧ 0 < (canonicalStripBounds φ).2 ∧
    (canonicalStripBounds φ).2 - (canonicalStripBounds φ).1 =
      Real.pi / |Real.log (HolSelfMap.multiplier φ.toHolMap).re| := by
  rw [canonicalStripBounds_eq_choose hφ]
  have hspec := Classical.choose_spec
    (Classical.choose_spec (exists_normalized_model_horizStrip_of_isHyperbolic hφ))
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩

private lemma koenigsFun_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hhyp : HolSelfMap.IsHyperbolic φ.toHolMap) (z : unitDisc) :
    koenigsFun φ z = (Classical.choose
      (Classical.choose_spec (exists_normalized_model_horizStrip_of_isHyperbolic hhyp)) z : ℂ) := by
  classical
  have hne : φ ≠ 1 := fun h1 ↦ by subst h1; exact hhyp.1.ne_one rfl
  have haut : ¬ HolSelfMap.IsEllipticAut φ.toHolMap := fun h ↦ hhyp.1 (Or.inl h)
  have hell : ¬ HolSelfMap.IsElliptic φ.toHolMap := hhyp.1
  dsimp only [koenigsFun]
  split_ifs <;> first | rfl | contradiction

private lemma parabolic_branch_facts {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap) :
    φ ≠ 1 ∧ ¬ HolSelfMap.IsEllipticAut φ.toHolMap ∧ ¬ HolSelfMap.IsElliptic φ.toHolMap ∧
      ¬ HolSelfMap.IsHyperbolic φ.toHolMap :=
  ⟨fun h1 ↦ by subst h1; exact hpar.1.ne_one rfl, fun h ↦ hpar.1 (Or.inl h), hpar.1,
    fun h ↦ hpar.1.hyperbolic_or_parabolic.2 ⟨h, hpar⟩⟩

private lemma koenigsFun_of_isParabolic_posStep_upper {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hphs : HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap)
    (hpos : ∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
      IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
        (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
      (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0)
    (z : unitDisc) :
    koenigsFun φ z = (Classical.choose hpos z : ℂ) := by
  classical
  obtain ⟨hne, haut, hell, hhyp⟩ := parabolic_branch_facts hpar
  have hpair : HolSelfMap.IsParabolic φ.toHolMap ∧
      HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap := ⟨hpar, hphs⟩
  dsimp only [koenigsFun]
  split_ifs <;> first | rfl | contradiction

private lemma koenigsFun_of_isParabolic_posStep_lower {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hphs : HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap)
    (hneg : ¬ ∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
      IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
        (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
      (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0)
    (z : unitDisc) :
    koenigsFun φ z = (Classical.choose
      ((exists_normalized_model_halfPlane_of_isParabolic_posStep hpar hphs).resolve_left
        hneg) z : ℂ) := by
  classical
  obtain ⟨hne, haut, hell, hhyp⟩ := parabolic_branch_facts hpar
  have hpair : HolSelfMap.IsParabolic φ.toHolMap ∧
      HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap := ⟨hpar, hphs⟩
  dsimp only [koenigsFun]
  split_ifs <;> first | rfl | contradiction

private lemma koenigsFun_of_isParabolic_zeroStep {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hzs : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) (z : unitDisc) :
    koenigsFun φ z = Classical.choose
      (existsUnique_normalized_model_complex_of_isParabolic_zeroStep hpar hzs) z := by
  classical
  obtain ⟨hne, haut, hell, hhyp⟩ := parabolic_branch_facts hpar
  have hphs : ¬ (HolSelfMap.IsParabolic φ.toHolMap ∧
      HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap) := fun ⟨_, h⟩ ↦
    (hpar.1.positiveHyperbolicStep_or_zeroHyperbolicStep).2 ⟨h, hzs⟩
  dsimp only [koenigsFun]
  split_ifs <;> first | rfl | contradiction

lemma koenigsFun_mdifferentiable (φ : UnivalentSelfMap unitDisc) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (koenigsFun φ) := by
  classical
  dsimp only [koenigsFun]
  split_ifs with h1 haut hell hhyp hphs hpos
  · exact mdifferentiable_coe_unitDisc mdifferentiable_id
  · have hspec := (Classical.choose_spec
      (existsUnique_normalized_model_unitDisc_of_isEllipticAut haut h1)).1
    exact mdifferentiable_coe_unitDisc hspec.1.mdifferentiable_h
  · have hspec := (Classical.choose_spec
      (existsUnique_normalized_model_complex_of_isElliptic_not_aut hell haut)).1
    exact hspec.1.mdifferentiable_h
  · have hspec := (Classical.choose_spec (Classical.choose_spec
      (exists_normalized_model_horizStrip_of_isHyperbolic hhyp))).2.2.2.1
    exact (mdifferentiable_subtype_val_opens _).comp hspec.mdifferentiable_h
  · have hspec := (Classical.choose_spec hpos).1
    exact (mdifferentiable_subtype_val_opens _).comp hspec.mdifferentiable_h
  · have hspec := (Classical.choose_spec
      ((exists_normalized_model_halfPlane_of_isParabolic_posStep hphs.1 hphs.2).resolve_left
        hpos)).1
    exact (mdifferentiable_subtype_val_opens _).comp hspec.mdifferentiable_h
  · have hzs := isParabolic_zeroStep_of_not_branches hell hhyp hphs
    have hspec := (Classical.choose_spec
      (existsUnique_normalized_model_complex_of_isParabolic_zeroStep hzs.1 hzs.2)).1.1
    exact hspec.mdifferentiable_h

lemma differentiableOn_discToComplexFun_koenigsFun (φ : UnivalentSelfMap unitDisc) :
    DifferentiableOn ℂ (discToComplexFun (koenigsFun φ)) unitDisc :=
  differentiableOn_discToComplexFun_of_mdifferentiable (koenigsFun_mdifferentiable φ)

lemma koenigsFun_injective (φ : UnivalentSelfMap unitDisc) :
    Function.Injective (koenigsFun φ) := by
  classical
  dsimp only [koenigsFun]
  split_ifs with h1 haut hell hhyp hphs hpos
  · exact Subtype.val_injective
  · have hspec := (Classical.choose_spec
      (existsUnique_normalized_model_unitDisc_of_isEllipticAut haut h1)).1
    exact Subtype.val_injective.comp hspec.1.injective_h
  · have hspec := (Classical.choose_spec
      (existsUnique_normalized_model_complex_of_isElliptic_not_aut hell haut)).1
    exact hspec.1.injective_h
  · have hspec := (Classical.choose_spec (Classical.choose_spec
      (exists_normalized_model_horizStrip_of_isHyperbolic hhyp))).2.2.2.1
    exact Subtype.val_injective.comp hspec.injective_h
  · have hspec := (Classical.choose_spec hpos).1
    exact Subtype.val_injective.comp hspec.injective_h
  · have hspec := (Classical.choose_spec
      ((exists_normalized_model_halfPlane_of_isParabolic_posStep hphs.1 hphs.2).resolve_left
        hpos)).1
    exact Subtype.val_injective.comp hspec.injective_h
  · have hzs := isParabolic_zeroStep_of_not_branches hell hhyp hphs
    have hspec := (Classical.choose_spec
      (existsUnique_normalized_model_complex_of_isParabolic_zeroStep hzs.1 hzs.2)).1.1
    exact hspec.injective_h

lemma injOn_discToComplexFun_koenigsFun (φ : UnivalentSelfMap unitDisc) :
    InjOn (discToComplexFun (koenigsFun φ)) unitDisc := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
  rw [discToComplexFun_apply_of_mem _ hz₁, discToComplexFun_apply_of_mem _ hz₂] at hEq
  exact congrArg Subtype.val (koenigsFun_injective φ hEq)

lemma koenigsDom_nonempty (φ : UnivalentSelfMap unitDisc) : (koenigsDom φ).Nonempty :=
  ⟨koenigsFun φ ⟨0, zero_mem_unitDisc⟩, ⟨0, zero_mem_unitDisc⟩, rfl⟩

private lemma koenigsDom_eq_image (φ : UnivalentSelfMap unitDisc) :
    koenigsDom φ = discToComplexFun (koenigsFun φ) '' unitDisc := by
  ext w
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, z.2, hz ▸ discToComplexFun_apply (koenigsFun φ) z⟩,
    fun ⟨z, hz, hw⟩ ↦ ⟨⟨z, hz⟩, (discToComplexFun_apply_of_mem (koenigsFun φ) hz).symm.trans hw⟩⟩

lemma isOpen_koenigsDom (φ : UnivalentSelfMap unitDisc) : IsOpen (koenigsDom φ) := by
  rw [koenigsDom_eq_image]
  exact TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_unitDisc
    (differentiableOn_discToComplexFun_koenigsFun φ) (injOn_discToComplexFun_koenigsFun φ)

lemma isSimplyConnected_koenigsDom (φ : UnivalentSelfMap unitDisc) :
    IsSimplyConnected (koenigsDom φ) := by
  rw [koenigsDom_eq_image]
  exact TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_unitDisc
    isSimplyConnected_unitDisc (differentiableOn_discToComplexFun_koenigsFun φ)
    (injOn_discToComplexFun_koenigsFun φ)

lemma koenigsFun_intertwine_of_isNonElliptic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (z : unitDisc) :
    koenigsFun φ (φ z) = koenigsFun φ z + 1 := by
  classical
  by_cases hhyp : HolSelfMap.IsHyperbolic φ.toHolMap
  · rw [koenigsFun_of_isHyperbolic hhyp, koenigsFun_of_isHyperbolic hhyp]
    have hspec := (Classical.choose_spec (Classical.choose_spec
      (exists_normalized_model_horizStrip_of_isHyperbolic hhyp))).2.2.2.1
    simpa [horizStripShift_apply] using
      congrArg (fun x : horizStripOpen _ isOpen_Ioo ↦ (x : ℂ)) (hspec.intertwine z)
  · rcases hφ.hyperbolic_or_parabolic.1 with hH | hP
    · exact absurd hH hhyp
    · rcases hφ.positiveHyperbolicStep_or_zeroHyperbolicStep.1 with hPos | hZero
      · by_cases hpos : ∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
            IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
              (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
            (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0
        · rw [koenigsFun_of_isParabolic_posStep_upper hP hPos hpos,
            koenigsFun_of_isParabolic_posStep_upper hP hPos hpos]
          simpa [horizStripShift_apply] using
            congrArg (fun x : horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi ↦ (x : ℂ))
              ((Classical.choose_spec hpos).1.intertwine z)
        · rw [koenigsFun_of_isParabolic_posStep_lower hP hPos hpos,
            koenigsFun_of_isParabolic_posStep_lower hP hPos hpos]
          have hspec := (Classical.choose_spec
            ((exists_normalized_model_halfPlane_of_isParabolic_posStep hP hPos).resolve_left
              hpos)).1
          simpa [horizStripShift_apply] using
            congrArg (fun x : horizStripOpen (Iio (0 : ℝ)) isOpen_Iio ↦ (x : ℂ))
              (hspec.intertwine z)
      · rw [koenigsFun_of_isParabolic_zeroStep hP hZero,
          koenigsFun_of_isParabolic_zeroStep hP hZero]
        have hspec := (Classical.choose_spec
          (existsUnique_normalized_model_complex_of_isParabolic_zeroStep hP hZero)).1.1
        simpa [complexShiftBiholomorph_apply] using hspec.intertwine z

lemma koenigsFun_mem_canonicalModelInterval_of_isNonElliptic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (z : unitDisc) :
    (koenigsFun φ z).im ∈ canonicalModelInterval φ := by
  classical
  by_cases hhyp : HolSelfMap.IsHyperbolic φ.toHolMap
  · rw [canonicalModelInterval_eq_Ioo_of_isHyperbolic hhyp, canonicalStripBounds_eq_choose hhyp,
      koenigsFun_of_isHyperbolic hhyp]
    exact (Classical.choose
      (Classical.choose_spec (exists_normalized_model_horizStrip_of_isHyperbolic hhyp)) z).2
  · rcases hφ.hyperbolic_or_parabolic.1 with hH | hP
    · exact absurd hH hhyp
    · rcases hφ.positiveHyperbolicStep_or_zeroHyperbolicStep.1 with hPos | hZero
      · by_cases hpos : ∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
            IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
              (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
            (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0
        · rw [canonicalModelInterval_eq_Ioi_of_upper hP hPos hpos,
            koenigsFun_of_isParabolic_posStep_upper hP hPos hpos]
          exact (Classical.choose hpos z).2
        · rw [canonicalModelInterval_eq_Iio_of_lower hP hPos hpos,
            koenigsFun_of_isParabolic_posStep_lower hP hPos hpos]
          exact (Classical.choose
            ((exists_normalized_model_halfPlane_of_isParabolic_posStep hP hPos).resolve_left
              hpos) z).2
      · rw [canonicalModelInterval_eq_univ_of_isParabolic_zeroStep hP hZero]
        exact mem_univ _

private lemma isHolomorphicModel_koenigs_of_eq_horizStrip {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap)
    {I : Set ℝ} {hI : IsOpen I} {h₀ : unitDisc → horizStripOpen I hI}
    (hM₀ : IsHolomorphicModel φ (horizStripOpen I hI) h₀ (horizStripShift I hI 1))
    (hI_eq : canonicalModelInterval φ = I)
    (hh_eq : ∀ z : unitDisc, koenigsFun φ z = (h₀ z : ℂ)) :
    IsHolomorphicModel φ (horizStripOpen (canonicalModelInterval φ)
      (isOpen_canonicalModelInterval φ))
      (fun z ↦ ⟨koenigsFun φ z, koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ z⟩)
      (horizStripShift (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ) 1) := by
  let e : horizStripOpen I hI ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ) :=
    opensBiholomorph (f := id) (g := id) differentiableOn_id differentiableOn_id
      (fun w hw ↦ by change w.im ∈ canonicalModelInterval φ; rwa [hI_eq])
      (fun w hw ↦ by change w.im ∈ I; rwa [← hI_eq])
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hα : (e.symm.trans (horizStripShift I hI 1)).trans e =
      horizStripShift (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ) 1 := by
    ext w; rfl
  have hcomp : (e ∘ h₀) = fun z ↦
      (⟨koenigsFun φ z, koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ z⟩ :
        horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ)) := by
    funext z
    apply Subtype.ext
    exact (hh_eq z).symm
  exact hcomp ▸ hα ▸ hM₀.transfer e

lemma isHolomorphicModel_koenigs_of_isNonElliptic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) :
    IsHolomorphicModel φ (horizStripOpen (canonicalModelInterval φ)
      (isOpen_canonicalModelInterval φ))
      (fun z ↦ ⟨koenigsFun φ z, koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ z⟩)
      (horizStripShift (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ) 1) := by
  classical
  by_cases hhyp : HolSelfMap.IsHyperbolic φ.toHolMap
  · have hspec := (Classical.choose_spec (Classical.choose_spec
      (exists_normalized_model_horizStrip_of_isHyperbolic hhyp))).2.2.2.1
    have hI_eq : canonicalModelInterval φ =
        Ioo (Classical.choose (exists_normalized_model_horizStrip_of_isHyperbolic hhyp)).1
            (Classical.choose (exists_normalized_model_horizStrip_of_isHyperbolic hhyp)).2 := by
      rw [canonicalModelInterval_eq_Ioo_of_isHyperbolic hhyp, canonicalStripBounds_eq_choose hhyp]
    exact isHolomorphicModel_koenigs_of_eq_horizStrip hφ hspec hI_eq
      (koenigsFun_of_isHyperbolic hhyp)
  · rcases hφ.hyperbolic_or_parabolic.1 with hH | hP
    · exact absurd hH hhyp
    · rcases hφ.positiveHyperbolicStep_or_zeroHyperbolicStep.1 with hPos | hZero
      · by_cases hpos : ∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
            IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
              (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
            (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0
        · exact isHolomorphicModel_koenigs_of_eq_horizStrip hφ (Classical.choose_spec hpos).1
            (canonicalModelInterval_eq_Ioi_of_upper hP hPos hpos)
            (koenigsFun_of_isParabolic_posStep_upper hP hPos hpos)
        · have hspec := (Classical.choose_spec
            ((exists_normalized_model_halfPlane_of_isParabolic_posStep hP hPos).resolve_left
              hpos)).1
          exact isHolomorphicModel_koenigs_of_eq_horizStrip hφ hspec
            (canonicalModelInterval_eq_Iio_of_lower hP hPos hpos)
            (koenigsFun_of_isParabolic_posStep_lower hP hPos hpos)
      · let h₀ := Classical.choose
          (existsUnique_normalized_model_complex_of_isParabolic_zeroStep hP hZero)
        have hspec := (Classical.choose_spec
          (existsUnique_normalized_model_complex_of_isParabolic_zeroStep hP hZero)).1.1
        let e : ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ horizStripOpen (univ : Set ℝ) isOpen_univ :=
          { toFun := fun w ↦ ⟨w, mem_univ _⟩
            invFun := Subtype.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ Subtype.ext rfl
            contMDiff_toFun :=
              (contMDiff_subtypeVal_opens_comp_iff _ _ ω).mp contMDiff_id
            contMDiff_invFun :=
              (contMDiff_subtype_val (n := ω) (U := horizStripOpen univ isOpen_univ)) }
        have hα : (e.symm.trans (complexShiftBiholomorph 1)).trans e =
            horizStripShift univ isOpen_univ 1 := by
          ext w
          simp only [Diffeomorph.coe_trans, Function.comp_apply, complexShiftBiholomorph_apply,
            horizStripShift_apply, Complex.ofReal_one]
          rfl
        have hM_strip : IsHolomorphicModel φ (horizStripOpen univ isOpen_univ)
            (e ∘ h₀) (horizStripShift univ isOpen_univ 1) := hα ▸ hspec.transfer e
        exact isHolomorphicModel_koenigs_of_eq_horizStrip hφ hM_strip
          (canonicalModelInterval_eq_univ_of_isParabolic_zeroStep hP hZero)
          (koenigsFun_of_isParabolic_zeroStep hP hZero)

lemma koenigsFun_zero_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) :
    koenigsFun φ ⟨0, zero_mem_unitDisc⟩ = 0 := by
  rw [koenigsFun_of_isHyperbolic hφ]
  exact (Classical.choose_spec (Classical.choose_spec
    (exists_normalized_model_horizStrip_of_isHyperbolic hφ))).2.2.2.2

lemma koenigsFun_zero_of_isParabolic_zeroStep {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hzs : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap) :
    koenigsFun φ ⟨0, zero_mem_unitDisc⟩ = 0 := by
  rw [koenigsFun_of_isParabolic_zeroStep hpar hzs]
  exact (Classical.choose_spec
    (existsUnique_normalized_model_complex_of_isParabolic_zeroStep hpar hzs)).1.2

lemma koenigsFun_zero_re_of_isParabolic_posStep {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hphs : HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap) :
    (koenigsFun φ ⟨0, zero_mem_unitDisc⟩).re = 0 := by
  classical
  by_cases hpos : ∃ h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
      IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
        (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
      (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0
  · rw [koenigsFun_of_isParabolic_posStep_upper hpar hphs hpos]
    exact (Classical.choose_spec hpos).2
  · rw [koenigsFun_of_isParabolic_posStep_lower hpar hphs hpos]
    exact (Classical.choose_spec
      ((exists_normalized_model_halfPlane_of_isParabolic_posStep hpar hphs).resolve_left hpos)).2

lemma koenigsDom_subset_horizStrip {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) :
    koenigsDom φ ⊆ horizStrip (canonicalModelInterval φ) := by
  rintro _ ⟨z, rfl⟩
  exact koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ z

lemma koenigsFun_eq_of_normalized_model_horizStrip {φ : UnivalentSelfMap unitDisc}
    {a b : ℝ} (hab : a < b) {h : unitDisc → horizStripOpen (Ioo a b) isOpen_Ioo}
    (hM : IsHolomorphicModel φ (horizStripOpen (Ioo a b) isOpen_Ioo) h
      (horizStripShift (Ioo a b) isOpen_Ioo 1))
    (h0 : (h ⟨0, zero_mem_unitDisc⟩ : ℂ) = 0) :
    (canonicalStripBounds φ).1 = a ∧ (canonicalStripBounds φ).2 = b ∧
    ∀ z : unitDisc, koenigsFun φ z = (h z : ℂ) := by
  have hhyp : HolSelfMap.IsHyperbolic φ.toHolMap :=
    (isHyperbolic_of_model_horizStrip hab hM).1
  have hK_spec := Classical.choose_spec
    (Classical.choose_spec (exists_normalized_model_horizStrip_of_isHyperbolic hhyp))
  have hEq := eq_of_normalized_model_horizStrip
    (hK_spec.1.trans hK_spec.2.1) hK_spec.2.2.2.1 hK_spec.2.2.2.2 hab hM h0
  refine ⟨?_, ?_, fun z ↦ ?_⟩
  · rw [canonicalStripBounds_eq_choose hhyp]; exact hEq.1
  · rw [canonicalStripBounds_eq_choose hhyp]; exact hEq.2.1
  · rw [koenigsFun_of_isHyperbolic hhyp]; exact hEq.2.2 z

lemma koenigsFun_eq_of_normalized_model_upperHalfPlane {φ : UnivalentSelfMap unitDisc}
    {h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi}
    (hM : IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
      (horizStripShift (Ioi 0) isOpen_Ioi 1))
    (h0 : (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0) :
    canonicalHalfPlaneSign φ = true ∧
    ∀ z : unitDisc, koenigsFun φ z = (h z : ℂ) := by
  have hpar_phs := isParabolic_posStep_of_model_ioi hM
  have hpos : ∃ h' : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
      IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h'
        (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
      (h' ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0 := ⟨h, hM, h0⟩
  refine ⟨(canonicalHalfPlaneSign_eq_true_iff φ).mpr hpos, fun z ↦ ?_⟩
  rw [koenigsFun_of_isParabolic_posStep_upper hpar_phs.1 hpar_phs.2 hpos]
  have hEq := eq_of_normalized_model_upperHalfPlane
    (Classical.choose_spec hpos).1 (Classical.choose_spec hpos).2 hM h0
  rw [hEq]

lemma koenigsFun_eq_of_normalized_model_lowerHalfPlane {φ : UnivalentSelfMap unitDisc}
    {h : unitDisc → horizStripOpen (Iio (0 : ℝ)) isOpen_Iio}
    (hM : IsHolomorphicModel φ (horizStripOpen (Iio (0 : ℝ)) isOpen_Iio) h
      (horizStripShift (Iio 0) isOpen_Iio 1))
    (h0 : (h ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0) :
    canonicalHalfPlaneSign φ = false ∧
    ∀ z : unitDisc, koenigsFun φ z = (h z : ℂ) := by
  have hpar_phs := isParabolic_posStep_of_model_iio hM
  have hpos : ¬ ∃ h' : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
      IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h'
        (horizStripShift (Ioi 0) isOpen_Ioi 1) ∧
      (h' ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0 := by
    rintro ⟨h', hM', _⟩
    exact not_both_model_upper_and_lower_halfPlane hM' hM
  refine ⟨(canonicalHalfPlaneSign_eq_false_iff φ).mpr hpos, fun z ↦ ?_⟩
  rw [koenigsFun_of_isParabolic_posStep_lower hpar_phs.1 hpar_phs.2 hpos]
  have hspec := Classical.choose_spec
    ((exists_normalized_model_halfPlane_of_isParabolic_posStep hpar_phs.1 hpar_phs.2).resolve_left
      hpos)
  have hEq := eq_of_normalized_model_lowerHalfPlane hspec.1 hspec.2 hM h0
  rw [hEq]

lemma koenigsFun_eq_of_normalized_model_complex_parabolic {φ : UnivalentSelfMap unitDisc}
    {h : unitDisc → ℂ}
    (hM : IsHolomorphicModel φ ℂ h (complexShiftBiholomorph 1))
    (h0 : h ⟨0, zero_mem_unitDisc⟩ = 0) :
    ∀ z : unitDisc, koenigsFun φ z = h z := by
  have hpar_zs := isZeroHyperbolicStep_of_model_complex hM
  intro z
  rw [koenigsFun_of_isParabolic_zeroStep hpar_zs.1 hpar_zs.2]
  have hU := (existsUnique_normalized_model_complex_of_isParabolic_zeroStep hpar_zs.1 hpar_zs.2)
  have hK := (Classical.choose_spec hU).2 h ⟨hM, h0⟩
  exact congrFun hK.symm z

lemma koenigsDom_eq_horizStrip_of_isAutomorphism {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (haut : φ.IsAutomorphism) :
    koenigsDom φ = horizStrip (canonicalModelInterval φ) := by
  have hM := isHolomorphicModel_koenigs_of_isNonElliptic hφ
  have hshift_all : ∀ n : ℕ, ∀ u : unitDisc,
      koenigsFun φ (φ^[n] u) = koenigsFun φ u + (n : ℂ) := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply', koenigsFun_intertwine_of_isNonElliptic hφ, ih u]
      push_cast; ring
  have hiter_symm : ∀ k : ℕ, ∀ x : horizStripOpen (canonicalModelInterval φ)
      (isOpen_canonicalModelInterval φ),
      (((⇑(horizStripShift (canonicalModelInterval φ)
        (isOpen_canonicalModelInterval φ) 1).symm)^[k] x :
          horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ)) : ℂ) =
      (x : ℂ) - (k : ℂ) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ m ihm =>
      intro x
      rw [Function.iterate_succ_apply', horizStripShift_symm_apply, ihm x]
      push_cast; ring
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ z
  · intro hw
    have hw_open : (⟨w, hw⟩ : horizStripOpen (canonicalModelInterval φ)
        (isOpen_canonicalModelInterval φ)) ∈
        ⋃ n : ℕ, (⇑(horizStripShift (canonicalModelInterval φ)
          (isOpen_canonicalModelInterval φ) 1).symm)^[n] ''
            Set.range (fun z : unitDisc ↦
              (⟨koenigsFun φ z,
                koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ z⟩ :
                  horizStripOpen (canonicalModelInterval φ)
                    (isOpen_canonicalModelInterval φ))) :=
      hM.absorb.symm ▸ mem_univ _
    obtain ⟨n, y, ⟨z, hz_eq⟩, hy_eq⟩ := mem_iUnion.mp hw_open
    obtain ⟨u, rfl⟩ := Function.Surjective.iterate haut n z
    refine ⟨u, ?_⟩
    have hy_val : (y : ℂ) = koenigsFun φ u + (n : ℂ) := by
      have h1 := congrArg (fun x : horizStripOpen (canonicalModelInterval φ)
        (isOpen_canonicalModelInterval φ) ↦ (x : ℂ)) hz_eq
      exact h1.symm.trans (hshift_all n u)
    have hw_val : w = (y : ℂ) - (n : ℂ) := by
      have h1 := congrArg (fun x : horizStripOpen (canonicalModelInterval φ)
        (isOpen_canonicalModelInterval φ) ↦ (x : ℂ)) hy_eq
      rw [hiter_symm n y] at h1
      exact h1.symm
    rw [hw_val, hy_val]
    ring

end CanonicalData

/-! ### Continuous and Generalized Absorption (`RM_absorption-continuous`) -/

section ContinuousAbsorption

/-- Compact absorption in `ℂ` for any horizontal-shift model `(S_I, h, z + 1)`. -/
lemma exists_nat_add_mem_range_of_isCompact_horizStrip {φ : UnivalentSelfMap unitDisc}
    {I : Set ℝ} {hI : IsOpen I} {h : unitDisc → horizStripOpen I hI}
    (hM : IsHolomorphicModel φ (horizStripOpen I hI) h (horizStripShift I hI 1))
    {K : Set ℂ} (hKc : IsCompact K) (hKI : K ⊆ horizStrip I) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ w ∈ K, w + (n : ℂ) ∈ Set.range (fun z ↦ (h z : ℂ)) := by
  let K₀ : Set (horizStripOpen I hI) := Subtype.val ⁻¹' K
  have hK₀ : IsCompact K₀ :=
    (isOpen_horizStrip hI).isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hKc <| by
      change K ⊆ Set.range (Subtype.val : horizStripOpen I hI → ℂ)
      simpa [Subtype.range_coe] using hKI
  obtain ⟨n₀, hn₀⟩ := hM.exists_iterate_mapsTo_range_h_of_isCompact hK₀
  refine ⟨n₀, fun n hn w hw ↦ ?_⟩
  obtain ⟨z, hz⟩ := hn₀ n hn (show (⟨w, hKI hw⟩ : horizStripOpen I hI) ∈ K₀ from hw)
  refine ⟨z, ?_⟩
  have h1 := congrArg (fun x : horizStripOpen I hI ↦ (x : ℂ)) hz
  rw [horizStripShift_iterate, Complex.ofReal_one, mul_one] at h1
  exact h1

/-- **Remark `\label{RM_absorption-continuous}` (continuous absorption)**: for any `w ∈ S_I` in a
horizontal-shift model `(S_I, h, z + 1)`, there exists `N ∈ ℕ` such that `w + t ∈ h(𝔻)` for all
real `t ≥ N`. -/
lemma exists_nat_add_mem_range_of_mem_horizStrip {φ : UnivalentSelfMap unitDisc}
    {I : Set ℝ} {hI : IsOpen I} {h : unitDisc → horizStripOpen I hI}
    (hM : IsHolomorphicModel φ (horizStripOpen I hI) h (horizStripShift I hI 1))
    {w : ℂ} (hw : w ∈ horizStrip I) :
    ∃ N : ℕ, ∀ t : ℝ, (N : ℝ) ≤ t → w + (t : ℂ) ∈ Set.range (fun z ↦ (h z : ℂ)) := by
  let K : Set ℂ := (fun s : ℝ ↦ w + (s : ℂ)) '' Icc 0 1
  have hKc : IsCompact K :=
    isCompact_Icc.image (continuous_const.add Complex.continuous_ofReal)
  have hKI : K ⊆ horizStrip I := by
    rintro _ ⟨s, _, rfl⟩
    change (w + (s : ℂ)).im ∈ I
    simpa using hw
  obtain ⟨N, hN⟩ := exists_nat_add_mem_range_of_isCompact_horizStrip hM hKc hKI
  refine ⟨N, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht
  let n : ℕ := Nat.floor t
  have hnN : N ≤ n := Nat.le_floor ht
  have hs0 : 0 ≤ t - (n : ℝ) := sub_nonneg.mpr (Nat.floor_le ht0)
  have hs1 : t - (n : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  have hw_mem : w + ((t - (n : ℝ) : ℝ) : ℂ) ∈ K := ⟨t - n, ⟨hs0, hs1⟩, rfl⟩
  have him := hN n hnN _ hw_mem
  have heq : w + (t : ℂ) = w + ((t - (n : ℝ) : ℝ) : ℂ) + (n : ℂ) := by
    push_cast; ring
  rwa [heq]

/-- **Remark `\label{RM_absorption-continuous}` (generalized absorption)**: for every `b > 0`,
`⋃ n : ℕ, (Ω - n b) = S_I`. -/
lemma iUnion_sub_nat_mul_eq_horizStrip {φ : UnivalentSelfMap unitDisc}
    {I : Set ℝ} {hI : IsOpen I} {h : unitDisc → horizStripOpen I hI}
    (hM : IsHolomorphicModel φ (horizStripOpen I hI) h (horizStripShift I hI 1))
    {b : ℝ} (hb : 0 < b) :
    (⋃ n : ℕ, (fun w : ℂ ↦ w - (n : ℂ) * (b : ℂ)) '' Set.range (fun z ↦ (h z : ℂ))) =
      horizStrip I := by
  ext w
  simp only [mem_iUnion, mem_image, mem_range]
  constructor
  · rintro ⟨n, _, ⟨z, rfl⟩, rfl⟩
    change ((h z : ℂ) - (n : ℂ) * (b : ℂ)).im ∈ I
    rw [sub_im, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_im, sub_zero]
    exact (h z).2
  · intro hw
    obtain ⟨N, hN⟩ := exists_nat_add_mem_range_of_mem_horizStrip hM hw
    obtain ⟨n, hn⟩ := exists_nat_ge (N / b)
    have hnb : (N : ℝ) ≤ (n : ℝ) * b := (div_le_iff₀ hb).mp hn
    obtain ⟨z, hz⟩ := hN ((n : ℝ) * b) hnb
    dsimp only at hz
    refine ⟨n, (h z : ℂ), ⟨z, rfl⟩, ?_⟩
    rw [hz]
    push_cast; ring

/-- Specialized continuous absorption for `koenigsDom φ` of a non-elliptic `φ`. -/
lemma exists_real_add_mem_koenigsDom {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap)
    {w : ℂ} (hw : w ∈ horizStrip (canonicalModelInterval φ)) :
    ∃ N : ℕ, ∀ t : ℝ, (N : ℝ) ≤ t → w + (t : ℂ) ∈ koenigsDom φ :=
  exists_nat_add_mem_range_of_mem_horizStrip (isHolomorphicModel_koenigs_of_isNonElliptic hφ) hw

/-- Specialized generalized absorption for `koenigsDom φ` of a non-elliptic `φ`. -/
lemma iUnion_sub_nat_mul_koenigsDom_eq {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) {b : ℝ} (hb : 0 < b) :
    (⋃ n : ℕ, (fun w : ℂ ↦ w - (n : ℂ) * (b : ℂ)) '' koenigsDom φ) =
      horizStrip (canonicalModelInterval φ) :=
  iUnion_sub_nat_mul_eq_horizStrip (isHolomorphicModel_koenigs_of_isNonElliptic hφ) hb

end ContinuousAbsorption

end Papers.arxiv_2311_04134

end
