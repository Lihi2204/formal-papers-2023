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

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import PaperLib.Analysis.CoronaCauchyBeltrami.TransitiveAut
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Papers.arxiv_2311_04134.HolomorphicModels
public import Papers.arxiv_2311_04134.HyperbolicStep
public import TauCeti.Geometry.Manifold.Complex.Analytic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Uniformization, Strip Biholomorphisms, and $\mathrm{PSL}_2(\mathbb{R})$ Rigidity

This module provides the geometric and analytic infrastructure underlying Theorem
`\label{Thm:model}` and Remark `\label{RM_normalization}` in
`main.tex` (§2.4):

1. **Open subsets of `ℂ` as complex manifolds (`TopologicalSpace.Opens ℂ`)**: `horizStripOpen`
   for $S_I = \{w \in \mathbb{C} : \mathrm{Im}\, w \in I\}$, `contMDiff_opens_mkOfMapsTo` and
   `opensBiholomorph` on `Opens ℂ`, and holomorphy bridges between `unitDisc`, `Opens ℂ`, `ℂ`, `ℍ`.
2. **Standard biholomorphisms**: unit-disc rotations (`unitDiscRotBiholomorph`), affine
   biholomorphisms of `ℂ` (`complexAffineBiholomorph`), horizontal translations on strips
   (`horizStripShift`, `horizStripTranslate`), reflections/identifications of $\pm\mathbb{H}$ with
   `ℍ` (`horizStripIoiZeroEquivUpperHalfPlane`, `horizStripIioZeroEquivUpperHalfPlane`), and the
   exponential strip isomorphism `horizStripIooEquivUpperHalfPlane`.
3. **Uniformization of holomorphic models**: model transfer across biholomorphisms
   (`IsHolomorphicModel.transfer`), noncompactness of any holomorphic model base space
   (`not_compactSpace_of_isHolomorphicModel`), and Poincaré--Koebe reduction of any holomorphic
   model to `ℂ` or `ℍ` (`exists_model_complex_or_upperHalfPlane`).
4. **$\mathrm{SL}_2(\mathbb{R})$ conjugation and $\mathrm{PSL}_2(\mathbb{R})$ rigidity**: trace
   trichotomy (`exists_fixedPoint_sl2R_of_trace_sq_lt_four`,
   `exists_conj_upperTriangular_of_parabolic`, `exists_conj_diagonal_of_hyperbolic`), normal forms
   for automorphisms of `ℍ` commuting with translations or dilations (`psl2R_comm_shift_eq`,
   `psl2R_comm_dilation_eq`), and impossibility of reversing unit horizontal translation on `ℍ`
   (`not_biholomorph_upperHalfPlane_intertwine_shift_neg`).

## Source correspondence

Supports `main.tex` (`arXiv:2311.04134`), Section 2.4
(lines 452–486).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Function Metric Set Topology
open scoped Papers.arxiv_2311_04134 ContDiff Manifold MatrixGroups UpperHalfPlane

/-! ### Open Planar Domains and Complex Manifold Bridges -/

section PlanarManifolds

/-- The horizontal strip $S_I = \{w \in \mathbb{C} : \mathrm{Im}\, w \in I\}$ packaged as an
open subset of `ℂ` (`TopologicalSpace.Opens ℂ`). -/
@[expose] def horizStripOpen (I : Set ℝ) (hI : IsOpen I) : TopologicalSpace.Opens ℂ :=
  ⟨horizStrip I, isOpen_horizStrip hI⟩

@[simp, grind =]
lemma coe_horizStripOpen (I : Set ℝ) (hI : IsOpen I) :
    (horizStripOpen I hI : Set ℂ) = horizStrip I := rfl

lemma mem_horizStripOpen_iff {I : Set ℝ} {hI : IsOpen I} {w : ℂ} :
    w ∈ horizStripOpen I hI ↔ w.im ∈ I := Iff.rfl

/-- Canonical open upper half-plane `{w : ℂ | 0 < w.im}` as `Opens ℂ`. -/
@[expose] def upperHalfPlaneOpen : TopologicalSpace.Opens ℂ :=
  horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi

/-- Canonical open lower half-plane `{w : ℂ | w.im < 0}` as `Opens ℂ`. -/
@[expose] def lowerHalfPlaneOpen : TopologicalSpace.Opens ℂ :=
  horizStripOpen (Iio (0 : ℝ)) isOpen_Iio

lemma contMDiff_subtypeVal_opens_comp_iff
    {X M' : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace M'] [ChartedSpace ℂ M']
    (U : TopologicalSpace.Opens M') (f : X → U) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (Subtype.val ∘ f) ↔ ContMDiff 𝓘(ℂ) 𝓘(ℂ) n f := by
  refine forall_congr' fun x ↦ ?_
  change ChartedSpace.LiftPropWithinAt _ (Subtype.val ∘ f) Set.univ x ↔
    ChartedSpace.LiftPropWithinAt _ f Set.univ x
  exact ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f Set.univ x

lemma mdifferentiable_subtype_val_opens (U : TopologicalSpace.Opens ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → ℂ) := fun x ↦
  (contMDiff_subtype_val (n := ω) (U := U) x).mdifferentiableAt (by simp)

lemma mdifferentiable_opens_mkOfMapsTo {U V : TopologicalSpace.Opens ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hm : MapsTo f U V) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w : U ↦ (⟨f w.1, hm w.2⟩ : V)) := by
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w : U ↦ f w.1) := fun w ↦
    (mdifferentiableAt_iff_differentiableAt.mpr
      (hf.differentiableAt (U.isOpen.mem_nhds w.2))).comp w
      (mdifferentiable_subtype_val_opens U w)
  have hval : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val ∘ fun w : U ↦ (⟨f w.1, hm w.2⟩ : V)) :=
    MDifferentiable.contMDiff hmd
  have hcm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : U ↦ (⟨f w.1, hm w.2⟩ : V)) :=
    (contMDiff_subtypeVal_opens_comp_iff V _ ω).mp hval
  exact fun w ↦ (hcm w).mdifferentiableAt (by simp)

lemma contMDiff_opens_mkOfMapsTo {U V : TopologicalSpace.Opens ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hm : MapsTo f U V) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : U ↦ (⟨f w.1, hm w.2⟩ : V)) :=
  MDifferentiable.contMDiff (mdifferentiable_opens_mkOfMapsTo hf hm)

/-- Package a pair of mutually inverse holomorphic maps between open subsets `U, V : Opens ℂ` as
a biholomorphism `U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V`. -/
@[expose] def opensBiholomorph {U V : TopologicalSpace.Opens ℂ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V)
    (hmf : MapsTo f U V) (hmg : MapsTo g V U)
    (hl : LeftInvOn g f U) (hr : RightInvOn g f V) :
    U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V where
  toFun w := ⟨f w.1, hmf w.2⟩
  invFun w := ⟨g w.1, hmg w.2⟩
  left_inv w := Subtype.ext (hl w.2)
  right_inv w := Subtype.ext (hr w.2)
  contMDiff_toFun := contMDiff_opens_mkOfMapsTo hf hmf
  contMDiff_invFun := contMDiff_opens_mkOfMapsTo hg hmg

@[simp, grind =]
lemma opensBiholomorph_apply {U V : TopologicalSpace.Opens ℂ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V)
    (hmf : MapsTo f U V) (hmg : MapsTo g V U)
    (hl : LeftInvOn g f U) (hr : RightInvOn g f V) (w : U) :
    (opensBiholomorph hf hg hmf hmg hl hr w : ℂ) = f w.1 := rfl

@[simp, grind =]
lemma opensBiholomorph_symm_apply {U V : TopologicalSpace.Opens ℂ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V)
    (hmf : MapsTo f U V) (hmg : MapsTo g V U)
    (hl : LeftInvOn g f U) (hr : RightInvOn g f V) (w : V) :
    ((opensBiholomorph hf hg hmf hmg hl hr).symm w : ℂ) = g w.1 := rfl

/-- Complex representative of a map `h : unitDisc → ℂ` (extended by `0` outside `unitDisc`). -/
@[expose] def discToComplexFun (h : unitDisc → ℂ) : ℂ → ℂ :=
  Function.extend Subtype.val h (fun _ ↦ 0)

lemma discToComplexFun_apply (h : unitDisc → ℂ) (z : unitDisc) :
    discToComplexFun h z = h z :=
  Subtype.val_injective.extend_apply h (fun _ ↦ 0) z

lemma discToComplexFun_apply_of_mem (h : unitDisc → ℂ) {z : ℂ} (hz : z ∈ unitDisc) :
    discToComplexFun h z = h ⟨z, hz⟩ :=
  discToComplexFun_apply h ⟨z, hz⟩

lemma differentiableOn_discToComplexFun_of_mdifferentiable {h : unitDisc → ℂ}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) :
    DifferentiableOn ℂ (discToComplexFun h) unitDisc := by
  have : Nonempty unitDisc := nonempty_unitDisc
  intro z hz
  have hcm : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω h ⟨z, hz⟩ := hh.contMDiff ⟨z, hz⟩
  have hopen := isOpen_unitDisc.isOpenEmbedding_subtypeVal
  have hsymm : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (hopen.toOpenPartialHomeomorph Subtype.val).symm z := by
    have hOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω
        (hopen.toOpenPartialHomeomorph Subtype.val).symm
        (Set.range (Subtype.val : unitDisc → ℂ)) :=
      contMDiffOn_isOpenEmbedding_symm hopen
    rw [Subtype.range_coe] at hOn
    exact hOn.contMDiffAt (isOpen_unitDisc.mem_nhds hz)
  have hsymm_eq : (hopen.toOpenPartialHomeomorph Subtype.val).symm z = ⟨z, hz⟩ :=
    Subtype.ext (hopen.toOpenPartialHomeomorph_right_inv Subtype.val ⟨⟨z, hz⟩, rfl⟩)
  rw [← hsymm_eq] at hcm
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (h ∘ (hopen.toOpenPartialHomeomorph Subtype.val).symm) z :=
    ((hcm.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).comp z
      (hsymm.of_le (by simp : (1 : ℕ∞ω) ≤ ω))).mdifferentiableAt one_ne_zero
  have hev : (h ∘ (hopen.toOpenPartialHomeomorph Subtype.val).symm) =ᶠ[𝓝 z]
      discToComplexFun h := by
    filter_upwards [isOpen_unitDisc.mem_nhds hz] with w hw
    have hw_eq : (hopen.toOpenPartialHomeomorph Subtype.val).symm w = ⟨w, hw⟩ :=
      Subtype.ext (hopen.toOpenPartialHomeomorph_right_inv Subtype.val ⟨⟨w, hw⟩, rfl⟩)
    rw [Function.comp_apply, hw_eq, discToComplexFun_apply_of_mem h hw]
  exact (mdifferentiableAt_iff_differentiableAt.mp
    (hcomp.congr_of_eventuallyEq hev.symm)).differentiableWithinAt

lemma mdifferentiable_unitDisc_of_differentiableOn {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g unitDisc) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc ↦ g z.1) := fun z ↦ by
  have : Nonempty unitDisc := nonempty_unitDisc
  have hval : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : unitDisc → ℂ) z :=
    ((contMDiff_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal).of_le
      (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero z
  exact (mdifferentiableAt_iff_differentiableAt.mpr
    (hg.differentiableAt (isOpen_unitDisc.mem_nhds z.2))).comp z hval

lemma mdifferentiable_unitDisc_mk {U : TopologicalSpace.Opens ℂ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g unitDisc) (hm : MapsTo g unitDisc U) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc ↦ (⟨g z.1, hm z.2⟩ : U)) := by
  have hval : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω
      (Subtype.val ∘ fun z : unitDisc ↦ (⟨g z.1, hm z.2⟩ : U)) :=
    MDifferentiable.contMDiff (mdifferentiable_unitDisc_of_differentiableOn hg)
  have hcm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : unitDisc ↦ (⟨g z.1, hm z.2⟩ : U)) :=
    (contMDiff_subtypeVal_opens_comp_iff U _ ω).mp hval
  exact fun z ↦ (hcm z).mdifferentiableAt (by simp)

end PlanarManifolds

/-! ### Standard Biholomorphisms for Canonical Models -/

section StandardBiholomorphisms

/-- Rotation $z \mapsto c z$ on `unitDisc` ($\|c\| = 1$) as a biholomorphic
automorphism. -/
@[expose] def unitDiscRotBiholomorph {c : ℂ} (hc : ‖c‖ = 1) :
    unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc where
  toFun z := ⟨c * z.1, by
    rw [mem_unitDisc_iff, norm_mul, hc, one_mul]
    exact mem_unitDisc_iff.mp z.2⟩
  invFun z := ⟨c⁻¹ * z.1, by
    rw [mem_unitDisc_iff, norm_mul, norm_inv, hc, inv_one, one_mul]
    exact mem_unitDisc_iff.mp z.2⟩
  left_inv z := Subtype.ext <| by
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  right_inv z := Subtype.ext <| by
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  contMDiff_toFun := by
    have : Nonempty unitDisc := nonempty_unitDisc
    refine ContMDiff.of_comp_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal ?_
    exact MDifferentiable.contMDiff (mdifferentiable_unitDisc_of_differentiableOn
      ((differentiableOn_const c).mul differentiableOn_id))
  contMDiff_invFun := by
    have : Nonempty unitDisc := nonempty_unitDisc
    refine ContMDiff.of_comp_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal ?_
    exact MDifferentiable.contMDiff (mdifferentiable_unitDisc_of_differentiableOn
      ((differentiableOn_const c⁻¹).mul differentiableOn_id))

@[simp, grind =]
lemma unitDiscRotBiholomorph_apply {c : ℂ} (hc : ‖c‖ = 1) (z : unitDisc) :
    (unitDiscRotBiholomorph hc z : ℂ) = c * z.1 := rfl

/-- Complex affine biholomorphism $w \mapsto a w + b$ ($a \ne 0$) of $\mathbb{C}$. -/
@[expose] def complexAffineBiholomorph {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ where
  toFun w := a * w + b
  invFun w := a⁻¹ * (w - b)
  left_inv w := by
    dsimp only
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  right_inv w := by
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]
  contMDiff_toFun :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
  contMDiff_invFun :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff

@[simp, grind =]
lemma complexAffineBiholomorph_apply {a : ℂ} (ha : a ≠ 0) (b w : ℂ) :
    complexAffineBiholomorph ha b w = a * w + b := rfl

/-- Complex translation $w \mapsto w + c$ as a biholomorphism of $\mathbb{C}$. -/
@[expose] def complexShiftBiholomorph (c : ℂ) : ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ :=
  complexAffineBiholomorph one_ne_zero c

@[simp, grind =]
lemma complexShiftBiholomorph_apply (c w : ℂ) :
    complexShiftBiholomorph c w = w + c := by
  change 1 * w + c = w + c
  rw [one_mul]

/-- Real horizontal translation $w \mapsto w + r$ ($r : \mathbb{R}$) as a biholomorphism of any
open horizontal strip `horizStripOpen I hI`. -/
@[expose] def horizStripShift (I : Set ℝ) (hI : IsOpen I) (r : ℝ) :
    horizStripOpen I hI ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ horizStripOpen I hI :=
  opensBiholomorph (f := fun w ↦ w + (r : ℂ)) (g := fun w ↦ w - (r : ℂ))
    (differentiableOn_id.add (differentiableOn_const _))
    (differentiableOn_id.sub (differentiableOn_const _))
    (fun _ hw ↦ by simpa [mem_horizStripOpen_iff] using hw)
    (fun _ hw ↦ by simpa [mem_horizStripOpen_iff] using hw)
    (fun w _ ↦ add_sub_cancel_right w (r : ℂ))
    (fun w _ ↦ sub_add_cancel w (r : ℂ))

@[simp, grind =]
lemma horizStripShift_apply (I : Set ℝ) (hI : IsOpen I) (r : ℝ) (w : horizStripOpen I hI) :
    (horizStripShift I hI r w : ℂ) = w.1 + (r : ℂ) := rfl

@[simp, grind =]
lemma horizStripShift_symm_apply (I : Set ℝ) (hI : IsOpen I) (r : ℝ) (w : horizStripOpen I hI) :
    ((horizStripShift I hI r).symm w : ℂ) = w.1 - (r : ℂ) := rfl

/-- Complex translation $w \mapsto w + c$ as a biholomorphism from `horizStripOpen I hI` to
`horizStripOpen ((· + c.im) '' I)`. -/
@[expose] def horizStripTranslate (I : Set ℝ) (hI : IsOpen I) (c : ℂ) :
    horizStripOpen I hI ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      horizStripOpen ((fun y : ℝ ↦ y + c.im) '' I)
        ((Homeomorph.addRight c.im).isOpenMap I hI) :=
  opensBiholomorph (f := fun w ↦ w + c) (g := fun w ↦ w - c)
    (differentiableOn_id.add (differentiableOn_const c))
    (differentiableOn_id.sub (differentiableOn_const c))
    (fun w hw ↦ ⟨w.im, hw, by simp⟩)
    (fun w hw ↦ by
      obtain ⟨y, hy, hyw⟩ := hw
      have hwim : (w - c).im = y := by
        rw [sub_im]
        linarith
      change (w - c).im ∈ I
      rwa [hwim])
    (fun w _ ↦ add_sub_cancel_right w c)
    (fun w _ ↦ sub_add_cancel w c)

/-- Explicit biholomorphism between `horizStripOpen (Ioi 0) isOpen_Ioi` and Mathlib's `ℍ`. -/
@[expose] def horizStripIoiZeroEquivUpperHalfPlane :
    horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ where
  toFun w := ⟨w.1, w.2⟩
  invFun w := ⟨w.1, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun :=
    ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe
      (MDifferentiable.contMDiff (mdifferentiable_subtype_val_opens _))
  contMDiff_invFun :=
    (contMDiff_subtypeVal_opens_comp_iff _ _ ω).mp UpperHalfPlane.contMDiff_coe

@[simp, grind =]
lemma horizStripIoiZeroEquivUpperHalfPlane_apply (w : horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) :
    (horizStripIoiZeroEquivUpperHalfPlane w : ℂ) = w.1 := rfl

@[simp, grind =]
lemma horizStripIoiZeroEquivUpperHalfPlane_symm_apply (w : ℍ) :
    (horizStripIoiZeroEquivUpperHalfPlane.symm w : ℂ) = (w : ℂ) := rfl

/-- Explicit reflection biholomorphism $w \mapsto -w$ between
`horizStripOpen (Iio 0) isOpen_Iio` (`-ℍ`) and `ℍ`. -/
@[expose] def horizStripIioZeroEquivUpperHalfPlane :
    horizStripOpen (Iio (0 : ℝ)) isOpen_Iio ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ where
  toFun w := ⟨-w.1, by
    rw [neg_im]
    exact neg_pos.mpr w.2⟩
  invFun w := ⟨-(w : ℂ), by
    change (-(w : ℂ)).im < 0
    rw [neg_im]
    exact neg_lt_zero.mpr w.im_pos⟩
  left_inv w := Subtype.ext (neg_neg w.1)
  right_inv w := UpperHalfPlane.ext (neg_neg (w : ℂ))
  contMDiff_toFun :=
    ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe
      (MDifferentiable.contMDiff (mdifferentiable_subtype_val_opens _).neg)
  contMDiff_invFun :=
    (contMDiff_subtypeVal_opens_comp_iff _ _ ω).mp UpperHalfPlane.contMDiff_coe.neg

@[simp, grind =]
lemma horizStripIioZeroEquivUpperHalfPlane_apply (w : horizStripOpen (Iio (0 : ℝ)) isOpen_Iio) :
    (horizStripIioZeroEquivUpperHalfPlane w : ℂ) = -w.1 := rfl

@[simp, grind =]
lemma horizStripIioZeroEquivUpperHalfPlane_symm_apply (w : ℍ) :
    (horizStripIioZeroEquivUpperHalfPlane.symm w : ℂ) = -(w : ℂ) := rfl

/-- Exponential biholomorphism $w \mapsto \exp\big(\frac{\pi}{b-a}(w - ia)\big)$ from
`horizStripOpen (Ioo a b) isOpen_Ioo` ($a < b$) onto `ℍ`, intertwining $w \mapsto w + 1$ with
dilation $u \mapsto e^{\pi / (b - a)} u$. -/
@[expose] def horizStripIooEquivUpperHalfPlane {a b : ℝ} (hab : a < b) :
    horizStripOpen (Ioo a b) isOpen_Ioo ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ where
  toFun w :=
    ⟨Complex.exp (((Real.pi / (b - a) : ℝ) : ℂ) * (w.1 - (a : ℂ) * I)), by
      have hba : 0 < b - a := sub_pos.mpr hab
      have hα : 0 < Real.pi / (b - a) := div_pos Real.pi_pos hba
      have him : (((Real.pi / (b - a) : ℝ) : ℂ) * (w.1 - (a : ℂ) * I)).im =
          (Real.pi / (b - a)) * (w.1.im - a) := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re]
        ring
      change 0 < (Complex.exp _).im
      rw [Complex.exp_im, him]
      refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · exact mul_pos hα (sub_pos.mpr w.2.1)
      · rw [div_mul_eq_mul_div, div_lt_iff₀ hba]
        nlinarith [w.2.2, Real.pi_pos]⟩
  invFun u :=
    ⟨(a : ℂ) * I + (((Real.pi / (b - a))⁻¹ : ℝ) : ℂ) * Complex.log (u : ℂ), by
      have hba : 0 < b - a := sub_pos.mpr hab
      have harg_pos : 0 < (u : ℂ).arg :=
        (Complex.arg_nonneg_iff.mpr u.im_pos.le).lt_of_ne' fun h0 ↦
          u.im_pos.ne' (Complex.arg_eq_zero_iff.mp h0).2
      have harg_lt : (u : ℂ).arg < Real.pi :=
        Complex.arg_lt_pi_iff.mpr (Or.inr u.im_pos.ne')
      have him : ((a : ℂ) * I +
          (((Real.pi / (b - a))⁻¹ : ℝ) : ℂ) * Complex.log (u : ℂ)).im =
          a + (Real.pi / (b - a))⁻¹ * (u : ℂ).arg := by
        simp [Complex.log_im]
      change ((a : ℂ) * I + (((Real.pi / (b - a))⁻¹ : ℝ) : ℂ) * Complex.log (u : ℂ)).im ∈
        Ioo a b
      rw [him, inv_div]
      refine ⟨by linarith [mul_pos (div_pos hba Real.pi_pos) harg_pos], ?_⟩
      have hmul : (b - a) / Real.pi * (u : ℂ).arg < (b - a) / Real.pi * Real.pi :=
        mul_lt_mul_of_pos_left harg_lt (div_pos hba Real.pi_pos)
      rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at hmul
      linarith⟩
  left_inv w := Subtype.ext <| by
    have hba : 0 < b - a := sub_pos.mpr hab
    have hα : 0 < Real.pi / (b - a) := div_pos Real.pi_pos hba
    have him : (((Real.pi / (b - a) : ℝ) : ℂ) * (w.1 - (a : ℂ) * I)).im =
        (Real.pi / (b - a)) * (w.1.im - a) := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re]
      ring
    have him_lo : -Real.pi < (((Real.pi / (b - a) : ℝ) : ℂ) * (w.1 - (a : ℂ) * I)).im := by
      rw [him]
      linarith [mul_pos hα (sub_pos.mpr w.2.1), Real.pi_pos]
    have him_hi : (((Real.pi / (b - a) : ℝ) : ℂ) * (w.1 - (a : ℂ) * I)).im ≤ Real.pi := by
      rw [him, div_mul_eq_mul_div, div_le_iff₀ hba]
      nlinarith [w.2.2, Real.pi_pos]
    dsimp only
    rw [Complex.log_exp him_lo him_hi, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hα.ne', Complex.ofReal_one, one_mul, add_sub_cancel]
  right_inv u := UpperHalfPlane.ext <| by
    have hba : 0 < b - a := sub_pos.mpr hab
    have hα : 0 < Real.pi / (b - a) := div_pos Real.pi_pos hba
    have hu_ne : (u : ℂ) ≠ 0 := fun h0 ↦ by
      have hpos : 0 < (u : ℂ).im := u.im_pos
      rw [h0, zero_im] at hpos
      exact lt_irrefl 0 hpos
    dsimp only
    rw [add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hα.ne', Complex.ofReal_one, one_mul, Complex.exp_log hu_ne]
  contMDiff_toFun := by
    refine ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe ?_
    have hf : DifferentiableOn ℂ
        (fun w : ℂ ↦ Complex.exp (((Real.pi / (b - a) : ℝ) : ℂ) * (w - (a : ℂ) * I)))
        (horizStripOpen (Ioo a b) isOpen_Ioo) :=
      (((differentiableOn_id.sub (differentiableOn_const _)).const_mul _).cexp)
    exact MDifferentiable.contMDiff fun w ↦
      (mdifferentiableAt_iff_differentiableAt.mpr
        (hf.differentiableAt ((isOpen_horizStrip isOpen_Ioo).mem_nhds w.2))).comp w
        (mdifferentiable_subtype_val_opens _ w)
  contMDiff_invFun := by
    refine (contMDiff_subtypeVal_opens_comp_iff _ _ ω).mp ?_
    refine MDifferentiable.contMDiff fun u ↦ ?_
    have hslit : (u : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr u.im_pos.ne')
    have hlog : DifferentiableAt ℂ
        (fun z : ℂ ↦ (a : ℂ) * I + (((Real.pi / (b - a))⁻¹ : ℝ) : ℂ) * Complex.log z)
        (u : ℂ) :=
      (differentiableAt_const _).add ((differentiableAt_const _).mul
        (Complex.differentiableAt_log hslit))
    have hcoe : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ (z : ℂ)) u :=
      (UpperHalfPlane.contMDiff_coe.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable
        one_ne_zero u
    exact (mdifferentiableAt_iff_differentiableAt.mpr hlog).comp u hcoe

@[simp, grind =]
lemma horizStripIooEquivUpperHalfPlane_apply {a b : ℝ} (hab : a < b)
    (w : horizStripOpen (Ioo a b) isOpen_Ioo) :
    (horizStripIooEquivUpperHalfPlane hab w : ℂ) =
      Complex.exp (((Real.pi / (b - a) : ℝ) : ℂ) * (w.1 - (a : ℂ) * I)) := rfl

end StandardBiholomorphisms

/-! ### Uniformization and Model Transfer -/

section Uniformization

/-- Transfer a holomorphic model $(S, h, \alpha)$ across a biholomorphism
$e : S \simeq_m^\omega S_1$. -/
theorem IsHolomorphicModel.transfer {φ : UnivalentSelfMap unitDisc}
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {h : unitDisc → S} {α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S} (hM : IsHolomorphicModel φ S h α)
    {S₁ : Type*} [TopologicalSpace S₁] [T2Space S₁] [ChartedSpace ℂ S₁] [IsManifold 𝓘(ℂ) ω S₁]
    (e : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S₁) :
    IsHolomorphicModel φ S₁ (e ∘ h) ((e.symm.trans α).trans e) where
  mdifferentiable_h := (mdifferentiable_biholomorph e).comp hM.mdifferentiable_h
  injective_h := e.injective.comp hM.injective_h
  intertwine z := by
    change e (h (φ z)) = e (α (e.symm (e (h z))))
    rw [e.symm_apply_apply, hM.intertwine z]
  absorb := by
    refine eq_univ_of_forall fun y ↦ ?_
    have hmem : e.symm y ∈ ⋃ n : ℕ, (⇑α.symm)^[n] '' Set.range h := by
      rw [hM.absorb]
      trivial
    obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
    obtain ⟨_, ⟨z, rfl⟩, hzn⟩ := hn
    refine mem_iUnion.mpr ⟨n, e (h z), ⟨z, rfl⟩, ?_⟩
    have hsymm_it : ∀ k : ℕ, ∀ x : S,
        (⇑((e.symm.trans α).trans e).symm)^[k] (e x) = e ((⇑α.symm)^[k] x) := fun k x ↦ by
      induction k generalizing x with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        have h1 : ((e.symm.trans α).trans e).symm (e x) = e (α.symm x) := by
          change e (α.symm (e.symm (e x))) = e (α.symm x)
          rw [e.symm_apply_apply]
        rw [h1, ih (α.symm x)]
    rw [hsymm_it n (h z), hzn, e.apply_symm_apply]

/-- No holomorphic model of a disc self-map can have a compact base space. -/
theorem not_compactSpace_of_isHolomorphicModel {φ : UnivalentSelfMap unitDisc}
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {h : unitDisc → S} {α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S} (hM : IsHolomorphicModel φ S h α) :
    ¬ CompactSpace S := by
  intro hc
  have hcov : (Set.univ : Set S) ⊆ ⋃ n : ℕ, (⇑α.symm)^[n] '' Set.range h := by
    rw [hM.absorb]
  obtain ⟨s, hs⟩ := hc.isCompact_univ.elim_finite_subcover _ hM.isOpen_symm_iterate_image hcov
  let N : ℕ := s.sup _root_.id
  have hsurj : Function.Surjective ((⇑α.symm)^[N] ∘ h) := fun x ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨hms, hxm⟩ := mem_iUnion.mp hm
    obtain ⟨y, ⟨z, rfl⟩, rfl⟩ := hM.symm_iterate_image_mono (Finset.le_sup (f := _root_.id) hms) hxm
    exact ⟨z, rfl⟩
  let e : unitDisc ≃ₜ S :=
    ((hM.isOpenEmbedding_symm_iterate_comp_h N).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (Set.range_eq_univ.mpr hsurj))).trans (Homeomorph.Set.univ S)
  have hc_disc : CompactSpace unitDisc := e.symm.compactSpace
  have hc_ball : IsCompact (Metric.ball (0 : ℂ) 1) := isCompact_iff_compactSpace.mpr hc_disc
  have h1_cl : (1 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right, norm_one]
  have h1_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [← hc_ball.isClosed.closure_eq]
    exact h1_cl
  rw [Metric.mem_ball, dist_zero_right, norm_one] at h1_ball
  exact lt_irrefl 1 h1_ball

/-- Every holomorphic model $(S, h, \alpha)$ with $S$ in `Type` is isomorphic to a holomorphic model
whose base space is either $\mathbb{C}$ or $\mathbb{H}$. -/
theorem exists_model_complex_or_upperHalfPlane {φ : UnivalentSelfMap unitDisc}
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {h : unitDisc → S} {α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S} (hM : IsHolomorphicModel φ S h α) :
    (∃ (h' : unitDisc → ℂ) (α' : ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ), IsHolomorphicModel φ ℂ h' α') ∨
    (∃ (h' : unitDisc → ℍ) (α' : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ), IsHolomorphicModel φ ℍ h' α') := by
  have hsc : TopologicalSpace.IsSimplyConnectedSpace S :=
    hM.isSimplyConnectedSpace_of_isHolomorphicModel
  have h2nd : SecondCountableTopology S := hM.secondCountableTopology_of_isHolomorphicModel
  have hnc : ¬ CompactSpace S := not_compactSpace_of_isHolomorphicModel hM
  rcases Complex.noncompact_uniformization_complex_or_upperHalfPlane S hsc hnc with hC | hH
  · obtain ⟨e⟩ := hC
    exact Or.inl ⟨e ∘ h, (e.symm.trans α).trans e, hM.transfer e⟩
  · obtain ⟨e⟩ := hH
    exact Or.inr ⟨e ∘ h, (e.symm.trans α).trans e, hM.transfer e⟩

end Uniformization

/-! ### $\mathrm{SL}_2(\mathbb{R})$ Conjugation and $\mathrm{PSL}_2(\mathbb{R})$ Rigidity -/

section SL2Conjugation

private lemma sl2_det_entries (M : SL(2, ℝ)) :
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  have h := M.prop
  rw [Matrix.det_fin_two] at h
  exact h

private lemma sl2_conj_eq_of_mul_eq (M K : SL(2, ℝ)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hmul : (M : Matrix (Fin 2) (Fin 2) ℝ) * K = K * R) :
    ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = R := by
  have hKinv : ((K⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * K = 1 := by
    change ((K⁻¹ * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1
    rw [inv_mul_cancel]
    rfl
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc,
    hmul, ← Matrix.mul_assoc, hKinv, Matrix.one_mul]

/-- Any $M \in \mathrm{SL}_2(\mathbb{R})$ with $(\mathrm{tr}\, M)^2 < 4$ has a fixed point in
$\mathbb{H}$. -/
lemma exists_fixedPoint_sl2R_of_trace_sq_lt_four {M : SL(2, ℝ)}
    (htr : (M 0 0 + M 1 1) ^ 2 < 4) : ∃ z : ℍ, M • z = z := by
  set p := M 0 0
  set r := M 1 0
  set s := M 1 1
  have hdet : p * s - M 0 1 * r = 1 := sl2_det_entries M
  have hr : r ≠ 0 := fun hr0 ↦ by
    have hps : p * s = 1 := by
      rw [hr0, mul_zero, sub_zero] at hdet
      exact hdet
    nlinarith [sq_nonneg (p - s)]
  have hD_pos : 0 < 4 - (p + s) ^ 2 := by linarith
  set d : ℝ := Real.sqrt (4 - (p + s) ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
  have hd_sq : d ^ 2 = 4 - (p + s) ^ 2 := Real.sq_sqrt hD_pos.le
  let σ : ℝ := if 0 < r then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by
    dsimp only [σ]
    split_ifs <;> norm_num
  have hσr_pos : 0 < σ / (2 * r) := by
    dsimp only [σ]
    split_ifs with hpos
    · positivity
    · exact div_pos_of_neg_of_neg (by norm_num) (by linarith [lt_of_le_of_ne (not_lt.mp hpos) hr])
  set x : ℝ := (p - s) / (2 * r)
  set y : ℝ := σ * d / (2 * r)
  have hy_pos : 0 < y := by
    rw [show y = (σ / (2 * r)) * d by dsimp only [y]; ring]
    exact mul_pos hσr_pos hd_pos
  let z0 : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  let z : ℍ := ⟨z0, by simpa [z0] using hy_pos⟩
  refine ⟨z, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply]
  have hden : (r : ℂ) * z0 + (s : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.toGL M) z
  change ((p : ℂ) * z0 + (M 0 1 : ℂ)) / ((r : ℂ) * z0 + (s : ℂ)) = z0
  rw [div_eq_iff hden]
  have hz0_re : z0.re = x := by simp [z0]
  have hz0_im_eq : z0.im = y := by simp [z0]
  have hσd : (σ * d) ^ 2 = 4 - (p + s) ^ 2 := by rw [mul_pow, hσ_sq, one_mul, hd_sq]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, hz0_re, hz0_im_eq]
    dsimp only [x, y]
    field_simp [hr]
    linear_combination -4 * hdet + hσd
  · simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, sub_zero, hz0_re, hz0_im_eq]
    dsimp only [x, y]
    field_simp [hr]
    ring

/-- Any non-scalar parabolic $M \in \mathrm{SL}_2(\mathbb{R})$ ($(\mathrm{tr}\, M)^2 = 4$) is
conjugate in $\mathrm{SL}_2(\mathbb{R})$ to $\begin{pmatrix} \varepsilon & t \\ 0 & \varepsilon
\end{pmatrix}$ with $\varepsilon = \pm 1$ and $t \ne 0$. -/
lemma exists_conj_upperTriangular_of_parabolic {M : SL(2, ℝ)}
    (htr : (M 0 0 + M 1 1) ^ 2 = 4) (hns : M ≠ 1 ∧ M ≠ -1) :
    ∃ (K : SL(2, ℝ)) (ε t : ℝ), (ε = 1 ∨ ε = -1) ∧ t ≠ 0 ∧
      ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![ε, t], ![0, ε]] := by
  set p := M 0 0
  set q := M 0 1
  set r := M 1 0
  set s := M 1 1
  have hdet : p * s - q * r = 1 := sl2_det_entries M
  have hε : p + s = 2 ∨ p + s = -2 := by
    rcases mul_eq_zero.mp (by linarith : (p + s - 2) * (p + s + 2) = 0) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hstep : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → p + s = 2 * ε →
      ∃ (K : SL(2, ℝ)) (t : ℝ), t ≠ 0 ∧
        ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.of ![![ε, t], ![0, ε]] := by
    intro ε hε1 hsum
    have hε2 : ε ^ 2 = 1 := by rcases hε1 with rfl | rfl <;> norm_num
    have hqr : q * r = -(p - ε) ^ 2 := by
      have hs : s = 2 * ε - p := by linarith
      rw [hs] at hdet
      linear_combination -hdet + hε2
    by_cases hr : r = 0
    · have hpε : p = ε := by
        linarith [sq_eq_zero_iff.mp
          (by rw [← neg_eq_zero, ← hqr, hr, mul_zero] : (p - ε) ^ 2 = 0)]
      have hsε : s = ε := by linarith
      have hq : q ≠ 0 := fun hq0 ↦ by
        rcases hε1 with rfl | rfl
        · exact hns.1 (by
            ext i j; fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hpε, hq0, hr, hsε])
        · exact hns.2 (by
            ext i j; fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hpε, hq0, hr, hsε])
      refine ⟨1, q, hq, by ext i j; fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hpε, hr, hsε]⟩
    · let Kmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![p - ε, -(r⁻¹)], ![r, 0]]
      let K : SL(2, ℝ) := ⟨Kmat, by simp [Kmat, Matrix.det_fin_two]; field_simp [hr]⟩
      refine ⟨K, -(r⁻¹), neg_ne_zero.mpr (inv_ne_zero hr), sl2_conj_eq_of_mul_eq M K _ ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [K, Kmat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]
      · change p * (p - ε) + q * r = (p - ε) * ε + -(r⁻¹) * 0
        linear_combination hqr
      · change p * -(r⁻¹) + q * 0 = (p - ε) * -(r⁻¹) + -(r⁻¹) * ε
        ring
      · change r * (p - ε) + s * r = r * ε + 0 * 0
        linear_combination r * hsum
      · change r * -(r⁻¹) + s * 0 = r * -(r⁻¹) + 0 * ε
        ring
  rcases hε with h2 | hm2
  · obtain ⟨K, t, ht, hK⟩ := hstep 1 (Or.inl rfl) (by linarith)
    exact ⟨K, 1, t, Or.inl rfl, ht, hK⟩
  · obtain ⟨K, t, ht, hK⟩ := hstep (-1) (Or.inr rfl) (by linarith)
    exact ⟨K, -1, t, Or.inr rfl, ht, hK⟩

/-- Any hyperbolic $M \in \mathrm{SL}_2(\mathbb{R})$ ($(\mathrm{tr}\, M)^2 > 4$) is conjugate
in $\mathrm{SL}_2(\mathbb{R})$ to a diagonal matrix $\mathrm{diag}(l_1, l_2)$ with
$l_1 > 1$, $l_1 l_2 = 1$ (and in particular $l_1 \ne l_2$). -/
lemma exists_conj_diagonal_of_hyperbolic {M : SL(2, ℝ)}
    (htr : 4 < (M 0 0 + M 1 1) ^ 2) :
    ∃ (K : SL(2, ℝ)) (l₁ l₂ : ℝ), l₁ ≠ l₂ ∧
      ((K⁻¹ * M * K : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![l₁, 0], ![0, l₂]] := by
  set p := M 0 0
  set q := M 0 1
  set r := M 1 0
  set s := M 1 1
  have hdet : p * s - q * r = 1 := sl2_det_entries M
  by_cases hr : r = 0
  · have hps : p * s = 1 := by
      rw [hr, mul_zero, sub_zero] at hdet
      exact hdet
    have hpns : p - s ≠ 0 := fun h0 ↦ by
      have hpeq : p = s := sub_eq_zero.mp h0
      nlinarith
    let Kmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -(q / (p - s))], ![0, 1]]
    let K : SL(2, ℝ) := ⟨Kmat, by simp [Kmat, Matrix.det_fin_two]⟩
    refine ⟨K, p, s, sub_ne_zero.mp hpns, sl2_conj_eq_of_mul_eq M K _ ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [K, Kmat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · change p * 1 + q * 0 = 1 * p + -(q / (p - s)) * 0
      ring
    · change p * -(q / (p - s)) + q * 1 = 1 * 0 + -(q / (p - s)) * s
      field_simp [hpns]
      ring
    · change r * 1 + s * 0 = 0 * p + 1 * 0
      simp [hr]
    · change r * -(q / (p - s)) + s * 1 = 0 * 0 + 1 * s
      simp [hr]
  · have hD_pos : 0 < (p + s) ^ 2 - 4 := by linarith
    set d : ℝ := Real.sqrt ((p + s) ^ 2 - 4)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
    have hd_sq : d ^ 2 = (p + s) ^ 2 - 4 := Real.sq_sqrt hD_pos.le
    set l₁ : ℝ := (p + s + d) / 2
    set l₂ : ℝ := (p + s - d) / 2
    have hne : l₁ ≠ l₂ := fun h0 ↦ hd_pos.ne' (by dsimp only [l₁, l₂] at h0; linarith)
    have hchar1 : l₁ ^ 2 - (p + s) * l₁ + 1 = 0 := by
      dsimp only [l₁]
      linear_combination (1 / 4 : ℝ) * hd_sq
    have hchar2 : l₂ ^ 2 - (p + s) * l₂ + 1 = 0 := by
      dsimp only [l₂]
      linear_combination (1 / 4 : ℝ) * hd_sq
    set D : ℝ := (l₁ - l₂) * r
    have hD_ne : D ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) hr
    let Kmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![l₁ - s, (l₂ - s) / D], ![r, r / D]]
    let K : SL(2, ℝ) := ⟨Kmat, by
      simp only [Kmat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hD_def : D = (l₁ - l₂) * r := rfl
      field_simp [hD_ne]
      linear_combination -hD_def⟩
    refine ⟨K, l₁, l₂, hne, sl2_conj_eq_of_mul_eq M K _ ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [K, Kmat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · change p * (l₁ - s) + q * r = (l₁ - s) * l₁ + (l₂ - s) / D * 0
      linear_combination -hdet - hchar1
    · change p * ((l₂ - s) / D) + q * (r / D) = (l₁ - s) * 0 + (l₂ - s) / D * l₂
      field_simp [hD_ne]
      linear_combination -hdet - hchar2
    · change r * (l₁ - s) + s * r = r * l₁ + r / D * 0
      ring
    · change r * ((l₂ - s) / D) + s * (r / D) = r * 0 + r / D * l₂
      field_simp [hD_ne]
      ring

private def upperHalfPlaneShiftEquiv : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ where
  toFun w := ⟨w.1 + 1, by simpa using w.im_pos⟩
  invFun w := ⟨w.1 - 1, by simpa using w.im_pos⟩
  left_inv w := UpperHalfPlane.ext (by simp)
  right_inv w := UpperHalfPlane.ext (by simp)
  contMDiff_toFun := ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe
    (UpperHalfPlane.contMDiff_coe.add contMDiff_const)
  contMDiff_invFun := ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe
    (UpperHalfPlane.contMDiff_coe.sub contMDiff_const)

private def upperHalfPlaneDilEquiv {μ : ℝ} (hμ : 0 < μ) :
    ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ where
  toFun w := ⟨(μ : ℂ) * w.1, by simpa using mul_pos hμ w.im_pos⟩
  invFun w := ⟨(μ⁻¹ : ℂ) * w.1, by simpa using mul_pos (inv_pos.mpr hμ) w.im_pos⟩
  left_inv w := UpperHalfPlane.ext <| by
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hμ.ne'), one_mul]
  right_inv w := UpperHalfPlane.ext <| by
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hμ.ne'), one_mul]
  contMDiff_toFun := ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe
    (contMDiff_const.mul UpperHalfPlane.contMDiff_coe)
  contMDiff_invFun := ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe
    (contMDiff_const.mul UpperHalfPlane.contMDiff_coe)

/-- Every biholomorphism of `ℍ` intertwining `w ↦ w + 1` with `w ↦ w + 1` is a real horizontal
translation `w ↦ w + r`. -/
lemma psl2R_comm_shift_eq (η : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ)
    (hshift : ∀ w : ℍ, (η ⟨w.1 + 1, by simpa using w.im_pos⟩ : ℂ) = (η w : ℂ) + 1) :
    ∃ r : ℝ, ∀ w : ℍ, (η w : ℂ) = (w : ℂ) + (r : ℂ) := by
  obtain ⟨g, hg, _⟩ := Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane η
  refine QuotientGroup.induction_on g (fun M hM ↦ ?_) hg
  let T : SL(2, ℝ) := ⟨Matrix.of ![![1, 1], ![0, 1]], by simp [Matrix.det_fin_two]⟩
  have hT_smul : ∀ w : ℍ, ((T • w : ℍ) : ℂ) = (w : ℂ) + 1 := fun w ↦ by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply]
    have hT00 : T 0 0 = 1 := rfl
    have hT01 : T 0 1 = 1 := rfl
    have hT10 : T 1 0 = 0 := rfl
    have hT11 : T 1 1 = 1 := rfl
    rw [hT00, hT01, hT10, hT11]
    simp
  have hconj : ((↑M * ↑T : PSL(2, ℝ)) = (↑T * ↑M : PSL(2, ℝ))) := by
    let ψ : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := upperHalfPlaneShiftEquiv.trans η
    have hψ_MT : ∀ w : ℍ, ψ w = ((↑M * ↑T : PSL(2, ℝ)) • w) := fun w ↦ by
      have hTw : upperHalfPlaneShiftEquiv w = (↑T : PSL(2, ℝ)) • w := UpperHalfPlane.ext <| by
        rw [UpperHalfPlane.pslMk_smul, hT_smul w]
        rfl
      change η (upperHalfPlaneShiftEquiv w) = _
      rw [hTw, hM, mul_smul]
    have hψ_TM : ∀ w : ℍ, ψ w = ((↑T * ↑M : PSL(2, ℝ)) • w) := fun w ↦ by
      apply UpperHalfPlane.ext
      change (η ⟨w.1 + 1, by simpa using w.im_pos⟩ : ℂ) = _
      rw [hshift w, hM w, mul_smul]
      simp only [UpperHalfPlane.pslMk_smul, hT_smul]
    exact (Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane ψ).unique hψ_MT hψ_TM
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hconj
  have hM_form : M 1 0 = 0 ∧ M 0 0 = M 1 1 ∧ M 1 1 ≠ 0 := by
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := sl2_det_entries M
    rcases hconj with hpos | hneg
    · have heq : (M * T : SL(2, ℝ)) = T * M := inv_mul_eq_one.mp hpos
      have hmat : (M : Matrix (Fin 2) (Fin 2) ℝ) * T = T * M := congrArg Subtype.val heq
      have h11 := congrFun (congrFun hmat 1) 1
      have h01 := congrFun (congrFun hmat 0) 1
      simp only [T, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h11 h01
      have hr : M 1 0 = 0 := by linarith
      have hp : M 0 0 = M 1 1 := by linarith
      rw [hr, hp, mul_zero, sub_zero] at hdet
      exact ⟨hr, hp, fun hs0 ↦ by rw [hs0, mul_zero] at hdet; norm_num at hdet⟩
    · have heq : (T * M : SL(2, ℝ)) = -(M * T) := by
        simpa [mul_assoc] using congrArg (fun x : SL(2, ℝ) ↦ (M * T) * x) hneg
      have hmat : (T : Matrix (Fin 2) (Fin 2) ℝ) * M = -((M : Matrix (Fin 2) (Fin 2) ℝ) * T) :=
        congrArg Subtype.val heq
      have h10 := congrFun (congrFun hmat 1) 0
      have h11 := congrFun (congrFun hmat 1) 1
      simp only [T, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h10 h11
      have hr : M 1 0 = 0 := by linarith
      have hs : M 1 1 = 0 := by linarith
      rw [hr, hs, mul_zero, mul_zero, sub_self] at hdet
      norm_num at hdet
  refine ⟨M 0 1 / M 1 1, fun w ↦ ?_⟩
  rw [hM w, UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply]
  rw [hM_form.1, hM_form.2.1, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_div]
  have hs_ne : (M 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_form.2.2
  field_simp [hs_ne]

/-- No biholomorphism of `ℍ` intertwines `w ↦ w + 1` with `w ↦ w - 1`. -/
lemma not_biholomorph_upperHalfPlane_intertwine_shift_neg (η : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) :
    ¬ ∀ w : ℍ, (η ⟨w.1 + 1, by simpa using w.im_pos⟩ : ℂ) = (η w : ℂ) - 1 := by
  intro hshift
  obtain ⟨g, hg, _⟩ := Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane η
  refine QuotientGroup.induction_on g (fun M hM ↦ ?_) hg
  let T : SL(2, ℝ) := ⟨Matrix.of ![![1, 1], ![0, 1]], by simp [Matrix.det_fin_two]⟩
  let Tinv : SL(2, ℝ) := ⟨Matrix.of ![![1, -1], ![0, 1]], by simp [Matrix.det_fin_two]⟩
  have hT_smul : ∀ w : ℍ, ((T • w : ℍ) : ℂ) = (w : ℂ) + 1 := fun w ↦ by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply]
    have hT00 : T 0 0 = 1 := rfl
    have hT01 : T 0 1 = 1 := rfl
    have hT10 : T 1 0 = 0 := rfl
    have hT11 : T 1 1 = 1 := rfl
    rw [hT00, hT01, hT10, hT11]
    simp
  have hTinv_smul : ∀ w : ℍ, ((Tinv • w : ℍ) : ℂ) = (w : ℂ) - 1 := fun w ↦ by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply]
    have h00 : Tinv 0 0 = 1 := rfl
    have h01 : Tinv 0 1 = -1 := rfl
    have h10 : Tinv 1 0 = 0 := rfl
    have h11 : Tinv 1 1 = 1 := rfl
    rw [h00, h01, h10, h11]
    simp [sub_eq_add_neg]
  have hconj : ((↑M * ↑T : PSL(2, ℝ)) = (↑Tinv * ↑M : PSL(2, ℝ))) := by
    let ψ : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := upperHalfPlaneShiftEquiv.trans η
    have hψ_MT : ∀ w : ℍ, ψ w = ((↑M * ↑T : PSL(2, ℝ)) • w) := fun w ↦ by
      have hTw : upperHalfPlaneShiftEquiv w = (↑T : PSL(2, ℝ)) • w := UpperHalfPlane.ext <| by
        rw [UpperHalfPlane.pslMk_smul, hT_smul w]
        rfl
      change η (upperHalfPlaneShiftEquiv w) = _
      rw [hTw, hM, mul_smul]
    have hψ_TM : ∀ w : ℍ, ψ w = ((↑Tinv * ↑M : PSL(2, ℝ)) • w) := fun w ↦ by
      apply UpperHalfPlane.ext
      change (η ⟨w.1 + 1, by simpa using w.im_pos⟩ : ℂ) = _
      rw [hshift w, hM w, mul_smul]
      simp only [UpperHalfPlane.pslMk_smul, hTinv_smul]
    exact (Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane ψ).unique hψ_MT hψ_TM
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hconj
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := sl2_det_entries M
  rcases hconj with hpos | hneg
  · have heq : (M * T : SL(2, ℝ)) = Tinv * M := inv_mul_eq_one.mp hpos
    have hmat : (M : Matrix (Fin 2) (Fin 2) ℝ) * T = Tinv * M := congrArg Subtype.val heq
    have h11 := congrFun (congrFun hmat 1) 1
    have h01 := congrFun (congrFun hmat 0) 1
    simp only [T, Tinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h11 h01
    have hr : M 1 0 = 0 := by linarith
    have hp : M 0 0 = -M 1 1 := by linarith
    rw [hr, hp, mul_zero, sub_zero] at hdet
    nlinarith [sq_nonneg (M 1 1)]
  · have heq : (Tinv * M : SL(2, ℝ)) = -(M * T) := by
      simpa [mul_assoc] using congrArg (fun x : SL(2, ℝ) ↦ (M * T) * x) hneg
    have hmat : (Tinv : Matrix (Fin 2) (Fin 2) ℝ) * M =
        -((M : Matrix (Fin 2) (Fin 2) ℝ) * T) := congrArg Subtype.val heq
    have h10 := congrFun (congrFun hmat 1) 0
    have h11 := congrFun (congrFun hmat 1) 1
    simp only [T, Tinv, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h10 h11
    have hr : M 1 0 = 0 := by linarith
    have hs : M 1 1 = 0 := by linarith
    rw [hr, hs, mul_zero, mul_zero, sub_self] at hdet
    norm_num at hdet

/-- Every biholomorphism of `ℍ` commuting with dilation `w ↦ μ * w` (`μ > 1`) is a positive
homothety `w ↦ c * w` (`c > 0`). -/
lemma psl2R_comm_dilation_eq (η : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ) {μ : ℝ} (hμ : 1 < μ)
    (hdil : ∀ w : ℍ, (η ⟨(μ : ℂ) * w.1, by simpa using mul_pos (zero_lt_one.trans hμ) w.im_pos⟩ :
        ℂ) = (μ : ℂ) * (η w : ℂ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℍ, (η w : ℂ) = (c : ℂ) * (w : ℂ) := by
  obtain ⟨g, hg, _⟩ := Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane η
  refine QuotientGroup.induction_on g (fun M hM ↦ ?_) hg
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  set a : ℝ := Real.sqrt μ
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hμ_pos
  have ha_sq : a ^ 2 = μ := Real.sq_sqrt hμ_pos.le
  have ha_gt : 1 < a := by nlinarith [Real.sqrt_nonneg μ]
  have ha_ne_inv : a ≠ a⁻¹ := fun h ↦ by nlinarith [mul_inv_cancel₀ ha_pos.ne']
  let D : SL(2, ℝ) := ⟨Matrix.of ![![a, 0], ![0, a⁻¹]], by
    simp [Matrix.det_fin_two, mul_inv_cancel₀ ha_pos.ne']⟩
  have hD_smul : ∀ w : ℍ, ((D • w : ℍ) : ℂ) = (μ : ℂ) * (w : ℂ) := fun w ↦ by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply]
    have h00 : D 0 0 = a := rfl
    have h01 : D 0 1 = 0 := rfl
    have h10 : D 1 0 = 0 := rfl
    have h11 : D 1 1 = a⁻¹ := rfl
    rw [h00, h01, h10, h11, Complex.ofReal_zero, add_zero, zero_mul, zero_add,
      div_eq_mul_inv, Complex.ofReal_inv, inv_inv, mul_comm ((a : ℂ) * (w : ℂ)) (a : ℂ),
      ← mul_assoc, ← Complex.ofReal_mul, ← sq, ha_sq]
  have hconj : ((↑M * ↑D : PSL(2, ℝ)) = (↑D * ↑M : PSL(2, ℝ))) := by
    let ψ : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ := (upperHalfPlaneDilEquiv hμ_pos).trans η
    have hψ_MD : ∀ w : ℍ, ψ w = ((↑M * ↑D : PSL(2, ℝ)) • w) := fun w ↦ by
      have hDw : upperHalfPlaneDilEquiv hμ_pos w = (↑D : PSL(2, ℝ)) • w := UpperHalfPlane.ext <| by
        rw [UpperHalfPlane.pslMk_smul, hD_smul w]
        rfl
      change η (upperHalfPlaneDilEquiv hμ_pos w) = _
      rw [hDw, hM, mul_smul]
    have hψ_DM : ∀ w : ℍ, ψ w = ((↑D * ↑M : PSL(2, ℝ)) • w) := fun w ↦ by
      apply UpperHalfPlane.ext
      change (η ⟨(μ : ℂ) * w.1, by simpa using mul_pos hμ_pos w.im_pos⟩ : ℂ) = _
      rw [hdil w, hM w, mul_smul]
      simp only [UpperHalfPlane.pslMk_smul, hD_smul]
    exact (Complex.exists_psl2R_smul_eq_of_biholomorph_upperHalfPlane ψ).unique hψ_MD hψ_DM
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hconj
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := sl2_det_entries M
  have hdiag : M 0 1 = 0 ∧ M 1 0 = 0 := by
    rcases hconj with hpos | hneg
    · have heq : (M * D : SL(2, ℝ)) = D * M := inv_mul_eq_one.mp hpos
      have hmat : (M : Matrix (Fin 2) (Fin 2) ℝ) * D = D * M := congrArg Subtype.val heq
      have h01 := congrFun (congrFun hmat 0) 1
      have h10 := congrFun (congrFun hmat 1) 0
      simp only [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h01 h10
      exact ⟨(mul_eq_zero.mp (by linarith : (a⁻¹ - a) * M 0 1 = 0)).resolve_left
        (sub_ne_zero.mpr ha_ne_inv.symm),
        (mul_eq_zero.mp (by linarith : (a - a⁻¹) * M 1 0 = 0)).resolve_left
          (sub_ne_zero.mpr ha_ne_inv)⟩
    · have heq : (D * M : SL(2, ℝ)) = -(M * D) := by
        simpa [mul_assoc] using congrArg (fun x : SL(2, ℝ) ↦ (M * D) * x) hneg
      have hmat : (D : Matrix (Fin 2) (Fin 2) ℝ) * M =
          -((M : Matrix (Fin 2) (Fin 2) ℝ) * D) := congrArg Subtype.val heq
      have h00 := congrFun (congrFun hmat 0) 0
      have h11 := congrFun (congrFun hmat 1) 1
      simp only [D, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h00 h11
      have hp0 : M 0 0 = 0 := (mul_eq_zero.mp (by linarith : a * M 0 0 = 0)).resolve_left ha_pos.ne'
      have hs0 : M 1 1 = 0 :=
        (mul_eq_zero.mp (by linarith : a⁻¹ * M 1 1 = 0)).resolve_left (inv_pos.mpr ha_pos).ne'
      have h01 := congrFun (congrFun hmat 0) 1
      have h10 := congrFun (congrFun hmat 1) 0
      simp only [D, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h01 h10
      have hq0 : M 0 1 = 0 :=
        (mul_eq_zero.mp (by linarith : (a + a⁻¹) * M 0 1 = 0)).resolve_left (by positivity)
      rw [hp0, hs0, hq0, mul_zero, zero_mul, sub_self] at hdet
      norm_num at hdet
  have hprod : M 0 0 * M 1 1 = 1 := by
    rw [hdiag.1, hdiag.2, mul_zero, sub_zero] at hdet
    exact hdet
  have hs_ne : M 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have hratio_pos : 0 < M 0 0 / M 1 1 := by
    rw [show M 0 0 / M 1 1 = 1 / (M 1 1) ^ 2 by field_simp [hs_ne]; linarith]
    positivity
  refine ⟨M 0 0 / M 1 1, hratio_pos, fun w ↦ ?_⟩
  rw [hM w, UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply]
  rw [hdiag.1, hdiag.2, Complex.ofReal_zero, add_zero, zero_mul, zero_add, Complex.ofReal_div]
  ring

end SL2Conjugation

end Papers.arxiv_2311_04134

end

