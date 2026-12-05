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

public import Papers.arxiv_2311_04134.HolomorphicModelExistence
public import Papers.arxiv_2311_04134.ModelUniformization

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Rotation
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Model Converse Helpers and Parabolic Converse Arguments (`arXiv:2311.04134`)

This module provides the Schwarz–Pick pullback tools and parabolic converse arguments for Theorem
`\label{Thm:model}` in `main.tex` (§2.4, lines 452–469):

1. **Hyperbolic distance & biholomorphism helpers**: `unitDisc_to_uhp_dist_le`,
   `uhp_to_unitDisc_dist_le`, `uhp_dist_add_real`, `uhp_dist_mul_pos`, `unitDiscMoebiusBiholomorph`,
   `sl2Biholomorph`, `uhpScaleShiftEquiv`, `uhpNegScaleShiftEquiv`, `pullback_holomorphicModel`,
   `deriv_eq_mul_of_intertwine_unitDisc`, and `disc_biholomorph_apply_eq_rot_mul`.
2. **Parabolic converse classification**:
   - `(ℂ, h, z + 1)` implies parabolic of zero hyperbolic step
     (`isZeroHyperbolicStep_of_model_complex`),
   - `(S_I, h, z + 1)` for proper unbounded open intervals `I ⊂ ℝ` implies parabolic of positive
     hyperbolic step (`isParabolic_posStep_of_model_ioi`, `isParabolic_posStep_of_model_iio`).

## Source correspondence

Supports `main.tex` (`arXiv:2311.04134`), Section 2.4
(`\label{Thm:model}`, lines 452–469).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold MatrixGroups UpperHalfPlane

/-! ### Hyperbolic Distance, Biholomorphisms, and Pullback Helpers -/

section ConverseHelpers

lemma mdifferentiable_coe_unitDisc {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace ℂ M₀]
    {f : M₀ → unitDisc} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : M₀ ↦ (f z : ℂ)) := fun z ↦ by
  have : Nonempty unitDisc := nonempty_unitDisc
  have hv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : unitDisc → ℂ) (f z) :=
    ((contMDiff_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal).of_le
      (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero (f z)
  exact hv.comp z (hf z)

lemma uhp_dist_add_real (x : ℝ) {u v u₁ v₁ : ℍ}
    (hu₁ : (u₁ : ℂ) = (u : ℂ) + (x : ℂ)) (hv₁ : (v₁ : ℂ) = (v : ℂ) + (x : ℂ)) :
    dist u₁ v₁ = dist u v := by
  have hdist : dist (u₁ : ℂ) (v₁ : ℂ) = dist (u : ℂ) (v : ℂ) := by
    rw [hu₁, hv₁]
    simp [Complex.dist_eq]
  have him_u : u₁.im = u.im := by
    change (u₁ : ℂ).im = (u : ℂ).im
    rw [hu₁]; simp
  have him_v : v₁.im = v.im := by
    change (v₁ : ℂ).im = (v : ℂ).im
    rw [hv₁]; simp
  rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq, hdist, him_u, him_v]

lemma uhp_dist_mul_pos {y : ℝ} (hy : 0 < y) {u v u₁ v₁ : ℍ}
    (hu₁ : (u₁ : ℂ) = (y : ℂ) * (u : ℂ)) (hv₁ : (v₁ : ℂ) = (y : ℂ) * (v : ℂ)) :
    dist u₁ v₁ = dist u v := by
  have him_u : u₁.im = y * u.im := by
    change (u₁ : ℂ).im = y * (u : ℂ).im
    rw [hu₁]; simp
  have him_v : v₁.im = y * v.im := by
    change (v₁ : ℂ).im = y * (v : ℂ).im
    rw [hv₁]; simp
  have hdist : dist (u₁ : ℂ) (v₁ : ℂ) = y * dist (u : ℂ) (v : ℂ) := by
    rw [hu₁, hv₁, Complex.dist_eq, Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hy.le]
  rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq, him_u, him_v, hdist]
  congr 2
  rw [show y * u.im * (y * v.im) = y ^ 2 * (u.im * v.im) by ring,
    Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]
  field_simp [hy.ne']

lemma unitDisc_to_uhp_dist_le {f : unitDisc → ℍ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (z₁ z₂ : unitDisc) :
    dist (f z₁) (f z₂) ≤ 2 * TauCeti.hyperbolicDist (z₁ : ℂ) (z₂ : ℂ) := by
  let gFun : unitDisc → ℂ := fun z ↦ cayleyInvAt 1 (f z : ℂ)
  have hg_maps : MapsTo (discToComplexFun gFun) unitDisc unitDisc := fun z hz ↦ by
    rw [discToComplexFun_apply_of_mem gFun hz]
    exact (bijOn_cayleyInvAt (τ := 1) norm_one).mapsTo (f ⟨z, hz⟩).im_pos
  have hg_diff : DifferentiableOn ℂ (discToComplexFun gFun) unitDisc := by
    have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) gFun := fun z ↦ by
      have hf' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℍ ↦ (w : ℂ)) (f z) :=
        (UpperHalfPlane.contMDiff_coe.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable
          one_ne_zero (f z)
      have hc : DifferentiableAt ℂ (cayleyInvAt 1) (f z : ℂ) :=
        (differentiableOn_cayleyInvAt 1).differentiableAt
          (isOpen_upperHalfPlaneSet.mem_nhds (f z).im_pos)
      exact (mdifferentiableAt_iff_differentiableAt.mpr hc).comp z (hf'.comp z (hf z))
    exact differentiableOn_discToComplexFun_of_mdifferentiable hmd
  have hsp := TauCeti.hyperbolicDist_map_le hg_diff hg_maps z₁.2 z₂.2
  have h1 : discToComplexFun gFun z₁ = cayleyInvAt 1 (f z₁ : ℂ) :=
    discToComplexFun_apply gFun z₁
  have h2 : discToComplexFun gFun z₂ = cayleyInvAt 1 (f z₂ : ℂ) :=
    discToComplexFun_apply gFun z₂
  have hc1 : cayleyAt 1 (cayleyInvAt 1 (f z₁ : ℂ)) = (f z₁ : ℂ) :=
    cayleyAt_cayleyInvAt norm_one
      (TauCeti.add_I_ne_zero_of_im_nonneg (f z₁).im_pos.le)
  have hc2 : cayleyAt 1 (cayleyInvAt 1 (f z₂ : ℂ)) = (f z₂ : ℂ) :=
    cayleyAt_cayleyInvAt norm_one
      (TauCeti.add_I_ne_zero_of_im_nonneg (f z₂).im_pos.le)
  have hfz1 : (⟨cayleyAt 1 (cayleyInvAt 1 (f z₁ : ℂ)),
      (bijOn_cayleyAt (τ := 1) norm_one).mapsTo
        ((bijOn_cayleyInvAt (τ := 1) norm_one).mapsTo (f z₁).im_pos)⟩ : ℍ) = f z₁ :=
    UpperHalfPlane.ext hc1
  have hfz2 : (⟨cayleyAt 1 (cayleyInvAt 1 (f z₂ : ℂ)),
      (bijOn_cayleyAt (τ := 1) norm_one).mapsTo
        ((bijOn_cayleyInvAt (τ := 1) norm_one).mapsTo (f z₂).im_pos)⟩ : ℍ) = f z₂ :=
    UpperHalfPlane.ext hc2
  rw [← hfz1, ← hfz2,
    dist_upperHalfPlane_cayleyAt (τ := 1) norm_one
      ((bijOn_cayleyInvAt (τ := 1) norm_one).mapsTo (f z₁).im_pos)
      ((bijOn_cayleyInvAt (τ := 1) norm_one).mapsTo (f z₂).im_pos)]
  rw [h1, h2] at hsp
  linarith

lemma uhp_to_unitDisc_dist_le {g : ℍ → unitDisc}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (u v : ℍ) :
    2 * TauCeti.hyperbolicDist (g u : ℂ) (g v : ℂ) ≤ dist u v := by
  let f : ℍ → ℍ := fun w ↦
    ⟨cayleyAt 1 (g w : ℂ), (bijOn_cayleyAt (τ := 1) norm_one).mapsTo (g w).2⟩
  have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
    have : IsManifold 𝓘(ℂ) 1 ℍ := inferInstance
    have hcm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
      refine ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe ?_
      refine MDifferentiable.contMDiff fun w ↦ ?_
      have hg_c : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x : ℍ ↦ (g x : ℂ)) w :=
        mdifferentiable_coe_unitDisc hg w
      have hc : DifferentiableAt ℂ (cayleyAt 1) (g w : ℂ) :=
        (differentiableOn_cayleyAt (τ := 1) norm_one).differentiableAt
          (isOpen_unitDisc.mem_nhds (g w).2)
      change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (cayleyAt 1 ∘ fun x : ℍ ↦ (g x : ℂ)) w
      exact (mdifferentiableAt_iff_differentiableAt.mpr hc).comp w hg_c
    exact hcm.mdifferentiable (by simp)
  have hsp := Fuchsian.dist_map_le_of_mdifferentiable hf u v
  rwa [dist_upperHalfPlane_cayleyAt (τ := 1) norm_one (g u).2 (g v).2] at hsp

/-- Unit-disc Möbius automorphism `z ↦ (z - a) / (1 - conj a * z)` for `‖a‖ < 1`. -/
@[expose] def unitDiscMoebiusBiholomorph {a : ℂ} (ha : ‖a‖ < 1) :
    unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc where
  toFun z := ⟨(z.1 - a) / (1 - starRingEnd ℂ a * z.1),
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha z.2⟩
  invFun z := ⟨(z.1 - (-a)) / (1 - starRingEnd ℂ (-a) * z.1),
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using ha) z.2⟩
  left_inv z := Subtype.ext (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha z.2)
  right_inv z := Subtype.ext <| by
    simpa [neg_neg] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one
      (a := -a) (by simpa using ha) z.2
  contMDiff_toFun := by
    have : Nonempty unitDisc := nonempty_unitDisc
    refine ContMDiff.of_comp_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal ?_
    exact MDifferentiable.contMDiff (mdifferentiable_unitDisc_of_differentiableOn
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha))
  contMDiff_invFun := by
    have : Nonempty unitDisc := nonempty_unitDisc
    refine ContMDiff.of_comp_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal ?_
    exact MDifferentiable.contMDiff (mdifferentiable_unitDisc_of_differentiableOn
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -a)
        (by simpa using ha)))

@[simp, grind =]
lemma unitDiscMoebiusBiholomorph_apply {a : ℂ} (ha : ‖a‖ < 1) (z : unitDisc) :
    (unitDiscMoebiusBiholomorph ha z : ℂ) = (z.1 - a) / (1 - starRingEnd ℂ a * z.1) := rfl

/-- Action of `K : SL(2, ℝ)` on `ℍ` packaged as a complex-analytic biholomorphism. -/
@[expose] def sl2Biholomorph (K : SL(2, ℝ)) : ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℍ where
  toFun z := K • z
  invFun z := K⁻¹ • z
  left_inv z := inv_smul_smul K z
  right_inv z := smul_inv_smul K z
  contMDiff_toFun := by
    refine ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe ?_
    refine MDifferentiable.contMDiff fun z ↦ ?_
    have hnum_den : DifferentiableOn ℂ
        (fun w : ℂ ↦ ((K 0 0 : ℂ) * w + (K 0 1 : ℂ)) / ((K 1 0 : ℂ) * w + (K 1 1 : ℂ)))
        upperHalfPlaneSet := by
      refine (((differentiableOn_const _).mul differentiableOn_id).add
        (differentiableOn_const _)).div
        (((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _))
        fun w hw ↦ UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.toGL K) ⟨w, hw⟩
    have hcoe : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u : ℍ ↦ (u : ℂ)) z :=
      (UpperHalfPlane.contMDiff_coe.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable
        one_ne_zero z
    have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        ((fun w : ℂ ↦ ((K 0 0 : ℂ) * w + (K 0 1 : ℂ)) /
          ((K 1 0 : ℂ) * w + (K 1 1 : ℂ))) ∘ (fun u : ℍ ↦ (u : ℂ))) z :=
      (mdifferentiableAt_iff_differentiableAt.mpr
        (hnum_den.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))).comp z hcoe
    refine hc.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    change (((K • u : ℍ) : ℂ)) = _
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply]
    rfl
  contMDiff_invFun := by
    refine ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe ?_
    refine MDifferentiable.contMDiff fun z ↦ ?_
    have hnum_den : DifferentiableOn ℂ
        (fun w : ℂ ↦
          (((K⁻¹ : SL(2, ℝ)) 0 0 : ℂ) * w + ((K⁻¹ : SL(2, ℝ)) 0 1 : ℂ)) /
          (((K⁻¹ : SL(2, ℝ)) 1 0 : ℂ) * w + ((K⁻¹ : SL(2, ℝ)) 1 1 : ℂ)))
        upperHalfPlaneSet := by
      refine (((differentiableOn_const _).mul differentiableOn_id).add
        (differentiableOn_const _)).div
        (((differentiableOn_const _).mul differentiableOn_id).add (differentiableOn_const _))
        fun w hw ↦ UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.toGL K⁻¹) ⟨w, hw⟩
    have hcoe : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun u : ℍ ↦ (u : ℂ)) z :=
      (UpperHalfPlane.contMDiff_coe.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable
        one_ne_zero z
    have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        ((fun w : ℂ ↦
          (((K⁻¹ : SL(2, ℝ)) 0 0 : ℂ) * w + ((K⁻¹ : SL(2, ℝ)) 0 1 : ℂ)) /
          (((K⁻¹ : SL(2, ℝ)) 1 0 : ℂ) * w + ((K⁻¹ : SL(2, ℝ)) 1 1 : ℂ))) ∘
          (fun u : ℍ ↦ (u : ℂ))) z :=
      (mdifferentiableAt_iff_differentiableAt.mpr
        (hnum_den.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos))).comp z hcoe
    refine hc.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    change (((K⁻¹ • u : ℍ) : ℂ)) = _
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply]
    rfl

private def uhpScaleMat {s : ℝ} (hs : 0 < s) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1 / Real.sqrt s, 0], ![0, Real.sqrt s]], by
    have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    simp [Matrix.det_fin_two]
    field_simp [hsq]⟩

/-- Scaling biholomorphism `ℍ ≃ₘ^ω S_{(0, ∞)}` multiplying by `s⁻¹` (`0 < s`). -/
def uhpScaleShiftEquiv {s : ℝ} (hs : 0 < s) :
    ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi :=
  (sl2Biholomorph (uhpScaleMat hs)).trans horizStripIoiZeroEquivUpperHalfPlane.symm

lemma uhpScaleShiftEquiv_apply {s : ℝ} (hs : 0 < s) (w : ℍ) :
    (uhpScaleShiftEquiv hs w : ℂ) = ((s⁻¹ : ℝ) : ℂ) * (w : ℂ) := by
  change ((uhpScaleMat hs • w : ℍ) : ℂ) = _
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply, uhpScaleMat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, add_zero, zero_mul, zero_add]
  have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  push_cast
  have hsqrt : (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]
  field_simp [Complex.ofReal_ne_zero.mpr hsq, Complex.ofReal_ne_zero.mpr hs.ne']
  linear_combination (w : ℂ) * hsqrt.symm

/-- Scaling-reflection biholomorphism `ℍ ≃ₘ^ω S_{(-∞, 0)}` multiplying by `s⁻¹` (`s < 0`). -/
def uhpNegScaleShiftEquiv {s : ℝ} (hs : s < 0) :
    ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ horizStripOpen (Iio (0 : ℝ)) isOpen_Iio :=
  (uhpScaleShiftEquiv (neg_pos.mpr hs)).trans
    (horizStripIoiZeroEquivUpperHalfPlane.trans horizStripIioZeroEquivUpperHalfPlane.symm)

lemma uhpNegScaleShiftEquiv_apply {s : ℝ} (hs : s < 0) (w : ℍ) :
    (uhpNegScaleShiftEquiv hs w : ℂ) = ((s⁻¹ : ℝ) : ℂ) * (w : ℂ) := by
  change -((uhpScaleShiftEquiv (neg_pos.mpr hs) w : ℂ)) = _
  rw [uhpScaleShiftEquiv_apply (neg_pos.mpr hs) w]
  push_cast
  ring

private def horizStripIoiToIoiZero (a : ℝ) :
    horizStripOpen (Ioi a) isOpen_Ioi ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi :=
  opensBiholomorph (f := fun w ↦ w - (a : ℂ) * I) (g := fun w ↦ w + (a : ℂ) * I)
    (differentiableOn_id.sub (differentiableOn_const _))
    (differentiableOn_id.add (differentiableOn_const _))
    (fun w hw ↦ by
      change 0 < (w - (a : ℂ) * I).im
      simpa [sub_im] using sub_pos.mpr hw)
    (fun w hw ↦ by
      change a < (w + (a : ℂ) * I).im
      simpa [add_im] using lt_add_of_pos_left a hw)
    (fun w _ ↦ sub_add_cancel w _)
    (fun w _ ↦ add_sub_cancel_right w _)

private def horizStripIioToIioZero (b : ℝ) :
    horizStripOpen (Iio b) isOpen_Iio ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ horizStripOpen (Iio (0 : ℝ)) isOpen_Iio :=
  opensBiholomorph (f := fun w ↦ w - (b : ℂ) * I) (g := fun w ↦ w + (b : ℂ) * I)
    (differentiableOn_id.sub (differentiableOn_const _))
    (differentiableOn_id.add (differentiableOn_const _))
    (fun w hw ↦ by
      change (w - (b : ℂ) * I).im < 0
      simpa [sub_im] using sub_neg.mpr hw)
    (fun w hw ↦ by
      change (w + (b : ℂ) * I).im < b
      simpa [add_im] using add_lt_of_neg_right b hw)
    (fun w _ ↦ sub_add_cancel w _)
    (fun w _ ↦ add_sub_cancel_right w _)

lemma deriv_discToComplexFun_ne_zero {h : unitDisc → ℂ}
    (hh_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh_inj : Function.Injective h) (z : unitDisc) :
    deriv (discToComplexFun h) z ≠ 0 := by
  have hOn := differentiableOn_discToComplexFun_of_mdifferentiable hh_diff
  have hinj : Set.InjOn (discToComplexFun h) unitDisc := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
    rw [discToComplexFun_apply_of_mem h hz₁, discToComplexFun_apply_of_mem h hz₂] at hEq
    exact congrArg Subtype.val (hh_inj hEq)
  exact TauCeti.deriv_ne_zero_of_injOn hOn isOpen_unitDisc hinj z.2

lemma deriv_eq_mul_of_intertwine_unitDisc {φ : UnivalentSelfMap unitDisc}
    {h : unitDisc → ℂ} (hh_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh_inj : Function.Injective h)
    {τ : unitDisc} (hτ : φ τ = τ) {μ : ℂ} (hint : ∀ z : unitDisc, h (φ z) = μ * h z) :
    deriv φ.toComplexFun τ = μ := by
  have hh_c : DifferentiableOn ℂ (discToComplexFun h) unitDisc :=
    differentiableOn_discToComplexFun_of_mdifferentiable hh_diff
  have hne : deriv (discToComplexFun h) τ ≠ 0 := deriv_discToComplexFun_ne_zero hh_diff hh_inj τ
  have hcomp_eq : (fun z : ℂ ↦ discToComplexFun h (φ.toComplexFun z)) =ᶠ[𝓝 (τ : ℂ)]
      fun z : ℂ ↦ μ * discToComplexFun h z := by
    filter_upwards [isOpen_unitDisc.mem_nhds τ.2] with z hz
    let zd : unitDisc := ⟨z, hz⟩
    rw [φ.toComplexFun_apply_of_mem hz, discToComplexFun_apply, hint zd,
      discToComplexFun_apply_of_mem _ hz]
  have h1 : HasDerivAt (fun z : ℂ ↦ discToComplexFun h (φ.toComplexFun z))
      (deriv (discToComplexFun h) (φ τ : ℂ) * deriv φ.toComplexFun τ) τ := by
    have ha : HasDerivAt (discToComplexFun h)
        (deriv (discToComplexFun h) (φ τ : ℂ)) (φ.toComplexFun τ) := by
      rw [φ.toComplexFun_apply]
      exact (hh_c.differentiableAt (isOpen_unitDisc.mem_nhds (φ τ).2)).hasDerivAt
    have hb : HasDerivAt φ.toComplexFun (deriv φ.toComplexFun τ) τ :=
      (φ.differentiableOn_toComplexFun.differentiableAt
        (isOpen_unitDisc.mem_nhds τ.2)).hasDerivAt
    exact HasDerivAt.comp (τ : ℂ) ha hb
  have h2 : HasDerivAt (fun z : ℂ ↦ μ * discToComplexFun h z)
      (μ * deriv (discToComplexFun h) τ) τ :=
    (hh_c.differentiableAt (isOpen_unitDisc.mem_nhds τ.2)).hasDerivAt.const_mul μ
  have hd_eq : deriv (discToComplexFun h) (φ τ : ℂ) * deriv φ.toComplexFun τ =
      μ * deriv (discToComplexFun h) τ := by
    have hd := (h1.congr_of_eventuallyEq hcomp_eq.symm).deriv
    exact hd.symm.trans h2.deriv
  rw [hτ] at hd_eq
  exact mul_right_cancel₀ hne (by linear_combination hd_eq)

lemma disc_biholomorph_apply_eq_rot_mul {e : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc}
    (he0 : e ⟨0, zero_mem_unitDisc⟩ = ⟨0, zero_mem_unitDisc⟩) :
    let g := discToComplexFun (fun z ↦ (e z : ℂ))
    ‖deriv g 0‖ = 1 ∧ ∀ z : unitDisc, (e z : ℂ) = deriv g 0 * (z : ℂ) := by
  intro g
  let ginv := discToComplexFun (fun z ↦ (e.symm z : ℂ))
  have hg_diff : DifferentiableOn ℂ g unitDisc :=
    differentiableOn_discToComplexFun_of_mdifferentiable
      (mdifferentiable_coe_unitDisc (mdifferentiable_biholomorph e))
  have hginv_diff : DifferentiableOn ℂ ginv unitDisc :=
    differentiableOn_discToComplexFun_of_mdifferentiable
      (mdifferentiable_coe_unitDisc (mdifferentiable_biholomorph e.symm))
  have hg_maps : MapsTo g unitDisc unitDisc := fun z hz ↦ by
    dsimp only [g]; rw [discToComplexFun_apply_of_mem _ hz]; exact (e ⟨z, hz⟩).2
  have hginv_maps : MapsTo ginv unitDisc unitDisc := fun z hz ↦ by
    dsimp only [ginv]; rw [discToComplexFun_apply_of_mem _ hz]; exact (e.symm ⟨z, hz⟩).2
  have hleft : ∀ z ∈ unitDisc, ginv (g z) = z := fun z hz ↦ by
    dsimp only [g, ginv]
    rw [discToComplexFun_apply_of_mem _ hz, discToComplexFun_apply_of_mem _ (e ⟨z, hz⟩).2]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
  have hg0 : g 0 = 0 := by
    change discToComplexFun (fun z ↦ (e z : ℂ)) ((⟨0, zero_mem_unitDisc⟩ : unitDisc) : ℂ) = 0
    rw [discToComplexFun_apply, he0]
  obtain ⟨hnorm, hEq⟩ := TauCeti.eqOn_deriv_zero_mul_of_leftInvOn_ball_of_map_zero
    hg_diff hginv_diff hg_maps hginv_maps hleft hg0
  refine ⟨hnorm, fun z ↦ ?_⟩
  have hz := hEq z.2
  simpa only [g, discToComplexFun_apply] using hz

lemma pullback_holomorphicModel {φ : UnivalentSelfMap unitDisc}
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {h : unitDisc → S} {α : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S} (hM : IsHolomorphicModel φ S h α)
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace ℂ M₀]
    {f : M₀ → S} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hsub : ∀ u : M₀, f u ∈ Set.range h) :
    ∃ g : M₀ → unitDisc, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ ∀ u : M₀, h (g u) = f u := by
  have : Nonempty unitDisc := nonempty_unitDisc
  let e : unitDisc ≃ₜ (Set.range h) :=
    hM.isOpenEmbedding_h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rfl)
  let g : M₀ → unitDisc := fun u ↦ e.symm ⟨f u, hsub u⟩
  have hg_spec : ∀ u : M₀, h (g u) = f u := fun u ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨f u, hsub u⟩)
  have hg_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := fun u ↦ by
    have hloc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Function.invFun h) (f u) :=
      (mdifferentiableOn_invFun_of_injective hM.mdifferentiable_h hM.injective_h).mdifferentiableAt
        (hM.isOpen_range_h.mem_nhds (hsub u))
    have hcomp := hloc.comp u (hf u)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
    change Function.invFun h (f v) = g v
    rw [← hg_spec v]
    exact Function.leftInverse_invFun hM.injective_h (g v)
  exact ⟨g, hg_mdiff, hg_spec⟩

lemma horizStripShift_iterate (I : Set ℝ) (hI : IsOpen I) (r : ℝ) (k : ℕ)
    (w : horizStripOpen I hI) :
    ((horizStripShift I hI r)^[k] w : ℂ) = w.1 + (k : ℂ) * (r : ℂ) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (horizStripShift I hI r w), horizStripShift_apply]
    push_cast; ring

lemma complexShiftBiholomorph_iterate (c : ℂ) (k : ℕ) (w : ℂ) :
    (complexShiftBiholomorph c)^[k] w = w + (k : ℂ) * c := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, complexShiftBiholomorph_apply, ih (w + c)]
    push_cast; ring

lemma isNonElliptic_of_model_horizStripShift {φ : UnivalentSelfMap unitDisc}
    {I : Set ℝ} {hI : IsOpen I} {h : unitDisc → horizStripOpen I hI}
    (hM : IsHolomorphicModel φ (horizStripOpen I hI) h (horizStripShift I hI 1)) :
    HolSelfMap.IsNonElliptic φ.toHolMap := by
  rw [HolSelfMap.isNonElliptic_iff_forall_ne]
  intro z hz
  have h1 := hM.intertwine z
  have hz' : φ z = z := Subtype.ext (congrArg Subtype.val hz)
  rw [hz'] at h1
  have h2 := congrArg (fun x : horizStripOpen I hI ↦ (x : ℂ)) h1
  rw [horizStripShift_apply, Complex.ofReal_one] at h2
  have h0 : (1 : ℂ) = 0 := by linear_combination -h2
  exact one_ne_zero h0

lemma isNonElliptic_of_model_complexShift {φ : UnivalentSelfMap unitDisc}
    {h : unitDisc → ℂ} (hM : IsHolomorphicModel φ ℂ h (complexShiftBiholomorph 1)) :
    HolSelfMap.IsNonElliptic φ.toHolMap := by
  rw [HolSelfMap.isNonElliptic_iff_forall_ne]
  intro z hz
  have h1 := hM.intertwine z
  have hz' : φ z = z := Subtype.ext (congrArg Subtype.val hz)
  rw [hz'] at h1
  rw [complexShiftBiholomorph_apply] at h1
  have h0 : (1 : ℂ) = 0 := by linear_combination -h1
  exact one_ne_zero h0

lemma tendsto_artanh_inv_mul_two :
    Tendsto (fun t : ℝ ↦ 2 * Real.artanh (t⁻¹)) atTop (𝓝 0) := by
  have hcont : ContinuousAt Real.artanh 0 := Real.continuousAt_artanh (by norm_num)
  simpa [Real.artanh_zero] using (hcont.tendsto.comp tendsto_inv_atTop_zero).const_mul 2

end ConverseHelpers

/-! ### Converse Parabolic Classification (`Thm:model` (4)–(5)) -/

section ParabolicConverse

/-- Converse of Theorem `\label{Thm:model}` (5): `(ℂ, h, z + 1)` implies parabolic of zero
hyperbolic step. -/
lemma isZeroHyperbolicStep_of_model_complex {φ : UnivalentSelfMap unitDisc}
    {h : unitDisc → ℂ} (hM : IsHolomorphicModel φ ℂ h (complexShiftBiholomorph 1)) :
    HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap := by
  have hφ : HolSelfMap.IsNonElliptic φ.toHolMap := isNonElliptic_of_model_complexShift hM
  let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
  have hstep0 : HolSelfMap.hyperbolicStep φ.toHolMap z₀ = 0 := by
    refine le_antisymm ?_ (HolSelfMap.hyperbolicStep_nonneg φ.toHolMap z₀)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨R, hRε, hR1⟩ := ((tendsto_artanh_inv_mul_two.eventually (gt_mem_nhds hε)).and
      (eventually_gt_atTop (1 : ℝ))).exists
    obtain ⟨N, hN⟩ := hM.exists_iterate_mapsTo_range_h_of_isCompact
      (isCompact_closedBall (h z₀) R)
    have hK_sub : ∀ u : unitDisc, h z₀ + (N : ℂ) + (R : ℂ) * (u : ℂ) ∈ Set.range h := by
      intro u
      have huK : h z₀ + (R : ℂ) * (u : ℂ) ∈ closedBall (h z₀) R := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (zero_lt_one.trans hR1).le]
        exact mul_le_of_le_one_right (zero_lt_one.trans hR1).le (mem_unitDisc_iff.mp u.2).le
      have him := hN N le_rfl huK
      rw [complexShiftBiholomorph_iterate] at him
      simpa only [mul_one, add_assoc, add_comm ((R : ℂ) * (u : ℂ)) (N : ℂ)] using him
    have hf_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
        (fun u : unitDisc ↦ h z₀ + (N : ℂ) + (R : ℂ) * (u : ℂ)) := by
      have : Nonempty unitDisc := nonempty_unitDisc
      have hval : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : unitDisc → ℂ) :=
        ((contMDiff_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal).of_le
          (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
      exact (mdifferentiable_const.add mdifferentiable_const).add (mdifferentiable_const.mul hval)
    obtain ⟨f, hf_diff_m, hf_spec⟩ := pullback_holomorphicModel hM hf_mdiff hK_sub
    have hf_diff : DifferentiableOn ℂ (discToComplexFun (fun u ↦ (f u : ℂ))) unitDisc :=
      differentiableOn_discToComplexFun_of_mdifferentiable
        (mdifferentiable_coe_unitDisc hf_diff_m)
    have hf_maps : MapsTo (discToComplexFun (fun u ↦ (f u : ℂ))) unitDisc unitDisc :=
      fun u hu ↦ by rw [discToComplexFun_apply_of_mem _ hu]; exact (f ⟨u, hu⟩).2
    have huR : (R⁻¹ : ℂ) ∈ unitDisc := by
      rw [mem_unitDisc_iff, _root_.norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (zero_lt_one.trans hR1).le]
      exact inv_lt_one_of_one_lt₀ hR1
    let u₁ : unitDisc := ⟨(R⁻¹ : ℂ), huR⟩
    let u₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
    have hf0 : f u₀ = φ^[N] z₀ := hM.injective_h <| by
      rw [hf_spec u₀, hM.intertwine_iterate N z₀, complexShiftBiholomorph_iterate]
      simp [u₀]
    have hf1 : f u₁ = φ^[N + 1] z₀ := hM.injective_h <| by
      rw [hf_spec u₁, hM.intertwine_iterate (N + 1) z₀, complexShiftBiholomorph_iterate]
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hR1).ne'
      simp only [u₁, mul_one, Nat.cast_add, Nat.cast_one]
      rw [mul_inv_cancel₀ hR0]
      ring
    have hsp := TauCeti.hyperbolicDist_map_le hf_diff hf_maps huR zero_mem_unitDisc
    rw [discToComplexFun_apply_of_mem _ huR, discToComplexFun_apply_of_mem _ zero_mem_unitDisc,
      show (⟨(R⁻¹ : ℂ), huR⟩ : unitDisc) = u₁ from rfl,
      show (⟨0, zero_mem_unitDisc⟩ : unitDisc) = u₀ from rfl,
      hf1, hf0, TauCeti.hyperbolicDist_zero_right] at hsp
    have hnorm_u₁ : ‖(R⁻¹ : ℂ)‖ = R⁻¹ := by
      rw [_root_.norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hR1).le]
    rw [hnorm_u₁] at hsp
    calc HolSelfMap.hyperbolicStep φ.toHolMap z₀
        ≤ 2 * TauCeti.hyperbolicDist ((φ^[N + 1] z₀ : unitDisc) : ℂ)
            ((φ^[N] z₀ : unitDisc) : ℂ) := by
          simpa using HolSelfMap.hyperbolicStep_le_iterate φ.toHolMap z₀ N
      _ ≤ 2 * Real.artanh (R⁻¹) := by linarith
      _ ≤ ε := hRε.le
  have hzs : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap :=
    ⟨hφ, fun z ↦ HolSelfMap.hyperbolicStep_eq_zero_of_exists hφ hstep0 z⟩
  refine ⟨?_, hzs⟩
  rcases hφ.hyperbolic_or_parabolic.1 with hhyp | hpar
  · exact absurd (hzs.2 z₀) (hhyp.isPositiveHyperbolicStep.2 z₀).ne'
  · exact hpar

private lemma isParabolic_of_model_horizStrip_contains_balls {φ : UnivalentSelfMap unitDisc}
    {I : Set ℝ} {hI : IsOpen I} {h : unitDisc → horizStripOpen I hI}
    (hM : IsHolomorphicModel φ (horizStripOpen I hI) h (horizStripShift I hI 1))
    (hballs : ∀ R : ℝ, 1 < R → ∃ c₀ : ℂ, closedBall c₀ R ⊆ horizStrip I) :
    HolSelfMap.IsParabolic φ.toHolMap := by
  have hφ : HolSelfMap.IsNonElliptic φ.toHolMap := isNonElliptic_of_model_horizStripShift hM
  have hlog_nonpos : -Real.log (HolSelfMap.multiplier φ.toHolMap).re ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨R, hRε, hR1⟩ := ((tendsto_artanh_inv_mul_two.eventually (gt_mem_nhds hε)).and
      (eventually_gt_atTop (1 : ℝ))).exists
    obtain ⟨c₀, hc₀⟩ := hballs R hR1
    let K : Set (horizStripOpen I hI) := Subtype.val ⁻¹' closedBall c₀ R
    have hK_cpt : IsCompact K :=
      (isOpen_horizStrip hI).isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
        (isCompact_closedBall c₀ R) (by rwa [Subtype.range_coe])
    obtain ⟨N, hN⟩ := hM.exists_iterate_mapsTo_range_h_of_isCompact hK_cpt
    have hc₀_mem : ∀ u : unitDisc, c₀ + (R : ℂ) * (u : ℂ) ∈ closedBall c₀ R := fun u ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (zero_lt_one.trans hR1).le]
      exact mul_le_of_le_one_right (zero_lt_one.trans hR1).le (mem_unitDisc_iff.mp u.2).le
    let f_ball : unitDisc → horizStripOpen I hI := fun u ↦
      ⟨c₀ + (N : ℂ) + (R : ℂ) * (u : ℂ), by
        have hmem := hc₀ (hc₀_mem u)
        change ((c₀ + (N : ℂ) + (R : ℂ) * (u : ℂ)).im) ∈ I
        simpa [add_assoc] using hmem⟩
    have hf_sub : ∀ u : unitDisc, f_ball u ∈ Set.range h := fun u ↦ by
      have huK : (⟨c₀ + (R : ℂ) * (u : ℂ), hc₀ (hc₀_mem u)⟩ : horizStripOpen I hI) ∈ K :=
        hc₀_mem u
      have him := hN N le_rfl huK
      convert him using 1
      apply Subtype.ext
      rw [horizStripShift_iterate, Complex.ofReal_one, mul_one]
      dsimp only [f_ball, Subtype.coe_mk]
      ring
    have hf_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f_ball := by
      have : Nonempty unitDisc := nonempty_unitDisc
      have hval : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : unitDisc → ℂ) :=
        ((contMDiff_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal).of_le
          (by simp : (1 : ℕ∞ω) ≤ ω)).mdifferentiable one_ne_zero
      have hsub := (contMDiff_subtypeVal_opens_comp_iff (horizStripOpen I hI) f_ball ω).mp
        ((MDifferentiable.contMDiff
          ((mdifferentiable_const.add mdifferentiable_const).add (mdifferentiable_const.mul hval))))
      exact fun u ↦ (hsub u).mdifferentiableAt (by simp)
    obtain ⟨g, hg_mdiff, hg_spec⟩ := pullback_holomorphicModel hM hf_mdiff hf_sub
    have hg_diff : DifferentiableOn ℂ (discToComplexFun (fun u ↦ (g u : ℂ))) unitDisc :=
      differentiableOn_discToComplexFun_of_mdifferentiable
        (mdifferentiable_coe_unitDisc hg_mdiff)
    have hg_maps : MapsTo (discToComplexFun (fun u ↦ (g u : ℂ))) unitDisc unitDisc :=
      fun u hu ↦ by rw [discToComplexFun_apply_of_mem _ hu]; exact (g ⟨u, hu⟩).2
    have huR : (R⁻¹ : ℂ) ∈ unitDisc := by
      rw [mem_unitDisc_iff, _root_.norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (zero_lt_one.trans hR1).le]
      exact inv_lt_one_of_one_lt₀ hR1
    let u₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
    let u₁ : unitDisc := ⟨(R⁻¹ : ℂ), huR⟩
    let p₀ : unitDisc := g u₀
    have hg1 : g u₁ = φ p₀ := hM.injective_h <| by
      rw [hg_spec u₁, hM.intertwine p₀, hg_spec u₀]
      apply Subtype.ext
      rw [horizStripShift_apply, Complex.ofReal_one]
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hR1).ne'
      dsimp only [f_ball, u₁, u₀, Subtype.coe_mk]
      rw [mul_inv_cancel₀ hR0]
      simp
    have hsp_step : 2 * TauCeti.hyperbolicDist ((φ p₀ : unitDisc) : ℂ) (p₀ : ℂ) ≤
        2 * Real.artanh (R⁻¹) := by
      have hsp := TauCeti.hyperbolicDist_map_le hg_diff hg_maps huR zero_mem_unitDisc
      rw [discToComplexFun_apply_of_mem _ huR, discToComplexFun_apply_of_mem _ zero_mem_unitDisc,
        show (⟨(R⁻¹ : ℂ), huR⟩ : unitDisc) = u₁ from rfl,
        show (⟨0, zero_mem_unitDisc⟩ : unitDisc) = u₀ from rfl,
        hg1, TauCeti.hyperbolicDist_zero_right] at hsp
      have hnorm_u₁ : ‖(R⁻¹ : ℂ)‖ = R⁻¹ := by
        rw [_root_.norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hR1).le]
      rw [hnorm_u₁] at hsp
      linarith
    have hstep_n : ∀ n : ℕ, 2 * TauCeti.hyperbolicDist ((φ^[n] p₀ : unitDisc) : ℂ) (p₀ : ℂ) ≤
        (n : ℝ) * (2 * Real.artanh (R⁻¹)) := fun n ↦ by
      induction n with
      | zero => simp [TauCeti.hyperbolicDist_self]
      | succ n ih =>
        have htri := TauCeti.hyperbolicDist_triangle (φ^[n + 1] p₀).2 p₀.2 (φ p₀).2
        have hsp := TauCeti.hyperbolicDist_map_le φ.differentiableOn_toComplexFun
          φ.mapsTo_toComplexFun (φ^[n] p₀).2 p₀.2
        have h1 : φ.toComplexFun ((φ^[n] p₀ : unitDisc) : ℂ) = ((φ^[n + 1] p₀ : unitDisc) : ℂ) := by
          rw [φ.toComplexFun_apply, Function.iterate_succ_apply']
        have h2 : φ.toComplexFun (p₀ : ℂ) = ((φ p₀ : unitDisc) : ℂ) := φ.toComplexFun_apply p₀
        rw [h1, h2] at hsp
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
    have hdiv_le : ∀ n : ℕ, 1 ≤ n →
        (2 * TauCeti.hyperbolicDist ((φ^[n] p₀ : unitDisc) : ℂ) (p₀ : ℂ)) / (n : ℝ) ≤
          2 * Real.artanh (R⁻¹) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      exact (div_le_iff₀ hn_pos).mpr (by simpa [mul_comm] using hstep_n n)
    have hlim := HolSelfMap.tendsto_hyperbolicDist_iterate_div hφ p₀
    have hle_artanh : -Real.log (HolSelfMap.multiplier φ.toHolMap).re ≤ 2 * Real.artanh (R⁻¹) :=
      le_of_tendsto hlim ((eventually_ge_atTop 1).mono fun n hn ↦ hdiv_le n hn)
    exact hle_artanh.trans hRε.le
  obtain ⟨hre0, hre1, _, _⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hφ
  have hge1 : 1 ≤ (HolSelfMap.multiplier φ.toHolMap).re := by
    by_contra hlt
    have hlog_pos : 0 < -Real.log (HolSelfMap.multiplier φ.toHolMap).re :=
      neg_pos.mpr (Real.log_neg hre0 (not_le.mp hlt))
    linarith
  exact HolSelfMap.isParabolic_iff_re_eq_one.mpr ⟨hφ, le_antisymm hre1 hge1⟩

/-- Converse of Theorem `\label{Thm:model}` (4) for upper half-plane models
`(S_{(a, ∞)}, h, z + 1)`. -/
lemma isParabolic_posStep_of_model_ioi {φ : UnivalentSelfMap unitDisc}
    {a : ℝ} {h : unitDisc → horizStripOpen (Ioi a) isOpen_Ioi}
    (hM : IsHolomorphicModel φ (horizStripOpen (Ioi a) isOpen_Ioi) h
      (horizStripShift (Ioi a) isOpen_Ioi 1)) :
    HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap := by
  have hφ : HolSelfMap.IsNonElliptic φ.toHolMap := isNonElliptic_of_model_horizStripShift hM
  have hpar : HolSelfMap.IsParabolic φ.toHolMap := by
    refine isParabolic_of_model_horizStrip_contains_balls hM fun R _ ↦ ⟨(a + R + 1 : ℝ) * I, ?_⟩
    intro w hw
    rw [mem_closedBall, Complex.dist_eq] at hw
    have him := (Complex.abs_im_le_norm (w - ((a + R + 1 : ℝ) : ℂ) * I)).trans hw
    change a < w.im
    have hsub : (w - ((a + R + 1 : ℝ) : ℂ) * I).im = w.im - (a + R + 1) := by simp
    linarith [neg_le_of_abs_le him]
  let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
  let f_uhp : unitDisc → ℍ := fun z ↦
    horizStripIoiZeroEquivUpperHalfPlane (horizStripIoiToIoiZero a (h z))
  have hf_uhp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f_uhp :=
    (mdifferentiable_biholomorph
      ((horizStripIoiToIoiZero a).trans horizStripIoiZeroEquivUpperHalfPlane)).comp
      hM.mdifferentiable_h
  have hstep_pos : 0 < HolSelfMap.hyperbolicStep φ.toHolMap z₀ := by
    have hd_pos : 0 < dist (f_uhp (φ z₀)) (f_uhp z₀) := dist_pos.mpr fun hEq ↦ by
      have h1 := congrArg (fun x : ℍ ↦ (x : ℂ)) hEq
      change ((h (φ z₀) : ℂ) - (a : ℂ) * I) = (h z₀ : ℂ) - (a : ℂ) * I at h1
      rw [hM.intertwine z₀, horizStripShift_apply, Complex.ofReal_one] at h1
      have h0 : (1 : ℂ) = 0 := by linear_combination h1
      exact one_ne_zero h0
    refine hd_pos.trans_le (le_ciInf fun n ↦ ?_)
    have hsp := unitDisc_to_uhp_dist_le hf_uhp (φ^[n + 1] z₀) (φ^[n] z₀)
    have hiter : ∀ k : ℕ, (f_uhp (φ^[k] z₀) : ℂ) = (f_uhp z₀ : ℂ) + (k : ℂ) := fun k ↦ by
      change ((h (φ^[k] z₀) : ℂ) - (a : ℂ) * I) = ((h z₀ : ℂ) - (a : ℂ) * I) + k
      rw [hM.intertwine_iterate k z₀, horizStripShift_iterate, Complex.ofReal_one, mul_one]
      ring
    have h1 : (f_uhp (φ^[n + 1] z₀) : ℂ) = (f_uhp (φ z₀) : ℂ) + (n : ℂ) := by
      have h1' := hiter 1
      rw [Function.iterate_one] at h1'
      rw [hiter (n + 1), h1']
      push_cast; ring
    have h0 : (f_uhp (φ^[n] z₀) : ℂ) = (f_uhp z₀ : ℂ) + (n : ℂ) := hiter n
    have hshift := uhp_dist_add_real (n : ℝ) h1 h0
    rwa [← hshift]
  refine ⟨hpar, hφ, fun z ↦ ?_⟩
  by_contra hle
  have hz0 : HolSelfMap.hyperbolicStep φ.toHolMap z = 0 :=
    le_antisymm (not_lt.mp hle) (HolSelfMap.hyperbolicStep_nonneg φ.toHolMap z)
  exact hstep_pos.ne' (HolSelfMap.hyperbolicStep_eq_zero_of_exists hφ hz0 z₀)

/-- Converse of Theorem `\label{Thm:model}` (4) for lower half-plane models
`(S_{(-∞, b)}, h, z + 1)`. -/
lemma isParabolic_posStep_of_model_iio {φ : UnivalentSelfMap unitDisc}
    {b : ℝ} {h : unitDisc → horizStripOpen (Iio b) isOpen_Iio}
    (hM : IsHolomorphicModel φ (horizStripOpen (Iio b) isOpen_Iio) h
      (horizStripShift (Iio b) isOpen_Iio 1)) :
    HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap := by
  have hφ : HolSelfMap.IsNonElliptic φ.toHolMap := isNonElliptic_of_model_horizStripShift hM
  have hpar : HolSelfMap.IsParabolic φ.toHolMap := by
    refine isParabolic_of_model_horizStrip_contains_balls hM fun R _ ↦ ⟨(b - R - 1 : ℝ) * I, ?_⟩
    intro w hw
    rw [mem_closedBall, Complex.dist_eq] at hw
    have him := (Complex.abs_im_le_norm (w - ((b - R - 1 : ℝ) : ℂ) * I)).trans hw
    change w.im < b
    have hsub : (w - ((b - R - 1 : ℝ) : ℂ) * I).im = w.im - (b - R - 1) := by simp
    linarith [(abs_le.mp him).2]
  let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
  let f_uhp : unitDisc → ℍ := fun z ↦
    horizStripIioZeroEquivUpperHalfPlane (horizStripIioToIioZero b (h z))
  have hf_uhp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f_uhp :=
    (mdifferentiable_biholomorph
      ((horizStripIioToIioZero b).trans horizStripIioZeroEquivUpperHalfPlane)).comp
      hM.mdifferentiable_h
  have hstep_pos : 0 < HolSelfMap.hyperbolicStep φ.toHolMap z₀ := by
    have hd_pos : 0 < dist (f_uhp (φ z₀)) (f_uhp z₀) := dist_pos.mpr fun hEq ↦ by
      have h1 := congrArg (fun x : ℍ ↦ (x : ℂ)) hEq
      change -((h (φ z₀) : ℂ) - (b : ℂ) * I) = -((h z₀ : ℂ) - (b : ℂ) * I) at h1
      rw [hM.intertwine z₀, horizStripShift_apply, Complex.ofReal_one] at h1
      have h0 : (1 : ℂ) = 0 := by linear_combination -h1
      exact one_ne_zero h0
    refine hd_pos.trans_le (le_ciInf fun n ↦ ?_)
    have hsp := unitDisc_to_uhp_dist_le hf_uhp (φ^[n + 1] z₀) (φ^[n] z₀)
    have hiter : ∀ k : ℕ, (f_uhp (φ^[k] z₀) : ℂ) = (f_uhp z₀ : ℂ) - (k : ℂ) := fun k ↦ by
      change -((h (φ^[k] z₀) : ℂ) - (b : ℂ) * I) = -((h z₀ : ℂ) - (b : ℂ) * I) - k
      rw [hM.intertwine_iterate k z₀, horizStripShift_iterate, Complex.ofReal_one, mul_one]
      ring
    have h1 : (f_uhp (φ^[n + 1] z₀) : ℂ) = (f_uhp (φ z₀) : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) := by
      have h1' := hiter 1
      rw [Function.iterate_one] at h1'
      rw [hiter (n + 1), h1']
      push_cast; ring
    have h0 : (f_uhp (φ^[n] z₀) : ℂ) = (f_uhp z₀ : ℂ) + ((-(n : ℝ) : ℝ) : ℂ) := by
      rw [hiter n, Complex.ofReal_neg, Complex.ofReal_natCast, sub_eq_add_neg]
    have hshift := uhp_dist_add_real (-(n : ℝ)) h1 h0
    rwa [← hshift]
  refine ⟨hpar, hφ, fun z ↦ ?_⟩
  by_contra hle
  have hz0 : HolSelfMap.hyperbolicStep φ.toHolMap z = 0 :=
    le_antisymm (not_lt.mp hle) (HolSelfMap.hyperbolicStep_nonneg φ.toHolMap z)
  exact hstep_pos.ne' (HolSelfMap.hyperbolicStep_eq_zero_of_exists hφ hz0 z₀)

/-- Every nonempty proper open order-connected unbounded subset of `ℝ` is either `Ioi a` or
`Iio b`. -/
lemma isOpen_ordConnected_unbounded_ne_univ_eq {I : Set ℝ}
    (hIo : IsOpen I) (hIc : OrdConnected I) (hIne : I.Nonempty) (hInu : I ≠ univ)
    (hunb : ¬ (BddBelow I ∧ BddAbove I)) :
    (∃ a : ℝ, I = Ioi a) ∨ (∃ b : ℝ, I = Iio b) := by
  by_cases hbb : BddBelow I
  · have hnba : ¬ BddAbove I := fun hba ↦ hunb ⟨hbb, hba⟩
    refine Or.inl ⟨sInf I, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · refine lt_of_le_of_ne (csInf_le hbb hx) fun heq ↦ ?_
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hIo x hx
      have hmem : x - r / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show x - r / 2 - x = -(r / 2) by ring,
          abs_neg, abs_of_pos (half_pos hr)]; linarith)
      linarith [csInf_le hbb hmem]
    · obtain ⟨y, hy, hyx⟩ := (csInf_lt_iff hbb hIne).mp hx
      obtain ⟨z, hz, hxz⟩ := not_bddAbove_iff.mp hnba x
      exact hIc.out hy hz ⟨hyx.le, hxz.le⟩
  · have hba : BddAbove I := by
      by_contra hnba
      apply hInu
      ext x
      simp only [mem_univ, iff_true]
      obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.mp hbb x
      obtain ⟨z, hz, hxz⟩ := not_bddAbove_iff.mp hnba x
      exact hIc.out hy hz ⟨hyx.le, hxz.le⟩
    refine Or.inr ⟨sSup I, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · refine lt_of_le_of_ne (le_csSup hba hx) fun heq ↦ ?_
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hIo x hx
      have hmem : x + r / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show x + r / 2 - x = r / 2 by ring,
          abs_of_pos (half_pos hr)]; linarith)
      linarith [le_csSup hba hmem]
    · obtain ⟨z, hz, hxz⟩ := (lt_csSup_iff hba hIne).mp hx
      obtain ⟨y, hy, hyx⟩ := not_bddBelow_iff.mp hbb x
      exact hIc.out hy hz ⟨hyx.le, hxz.le⟩

end ParabolicConverse

end Papers.arxiv_2311_04134

end
