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

public import Papers.arxiv_2311_04134.ModelUniformization

import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Heins' Strip Lemma and Horizontal Periodicity Bounds (`arXiv:2311.04134`)

This module formalizes Heins' Strip Lemma (`[Heins, Lemma 2.1]`), its upper half-plane dilation
form, centralizer and holomorphic-model corollaries, and horizontal periodicity bounds from
`main.tex` (§3 line 635, §3 line 700, §6 lines 1017, 1031–1034):

1. **Open-domain complex representatives and strip connectedness**: `opensToComplexFun` and
   `differentiableOn_opensToComplexFun_of_mdifferentiable` for `U : TopologicalSpace.Opens ℂ`,
   and connectedness of convex horizontal strips (`isConnected_horizStrip_of_convex`,
   `connectedSpace_horizStripOpen`).
2. **Upper half-plane dilation rigidity (`uhp_comm_dilation_eq`)**: every holomorphic self-map of
   the open upper half-plane commuting with a nontrivial real dilation `w ↦ μ * w` (`μ > 0`,
   `μ ≠ 1`) is a positive homothety `w ↦ c * w` (`c > 0`), proved via Cayley conjugation,
   Schwarz--Pick contraction/rigidity, and `psl2R_comm_dilation_eq`.
3. **Heins' Strip Lemma (`horizStrip_eq_add_real_of_comm_shift`) and centralizer corollaries**:
   every holomorphic self-map of a bounded horizontal strip `S_{(a, b)}` (`a < b`) commuting with
   `w ↦ w + 1` is a real horizontal translation `w ↦ w + c`, yielding full characterization of
   `riemannCentralizer` on `horizStripOpen (Ioo a b)` and abelianity of commuting maps on
   strip holomorphic models.
4. **Horizontal periodicity bounds (`norm_sub_id_bddOn_line_of_comm_shift_one`,
   `horizStrip_comm_shift_const_eq`, `isHolomorphicModel_horizStrip_unique_abel_const`)**:
   boundedness of `w ↦ η w - w` on horizontal lines and uniqueness of Abel constants on
   bounded strips.

## Source correspondence

Supports `main.tex` (`arXiv:2311.04134`), Section 3 (lines 635,
700) and Section 6 (`\label{proofTH_simultaneoushyp}` line 1017, `\label{RM_c-phi-psi_unique}`
lines 1031–1034).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold UpperHalfPlane

/-! ### Open Planar Domain Complex-Representative Bridges -/

section OpenDomainComplexFun

/-- Ambient complex representative of a map `h : U → ℂ` on an open set
`U : TopologicalSpace.Opens ℂ` (extended by `0` outside `U`). -/
@[expose] def opensToComplexFun (U : TopologicalSpace.Opens ℂ) (h : U → ℂ) : ℂ → ℂ :=
  Function.extend Subtype.val h (fun _ ↦ 0)

lemma opensToComplexFun_def (U : TopologicalSpace.Opens ℂ) (h : U → ℂ) :
    opensToComplexFun U h = Function.extend Subtype.val h (fun _ ↦ 0) := rfl

@[grind =]
lemma opensToComplexFun_apply (U : TopologicalSpace.Opens ℂ) (h : U → ℂ) (w : U) :
    opensToComplexFun U h w = h w :=
  Subtype.val_injective.extend_apply h (fun _ ↦ 0) w

@[simp, grind =]
lemma opensToComplexFun_apply_of_mem {U : TopologicalSpace.Opens ℂ} (h : U → ℂ)
    {w : ℂ} (hw : w ∈ U) : opensToComplexFun U h w = h ⟨w, hw⟩ :=
  opensToComplexFun_apply U h ⟨w, hw⟩

/-- Complex differentiability on `U` of the ambient extension of an `MDifferentiable` map
`h : U → ℂ` on an open subset `U : TopologicalSpace.Opens ℂ`. -/
lemma differentiableOn_opensToComplexFun_of_mdifferentiable
    {U : TopologicalSpace.Opens ℂ} {h : U → ℂ} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) :
    DifferentiableOn ℂ (opensToComplexFun U h) U := fun w hw ↦ by
  have hsub : (fun x : U ↦ opensToComplexFun U h x) = h := funext (opensToComplexFun_apply U h)
  have hcm : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun x : U ↦ opensToComplexFun U h x) ⟨w, hw⟩ := by
    rw [hsub]; exact hh.contMDiff ⟨w, hw⟩
  have hcmℂ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (opensToComplexFun U h) w :=
    (contMDiffAt_subtype_iff (n := ω) (U := U) (f := opensToComplexFun U h) (x := ⟨w, hw⟩)).mp
      hcm
  exact (mdifferentiableAt_iff_differentiableAt.mp
    (hcmℂ.mdifferentiableAt (by simp))).differentiableWithinAt

/-- Complex differentiability and self-mapping property of the ambient extension of an
`MDifferentiable` self-map of `horizStripOpen I hI`. -/
lemma differentiableOn_horizStrip_of_mdifferentiable {I : Set ℝ} {hI : IsOpen I}
    {g : horizStripOpen I hI → horizStripOpen I hI} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) :
    DifferentiableOn ℂ (opensToComplexFun (horizStripOpen I hI) (fun w ↦ (g w : ℂ)))
        (horizStrip I) ∧
      MapsTo (opensToComplexFun (horizStripOpen I hI) (fun w ↦ (g w : ℂ)))
        (horizStrip I) (horizStrip I) := by
  have hval : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w : horizStripOpen I hI ↦ (g w : ℂ)) := fun w ↦
    (mdifferentiable_subtype_val_opens (horizStripOpen I hI) (g w)).comp w (hg w)
  refine ⟨differentiableOn_opensToComplexFun_of_mdifferentiable hval, fun w hw ↦ ?_⟩
  change opensToComplexFun (horizStripOpen I hI) (fun u ↦ (g u : ℂ)) w ∈ horizStrip I
  rw [opensToComplexFun_apply_of_mem _ hw]
  exact (g ⟨w, hw⟩).2

/-- A nonempty convex horizontal strip `horizStrip I` is connected. -/
lemma isConnected_horizStrip_of_convex {I : Set ℝ} (hIne : I.Nonempty) (hIc : Convex ℝ I) :
    IsConnected (horizStrip I) := by
  obtain ⟨y₀, hy₀⟩ := hIne
  exact ⟨⟨(y₀ : ℂ) * Complex.I, by simpa [mem_horizStrip_iff] using hy₀⟩,
    (convex_horizStrip hIc).isPreconnected⟩

/-- For `a < b`, the bounded horizontal strip `horizStrip (Ioo a b)` is connected. -/
lemma isConnected_horizStrip_Ioo {a b : ℝ} (hab : a < b) :
    IsConnected (horizStrip (Ioo a b)) :=
  isConnected_horizStrip_of_convex ⟨(a + b) / 2, by constructor <;> linarith⟩ (convex_Ioo a b)

/-- For `a < b`, the open strip manifold `horizStripOpen (Ioo a b) isOpen_Ioo` is connected. -/
lemma connectedSpace_horizStripOpen {a b : ℝ} (hab : a < b) :
    ConnectedSpace (horizStripOpen (Ioo a b) isOpen_Ioo) :=
  isConnected_iff_connectedSpace.mp (isConnected_horizStrip_Ioo hab)

end OpenDomainComplexFun

/-! ### Heins' Rigidity on the Upper Half-Plane -/

section UpperHalfPlaneHeins

private lemma pseudoHyperbolicExpr_cayley {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ upperHalfPlaneSet) (hw₂ : w₂ ∈ upperHalfPlaneSet) :
    TauCeti.pseudoHyperbolicExpr ((w₁ - Complex.I) / (w₁ + Complex.I))
        ((w₂ - Complex.I) / (w₂ + Complex.I)) =
      ‖w₁ - w₂‖ / ‖w₁ - starRingEnd ℂ w₂‖ := by
  have hw₁_ne : w₁ + Complex.I ≠ 0 :=
    TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw₁).le
  have hw₂_ne : w₂ + Complex.I ≠ 0 :=
    TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw₂).le
  have hcw₂_ne : starRingEnd ℂ w₂ - Complex.I ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [sub_im, conj_im, I_im, zero_im] at him
    linarith [mem_upperHalfPlaneSet_iff.mp hw₂]
  have hw₁₂_ne : w₁ - starRingEnd ℂ w₂ ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [sub_im, conj_im, zero_im] at him
    linarith [mem_upperHalfPlaneSet_iff.mp hw₁, mem_upperHalfPlaneSet_iff.mp hw₂]
  have hconj : starRingEnd ℂ ((w₂ - Complex.I) / (w₂ + Complex.I)) =
      (starRingEnd ℂ w₂ + Complex.I) / (starRingEnd ℂ w₂ - Complex.I) := by
    rw [map_div₀, map_sub, map_add, Complex.conj_I, sub_neg_eq_add, ← sub_eq_add_neg]
  have hden_eq :
      1 - ((starRingEnd ℂ w₂ + Complex.I) / (starRingEnd ℂ w₂ - Complex.I)) *
        ((w₁ - Complex.I) / (w₁ + Complex.I)) =
      -(2 * Complex.I * (w₁ - starRingEnd ℂ w₂)) /
        ((starRingEnd ℂ w₂ - Complex.I) * (w₁ + Complex.I)) := by
    field_simp [hw₁_ne, hcw₂_ne]; ring
  have hident :
      ((w₁ - Complex.I) / (w₁ + Complex.I) - (w₂ - Complex.I) / (w₂ + Complex.I)) /
        (1 - starRingEnd ℂ ((w₂ - Complex.I) / (w₂ + Complex.I)) *
          ((w₁ - Complex.I) / (w₁ + Complex.I))) =
      -((starRingEnd ℂ w₂ - Complex.I) / (w₂ + Complex.I)) *
        ((w₁ - w₂) / (w₁ - starRingEnd ℂ w₂)) := by
    rw [hconj, hden_eq]
    field_simp [hw₁_ne, hw₂_ne, hcw₂_ne, hw₁₂_ne, Complex.I_ne_zero]; ring
  have hnorm_fac : ‖-((starRingEnd ℂ w₂ - Complex.I) / (w₂ + Complex.I))‖ = 1 := by
    have hc : starRingEnd ℂ (w₂ + Complex.I) = starRingEnd ℂ w₂ - Complex.I := by
      rw [map_add, Complex.conj_I, ← sub_eq_add_neg]
    rw [norm_neg, norm_div, ← hc, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hw₂_ne)]
  rw [TauCeti.pseudoHyperbolicExpr_def, hident, norm_mul, hnorm_fac, one_mul, norm_div]

private lemma uhp_dilation_defect_identity (ζ : ℂ) (μ : ℝ) :
    ‖ζ - (μ : ℂ) * ζ‖ ^ 2 * (μ + 1) ^ 2 -
        ‖ζ - starRingEnd ℂ ((μ : ℂ) * ζ)‖ ^ 2 * (μ - 1) ^ 2 =
      4 * μ * (μ - 1) ^ 2 * ζ.re ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **Heins' Rigidity on the Upper Half-Plane**: any holomorphic self-map `G` of the open upper
half-plane commuting with dilation `w ↦ μ * w` for some `μ > 1` is a positive homothety
`w ↦ c * w` (`c > 0`). -/
theorem uhp_comm_dilation_eq {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hG_maps : MapsTo G upperHalfPlaneSet upperHalfPlaneSet)
    {μ : ℝ} (hμ : 1 < μ)
    (hcomm : ∀ w ∈ upperHalfPlaneSet, G ((μ : ℂ) * w) = (μ : ℂ) * G w) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ upperHalfPlaneSet, G w = (c : ℂ) * w := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  let C : ℂ → ℂ := fun w ↦ (w - Complex.I) / (w + Complex.I)
  let Cinv : ℂ → ℂ := fun z ↦ Complex.I * (1 + z) / (1 - z)
  let f : ℂ → ℂ := fun z ↦ C (G (Cinv z))
  have hC_diff : DifferentiableOn ℂ C upperHalfPlaneSet :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ hw ↦
      (mem_upperHalfPlaneSet_iff.mp hw).le
  have hC_maps := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
  have hCinv_maps := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  have hCinv_diff : DifferentiableOn ℂ Cinv (ball (0 : ℂ) 1) := by
    refine ((differentiableOn_const _).mul
      ((differentiableOn_const _).add differentiableOn_id)).div
      ((differentiableOn_const _).sub differentiableOn_id) fun z hz h0 ↦ ?_
    rw [(sub_eq_zero.mp h0).symm, mem_ball_zero_iff, norm_one] at hz
    exact lt_irrefl 1 hz
  have hf_diff : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    hC_diff.comp (hG_diff.comp hCinv_diff hCinv_maps) (hG_maps.comp hCinv_maps)
  have hf_maps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    hC_maps.comp (hG_maps.comp hCinv_maps)
  have hw₁ : Complex.I ∈ upperHalfPlaneSet := I_mem_upperHalfPlaneSet
  have hw₂ : (μ : ℂ) * Complex.I ∈ upperHalfPlaneSet := by
    rw [mem_upperHalfPlaneSet_iff]; simpa using hμ_pos
  have hu_ne : C Complex.I ≠ C ((μ : ℂ) * Complex.I) := fun heq ↦ by
    have him := congrArg Complex.im
      (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.injOn hw₁ hw₂ heq)
    simp only [I_im, mul_im, ofReal_re, ofReal_im, I_re, mul_zero, add_zero, mul_one] at him
    linarith
  have hCinv_C : ∀ w ∈ upperHalfPlaneSet, Cinv (C w) = w := fun w hw ↦
    TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
      (TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw).le)
  have hGI : G Complex.I ∈ upperHalfPlaneSet := hG_maps hw₁
  have hμGI : (μ : ℂ) * G Complex.I ∈ upperHalfPlaneSet := by
    rw [mem_upperHalfPlaneSet_iff]; simpa using mul_pos hμ_pos (mem_upperHalfPlaneSet_iff.mp hGI)
  have hph_dom : TauCeti.pseudoHyperbolicExpr (C Complex.I) (C ((μ : ℂ) * Complex.I)) =
      (μ - 1) / (μ + 1) := by
    rw [pseudoHyperbolicExpr_cayley hw₁ hw₂]
    have hnum : ‖Complex.I - (μ : ℂ) * Complex.I‖ = μ - 1 := by
      rw [show Complex.I - (μ : ℂ) * Complex.I = ((1 - μ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      ring
    have hden : ‖Complex.I - starRingEnd ℂ ((μ : ℂ) * Complex.I)‖ = μ + 1 := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I,
        show Complex.I - (μ : ℂ) * (-Complex.I) = ((μ + 1 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hnum, hden]
  have hph_img :
      TauCeti.pseudoHyperbolicExpr (f (C Complex.I)) (f (C ((μ : ℂ) * Complex.I))) =
        ‖G Complex.I - (μ : ℂ) * G Complex.I‖ /
          ‖G Complex.I - starRingEnd ℂ ((μ : ℂ) * G Complex.I)‖ := by
    dsimp only [f]
    rw [hCinv_C Complex.I hw₁, hCinv_C _ hw₂, hcomm Complex.I hw₁,
      pseudoHyperbolicExpr_cayley hGI hμGI]
  have hden_pos : 0 < ‖G Complex.I - starRingEnd ℂ ((μ : ℂ) * G Complex.I)‖ :=
    norm_pos_iff.mpr fun h ↦ by
      have him := congrArg Complex.im h
      simp only [sub_im, conj_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at him
      nlinarith [mem_upperHalfPlaneSet_iff.mp hGI]
  have hle_sp := TauCeti.pseudoHyperbolicExpr_map_le hf_diff hf_maps (hC_maps hw₁) (hC_maps hw₂)
  have hge_alg : TauCeti.pseudoHyperbolicExpr (C Complex.I) (C ((μ : ℂ) * Complex.I)) ≤
      TauCeti.pseudoHyperbolicExpr (f (C Complex.I)) (f (C ((μ : ℂ) * Complex.I))) := by
    rw [hph_dom, hph_img, div_le_div_iff₀ (by linarith) hden_pos,
      ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow]
    have hnonneg : 0 ≤ 4 * μ * (μ - 1) ^ 2 * (G Complex.I).re ^ 2 := by positivity
    linarith [uhp_dilation_defect_identity (G Complex.I) μ]
  have hf_bij : BijOn f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.bijOn_ball_of_pseudoHyperbolicExpr_map_eq hf_diff hf_maps
      (hC_maps hw₁) (hC_maps hw₂) hu_ne (le_antisymm hle_sp hge_alg)
  have hG_bij : BijOn G upperHalfPlaneSet upperHalfPlaneSet := by
    refine ⟨hG_maps, fun w₁ hw₁ w₂ hw₂ hGw ↦ ?_, fun w hw ↦ ?_⟩
    · have hz : f (C w₁) = f (C w₂) := by
        dsimp only [f]; rw [hCinv_C w₁ hw₁, hCinv_C w₂ hw₂, hGw]
      exact TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.injOn hw₁ hw₂
        (hf_bij.injOn (hC_maps hw₁) (hC_maps hw₂) hz)
    · obtain ⟨u, hu, hfu⟩ := hf_bij.surjOn (hC_maps hw)
      exact ⟨Cinv u, hCinv_maps hu, TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.injOn
        (hG_maps (hCinv_maps hu)) hw hfu⟩
  let G_uhp : ℍ → ℍ := fun w ↦ ⟨G w.1, hG_maps w.2⟩
  have hG_uhp_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G_uhp := by
    have hval : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℍ ↦ (G_uhp w : ℂ)) :=
      MDifferentiable.contMDiff fun w ↦ (mdifferentiableAt_iff_differentiableAt.mpr
        (hG_diff.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds w.2))).comp
          w (UpperHalfPlane.contMDiff_coe.mdifferentiable one_ne_zero w)
    exact (ContMDiff.of_comp_isOpenEmbedding
      UpperHalfPlane.isOpenEmbedding_coe hval).mdifferentiable (by simp)
  have hG_uhp_bij : Function.Bijective G_uhp :=
    ⟨fun w₁ w₂ h ↦ UpperHalfPlane.ext (hG_bij.injOn w₁.2 w₂.2 (congrArg UpperHalfPlane.coe h)),
      fun w ↦ let ⟨u, hu, hGu⟩ := hG_bij.surjOn w.2; ⟨⟨u, hu⟩, UpperHalfPlane.ext hGu⟩⟩
  obtain ⟨c, hc_pos, hc_eq⟩ := psl2R_comm_dilation_eq
    (biholomorph_of_bijective_mdifferentiable hG_uhp_mdiff hG_uhp_bij) hμ fun w ↦ hcomm w.1 w.2
  exact ⟨c, hc_pos, fun w hw ↦ hc_eq ⟨w, hw⟩⟩

/-- **Heins' Rigidity on the Upper Half-Plane** for any nontrivial dilation factor `μ > 0`
(`μ ≠ 1`). -/
theorem uhp_comm_dilation_eq_of_ne_one {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hG_maps : MapsTo G upperHalfPlaneSet upperHalfPlaneSet)
    {μ : ℝ} (hμ_pos : 0 < μ) (hμ_ne : μ ≠ 1)
    (hcomm : ∀ w ∈ upperHalfPlaneSet, G ((μ : ℂ) * w) = (μ : ℂ) * G w) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ upperHalfPlaneSet, G w = (c : ℂ) * w := by
  rcases lt_or_gt_of_ne hμ_ne with hlt | hgt
  · refine uhp_comm_dilation_eq hG_diff hG_maps (one_lt_inv_iff₀.mpr ⟨hμ_pos, hlt⟩) fun w hw ↦ ?_
    have hw' : ((μ⁻¹ : ℝ) : ℂ) * w ∈ upperHalfPlaneSet := by
      rw [mem_upperHalfPlaneSet_iff]
      simpa using mul_pos (inv_pos.mpr hμ_pos) (mem_upperHalfPlaneSet_iff.mp hw)
    have hstep := hcomm (((μ⁻¹ : ℝ) : ℂ) * w) hw'
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hμ_pos.ne',
      Complex.ofReal_one, one_mul] at hstep
    rw [hstep, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hμ_pos.ne',
      Complex.ofReal_one, one_mul]
  · exact uhp_comm_dilation_eq hG_diff hG_maps hgt hcomm

/-- Manifold-bundled form of Heins' upper half-plane dilation rigidity for `MDifferentiable`
self-maps `G : ℍ → ℍ`. -/
theorem uhp_mdifferentiable_comm_dilation_eq {G : ℍ → ℍ}
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G) {μ : ℝ} (hμ_pos : 0 < μ) (hμ_ne : μ ≠ 1)
    (hcomm : ∀ w : ℍ, (G ⟨(μ : ℂ) * w.1, by simpa using mul_pos hμ_pos w.im_pos⟩ : ℂ) =
      (μ : ℂ) * (G w : ℂ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℍ, (G w : ℂ) = (c : ℂ) * (w : ℂ) := by
  let g : ℂ → ℂ := (UpperHalfPlane.coe ∘ G) ∘ UpperHalfPlane.ofComplex
  have hg_diff := UpperHalfPlane.mdifferentiable_iff.mp (UpperHalfPlane.mdifferentiable_coe.comp hG)
  have hg_maps : MapsTo g upperHalfPlaneSet upperHalfPlaneSet := fun w _ ↦
    (G (UpperHalfPlane.ofComplex w)).im_pos
  have hg_comm : ∀ w ∈ upperHalfPlaneSet, g ((μ : ℂ) * w) = (μ : ℂ) * g w := fun w hw ↦ by
    have hw' : 0 < ((μ : ℂ) * w).im := by simpa using mul_pos hμ_pos hw
    dsimp only [g, Function.comp_apply]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw', UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    exact hcomm ⟨w, hw⟩
  obtain ⟨c, hc_pos, hc_eq⟩ :=
    uhp_comm_dilation_eq_of_ne_one hg_diff hg_maps hμ_pos hμ_ne hg_comm
  refine ⟨c, hc_pos, fun w ↦ ?_⟩
  simpa [g, UpperHalfPlane.ofComplex_apply] using hc_eq w.1 w.im_pos

end UpperHalfPlaneHeins

/-! ### Heins' Strip Lemma and Centralizer Corollaries -/

section HeinsStripLemma

/-- **Heins' Strip Lemma (`[Heins, Lemma 2.1]`)**: every holomorphic self-map `g` of a bounded
open horizontal strip `S_{(a, b)}` (`a < b`) satisfying `g (w + 1) = g w + 1` on `S_{(a, b)}`
is a real horizontal translation `w ↦ w + c` (`c : ℝ`). -/
theorem horizStrip_eq_add_real_of_comm_shift {a b : ℝ} (hab : a < b) {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (horizStrip (Ioo a b)))
    (hg_maps : MapsTo g (horizStrip (Ioo a b)) (horizStrip (Ioo a b)))
    (hg_shift : ∀ w ∈ horizStrip (Ioo a b), g (w + 1) = g w + 1) :
    ∃ c : ℝ, ∀ w ∈ horizStrip (Ioo a b), g w = w + (c : ℂ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let α : ℝ := Real.pi / (b - a)
  have hα : 0 < α := div_pos Real.pi_pos hba
  let μ : ℝ := Real.exp α
  have hμ_gt : 1 < μ := Real.one_lt_exp_iff.mpr hα
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ_gt
  let E := horizStripIooEquivUpperHalfPlane hab
  have hE_shift : ∀ w : horizStripOpen (Ioo a b) isOpen_Ioo,
      (E (horizStripShift (Ioo a b) isOpen_Ioo 1 w) : ℂ) = (μ : ℂ) * (E w : ℂ) := fun w ↦ by
    rw [horizStripIooEquivUpperHalfPlane_apply, horizStripIooEquivUpperHalfPlane_apply,
      horizStripShift_apply, Complex.ofReal_one]
    dsimp only [μ, α]
    rw [show ((Real.pi / (b - a) : ℝ) : ℂ) * (w.1 + 1 - (a : ℂ) * Complex.I) =
        ((Real.pi / (b - a) : ℝ) : ℂ) +
          ((Real.pi / (b - a) : ℝ) : ℂ) * (w.1 - (a : ℂ) * Complex.I) by ring,
      Complex.exp_add, Complex.ofReal_exp]
  let g_open : horizStripOpen (Ioo a b) isOpen_Ioo → horizStripOpen (Ioo a b) isOpen_Ioo :=
    fun w ↦ ⟨g w.1, hg_maps w.2⟩
  let G_uhp : ℍ → ℍ := fun u ↦ E (g_open (E.symm u))
  have hG_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G_uhp := (mdifferentiable_biholomorph E).comp
    ((mdifferentiable_opens_mkOfMapsTo hg_diff hg_maps).comp (mdifferentiable_biholomorph E.symm))
  have hG_comm : ∀ u : ℍ,
      (G_uhp ⟨(μ : ℂ) * u.1, by simpa using mul_pos hμ_pos u.im_pos⟩ : ℂ) =
        (μ : ℂ) * (G_uhp u : ℂ) := fun u ↦ by
    let w := E.symm u
    have hEu : (⟨(μ : ℂ) * u.1, by simpa using mul_pos hμ_pos u.im_pos⟩ : ℍ) =
        E (horizStripShift (Ioo a b) isOpen_Ioo 1 w) := UpperHalfPlane.ext <| by
      change (μ : ℂ) * (u : ℂ) = (E (horizStripShift (Ioo a b) isOpen_Ioo 1 w) : ℂ)
      rw [hE_shift w, E.apply_symm_apply u]
    have hg_sh : g_open (horizStripShift (Ioo a b) isOpen_Ioo 1 w) =
        horizStripShift (Ioo a b) isOpen_Ioo 1 (g_open w) :=
      Subtype.ext (by change g (w.1 + 1) = g w.1 + 1; exact hg_shift w.1 w.2)
    change (E (g_open (E.symm ⟨(μ : ℂ) * u.1, _⟩)) : ℂ) = _
    rw [hEu, E.symm_apply_apply, hg_sh, hE_shift (g_open w)]
  obtain ⟨c₀, hc₀_pos, hc₀_eq⟩ :=
    uhp_mdifferentiable_comm_dilation_eq hG_mdiff hμ_pos hμ_gt.ne' hG_comm
  let c : ℝ := α⁻¹ * Real.log c₀
  refine ⟨c, fun w hw ↦ ?_⟩
  let w₀ : horizStripOpen (Ioo a b) isOpen_Ioo := ⟨w, hw⟩
  have hEw : (E ⟨g w, hg_maps hw⟩ : ℂ) = (c₀ : ℂ) * (E w₀ : ℂ) := by
    have h1 := hc₀_eq (E w₀)
    change (E (g_open (E.symm (E w₀))) : ℂ) = _ at h1
    rwa [E.symm_apply_apply] at h1
  have hE_lhs : (E ⟨g w, hg_maps hw⟩ : ℂ) =
      Complex.exp ((α : ℂ) * (g w - (a : ℂ) * Complex.I)) :=
    horizStripIooEquivUpperHalfPlane_apply hab ⟨g w, hg_maps hw⟩
  have hE_rhs : (c₀ : ℂ) * (E w₀ : ℂ) =
      Complex.exp ((α : ℂ) * (w + (c : ℂ) - (a : ℂ) * Complex.I)) := by
    rw [horizStripIooEquivUpperHalfPlane_apply hab w₀]
    have hαc : α * c = Real.log c₀ := by
      dsimp only [c]; rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    rw [show (α : ℂ) * (w + (c : ℂ) - (a : ℂ) * Complex.I) =
        ((α * c : ℝ) : ℂ) + (α : ℂ) * (w - (a : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp, hαc, Real.exp_log hc₀_pos]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hE_lhs.symm.trans (hEw.trans hE_rhs))
  have hk_diff : g w - (w + (c : ℂ)) = (k : ℂ) * ((2 * (b - a) : ℝ) : ℂ) * Complex.I := by
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hdiv : ((2 * Real.pi : ℝ) : ℂ) / (α : ℂ) = ((2 * (b - a) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div]; congr 1; dsimp only [α]; field_simp [Real.pi_pos.ne']
    calc g w - (w + (c : ℂ))
        = ((α : ℂ) * (g w - (a : ℂ) * Complex.I) -
            (α : ℂ) * (w + (c : ℂ) - (a : ℂ) * Complex.I)) / (α : ℂ) := by field_simp [hαc]; ring
      _ = ((k : ℂ) * (2 * Real.pi * Complex.I)) / (α : ℂ) := by rw [hk, add_sub_cancel_left]
      _ = (k : ℂ) * (((2 * Real.pi : ℝ) : ℂ) / (α : ℂ)) * Complex.I := by push_cast; ring
      _ = (k : ℂ) * ((2 * (b - a) : ℝ) : ℂ) * Complex.I := by rw [hdiv]
  have him_eq : (g w).im - w.im = (k : ℝ) * (2 * (b - a)) := by
    simpa [Complex.sub_im, Complex.add_im, Complex.ofReal_im] using congrArg Complex.im hk_diff
  have him_lt : |(g w).im - w.im| < b - a :=
    abs_lt.mpr ⟨by linarith [hw.1, hw.2, (hg_maps hw).1, (hg_maps hw).2],
      by linarith [hw.1, hw.2, (hg_maps hw).1, (hg_maps hw).2]⟩
  have hk0 : k = 0 := by
    rw [him_eq, abs_mul, abs_of_pos (mul_pos two_pos hba)] at him_lt
    have hk_bounds : -1 < k ∧ k < 1 := by exact_mod_cast (abs_lt.mp (by nlinarith : |(k : ℝ)| < 1))
    omega
  rw [hk0, Int.cast_zero, zero_mul, zero_mul, sub_eq_zero] at hk_diff
  exact hk_diff

/-- Every real horizontal translation `horizStripShift I hI c` lies in the centralizer of
`horizStripShift I hI r` on any open horizontal strip `horizStripOpen I hI`. -/
lemma horizStripShift_mem_riemannCentralizer (I : Set ℝ) (hI : IsOpen I) (c r : ℝ) :
    RiemannUnivalentSelfMap.ofBiholomorph (horizStripShift I hI c) ∈
      riemannCentralizer (RiemannUnivalentSelfMap.ofBiholomorph (horizStripShift I hI r)) :=
  mem_riemannCentralizer_iff_forall.mpr fun w ↦ Subtype.ext <| by
    simp only [RiemannUnivalentSelfMap.coe_ofBiholomorph, horizStripShift_apply]; ring

/-- Every element `g` of `riemannCentralizer (ofBiholomorph (horizStripShift (Ioo a b) _ 1))`
is a real horizontal translation `w ↦ w + c`. -/
theorem riemannCentralizer_horizStrip_shift_eq {a b : ℝ} (hab : a < b)
    {g : RiemannUnivalentSelfMap (horizStripOpen (Ioo a b) isOpen_Ioo)}
    (hg : g ∈ riemannCentralizer
      (RiemannUnivalentSelfMap.ofBiholomorph (horizStripShift (Ioo a b) isOpen_Ioo 1))) :
    ∃ c : ℝ, ∀ w : horizStripOpen (Ioo a b) isOpen_Ioo, (g w : ℂ) = w.1 + (c : ℂ) := by
  let G := opensToComplexFun (horizStripOpen (Ioo a b) isOpen_Ioo) (fun w ↦ (g w : ℂ))
  obtain ⟨hG_diff, hG_maps⟩ := differentiableOn_horizStrip_of_mdifferentiable g.mdifferentiable
  have hG_shift : ∀ w ∈ horizStrip (Ioo a b), G (w + 1) = G w + 1 := fun w hw ↦ by
    have hw' : w + 1 ∈ horizStrip (Ioo a b) := by simpa [mem_horizStrip_iff] using hw
    have hcomm := congrArg (fun x : horizStripOpen (Ioo a b) isOpen_Ioo ↦ (x : ℂ))
      ((mem_riemannCentralizer_iff_forall.mp hg) ⟨w, hw⟩)
    simp only [RiemannUnivalentSelfMap.coe_ofBiholomorph, horizStripShift_apply,
      Complex.ofReal_one] at hcomm
    change (g ⟨w, hw⟩ : ℂ) + 1 = (g ⟨w + 1, hw'⟩ : ℂ) at hcomm
    dsimp only [G]
    rw [opensToComplexFun_apply_of_mem _ hw', opensToComplexFun_apply_of_mem _ hw, ← hcomm]
  obtain ⟨c, hc⟩ := horizStrip_eq_add_real_of_comm_shift hab hG_diff hG_maps hG_shift
  exact ⟨c, fun w ↦ by simpa [G, opensToComplexFun_apply] using hc w.1 w.2⟩

/-- Complete characterization of `riemannCentralizer` of unit horizontal shift on a bounded
strip `S_{(a, b)}` (`a < b`). -/
theorem mem_riemannCentralizer_horizStrip_shift_iff {a b : ℝ} (hab : a < b)
    {g : RiemannUnivalentSelfMap (horizStripOpen (Ioo a b) isOpen_Ioo)} :
    g ∈ riemannCentralizer
      (RiemannUnivalentSelfMap.ofBiholomorph (horizStripShift (Ioo a b) isOpen_Ioo 1)) ↔
      ∃ c : ℝ,
        g = RiemannUnivalentSelfMap.ofBiholomorph (horizStripShift (Ioo a b) isOpen_Ioo c) := by
  refine ⟨fun hg ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ horizStripShift_mem_riemannCentralizer _ _ c 1⟩
  obtain ⟨c, hc⟩ := riemannCentralizer_horizStrip_shift_eq hab hg
  exact ⟨c, RiemannUnivalentMap.ext fun w ↦ Subtype.ext <| by
    simpa [RiemannUnivalentSelfMap.coe_ofBiholomorph, horizStripShift_apply] using hc w⟩

/-- Every element of `riemannCentralizer (ofBiholomorph (horizStripShift (Ioo a b) _ 1))`
is automatically a biholomorphic automorphism (bijective on `S_{(a, b)}`). -/
theorem bijective_of_mem_riemannCentralizer_horizStrip_shift {a b : ℝ} (hab : a < b)
    {g : RiemannUnivalentSelfMap (horizStripOpen (Ioo a b) isOpen_Ioo)}
    (hg : g ∈ riemannCentralizer
      (RiemannUnivalentSelfMap.ofBiholomorph (horizStripShift (Ioo a b) isOpen_Ioo 1))) :
    Function.Bijective g := by
  obtain ⟨c, rfl⟩ := (mem_riemannCentralizer_horizStrip_shift_iff hab).mp hg
  exact (horizStripShift (Ioo a b) isOpen_Ioo c).bijective

/-- Any two elements of `riemannCentralizer (ofBiholomorph (horizStripShift (Ioo a b) _ 1))`
commute. -/
theorem riemannCentralizer_horizStrip_shift_comm {a b : ℝ} (hab : a < b)
    {g₁ g₂ : RiemannUnivalentSelfMap (horizStripOpen (Ioo a b) isOpen_Ioo)}
    (hg₁ : g₁ ∈ riemannCentralizer
      (RiemannUnivalentSelfMap.ofBiholomorph (horizStripShift (Ioo a b) isOpen_Ioo 1)))
    (hg₂ : g₂ ∈ riemannCentralizer
      (RiemannUnivalentSelfMap.ofBiholomorph (horizStripShift (Ioo a b) isOpen_Ioo 1))) :
    g₁ * g₂ = g₂ * g₁ := by
  obtain ⟨c₁, rfl⟩ := (mem_riemannCentralizer_horizStrip_shift_iff hab).mp hg₁
  obtain ⟨c₂, rfl⟩ := (mem_riemannCentralizer_horizStrip_shift_iff hab).mp hg₂
  exact RiemannUnivalentMap.ext fun w ↦ Subtype.ext <| by
    simp only [RiemannUnivalentSelfMap.mul_apply, RiemannUnivalentSelfMap.coe_ofBiholomorph,
      horizStripShift_apply]; ring

/-- **Strip Holomorphic Model Corollary**: if `φ : UnivalentSelfMap unitDisc` admits a
holomorphic model `(S_{(a, b)}, h, z ↦ z + 1)` (`a < b`) and `ψ : UnivalentSelfMap unitDisc`
commutes with `φ`, then `h ∘ ψ = h + c` for some real constant `c : ℝ`. -/
theorem isHolomorphicModel_horizStrip_comm_shift_eq {φ ψ : UnivalentSelfMap unitDisc}
    {a b : ℝ} (hab : a < b) {h : unitDisc → horizStripOpen (Ioo a b) isOpen_Ioo}
    (hM : IsHolomorphicModel φ (horizStripOpen (Ioo a b) isOpen_Ioo) h
      (horizStripShift (Ioo a b) isOpen_Ioo 1))
    (hcomm : φ * ψ = ψ * φ) :
    ∃ c : ℝ, ∀ z : unitDisc, (h (ψ z) : ℂ) = (h z : ℂ) + (c : ℂ) := by
  have hinter : ∀ z : unitDisc,
      h (ψ (φ z)) = horizStripShift (Ioo a b) isOpen_Ioo 1 (h (ψ z)) := fun z ↦ by
    have hfz : φ (ψ z) = ψ (φ z) := DFunLike.congr_fun hcomm z
    rw [← hfz, hM.intertwine (ψ z)]
  obtain ⟨η, ⟨hη_diff, hη_h, hη_shift⟩, _⟩ :=
    hM.factorization_of_isHolomorphicModel (hM.mdifferentiable_h.comp ψ.mdifferentiable_unitDisc)
      (horizStripShift (Ioo a b) isOpen_Ioo 1) hinter
  let G := opensToComplexFun (horizStripOpen (Ioo a b) isOpen_Ioo) (fun w ↦ (η w : ℂ))
  obtain ⟨hG_diff, hG_maps⟩ := differentiableOn_horizStrip_of_mdifferentiable hη_diff
  have hG_shift : ∀ w ∈ horizStrip (Ioo a b), G (w + 1) = G w + 1 := fun w hw ↦ by
    have hw' : w + 1 ∈ horizStrip (Ioo a b) := by simpa [mem_horizStrip_iff] using hw
    have h1 := congrArg (fun x : horizStripOpen (Ioo a b) isOpen_Ioo ↦ (x : ℂ)) (hη_shift ⟨w, hw⟩)
    simp only [horizStripShift_apply, Complex.ofReal_one] at h1
    change (η ⟨w + 1, hw'⟩ : ℂ) = (η ⟨w, hw⟩ : ℂ) + 1 at h1
    dsimp only [G]
    rw [opensToComplexFun_apply_of_mem _ hw', opensToComplexFun_apply_of_mem _ hw, h1]
  obtain ⟨c, hc⟩ := horizStrip_eq_add_real_of_comm_shift hab hG_diff hG_maps hG_shift
  exact ⟨c, fun z ↦ by have h1 := hc (h z).1 (h z).2; rwa [opensToComplexFun_apply, hη_h z] at h1⟩

end HeinsStripLemma

/-! ### Horizontal Periodicity Bounds and Uniqueness of Abel Constants -/

section PeriodicBoundedness

/-- If `I : Set ℝ` is bounded above and below and a forward orbit `{w₀ + k * c | k : ℕ}` stays
inside `horizStrip I`, then `c.im = 0`. -/
lemma im_eq_zero_of_add_nat_mul_mem_horizStrip {I : Set ℝ}
    (hbb : BddBelow I) (hba : BddAbove I) {w₀ c : ℂ}
    (hmem : ∀ k : ℕ, w₀ + (k : ℂ) * c ∈ horizStrip I) :
    c.im = 0 := by
  obtain ⟨a, ha⟩ := hbb
  obtain ⟨b, hb⟩ := hba
  have him : ∀ k : ℕ, a ≤ w₀.im + (k : ℝ) * c.im ∧ w₀.im + (k : ℝ) * c.im ≤ b := fun k ↦
    have hk : w₀.im + (k : ℝ) * c.im ∈ I := by
      simpa [mem_horizStrip_iff, Complex.add_im, Complex.mul_im] using hmem k
    ⟨ha hk, hb hk⟩
  by_contra hc
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · obtain ⟨k, hk⟩ := exists_nat_gt ((w₀.im - a) / (-c.im))
    linarith [(him k).1, (div_lt_iff₀ (neg_pos.mpr hneg)).mp hk]
  · obtain ⟨k, hk⟩ := exists_nat_gt ((b - w₀.im) / c.im)
    linarith [(him k).2, (div_lt_iff₀ hpos).mp hk]

/-- Specialization of `im_eq_zero_of_add_nat_mul_mem_horizStrip` to bounded open intervals
`Ioo a b`. -/
lemma im_eq_zero_of_add_nat_mul_mem_horizStrip_Ioo {a b : ℝ} {w₀ c : ℂ}
    (hmem : ∀ k : ℕ, w₀ + (k : ℂ) * c ∈ horizStrip (Ioo a b)) :
    c.im = 0 :=
  im_eq_zero_of_add_nat_mul_mem_horizStrip bddBelow_Ioo bddAbove_Ioo hmem

/-- If `η` is continuous on the horizontal line `Im w = y₀` and satisfies `η (w + 1) = η w + 1`
there, then `w ↦ η w - w` is bounded on that line. -/
lemma norm_sub_id_bddOn_line_of_comm_shift_one {y₀ : ℝ} {η : ℂ → ℂ}
    (hcont : ContinuousOn η {w : ℂ | w.im = y₀})
    (hshift : ∀ x : ℝ,
      η ((x : ℂ) + (y₀ : ℂ) * Complex.I + 1) = η ((x : ℂ) + (y₀ : ℂ) * Complex.I) + 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ,
      ‖η ((x : ℂ) + (y₀ : ℂ) * Complex.I) - ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ ≤ M := by
  let line : ℝ → ℂ := fun x ↦ (x : ℂ) + (y₀ : ℂ) * Complex.I
  let f : ℝ → ℂ := fun x ↦ η (line x) - line x
  have hline_cont : Continuous line := Complex.continuous_ofReal.add continuous_const
  have hf_cont : Continuous f :=
    (hcont.comp_continuous hline_cont fun x ↦ by simp [line]).sub hline_cont
  have hf_per1 : ∀ x : ℝ, f (x + 1) = f x := fun x ↦ by
    have hline_add : line (x + 1) = line x + 1 := by dsimp only [line]; push_cast; ring
    dsimp only [f]; rw [hline_add, hshift x]; ring
  have hf_neg1 : ∀ x : ℝ, f (x - 1) = f x := fun x ↦ by
    simpa [sub_add_cancel] using (hf_per1 (x - 1)).symm
  have hf_int : ∀ (x : ℝ) (n : ℤ), f (x + (n : ℝ)) = f x := fun x n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hf_per1, ih]
    | pred k ih => rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, hf_neg1, ih]
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩
    (continuous_norm.comp hf_cont).continuousOn
  refine ⟨‖f x₀‖, norm_nonneg _, fun x ↦ ?_⟩
  calc ‖f x‖ = ‖f (Int.fract x + ((Int.floor x : ℤ) : ℝ))‖ := by
        conv_lhs => rw [← Int.fract_add_floor x]
    _ = ‖f (Int.fract x)‖ := by rw [hf_int]
    _ ≤ ‖f x₀‖ := hx₀ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- On a horizontal line `Im w = y₀`, continuity plus `η (w + 1) = η w + 1` and
`η (w + c₁) = η w + c₂` (`c₁ : ℝ`, `c₂ : ℂ`) forces `c₂ = (c₁ : ℂ)`. -/
lemma comm_shift_const_eq_of_line {y₀ : ℝ} {η : ℂ → ℂ}
    (hcont : ContinuousOn η {w : ℂ | w.im = y₀})
    (h1 : ∀ x : ℝ,
      η ((x : ℂ) + (y₀ : ℂ) * Complex.I + 1) = η ((x : ℂ) + (y₀ : ℂ) * Complex.I) + 1)
    {c₁ : ℝ} {c₂ : ℂ}
    (h2 : ∀ x : ℝ,
      η ((x : ℂ) + (y₀ : ℂ) * Complex.I + (c₁ : ℂ)) = η ((x : ℂ) + (y₀ : ℂ) * Complex.I) + c₂) :
    c₂ = (c₁ : ℂ) := by
  obtain ⟨M, _, hM⟩ := norm_sub_id_bddOn_line_of_comm_shift_one hcont h1
  let line : ℝ → ℂ := fun x ↦ (x : ℂ) + (y₀ : ℂ) * Complex.I
  let f : ℝ → ℂ := fun x ↦ η (line x) - line x
  have hf_step : ∀ x : ℝ, f (x + c₁) = f x + (c₂ - (c₁ : ℂ)) := fun x ↦ by
    have hline_add : line (x + c₁) = line x + (c₁ : ℂ) := by dsimp only [line]; push_cast; ring
    dsimp only [f]; rw [hline_add, h2 x]; ring
  have hf_iter : ∀ k : ℕ, f ((k : ℝ) * c₁) = f 0 + (k : ℂ) * (c₂ - (c₁ : ℂ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hf_step, ih]; push_cast; ring
  have hbound : ∀ k : ℕ, (k : ℝ) * ‖c₂ - (c₁ : ℂ)‖ ≤ M + M := fun k ↦ by
    calc (k : ℝ) * ‖c₂ - (c₁ : ℂ)‖
        = ‖(k : ℂ) * (c₂ - (c₁ : ℂ))‖ := by rw [norm_mul, Complex.norm_natCast]
      _ = ‖f ((k : ℝ) * c₁) - f 0‖ := by rw [hf_iter k, add_sub_cancel_left]
      _ ≤ ‖f ((k : ℝ) * c₁)‖ + ‖f 0‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM ((k : ℝ) * c₁)) (hM 0)
  by_contra hne
  obtain ⟨k, hk⟩ := exists_nat_gt ((M + M) / ‖c₂ - (c₁ : ℂ)‖)
  linarith [hbound k, (div_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mp hk]

/-- If `η` is continuous on a horizontal strip `horizStrip I` containing `y₀ : ℝ`, satisfies
`η (w + 1) = η w + 1` and `η (w + c₁) = η w + c₂` (`c₁ : ℝ`, `c₂ : ℂ`), then `c₂ = (c₁ : ℂ)`. -/
theorem horizStrip_comm_shift_const_eq_of_real {I : Set ℝ} {y₀ : ℝ} (hy₀ : y₀ ∈ I) {η : ℂ → ℂ}
    (hcont : ContinuousOn η (horizStrip I))
    (h1 : ∀ w ∈ horizStrip I, η (w + 1) = η w + 1)
    {c₁ : ℝ} {c₂ : ℂ}
    (h2 : ∀ w ∈ horizStrip I, η (w + (c₁ : ℂ)) = η w + c₂) :
    c₂ = (c₁ : ℂ) := by
  have hsub : {w : ℂ | w.im = y₀} ⊆ horizStrip I := fun w hw ↦ by change w.im ∈ I; rwa [hw]
  exact comm_shift_const_eq_of_line (hcont.mono hsub)
    (fun x ↦ h1 _ (hsub (by simp))) (fun x ↦ h2 _ (hsub (by simp)))

/-- Bounded-strip version of periodicity compatibility for potentially complex shifts `c₁, c₂ : ℂ`:
if `I` is bounded and `w₀ + k * c₁ ∈ horizStrip I` for all `k : ℕ`, then `c₁.im = 0` and
`c₂ = c₁`. -/
theorem horizStrip_comm_shift_const_eq {I : Set ℝ} (hbb : BddBelow I) (hba : BddAbove I)
    {w₀ : ℂ} {η : ℂ → ℂ} (hcont : ContinuousOn η (horizStrip I))
    (h1 : ∀ w ∈ horizStrip I, η (w + 1) = η w + 1)
    {c₁ c₂ : ℂ} (hmem : ∀ k : ℕ, w₀ + (k : ℂ) * c₁ ∈ horizStrip I)
    (h2 : ∀ w ∈ horizStrip I, η (w + c₁) = η w + c₂) :
    c₁.im = 0 ∧ c₂ = c₁ := by
  have him0 : c₁.im = 0 := im_eq_zero_of_add_nat_mul_mem_horizStrip hbb hba hmem
  have hc₁_eq : c₁ = (c₁.re : ℂ) := Complex.ext rfl him0
  have hw₀ : w₀.im ∈ I := by simpa [mem_horizStrip_iff] using hmem 0
  refine ⟨him0, ?_⟩
  rw [hc₁_eq] at h2 ⊢
  exact horizStrip_comm_shift_const_eq_of_real hw₀ hcont h1 h2

/-- **Uniqueness of Simultaneous Abel Constants on Bounded Strips**:
if `(S_{(a, b)}, h, z ↦ z + 1)` (`a < b`) is a holomorphic model of `φ : UnivalentSelfMap unitDisc`,
`ψ : unitDisc → unitDisc` satisfies `h (ψ z) = h z + c₁` (`c₁ : ℂ`), and `h₂ : unitDisc → ℂ`
is holomorphic and satisfies `h₂ (φ z) = h₂ z + 1` and `h₂ (ψ z) = h₂ z + c₂` (`c₂ : ℂ`),
then `c₁.im = 0` and `c₂ = c₁`. -/
theorem isHolomorphicModel_horizStrip_unique_abel_const {φ : UnivalentSelfMap unitDisc}
    {a b : ℝ} (hab : a < b) {h : unitDisc → horizStripOpen (Ioo a b) isOpen_Ioo}
    (hM : IsHolomorphicModel φ (horizStripOpen (Ioo a b) isOpen_Ioo) h
      (horizStripShift (Ioo a b) isOpen_Ioo 1))
    {ψ : unitDisc → unitDisc} {c₁ : ℂ}
    (hψ₁ : ∀ z : unitDisc, (h (ψ z) : ℂ) = (h z : ℂ) + c₁)
    {h₂ : unitDisc → ℂ} (hh₂ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h₂) {c₂ : ℂ}
    (h₂_φ : ∀ z : unitDisc, h₂ (φ z) = h₂ z + 1)
    (h₂_ψ : ∀ z : unitDisc, h₂ (ψ z) = h₂ z + c₂) :
    c₁.im = 0 ∧ c₂ = c₁ := by
  let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
  have hiter : ∀ k : ℕ, (h (ψ^[k] z₀) : ℂ) = (h z₀ : ℂ) + (k : ℂ) * c₁ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', hψ₁ (ψ^[k] z₀), ih]; push_cast; ring
  have hc₁_im : c₁.im = 0 :=
    im_eq_zero_of_add_nat_mul_mem_horizStrip_Ioo (a := a) (b := b) (w₀ := (h z₀ : ℂ)) fun k ↦ by
      rw [← hiter k]; exact (h (ψ^[k] z₀)).2
  have hc₁_eq : c₁ = (c₁.re : ℂ) := Complex.ext rfl hc₁_im
  obtain ⟨η, ⟨hη_diff, hη_h, hη_shift⟩, _⟩ := hM.factorization_of_isHolomorphicModel hh₂
    (complexShiftBiholomorph 1) fun z ↦ by rw [complexShiftBiholomorph_apply]; exact h₂_φ z
  have : ConnectedSpace (horizStripOpen (Ioo a b) isOpen_Ioo) := connectedSpace_horizStripOpen hab
  let η₁ := fun w ↦ η (horizStripShift (Ioo a b) isOpen_Ioo c₁.re w)
  let η₂ := fun w ↦ η w + c₂
  have heq_range : Set.EqOn η₁ η₂ (Set.range h) := by
    rintro _ ⟨z, rfl⟩
    have hshift_eq : horizStripShift (Ioo a b) isOpen_Ioo c₁.re (h z) = h (ψ z) :=
      Subtype.ext (by rw [horizStripShift_apply, ← hc₁_eq, ← hψ₁ z])
    dsimp only [η₁, η₂]
    rw [hshift_eq, hη_h (ψ z), h₂_ψ z, hη_h z]
  have hη_c : η₁ = η₂ := eq_of_eqOn_nonempty_isOpen
    (hη_diff.comp (mdifferentiable_biholomorph (horizStripShift (Ioo a b) isOpen_Ioo c₁.re)))
    (hη_diff.add mdifferentiable_const) hM.isOpen_range_h ⟨h z₀, ⟨z₀, rfl⟩⟩ heq_range
  let η_ℂ := opensToComplexFun (horizStripOpen (Ioo a b) isOpen_Ioo) η
  have hηℂ_1 : ∀ w ∈ horizStrip (Ioo a b), η_ℂ (w + 1) = η_ℂ w + 1 := fun w hw ↦ by
    have hw' : w + 1 ∈ horizStrip (Ioo a b) := by simpa [mem_horizStrip_iff] using hw
    have h1 := hη_shift ⟨w, hw⟩; rw [complexShiftBiholomorph_apply] at h1
    change η ⟨w + 1, hw'⟩ = η ⟨w, hw⟩ + 1 at h1
    dsimp only [η_ℂ]
    rw [opensToComplexFun_apply_of_mem _ hw', opensToComplexFun_apply_of_mem _ hw, h1]
  have hηℂ_c : ∀ w ∈ horizStrip (Ioo a b), η_ℂ (w + (c₁.re : ℂ)) = η_ℂ w + c₂ := fun w hw ↦ by
    have hw' : w + (c₁.re : ℂ) ∈ horizStrip (Ioo a b) := by simpa [mem_horizStrip_iff] using hw
    have h1 := congrFun hη_c ⟨w, hw⟩
    change η ⟨w + (c₁.re : ℂ), hw'⟩ = η ⟨w, hw⟩ + c₂ at h1
    dsimp only [η_ℂ]
    rw [opensToComplexFun_apply_of_mem _ hw', opensToComplexFun_apply_of_mem _ hw, h1]
  refine ⟨hc₁_im, ?_⟩
  rw [hc₁_eq]
  exact horizStrip_comm_shift_const_eq_of_real (y₀ := (a + b) / 2) (by constructor <;> linarith)
    (differentiableOn_opensToComplexFun_of_mdifferentiable hη_diff).continuousOn hηℂ_1 hηℂ_c

end PeriodicBoundedness

end Papers.arxiv_2311_04134

end
