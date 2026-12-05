module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, Erik Wu, "Online minimum
   search for Brownian motion and the Cauchy process: Multiple approaches", arXiv:2312.17705,
   https://arxiv.org/abs/2312.17705. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_17705.SlitDiscMap
public import Papers.arxiv_2312_17705.WalkStrip

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Reflection.Line
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Arcsine Edge-Limit Harmonic Measure and Reflected Strip Harmonic Pullback

This module formalizes the remaining conformal-harmonic ingredients of Theorem 4.1 in Starr and
Wu (2023):
* the canonical upper-half-plane strip conformal map `canonicalStripMap` and the arcsine edge-limit
  harmonic measure `arcsineEdgeLimitMeasure` (`ω̃(·, Γ, ∞)`) on `topArc w`, establishing its
  probability-measure property, support on `topArc w`, and equality of its expectation with
  `symmetricDiskHarmonic φ f 0`;
* the boundary-continuous inverse strip map `stripInv` on `closure (stripDomain w)` and its
  mapping properties on `topArc w`, `leftWall \ {0}`, and `rightWall \ {1}`;
* the reflected strip harmonic pullback `stripHarmonicPullback` (`h̃`) on
  `closure (reflectedStripDomain w)`, proving continuity up to `frontier (reflectedStripDomain w)`,
  uniform boundedness, boundary agreement, reflection/periodicity symmetries, and harmonicity on
  `reflectedStripDomain w` via affine-line Schwarz reflection across vertical fold lines, under
  standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_17705

open Bornology Complex Filter Function InnerProductSpace MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ENNReal NNReal

/-! ## Section 1: Arcsine Edge-Limit Harmonic Measure `ω̃(·, Γ, ∞)` -/

/-- Canonical conformal map `φ : ℍ⁺ → 𝒰` sending `∞ ↦ ∞` and `[0, 1]` onto `topArc w`. -/
noncomputable def canonicalStripMap (w : BridgeWalk) : ℂ → ℂ :=
  Classical.choose (exists_isStripConformalMap w)

theorem canonicalStripMap_def (w : BridgeWalk) :
    canonicalStripMap w = Classical.choose (exists_isStripConformalMap w) := by rfl

/-- `canonicalStripMap w` satisfies `IsStripConformalMap w`. -/
theorem isStripConformalMap_canonicalStripMap (w : BridgeWalk) :
    IsStripConformalMap w (canonicalStripMap w) :=
  Classical.choose_spec (exists_isStripConformalMap w)

/-- Standard arcsine probability density `(π * √(x * (1 - x)))⁻¹` supported on `(0, 1)`. -/
noncomputable def arcsineDensity (x : ℝ) : ℝ :=
  if x ∈ Ioo (0 : ℝ) 1 then (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ else 0

theorem arcsineDensity_def (x : ℝ) :
    arcsineDensity x = if x ∈ Ioo (0 : ℝ) 1 then (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ else 0 := by
  rfl

theorem arcsineDensity_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    arcsineDensity x = (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ :=
  ite_eq_left_iff.mpr fun h => absurd hx h

theorem arcsineDensity_of_not_mem_Ioo {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    arcsineDensity x = 0 :=
  ite_eq_right_iff.mpr fun h => absurd h hx

theorem arcsineDensity_nonneg (x : ℝ) : 0 ≤ arcsineDensity x := by
  rw [arcsineDensity_def]
  split_ifs
  · positivity
  · exact le_rfl

private lemma integral_inv_sqrt_mul_one_sub :
    ∫ x in (0 : ℝ)..1, (Real.sqrt (x * (1 - x)))⁻¹ = Real.pi := by
  let w₀ := BridgeWalk.flat
  let φ₀ := canonicalStripMap w₀
  have hφ₀ : IsStripConformalMap w₀ φ₀ := isStripConformalMap_canonicalStripMap w₀
  have hz := symmetricDiskHarmonic_zero hφ₀
    (continuousOn_const : ContinuousOn (fun _ : ℂ => (1 : ℝ)) (topArc w₀))
  have h0 : symmetricDiskHarmonic φ₀ (fun _ : ℂ => (1 : ℝ)) 0 = 1 := by
    rw [symmetricDiskHarmonic_of_norm_lt_one φ₀ _ (by simp)]
    have hbd1 : symmetricDiskBoundaryData φ₀ (fun _ : ℂ => (1 : ℝ)) = fun _ : ℂ => (1 : ℝ) :=
      funext fun _ => symmetricDiskBoundaryData_apply _ _ _
    rw [hbd1]
    exact TauCeti.planarPoissonIntegral_const (by simp : (0 : ℂ) ∈ ball 0 |(1 : ℝ)|) (1 : ℝ)
  rw [h0] at hz
  simp only [one_div] at hz
  have hpi : Real.pi * 1 =
      Real.pi * (Real.pi⁻¹ * ∫ x in (0 : ℝ)..1, (Real.sqrt (x * (1 - x)))⁻¹) :=
    congrArg (Real.pi * ·) hz
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul] at hpi
  exact hpi.symm

private lemma intervalIntegrable_inv_sqrt_mul_one_sub :
    IntervalIntegrable (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹) volume 0 1 := by
  by_contra hnot
  have h0 := intervalIntegral.integral_undef hnot
  rw [integral_inv_sqrt_mul_one_sub] at h0
  exact Real.pi_ne_zero h0

/-- The arcsine density is Lebesgue-integrable on `ℝ`. -/
theorem integrable_arcsineDensity : Integrable arcsineDensity volume := by
  have hint_Ioo : IntegrableOn (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹) (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      intervalIntegrable_inv_sqrt_mul_one_sub
  have hmul_Ioo : IntegrableOn arcsineDensity (Ioo 0 1) volume := by
    refine (hint_Ioo.const_mul Real.pi⁻¹).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)
    rw [arcsineDensity_of_mem_Ioo hx, mul_inv]
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hmul_Ioo
  exact Function.support_subset_iff'.mpr fun _ hx => arcsineDensity_of_not_mem_Ioo hx

/-- The arcsine density integrates to `1` over `ℝ`. -/
theorem integral_arcsineDensity_eq_one : ∫ x : ℝ, arcsineDensity x = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      fun _ hx => arcsineDensity_of_not_mem_Ioo hx,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∫ x in (0 : ℝ)..1, arcsineDensity x =
      ∫ x in (0 : ℝ)..1, Real.pi⁻¹ * (Real.sqrt (x * (1 - x)))⁻¹ := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rcases hx.2.eq_or_lt with rfl | hx1
    · rw [arcsineDensity_of_not_mem_Ioo (by simp)]
      simp
    · rw [arcsineDensity_of_mem_Ioo ⟨hx.1, hx1⟩, mul_inv]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_sqrt_mul_one_sub,
    inv_mul_cancel₀ Real.pi_ne_zero]

private lemma measurable_arcsineDensity : Measurable arcsineDensity := by
  unfold arcsineDensity
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

private lemma isClosed_topArc (w : BridgeWalk) : IsClosed (topArc w) := by
  have hset : topArc w =
      {z : ℂ | 0 ≤ z.re} ∩ ({z : ℂ | z.re ≤ 1} ∩ {z : ℂ | z.im = w.interp z.re}) := by
    ext z; simp [mem_topArc_iff]
  rw [hset]
  exact (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_re continuous_const).inter
      (isClosed_eq continuous_im (w.continuous_interp.comp continuous_re)))

/-- Edge-limit harmonic measure `ω̃(·, Γ, ∞)` on `topArc w`, defined as the pushforward of the
arcsine probability measure on `(0, 1)` under `canonicalStripMap w`. -/
noncomputable def arcsineEdgeLimitMeasure (w : BridgeWalk) : Measure ℂ :=
  (volume.withDensity (fun x : ℝ => ENNReal.ofReal (arcsineDensity x))).map
    (fun x : ℝ => canonicalStripMap w (x : ℂ))

theorem arcsineEdgeLimitMeasure_def (w : BridgeWalk) :
    arcsineEdgeLimitMeasure w =
      (volume.withDensity (fun x : ℝ => ENNReal.ofReal (arcsineDensity x))).map
        (fun x : ℝ => canonicalStripMap w (x : ℂ)) := by rfl

private lemma isProbabilityMeasure_arcsineVolume :
    IsProbabilityMeasure
      (volume.withDensity (fun x : ℝ => ENNReal.ofReal (arcsineDensity x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_arcsineDensity
      (Eventually.of_forall arcsineDensity_nonneg),
    integral_arcsineDensity_eq_one, ENNReal.ofReal_one]

/-- The arcsine edge-limit measure `arcsineEdgeLimitMeasure w` is a probability measure. -/
theorem isProbabilityMeasure_arcsineEdgeLimitMeasure (w : BridgeWalk) :
    IsProbabilityMeasure (arcsineEdgeLimitMeasure w) := by
  have := isProbabilityMeasure_arcsineVolume
  have hc : Continuous (fun x : ℝ => canonicalStripMap w (x : ℂ)) :=
    (isStripConformalMap_canonicalStripMap w).continuousOn.comp_continuous continuous_ofReal
      fun _ => by simp
  rw [arcsineEdgeLimitMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr this

/-- `arcsineEdgeLimitMeasure w` is concentrated on `topArc w`. -/
theorem ae_mem_topArc_arcsineEdgeLimitMeasure (w : BridgeWalk) :
    ∀ᵐ ζ ∂arcsineEdgeLimitMeasure w, ζ ∈ topArc w := by
  have hc : Continuous (fun x : ℝ => canonicalStripMap w (x : ℂ)) :=
    (isStripConformalMap_canonicalStripMap w).continuousOn.comp_continuous continuous_ofReal
      fun _ => by simp
  rw [arcsineEdgeLimitMeasure_def]
  refine (ae_map_iff hc.measurable.aemeasurable (isClosed_topArc w).measurableSet).mpr ?_
  rw [ae_withDensity_iff (measurable_arcsineDensity.ennreal_ofReal)]
  refine Eventually.of_forall fun x hx => ?_
  have hpos : 0 < arcsineDensity x := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)
  have hx_mem : x ∈ Ioo (0 : ℝ) 1 := by
    by_contra hnot
    rw [arcsineDensity_of_not_mem_Ioo hnot] at hpos
    exact lt_irrefl 0 hpos
  exact (isStripConformalMap_canonicalStripMap w).bijOn_topArc.mapsTo ⟨hx_mem.1.le, hx_mem.2.le⟩

/-- Integration against `arcsineEdgeLimitMeasure w` evaluates to the arcsine-weighted integral
along `[0, 1]` for any upper-half-plane strip conformal map `φ`. -/
theorem integral_arcsineEdgeLimitMeasure_eq {w : BridgeWalk} {φ : ℂ → ℂ}
    (hφ : IsStripConformalMap w φ) {f : ℂ → ℝ} (hf : ContinuousOn f (topArc w)) :
    ∫ ζ, f ζ ∂arcsineEdgeLimitMeasure w =
      Real.pi⁻¹ * ∫ x in (0 : ℝ)..1, f (φ (x : ℂ)) / Real.sqrt (x * (1 - x)) := by
  let g : ℝ → ℂ := fun x => canonicalStripMap w (x : ℂ)
  have hg_cont : Continuous g :=
    (isStripConformalMap_canonicalStripMap w).continuousOn.comp_continuous continuous_ofReal
      fun _ => by simp
  have hrestrict : (arcsineEdgeLimitMeasure w).restrict (topArc w) = arcsineEdgeLimitMeasure w :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_topArc_arcsineEdgeLimitMeasure w)
  have hf_aesm : AEStronglyMeasurable f (arcsineEdgeLimitMeasure w) := by
    rw [← hrestrict]
    exact hf.aestronglyMeasurable (isClosed_topArc w).measurableSet
  let densNN : ℝ → ℝ≥0 := fun x => ⟨arcsineDensity x, arcsineDensity_nonneg x⟩
  have hdens_eq : (fun x : ℝ => ENNReal.ofReal (arcsineDensity x)) =
      fun x : ℝ => (densNN x : ℝ≥0∞) :=
    funext fun x => ENNReal.ofReal_eq_coe_nnreal (arcsineDensity_nonneg x)
  rw [arcsineEdgeLimitMeasure_def, integral_map hg_cont.measurable.aemeasurable hf_aesm,
    hdens_eq, integral_withDensity_eq_integral_smul measurable_arcsineDensity.subtype_mk]
  have hsmul_eq (x : ℝ) : densNN x • f (g x) = arcsineDensity x * f (g x) := rfl
  refine (integral_congr_ae (Eventually.of_forall hsmul_eq)).trans ?_
  have hcomp_zero : ∀ x ∈ (Ioo (0 : ℝ) 1)ᶜ, arcsineDensity x * f (g x) = 0 := by
    intro x hx
    rw [arcsineDensity_of_not_mem_Ioo hx, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_zero,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∫ x in (0 : ℝ)..1, arcsineDensity x * f (g x) =
      ∫ x in (0 : ℝ)..1, Real.pi⁻¹ * (f (φ (x : ℂ)) / Real.sqrt (x * (1 - x))) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rcases hx.2.eq_or_lt with rfl | hx1
    · rw [arcsineDensity_of_not_mem_Ioo (by simp), zero_mul]
      simp
    · have hφ_eq : g x = φ (x : ℂ) :=
        eqOn_of_isStripConformalMap (isStripConformalMap_canonicalStripMap w) hφ (by simp)
      rw [arcsineDensity_of_mem_Ioo ⟨hx.1, hx1⟩, hφ_eq, mul_inv]
      ring
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- The value of `symmetricDiskHarmonic φ f` at the origin equals the expectation of `f` under
`arcsineEdgeLimitMeasure w`. -/
theorem symmetricDiskHarmonic_zero_eq_integral_arcsineEdgeLimitMeasure {w : BridgeWalk}
    {φ : ℂ → ℂ} (hφ : IsStripConformalMap w φ) {f : ℂ → ℝ} (hf : ContinuousOn f (topArc w)) :
    symmetricDiskHarmonic φ f 0 = ∫ ζ, f ζ ∂arcsineEdgeLimitMeasure w :=
  (symmetricDiskHarmonic_zero hφ hf).trans (integral_arcsineEdgeLimitMeasure_eq hφ hf).symm

/-! ## Section 2: Inverse Strip Map `stripInv` -/

/-- Inverse strip conformal map on `closure (stripDomain w)`, taking values in `{z | 0 ≤ z.im}`. -/
noncomputable def stripInv (_w : BridgeWalk) (φ : ℂ → ℂ) : ℂ → ℂ :=
  Function.invFunOn φ {z : ℂ | 0 ≤ z.im}

theorem stripInv_def (w : BridgeWalk) (φ : ℂ → ℂ) :
    stripInv w φ = Function.invFunOn φ {z : ℂ | 0 ≤ z.im} := by rfl

/-- Left-inverse identity `stripInv w φ (φ u) = u` on `{u | 0 ≤ u.im}`. -/
theorem stripInv_apply_of_mem {w : BridgeWalk} {φ : ℂ → ℂ} (hφ : IsStripConformalMap w φ)
    {u : ℂ} (hu : 0 ≤ u.im) :
    stripInv w φ (φ u) = u :=
  hφ.bijOn_im_nonneg.injOn
    (invFunOn_mem (hφ.bijOn_im_nonneg.surjOn (hφ.bijOn_im_nonneg.mapsTo hu))) hu
    (invFunOn_eq (hφ.bijOn_im_nonneg.surjOn (hφ.bijOn_im_nonneg.mapsTo hu)))

/-- Right-inverse identity `φ (stripInv w φ ζ) = ζ` on `closure (stripDomain w)`. -/
theorem apply_stripInv_of_mem {w : BridgeWalk} {φ : ℂ → ℂ} (hφ : IsStripConformalMap w φ)
    {ζ : ℂ} (hζ : ζ ∈ closure (stripDomain w)) :
    φ (stripInv w φ ζ) = ζ :=
  invFunOn_eq (hφ.bijOn_im_nonneg.surjOn hζ)

/-- On `closure (stripDomain w)`, `stripInv w φ` takes values in the closed upper half-plane. -/
theorem stripInv_im_nonneg {w : BridgeWalk} {φ : ℂ → ℂ} (hφ : IsStripConformalMap w φ)
    {ζ : ℂ} (hζ : ζ ∈ closure (stripDomain w)) :
    0 ≤ (stripInv w φ ζ).im :=
  invFunOn_mem (hφ.bijOn_im_nonneg.surjOn hζ)

private noncomputable def homeomorphOfClosedProperBijOn {s t : Set ℂ} {f : ℂ → ℂ}
    (hs : IsClosed s) (hc : ContinuousOn f s) (hbij : BijOn f s t)
    (hinf : Tendsto f (cobounded ℂ ⊓ 𝓟 s) (cobounded ℂ)) : s ≃ₜ t :=
  let e : s ≃ t := hbij.equiv f
  have he_cont : Continuous e := hc.mapsToRestrict hbij.mapsTo
  have he_proper : IsProperMap e := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨he_cont, fun K hK => ?_⟩
    obtain ⟨R, hKR⟩ := (hK.image continuous_subtype_val).isBounded.subset_closedBall 0
    have hmem : (closedBall (0 : ℂ) R)ᶜ ∈ cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact]
      exact (isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact
    have hev : ∀ᶠ z : ℂ in cobounded ℂ, z ∈ s → f z ∉ closedBall (0 : ℂ) R :=
      eventually_inf_principal.mp (hinf hmem)
    obtain ⟨B, -, hB⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.mp hev
    let P : Set ℂ := ((↑) : s → ℂ) '' (e ⁻¹' K)
    have hP_bdd : IsBounded P := isBounded_closedBall.subset fun _ ⟨x, hx, hy⟩ => by
      subst hy
      by_contra hnot
      exact hB hnot x.2 (hKR ⟨e x, hx, rfl⟩)
    have hP_closed : IsClosed P :=
      hs.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.isClosed.preimage he_cont)
    exact IsInducing.subtypeVal.isCompact_iff.mpr
      (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hP_closed, hP_bdd⟩)
  { toEquiv := e
    continuous_toFun := he_cont
    continuous_invFun := continuous_iff_isClosed.mpr fun F hF => by
      change IsClosed (e.symm ⁻¹' F)
      rw [← e.image_eq_preimage_symm F]
      exact he_proper.isClosedMap F hF }

/-- `stripInv w φ` is continuous up to the boundary on `closure (stripDomain w)`. -/
theorem continuousOn_stripInv {w : BridgeWalk} {φ : ℂ → ℂ} (hφ : IsStripConformalMap w φ) :
    ContinuousOn (stripInv w φ) (closure (stripDomain w)) := by
  let hs : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const continuous_im
  let E : {z : ℂ | 0 ≤ z.im} ≃ₜ closure (stripDomain w) :=
    homeomorphOfClosedProperBijOn hs hφ.continuousOn hφ.bijOn_im_nonneg hφ.tendsto_cobounded
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun : (closure (stripDomain w)).domRestrict (stripInv w φ) = fun y => (E.symm y : ℂ) := by
    ext y
    exact hφ.bijOn_im_nonneg.injOn (stripInv_im_nonneg hφ y.2) (E.symm y).2
      ((apply_stripInv_of_mem hφ y.2).trans (congrArg Subtype.val (E.apply_symm_apply y)).symm)
  rw [hfun]
  exact continuous_subtype_val.comp E.symm.continuous

/-- `stripInv w φ` is holomorphic on `stripDomain w`. -/
theorem differentiableOn_stripInv {w : BridgeWalk} {φ : ℂ → ℂ} (hφ : IsStripConformalMap w φ) :
    DifferentiableOn ℂ (stripInv w φ) (stripDomain w) := by
  have hinv := hφ.differentiableOn.invFunOn isOpen_upperHalfPlaneSet
    hφ.bijOn_upperHalfPlaneSet.injOn
  rw [hφ.bijOn_upperHalfPlaneSet.image_eq] at hinv
  refine hinv.congr fun y hy => ?_
  have hy_ex := hφ.bijOn_upperHalfPlaneSet.surjOn hy
  have hy_im : 0 < (invFunOn φ upperHalfPlaneSet y).im := by
    simpa [upperHalfPlaneSet] using invFunOn_mem hy_ex
  exact hφ.bijOn_im_nonneg.injOn (stripInv_im_nonneg hφ (subset_closure hy)) hy_im.le
    ((apply_stripInv_of_mem hφ (subset_closure hy)).trans (invFunOn_eq hy_ex).symm)

/-- `stripInv w φ` maps `stripDomain w` into `upperHalfPlaneSet`. -/
theorem mapsTo_stripInv_stripDomain {w : BridgeWalk} {φ : ℂ → ℂ} (hφ : IsStripConformalMap w φ) :
    MapsTo (stripInv w φ) (stripDomain w) upperHalfPlaneSet := by
  intro ζ hζ
  obtain ⟨u, hu, rfl⟩ := hφ.bijOn_upperHalfPlaneSet.surjOn hζ
  rwa [stripInv_apply_of_mem hφ (le_of_lt hu)]

/-- On `closure (stripDomain w)`, `stripInv w φ ζ ∈ [0, 1]` iff `ζ ∈ topArc w`. -/
theorem stripInv_topArc_iff {w : BridgeWalk} {φ : ℂ → ℂ} (hφ : IsStripConformalMap w φ)
    {ζ : ℂ} (hζ : ζ ∈ closure (stripDomain w)) :
    stripInv w φ ζ ∈ ((↑) : ℝ → ℂ) '' Icc 0 1 ↔ ζ ∈ topArc w := by
  constructor
  · rintro ⟨x, hx, hxu⟩
    have h1 := apply_stripInv_of_mem hφ hζ
    rw [← hxu] at h1
    rw [← h1]
    exact hφ.bijOn_topArc.mapsTo hx
  · intro htop
    obtain ⟨x, hx, hfx⟩ := hφ.bijOn_topArc.surjOn htop
    refine ⟨x, hx, ?_⟩
    dsimp only at hfx
    rw [← hfx, stripInv_apply_of_mem hφ (by simp)]

/-- Along `leftWall \ {0}`, `stripInv w φ` maps into `(1, ∞)`. -/
theorem stripInv_leftWall_sub_zero {w : BridgeWalk} {φ : ℂ → ℂ} (hφ : IsStripConformalMap w φ)
    {ζ : ℂ} (hζ : ζ ∈ leftWall \ {0}) :
    ∃ x : ℝ, 1 < x ∧ stripInv w φ ζ = (x : ℂ) := by
  have hmem : ζ ∈ (fun x : ℝ => φ (x : ℂ)) '' Ioi 1 := hφ.boundary_endpoints.2.2.1.symm ▸ hζ
  obtain ⟨x, hx1, hfx⟩ := hmem
  refine ⟨x, hx1, ?_⟩
  dsimp only at hfx
  rw [← hfx, stripInv_apply_of_mem hφ (by simp)]

/-- Along `rightWall \ {1}`, `stripInv w φ` maps into `(-∞, 0)`. -/
theorem stripInv_rightWall_sub_one {w : BridgeWalk} {φ : ℂ → ℂ} (hφ : IsStripConformalMap w φ)
    {ζ : ℂ} (hζ : ζ ∈ rightWall \ {1}) :
    ∃ x : ℝ, x < 0 ∧ stripInv w φ ζ = (x : ℂ) := by
  have hmem : ζ ∈ (fun x : ℝ => φ (x : ℂ)) '' Iio 0 := hφ.boundary_endpoints.2.2.2.symm ▸ hζ
  obtain ⟨x, hx0, hfx⟩ := hmem
  refine ⟨x, hx0, ?_⟩
  dsimp only at hfx
  rw [← hfx, stripInv_apply_of_mem hφ (by simp)]

/-! ## Section 3: Reflected Strip Harmonic Pullback `h̃` on `closure (reflectedStripDomain w)` -/

/-- Reflected strip harmonic pullback `h̃` on `closure (reflectedStripDomain w)`: equals
`f (stripReflect z)` when `stripReflect z ∈ topArc w` and
`symmetricDiskHarmonic φ f (uhpToSlitDisc (stripInv w φ (stripReflect z)))` otherwise. -/
noncomputable def stripHarmonicPullback (w : BridgeWalk) (φ : ℂ → ℂ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  @ite _ (stripReflect z ∈ topArc w) (Classical.propDecidable _)
    (f (stripReflect z))
    (symmetricDiskHarmonic φ f (uhpToSlitDisc (stripInv w φ (stripReflect z))))

theorem stripHarmonicPullback_def (w : BridgeWalk) (φ : ℂ → ℂ) (f : ℂ → ℝ) (z : ℂ) :
    stripHarmonicPullback w φ f z =
      @ite _ (stripReflect z ∈ topArc w) (Classical.propDecidable _)
        (f (stripReflect z))
        (symmetricDiskHarmonic φ f (uhpToSlitDisc (stripInv w φ (stripReflect z)))) := by rfl

private lemma stripHarmonicPullback_of_mem_topArc (w : BridgeWalk) (φ : ℂ → ℂ) (f : ℂ → ℝ)
    {z : ℂ} (hz : stripReflect z ∈ topArc w) :
    stripHarmonicPullback w φ f z = f (stripReflect z) := by
  classical
  exact ite_eq_left_iff.mpr fun h => absurd hz h

private lemma stripHarmonicPullback_of_not_mem_topArc (w : BridgeWalk) (φ : ℂ → ℂ) (f : ℂ → ℝ)
    {z : ℂ} (hz : stripReflect z ∉ topArc w) :
    stripHarmonicPullback w φ f z =
      symmetricDiskHarmonic φ f (uhpToSlitDisc (stripInv w φ (stripReflect z))) := by
  classical
  exact ite_eq_right_iff.mpr fun h => absurd h hz

private lemma mem_closure_reflectedStripDomain_iff {w : BridgeWalk} {z : ℂ} :
    z ∈ closure (reflectedStripDomain w) ↔ z.im ≤ w.interp (foldStrip z.re) := by
  have hcl : closure (reflectedStripDomain w) =
      reflectedStripDomain w ∪ frontier (reflectedStripDomain w) := by
    rw [(isOpen_reflectedStripDomain w).frontier_eq, union_sdiff_cancel subset_closure]
  rw [hcl, mem_union, mem_reflectedStripDomain_iff, frontier_reflectedStripDomain]
  exact ⟨fun h => h.elim le_of_lt le_of_eq, fun h => h.lt_or_eq⟩

private lemma mapsTo_stripReflect_closure (w : BridgeWalk) :
    MapsTo stripReflect (closure (reflectedStripDomain w)) (closure (stripDomain w)) := by
  intro z hz
  rw [closure_stripDomain w]
  refine ⟨?_, ?_, ?_⟩
  · rw [stripReflect_re]; exact (foldStrip_mem_Icc z.re).1
  · rw [stripReflect_re]; exact (foldStrip_mem_Icc z.re).2
  · simpa using mem_closure_reflectedStripDomain_iff.mp hz

private lemma stripInv_stripReflect_not_mem_Icc {w : BridgeWalk} {φ : ℂ → ℂ}
    (hφ : IsStripConformalMap w φ) {z : ℂ} (hz : z ∈ closure (reflectedStripDomain w))
    (hnot : stripReflect z ∉ topArc w) :
    stripInv w φ (stripReflect z) ∉ ((↑) : ℝ → ℂ) '' Icc 0 1 := by
  rw [stripInv_topArc_iff hφ (mapsTo_stripReflect_closure w hz)]
  exact hnot

/-- Along `frontier (reflectedStripDomain w)`, `stripHarmonicPullback` agrees with
`f ∘ stripReflect`. -/
theorem stripHarmonicPullback_eq_of_mem_frontier {w : BridgeWalk} (φ : ℂ → ℂ) (f : ℂ → ℝ)
    {z : ℂ} (hz : z ∈ frontier (reflectedStripDomain w)) :
    stripHarmonicPullback w φ f z = f (stripReflect z) := by
  apply stripHarmonicPullback_of_mem_topArc
  rw [stripReflect_mem_topArc_iff]
  rwa [frontier_reflectedStripDomain] at hz

/-- Uniform bound on `stripHarmonicPullback w φ f` over `closure (reflectedStripDomain w)`. -/
theorem abs_stripHarmonicPullback_le {w : BridgeWalk} {φ : ℂ → ℂ} {f : ℂ → ℝ} {M : ℝ}
    (hφ : IsStripConformalMap w φ) (hf : ContinuousOn f (topArc w))
    (hM : ∀ ζ ∈ topArc w, |f ζ| ≤ M) {z : ℂ} (hz : z ∈ closure (reflectedStripDomain w)) :
    |stripHarmonicPullback w φ f z| ≤ M := by
  let _ := hz
  by_cases htop : stripReflect z ∈ topArc w
  · rw [stripHarmonicPullback_of_mem_topArc w φ f htop]
    exact hM _ htop
  · rw [stripHarmonicPullback_of_not_mem_topArc w φ f htop]
    exact norm_symmetricDiskHarmonic_le hφ hf hM (uhpToSlitDisc_mem_closedBall _)

private lemma stripReflect_neg_conj (z : ℂ) : stripReflect (-conj z) = stripReflect z := by
  apply Complex.ext <;> simp [stripReflect_def]

private lemma stripReflect_two_sub_conj (z : ℂ) : stripReflect (2 - conj z) = stripReflect z := by
  apply Complex.ext <;> simp [stripReflect_def]

private lemma stripReflect_add_two (z : ℂ) : stripReflect (z + 2) = stripReflect z := by
  apply Complex.ext <;> simp [stripReflect_def]

private lemma foldStrip_add_two_mul_int (x : ℝ) (m : ℤ) :
    foldStrip (x + 2 * (m : ℝ)) = foldStrip x := by
  rw [foldStrip_def, foldStrip_def]
  have harg : Real.pi * (x + 2 * (m : ℝ)) = Real.pi * x + m * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private lemma stripReflect_add_two_mul_int (z : ℂ) (m : ℤ) :
    stripReflect (z + ((2 * (m : ℝ) : ℝ) : ℂ)) = stripReflect z := by
  apply Complex.ext <;> simp [stripReflect_def, foldStrip_add_two_mul_int]

/-- Even reflection symmetry of `stripHarmonicPullback` across the vertical axis `z.re = 0`. -/
@[simp]
theorem stripHarmonicPullback_neg_re (w : BridgeWalk) (φ : ℂ → ℂ) (f : ℂ → ℝ) (z : ℂ) :
    stripHarmonicPullback w φ f (-conj z) = stripHarmonicPullback w φ f z := by
  rw [stripHarmonicPullback_def, stripHarmonicPullback_def, stripReflect_neg_conj]

/-- Even reflection symmetry of `stripHarmonicPullback` across the vertical line `z.re = 1`. -/
@[simp]
theorem stripHarmonicPullback_two_sub_re (w : BridgeWalk) (φ : ℂ → ℂ) (f : ℂ → ℝ) (z : ℂ) :
    stripHarmonicPullback w φ f (2 - conj z) = stripHarmonicPullback w φ f z := by
  rw [stripHarmonicPullback_def, stripHarmonicPullback_def, stripReflect_two_sub_conj]

/-- Horizontal `2`-periodicity of `stripHarmonicPullback`. -/
@[simp]
theorem stripHarmonicPullback_add_two_re (w : BridgeWalk) (φ : ℂ → ℂ) (f : ℂ → ℝ) (z : ℂ) :
    stripHarmonicPullback w φ f (z + 2) = stripHarmonicPullback w φ f z := by
  rw [stripHarmonicPullback_def, stripHarmonicPullback_def, stripReflect_add_two]

private lemma tendsto_disk_branch_at_frontier {w : BridgeWalk} {φ : ℂ → ℂ} {f : ℂ → ℝ}
    (hφ : IsStripConformalMap w φ) (hf : ContinuousOn f (topArc w))
    {z₀ : ℂ} (hz₀ : z₀ ∈ frontier (reflectedStripDomain w)) :
    Tendsto
      (fun z : ℂ => symmetricDiskHarmonic φ f (uhpToSlitDisc (stripInv w φ (stripReflect z))))
      (𝓝[closure (reflectedStripDomain w)] z₀) (𝓝 (f (stripReflect z₀))) := by
  set ζ₀ := stripReflect z₀
  have hζ₀_top : ζ₀ ∈ topArc w := by
    rw [stripReflect_mem_topArc_iff]
    rwa [frontier_reflectedStripDomain] at hz₀
  have hζ₀_cl : ζ₀ ∈ closure (stripDomain w) :=
    mapsTo_stripReflect_closure w (frontier_subset_closure hz₀)
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := (stripInv_topArc_iff hφ hζ₀_cl).mpr hζ₀_top
  have hφx₀ : φ (x₀ : ℂ) = ζ₀ := by rw [hx₀_eq, apply_stripInv_of_mem hφ hζ₀_cl]
  let u : ℂ → ℂ := fun z => stripInv w φ (stripReflect z)
  have hu_tend : Tendsto u (𝓝[closure (reflectedStripDomain w)] z₀)
      (𝓝[{z : ℂ | 0 ≤ z.im}] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : ContinuousAt stripReflect z₀ := continuous_stripReflect.continuousAt
      have h2 : ContinuousWithinAt (stripInv w φ) (closure (stripDomain w)) ζ₀ :=
        continuousOn_stripInv hφ ζ₀ hζ₀_cl
      have hcomp := h2.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (h1.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun z hz => mapsTo_stripReflect_closure w hz))
      simpa only [Function.comp_def, ← hx₀_eq] using hcomp
    · exact eventually_nhdsWithin_of_forall fun z hz =>
        stripInv_im_nonneg hφ (mapsTo_stripReflect_closure w hz)
  let v : ℂ → ℂ := fun z => uhpToSlitDisc (u z)
  have hv_re : Tendsto (fun z => (1 + (v z).re) / 2)
      (𝓝[closure (reflectedStripDomain w)] z₀) (𝓝 x₀) :=
    (tendsto_one_add_uhpToSlitDisc_re_div_two hx₀).comp hu_tend
  have hv_norm : Tendsto (fun z => ‖v z‖)
      (𝓝[closure (reflectedStripDomain w)] z₀) (𝓝 1) :=
    (tendsto_norm_uhpToSlitDisc hx₀).comp hu_tend
  have hU_uc : UniformContinuousOn (symmetricDiskHarmonic φ f) (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      (continuousOn_symmetricDiskHarmonic hφ hf)
  have hbd_cont : ContinuousOn (fun x : ℝ => f (φ (x : ℂ))) (Icc 0 1) :=
    hf.comp (hφ.continuousOn.comp continuous_ofReal.continuousOn fun _ _ => by simp)
      hφ.bijOn_topArc.mapsTo
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp hU_uc (ε / 2) (half_pos hε)
  obtain ⟨η, hη0, hη⟩ := Metric.continuousOn_iff.mp hbd_cont x₀ hx₀ (ε / 2) (half_pos hε)
  have hev_norm_gt : ∀ᶠ z in 𝓝[closure (reflectedStripDomain w)] z₀, 1 / 2 < ‖v z‖ :=
    hv_norm.eventually (Ioi_mem_nhds (by norm_num))
  have hev_norm_sub : ∀ᶠ z in 𝓝[closure (reflectedStripDomain w)] z₀, |‖v z‖ - 1| < δ := by
    have h := (Metric.tendsto_nhds.mp hv_norm) δ hδ0
    simpa only [Real.dist_eq] using h
  have hev_w_re : ∀ᶠ z in 𝓝[closure (reflectedStripDomain w)] z₀,
      |(1 + (‖v z‖⁻¹ * (v z).re)) / 2 - x₀| < η := by
    have hw_lim : Tendsto (fun z => (1 + (‖v z‖⁻¹ * (v z).re)) / 2)
        (𝓝[closure (reflectedStripDomain w)] z₀) (𝓝 x₀) := by
      have hre_lim : Tendsto (fun z => (v z).re)
          (𝓝[closure (reflectedStripDomain w)] z₀) (𝓝 (2 * x₀ - 1)) := by
        have h2 := (hv_re.const_mul 2).sub_const 1
        refine h2.congr fun z => by ring
      have hprod := (hv_norm.inv₀ one_ne_zero).mul hre_lim
      rw [inv_one, one_mul] at hprod
      have hfull := (hprod.const_add 1).div_const 2
      have hval : (1 + (2 * x₀ - 1)) / 2 = x₀ := by ring
      rwa [hval] at hfull
    have h := (Metric.tendsto_nhds.mp hw_lim) η hη0
    simpa only [Real.dist_eq] using h
  filter_upwards [hev_norm_gt, hev_norm_sub, hev_w_re] with z hgt hnsub hwre
  have hv_ball : v z ∈ closedBall (0 : ℂ) 1 := uhpToSlitDisc_mem_closedBall _
  have hv_ne : ‖v z‖ ≠ 0 := by linarith
  let w_pt : ℂ := (‖v z‖⁻¹ : ℝ) • v z
  have hw_norm1 : ‖w_pt‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_cancel₀ hv_ne]
  have hw_ball : w_pt ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]; exact hw_norm1.le
  have hdist_vw : dist (v z) w_pt < δ := by
    rw [dist_eq_norm]
    have hsub : v z - w_pt = ((1 - ‖v z‖⁻¹ : ℝ) : ℂ) * v z := by
      dsimp [w_pt]; push_cast; ring
    have habs_eq : |1 - ‖v z‖⁻¹| * ‖v z‖ = |‖v z‖ - 1| := by
      calc |1 - ‖v z‖⁻¹| * ‖v z‖
          = |1 - ‖v z‖⁻¹| * |‖v z‖| := congrArg (|1 - ‖v z‖⁻¹| * ·) (abs_norm (v z)).symm
        _ = |(1 - ‖v z‖⁻¹) * ‖v z‖| := (abs_mul _ _).symm
        _ = |‖v z‖ - 1| := by rw [sub_mul, one_mul, inv_mul_cancel₀ hv_ne, abs_sub_comm]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, habs_eq]
    exact hnsub
  have h1 : |symmetricDiskHarmonic φ f (v z) - symmetricDiskHarmonic φ f w_pt| < ε / 2 := by
    simpa only [Real.dist_eq] using hδ (v z) hv_ball w_pt hw_ball hdist_vw
  have hw_re_eq : w_pt.re = ‖v z‖⁻¹ * (v z).re := by simp [w_pt]
  have hw_x_Icc : (1 + w_pt.re) / 2 ∈ Icc (0 : ℝ) 1 := by
    have habs := abs_le.mp ((Complex.abs_re_le_norm w_pt).trans hw_norm1.le)
    exact ⟨by linarith, by linarith⟩
  have hU_w : symmetricDiskHarmonic φ f w_pt = f (φ (((1 + w_pt.re) / 2 : ℝ) : ℂ)) := by
    rw [symmetricDiskHarmonic_of_one_le_norm φ f hw_norm1.ge, symmetricDiskBoundaryData_apply]
  have h2 : |symmetricDiskHarmonic φ f w_pt - f ζ₀| < ε / 2 := by
    rw [hU_w, ← hφx₀]
    have hd : dist ((1 + w_pt.re) / 2) x₀ < η := by
      rw [Real.dist_eq, hw_re_eq]; exact hwre
    simpa only [Real.dist_eq] using hη ((1 + w_pt.re) / 2) hw_x_Icc hd
  rw [Real.dist_eq]
  have htri := abs_add_le (symmetricDiskHarmonic φ f (v z) - symmetricDiskHarmonic φ f w_pt)
    (symmetricDiskHarmonic φ f w_pt - f ζ₀)
  rw [sub_add_sub_cancel] at htri
  linarith

/-- `stripHarmonicPullback w φ f` is continuous on `closure (reflectedStripDomain w)`. -/
theorem continuousOn_stripHarmonicPullback {w : BridgeWalk} {φ : ℂ → ℂ} {f : ℂ → ℝ}
    (hφ : IsStripConformalMap w φ) (hf : ContinuousOn f (topArc w)) :
    ContinuousOn (stripHarmonicPullback w φ f) (closure (reflectedStripDomain w)) := by
  intro z₀ hz₀
  by_cases hint : z₀ ∈ reflectedStripDomain w
  · have hopen : reflectedStripDomain w ∈ 𝓝 z₀ := (isOpen_reflectedStripDomain w).mem_nhds hint
    have hcont_int : ContinuousOn
        (fun z : ℂ => symmetricDiskHarmonic φ f (uhpToSlitDisc (stripInv w φ (stripReflect z))))
        (reflectedStripDomain w) := by
      have h1 : ContinuousOn (stripInv w φ ∘ stripReflect) (reflectedStripDomain w) :=
        (continuousOn_stripInv hφ).comp continuous_stripReflect.continuousOn
          fun z hz => mapsTo_stripReflect_closure w (subset_closure hz)
      have h2 : ContinuousOn (uhpToSlitDisc ∘ (stripInv w φ ∘ stripReflect))
          (reflectedStripDomain w) :=
        differentiableOn_uhpToSlitDisc.continuousOn.comp h1 fun z hz => by
          apply stripInv_stripReflect_not_mem_Icc hφ (subset_closure hz)
          rw [stripReflect_mem_topArc_iff]
          exact ne_of_lt (mem_reflectedStripDomain_iff.mp hz)
      exact (continuousOn_symmetricDiskHarmonic hφ hf).comp h2
        fun _ _ => uhpToSlitDisc_mem_closedBall _
    have hAt : ContinuousAt (stripHarmonicPullback w φ f) z₀ := by
      refine (hcont_int.continuousAt hopen).congr ?_
      filter_upwards [hopen] with z hz
      refine (stripHarmonicPullback_of_not_mem_topArc w φ f ?_).symm
      rw [stripReflect_mem_topArc_iff]
      exact ne_of_lt (mem_reflectedStripDomain_iff.mp hz)
    exact hAt.continuousWithinAt
  · have hfront : z₀ ∈ frontier (reflectedStripDomain w) := by
      rw [(isOpen_reflectedStripDomain w).frontier_eq]
      exact ⟨hz₀, hint⟩
    let S₁ : Set ℂ := closure (reflectedStripDomain w) ∩ {z | stripReflect z ∈ topArc w}
    let S₂ : Set ℂ := closure (reflectedStripDomain w) ∩ {z | stripReflect z ∉ topArc w}
    have hunion : S₁ ∪ S₂ = closure (reflectedStripDomain w) := by
      ext z; simp only [S₁, S₂, mem_union, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [← hunion, continuousWithinAt_union]
    refine ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, stripHarmonicPullback_eq_of_mem_frontier φ f hfront]
      have ht1 : Tendsto (fun z : ℂ => f (stripReflect z))
          (𝓝[S₁] z₀) (𝓝 (f (stripReflect z₀))) := by
        have hζ₀ : stripReflect z₀ ∈ topArc w := by
          rw [stripReflect_mem_topArc_iff]
          rwa [frontier_reflectedStripDomain] at hfront
        refine (hf (stripReflect z₀) hζ₀).tendsto.comp ?_
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_stripReflect.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ hz => hz.2)
      exact ht1.congr' (eventually_nhdsWithin_of_forall fun _ hz =>
        (stripHarmonicPullback_of_mem_topArc w φ f hz.2).symm)
    · rw [ContinuousWithinAt, stripHarmonicPullback_eq_of_mem_frontier φ f hfront]
      have ht2 : Tendsto
          (fun z : ℂ => symmetricDiskHarmonic φ f (uhpToSlitDisc (stripInv w φ (stripReflect z))))
          (𝓝[S₂] z₀) (𝓝 (f (stripReflect z₀))) :=
        (tendsto_disk_branch_at_frontier hφ hf hfront).mono_left
          (nhdsWithin_mono z₀ inter_subset_left)
      exact ht2.congr' (eventually_nhdsWithin_of_forall fun _ hz =>
        (stripHarmonicPullback_of_not_mem_topArc w φ f hz.2).symm)

private lemma harmonicAt_symmetricDiskHarmonic_comp {w : BridgeWalk} {φ : ℂ → ℂ} {f : ℂ → ℝ}
    (hφ : IsStripConformalMap w φ) (hf : ContinuousOn f (topArc w))
    {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U)
    (hG_ball : MapsTo G U (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {u : ℂ → ℝ} (hu : u =ᶠ[𝓝 z₀] fun z => symmetricDiskHarmonic φ f (G z)) :
    HarmonicAt u z₀ := by
  obtain ⟨H, hH_an, hH_re⟩ :=
    (harmonicOnNhd_symmetricDiskHarmonic hφ hf).exists_analyticOnNhd_ball_re_eq
  have hG_an : AnalyticAt ℂ G z₀ := (hG.analyticOnNhd hU) z₀ hz₀
  have hcomp_an : AnalyticAt ℂ (H ∘ G) z₀ := (hH_an (G z₀) (hG_ball hz₀)).comp hG_an
  have hcomp_harm : HarmonicAt (fun z => (H (G z)).re) z₀ := hcomp_an.harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).mpr hcomp_harm
  filter_upwards [hu, hU.mem_nhds hz₀] with z hzu hzU
  exact hzu.trans (hH_re (hG_ball hzU)).symm

private lemma differentiableOn_conj_comp_conj {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (starRingEnd ℂ '' U)) :
    DifferentiableOn ℂ (fun z => starRingEnd ℂ (g (starRingEnd ℂ z))) U := by
  have himg_eq : starRingEnd ℂ '' U = starRingEnd ℂ ⁻¹' U := by
    ext z
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxz⟩ => by subst hxz; simpa using hx,
      fun hz => ⟨starRingEnd ℂ z, hz, by simp⟩⟩
  have himg_open : IsOpen (starRingEnd ℂ '' U) := by
    rw [himg_eq]; exact hU.preimage Complex.continuous_conj
  intro z hz
  have hgz : DifferentiableAt ℂ g (starRingEnd ℂ z) :=
    (hg (starRingEnd ℂ z) (mem_image_of_mem _ hz)).differentiableAt (himg_open.mem_nhds
      (mem_image_of_mem _ hz))
  have htend : Tendsto (starRingEnd ℂ) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hw =>
        (starRingEnd ℂ).injective.ne hw)
  have hslope := (Complex.continuous_conj.continuousAt.tendsto.comp
    ((hasDerivAt_iff_tendsto_slope.mp hgz.hasDerivAt).comp htend))
  refine (hasDerivAt_iff_tendsto_slope.mpr
    (hslope.congr fun w => ?_)).differentiableAt.differentiableWithinAt
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, starRingEnd_self_apply]

private lemma harmonicAt_of_periodic {u : ℂ → ℝ} {a z₀ : ℂ} (hper : ∀ z : ℂ, u (z + a) = u z)
    (hharm : HarmonicAt u (z₀ + a)) : HarmonicAt u z₀ := by
  have hs_nhds : {x : ℂ | HarmonicAt u x} ∈ 𝓝 (z₀ + a) :=
    (isOpen_setOfPred_harmonicAt (f := u)).mem_nhds hharm
  have hs_harm : HarmonicOnNhd u {x : ℂ | HarmonicAt u x} := fun _ hx => hx
  have heq : (fun y : ℂ => u (y + a)) = u := funext hper
  have hs' : HarmonicOnNhd (fun y : ℂ => u (y + a))
      ((fun y : ℂ => y + a) ⁻¹' {x : ℂ | HarmonicAt u x}) :=
    (TauCeti.harmonicOnNhd_comp_add_right_iff a).mpr hs_harm
  rw [heq] at hs'
  exact hs' z₀ (mem_of_mem_nhds ((continuous_add_const a).continuousAt.preimage_mem_nhds hs_nhds))

private lemma foldStrip_eq_sub_two_mul_of_mem_Ioo {x : ℝ} {m : ℤ}
    (hx : x ∈ Ioo (2 * (m : ℝ)) (2 * (m : ℝ) + 1)) :
    foldStrip x = x - 2 * (m : ℝ) := by
  have h1 : foldStrip x = foldStrip (x - 2 * (m : ℝ)) := by
    have h := foldStrip_add_two_mul_int (x - 2 * (m : ℝ)) m
    simpa only [sub_add_cancel] using h
  rw [h1, foldStrip_eq_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩]

private lemma foldStrip_eq_two_mul_add_two_sub_of_mem_Ioo {x : ℝ} {m : ℤ}
    (hx : x ∈ Ioo (2 * (m : ℝ) + 1) (2 * (m : ℝ) + 2)) :
    foldStrip x = 2 * (m : ℝ) + 2 - x := by
  have h1 : foldStrip x = foldStrip (x - 2 * (m : ℝ)) := by
    have h := foldStrip_add_two_mul_int (x - 2 * (m : ℝ)) m
    simpa only [sub_add_cancel] using h
  rw [h1, ← foldStrip_two_sub (x - 2 * (m : ℝ))]
  have h2 : 2 - (x - 2 * (m : ℝ)) = 2 * (m : ℝ) + 2 - x := by ring
  rw [h2, foldStrip_eq_of_mem_Icc ⟨by linarith [hx.2], by linarith [hx.1]⟩]

private lemma harmonicAt_stripHarmonicPullback_at_re_zero {w : BridgeWalk} {φ : ℂ → ℂ}
    {f : ℂ → ℝ} (hφ : IsStripConformalMap w φ) (hf : ContinuousOn f (topArc w))
    {z₀ : ℂ} (hz₀ : z₀ ∈ reflectedStripDomain w) (hre0 : z₀.re = 0) :
    HarmonicAt (stripHarmonicPullback w φ f) z₀ := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_reflectedStripDomain w) z₀ hz₀
  let r : ℝ := min r₀ (1 / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (by norm_num)
  have hr_le : r ≤ 1 / 2 := min_le_right _ _
  let Ω : Set ℂ := ball z₀ r
  have hΩ_sub : Ω ⊆ reflectedStripDomain w :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub
  have hneg_conj_z₀ : -conj z₀ = z₀ := by
    apply Complex.ext <;> simp [hre0]
  have hrefl_eq (z : ℂ) :
      (0 : ℂ) + (-Complex.I) * starRingEnd ℂ ((z - 0) / (-Complex.I)) = -conj z := by
    apply Complex.ext <;> simp [div_neg, div_I]
  have hΩ_symm : MapsTo (fun z => (0 : ℂ) + (-Complex.I) * starRingEnd ℂ ((z - 0) / (-Complex.I)))
      Ω Ω := by
    intro z hz
    dsimp only
    rw [hrefl_eq, mem_ball_iff_norm, ← hneg_conj_z₀,
      show -conj z - -conj z₀ = -conj (z - z₀) by rw [map_sub]; ring,
      norm_neg, Complex.norm_conj]
    exact mem_ball_iff_norm.mp hz
  have hcoord_im (z : ℂ) : ((z - 0) / (-Complex.I)).im = z.re := by
    simp [div_neg, div_I]
  have hstrip_side {z : ℂ} (hz : z ∈ Ω) (hzre : 0 ≤ z.re) :
      z ∈ closure (stripDomain w) ∧ stripReflect z = z ∧ stripReflect z ∉ topArc w := by
    have habs : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
    have hre_lt : z.re < 1 / 2 := by
      have hdist : ‖z - z₀‖ < r := by simpa [Ω, dist_eq_norm] using hz
      have h1 := (abs_le.mp habs).2
      linarith
    have hIcc : z.re ∈ Icc (0 : ℝ) 1 := ⟨hzre, by linarith⟩
    have hsr : stripReflect z = z := stripReflect_eq_self_of_mem_Icc hIcc
    have hnot : stripReflect z ∉ topArc w := by
      rw [stripReflect_mem_topArc_iff]
      exact ne_of_lt (mem_reflectedStripDomain_iff.mp (hΩ_sub hz))
    refine ⟨?_, hsr, hnot⟩
    rw [← hsr]
    exact mapsTo_stripReflect_closure w (subset_closure (hΩ_sub hz))
  let g : ℂ → ℂ := uhpToSlitDisc ∘ stripInv w φ
  have hg_cont : ContinuousOn g (Ω ∩ {z : ℂ | 0 ≤ ((z - 0) / (-Complex.I)).im}) := by
    refine differentiableOn_uhpToSlitDisc.continuousOn.comp
      ((continuousOn_stripInv hφ).mono fun z hz => (hstrip_side hz.1 (hcoord_im z ▸ hz.2)).1)
      fun z hz => ?_
    obtain ⟨_, hsr, hnot⟩ := hstrip_side hz.1 (hcoord_im z ▸ hz.2)
    have h1 := stripInv_stripReflect_not_mem_Icc hφ (subset_closure (hΩ_sub hz.1)) hnot
    rwa [hsr] at h1
  have hg_holo : DifferentiableOn ℂ g (Ω ∩ {z : ℂ | 0 < ((z - 0) / (-Complex.I)).im}) := by
    have hsub_strip : Ω ∩ {z : ℂ | 0 < ((z - 0) / (-Complex.I)).im} ⊆ stripDomain w := by
      intro z hz
      have hzpos : 0 < z.re := hcoord_im z ▸ hz.2
      obtain ⟨_, hsr, _⟩ := hstrip_side hz.1 hzpos.le
      have hmem : stripReflect z ∈ stripDomain w := by
        rw [stripReflect_mem_stripDomain_iff w (by rw [← stripReflect_re, hsr]; exact hzpos)
          (by
            have habs : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
            have hdist : ‖z - z₀‖ < r := by simpa [Ω, dist_eq_norm] using hz.1
            have h1 := (abs_le.mp habs).2
            rw [← stripReflect_re, hsr]; linarith)]
        exact hΩ_sub hz.1
      rwa [hsr] at hmem
    exact differentiableOn_uhpToSlitDisc.comp
      ((differentiableOn_stripInv hφ).mono hsub_strip)
      fun z hz => by
        have hu := mapsTo_stripInv_stripDomain hφ (hsub_strip hz)
        rintro ⟨x, _, hxu⟩
        have him : (stripInv w φ z).im = 0 := by rw [← hxu]; simp
        simp [upperHalfPlaneSet, him] at hu
  have hg_line : ∀ z ∈ Ω, ((z - 0) / (-Complex.I)).im = 0 → ((g z - 0) / 1).im = 0 := by
    intro z hz hzim
    have hzre : z.re = 0 := hcoord_im z ▸ hzim
    have hzim_neg : z.im ≤ 0 := by
      have hlt : z.im < w.interp (foldStrip z.re) := mem_reflectedStripDomain_iff.mp (hΩ_sub hz)
      rw [hzre, foldStrip_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩, w.interp_zero] at hlt
      exact hlt.le
    have hz_ne0 : z ≠ 0 := by
      intro h0
      have hlt : z.im < w.interp (foldStrip z.re) := mem_reflectedStripDomain_iff.mp (hΩ_sub hz)
      rw [h0, zero_im, zero_re, foldStrip_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩, w.interp_zero] at hlt
      exact lt_irrefl 0 hlt
    have hwall : z ∈ leftWall \ {0} := by
      rw [Set.mem_sdiff, mem_leftWall_iff, mem_singleton_iff]
      exact ⟨⟨hzre, hzim_neg⟩, hz_ne0⟩
    obtain ⟨x, hx1, hxu⟩ := stripInv_leftWall_sub_zero hφ hwall
    simp only [g, Function.comp_apply, sub_zero, div_one, hxu]
    exact uhpToSlitDisc_ofReal_im_eq_zero (Or.inr hx1)
  let G : ℂ → ℂ := TauCeti.lineSchwarzReflection 0 (-Complex.I) 0 1 g
  have hG_holo : DifferentiableOn ℂ G Ω :=
    TauCeti.differentiableOn_lineSchwarzReflection_of_symmetric
      isOpen_ball hΩ_symm hg_cont hg_holo hg_line
  have hG_agree : ∀ z ∈ Ω,
      G z ∈ ball (0 : ℂ) 1 ∧
        stripHarmonicPullback w φ f z = symmetricDiskHarmonic φ f (G z) := by
    intro z hz
    rcases le_or_gt 0 z.re with hzre | hzre
    · have hcoord : 0 ≤ ((z - 0) / (-Complex.I)).im := by rw [hcoord_im]; exact hzre
      have hGz : G z = g z := TauCeti.lineSchwarzReflection_of_coord_im_nonneg g
        (neg_ne_zero.mpr Complex.I_ne_zero) one_ne_zero hcoord
      obtain ⟨_, hsr, hnot⟩ := hstrip_side hz hzre
      have hnot_Icc := stripInv_stripReflect_not_mem_Icc hφ (subset_closure (hΩ_sub hz)) hnot
      rw [hsr] at hnot_Icc
      refine ⟨hGz ▸ uhpToSlitDisc_mem_ball hnot_Icc, ?_⟩
      rw [stripHarmonicPullback_of_not_mem_topArc w φ f hnot, hsr, hGz]
      rfl
    · have hcoord : ((z - 0) / (-Complex.I)).im < 0 := by rw [hcoord_im]; exact hzre
      have hGz : G z = conj (g (-conj z)) := by
        dsimp only [G]
        rw [TauCeti.lineSchwarzReflection_of_coord_im_neg g hcoord, hrefl_eq]
        simp
      have hnc_Ω : -conj z ∈ Ω := by
        have h1 : (0 : ℂ) + (-Complex.I) * starRingEnd ℂ ((z - 0) / (-Complex.I)) ∈ Ω :=
          hΩ_symm hz
        rwa [hrefl_eq] at h1
      have hnc_re : 0 ≤ (-conj z).re := by simp [hzre.le]
      obtain ⟨_, hsr, hnot⟩ := hstrip_side hnc_Ω hnc_re
      have hnot_Icc := stripInv_stripReflect_not_mem_Icc hφ (subset_closure (hΩ_sub hnc_Ω)) hnot
      rw [hsr] at hnot_Icc
      have hball_nc : g (-conj z) ∈ ball (0 : ℂ) 1 := uhpToSlitDisc_mem_ball hnot_Icc
      refine ⟨?_, ?_⟩
      · rw [hGz, mem_ball_zero_iff, Complex.norm_conj]
        exact mem_ball_zero_iff.mp hball_nc
      · rw [← stripHarmonicPullback_neg_re w φ f z,
          stripHarmonicPullback_of_not_mem_topArc w φ f hnot, hsr, hGz, symmetricDiskHarmonic_conj]
        rfl
  refine harmonicAt_symmetricDiskHarmonic_comp hφ hf isOpen_ball hG_holo
    (fun z hz => (hG_agree z hz).1) (Metric.mem_ball_self hr_pos) ?_
  filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with z hz
  exact (hG_agree z hz).2

private lemma harmonicAt_stripHarmonicPullback_at_re_one {w : BridgeWalk} {φ : ℂ → ℂ}
    {f : ℂ → ℝ} (hφ : IsStripConformalMap w φ) (hf : ContinuousOn f (topArc w))
    {z₀ : ℂ} (hz₀ : z₀ ∈ reflectedStripDomain w) (hre1 : z₀.re = 1) :
    HarmonicAt (stripHarmonicPullback w φ f) z₀ := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_reflectedStripDomain w) z₀ hz₀
  let r : ℝ := min r₀ (1 / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (by norm_num)
  have hr_le : r ≤ 1 / 2 := min_le_right _ _
  let Ω : Set ℂ := ball z₀ r
  have hΩ_sub : Ω ⊆ reflectedStripDomain w :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub
  have htwo_conj_z₀ : 2 - conj z₀ = z₀ := by
    apply Complex.ext <;> simp [hre1]; ring
  have hrefl_eq (z : ℂ) :
      (1 : ℂ) + Complex.I * starRingEnd ℂ ((z - 1) / Complex.I) = 2 - conj z := by
    simp [div_I]
    linear_combination (-1 + starRingEnd ℂ z) * Complex.I_sq
  have hΩ_symm : MapsTo (fun z => (1 : ℂ) + Complex.I * starRingEnd ℂ ((z - 1) / Complex.I))
      Ω Ω := by
    intro z hz
    dsimp only
    rw [hrefl_eq, mem_ball_iff_norm, ← htwo_conj_z₀,
      show (2 - conj z) - (2 - conj z₀) = -conj (z - z₀) by rw [map_sub]; ring,
      norm_neg, Complex.norm_conj]
    exact mem_ball_iff_norm.mp hz
  have hcoord_im (z : ℂ) : ((z - 1) / Complex.I).im = 1 - z.re := by
    simp [div_I]
  have hstrip_side {z : ℂ} (hz : z ∈ Ω) (hzre : z.re ≤ 1) :
      z ∈ closure (stripDomain w) ∧ stripReflect z = z ∧ stripReflect z ∉ topArc w := by
    have habs : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
    have hre_gt : 1 / 2 < z.re := by
      have hdist : ‖z - z₀‖ < r := by simpa [Ω, dist_eq_norm] using hz
      have h1 := (abs_le.mp habs).1
      linarith
    have hIcc : z.re ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hzre⟩
    have hsr : stripReflect z = z := stripReflect_eq_self_of_mem_Icc hIcc
    have hnot : stripReflect z ∉ topArc w := by
      rw [stripReflect_mem_topArc_iff]
      exact ne_of_lt (mem_reflectedStripDomain_iff.mp (hΩ_sub hz))
    refine ⟨?_, hsr, hnot⟩
    rw [← hsr]
    exact mapsTo_stripReflect_closure w (subset_closure (hΩ_sub hz))
  let g : ℂ → ℂ := uhpToSlitDisc ∘ stripInv w φ
  have hg_cont : ContinuousOn g (Ω ∩ {z : ℂ | 0 ≤ ((z - 1) / Complex.I).im}) := by
    refine differentiableOn_uhpToSlitDisc.continuousOn.comp
      ((continuousOn_stripInv hφ).mono fun z hz => ?_) fun z hz => ?_
    · have hle1 : z.re ≤ 1 := by
        have h1 : 0 ≤ ((z - 1) / Complex.I).im := hz.2
        rw [hcoord_im] at h1; linarith
      exact (hstrip_side hz.1 hle1).1
    · have hle1 : z.re ≤ 1 := by
        have h1 : 0 ≤ ((z - 1) / Complex.I).im := hz.2
        rw [hcoord_im] at h1; linarith
      obtain ⟨_, hsr, hnot⟩ := hstrip_side hz.1 hle1
      have h1 := stripInv_stripReflect_not_mem_Icc hφ (subset_closure (hΩ_sub hz.1)) hnot
      rwa [hsr] at h1
  have hg_holo : DifferentiableOn ℂ g (Ω ∩ {z : ℂ | 0 < ((z - 1) / Complex.I).im}) := by
    have hsub_strip : Ω ∩ {z : ℂ | 0 < ((z - 1) / Complex.I).im} ⊆ stripDomain w := by
      intro z hz
      have hzlt1 : z.re < 1 := by
        have h1 : 0 < ((z - 1) / Complex.I).im := hz.2
        rw [hcoord_im] at h1; linarith
      obtain ⟨_, hsr, _⟩ := hstrip_side hz.1 hzlt1.le
      have hmem : stripReflect z ∈ stripDomain w := by
        rw [stripReflect_mem_stripDomain_iff w
          (by
            have habs : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
            have hdist : ‖z - z₀‖ < r := by simpa [Ω, dist_eq_norm] using hz.1
            have h1 := (abs_le.mp habs).1
            rw [← stripReflect_re, hsr]; linarith)
          (by rw [← stripReflect_re, hsr]; exact hzlt1)]
        exact hΩ_sub hz.1
      rwa [hsr] at hmem
    exact differentiableOn_uhpToSlitDisc.comp
      ((differentiableOn_stripInv hφ).mono hsub_strip)
      fun z hz => by
        have hu := mapsTo_stripInv_stripDomain hφ (hsub_strip hz)
        rintro ⟨x, _, hxu⟩
        have him : (stripInv w φ z).im = 0 := by rw [← hxu]; simp
        simp [upperHalfPlaneSet, him] at hu
  have hg_line : ∀ z ∈ Ω, ((z - 1) / Complex.I).im = 0 → ((g z - 0) / 1).im = 0 := by
    intro z hz hzim
    have hzre : z.re = 1 := by
      rw [hcoord_im] at hzim; linarith
    have hzim_neg : z.im ≤ 0 := by
      have hlt : z.im < w.interp (foldStrip z.re) := mem_reflectedStripDomain_iff.mp (hΩ_sub hz)
      rw [hzre, foldStrip_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩, w.interp_one] at hlt
      exact hlt.le
    have hz_ne1 : z ≠ 1 := by
      intro h1
      have hlt : z.im < w.interp (foldStrip z.re) := mem_reflectedStripDomain_iff.mp (hΩ_sub hz)
      rw [h1, one_im, one_re, foldStrip_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩, w.interp_one] at hlt
      exact lt_irrefl 0 hlt
    have hwall : z ∈ rightWall \ {1} := by
      rw [Set.mem_sdiff, mem_rightWall_iff, mem_singleton_iff]
      exact ⟨⟨hzre, hzim_neg⟩, hz_ne1⟩
    obtain ⟨x, hx0, hxu⟩ := stripInv_rightWall_sub_one hφ hwall
    simp only [g, Function.comp_apply, sub_zero, div_one, hxu]
    exact uhpToSlitDisc_ofReal_im_eq_zero (Or.inl hx0)
  let G : ℂ → ℂ := TauCeti.lineSchwarzReflection 1 Complex.I 0 1 g
  have hG_holo : DifferentiableOn ℂ G Ω :=
    TauCeti.differentiableOn_lineSchwarzReflection_of_symmetric
      isOpen_ball hΩ_symm hg_cont hg_holo hg_line
  have hG_agree : ∀ z ∈ Ω,
      G z ∈ ball (0 : ℂ) 1 ∧
        stripHarmonicPullback w φ f z = symmetricDiskHarmonic φ f (G z) := by
    intro z hz
    rcases le_or_gt z.re 1 with hzre | hzre
    · have hcoord : 0 ≤ ((z - 1) / Complex.I).im := by rw [hcoord_im]; linarith
      have hGz : G z = g z := TauCeti.lineSchwarzReflection_of_coord_im_nonneg g
        Complex.I_ne_zero one_ne_zero hcoord
      obtain ⟨_, hsr, hnot⟩ := hstrip_side hz hzre
      have hnot_Icc := stripInv_stripReflect_not_mem_Icc hφ (subset_closure (hΩ_sub hz)) hnot
      rw [hsr] at hnot_Icc
      refine ⟨hGz ▸ uhpToSlitDisc_mem_ball hnot_Icc, ?_⟩
      rw [stripHarmonicPullback_of_not_mem_topArc w φ f hnot, hsr, hGz]
      rfl
    · have hcoord : ((z - 1) / Complex.I).im < 0 := by rw [hcoord_im]; linarith
      have hGz : G z = conj (g (2 - conj z)) := by
        dsimp only [G]
        rw [TauCeti.lineSchwarzReflection_of_coord_im_neg g hcoord, hrefl_eq]
        simp
      have htc_Ω : 2 - conj z ∈ Ω := by
        have h1 : (1 : ℂ) + Complex.I * starRingEnd ℂ ((z - 1) / Complex.I) ∈ Ω := hΩ_symm hz
        rwa [hrefl_eq] at h1
      have htc_re : (2 - conj z).re ≤ 1 := by simp; linarith
      obtain ⟨_, hsr, hnot⟩ := hstrip_side htc_Ω htc_re
      have hnot_Icc := stripInv_stripReflect_not_mem_Icc hφ (subset_closure (hΩ_sub htc_Ω)) hnot
      rw [hsr] at hnot_Icc
      have hball_tc : g (2 - conj z) ∈ ball (0 : ℂ) 1 := uhpToSlitDisc_mem_ball hnot_Icc
      refine ⟨?_, ?_⟩
      · rw [hGz, mem_ball_zero_iff, Complex.norm_conj]
        exact mem_ball_zero_iff.mp hball_tc
      · rw [← stripHarmonicPullback_two_sub_re w φ f z,
          stripHarmonicPullback_of_not_mem_topArc w φ f hnot, hsr, hGz, symmetricDiskHarmonic_conj]
        rfl
  refine harmonicAt_symmetricDiskHarmonic_comp hφ hf isOpen_ball hG_holo
    (fun z hz => (hG_agree z hz).1) (Metric.mem_ball_self hr_pos) ?_
  filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)] with z hz
  exact (hG_agree z hz).2

/-- `stripHarmonicPullback w φ f` is harmonic on the open reflected strip domain
`reflectedStripDomain w`. -/
theorem harmonicOnNhd_stripHarmonicPullback {w : BridgeWalk} {φ : ℂ → ℂ} {f : ℂ → ℝ}
    (hφ : IsStripConformalMap w φ) (hf : ContinuousOn f (topArc w)) :
    HarmonicOnNhd (stripHarmonicPullback w φ f) (reflectedStripDomain w) := by
  intro z₀ hz₀
  let k : ℤ := ⌊z₀.re⌋
  have hk_le : (k : ℝ) ≤ z₀.re := Int.floor_le z₀.re
  have hk_lt : z₀.re < (k : ℝ) + 1 := Int.lt_floor_add_one z₀.re
  rcases hk_le.eq_or_lt with hkeq | hkgt
  · rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · let a : ℂ := ((2 * ((-m : ℤ) : ℝ) : ℝ) : ℂ)
      have hper : ∀ z : ℂ, stripHarmonicPullback w φ f (z + a) = stripHarmonicPullback w φ f z := by
        intro z
        rw [stripHarmonicPullback_def, stripHarmonicPullback_def,
          stripReflect_add_two_mul_int z (-m)]
      have hz₀a_mem : z₀ + a ∈ reflectedStripDomain w := by
        rw [mem_reflectedStripDomain_iff]
        have hsr := congrArg Complex.re (stripReflect_add_two_mul_int z₀ (-m))
        rw [stripReflect_re, stripReflect_re] at hsr
        have him : (z₀ + a).im = z₀.im := by simp [a]
        rw [him, hsr]
        exact mem_reflectedStripDomain_iff.mp hz₀
      have hz₀a_re : (z₀ + a).re = 0 := by
        simp only [a, add_re, ofReal_re, ← hkeq, hm, Int.cast_add, Int.cast_neg]
        ring
      exact harmonicAt_of_periodic hper
        (harmonicAt_stripHarmonicPullback_at_re_zero hφ hf hz₀a_mem hz₀a_re)
    · let a : ℂ := ((2 * ((-m : ℤ) : ℝ) : ℝ) : ℂ)
      have hper : ∀ z : ℂ, stripHarmonicPullback w φ f (z + a) = stripHarmonicPullback w φ f z := by
        intro z
        rw [stripHarmonicPullback_def, stripHarmonicPullback_def,
          stripReflect_add_two_mul_int z (-m)]
      have hz₀a_mem : z₀ + a ∈ reflectedStripDomain w := by
        rw [mem_reflectedStripDomain_iff]
        have hsr := congrArg Complex.re (stripReflect_add_two_mul_int z₀ (-m))
        rw [stripReflect_re, stripReflect_re] at hsr
        have him : (z₀ + a).im = z₀.im := by simp [a]
        rw [him, hsr]
        exact mem_reflectedStripDomain_iff.mp hz₀
      have hz₀a_re : (z₀ + a).re = 1 := by
        simp only [a, add_re, ofReal_re, ← hkeq, hm, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
          Int.cast_one, Int.cast_neg]
        ring
      exact harmonicAt_of_periodic hper
        (harmonicAt_stripHarmonicPullback_at_re_one hφ hf hz₀a_mem hz₀a_re)
  · let U : Set ℂ := reflectedStripDomain w ∩ {z : ℂ | (k : ℝ) < z.re ∧ z.re < (k : ℝ) + 1}
    have hU_open : IsOpen U := (isOpen_reflectedStripDomain w).inter
      ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const))
    have hz₀_U : z₀ ∈ U := ⟨hz₀, hkgt, hk_lt⟩
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk_cast : (k : ℝ) = 2 * (m : ℝ) := by rw [hm]; push_cast; ring
      have hsr_eq : ∀ z ∈ U, stripReflect z = z - ((2 * (m : ℝ) : ℝ) : ℂ) := by
        intro z hz
        have hmem_Ioo : z.re ∈ Ioo (2 * (m : ℝ)) (2 * (m : ℝ) + 1) := by
          rw [← hk_cast]; exact hz.2
        apply Complex.ext
        · simp [stripReflect_def, foldStrip_eq_sub_two_mul_of_mem_Ioo hmem_Ioo]
        · simp [stripReflect_def]
      let G : ℂ → ℂ := fun z => uhpToSlitDisc (stripInv w φ (z - ((2 * (m : ℝ) : ℝ) : ℂ)))
      have hmaps_strip : MapsTo (fun z : ℂ => z - ((2 * (m : ℝ) : ℝ) : ℂ)) U (stripDomain w) := by
        intro z hz
        dsimp only
        have hmem_Ioo : z.re ∈ Ioo (2 * (m : ℝ)) (2 * (m : ℝ) + 1) := by
          rw [← hk_cast]; exact hz.2
        have hfold := foldStrip_eq_sub_two_mul_of_mem_Ioo hmem_Ioo
        rw [← hsr_eq z hz, stripReflect_mem_stripDomain_iff w
          (by rw [hfold]; linarith [hmem_Ioo.1]) (by rw [hfold]; linarith [hmem_Ioo.2])]
        exact hz.1
      have hG_holo : DifferentiableOn ℂ G U := by
        refine differentiableOn_uhpToSlitDisc.comp
          ((differentiableOn_stripInv hφ).comp (Differentiable.differentiableOn (by fun_prop))
            hmaps_strip) fun z hz => ?_
        have hu := mapsTo_stripInv_stripDomain hφ (hmaps_strip hz)
        rintro ⟨x, _, hxu⟩
        have him : (stripInv w φ (z - ((2 * (m : ℝ) : ℝ) : ℂ))).im = 0 := by rw [← hxu]; simp
        push_cast at him
        simp [upperHalfPlaneSet, him] at hu
      have hG_ball : MapsTo G U (ball (0 : ℂ) 1) := by
        intro z hz
        have hnot : stripReflect z ∉ topArc w := by
          rw [stripReflect_mem_topArc_iff]
          exact ne_of_lt (mem_reflectedStripDomain_iff.mp hz.1)
        have hnot_Icc := stripInv_stripReflect_not_mem_Icc hφ (subset_closure hz.1) hnot
        rw [hsr_eq z hz] at hnot_Icc
        exact uhpToSlitDisc_mem_ball hnot_Icc
      refine harmonicAt_symmetricDiskHarmonic_comp hφ hf hU_open hG_holo hG_ball hz₀_U ?_
      filter_upwards [hU_open.mem_nhds hz₀_U] with z hz
      have hnot : stripReflect z ∉ topArc w := by
        rw [stripReflect_mem_topArc_iff]
        exact ne_of_lt (mem_reflectedStripDomain_iff.mp hz.1)
      rw [stripHarmonicPullback_of_not_mem_topArc w φ f hnot, hsr_eq z hz]
    · have hk_cast : (k : ℝ) = 2 * (m : ℝ) + 1 := by rw [hm]; push_cast; ring
      have hsr_eq : ∀ z ∈ U, stripReflect z = ((2 * (m : ℝ) + 2 : ℝ) : ℂ) - conj z := by
        intro z hz
        have hmem_Ioo : z.re ∈ Ioo (2 * (m : ℝ) + 1) (2 * (m : ℝ) + 2) := by
          rw [← hk_cast]
          exact ⟨hz.2.1, by linarith [hz.2.2]⟩
        apply Complex.ext
        · simp [stripReflect_def, foldStrip_eq_two_mul_add_two_sub_of_mem_Ioo hmem_Ioo]
        · simp [stripReflect_def]
      let g_hol : ℂ → ℂ := fun ζ =>
        uhpToSlitDisc (stripInv w φ (((2 * (m : ℝ) + 2 : ℝ) : ℂ) - ζ))
      have hmaps_strip : MapsTo (fun ζ : ℂ => ((2 * (m : ℝ) + 2 : ℝ) : ℂ) - ζ)
          (starRingEnd ℂ '' U) (stripDomain w) := by
        rintro _ ⟨z, hz, rfl⟩
        dsimp only
        have hsub_eq : ((2 * (m : ℝ) + 2 : ℝ) : ℂ) - starRingEnd ℂ z = stripReflect z :=
          (hsr_eq z hz).symm
        have hmem_Ioo : z.re ∈ Ioo (2 * (m : ℝ) + 1) (2 * (m : ℝ) + 2) := by
          rw [← hk_cast]
          exact ⟨hz.2.1, by linarith [hz.2.2]⟩
        have hfold := foldStrip_eq_two_mul_add_two_sub_of_mem_Ioo hmem_Ioo
        rw [hsub_eq, stripReflect_mem_stripDomain_iff w
          (by rw [hfold]; linarith [hmem_Ioo.2]) (by rw [hfold]; linarith [hmem_Ioo.1])]
        exact hz.1
      have hg_hol_diff : DifferentiableOn ℂ g_hol (starRingEnd ℂ '' U) := by
        refine differentiableOn_uhpToSlitDisc.comp
          ((differentiableOn_stripInv hφ).comp (Differentiable.differentiableOn (by fun_prop))
            hmaps_strip) fun ζ hζ => ?_
        have hu := mapsTo_stripInv_stripDomain hφ (hmaps_strip hζ)
        rintro ⟨x, _, hxu⟩
        have him : (stripInv w φ (((2 * (m : ℝ) + 2 : ℝ) : ℂ) - ζ)).im = 0 := by rw [← hxu]; simp
        push_cast at him
        simp [upperHalfPlaneSet, him] at hu
      let G : ℂ → ℂ := fun z => starRingEnd ℂ (g_hol (starRingEnd ℂ z))
      have hG_holo : DifferentiableOn ℂ G U :=
        differentiableOn_conj_comp_conj hU_open hg_hol_diff
      have hG_ball : MapsTo G U (ball (0 : ℂ) 1) := by
        intro z hz
        have hnot : stripReflect z ∉ topArc w := by
          rw [stripReflect_mem_topArc_iff]
          exact ne_of_lt (mem_reflectedStripDomain_iff.mp hz.1)
        have hnot_Icc := stripInv_stripReflect_not_mem_Icc hφ (subset_closure hz.1) hnot
        rw [hsr_eq z hz] at hnot_Icc
        have hb : g_hol (starRingEnd ℂ z) ∈ ball (0 : ℂ) 1 := uhpToSlitDisc_mem_ball hnot_Icc
        rw [mem_ball_zero_iff] at hb ⊢
        simpa [G] using hb
      refine harmonicAt_symmetricDiskHarmonic_comp hφ hf hU_open hG_holo hG_ball hz₀_U ?_
      filter_upwards [hU_open.mem_nhds hz₀_U] with z hz
      have hnot : stripReflect z ∉ topArc w := by
        rw [stripReflect_mem_topArc_iff]
        exact ne_of_lt (mem_reflectedStripDomain_iff.mp hz.1)
      rw [stripHarmonicPullback_of_not_mem_topArc w φ f hnot, hsr_eq z hz]
      change symmetricDiskHarmonic φ f (g_hol (starRingEnd ℂ z)) =
        symmetricDiskHarmonic φ f (conj (g_hol (starRingEnd ℂ z)))
      exact (symmetricDiskHarmonic_conj φ f _).symm

end Papers.arxiv_2312_17705
