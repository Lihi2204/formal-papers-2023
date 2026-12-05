module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy3DirichletSqrtOps

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Vertical Reversal, Vertical Derivative, and Reversed Caputo Operators (`2309.13617`)

Formalizes the vertical-reversal and vertical-differential bounded linear operators on
`StripSobolev L l_lo l_hi s` and `HoldAllSobolev L lbar s` (`s > 3`) needed for Section 3b of
Kaltenbacher and Rundell (`arXiv:2309.13617v1`), building on `Cauchy3DirichletSqrtOps`:
- `revYHoldAllL2CLM` (`y ↦ lbar - y`) and `sqrtNegLapXRevYCLM` (`√(-Δ_x) ū`);
- `derivYCLM` (`∂_y u`) and `deriv_c2Ext_revY`;
- `caputoRevYCLM` (`∂_y^α ū`).

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Real Topology

/-! ### 1. Vertical Reversal, Vertical Derivative, and Reversed Caputo Operators -/

private def revYPlane (lbar : ℝ) (p : Plane2) : Plane2 := pt2 (p 0) (lbar - p 1)

private lemma measurePreserving_revYPlane (L lbar : ℝ) :
    MeasurePreserving (revYPlane lbar) (volume.restrict (stripRect L 0 lbar))
      (volume.restrict (stripRect L 0 lbar)) := by
  have hsub : MeasurePreserving (fun y : ℝ ↦ lbar - y) volume volume :=
    Measure.measurePreserving_sub_left volume lbar
  have hprod : MeasurePreserving (Prod.map id (fun y : ℝ ↦ lbar - y))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod hsub
  have hall : MeasurePreserving (revYPlane lbar) volume volume := by
    have hcomp : revYPlane lbar = plane2ToProd.symm ∘ Prod.map id (fun y ↦ lbar - y) ∘
        plane2ToProd := by
      ext p i
      simp only [Function.comp_apply, Prod.map_apply, id_eq, plane2ToProd_apply,
        plane2ToProd_symm_apply, revYPlane]
    rw [hcomp]
    exact (measurePreserving_plane2ToProd.symm.comp hprod).comp measurePreserving_plane2ToProd
  have hpre : revYPlane lbar ⁻¹' stripRect L 0 lbar = stripRect L 0 lbar := by
    ext p
    simp only [mem_preimage, mem_stripRect_iff, revYPlane, pt2_zero, pt2_one, mem_Ioo]
    constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  simpa only [hpre] using hall.restrict_preimage (measurableSet_stripRect L 0 lbar)

/-- Isometric vertical reversal `f(x, y) ↦ f(x, lbar - y)` on `HoldAllL2 L lbar`. -/
def revYHoldAllL2CLM {L lbar : ℝ} (_hL : 0 < L) (_hl : 0 < lbar) :
    HoldAllL2 L lbar →L[ℝ] HoldAllL2 L lbar :=
  (Lp.compMeasurePreservingₗᵢ ℝ (revYPlane lbar)
    (measurePreserving_revYPlane L lbar)).toContinuousLinearMap

/-- A.e. representative of `revYHoldAllL2CLM`. -/
theorem revYHoldAllL2CLM_ae_eq {L lbar : ℝ} (hL : 0 < L) (hl : 0 < lbar) (f : HoldAllL2 L lbar) :
    (revYHoldAllL2CLM hL hl f : Plane2 → ℝ) =ᵐ[volume.restrict (stripRect L 0 lbar)]
      fun p ↦ (f : Plane2 → ℝ) (pt2 (p 0) (lbar - p 1)) := by
  have heq : revYHoldAllL2CLM hL hl f =
      Lp.compMeasurePreserving (revYPlane lbar) (measurePreserving_revYPlane L lbar) f := by
    rw [revYHoldAllL2CLM]; rfl
  rw [heq]
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_revYPlane L lbar)

/-- Reversed horizontal square-root Dirichlet Laplacian `√(-Δ_x) ū` on `HoldAllSobolev`. -/
def sqrtNegLapXRevYCLM {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    HoldAllSobolev L lbar s →L[ℝ] HoldAllL2 L lbar :=
  (revYHoldAllL2CLM hL hl).comp (sqrtNegLapXCLM hL hl hs)

theorem sqrtNegLapXRevYCLM_def {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    sqrtNegLapXRevYCLM hL hl hs = (revYHoldAllL2CLM hL hl).comp (sqrtNegLapXCLM hL hl hs) := by
  rfl

theorem sqrtNegLapXRevYCLM_ae_eq {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : HoldAllSobolev L lbar s) :
    (sqrtNegLapXRevYCLM hL hl hs u : Plane2 → ℝ) =ᵐ[volume.restrict (stripRect L 0 lbar)]
      fun p ↦ (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 (p 0) (lbar - p 1)) := by
  rw [sqrtNegLapXRevYCLM_def, ContinuousLinearMap.comp_apply]
  exact revYHoldAllL2CLM_ae_eq hL hl (sqrtNegLapXCLM hL hl hs u)

/-- If `∂_x u(·, y)` is constant along `[0, L]` for each `y ∈ (0, lbar)`, then
`sqrtNegLapXRevYCLM u = 0` in `HoldAllL2`. -/
theorem sqrtNegLapXRevYCLM_eq_zero_of_partialX_const_in_x {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u : HoldAllSobolev L lbar s}
    (hconst : ∀ y ∈ Ioo 0 lbar, ∃ c : ℝ, ∀ x ∈ Icc 0 L,
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x y) e1Plane = c) :
    sqrtNegLapXRevYCLM hL hl hs u = 0 := by
  rw [sqrtNegLapXRevYCLM_def, ContinuousLinearMap.comp_apply,
    sqrtNegLapXCLM_eq_zero_of_partialX_const_in_x hL hl hs hconst, map_zero]

private lemma derivY_fn_memLp {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s) :
    MemLp (fun p : Plane2 ↦
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) p e2Plane)
      2 (volume.restrict (stripRect L l_lo l_hi)) := by
  have : IsFiniteMeasure (volume.restrict (stripRect L l_lo l_hi)) :=
    isFiniteMeasure_restrict.mpr (volume_stripRect_lt_top L l_lo l_hi).ne
  refine MemLp.of_bound (c2Ext_fderiv_continuous hs _ u e2Plane).aestronglyMeasurable
    (c2ExtSobolevConst hs * ‖u‖) (Eventually.of_forall fun p ↦ ?_)
  have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) u p e2Plane e2Plane).2.1
  simpa only [norm_e2Plane, mul_one, Real.norm_eq_abs] using hb

/-- Continuous linear vertical derivative `∂_y u ∈ StripL2` on `StripSobolev`. -/
def derivYCLM {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    StripSobolev L l_lo l_hi s →L[ℝ] StripL2 L l_lo l_hi :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (derivY_fn_memLp hs u).toLp _
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(derivY_fn_memLp hs (u + v)).coeFn_toLp,
          Lp.coeFn_add ((derivY_fn_memLp hs u).toLp _) ((derivY_fn_memLp hs v).toLp _),
          (derivY_fn_memLp hs u).coeFn_toLp, (derivY_fn_memLp hs v).coeFn_toLp] with p h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, c2Ext_fderiv_add hs]
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(derivY_fn_memLp hs (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((derivY_fn_memLp hs u).toLp _),
          (derivY_fn_memLp hs u).coeFn_toLp] with p h1 h2 h3
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, c2Ext_fderiv_smul hs] }
    (√(L * (l_hi - l_lo)) * c2ExtSobolevConst hs)
    (fun u ↦ by
      have : IsFiniteMeasure (volume.restrict (stripRect L l_lo l_hi)) :=
        isFiniteMeasure_restrict.mpr (volume_stripRect_lt_top L l_lo l_hi).ne
      have hvol := volume_stripRect_eq L l_lo l_hi hL
      have h1 := (derivY_fn_memLp hs u).norm_toLp_le_measureReal_rpow_mul
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (volume_stripRect_lt_top L l_lo l_hi).ne
        (M := c2ExtSobolevConst hs * ‖u‖) (by
          rw [ae_restrict_iff' (measurableSet_stripRect L l_lo l_hi)]
          exact Eventually.of_forall fun p _ ↦ by
            have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) u p e2Plane e2Plane).2.1
            simpa only [norm_e2Plane, mul_one, Real.norm_eq_abs] using hb)
      rw [measureReal_def, hvol, ENNReal.toReal_ofReal (mul_pos hL (sub_pos.mpr hl)).le,
        ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at h1
      change ‖(derivY_fn_memLp hs u).toLp _‖ ≤ √(L * (l_hi - l_lo)) * c2ExtSobolevConst hs * ‖u‖
      simpa only [mul_assoc] using h1)

theorem derivYCLM_ae_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : StripSobolev L l_lo l_hi s) :
    (derivYCLM hL hl hs u : Plane2 → ℝ) =ᵐ[volume.restrict (stripRect L l_lo l_hi)]
      fun p ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) p e2Plane := by
  have heq : derivYCLM hL hl hs u = (derivY_fn_memLp hs u).toLp _ := by
    rw [derivYCLM]; rfl
  rw [heq]
  exact (derivY_fn_memLp hs u).coeFn_toLp

/-- Vertical derivative of the `y`-reversed `c2Ext` slice `τ ↦ u(x, lbar - τ)`. -/
theorem deriv_c2Ext_revY {L lbar s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : HoldAllSobolev L lbar s) (x t : ℝ) :
    deriv (fun τ ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x (lbar - τ))) t =
      -fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x (lbar - t)) e2Plane := by
  have hcd := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs)
    (stripRect L 0 lbar) u
  have hpt : HasDerivAt (fun τ ↦ pt2 x (lbar - τ)) (-e2Plane) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ lbar - τ) (-1) t := (hasDerivAt_id t).const_sub lbar
    exact ((h1.smul_const e2Plane).const_add (x • e1Plane)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ pt2_eq_add_smul x (lbar - τ)) |>.congr_deriv (by simp)
  have hc := (hcd.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hpt
  simpa only [Function.comp_def, map_neg] using hc.deriv

private lemma caputoRevY_fn_memLp {L lbar s : ℝ} (_hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα1 : α < 1) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : HoldAllSobolev L lbar s) :
    MemLp (fun p : Plane2 ↦ MeasureTheory.caputoDeriv α 0
        (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 (p 0) (lbar - t))) (p 1))
      2 (volume.restrict (stripRect L 0 lbar)) := by
  have : IsFiniteMeasure (volume.restrict (stripRect L 0 lbar)) :=
    isFiniteMeasure_restrict.mpr (volume_stripRect_lt_top L 0 lbar).ne
  have hmeas : AEStronglyMeasurable (fun p : Plane2 ↦ MeasureTheory.caputoDeriv α 0
      (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 (p 0) (lbar - t))) (p 1))
      (volume.restrict (stripRect L 0 lbar)) := by
    let F : Plane2 × ℝ → ℝ := fun q ↦
      ({z : Plane2 × ℝ | 0 < z.2 ∧ z.2 < z.1 1}).indicator
        (fun z ↦ ((z.1 1 - z.2) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
          (-fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u)
            (pt2 (z.1 0) (lbar - z.2)) e2Plane)) q
    have hset : MeasurableSet {z : Plane2 × ℝ | 0 < z.2 ∧ z.2 < z.1 1} :=
      (isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd ((EuclideanSpace.proj 1).continuous.comp
          continuous_fst)).measurableSet
    have hF_meas : Measurable F := by
      refine Measurable.indicator ?_ hset
      have h1 : Measurable (fun z : Plane2 × ℝ ↦
          ((z.1 1 - z.2) ^ (1 - α - 1) / Real.Gamma (1 - α))) :=
        (((EuclideanSpace.proj 1).continuous.comp continuous_fst).measurable.sub
          continuous_snd.measurable).pow_const _ |>.div_const _
      have h2 : Continuous (fun z : Plane2 × ℝ ↦
          -fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u)
            (pt2 (z.1 0) (lbar - z.2)) e2Plane) :=
        ((c2Ext_fderiv_continuous hs _ u e2Plane).comp
          (((((EuclideanSpace.proj 0).continuous.comp continuous_fst).smul continuous_const).add
            ((continuous_const.sub continuous_snd).smul continuous_const)).congr
              fun z ↦ (pt2_eq_add_smul (z.1 0) (lbar - z.2)).symm)).neg
      exact h1.mul h2.measurable
    have hsm : StronglyMeasurable (fun p : Plane2 ↦ ∫ t, F (p, t)) :=
      hF_meas.stronglyMeasurable.integral_prod_right (f := fun p t ↦ F (p, t))
    refine hsm.aestronglyMeasurable.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioo 0 (p 1)
    · have hmem : (p, t) ∈ {z : Plane2 × ℝ | 0 < z.2 ∧ z.2 < z.1 1} := ht
      simp only [F, Set.indicator_of_mem ht, Set.indicator_of_mem hmem, smul_eq_mul,
        deriv_c2Ext_revY hs]
    · have hmem : (p, t) ∉ {z : Plane2 × ℝ | 0 < z.2 ∧ z.2 < z.1 1} := ht
      simp only [F, Set.indicator_of_notMem ht, Set.indicator_of_notMem hmem]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine MemLp.of_bound hmeas
    (c2ExtSobolevConst hs * ‖u‖ * lbar ^ (1 - α) / Real.Gamma (1 - α + 1)) ?_
  rw [ae_restrict_iff' (measurableSet_stripRect L 0 lbar)]
  refine Eventually.of_forall fun p hp ↦ ?_
  rw [mem_stripRect_iff] at hp
  rw [caputoDeriv_def]
  have hbd := norm_riemannLiouvilleIntegral_le (E := ℝ) (a := 0) (x := p 1)
    (f := deriv fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 (p 0) (lbar - t)))
    (M := c2ExtSobolevConst hs * ‖u‖) h1α hp.2.1.le (fun t _ ↦ by
      rw [deriv_c2Ext_revY hs, norm_neg, Real.norm_eq_abs]
      simpa only [norm_e2Plane, mul_one] using
        (c2Ext_bounds hs (stripRect L 0 lbar) u (pt2 (p 0) (lbar - t)) e2Plane e2Plane).2.1)
  rw [sub_zero] at hbd
  have hG : 0 < Real.Gamma (1 - α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : (p 1) ^ (1 - α) ≤ lbar ^ (1 - α) :=
    Real.rpow_le_rpow hp.2.1.le hp.2.2.le h1α.le
  exact hbd.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (mul_nonneg (c2ExtSobolevConst_pos hs).le (norm_nonneg _)))
    hG.le)

/-- Bounded time-reversed Caputo fractional derivative `∂_y^α ū` from `HoldAllSobolev` to
`HoldAllL2` (`0 < α < 1`). -/
def caputoRevYCLM {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    HoldAllSobolev L lbar s →L[ℝ] HoldAllL2 L lbar :=
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  LinearMap.mkContinuous
    { toFun := fun u ↦ (caputoRevY_fn_memLp hl hs hα1 u).toLp _
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(caputoRevY_fn_memLp hl hs hα1 (u + v)).coeFn_toLp,
          Lp.coeFn_add ((caputoRevY_fn_memLp hl hs hα1 u).toLp _)
            ((caputoRevY_fn_memLp hl hs hα1 v).toLp _),
          (caputoRevY_fn_memLp hl hs hα1 u).coeFn_toLp,
          (caputoRevY_fn_memLp hl hs hα1 v).coeFn_toLp] with p h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, caputoDeriv_def, caputoDeriv_def, caputoDeriv_def]
        have hcont : ∀ z : HoldAllSobolev L lbar s, Continuous
            (deriv fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) z
              (pt2 (p 0) (lbar - t))) := fun z ↦ by
          have : (deriv fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) z
              (pt2 (p 0) (lbar - t))) = fun t ↦
              -fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) z)
                (pt2 (p 0) (lbar - t)) e2Plane := funext (deriv_c2Ext_revY hs z (p 0))
          rw [this]
          exact ((c2Ext_fderiv_continuous hs _ z e2Plane).comp
            ((continuous_pt2_right (p 0)).comp (continuous_const.sub continuous_id))).neg
        rw [← riemannLiouvilleIntegral_add
          ((hcont u).continuousOn.riemannLiouvilleIntegrable h1α)
          ((hcont v).continuousOn.riemannLiouvilleIntegrable h1α)]
        refine riemannLiouvilleIntegral_congr fun t _ ↦ ?_
        rw [Pi.add_apply, deriv_c2Ext_revY hs, deriv_c2Ext_revY hs, deriv_c2Ext_revY hs,
          c2Ext_fderiv_add hs]; ring
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(caputoRevY_fn_memLp hl hs hα1 (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((caputoRevY_fn_memLp hl hs hα1 u).toLp _),
          (caputoRevY_fn_memLp hl hs hα1 u).coeFn_toLp] with p h1 h2 h3
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, caputoDeriv_def, caputoDeriv_def,
          ← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
        refine riemannLiouvilleIntegral_congr fun t _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, deriv_c2Ext_revY hs, deriv_c2Ext_revY hs,
          c2Ext_fderiv_smul hs]; ring }
    (√(L * lbar) * (c2ExtSobolevConst hs * lbar ^ (1 - α) / Real.Gamma (1 - α + 1)))
    (fun u ↦ by
      have : IsFiniteMeasure (volume.restrict (stripRect L 0 lbar)) :=
        isFiniteMeasure_restrict.mpr (volume_stripRect_lt_top L 0 lbar).ne
      have hvol : volume (stripRect L 0 lbar) = ENNReal.ofReal (L * lbar) := by
        simpa only [sub_zero] using volume_stripRect_eq L 0 lbar hL
      have hG : 0 < Real.Gamma (1 - α + 1) := Real.Gamma_pos_of_pos (by linarith)
      have h1 := (caputoRevY_fn_memLp hl hs hα1 u).norm_toLp_le_measureReal_rpow_mul
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (volume_stripRect_lt_top L 0 lbar).ne
        (M := c2ExtSobolevConst hs * ‖u‖ * lbar ^ (1 - α) / Real.Gamma (1 - α + 1)) (by
          rw [ae_restrict_iff' (measurableSet_stripRect L 0 lbar)]
          refine Eventually.of_forall fun p hp ↦ ?_
          rw [mem_stripRect_iff] at hp
          rw [caputoDeriv_def]
          have hbd := norm_riemannLiouvilleIntegral_le (E := ℝ) (a := 0) (x := p 1)
            (f := deriv fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u
              (pt2 (p 0) (lbar - t)))
            (M := c2ExtSobolevConst hs * ‖u‖) h1α hp.2.1.le (fun t _ ↦ by
              rw [deriv_c2Ext_revY hs, norm_neg, Real.norm_eq_abs]
              simpa only [norm_e2Plane, mul_one] using
                (c2Ext_bounds hs (stripRect L 0 lbar) u (pt2 (p 0) (lbar - t))
                  e2Plane e2Plane).2.1)
          rw [sub_zero] at hbd
          exact hbd.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.2.1.le hp.2.2.le h1α.le)
              (mul_nonneg (c2ExtSobolevConst_pos hs).le (norm_nonneg _))) hG.le))
      rw [measureReal_def, hvol, ENNReal.toReal_ofReal (mul_pos hL hl).le,
        ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow] at h1
      exact h1.trans_eq (by ring))

theorem caputoRevYCLM_ae_eq {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : HoldAllSobolev L lbar s) :
    (caputoRevYCLM hL hl hs hα0 hα1 u : Plane2 → ℝ) =ᵐ[volume.restrict (stripRect L 0 lbar)]
      fun p ↦ MeasureTheory.caputoDeriv α 0
        (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 (p 0) (lbar - t))) (p 1) := by
  have heq : caputoRevYCLM hL hl hs hα0 hα1 u = (caputoRevY_fn_memLp hl hs hα1 u).toLp _ := by
    rw [caputoRevYCLM]; rfl
  rw [heq]
  exact (caputoRevY_fn_memLp hl hs hα1 u).coeFn_toLp

end Papers.arxiv_2309_13617
