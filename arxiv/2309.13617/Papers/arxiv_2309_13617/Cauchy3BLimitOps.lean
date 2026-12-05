module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher and William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617v1, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy3SpectralOps

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Problem 3b: `α → 1⁻` Limit of Reversed Caputo Operator and `α = 1` Uniqueness (`2309.13617`)

Formalizes the Section 3(b) limiting operator theory on `HoldAllSobolev L lbar s` (`s > 3`) for
Kaltenbacher and Rundell (`arXiv:2309.13617v1`):
- `revYHoldAllL2CLM_comp_self` and `revYHoldAllL2CLM_eq_zero_iff` (involutivity and injectivity
  of the vertical reversal `y ↦ lbar - y` on `HoldAllL2`);
- `tendsto_caputoRevYCLM_opNorm`: operator-norm convergence
  `‖caputoRevYCLM α + revYHoldAllL2CLM ∘ derivYCLM‖ → 0` as `α → 1⁻`;
- `holdAllSobolev_eq_zero_of_revDerivAdd_eq_zero`: homogeneous `α = 1` reversed Cauchy uniqueness
  for `-(revYHoldAllL2CLM (derivYCLM u)) + sqrtNegLapXRevYCLM u = 0` with homogeneous lateral
  Dirichlet and initial traces.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Involutivity and Injectivity of `revYHoldAllL2CLM` -/

private def revYPlaneLocal (lbar : ℝ) (p : Plane2) : Plane2 := pt2 (p 0) (lbar - p 1)

private lemma measurePreserving_revYPlaneLocal (L lbar : ℝ) :
    MeasurePreserving (revYPlaneLocal lbar) (volume.restrict (stripRect L 0 lbar))
      (volume.restrict (stripRect L 0 lbar)) := by
  have hsub : MeasurePreserving (fun y : ℝ ↦ lbar - y) volume volume :=
    Measure.measurePreserving_sub_left volume lbar
  have hprod : MeasurePreserving (Prod.map id (fun y : ℝ ↦ lbar - y))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod hsub
  have hall : MeasurePreserving (revYPlaneLocal lbar) volume volume := by
    have hcomp : revYPlaneLocal lbar = plane2ToProd.symm ∘ Prod.map id (fun y ↦ lbar - y) ∘
        plane2ToProd := by
      ext p i
      simp only [Function.comp_apply, Prod.map_apply, id_eq, plane2ToProd_apply,
        plane2ToProd_symm_apply, revYPlaneLocal]
    rw [hcomp]
    exact (measurePreserving_plane2ToProd.symm.comp hprod).comp measurePreserving_plane2ToProd
  have hpre : revYPlaneLocal lbar ⁻¹' stripRect L 0 lbar = stripRect L 0 lbar := by
    ext p
    simp only [mem_preimage, mem_stripRect_iff, revYPlaneLocal, pt2_zero, pt2_one, mem_Ioo]
    constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  simpa only [hpre] using hall.restrict_preimage (measurableSet_stripRect L 0 lbar)

/-- Vertical reversal `revYHoldAllL2CLM hL hl` is an involution on `HoldAllL2 L lbar`. -/
theorem revYHoldAllL2CLM_comp_self {L lbar : ℝ} (hL : 0 < L) (hl : 0 < lbar)
    (f : HoldAllL2 L lbar) :
    revYHoldAllL2CLM hL hl (revYHoldAllL2CLM hL hl f) = f := by
  rw [Lp.ext_iff]
  have h1 := revYHoldAllL2CLM_ae_eq hL hl (revYHoldAllL2CLM hL hl f)
  have h2 := (measurePreserving_revYPlaneLocal L lbar).quasiMeasurePreserving.ae
    (revYHoldAllL2CLM_ae_eq hL hl f)
  filter_upwards [h1, h2] with p hp1 hp2
  dsimp only [revYPlaneLocal] at hp2
  rw [hp1, hp2, pt2_zero, pt2_one, sub_sub_cancel, pt2_self]

/-- Zero-kernel characterization of the vertical-reversal operator `revYHoldAllL2CLM`. -/
theorem revYHoldAllL2CLM_eq_zero_iff {L lbar : ℝ} (hL : 0 < L) (hl : 0 < lbar)
    {f : HoldAllL2 L lbar} : revYHoldAllL2CLM hL hl f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by
    have h1 := congrArg (revYHoldAllL2CLM hL hl) h
    rwa [revYHoldAllL2CLM_comp_self hL hl f, map_zero] at h1,
   fun h ↦ by rw [h, map_zero]⟩

/-! ### 2. `α → 1⁻` Operator-Norm Limit of `caputoRevYCLM` -/

private lemma abs_c2Ext_fderiv_e2_sub_right_le {L lbar s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : HoldAllSobolev L lbar s) (x y₁ y₂ : ℝ) :
    |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x y₁) e2Plane -
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x y₂) e2Plane| ≤
      c2ExtSobolevConst hs * ‖u‖ * |y₁ - y₂| := by
  let U := FractionalSobolev.c2Ext (stripRect L 0 lbar) u
  have hU_c2 : ContDiff ℝ 2 U := FractionalSobolev.contDiff_c2Ext
    (plane2_finrank_div_two_lt_sub_two hs) (stripRect L 0 lbar) u
  have h1 : ContDiff ℝ 1 (fun q ↦ fderiv ℝ U q e2Plane) :=
    (hU_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hderiv : ∀ y : ℝ, HasDerivAt (fun t ↦ fderiv ℝ U (pt2 x t) e2Plane)
      (fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (pt2 x y) e2Plane) y := fun y ↦
    (h1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt y
      ((((hasDerivAt_id y).smul_const e2Plane).const_add (x • e1Plane)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ pt2_eq_add_smul x t) |>.congr_deriv (one_smul ℝ e2Plane))
  have hbd : ∀ y : ℝ, |fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (pt2 x y) e2Plane| ≤
      c2ExtSobolevConst hs * ‖u‖ := fun y ↦ by
    simpa only [norm_e2Plane, mul_one] using
      (c2Ext_bounds hs (stripRect L 0 lbar) u (pt2 x y) e2Plane e2Plane).2.2
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · simp only [sub_self, abs_zero, mul_zero, le_refl]
  · wlog hlt : y₂ < y₁ generalizing y₁ y₂
    · have hlt' : y₁ < y₂ := lt_of_le_of_ne (not_lt.mp hlt) hne
      simpa only [abs_sub_comm] using this y₂ y₁ hne.symm hlt'
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ fderiv ℝ U (pt2 x t) e2Plane)
      (fun t ↦ fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (pt2 x t) e2Plane) hlt
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hderiv t)
    have heq : fderiv ℝ U (pt2 x y₁) e2Plane - fderiv ℝ U (pt2 x y₂) e2Plane =
        fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (pt2 x c) e2Plane * (y₁ - y₂) := by
      have hsub : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [eq_div_iff hsub] at hc; exact hc.symm
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbd c) (abs_nonneg _)

private lemma abs_caputoDeriv_revY_add_fderiv_le {L lbar s : ℝ} (hs : 3 < s)
    {α : ℝ} (hα1 : α < 1) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : HoldAllSobolev L lbar s) (x : ℝ) {y : ℝ} (hy : y ∈ Ioo 0 lbar) :
    |MeasureTheory.caputoDeriv α 0
        (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x (lbar - t))) y +
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x (lbar - y)) e2Plane| ≤
    c2ExtSobolevConst hs * ‖u‖ *
      (|y ^ (1 - α) - 1| / Real.Gamma (2 - α) + |(Real.Gamma (2 - α))⁻¹ - 1| +
        (1 - α) * lbar ^ (2 - α) / Real.Gamma (2 - α)) := by
  let g : ℝ → ℝ := fun t ↦
    -fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x (lbar - t)) e2Plane
  have hg_eq : (deriv fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u
      (pt2 x (lbar - t))) = g := funext (deriv_c2Ext_revY hs u x)
  have hg_cont : Continuous g :=
    ((c2Ext_fderiv_continuous hs _ u e2Plane).comp
      ((continuous_pt2_right x).comp (continuous_const.sub continuous_id))).neg
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 - α := by linarith
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos h2α
  have hsplit : MeasureTheory.caputoDeriv α 0
      (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x (lbar - t))) y =
      riemannLiouvilleIntegral (1 - α) 0 (fun _ ↦ g y) y +
        riemannLiouvilleIntegral (1 - α) 0 (fun t ↦ g t - g y) y := by
    rw [caputoDeriv_def, hg_eq,
      riemannLiouvilleIntegral_congr (g := (fun _ ↦ g y) + fun t ↦ g t - g y)
        (fun t _ ↦ by dsimp only [Pi.add_apply]; ring)]
    exact riemannLiouvilleIntegral_add
      (ContinuousOn.riemannLiouvilleIntegrable h1α continuousOn_const)
      (ContinuousOn.riemannLiouvilleIntegrable h1α (hg_cont.sub continuous_const).continuousOn)
  have hconst : riemannLiouvilleIntegral (1 - α) 0 (fun _ ↦ g y) y =
      (y ^ (1 - α) / Real.Gamma (2 - α)) * g y := by
    rw [riemannLiouvilleIntegral_const h1α hy.1.le (g y), sub_zero, smul_eq_mul,
      show 1 - α + 1 = 2 - α by ring]
  have hid : MeasureTheory.caputoDeriv α 0
      (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x (lbar - t))) y +
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x (lbar - y)) e2Plane =
      (y ^ (1 - α) / Real.Gamma (2 - α) - 1) * g y +
        riemannLiouvilleIntegral (1 - α) 0 (fun t ↦ g t - g y) y := by
    rw [hsplit, hconst]; dsimp only [g]; ring
  have hC_nn : 0 ≤ c2ExtSobolevConst hs * ‖u‖ :=
    mul_nonneg (c2ExtSobolevConst_pos hs).le (norm_nonneg u)
  have hgy_bd : |g y| ≤ c2ExtSobolevConst hs * ‖u‖ := by
    dsimp only [g]; rw [abs_neg]
    simpa only [norm_e2Plane, mul_one] using
      (c2Ext_bounds hs (stripRect L 0 lbar) u (pt2 x (lbar - y)) e2Plane e2Plane).2.1
  have hterm1 : |(y ^ (1 - α) / Real.Gamma (2 - α) - 1) * g y| ≤
      c2ExtSobolevConst hs * ‖u‖ *
        (|y ^ (1 - α) - 1| / Real.Gamma (2 - α) + |(Real.Gamma (2 - α))⁻¹ - 1|) := by
    have hdecomp : y ^ (1 - α) / Real.Gamma (2 - α) - 1 =
        (y ^ (1 - α) - 1) / Real.Gamma (2 - α) + ((Real.Gamma (2 - α))⁻¹ - 1) := by
      field_simp [hG2.ne']; ring
    have htri : |y ^ (1 - α) / Real.Gamma (2 - α) - 1| ≤
        |y ^ (1 - α) - 1| / Real.Gamma (2 - α) + |(Real.Gamma (2 - α))⁻¹ - 1| := by
      rw [hdecomp]
      exact (abs_add_le _ _).trans_eq (by rw [abs_div, abs_of_pos hG2])
    rw [abs_mul]
    calc |y ^ (1 - α) / Real.Gamma (2 - α) - 1| * |g y|
        ≤ (|y ^ (1 - α) - 1| / Real.Gamma (2 - α) + |(Real.Gamma (2 - α))⁻¹ - 1|) *
            (c2ExtSobolevConst hs * ‖u‖) :=
          mul_le_mul htri hgy_bd (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hmvt : ∀ t ∈ Ioo 0 y, |g t - g y| ≤ c2ExtSobolevConst hs * ‖u‖ * (y - t) := fun t ht ↦ by
    have hsub := abs_c2Ext_fderiv_e2_sub_right_le hs u x (lbar - t) (lbar - y)
    have heq_g : |g t - g y| =
        |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x (lbar - t)) e2Plane -
          fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u)
            (pt2 x (lbar - y)) e2Plane| := by
      dsimp only [g]; rw [← abs_neg]; congr 1; ring
    have hdist : |(lbar - t) - (lbar - y)| = y - t := by
      rw [show (lbar - t) - (lbar - y) = y - t by ring, abs_of_pos (sub_pos.mpr ht.2)]
    rwa [← heq_g, hdist] at hsub
  have h_rpow_int : IntegrableOn (fun t : ℝ ↦ (y - t) ^ (1 - α)) (Ioo 0 y) := by
    have h0 : IntervalIntegrable (fun r : ℝ ↦ r ^ (1 - α)) volume 0 y :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (y - t) ^ (1 - α)) volume 0 y := by
      simpa only [sub_zero, sub_self] using (h0.comp_sub_left y).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le).mp h1
  have h_rpow_eval : (∫ t in Ioo 0 y, (y - t) ^ (1 - α)) = y ^ (2 - α) / (2 - α) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1.le,
      intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ (1 - α)) y, sub_self, sub_zero,
      integral_rpow (Or.inl (by linarith)), show (1 - α) + 1 = 2 - α by ring,
      Real.zero_rpow h2α.ne', sub_zero]
  have hdom : IntegrableOn (fun t : ℝ ↦
      (c2ExtSobolevConst hs * ‖u‖ / Real.Gamma (1 - α)) * (y - t) ^ (1 - α)) (Ioo 0 y) :=
    h_rpow_int.const_mul _
  have hterm2_int : |riemannLiouvilleIntegral (1 - α) 0 (fun t ↦ g t - g y) y| ≤
      ∫ t in Ioo 0 y, (c2ExtSobolevConst hs * ‖u‖ / Real.Gamma (1 - α)) * (y - t) ^ (1 - α) := by
    rw [riemannLiouvilleIntegral_def, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hyt : 0 < y - t := sub_pos.mpr ht.2
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hyt _), abs_of_pos hG1]
    calc (y - t) ^ (1 - α - 1) / Real.Gamma (1 - α) * |g t - g y|
        ≤ (y - t) ^ (1 - α - 1) / Real.Gamma (1 - α) *
            (c2ExtSobolevConst hs * ‖u‖ * (y - t)) :=
          mul_le_mul_of_nonneg_left (hmvt t ht) (by positivity)
      _ = (c2ExtSobolevConst hs * ‖u‖ / Real.Gamma (1 - α)) *
            ((y - t) ^ (1 - α - 1) * (y - t)) := by ring
      _ = (c2ExtSobolevConst hs * ‖u‖ / Real.Gamma (1 - α)) * (y - t) ^ (1 - α) := by
          congr 1
          conv_lhs => rhs; rw [← Real.rpow_one (y - t)]
          rw [← Real.rpow_add hyt]
          congr 1; ring
  have hterm2 : |riemannLiouvilleIntegral (1 - α) 0 (fun t ↦ g t - g y) y| ≤
      c2ExtSobolevConst hs * ‖u‖ * ((1 - α) * lbar ^ (2 - α) / Real.Gamma (2 - α)) := by
    have heq_int : (∫ t in Ioo 0 y,
          (c2ExtSobolevConst hs * ‖u‖ / Real.Gamma (1 - α)) * (y - t) ^ (1 - α)) =
        c2ExtSobolevConst hs * ‖u‖ * ((1 - α) * y ^ (2 - α) / ((2 - α) * Real.Gamma (2 - α))) := by
      have hGam2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
        rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
      rw [integral_const_mul, h_rpow_eval, hGam2]
      field_simp [h1α.ne', hG1.ne', h2α.ne']
    have hy_pow : y ^ (2 - α) ≤ lbar ^ (2 - α) :=
      Real.rpow_le_rpow hy.1.le hy.2.le h2α.le
    have h2α_ge1 : 1 ≤ 2 - α := by linarith
    have hl_pos : 0 < lbar := hy.1.trans hy.2
    have hfrac : (1 - α) * y ^ (2 - α) / ((2 - α) * Real.Gamma (2 - α)) ≤
        (1 - α) * lbar ^ (2 - α) / Real.Gamma (2 - α) := by
      calc (1 - α) * y ^ (2 - α) / ((2 - α) * Real.Gamma (2 - α))
          ≤ (1 - α) * lbar ^ (2 - α) / (1 * Real.Gamma (2 - α)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hy_pow h1α.le)
              (by positivity) (mul_le_mul_of_nonneg_right h2α_ge1 hG2.le)
        _ = (1 - α) * lbar ^ (2 - α) / Real.Gamma (2 - α) := by rw [one_mul]
    exact hterm2_int.trans (heq_int ▸ mul_le_mul_of_nonneg_left hfrac hC_nn)
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma revPowDiff_memLp {L lbar : ℝ} {α : ℝ} (hα1 : α < 1) :
    MemLp (fun p : Plane2 ↦ (p 1) ^ (1 - α) - 1) 2 (volume.restrict (stripRect L 0 lbar)) := by
  have : IsFiniteMeasure (volume.restrict (stripRect L 0 lbar)) :=
    isFiniteMeasure_restrict.mpr (volume_stripRect_lt_top L 0 lbar).ne
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hc : Continuous (fun p : Plane2 ↦ (p 1) ^ (1 - α) - 1) :=
    ((EuclideanSpace.proj 1).continuous.rpow_const fun _ ↦ Or.inr h1α.le).sub continuous_const
  refine MemLp.of_bound hc.aestronglyMeasurable (lbar ^ (1 - α) + 1) ?_
  rw [ae_restrict_iff' (measurableSet_stripRect L 0 lbar)]
  refine Eventually.of_forall fun p hp ↦ ?_
  rw [mem_stripRect_iff] at hp
  have hpow_nn : 0 ≤ (p 1) ^ (1 - α) := Real.rpow_nonneg hp.2.1.le _
  have hpow_le : (p 1) ^ (1 - α) ≤ lbar ^ (1 - α) :=
    Real.rpow_le_rpow hp.2.1.le hp.2.2.le h1α.le
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hpow_nn, abs_one]; linarith)

private lemma norm_revPowDiff_eq {L lbar : ℝ} (hL : 0 < L) (hl : 0 < lbar) {α : ℝ}
    (hα1 : α < 1) :
    ‖(revPowDiff_memLp (L := L) (lbar := lbar) hα1).toLp
        (fun p : Plane2 ↦ (p 1) ^ (1 - α) - 1)‖ =
      √(L * (lbar ^ (3 - 2 * α) / (3 - 2 * α) -
        2 * (lbar ^ (2 - α) / (2 - α)) + lbar)) := by
  let φ : HoldAllL2 L lbar := (revPowDiff_memLp hα1).toLp _
  have hint_sq : Integrable (fun p : Plane2 ↦ ((p 1) ^ (1 - α) - 1) ^ 2)
      (volume.restrict (stripRect L 0 lbar)) := by
    have hm := revPowDiff_memLp (L := L) (lbar := lbar) hα1
    exact (hm.integrable_mul hm).congr (Eventually.of_forall fun p ↦ by
      simp only [Pi.mul_apply, sq])
  have h1 : ‖φ‖ ^ 2 = ∫ p in stripRect L 0 lbar, ((p 1) ^ (1 - α) - 1) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq φ, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(revPowDiff_memLp (L := L) (lbar := lbar) hα1).coeFn_toLp] with p hp
    change inner ℝ ((φ : Plane2 → ℝ) p) ((φ : Plane2 → ℝ) p) = _
    rw [hp, RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
  have hinner : ∀ y : ℝ,
      (∫ x in Ioo 0 L, ((pt2 x y 1) ^ (1 - α) - 1) ^ 2) = L * (y ^ (1 - α) - 1) ^ 2 := by
    intro y
    simp only [pt2_one]
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hL.le]
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ y ^ (2 - 2 * α)) volume 0 lbar :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ 2 * y ^ (1 - α)) volume 0 lbar :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2
  have hi3 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 lbar := intervalIntegrable_const
  have h_eval : ∫ y in (0 : ℝ)..lbar, (y ^ (1 - α) - 1) ^ 2 =
      lbar ^ (3 - 2 * α) / (3 - 2 * α) - 2 * (lbar ^ (2 - α) / (2 - α)) + lbar := by
    have hcongr : ∫ y in (0 : ℝ)..lbar, (y ^ (1 - α) - 1) ^ 2 =
        ∫ y in (0 : ℝ)..lbar, (y ^ (2 - 2 * α) - 2 * y ^ (1 - α) + 1) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hl.le] at hy
      have hp : (y ^ (1 - α)) ^ 2 = y ^ (2 - 2 * α) := by
        rw [← Real.rpow_natCast (y ^ (1 - α)) 2, ← Real.rpow_mul hy.1, Nat.cast_ofNat]
        congr 1; ring
      calc (y ^ (1 - α) - 1) ^ 2 = (y ^ (1 - α)) ^ 2 - 2 * y ^ (1 - α) + 1 := by ring
        _ = y ^ (2 - 2 * α) - 2 * y ^ (1 - α) + 1 := by rw [hp]
    rw [hcongr, intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), show (2 - 2 * α) + 1 = 3 - 2 * α by ring,
      Real.zero_rpow (by linarith), sub_zero,
      integral_rpow (Or.inl (by linarith)), show (1 - α) + 1 = 2 - α by ring,
      Real.zero_rpow (by linarith), sub_zero,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hsq : ‖φ‖ ^ 2 = L * (lbar ^ (3 - 2 * α) / (3 - 2 * α) -
      2 * (lbar ^ (2 - α) / (2 - α)) + lbar) := by
    rw [h1, integral_stripRect_eq_iterated L 0 lbar hint_sq]
    simp_rw [hinner]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hl.le, h_eval]
  change ‖φ‖ = _
  rw [← Real.sqrt_sq (norm_nonneg φ), hsq]

private lemma constOne_memLp (L lbar : ℝ) :
    MemLp (fun _ : Plane2 ↦ (1 : ℝ)) 2 (volume.restrict (stripRect L 0 lbar)) := by
  have : IsFiniteMeasure (volume.restrict (stripRect L 0 lbar)) :=
    isFiniteMeasure_restrict.mpr (volume_stripRect_lt_top L 0 lbar).ne
  exact memLp_const (1 : ℝ)

private lemma norm_constOne_le {L lbar : ℝ} (hL : 0 < L) (hl : 0 < lbar) :
    ‖(constOne_memLp L lbar).toLp (fun _ : Plane2 ↦ (1 : ℝ))‖ ≤ √(L * lbar) := by
  have : IsFiniteMeasure (volume.restrict (stripRect L 0 lbar)) :=
    isFiniteMeasure_restrict.mpr (volume_stripRect_lt_top L 0 lbar).ne
  have hvol : volume (stripRect L 0 lbar) = ENNReal.ofReal (L * lbar) := by
    simpa only [sub_zero] using volume_stripRect_eq L 0 lbar hL
  have h1 := (constOne_memLp L lbar).norm_toLp_le_measureReal_rpow_mul
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (volume_stripRect_lt_top L 0 lbar).ne (M := 1)
    (Eventually.of_forall fun _ ↦ by norm_num)
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (mul_pos hL hl).le,
    ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow, mul_one] at h1
  exact h1

private def opNormBoundFn (L lbar s : ℝ) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (α : ℝ) : ℝ :=
  c2ExtSobolevConst hs *
    (√(L * (lbar ^ (3 - 2 * α) / (3 - 2 * α) -
        2 * (lbar ^ (2 - α) / (2 - α)) + lbar)) / Real.Gamma (2 - α) +
      (|(Real.Gamma (2 - α))⁻¹ - 1| + (1 - α) * lbar ^ (2 - α) / Real.Gamma (2 - α)) *
        √(L * lbar))

private lemma opNorm_caputoRevYCLM_add_le {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    ‖caputoRevYCLM hL hl hs hα0 hα1 + (revYHoldAllL2CLM hL hl).comp (derivYCLM hL hl hs)‖ ≤
      opNormBoundFn L lbar s hs α := by
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hC_nn : 0 ≤ c2ExtSobolevConst hs := (c2ExtSobolevConst_pos hs).le
  have h1α : 0 ≤ 1 - α := by linarith
  have hbound_nn : 0 ≤ opNormBoundFn L lbar s hs α := by
    dsimp only [opNormBoundFn]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nn fun u ↦ ?_
  let φ : HoldAllL2 L lbar := (revPowDiff_memLp hα1).toLp _
  let constOne : HoldAllL2 L lbar := (constOne_memLp L lbar).toLp _
  let c₁ : ℝ := c2ExtSobolevConst hs * ‖u‖ / Real.Gamma (2 - α)
  let c₂ : ℝ := c2ExtSobolevConst hs * ‖u‖ *
    (|(Real.Gamma (2 - α))⁻¹ - 1| + (1 - α) * lbar ^ (2 - α) / Real.Gamma (2 - α))
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hdom := Lp.norm_le_add_of_ae_norm_le
    (f := caputoRevYCLM hL hl hs hα0 hα1 u + (revYHoldAllL2CLM hL hl) (derivYCLM hL hl hs u))
    (g := φ) (h := constOne) hc₁ hc₂ (by
      have h1 := Lp.coeFn_add (caputoRevYCLM hL hl hs hα0 hα1 u)
        ((revYHoldAllL2CLM hL hl) (derivYCLM hL hl hs u))
      have h2 := caputoRevYCLM_ae_eq hL hl hs hα0 hα1 u
      have h3 := revYHoldAllL2CLM_ae_eq hL hl (derivYCLM hL hl hs u)
      have h4 := (measurePreserving_revYPlaneLocal L lbar).quasiMeasurePreserving.ae
        (derivYCLM_ae_eq hL hl hs u)
      filter_upwards [h1, h2, h3, h4, (revPowDiff_memLp (L := L) (lbar := lbar) hα1).coeFn_toLp,
        (constOne_memLp L lbar).coeFn_toLp,
        ae_restrict_mem (measurableSet_stripRect L 0 lbar)] with p hp1 hp2 hp3 hp4 hφ hc1 hp_mem
      dsimp only [revYPlaneLocal] at hp4
      rw [mem_stripRect_iff] at hp_mem
      have hpt := abs_caputoDeriv_revY_add_fderiv_le hs hα1 u (p 0) hp_mem.2
      have hlhs : ‖((caputoRevYCLM hL hl hs hα0 hα1 u +
            (revYHoldAllL2CLM hL hl) (derivYCLM hL hl hs u) : HoldAllL2 L lbar) :
            Plane2 → ℝ) p‖ =
          |MeasureTheory.caputoDeriv α 0
              (fun t ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u
                (pt2 (p 0) (lbar - t))) (p 1) +
            fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u)
              (pt2 (p 0) (lbar - p 1)) e2Plane| := by
        rw [hp1, Pi.add_apply, hp2, hp3, hp4, Real.norm_eq_abs]
      have hφ_p : ‖(φ : Plane2 → ℝ) p‖ = |(p 1) ^ (1 - α) - 1| := by
        change ‖((revPowDiff_memLp (L := L) (lbar := lbar) hα1).toLp _ : Plane2 → ℝ) p‖ = _
        rw [hφ, Real.norm_eq_abs]
      have hc1_p : ‖(constOne : Plane2 → ℝ) p‖ = 1 := by
        change ‖((constOne_memLp L lbar).toLp _ : Plane2 → ℝ) p‖ = _
        rw [hc1, Real.norm_eq_abs, abs_one]
      rw [hlhs, hφ_p, hc1_p]
      refine hpt.trans_eq ?_
      dsimp only [c₁, c₂]; ring)
  have hsum_le : c₁ * ‖φ‖ + c₂ * ‖constOne‖ ≤ opNormBoundFn L lbar s hs α * ‖u‖ := by
    have hφ_norm := norm_revPowDiff_eq hL hl hα1
    have hconst_le := norm_constOne_le hL hl
    have hle2 : c₂ * ‖constOne‖ ≤ c₂ * √(L * lbar) := mul_le_mul_of_nonneg_left hconst_le hc₂
    calc c₁ * ‖φ‖ + c₂ * ‖constOne‖
        ≤ c₁ * √(L * (lbar ^ (3 - 2 * α) / (3 - 2 * α) -
            2 * (lbar ^ (2 - α) / (2 - α)) + lbar)) + c₂ * √(L * lbar) := by
          rw [hφ_norm]; exact add_le_add le_rfl hle2
      _ = opNormBoundFn L lbar s hs α * ‖u‖ := by
          dsimp only [c₁, c₂, opNormBoundFn]; ring
  exact hdom.trans hsum_le

/-- As `α → 1⁻`, the reversed Caputo operator `caputoRevYCLM` converges in operator norm on
`HoldAllSobolev L lbar s →L[ℝ] HoldAllL2 L lbar` to `-(revYHoldAllL2CLM ∘ derivYCLM)`. -/
theorem tendsto_caputoRevYCLM_opNorm {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    Tendsto (fun α : ℝ ↦
        if h : 0 < α ∧ α < 1 then
          ‖caputoRevYCLM hL hl hs h.1 h.2 +
            (revYHoldAllL2CLM hL hl).comp (derivYCLM hL hl hs)‖
        else 0)
      (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
  have h2sub : Tendsto (fun α : ℝ ↦ 2 - α) (𝓝 1) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_id (x := 𝓝 (1 : ℝ)))
    rwa [show (2 : ℝ) - 1 = 1 by norm_num] at h
  have h3sub : Tendsto (fun α : ℝ ↦ 3 - 2 * α) (𝓝 1) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (3 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_id (x := 𝓝 (1 : ℝ))))
    rwa [show (3 : ℝ) - 2 * 1 = 1 by norm_num] at h
  have hG1 : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hgam : Tendsto (fun α : ℝ ↦ Real.Gamma (2 - α)) (𝓝 1) (𝓝 1) := by
    have h := hG1.tendsto.comp h2sub
    rwa [Real.Gamma_one] at h
  have hp_at : ContinuousAt (fun x : ℝ ↦ lbar ^ x) 1 :=
    Real.continuousAt_const_rpow (a := lbar) (b := (1 : ℝ)) hl.ne'
  have hp1 : Tendsto (fun α : ℝ ↦ lbar ^ (3 - 2 * α)) (𝓝 1) (𝓝 lbar) := by
    have h := hp_at.tendsto.comp h3sub
    rwa [Real.rpow_one] at h
  have hp2 : Tendsto (fun α : ℝ ↦ lbar ^ (2 - α)) (𝓝 1) (𝓝 lbar) := by
    have h := hp_at.tendsto.comp h2sub
    rwa [Real.rpow_one] at h
  have hrad : Tendsto (fun α : ℝ ↦ L * (lbar ^ (3 - 2 * α) / (3 - 2 * α) -
      2 * (lbar ^ (2 - α) / (2 - α)) + lbar)) (𝓝 1) (𝓝 0) := by
    have h := (((hp1.div h3sub one_ne_zero).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (hp2.div h2sub one_ne_zero))).add
      (tendsto_const_nhds (x := lbar))).const_mul L
    rwa [div_one, show L * (lbar - 2 * lbar + lbar) = 0 by ring] at h
  have hsqrt : Tendsto (fun α : ℝ ↦ √(L * (lbar ^ (3 - 2 * α) / (3 - 2 * α) -
      2 * (lbar ^ (2 - α) / (2 - α)) + lbar))) (𝓝 1) (𝓝 0) := by
    have h := hrad.sqrt
    rwa [Real.sqrt_zero] at h
  have hterm1 : Tendsto (fun α : ℝ ↦ √(L * (lbar ^ (3 - 2 * α) / (3 - 2 * α) -
      2 * (lbar ^ (2 - α) / (2 - α)) + lbar)) / Real.Gamma (2 - α)) (𝓝 1) (𝓝 0) := by
    have h := hsqrt.div hgam one_ne_zero
    rwa [zero_div] at h
  have hterm2 : Tendsto (fun α : ℝ ↦ |(Real.Gamma (2 - α))⁻¹ - 1|) (𝓝 1) (𝓝 0) := by
    have h := ((hgam.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    rwa [inv_one, sub_self, abs_zero] at h
  have h1sub : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝 1) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (1 : ℝ)))
    rwa [sub_self] at h
  have hterm3 : Tendsto (fun α : ℝ ↦ (1 - α) * lbar ^ (2 - α) / Real.Gamma (2 - α))
      (𝓝 1) (𝓝 0) := by
    have h := (h1sub.mul hp2).div hgam one_ne_zero
    rwa [zero_mul, zero_div] at h
  have hη_lim : Tendsto (opNormBoundFn L lbar s hs) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
    have h := ((hterm1.add ((hterm2.add hterm3).mul_const √(L * lbar))).const_mul
      (c2ExtSobolevConst hs)).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [add_zero, zero_mul, add_zero, mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη_lim ?_ ?_
  · refine Eventually.of_forall fun α ↦ ?_
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
      α (hα0 : 0 < α) (hα1 : α < 1)
    split_ifs with h
    · exact opNorm_caputoRevYCLM_add_le hL hl hs h.1 h.2
    · exact (h ⟨hα0, hα1⟩).elim

/-! ### 3. `α = 1` Reversed-PDE Homogeneous Cauchy Uniqueness on `HoldAllSobolev` -/

private lemma eqOn_Icc_zero_of_ae_eq_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hae : f =ᵐ[volume.restrict (Ioo a b)] 0) :
    ∀ t ∈ Icc a b, f t = 0 := fun t ht ↦ by
  have hIoo : EqOn f 0 (Ioo a b) := MeasureTheory.Measure.eqOn_of_ae_eq
    (μ := (volume : Measure ℝ)) hae (hf.mono Ioo_subset_Icc_self) continuousOn_const
    (by rw [(isOpen_Ioo (a := a) (b := b)).interior_eq]; exact subset_closure)
  have hmem : t ∈ closure (Ioo a b) := (closure_Ioo hab.ne).symm ▸ ht
  have : (nhdsWithin t (Ioo a b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  exact tendsto_nhds_unique ((hf t ht).tendsto.mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ (hIoo hr).symm))

private lemma c2Ext_lateral_and_init_zero {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] {α₀ α_L : ℝ} (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0)
    {u : HoldAllSobolev L lbar s}
    (hlat : lateralRobinCLM hl hs α₀ 0 α_L 0 u = 0)
    (hinit : horizTraceValCLM hL hs 0 u = 0) :
    (∀ y ∈ Icc 0 lbar,
      FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 0 y) = 0 ∧
        FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 L y) = 0) ∧
    (∀ x ∈ Icc 0 L, FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x 0) = 0) := by
  have ⟨hlat0, hlatL⟩ := lateralRobinCLM_ae_eq hl hs α₀ 0 α_L 0 u
  have hfst0 : ((lateralRobinCLM hl hs α₀ 0 α_L 0 u).fst : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lbar)]
      0 := by
    have : (lateralRobinCLM hl hs α₀ 0 α_L 0 u).fst = 0 := by
      rw [← WithLp.ofLp_fst, hlat, WithLp.ofLp_zero, Prod.fst_zero]
    rw [this]; exact Lp.coeFn_zero ℝ 2 _
  have hsnd0 : ((lateralRobinCLM hl hs α₀ 0 α_L 0 u).snd : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lbar)]
      0 := by
    have : (lateralRobinCLM hl hs α₀ 0 α_L 0 u).snd = 0 := by
      rw [← WithLp.ofLp_snd, hlat, WithLp.ofLp_zero, Prod.snd_zero]
    rw [this]; exact Lp.coeFn_zero ℝ 2 _
  have h0_all := eqOn_Icc_zero_of_ae_eq_Ioo hl
    ((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_pt2_right 0)).continuousOn
    (by
      filter_upwards [hlat0, hfst0] with y hy1 hy2
      have : α₀ * FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 0 y) = 0 := by
        simpa only [zero_mul, sub_zero, Pi.zero_apply] using hy1.symm.trans hy2
      exact (mul_eq_zero.mp this).resolve_left hα₀)
  have hL_all := eqOn_Icc_zero_of_ae_eq_Ioo hl
    ((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_pt2_right L)).continuousOn
    (by
      filter_upwards [hlatL, hsnd0] with y hy1 hy2
      have : α_L * FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 L y) = 0 := by
        simpa only [zero_mul, add_zero, Pi.zero_apply] using hy1.symm.trans hy2
      exact (mul_eq_zero.mp this).resolve_left hαL)
  have hinit_all := eqOn_Icc_zero_of_ae_eq_Ioo hL
    ((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_pt2_left 0)).continuousOn
    (by
      have h0 : (horizTraceValCLM hL hs 0 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] 0 := by
        rw [hinit]; exact Lp.coeFn_zero ℝ 2 _
      exact (horizTraceValCLM_ae_eq hL hs 0 u).symm.trans h0)
  exact ⟨fun y hy ↦ ⟨h0_all y hy, hL_all y hy⟩, hinit_all⟩

private lemma holdAllSobolev_eq_zero_of_modal_zero {L lbar s : ℝ} (hL : 0 < L)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] {u : HoldAllSobolev L lbar s}
    (hmodes : ∀ y ∈ Ioo 0 lbar, ∀ k : ℕ,
      ∫ x in (0 : ℝ)..L, FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x y) *
        dirSineL L k x = 0) : u = 0 := by
  ext ⟨p, hp⟩
  have hp' : p 0 ∈ Ioo 0 L ∧ p 1 ∈ Ioo 0 lbar := mem_stripRect_iff.mp hp
  have hslice := eqOn_zero_of_forall_integral_mul_dirSineL_eq_zero hL
    ((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_pt2_left (p 1))).continuousOn
    (hmodes (p 1) hp'.2) (Ioo_subset_Icc_self hp'.1)
  have hval : FractionalSobolev.c2Ext (stripRect L 0 lbar) u p = 0 := by
    have hpt : FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 (p 0) (p 1)) = 0 := hslice
    rwa [pt2_self] at hpt
  rw [← FractionalSobolev.c2Ext_eq_on (stripRect L 0 lbar) u ⟨p, hp⟩]
  dsimp only
  rw [hval, ← FractionalSobolev.c2Ext_eq_on (stripRect L 0 lbar) 0 ⟨p, hp⟩,
    FractionalSobolev.c2Ext_zero, Pi.zero_apply]

private lemma hasDerivAt_modalSine_local {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (u : HoldAllSobolev L lbar s) (k : ℕ)
    (y : ℝ) :
    HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..L,
        FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x τ) * dirSineL L k x)
      (∫ x in (0 : ℝ)..L,
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x y) e2Plane *
          dirSineL L k x) y := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hcd := FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs)
    (stripRect L 0 lbar) u
  have hM : Integrable (fun _ : ℝ ↦ c2ExtSobolevConst hs * ‖u‖ * √(2 / L))
      (volume.restrict (Ioo 0 L)) := integrable_const _
  have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo 0 L))
    (s := univ) univ_mem
    (F := fun τ x ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x τ) * dirSineL L k x)
    (F' := fun τ x ↦
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x τ) e2Plane * dirSineL L k x)
    (bound := fun _ ↦ c2ExtSobolevConst hs * ‖u‖ * √(2 / L))
    (Eventually.of_forall fun τ ↦ (((FractionalSobolev.continuous_c2Ext _ u).comp
      (continuous_pt2_left τ)).mul (continuous_dirSineL L k)).aestronglyMeasurable)
    ((((FractionalSobolev.continuous_c2Ext _ u).comp (continuous_pt2_left y)).mul
      (continuous_dirSineL L k)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (((c2Ext_fderiv_continuous hs _ u e2Plane).comp (continuous_pt2_left y)).mul
      (continuous_dirSineL L k)).aestronglyMeasurable
    (Eventually.of_forall fun x τ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, dirSineL_eq_sin hL, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := (c2Ext_bounds hs (stripRect L 0 lbar) u (pt2 x τ) e2Plane e2Plane).2.1
      simp only [norm_e2Plane, mul_one] at h1
      have h2 : √(2 / L) * |Real.sin (((k : ℝ) + 1) * Real.pi / L * x)| ≤ √(2 / L) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
      exact mul_le_mul h1 h2 (by positivity) (mul_nonneg (c2ExtSobolevConst_pos hs).le
        (norm_nonneg _)))
    hM
    (Eventually.of_forall fun x τ _ ↦ by
      have hpt : HasDerivAt (fun r ↦ pt2 x r) e2Plane τ :=
        (((hasDerivAt_id τ).smul_const e2Plane).const_add (x • e1Plane)).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ pt2_eq_add_smul x r) |>.congr_deriv (one_smul ℝ e2Plane)
      exact ((hcd.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt τ
        hpt).mul_const (dirSineL L k x))
  simpa only [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo] using hhd.2

/-- Homogeneous `α = 1` reversed-PDE Cauchy uniqueness on `HoldAllSobolev`: if `u` satisfies
homogeneous Dirichlet lateral boundary, `u(·, 0) = 0`, and
`-(revYHoldAllL2CLM (derivYCLM u)) + sqrtNegLapXRevYCLM u = 0`, then `u = 0`. -/
theorem holdAllSobolev_eq_zero_of_revDerivAdd_eq_zero {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {α₀ α_L : ℝ} (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0) (u : HoldAllSobolev L lbar s)
    (hlat : lateralRobinCLM hl hs α₀ 0 α_L 0 u = 0)
    (hinit : horizTraceValCLM hL hs 0 u = 0)
    (hpde : -(revYHoldAllL2CLM hL hl (derivYCLM hL hl hs u)) +
        sqrtNegLapXRevYCLM hL hl hs u = 0) :
    u = 0 := by
  have ⟨hlat_pt, hinit_pt⟩ := c2Ext_lateral_and_init_zero hL hl hs hα₀ hαL hlat hinit
  have heq_clm : derivYCLM hL hl hs u = sqrtNegLapXCLM hL hl hs u := by
    have h := congrArg (revYHoldAllL2CLM hL hl) hpde
    rw [map_add, map_neg, revYHoldAllL2CLM_comp_self, sqrtNegLapXRevYCLM_def,
      ContinuousLinearMap.comp_apply, revYHoldAllL2CLM_comp_self, map_zero] at h
    exact neg_add_eq_zero.mp h
  have hpde_ae : ∀ᵐ p ∂volume.restrict (stripRect L 0 lbar),
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) p e2Plane =
        (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) p := by
    have hdy := (derivYCLM_ae_eq hL hl hs u).symm
    rwa [heq_clm] at hdy
  have hmp_prod := measurePreserving_plane2ToProd_stripRect L 0 lbar
  have hpde_slice : ∀ᵐ y ∂volume.restrict (Ioo 0 lbar), ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x y) e2Plane =
        (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 x y) := by
    have hprod_ae := hmp_prod.symm.quasiMeasurePreserving.ae_eq_comp hpde_ae
    have hprod_ae' : ∀ᵐ z ∂(volume.restrict (Ioo 0 L)).prod (volume.restrict (Ioo 0 lbar)),
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 z.1 z.2) e2Plane =
          (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 z.1 z.2) := by
      filter_upwards [hprod_ae] with z hz
      dsimp only [Function.comp_def] at hz
      rwa [plane2ToProd_symm_apply] at hz
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume.restrict (Ioo 0 lbar))
        (ν := volume.restrict (Ioo 0 L))).quasiMeasurePreserving.ae hprod_ae')
  refine holdAllSobolev_eq_zero_of_modal_zero hL fun y hy k ↦ ?_
  let v : ℝ → ℝ := fun τ ↦ ∫ x in (0 : ℝ)..L,
    FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 x τ) * dirSineL L k x
  have hv_hd := hasDerivAt_modalSine_local hL hs u k
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun τ ↦ (hv_hd τ).continuousAt
  have hv_dcont : Continuous (deriv v) := by
    have heq : deriv v = fun τ ↦ ∫ x in (0 : ℝ)..L,
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 x τ) e2Plane *
          dirSineL L k x := funext fun τ ↦ (hv_hd τ).deriv
    rw [heq]
    have hc : Continuous (fun p : ℝ × ℝ ↦
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 p.2 p.1) e2Plane *
          dirSineL L k p.2) :=
      ((c2Ext_fderiv_continuous hs _ u e2Plane).comp
        (((continuous_snd.smul continuous_const).add
          (continuous_fst.smul continuous_const)).congr
            fun p ↦ (pt2_eq_add_smul p.2 p.1).symm)).mul
        ((continuous_dirSineL L k).comp continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 L
  have hode_ae :
      (fun τ ↦ deriv v τ + (-√(dirEigVal L k)) * v τ) =ᵐ[volume.restrict (Ioo 0 lbar)] 0 := by
    filter_upwards [hpde_slice, integral_slice_sqrtNegLapXCLM_mul_dirSineL hL hl hs u k
      (fun τ hτ ↦ hlat_pt τ (Ioo_subset_Icc_self hτ))] with τ hτ_x hsq
    rw [(hv_hd τ).deriv, neg_mul]
    dsimp only [v]
    rw [← hsq]
    have hint_eq :
        ∫ x in (0 : ℝ)..L, fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u)
            (pt2 x τ) e2Plane * dirSineL L k x =
          ∫ x in (0 : ℝ)..L,
            (sqrtNegLapXCLM hL hl hs u : Plane2 → ℝ) (pt2 x τ) * dirSineL L k x := by
      rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hτ_x] with x hx
      rw [hx]
    rw [hint_eq, add_neg_cancel, Pi.zero_apply]
  have hode_cont : Continuous (fun τ ↦ deriv v τ + (-√(dirEigVal L k)) * v τ) :=
    hv_dcont.add (continuous_const.mul hv_cont)
  have hode_Icc := eqOn_Icc_zero_of_ae_eq_Ioo hl hode_cont.continuousOn hode_ae
  have hv0 : v 0 = 0 := by
    dsimp only [v]
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [hinit_pt x (Ioo_subset_Icc_self hx), zero_mul]
  let μ : ℝ := -√(dirEigVal L k)
  let g : ℝ → ℝ := fun τ ↦ Real.exp (μ * τ) * v τ
  have hg_cont : ContinuousOn g (Icc 0 y) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hv_cont).continuousOn
  have hg_deriv : ∀ τ ∈ Ioo 0 y, HasDerivAt g 0 τ := fun τ hτ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (Real.exp (μ * τ) * μ) τ :=
      (((hasDerivAt_id τ).const_mul μ).congr_deriv (mul_one _)).exp
    have h2 : HasDerivAt v (deriv v τ) τ := (hv_hd τ).differentiableAt.hasDerivAt
    refine (h1.mul h2).congr_deriv ?_
    have hode_τ := hode_Icc τ ⟨hτ.1.le, hτ.2.le.trans hy.2.le⟩
    linear_combination Real.exp (μ * τ) * hode_τ
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hy.1 hg_cont hg_deriv
  have hgy : g y = g 0 := sub_eq_zero.mp
    ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hy.1.ne'))
  have hgy0 : Real.exp (μ * y) * v y = 0 := by
    simpa only [g, hv0, mul_zero] using hgy
  exact (mul_eq_zero.mp hgy0).resolve_left (Real.exp_pos _).ne'

end Papers.arxiv_2309_13617
