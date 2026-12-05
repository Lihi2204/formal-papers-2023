module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C. Berselli, Stefanos Georgiadis,
   "Three results on the Energy conservation for the 3D Euler equations", arXiv:2307.04410,
   https://arxiv.org/abs/2307.04410, DOI: https://doi.org/10.1007/s00030-024-00924-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04410.MollifierLp

import PaperLib.Analysis.Convolution.HolderMollifier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Mollifier Approximation Estimates and Besov Measurability on $\mathbb{T}^3$

Establishes the Hölder/Besov and Sobolev translation and mollification estimates (`eq:conv1`–
`eq:conv7`), countable rational characterization of $B^\beta_{q,\infty}(\mathbb{T}^3)$, and
space-time measurability of the Besov seminorm and norm.

## Source correspondence

* Section 2.1 (`main.tex`, lines 409–449):
  `eLpNorm_translate_sub_le_of_memTorusBesov` (`eq:conv1`),
  `eLpNorm_sub_periodicMollify_le_of_besov` (`eq:conv2`),
  `exists_const_torusSpatialGrad_periodicMollify_le_of_besov` (`eq:conv3`),
  `eLpNorm_translate_sub_le_of_memTorusW1p` (`eq:conv4`),
  `eLpNorm_sub_periodicMollify_le_of_w1p` (`eq:conv5`),
  `exists_const_torusSpatialGrad_periodicMollify_le` (`eq:conv6`),
  `exists_const_torusSpatialGrad_periodicMollify_le_of_w1p` (`eq:conv7`).
* Section 3 (`main.tex`): `ratVec3`, `hasBesovBound_iff_rat`,
  `besovSeminorm_eq_iSup_rat`, `aestronglyMeasurable_besovSeminorm`,
  `aestronglyMeasurable_torusBesovNorm`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Convolution

/-! ### 1. Internal Minkowski, Duality, and Derivative Scaling Helpers -/

private lemma qmp_shift_toTorus3 {ν : Measure Vec3} [SFinite ν] {f : Vec3 → Torus3}
    (hf : Continuous f) :
    QuasiMeasurePreserving (fun p : Torus3 × Vec3 ↦ p.1 + f p.2) (μT.prod ν) μT := by
  have hm : Measurable (fun p : Torus3 × Vec3 ↦ p.1 + f p.2) :=
    (continuous_fst.add (hf.comp continuous_snd)).measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hs.preimage hm)]
  simp_rw [show ∀ y : Vec3, μT ((fun z : Torus3 ↦ (z, y)) ⁻¹'
      ((fun p : Torus3 × Vec3 ↦ p.1 + f p.2) ⁻¹' s)) = 0 from fun y ↦ by
    change μT ((fun z : Torus3 ↦ z + f y) ⁻¹' s) = 0
    rw [(measurePreserving_add_right μT (f y)).measure_preimage hs.nullMeasurableSet, hμs],
    lintegral_zero]

private lemma eLpNorm_le_lintegral_eLpNorm {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [SFinite ν] {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {f : Torus3 → E₁} (hf : AEStronglyMeasurable f μT) {g : β → ℝ≥0∞} (hg : Measurable g)
    (hg_top : ∀ y, g y ≠ ∞) {W : Torus3 → β → E₂}
    (hW : AEStronglyMeasurable (Function.uncurry W) (μT.prod ν))
    (hWz : ∀ y : β, AEStronglyMeasurable (fun z ↦ W z y) μT)
    (hpt : ∀ z : Torus3, ‖f z‖ₑ ≤ ∫⁻ y : β, g y * ‖W z y‖ₑ ∂ν) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm f q μT ≤ ∫⁻ y : β, g y * eLpNorm (fun z ↦ W z y) q μT ∂ν := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [← eLpNorm_norm f hf]
    refine AEStronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le hf.norm fun φ hφ ↦ ?_
    calc ‖∫ z, ‖f z‖ * φ z ∂μT‖ₑ
        ≤ ∫⁻ z, ‖f z‖ₑ * ‖φ z‖ₑ ∂μT := (eNorm_integral_le_lintegral_eNorm _).trans_eq
            (lintegral_congr fun z ↦ by rw [eNorm_mul, eNorm_norm])
      _ ≤ ∫⁻ z, (∫⁻ y : β, g y * ‖W z y‖ₑ ∂ν) * ‖φ z‖ₑ ∂μT :=
            lintegral_mono fun z ↦ mul_le_mul_of_nonneg_right (hpt z) bot_le
      _ = ∫⁻ z, ∫⁻ y : β, g y * (‖W z y‖ₑ * ‖φ z‖ₑ) ∂ν ∂μT := lintegral_congr fun z ↦ by
            rw [← lintegral_mul_const' _ _ eNorm_ne_top]
            exact lintegral_congr fun y ↦ mul_assoc _ _ _
      _ = ∫⁻ y : β, g y * ∫⁻ z, ‖W z y‖ₑ * ‖φ z‖ₑ ∂μT ∂ν := by
            rw [lintegral_lintegral_swap ((hg.aemeasurable.comp_snd).mul
              (hW.eNorm.mul (φ.measurable.eNorm.aemeasurable.comp_fst)))]
            exact lintegral_congr fun y ↦ lintegral_const_mul' _ _ (hg_top y)
      _ ≤ ∫⁻ y : β, g y * (eLpNorm (fun z ↦ W z y) ∞ μT * eLpNorm φ 1 μT) ∂ν :=
            lintegral_mono fun y ↦ mul_le_mul_of_nonneg_left (by
              calc ∫⁻ z, ‖W z y‖ₑ * ‖φ z‖ₑ ∂μT
                  ≤ ∫⁻ z, eLpNorm (fun w ↦ W w y) ∞ μT * ‖φ z‖ₑ ∂μT := by
                    refine lintegral_mono_ae ?_
                    filter_upwards [eNorm_ae_le_eLpNormEssSup (fun w ↦ W w y) μT] with z hz
                    rw [← eLpNorm_exponent_top (hWz y)] at hz
                    exact mul_le_mul_of_nonneg_right hz bot_le
                _ = eLpNorm (fun z ↦ W z y) ∞ μT * eLpNorm φ 1 μT := by
                    rw [lintegral_const_mul'' _ φ.measurable.eNorm.aemeasurable,
                      eLpNorm_one_eq_lintegral_eNorm φ.measurable.aestronglyMeasurable]) bot_le
      _ = (∫⁻ y : β, g y * eLpNorm (fun z ↦ W z y) ∞ μT ∂ν) * eLpNorm φ 1 μT := by
            simp_rw [← mul_assoc]; exact lintegral_mul_const' _ _ hφ.eLpNorm_lt_top.ne
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hqr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
    have hqr0 : 0 < q.toReal := zero_lt_one.trans_le hqr
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf]
    calc (∫⁻ z, ‖f z‖ₑ ^ q.toReal ∂μT) ^ (1 / q.toReal)
        ≤ (∫⁻ z, (∫⁻ y : β, g y * ‖W z y‖ₑ ∂ν) ^ q.toReal ∂μT) ^ (1 / q.toReal) := by
            gcongr with z; exact hpt z
      _ ≤ ∫⁻ y : β, (∫⁻ z, (g y * ‖W z y‖ₑ) ^ q.toReal ∂μT) ^ (1 / q.toReal) ∂ν :=
            TauCeti.lintegral_Lp_lintegral_le ((hg.aemeasurable.comp_snd).mul hW.eNorm) hqr
      _ = ∫⁻ y : β, g y * eLpNorm (fun z ↦ W z y) q μT ∂ν := lintegral_congr fun y ↦ by
            have hmul : ∫⁻ z, (g y * ‖W z y‖ₑ) ^ q.toReal ∂μT =
                g y ^ q.toReal * ∫⁻ z, ‖W z y‖ₑ ^ q.toReal ∂μT := by
              rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hqr0.le (hg_top y))]
              exact lintegral_congr fun z ↦ ENNReal.mul_rpow_of_nonneg _ _ hqr0.le
            rw [hmul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hqr0.ne', ENNReal.rpow_one,
              ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (hWz y)]

private lemma enorm_mat3_le_three_mul {M : Mat3} {R : ℝ≥0∞}
    (hM : ∀ i j : Fin 3, ‖M (i, j)‖ₑ ≤ R) : ‖M‖ₑ ≤ 3 * R := by
  rcases eq_or_ne R ∞ with rfl | hR; · simp
  have hsq : ‖M‖ ^ 2 ≤ (3 * R.toReal) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2 ≤ ∑ _p : Fin 3 × Fin 3, R.toReal ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _) (by
            rw [← ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg (a := R)), ofReal_norm,
              ENNReal.ofReal_toReal hR]; exact hM p.1 p.2) 2
      _ = (3 * R.toReal) ^ 2 := by simp; ring
  calc ‖M‖ₑ = ENNReal.ofReal ‖M‖ := (ofReal_norm M).symm
    _ ≤ ENNReal.ofReal (3 * R.toReal) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg M, ENNReal.toReal_nonneg (a := R)])
    _ = 3 * R := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hR]; norm_num

private lemma lintegral_three_mul_enorm_fderiv {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∫⁻ y : Vec3, 3 * ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖ₑ =
      ENNReal.ofReal (3 * MeasureTheory.mollifierFirstDerivConst ρ * ε⁻¹) := by
  have h_eq : MeasureTheory.rescaledMollifier ρ ε =
      fun x : Vec3 ↦ ε ^ (-(3 : ℝ)) * ρ (ε⁻¹ • x) := by
    ext x; rw [MeasureTheory.rescaledMollifier_apply, finrank_euclideanSpace_fin]
    simp only [Nat.cast_ofNat]
  have hfd (y : Vec3) : fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y =
      (ε ^ (-(3 : ℝ)) * ε⁻¹) • fderiv ℝ ρ (ε⁻¹ • y) := by
    have hd : HasFDerivAt (fun x : Vec3 ↦ ε ^ (-(3 : ℝ)) * ρ (ε⁻¹ • x))
        (ε ^ (-(3 : ℝ)) • (fderiv ℝ ρ (ε⁻¹ • y)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ Vec3)) y :=
      (((hρ.contDiff.differentiable (by simp) _).hasFDerivAt).comp y
        ((hasFDerivAt_id y).const_smul ε⁻¹)).const_mul (ε ^ (-(3 : ℝ)))
    rw [h_eq, hd.fderiv]; ext v; simp [smul_eq_mul]; ring
  have hcont := (MeasureTheory.contDiff_rescaledMollifier ε hρ.contDiff).continuous_fderiv (by simp)
  have hint : Integrable (fun y : Vec3 ↦
      ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖) volume :=
    hcont.norm.integrable_of_hasCompactSupport
      ((MeasureTheory.hasCompactSupport_rescaledMollifier hε0
        (fun _ ↦ hρ.eq_zero_of_one_le_norm)).fderiv ℝ).norm
  have hpt (y : Vec3) : ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖ =
      (ε ^ (-(3 : ℝ)) * ε⁻¹) * ‖fderiv ℝ ρ (ε⁻¹ • y)‖ := by
    rw [hfd y, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hε0.le _) (inv_nonneg.mpr hε0.le))]
  have h1 : ∫⁻ y : Vec3, ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖ₑ =
      ENNReal.ofReal (ε⁻¹ * MeasureTheory.mollifierFirstDerivConst ρ) := by
    rw [show ∫⁻ y, ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖ₑ =
        ENNReal.ofReal (∫ y, ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖) by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun y ↦ (ofReal_norm _).symm]
    congr 1; simp_rw [hpt, integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume (fun y : Vec3 ↦ ‖fderiv ℝ ρ y‖) ε⁻¹
      (hR := inv_nonneg.mpr hε0.le), finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul,
      ← MeasureTheory.mollifierFirstDerivConst_def]
    have hpow : ε ^ (-(3 : ℝ)) * ε ^ (3 : ℕ) = 1 := by
      rw [← Real.rpow_natCast ε 3, ← Real.rpow_add hε0]; norm_num
    linear_combination (ε⁻¹ * MeasureTheory.mollifierFirstDerivConst ρ) * hpow
  rw [lintegral_const_mul'' 3 hcont.eNorm.measurable.aemeasurable, h1,
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private lemma eLpNorm_sub_periodicMollify_le_of_bound {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {ε : ℝ} (hε0 : 0 < ε) {q : ℝ≥0∞} (hq : 1 ≤ q) {u : Torus3 → Vec3}
    (hu_meas : AEStronglyMeasurable u μT) (hu1 : MemLp u 1 μT) {B : ℝ≥0∞}
    (hB : ∀ y : Vec3, ‖y‖ < ε → eLpNorm (fun z ↦ u (z - toTorus3 y) - u z) q μT ≤ B) :
    eLpNorm (fun z ↦ u z - periodicMollify ρ ε u z) q μT ≤ B := by
  have hg_meas : Measurable fun y : Vec3 ↦ ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) :=
    (ENNReal.continuous_ofReal.comp
      (MeasureTheory.contDiff_rescaledMollifier ε hρ.contDiff).continuous).measurable
  have hqmp : QuasiMeasurePreserving (fun p : Torus3 × Vec3 ↦ p.1 - toTorus3 p.2)
      (μT.prod volume) μT := by
    simpa [sub_eq_add_neg] using qmp_shift_toTorus3 continuous_toTorus3.neg
  have hW_meas : AEStronglyMeasurable
      (Function.uncurry fun (z : Torus3) (y : Vec3) ↦ u (z - toTorus3 y) - u z)
      (μT.prod volume) := (hu_meas.comp_quasiMeasurePreserving hqmp).sub hu_meas.comp_fst
  have hpt (z : Torus3) : ‖u z - periodicMollify ρ ε u z‖ₑ ≤
      ∫⁻ y : Vec3, ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) *
        ‖u (z - toTorus3 y) - u z‖ₑ := by
    have hsub : periodicMollify ρ ε u z - u z =
        ∫ y : Vec3, MeasureTheory.rescaledMollifier ρ ε y • (u (z - toTorus3 y) - u z) := by
      have hconst : (∫ y : Vec3, MeasureTheory.rescaledMollifier ρ ε y • u z) = u z := by
        rw [integral_smul_const (MeasureTheory.rescaledMollifier ρ ε) (u z),
          MeasureTheory.integral_rescaledMollifier hε0, hρ.integral_eq_one, one_smul]
      conv_lhs => rw [periodicMollify_apply, ← hconst]
      rw [← integral_sub (integrable_rescaledMollifier_smul_sub hρ hε0 hu1 z)
        ((MeasureTheory.integrable_rescaledMollifier hε0 hρ.integrable).smul_const (u z))]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ (smul_sub _ _ _).symm)
    rw [← eNorm_neg, neg_sub, hsub]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ ?_)
    rw [eNorm_smul,
      Real.eNorm_of_nonneg (MeasureTheory.rescaledMollifier_nonneg hε0.le hρ.nonneg y)]
  calc eLpNorm (fun z ↦ u z - periodicMollify ρ ε u z) q μT
      ≤ ∫⁻ y : Vec3, ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) *
          eLpNorm (fun z ↦ u (z - toTorus3 y) - u z) q μT :=
        eLpNorm_le_lintegral_eLpNorm
          (hu_meas.sub (isSmoothTorus_periodicMollify hρ hε0 hu1).continuous.aestronglyMeasurable)
          hg_meas (fun _ ↦ ENNReal.ofReal_ne_top) hW_meas
          (fun y ↦ (hu_meas.comp_quasiMeasurePreserving
            (measurePreserving_sub_right μT (toTorus3 y)).quasiMeasurePreserving).sub hu_meas)
          hpt hq
    _ ≤ ∫⁻ y : Vec3, ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) * B :=
        lintegral_mono fun y ↦ by
          by_cases hy : ‖y‖ < ε
          · exact mul_le_mul_of_nonneg_left (hB y hy) bot_le
          · push Not at hy; rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hε0
              (fun _ ↦ hρ.eq_zero_of_one_le_norm) hy, ENNReal.ofReal_zero, zero_mul, zero_mul]
    _ = B := by
        rw [lintegral_mul_const _ hg_meas, ← ofReal_integral_eq_lintegral_ofReal
          (MeasureTheory.integrable_rescaledMollifier hε0 hρ.integrable)
          (Eventually.of_forall (MeasureTheory.rescaledMollifier_nonneg hε0.le hρ.nonneg)),
          MeasureTheory.integral_rescaledMollifier hε0, hρ.integral_eq_one, ENNReal.ofReal_one,
          one_mul]

private lemma eLpNorm_torusSpatialGrad_periodicMollify_le_of_pt {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : Torus3 → Vec3} (hu1 : MemLp u 1 μT) {W : Torus3 → Vec3 → Vec3}
    (hW_meas : AEStronglyMeasurable (Function.uncurry W) (μT.prod volume))
    (hW_z : ∀ y, AEStronglyMeasurable (fun z ↦ W z y) μT)
    (hW_eq : ∀ z i j, ∫ y : Vec3,
        fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y (EuclideanSpace.single j 1) •
          u (z - toTorus3 y) i =
      ∫ y : Vec3, fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y
        (EuclideanSpace.single j 1) • W z y i) :
    eLpNorm (torusSpatialGrad (periodicMollify ρ ε u)) q μT ≤
      ∫⁻ y : Vec3, (3 * ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖ₑ) *
        eLpNorm (fun z ↦ W z y) q μT := by
  refine eLpNorm_le_lintegral_eLpNorm
    (isSmoothTorus_periodicMollify hρ hε0 hu1).hasTorusWeakGrad.aestronglyMeasurable_right
    (measurable_const.mul ((MeasureTheory.contDiff_rescaledMollifier ε
      hρ.contDiff).continuous_fderiv (by simp)).eNorm.measurable)
    (fun _ ↦ ENNReal.mul_ne_top (by simp) eNorm_ne_top) hW_meas hW_z (fun z ↦ ?_) hq
  simp only [Pi.mul_apply]
  rw [show (∫⁻ y : Vec3, (3 * ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖ₑ) * ‖W z y‖ₑ) =
      3 * ∫⁻ y : Vec3, ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖ₑ * ‖W z y‖ₑ from
    (lintegral_congr fun y ↦ mul_assoc _ _ _).trans
      (lintegral_const_mul' (3 : ℝ≥0∞) _ ENNReal.ofNat_ne_top)]
  refine enorm_mat3_le_three_mul fun i j ↦ ?_
  have hui : MemLp (fun w ↦ u w i) 1 μT := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hu1
  rw [torusSpatialGrad_apply, show (fun w ↦ periodicMollify ρ ε u w i) =
      periodicMollify ρ ε (fun w ↦ u w i) from funext fun w ↦
        periodicMollify_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) i) hρ hε0 hu1 w,
    torusPartialDeriv_periodicMollify_eq_integral hρ hε0 hui j z, hW_eq z i j]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  rw [eNorm_smul]; simp_rw [← ofReal_norm]
  refine mul_le_mul (ENNReal.ofReal_le_ofReal ?_)
    (ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (W z y) i)) bot_le bot_le
  have h1 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
  exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [h1, mul_one])

/-! ### 2. Besov and Sobolev Convolution and Translation Estimates (`lem:convolution-Holder`) -/

/-- **Besov translation increment (`eq:conv1`)**:
`‖u(· + y) - u(·)‖_q ≤ [u]_{B^β_{q,∞}} * ‖y‖^β`. -/
theorem eLpNorm_translate_sub_le_of_memTorusBesov {q : ℝ≥0∞} {β : ℝ} {u : Torus3 → Vec3}
    (hu : MemTorusBesov q β u) (y : Vec3) :
    eLpNorm (fun z ↦ u (z + toTorus3 y) - u z) q μT ≤
      ENNReal.ofReal (besovSeminorm q β u * ‖y‖ ^ β) :=
  (hasBesovBound_iff.1 hu.hasBesovBound).2 y

/-- **Besov mollification approximation (`eq:conv2`)**:
`‖u - u_ε‖_q ≤ [u]_{B^β_{q,∞}} * ε^β` for `1 ≤ q ≤ ∞`, `0 ≤ β`, and `ε > 0`. -/
theorem eLpNorm_sub_periodicMollify_le_of_besov {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {ε : ℝ} (hε0 : 0 < ε) {q : ℝ≥0∞} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 ≤ β)
    {u : Torus3 → Vec3} (hu : MemTorusBesov q β u) :
    eLpNorm (fun z ↦ u z - periodicMollify ρ ε u z) q μT ≤
      ENNReal.ofReal (besovSeminorm q β u * ε ^ β) := by
  have huq := (memTorusBesov_iff.1 hu).1
  refine eLpNorm_sub_periodicMollify_le_of_bound hρ hε0 hq huq.aestronglyMeasurable
    (huq.mono_exponent hq) fun y hy ↦ ?_
  rw [show (fun z ↦ u (z - toTorus3 y) - u z) = fun z ↦ u (z + toTorus3 (-y)) - u z by
    ext z; simp_rw [sub_eq_add_neg, map_neg]]
  refine (eLpNorm_translate_sub_le_of_memTorusBesov hu (-y)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [norm_neg]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hy.le hβ)
    (besovSeminorm_nonneg q β u)

/-- **Besov mollified gradient bound (`eq:conv3`)**:
there exists `C > 0` depending only on `ρ` such that
`‖∇ u_ε‖_q ≤ C * [u]_{B^β_{q,∞}} * ε^(β - 1)` for `1 ≤ q ≤ ∞`, `0 ≤ β`, and `ε > 0`. -/
theorem exists_const_torusSpatialGrad_periodicMollify_le_of_besov {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {q : ℝ≥0∞}, 1 ≤ q → ∀ {β : ℝ}, 0 ≤ β →
      ∀ {u : Torus3 → Vec3}, MemTorusBesov q β u →
        eLpNorm (torusSpatialGrad (periodicMollify ρ ε u)) q μT ≤
          ENNReal.ofReal (C * besovSeminorm q β u * ε ^ (β - 1)) := by
  let C : ℝ := 3 * (MeasureTheory.mollifierFirstDerivConst ρ + 1)
  refine ⟨C, by have := MeasureTheory.mollifierFirstDerivConst_nonneg ρ; positivity,
    fun {ε} hε0 {q} hq {β} hβ {u} hu ↦ ?_⟩
  have huq := (memTorusBesov_iff.1 hu).1; have hu1 : MemLp u 1 μT := huq.mono_exponent hq
  have hqmp : QuasiMeasurePreserving (fun p : Torus3 × Vec3 ↦ p.1 - toTorus3 p.2)
      (μT.prod volume) μT := by
    simpa [sub_eq_add_neg] using qmp_shift_toTorus3 continuous_toTorus3.neg
  have hW_meas : AEStronglyMeasurable
      (Function.uncurry fun (z : Torus3) (y : Vec3) ↦ u (z - toTorus3 y) - u z)
      (μT.prod volume) :=
    (huq.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).sub
      huq.aestronglyMeasurable.comp_fst
  have hW_eq (z : Torus3) (i j : Fin 3) :
      ∫ y : Vec3, fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y (EuclideanSpace.single j 1) •
          u (z - toTorus3 y) i =
        ∫ y : Vec3, fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y (EuclideanSpace.single j 1) •
          (u (z - toTorus3 y) - u z) i := by
    have hcs := (MeasureTheory.hasCompactSupport_rescaledMollifier hε0
      (fun _ ↦ hρ.eq_zero_of_one_le_norm)).fderiv ℝ
    have hcont := (MeasureTheory.contDiff_rescaledMollifier ε hρ.contDiff).continuous_fderiv
      (by simp)
    let eval : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
    have hint1 : Integrable (fun y : Vec3 ↦ fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y
        (EuclideanSpace.single j 1) • u (z - toTorus3 y) i) volume :=
      ((hcs.comp_left rfl).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (eval.continuous.comp hcont) (locallyIntegrable_periodicLift_of_memLp_one
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hu1))
        (principalLift z)).integrable.congr (Eventually.of_forall fun y ↦ by
          simp only [periodicLift_apply, map_sub, toTorus3_principalLift]; rfl)
    have hint2 : Integrable (fun y : Vec3 ↦ fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y
        (EuclideanSpace.single j 1) • u z i) volume :=
      (eval.integrable_comp (hcont.integrable_of_hasCompactSupport hcs)).smul_const (u z i)
    have hzero : ∫ y : Vec3, fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y
        (EuclideanSpace.single j 1) • u z i = 0 := by
      rw [integral_smul_const, show ∫ y : Vec3, fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y
          (EuclideanSpace.single j 1) = 0 from by
        change ∫ y, eval (fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y) = 0
        rw [eval.integral_comp_comm (hcont.integrable_of_hasCompactSupport hcs),
          (MeasureTheory.hasCompactSupport_rescaledMollifier hε0
            (fun _ ↦ hρ.eq_zero_of_one_le_norm)).integral_fderiv_eq_zero
            (MeasureTheory.contDiff_rescaledMollifier ε (hρ.contDiff.of_le (by simp))), map_zero],
        zero_smul]
    rw [← sub_zero (∫ y, _), ← hzero, ← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ (smul_sub _ _ _).symm)
  have hg_meas : Measurable fun y : Vec3 ↦
      3 * ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖ₑ :=
    measurable_const.mul ((MeasureTheory.contDiff_rescaledMollifier ε
      hρ.contDiff).continuous_fderiv (by simp)).eNorm.measurable
  calc eLpNorm (torusSpatialGrad (periodicMollify ρ ε u)) q μT
      ≤ ∫⁻ y : Vec3, (3 * ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖ₑ) *
          eLpNorm (fun z ↦ u (z - toTorus3 y) - u z) q μT :=
        eLpNorm_torusSpatialGrad_periodicMollify_le_of_pt hρ hε0 hq hu1 hW_meas
          (fun y ↦ (huq.aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right μT (toTorus3 y)).quasiMeasurePreserving).sub
            huq.aestronglyMeasurable) hW_eq
    _ ≤ ∫⁻ y : Vec3, (3 * ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖ₑ) *
          ENNReal.ofReal (besovSeminorm q β u * ε ^ β) :=
        lintegral_mono fun y ↦ by
          by_cases hy : ‖y‖ ≤ ε
          · have hbd : eLpNorm (fun z ↦ u (z - toTorus3 y) - u z) q μT ≤
                ENNReal.ofReal (besovSeminorm q β u * ‖y‖ ^ β) := by
              rw [show (fun z ↦ u (z - toTorus3 y) - u z) =
                  fun z ↦ u (z + toTorus3 (-y)) - u z by ext z; simp_rw [sub_eq_add_neg, map_neg],
                ← norm_neg y]; exact eLpNorm_translate_sub_le_of_memTorusBesov hu (-y)
            exact mul_le_mul_of_nonneg_left (hbd.trans (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hy hβ)
                (besovSeminorm_nonneg q β u)))) bot_le
          · push Not at hy
            have hfd : fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y = 0 := by
              refine (EventuallyEq.fderiv_eq ?_).trans (fderiv_const_apply (0 : ℝ))
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
              exact MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hε0
                (fun _ ↦ hρ.eq_zero_of_one_le_norm) hz.le
            rw [hfd, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero, mul_zero, zero_mul,
              zero_mul]
    _ = ENNReal.ofReal (3 * MeasureTheory.mollifierFirstDerivConst ρ * ε⁻¹) *
          ENNReal.ofReal (besovSeminorm q β u * ε ^ β) := by
        rw [lintegral_mul_const _ hg_meas, lintegral_three_mul_enorm_fderiv hρ hε0]
    _ ≤ ENNReal.ofReal (C * besovSeminorm q β u * ε ^ (β - 1)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num)
          (MeasureTheory.mollifierFirstDerivConst_nonneg ρ)) (inv_nonneg.mpr hε0.le))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow : ε⁻¹ * ε ^ β = ε ^ (β - 1) := by
          rw [Real.rpow_sub hε0, Real.rpow_one, div_eq_mul_inv]; ring
        have hle : 3 * MeasureTheory.mollifierFirstDerivConst ρ ≤ C := by dsimp [C]; linarith
        calc 3 * MeasureTheory.mollifierFirstDerivConst ρ * ε⁻¹ * (besovSeminorm q β u * ε ^ β)
            = (3 * MeasureTheory.mollifierFirstDerivConst ρ) * besovSeminorm q β u *
                (ε⁻¹ * ε ^ β) := by ring
          _ ≤ C * besovSeminorm q β u * ε ^ (β - 1) := by
              rw [hpow]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
                (besovSeminorm_nonneg q β u)) (Real.rpow_nonneg hε0.le _)

private lemma fderiv_periodicLift_eq_matMulVec {f : Torus3 → Vec3} (hf : IsSmoothTorus f)
    (x y : Vec3) :
    fderiv ℝ (periodicLift f) x y = matMulVec (torusSpatialGrad f (toTorus3 x)) y := by
  ext i; rw [matMulVec_apply]
  have hy : y = ∑ j : Fin 3, y j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]
  let proj : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hcomp : fderiv ℝ (fun w ↦ periodicLift f w i) x = proj.comp (fderiv ℝ (periodicLift f) x) :=
    (proj.hasFDerivAt.comp x
      (((isSmoothTorus_iff.1 hf).differentiable (by simp) _).hasFDerivAt)).fderiv
  rw [show (fderiv ℝ (periodicLift f) x y) i = fderiv ℝ (fun w ↦ periodicLift f w i) x y by
    rw [hcomp]; rfl]
  conv_lhs => rw [hy]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, show (fun w ↦ periodicLift f w i) = periodicLift (fun w ↦ f w i) by
    ext w; simp [periodicLift_apply], torusSpatialGrad_apply, torusPartialDeriv_periodicLift,
    mul_comm]

private lemma eLpNorm_translate_sub_le_of_smooth {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : Torus3 → Vec3} {G : Torus3 → Mat3} (hG : HasTorusWeakGrad u G) (y : Vec3) :
    eLpNorm (fun z ↦ periodicMollify ρ δ u (z + toTorus3 y) - periodicMollify ρ δ u z) q μT ≤
      ENNReal.ofReal ‖y‖ * eLpNorm G q μT := by
  let uδ := periodicMollify ρ δ u
  have huδ_sm : IsSmoothTorus uδ := isSmoothTorus_periodicMollify hρ hδ0 hG.memLp_left
  have hG_sm : IsSmoothTorus (periodicMollify ρ δ G) :=
    isSmoothTorus_periodicMollify hρ hδ0 hG.memLp_right
  let W : Torus3 → ℝ → Mat3 := fun z t ↦ periodicMollify ρ δ G (z + toTorus3 (t • y))
  have hW_cont : Continuous (Function.uncurry W) := hG_sm.continuous.comp
    (continuous_fst.add (continuous_toTorus3.comp (continuous_snd.smul continuous_const)))
  have hpt (z : Torus3) : ‖uδ (z + toTorus3 y) - uδ z‖ₑ ≤
      ∫⁻ t : ℝ in Set.Ioc 0 1, ENNReal.ofReal ‖y‖ * ‖W z t‖ₑ := by
    let γ : ℝ → Vec3 := fun t ↦ periodicLift uδ (principalLift z + t • y)
    let γ' : ℝ → Vec3 := fun t ↦ fderiv ℝ (periodicLift uδ) (principalLift z + t • y) y
    have hcont_γ' : Continuous γ' := (ContinuousLinearMap.apply ℝ Vec3 y).continuous.comp
      (((isSmoothTorus_iff.1 huδ_sm).continuous_fderiv (by simp)).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    have hW_int : IntegrableOn (fun t ↦ ‖y‖ * ‖W z t‖) (Set.Ioc 0 1) :=
      (continuous_const.mul
        (hW_cont.comp (continuous_const.prodMk continuous_id)).norm).integrableOn_Ioc
    have hftc : ∫ t in (0 : ℝ)..1, γ' t = γ 1 - γ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
        (((isSmoothTorus_iff.1 huδ_sm).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
          (by simpa using ((hasDerivAt_id t).smul_const y).const_add (principalLift z)))
        (hcont_γ'.intervalIntegrable 0 1)
    rw [← show γ 1 = uδ (z + toTorus3 y) by simp [γ, map_add, toTorus3_principalLift],
      ← show γ 0 = uδ z by simp [γ, toTorus3_principalLift], ← hftc]
    have hle_norm : ‖∫ t in (0 : ℝ)..1, γ' t‖ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖y‖ * ‖W z t‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_mono_on hcont_γ'.norm.integrableOn_Ioc hW_int measurableSet_Ioc
        fun t _ ↦ ?_
      dsimp only [γ', W]
      rw [fderiv_periodicLift_eq_matMulVec huδ_sm, map_add, toTorus3_principalLift,
        torusSpatialGrad_periodicMollify_eq_periodicMollify hρ hδ0 hδ1 hG]
      exact (norm_matMulVec_le _ _).trans_eq (mul_comm _ _)
    calc ‖∫ t in (0 : ℝ)..1, γ' t‖ₑ
        = ENNReal.ofReal ‖∫ t in (0 : ℝ)..1, γ' t‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, ‖y‖ * ‖W z t‖) :=
          ENNReal.ofReal_le_ofReal hle_norm
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (‖y‖ * ‖W z t‖) :=
          ofReal_integral_eq_lintegral_ofReal hW_int
            (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ‖y‖ * ‖W z t‖ₑ := lintegral_congr fun t ↦ by
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  calc eLpNorm (fun z ↦ uδ (z + toTorus3 y) - uδ z) q μT
      ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ‖y‖ * eLpNorm (fun z ↦ W z t) q μT :=
        eLpNorm_le_lintegral_eLpNorm
          ((huδ_sm.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable.sub
            huδ_sm.continuous.aestronglyMeasurable)
          measurable_const (fun _ ↦ ENNReal.ofReal_ne_top) hW_cont.aestronglyMeasurable
          (fun t ↦ (hG_sm.continuous.comp
            (continuous_id.add continuous_const)).aestronglyMeasurable) hpt hq
    _ ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ‖y‖ * eLpNorm G q μT :=
        lintegral_mono fun t ↦ mul_le_mul_of_nonneg_left (by
          change eLpNorm (periodicMollify ρ δ G ∘ fun z ↦ z + toTorus3 (t • y)) q μT ≤ _
          rw [eLpNorm_comp_measurePreserving hG_sm.continuous.aestronglyMeasurable
            (measurePreserving_add_right μT (toTorus3 (t • y)))]
          exact eLpNorm_periodicMollify_le_self hρ hδ0 hδ1 hq hG.aestronglyMeasurable_right) bot_le
    _ = ENNReal.ofReal ‖y‖ * eLpNorm G q μT := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- **Sobolev translation increment (`eq:conv4`)**:
`‖u(· + y) - u(·)‖_q ≤ ‖y‖ * ‖G‖_q` whenever `HasTorusWeakGrad u G` and `1 ≤ q ≤ ∞`. -/
theorem eLpNorm_translate_sub_le_of_memTorusW1p {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : Torus3 → Vec3} {G : Torus3 → Mat3} (hG : HasTorusWeakGrad u G) (y : Vec3) :
    eLpNorm (fun z ↦ u (z + toTorus3 y) - u z) q μT ≤ ENNReal.ofReal ‖y‖ * eLpNorm G q μT := by
  let ρ := canonicalMollifier; have hρ := isRadialMollifier_canonicalMollifier
  let u_n : ℕ → Torus3 → Vec3 := fun n ↦ periodicMollify ρ (1 / (n + 1 : ℝ)) u
  have htend_eLp : Tendsto (fun n : ℕ ↦ eLpNorm (fun z ↦ u_n n z - u z) 1 μT) atTop (𝓝 0) :=
    (tendsto_eLpNorm_periodicMollify_sub hρ le_rfl ENNReal.one_ne_top hG.memLp_left).comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ mem_Ioi.2 (by positivity)⟩)
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero htend_eLp).exists_seq_tendsto_ae
  let f_k : ℕ → Torus3 → Vec3 := fun k z ↦ u_n (ns k) (z + toTorus3 y) - u_n (ns k) z
  let f : Torus3 → Vec3 := fun z ↦ u (z + toTorus3 y) - u z
  have hf_ae : ∀ᵐ z ∂μT, Tendsto (fun k ↦ f_k k z) atTop (𝓝 (f z)) := by
    filter_upwards [(measurePreserving_add_right μT
      (toTorus3 y)).quasiMeasurePreserving.tendsto_ae hns_ae, hns_ae] with z hz1 hz2
    exact hz1.sub hz2
  have hbound (k : ℕ) : eLpNorm (f_k k) q μT ≤ ENNReal.ofReal ‖y‖ * eLpNorm G q μT :=
    eLpNorm_translate_sub_le_of_smooth hρ (by positivity)
      ((div_le_one (by positivity)).2 (by linarith [show (0 : ℝ) ≤ ns k from Nat.cast_nonneg _]))
      hq hG y
  have hfk_meas (k : ℕ) : AEStronglyMeasurable (f_k k) μT :=
    have hc := (isSmoothTorus_periodicMollify hρ (by positivity) hG.memLp_left).continuous
    (hc.comp (continuous_id.add continuous_const)).aestronglyMeasurable.sub hc.aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable f μT :=
    (hG.aestronglyMeasurable_left.comp_quasiMeasurePreserving
      (measurePreserving_add_right μT (toTorus3 y)).quasiMeasurePreserving).sub
      hG.aestronglyMeasurable_left
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_exponent_top hf_meas]; refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hall : ∀ᵐ z ∂μT, ∀ k : ℕ, ‖f_k k z‖ₑ ≤ ENNReal.ofReal ‖y‖ * eLpNorm G ∞ μT :=
      ae_all_iff.2 fun k ↦ by
        have hk := eNorm_ae_le_eLpNormEssSup (f_k k) μT
        rw [← eLpNorm_exponent_top (hfk_meas k)] at hk
        filter_upwards [hk] with z hz; exact hz.trans (hbound k)
    filter_upwards [hf_ae, hall] with z hzt hzk
    exact le_of_tendsto (continuous_eNorm.continuousAt.tendsto.comp hzt) (Eventually.of_forall hzk)
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hqr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
    have hqr0 : 0 < q.toReal := zero_lt_one.trans_le hqr
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf_meas]
    have h_int : ∫⁻ z, ‖f z‖ₑ ^ q.toReal ∂μT ≤
        (ENNReal.ofReal ‖y‖ * eLpNorm G q μT) ^ q.toReal :=
      calc ∫⁻ z, ‖f z‖ₑ ^ q.toReal ∂μT
          = ∫⁻ z, liminf (fun k ↦ ‖f_k k z‖ₑ ^ q.toReal) atTop ∂μT := lintegral_congr_ae <| by
              filter_upwards [hf_ae] with z hz
              exact (((ENNReal.continuous_rpow_const).comp
                continuous_eNorm).continuousAt.tendsto.comp hz).liminf_eq.symm
        _ ≤ liminf (fun k ↦ ∫⁻ z, ‖f_k k z‖ₑ ^ q.toReal ∂μT) atTop :=
            lintegral_liminf_le' fun k ↦ (hfk_meas k).eNorm.pow_const q.toReal
        _ ≤ (ENNReal.ofReal ‖y‖ * eLpNorm G q μT) ^ q.toReal :=
            liminf_le_of_frequently_le (Frequently.of_forall fun k ↦ by
              have hkb := hbound k
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (hfk_meas k)] at hkb
              calc ∫⁻ z, ‖f_k k z‖ₑ ^ q.toReal ∂μT
                  = ((∫⁻ z, ‖f_k k z‖ₑ ^ q.toReal ∂μT) ^ (1 / q.toReal)) ^ q.toReal := by
                    rw [← ENNReal.rpow_mul, one_div_mul_cancel hqr0.ne', ENNReal.rpow_one]
                _ ≤ (ENNReal.ofReal ‖y‖ * eLpNorm G q μT) ^ q.toReal :=
                    ENNReal.rpow_le_rpow hkb hqr0.le)
    calc (∫⁻ z, ‖f z‖ₑ ^ q.toReal ∂μT) ^ (1 / q.toReal)
        ≤ ((ENNReal.ofReal ‖y‖ * eLpNorm G q μT) ^ q.toReal) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow h_int (by positivity)
      _ = ENNReal.ofReal ‖y‖ * eLpNorm G q μT := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hqr0.ne', ENNReal.rpow_one]

/-- **Sobolev mollification approximation (`eq:conv5`)**:
`‖u - u_ε‖_q ≤ ε * ‖G‖_q` for `HasTorusWeakGrad u G`, `1 ≤ q ≤ ∞`, and `ε > 0`. -/
theorem eLpNorm_sub_periodicMollify_le_of_w1p {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {ε : ℝ} (hε0 : 0 < ε) {q : ℝ≥0∞} (hq : 1 ≤ q) {u : Torus3 → Vec3} {G : Torus3 → Mat3}
    (hG : HasTorusWeakGrad u G) :
    eLpNorm (fun z ↦ u z - periodicMollify ρ ε u z) q μT ≤
      ENNReal.ofReal ε * eLpNorm G q μT := by
  refine eLpNorm_sub_periodicMollify_le_of_bound hρ hε0 hq hG.aestronglyMeasurable_left
    hG.memLp_left fun y hy ↦ ?_
  rw [show (fun z ↦ u (z - toTorus3 y) - u z) = fun z ↦ u (z + toTorus3 (-y)) - u z by
    ext z; simp_rw [sub_eq_add_neg, map_neg]]
  refine (eLpNorm_translate_sub_le_of_memTorusW1p hq hG (-y)).trans ?_
  rw [norm_neg]; exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hy.le) bot_le

/-- **$L^q$ mollified gradient bound (`eq:conv6`)**:
there exists `C > 0` depending only on `ρ` such that
`‖∇ u_ε‖_q ≤ C * ε⁻¹ * ‖u‖_q` for `1 ≤ q ≤ ∞`, `u ∈ L^q`, and `ε > 0`. -/
theorem exists_const_torusSpatialGrad_periodicMollify_le {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {q : ℝ≥0∞}, 1 ≤ q → ∀ {u : Torus3 → Vec3},
      MemLp u q μT →
        eLpNorm (torusSpatialGrad (periodicMollify ρ ε u)) q μT ≤
          ENNReal.ofReal (C * ε⁻¹) * eLpNorm u q μT := by
  let C : ℝ := 3 * (MeasureTheory.mollifierFirstDerivConst ρ + 1)
  refine ⟨C, by have := MeasureTheory.mollifierFirstDerivConst_nonneg ρ; positivity,
    fun {ε} hε0 {q} hq {u} hu ↦ ?_⟩
  have hqmp : QuasiMeasurePreserving (fun p : Torus3 × Vec3 ↦ p.1 - toTorus3 p.2)
      (μT.prod volume) μT := by
    simpa [sub_eq_add_neg] using qmp_shift_toTorus3 continuous_toTorus3.neg
  have hW_meas : AEStronglyMeasurable
      (Function.uncurry fun (z : Torus3) (y : Vec3) ↦ u (z - toTorus3 y)) (μT.prod volume) :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have h_eq (y : Vec3) : eLpNorm (fun z ↦ u (z - toTorus3 y)) q μT = eLpNorm u q μT :=
    eLpNorm_comp_measurePreserving hu.aestronglyMeasurable
      (measurePreserving_sub_right μT (toTorus3 y))
  have hg_meas : Measurable fun y : Vec3 ↦
      3 * ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖ₑ :=
    measurable_const.mul ((MeasureTheory.contDiff_rescaledMollifier ε
      hρ.contDiff).continuous_fderiv (by simp)).eNorm.measurable
  calc eLpNorm (torusSpatialGrad (periodicMollify ρ ε u)) q μT
      ≤ ∫⁻ y : Vec3, (3 * ‖fderiv ℝ (MeasureTheory.rescaledMollifier ρ ε) y‖ₑ) *
          eLpNorm (fun z ↦ u (z - toTorus3 y)) q μT :=
        eLpNorm_torusSpatialGrad_periodicMollify_le_of_pt hρ hε0 hq (hu.mono_exponent hq) hW_meas
          (fun y ↦ hu.aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right μT (toTorus3 y)).quasiMeasurePreserving)
          (fun _ _ _ ↦ rfl)
    _ = ENNReal.ofReal (3 * MeasureTheory.mollifierFirstDerivConst ρ * ε⁻¹) * eLpNorm u q μT := by
        simp_rw [h_eq]; rw [lintegral_mul_const _ hg_meas, lintegral_three_mul_enorm_fderiv hρ hε0]
    _ ≤ ENNReal.ofReal (C * ε⁻¹) * eLpNorm u q μT :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (by dsimp [C]; linarith) (inv_nonneg.mpr hε0.le))) bot_le

/-- **Young's convolution inequality on weak gradients (`eq:conv7`)**:
there exists `C > 0` depending only on `ρ` such that for `ε ∈ (0, 1]` and `1 ≤ q ≤ r ≤ ∞`,
`‖∇ u_ε‖_r ≤ C * ε ^ (-3 * (1 / q - 1 / r)) * ‖G‖_q` whenever `HasTorusWeakGrad u G`. -/
theorem exists_const_torusSpatialGrad_periodicMollify_le_of_w1p {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {q r : ℝ≥0∞}, 1 ≤ q → q ≤ r →
      ∀ {u : Torus3 → Vec3} {G : Torus3 → Mat3}, HasTorusWeakGrad u G →
        eLpNorm (torusSpatialGrad (periodicMollify ρ ε u)) r μT ≤
          ENNReal.ofReal (C * ε ^ (-3 * (q⁻¹.toReal - r⁻¹.toReal))) * eLpNorm G q μT := by
  obtain ⟨C, hC0, hC⟩ := eLpNorm_periodicMollify_le hρ
  refine ⟨C, hC0, fun {ε} hε0 hε1 {q r} hq hqr {u G} hG ↦ ?_⟩
  rw [funext (torusSpatialGrad_periodicMollify_eq_periodicMollify hρ hε0 hε1 hG)]
  exact hC hε0 hε1 hq hqr hG.aestronglyMeasurable_right

/-! ### 3. Rational Besov Characterization and Space-Time Measurability -/

/-- Embedding of rational grid vectors `Fin 3 → ℚ` into `Vec3`. -/
def ratVec3 (r : Fin 3 → ℚ) : Vec3 := WithLp.toLp 2 fun i ↦ (r i : ℝ)

/-- Definitional unfolding of `ratVec3`. -/
theorem ratVec3_def (r : Fin 3 → ℚ) :
    ratVec3 r = WithLp.toLp 2 fun i ↦ (r i : ℝ) := by rfl

/-- Coordinate evaluation of `ratVec3`. -/
@[simp]
theorem ratVec3_apply (r : Fin 3 → ℚ) (i : Fin 3) : ratVec3 r i = (r i : ℝ) := by rfl

private lemma ratVec3_eq_zero_iff (r : Fin 3 → ℚ) : ratVec3 r = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ Rat.cast_injective (α := ℝ) ?_, fun h ↦ ?_⟩
  · simpa [ratVec3_apply] using congr_fun (congrArg WithLp.ofLp h) i
  · subst h; ext i; simp [ratVec3_apply]

private lemma exists_seq_ratVec3_tendsto (y : Vec3) :
    ∃ r : ℕ → Fin 3 → ℚ, Tendsto (fun n ↦ ratVec3 (r n)) atTop (𝓝 y) := by
  have h_each (n : ℕ) (i : Fin 3) : ∃ q : ℚ, |(q : ℝ) - y i| < 1 / (n + 1 : ℝ) := by
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt (y i)
      (by positivity : (0 : ℝ) < 1 / (n + 1))
    exact ⟨q, by simpa [Real.dist_eq, abs_sub_comm] using hq⟩
  choose r hr using h_each
  refine ⟨r, tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3)⟩
  rw [show ratVec3 (r n) - y = ∑ i : Fin 3, ((r n i : ℝ) - y i) • EuclideanSpace.single i 1 by
    ext j; rw [WithLp.ofLp_sub, WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin 3, ‖((r n i : ℝ) - y i) • EuclideanSpace.single i (1 : ℝ)‖
      = ∑ i : Fin 3, |(r n i : ℝ) - y i| := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 by simp, mul_one,
          Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) / (n + 1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hr n i).le
    _ = 3 * (n + 1 : ℝ)⁻¹ := by simp [one_div]

private lemma continuous_eLpNorm_translate_sub {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞)
    {u : Torus3 → Vec3} (hu : MemLp u q μT) :
    Continuous fun y : Vec3 ↦ eLpNorm (fun z ↦ u (z + toTorus3 y) - u z) q μT := by
  have htend_tor := hu.tendsto_eLpNorm_comp_add_sub hq1 hq_top
  rw [continuous_iff_continuousAt]; intro y₀
  let f : Vec3 → Torus3 → Vec3 := fun w z ↦ u (z + toTorus3 w) - u z
  have hf_mem (w : Vec3) : MemLp (f w) q μT :=
    (hu.comp_measurePreserving (measurePreserving_add_right μT (toTorus3 w))).sub hu
  have hdiff_tend : Tendsto (fun y : Vec3 ↦ eLpNorm (f (y - y₀)) q μT) (𝓝 y₀) (𝓝 0) :=
    htend_tor.comp ((show toTorus3 (y₀ - y₀) = 0 by simp) ▸
      (continuous_toTorus3.comp (continuous_id.sub continuous_const)).continuousAt.tendsto)
  have hle_dist (y : Vec3) :
      |(eLpNorm (f y) q μT).toReal - (eLpNorm (f y₀) q μT).toReal| ≤
        (eLpNorm (f (y - y₀)) q μT).toReal := by
    have hsub_eq : eLpNorm (f y - f y₀) q μT = eLpNorm (f (y - y₀)) q μT := by
      have hfn : f y - f y₀ = fun z ↦ f (y - y₀) (z + toTorus3 y₀) := by
        ext z
        have hz : z + toTorus3 y₀ + toTorus3 (y - y₀) = z + toTorus3 y := by rw [map_sub]; abel
        simp only [f, Pi.sub_apply, hz]; abel_nf
      rw [hfn]
      exact eLpNorm_comp_measurePreserving (hf_mem (y - y₀)).aestronglyMeasurable
        (measurePreserving_add_right μT (toTorus3 y₀))
    have h1 : eLpNorm (f y) q μT ≤ eLpNorm (f y₀) q μT + eLpNorm (f (y - y₀)) q μT := by
      rw [← hsub_eq]
      calc eLpNorm (f y) q μT = eLpNorm (f y₀ + (f y - f y₀)) q μT := by congr 1; ext z; simp
        _ ≤ eLpNorm (f y₀) q μT + eLpNorm (f y - f y₀) q μT := eLpNorm_add_le hq1
    have h2 : eLpNorm (f y₀) q μT ≤ eLpNorm (f y) q μT + eLpNorm (f (y - y₀)) q μT := by
      rw [← hsub_eq]
      calc eLpNorm (f y₀) q μT = eLpNorm (f y - (f y - f y₀)) q μT := by congr 1; ext z; simp
        _ ≤ eLpNorm (f y) q μT + eLpNorm (f y - f y₀) q μT := eLpNorm_sub_le hq1
    have hnt := (hf_mem (y - y₀)).eLpNorm_lt_top.ne
    have h1r := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hf_mem y₀).eLpNorm_lt_top.ne, hnt⟩) h1
    have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(hf_mem y).eLpNorm_lt_top.ne, hnt⟩) h2
    rw [ENNReal.toReal_add (hf_mem y₀).eLpNorm_lt_top.ne hnt] at h1r
    rw [ENNReal.toReal_add (hf_mem y).eLpNorm_lt_top.ne hnt] at h2r
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have htend_real : Tendsto (fun y : Vec3 ↦ (eLpNorm (f y) q μT).toReal) (𝓝 y₀)
      (𝓝 (eLpNorm (f y₀) q μT).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun y ↦ (eLpNorm (f (y - y₀)) q μT).toReal)
      (fun _ ↦ norm_nonneg _) (fun y ↦ by rw [Real.norm_eq_abs]; exact hle_dist y) ?_
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hdiff_tend
  rw [show (fun y : Vec3 ↦ eLpNorm (fun z ↦ u (z + toTorus3 y) - u z) q μT) =
    fun y : Vec3 ↦ ENNReal.ofReal (eLpNorm (f y) q μT).toReal from
      funext fun y ↦ (ENNReal.ofReal_toReal (hf_mem y).eLpNorm_lt_top.ne).symm]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real

/-- Characterization of `HasBesovBound q β u c` using only rational vectors `Fin 3 → ℚ`
when `1 ≤ q < ∞` and `u ∈ L^q(μT)`. -/
theorem hasBesovBound_iff_rat {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) {β : ℝ}
    {u : Torus3 → Vec3} (hu : MemLp u q μT) {c : ℝ} :
    HasBesovBound q β u c ↔
      0 ≤ c ∧ ∀ r : Fin 3 → ℚ,
        eLpNorm (fun z ↦ u (z + toTorus3 (ratVec3 r)) - u z) q μT ≤
          ENNReal.ofReal (c * ‖ratVec3 r‖ ^ β) := by
  rw [hasBesovBound_iff]
  refine ⟨fun ⟨hc, hy⟩ ↦ ⟨hc, fun r ↦ hy (ratVec3 r)⟩, fun ⟨hc, hr⟩ ↦ ⟨hc, fun y ↦ ?_⟩⟩
  by_cases hy0 : y = 0; · subst hy0; simp
  obtain ⟨rn, hrn⟩ := exists_seq_ratVec3_tendsto y
  have hL := (continuous_eLpNorm_translate_sub hq1 hq_top hu).continuousAt.tendsto.comp hrn
  have hrpow :=
    (Real.continuousAt_rpow_const ‖y‖ β (Or.inl (norm_ne_zero_iff.2 hy0))).tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hrn)
  exact le_of_tendsto_of_tendsto hL
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hrpow.const_mul c))
    (Eventually.of_forall fun n ↦ hr (rn n))

private lemma besovSeminorm_eq_enn_toReal {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) (β : ℝ)
    {u : Torus3 → Vec3} (hu : MemLp u q μT) :
    besovSeminorm q β u =
      (⨆ r : Fin 3 → ℚ,
        eLpNorm (fun z ↦ u (z + toTorus3 (ratVec3 r)) - u z) q μT /
          ENNReal.ofReal (‖ratVec3 r‖ ^ β)).toReal := by
  let g : (Fin 3 → ℚ) → ℝ≥0∞ := fun r ↦
    eLpNorm (fun z ↦ u (z + toTorus3 (ratVec3 r)) - u z) q μT / ENNReal.ofReal (‖ratVec3 r‖ ^ β)
  have hhas_iff {c : ℝ} (hc0 : 0 ≤ c) :
      HasBesovBound q β u c ↔ ∀ r : Fin 3 → ℚ, g r ≤ ENNReal.ofReal c := by
    rw [hasBesovBound_iff_rat hq1 hq_top hu, and_iff_right hc0]
    refine forall_congr' fun r ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0; simp [(ratVec3_eq_zero_iff 0).2 rfl, g]
    · have hrp : 0 < ‖ratVec3 r‖ ^ β :=
        Real.rpow_pos_of_pos (norm_pos_iff.2 (mt (ratVec3_eq_zero_iff r).1 hr0)) β
      rw [show g r = _ from rfl, ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hrp).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hc0]
  by_cases htop : ⨆ r : Fin 3 → ℚ, g r = ∞
  · have hempty : {c : ℝ | HasBesovBound q β u c} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hc
      have hle : ⨆ r : Fin 3 → ℚ, g r ≤ ENNReal.ofReal c :=
        iSup_le ((hhas_iff (hasBesovBound_iff.1 hc).1).1 hc)
      rw [htop] at hle; exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
    rw [besovSeminorm_def, hempty, Real.sInf_empty, htop, ENNReal.toReal_top]
  · let M := (⨆ r : Fin 3 → ℚ, g r).toReal
    have hM : HasBesovBound q β u M := (hhas_iff ENNReal.toReal_nonneg).2 fun r ↦ by
      rw [ENNReal.ofReal_toReal htop]; exact le_iSup g r
    have hle : ∀ c ∈ {c : ℝ | HasBesovBound q β u c}, M ≤ c := fun c hc ↦ by
      have hc0 := (hasBesovBound_iff.1 hc).1
      rw [← ENNReal.ofReal_le_ofReal_iff hc0, ENNReal.ofReal_toReal htop]
      exact iSup_le ((hhas_iff hc0).1 hc)
    rw [besovSeminorm_def]
    exact le_antisymm
      (csInf_le ⟨0, fun c hc ↦ (hasBesovBound_iff.1 hc).1⟩ hM) (le_csInf ⟨M, hM⟩ hle)

/-- Representation of `besovSeminorm q β u` as a countable supremum over `Fin 3 → ℚ`
for `1 ≤ q < ∞` and `u ∈ L^q(μT)`. -/
theorem besovSeminorm_eq_iSup_rat {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) (β : ℝ)
    {u : Torus3 → Vec3} (hu : MemLp u q μT) :
    besovSeminorm q β u =
      ⨆ r : Fin 3 → ℚ,
        (eLpNorm (fun z ↦ u (z + toTorus3 (ratVec3 r)) - u z) q μT).toReal / ‖ratVec3 r‖ ^ β := by
  rw [besovSeminorm_eq_enn_toReal hq1 hq_top β hu]
  let g : (Fin 3 → ℚ) → ℝ≥0∞ := fun r ↦
    eLpNorm (fun z ↦ u (z + toTorus3 (ratVec3 r)) - u z) q μT / ENNReal.ofReal (‖ratVec3 r‖ ^ β)
  let f : (Fin 3 → ℚ) → ℝ := fun r ↦
    (eLpNorm (fun z ↦ u (z + toTorus3 (ratVec3 r)) - u z) q μT).toReal / ‖ratVec3 r‖ ^ β
  have hmem (r : Fin 3 → ℚ) : MemLp (fun z ↦ u (z + toTorus3 (ratVec3 r)) - u z) q μT :=
    (hu.comp_measurePreserving (measurePreserving_add_right μT (toTorus3 (ratVec3 r)))).sub hu
  have hg_eq (r : Fin 3 → ℚ) : g r = ENNReal.ofReal (f r) := by
    by_cases hr0 : r = 0
    · subst hr0; simp [g, f, (ratVec3_eq_zero_iff 0).2 rfl]
    · have hrp : 0 < ‖ratVec3 r‖ ^ β :=
        Real.rpow_pos_of_pos (norm_pos_iff.2 (mt (ratVec3_eq_zero_iff r).1 hr0)) β
      dsimp only [g, f]
      rw [ENNReal.ofReal_div_of_pos hrp, ENNReal.ofReal_toReal (hmem r).eLpNorm_lt_top.ne]
  by_cases htop : ⨆ r : Fin 3 → ℚ, g r = ∞
  · have hnot : ¬ BddAbove (Set.range f) := fun ⟨M, hM⟩ ↦ ENNReal.ofReal_ne_top <| top_le_iff.1 <|
      htop ▸ iSup_le fun r ↦ (hg_eq r).symm ▸ ENNReal.ofReal_le_ofReal (hM ⟨r, rfl⟩)
    rw [htop, ENNReal.toReal_top]; change 0 = sSup (Set.range f)
    rw [Real.sSup_of_not_bddAbove hnot]
  · have hfr (r : Fin 3 → ℚ) : f r ≤ (⨆ r : Fin 3 → ℚ, g r).toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg (a := ⨆ r : Fin 3 → ℚ, g r)),
        ENNReal.ofReal_toReal htop, ← hg_eq r]
      exact le_iSup g r
    have hbdd : BddAbove (Set.range f) := ⟨_, Set.forall_mem_range.2 hfr⟩
    refine le_antisymm ?_ (ciSup_le hfr)
    rw [← ENNReal.ofReal_le_ofReal_iff (le_ciSup_of_le hbdd 0
        (div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _))),
      ENNReal.ofReal_toReal htop]
    exact iSup_le fun r ↦ (hg_eq r).symm ▸ ENNReal.ofReal_le_ofReal (le_ciSup hbdd r)

private lemma memLp_of_exists_hasBesovBound {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) {β : ℝ}
    {u : Torus3 → Vec3} (hu_meas : AEStronglyMeasurable u μT)
    (hB : ∃ c : ℝ, HasBesovBound q β u c) : MemLp u q μT := by
  obtain ⟨c, hcB⟩ := hB; obtain ⟨hc0, hc⟩ := hasBesovBound_iff.1 hcB
  let B : Set Vec3 := {y : Vec3 | ∀ i : Fin 3, y i ∈ Set.Ioc (2 * Real.pi) (4 * Real.pi)}
  have hB_meas : MeasurableSet B := by
    rw [show B = ⋂ i : Fin 3,
        (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioc (2 * Real.pi) (4 * Real.pi) by ext y; simp [B]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ioc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  have hB_eq : B = {y : Vec3 | ∀ i, y i ∈ Set.Ioc (2 * Real.pi) (2 * Real.pi + 2 * Real.pi)} := by
    ext y; simp only [B, Set.mem_ofPred_eq, Set.mem_Ioc]
    exact forall_congr' fun _ ↦ and_congr_right fun _ ↦ by
      rw [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring]
  have hB_norm (y : Vec3) (hy : y ∈ B) : ‖y‖ ∈ Set.Icc (2 * Real.pi) (8 * Real.pi) := by
    have hlow : 2 * Real.pi ≤ ‖y‖ :=
      le_trans (le_trans (hy 0).1.le (le_abs_self (y 0))) (PiLp.norm_apply_le y 0)
    have hsq : ‖y‖ ^ 2 ≤ (8 * Real.pi) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 3, ‖y i‖ ^ 2
          ≤ ∑ _i : Fin 3, (4 * Real.pi) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have h0 : 0 ≤ y i := Real.two_pi_pos.le.trans (hy i).1.le
            rw [Real.norm_of_nonneg h0]; exact pow_le_pow_left₀ h0 (hy i).2 2
        _ = 48 * Real.pi ^ 2 := by simp; ring
        _ ≤ 64 * Real.pi ^ 2 := by gcongr; norm_num
        _ = (8 * Real.pi) ^ 2 := by ring
    exact ⟨hlow, (pow_le_pow_iff_left₀ (norm_nonneg y) (by positivity) (by norm_num : 2 ≠ 0)).1 hsq⟩
  let Mβ : ℝ := max ((2 * Real.pi) ^ β) ((8 * Real.pi) ^ β)
  have hMβ (y : Vec3) (hy : y ∈ B) : ‖y‖ ^ β ≤ Mβ := by
    rcases le_or_gt 0 β with hβ | hβ
    · exact (Real.rpow_le_rpow (norm_nonneg _) (hB_norm y hy).2 hβ).trans (le_max_right _ _)
    · calc ‖y‖ ^ β = ‖y‖ ^ (-(-β)) := by rw [neg_neg]
        _ = (‖y‖ ^ (-β))⁻¹ := Real.rpow_neg (norm_nonneg _) (-β)
        _ ≤ ((2 * Real.pi) ^ (-β))⁻¹ := inv_anti₀ (by positivity)
            (Real.rpow_le_rpow (by positivity) (hB_norm y hy).1 (neg_pos.2 hβ).le)
        _ = (2 * Real.pi) ^ β := by rw [← Real.rpow_neg (by positivity), neg_neg]
        _ ≤ Mβ := le_max_left _ _
  have hB_vol : volume B ≠ ∞ :=
    ((isCompact_closedBall (0 : Vec3) (8 * Real.pi)).measure_lt_top.trans_le'
      (measure_mono fun y hy ↦
        by simpa [Metric.mem_closedBall, dist_zero_right] using (hB_norm y hy).2)).ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
  have hqr0 : 0 < q.toReal := zero_lt_one.trans_le hqr
  have h1 : AEMeasurable
      (fun p : Torus3 × Vec3 ↦ ‖u (p.1 + toTorus3 p.2) - u p.1‖ₑ ^ q.toReal)
      (μT.prod (volume.restrict B)) :=
    ((hu_meas.comp_quasiMeasurePreserving (qmp_shift_toTorus3 continuous_toTorus3)).sub
      hu_meas.comp_fst).eNorm.pow_const q.toReal
  have hprod_meas : AEMeasurable
      (Function.uncurry fun (y : Vec3) (z : Torus3) ↦ ‖u (z + toTorus3 y) - u z‖ₑ ^ q.toReal)
      ((volume.restrict B).prod μT) := h1.prod_swap
  have hK_top : ∫⁻ y in B, ∫⁻ z, ‖u (z + toTorus3 y) - u z‖ₑ ^ q.toReal ∂μT < ∞ := by
    have h_inner (y : Vec3) (hy : y ∈ B) :
        ∫⁻ z, ‖u (z + toTorus3 y) - u z‖ₑ ^ q.toReal ∂μT ≤ ENNReal.ofReal (c * Mβ) ^ q.toReal := by
      have hq_meas : AEStronglyMeasurable (fun z ↦ u (z + toTorus3 y) - u z) μT :=
        (hu_meas.comp_quasiMeasurePreserving
          (measurePreserving_add_right μT (toTorus3 y)).quasiMeasurePreserving).sub hu_meas
      have hbd := (hc y).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hMβ y hy) hc0))
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hq_meas] at hbd
      calc ∫⁻ z, ‖u (z + toTorus3 y) - u z‖ₑ ^ q.toReal ∂μT
          = ((∫⁻ z, ‖u (z + toTorus3 y) - u z‖ₑ ^ q.toReal ∂μT) ^ (1 / q.toReal)) ^ q.toReal := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hqr0.ne', ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal (c * Mβ) ^ q.toReal := ENNReal.rpow_le_rpow hbd hqr0.le
    calc ∫⁻ y in B, ∫⁻ z, ‖u (z + toTorus3 y) - u z‖ₑ ^ q.toReal ∂μT
        ≤ ∫⁻ _y in B, ENNReal.ofReal (c * Mβ) ^ q.toReal :=
          setLIntegral_mono_ae' hB_meas (Eventually.of_forall h_inner)
      _ = volume B * ENNReal.ofReal (c * Mβ) ^ q.toReal :=
          (setLIntegral_const B (ENNReal.ofReal (c * Mβ) ^ q.toReal)).trans (mul_comm _ _)
      _ < ∞ := ENNReal.mul_lt_top hB_vol.lt_top
          (ENNReal.rpow_lt_top_of_nonneg hqr0.le ENNReal.ofReal_ne_top)
  rw [lintegral_lintegral_swap hprod_meas] at hK_top
  have hμT_ne : (ae μT).NeBot := ae_neBot.2 fun h0 ↦ by
    have h1 := congrArg (fun m : Measure Torus3 ↦ m Set.univ) h0
    simp [μT_univ] at h1
    linarith [pow_pos Real.two_pi_pos 3]
  obtain ⟨z₀, hz₀⟩ :=
    (ae_lt_top' (AEMeasurable.lintegral_prod_right' hprod_meas.prod_swap) hK_top.ne).exists
  have hshift : ∫⁻ w : Torus3, ‖u w - u z₀‖ₑ ^ q.toReal ∂μT < ∞ := by
    have heq : ∫⁻ w : Torus3, ‖u (z₀ + w) - u z₀‖ₑ ^ q.toReal ∂μT =
        ∫⁻ w : Torus3, ‖u w - u z₀‖ₑ ^ q.toReal ∂μT :=
      (measurePreserving_add_left μT z₀).lintegral_comp_emb
        (MeasurableEquiv.addLeft z₀).measurableEmbedding (fun w ↦ ‖u w - u z₀‖ₑ ^ q.toReal)
    rw [← heq, lintegral_μT_eq_setLIntegral_box _ (fun _ ↦ 2 * Real.pi), ← hB_eq]; exact hz₀
  have hsub_mem : MemLp (fun w ↦ u w - u z₀) q μT := by
    have hsm_sub : AEStronglyMeasurable (fun w ↦ u w - u z₀) μT :=
      hu_meas.sub aestronglyMeasurable_const
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hsm_sub]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hshift.ne
  exact (hsub_mem.add (memLp_const (u z₀))).ae_eq
    (Eventually.of_forall fun w ↦ sub_add_cancel (u w) (u z₀))

private lemma measurable_eLpNorm_prod {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞)
    {g : ℝ × Torus3 → Vec3} (hg : StronglyMeasurable g) :
    Measurable fun t : ℝ ↦ eLpNorm (fun z ↦ g (t, z)) q μT := by
  have heq (t : ℝ) : eLpNorm (fun z ↦ g (t, z)) q μT =
      (∫⁻ z, ‖g (t, z)‖ₑ ^ q.toReal ∂μT) ^ (1 / q.toReal) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hq1).ne' hq_top
      (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  simp_rw [heq]
  exact ((hg.measurable.eNorm).pow_const q.toReal).lintegral_prod_right'.pow_const (1 / q.toReal)

/-- Space-time `AEStronglyMeasurable` regularity of `t ↦ besovSeminorm q β (v t)` on `Ioo 0 T`
from joint space-time measurability of `v`. -/
theorem aestronglyMeasurable_besovSeminorm {T : ℝ} {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞)
    (β : ℝ) {v : ℝ → Torus3 → Vec3}
    (hv : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT)) :
    AEStronglyMeasurable (fun t ↦ besovSeminorm q β (v t)) (volume.restrict (Set.Ioo 0 T)) := by
  let g := hv.mk (Function.uncurry v)
  have hg_sm : StronglyMeasurable g := hv.stronglyMeasurable_mk
  have hae_t : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), v t =ᵐ[μT] fun z ↦ g (t, z) :=
    Measure.ae_ae_of_ae_prod hv.ae_eq_mk
  let φ_enn : ℝ → ℝ≥0∞ := fun t ↦ if eLpNorm (fun z ↦ g (t, z)) q μT = ∞ then 0
    else ⨆ r : Fin 3 → ℚ,
      eLpNorm (fun z ↦ g (t, z + toTorus3 (ratVec3 r)) - g (t, z)) q μT /
        ENNReal.ofReal (‖ratVec3 r‖ ^ β)
  have hφ_meas : Measurable fun t : ℝ ↦ (φ_enn t).toReal :=
    ENNReal.measurable_toReal.comp (Measurable.ite
      (measurableSet_eq.preimage (measurable_eLpNorm_prod hq1 hq_top hg_sm)) measurable_const
      (Measurable.iSup fun r ↦ (measurable_eLpNorm_prod hq1 hq_top
        ((hg_sm.comp_measurable (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub
          hg_sm)).div_const _))
  refine hφ_meas.aestronglyMeasurable.congr ?_
  filter_upwards [hae_t] with t hvt
  let gt : Torus3 → Vec3 := fun z ↦ g (t, z)
  have h_eq_sem : besovSeminorm q β (v t) = besovSeminorm q β gt := by
    have hhas (c : ℝ) : HasBesovBound q β (v t) c ↔ HasBesovBound q β gt c := by
      simp only [hasBesovBound_iff]
      refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
      have hshift : (fun z ↦ v t (z + toTorus3 y) - v t z) =ᵐ[μT]
          fun z ↦ gt (z + toTorus3 y) - gt z := by
        filter_upwards [(measurePreserving_add_right μT
          (toTorus3 y)).quasiMeasurePreserving.ae hvt, hvt] with z hzy hz
        rw [hzy, hz]
      rw [eLpNorm_congr_ae hshift]
    simp only [besovSeminorm_def, hhas]
  rw [h_eq_sem]; dsimp only [φ_enn]; split_ifs with htop
  · have hempty : {c : ℝ | HasBesovBound q β gt c} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hc ↦ (memLp_of_exists_hasBesovBound hq1 hq_top
        (hg_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable
        ⟨c, hc⟩).eLpNorm_lt_top.ne htop
    rw [ENNReal.toReal_zero, besovSeminorm_def, hempty, Real.sInf_empty]
  · exact (besovSeminorm_eq_enn_toReal hq1 hq_top β (lt_top_iff_ne_top.2 htop)).symm

/-- Space-time `AEStronglyMeasurable` regularity of `t ↦ torusBesovNorm q β (v t)` on `Ioo 0 T`
from joint space-time measurability of `v`. -/
theorem aestronglyMeasurable_torusBesovNorm {T : ℝ} {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞)
    (β : ℝ) {v : ℝ → Torus3 → Vec3}
    (hv : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT)) :
    AEStronglyMeasurable (fun t ↦ torusBesovNorm q β (v t)) (volume.restrict (Set.Ioo 0 T)) := by
  let g := hv.mk (Function.uncurry v)
  have hae_t : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), v t =ᵐ[μT] fun z ↦ g (t, z) :=
    Measure.ae_ae_of_ae_prod hv.ae_eq_mk
  have hnorm_meas : AEStronglyMeasurable (fun t : ℝ ↦ (eLpNorm (v t) q μT).toReal)
      (volume.restrict (Set.Ioo 0 T)) :=
    (ENNReal.measurable_toReal.comp
      (measurable_eLpNorm_prod hq1 hq_top hv.stronglyMeasurable_mk)).aestronglyMeasurable.congr
      (hae_t.mono fun t hvt ↦ congrArg ENNReal.toReal (eLpNorm_congr_ae hvt.symm))
  rw [show (fun t ↦ torusBesovNorm q β (v t)) =
      fun t ↦ (eLpNorm (v t) q μT).toReal + besovSeminorm q β (v t) from
    funext fun t ↦ torusBesovNorm_def q β (v t)]
  exact hnorm_meas.add (aestronglyMeasurable_besovSeminorm hq1 hq_top β hv)

end Papers.arxiv_2307_04410

end
