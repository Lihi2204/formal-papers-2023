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

public import Papers.arxiv_2307_04410.Mollifier

import PaperLib.Analysis.Convolution.HolderMollifier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# $L^p$ Estimates, Self-Adjointness, and Convergence for Periodic Mollification

Establishes the $L^s(\mathbb{T}^3)$ norm bounds for the periodized mollifier kernel, Young's
convolution inequality (`eq:conv7`) and contraction on $L^q(\mathbb{T}^3)$, $L^q$-strong
convergence as $\varepsilon \to 0^+$, self-adjointness on $\mathbb{T}^3$, and a.e. uniqueness of
weak spatial gradients.

## Source correspondence

* Section 2.1 (`main.tex`, lines 378–421):
  * Young's inequality: `eLpNorm_periodicMollify_le_self`,
    `eLpNorm_periodicMollify_le`.
  * Approximate identity in $L^q(\mathbb{T}^3)$: `tendsto_eLpNorm_periodicMollify_sub`.
  * Weak gradient uniqueness: `hasTorusWeakGrad_ae_eq`, `torusWeakGrad_ae_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Convolution

/-! ### 1. $L^s$ Bounds for the Periodized Kernel and Young's Inequality -/

/-- The periodized kernel has $L^1(\mu_T)$ norm equal to $1$ for $\varepsilon \in (0, 1]$. -/
theorem eLpNorm_periodizedKernel_one {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    eLpNorm (periodizedKernel ρ ε) 1 μT = 1 := by
  have hsm := isSmoothTorus_periodizedKernel hρ hε0 hε1
  have hmeas : AEStronglyMeasurable (periodizedKernel ρ ε) μT :=
    hsm.continuous.aestronglyMeasurable
  have hint : Integrable (periodizedKernel ρ ε) μT := (hsm.memLp 1).integrable le_rfl
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
  have heq : ∫⁻ z, ‖periodizedKernel ρ ε z‖ₑ ∂μT =
      ∫⁻ z, ENNReal.ofReal (periodizedKernel ρ ε z) ∂μT :=
    lintegral_congr fun z ↦ Real.eNorm_of_nonneg (periodizedKernel_nonneg hρ hε0.le z)
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall (periodizedKernel_nonneg hρ hε0.le)),
    integral_periodizedKernel hρ hε0 hε1, ENNReal.ofReal_one]

/-- Uniform $L^s(\mu_T)$ norm bound on `periodizedKernel ρ ε`:
`‖K_ε‖_s ≤ C * ε ^ (-3 * (1 - 1 / s))` for all `s ≥ 1` and `ε ∈ (0, 1]`. -/
theorem exists_eLpNorm_periodizedKernel_le {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ s : ℝ≥0∞, 1 ≤ s →
      eLpNorm (periodizedKernel ρ ε) s μT ≤
        ENNReal.ofReal (C * ε ^ (-3 * (1 - 1 / s.toReal))) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) 1).exists_bound_of_continuousOn
    hρ.continuous.continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left 1 M),
    fun {ε} hε0 _ s hs ↦ ?_⟩
  let C : ℝ := max 1 M
  have hC1 : 1 ≤ C := le_max_left 1 M
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hρ_le (x : Vec3) : |ρ x| ≤ C := by
    by_cases hx : ‖x‖ ≤ 1
    · exact (hM x (Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hx))).trans
        (le_max_right 1 M)
    · push Not at hx
      rw [hρ.eq_zero_of_one_le_norm hx.le, abs_zero]
      exact hC0.le
  have hK_le (z : Torus3) : periodizedKernel ρ ε z ≤ C * ε ^ (-3 : ℝ) := by
    rw [periodizedKernel_apply, MeasureTheory.rescaledMollifier_apply,
      finrank_euclideanSpace_fin]
    have hnn := (le_abs_self (ρ (ε⁻¹ • principalLift z))).trans (hρ_le _)
    calc ε ^ (-(3 : ℕ) : ℝ) * ρ (ε⁻¹ • principalLift z)
        ≤ ε ^ (-(3 : ℕ) : ℝ) * C :=
          mul_le_mul_of_nonneg_left hnn (Real.rpow_nonneg hε0.le _)
      _ = C * ε ^ (-3 : ℝ) := by norm_num; ring
  have hK_enorm (z : Torus3) :
      ‖periodizedKernel ρ ε z‖ₑ ≤ ENNReal.ofReal (C * ε ^ (-3 : ℝ)) := by
    rw [Real.eNorm_of_nonneg (periodizedKernel_nonneg hρ hε0.le z)]
    exact ENNReal.ofReal_le_ofReal (hK_le z)
  have hε1 : ε ≤ 1 := by assumption
  have hmeas : AEStronglyMeasurable (periodizedKernel ρ ε) μT :=
    (isSmoothTorus_periodizedKernel hρ hε0 hε1).continuous.aestronglyMeasurable
  rcases eq_or_ne s ∞ with rfl | hs_top
  · have hexp : (-3 : ℝ) * (1 - 1 / (∞ : ℝ≥0∞).toReal) = -3 := by simp
    rw [eLpNorm_exponent_top hmeas, hexp]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall hK_enorm)
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hs_r : 1 ≤ s.toReal := by simpa using ENNReal.toReal_mono hs_top hs
  have hs_r0 : 0 < s.toReal := zero_lt_one.trans_le hs_r
  have hexp_nn : 0 ≤ s.toReal - 1 := sub_nonneg.2 hs_r
  let B : ℝ≥0∞ := ENNReal.ofReal (C * ε ^ (-3 : ℝ))
  have h1 : ∫⁻ z, ‖periodizedKernel ρ ε z‖ₑ ^ s.toReal ∂μT ≤ B ^ (s.toReal - 1) := by
    calc ∫⁻ z, ‖periodizedKernel ρ ε z‖ₑ ^ s.toReal ∂μT
        = ∫⁻ z, ‖periodizedKernel ρ ε z‖ₑ ^ (s.toReal - 1) *
            ‖periodizedKernel ρ ε z‖ₑ ∂μT := by
          refine lintegral_congr fun z ↦ ?_
          calc ‖periodizedKernel ρ ε z‖ₑ ^ s.toReal
              = ‖periodizedKernel ρ ε z‖ₑ ^ ((s.toReal - 1) + 1) := by ring_nf
            _ = ‖periodizedKernel ρ ε z‖ₑ ^ (s.toReal - 1) *
                  ‖periodizedKernel ρ ε z‖ₑ ^ (1 : ℝ) :=
                ENNReal.rpow_add_of_nonneg _ _ hexp_nn zero_le_one
            _ = ‖periodizedKernel ρ ε z‖ₑ ^ (s.toReal - 1) *
                  ‖periodizedKernel ρ ε z‖ₑ := by rw [ENNReal.rpow_one]
      _ ≤ ∫⁻ z, B ^ (s.toReal - 1) * ‖periodizedKernel ρ ε z‖ₑ ∂μT := by
          refine lintegral_mono fun z ↦ ?_
          exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hK_enorm z) hexp_nn) bot_le
      _ = B ^ (s.toReal - 1) * ∫⁻ z, ‖periodizedKernel ρ ε z‖ₑ ∂μT :=
          lintegral_const_mul'' _ hmeas.eNorm
      _ = B ^ (s.toReal - 1) := by
          rw [← eLpNorm_one_eq_lintegral_eNorm hmeas,
            eLpNorm_periodizedKernel_one hρ hε0 hε1, mul_one]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hs_top hmeas]
  have h2 : (∫⁻ z, ‖periodizedKernel ρ ε z‖ₑ ^ s.toReal ∂μT) ^ (1 / s.toReal) ≤
      (B ^ (s.toReal - 1)) ^ (1 / s.toReal) :=
    ENNReal.rpow_le_rpow h1 (by positivity)
  have hB_pos : 0 < C * ε ^ (-3 : ℝ) := mul_pos hC0 (Real.rpow_pos_of_pos hε0 _)
  have h3 : (B ^ (s.toReal - 1)) ^ (1 / s.toReal) =
      ENNReal.ofReal ((C * ε ^ (-3 : ℝ)) ^ (1 - 1 / s.toReal)) := by
    rw [← ENNReal.rpow_mul, ← ENNReal.ofReal_rpow_of_pos hB_pos]
    congr 2
    field_simp [hs_r0.ne']
  have hfrac_le : 1 - 1 / s.toReal ≤ 1 := by
    linarith [show (0 : ℝ) ≤ 1 / s.toReal by positivity]
  have h4 : (C * ε ^ (-3 : ℝ)) ^ (1 - 1 / s.toReal) ≤ C * ε ^ (-3 * (1 - 1 / s.toReal)) := by
    rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hε0.le _), ← Real.rpow_mul hε0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε0.le _)
    calc C ^ (1 - 1 / s.toReal) ≤ C ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hC1 hfrac_le
      _ = C := Real.rpow_one C
  exact h2.trans (h3.le.trans (ENNReal.ofReal_le_ofReal h4))

private lemma opNorm_lsmul_le_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b ↦ ?_
  simp [norm_smul, Real.norm_eq_abs]

private lemma opENorm_lsmul_le_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 opNorm_lsmul_le_one

/-- $L^q(\mu_T)$ contraction `‖u_ε‖_q ≤ ‖u‖_q` for `1 ≤ q ≤ ∞`. -/
theorem eLpNorm_periodicMollify_le_self {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : Torus3 → F} (hu : AEStronglyMeasurable u μT) :
    eLpNorm (periodicMollify ρ ε u) q μT ≤ eLpNorm u q μT := by
  rw [periodicMollify_eq_convolution hρ hε0 hε1 u]
  have hK : AEStronglyMeasurable (periodizedKernel ρ ε) μT :=
    (isSmoothTorus_periodizedKernel hρ hε0 hε1).continuous.aestronglyMeasurable
  calc eLpNorm (periodizedKernel ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μT] u) q μT
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ *
          eLpNorm (periodizedKernel ρ ε) 1 μT * eLpNorm u q μT :=
        eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hK hu hq
    _ ≤ 1 * 1 * eLpNorm u q μT := by
        rw [eLpNorm_periodizedKernel_one hρ hε0 hε1]
        gcongr
        exact opENorm_lsmul_le_one
    _ = eLpNorm u q μT := by rw [one_mul, one_mul]

/-- Preservation of `MemLp u q μT` under periodic mollification (`1 ≤ q ≤ ∞`). -/
theorem memLp_periodicMollify {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) {q : ℝ≥0∞} (hq : 1 ≤ q) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : Torus3 → F} (hu : MemLp u q μT) :
    MemLp (periodicMollify ρ ε u) q μT :=
  (isSmoothTorus_periodicMollify hρ hε0 (hu.mono_exponent hq)).memLp q

/-- **Young's convolution inequality (`eq:conv7`)**: for `1 ≤ q ≤ r ≤ ∞` and `ε ∈ (0, 1]`,
`‖u_ε‖_r ≤ C * ε ^ (-3 * (1 / q - 1 / r)) * ‖u‖_q`. -/
theorem eLpNorm_periodicMollify_le {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {q r : ℝ≥0∞}, 1 ≤ q → q ≤ r →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Torus3 → F},
        AEStronglyMeasurable u μT →
          eLpNorm (periodicMollify ρ ε u) r μT ≤
            ENNReal.ofReal (C * ε ^ (-3 * (q⁻¹.toReal - r⁻¹.toReal))) * eLpNorm u q μT := by
  obtain ⟨C, hC0, hKs⟩ := exists_eLpNorm_periodizedKernel_le hρ
  refine ⟨C, hC0, fun {ε} hε0 hε1 {q r} hq hqr {F} _ _ {u} hu ↦ ?_⟩
  rw [periodicMollify_eq_convolution hρ hε0 hε1 u]
  let t : ℝ≥0∞ := 1 + r⁻¹ - q⁻¹
  let s : ℝ≥0∞ := t⁻¹
  have hq_inv : q⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hq
  have hr_inv : r⁻¹ ≤ q⁻¹ := ENNReal.inv_le_inv.2 hqr
  have ht_le : t ≤ 1 := tsub_le_iff_right.2 (by gcongr)
  have hs1 : 1 ≤ s := ENNReal.one_le_inv.2 ht_le
  have hst : s⁻¹ = t := inv_inv t
  have hsqr : s⁻¹ + q⁻¹ = 1 + r⁻¹ := by
    rw [hst]
    exact tsub_add_cancel_of_le (hq_inv.trans le_self_add)
  have hK : AEStronglyMeasurable (periodizedKernel ρ ε) μT :=
    (isSmoothTorus_periodizedKernel hρ hε0 hε1).continuous.aestronglyMeasurable
  have hy := eLpNorm_convolution_le_of_inv_add_inv_eq
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hs1 hq hsqr hK hu
  have hexp : 1 - 1 / s.toReal = q⁻¹.toReal - r⁻¹.toReal := by
    rcases eq_or_ne s ∞ with hs_top | hs_nt
    · rw [hs_top, ENNReal.toReal_top, div_zero, sub_zero]
      have ht0 : t = 0 := by simpa [s] using hs_top
      have h1r_le : 1 + r⁻¹ ≤ q⁻¹ := tsub_eq_zero_iff_le.1 ht0
      have h1_le_q : 1 ≤ q⁻¹ := le_self_add.trans h1r_le
      have hq_eq : q⁻¹ = 1 := le_antisymm hq_inv h1_le_q
      have hr0 : r⁻¹ = 0 := by
        have h : 1 + r⁻¹ ≤ 1 + 0 := by simpa [hq_eq] using h1r_le
        exact le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h) bot_le
      rw [hq_eq, hr0]; simp
    · have h1r_nt : 1 + r⁻¹ ≠ ∞ := ENNReal.add_ne_top.2
        ⟨ENNReal.one_ne_top, ((hr_inv.trans hq_inv).trans_lt ENNReal.one_lt_top).ne⟩
      have hs_inv_toReal : 1 / s.toReal = t.toReal := by
        rw [one_div, ← ENNReal.toReal_inv, hst]
      have hr_nt : r⁻¹ ≠ ∞ := ((hr_inv.trans hq_inv).trans_lt ENNReal.one_lt_top).ne
      have ht_toReal : t.toReal = 1 + r⁻¹.toReal - q⁻¹.toReal := by
        rw [show t = 1 + r⁻¹ - q⁻¹ from rfl, ENNReal.toReal_sub_of_le
          (hq_inv.trans le_self_add) h1r_nt, ENNReal.toReal_add ENNReal.one_ne_top hr_nt,
          ENNReal.toReal_one]
      linarith
  calc eLpNorm (periodizedKernel ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μT] u) r μT
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ *
          eLpNorm (periodizedKernel ρ ε) s μT * eLpNorm u q μT := hy
    _ ≤ 1 * ENNReal.ofReal (C * ε ^ (-3 * (1 - 1 / s.toReal))) * eLpNorm u q μT := by
        gcongr
        · exact opENorm_lsmul_le_one
        · exact hKs hε0 hε1 s hs1
    _ = ENNReal.ofReal (C * ε ^ (-3 * (q⁻¹.toReal - r⁻¹.toReal))) * eLpNorm u q μT := by
        rw [one_mul, hexp]

/-! ### 2. Self-Adjointness, $L^q$-Convergence, and Weak Gradient Uniqueness -/

private lemma integrable_kernel_smul_sub {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Torus3 → F} (hu : MemLp u 1 μT) (z : Torus3) :
    Integrable (fun y : Torus3 ↦ periodizedKernel ρ ε y • u (z - y)) μT := by
  have hK := (isSmoothTorus_periodizedKernel hρ hε0 hε1).continuous
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hK.continuousOn
  have hu_sub : Integrable (fun y : Torus3 ↦ u (z - y)) μT :=
    (hu.comp_measurePreserving (Measure.measurePreserving_sub_left μT z)).integrable le_rfl
  refine (hu_sub.norm.const_mul M).mono'
    (hK.aestronglyMeasurable.smul hu_sub.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using hM y (Set.mem_univ _)) (norm_nonneg _)

/-- Self-adjointness of periodic radial mollification in `⟨u_ε, w⟩_{L^2(μ_T)}`. -/
theorem integral_inner_periodicMollify {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {q q' : ℝ≥0∞} [q.HolderConjugate q']
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {u w : Torus3 → F} (hu : MemLp u q μT) (hw : MemLp w q' μT) :
    ∫ z, ⟪periodicMollify ρ ε u z, w z⟫_ℝ ∂μT =
      ∫ z, ⟪u z, periodicMollify ρ ε w z⟫_ℝ ∂μT := by
  have hK := isSmoothTorus_periodizedKernel hρ hε0 hε1
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hK.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Set.mem_univ _))
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q q'
  have hq'1 : 1 ≤ q' := ENNReal.HolderConjugate.one_le q' q
  have hu1 : MemLp u 1 μT := hu.mono_exponent hq1
  have hw1 : MemLp w 1 μT := hw.mono_exponent hq'1
  have hprod : ∀ {a b : Torus3 → F} {p₁ p₂ : ℝ≥0∞},
      [p₁.HolderConjugate p₂] → MemLp a p₁ μT → MemLp b p₂ μT →
      Integrable (Function.uncurry fun z y : Torus3 ↦
        periodizedKernel ρ ε y * ⟪a (z - y), b z⟫_ℝ) (μT.prod μT) := by
    intro a b p₁ p₂ _ ha hb
    have hqmp : QuasiMeasurePreserving (fun p : Torus3 × Torus3 ↦ p.1 - p.2) (μT.prod μT) μT :=
      quasiMeasurePreserving_sub μT μT
    have haesm : AEStronglyMeasurable (Function.uncurry fun z y : Torus3 ↦
        periodizedKernel ρ ε y * ⟪a (z - y), b z⟫_ℝ) (μT.prod μT) :=
      (hK.continuous.aestronglyMeasurable.comp_snd).mul
        ((ha.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).inner
          hb.aestronglyMeasurable.comp_fst)
    refine (integrable_prod_iff' haesm).2 ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · change Integrable (fun z : Torus3 ↦ periodizedKernel ρ ε y * ⟪a (z - y), b z⟫_ℝ) μT
      have hay : MemLp (fun z ↦ a (z - y)) p₁ μT :=
        ha.comp_measurePreserving (measurePreserving_sub_right μT y)
      have hint_in : Integrable (fun z ↦ ⟪a (z - y), b z⟫_ℝ) μT :=
        (hay.norm.integrable_mul hb.norm).mono'
          (hay.aestronglyMeasurable.inner hb.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ abs_real_inner_le_norm _ _)
      refine (hint_in.norm.const_mul M).mono'
        (aestronglyMeasurable_const.mul hint_in.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hM y (Set.mem_univ _)) (abs_nonneg _)
    · let B : ℝ := M * (eLpNorm a p₁ μT * eLpNorm b p₂ μT).toReal
      refine (integrable_const B).mono' haesm.norm.prod_swap.integral_prod_right'
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hay : MemLp (fun z ↦ a (z - y)) p₁ μT :=
        ha.comp_measurePreserving (measurePreserving_sub_right μT y)
      have hint_mul : Integrable (fun z ↦ ‖a (z - y)‖ * ‖b z‖) μT :=
        hay.norm.integrable_mul hb.norm
      have hen : ENNReal.ofReal (∫ z, ‖a (z - y)‖ * ‖b z‖ ∂μT) ≤
          eLpNorm a p₁ μT * eLpNorm b p₂ μT := by
        have heq_int : ENNReal.ofReal (∫ z, ‖a (z - y)‖ * ‖b z‖ ∂μT) =
            ∫⁻ z, ‖a (z - y)‖ₑ * ‖b z‖ₑ ∂μT := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_mul
            (Eventually.of_forall fun z ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          refine lintegral_congr fun z ↦ ?_
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
        have hholder := TauCeti.enorm_integral_mul_le (μ := μT) (p := p₁) (q := p₂)
          (u := fun z ↦ ‖a (z - y)‖) (v := fun z ↦ ‖b z‖)
        have hnorm_in : ∫⁻ z, ‖a (z - y)‖ₑ * ‖b z‖ₑ ∂μT =
            ‖∫ z, ‖a (z - y)‖ * ‖b z‖ ∂μT‖ₑ := by
          rw [Real.eNorm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _)
            (norm_nonneg _)), heq_int]
        rw [heq_int, hnorm_in]
        calc ‖∫ z, ‖a (z - y)‖ * ‖b z‖ ∂μT‖ₑ
            ≤ eLpNorm (fun z ↦ ‖a (z - y)‖) p₁ μT * eLpNorm (fun z ↦ ‖b z‖) p₂ μT := hholder
          _ = eLpNorm a p₁ μT * eLpNorm b p₂ μT := by
              rw [eLpNorm_norm _ hay.aestronglyMeasurable,
                eLpNorm_norm _ hb.aestronglyMeasurable]
              congr 1
              exact eLpNorm_comp_measurePreserving ha.aestronglyMeasurable
                (measurePreserving_sub_right μT y)
      have hne_top : eLpNorm a p₁ μT * eLpNorm b p₂ μT ≠ ∞ :=
        ENNReal.mul_ne_top ha.eLpNorm_lt_top.ne hb.eLpNorm_lt_top.ne
      have hr_le : ∫ z, ‖a (z - y)‖ * ‖b z‖ ∂μT ≤ (eLpNorm a p₁ μT * eLpNorm b p₂ μT).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hne_top).1 hen
      calc ∫ z, ‖periodizedKernel ρ ε y * ⟪a (z - y), b z⟫_ℝ‖ ∂μT
          = |periodizedKernel ρ ε y| * ∫ z, ‖⟪a (z - y), b z⟫_ℝ‖ ∂μT := by
            simp_rw [norm_mul, Real.norm_eq_abs, integral_const_mul]
        _ ≤ M * ∫ z, ‖a (z - y)‖ * ‖b z‖ ∂μT := by
            refine mul_le_mul (by simpa [Real.norm_eq_abs] using hM y (Set.mem_univ _))
              (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_mul
                (Eventually.of_forall fun z ↦ abs_real_inner_le_norm _ _))
              (integral_nonneg fun _ ↦ norm_nonneg _) hM0
        _ ≤ B := mul_le_mul_of_nonneg_left hr_le hM0
  have hintL : Integrable (Function.uncurry fun z y : Torus3 ↦
      periodizedKernel ρ ε y * ⟪u (z - y), w z⟫_ℝ) (μT.prod μT) := hprod hu hw
  have hintR : Integrable (Function.uncurry fun z y : Torus3 ↦
      periodizedKernel ρ ε y * ⟪w (z - y), u z⟫_ℝ) (μT.prod μT) := hprod hw hu
  have hLHS : ∫ z, ⟪periodicMollify ρ ε u z, w z⟫_ℝ ∂μT =
      ∫ y, ∫ z, periodizedKernel ρ ε y * ⟪u (z - y), w z⟫_ℝ ∂μT ∂μT := by
    have hpt (z : Torus3) : ⟪periodicMollify ρ ε u z, w z⟫_ℝ =
        ∫ y, periodizedKernel ρ ε y * ⟪u (z - y), w z⟫_ℝ ∂μT := by
      rw [periodicMollify_eq_torusIntegral hρ hε0 hε1 u z]
      let Lz : F →L[ℝ] ℝ := (innerSL ℝ).flip (w z)
      change Lz (∫ y, periodizedKernel ρ ε y • u (z - y) ∂μT) = _
      rw [← Lz.integral_comp_comm (integrable_kernel_smul_sub hρ hε0 hε1 hu1 z)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Lz]
      rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
        smul_eq_mul]
    simp_rw [hpt]
    exact integral_integral_swap hintL
  have hRHS : ∫ z, ⟪u z, periodicMollify ρ ε w z⟫_ℝ ∂μT =
      ∫ y, ∫ z, periodizedKernel ρ ε y * ⟪w (z - y), u z⟫_ℝ ∂μT ∂μT := by
    have hpt (z : Torus3) : ⟪u z, periodicMollify ρ ε w z⟫_ℝ =
        ∫ y, periodizedKernel ρ ε y * ⟪w (z - y), u z⟫_ℝ ∂μT := by
      rw [real_inner_comm, periodicMollify_eq_torusIntegral hρ hε0 hε1 w z]
      let Lz : F →L[ℝ] ℝ := (innerSL ℝ).flip (u z)
      change Lz (∫ y, periodizedKernel ρ ε y • w (z - y) ∂μT) = _
      rw [← Lz.integral_comp_comm (integrable_kernel_smul_sub hρ hε0 hε1 hw1 z)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Lz]
      rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
        smul_eq_mul]
    simp_rw [hpt]
    exact integral_integral_swap hintR
  rw [hLHS, hRHS]
  have hsym (y : Torus3) :
      ∫ z, periodizedKernel ρ ε y * ⟪u (z - y), w z⟫_ℝ ∂μT =
        ∫ z, periodizedKernel ρ ε (-y) * ⟪w (z - (-y)), u z⟫_ℝ ∂μT := by
    rw [integral_const_mul, integral_const_mul, periodizedKernel_neg hρ hε0 hε1 y]
    congr 1
    rw [← integral_add_right_eq_self (fun z ↦ ⟪u (z - y), w z⟫_ℝ) y]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, sub_neg_eq_add, real_inner_comm]
  simp_rw [hsym]
  exact integral_neg_eq_self
    (fun y ↦ ∫ z, periodizedKernel ρ ε y * ⟪w (z - y), u z⟫_ℝ ∂μT) μT

/-- Scalar self-adjointness `∫ u_ε * w = ∫ u * w_ε` on `μT`. -/
theorem integral_mul_periodicMollify {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {q q' : ℝ≥0∞} [q.HolderConjugate q']
    {u w : Torus3 → ℝ} (hu : MemLp u q μT) (hw : MemLp w q' μT) :
    ∫ z, periodicMollify ρ ε u z * w z ∂μT =
      ∫ z, u z * periodicMollify ρ ε w z ∂μT := by
  simpa [RCLike.inner_apply, mul_comm] using
    integral_inner_periodicMollify hρ hε0 hε1 hu hw

private lemma quasiMeasurePreserving_sub_toTorus3 :
    QuasiMeasurePreserving (fun p : Torus3 × Vec3 ↦ p.1 - toTorus3 p.2) (μT.prod volume) μT := by
  have hm : Measurable (fun p : Torus3 × Vec3 ↦ p.1 - toTorus3 p.2) :=
    (continuous_fst.sub (continuous_toTorus3.comp continuous_snd)).measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hs.preimage hm)]
  have hzero (y : Vec3) : μT ((fun z : Torus3 ↦ (z, y)) ⁻¹'
      ((fun p : Torus3 × Vec3 ↦ p.1 - toTorus3 p.2) ⁻¹' s)) = 0 := by
    change μT ((fun z : Torus3 ↦ z - toTorus3 y) ⁻¹' s) = 0
    rw [(measurePreserving_sub_right μT (toTorus3 y)).measure_preimage
      hs.nullMeasurableSet, hμs]
  simp_rw [hzero, lintegral_zero]

/-- Strong $L^q(\mu_T)$ convergence `‖u_ε - u‖_q → 0` as `ε → 0⁺` for `1 ≤ q < ∞`. -/
theorem tendsto_eLpNorm_periodicMollify_sub {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {u : Torus3 → F} (hu : MemLp u q μT) :
    Tendsto (fun ε : ℝ ↦ eLpNorm (fun z ↦ periodicMollify ρ ε u z - u z) q μT)
      (𝓝[>] 0) (𝓝 0) := by
  have htend_tor : Tendsto (fun h : Torus3 ↦ eLpNorm (fun z ↦ u (z + h) - u z) q μT)
      (𝓝 0) (𝓝 0) := hu.tendsto_eLpNorm_comp_add_sub hq1 hq_top
  have htend_vec : Tendsto (fun y : Vec3 ↦ eLpNorm (fun z ↦ u (z - toTorus3 y) - u z) q μT)
      (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun y : Vec3 ↦ -toTorus3 y := continuous_toTorus3.neg
    have h0 : -toTorus3 (0 : Vec3) = 0 := by simp
    refine (htend_tor.comp (h0 ▸ hcont.continuousAt.tendsto)).congr fun y ↦ ?_
    simp [sub_eq_add_neg]
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hev : ∀ᶠ y : Vec3 in 𝓝 0, eLpNorm (fun z ↦ u (z - toTorus3 y) - u z) q μT ≤ δ :=
    htend_vec (Iic_mem_nhds hδ)
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.1 hev
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.2
    ⟨min 1 r, lt_min zero_lt_one hr0, fun {ε} hε_ball hε0 ↦ ?_⟩
  have hε0' : 0 < ε := Set.mem_Ioi.1 hε0
  have hε_lt : ε < min 1 r := by
    simpa [Real.dist_eq, abs_of_pos hε0'] using Metric.mem_ball.1 hε_ball
  have hεr : ε < r := hε_lt.trans_le (min_le_right _ _)
  have hu1 : MemLp u 1 μT := hu.mono_exponent hq1
  have hpt (z : Torus3) : ‖periodicMollify ρ ε u z - u z‖ₑ ≤
      ∫⁻ y : Vec3, ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) *
        ‖u (z - toTorus3 y) - u z‖ₑ := by
    have hsub : periodicMollify ρ ε u z - u z =
        ∫ y : Vec3, MeasureTheory.rescaledMollifier ρ ε y • (u (z - toTorus3 y) - u z) := by
      have hint1 := integrable_rescaledMollifier_smul_sub hρ hε0' hu1 z
      have hint2 : Integrable (fun y : Vec3 ↦ MeasureTheory.rescaledMollifier ρ ε y • u z)
          volume :=
        (MeasureTheory.integrable_rescaledMollifier hε0' hρ.integrable).smul_const (u z)
      have hconst : (∫ y : Vec3, MeasureTheory.rescaledMollifier ρ ε y • u z) = u z := by
        rw [integral_smul_const (MeasureTheory.rescaledMollifier ρ ε) (u z),
          MeasureTheory.integral_rescaledMollifier hε0', hρ.integral_eq_one, one_smul]
      conv_lhs => rw [periodicMollify_apply, ← hconst]
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ (smul_sub _ _ _).symm)
    rw [hsub]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ ?_)
    rw [eNorm_smul, Real.eNorm_of_nonneg
      (MeasureTheory.rescaledMollifier_nonneg hε0'.le hρ.nonneg y)]
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
  have hqr0 : 0 < q.toReal := zero_lt_one.trans_le hqr
  have haesm_diff : AEStronglyMeasurable (fun z ↦ periodicMollify ρ ε u z - u z) μT :=
    (isSmoothTorus_periodicMollify hρ hε0' hu1).continuous.aestronglyMeasurable.sub
      hu.aestronglyMeasurable
  have hρ_meas : Measurable fun y : Vec3 ↦
      ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) :=
    (ENNReal.continuous_ofReal.comp
      (MeasureTheory.contDiff_rescaledMollifier ε hρ.contDiff).continuous).measurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top haesm_diff]
  have hmeas_prod : AEMeasurable (Function.uncurry fun (z : Torus3) (y : Vec3) ↦
      ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) * ‖u (z - toTorus3 y) - u z‖ₑ)
      (μT.prod volume) := by
    have hu_sub_meas : AEStronglyMeasurable
        (Function.uncurry fun (z : Torus3) (y : Vec3) ↦ u (z - toTorus3 y)) (μT.prod volume) :=
      hu.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_sub_toTorus3
    exact (hρ_meas.aemeasurable.comp_snd).mul
      (hu_sub_meas.sub hu.aestronglyMeasurable.comp_fst).eNorm
  calc (∫⁻ z, ‖periodicMollify ρ ε u z - u z‖ₑ ^ q.toReal ∂μT) ^ (1 / q.toReal)
      ≤ (∫⁻ z, (∫⁻ y : Vec3, ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) *
            ‖u (z - toTorus3 y) - u z‖ₑ) ^ q.toReal ∂μT) ^ (1 / q.toReal) := by
          gcongr with z
          exact hpt z
    _ ≤ ∫⁻ y : Vec3, (∫⁻ z, (ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) *
            ‖u (z - toTorus3 y) - u z‖ₑ) ^ q.toReal ∂μT) ^ (1 / q.toReal) :=
          TauCeti.lintegral_Lp_lintegral_le hmeas_prod hqr
    _ = ∫⁻ y : Vec3, ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) *
            eLpNorm (fun z ↦ u (z - toTorus3 y) - u z) q μT := by
          refine lintegral_congr fun y ↦ ?_
          have hne : ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) ^ q.toReal ≠ ∞ :=
            ENNReal.rpow_ne_top_of_nonneg hqr0.le ENNReal.ofReal_ne_top
          have hmul : ∫⁻ z, (ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) *
                ‖u (z - toTorus3 y) - u z‖ₑ) ^ q.toReal ∂μT =
              ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) ^ q.toReal *
                ∫⁻ z, ‖u (z - toTorus3 y) - u z‖ₑ ^ q.toReal ∂μT := by
            rw [← lintegral_const_mul' _ _ hne]
            exact lintegral_congr fun z ↦ ENNReal.mul_rpow_of_nonneg _ _ hqr0.le
          rw [hmul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hqr0.ne', ENNReal.rpow_one]
          congr 1
          have hmeas_y : AEStronglyMeasurable (fun z ↦ u (z - toTorus3 y) - u z) μT :=
            (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
              (measurePreserving_sub_right μT
                (toTorus3 y)).quasiMeasurePreserving).sub
                hu.aestronglyMeasurable
          exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmeas_y).symm
    _ ≤ ∫⁻ y : Vec3, ENNReal.ofReal (MeasureTheory.rescaledMollifier ρ ε y) * δ := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : ‖y‖ < r
          · exact mul_le_mul_of_nonneg_left
              (hr (by simpa [Metric.mem_ball, dist_zero_right] using hy)) bot_le
          · push Not at hy
            have hle : ε ≤ ‖y‖ := hεr.le.trans hy
            rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hε0'
              (fun _ ↦ hρ.eq_zero_of_one_le_norm) hle, ENNReal.ofReal_zero, zero_mul, zero_mul]
    _ = δ := by
          rw [lintegral_mul_const δ hρ_meas,
            ← ofReal_integral_eq_lintegral_ofReal
              (MeasureTheory.integrable_rescaledMollifier hε0' hρ.integrable)
              (Eventually.of_forall (MeasureTheory.rescaledMollifier_nonneg hε0'.le hρ.nonneg)),
            MeasureTheory.integral_rescaledMollifier hε0', hρ.integral_eq_one, ENNReal.ofReal_one,
            one_mul]

/-- Any two weak spatial gradients of `u` agree $\mu_T$-almost everywhere on $\mathbb{T}^3$. -/
theorem hasTorusWeakGrad_ae_eq {u : Torus3 → Vec3} {G₁ G₂ : Torus3 → Mat3}
    (h₁ : HasTorusWeakGrad u G₁) (h₂ : HasTorusWeakGrad u G₂) :
    G₁ =ᵐ[μT] G₂ := by
  have hcomp (i j : Fin 3) : (fun z ↦ G₁ z (i, j) - G₂ z (i, j)) =ᵐ[μT] 0 := by
    let g : Torus3 → ℝ := fun z ↦ G₁ z (i, j) - G₂ z (i, j)
    have hg1 : Integrable (fun z ↦ G₁ z (i, j)) μT :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, j)).comp_memLp' h₁.memLp_right).integrable le_rfl
    have hg2 : Integrable (fun z ↦ G₂ z (i, j)) μT :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, j)).comp_memLp' h₂.memLp_right).integrable le_rfl
    have hg_mem : MemLp g 1 μT :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, j)).comp_memLp' h₁.memLp_right).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (i, j)).comp_memLp' h₂.memLp_right)
    have hmoll (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (z : Torus3) :
        periodicMollify canonicalMollifier ε g z = 0 := by
      let ψ : Torus3 → ℝ := fun w ↦ periodizedKernel canonicalMollifier ε (z - w)
      have hψ : IsSmoothTorus ψ := by
        rw [isSmoothTorus_iff]
        have hfun : periodicLift ψ =
            fun x ↦ periodicLift (periodizedKernel canonicalMollifier ε)
              (principalLift z - x) := by
          ext x; simp only [ψ, periodicLift_apply, map_sub, toTorus3_principalLift]
        rw [hfun]
        exact (isSmoothTorus_iff.1
          (isSmoothTorus_periodizedKernel isRadialMollifier_canonicalMollifier hε0 hε1)).comp
          (contDiff_const.sub contDiff_id)
      obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
        hψ.continuous.continuousOn
      have hint_mul {a : Torus3 → ℝ} (ha : Integrable a μT) :
          Integrable (fun w ↦ a w * ψ w) μT := by
        refine (ha.norm.const_mul M).mono'
          (ha.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun w ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hM w (Set.mem_univ _)) (abs_nonneg _)
      have heq_int : ∫ w, G₁ w (i, j) * ψ w ∂μT = ∫ w, G₂ w (i, j) * ψ w ∂μT := by
        have hibp1 := h₁.ibp ψ i j hψ
        have hibp2 := h₂.ibp ψ i j hψ
        linarith
      rw [periodicMollify_eq_torusIntegral_sub isRadialMollifier_canonicalMollifier hε0 hε1 g z]
      have hsub_fn : (fun w ↦ periodizedKernel canonicalMollifier ε (z - w) • g w) =
          fun w ↦ G₁ w (i, j) * ψ w - G₂ w (i, j) * ψ w := by
        ext w; simp only [ψ, g, smul_eq_mul]; ring
      rw [hsub_fn, integral_sub (hint_mul hg1) (hint_mul hg2), heq_int, sub_self]
    have htend := tendsto_eLpNorm_periodicMollify_sub isRadialMollifier_canonicalMollifier
      le_rfl ENNReal.one_ne_top hg_mem
    have hev : (fun ε ↦ eLpNorm (fun z ↦ periodicMollify canonicalMollifier ε g z - g z) 1 μT)
        =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ eLpNorm g 1 μT := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
      have hfn : (fun z ↦ periodicMollify canonicalMollifier ε g z - g z) = -g := by
        ext z; rw [hmoll ε hε.1 hε.2 z, zero_sub]; rfl
      rw [hfn, eLpNorm_neg]
    have h0 : eLpNorm g 1 μT = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) htend
    exact (eLpNorm_eq_zero_iff one_ne_zero).1 h0
  have hall : ∀ᵐ z ∂μT, ∀ p : Fin 3 × Fin 3, G₁ z p - G₂ z p = 0 :=
    ae_all_iff.2 fun p ↦ hcomp p.1 p.2
  filter_upwards [hall] with z hz
  ext p
  exact sub_eq_zero.1 (hz p)

/-- If `HasTorusWeakGrad u G`, then the canonical selector `torusWeakGrad u` agrees
$\mu_T$-almost everywhere with `G`. -/
theorem torusWeakGrad_ae_eq {u : Torus3 → Vec3} {G : Torus3 → Mat3}
    (hG : HasTorusWeakGrad u G) :
    torusWeakGrad u =ᵐ[μT] G :=
  hasTorusWeakGrad_ae_eq (hasTorusWeakGrad_torusWeakGrad hG) hG

end Papers.arxiv_2307_04410

end
