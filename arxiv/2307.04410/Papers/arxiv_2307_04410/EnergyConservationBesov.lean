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

public import Papers.arxiv_2307_04410.EnergyIdentity
public import Papers.arxiv_2307_04410.MollifierEstimates
public import Papers.arxiv_2307_04410.WeaklyContinuousEuler

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Besov-Space Energy Conservation for Weak 3D Euler Solutions

Establishes commutator estimates on single time slices and space-time cylinders for weak solutions
in $L^{1/\alpha}(0, T; B^\beta_{\frac{2}{1-\alpha}, \infty}(\mathbb{T}^3))$ with
$\frac{1}{3} < \alpha < \beta < 1$, proves Theorem 1 (`thm:1`, `euler_energy_conservation_besov`)
both almost everywhere and everywhere on $[0, T]$ via the weakly continuous representative, and
provides a non-vacuity witness on `shearVec3`.

## Source correspondence

* Section 1 & Section 3 (`main.tex`, lines 161–171, 489–623):
  * Commutator slice and space-time estimates: `exists_const_commutator_slice_le`,
    `exists_const_spaceTime_commutator_le`, `exists_const_abs_spaceTime_commutator_le`.
  * Theorem 1: `euler_energy_conservation_besov`.
  * Non-vacuity witness: `euler_energy_conservation_besov_shearVec3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Spatial Commutator Slice Estimate -/

private lemma lintegral_enorm_sq_mul_le {α : ℝ} (hα13 : 1 / 3 < α) (hα1 : α < 1)
    {a : Torus3 → Vec3} (ha : AEStronglyMeasurable a μT) {G : Torus3 → Mat3}
    (hG : AEStronglyMeasurable G μT) :
    ∫⁻ z, ‖a z‖ₑ ^ 2 * ‖G z‖ₑ ∂μT ≤
      eLpNorm a 2 μT ^ (2 - (1 - α) / α) *
        eLpNorm a (ENNReal.ofReal (2 / (1 - α))) μT ^ ((1 - α) / α) *
        eLpNorm G (ENNReal.ofReal (2 / (1 - α))) μT := by
  let q_r : ℝ := 2 / (1 - α)
  let r₁ : ℝ := 2 / (1 + α)
  let q : ℝ≥0∞ := ENNReal.ofReal q_r
  let p₀ : ℝ≥0∞ := ENNReal.ofReal (4 / (1 + α))
  let η : ℝ := (1 - α) / α
  let θ : ℝ := η / 2
  have hα0 : 0 < α := by linarith
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have h1pα : 0 < 1 + α := by linarith
  have hrq : r₁.HolderConjugate q_r := Real.holderConjugate_iff.2
    ⟨by dsimp only [r₁]; rw [one_lt_div h1pα]; linarith,
     by dsimp only [r₁, q_r]; field_simp; ring⟩
  have hp₀_pos : 0 < 4 / (1 + α) := div_pos (by norm_num) h1pα
  have hp₀_toReal : p₀.toReal = 4 / (1 + α) := ENNReal.toReal_ofReal hp₀_pos.le
  have hq_pos : 0 < q_r := div_pos (by norm_num) h1α
  have hfirst : (∫⁻ z, (‖a z‖ₑ ^ (2 : ℝ)) ^ r₁ ∂μT) ^ (1 / r₁) = eLpNorm a p₀ μT ^ (2 : ℝ) := by
    simp_rw [show ∀ z : Torus3, (‖a z‖ₑ ^ (2 : ℝ)) ^ r₁ = ‖a z‖ₑ ^ p₀.toReal from fun z ↦ by
      rw [← ENNReal.rpow_mul, hp₀_toReal]; congr 1; dsimp only [r₁]; ring]
    rw [show (1 : ℝ) / r₁ = (1 / p₀.toReal) * 2 by
        rw [hp₀_toReal]; dsimp only [r₁]; field_simp; ring, ENNReal.rpow_mul,
      ← eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp₀_pos).ne'
        ENNReal.ofReal_ne_top ha]
  have hsecond : (∫⁻ z, ‖G z‖ₑ ^ q_r ∂μT) ^ (1 / q_r) = eLpNorm G q μT := by
    rw [← ENNReal.toReal_ofReal hq_pos.le, ← eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top hG]
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
    dsimp only [θ, η]; rw [div_le_one (by norm_num), div_le_iff₀ hα0]; linarith⟩
  have hp_interp : p₀⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * q⁻¹ := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos hp₀_pos, ← ENNReal.ofReal_inv_of_pos zero_lt_two,
      ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_mul (sub_nonneg.2 hθ.2),
      ← ENNReal.ofReal_mul hθ.1, ← ENNReal.ofReal_add
        (mul_nonneg (sub_nonneg.2 hθ.2) (by positivity)) (mul_nonneg hθ.1 (by positivity))]
    congr 1; dsimp only [θ, η, q_r]; field_simp; ring
  have hinterp : eLpNorm a p₀ μT ^ (2 : ℝ) ≤ eLpNorm a 2 μT ^ (2 - η) * eLpNorm a q μT ^ η := by
    calc eLpNorm a p₀ μT ^ (2 : ℝ)
        ≤ (eLpNorm a 2 μT ^ (1 - θ) * eLpNorm a q μT ^ θ) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ hp_interp) zero_le_two
      _ = eLpNorm a 2 μT ^ (2 - η) * eLpNorm a q μT ^ η := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2 <;> [ring; (dsimp only [θ]; ring)]
  calc ∫⁻ z, ‖a z‖ₑ ^ 2 * ‖G z‖ₑ ∂μT
      = ∫⁻ z, ((fun w ↦ ‖a w‖ₑ ^ (2 : ℝ)) * fun w ↦ ‖G w‖ₑ) z ∂μT :=
        lintegral_congr fun _ ↦ by simp
    _ ≤ (∫⁻ z, (‖a z‖ₑ ^ (2 : ℝ)) ^ r₁ ∂μT) ^ (1 / r₁) * (∫⁻ z, ‖G z‖ₑ ^ q_r ∂μT) ^ (1 / q_r) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μT hrq (ha.eNorm.pow_const (2 : ℝ)) hG.eNorm
    _ = eLpNorm a p₀ μT ^ (2 : ℝ) * eLpNorm G q μT := by rw [hfirst, hsecond]
    _ ≤ eLpNorm a 2 μT ^ (2 - η) * eLpNorm a q μT ^ η * eLpNorm G q μT :=
        mul_le_mul_of_nonneg_right hinterp bot_le

private lemma eLpNorm_two_sq_eq_integral {u : Torus3 → Vec3} (hu : MemLp u 2 μT) :
    (eLpNorm u 2 μT).toReal ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂μT := by
  have heq : ∫⁻ z, ‖u z‖ₑ ^ (2 : ℝ) ∂μT = ENNReal.ofReal (∫ z, ‖u z‖ ^ 2 ∂μT) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hu.integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  have hpow : eLpNorm u 2 μT ^ (2 : ℝ) = ENNReal.ofReal (∫ z, ‖u z‖ ^ 2 ∂μT) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hu.aestronglyMeasurable,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← ENNReal.rpow_mul,
      one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, heq]
  have hto := congrArg ENNReal.toReal hpow
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hto
  simpa only [Real.rpow_two] using hto

private lemma eLpNorm_sub_two_le {u a b : Torus3 → Vec3} (hu : MemDivFreeH u) {C2 : ℝ}
    (hu2 : ∫ z, ‖u z‖ ^ 2 ∂μT ≤ C2) (ha : eLpNorm a 2 μT ≤ eLpNorm u 2 μT)
    (hb : eLpNorm b 2 μT ≤ eLpNorm u 2 μT) :
    eLpNorm (fun z ↦ a z - b z) 2 μT ≤ ENNReal.ofReal (2 * Real.sqrt (max C2 0)) := by
  have hu_le : eLpNorm u 2 μT ≤ ENNReal.ofReal (Real.sqrt (max C2 0)) := by
    rw [← ENNReal.ofReal_toReal hu.memLp.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le
      (by rw [eLpNorm_two_sq_eq_integral hu.memLp]; exact hu2.trans (le_max_left _ _)))
  calc eLpNorm (fun z ↦ a z - b z) 2 μT
      ≤ eLpNorm a 2 μT + eLpNorm b 2 μT := eLpNorm_sub_le one_le_two
    _ ≤ 2 * eLpNorm u 2 μT := by rw [two_mul]; exact add_le_add ha hb
    _ ≤ 2 * ENNReal.ofReal (Real.sqrt (max C2 0)) := mul_le_mul_of_nonneg_left hu_le bot_le
    _ = ENNReal.ofReal (2 * Real.sqrt (max C2 0)) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]

private lemma lintegral_enorm_sq_mul_grad_le {α β C2 Cg ε S : ℝ} (hα13 : 1 / 3 < α)
    (hα1 : α < 1) (hε0 : 0 < ε) (hS0 : 0 ≤ S) {a : Torus3 → Vec3} {G : Torus3 → Mat3}
    (ha_meas : AEStronglyMeasurable a μT) (hG_meas : AEStronglyMeasurable G μT)
    (ha2 : eLpNorm a 2 μT ≤ ENNReal.ofReal (2 * Real.sqrt (max C2 0)))
    (haq : eLpNorm a (ENNReal.ofReal (2 / (1 - α))) μT ≤ ENNReal.ofReal (S * ε ^ β))
    (hG_bd : eLpNorm G (ENNReal.ofReal (2 / (1 - α))) μT ≤ ENNReal.ofReal (Cg * S * ε ^ (β - 1))) :
    ∫⁻ z, ‖a z‖ₑ ^ 2 * ‖G z‖ₑ ∂μT ≤
      ENNReal.ofReal (Cg * (2 * Real.sqrt (max C2 0) + 1) ^ (2 - (1 - α) / α) *
        ε ^ ((β - α) / α) * S ^ (1 / α)) := by
  let η : ℝ := (1 - α) / α
  let M : ℝ := 2 * Real.sqrt (max C2 0) + 1
  have hα0 : 0 < α := by linarith
  have hη_pos : 0 < η := div_pos (by linarith) hα0
  have h2η_pos : 0 < 2 - η := by dsimp only [η]; rw [sub_pos, div_lt_iff₀ hα0]; linarith
  have hM_nn : 0 ≤ 2 * Real.sqrt (max C2 0) := by positivity
  have h1 : ENNReal.ofReal (2 * Real.sqrt (max C2 0)) ^ (2 - η) ≤ ENNReal.ofReal (M ^ (2 - η)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hM_nn h2η_pos.le]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow hM_nn (by dsimp only [M]; linarith) h2η_pos.le)
  have h2 : ENNReal.ofReal (S * ε ^ β) ^ η = ENNReal.ofReal (S ^ η * ε ^ (β * η)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hS0 (Real.rpow_nonneg hε0.le _)) hη_pos.le,
      Real.mul_rpow hS0 (Real.rpow_nonneg hε0.le _), ← Real.rpow_mul hε0.le]
  have hS_pow : S ^ η * S = S ^ (1 / α) := by
    rcases eq_or_lt_of_le hS0 with rfl | hS_pos
    · rw [mul_zero, Real.zero_rpow (by positivity)]
    · rw [← Real.rpow_add_one hS_pos.ne']; congr 1; dsimp only [η]; field_simp; ring
  have hε_pow : ε ^ (β * η) * ε ^ (β - 1) = ε ^ ((β - α) / α) := by
    rw [← Real.rpow_add hε0]; congr 1; dsimp only [η]; field_simp; ring
  calc ∫⁻ z, ‖a z‖ₑ ^ 2 * ‖G z‖ₑ ∂μT
      ≤ eLpNorm a 2 μT ^ (2 - η) * eLpNorm a (ENNReal.ofReal (2 / (1 - α))) μT ^ η *
          eLpNorm G (ENNReal.ofReal (2 / (1 - α))) μT :=
        lintegral_enorm_sq_mul_le hα13 hα1 ha_meas hG_meas
    _ ≤ ENNReal.ofReal (M ^ (2 - η)) * ENNReal.ofReal (S ^ η * ε ^ (β * η)) *
          ENNReal.ofReal (Cg * S * ε ^ (β - 1)) := by
        rw [← h2]
        exact mul_le_mul (mul_le_mul ((ENNReal.rpow_le_rpow ha2 h2η_pos.le).trans h1)
          (ENNReal.rpow_le_rpow haq hη_pos.le) bot_le bot_le) hG_bd bot_le bot_le
    _ = ENNReal.ofReal (M ^ (2 - η) * (S ^ η * ε ^ (β * η)) * (Cg * S * ε ^ (β - 1))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (Cg * M ^ (2 - η) * ε ^ ((β - α) / α) * S ^ (1 / α)) := by
        congr 1
        linear_combination M ^ (2 - η) * Cg * (S ^ η * S * hε_pow + ε ^ ((β - α) / α) * hS_pow)

private lemma slice_commutator_terms_le {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {α β : ℝ} (hα13 : 1 / 3 < α) (hαβ : α < β) (hβ1 : β < 1) (C2 : ℝ) :
    ∃ K > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {u : Torus3 → Vec3},
      MemDivFreeH u → (∫ z, ‖u z‖ ^ 2 ∂μT ≤ C2) →
      MemTorusBesov (ENNReal.ofReal (2 / (1 - α))) β u →
        |∫ z, ⟪outerVec3 (u z - periodicMollify ρ ε u z)
            (u z - periodicMollify ρ ε u z),
          torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ ∂μT| ≤
          K * ε ^ ((β - α) / α) *
            besovSeminorm (ENNReal.ofReal (2 / (1 - α))) β u ^ (1 / α) ∧
        |∫ z, ⟪cetRemainder ρ ε u z,
            torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ ∂μT| ≤
          K * ε ^ ((β - α) / α) *
            besovSeminorm (ENNReal.ofReal (2 / (1 - α))) β u ^ (1 / α) := by
  obtain ⟨Cg, hCg0, hCg⟩ := exists_const_torusSpatialGrad_periodicMollify_le_of_besov hρ
  let q : ℝ≥0∞ := ENNReal.ofReal (2 / (1 - α))
  let K : ℝ := Cg * (2 * Real.sqrt (max C2 0) + 1) ^ (2 - (1 - α) / α)
  have hα1 : α < 1 := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hq1 : 1 ≤ q := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by linarith)]; linarith)
  refine ⟨K, mul_pos hCg0 (Real.rpow_pos_of_pos (by positivity) _),
    fun {ε} hε0 hε1 {u} hu hu2 huB ↦ ?_⟩
  let uε := periodicMollify ρ ε u
  let gradU := torusSpatialGrad uε
  let S := besovSeminorm q β u
  have hS0 : 0 ≤ S := besovSeminorm_nonneg q β u
  have hu_meas : AEStronglyMeasurable u μT := hu.memLp.aestronglyMeasurable
  have huε_sm : IsSmoothTorus uε :=
    (isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1 hu)).1
  have hgrad_meas : AEStronglyMeasurable gradU μT :=
    huε_sm.spatialGrad.continuous.aestronglyMeasurable
  have hgrad_bd : eLpNorm gradU q μT ≤ ENNReal.ofReal (Cg * S * ε ^ (β - 1)) := hCg hε0 hq1 hβ0 huB
  have hR_nn : 0 ≤ K * ε ^ ((β - α) / α) * S ^ (1 / α) := by positivity
  have h_I1 : |∫ z, ⟪outerVec3 (u z - uε z) (u z - uε z), gradU z⟫_ℝ ∂μT| ≤
      K * ε ^ ((β - α) / α) * S ^ (1 / α) := by
    have hen : ‖∫ z, ⟪outerVec3 (u z - uε z) (u z - uε z), gradU z⟫_ℝ ∂μT‖ₑ ≤
        ENNReal.ofReal (K * ε ^ ((β - α) / α) * S ^ (1 / α)) :=
      (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun z ↦ by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (by rw [Real.norm_eq_abs, sq]; exact abs_inner_outerVec3_le _ _ _)).trans
        (lintegral_enorm_sq_mul_grad_le hα13 hα1 hε0 hS0
          (hu_meas.sub huε_sm.continuous.aestronglyMeasurable) hgrad_meas
          (eLpNorm_sub_two_le hu hu2 le_rfl
            (eLpNorm_periodicMollify_le_self hρ hε0 hε1 one_le_two hu_meas))
          (eLpNorm_sub_periodicMollify_le_of_besov hρ hε0 hq1 hβ0 huB) hgrad_bd))
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hR_nn, Real.norm_eq_abs] at hen
  have h_I2 : |∫ z, ⟪cetRemainder ρ ε u z, gradU z⟫_ℝ ∂μT| ≤
      K * ε ^ ((β - α) / α) * S ^ (1 / α) := by
    have hK_sm := isSmoothTorus_periodizedKernel hρ hε0 hε1
    have hK_meas : Measurable fun w : Torus3 ↦ ENNReal.ofReal (periodizedKernel ρ ε w) :=
      (ENNReal.continuous_ofReal.comp hK_sm.continuous).measurable
    have hprod_meas : AEMeasurable (Function.uncurry fun z w : Torus3 ↦
        ENNReal.ofReal (periodizedKernel ρ ε w) * (‖u (z - w) - u z‖ₑ ^ 2 * ‖gradU z‖ₑ))
        (μT.prod μT) :=
      hK_meas.aemeasurable.comp_snd.mul (((((hu_meas.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub μT μT)).sub hu_meas.comp_fst).eNorm).pow_const 2).mul
        hgrad_meas.comp_fst.eNorm)
    have hcet_pt (z : Torus3) : ‖cetRemainder ρ ε u z‖ₑ ≤
        ∫⁻ w : Torus3, ENNReal.ofReal (periodizedKernel ρ ε w) * ‖u (z - w) - u z‖ₑ ^ 2 ∂μT := by
      rw [cetRemainder_eq_torusIntegral hρ hε0 hε1 u z]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w ↦ ?_)
      rw [eNorm_smul, Real.eNorm_of_nonneg (periodizedKernel_nonneg hρ hε0.le w),
        ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_outerVec3, sq]
    have hslice_w (w : Torus3) : ENNReal.ofReal (periodizedKernel ρ ε w) *
          ∫⁻ z : Torus3, ‖u (z - w) - u z‖ₑ ^ 2 * ‖gradU z‖ₑ ∂μT ≤
        ENNReal.ofReal (periodizedKernel ρ ε w) *
          ENNReal.ofReal (K * ε ^ ((β - α) / α) * S ^ (1 / α)) := by
      by_cases hw : ε ≤ ‖principalLift w‖
      · rw [periodizedKernel_apply, MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hε0
          (fun _ ↦ hρ.eq_zero_of_one_le_norm) hw, ENNReal.ofReal_zero, zero_mul, zero_mul]
      · push Not at hw
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        have hawq : eLpNorm (fun z ↦ u (z - w) - u z) q μT ≤ ENNReal.ofReal (S * ε ^ β) := by
          rw [show (fun z ↦ u (z - w) - u z) = fun z ↦ u (z + toTorus3 (-principalLift w)) - u z
            from funext fun z ↦ by simp only [map_neg, toTorus3_principalLift, sub_eq_add_neg]]
          refine (eLpNorm_translate_sub_le_of_memTorusBesov huB (-principalLift w)).trans
            (ENNReal.ofReal_le_ofReal ?_)
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hw.le hβ0) hS0
        exact lintegral_enorm_sq_mul_grad_le hα13 hα1 hε0 hS0
          ((hu_meas.comp_quasiMeasurePreserving
            (measurePreserving_sub_right μT w).quasiMeasurePreserving).sub hu_meas) hgrad_meas
          (eLpNorm_sub_two_le hu hu2
            (eLpNorm_comp_measurePreserving hu_meas (measurePreserving_sub_right μT w)).le le_rfl)
          hawq hgrad_bd
    have hen : ‖∫ z, ⟪cetRemainder ρ ε u z, gradU z⟫_ℝ ∂μT‖ₑ ≤
        ENNReal.ofReal (K * ε ^ ((β - α) / α) * S ^ (1 / α)) := by
      calc ‖∫ z, ⟪cetRemainder ρ ε u z, gradU z⟫_ℝ ∂μT‖ₑ
          ≤ ∫⁻ z, ‖⟪cetRemainder ρ ε u z, gradU z⟫_ℝ‖ₑ ∂μT := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ z, ‖cetRemainder ρ ε u z‖ₑ * ‖gradU z‖ₑ ∂μT := lintegral_mono fun z ↦ by
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal
              (by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
        _ ≤ ∫⁻ z, (∫⁻ w, ENNReal.ofReal (periodizedKernel ρ ε w) *
              ‖u (z - w) - u z‖ₑ ^ 2 ∂μT) * ‖gradU z‖ₑ ∂μT :=
            lintegral_mono fun z ↦ mul_le_mul_of_nonneg_right (hcet_pt z) bot_le
        _ = ∫⁻ w, ENNReal.ofReal (periodizedKernel ρ ε w) *
              ∫⁻ z, ‖u (z - w) - u z‖ₑ ^ 2 * ‖gradU z‖ₑ ∂μT ∂μT := by
            rw [show (∫⁻ z, (∫⁻ w, ENNReal.ofReal (periodizedKernel ρ ε w) *
                  ‖u (z - w) - u z‖ₑ ^ 2 ∂μT) * ‖gradU z‖ₑ ∂μT) =
                ∫⁻ z, ∫⁻ w, ENNReal.ofReal (periodizedKernel ρ ε w) *
                  (‖u (z - w) - u z‖ₑ ^ 2 * ‖gradU z‖ₑ) ∂μT ∂μT from lintegral_congr fun _ ↦ by
                rw [← lintegral_mul_const' _ _ eNorm_ne_top]
                exact lintegral_congr fun _ ↦ mul_assoc _ _ _,
              lintegral_lintegral_swap hprod_meas]
            exact lintegral_congr fun _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ∫⁻ w, ENNReal.ofReal (periodizedKernel ρ ε w) *
              ENNReal.ofReal (K * ε ^ ((β - α) / α) * S ^ (1 / α)) ∂μT := lintegral_mono hslice_w
        _ = ENNReal.ofReal (K * ε ^ ((β - α) / α) * S ^ (1 / α)) := by
            rw [lintegral_mul_const _ hK_meas, ← ofReal_integral_eq_lintegral_ofReal
                ((hK_sm.memLp 1).integrable le_rfl)
                (Eventually.of_forall (periodizedKernel_nonneg hρ hε0.le)),
              integral_periodizedKernel hρ hε0 hε1, ENNReal.ofReal_one, one_mul]
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hR_nn, Real.norm_eq_abs] at hen
  exact ⟨h_I1, h_I2⟩

/-- Pointwise-in-time spatial commutator bound on a single slice `u ∈ H ∩ B^β_{q,∞}(𝕋³)` with
`q = 2 / (1 - α)` and `1/3 < α < β < 1`. The constant `C > 0` depends only on `ρ, α, β, C2`. -/
theorem exists_const_commutator_slice_le {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {α β : ℝ} (hα13 : 1 / 3 < α) (hαβ : α < β) (hβ1 : β < 1) (C2 : ℝ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {u : Torus3 → Vec3},
      MemDivFreeH u → (∫ z, ‖u z‖ ^ 2 ∂μT ≤ C2) →
      MemTorusBesov (ENNReal.ofReal (2 / (1 - α))) β u →
        |∫ z, ⟪cetRemainder ρ ε u z,
            torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ ∂μT -
          ∫ z, ⟪outerVec3 (u z - periodicMollify ρ ε u z)
              (u z - periodicMollify ρ ε u z),
            torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ ∂μT| ≤
          C * ε ^ ((β - α) / α) *
            besovSeminorm (ENNReal.ofReal (2 / (1 - α))) β u ^ (1 / α) := by
  obtain ⟨K, hK0, hK⟩ := slice_commutator_terms_le hρ hα13 hαβ hβ1 C2
  refine ⟨2 * K, by positivity, fun {ε} hε0 hε1 {u} hu hu2 huB ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hK hε0 hε1 hu hu2 huB
  linarith [(abs_sub _ _).trans (add_le_add h2 h1)]

/-! ### 2. Uniform Space-Time Commutator Estimate -/

private lemma integrableOn_besovSeminorm_rpow {T α β : ℝ} (hα0 : 0 < α) {q : ℝ≥0∞}
    (hq1 : 1 ≤ q) (hq_top : q ≠ ∞) {v : ℝ → Torus3 → Vec3}
    (hv : MemSpaceTimeBesov T (ENNReal.ofReal (1 / α)) q β v) :
    IntegrableOn (fun s ↦ besovSeminorm q β (v s) ^ (1 / α)) (Set.Ioo 0 T) volume ∧
      ∫ s in Set.Ioo 0 T, besovSeminorm q β (v s) ^ (1 / α) ≤
        spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) q β v ^ (1 / α) := by
  let p : ℝ≥0∞ := ENNReal.ofReal (1 / α)
  let μS : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hp_pos : 0 < 1 / α := by positivity
  have hp_toReal : p.toReal = 1 / α := ENNReal.toReal_ofReal hp_pos.le
  obtain ⟨hv_meas, -, hv_lp⟩ := memSpaceTimeBesov_iff.1 hv
  have hsem_meas : AEStronglyMeasurable (fun s ↦ besovSeminorm q β (v s)) μS :=
    aestronglyMeasurable_besovSeminorm hq1 hq_top β hv_meas
  have heLp_le : eLpNorm (fun s ↦ besovSeminorm q β (v s)) p μS ≤
      eLpNorm (fun s ↦ torusBesovNorm q β (v s)) p μS :=
    eLpNorm_mono_eNorm hsem_meas fun _ ↦ by
      rw [Real.eNorm_of_nonneg (besovSeminorm_nonneg _ _ _),
        Real.eNorm_of_nonneg (torusBesovNorm_nonneg _ _ _), torusBesovNorm_def]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  have hpow_lint : ∫⁻ s, ‖besovSeminorm q β (v s) ^ (1 / α)‖ₑ ∂μS =
      eLpNorm (fun s ↦ besovSeminorm q β (v s)) p μS ^ (1 / α) := by
    simp_rw [show ∀ s, ‖besovSeminorm q β (v s) ^ (1 / α)‖ₑ = ‖besovSeminorm q β (v s)‖ₑ ^ p.toReal
      from fun _ ↦ by
        rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (besovSeminorm_nonneg _ _ _) _),
          Real.eNorm_of_nonneg (besovSeminorm_nonneg _ _ _), hp_toReal,
          ENNReal.ofReal_rpow_of_nonneg (besovSeminorm_nonneg _ _ _) hp_pos.le]]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp_pos).ne'
        ENNReal.ofReal_ne_top hsem_meas, hp_toReal, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hfin : ∫⁻ s, ‖besovSeminorm q β (v s) ^ (1 / α)‖ₑ ∂μS < ∞ :=
    hpow_lint ▸ ENNReal.rpow_lt_top_of_nonneg hp_pos.le
      (lt_of_le_of_lt heLp_le hv_lp.eLpNorm_lt_top).ne
  have hint : IntegrableOn (fun s ↦ besovSeminorm q β (v s) ^ (1 / α)) (Set.Ioo 0 T) volume :=
    ⟨(Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable hsem_meas, hfin⟩
  have hbd_enn : ENNReal.ofReal (∫ s in Set.Ioo 0 T, besovSeminorm q β (v s) ^ (1 / α)) ≤
      ENNReal.ofReal (spaceTimeBesovNorm T p q β v ^ (1 / α)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (besovSeminorm_nonneg _ _ _) _),
      show ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (besovSeminorm q β (v s) ^ (1 / α)) =
          ∫⁻ s, ‖besovSeminorm q β (v s) ^ (1 / α)‖ₑ ∂μS from lintegral_congr fun _ ↦ by
        rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (besovSeminorm_nonneg _ _ _) _)],
      hpow_lint, spaceTimeBesovNorm_def,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
      ENNReal.ofReal_toReal hv_lp.eLpNorm_lt_top.ne]
    exact ENNReal.rpow_le_rpow heLp_le hp_pos.le
  rw [ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
    (by rw [spaceTimeBesovNorm_def]; exact ENNReal.toReal_nonneg) _)] at hbd_enn
  exact ⟨hint, hbd_enn⟩

private lemma integrableOn_commutator_diff {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {v : ℝ → Torus3 → Vec3}
    (hv_meas : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT))
    {C2 : ℝ} (hv_bd : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      MemDivFreeH (v s) ∧ ∫ z, ‖v s z‖ ^ 2 ∂μT ≤ C2) :
    IntegrableOn (fun s ↦
      ∫ z, ⟪cetRemainder ρ ε (v s) z,
          torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
        ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
            (v s z - periodicMollify ρ ε (v s) z),
          torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)
      (Set.Ioo 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let B : ℝ → Torus3 → Mat3 := fun s z ↦ outerVec3 (v s z) (v s z)
  have hB_meas : AEStronglyMeasurable (Function.uncurry B)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) :=
    continuous_outerVec3.comp_aestronglyMeasurable (hv_meas.prodMk hv_meas)
  have hB_int : IntegrableOn (fun s ↦ ∫ z, ‖B s z‖ ∂μT) (Set.Ioo 0 T) volume := by
    refine (integrable_const (max C2 0)).mono' hB_meas.norm.integral_prod_right' ?_
    filter_upwards [hv_bd] with s ⟨_, hbd⟩
    have h_eq : ∫ z, ‖B s z‖ ∂μT = ∫ z, ‖v s z‖ ^ 2 ∂μT :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only [B]; rw [norm_outerVec3, sq])
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), h_eq]
    exact hbd.trans (le_max_left _ _)
  obtain ⟨W₀, hW₀_int, hW₀_eq⟩ := mollifiedFieldLp_spec hρ hε0 hε1 hv_meas ⟨C2, hv_bd⟩
  obtain ⟨D, hD_int, -, hD_moll⟩ := mollifiedMatDivProj_spec hT hρ hε0 hε1 hB_meas
    (hv_bd.mono fun s ⟨hs_df, _⟩ ↦ memLp_outerVec3_self hs_df.memLp) hB_int
  have hsub_int : IntegrableOn (fun s ↦ ⟪D s, W₀ s⟫_ℝ) (Set.Ioo 0 T) volume := by
    refine (hD_int.norm.const_mul (Real.sqrt (max C2 0))).mono'
      (hD_int.aestronglyMeasurable.inner hW₀_int.aestronglyMeasurable) ?_
    filter_upwards [hW₀_eq, hv_bd] with s ⟨hs_df, hw₀⟩ ⟨_, hbd⟩
    rw [Real.norm_eq_abs, mul_comm]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le ?_) (norm_nonneg _))
    rw [hw₀, norm_sq_mollifiedDivFreeH]
    have hm := (isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1 hs_df)).1.memLp 2
    have hle_r := ENNReal.toReal_mono hs_df.memLp.eLpNorm_lt_top.ne
      (eLpNorm_periodicMollify_le_self hρ hε0 hε1 one_le_two hs_df.memLp.aestronglyMeasurable)
    have hsq : ∫ z, ‖periodicMollify ρ ε (v s) z‖ ^ 2 ∂μT ≤ ∫ z, ‖v s z‖ ^ 2 ∂μT := by
      rw [← eLpNorm_two_sq_eq_integral hm, ← eLpNorm_two_sq_eq_integral hs_df.memLp]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle_r 2
    exact hsq.trans (hbd.trans (le_max_left _ _))
  refine hsub_int.congr ?_
  filter_upwards [hW₀_eq, hD_moll] with s ⟨hs_df, hw₀⟩ hdm
  rw [hw₀, hdm hs_df, integral_inner_periodicMollify_outerVec3_eq_commutator hρ hε0 hε1 hs_df]

/-- Uniform space-time commutator integral bound for any space-time field `v` satisfying
an a.e. energy bound `C2` and `MemSpaceTimeBesov T (1/α) (2/(1-α)) β v`. Reusable for both
weak Euler solutions (`thm:1`) and Leray–Hopf Navier–Stokes solutions (`thm:3`). -/
theorem exists_const_spaceTime_commutator_le {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {α β : ℝ} (hα13 : 1 / 3 < α) (hαβ : α < β) (hβ1 : β < 1)
    (C2 : ℝ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {v : ℝ → Torus3 → Vec3},
      (∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), MemDivFreeH (v s) ∧ ∫ z, ‖v s z‖ ^ 2 ∂μT ≤ C2) →
      MemSpaceTimeBesov T (ENNReal.ofReal (1 / α)) (ENNReal.ofReal (2 / (1 - α))) β v →
      ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
        (∫ s in Set.Ioo 0 t,
          |∫ z, ⟪cetRemainder ρ ε (v s) z,
              torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
            ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
                (v s z - periodicMollify ρ ε (v s) z),
              torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT|) ≤
          C * ε ^ ((β - α) / α) *
            spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
              (ENNReal.ofReal (2 / (1 - α))) β v ^ (1 / α) := by
  obtain ⟨C, hC0, hC⟩ := exists_const_commutator_slice_le hρ hα13 hαβ hβ1 C2
  refine ⟨C, hC0, fun {ε} hε0 hε1 {v} hv_bd hv_besov {t} ht ↦ ?_⟩
  let q : ℝ≥0∞ := ENNReal.ofReal (2 / (1 - α))
  have hq1 : 1 ≤ q := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by linarith)]; linarith)
  obtain ⟨hv_meas, hv_slice, -⟩ := memSpaceTimeBesov_iff.1 hv_besov
  obtain ⟨hsem_int, hsem_bd⟩ :=
    integrableOn_besovSeminorm_rpow (by linarith) hq1 ENNReal.ofReal_ne_top hv_besov
  have hcomm_int := integrableOn_commutator_diff hT hρ hε0 hε1 hv_meas hv_bd
  have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right ht.2
  calc (∫ s in Set.Ioo 0 t,
        |∫ z, ⟪cetRemainder ρ ε (v s) z,
            torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
          ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
              (v s z - periodicMollify ρ ε (v s) z),
            torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT|)
      ≤ ∫ s in Set.Ioo 0 t, C * ε ^ ((β - α) / α) * besovSeminorm q β (v s) ^ (1 / α) := by
        refine setIntegral_mono_ae_restrict (IntegrableOn.mono_set hcomm_int.norm hsub)
          (IntegrableOn.mono_set (hsem_int.const_mul (C * ε ^ ((β - α) / α))) hsub) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hv_bd.and hv_slice)]
          with s ⟨⟨hs_df, hs_bd⟩, hs_besov⟩
        exact hC hε0 hε1 hs_df hs_bd hs_besov
    _ ≤ ∫ s in Set.Ioo 0 T, C * ε ^ ((β - α) / α) * besovSeminorm q β (v s) ^ (1 / α) :=
        setIntegral_mono_set (hsem_int.const_mul _) (Eventually.of_forall fun _ ↦
          mul_nonneg (mul_nonneg hC0.le (Real.rpow_nonneg hε0.le _))
            (Real.rpow_nonneg (besovSeminorm_nonneg _ _ _) _)) hsub.eventuallySubset
    _ = C * ε ^ ((β - α) / α) * ∫ s in Set.Ioo 0 T, besovSeminorm q β (v s) ^ (1 / α) :=
        integral_const_mul _ _
    _ ≤ C * ε ^ ((β - α) / α) *
          spaceTimeBesovNorm T (ENNReal.ofReal (1 / α)) q β v ^ (1 / α) :=
        mul_le_mul_of_nonneg_left hsem_bd (mul_nonneg hC0.le (Real.rpow_nonneg hε0.le _))

/-- Absolute-value space-time commutator bound on `(0, t)` for `t ∈ [0, T]`. -/
theorem exists_const_abs_spaceTime_commutator_le {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {α β : ℝ} (hα13 : 1 / 3 < α) (hαβ : α < β) (hβ1 : β < 1)
    (C2 : ℝ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {v : ℝ → Torus3 → Vec3},
      (∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), MemDivFreeH (v s) ∧ ∫ z, ‖v s z‖ ^ 2 ∂μT ≤ C2) →
      MemSpaceTimeBesov T (ENNReal.ofReal (1 / α)) (ENNReal.ofReal (2 / (1 - α))) β v →
      ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
        |∫ s in Set.Ioo 0 t,
          (∫ z, ⟪cetRemainder ρ ε (v s) z,
              torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
            ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
                (v s z - periodicMollify ρ ε (v s) z),
              torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)| ≤
          C * ε ^ ((β - α) / α) *
            spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
              (ENNReal.ofReal (2 / (1 - α))) β v ^ (1 / α) := by
  obtain ⟨C, hC0, hC⟩ := exists_const_spaceTime_commutator_le hT hρ hα13 hαβ hβ1 C2
  refine ⟨C, hC0, fun {ε} hε0 hε1 {v} hv_bd hv_besov {t} ht ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (MeasureTheory.norm_integral_le_integral_norm _).trans (hC hε0 hε1 hv_bd hv_besov ht)

/-! ### 3. Energy Conservation in Besov Spaces (Theorem 1) -/

private lemma tendsto_integral_norm_sq_periodicMollify {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {u : Torus3 → Vec3} (hu : MemLp u 2 μT) :
    Tendsto (fun ε : ℝ ↦ ∫ z, ‖periodicMollify ρ ε u z‖ ^ 2 ∂μT)
      (𝓝[>] 0) (𝓝 (∫ z, ‖u z‖ ^ 2 ∂μT)) := by
  have htend_real :
      Tendsto (fun ε : ℝ ↦ (eLpNorm (fun z ↦ periodicMollify ρ ε u z - u z) 2 μT).toReal)
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (tendsto_eLpNorm_periodicMollify_sub hρ one_le_two ENNReal.ofNat_ne_top hu)
  have hnorm_tend : Tendsto (fun ε : ℝ ↦ (eLpNorm (periodicMollify ρ ε u) 2 μT).toReal)
      (𝓝[>] 0) (𝓝 (eLpNorm u 2 μT).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_real
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hm := memLp_periodicMollify hρ (Set.mem_Ioi.1 hε) one_le_two hu
    let d : Torus3 → Vec3 := fun z ↦ periodicMollify ρ ε u z - u z
    have hdm : MemLp d 2 μT := hm.sub hu
    have h1 : eLpNorm (periodicMollify ρ ε u) 2 μT ≤ eLpNorm u 2 μT + eLpNorm d 2 μT := by
      rw [show periodicMollify ρ ε u = fun z ↦ u z + d z from funext fun z ↦ by simp [d]]
      exact eLpNorm_add_le one_le_two
    have h2 : eLpNorm u 2 μT ≤ eLpNorm (periodicMollify ρ ε u) 2 μT + eLpNorm d 2 μT :=
      (congrArg (fun f ↦ eLpNorm f 2 μT) (funext fun z ↦ by simp [d])).trans_le
        (eLpNorm_sub_le one_le_two)
    have hnt := hdm.eLpNorm_lt_top.ne
    have hr1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hu.eLpNorm_lt_top.ne, hnt⟩) h1
    have hr2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm.eLpNorm_lt_top.ne, hnt⟩) h2
    rw [ENNReal.toReal_add hu.eLpNorm_lt_top.ne hnt] at hr1
    rw [ENNReal.toReal_add hm.eLpNorm_lt_top.ne hnt] at hr2
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  rw [← eLpNorm_two_sq_eq_integral hu]
  refine (hnorm_tend.pow 2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact eLpNorm_two_sq_eq_integral (memLp_periodicMollify hρ (Set.mem_Ioi.1 hε) one_le_two hu)

/-- **Theorem 1 (`thm:1`)**: Any weak Euler solution `v` in
$L^{1/\alpha}(0, T; B^\beta_{\frac{2}{1-\alpha}, \infty}(\mathbb{T}^3))$ with
$\frac{1}{3} < \alpha < \beta < 1$ conserves kinetic energy almost everywhere on `(0, T)` and
admits a weakly continuous representative `vtilde ∈ C_w([0, T]; H)` matching `v₀` at `t = 0`,
agreeing with `v` a.e. on `(0, T)`, and conserving kinetic energy for every `t ∈ [0, T]`. -/
theorem euler_energy_conservation_besov {T α β : ℝ} (hT : 0 < T) (hα13 : 1 / 3 < α)
    (hαβ : α < β) (hβ1 : β < 1) {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3}
    (hv : IsWeakEulerSolution T v₀ v)
    (hv_besov : MemSpaceTimeBesov T (ENNReal.ofReal (1 / α))
      (ENNReal.ofReal (2 / (1 - α))) β v) :
    ConservesKineticEnergy T v₀ v ∧
    ∃ vtilde : ℝ → Torus3 → Vec3,
      vtilde 0 = v₀ ∧
      vtilde =ᵐ[volume.restrict (Set.Ioo 0 T)] v ∧
      (∀ ψ : Torus3 → Vec3, IsSmoothDivFree ψ →
        ContinuousOn (fun t ↦ ∫ z, ⟪vtilde t z, ψ z⟫_ℝ ∂μT) (Set.Icc 0 T)) ∧
      ConservesKineticEnergyEverywhere T v₀ vtilde := by
  classical
  obtain ⟨hv₀, -, ⟨C2, hv_bd⟩, -⟩ := isWeakEulerSolution_iff.1 hv
  obtain ⟨w, hw0, hw_df, hw_ae, hw_cont, -, hw_en⟩ := exists_weaklyContinuous_euler_rep hT hv
  set ρ := canonicalMollifier
  have hρ : IsRadialMollifier ρ := isRadialMollifier_canonicalMollifier
  obtain ⟨C, -, hC⟩ := exists_const_abs_spaceTime_commutator_le hT hρ hα13 hαβ hβ1 C2
  have hw_conserves : ConservesKineticEnergyEverywhere T v₀ w := by
    rw [conservesKineticEnergyEverywhere_iff]; intro t ht
    refine ⟨hw_df t ht, ?_⟩
    have hL_tend : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε (w t) z‖ ^ 2 ∂μT -
          (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * ∫ z, ‖w t z‖ ^ 2 ∂μT - (1 / 2 : ℝ) * ∫ z, ‖v₀ z‖ ^ 2 ∂μT)) :=
      ((tendsto_integral_norm_sq_periodicMollify hρ (hw_df t ht).memLp).const_mul (1 / 2 : ℝ)).sub
        ((tendsto_integral_norm_sq_periodicMollify hρ hv₀.memLp).const_mul (1 / 2 : ℝ))
    have hpow_pos : 0 < (β - α) / α := div_pos (by linarith) (by linarith)
    have hpow_tend : Tendsto (fun ε : ℝ ↦ ε ^ ((β - α) / α)) (𝓝[>] 0) (𝓝 0) := by
      have hc := ((Real.continuous_rpow_const hpow_pos.le).continuousAt (x := 0)).tendsto
      rw [Real.zero_rpow hpow_pos.ne'] at hc; exact hc.mono_left nhdsWithin_le_nhds
    let R : ℝ → ℝ := fun ε ↦ ∫ s in Set.Ioo 0 t,
      (∫ z, ⟪cetRemainder ρ ε (v s) z, torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
        ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
            (v s z - periodicMollify ρ ε (v s) z),
          torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)
    have hR_tend : Tendsto R (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa only [zero_mul, mul_zero] using (hpow_tend.const_mul C).mul_const
          (spaceTimeBesovNorm T (ENNReal.ofReal (1 / α))
            (ENNReal.ofReal (2 / (1 - α))) β v ^ (1 / α)))
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
      rw [Real.norm_eq_abs]; exact hC hε.1 hε.2 hv_bd hv_besov ht
    have hev_eq : (fun ε : ℝ ↦ (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε (w t) z‖ ^ 2 ∂μT -
        (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT) =ᶠ[𝓝[>] 0] R := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε; exact hw_en hρ hε.1 hε.2 ht
    linarith [tendsto_nhds_unique hL_tend (hR_tend.congr' hev_eq.symm)]
  have hv_cons : ConservesKineticEnergy T v₀ v := by
    rw [conservesKineticEnergy_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_ae] with t ht hwt
    have h_eq : ∫ z, ‖v t z‖ ^ 2 ∂μT = ∫ z, ‖w t z‖ ^ 2 ∂μT :=
      integral_congr_ae (hwt.symm.mono fun z hz ↦ by dsimp only; rw [hz])
    rw [h_eq]
    exact ((conservesKineticEnergyEverywhere_iff.1 hw_conserves) t
      (Set.Ioo_subset_Icc_self ht)).2
  let S : Set ℝ := {t ∈ Set.Ioo 0 T | w t =ᵐ[μT] v t}
  let vtilde : ℝ → Torus3 → Vec3 := fun t ↦ if t ∈ S then v t else w t
  have hvtilde_ae_z (t : ℝ) : vtilde t =ᵐ[μT] w t := by
    dsimp only [vtilde]; split_ifs with ht <;> [exact ht.2.symm; rfl]
  refine ⟨hv_cons, vtilde,
    by simp [vtilde, show (0 : ℝ) ∉ S from fun h ↦ lt_irrefl 0 h.1.1, hw0], ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_ae] with t ht hwt
    simp [vtilde, show t ∈ S from ⟨ht, hwt⟩]
  · intro ψ hψ; exact (hw_cont ψ hψ).congr fun t _ ↦
      integral_congr_ae ((hvtilde_ae_z t).mono fun z hz ↦ by dsimp only; rw [hz])
  · rw [conservesKineticEnergyEverywhere_iff]; intro t ht
    obtain ⟨hwt_lp, hwt_mem⟩ := memDivFreeH_iff.1 (hw_df t ht)
    have hvt_lp : MemLp (vtilde t) 2 μT := hwt_lp.ae_eq (hvtilde_ae_z t).symm
    have heq_lp : hvt_lp.toLp (vtilde t) = hwt_lp.toLp (w t) :=
      Lp.ext (hvt_lp.coeFn_toLp.trans ((hvtilde_ae_z t).trans hwt_lp.coeFn_toLp.symm))
    refine ⟨memDivFreeH_iff.2 ⟨hvt_lp, by rwa [heq_lp]⟩,
      (integral_congr_ae ((hvtilde_ae_z t).mono fun z hz ↦ by rw [hz])).trans
        ((conservesKineticEnergyEverywhere_iff.1 hw_conserves) t ht).2⟩

/-! ### 4. Non-Vacuity on Oscillating Shear Flow -/

/-- Non-vacuity witness for `euler_energy_conservation_besov` on the stationary periodic shear
flow `fun _ z ↦ shearVec3 z` with strictly positive kinetic energy. -/
theorem euler_energy_conservation_besov_shearVec3 {T α β : ℝ} (hT : 0 < T)
    (hα13 : 1 / 3 < α) (hαβ : α < β) (hβ1 : β < 1) :
    IsWeakEulerSolution T shearVec3 (fun _ z ↦ shearVec3 z) ∧
    MemSpaceTimeBesov T (ENNReal.ofReal (1 / α)) (ENNReal.ofReal (2 / (1 - α))) β
      (fun _ z ↦ shearVec3 z) ∧
    ConservesKineticEnergy T shearVec3 (fun _ z ↦ shearVec3 z) ∧
    0 < ∫ z, ‖shearVec3 z‖ ^ 2 ∂μT := by
  have hsh_df := isSmoothDivFree_shearVec3
  have hsh_sm := (isSmoothDivFree_iff.1 hsh_df).1
  have hweak : IsWeakEulerSolution T shearVec3 (fun _ z ↦ shearVec3 z) := by
    rw [isWeakEulerSolution_iff]
    refine ⟨hsh_df.memDivFreeH, hsh_sm.continuous.aestronglyMeasurable.comp_snd,
      ⟨∫ z, ‖shearVec3 z‖ ^ 2 ∂μT, Eventually.of_forall fun _ ↦ ⟨hsh_df.memDivFreeH, le_rfl⟩⟩,
      fun φ hφ ↦ ?_⟩
    obtain ⟨hφ_sm, ⟨T', hT'T, hφ_supp⟩, -⟩ := isTestFieldT_iff.1 hφ
    let Msh : Torus3 → Mat3 := fun w ↦ outerVec3 (shearVec3 w) (shearVec3 w)
    have hMsh_sm : IsSmoothTorus Msh := by
      rw [isSmoothTorus_iff, show periodicLift Msh = fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
          periodicLift (fun w ↦ shearVec3 w p.1) x * periodicLift (fun w ↦ shearVec3 w p.2) x
        from by ext x ⟨i, j⟩; simp [Msh, outerVec3_apply, periodicLift_apply]]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 ↦ ℝ)).symm.contDiff.comp
        (contDiff_pi.2 fun p ↦
          (isSmoothTorus_iff.1 (hsh_sm.coord p.1)).mul (isSmoothTorus_iff.1 (hsh_sm.coord p.2)))
    have hMsh_div0 (z : Torus3) : torusMatDiv Msh z = 0 := by
      obtain ⟨x, rfl⟩ : ∃ x : Vec3, toTorus3 x = z := ⟨principalLift z, toTorus3_principalLift z⟩
      ext i; rw [torusMatDiv_apply, PiLp.zero_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [show (fun w ↦ Msh w (i, j)) = fun w ↦ shearVec3 w i * shearVec3 w j
          from funext fun w ↦ outerVec3_apply _ _ i j, torusPartialDeriv_periodicLift,
        show periodicLift (fun w ↦ shearVec3 w i * shearVec3 w j) =
          fun y : Vec3 ↦ (periodicLift shearVec3 y i) * (periodicLift shearVec3 y j)
          from funext fun _ ↦ by simp only [periodicLift_apply]]
      simp_rw [periodicLift_shearVec3]
      by_cases hij : i = 1 ∧ j = 1
      · rcases hij with ⟨rfl, rfl⟩
        have hs := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
          (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
        have hfd : HasFDerivAt (fun y : Vec3 ↦ Real.sin (y 0) * Real.sin (y 0)) _ x := hs.mul hs
        change fderiv ℝ (fun y : Vec3 ↦ Real.sin (y 0) * Real.sin (y 0)) x
            (EuclideanSpace.single 1 1) = 0
        rw [hfd.fderiv]; simp
      · fin_cases i <;> fin_cases j <;> (try exact absurd ⟨rfl, rfl⟩ hij) <;> simp
    have hφt_sm (t : ℝ) : IsSmoothTorus (φ t) := by
      rw [isSmoothTorus_iff, show periodicLift (φ t) =
        (fun p : ℝ × Vec3 ↦ φ p.1 (toTorus3 p.2)) ∘ fun x : Vec3 ↦ (t, x)
        from funext fun x ↦ periodicLift_apply (φ t) x]
      exact hφ_sm.comp (contDiff_const.prodMk contDiff_id)
    have hconv0 (t : ℝ) : ∫ z, ⟪Msh z, torusSpatialGrad (φ t) z⟫_ℝ ∂μT = 0 := by
      rw [integral_inner_torusSpatialGrad_eq_neg_torusMatDiv hMsh_sm (hφt_sm t)]
      simp_rw [hMsh_div0, inner_zero_left, integral_zero, neg_zero]
    let Q : Set Vec3 := {x : Vec3 | ∀ i : Fin 3, x i ∈ Set.Ioc (-Real.pi) Real.pi}
    have hbox (f : Torus3 → ℝ) : ∫ z, f z ∂μT = ∫ x in Q, f (toTorus3 x) := by
      rw [integral_μT_eq_setIntegral_box f (fun _ ↦ -Real.pi)]
      simp_rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]; rfl
    let dtΦ : ℝ → Vec3 → Vec3 :=
      fun t x ↦ fderiv ℝ (fun p : ℝ × Vec3 ↦ φ p.1 (toTorus3 p.2)) (t, x) ((1 : ℝ), (0 : Vec3))
    have hdt_has (t : ℝ) (x : Vec3) : HasDerivAt (fun s ↦ φ s (toTorus3 x)) (dtΦ t x) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : Vec3)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      simpa only [Function.comp_def] using
        (hφ_sm.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hlin
    have hdt_cont : Continuous (fun p : ℝ × Vec3 ↦ dtΦ p.1 p.2) :=
      ((ContinuousLinearMap.apply ℝ Vec3 ((1 : ℝ), (0 : Vec3))).continuous.comp
        (hφ_sm.continuous_fderiv (by simp))).congr fun _ ↦ rfl
    let F : ℝ × Vec3 → ℝ := fun p ↦ ⟪shearVec3 (toTorus3 p.2), dtΦ p.1 p.2⟫_ℝ
    have hF_cont : Continuous F :=
      (hsh_sm.continuous.comp (continuous_toTorus3.comp continuous_snd)).inner hdt_cont
    have hQ_sub_ball : Q ⊆ Metric.closedBall (0 : Vec3) (4 * Real.pi) := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
        EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum (g := fun _ ↦ Real.pi ^ 2) fun i _ ↦ ?_).trans
        (by simp; nlinarith [sq_nonneg Real.pi])
      rw [Real.norm_eq_abs, sq_abs]
      exact sq_le_sq.2 (by rw [abs_of_pos Real.pi_pos, abs_le]; exact ⟨(hx i).1.le, (hx i).2⟩)
    have hF_int : Integrable F ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict Q)) := by
      rw [Measure.prod_restrict]
      exact (hF_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) (4 * Real.pi)))).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self hQ_sub_ball)
    have hQ_int {f : Vec3 → ℝ} (hf : Continuous f) : IntegrableOn f Q volume :=
      (hf.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Vec3) (4 * Real.pi))).mono_set hQ_sub_ball
    have hstep1 :
        (∫ t in Set.Ioo 0 T, ∫ z, (⟪shearVec3 z, deriv (fun s ↦ φ s z) t⟫_ℝ +
            ⟪outerVec3 (shearVec3 z) (shearVec3 z), torusSpatialGrad (φ t) z⟫_ℝ) ∂μT) =
          ∫ t in Set.Ioo 0 T, ∫ x in Q, F (t, x) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      have h1 : IntegrableOn (fun x ↦ F (t, x)) Q volume :=
        hQ_int (hF_cont.comp ((continuous_const (y := t)).prodMk continuous_id))
      have h2 : IntegrableOn
          (fun x ↦ ⟪Msh (toTorus3 x), torusSpatialGrad (φ t) (toTorus3 x)⟫_ℝ) Q volume :=
        hQ_int ((hMsh_sm.continuous.inner (hφt_sm t).spatialGrad.continuous).comp
          continuous_toTorus3)
      change (∫ z, (⟪shearVec3 z, deriv (fun s ↦ φ s z) t⟫_ℝ +
          ⟪Msh z, torusSpatialGrad (φ t) z⟫_ℝ) ∂μT) = _
      rw [hbox (fun z ↦ ⟪shearVec3 z, deriv (fun s ↦ φ s z) t⟫_ℝ +
            ⟪Msh z, torusSpatialGrad (φ t) z⟫_ℝ),
        setIntegral_congr_fun measurableSet_principalBox fun x _ ↦ by
          rw [(hdt_has t x).deriv],
        integral_add h1 h2, ← hbox (fun z ↦ ⟪Msh z, torusSpatialGrad (φ t) z⟫_ℝ),
        hconv0 t, add_zero]
    have hstep2 (x : Vec3) :
        ∫ t in Set.Ioo 0 T, F (t, x) = - ⟪shearVec3 (toTorus3 x), φ 0 (toTorus3 x)⟫_ℝ := by
      have hint_t : IntegrableOn (fun t ↦ dtΦ t x) (Set.Ioo 0 T) volume :=
        (hdt_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
          |>.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hftc : ∫ t in Set.Ioo 0 T, dtΦ t x = φ T (toTorus3 x) - φ 0 (toTorus3 x) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
          intervalIntegral.integral_congr fun t _ ↦ (hdt_has t x).deriv.symm]
        exact intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ (hdt_has t x).differentiableAt)
          (((hdt_cont.comp (continuous_id.prodMk continuous_const)).congr
            fun t ↦ (hdt_has t x).deriv.symm).intervalIntegrable 0 T)
      rw [show ∫ t in Set.Ioo 0 T, F (t, x) =
            ⟪shearVec3 (toTorus3 x), ∫ t in Set.Ioo 0 T, dtΦ t x⟫_ℝ from
          ((innerSL ℝ) (shearVec3 (toTorus3 x))).integral_comp_comm hint_t,
        hftc, hφ_supp T hT'T.le (toTorus3 x), zero_sub, inner_neg_right]
    rw [hstep1, integral_integral_swap hF_int]
    simp_rw [hstep2, integral_neg]
    rw [← hbox (fun z ↦ ⟪shearVec3 z, φ 0 z⟫_ℝ)]
  have hvec2 (r : ℝ) : ‖(WithLp.toLp 2 ![0, r, 0] : Vec3)‖ = |r| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hbesov : MemSpaceTimeBesov T (ENNReal.ofReal (1 / α)) (ENNReal.ofReal (2 / (1 - α))) β
      (fun _ z ↦ shearVec3 z) := by
    let q : ℝ≥0∞ := ENNReal.ofReal (2 / (1 - α))
    have hsin_lip (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
      simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ Real.differentiable_sin.differentiableAt)
        (fun z _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
          rw [(Real.hasDerivAt_sin z).hasFDerivAt.fderiv]
          simpa [Real.norm_eq_abs, abs_mul] using
            mul_le_of_le_one_right (abs_nonneg v) (Real.abs_cos_le_one z)) trivial trivial
    have hsh_norm (z : Torus3) : ‖shearVec3 z‖ ≤ 1 := by
      rw [← toTorus3_principalLift z, ← periodicLift_apply shearVec3 (principalLift z),
        periodicLift_shearVec3, hvec2]; exact Real.abs_sin_le_one _
    let C0 : ℝ := 2 * μT.real Set.univ ^ q.toReal⁻¹
    have hsh_besov : MemTorusBesov q β shearVec3 := by
      refine memTorusBesov_iff.2 ⟨hsh_sm.memLp q, C0, hasBesovBound_iff.2
        ⟨mul_nonneg zero_le_two (Real.rpow_nonneg MeasureTheory.measureReal_nonneg _), fun y ↦ ?_⟩⟩
      have hpw (z : Torus3) : ‖shearVec3 (z + toTorus3 y) - shearVec3 z‖ ≤ 2 * ‖y‖ ^ β := by
        by_cases hy1 : ‖y‖ ≤ 1
        · have hx : ‖shearVec3 (z + toTorus3 y) - shearVec3 z‖ ≤ ‖y‖ := by
            let x := principalLift z
            rw [show z + toTorus3 y = toTorus3 (x + y) by rw [map_add, toTorus3_principalLift],
              show z = toTorus3 x from (toTorus3_principalLift z).symm,
              ← periodicLift_apply shearVec3 (x + y), ← periodicLift_apply shearVec3 x,
              periodicLift_shearVec3, periodicLift_shearVec3,
              show (WithLp.toLp 2 ![0, Real.sin ((x + y) 0), 0] : Vec3) -
                  WithLp.toLp 2 ![0, Real.sin (x 0), 0] =
                  WithLp.toLp 2 ![0, Real.sin (x 0 + y 0) - Real.sin (x 0), 0] by
                ext i; fin_cases i <;> simp, hvec2]
            exact (hsin_lip _ _).trans (by
              rw [show (x 0 + y 0) - x 0 = y 0 by ring]; exact PiLp.norm_apply_le y 0)
          have hyβ : ‖y‖ ≤ ‖y‖ ^ β := by
            rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
            · rw [← hy0]; exact Real.rpow_nonneg le_rfl _
            · conv_lhs => rw [← Real.rpow_one ‖y‖]
              exact Real.rpow_le_rpow_of_exponent_ge hy_pos hy1 hβ1.le
          exact hx.trans (hyβ.trans (le_mul_of_one_le_left
            (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num)))
        · push Not at hy1
          have h1y : 1 ≤ ‖y‖ ^ β := Real.one_le_rpow hy1.le (by linarith)
          exact (norm_sub_le _ _).trans ((add_le_add (hsh_norm _) (hsh_norm _)).trans (by linarith))
      refine (eLpNorm_le_of_ae_bound ((hsh_sm.continuous.comp
        (continuous_id.add continuous_const)).aestronglyMeasurable.sub
        hsh_sm.continuous.aestronglyMeasurable) (Eventually.of_forall hpw)).trans_eq ?_
      dsimp only [C0]
      rw [μT_univ, μT_real_univ, ENNReal.ofReal_rpow_of_pos (pow_pos Real.two_pi_pos 3),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_pos Real.two_pi_pos 3).le _)]
      congr 1; ring
    have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    exact memSpaceTimeBesov_iff.2 ⟨hsh_sm.continuous.aestronglyMeasurable.comp_snd,
      Eventually.of_forall fun _ ↦ hsh_besov, memLp_const _⟩
  refine ⟨hweak, hbesov, (euler_energy_conservation_besov hT hα13 hαβ hβ1 hweak hbesov).1, ?_⟩
  rw [integral_μT_real]
  refine mul_pos (pow_pos Real.two_pi_pos 3) ?_
  have h1 : ‖shearVec3 (toTorus3 (EuclideanSpace.single 0 (Real.pi / 2)))‖ ^ 2 ≠ 0 := by
    rw [← periodicLift_apply shearVec3 _, periodicLift_shearVec3, hvec2]; simp
  exact (hsh_sm.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (.of_compactSpace _) (fun _ ↦ sq_nonneg _) h1

end Papers.arxiv_2307_04410

end
