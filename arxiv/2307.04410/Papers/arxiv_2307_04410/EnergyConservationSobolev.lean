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
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Energy Conservation for 3D Euler Equations in Sobolev Spaces

Formalizes Theorem 2 (`thm:2`) of Berselli and Georgiadis: any weak solution
`v ∈ L^r(0, T; W^{1,q}(𝕋³))` of the 3D space-periodic Euler equations with `q > 2` and
`r > 5q / (5q - 6)` conserves kinetic energy almost everywhere and admits a weakly continuous
representative conserving kinetic energy at every `t ∈ [0, T]`.

Also exposes the sharp exponent choice (`exists_sobolev_holder_exponent`) and uniform spatial and
space-time commutator estimates for direct reuse in the inviscid limit (`InviscidLimit.lean`).

## Source correspondence

* Section 3 (`main.tex`, lines 179–188 and 628–693):
  * Theorem 2: `exists_sobolev_holder_exponent`,
    `sobolev_commutator_err_spatial_le`, `sobolev_cetRemainder_spatial_le`,
    `sobolev_commutator_spacetime_le`, `euler_energy_conservation_sobolev`,
    `euler_energy_conservation_sobolev_shearVec3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Sharp Sobolev–Hölder Exponent Witness -/

/-- Exponent witness for Theorem 2 (`thm:2`) and the Sobolev inviscid limit: for `2 < q` and
`5 * q / (5 * q - 6) < r`, constructs `p : ℝ` in the admissible range
`(5 * q - 6) * q / (5 * q ^ 2 - 9 * q + 6) < p < min (q / 2) (q / (q - 1))`
with strictly positive $\varepsilon$-decay rate and time integrability exponent at most `r`. -/
theorem exists_sobolev_holder_exponent {q r : ℝ} (hq : 2 < q)
    (hr : 5 * q / (5 * q - 6) < r) :
    ∃ p : ℝ,
      (5 * q - 6) * q / (5 * q ^ 2 - 9 * q + 6) < p ∧ 1 < p ∧
      p < q / 2 ∧ p < q / (q - 1) ∧
      0 < 2 * q * (p - 1) / (p * (q - 2)) - 3 * (1 / q - (1 - 1 / p)) ∧
      2 * q * (p - 1) / (p * (q - 2)) + 1 ≤ r := by
  have ⟨hq0, hq1, hq2, h5q6⟩ : 0 < q ∧ 0 < q - 1 ∧ 0 < q - 2 ∧ 0 < 5 * q - 6 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hden : 0 < 5 * q ^ 2 - 9 * q + 6 := by nlinarith
  let p₀ : ℝ := (5 * q - 6) * q / (5 * q ^ 2 - 9 * q + 6)
  have hp₀_half : p₀ < q / 2 := by
    rw [div_lt_div_iff₀ hden two_pos]
    linarith [mul_pos (mul_pos hq0 hq2) (by linarith : 0 < 5 * q - 9)]
  have hp₀_conj : p₀ < q / (q - 1) := by rw [div_lt_div_iff₀ hden hq1]; nlinarith
  let δ₁ : ℝ := min (q / 2) (q / (q - 1)) - p₀
  let δ₂ : ℝ :=
    (q - 2) * (5 * q - 6) * (r - 5 * q / (5 * q - 6)) / (2 * (5 * q ^ 2 - 9 * q + 6))
  have hδ : 0 < min δ₁ δ₂ := lt_min (sub_pos.2 (lt_min hp₀_half hp₀_conj))
    (div_pos (mul_pos (mul_pos hq2 h5q6) (sub_pos.2 hr)) (mul_pos two_pos hden))
  let η : ℝ := min δ₁ δ₂ / 2; have hη0 : 0 < η := half_pos hδ
  let p : ℝ := p₀ + η
  have hp1 : 1 < p :=
    (by rw [one_lt_div hden]; nlinarith : 1 < p₀).trans (lt_add_of_pos_right p₀ hη0)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_min : p < min (q / 2) (q / (q - 1)) := by
    have hη1 : η < δ₁ := (half_lt_self hδ).trans_le (min_le_left _ _)
    dsimp only [p, δ₁] at hη1 ⊢; linarith
  have hlin : (5 * q ^ 2 - 9 * q + 6) * p - (5 * q - 6) * q = (5 * q ^ 2 - 9 * q + 6) * η := by
    dsimp only [p, p₀]; rw [mul_add, mul_div_cancel₀ _ hden.ne']; ring
  have heps : 0 < 2 * q * (p - 1) / (p * (q - 2)) - 3 * (1 / q - (1 - 1 / p)) := by
    rw [show 2 * q * (p - 1) / (p * (q - 2)) - 3 * (1 / q - (1 - 1 / p)) =
      ((5 * q ^ 2 - 9 * q + 6) * p - (5 * q - 6) * q) / (p * q * (q - 2)) by
        field_simp [hp0.ne', hq0.ne', hq2.ne']; ring, hlin]
    exact div_pos (mul_pos hden hη0) (mul_pos (mul_pos hp0 hq0) hq2)
  have hid₂ : 2 * q * (p - 1) / (p * (q - 2)) + 1 - 5 * q / (5 * q - 6) =
      2 * ((5 * q ^ 2 - 9 * q + 6) * η) / (p * (q - 2) * (5 * q - 6)) := by
    rw [div_add_one (mul_ne_zero hp0.ne' hq2.ne'),
      div_sub_div _ _ (mul_ne_zero hp0.ne' hq2.ne') h5q6.ne', ← hlin]; congr 1; ring
  have hη2 : η ≤ δ₂ := (half_lt_self hδ).le.trans (min_le_right _ _)
  have hfrac_le : 2 * ((5 * q ^ 2 - 9 * q + 6) * η) / (p * (q - 2) * (5 * q - 6)) ≤
      r - 5 * q / (5 * q - 6) := by
    refine ((div_le_div_of_nonneg_left (by positivity) (mul_pos hq2 h5q6)
      (by nlinarith [mul_pos hq2 h5q6])).trans (div_le_div_of_nonneg_right
        (by gcongr : 2 * ((5 * q ^ 2 - 9 * q + 6) * η) ≤ 2 * ((5 * q ^ 2 - 9 * q + 6) * δ₂))
        (mul_pos hq2 h5q6).le)).trans_eq ?_
    dsimp only [δ₂]; field_simp [hden.ne', hq2.ne', h5q6.ne']
    exact mul_div_cancel_left₀ _ (by nlinarith)
  exact ⟨p, lt_add_of_pos_right p₀ hη0, hp1, hp_min.trans_le (min_le_left _ _),
    hp_min.trans_le (min_le_right _ _), heps, by linarith⟩

/-! ### 2. Spatial Commutator Estimates for Sobolev Fields -/

private lemma eLpNorm_two_sub_le_of_le {u u₁ u₂ : Torus3 → Vec3} {C2 : ℝ}
    (hu1 : eLpNorm u₁ 2 μT ≤ eLpNorm u 2 μT) (hu2 : eLpNorm u₂ 2 μT ≤ eLpNorm u 2 μT)
    (hu : MemLp u 2 μT) (hbd : ∫ z, ‖u z‖ ^ 2 ∂μT ≤ C2) :
    eLpNorm (fun z ↦ u₁ z - u₂ z) 2 μT ≤ ENNReal.ofReal (2 * Real.sqrt (max C2 1)) := by
  have hsq : ∫⁻ z, ‖u z‖ₑ ^ (2 : ℝ) ∂μT ≤ ENNReal.ofReal (max C2 1) := by
    rw [lintegral_congr fun z ↦ by
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)],
      ← ofReal_integral_eq_lintegral_ofReal (hu.integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbd.trans (le_max_left _ _))
  have hu_le : eLpNorm u 2 μT ≤ ENNReal.ofReal (Real.sqrt (max C2 1)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hu.aestronglyMeasurable, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
    exact ENNReal.rpow_le_rpow hsq (by positivity)
  refine (eLpNorm_sub_le one_le_two).trans
    (((add_le_add hu1 hu2).trans_eq (two_mul _).symm).trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
  exact mul_le_mul_of_nonneg_left hu_le bot_le

private lemma sobolev_commutator_core_enorm_le {ρ : Vec3 → ℝ}
    {q p : ℝ} (hq : 2 < q) (hp1 : 1 < p) (hp_half : p < q / 2) (hp_conj : p < q / (q - 1))
    {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (hC₁ : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {q₀ r₀ : ℝ≥0∞}, 1 ≤ q₀ → q₀ ≤ r₀ →
      ∀ {u : Torus3 → Vec3} {G : Torus3 → Mat3}, HasTorusWeakGrad u G →
        eLpNorm (torusSpatialGrad (periodicMollify ρ ε u)) r₀ μT ≤
          ENNReal.ofReal (C₁ * ε ^ (-3 * (q₀⁻¹.toReal - r₀⁻¹.toReal))) * eLpNorm G q₀ μT)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (C2 : ℝ)
    {u d : Torus3 → Vec3} (hG : HasTorusWeakGrad u (torusWeakGrad u))
    (hGq : MemLp (torusWeakGrad u) (ENNReal.ofReal q) μT)
    (hd2 : eLpNorm d 2 μT ≤ ENNReal.ofReal (2 * Real.sqrt (max C2 1)))
    (hdq : eLpNorm d (ENNReal.ofReal q) μT ≤
      ENNReal.ofReal ε * eLpNorm (torusWeakGrad u) (ENNReal.ofReal q) μT) :
    ∫⁻ z, (‖d z‖ₑ * ‖d z‖ₑ) * ‖torusSpatialGrad (periodicMollify ρ ε u) z‖ₑ ∂μT ≤
      ENNReal.ofReal (C₁ * (2 * Real.sqrt (max C2 1)) ^ (2 * (q - 2 * p) / (p * (q - 2))) *
        ε ^ (2 * q * (p - 1) / (p * (q - 2)) - 3 * (1 / q - (1 - 1 / p))) *
        (eLpNorm (torusWeakGrad u) (ENNReal.ofReal q) μT).toReal ^
          (2 * q * (p - 1) / (p * (q - 2)) + 1)) := by
  have ⟨hq0, hq2, hp0, hp_sub⟩ : 0 < q ∧ 0 < q - 2 ∧ 0 < p ∧ 0 < p - 1 :=
    ⟨by linarith, by linarith, zero_lt_one.trans hp1, sub_pos.2 hp1⟩
  let p' : ℝ := p / (p - 1); have hp'_pos : 0 < p' := div_pos hp0 hp_sub
  have hq_lt_p' : q < p' := by
    rw [lt_div_iff₀ hp_sub]; linarith [(lt_div_iff₀ (by linarith : 0 < q - 1)).1 hp_conj]
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') :=
    (Real.HolderConjugate.conjExponent hp1).ennrealOfReal
  have : ENNReal.HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal (2 * p))
      (ENNReal.ofReal p) :=
    (Real.HolderTriple.mk (by field_simp; ring) (by positivity) (by positivity)).ennrealOfReal
  let gradU := torusSpatialGrad (periodicMollify ρ ε u)
  let out : Torus3 → Mat3 := fun z ↦ outerVec3 (d z) (d z)
  have hstep12 : ∫⁻ z, (‖d z‖ₑ * ‖d z‖ₑ) * ‖gradU z‖ₑ ∂μT ≤
      eLpNorm out (ENNReal.ofReal p) μT * eLpNorm gradU (ENNReal.ofReal p') μT := by
    refine ((lintegral_mono fun z ↦ ?_).trans lintegral_eNorm_le_eLpNorm_one).trans (by
      simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := μT) (p := ENNReal.ofReal p)
        (q := ENNReal.ofReal p') (r := 1) (f := out) (g := gradU) (fun M N ↦ ‖M‖ * ‖N‖) 1
        ((continuous_norm.comp continuous_fst).mul (continuous_norm.comp continuous_snd))
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (by positivity), NNReal.coe_one, one_mul]) zero_lt_one)
    dsimp only [out]
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
      norm_outerVec3, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _)]
  have hstep3 : eLpNorm out (ENNReal.ofReal p) μT ≤ eLpNorm d (ENNReal.ofReal (2 * p)) μT ^ 2 := by
    simpa [sq, out] using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := μT)
      (p := ENNReal.ofReal (2 * p)) (q := ENNReal.ofReal (2 * p)) (r := ENNReal.ofReal p)
      (f := d) (g := d) outerVec3 1 continuous_outerVec3
      (Eventually.of_forall fun _ ↦ by rw [norm_outerVec3, NNReal.coe_one, one_mul])
      (ENNReal.ofReal_pos.2 hp0)
  let θ_tc : ℝ := q * (p - 1) / (p * (q - 2))
  have hθ_sub : 1 - θ_tc = (q - 2 * p) / (p * (q - 2)) := by
    dsimp only [θ_tc]; field_simp [hp0.ne', hq2.ne']; ring
  have ⟨hθ_pos, h1θ_pos⟩ : 0 < θ_tc ∧ 0 < 1 - θ_tc :=
    ⟨div_pos (mul_pos hq0 hp_sub) (mul_pos hp0 hq2),
      by rw [hθ_sub]; exact div_pos (by linarith) (mul_pos hp0 hq2)⟩
  have hinv_eq : (ENNReal.ofReal (2 * p))⁻¹ =
      ENNReal.ofReal (1 - θ_tc) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ_tc * (ENNReal.ofReal q)⁻¹ := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_mul h1θ_pos.le, ← ENNReal.ofReal_mul hθ_pos.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp only [θ_tc]; field_simp [hp0.ne', hq0.ne', hq2.ne']; ring
  let M2 : ℝ := 2 * Real.sqrt (max C2 1)
  let gq : ℝ := (eLpNorm (torusWeakGrad u) (ENNReal.ofReal q) μT).toReal
  have hgq_eq : eLpNorm (torusWeakGrad u) (ENNReal.ofReal q) μT = ENNReal.ofReal gq :=
    (ENNReal.ofReal_toReal hGq.eLpNorm_lt_top.ne).symm
  have hinterp_sq : eLpNorm d (ENNReal.ofReal (2 * p)) μT ^ 2 ≤
      ENNReal.ofReal (M2 ^ (2 * (1 - θ_tc)) * ε ^ (2 * θ_tc) * gq ^ (2 * θ_tc)) := by
    rw [← ENNReal.rpow_two]
    refine (ENNReal.rpow_le_rpow (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (f := d) (μ := μT)
      ⟨hθ_pos.le, by linarith⟩ hinv_eq) (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_comm (1 - θ_tc) 2, mul_comm θ_tc 2, mul_assoc, ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow hε0.le ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_rpow_of_pos (by positivity : 0 < M2),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ENNReal.ofReal_mul hε0.le,
      ← hgq_eq]
    exact mul_le_mul' (ENNReal.rpow_le_rpow hd2 (by positivity))
      (ENNReal.rpow_le_rpow hdq (by positivity))
  have hgrad_bd : eLpNorm gradU (ENNReal.ofReal p') μT ≤
      ENNReal.ofReal (C₁ * ε ^ (-3 * (1 / q - (1 - 1 / p))) * gq) := by
    have hbd := hC₁ hε0 hε1 (ENNReal.one_le_ofReal.2 (by linarith))
      (ENNReal.ofReal_le_ofReal hq_lt_p'.le) hG
    rwa [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp'_pos,
      ENNReal.toReal_ofReal (inv_nonneg.2 hq0.le), ENNReal.toReal_ofReal (inv_nonneg.2 hp'_pos.le),
      inv_eq_one_div q, show p'⁻¹ = 1 - 1 / p by dsimp only [p']; field_simp [hp0.ne', hp_sub.ne'],
      hgq_eq, ← ENNReal.ofReal_mul (by positivity)] at hbd
  calc ∫⁻ z, (‖d z‖ₑ * ‖d z‖ₑ) * ‖gradU z‖ₑ ∂μT
      ≤ eLpNorm out (ENNReal.ofReal p) μT * eLpNorm gradU (ENNReal.ofReal p') μT := hstep12
    _ ≤ eLpNorm d (ENNReal.ofReal (2 * p)) μT ^ 2 * eLpNorm gradU (ENNReal.ofReal p') μT :=
        mul_le_mul_of_nonneg_right hstep3 bot_le
    _ ≤ ENNReal.ofReal (M2 ^ (2 * (1 - θ_tc)) * ε ^ (2 * θ_tc) * gq ^ (2 * θ_tc)) *
          ENNReal.ofReal (C₁ * ε ^ (-3 * (1 / q - (1 - 1 / p))) * gq) :=
        mul_le_mul' hinterp_sq hgrad_bd
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        have h2θ : 2 * θ_tc = 2 * q * (p - 1) / (p * (q - 2)) := by dsimp only [θ_tc]; ring
        have h21θ : 2 * (1 - θ_tc) = 2 * (q - 2 * p) / (p * (q - 2)) := by rw [hθ_sub]; ring
        rw [← h21θ, ← show gq ^ (2 * θ_tc) * gq = gq ^ (2 * q * (p - 1) / (p * (q - 2)) + 1) by
            rw [← Real.rpow_add_one' ENNReal.toReal_nonneg (by positivity), h2θ],
          ← show ε ^ (2 * θ_tc) * ε ^ (-3 * (1 / q - (1 - 1 / p))) =
            ε ^ (2 * q * (p - 1) / (p * (q - 2)) - 3 * (1 / q - (1 - 1 / p))) by
            rw [← Real.rpow_add hε0]; congr 1; rw [h2θ]; ring]
        ring

/-- Uniform spatial commutator bound for the $(u - u_\varepsilon) \otimes (u - u_\varepsilon)$
error term $I_1$. -/
theorem sobolev_commutator_err_spatial_le {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {q p : ℝ} (hq : 2 < q) (hp1 : 1 < p) (hp_half : p < q / 2) (hp_conj : p < q / (q - 1))
    (C2 : ℝ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {u : Torus3 → Vec3},
      MemLp u 2 μT → ∫ z, ‖u z‖ ^ 2 ∂μT ≤ C2 → MemTorusW1p (ENNReal.ofReal q) u →
        |∫ z, ⟪outerVec3 (u z - periodicMollify ρ ε u z) (u z - periodicMollify ρ ε u z),
            torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ ∂μT| ≤
          C * ε ^ (2 * q * (p - 1) / (p * (q - 2)) - 3 * (1 / q - (1 - 1 / p))) *
            (eLpNorm (torusWeakGrad u) (ENNReal.ofReal q) μT).toReal ^
              (2 * q * (p - 1) / (p * (q - 2)) + 1) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_const_torusSpatialGrad_periodicMollify_le_of_w1p hρ
  let C : ℝ := C₁ * (2 * Real.sqrt (max C2 1)) ^ (2 * (q - 2 * p) / (p * (q - 2)))
  refine ⟨C, by positivity, fun {ε} hε0 hε1 {u} hu2 hbd hu_w1q ↦ ?_⟩
  obtain ⟨_, G, hG, hGq⟩ := memTorusW1p_iff.1 hu_w1q
  have hGw := hasTorusWeakGrad_torusWeakGrad hG
  have hcore := sobolev_commutator_core_enorm_le hq hp1 hp_half hp_conj hC₁_pos hC₁ hε0 hε1 C2
    hGw (hGq.ae_eq (torusWeakGrad_ae_eq hG).symm)
    (eLpNorm_two_sub_le_of_le le_rfl
      (eLpNorm_periodicMollify_le_self hρ hε0 hε1 one_le_two hu2.aestronglyMeasurable) hu2 hbd)
    (eLpNorm_sub_periodicMollify_le_of_w1p hρ hε0 (ENNReal.one_le_ofReal.2 (by linarith)) hGw)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.eNorm_eq_ofReal_abs]
  exact (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun z ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal (abs_inner_outerVec3_le _ _ _)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
      ofReal_norm]).trans hcore)

private lemma qmp_sub_toTorus3 :
    QuasiMeasurePreserving (fun p : Torus3 × Vec3 ↦ p.1 - toTorus3 p.2) (μT.prod volume) μT := by
  have hm : Measurable (fun p : Torus3 × Vec3 ↦ p.1 - toTorus3 p.2) :=
    (continuous_fst.sub (continuous_toTorus3.comp continuous_snd)).measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hs.preimage hm)]
  exact (lintegral_congr fun y ↦ by
    change μT ((fun z : Torus3 ↦ z - toTorus3 y) ⁻¹' s) = 0
    rw [(measurePreserving_sub_right μT (toTorus3 y)).measure_preimage hs.nullMeasurableSet,
      hμs]).trans lintegral_zero

/-- Uniform spatial commutator bound for the Constantin–E–Titi remainder term $I_2$. -/
theorem sobolev_cetRemainder_spatial_le {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {q p : ℝ} (hq : 2 < q) (hp1 : 1 < p) (hp_half : p < q / 2) (hp_conj : p < q / (q - 1))
    (C2 : ℝ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {u : Torus3 → Vec3},
      MemLp u 2 μT → ∫ z, ‖u z‖ ^ 2 ∂μT ≤ C2 → MemTorusW1p (ENNReal.ofReal q) u →
        |∫ z, ⟪cetRemainder ρ ε u z,
            torusSpatialGrad (periodicMollify ρ ε u) z⟫_ℝ ∂μT| ≤
          C * ε ^ (2 * q * (p - 1) / (p * (q - 2)) - 3 * (1 / q - (1 - 1 / p))) *
            (eLpNorm (torusWeakGrad u) (ENNReal.ofReal q) μT).toReal ^
              (2 * q * (p - 1) / (p * (q - 2)) + 1) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_const_torusSpatialGrad_periodicMollify_le_of_w1p hρ
  let C : ℝ := C₁ * (2 * Real.sqrt (max C2 1)) ^ (2 * (q - 2 * p) / (p * (q - 2)))
  refine ⟨C, by positivity, fun {ε} hε0 hε1 {u} hu2 hbd hu_w1q ↦ ?_⟩
  obtain ⟨_, G, hG, hGq⟩ := memTorusW1p_iff.1 hu_w1q
  have hGw := hasTorusWeakGrad_torusWeakGrad hG
  let k := MeasureTheory.rescaledMollifier ρ ε
  let gradU := torusSpatialGrad (periodicMollify ρ ε u)
  let B : ℝ≥0∞ := ENNReal.ofReal (C *
    ε ^ (2 * q * (p - 1) / (p * (q - 2)) - 3 * (1 / q - (1 - 1 / p))) *
    (eLpNorm (torusWeakGrad u) (ENNReal.ofReal q) μT).toReal ^
      (2 * q * (p - 1) / (p * (q - 2)) + 1))
  have hk_meas : Measurable fun y : Vec3 ↦ ENNReal.ofReal (k y) :=
    (ENNReal.continuous_ofReal.comp
      (MeasureTheory.contDiff_rescaledMollifier ε hρ.contDiff).continuous).measurable
  have hgrad_sm := (isSmoothTorus_periodicMollify hρ hε0 (hu2.mono_exponent one_le_two)).spatialGrad
  have hswap_meas : AEMeasurable (Function.uncurry fun (z : Torus3) (y : Vec3) ↦
      ENNReal.ofReal (k y) * ((‖u (z - toTorus3 y) - u z‖ₑ * ‖u (z - toTorus3 y) - u z‖ₑ) *
        ‖gradU z‖ₑ)) (μT.prod volume) :=
    have hdiff := (hu2.aestronglyMeasurable.comp_quasiMeasurePreserving qmp_sub_toTorus3).sub
      hu2.aestronglyMeasurable.comp_fst
    hk_meas.aemeasurable.comp_snd.mul
      ((hdiff.eNorm.mul hdiff.eNorm).mul hgrad_sm.continuous.aestronglyMeasurable.comp_fst.eNorm)
  have hpt_z (z : Torus3) : ‖⟪cetRemainder ρ ε u z, gradU z⟫_ℝ‖ₑ ≤ ∫⁻ y : Vec3,
      ENNReal.ofReal (k y) *
        ((‖u (z - toTorus3 y) - u z‖ₑ * ‖u (z - toTorus3 y) - u z‖ₑ) * ‖gradU z‖ₑ) := by
    have h1 : ‖⟪cetRemainder ρ ε u z, gradU z⟫_ℝ‖ₑ ≤ ‖cetRemainder ρ ε u z‖ₑ * ‖gradU z‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
    refine (h1.trans (mul_le_mul_of_nonneg_right ?_ bot_le)).trans_eq (by
      rw [← lintegral_mul_const' _ _ eNorm_ne_top]; exact lintegral_congr fun _ ↦ mul_assoc _ _ _)
    rw [cetRemainder_apply]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    rw [eNorm_smul, Real.eNorm_of_nonneg (MeasureTheory.rescaledMollifier_nonneg hε0.le
      hρ.nonneg y), ← ofReal_norm, norm_outerVec3, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  have hslice_y (y : Vec3) : ∫⁻ z : Torus3, ENNReal.ofReal (k y) *
        ((‖u (z - toTorus3 y) - u z‖ₑ * ‖u (z - toTorus3 y) - u z‖ₑ) * ‖gradU z‖ₑ) ∂μT ≤
      ENNReal.ofReal (k y) * B := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    by_cases hy : ‖y‖ < ε
    · refine mul_le_mul_of_nonneg_left (sobolev_commutator_core_enorm_le hq hp1 hp_half hp_conj
        hC₁_pos hC₁ hε0 hε1 C2 hGw (hGq.ae_eq (torusWeakGrad_ae_eq hG).symm)
        (eLpNorm_two_sub_le_of_le (le_of_eq (eLpNorm_comp_measurePreserving
          hu2.aestronglyMeasurable (measurePreserving_sub_right μT (toTorus3 y)))) le_rfl hu2 hbd)
        ?_) bot_le
      rw [show (fun z ↦ u (z - toTorus3 y) - u z) = fun z ↦ u (z + toTorus3 (-y)) - u z by
        ext z; simp only [sub_eq_add_neg, map_neg]]
      exact (eLpNorm_translate_sub_le_of_memTorusW1p (ENNReal.one_le_ofReal.2 (by linarith)) hGw
        (-y)).trans (by rw [norm_neg]; gcongr)
    · push Not at hy; dsimp only [k]
      rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hε0
        (fun _ ↦ hρ.eq_zero_of_one_le_norm) hy, ENNReal.ofReal_zero, zero_mul, zero_mul]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.eNorm_eq_ofReal_abs]
  exact ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono hpt_z)).trans
    ((lintegral_lintegral_swap hswap_meas).trans_le ((lintegral_mono hslice_y).trans_eq (by
      rw [lintegral_mul_const _ hk_meas, ← ofReal_integral_eq_lintegral_ofReal
        (MeasureTheory.integrable_rescaledMollifier hε0 hρ.integrable)
        (Eventually.of_forall (MeasureTheory.rescaledMollifier_nonneg hε0.le hρ.nonneg)),
        MeasureTheory.integral_rescaledMollifier hε0, hρ.integral_eq_one, ENNReal.ofReal_one,
        one_mul])))

/-! ### 3. Space-Time Commutator Bound (Uniform for Euler and Leray–Hopf) -/

private lemma qmp_fst_right {T : ℝ} :
    QuasiMeasurePreserving (fun q : (ℝ × Torus3) × Torus3 ↦ (q.1.1, q.2))
      (((volume.restrict (Set.Ioo 0 T)).prod μT).prod μT)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) := by
  have hm : Measurable (fun q : (ℝ × Torus3) × Torus3 ↦ (q.1.1, q.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm)]
  rw [Measure.prod_apply hs] at hμs
  exact (lintegral_congr_ae (MeasureTheory.QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioo 0 T)) (ν := μT))
    ((lintegral_eq_zero_iff' (measurable_measure_prodMk_left hs).aemeasurable).1 hμs))).trans
    lintegral_zero

private lemma qmp_fst_sub_snd {T : ℝ} :
    QuasiMeasurePreserving (fun q : (ℝ × Torus3) × Torus3 ↦ (q.1.1, q.1.2 - q.2))
      (((volume.restrict (Set.Ioo 0 T)).prod μT).prod μT)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) := by
  have hm : Measurable (fun q : (ℝ × Torus3) × Torus3 ↦ (q.1.1, q.1.2 - q.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hs.preimage hm)]
  exact (lintegral_congr fun w ↦ (((MeasurePreserving.id (volume.restrict (Set.Ioo 0 T))).prod
    (measurePreserving_sub_right μT w)).measure_preimage hs.nullMeasurableSet).trans hμs).trans
    lintegral_zero

private lemma aestronglyMeasurable_commutator_time {T : ℝ} {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {v : ℝ → Torus3 → Vec3}
    (hv_meas : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hv1 : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), MemLp (v s) 1 μT) :
    AEStronglyMeasurable (fun s ↦
      ∫ z, ⟪cetRemainder ρ ε (v s) z, torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
        ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
            (v s z - periodicMollify ρ ε (v s) z),
          torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)
      (volume.restrict (Set.Ioo 0 T)) := by
  let μS : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hK := (isSmoothTorus_periodizedKernel hρ hε0 hε1).continuous
  have hdK (j : Fin 3) := ((isSmoothTorus_periodizedKernel hρ hε0 hε1).partialDeriv j).continuous
  let V_mol : ℝ × Torus3 → Vec3 :=
    fun p ↦ ∫ w : Torus3, periodizedKernel ρ ε (p.2 - w) • v p.1 w ∂μT
  have hV_meas : AEStronglyMeasurable V_mol (μS.prod μT) :=
    ((hK.comp (continuous_fst.snd.sub continuous_snd)).aestronglyMeasurable.smul
      (hv_meas.comp_quasiMeasurePreserving qmp_fst_right)).integral_prod_right'
  let G_coord : (Fin 3 × Fin 3) → ℝ × Torus3 → ℝ := fun p q ↦
    ∫ w : Torus3, torusPartialDeriv p.2 (periodizedKernel ρ ε) (q.2 - w) * v q.1 w p.1 ∂μT
  let G_mol : ℝ × Torus3 → Mat3 := fun q ↦
    ∑ p : Fin 3 × Fin 3, G_coord p q • EuclideanSpace.single p (1 : ℝ)
  have hG_meas : AEStronglyMeasurable G_mol (μS.prod μT) :=
    Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦
      ((((hdK p.2).comp (continuous_fst.snd.sub continuous_snd)).aestronglyMeasurable.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.comp_aestronglyMeasurable
          hv_meas).comp_quasiMeasurePreserving qmp_fst_right)).integral_prod_right').smul_const _
  let R_mol : ℝ × Torus3 → Mat3 := fun q ↦ ∫ w : Torus3, periodizedKernel ρ ε w •
    outerVec3 (v q.1 (q.2 - w) - v q.1 q.2) (v q.1 (q.2 - w) - v q.1 q.2) ∂μT
  have hR_meas : AEStronglyMeasurable R_mol (μS.prod μT) :=
    have hv_diff := (hv_meas.comp_quasiMeasurePreserving qmp_fst_sub_snd).sub hv_meas.comp_fst
    ((hK.comp continuous_snd).aestronglyMeasurable.smul
      (continuous_outerVec3.comp_aestronglyMeasurable
        (hv_diff.prodMk hv_diff))).integral_prod_right'
  refine (((hR_meas.inner (𝕜 := ℝ) hG_meas).integral_prod_right').sub
    (((continuous_outerVec3.comp_aestronglyMeasurable
      ((hv_meas.sub hV_meas).prodMk (hv_meas.sub hV_meas))).inner
        (𝕜 := ℝ) hG_meas).integral_prod_right')).congr ?_
  filter_upwards [hv1] with s hs1
  have hG_eq (z : Torus3) : G_mol (s, z) = torusSpatialGrad (periodicMollify ρ ε (v s)) z := by
    ext ⟨i, j⟩
    have hsi : MemLp (fun w ↦ v s w i) 1 μT := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hs1
    rw [show G_mol (s, z) (i, j) = G_coord (i, j) (s, z) by simp [G_mol, Pi.single_apply],
      torusSpatialGrad_apply,
      show (fun w ↦ periodicMollify ρ ε (v s) w i) = periodicMollify ρ ε (fun w ↦ v s w i) by
        ext w; exact periodicMollify_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) i) hρ hε0 hs1 w,
      torusPartialDeriv_periodicMollify_eq_torusIntegral hρ hε0 hε1 hsi j z]
    simpa [G_coord, smul_eq_mul, sub_sub_cancel] using integral_sub_left_eq_self
      (fun w : Torus3 ↦ torusPartialDeriv j (periodizedKernel ρ ε) w * v s (z - w) i) μT z
  dsimp only [Pi.sub_apply]; congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  · dsimp only; rw [cetRemainder_eq_torusIntegral hρ hε0 hε1 (v s) z, hG_eq]
  · dsimp only [V_mol, Function.uncurry_apply_pair]
    rw [periodicMollify_eq_torusIntegral_sub hρ hε0 hε1 (v s) z, hG_eq]

/-- Uniform space-time commutator bound for Theorem 2 (`thm:2`) and the Sobolev inviscid limit
(`thm:3`): depends only on `T`, `ρ`, `q`, `r`, `p`, `C2`, and `spaceTimeW1pNorm`. -/
theorem sobolev_commutator_spacetime_le {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {q r p : ℝ} (hq : 2 < q) (hp1 : 1 < p) (hp_half : p < q / 2)
    (hp_conj : p < q / (q - 1))
    (hpr : 2 * q * (p - 1) / (p * (q - 2)) + 1 ≤ r) (C2 : ℝ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {v : ℝ → Torus3 → Vec3},
      AEStronglyMeasurable (Function.uncurry v) ((volume.restrict (Set.Ioo 0 T)).prod μT) →
      (∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
        MemLp (v s) 2 μT ∧ ∫ z, ‖v s z‖ ^ 2 ∂μT ≤ C2) →
      MemSpaceTimeW1p T (ENNReal.ofReal r) (ENNReal.ofReal q) v →
        (∀ t ∈ Set.Icc 0 T,
          IntegrableOn (fun s ↦
            ∫ z, ⟪cetRemainder ρ ε (v s) z,
                torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
              ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
                  (v s z - periodicMollify ρ ε (v s) z),
                torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)
            (Set.Ioo 0 t) volume ∧
          |∫ s in Set.Ioo 0 t,
            (∫ z, ⟪cetRemainder ρ ε (v s) z,
                torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
              ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
                  (v s z - periodicMollify ρ ε (v s) z),
                torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)| ≤
            C * ε ^ (2 * q * (p - 1) / (p * (q - 2)) - 3 * (1 / q - (1 - 1 / p))) *
              (spaceTimeW1pNorm T (ENNReal.ofReal r) (ENNReal.ofReal q) v) ^
                (2 * q * (p - 1) / (p * (q - 2)) + 1)) := by
  obtain ⟨C_err, hC_err0, hC_err⟩ := sobolev_commutator_err_spatial_le hρ hq hp1 hp_half hp_conj C2
  obtain ⟨C_rem, hC_rem0, hC_rem⟩ := sobolev_cetRemainder_spatial_le hρ hq hp1 hp_half hp_conj C2
  let α_exp : ℝ := 2 * q * (p - 1) / (p * (q - 2)) + 1
  let δ : ℝ := 2 * q * (p - 1) / (p * (q - 2)) - 3 * (1 / q - (1 - 1 / p))
  have hα0 : 0 < α_exp := add_pos (div_pos (mul_pos (mul_pos two_pos (by linarith))
    (sub_pos.2 hp1)) (mul_pos (zero_lt_one.trans hp1) (by linarith))) zero_lt_one
  have hr0 : 0 < r := hα0.trans_le hpr
  let C_sp : ℝ := C_rem + C_err; let C_time : ℝ := T ^ (1 - α_exp / r)
  have hC_sp0 : 0 < C_sp := add_pos hC_rem0 hC_err0
  refine ⟨C_sp * C_time, mul_pos hC_sp0 (Real.rpow_pos_of_pos hT _),
    fun {ε} hε0 hε1 {v} hv_meas hv2 hv_w1q ↦ ?_⟩
  let μS : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μS := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨_, hv_w1q_ae, hg_mem⟩ := memSpaceTimeW1p_iff.1 hv_w1q
  let g : ℝ → ℝ := fun s ↦ torusW1pNorm (ENNReal.ofReal q) (v s)
  have hg_nn (s : ℝ) : 0 ≤ g s := torusW1pNorm_nonneg _ _
  have hg_α : MemLp g (ENNReal.ofReal α_exp) μS :=
    hg_mem.mono_exponent (ENNReal.ofReal_le_ofReal hpr)
  have hα_ne0 : ENNReal.ofReal α_exp ≠ 0 := (ENNReal.ofReal_pos.2 hα0).ne'
  have hg_int : Integrable (fun s ↦ g s ^ α_exp) μS := by
    have h := hg_α.integrable_norm_rpow hα_ne0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hα0.le] at h
    exact h.congr (Eventually.of_forall fun s ↦ by dsimp only; rw [Real.norm_of_nonneg (hg_nn s)])
  let F : ℝ → ℝ := fun s ↦
    ∫ z, ⟪cetRemainder ρ ε (v s) z, torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
      ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
          (v s z - periodicMollify ρ ε (v s) z),
        torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT
  have hF_meas := aestronglyMeasurable_commutator_time hρ hε0 hε1 hv_meas
    (hv2.mono fun _ h ↦ h.1.mono_exponent one_le_two)
  have hF_ae : ∀ᵐ s ∂μS, |F s| ≤ C_sp * ε ^ δ * g s ^ α_exp := by
    filter_upwards [hv2, hv_w1q_ae] with s ⟨hs2, hs_bd⟩ hs_w1q
    have hgn : (eLpNorm (torusWeakGrad (v s)) (ENNReal.ofReal q) μT).toReal ≤ g s := by
      dsimp only [g]; rw [torusW1pNorm_def]
      linarith [ENNReal.toReal_nonneg (a := eLpNorm (v s) (ENNReal.ofReal q) μT)]
    refine (abs_sub _ _).trans ((add_le_add (hC_rem hε0 hε1 hs2 hs_bd hs_w1q)
      (hC_err hε0 hε1 hs2 hs_bd hs_w1q)).trans ?_)
    rw [← add_mul, ← add_mul]; change C_sp * ε ^ δ * _ ≤ _; gcongr
  have hF_int : IntegrableOn F (Set.Ioo 0 T) volume := (hg_int.const_mul (C_sp * ε ^ δ)).mono'
    hF_meas (hF_ae.mono fun s hs ↦ by simpa only [Real.norm_eq_abs] using hs)
  let Mv : ℝ := spaceTimeW1pNorm T (ENNReal.ofReal r) (ENNReal.ofReal q) v
  have hMv_nn : 0 ≤ Mv := by dsimp only [Mv]; rw [spaceTimeW1pNorm_def]; exact ENNReal.toReal_nonneg
  have hg_int_bd : ∫ s in Set.Ioo 0 T, g s ^ α_exp ≤ C_time * Mv ^ α_exp := by
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (ENNReal.ofReal_le_ofReal hpr) hg_mem.aestronglyMeasurable
    rw [show μS Set.univ = ENNReal.ofReal T by simp [μS, Real.volume_Ioo],
      ENNReal.toReal_ofReal hα0.le, ENNReal.toReal_ofReal hr0.le, ENNReal.ofReal_rpow_of_pos hT,
      ← ENNReal.ofReal_toReal hg_mem.eLpNorm_lt_top.ne, ← spaceTimeW1pNorm_def] at hle
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hT.le _)
      (Real.rpow_nonneg hMv_nn _)), ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun s ↦ Real.rpow_nonneg (hg_nn s) _)]
    calc ∫⁻ s, ENNReal.ofReal (g s ^ α_exp) ∂μS
        = eLpNorm g (ENNReal.ofReal α_exp) μS ^ α_exp := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hα_ne0 ENNReal.ofReal_ne_top
              hg_α.aestronglyMeasurable, ENNReal.toReal_ofReal hα0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hα0.ne', ENNReal.rpow_one]
          exact lintegral_congr fun s ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn s),
              ENNReal.ofReal_rpow_of_nonneg (hg_nn s) hα0.le]
      _ ≤ (ENNReal.ofReal Mv * ENNReal.ofReal (T ^ (1 / α_exp - 1 / r))) ^ α_exp :=
          ENNReal.rpow_le_rpow hle hα0.le
      _ = ENNReal.ofReal (C_time * Mv ^ α_exp) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hα0.le, ENNReal.ofReal_rpow_of_nonneg hMv_nn hα0.le,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hT.le _) hα0.le, ← Real.rpow_mul hT.le,
            show (1 / α_exp - 1 / r) * α_exp = 1 - α_exp / r by field_simp [hα0.ne', hr0.ne'],
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hMv_nn _), mul_comm]
  refine fun t ht ↦ ⟨hF_int.mono_set (Set.Ioo_subset_Ioo_right ht.2), ?_⟩
  rw [← Real.norm_eq_abs]
  exact (MeasureTheory.norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_set hF_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Set.Ioo_subset_Ioo_right ht.2).eventuallySubset).trans
      ((setIntegral_mono_ae_restrict hF_int.norm (hg_int.const_mul (C_sp * ε ^ δ))
        (hF_ae.mono fun s hs ↦ by simpa only [Real.norm_eq_abs])).trans
        (by rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left hg_int_bd
          (mul_nonneg hC_sp0.le (Real.rpow_nonneg hε0.le _))).trans_eq (by ring))))

/-! ### 4. Theorem 2: Sobolev Energy Conservation for 3D Euler -/

private lemma tendsto_integral_norm_sq_periodicMollify {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {u : Torus3 → Vec3} (hu2 : MemLp u 2 μT) :
    Tendsto (fun ε : ℝ ↦ ∫ z, ‖periodicMollify ρ ε u z‖ ^ 2 ∂μT)
      (𝓝[>] 0) (𝓝 (∫ z, ‖u z‖ ^ 2 ∂μT)) := by
  have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (tendsto_eLpNorm_periodicMollify_sub hρ one_le_two ENNReal.ofNat_ne_top hu2)
  dsimp only [Function.comp_def] at hcomp; rw [ENNReal.toReal_zero] at hcomp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa only [zero_mul] using hcomp.mul_const (2 * (eLpNorm u 2 μT).toReal))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have hm2 : MemLp (periodicMollify ρ ε u) 2 μT :=
    (isSmoothTorus_periodicMollify hρ hε0 (hu2.mono_exponent one_le_two)).memLp 2
  let dε : Torus3 → Vec3 := fun z ↦ periodicMollify ρ ε u z - u z
  let sε : Torus3 → ℝ := fun z ↦ ‖periodicMollify ρ ε u z‖ + ‖u z‖
  rw [Real.norm_eq_abs, ← integral_sub (hm2.integrable_norm_pow two_ne_zero)
    (hu2.integrable_norm_pow two_ne_zero)]
  have hcs : ‖∫ z, (‖periodicMollify ρ ε u z‖ ^ 2 - ‖u z‖ ^ 2) ∂μT‖ₑ ≤
      eLpNorm dε 2 μT * eLpNorm sε 2 μT := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun z ↦ ?_).trans
      ((lintegral_eNorm_le_eLpNorm_one (f := fun z ↦ ‖dε z‖ * sε z) (μ := μT)).trans ?_))
    · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_of_nonneg
        (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · simpa only [NNReal.coe_one, one_mul, ENNReal.coe_one] using
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := μT) (p := 2) (q := 2) (r := 1)
          (f := dε) (g := sε) (fun x y ↦ ‖x‖ * y) 1
          ((continuous_norm.comp continuous_fst).mul continuous_snd)
          (Eventually.of_forall fun z ↦ by
            rw [norm_mul, Real.norm_eq_abs, abs_norm, Real.norm_eq_abs,
              abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), NNReal.coe_one, one_mul])
          zero_lt_one
  have hsum_le : eLpNorm sε 2 μT ≤ 2 * eLpNorm u 2 μT := (eLpNorm_add_le one_le_two).trans
    ((add_le_add ((eLpNorm_norm _ hm2.aestronglyMeasurable).trans_le
      (eLpNorm_periodicMollify_le_self hρ hε0 hε1 one_le_two hu2.aestronglyMeasurable))
      (eLpNorm_norm _ hu2.aestronglyMeasurable).le).trans_eq (two_mul _).symm)
  have hne1 : eLpNorm dε 2 μT ≠ ∞ := (hm2.sub hu2).eLpNorm_lt_top.ne
  have hcs2 := hcs.trans (mul_le_mul_of_nonneg_left hsum_le bot_le)
  rw [← ENNReal.ofReal_toReal hne1,
    ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by simp) hu2.eLpNorm_lt_top.ne),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, Real.eNorm_eq_ofReal_abs] at hcs2
  simpa [ENNReal.toReal_mul] using (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).1 hcs2

/-- **Theorem 2 (`thm:2`) — Energy conservation in Sobolev spaces**:
every weak Euler solution `v ∈ L^r(0, T; W^{1,q}(𝕋³))` with `2 < q` and `5q / (5q - 6) < r`
conserves kinetic energy almost everywhere and admits a weakly continuous representative
`vtilde ∈ C_w([0, T]; H)` conserving kinetic energy at every `t ∈ [0, T]`. -/
theorem euler_energy_conservation_sobolev {T q r : ℝ} (hT : 0 < T) (hq : 2 < q)
    (hr : 5 * q / (5 * q - 6) < r) {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3}
    (hv : IsWeakEulerSolution T v₀ v)
    (hv_w1q : MemSpaceTimeW1p T (ENNReal.ofReal r) (ENNReal.ofReal q) v) :
    ConservesKineticEnergy T v₀ v ∧
      ∃ vtilde : ℝ → Torus3 → Vec3,
        vtilde 0 = v₀ ∧
        vtilde =ᵐ[volume.restrict (Set.Ioo 0 T)] v ∧
        (∀ ψ : Torus3 → Vec3, IsSmoothDivFree ψ →
          ContinuousOn (fun t ↦ ∫ z, ⟪vtilde t z, ψ z⟫_ℝ ∂μT) (Set.Icc 0 T)) ∧
        ConservesKineticEnergyEverywhere T v₀ vtilde := by
  classical
  obtain ⟨hv₀, hv_meas, ⟨C2, hv_bd⟩, _⟩ := isWeakEulerSolution_iff.1 hv
  obtain ⟨p, _, hp1, hp_half, hp_conj, hδ, hpr⟩ := exists_sobolev_holder_exponent hq hr
  let ρ : Vec3 → ℝ := canonicalMollifier; have hρ := isRadialMollifier_canonicalMollifier
  obtain ⟨C, _, hC⟩ := sobolev_commutator_spacetime_le hT hρ hq hp1 hp_half hp_conj hpr C2
  obtain ⟨vtilde, hvtilde0, hvtilde_df, hvtilde_ae, hvtilde_wcont, _, hvtilde_en⟩ :=
    exists_weaklyContinuous_euler_rep hT hv
  have hv_mem2 : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      MemLp (v s) 2 μT ∧ ∫ z, ‖v s z‖ ^ 2 ∂μT ≤ C2 := hv_bd.mono fun _ ⟨h1, h2⟩ ↦ ⟨h1.memLp, h2⟩
  have hvtilde_eq_en : ∀ t ∈ Set.Icc 0 T, ∫ z, ‖vtilde t z‖ ^ 2 ∂μT = ∫ z, ‖v₀ z‖ ^ 2 ∂μT := by
    intro t ht
    have hL_tend := (tendsto_const_nhds (x := (1 / 2 : ℝ)).mul
      (tendsto_integral_norm_sq_periodicMollify hρ (hvtilde_df t ht).memLp)).sub
      (tendsto_const_nhds (x := (1 / 2 : ℝ)).mul
        (tendsto_integral_norm_sq_periodicMollify hρ hv₀.memLp))
    let δ_eps : ℝ := 2 * q * (p - 1) / (p * (q - 2)) - 3 * (1 / q - (1 - 1 / p))
    have hrp : Tendsto (fun ε : ℝ ↦ ε ^ δ_eps) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (Real.continuousAt_rpow_const 0 δ_eps (Or.inr hδ.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.zero_rpow hδ.ne'] at h0
    have hL_zero : Tendsto (fun ε : ℝ ↦
        (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε (vtilde t) z‖ ^ 2 ∂μT -
          (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := C)).mul hrp).mul_const
          (spaceTimeW1pNorm T (ENNReal.ofReal r) (ENNReal.ofReal q) v ^
            (2 * q * (p - 1) / (p * (q - 2)) + 1)))
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      rw [sub_zero, hvtilde_en hρ hε0 hε1 ht, Real.norm_eq_abs]
      exact (hC hε0 hε1 hv_meas hv_mem2 hv_w1q t ht).2
    linarith [tendsto_nhds_unique hL_tend hL_zero]
  let vtilde' : ℝ → Torus3 → Vec3 := fun t ↦
    if t ∈ Set.Ioo 0 T ∧ vtilde t =ᵐ[μT] v t then v t else vtilde t
  have hvtilde'_ae_t (t : ℝ) : vtilde' t =ᵐ[μT] vtilde t := by
    dsimp only [vtilde']; split_ifs with h; exacts [h.2.symm, EventuallyEq.rfl]
  refine ⟨?_, vtilde', ?_, ?_, ?_, ?_⟩
  · rw [conservesKineticEnergy_iff]
    filter_upwards [hvtilde_ae, ae_restrict_mem measurableSet_Ioo] with t hvt ht
    exact (integral_congr_ae (hvt.symm.mono fun z hz ↦ by rw [hz])).trans
      (hvtilde_eq_en t (Set.Ioo_subset_Icc_self ht))
  · exact (ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl 0 h.1.1)).trans hvtilde0
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hvtilde_ae] with t ht hvt
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨ht, hvt⟩)
  · exact fun ψ hψ ↦ (hvtilde_wcont ψ hψ).congr fun t _ ↦
      integral_congr_ae ((hvtilde'_ae_t t).mono fun z hz ↦ congrArg (⟪·, ψ z⟫_ℝ) hz)
  · rw [conservesKineticEnergyEverywhere_iff]
    refine fun t ht ↦ ⟨memDivFreeH_iff.2 ?_, (integral_congr_ae ((hvtilde'_ae_t t).mono
      fun z hz ↦ congrArg (‖·‖ ^ 2) hz)).trans (hvtilde_eq_en t ht)⟩
    rcases memDivFreeH_iff.1 (hvtilde_df t ht) with ⟨hm2, hmem⟩
    have hm2' : MemLp (vtilde' t) 2 μT := hm2.ae_eq (hvtilde'_ae_t t).symm
    exact ⟨hm2', by
      rwa [Lp.ext (hm2'.coeFn_toLp.trans ((hvtilde'_ae_t t).trans hm2.coeFn_toLp.symm))]⟩

/-! ### 5. Non-Vacuity on the Stationary Shear Flow -/

private lemma continuous_prod_torus_of_continuous_lift {F : Type*} [TopologicalSpace F]
    {f : ℝ → Torus3 → F} (hf : Continuous fun p : ℝ × Vec3 ↦ f p.1 (toTorus3 p.2)) :
    Continuous fun p : ℝ × Torus3 ↦ f p.1 p.2 := by
  rw [continuous_iff_continuousAt]; intro ⟨t₀, z₀⟩
  have hp0 : principalLift (0 : Torus3) = 0 := by
    rw [← principalLift_toTorus3_of_norm_lt_pi (y := 0) (by simpa using Real.pi_pos), map_zero]
  have harg : ContinuousAt
      (fun p : ℝ × Torus3 ↦ (p.1, principalLift z₀ + principalLift (p.2 - z₀))) (t₀, z₀) := by
    refine continuousAt_fst.prodMk (continuousAt_const.add (Metric.continuousAt_iff.2 fun η hη ↦
      ⟨η / (2 * Real.pi * Real.sqrt 3 + 1), div_pos hη (by positivity), fun p hp ↦ ?_⟩))
    rw [sub_self, hp0, dist_zero_right]
    have hd : ‖p.2 - z₀‖ < η / (2 * Real.pi * Real.sqrt 3 + 1) := by
      simpa [Prod.dist_eq, dist_eq_norm] using (max_lt_iff.1 (Metric.mem_ball.1 hp)).2
    calc ‖principalLift (p.2 - z₀)‖ ≤ (2 * Real.pi * Real.sqrt 3 + 1) * ‖p.2 - z₀‖ :=
          (norm_principalLift_le _).trans (by gcongr; linarith)
      _ < _ := (mul_lt_mul_of_pos_left hd (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
  exact ((hf.continuousAt (x := (t₀, principalLift z₀))).comp_of_eq harg (by simp [hp0])).congr
    (Eventually.of_forall fun p ↦ by simp [map_add, toTorus3_principalLift])

/-- The stationary shear field `fun _ z ↦ shearVec3 z` is a weak Euler solution on `(0, T)`. -/
theorem isWeakEulerSolution_const_shearVec3 {T : ℝ} (hT : 0 < T) :
    IsWeakEulerSolution T shearVec3 (fun _ z ↦ shearVec3 z) := by
  have hsh := isSmoothDivFree_shearVec3; have hsh_sm := (isSmoothDivFree_iff.1 hsh).1
  rw [isWeakEulerSolution_iff]
  refine ⟨hsh.memDivFreeH, (hsh_sm.continuous.comp continuous_snd).aestronglyMeasurable,
    ⟨∫ z, ‖shearVec3 z‖ ^ 2 ∂μT, Eventually.of_forall fun _ ↦ ⟨hsh.memDivFreeH, le_rfl⟩⟩,
    fun φ hφ ↦ ?_⟩
  obtain ⟨hφ_sm, ⟨T', hT'_lt, hφ_zero⟩, _⟩ := isTestFieldT_iff.1 hφ
  have hderiv_lift (t : ℝ) (x : Vec3) : deriv (fun s ↦ φ s (toTorus3 x)) t =
      fderiv ℝ (fun q : ℝ × Vec3 ↦ φ q.1 (toTorus3 q.2)) (t, x) (1, 0) :=
    (((hφ_sm.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
      (show HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : Vec3)) t from
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
  have hd_cont : Continuous (fun p : ℝ × Torus3 ↦ deriv (fun s ↦ φ s p.2) p.1) := by
    refine continuous_prod_torus_of_continuous_lift (f := fun t z ↦ deriv (fun s ↦ φ s z) t) ?_
    simp_rw [hderiv_lift]
    exact (ContinuousLinearMap.apply ℝ Vec3 (1, 0)).continuous.comp
      (hφ_sm.continuous_fderiv (by simp))
  have hout_sm : IsSmoothTorus (fun z ↦ outerVec3 (shearVec3 z) (shearVec3 z)) := by
    rw [isSmoothTorus_iff, show periodicLift (fun z ↦ outerVec3 (shearVec3 z) (shearVec3 z)) =
      fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
        periodicLift (fun w ↦ shearVec3 w p.1) x * periodicLift (fun w ↦ shearVec3 w p.2) x by
          ext x ⟨i, j⟩; simp [periodicLift_apply]]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.2 fun p ↦
        (isSmoothTorus_iff.1 (hsh_sm.coord p.1)).mul (isSmoothTorus_iff.1 (hsh_sm.coord p.2)))
  have hmat_div (z : Torus3) :
      torusMatDiv (fun w ↦ outerVec3 (shearVec3 w) (shearVec3 w)) z = 0 := by
    obtain ⟨x, rfl⟩ : ∃ x : Vec3, toTorus3 x = z := ⟨principalLift z, toTorus3_principalLift z⟩
    ext i; rw [torusMatDiv_apply, PiLp.zero_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [torusPartialDeriv_periodicLift,
      show periodicLift (fun w ↦ outerVec3 (shearVec3 w) (shearVec3 w) (i, j)) =
        fun y : Vec3 ↦ (periodicLift shearVec3 y i) * (periodicLift shearVec3 y j) by
          ext y; simp [periodicLift_apply]]
    simp_rw [periodicLift_shearVec3]
    by_cases hij : i = 1 ∧ j = 1
    · rcases hij with ⟨rfl, rfl⟩
      let L : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
      have hss := ((EuclideanSpace.proj (𝕜 := ℝ) ((1 : Fin 3), (1 : Fin 3))).contDiff.comp
        (isSmoothTorus_iff.1 hout_sm)).differentiable (by simp)
      have hd : DifferentiableAt ℝ (fun s ↦ Real.sin s * Real.sin s) (L x) := by
        rw [show (fun s : ℝ ↦ Real.sin s * Real.sin s) = (fun y : Vec3 ↦
            (periodicLift (fun w ↦ outerVec3 (shearVec3 w) (shearVec3 w)) y) (1, 1)) ∘
            (fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) by
          ext s; simp only [Function.comp_apply, periodicLift_apply, outerVec3_apply]
          rw [← periodicLift_apply shearVec3, periodicLift_shearVec3]; simp]
        exact (hss _).comp (L x)
          (differentiableAt_id.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      change fderiv ℝ ((fun s ↦ Real.sin s * Real.sin s) ∘ L) x (EuclideanSpace.single 1 1) = 0
      rw [(hd.hasFDerivAt.comp x L.hasFDerivAt).fderiv]; simp [L]
    · fin_cases i <;> fin_cases j <;> (try exact absurd ⟨rfl, rfl⟩ hij) <;> simp
  have hφt_sm (t : ℝ) : IsSmoothTorus (φ t) := by
    rw [isSmoothTorus_iff, show periodicLift (φ t) =
      fun x ↦ (fun p : ℝ × Vec3 ↦ φ p.1 (toTorus3 p.2)) (t, x) from
        funext fun x ↦ periodicLift_apply _ _]
    exact hφ_sm.comp (contDiff_const.prodMk contDiff_id)
  have htime_eq (t : ℝ) :
      ∫ z, (⟪shearVec3 z, deriv (fun s ↦ φ s z) t⟫_ℝ +
        ⟪outerVec3 (shearVec3 z) (shearVec3 z), torusSpatialGrad (φ t) z⟫_ℝ) ∂μT =
        ∫ z, ⟪shearVec3 z, deriv (fun s ↦ φ s z) t⟫_ℝ ∂μT := by
    rw [integral_add
        ((hsh_sm.continuous.inner (hd_cont.comp (continuous_const.prodMk continuous_id))
          ).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hout_sm.continuous.inner (hφt_sm t).spatialGrad.continuous
          ).integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_inner_torusSpatialGrad_eq_neg_torusMatDiv hout_sm (hφt_sm t)]
    simp_rw [hmat_div, inner_zero_left, integral_zero, neg_zero, add_zero]
  simp_rw [htime_eq]
  have hint_prod : Integrable (fun p : ℝ × Torus3 ↦ ⟪shearVec3 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) := by
    have hcont := (hsh_sm.continuous.comp continuous_snd).inner (𝕜 := ℝ) hd_cont
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      hcont.continuousOn
    have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    exact (integrable_const M).mono' hcont.aestronglyMeasurable
      ((MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioo)).mono fun p hp ↦
          hM p ⟨Set.Ioo_subset_Icc_self hp, Set.mem_univ _⟩)
  rw [integral_integral_swap hint_prod]
  have hftc (z : Torus3) :
      ∫ t in Set.Ioo 0 T, ⟪shearVec3 z, deriv (fun s ↦ φ s z) t⟫_ℝ = - ⟪shearVec3 z, φ 0 z⟫_ℝ := by
    have hφz : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s ↦ φ s z) := by
      rw [show (fun s ↦ φ s z) = fun s ↦ (fun q : ℝ × Vec3 ↦ φ q.1 (toTorus3 q.2))
        (s, principalLift z) from funext fun s ↦ by simp [toTorus3_principalLift]]
      exact hφ_sm.comp (contDiff_id.prodMk contDiff_const)
    let Lz : Vec3 →L[ℝ] ℝ := innerSL ℝ (shearVec3 z)
    have hint_iv := (hφz.continuous_deriv (by simp)).intervalIntegrable (μ := volume) 0 T
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    change (∫ t in (0 : ℝ)..T, Lz (deriv (fun s ↦ φ s z) t)) = - ⟪shearVec3 z, φ 0 z⟫_ℝ
    rw [Lz.intervalIntegral_comp_comm hint_iv, intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ hφz.differentiable (by simp) t) hint_iv, hφ_zero T hT'_lt.le z, zero_sub, map_neg]
    rfl
  simp_rw [hftc, integral_neg]

/-- The stationary shear field `fun _ z ↦ shearVec3 z` lies in
`L^r(0, T; W^{1,q}(𝕋³))` for all `0 < T` and `1 ≤ q, r`. -/
theorem memSpaceTimeW1p_const_shearVec3 {T q r : ℝ} (_hT : 0 < T) (_hq : 1 ≤ q) (_hr : 1 ≤ r) :
    MemSpaceTimeW1p T (ENNReal.ofReal r) (ENNReal.ofReal q) (fun _ z ↦ shearVec3 z) := by
  have hsh_sm := (isSmoothDivFree_iff.1 isSmoothDivFree_shearVec3).1
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  exact memSpaceTimeW1p_iff.2 ⟨(hsh_sm.continuous.comp continuous_snd).aestronglyMeasurable,
    Eventually.of_forall fun _ ↦ memTorusW1p_iff.2 ⟨hsh_sm.memLp _, torusSpatialGrad shearVec3,
      hsh_sm.hasTorusWeakGrad, hsh_sm.spatialGrad.memLp _⟩, memLp_const _⟩

/-- Non-vacuity witness for Theorem 2 (`thm:2`) on the stationary shear flow
`fun _ z ↦ shearVec3 z` with `T = 1`, `q = 3`, and `r = 2`. -/
theorem euler_energy_conservation_sobolev_shearVec3 :
    IsWeakEulerSolution 1 shearVec3 (fun _ z ↦ shearVec3 z) ∧
    MemSpaceTimeW1p 1 (ENNReal.ofReal 2) (ENNReal.ofReal 3) (fun _ z ↦ shearVec3 z) ∧
    ConservesKineticEnergy 1 shearVec3 (fun _ z ↦ shearVec3 z) ∧
    ∃ vtilde : ℝ → Torus3 → Vec3,
      vtilde 0 = shearVec3 ∧
      vtilde =ᵐ[volume.restrict (Set.Ioo 0 1)] (fun _ z ↦ shearVec3 z) ∧
      (∀ ψ : Torus3 → Vec3, IsSmoothDivFree ψ →
        ContinuousOn (fun t ↦ ∫ z, ⟪vtilde t z, ψ z⟫_ℝ ∂μT) (Set.Icc 0 1)) ∧
      ConservesKineticEnergyEverywhere 1 shearVec3 vtilde :=
  let hwe := isWeakEulerSolution_const_shearVec3 zero_lt_one
  let hw1p := memSpaceTimeW1p_const_shearVec3 (T := 1) (q := 3) (r := 2)
    zero_lt_one (by norm_num) (by norm_num)
  ⟨hwe, hw1p, euler_energy_conservation_sobolev zero_lt_one (by norm_num : (2 : ℝ) < 3)
    (by norm_num : 5 * (3 : ℝ) / (5 * 3 - 6) < 2) hwe hw1p⟩

end Papers.arxiv_2307_04410

end
