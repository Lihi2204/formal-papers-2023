/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, Raymond Cheng, Christopher
   Felder, "Optimal Polynomial Approximants in $H^p$", arXiv:2305.16068,
   https://arxiv.org/abs/2305.16068. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16068.CentnerBounds

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# $\phi$-Interpolation and Homogeneous Polynomial Inequalities for OPA Root Bounds

This module formalizes the two auxiliary lemmas from Section 6 (`OPAs_ACT_I_FINAL.tex:1160-1256`)
of Raymond Centner, Raymond Cheng, and Christopher Felder, *Optimal Polynomial Approximants
in $H^p$* (`arXiv:2305.16068`), under standard Lean axioms, together with boundary evaluation
helpers:

1. **Auxiliary function $\phi = |f|^{2/(p-2)}$ and $\|\phi\|_{p-2}$**: `opaPhi`, `opaPhiNorm`,
   `opaPhi_def`, `opaPhiNorm_def`, `opaPhi_nonneg`, `opaPhiNorm_nonneg`,
   `opaPhiNorm_rpow_sub_two_eq_integral_sq`, `opaPhiNorm_le_one`, and
   `integral_boundaryLp_zero_eq_eval_zero`.
2. **Lemma (`\label{keyobs}`, `OPAs_ACT_I_FINAL.tex:1160-1197`)**: `integral_norm_rpow_le_phi`,
   `integral_norm_pow_le_phi`, and `integral_norm_mul_pow_le_phi`.
3. **Lemma (`\label{elemfact}`, `OPAs_ACT_I_FINAL.tex:1201-1242`)**: `poly_ineq_le_const_mul`
   and `exists_const_mul_ge_of_poly_ineq`.
-/

public section

noncomputable section

open Complex Complex.DiskHardySpace Filter MeasureTheory Metric NormedSpace PolydiscHardyCore
  Polynomial Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2305_16068

/-! ### Auxiliary Function $\phi = |f|^{2/(p-2)}$ and Interpolation Lemma (`\label{keyobs}`) -/

/-- Auxiliary boundary function $\phi(\theta) = |f(e^{i\theta})|^{2/(p-2)}$ used in Lemma
`\label{keyobs}` (`OPAs_ACT_I_FINAL.tex:1165`). -/
def opaPhi (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) (θ : AddCircle (1 : ℝ)) : ℝ :=
  ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 / (p - 2))

/-- Definitional formula for `opaPhi`. -/
theorem opaPhi_def (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) (θ : AddCircle (1 : ℝ)) :
    opaPhi p f θ = ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 / (p - 2)) := by
  unfold opaPhi; rfl

/-- Auxiliary $L^{p-2}(\mathbb{T})$ quantity
$\|\phi\|_{p-2} = (\int_{\mathbb{T}} \phi^{p-2}\,dm)^{1/(p-2)}$ (`OPAs_ACT_I_FINAL.tex:1163`). -/
def opaPhiNorm (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) : ℝ :=
  (∫ θ, opaPhi p f θ ^ (p - 2) ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / (p - 2))

/-- Definitional formula for `opaPhiNorm`. -/
theorem opaPhiNorm_def (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    opaPhiNorm p f =
      (∫ θ, opaPhi p f θ ^ (p - 2) ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / (p - 2)) := by
  unfold opaPhiNorm; rfl

section KeyObsSection

variable {p : ℝ} [Fact (1 ≤ p)]

theorem opaPhi_nonneg (f : DiskHardySpace p) (θ : AddCircle (1 : ℝ)) :
    0 ≤ opaPhi p f θ :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem opaPhiNorm_nonneg (f : DiskHardySpace p) : 0 ≤ opaPhiNorm p f :=
  Real.rpow_nonneg (integral_nonneg fun θ ↦ Real.rpow_nonneg (opaPhi_nonneg f θ) _) _

/-- Mean value property on the boundary: `∫ θ, (boundaryLp p f θ) ∂unitCircleMeasure = f 0`. -/
theorem integral_boundaryLp_zero_eq_eval_zero (f : DiskHardySpace p) :
    ∫ θ, (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ ∂PolydiscHardyCore.unitCircleMeasure = f 0 := by
  have h := integral_boundaryLp_mul_star_fourier p 0 f
  have h0 : ∀ θ : AddCircle (1 : ℝ), ((fourier (T := 1) ((0 : ℕ) : ℤ) θ : ℂ)) = 1 := fun θ ↦ by
    rw [← circleChar_pow 0 θ, pow_zero]
  simp_rw [h0, star_one, mul_one] at h
  simpa only [taylorCoeffCLM_eq_iteratedDeriv, iteratedDeriv_zero, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_mul] using h

theorem opaPhiNorm_rpow_sub_two_eq_integral_sq (hp2 : 2 < p) (f : DiskHardySpace p) :
    opaPhiNorm p f ^ (p - 2) =
      ∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ)
        ∂PolydiscHardyCore.unitCircleMeasure := by
  have hp2_pos : 0 < p - 2 := sub_pos.mpr hp2
  have hpoint : ∀ θ : AddCircle (1 : ℝ),
      opaPhi p f θ ^ (p - 2) = ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) := fun θ ↦ by
    rw [opaPhi_def, ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ 2 hp2_pos.ne', Real.rpow_two]
  simp_rw [opaPhiNorm_def, hpoint]
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _), one_div_mul_cancel hp2_pos.ne',
    Real.rpow_one]

/-- Integrability of `‖boundaryLp p f θ‖ ^ k` on `𝕋` for `0 < k ≤ p`. -/
theorem integrable_norm_boundaryLp_rpow {k : ℝ} (hk0 : 0 < k) (hkp : k ≤ p)
    (f : DiskHardySpace p) :
    Integrable (fun θ ↦ ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k)
      PolydiscHardyCore.unitCircleMeasure := by
  have hmem : MemLp (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal k)
      PolydiscHardyCore.unitCircleMeasure :=
    (Lp.memLp (boundaryLp p f)).mono_exponent (ENNReal.ofReal_le_ofReal hkp)
  simpa [ENNReal.toReal_ofReal hk0.le] using
    hmem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hk0) ENNReal.ofReal_ne_top

/-- Exact `L^p` boundary eNorm integral
`∫⁻ θ, ‖boundaryLp p f θ‖ₑ ^ p = ENNReal.ofReal (‖f‖ ^ p)`. -/
theorem lintegral_enorm_boundaryLp_rpow_eq_ofReal (f : DiskHardySpace p) :
    ∫⁻ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ p ∂PolydiscHardyCore.unitCircleMeasure =
      ENNReal.ofReal (‖f‖ ^ p) := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hp_ne : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have h1 : ENNReal.ofReal ‖f‖ =
      (∫⁻ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) := by
    rw [← (boundaryLp p).norm_map f, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable (boundaryLp p f)),
      ENNReal.toReal_ofReal hp0.le]
  have h2 := congrArg (fun x : ℝ≥0∞ ↦ x ^ p) h1
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h2
  exact h2.symm

/-- Exact `L^p` boundary integral `∫ θ, ‖boundaryLp p f θ‖ ^ p = ‖f‖ ^ p`. -/
theorem integral_norm_boundaryLp_rpow_eq_norm_rpow (f : DiskHardySpace p) :
    ∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure =
      ‖f‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have hint := integrable_norm_boundaryLp_rpow hp0 le_rfl f
  have h1 := ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have h2 : ∫⁻ θ, ENNReal.ofReal (‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p)
      ∂PolydiscHardyCore.unitCircleMeasure = ENNReal.ofReal (‖f‖ ^ p) := by
    rw [← lintegral_enorm_boundaryLp_rpow_eq_ofReal f]
    refine lintegral_congr fun θ ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  rw [h2] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)).mp h1

private lemma lintegral_enorm_rpow_eq_ofReal_integral {k : ℝ} (hk0 : 0 < k) (hkp : k ≤ p)
    (f : DiskHardySpace p) :
    ∫⁻ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ k ∂PolydiscHardyCore.unitCircleMeasure =
      ENNReal.ofReal (∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k
        ∂PolydiscHardyCore.unitCircleMeasure) := by
  have hint := integrable_norm_boundaryLp_rpow hk0 hkp f
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  refine lintegral_congr fun θ ↦ ?_
  symm
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hk0.le, ofReal_norm]

/-- **Lemma (`\label{keyobs}`, `OPAs_ACT_I_FINAL.tex:1160-1197`)**: for `2 < p`, `2 ≤ k ≤ p`, and
`‖f‖ = 1`, we have $\int_{\mathbb{T}} |f|^k\,dm \le \|\phi\|_{p-2}^{p-k}$. -/
theorem integral_norm_rpow_le_phi (hp2 : 2 < p) {k : ℝ} (hk2 : 2 ≤ k) (hkp : k ≤ p)
    {f : DiskHardySpace p} (hf1 : ‖f‖ = 1) :
    ∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k ∂PolydiscHardyCore.unitCircleMeasure ≤
      opaPhiNorm p f ^ (p - k) := by
  have hp2_pos : 0 < p - 2 := sub_pos.mpr hp2
  rcases hk2.eq_or_lt with rfl | hk2_lt
  · simpa [Real.rpow_two] using (opaPhiNorm_rpow_sub_two_eq_integral_sq hp2 f).symm.le
  rcases hkp.eq_or_lt with rfl | hkp_lt
  · rw [integral_norm_boundaryLp_rpow_eq_norm_rpow f, hf1, Real.one_rpow, sub_self, Real.rpow_zero]
  have hpk_pos : 0 < p - k := sub_pos.mpr hkp_lt
  have hk2_pos : 0 < k - 2 := sub_pos.mpr hk2_lt
  set q₁ : ℝ := (p - 2) / (p - k)
  set q₂ : ℝ := (p - 2) / (k - 2)
  have hconj : q₁.HolderConjugate q₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hpk_pos).mpr (by linarith), ?_⟩
    dsimp [q₁, q₂]; field_simp [hp2_pos.ne', hpk_pos.ne', hk2_pos.ne']; ring
  set a : ℝ := 2 * (p - k) / (p - 2)
  set b : ℝ := p * (k - 2) / (p - 2)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hab : a + b = k := by dsimp [a, b]; field_simp [hp2_pos.ne']; ring
  have haq₁ : a * q₁ = 2 := by dsimp [a, q₁]; field_simp [hp2_pos.ne', hpk_pos.ne']
  have hbq₂ : b * q₂ = p := by dsimp [b, q₂]; field_simp [hp2_pos.ne', hk2_pos.ne']
  have hk0 : 0 < k := by linarith
  have hv_meas : AEMeasurable (fun θ ↦ ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ)
      PolydiscHardyCore.unitCircleMeasure :=
    (Lp.aestronglyMeasurable (boundaryLp p f)).eNorm
  have hsplit : ∀ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ k =
      ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ a *
      ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ b := fun θ ↦ by
    rw [← hab, ENNReal.rpow_add_of_nonneg a b ha_pos.le hb_pos.le]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq PolydiscHardyCore.unitCircleMeasure hconj
    (hv_meas.pow_const a) (hv_meas.pow_const b)
  simp only [Pi.mul_apply] at hhold
  have hlhs : ∫⁻ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ a *
      ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ b ∂PolydiscHardyCore.unitCircleMeasure =
      ENNReal.ofReal (∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k
        ∂PolydiscHardyCore.unitCircleMeasure) := by
    rw [← lintegral_enorm_rpow_eq_ofReal_integral hk0 hkp f]
    exact lintegral_congr fun θ ↦ (hsplit θ).symm
  have hrhs1 : ∫⁻ θ, (‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ a) ^ q₁
      ∂PolydiscHardyCore.unitCircleMeasure =
      ENNReal.ofReal (∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℝ)
        ∂PolydiscHardyCore.unitCircleMeasure) := by
    rw [← lintegral_enorm_rpow_eq_ofReal_integral zero_lt_two hp2.le f]
    exact lintegral_congr fun θ ↦ by rw [← ENNReal.rpow_mul, haq₁]
  have hrhs2 : ∫⁻ θ, (‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ b) ^ q₂
      ∂PolydiscHardyCore.unitCircleMeasure = 1 := by
    have h := lintegral_enorm_boundaryLp_rpow_eq_ofReal f
    rw [hf1, Real.one_rpow, ENNReal.ofReal_one] at h
    rw [← h]
    exact lintegral_congr fun θ ↦ by rw [← ENNReal.rpow_mul, hbq₂]
  rw [hlhs, hrhs1, hrhs2, ENNReal.one_rpow, mul_one, one_div] at hhold
  have hint2_nn : 0 ≤ ∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℝ)
      ∂PolydiscHardyCore.unitCircleMeasure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h1q₁_nn : 0 ≤ q₁⁻¹ := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hint2_nn h1q₁_nn] at hhold
  have hreal := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hint2_nn _)).mp hhold
  have hphi_eq : (∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℝ)
      ∂PolydiscHardyCore.unitCircleMeasure) ^ q₁⁻¹ = opaPhiNorm p f ^ (p - k) := by
    have hsq := opaPhiNorm_rpow_sub_two_eq_integral_sq hp2 f
    simp_rw [← Real.rpow_two] at hsq
    rw [← hsq, ← Real.rpow_mul (opaPhiNorm_nonneg f)]
    congr 1; dsimp [q₁]; field_simp [hp2_pos.ne', hpk_pos.ne']
  exact hreal.trans_eq hphi_eq

/-- Natural-exponent form of Lemma `\label{keyobs}`. -/
theorem integral_norm_pow_le_phi (hp2 : 2 < p) {k : ℕ} (hk2 : 2 ≤ k) (hkp : (k : ℝ) ≤ p)
    {f : DiskHardySpace p} (hf1 : ‖f‖ = 1) :
    ∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k ∂PolydiscHardyCore.unitCircleMeasure ≤
      opaPhiNorm p f ^ (p - (k : ℝ)) := by
  simpa only [Real.rpow_natCast] using
    integral_norm_rpow_le_phi hp2 (by exact_mod_cast hk2) hkp hf1

/-- Weighted product estimate $\int_{\mathbb{T}} |f|^j |Q f|^k\,dm \le (|a|(1+|w|))^k
\|\phi\|_{p-2}^{p-j-k}$ for $Q(z) = a(z - w)$ (`OPAs_ACT_I_FINAL.tex:1250`). -/
theorem integral_norm_mul_pow_le_phi (hp2 : 2 < p) {j k : ℕ} (hjk2 : 2 ≤ j + k)
    (hjkp : ((j + k : ℕ) : ℝ) ≤ p) {f : DiskHardySpace p} (hf1 : ‖f‖ = 1) (a w : ℂ) :
    ∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ j *
        ‖(boundaryLp p (polyMulHardy p f (C a * (X - C w))) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k
        ∂PolydiscHardyCore.unitCircleMeasure ≤
      (‖a‖ * (1 + ‖w‖)) ^ k * opaPhiNorm p f ^ (p - (j : ℝ) - (k : ℝ)) := by
  set Q : ℂ[X] := C a * (X - C w)
  have hQ_bd : ∀ θ : AddCircle (1 : ℝ), ‖Q.eval (circleChar θ)‖ ≤ ‖a‖ * (1 + ‖w‖) := fun θ ↦ by
    simp only [Q, eval_mul, eval_sub, eval_C, eval_X, norm_mul]
    have hsub : ‖circleChar θ - w‖ ≤ 1 + ‖w‖ := by
      simpa [norm_circleChar] using norm_sub_le (circleChar θ) w
    exact mul_le_mul_of_nonneg_left hsub (norm_nonneg a)
  have hjk0 : (0 : ℝ) < (j + k : ℕ) := by exact_mod_cast (show 0 < j + k by omega)
  have hint_jk : Integrable (fun θ ↦ ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (j + k))
      PolydiscHardyCore.unitCircleMeasure := by
    simpa only [Real.rpow_natCast] using integrable_norm_boundaryLp_rpow hjk0 hjkp f
  have hmeas_lhs : AEStronglyMeasurable (fun θ ↦
      ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ j *
      ‖(boundaryLp p (polyMulHardy p f Q) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k)
      PolydiscHardyCore.unitCircleMeasure :=
    ((Lp.aestronglyMeasurable (boundaryLp p f)).norm.pow j).mul
      ((Lp.aestronglyMeasurable (boundaryLp p (polyMulHardy p f Q))).norm.pow k)
  have hae_le : (fun θ ↦ ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ j *
        ‖(boundaryLp p (polyMulHardy p f Q) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k) ≤ᵐ[
        PolydiscHardyCore.unitCircleMeasure]
      fun θ ↦ (‖a‖ * (1 + ‖w‖)) ^ k *
        ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (j + k) := by
    filter_upwards [boundaryLp_polyMulHardy_ae_eq f Q] with θ hθ
    rw [hθ, norm_mul, mul_pow]
    calc ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ j *
            (‖Q.eval (circleChar θ)‖ ^ k * ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k)
        = ‖Q.eval (circleChar θ)‖ ^ k *
            ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (j + k) := by
          rw [pow_add]; ring
      _ ≤ (‖a‖ * (1 + ‖w‖)) ^ k * ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (j + k) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hQ_bd θ) k)
            (pow_nonneg (norm_nonneg _) _)
  have hint_lhs : Integrable (fun θ ↦ ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ j *
      ‖(boundaryLp p (polyMulHardy p f Q) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k)
      PolydiscHardyCore.unitCircleMeasure :=
    (hint_jk.const_mul ((‖a‖ * (1 + ‖w‖)) ^ k)).mono' hmeas_lhs (by
      filter_upwards [hae_le] with θ hθ
      rwa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
        (pow_nonneg (norm_nonneg _) _))])
  calc ∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ j *
          ‖(boundaryLp p (polyMulHardy p f Q) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ k
          ∂PolydiscHardyCore.unitCircleMeasure
      ≤ ∫ θ, (‖a‖ * (1 + ‖w‖)) ^ k *
          ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (j + k)
          ∂PolydiscHardyCore.unitCircleMeasure :=
        integral_mono_ae hint_lhs (hint_jk.const_mul _) hae_le
    _ = (‖a‖ * (1 + ‖w‖)) ^ k *
          ∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (j + k)
            ∂PolydiscHardyCore.unitCircleMeasure :=
        integral_const_mul _ _
    _ ≤ (‖a‖ * (1 + ‖w‖)) ^ k * opaPhiNorm p f ^ (p - (j : ℝ) - (k : ℝ)) := by
        have hkey := integral_norm_pow_le_phi hp2 hjk2 hjkp hf1
        rw [Nat.cast_add, sub_add_eq_sub_sub] at hkey
        exact mul_le_mul_of_nonneg_left hkey (pow_nonneg (by positivity) _)

/-- For `2 < p` and `‖f‖ = 1`, we have $\|\phi\|_{p-2} \le 1$. -/
theorem opaPhiNorm_le_one (hp2 : 2 < p) {f : DiskHardySpace p} (hf1 : ‖f‖ = 1) :
    opaPhiNorm p f ≤ 1 := by
  have hp2_pos : 0 < p - 2 := sub_pos.mpr hp2
  have hle : eLpNorm (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal 2)
      PolydiscHardyCore.unitCircleMeasure ≤
      eLpNorm (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal p)
        PolydiscHardyCore.unitCircleMeasure :=
    eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp2.le)
  have hnorm_p : eLpNorm (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal p)
      PolydiscHardyCore.unitCircleMeasure = 1 := by
    have h1 := lintegral_enorm_boundaryLp_rpow_eq_ofReal f
    have hp0 : 0 < p := by linarith
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable (boundaryLp p f)),
      ENNReal.toReal_ofReal hp0.le, h1, hf1, Real.one_rpow, ENNReal.ofReal_one, ENNReal.one_rpow]
  rw [hnorm_p, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr zero_lt_two)
    ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable (boundaryLp p f)),
    ENNReal.toReal_ofReal zero_le_two,
    lintegral_enorm_rpow_eq_ofReal_integral zero_lt_two hp2.le f] at hle
  have hint2_nn : 0 ≤ ∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℝ)
      ∂PolydiscHardyCore.unitCircleMeasure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.ofReal_rpow_of_nonneg hint2_nn (by positivity), ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle
  have hint2_le : ∫ θ, ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ)
      ∂PolydiscHardyCore.unitCircleMeasure ≤ 1 := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hint2_nn _) hle zero_le_two
    rw [← Real.rpow_mul hint2_nn, one_div_mul_cancel two_ne_zero, Real.rpow_one, Real.one_rpow] at h
    simpa only [Real.rpow_two] using h
  rw [← opaPhiNorm_rpow_sub_two_eq_integral_sq hp2 f] at hint2_le
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (opaPhiNorm_nonneg f) _) hint2_le
    (one_div_nonneg.mpr hp2_pos.le)
  rwa [← Real.rpow_mul (opaPhiNorm_nonneg f), mul_one_div_cancel hp2_pos.ne', Real.rpow_one,
    Real.one_rpow] at h

end KeyObsSection

/-! ### Elementary Homogeneous Polynomial Inequality (`\label{elemfact}`) -/

/-- Pointwise homogeneous polynomial inequality: if `n ≥ 1`, `c : Fin n → ℝ` is nonnegative,
`0 ≤ x`, `0 ≤ y`, and `y ^ n ≤ ∑ j, c j * x ^ (n - j) * y ^ j`, then
`y ≤ max 1 (∑ j, c j) * x`. -/
theorem poly_ineq_le_const_mul {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℝ} (hc : ∀ j, 0 ≤ c j)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y ^ n ≤ ∑ j : Fin n, c j * x ^ (n - j.1) * y ^ j.1) :
    y ≤ max 1 (∑ j : Fin n, c j) * x := by
  rcases le_or_gt y x with hle | hlt
  · calc y ≤ 1 * x := by linarith
      _ ≤ max 1 (∑ j : Fin n, c j) * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  · have hy_pos : 0 < y := hx.trans_lt hlt
    have hsum : ∑ j : Fin n, c j * x ^ (n - j.1) * y ^ j.1 ≤
        (∑ j : Fin n, c j) * (x * y ^ (n - 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj1 : 1 ≤ n - j.1 := Nat.sub_pos_of_lt j.2
      have hexp : n - j.1 - 1 + j.1 = n - 1 := by omega
      have hterm : x ^ (n - j.1) * y ^ j.1 ≤ x * y ^ (n - 1) := by
        calc x ^ (n - j.1) * y ^ j.1
            = x * (x ^ (n - j.1 - 1) * y ^ j.1) := by
              rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj1]
          _ ≤ x * (y ^ (n - j.1 - 1) * y ^ j.1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hlt.le _) (pow_nonneg hy _)) hx
          _ = x * y ^ (n - 1) := by rw [← pow_add, hexp]
      calc c j * x ^ (n - j.1) * y ^ j.1 = c j * (x ^ (n - j.1) * y ^ j.1) := mul_assoc _ _ _
        _ ≤ c j * (x * y ^ (n - 1)) := mul_le_mul_of_nonneg_left hterm (hc j)
    have hyn : y * y ^ (n - 1) ≤ ((∑ j : Fin n, c j) * x) * y ^ (n - 1) := by
      calc y * y ^ (n - 1) = y ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
        _ ≤ (∑ j : Fin n, c j) * (x * y ^ (n - 1)) := h.trans hsum
        _ = ((∑ j : Fin n, c j) * x) * y ^ (n - 1) := by ring
    have hy_le : y ≤ (∑ j : Fin n, c j) * x :=
      le_of_mul_le_mul_right hyn (pow_pos hy_pos (n - 1))
    exact hy_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)

/-- **Lemma (`\label{elemfact}`, `OPAs_ACT_I_FINAL.tex:1201-1242`)**: if positive sequences
`x, y : ℕ → ℝ` satisfy $y_k^n \le \sum_{j=0}^{n-1} c_j x_k^{n-j} y_k^j$ with $c_0 > 0$ and
$c_j \ge 0$, then there exists $C > 0$ such that $y_k \le C x_k$ for all $k$. -/
theorem exists_const_mul_ge_of_poly_ineq {n : ℕ} (hn : 1 ≤ n) {x y : ℕ → ℝ}
    (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k) {c : Fin n → ℝ}
    (hc0 : 0 < c ⟨0, hn⟩) (hc : ∀ j, 0 ≤ c j)
    (h : ∀ k, y k ^ n ≤ ∑ j : Fin n, c j * x k ^ (n - j.1) * y k ^ j.1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, y k ≤ C * x k := by
  set S : ℝ := ∑ j : Fin n, c j
  have hS_pos : 0 < S :=
    lt_of_lt_of_le hc0 (Finset.single_le_sum (fun j _ ↦ hc j) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  refine ⟨S ^ (1 / (n : ℝ)) + S, by positivity, fun k ↦ ?_⟩
  have hxk := hx k
  have hyk := hy k
  rcases le_or_gt (y k) (x k) with hle | hlt
  · have hsum : ∑ j : Fin n, c j * x k ^ (n - j.1) * y k ^ j.1 ≤ S * x k ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hterm : x k ^ (n - j.1) * y k ^ j.1 ≤ x k ^ n := by
        calc x k ^ (n - j.1) * y k ^ j.1
            ≤ x k ^ (n - j.1) * x k ^ j.1 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hyk.le hle _) (pow_nonneg hxk.le _)
          _ = x k ^ n := by rw [← pow_add, Nat.sub_add_cancel j.2.le]
      calc c j * x k ^ (n - j.1) * y k ^ j.1 = c j * (x k ^ (n - j.1) * y k ^ j.1) :=
            mul_assoc _ _ _
        _ ≤ c j * x k ^ n := mul_le_mul_of_nonneg_left hterm (hc j)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hrpow : y k ≤ S ^ (1 / (n : ℝ)) * x k := by
      have h1 := Real.rpow_le_rpow (pow_nonneg hyk.le n) ((h k).trans hsum)
        (one_div_nonneg.mpr hn_pos.le)
      rw [← Real.rpow_natCast (y k), ← Real.rpow_mul hyk.le, mul_one_div_cancel hn_pos.ne',
        Real.rpow_one, Real.mul_rpow hS_pos.le (pow_nonneg hxk.le n),
        ← Real.rpow_natCast (x k), ← Real.rpow_mul hxk.le, mul_one_div_cancel hn_pos.ne',
        Real.rpow_one] at h1
      exact h1
    nlinarith [mul_pos hS_pos hxk]
  · have hsum : ∑ j : Fin n, c j * x k ^ (n - j.1) * y k ^ j.1 ≤
        (S * x k) * y k ^ (n - 1) := by
      rw [mul_assoc, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj1 : 1 ≤ n - j.1 := Nat.sub_pos_of_lt j.2
      have hexp : n - j.1 - 1 + j.1 = n - 1 := by omega
      have hterm : x k ^ (n - j.1) * y k ^ j.1 ≤ x k * y k ^ (n - 1) := by
        calc x k ^ (n - j.1) * y k ^ j.1
            = x k * (x k ^ (n - j.1 - 1) * y k ^ j.1) := by
              rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj1]
          _ ≤ x k * (y k ^ (n - j.1 - 1) * y k ^ j.1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hxk.le hlt.le _)
                  (pow_nonneg hyk.le _)) hxk.le
          _ = x k * y k ^ (n - 1) := by rw [← pow_add, hexp]
      calc c j * x k ^ (n - j.1) * y k ^ j.1 = c j * (x k ^ (n - j.1) * y k ^ j.1) :=
            mul_assoc _ _ _
        _ ≤ c j * (x k * y k ^ (n - 1)) := mul_le_mul_of_nonneg_left hterm (hc j)
    have hyn : y k * y k ^ (n - 1) ≤ (S * x k) * y k ^ (n - 1) := by
      calc y k * y k ^ (n - 1) = y k ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
        _ ≤ (S * x k) * y k ^ (n - 1) := (h k).trans hsum
    have hy_le : y k ≤ S * x k := le_of_mul_le_mul_right hyn (pow_pos hyk (n - 1))
    nlinarith [Real.rpow_pos_of_pos hS_pos (1 / (n : ℝ)), hxk]

end Papers.arxiv_2305_16068
