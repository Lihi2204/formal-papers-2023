module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2303_11617.GlobalTangentBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Global Lemma 2 for `Real.tanh` (`arXiv:2303.11617`, §4.3–§4.4)

Proof of global Lemma 2 (`HasTangentBounds Real.tanh compatiblePartition_tanh p A B`) across all
compatible subintervals of `(-∞, 0)` and `(0, +∞)` and every exponent `p ∈ (0, ∞]`.

## Main declarations

- `exists_hasTangentBounds_tanh_of_pos`: Global Lemma 2 for `Real.tanh` for all `p > 0`.
- `exists_hasTangentBounds_tanh`: Global Lemma 2 for `Real.tanh` for all `α > 0` and
  `p > ENNReal.ofReal (1 / α)`.

## Source correspondence

- `src/4.cpwlisation.tex`: lines 55–70,
  line 98 (`Real.tanh ∈ \mathcal{A}^\alpha`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open Filter MeasureTheory Set
open scoped ENNReal Topology

section TanhGlobalLemmaTwo

private lemma eLpNorm_le_of_upper_lower {f g : ℝ → ℝ} {p r : ℝ≥0∞} {μ : Measure ℝ}
    {U L K : ℝ} (hU : 0 ≤ U) (hL : 0 < L) (hK : U / L ≤ K)
    (hf : eLpNorm f p μ ≤ ENNReal.ofReal U) (hg : ENNReal.ofReal L ≤ eLpNorm g r μ) :
    eLpNorm f p μ ≤ ENNReal.ofReal K * eLpNorm g r μ :=
  hf.trans ((ENNReal.ofReal_le_ofReal ((div_le_iff₀ hL).mp hK)).trans_eq
    (ENNReal.ofReal_mul ((div_nonneg hU hL.le).trans hK)) |>.trans
    (mul_le_mul_of_nonneg_left hg bot_le))

private lemma ofReal_mul_le {a A : ℝ} {N : ℝ≥0∞} (h : a ≤ A) :
    ENNReal.ofReal a * N ≤ ENNReal.ofReal A * N :=
  mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h) bot_le

private lemma eLpNorm_exp_neg_two_Ioi {p x : ℝ} (hp : 0 < p) :
    eLpNorm (fun t : ℝ ↦ Real.exp (-2 * t)) (ENNReal.ofReal p) (volume.restrict (Set.Ioi x)) =
      ENNReal.ofReal ((2 * p) ^ (-1 / p) * Real.exp (-2 * x)) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-2 * t))
      (volume.restrict (Set.Ioi x)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le]
  have hint : (∫⁻ t in Set.Ioi x, ‖Real.exp (-2 * t)‖ₑ ^ p ∂volume) =
      ENNReal.ofReal (Real.exp (-(2 * p) * x) / (2 * p)) := by
    simp_rw [fun t : ℝ ↦ show ‖Real.exp (-2 * t)‖ₑ ^ p = ENNReal.ofReal (Real.exp (-(2 * p) * t))
      by rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le,
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (a := -(2 * p))
        (by linarith) x) (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      integral_exp_mul_Ioi (a := -(2 * p)) (by linarith) x]; congr 1; ring
  rw [hint, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1; rw [div_eq_mul_inv, Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
  congr 1 <;> [congr 1; congr 1] <;> field_simp [hp.ne']

private lemma tanh_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
  rw [Real.tanh_eq]; exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).le

private lemma one_sub_tanh_le (t : ℝ) : 1 - Real.tanh t ≤ 2 * Real.exp (-2 * t) := by
  rw [Real.tanh_eq]
  have hp : 0 < Real.exp t + Real.exp (-t) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have h1 : 1 - (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) =
      2 * Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) := by
    rw [show 1 - (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) =
      (2 * Real.exp (-t)) / (Real.exp t + Real.exp (-t)) by field_simp [hp.ne']; ring,
      ← mul_div_mul_right _ _ (Real.exp_pos (-t)).ne', mul_assoc, ← Real.exp_add, add_mul,
      ← Real.exp_add, ← Real.exp_add]
    simp [show -t + -t = -2 * t by ring]
  rw [h1]; exact div_le_self (by positivity) (by linarith [Real.exp_pos (-2 * t)])

private lemma deriv_tanh_bounds_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-2 * t) ≤ deriv Real.tanh t ∧ deriv Real.tanh t ≤ 4 * Real.exp (-2 * t) := by
  have h1m : deriv Real.tanh t = 1 / Real.cosh t ^ 2 := by
    rw [deriv_tanh, Real.tanh_eq_sinh_div_cosh]
    have := Real.cosh_sq_sub_sinh_sq t; field_simp [(Real.cosh_pos t).ne']; linarith
  rw [h1m]
  have hcosh_lo : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  have hcosh_hi : Real.cosh t ≤ Real.exp t := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]
  have h2t : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq_lo : Real.exp (2 * t) / 4 ≤ Real.cosh t ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hcosh_lo 2; rw [div_pow, h2t] at this; linarith
  have hsq_hi : Real.cosh t ^ 2 ≤ Real.exp (2 * t) := by
    have := pow_le_pow_left₀ (Real.cosh_pos t).le hcosh_hi 2; rwa [h2t] at this
  exact ⟨(by rw [neg_mul, Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hsq_hi),
    (one_div_le_one_div_of_le (by positivity) hsq_lo).trans_eq
      (by rw [neg_mul, Real.exp_neg]; ring)⟩

private lemma abs_secondDeriv_tanh_ge_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-2 * t) ≤ |deriv (deriv Real.tanh) t| := by
  have ht_pos : 0 ≤ t := zero_le_one.trans ht
  have h12 : 1 / 2 < Real.tanh 1 := by
    rw [Real.tanh_eq]
    have he : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have heinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by positivity)]; linarith
    rw [lt_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))]; linarith
  have hth : 1 / 2 ≤ Real.tanh t := h12.le.trans ((strictMono_of_deriv_pos fun s ↦ by
    rw [deriv_tanh]; exact sub_pos.mpr (Real.tanh_sq_lt_one s)).monotone ht)
  have hd := (Real.exp_pos _).le.trans (deriv_tanh_bounds_of_nonneg ht_pos).1
  rw [secondDeriv_tanh, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (tanh_nonneg_of_nonneg ht_pos), ← deriv_tanh, abs_of_nonneg hd]
  nlinarith [(deriv_tanh_bounds_of_nonneg ht_pos).1]

private lemma secondDeriv_tanh_neg_on_Ioi :
    ∀ t ∈ erealIoo (0 : EReal) ⊤, deriv (deriv Real.tanh) t < 0 := fun t ht ↦ by
  have ht0 := EReal.coe_lt_coe_iff.mp ht.1
  have ht_pos : 0 < Real.tanh t := by
    rw [Real.tanh_eq]; exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _))
  rw [secondDeriv_tanh]; nlinarith [sub_pos.mpr (Real.tanh_sq_lt_one t)]

private lemma strictAnti_deriv_tanh_on_Ici : StrictAntiOn (deriv Real.tanh) (Set.Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0)
    (inAsymptoticClass_tanh zero_lt_one).continuous_deriv.continuousOn fun x hx ↦
    secondDeriv_tanh_neg_on_Ioi x
      ⟨EReal.coe_lt_coe_iff.mpr (by simpa using hx), EReal.coe_lt_top _⟩

private lemma twoTangentApprox_tanh_le_one {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {y : EReal}
    (hxy : (x₀ : EReal) < y) {t : ℝ} (ht : t ∈ erealIoo (x₀ : EReal) y) :
    twoTangentApprox Real.tanh (x₀ : EReal) y t ≤ 1 := by
  have hrho := inAsymptoticClass_tanh zero_lt_one
  have hy_bound : ∀ s : ℝ, (s : EReal) < y → extTangent Real.tanh y s ≤ 1 := fun s hs ↦ by
    cases y using EReal.rec with
    | bot => exact absurd hs (not_lt_of_ge bot_le)
    | top => rw [extTangent_top, slantAsymptotePos_tanh]
    | coe y₀ => rw [EReal.coe_lt_coe_iff] at hs; rw [extTangent_coe, deriv_tanh]
                nlinarith [(abs_lt.mp (Real.abs_tanh_lt_one y₀)).2,
                  sub_nonneg.mpr (Real.tanh_sq_lt_one y₀).le]
  have hc_mem := tangentCross_mem_erealIoo_of_neg zero_lt_one hrho secondDeriv_tanh_neg_on_Ioi
    (EReal.coe_nonneg.mpr hx₀) hxy le_top
  have hsl := extSlope_gt_extSlope_of_neg zero_lt_one hrho secondDeriv_tanh_neg_on_Ioi
    (EReal.coe_nonneg.mpr hx₀) hxy le_top
  by_cases htc : t ≤ tangentCross Real.tanh (x₀ : EReal) y
  · rw [twoTangentApprox_of_le htc]
    have hxc : extTangent Real.tanh (x₀ : EReal) (tangentCross Real.tanh (x₀ : EReal) y) ≤ 1 := by
      rw [extTangent_tangentCross_eq hsl.ne']; exact hy_bound _ hc_mem.2
    have hd := (Real.exp_pos _).le.trans (deriv_tanh_bounds_of_nonneg hx₀).1
    simp only [extTangent_coe] at hxc ⊢; nlinarith
  · rw [twoTangentApprox_of_gt (not_le.mp htc)]; exact hy_bound t ht.2

private lemma tangentCross_tanh_le_add_one {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {y : EReal}
    (hxy : (x₀ : EReal) < y) : tangentCross Real.tanh (x₀ : EReal) y ≤ x₀ + 1 := by
  have hc_mem := tangentCross_mem_erealIoo_of_neg zero_lt_one (inAsymptoticClass_tanh zero_lt_one)
    secondDeriv_tanh_neg_on_Ioi (EReal.coe_nonneg.mpr hx₀) hxy le_top
  have h1 := twoTangentApprox_tanh_le_one hx₀ hxy hc_mem
  rw [twoTangentApprox_of_le le_rfl, extTangent_coe, deriv_tanh] at h1
  have hth0 := tanh_nonneg_of_nonneg hx₀
  have hpos : 0 < 1 - Real.tanh x₀ := sub_pos.mpr (abs_lt.mp (Real.abs_tanh_lt_one x₀)).2
  have hmul : (1 - Real.tanh x₀) *
      ((1 + Real.tanh x₀) * (tangentCross Real.tanh (x₀ : EReal) y - x₀)) ≤
      (1 - Real.tanh x₀) * 1 := by
    calc (1 - Real.tanh x₀) * ((1 + Real.tanh x₀) * (tangentCross Real.tanh (x₀ : EReal) y - x₀))
        = (1 - Real.tanh x₀ ^ 2) * (tangentCross Real.tanh (x₀ : EReal) y - x₀) := by ring
      _ ≤ 1 - Real.tanh x₀ := by linarith
      _ = (1 - Real.tanh x₀) * 1 := (mul_one _).symm
  have hle := le_of_mul_le_mul_left hmul hpos
  nlinarith [hth0, sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc_mem.1)]

private lemma tanh_lem_bound_of_exp_lower {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {y : EReal}
    (hxy : (x₀ : EReal) < y)
    (hlow_r : ∀ r : ℝ, 0 < r → ENNReal.ofReal (Real.exp (-4) * Real.exp (-2 * x₀)) ≤
      eLpNorm (deriv (deriv Real.tanh)) (ENNReal.ofReal r)
        (volume.restrict (erealIoo (x₀ : EReal) y)))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    eLpNorm (fun t ↦ Real.tanh t - twoTangentApprox Real.tanh (x₀ : EReal) y t) p
        (volume.restrict (erealIoo (x₀ : EReal) y)) ≤
      ENNReal.ofReal (if p = ⊤ then 2 * Real.exp 4
        else 2 * Real.exp 4 * (2 * p.toReal) ^ (-1 / p.toReal)) *
        eLpNorm (deriv (deriv Real.tanh)) (tangentValExp p)
          (volume.restrict (erealIoo (x₀ : EReal) y)) ∧
    eLpNorm (fun t ↦ deriv Real.tanh t - deriv (twoTangentApprox Real.tanh (x₀ : EReal) y) t) p
        (volume.restrict (erealIoo (x₀ : EReal) y)) ≤
      ENNReal.ofReal (if p = ⊤ then 1 else 4 * Real.exp 6 * (2 * p.toReal) ^ (-1 / p.toReal)) *
        eLpNorm (deriv (deriv Real.tanh)) (tangentDerivExp p)
          (volume.restrict (erealIoo (x₀ : EReal) y)) := by
  have hrho := inAsymptoticClass_tanh zero_lt_one
  have hval_pt : ∀ t ∈ erealIoo (x₀ : EReal) y,
      |Real.tanh t - twoTangentApprox Real.tanh (x₀ : EReal) y t| ≤ 2 * Real.exp (-2 * t) :=
    fun t ht ↦ by
      have hlt := self_lt_twoTangentApprox_of_neg zero_lt_one hrho secondDeriv_tanh_neg_on_Ioi
        (EReal.coe_nonneg.mpr hx₀) le_top ht
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      exact (sub_le_sub_right (twoTangentApprox_tanh_le_one hx₀ hxy ht) _).trans
        (one_sub_tanh_le t)
  have hm_val : AEStronglyMeasurable
      (fun t ↦ Real.tanh t - twoTangentApprox Real.tanh (x₀ : EReal) y t)
      (volume.restrict (erealIoo (x₀ : EReal) y)) :=
    (hrho.continuous.measurable.sub (measurable_twoTangentApprox _ _ _)).aestronglyMeasurable
  have hexp4 : Real.exp 4 = (Real.exp (-4))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have hexp_pos : 0 < Real.exp (-4) * Real.exp (-2 * x₀) := by positivity
  by_cases hptop : p = ⊤
  · subst hptop; simp only [↓reduceIte]
    have htop_ub : eLpNorm (fun t ↦ Real.tanh t - twoTangentApprox Real.tanh (x₀ : EReal) y t) ⊤
        (volume.restrict (erealIoo (x₀ : EReal) y)) ≤
        ENNReal.ofReal (2 * Real.exp (-2 * x₀)) := by
      rw [eLpNorm_exponent_top hm_val]
      refine eLpNormEssSup_le_of_ae_bound
        ((ae_restrict_mem (isOpen_erealIoo _ _).measurableSet).mono fun t ht ↦ ?_)
      rw [Real.norm_eq_abs]; exact (hval_pt t ht).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [EReal.coe_lt_coe_iff.mp ht.1])) (by norm_num))
    have hlo_top := hlow_r (1 / 2) (by norm_num); rw [← tangentValExp_top] at hlo_top
    refine ⟨eLpNorm_le_of_upper_lower (by positivity) hexp_pos (by
      rw [hexp4]; field_simp [(Real.exp_pos _).ne']; rfl) htop_ub hlo_top,
      eLpNorm_top_deriv_le_of_one_le zero_lt_one hrho _ _ le_rfl⟩
  · simp only [hptop, ↓reduceIte]; have hq := ENNReal.toReal_pos hp0 hptop
    have hsub_ioi : erealIoo (x₀ : EReal) y ⊆ Set.Ioi x₀ :=
      fun _ ht ↦ EReal.coe_lt_coe_iff.mp ht.1
    have h_exp_lp : ∀ C : ℝ, 0 ≤ C →
        eLpNorm (fun t ↦ C * Real.exp (-2 * t)) p (volume.restrict (erealIoo (x₀ : EReal) y)) ≤
          ENNReal.ofReal (C * (2 * p.toReal) ^ (-1 / p.toReal) * Real.exp (-2 * x₀)) := by
      intro C hC; rw [← ENNReal.ofReal_toReal hptop]
      refine (eLpNorm_mono_measure (fun t : ℝ ↦ C * Real.exp (-2 * t))
        (p := ENNReal.ofReal p.toReal) (Measure.restrict_mono hsub_ioi le_rfl)).trans_eq ?_
      change eLpNorm (C • fun t : ℝ ↦ Real.exp (-2 * t)) _ _ = _
      rw [eLpNorm_const_smul, eLpNorm_exp_neg_two_Ioi hq, Real.eNorm_eq_ofReal hC,
        ← ENNReal.ofReal_mul hC, ENNReal.toReal_ofReal hq.le]; congr 1; ring
    have hval := (eLpNorm_mono_ae_real hm_val
      ((ae_restrict_mem (isOpen_erealIoo _ _).measurableSet).mono fun t ht ↦
        (Real.norm_eq_abs _).trans_le (hval_pt t ht))).trans (h_exp_lp 2 (by norm_num))
    have hlo₂ := hlow_r (p.toReal / (2 * p.toReal + 1)) (by positivity)
    rw [← tangentValExp_of_ne_top hptop] at hlo₂
    refine ⟨eLpNorm_le_of_upper_lower (by positivity) hexp_pos (by
      rw [hexp4]; field_simp [(Real.exp_pos _).ne']; rfl) hval hlo₂, ?_⟩
    have hc_le := tangentCross_tanh_le_add_one hx₀ hxy
    have hm_der : AEStronglyMeasurable
        (fun t ↦ deriv Real.tanh t - deriv (twoTangentApprox Real.tanh (x₀ : EReal) y) t)
        (volume.restrict (erealIoo (x₀ : EReal) y)) :=
      hrho.continuous_deriv.aestronglyMeasurable.sub
        (aestronglyMeasurable_deriv_twoTangentApprox _ _ _ _)
    have hae_d : ∀ᵐ t ∂(volume.restrict (erealIoo (x₀ : EReal) y)),
        ‖deriv Real.tanh t - deriv (twoTangentApprox Real.tanh (x₀ : EReal) y) t‖ ≤
          4 * Real.exp 2 * Real.exp (-2 * t) := by
      filter_upwards [ae_restrict_mem (isOpen_erealIoo _ _).measurableSet,
        compl_mem_ae_iff.mpr (measure_singleton (tangentCross Real.tanh (x₀ : EReal) y))] with
        t ht htc
      rw [Real.norm_eq_abs]; have ht0 : 0 ≤ t := hx₀.trans (EReal.coe_lt_coe_iff.mp ht.1).le
      rcases lt_or_gt_of_ne htc with hlt | hgt
      · rw [(hasDerivAt_twoTangentApprox_of_lt hlt).deriv, extSlope_coe]
        have hd_lt := strictAnti_deriv_tanh_on_Ici.antitoneOn (Set.mem_Ici.mpr hx₀)
          (Set.mem_Ici.mpr ht0) (EReal.coe_lt_coe_iff.mp ht.1).le
        have h1 : |deriv Real.tanh t - deriv Real.tanh x₀| ≤ 4 * Real.exp (-2 * x₀) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hd_lt)]
          linarith [(Real.exp_pos _).le.trans (deriv_tanh_bounds_of_nonneg ht0).1,
            (deriv_tanh_bounds_of_nonneg hx₀).2]
        calc |deriv Real.tanh t - deriv Real.tanh x₀| ≤ 4 * Real.exp (-2 * x₀) := h1
          _ = 4 * Real.exp 2 * Real.exp (-2 * (x₀ + 1)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ 4 * Real.exp 2 * Real.exp (-2 * t) := mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [hc_le])) (by positivity)
      · rw [(hasDerivAt_twoTangentApprox_of_gt hgt).deriv]
        have hd_pos := (Real.exp_pos _).le.trans (deriv_tanh_bounds_of_nonneg ht0).1
        have h_lo_hi : 0 ≤ extSlope Real.tanh y ∧ extSlope Real.tanh y ≤ deriv Real.tanh t := by
          cases y using EReal.rec with
          | bot => exact absurd ht.2 (not_lt_of_ge bot_le)
          | top =>
            have hsp0 : slantSlopePos Real.tanh = 0 := by
              have h0 := slantAsymptotePos_tanh 0; have h1 := slantAsymptotePos_tanh 1
              rw [slantAsymptotePos_apply] at h0 h1; linarith
            rw [extSlope_top, hsp0]; exact ⟨le_rfl, hd_pos⟩
          | coe y₀ => rw [extSlope_coe]; have hty := (EReal.coe_lt_coe_iff.mp ht.2).le
                      exact ⟨(Real.exp_pos _).le.trans (deriv_tanh_bounds_of_nonneg
                        (ht0.trans hty)).1, strictAnti_deriv_tanh_on_Ici.antitoneOn
                        (Set.mem_Ici.mpr ht0) (Set.mem_Ici.mpr (ht0.trans hty)) hty⟩
        have h1 : |deriv Real.tanh t - extSlope Real.tanh y| ≤ 4 * Real.exp (-2 * t) := by
          rw [abs_of_nonneg (sub_nonneg.mpr h_lo_hi.2)]
          linarith [h_lo_hi.1, (deriv_tanh_bounds_of_nonneg ht0).2]
        nlinarith [Real.exp_pos (-2 * t), Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]
    have hder := (eLpNorm_mono_ae_real hm_der hae_d).trans
      (h_exp_lp (4 * Real.exp 2) (by positivity))
    have hlo₁ := hlow_r (p.toReal / (p.toReal + 1)) (by positivity)
    rw [← tangentDerivExp_of_ne_top hptop] at hlo₁
    have hexp6 : Real.exp 2 * Real.exp 4 = Real.exp 6 := by rw [← Real.exp_add]; norm_num
    refine eLpNorm_le_of_upper_lower (by positivity) hexp_pos ?_ hder hlo₁
    rw [← hexp6, hexp4]; field_simp [(Real.exp_pos _).ne']; ring_nf; rfl

private lemma exists_hasTangentBounds_tanh_Ioi {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {x y : EReal}, (0 : EReal) ≤ x → x < y →
      eLpNorm (fun t ↦ Real.tanh t - twoTangentApprox Real.tanh x y t) p
          (volume.restrict (erealIoo x y)) ≤
        ENNReal.ofReal A *
          eLpNorm (deriv (deriv Real.tanh)) (tangentValExp p) (volume.restrict (erealIoo x y)) ∧
      eLpNorm (fun t ↦ deriv Real.tanh t - deriv (twoTangentApprox Real.tanh x y) t) p
          (volume.restrict (erealIoo x y)) ≤
        ENNReal.ofReal B * eLpNorm (deriv (deriv Real.tanh)) (tangentDerivExp p)
          (volume.restrict (erealIoo x y)) := by
  have hrho := inAsymptoticClass_tanh zero_lt_one
  have hexp8_le : Real.exp (-8) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hc1_le : 2 * Real.exp (-8) ≤ 2 := by linarith
  have hleft_bnd : ∀ t ∈ Set.Ioo (0 : ℝ) 2,
      2 * Real.exp (-8) * (t - 0) ^ 1 ≤ |deriv (deriv Real.tanh) t| ∧
        |deriv (deriv Real.tanh) t| ≤ 2 * (t - 0) ^ 1 := fun t ht ↦ by
    rw [sub_zero, pow_one, secondDeriv_tanh, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (tanh_nonneg_of_nonneg ht.1.le),
      abs_of_nonneg (sub_nonneg.mpr (Real.tanh_sq_lt_one t).le)]
    have hd_lo : ∀ s ∈ Set.Icc (0 : ℝ) t, Real.exp (-4) ≤ deriv Real.tanh s := fun s hs ↦
      (Real.exp_le_exp.mpr (by linarith [hs.2, ht.2])).trans (deriv_tanh_bounds_of_nonneg hs.1).1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.tanh (deriv Real.tanh) ht.1
      hrho.continuous.continuousOn fun s _ ↦ (hrho.diff_one s).hasDerivAt
    have hdiff : Real.tanh t = deriv Real.tanh c * t := by
      have h0 : Real.tanh t - Real.tanh 0 = deriv Real.tanh c * (t - 0) := by
        rw [hslope]; field_simp [ht.1.ne']
      simpa using h0
    have hth_lo := hdiff ▸ mul_le_mul_of_nonneg_right (hd_lo c (Set.Ioo_subset_Icc_self hc)) ht.1.le
    have hth_hi : Real.tanh t ≤ t := by
      rw [hdiff]; refine (mul_le_mul_of_nonneg_right ?_ ht.1.le).trans (one_mul t).le
      rw [deriv_tanh]; linarith [sq_nonneg (Real.tanh c)]
    have h1m_lo : Real.exp (-4) ≤ 1 - Real.tanh t ^ 2 := by
      rw [← deriv_tanh]; exact hd_lo t (Set.right_mem_Icc.mpr ht.1.le)
    refine ⟨?_, ?_⟩
    · rw [show (2 * Real.exp (-8) * t : ℝ) = (2 * (Real.exp (-4) * t)) * Real.exp (-4) by
        rw [show Real.exp (-8) = Real.exp (-4) * Real.exp (-4) by
          rw [← Real.exp_add]; norm_num]; ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hth_lo (by norm_num)) h1m_lo
        (Real.exp_pos _).le (mul_nonneg (by norm_num) (tanh_nonneg_of_nonneg ht.1.le))
    · exact (mul_le_mul (mul_le_mul_of_nonneg_left hth_hi (by norm_num))
        (by linarith [sq_nonneg (Real.tanh t)])
        (sub_nonneg.mpr (Real.tanh_sq_lt_one t).le) (by linarith [ht.1])).trans_eq (mul_one _)
  let q := p.toReal
  let A₁ : ℝ := if p = ⊤ then (2 / (2 * (2 * Real.exp (-8)))) * (2 : ℝ) ^ (1 + 2)
    else (2 / (2 * (2 * Real.exp (-8)))) * (2 : ℝ) ^ ((1 : ℝ) + 2 + q⁻¹)
  let B₁ : ℝ := if p = ⊤ then 1 else (2 / (2 * Real.exp (-8))) * (2 : ℝ) ^ ((1 : ℝ) + 1 + q⁻¹)
  let A₂ : ℝ := if p = ⊤ then (8 * Real.exp 2 / 2) * 4
    else (8 * Real.exp 2 / 2) * (2 : ℝ) ^ ((2 : ℝ) + q⁻¹)
  let B₂ : ℝ := if p = ⊤ then 1 else (8 * Real.exp 2) * (2 : ℝ) ^ ((1 : ℝ) + q⁻¹)
  let A₃ : ℝ := if p = ⊤ then 2 * Real.exp 4 else 2 * Real.exp 4 * (2 * q) ^ (-1 / q)
  let B₃ : ℝ := if p = ⊤ then 1 else 4 * Real.exp 6 * (2 * q) ^ (-1 / q)
  let A := max A₁ (max A₂ A₃); let B := max B₁ (max B₂ B₃)
  have hA1 : A₁ ≤ A := le_max_left _ _
  have hA2 : A₂ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA3 : A₃ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hB1 : B₁ ≤ B := le_max_left _ _
  have hB2 : B₂ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB3 : B₃ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, B, le_trans (by dsimp [A₁]; split_ifs <;> positivity) hA1,
    le_trans (by dsimp [B₁]; split_ifs <;> positivity) hB1, fun {x y} hx hxy ↦ ?_⟩
  obtain ⟨x₀, rfl, hx₀⟩ := ereal_coe_of_le_lt_left hx hxy
  by_cases hy2 : y ≤ (2 : EReal)
  · obtain ⟨x', y₀, hx', hy', -, hxy₀, hy₀⟩ := ereal_coe_of_le_lt hx hxy hy2
    obtain rfl := EReal.coe_injective hx'; subst hy'
    obtain ⟨hv, hd⟩ := left_power_tangent_bounds zero_lt_one hrho (by positivity) hc1_le 1
      hleft_bnd hx₀ hxy₀ hy₀ hp.ne'
    exact ⟨hv.trans (ofReal_mul_le (by simpa [A₁, q] using hA1)),
      hd.trans (ofReal_mul_le (by simpa [B₁, q] using hB1))⟩
  · have h2y : (2 : EReal) < y := not_le.mp hy2
    by_cases hpinch_case : 1 ≤ x₀ ∧ y ≤ ((x₀ + 1 : ℝ) : EReal)
    · obtain ⟨x', y₀, hx', hy', -, hxy₀, hy₀⟩ := ereal_coe_of_le_lt hx hxy hpinch_case.2
      obtain rfl := EReal.coe_injective hx'; subst hy'
      let m := Real.exp (-2 * y₀); let M := 8 * Real.exp (-2 * x₀)
      have hmM : m ≤ M := by
        linarith [Real.exp_le_exp.mpr (by linarith : -2 * y₀ ≤ -2 * x₀), Real.exp_pos (-2 * x₀)]
      have hpinch : ∀ t ∈ Set.Ioo x₀ y₀,
          m ≤ |deriv (deriv Real.tanh) t| ∧ |deriv (deriv Real.tanh) t| ≤ M := fun t ht ↦ by
        refine ⟨(Real.exp_le_exp.mpr (by linarith [ht.2])).trans
          (abs_secondDeriv_tanh_ge_of_one_le (hpinch_case.1.trans ht.1.le)), ?_⟩
        have habs := abs_secondDeriv_tanh_le t; rw [abs_of_nonneg (hx₀.trans ht.1.le)] at habs
        exact habs.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [ht.1])) (by norm_num))
      have hMm : M / m ≤ 8 * Real.exp 2 := by
        dsimp [m, M]; rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
        linarith [Real.exp_le_exp.mpr (by linarith : -2 * x₀ + -(-2 * y₀) ≤ 2)]
      obtain ⟨hv, hd⟩ := pinched_tangent_bounds zero_lt_one hrho (Real.exp_pos _) hmM hMm
        hpinch le_rfl hxy₀ le_rfl hp.ne'
      exact ⟨hv.trans (ofReal_mul_le hA2), hd.trans (ofReal_mul_le hB2)⟩
    · let a := max 1 x₀
      have hsub : Set.Ioo a (a + 1) ⊆ erealIoo (x₀ : EReal) y := fun t ht ↦ by
        rcases lt_or_ge x₀ 1 with hx1 | hx1
        · rw [show a = 1 by exact max_eq_left hx1.le] at ht
          exact ⟨EReal.coe_lt_coe_iff.mpr (hx1.trans ht.1),
            (EReal.coe_lt_coe_iff.mpr (by linarith [ht.2] : t < 2)).trans h2y⟩
        · rw [show a = x₀ by exact max_eq_right hx1] at ht
          have hy_ge : ((x₀ + 1 : ℝ) : EReal) ≤ y :=
            not_lt.mp fun hy_lt ↦ hpinch_case ⟨hx1, hy_lt.le⟩
          exact ⟨EReal.coe_lt_coe_iff.mpr ht.1, (EReal.coe_lt_coe_iff.mpr ht.2).trans_le hy_ge⟩
      have hlow_r : ∀ r : ℝ, 0 < r → ENNReal.ofReal (Real.exp (-4) * Real.exp (-2 * x₀)) ≤
          eLpNorm (deriv (deriv Real.tanh)) (ENNReal.ofReal r)
            (volume.restrict (erealIoo (x₀ : EReal) y)) := fun r hr ↦ by
        have h1x : (1 : ℝ) ≤ x₀ + 1 := by linarith
        have hxx : x₀ ≤ x₀ + 1 := le_add_of_nonneg_right zero_le_one
        have ha2 : a + 1 ≤ x₀ + 2 := by dsimp [a]; linarith [max_le h1x hxx]
        have h1 := eLpNorm_ge_of_const_Ioo (measurable_secondDeriv hrho).aestronglyMeasurable
          (a := a) (b := a + 1) (m := Real.exp (-4) * Real.exp (-2 * x₀)) (r := r) (by linarith)
          (by positivity) hr (fun t ht ↦ by
            have h_eq : Real.exp (-4) * Real.exp (-2 * x₀) = Real.exp (-2 * (x₀ + 2)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [h_eq]
            exact (Real.exp_le_exp.mpr (by linarith [ht.2, ha2])).trans
              (abs_secondDeriv_tanh_ge_of_one_le ((le_max_left 1 x₀).trans ht.1.le))) hsub
        simpa [show a + 1 - a = 1 by ring] using h1
      obtain ⟨hv, hd⟩ := tanh_lem_bound_of_exp_lower hx₀ hxy hlow_r hp.ne'
      exact ⟨hv.trans (ofReal_mul_le (by simpa [A₃] using hA3)),
        hd.trans (ofReal_mul_le (by simpa [B₃] using hB3))⟩

/-- Global Lemma 2 for `Real.tanh` across all compatible subintervals
and all `p ∈ (0, ∞]`. -/
theorem exists_hasTangentBounds_tanh_of_pos {p : ℝ≥0∞} (hp : 0 < p) :
    ∃ A B : ℝ, HasTangentBounds Real.tanh compatiblePartition_tanh p A B := by
  obtain ⟨A, B, hA, hB, hIoi⟩ := exists_hasTangentBounds_tanh_Ioi hp
  have hsym := eLpNorm_comp_neg_affine zero_lt_one (inAsymptoticClass_tanh zero_lt_one)
    (σ := -1) (c := 0) (by norm_num) (fun u ↦ by rw [Real.tanh_neg]; ring)
  refine ⟨A, B, hA, hB, fun i x y hx hxy hy ↦ ?_, fun i x y hx hxy hy ↦ ?_⟩ <;> fin_cases i
  · change y ≤ (0 : EReal) at hy
    rw [(hsym x y p).1, (hsym x y (tangentValExp p)).2.2]
    exact (hIoi (EReal.neg_nonneg.mpr hy) (EReal.neg_lt_neg_iff.mpr hxy)).1
  · exact (hIoi hx hxy).1
  · change y ≤ (0 : EReal) at hy
    rw [(hsym x y p).2.1, (hsym x y (tangentDerivExp p)).2.2]
    exact (hIoi (EReal.neg_nonneg.mpr hy) (EReal.neg_lt_neg_iff.mpr hxy)).2
  · exact (hIoi hx hxy).2

/-- Global Lemma 2 for `Real.tanh` for every `α > 0` and `p ∈ (1/α, ∞]`. -/
theorem exists_hasTangentBounds_tanh {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞}
    (hp : ENNReal.ofReal (1 / α) < p) :
    ∃ A B : ℝ, HasTangentBounds Real.tanh compatiblePartition_tanh p A B :=
  exists_hasTangentBounds_tanh_of_pos ((ENNReal.ofReal_pos.mpr (one_div_pos.mpr hα)).trans hp)

end TanhGlobalLemmaTwo

end Papers.arxiv_2303_11617
