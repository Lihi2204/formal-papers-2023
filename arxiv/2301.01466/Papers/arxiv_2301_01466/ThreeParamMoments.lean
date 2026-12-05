module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, "A Probabilistic
   Perspective on Feller, Pollard and the Complete Monotonicity of the Mittag-Leffler Function",
   arXiv:2301.01466v1, https://arxiv.org/abs/2301.01466. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01466.Convolution
public import Papers.arxiv_2301_01466.PolynomialTilting

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Negative Moments of the Three-Parameter Causal Convolution

This module establishes the Euler Beta-tail integral and Tonelli calculation of the negative
moments of the unit-scale causal convolution $\{\rho_{\alpha, \beta}^\gamma \star f_\alpha\}(u)$
supporting Section 5 (`\label{sec:genmain}`, `thm:ML3par`) of Nomvelo Karabo Sibisi,
*A Probabilistic Perspective on Feller, Pollard and the Complete Monotonicity of the
Mittag-Leffler Function* (`arXiv:2301.01466v1`).

## Main declarations

All declarations below are in `Papers.arxiv_2301_01466`:

* `integrableOn_rpow_mul_exp_neg_mul_Ioi`, `integrableOn_comp_inv_rpow_Ioi_iff`,
  `integral_comp_inv_rpow_Ioi`: positive-half-line exponential-power integrability and inverse-power
  change-of-variables lemmas.
* `integrableOn_rhoThree_mul_stableSubDensity_Ioo`: integrability of the causal convolution
  integrand $y \mapsto \rho_{\alpha, \beta}^\gamma(u - y) f_\alpha(y \mid 1)$ on $(0, u)$.
* `integrableOn_rpow_neg_mul_causalConv_rhoThree`, `integral_rpow_neg_mul_causalConv_rhoThree`:
  integrability and exact negative moment formula
  $$\int_0^\infty u^{-\alpha r - \beta} \{\rho_{\alpha, \beta}^\gamma \star f_\alpha\}(u)\,du
    = \frac{\Gamma(r + \gamma)}{\alpha\,\Gamma(\alpha r + \beta)}$$
  for $0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma < \beta$, and $r \ge 0$.

## Source correspondence

In `MittagLeffler.tex` (`arXiv:2301.01466v1`, Section 5):
* Integrability and normalization prerequisites for `GenGammaMixture.lean` and
  `ThreeParamPollard.lean`:
  `integrableOn_rhoThree_mul_stableSubDensity_Ioo`,
  `integrableOn_rpow_neg_mul_causalConv_rhoThree`, `integral_rpow_neg_mul_causalConv_rhoThree`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real

namespace Papers.arxiv_2301_01466

/-! ### Change-of-Variables and Beta-Tail Integral Helpers -/

/-- Integrability of $t \mapsto t^{q - 1} e^{-a t}$ on $(0, \infty)$ for $q > 0$ and $a > 0$. -/
lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (q - 1) * Real.exp (-(a * t))) (Ioi 0) volume := by
  have hsc : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * t)) * (a * t) ^ (q - 1)) (Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun w : ℝ ↦ Real.exp (-w) * w ^ (q - 1)) 0 ha).mpr
      (by simpa only [mul_zero] using Real.GammaIntegral_convergent hq)
  refine IntegrableOn.congr_fun (hsc.const_mul (a ^ (q - 1))⁻¹) (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := mem_Ioi.mp ht
  rw [Real.mul_rpow ha.le ht0.le]
  have ha_ne : a ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  field_simp [ha_ne]

/-- Inverse-power change of variables $t = x^\alpha u^{-\alpha}$ for `IntegrableOn` on
$(0, \infty)$. -/
lemma integrableOn_comp_inv_rpow_Ioi_iff {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (f : ℝ → ℝ) :
    IntegrableOn f (Ioi 0) volume ↔
      IntegrableOn (fun u : ℝ ↦ α * x ^ α * u ^ (-α - 1) * f (x ^ α * u ^ (-α)))
        (Ioi 0) volume := by
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hp : -α ≠ 0 := neg_ne_zero.mpr hα.ne'
  have h1 : IntegrableOn f (Ioi 0) volume ↔
      IntegrableOn (fun w : ℝ ↦ f (x ^ α * w)) (Ioi 0) volume := by
    simpa only [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff f 0 hxα).symm
  have h2 : IntegrableOn (fun w : ℝ ↦ f (x ^ α * w)) (Ioi 0) volume ↔
      IntegrableOn (fun u : ℝ ↦ (α * u ^ (-α - 1)) * f (x ^ α * u ^ (-α))) (Ioi 0) volume := by
    have h := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff
      (fun w : ℝ ↦ f (x ^ α * w)) hp).symm
    refine h.trans ?_
    simp only [smul_eq_mul, abs_neg, abs_of_pos hα]
  rw [h1, h2]
  constructor
  · intro hi
    refine IntegrableOn.congr_fun (hi.const_mul (x ^ α)) (fun u _ ↦ ?_) measurableSet_Ioi
    ring
  · intro hi
    refine IntegrableOn.congr_fun (hi.const_mul (x ^ α)⁻¹) (fun u _ ↦ ?_) measurableSet_Ioi
    rw [show α * x ^ α * u ^ (-α - 1) * f (x ^ α * u ^ (-α)) =
      x ^ α * (α * u ^ (-α - 1) * f (x ^ α * u ^ (-α))) by ring, inv_mul_cancel_left₀ hxα.ne']

/-- Inverse-power change of variables $t = x^\alpha u^{-\alpha}$ for Lebesgue integrals on
$(0, \infty)$. -/
lemma integral_comp_inv_rpow_Ioi {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (f : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), f t =
      ∫ u in Ioi (0 : ℝ), α * x ^ α * u ^ (-α - 1) * f (x ^ α * u ^ (-α)) := by
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hp : -α ≠ 0 := neg_ne_zero.mpr hα.ne'
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi f 0 hxα
  simp only [mul_zero, smul_eq_mul] at h1
  have h2 := MeasureTheory.integral_comp_rpow_Ioi (fun w : ℝ ↦ f (x ^ α * w)) hp
  simp only [smul_eq_mul, abs_neg, abs_of_pos hα] at h2
  have h3 : ∫ t in Ioi (0 : ℝ), f t = x ^ α * ∫ w in Ioi (0 : ℝ), f (x ^ α * w) := by
    rw [h1, mul_inv_cancel_left₀ hxα.ne']
  rw [h3, ← h2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring

private lemma beta_tail_integral {c d y : ℝ} (hc : 0 < c) (hd : 0 < d) (hy : 0 < y) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(c + d)) * (u - y) ^ (d - 1)) (Ioi y) volume ∧
      (∫ u in Ioi y, u ^ (-(c + d)) * (u - y) ^ (d - 1)) =
        y ^ (-c) * (Real.Gamma c * Real.Gamma d / Real.Gamma (c + d)) := by
  let f : ℝ → ℝ := fun v ↦ y * v⁻¹
  let f' : ℝ → ℝ := fun v ↦ -(y * (v ^ 2)⁻¹)
  let g : ℝ → ℝ := fun u ↦ u ^ (-(c + d)) * (u - y) ^ (d - 1)
  have himg : f '' Ioo (0 : ℝ) 1 = Ioi y := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact lt_mul_of_one_lt_right hy ((one_lt_inv₀ hv.1).mpr hv.2)
    · intro hu
      have hu0 : 0 < u := lt_trans hy hu
      refine ⟨y * u⁻¹, ⟨mul_pos hy (inv_pos.mpr hu0), ?_⟩, ?_⟩
      · rw [← div_eq_mul_inv, div_lt_one hu0]
        exact hu
      · dsimp [f]
        rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]
  have hf' : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' v) (Ioo 0 1) v := fun v hv ↦ by
    have h1 := ((hasDerivAt_inv hv.1.ne').const_mul y).hasDerivWithinAt (s := Ioo 0 1)
    refine h1.congr_deriv ?_
    dsimp [f']; ring
  have hinj : InjOn f (Ioo (0 : ℝ) 1) := fun v₁ _ v₂ _ h ↦ by
    dsimp [f] at h
    exact inv_injective (mul_left_cancel₀ hy.ne' h)
  have hid : EqOn (fun v ↦ |f' v| • g (f v))
      (fun v ↦ y ^ (-c) * (v ^ (c - 1) * (1 - v) ^ (d - 1))) (Ioo 0 1) := by
    intro v hv
    have hv0 : 0 < v := hv.1
    have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
    have habs : |f' v| = y * v ^ (-2 : ℝ) := by
      dsimp [f']
      rw [abs_neg, abs_of_pos (mul_pos hy (inv_pos.mpr (sq_pos_of_pos hv0))),
        ← Real.rpow_natCast v 2, ← Real.rpow_neg hv0.le]; norm_num
    have hsub : f v - y = y * ((1 - v) * v⁻¹) := by
      dsimp [f]; field_simp [hv0.ne']
    have h1 : (y * v⁻¹) ^ (-(c + d)) = y ^ (-(c + d)) * v ^ (c + d) := by
      rw [Real.mul_rpow hy.le (inv_pos.mpr hv0).le, ← Real.rpow_neg_one v,
        ← Real.rpow_mul hv0.le, neg_one_mul, neg_neg]
    have h2 : (y * ((1 - v) * v⁻¹)) ^ (d - 1) =
        y ^ (d - 1) * (1 - v) ^ (d - 1) * v ^ (1 - d) := by
      rw [Real.mul_rpow hy.le (mul_pos hv1 (inv_pos.mpr hv0)).le,
        Real.mul_rpow hv1.le (inv_pos.mpr hv0).le, ← Real.rpow_neg_one v,
        ← Real.rpow_mul hv0.le]
      have hexp : (-1 : ℝ) * (d - 1) = 1 - d := by ring
      rw [hexp]; ring
    have hy_pow : y * (y ^ (-(c + d)) * y ^ (d - 1)) = y ^ (-c) := by
      nth_rw 1 [← Real.rpow_one y]
      rw [← Real.rpow_add hy, ← Real.rpow_add hy]
      congr 1; ring
    have hv_pow : v ^ (-2 : ℝ) * (v ^ (c + d) * v ^ (1 - d)) = v ^ (c - 1) := by
      rw [← Real.rpow_add hv0, ← Real.rpow_add hv0]
      congr 1; ring
    dsimp [g, smul_eq_mul]
    rw [habs, hsub, h1, h2]
    calc y * v ^ (-2 : ℝ) * (y ^ (-(c + d)) * v ^ (c + d) *
          (y ^ (d - 1) * (1 - v) ^ (d - 1) * v ^ (1 - d)))
      _ = (y * (y ^ (-(c + d)) * y ^ (d - 1))) *
            ((v ^ (-2 : ℝ) * (v ^ (c + d) * v ^ (1 - d))) * (1 - v) ^ (d - 1)) := by ring
      _ = y ^ (-c) * (v ^ (c - 1) * (1 - v) ^ (d - 1)) := by rw [hy_pow, hv_pow]
  have hbeta_int : IntegrableOn (fun v : ℝ ↦ v ^ (c - 1) * (1 - v) ^ (d - 1)) (Ioo 0 1) volume :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hc, hd⟩
  have hint_pull : IntegrableOn (fun v : ℝ ↦ |f' v| • g (f v)) (Ioo 0 1) volume :=
    IntegrableOn.congr_fun (hbeta_int.const_mul (y ^ (-c)))
      (fun v hv ↦ (hid hv).symm) measurableSet_Ioo
  have hint_img : IntegrableOn g (Ioi y) volume := by
    rw [← himg]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hf' hinj g).mpr
      hint_pull
  have heval : ∫ u in Ioi y, g u =
      y ^ (-c) * (Real.Gamma c * Real.Gamma d / Real.Gamma (c + d)) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf' hinj g,
      setIntegral_congr_fun measurableSet_Ioo hid, integral_const_mul,
      Real.betaIntegral_eq_gamma_div hc hd]
  exact ⟨hint_img, heval⟩

/-! ### Negative Moments of $\{\rho_{\alpha, \beta}^\gamma \star f_\alpha\}$ -/

/-- Integrability of $y \mapsto \rho_{\alpha, \beta}^\gamma(u - y) f_\alpha(y \mid 1)$ on
$(0, u)$ for $0 < \alpha < 1$, $\alpha \gamma < \beta$, and $u > 0$. -/
lemma integrableOn_rhoThree_mul_stableSubDensity_Ioo {α β γ u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : α * γ < β) (hu : 0 < u) :
    IntegrableOn
      (fun y : ℝ ↦ rhoThree α β γ (u - y) * stableSubDensity (2 * α) 1 y) (Ioo 0 u) volume := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  set M : ℝ := Real.Gamma (2 * α / 2)⁻¹ / (Real.pi * (2 * α / 2) * stableSubScale (2 * α) 1)
  have hint_rpow : IntegrableOn (fun y : ℝ ↦ (u - y) ^ (β - α * γ - 1)) (Ioo 0 u) volume := by
    have hi : IntervalIntegrable (fun z : ℝ ↦ z ^ (β - α * γ - 1)) volume 0 u :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hic := hi.comp_sub_left u
    rw [sub_self, sub_zero] at hic
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mp hic.symm).mono_set
      Ioo_subset_Ioc_self
  have hm : Measurable (fun y : ℝ ↦ rhoThree α β γ (u - y) * stableSubDensity (2 * α) 1 y) :=
    ((measurable_riemannLiouvilleKernel (β - α * γ)).comp (measurable_const.sub measurable_id)).mul
      (measurable_stableSubDensity (2 * α) 1)
  refine (hint_rpow.const_mul (M / Real.Gamma (β - α * γ))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hsub : 0 < u - y := sub_pos.mpr hy.2
  have hΓ : 0 < Real.Gamma (β - α * γ) := Real.Gamma_pos_of_pos (by linarith)
  have hnn : 0 ≤ rhoThree α β γ (u - y) * stableSubDensity (2 * α) 1 y :=
    mul_nonneg (riemannLiouvilleKernel_nonneg (by linarith) _) (stableSubDensity_nonneg _ _ _)
  rw [Real.norm_of_nonneg hnn, rhoThree_def, riemannLiouvilleKernel_of_pos _ hsub]
  have hle := stableSubDensity_le h2α0 h2α2 one_pos y
  have hpow_nn : 0 ≤ (u - y) ^ (β - α * γ - 1) / Real.Gamma (β - α * γ) :=
    div_nonneg (Real.rpow_nonneg hsub.le _) hΓ.le
  calc (u - y) ^ (β - α * γ - 1) / Real.Gamma (β - α * γ) * stableSubDensity (2 * α) 1 y
    _ ≤ (u - y) ^ (β - α * γ - 1) / Real.Gamma (β - α * γ) * M :=
        mul_le_mul_of_nonneg_left hle hpow_nn
    _ = M / Real.Gamma (β - α * γ) * (u - y) ^ (β - α * γ - 1) := by ring

private lemma lintegral_rpow_neg_mul_causalConv_rhoThree {α β γ r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β) (hr : 0 ≤ r) :
    ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (-(α * r) - β) *
          causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u) =
      ENNReal.ofReal (Real.Gamma (r + γ) / (α * Real.Gamma (α * r + β))) := by
  set c : ℝ := α * r + α * γ
  set d : ℝ := β - α * γ
  have hc : 0 < c := by nlinarith [mul_nonneg hα0.le hr, mul_pos hα0 hγ]
  have hd : 0 < d := by linarith
  have hcd : c + d = α * r + β := by dsimp [c, d]; ring
  have hΓd : 0 < Real.Gamma d := Real.Gamma_pos_of_pos hd
  let K : ℝ → ℝ → ℝ≥0∞ := fun u y ↦
    {p : ℝ × ℝ | p.2 < p.1}.indicator
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ (-(α * r) - β) *
        (rhoThree α β γ (p.1 - p.2) * stableSubDensity (2 * α) 1 p.2))) (u, y)
  have hKm : Measurable (Function.uncurry K) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ p.1 ^ (-(α * r) - β) *
        (rhoThree α β γ (p.1 - p.2) * stableSubDensity (2 * α) 1 p.2)) :=
      (measurable_fst.pow_const _).mul
        (((measurable_riemannLiouvilleKernel d).comp (measurable_fst.sub measurable_snd)).mul
          ((measurable_stableSubDensity (2 * α) 1).comp measurable_snd))
    exact (h1.ennreal_ofReal).indicator (measurableSet_lt measurable_snd measurable_fst)
  have hlhs : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-(α * r) - β) *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u) =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), K u y := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hint_y := (integrableOn_rhoThree_mul_stableSubDensity_Ioo hα0 hα1 hβ hu0).const_mul
      (u ^ (-(α * r) - β))
    have hsub : (∫⁻ y in Ioi (0 : ℝ), K u y) =
        ∫⁻ y in Ioo (0 : ℝ) u, ENNReal.ofReal (u ^ (-(α * r) - β) *
          (rhoThree α β γ (u - y) * stableSubDensity (2 * α) 1 y)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext y; by_cases hy0 : 0 < y <;> by_cases hyu : y < u <;> simp [K, hy0, hyu]
    rw [causalConv_def, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hint_y
      (ae_restrict_of_forall_mem measurableSet_Ioo fun y _ ↦
        mul_nonneg (Real.rpow_nonneg hu0.le _) (mul_nonneg (riemannLiouvilleKernel_nonneg hd _)
          (stableSubDensity_nonneg _ _ _))), hsub]
  rw [hlhs, lintegral_lintegral_swap hKm.aemeasurable]
  have hinner : ∀ y ∈ Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), K u y =
      ENNReal.ofReal (Real.Gamma c / Real.Gamma (c + d)) *
        ENNReal.ofReal (y ^ (-c) * stableSubDensity (2 * α) 1 y) := fun y hy ↦ by
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hsub : (∫⁻ u in Ioi (0 : ℝ), K u y) =
        ∫⁻ u in Ioi y, ENNReal.ofReal ((u ^ (-(c + d)) * (u - y) ^ (d - 1)) *
          ((Real.Gamma d)⁻¹ * stableSubDensity (2 * α) 1 y)) := by
      rw [← lintegral_indicator measurableSet_Ioi,
        ← lintegral_indicator (measurableSet_Ioi (a := y))]
      congr 1; ext u; by_cases hu0 : 0 < u <;> by_cases hyu : y < u
      · simp only [indicator_of_mem (mem_Ioi.mpr hu0), indicator_of_mem (mem_Ioi.mpr hyu),
          K, Set.mem_ofPred_eq, hyu, indicator_of_mem]
        congr 1
        rw [rhoThree_def, riemannLiouvilleKernel_of_pos d (sub_pos.mpr hyu),
          show -(α * r) - β = -(c + d) by rw [hcd]; ring]
        ring
      · simp [K, hu0, hyu]
      · exact absurd (lt_trans hy0 hyu) hu0
      · simp [K, hu0, hyu]
    obtain ⟨hbt_int, hbt_val⟩ := beta_tail_integral hc hd hy0
    have hint_u := hbt_int.mul_const ((Real.Gamma d)⁻¹ * stableSubDensity (2 * α) 1 y)
    rw [hsub, ← ofReal_integral_eq_lintegral_ofReal hint_u
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (lt_trans hy0 hu).le _)
          (Real.rpow_nonneg (sub_pos.mpr hu).le _))
          (mul_nonneg (inv_nonneg.mpr hΓd.le) (stableSubDensity_nonneg _ _ _))),
      integral_mul_const, hbt_val]
    have hcoeff_eq : y ^ (-c) * (Real.Gamma c * Real.Gamma d / Real.Gamma (c + d)) *
        ((Real.Gamma d)⁻¹ * stableSubDensity (2 * α) 1 y) =
        (Real.Gamma c / Real.Gamma (c + d)) * (y ^ (-c) * stableSubDensity (2 * α) 1 y) := by
      field_simp [hΓd.ne']
    rw [hcoeff_eq, ENNReal.ofReal_mul (div_nonneg (Real.Gamma_pos_of_pos hc).le
      (Real.Gamma_pos_of_pos (add_pos hc hd)).le)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hm_y : Measurable (fun y : ℝ ↦ ENNReal.ofReal (y ^ (-c) * stableSubDensity (2 * α) 1 y)) :=
    ((measurable_id.pow_const (-c)).mul (measurable_stableSubDensity (2 * α) 1)).ennreal_ofReal
  rw [lintegral_const_mul _ hm_y]
  have hc_lt : -α < c := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_rpow_neg_mul_stableSubDensity_of_gt hα0 hα1 hc_lt one_pos)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hy).le _) (stableSubDensity_nonneg _ _ _)),
    integral_rpow_neg_mul_stableSubDensity hα0 hα1 hc_lt one_pos, Real.one_rpow, mul_one,
    ← ENNReal.ofReal_mul (div_nonneg (Real.Gamma_pos_of_pos hc).le
      (Real.Gamma_pos_of_pos (add_pos hc hd)).le)]
  congr 1
  have hcα : c / α = r + γ := by dsimp [c]; field_simp [hα0.ne']
  have hrg : 0 < r + γ := by linarith
  have hG1 : Real.Gamma (c + 1) = c * Real.Gamma c := Real.Gamma_add_one hc.ne'
  have hG2 : Real.Gamma (r + γ + 1) = (r + γ) * Real.Gamma (r + γ) := Real.Gamma_add_one hrg.ne'
  rw [hcα, hG1, hG2, hcd]
  have hGc_ne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hGcd_ne : Real.Gamma (α * r + β) ≠ 0 :=
    (Real.Gamma_pos_of_pos (hcd ▸ add_pos hc hd)).ne'
  have hcr : c = α * (r + γ) := by dsimp [c]; ring
  rw [hcr]
  field_simp [hα0.ne', hrg.ne', hGc_ne, hGcd_ne]

/-- Integrability of $u \mapsto u^{-(\alpha r) - \beta}
\{\rho_{\alpha, \beta}^\gamma \star f_\alpha\}(u)$ on $(0, \infty)$ for $0 < \alpha < 1$,
$\gamma > 0$, $\alpha \gamma < \beta$, and $r \ge 0$. -/
theorem integrableOn_rpow_neg_mul_causalConv_rhoThree {α β γ r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β) (hr : 0 ≤ r) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ (-(α * r) - β) *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u)
      (Ioi 0) volume := by
  have hm : Measurable (fun u : ℝ ↦ u ^ (-(α * r) - β) *
      causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u) :=
    (measurable_id.pow_const _).mul
      (measurable_causalConv (measurable_riemannLiouvilleKernel _)
        (measurable_stableSubDensity (2 * α) 1))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hsame : ∫⁻ u in Ioi (0 : ℝ), ‖u ^ (-(α * r) - β) *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u‖ₑ =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-(α * r) - β) *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    exact Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _)
      (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
        (fun _ _ ↦ stableSubDensity_nonneg _ _ _) u))
  rw [hsame, lintegral_rpow_neg_mul_causalConv_rhoThree hα0 hα1 hγ hβ hr]
  exact ENNReal.ofReal_lt_top

/-- Exact negative moment of the unit-scale causal convolution: for $0 < \alpha < 1$,
$\gamma > 0$, $\alpha \gamma < \beta$, and $r \ge 0$,
$$\int_0^\infty u^{-\alpha r - \beta} \{\rho_{\alpha, \beta}^\gamma \star f_\alpha\}(u)\,du
  = \frac{\Gamma(r + \gamma)}{\alpha\,\Gamma(\alpha r + \beta)}.$$ -/
theorem integral_rpow_neg_mul_causalConv_rhoThree {α β γ r : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β) (hr : 0 ≤ r) :
    ∫ u in Ioi (0 : ℝ),
        u ^ (-(α * r) - β) * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u =
      Real.Gamma (r + γ) / (α * Real.Gamma (α * r + β)) := by
  have hint := integrableOn_rpow_neg_mul_causalConv_rhoThree hα0 hα1 hγ hβ hr
  have hlint := lintegral_rpow_neg_mul_causalConv_rhoThree hα0 hα1 hγ hβ hr
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _)
        (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
          (fun _ _ ↦ stableSubDensity_nonneg _ _ _) u))] at hlint
  have hlhs_nn : 0 ≤ ∫ u in Ioi (0 : ℝ), u ^ (-(α * r) - β) *
      causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.le _)
        (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
          (fun _ _ ↦ stableSubDensity_nonneg _ _ _) u)
  have hpos1 : 0 < r + γ := by linarith
  have hpos2 : 0 < α * r + β := by nlinarith [mul_nonneg hα0.le hr, mul_pos hα0 hγ]
  have hrhs_nn : 0 ≤ Real.Gamma (r + γ) / (α * Real.Gamma (α * r + β)) :=
    div_nonneg (Real.Gamma_pos_of_pos hpos1).le (mul_pos hα0 (Real.Gamma_pos_of_pos hpos2)).le
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hlint

end Papers.arxiv_2301_01466
