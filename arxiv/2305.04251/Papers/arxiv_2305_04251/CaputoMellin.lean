module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Pagnini and Claudio Runfola,
   "Mellin definition of the fractional Laplacian", arXiv:2305.04251v2 (main.tex, 2023-05-07),
   https://arxiv.org/abs/2305.04251v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Analysis.MellinTransform.Differential
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Mellin Transforms of Riemann--Liouville Integrals and Caputo Derivatives

This module formalizes Podlubny's Mellin transform formula (`\cite[Section 2.10.4]{podlubny-1999}`)
for the left-sided Riemann--Liouville fractional integral and Caputo fractional derivative,
together with the Gamma-reflection trigonometric identity connecting the Riesz and Caputo Mellin
prefactors from Gianni Pagnini and Claudio Runfola, *Mellin definition of the fractional Laplacian*
(`arXiv:2305.04251`, `main.tex`, Sections 2 and 3.2):

- `Papers.«arxiv-2305.04251».mellin_riemannLiouvilleIntegral_and_convergent` and
  `Papers.«arxiv-2305.04251».mellin_riemannLiouvilleIntegral`: Fubini--Tonelli convergence and
  Mellin transform of `MeasureTheory.riemannLiouvilleIntegral β 0 g`:
  `\mathcal{M}(J^\beta g)(s) = \frac{\Gamma(1 - (s + \beta))}{\Gamma(1 - s)}
  \mathcal{M} g(s + \beta)` for `s.re + \beta < 1`.
- `Papers.«arxiv-2305.04251».mellin_iteratedDeriv`: Mellin transform of `iteratedDeriv m \phi` on
  `(0, \infty)` under Mellin convergence of all intermediate derivatives (`\eqref{cond:DRDC}`).
- `Papers.«arxiv-2305.04251».mellin_caputoDerivOrder`: Podlubny's Mellin formula for
  `MeasureTheory.caputoDerivOrder m \alpha 0 \phi`:
  `\mathcal{M}({}^C D_{0^+}^{m, \alpha} \phi)(s) =
  \frac{\Gamma(1 - (s - \alpha))}{\Gamma(1 - s)} \mathcal{M} \phi(s - \alpha)`.
- `Papers.«arxiv-2305.04251».riesz_gamma_factor_eq_sin_ratio_mul_caputo_factor`: exact
  Gamma-reflection trigonometric identity used in **Remark `\ref{rem:RC}` (`\eqref{eq:RC}`)**.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace

namespace Papers.arxiv_2305_04251

/-! ### Mellin transform of Riemann--Liouville integrals and Caputo derivatives -/

section CaputoMellin

private lemma ofReal_rpow_cpow_rc {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ((r : ℂ)) ^ w = Complex.exp (Complex.log r * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_log hr.le]

private lemma integrableOn_beta_Ioi_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * (1 + u) ^ (-(a + b))) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (-b - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ u ^ (a - 1) * (1 + u) ^ (-(a + b))) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (a - 1) * (1 + u) ^ (-(a + b))) (Ioi 0) :=
      (continuousOn_id.rpow_const fun x (hx : x ∈ Ioi 0) ↦ Or.inl hx.ne').mul
        ((continuousOn_const.add continuousOn_id).rpow_const fun x (hx : x ∈ Ioi 0) ↦
          Or.inl (by dsimp; linarith [mem_Ioi.mp hx]))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine h1.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h1u : 1 ≤ 1 + u := by linarith [hu.1]
    have hle : (1 + u) ^ (-(a + b)) ≤ 1 := by
      calc (1 + u) ^ (-(a + b)) ≤ (1 : ℝ) ^ (-(a + b)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one h1u (by linarith)
        _ = 1 := Real.one_rpow _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
      (Real.rpow_nonneg (by linarith [hu.1]) _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _) hle
  · refine h2.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hle : (1 + u) ^ (-(a + b)) ≤ u ^ (-(a + b)) :=
      Real.rpow_le_rpow_of_nonpos hu0 (by linarith) (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _)
      (Real.rpow_nonneg (by linarith) _))]
    calc u ^ (a - 1) * (1 + u) ^ (-(a + b))
        ≤ u ^ (a - 1) * u ^ (-(a + b)) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hu0.le _)
      _ = u ^ (-b - 1) := by
          rw [← Real.rpow_add hu0]
          congr 1
          ring

private lemma beta_integral_Ioi_shift {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (a - 1) * ((1 + u : ℝ) : ℂ) ^ (-(a + b))) =
      Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b) := by
  have hab_re : 0 < (a + b).re := by simp only [Complex.add_re]; linarith
  have hGab_ne : Complex.Gamma (a + b) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hab_re
  let G : ℝ × ℝ → ℂ := fun p ↦
    (p.1 : ℂ) ^ (a - 1) *
      ((p.2 : ℂ) ^ (a + b - 1) * Complex.exp (-(((1 + p.1 : ℝ) : ℂ) * p.2)))
  have hmeas : AEStronglyMeasurable G
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hm : Measurable G := by dsimp only [G]; fun_prop
    exact hm.aestronglyMeasurable
  have hprod : Integrable G ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have h1u : 0 < 1 + u := by linarith
      have hdom : IntegrableOn (fun t : ℝ ↦
            u ^ (a.re - 1) * (t ^ ((a + b).re - 1) * Real.exp (-((1 + u) * t)))) (Ioi 0) :=
        (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hab_re h1u).const_mul _
      have hmeas_u : AEStronglyMeasurable (fun t : ℝ ↦ G (u, t)) (volume.restrict (Ioi 0)) := by
        have hm : Measurable fun t : ℝ ↦ G (u, t) := by dsimp only [G]; fun_prop
        exact hm.aestronglyMeasurable
      refine hdom.mono' hmeas_u ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hre_exp : (-(((1 + u : ℝ) : ℂ) * (t : ℂ))).re = -((1 + u) * t) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
      dsimp only [G]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp, hre_exp]
      simp only [Complex.sub_re, Complex.one_re, le_rfl]
    · have hint_u : IntegrableOn (fun u : ℝ ↦
            Real.Gamma (a + b).re * (u ^ (a.re - 1) * (1 + u) ^ (-(a.re + b.re)))) (Ioi 0) :=
        (integrableOn_beta_Ioi_real ha hb).const_mul _
      have hmeas_outer : AEStronglyMeasurable (fun u : ℝ ↦
            ∫ t in Ioi (0 : ℝ), ‖G (u, t)‖) (volume.restrict (Ioi 0)) :=
        hmeas.norm.integral_prod_right'
      refine hint_u.mono' hmeas_outer ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have h1u : 0 < 1 + u := by linarith
      have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), ‖G (u, t)‖ := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hcongr : (∫ t in Ioi (0 : ℝ), ‖G (u, t)‖) =
          u ^ (a.re - 1) *
            ∫ t in Ioi (0 : ℝ), t ^ ((a + b).re - 1) * Real.exp (-((1 + u) * t)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hre_exp : (-(((1 + u : ℝ) : ℂ) * (t : ℂ))).re = -((1 + u) * t) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
        dsimp only [G]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu,
          Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp, hre_exp]
        simp only [Complex.sub_re, Complex.one_re]
      rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hab_re h1u, one_div,
        Real.inv_rpow h1u.le, ← Real.rpow_neg h1u.le, Complex.add_re]
      exact le_of_eq (by ring)
  have hu_outer : (∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), G (u, t)) =
      Complex.Gamma (a + b) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (a - 1) * ((1 + u : ℝ) : ℂ) ^ (-(a + b)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have h1u : 0 < 1 + u := by linarith
    dsimp only [G]
    rw [integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi hab_re h1u]
    have hpow : (1 / ((1 + u : ℝ) : ℂ)) ^ (a + b) = ((1 + u : ℝ) : ℂ) ^ (-(a + b)) := by
      have h1u_inv_pos : 0 < (1 + u) ^ (-1 : ℝ) := Real.rpow_pos_of_pos h1u (-1)
      have hinv : (1 / ((1 + u : ℝ) : ℂ)) = (((1 + u) ^ (-1 : ℝ) : ℝ) : ℂ) := by
        rw [Real.rpow_neg_one, Complex.ofReal_inv, one_div]
      rw [hinv, ofReal_rpow_cpow_rc h1u_inv_pos, ofReal_rpow_cpow_rc h1u,
        ← Complex.ofReal_log h1u_inv_pos.le, ← Complex.ofReal_log h1u.le, Real.log_rpow h1u]
      congr 1
      push_cast
      ring
    rw [hpow]
    ring
  have ht_outer : (∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), G (u, t)) =
      Complex.Gamma a * Complex.Gamma b := by
    have hinner : ∀ t : ℝ, 0 < t →
        (∫ u in Ioi (0 : ℝ), G (u, t)) =
        Complex.Gamma a * ((t : ℂ) ^ (b - 1) * Complex.exp (-(t : ℂ))) := by
      intro t ht
      have hrew : (fun u : ℝ ↦ G (u, t)) =
          fun u : ℝ ↦ ((t : ℂ) ^ (a + b - 1) * Complex.exp (-(t : ℂ))) *
            ((u : ℂ) ^ (a - 1) * Complex.exp (-((t : ℂ) * u))) := by
        ext u
        dsimp only [G]
        have hexp : -(((1 + u : ℝ) : ℂ) * t) = -(t : ℂ) + -((t : ℂ) * u) := by push_cast; ring
        rw [hexp, Complex.exp_add]
        ring
      rw [hrew, integral_const_mul, Complex.integral_cpow_mul_exp_neg_mul_Ioi ha ht]
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hpow : (1 / (t : ℂ)) ^ a = (t : ℂ) ^ (-a) := by
        have ht_inv_pos : 0 < t ^ (-1 : ℝ) := Real.rpow_pos_of_pos ht (-1)
        have hinv : (1 / (t : ℂ)) = ((t ^ (-1 : ℝ) : ℝ) : ℂ) := by
          rw [Real.rpow_neg_one, Complex.ofReal_inv, one_div]
        rw [hinv, ofReal_rpow_cpow_rc ht_inv_pos, ofReal_rpow_cpow_rc ht,
          ← Complex.ofReal_log ht_inv_pos.le, ← Complex.ofReal_log ht.le, Real.log_rpow ht]
        congr 1
        push_cast
        ring
      have ht_comb : (t : ℂ) ^ (a + b - 1) * (t : ℂ) ^ (-a) = (t : ℂ) ^ (b - 1) := by
        rw [← Complex.cpow_add _ _ ht0]
        congr 1
        ring
      rw [hpow]
      calc (t : ℂ) ^ (a + b - 1) * Complex.exp (-(t : ℂ)) * ((t : ℂ) ^ (-a) * Complex.Gamma a)
          = Complex.Gamma a *
              (((t : ℂ) ^ (a + b - 1) * (t : ℂ) ^ (-a)) * Complex.exp (-(t : ℂ))) := by
            ring
        _ = Complex.Gamma a * ((t : ℂ) ^ (b - 1) * Complex.exp (-(t : ℂ))) := by rw [ht_comb]
    have hcongr_t : (∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), G (u, t)) =
        Complex.Gamma a * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * Complex.exp (-((1 : ℝ) * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [hinner t ht]
      simp
    rw [hcongr_t, Complex.integral_cpow_mul_exp_neg_mul_Ioi hb zero_lt_one]
    simp
  have hswap := integral_integral_swap
    (μ := volume.restrict (Ioi 0)) (ν := volume.restrict (Ioi 0)) (f := fun u t ↦ G (u, t)) hprod
  rw [hu_outer, ht_outer] at hswap
  rw [eq_div_iff_mul_eq hGab_ne, mul_comm]
  exact hswap

private lemma integrableOn_Ioi_shift_rpow_real {τ : ℝ} (hτ : 0 < τ) {β r : ℝ} (hβ : 0 < β)
    (hrβ : r + β < 1) :
    IntegrableOn (fun x : ℝ ↦ x ^ (r - 1) * (x - τ) ^ (β - 1)) (Ioi τ) := by
  have hb : IntegrableOn (fun u : ℝ ↦ u ^ (β - 1) * (1 + u) ^ (-(β + (1 - (r + β))))) (Ioi 0) :=
    integrableOn_beta_Ioi_real hβ (by linarith)
  have hb0 : IntegrableOn
      (fun u : ℝ ↦ u ^ (β - 1) * (1 + u) ^ (-(β + (1 - (r + β))))) (Ioi (τ⁻¹ * 0)) := by
    rwa [mul_zero]
  have hscaled : IntegrableOn
      (fun u : ℝ ↦ (τ⁻¹ * u) ^ (β - 1) * (1 + τ⁻¹ * u) ^ (-(β + (1 - (r + β))))) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ u ^ (β - 1) * (1 + u) ^ (-(β + (1 - (r + β))))) 0 (inv_pos.mpr hτ)).mpr hb0
  have hmul : IntegrableOn
      (fun v : ℝ ↦ τ ^ (r + β - 2) *
        ((τ⁻¹ * v) ^ (β - 1) * (1 + τ⁻¹ * v) ^ (-(β + (1 - (r + β)))))) (Ioi 0) :=
    hscaled.const_mul (τ ^ (r + β - 2))
  have hv : IntegrableOn (fun v : ℝ ↦ (τ + v) ^ (r - 1) * v ^ (β - 1)) (Ioi 0) := by
    refine hmul.congr_fun (fun v (hv : 0 < v) ↦ ?_) measurableSet_Ioi
    dsimp only
    have h1v : 0 < 1 + τ⁻¹ * v := by positivity
    have hτv : τ + v = τ * (1 + τ⁻¹ * v) := by field_simp [hτ.ne']
    have hexp_b : -(β + (1 - (r + β))) = r - 1 := by ring
    rw [hτv, hexp_b, Real.mul_rpow hτ.le h1v.le, Real.mul_rpow (inv_pos.mpr hτ).le hv.le,
      Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le]
    have hτ_comb : τ ^ (r + β - 2) * τ ^ (-(β - 1)) = τ ^ (r - 1) := by
      rw [← Real.rpow_add hτ]
      congr 1
      ring
    calc τ ^ (r + β - 2) * (τ ^ (-(β - 1)) * v ^ (β - 1) * (1 + τ⁻¹ * v) ^ (r - 1))
        = (τ ^ (r + β - 2) * τ ^ (-(β - 1))) * (1 + τ⁻¹ * v) ^ (r - 1) * v ^ (β - 1) := by ring
      _ = τ ^ (r - 1) * (1 + τ⁻¹ * v) ^ (r - 1) * v ^ (β - 1) := by rw [hτ_comb]
  rw [← integrable_indicator_iff (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] at hv
  rw [← integrable_indicator_iff (measurableSet_Ioi : MeasurableSet (Ioi τ))]
  have hemp := (measurePreserving_add_right volume (-τ)).integrable_comp_emb
    (g := (Ioi (0 : ℝ)).indicator fun v : ℝ ↦ (τ + v) ^ (r - 1) * v ^ (β - 1))
    (Homeomorph.addRight (-τ)).measurableEmbedding
  refine (hemp.mpr hv).congr (.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, indicator, mem_Ioi]
  split_ifs with h1 h2 h2
  · congr 1
    · congr 1; ring
  · exfalso; linarith
  · exfalso; linarith
  · rfl

private lemma beta_integral_Ioi_shift_tau {τ : ℝ} (hτ : 0 < τ) {β : ℝ} (hβ : 0 < β) {s : ℂ}
    (hsβ : s.re + β < 1) :
    (∫ x in Ioi τ, (x : ℂ) ^ (s - 1) * ((x - τ : ℝ) : ℂ) ^ ((β : ℂ) - 1)) =
      (τ : ℂ) ^ (s + (β : ℂ) - 1) *
        (Complex.Gamma (β : ℂ) * Complex.Gamma (1 - (s + (β : ℂ))) / Complex.Gamma (1 - s)) := by
  have hshift : (∫ x in Ioi τ, (x : ℂ) ^ (s - 1) * ((x - τ : ℝ) : ℂ) ^ ((β : ℂ) - 1)) =
      ∫ v in Ioi (0 : ℝ), ((τ + v : ℝ) : ℂ) ^ (s - 1) * (v : ℂ) ^ ((β : ℂ) - 1) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self (μ := volume) _ τ]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [indicator, mem_Ioi]
    split_ifs with h1 h2 h2
    · rw [add_comm v τ, add_sub_cancel_left]
    · exfalso; linarith
    · exfalso; linarith
    · rfl
  have hscale : (∫ v in Ioi (0 : ℝ), ((τ + v : ℝ) : ℂ) ^ (s - 1) * (v : ℂ) ^ ((β : ℂ) - 1)) =
      (τ : ℂ) * ∫ u in Ioi (0 : ℝ),
        ((τ + τ * u : ℝ) : ℂ) ^ (s - 1) * ((τ * u : ℝ) : ℂ) ^ ((β : ℂ) - 1) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi'
      (fun v : ℝ ↦ ((τ + v : ℝ) : ℂ) ^ (s - 1) * (v : ℂ) ^ ((β : ℂ) - 1)) 0 hτ
    rw [mul_zero] at hcomp
    rw [← hcomp, Complex.real_smul]
  rw [hshift, hscale]
  have hinner : (∫ u in Ioi (0 : ℝ),
        ((τ + τ * u : ℝ) : ℂ) ^ (s - 1) * ((τ * u : ℝ) : ℂ) ^ ((β : ℂ) - 1)) =
      ((τ : ℂ) ^ (s - 1) * (τ : ℂ) ^ ((β : ℂ) - 1)) *
        ∫ u in Ioi (0 : ℝ),
          (u : ℂ) ^ ((β : ℂ) - 1) * ((1 + u : ℝ) : ℂ) ^ (-((β : ℂ) + (1 - (s + (β : ℂ))))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have h1u : 0 < 1 + u := by linarith
    have hτu : 0 < τ * u := mul_pos hτ hu
    have hτ1u : 0 < τ * (1 + u) := mul_pos hτ h1u
    have hrew1 : τ + τ * u = τ * (1 + u) := by ring
    rw [hrew1, ofReal_rpow_cpow_rc hτ1u, ofReal_rpow_cpow_rc hτu,
      ofReal_rpow_cpow_rc hτ (s - 1), ofReal_rpow_cpow_rc hτ ((β : ℂ) - 1),
      ofReal_rpow_cpow_rc h1u, ofReal_rpow_cpow_rc hu,
      ← Complex.ofReal_log hτ1u.le, ← Complex.ofReal_log hτu.le, ← Complex.ofReal_log hτ.le,
      ← Complex.ofReal_log h1u.le, ← Complex.ofReal_log hu.le,
      Real.log_mul hτ.ne' h1u.ne', Real.log_mul hτ.ne' hu.ne']
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]
    have hexp_eq : -((β : ℂ) + (1 - (s + (β : ℂ)))) = s - 1 := by ring
    rw [hexp_eq]
    ring
  rw [hinner, beta_integral_Ioi_shift (a := (β : ℂ)) (b := 1 - (s + (β : ℂ)))
    (by simp [hβ]) (by simp; linarith)]
  have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hτ_pow : (τ : ℂ) * ((τ : ℂ) ^ (s - 1) * (τ : ℂ) ^ ((β : ℂ) - 1)) =
      (τ : ℂ) ^ (s + (β : ℂ) - 1) := by
    calc (τ : ℂ) * ((τ : ℂ) ^ (s - 1) * (τ : ℂ) ^ ((β : ℂ) - 1))
        = (τ : ℂ) ^ (1 : ℂ) * (τ : ℂ) ^ (s - 1) * (τ : ℂ) ^ ((β : ℂ) - 1) := by
          rw [Complex.cpow_one, mul_assoc]
      _ = (τ : ℂ) ^ (1 + (s - 1) + ((β : ℂ) - 1)) := by
          rw [← Complex.cpow_add _ _ hτ0, ← Complex.cpow_add _ _ hτ0]
      _ = (τ : ℂ) ^ (s + (β : ℂ) - 1) := by congr 1; ring
  have h1s_eq : (β : ℂ) + (1 - (s + (β : ℂ))) = 1 - s := by ring
  rw [h1s_eq]
  calc (τ : ℂ) * (((τ : ℂ) ^ (s - 1) * (τ : ℂ) ^ ((β : ℂ) - 1)) *
        (Complex.Gamma (β : ℂ) * Complex.Gamma (1 - (s + (β : ℂ))) / Complex.Gamma (1 - s)))
      = ((τ : ℂ) * ((τ : ℂ) ^ (s - 1) * (τ : ℂ) ^ ((β : ℂ) - 1))) *
          (Complex.Gamma (β : ℂ) * Complex.Gamma (1 - (s + (β : ℂ))) / Complex.Gamma (1 - s)) := by
        ring
    _ = (τ : ℂ) ^ (s + (β : ℂ) - 1) *
          (Complex.Gamma (β : ℂ) * Complex.Gamma (1 - (s + (β : ℂ))) / Complex.Gamma (1 - s)) := by
        rw [hτ_pow]

private lemma beta_integral_Ioi_shift_tau_real {τ : ℝ} (hτ : 0 < τ) {β r : ℝ} (hβ : 0 < β)
    (hrβ : r + β < 1) :
    (∫ x in Ioi τ, x ^ (r - 1) * (x - τ) ^ (β - 1)) =
      τ ^ (r + β - 1) * (Real.Gamma β * Real.Gamma (1 - (r + β)) / Real.Gamma (1 - r)) := by
  have hc := beta_integral_Ioi_shift_tau hτ hβ (s := (r : ℂ)) (by simpa using hrβ)
  have hre := congrArg Complex.re hc
  have hlhs : ((∫ x in Ioi τ, (x : ℂ) ^ ((r : ℂ) - 1) * ((x - τ : ℝ) : ℂ) ^ ((β : ℂ) - 1))).re =
      ∫ x in Ioi τ, x ^ (r - 1) * (x - τ) ^ (β - 1) := by
    have hcongr : (∫ x in Ioi τ, (x : ℂ) ^ ((r : ℂ) - 1) * ((x - τ : ℝ) : ℂ) ^ ((β : ℂ) - 1)) =
        ∫ x in Ioi τ, Complex.ofRealCLM (x ^ (r - 1) * (x - τ) ^ (β - 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : τ < x) ↦ ?_
      have hx0 : 0 < x := hτ.trans hx
      have hxt : 0 < x - τ := sub_pos.mpr hx
      have hr1 : ((r : ℂ) - 1) = ((r - 1 : ℝ) : ℂ) := by push_cast; ring
      have hβ1 : ((β : ℂ) - 1) = ((β - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hr1, hβ1, ← Complex.ofReal_cpow hx0.le, ← Complex.ofReal_cpow hxt.le]
      simp [Complex.ofReal_mul]
    rw [hcongr, Complex.ofRealCLM.integral_comp_comm (integrableOn_Ioi_shift_rpow_real hτ hβ hrβ)]
    simp
  have hrhs : ((τ : ℂ) ^ ((r : ℂ) + (β : ℂ) - 1) *
        (Complex.Gamma (β : ℂ) * Complex.Gamma (1 - ((r : ℂ) + (β : ℂ))) /
          Complex.Gamma (1 - (r : ℂ)))).re =
      τ ^ (r + β - 1) * (Real.Gamma β * Real.Gamma (1 - (r + β)) / Real.Gamma (1 - r)) := by
    have hexp1 : ((r : ℂ) + (β : ℂ) - 1) = ((r + β - 1 : ℝ) : ℂ) := by push_cast; ring
    have hexp2 : 1 - ((r : ℂ) + (β : ℂ)) = ((1 - (r + β) : ℝ) : ℂ) := by push_cast; ring
    have hexp3 : 1 - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; ring
    rw [hexp1, hexp2, hexp3, ← Complex.ofReal_cpow hτ.le, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    norm_cast
  rw [hlhs, hrhs] at hre
  exact hre

/-- Joint Fubini-Tonelli convergence and Mellin evaluation for the left-sided Riemann--Liouville
fractional integral `J_{0^+}^\beta g` of order `β > 0` on `0 < s.re < 1 - β`. -/
theorem mellin_riemannLiouvilleIntegral_and_convergent {β : ℝ} (hβ : 0 < β) {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0))) {s : ℂ}
    (hsβ : s.re + β < 1) (hg_conv : MellinConvergent g (s + (β : ℂ))) :
    MellinConvergent (riemannLiouvilleIntegral β 0 g) s ∧
      mellin (riemannLiouvilleIntegral β 0 g) s =
        (Complex.Gamma (1 - (s + (β : ℂ))) / Complex.Gamma (1 - s)) *
          mellin g (s + (β : ℂ)) := by
  have hGβ_pos : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGβ_ne : Complex.Gamma (β : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hβ])
  have hG1s_ne : Complex.Gamma (1 - s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  let F : ℝ × ℝ → ℂ := fun p ↦
    if p.2 < p.1 then
      (p.1 : ℂ) ^ (s - 1) * (((p.1 - p.2) ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * g p.2
    else 0
  have hmeas_F : AEStronglyMeasurable F
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      isOpen_lt continuous_snd continuous_fst |>.measurableSet
    have hm_expr : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          (p.1 : ℂ) ^ (s - 1) * (((p.1 - p.2) ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * g p.2)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      have hm1 : Measurable fun p : ℝ × ℝ ↦
          (p.1 : ℂ) ^ (s - 1) * (((p.1 - p.2) ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) := by
        fun_prop
      exact hm1.aestronglyMeasurable.mul (hg_meas.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
    exact hm_expr.restrict.piecewise hset.nullMeasurableSet aestronglyMeasurable_zero
  have hprod : Integrable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hmeas_F]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      change IntegrableOn (fun r ↦ F (r, τ)) (Ioi (0 : ℝ))
      rw [← integrable_indicator_iff (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
      have hdom : Integrable ((Ioi τ).indicator fun r : ℝ ↦
            (‖g τ‖ / Real.Gamma β) * (r ^ (s.re - 1) * (r - τ) ^ (β - 1))) volume := by
        rw [integrable_indicator_iff (measurableSet_Ioi : MeasurableSet (Ioi τ))]
        exact (integrableOn_Ioi_shift_rpow_real hτ hβ hsβ).const_mul _
      have hm_r : Measurable fun r : ℝ ↦ F (r, τ) := by
        dsimp only [F]
        refine Measurable.ite (measurableSet_Ioi (a := τ)) ?_ measurable_const
        fun_prop
      refine hdom.mono' (hm_r.aestronglyMeasurable.indicator measurableSet_Ioi) ?_
      filter_upwards with r
      simp only [F, indicator, mem_Ioi]
      split_ifs with h1 h2 h2
      · have hrt : 0 < r - τ := sub_pos.mpr h2
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h1,
          Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hrt.le _)
            hGβ_pos.le)]
        simp only [Complex.sub_re, Complex.one_re]
        linarith [show r ^ (s.re - 1) * ((r - τ) ^ (β - 1) / Real.Gamma β) * ‖g τ‖ =
          ‖g τ‖ / Real.Gamma β * (r ^ (s.re - 1) * (r - τ) ^ (β - 1)) by ring]
      · simp
      · exfalso; exact h1 (hτ.trans h2)
      · simp
    · have hg_norm : IntegrableOn
          (fun τ : ℝ ↦ ‖(τ : ℂ) ^ (s + (β : ℂ) - 1) • g τ‖) (Ioi 0) :=
        hg_conv.norm
      have hint_τ : IntegrableOn (fun τ : ℝ ↦
            (Real.Gamma (1 - (s.re + β)) / Real.Gamma (1 - s.re)) *
              (τ ^ ((s + (β : ℂ)).re - 1) * ‖g τ‖)) (Ioi 0) := by
        refine IntegrableOn.congr_fun
          (hg_norm.const_mul (Real.Gamma (1 - (s.re + β)) / Real.Gamma (1 - s.re)))
          (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
        simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hτ, Complex.sub_re,
          Complex.one_re]
      have hswap_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖F (p.2, p.1)‖)
          ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
        hmeas_F.norm.comp_measurePreserving Measure.measurePreserving_swap
      have hmeas_outer : AEStronglyMeasurable (fun τ : ℝ ↦
            ∫ r in Ioi (0 : ℝ), ‖F (r, τ)‖) (volume.restrict (Ioi 0)) :=
        hswap_meas.integral_prod_right'
      refine hint_τ.mono' hmeas_outer ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      have hnn : 0 ≤ ∫ r in Ioi (0 : ℝ), ‖F (r, τ)‖ := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hcongr_r : (∫ r in Ioi (0 : ℝ), ‖F (r, τ)‖) =
          (‖g τ‖ / Real.Gamma β) * ∫ r in Ioi τ, r ^ (s.re - 1) * (r - τ) ^ (β - 1) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun r ↦ ?_)
        simp only [F, indicator, mem_Ioi]
        split_ifs with h1 h2 h2
        · have hrt : 0 < r - τ := sub_pos.mpr h2
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h1,
            Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hrt.le _)
              hGβ_pos.le)]
          simp only [Complex.sub_re, Complex.one_re]
          ring
        · simp
        · exfalso; exact h1 (hτ.trans h2)
        · simp
      rw [hcongr_r, beta_integral_Ioi_shift_tau_real hτ hβ hsβ]
      have hexp_re : (s + (β : ℂ)).re - 1 = s.re + β - 1 := by simp [add_sub_assoc]
      rw [hexp_re]
      have hG_cancel : (‖g τ‖ / Real.Gamma β) *
            (τ ^ (s.re + β - 1) *
              (Real.Gamma β * Real.Gamma (1 - (s.re + β)) / Real.Gamma (1 - s.re))) =
          (Real.Gamma (1 - (s.re + β)) / Real.Gamma (1 - s.re)) *
            (τ ^ (s.re + β - 1) * ‖g τ‖) := by
        field_simp [hGβ_pos.ne']
      rw [hG_cancel]
  have hconv_lhs : MellinConvergent (riemannLiouvilleIntegral β 0 g) s := by
    have hleft : IntegrableOn (fun r : ℝ ↦ ∫ τ in Ioi (0 : ℝ), ‖F (r, τ)‖) (Ioi 0) :=
      show Integrable _ (volume.restrict (Ioi 0)) from hprod.norm.integral_prod_left
    have hmeas_lhs : AEStronglyMeasurable
        (fun r : ℝ ↦ (r : ℂ) ^ (s - 1) • riemannLiouvilleIntegral β 0 g r)
        (volume.restrict (Ioi 0)) := by
      have hm1 : Measurable fun r : ℝ ↦ (r : ℂ) ^ (s - 1) := by fun_prop
      have hm2 : AEStronglyMeasurable (fun r : ℝ ↦ ∫ τ in Ioi (0 : ℝ),
            if τ < r then (((r - τ) ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * g τ else 0)
          (volume.restrict (Ioi 0)) := by
        have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
          isOpen_lt continuous_snd continuous_fst |>.measurableSet
        have hker : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
              if p.2 < p.1 then (((p.1 - p.2) ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) * g p.2 else 0)
            ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
          have hm_k : Measurable fun p : ℝ × ℝ ↦
              (((p.1 - p.2) ^ (β - 1) / Real.Gamma β : ℝ) : ℂ) := by fun_prop
          exact (hm_k.aestronglyMeasurable.mul (hg_meas.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)).restrict.piecewise hset.nullMeasurableSet
            aestronglyMeasurable_zero
        exact hker.integral_prod_right'
      refine (hm1.aestronglyMeasurable.mul hm2).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      dsimp only [Pi.mul_apply]
      rw [smul_eq_mul, riemannLiouvilleIntegral_def, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioo]
      congr 1
      refine integral_congr_ae (.of_forall fun τ ↦ ?_)
      simp only [indicator, mem_Ioi, mem_Ioo, Complex.real_smul]
      split_ifs with h1 h2 h3 h3 h3
      · rfl
      · exfalso; exact h3 ⟨h1, h2⟩
      · exfalso; exact h2 h3.2
      · rfl
      · exfalso; exact h1 h3.1
      · rfl
    refine hleft.mono' hmeas_lhs ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [smul_eq_mul, norm_mul, riemannLiouvilleIntegral_def]
    calc ‖(r : ℂ) ^ (s - 1)‖ *
          ‖∫ τ in Ioo 0 r, ((r - τ) ^ (β - 1) / Real.Gamma β) • g τ‖
        ≤ ‖(r : ℂ) ^ (s - 1)‖ *
            ∫ τ in Ioo 0 r, ‖((r - τ) ^ (β - 1) / Real.Gamma β) • g τ‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
      _ = ∫ τ in Ioi (0 : ℝ), ‖F (r, τ)‖ := by
          rw [← integral_const_mul]
          change ∫ τ in Ioo 0 r, ‖(r : ℂ) ^ (s - 1)‖ * ‖((r - τ) ^ (β - 1) / Real.Gamma β) • g τ‖ =
            ∫ τ in Ioi (0 : ℝ), ‖F (r, τ)‖
          rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
          refine integral_congr_ae (.of_forall fun τ ↦ ?_)
          by_cases hτr : τ ∈ Ioo 0 r
          · have hτ0 : τ ∈ Ioi (0 : ℝ) := hτr.1
            have hτlt : τ < r := hτr.2
            simp [F, indicator_of_mem hτr, indicator_of_mem hτ0, hτlt, Complex.real_smul]
            ring
          · rw [indicator_of_notMem hτr]
            by_cases hτ0 : τ ∈ Ioi (0 : ℝ)
            · have hnlt : ¬(τ < r) := fun hlt ↦ hτr ⟨hτ0, hlt⟩
              simp [F, indicator_of_mem hτ0, hnlt]
            · simp [indicator_of_notMem hτ0]
  refine ⟨hconv_lhs, ?_⟩
  have hswap := integral_integral_swap
    (μ := volume.restrict (Ioi 0)) (ν := volume.restrict (Ioi 0)) (f := fun r τ ↦ F (r, τ)) hprod
  have hleft_eq : (∫ r in Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ), F (r, τ)) =
      mellin (riemannLiouvilleIntegral β 0 g) s := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [smul_eq_mul, riemannLiouvilleIntegral_def, ← integral_const_mul,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    simp only [F, indicator, mem_Ioi, mem_Ioo, Complex.real_smul]
    split_ifs with h1 h2 h3 h3 h3
    · ring
    · exfalso; exact h3 ⟨h1, h2⟩
    · exfalso; exact h2 h3.2
    · simp
    · exfalso; exact h1 h3.1
    · simp
  have hright_eq : (∫ τ in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F (r, τ)) =
      (Complex.Gamma (1 - (s + (β : ℂ))) / Complex.Gamma (1 - s)) *
        mellin g (s + (β : ℂ)) := by
    rw [mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    have hinner : (∫ r in Ioi (0 : ℝ), F (r, τ)) =
        (g τ / Complex.Gamma (β : ℂ)) *
          ∫ r in Ioi τ, (r : ℂ) ^ (s - 1) * ((r - τ : ℝ) : ℂ) ^ ((β : ℂ) - 1) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      simp only [F, indicator, mem_Ioi]
      split_ifs with h1 h2 h2
      · have hrt : 0 < r - τ := sub_pos.mpr h2
        have hβ1 : ((β : ℂ) - 1) = ((β - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hβ1, ← Complex.ofReal_cpow hrt.le, Complex.ofReal_div, Complex.Gamma_ofReal]
        ring
      · simp
      · exfalso; exact h1 (hτ.trans h2)
      · simp
    rw [hinner, beta_integral_Ioi_shift_tau hτ hβ hsβ, smul_eq_mul]
    field_simp [hGβ_ne, hG1s_ne]
  rw [← hleft_eq, ← hright_eq, hswap]

/-- Mellin transform of the left-sided Riemann--Liouville fractional integral `J_{0^+}^\beta g`
of order `β > 0`: `\mathcal{M}(J^\beta g)(s) = \frac{\Gamma(1 - (s + \beta))}{\Gamma(1 - s)}
\mathcal{M} g(s + \beta)` for `s.re + β < 1`. -/
theorem mellin_riemannLiouvilleIntegral {β : ℝ} (hβ : 0 < β) {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0))) {s : ℂ}
    (hsβ : s.re + β < 1) (hg_conv : MellinConvergent g (s + (β : ℂ))) :
    mellin (riemannLiouvilleIntegral β 0 g) s =
      (Complex.Gamma (1 - (s + (β : ℂ))) / Complex.Gamma (1 - s)) *
        mellin g (s + (β : ℂ)) :=
  (mellin_riemannLiouvilleIntegral_and_convergent hβ hg_meas hsβ hg_conv).2

/-- Mellin transform of the `m`-th derivative `iteratedDeriv m \phi` on `(0, \infty)` under Mellin
convergence of all intermediate derivatives `k \le m` (`\eqref{cond:DRDC}`). -/
theorem mellin_iteratedDeriv : ∀ (m : ℕ) {φ : ℝ → ℂ} {w : ℂ},
    w.re + (m : ℝ) < 1 →
    (∀ k < m, DifferentiableOn ℝ (iteratedDeriv k φ) (Ioi 0)) →
    (∀ k ≤ m, MellinConvergent (iteratedDeriv k φ) (w + (k : ℂ))) →
    mellin (iteratedDeriv m φ) (w + (m : ℂ)) =
      (Complex.Gamma (1 - w) / Complex.Gamma (1 - (w + (m : ℂ)))) * mellin φ w
  | 0, φ, w, hw, _, _ => by
    have hG_ne : Complex.Gamma (1 - w) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    simp [div_self hG_ne]
  | m + 1, φ, w, hw, hdiff, hconv => by
    have hwm : w.re + (m : ℝ) < 1 := by push_cast at hw; linarith
    have ih := mellin_iteratedDeriv m hwm (fun k hk ↦ hdiff k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hconv k (Nat.le_succ_of_le hk))
    have hstep := MeasureTheory.mellin_deriv_add_one (hdiff m (Nat.lt_succ_self m))
      (hconv m (Nat.le_succ m))
      (by simpa [iteratedDeriv_succ, add_assoc] using hconv (m + 1) le_rfl)
    rw [iteratedDeriv_succ]
    have harg : w + ((m + 1 : ℕ) : ℂ) = w + (m : ℂ) + 1 := by push_cast; ring
    rw [harg, hstep, smul_eq_mul, ih]
    set z : ℂ := 1 - (w + (m : ℂ) + 1)
    have hz_re : 0 < z.re := by
      dsimp only [z]
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.natCast_re]
      push_cast at hw
      linarith
    have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_re; exact lt_irrefl 0 hz_re
    have hGz_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz_re
    have hz1 : z + 1 = 1 - (w + (m : ℂ)) := by dsimp only [z]; ring
    have hwm_ne : w + (m : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0] at hz1
      exact hz_ne (by linear_combination hz1)
    have hG_rec : Complex.Gamma (1 - (w + (m : ℂ))) = -(w + (m : ℂ)) * Complex.Gamma z := by
      rw [← hz1, Complex.Gamma_add_one z hz_ne]
      congr 1
      dsimp only [z]
      ring
    rw [hG_rec]
    field_simp [hz_ne, hGz_ne, hwm_ne]

/-- **Podlubny's Mellin formula (`\cite[Section 2.10.4]{podlubny-1999}`)** for the left-sided
Caputo fractional derivative `MeasureTheory.caputoDerivOrder m α 0 φ`:
`\mathcal{M}({}^C D_{0^+}^{m, \alpha} \phi)(s) =
  \frac{\Gamma(1 - (s - \alpha))}{\Gamma(1 - s)} \mathcal{M} \phi(s - \alpha)`. -/
theorem mellin_caputoDerivOrder {m : ℕ} {α : ℝ} (hα : α < (m : ℝ)) {φ : ℝ → ℂ}
    (hm_meas : AEStronglyMeasurable (iteratedDeriv m φ) (volume.restrict (Ioi 0))) {s : ℂ}
    (hs_hi : s.re + ((m : ℝ) - α) < 1)
    (hdiff : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k φ) (Ioi 0))
    (hconv : ∀ k ≤ m, MellinConvergent (iteratedDeriv k φ) (s - (α : ℂ) + (k : ℂ))) :
    mellin (caputoDerivOrder m α 0 φ) s =
      (Complex.Gamma (1 - (s - (α : ℂ))) / Complex.Gamma (1 - s)) *
        mellin φ (s - (α : ℂ)) := by
  have hβ : 0 < (m : ℝ) - α := sub_pos.mpr hα
  have harg : s + (((m : ℝ) - α : ℝ) : ℂ) = s - (α : ℂ) + (m : ℂ) := by push_cast; ring
  have hrl := mellin_riemannLiouvilleIntegral hβ hm_meas hs_hi (harg ▸ hconv m le_rfl)
  have hw : (s - (α : ℂ)).re + (m : ℝ) < 1 := by
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  have hit := mellin_iteratedDeriv m hw hdiff hconv
  have hGm_ne : Complex.Gamma (1 - (s - (α : ℂ) + (m : ℂ))) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.natCast_re]
    linarith
  have hG1s_ne : Complex.Gamma (1 - s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hfun : caputoDerivOrder m α 0 φ =
      riemannLiouvilleIntegral ((m : ℝ) - α) 0 (iteratedDeriv m φ) :=
    funext (caputoDerivOrder_def m α 0 φ)
  rw [hfun, hrl, harg, hit]
  field_simp [hGm_ne, hG1s_ne]

end CaputoMellin

/-! ### Gamma-reflection trigonometric prefactor identity (`\eqref{eq:RC}`) -/

section CaputoRieszRatio

/-- Exact Gamma-reflection trigonometric identity connecting the Riesz Mellin prefactor in
`\eqref{eq:corollary}` with the Caputo Mellin prefactor:
`-\frac{\Gamma(s)\cos(\pi s / 2)}{\Gamma(s - \alpha)\cos(\pi(s - \alpha)/2)}
  = -\frac{\sin(\pi(s - \alpha)/2)}{\sin(\pi s / 2)}
    \frac{\Gamma(1 - (s - \alpha))}{\Gamma(1 - s)}`. -/
theorem riesz_gamma_factor_eq_sin_ratio_mul_caputo_factor {α : ℝ} {s : ℂ}
    (hsin_s : Complex.sin ((Real.pi : ℂ) / 2 * s) ≠ 0)
    (hcos_s : Complex.cos ((Real.pi : ℂ) / 2 * s) ≠ 0)
    (hcos_sa : Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) ≠ 0)
    (hs_not_int : ∀ m : ℕ, s ≠ -(m : ℂ))
    (hsa_not_int : ∀ m : ℕ, s - (α : ℂ) ≠ -(m : ℂ))
    (h1s_not_int : ∀ m : ℕ, 1 - s ≠ -(m : ℂ))
    (h1sa_not_int : ∀ m : ℕ, 1 - (s - (α : ℂ)) ≠ -(m : ℂ)) :
    -((Complex.Gamma s * Complex.cos ((Real.pi : ℂ) / 2 * s)) /
        (Complex.Gamma (s - (α : ℂ)) * Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))))) =
      -(Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) /
          Complex.sin ((Real.pi : ℂ) / 2 * s)) *
        (Complex.Gamma (1 - (s - (α : ℂ))) / Complex.Gamma (1 - s)) := by
  have hrefl_s := Complex.Gamma_mul_Gamma_one_sub s
  have hrefl_sa := Complex.Gamma_mul_Gamma_one_sub (s - (α : ℂ))
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin_pi_s : Complex.sin ((Real.pi : ℂ) * s) =
      2 * Complex.sin ((Real.pi : ℂ) / 2 * s) * Complex.cos ((Real.pi : ℂ) / 2 * s) := by
    rw [show (Real.pi : ℂ) * s = 2 * ((Real.pi : ℂ) / 2 * s) by ring, Complex.sin_two_mul]
  have hsin_pi_sa : Complex.sin ((Real.pi : ℂ) * (s - (α : ℂ))) =
      2 * Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) *
        Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) := by
    rw [show (Real.pi : ℂ) * (s - (α : ℂ)) = 2 * ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) by ring,
      Complex.sin_two_mul]
  rw [hsin_pi_s] at hrefl_s
  rw [hsin_pi_sa] at hrefl_sa
  have hGs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs_not_int
  have hGsa_ne : Complex.Gamma (s - (α : ℂ)) ≠ 0 := Complex.Gamma_ne_zero hsa_not_int
  have hG1s_ne : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero h1s_not_int
  have hG1sa_ne : Complex.Gamma (1 - (s - (α : ℂ))) ≠ 0 := Complex.Gamma_ne_zero h1sa_not_int
  have hsin_sa_ne : Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul, div_zero] at hrefl_sa
    exact mul_ne_zero hGsa_ne hG1sa_ne hrefl_sa
  have hden_s : 2 * Complex.sin ((Real.pi : ℂ) / 2 * s) *
      Complex.cos ((Real.pi : ℂ) / 2 * s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsin_s) hcos_s
  have hden_sa : 2 * Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) *
      Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hsin_sa_ne) hcos_sa
  have hGs_eq : Complex.Gamma s =
      (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) / 2 * s) *
        Complex.cos ((Real.pi : ℂ) / 2 * s) * Complex.Gamma (1 - s)) := by
    rw [eq_div_iff (mul_ne_zero hden_s hG1s_ne)]
    calc Complex.Gamma s * (2 * Complex.sin ((Real.pi : ℂ) / 2 * s) *
            Complex.cos ((Real.pi : ℂ) / 2 * s) * Complex.Gamma (1 - s))
        = (Complex.Gamma s * Complex.Gamma (1 - s)) *
            (2 * Complex.sin ((Real.pi : ℂ) / 2 * s) * Complex.cos ((Real.pi : ℂ) / 2 * s)) := by
          ring
      _ = (Real.pi : ℂ) := by rw [hrefl_s, div_mul_cancel₀ _ hden_s]
  have hGsa_eq : Complex.Gamma (s - (α : ℂ)) =
      (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) *
        Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) * Complex.Gamma (1 - (s - (α : ℂ)))) := by
    rw [eq_div_iff (mul_ne_zero hden_sa hG1sa_ne)]
    calc Complex.Gamma (s - (α : ℂ)) *
            (2 * Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) *
              Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) *
              Complex.Gamma (1 - (s - (α : ℂ))))
        = (Complex.Gamma (s - (α : ℂ)) * Complex.Gamma (1 - (s - (α : ℂ)))) *
            (2 * Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) *
              Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ)))) := by ring
      _ = (Real.pi : ℂ) := by rw [hrefl_sa, div_mul_cancel₀ _ hden_sa]
  rw [hGs_eq, hGsa_eq]
  have hLHS_simp : -((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) / 2 * s) *
          Complex.cos ((Real.pi : ℂ) / 2 * s) * Complex.Gamma (1 - s)) *
        Complex.cos ((Real.pi : ℂ) / 2 * s) /
      ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) *
          Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) *
          Complex.Gamma (1 - (s - (α : ℂ)))) *
        Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))))) =
      -(Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) /
          Complex.sin ((Real.pi : ℂ) / 2 * s)) *
        (Complex.Gamma (1 - (s - (α : ℂ))) / Complex.Gamma (1 - s)) := by
    set S₁ := Complex.sin ((Real.pi : ℂ) / 2 * s)
    set C₁ := Complex.cos ((Real.pi : ℂ) / 2 * s)
    set S₂ := Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ)))
    set C₂ := Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ)))
    set G₁ := Complex.Gamma (1 - s)
    set G₂ := Complex.Gamma (1 - (s - (α : ℂ)))
    field_simp [hpi_ne, hsin_s, hcos_s, hsin_sa_ne, hcos_sa, hG1s_ne, hG1sa_ne]
  exact hLHS_simp

end CaputoRieszRatio

end Papers.arxiv_2305_04251
