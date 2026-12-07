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

public import Papers.arxiv_2305_04251.FractionalLaplacianIntegrable

import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Ormerod's Functional Equation (`\eqref{eq:th2}`) for Integrable Radial Functions

This module extends Ormerod's functional equation (`\eqref{eq:th2}`) on `0 < s.re < n` from
radial Schwartz functions (`ormerod_mellin_fourierPrime_strip`) to continuous, bounded,
`L¹`-integrable radial functions `h` whose rescaled Fourier transform `paperFourierPrime h` is
also continuous, bounded, and `L¹`-integrable (such as `\mathcal{L}_\alpha f` for `0 < α < 2`),
from Gianni Pagnini and Claudio Runfola, *Mellin definition of the fractional Laplacian*
(`arXiv:2305.04251`, `main.tex`, Section 3.1).

## Main declarations

- `Papers.«arxiv-2305.04251».ormerod_mellin_fourierPrime_of_integrable`: Ormerod's functional
  equation (`\eqref{eq:th2}`) on `0 < s.re < n` for integrable radial functions.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2305_04251

section IntegrableOrmerod

private lemma ae_ne_zero_euclideanSpace' {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨radialUnitVec n hn, 0, fun h ↦ by
      have h1 := norm_radialUnitVec hn
      rw [h, norm_zero] at h1
      exact zero_ne_one h1⟩⟩
  rw [ae_iff]; simp

private lemma fourierChar_smul_eq'' (t : ℝ) (z : ℂ) :
    𝐞 t • z = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * z := by
  rw [Circle.smul_def, Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring_nf

private lemma ofReal_rpow_cpow' {r a : ℝ} (hr : 0 < r) (w : ℂ) :
    ((r ^ a : ℝ) : ℂ) ^ w = (r : ℂ) ^ ((a : ℂ) * w) := by
  have hra : 0 < r ^ a := Real.rpow_pos_of_pos hr a
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hra.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hra.le, Real.log_rpow hr, ← Complex.ofReal_log hr.le]
  congr 1
  push_cast
  ring

private lemma ofReal_pow_sub_one_mul_cpow' {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ((r ^ (n - 1) : ℝ) : ℂ) * (r : ℂ) ^ w = (r : ℂ) ^ ((n : ℂ) - 1 + w) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hcast : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
  rw [Complex.ofReal_pow, ← Complex.cpow_natCast, hcast, ← Complex.cpow_add _ _ hr0]

private lemma integral_cpow_mul_exp_neg_div_Ioi' {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-(a + 1)) * Complex.exp (-((r : ℂ) / (t : ℂ))) =
      (1 / (r : ℂ)) ^ a * Complex.Gamma a := by
  rw [← Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr,
    ← integral_comp_rpow_Ioi (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * Complex.exp (-((r : ℂ) * (t : ℂ))))
      (p := -1) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [abs_neg, abs_one, one_mul, Complex.real_smul,
    show (-1 - 1 : ℝ) = (-2 : ℝ) by norm_num,
    Complex.ofReal_cpow ht.le, ofReal_rpow_cpow' ht (a - 1),
    ← mul_assoc, ← Complex.cpow_add _ _ ht0]
  have hexp : ((-2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * (a - 1) = -(a + 1) := by push_cast; ring
  have hdiv : ((t ^ (-1 : ℝ) : ℝ) : ℂ) = (t : ℂ)⁻¹ := by
    rw [Real.rpow_neg_one, Complex.ofReal_inv]
  rw [hexp, hdiv, div_eq_mul_inv]

private lemma integral_mul_gaussian_eq_paperFourierPrime_of_integrable {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hh : Integrable h) {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), h x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2) =
      ∫ κ : EuclideanSpace ℝ (Fin n),
        paperFourierPrime h κ *
          ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
            Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))) := by
  have ht_re : 0 < ((t : ℂ)).re := by simpa using ht
  let g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.gaussian ht_re
  let G : EuclideanSpace ℝ (Fin n) → ℂ := fun κ ↦
    (Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
      Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))
  have hG_eq : G = fun κ ↦ 𝓕⁻ (g : EuclideanSpace ℝ (Fin n) → ℂ) (-κ) := by
    ext κ
    rw [← SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_gaussian ht_re (-κ),
      norm_neg, finrank_euclideanSpace_fin]
  have hG_int : Integrable G := by
    rw [hG_eq]
    exact ((SchwartzMap.fourierInv_coe (f := g)) ▸ (𝓕⁻ g).integrable).comp_neg
  have hprod : Integrable
      (Function.uncurry fun (x κ : EuclideanSpace ℝ (Fin n)) ↦
        h x * (Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) * G κ))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (x κ : EuclideanSpace ℝ (Fin n)) ↦
          h x * (Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) * G κ))
        (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ h p.1)
          (volume.prod volume) :=
        hh.aestronglyMeasurable.comp_fst
      have hm2 : Measurable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            Complex.exp (2 * Real.pi * Complex.I * (⟪p.2, p.1⟫ : ℂ))) := by
        fun_prop
      have hm3 : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ G p.2)
          (volume.prod volume) :=
        hG_int.aestronglyMeasurable.comp_snd
      exact hm1.mul (hm2.aestronglyMeasurable.mul hm3)
    refine (hh.norm.mul_prod hG_int.norm).mono' hmeas (Eventually.of_forall fun p ↦ ?_)
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (⟪p.2, p.1⟫ : ℂ))‖ = 1 := by
      have h1 : Complex.exp (2 * Real.pi * Complex.I * (⟪p.2, p.1⟫ : ℂ)) =
          𝐞 ⟪p.2, p.1⟫ • (1 : ℂ) := by
        rw [fourierChar_smul_eq'', mul_one]
      rw [h1, Circle.norm_smul, norm_one]
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul, hexp_norm, one_mul]
  have houter_κ : (∫ κ : EuclideanSpace ℝ (Fin n), paperFourierPrime h κ * G κ) =
      ∫ κ : EuclideanSpace ℝ (Fin n), ∫ x : EuclideanSpace ℝ (Fin n),
        h x * (Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) * G κ) := by
    congr 1 with κ
    rw [paperFourierPrime_eq_fourierInv, Real.fourierInv_eq_fourier_neg, Real.fourier_eq,
      ← integral_mul_const]
    congr 1 with x
    rw [fourierChar_smul_eq'', inner_neg_right, real_inner_comm]
    push_cast
    ring_nf
  have houter_x : (∫ x : EuclideanSpace ℝ (Fin n), ∫ κ : EuclideanSpace ℝ (Fin n),
        h x * (Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) * G κ)) =
      ∫ x : EuclideanSpace ℝ (Fin n), h x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    congr 1 with x
    rw [integral_const_mul]
    congr 1
    have hinv_g : (∫ κ : EuclideanSpace ℝ (Fin n),
          Complex.exp (2 * Real.pi * Complex.I * (⟪κ, x⟫ : ℂ)) * G κ) =
        𝓕 (𝓕⁻ (g : EuclideanSpace ℝ (Fin n) → ℂ)) x := by
      rw [hG_eq, Real.fourier_eq, ← integral_neg_eq_self]
      congr 1
      ext κ
      dsimp only
      rw [fourierChar_smul_eq'', neg_neg, inner_neg_left, real_inner_comm]
    have hfinv : 𝓕 (𝓕⁻ g) = g := FourierTransform.fourier_fourierInv_eq g
    have hfinvx := DFunLike.congr_fun hfinv x
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe] at hfinvx
    rw [hinv_g, hfinvx]
    simp [g]
  rw [houter_κ, ← integral_integral_swap hprod]
  exact houter_x.symm

private lemma integrable_norm_rpow_mul_of_bdd_integrable {n : ℕ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hcont : Continuous h) (hh_int : Integrable h)
    (hh_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin n), ‖h x‖ ≤ C)
    {p : ℝ} (hp_low : -(n : ℝ) < p) (hp_high : p ≤ 0) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ p * ‖h x‖) := by
  obtain ⟨C, hC_nn, hC⟩ := hh_bdd
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ p * ‖h x‖) volume :=
    ((continuous_norm.measurable.pow_const p).mul hcont.norm.measurable).aestronglyMeasurable
  let g_ball : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if ‖x‖ ≤ 1 then ‖x‖ ^ p else 0
  have hg_rad : IsRadial g_ball :=
    (isRadial_iff _).mpr fun x y hxy ↦ by simp only [g_ball, hxy]
  have hg_int : Integrable g_ball := by
    rw [integrable_radial_iff hn hg_rad]
    have hint_ind : IntegrableOn
        ((Ioc (0 : ℝ) 1).indicator (fun r : ℝ ↦ r ^ ((n : ℝ) + p - 1))) (Ioi 0) := by
      have hpow : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) + p - 1)) (Ioi 0 ∩ Ioc 0 1) := by
        have hpow_ioc : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) + p - 1)) (Ioc 0 1) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
        exact hpow_ioc.mono_set inter_subset_right
      rw [← integrable_indicator_iff measurableSet_Ioi, indicator_indicator]
      exact hpow.integrable_indicator (measurableSet_Ioi.inter measurableSet_Ioc)
    refine hint_ind.congr_fun (fun r (hr0 : 0 < r) ↦ ?_) measurableSet_Ioi
    have hnorm_smul : ‖r • radialUnitVec n hn‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_radialUnitVec hn, mul_one]
    by_cases hr1 : r ≤ 1
    · simp only [radialProfile_apply, g_ball, hnorm_smul, hr1, ↓reduceIte, smul_eq_mul,
        indicator_of_mem (show r ∈ Ioc (0 : ℝ) 1 from ⟨hr0, hr1⟩)]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
      rw [← Real.rpow_natCast r (n - 1), hcast, ← Real.rpow_add hr0]
      congr 1
      ring
    · simp only [radialProfile_apply, g_ball, hnorm_smul, hr1, ↓reduceIte, smul_zero,
        indicator_of_notMem (fun hmem : r ∈ Ioc 0 1 ↦ hr1 hmem.2)]
  refine ((hg_int.const_mul C).add hh_int.norm).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ ‖x‖ ^ p * ‖h x‖ := mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  by_cases hx1 : ‖x‖ ≤ 1
  · have hg_eq : g_ball x = ‖x‖ ^ p := by simp only [g_ball, hx1, ↓reduceIte]
    have hle1 : ‖x‖ ^ p * ‖h x‖ ≤ C * g_ball x := by
      rw [hg_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (norm_nonneg x) _)
    exact hle1.trans (le_add_of_nonneg_right (norm_nonneg (h x)))
  · have hx1' : 1 < ‖x‖ := lt_of_not_ge hx1
    have hrpow_le : ‖x‖ ^ p ≤ 1 := by
      calc ‖x‖ ^ p ≤ (1 : ℝ) ^ p :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one hx1'.le hp_high
        _ = 1 := Real.one_rpow p
    have hle2 : ‖x‖ ^ p * ‖h x‖ ≤ ‖h x‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hrpow_le
    have hg_eq : g_ball x = 0 := by simp only [g_ball, hx1, ↓reduceIte]
    calc ‖x‖ ^ p * ‖h x‖ ≤ ‖h x‖ := hle2
      _ = C * g_ball x + ‖h x‖ := by rw [hg_eq, mul_zero, zero_add]

/-- **Ormerod's functional equation (`\eqref{eq:th2}`) for integrable radial functions**:
extends `ormerod_mellin_fourierPrime_strip` on `0 < s.re < n` to any continuous, bounded,
integrable radial function `h` whose rescaled Fourier transform `paperFourierPrime h` is also
continuous, bounded, and integrable. -/
theorem ormerod_mellin_fourierPrime_of_integrable {n : ℕ} (hn : 0 < n)
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hcont : Continuous h) (hrad : IsRadial h)
    (hh_int : Integrable h) (hh_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖h x‖ ≤ C)
    (hFp_cont : Continuous (paperFourierPrime h)) (hFp_int : Integrable (paperFourierPrime h))
    (hFp_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ κ, ‖paperFourierPrime h κ‖ ≤ C)
    {s : ℂ} (hs₀ : 0 < s.re) (hsn : s.re < n) :
    mellin (radialProfile hn h) s =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
        (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) *
        mellin (radialProfile hn (paperFourierPrime h)) ((n : ℂ) - s) := by
  have hs2_re : 0 < (s / 2).re := by
    have : (s / 2).re = s.re / 2 := by simp [Complex.div_ofNat_re]
    linarith
  have hns2_re : 0 < (((n : ℂ) - s) / 2).re := by
    have : (((n : ℂ) - s) / 2).re = ((n : ℝ) - s.re) / 2 := by simp [Complex.div_ofNat_re]
    linarith
  have hre_sub : (((n : ℂ) - s) / 2 - 1).re = ((n : ℝ) - s.re) / 2 - 1 := by
    simp [Complex.div_ofNat_re]
  have hint_lhs_prod : Integrable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦
        (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) * (h x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2)))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦
          (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) * (h x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2)))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hm : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (p.2 : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (h p.1 * Complex.exp (-(p.2 : ℂ) * (‖p.1‖ : ℂ) ^ 2)) := by
        fun_prop
      exact hm.aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    have hnorm_eq : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t →
        ‖(t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) * (h x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2))‖ =
          ‖h x‖ * (t ^ (((n : ℝ) - s.re) / 2 - 1) * Real.exp (-(‖x‖ ^ 2 * t))) := by
      intro x t ht
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, hre_sub, Complex.norm_exp]
      have hre_exp : (-(t : ℂ) * (‖x‖ : ℂ) ^ 2).re = -(‖x‖ ^ 2 * t) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      rw [hre_exp]
      ring
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_ne_zero_euclideanSpace' hn] with x hx
      have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      have hdom : IntegrableOn
          (fun t : ℝ ↦ ‖h x‖ * (t ^ (((n : ℝ) - s.re) / 2 - 1) * Real.exp (-(‖x‖ ^ 2 * t))))
          (Ioi 0) :=
        (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hnorm_pos).const_mul ‖h x‖
      have hmeas_x : AEStronglyMeasurable
          (fun t : ℝ ↦ (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (h x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2)))
          (volume.restrict (Ioi 0)) := by
        have hm : Measurable fun t : ℝ ↦
            (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) * (h x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2)) := by
          fun_prop
        exact hm.aestronglyMeasurable
      refine hdom.mono' hmeas_x ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact (hnorm_eq x t ht).le
    · have hint_rad : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          Real.Gamma (((n : ℝ) - s.re) / 2) * (‖x‖ ^ (s.re - (n : ℝ)) * ‖h x‖)) :=
        (integrable_norm_rpow_mul_of_bdd_integrable hn hcont hh_int hh_bdd
          (by linarith) (by linarith)).const_mul _
      refine hint_rad.congr ?_
      filter_upwards [ae_ne_zero_euclideanSpace' hn] with x hx
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      have hcongr : ∫ t in Ioi (0 : ℝ),
          ‖(t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) * (h x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2))‖ =
          ‖h x‖ * ∫ t in Ioi (0 : ℝ),
            t ^ (((n : ℝ) - s.re) / 2 - 1) * Real.exp (-(‖x‖ ^ 2 * t)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ hnorm_eq x t ht
      simp only [Function.uncurry_apply_pair]
      rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hnorm_pos]
      have hpow : (1 / ‖x‖ ^ 2) ^ (((n : ℝ) - s.re) / 2) = ‖x‖ ^ (s.re - (n : ℝ)) := by
        rw [one_div, Real.inv_rpow hnorm_pos.le, ← Real.rpow_neg hnorm_pos.le,
          ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le]
        congr 1
        push_cast
        ring
      rw [hpow]
      ring
  have hint_rhs_prod : Integrable
      (Function.uncurry fun (κ : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦
        (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
          (paperFourierPrime h κ *
            ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
              Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ)))))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (κ : EuclideanSpace ℝ (Fin n)) (t : ℝ) ↦
          (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (paperFourierPrime h κ *
              ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ)))))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hm : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (p.2 : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (paperFourierPrime h p.1 *
              (((Real.pi : ℂ) / (p.2 : ℂ)) ^ ((n : ℂ) / 2) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖p.1‖ : ℂ) ^ 2 / (p.2 : ℂ)))) := by
        fun_prop
      exact hm.aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    have hnorm_eq : ∀ (κ : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t →
        ‖(t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (paperFourierPrime h κ *
              ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))))‖ =
          (Real.pi ^ ((n : ℝ) / 2) * ‖paperFourierPrime h κ‖) *
            (t ^ (-(s.re / 2 + 1)) * Real.exp (-(Real.pi ^ 2 * ‖κ‖ ^ 2 / t))) := by
      intro κ t ht
      have hdiv_pos : 0 < Real.pi / t := div_pos Real.pi_pos ht
      have hdiv_eq : (Real.pi : ℂ) / (t : ℂ) = ((Real.pi / t : ℝ) : ℂ) := by push_cast; rfl
      have hre2 : ((n : ℂ) / 2).re = (n : ℝ) / 2 := by simp [Complex.div_ofNat_re]
      have hre_exp : (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ)).re =
          -(Real.pi ^ 2 * ‖κ‖ ^ 2 / t) := by
        have : -(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ) =
            ((-(Real.pi ^ 2 * ‖κ‖ ^ 2 / t) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, hre_sub,
        hdiv_eq, Complex.norm_cpow_eq_rpow_re_of_pos hdiv_pos, hre2, Complex.norm_exp, hre_exp,
        Real.div_rpow Real.pi_pos.le ht.le]
      have ht_combine : t ^ (((n : ℝ) - s.re) / 2 - 1) / t ^ ((n : ℝ) / 2) =
          t ^ (-(s.re / 2 + 1)) := by
        rw [← Real.rpow_sub ht]
        congr 1
        ring
      calc t ^ (((n : ℝ) - s.re) / 2 - 1) *
            (‖paperFourierPrime h κ‖ *
              (Real.pi ^ ((n : ℝ) / 2) / t ^ ((n : ℝ) / 2) *
                Real.exp (-(Real.pi ^ 2 * ‖κ‖ ^ 2 / t))))
          = (Real.pi ^ ((n : ℝ) / 2) * ‖paperFourierPrime h κ‖) *
              ((t ^ (((n : ℝ) - s.re) / 2 - 1) / t ^ ((n : ℝ) / 2)) *
                Real.exp (-(Real.pi ^ 2 * ‖κ‖ ^ 2 / t))) := by ring
        _ = _ := by rw [ht_combine]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_ne_zero_euclideanSpace' hn] with κ hκ
      have hr_pos : 0 < Real.pi ^ 2 * ‖κ‖ ^ 2 :=
        mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos (norm_pos_iff.mpr hκ))
      have hdom : IntegrableOn
          (fun t : ℝ ↦ (Real.pi ^ ((n : ℝ) / 2) * ‖paperFourierPrime h κ‖) *
            (t ^ (-(s.re / 2 + 1)) * Real.exp (-(Real.pi ^ 2 * ‖κ‖ ^ 2 / t))))
          (Ioi 0) :=
        (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (by linarith) hr_pos).const_mul _
      have hmeas_κ : AEStronglyMeasurable
          (fun t : ℝ ↦ (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (paperFourierPrime h κ *
              ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ)))))
          (volume.restrict (Ioi 0)) := by
        have hm : Measurable fun t : ℝ ↦
            (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              (paperFourierPrime h κ *
                (((Real.pi : ℂ) / (t : ℂ)) ^ ((n : ℂ) / 2) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ)))) := by
          fun_prop
        exact hm.aestronglyMeasurable
      refine hdom.mono' hmeas_κ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact (hnorm_eq κ t ht).le
    · have hint_rad : Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦
          (Real.pi ^ ((n : ℝ) / 2 - s.re) * Real.Gamma (s.re / 2)) *
            (‖κ‖ ^ (-s.re) * ‖paperFourierPrime h κ‖)) :=
        (integrable_norm_rpow_mul_of_bdd_integrable hn hFp_cont hFp_int hFp_bdd
          (by linarith) (by linarith)).const_mul _
      refine hint_rad.congr ?_
      filter_upwards [ae_ne_zero_euclideanSpace' hn] with κ hκ
      have hnκ : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
      have hr_pos : 0 < Real.pi ^ 2 * ‖κ‖ ^ 2 :=
        mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hnκ)
      have hcongr : ∫ t in Ioi (0 : ℝ),
          ‖(t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              (paperFourierPrime h κ *
                ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))))‖ =
          (Real.pi ^ ((n : ℝ) / 2) * ‖paperFourierPrime h κ‖) *
            ∫ t in Ioi (0 : ℝ),
              t ^ (-(s.re / 2 + 1)) * Real.exp (-(Real.pi ^ 2 * ‖κ‖ ^ 2 / t)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ hnorm_eq κ t ht
      simp only [Function.uncurry_apply_pair]
      rw [hcongr, TauCeti.integral_rpow_mul_exp_neg_div_Ioi (by linarith) hr_pos]
      have hpow : (1 / (Real.pi ^ 2 * ‖κ‖ ^ 2)) ^ (s.re / 2) =
          Real.pi ^ (-s.re) * ‖κ‖ ^ (-s.re) := by
        rw [one_div, Real.inv_rpow hr_pos.le, Real.mul_rpow (sq_nonneg Real.pi) (sq_nonneg ‖κ‖),
          mul_inv, ← Real.rpow_neg (sq_nonneg Real.pi), ← Real.rpow_neg (sq_nonneg ‖κ‖),
          ← Real.rpow_natCast Real.pi 2, ← Real.rpow_natCast ‖κ‖ 2,
          ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul hnκ.le]
        congr 2 <;> (push_cast; ring)
      rw [hpow]
      have hpi_comb : Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ (-s.re) =
          Real.pi ^ ((n : ℝ) / 2 - s.re) := by
        rw [← Real.rpow_add Real.pi_pos, sub_eq_add_neg]
      rw [← hpi_comb]
      ring
  have hdouble_eq :
      (∫ x : EuclideanSpace ℝ (Fin n), ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (h x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2))) =
      ∫ κ : EuclideanSpace ℝ (Fin n), ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
          (paperFourierPrime h κ *
            ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
              Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ)))) := by
    rw [integral_integral_swap hint_lhs_prod, integral_integral_swap hint_rhs_prod]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [integral_const_mul, integral_const_mul,
      integral_mul_gaussian_eq_paperFourierPrime_of_integrable hh_int ht]
  have hlhs_eval :
      (∫ x : EuclideanSpace ℝ (Fin n), ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (h x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2))) =
      Complex.Gamma (((n : ℂ) - s) / 2) * (sphereArea n : ℂ) *
        mellin (radialProfile hn h) s := by
    have hinner :
        (∫ x : EuclideanSpace ℝ (Fin n), ∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              (h x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2))) =
        Complex.Gamma (((n : ℂ) - s) / 2) *
          ∫ x : EuclideanSpace ℝ (Fin n), (‖x‖ : ℂ) ^ (s - (n : ℂ)) * h x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_euclideanSpace' hn] with x hx
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      have hrew : (∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              (h x * Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2))) =
          h x * ∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              Complex.exp (-(((‖x‖ ^ 2 : ℝ) : ℂ) * (t : ℂ))) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        push_cast
        ring_nf
      rw [hrew, Complex.integral_cpow_mul_exp_neg_mul_Ioi hns2_re hnorm_pos]
      have hpow : (1 / ((‖x‖ ^ 2 : ℝ) : ℂ)) ^ (((n : ℂ) - s) / 2) =
          (‖x‖ : ℂ) ^ (s - (n : ℂ)) := by
        have hinv : (1 / ((‖x‖ ^ 2 : ℝ) : ℂ)) = ((‖x‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
          rw [Real.rpow_neg hnx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, one_div, Complex.ofReal_inv]
        rw [hinv, ofReal_rpow_cpow' hnx]
        congr 1
        push_cast
        ring
      rw [hpow]
      ring
    rw [hinner]
    have hrad_lhs : IsRadial (fun x : EuclideanSpace ℝ (Fin n) ↦
        (‖x‖ : ℂ) ^ (s - (n : ℂ)) * h x) :=
      (isRadial_iff _).mpr fun x y hxy ↦ by
        simp only [hxy, (isRadial_iff _).mp hrad x y hxy]
    rw [integral_radial_eq_sphereArea_mul hn hrad_lhs, Complex.real_smul, ← mul_assoc]
    congr 1
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hnorm_smul : ‖r • radialUnitVec n hn‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one]
    simp only [radialProfile_apply, hnorm_smul, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ofReal_pow_sub_one_mul_cpow' hn hr]
    congr 2
    ring
  have hrhs_eval :
      (∫ κ : EuclideanSpace ℝ (Fin n), ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
            (paperFourierPrime h κ *
              ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
                Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))))) =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) * Complex.Gamma (s / 2) * (sphereArea n : ℂ) *
        mellin (radialProfile hn (paperFourierPrime h)) ((n : ℂ) - s) := by
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hinner :
        (∫ κ : EuclideanSpace ℝ (Fin n), ∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              (paperFourierPrime h κ *
                ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))))) =
        ((Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) * Complex.Gamma (s / 2)) *
          ∫ κ : EuclideanSpace ℝ (Fin n), (‖κ‖ : ℂ) ^ (-s) * paperFourierPrime h κ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_euclideanSpace' hn] with κ hκ
      have hnκ : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
      have hr_pos : 0 < Real.pi ^ 2 * ‖κ‖ ^ 2 :=
        mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hnκ)
      have hrew : (∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              (paperFourierPrime h κ *
                ((Real.pi / (t : ℂ)) ^ ((n : ℂ) / 2) *
                  Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ))))) =
          ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * paperFourierPrime h κ) *
            ∫ t in Ioi (0 : ℝ),
              (t : ℂ) ^ (-(s / 2 + 1)) *
                Complex.exp (-(((Real.pi ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ) / (t : ℂ))) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        have hpi_t : ((Real.pi : ℂ) / (t : ℂ)) ^ ((n : ℂ) / 2) =
            (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (t : ℂ) ^ (-((n : ℂ) / 2)) := by
          have hdiv : (Real.pi : ℂ) / (t : ℂ) = ((Real.pi : ℝ) : ℂ) * ((t ^ (-1 : ℝ) : ℝ) : ℂ) := by
            rw [Real.rpow_neg_one, Complex.ofReal_inv, div_eq_mul_inv]
          rw [hdiv, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (Real.rpow_nonneg ht.le _),
            ofReal_rpow_cpow' ht]
          congr 2
          push_cast
          ring
        have ht_combine : (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) * (t : ℂ) ^ (-((n : ℂ) / 2)) =
            (t : ℂ) ^ (-(s / 2 + 1)) := by
          rw [← Complex.cpow_add _ _ ht0]
          congr 1
          ring
        have hexp_eq : -(Real.pi : ℂ) ^ 2 * (‖κ‖ : ℂ) ^ 2 / (t : ℂ) =
            -(((Real.pi ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ) / (t : ℂ)) := by
          push_cast
          ring
        rw [hpi_t, hexp_eq]
        calc (t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) *
              (paperFourierPrime h κ *
                ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * (t : ℂ) ^ (-((n : ℂ) / 2)) *
                  Complex.exp (-(((Real.pi ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ) / (t : ℂ)))))
            = ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * paperFourierPrime h κ) *
                (((t : ℂ) ^ (((n : ℂ) - s) / 2 - 1) * (t : ℂ) ^ (-((n : ℂ) / 2))) *
                  Complex.exp (-(((Real.pi ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ) / (t : ℂ)))) := by ring
          _ = _ := by rw [ht_combine]
      rw [hrew, integral_cpow_mul_exp_neg_div_Ioi' hs2_re hr_pos]
      have hpow : (1 / ((Real.pi ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ)) ^ (s / 2) =
          (Real.pi : ℂ) ^ (-s) * (‖κ‖ : ℂ) ^ (-s) := by
        have hinv : (1 / ((Real.pi ^ 2 * ‖κ‖ ^ 2 : ℝ) : ℂ)) =
            ((Real.pi ^ (-2 : ℝ) : ℝ) : ℂ) * ((‖κ‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
          rw [Real.rpow_neg Real.pi_pos.le, Real.rpow_neg hnκ.le,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
          push_cast
          field_simp
        rw [hinv, Complex.mul_cpow_ofReal_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
            (Real.rpow_nonneg hnκ.le _), ofReal_rpow_cpow' Real.pi_pos, ofReal_rpow_cpow' hnκ]
        congr 2 <;> (push_cast; ring)
      rw [hpow]
      have hpi_comb : (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi : ℂ) ^ (-s) =
          (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) := by
        rw [← Complex.cpow_add _ _ hpi0, sub_eq_add_neg]
      calc ((Real.pi : ℂ) ^ ((n : ℂ) / 2) * paperFourierPrime h κ) *
            ((Real.pi : ℂ) ^ (-s) * (‖κ‖ : ℂ) ^ (-s) * Complex.Gamma (s / 2))
          = (((Real.pi : ℂ) ^ ((n : ℂ) / 2) * (Real.pi : ℂ) ^ (-s)) * Complex.Gamma (s / 2)) *
              ((‖κ‖ : ℂ) ^ (-s) * paperFourierPrime h κ) := by ring
        _ = ((Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) * Complex.Gamma (s / 2)) *
              ((‖κ‖ : ℂ) ^ (-s) * paperFourierPrime h κ) := by rw [hpi_comb]
    rw [hinner]
    have hrad_rhs : IsRadial (fun κ : EuclideanSpace ℝ (Fin n) ↦
        (‖κ‖ : ℂ) ^ (-s) * paperFourierPrime h κ) :=
      (isRadial_iff _).mpr fun κ₁ κ₂ hκ ↦ by
        simp only [hκ, (isRadial_iff _).mp hrad.paperFourierPrime κ₁ κ₂ hκ]
    rw [integral_radial_eq_sphereArea_mul hn hrad_rhs, Complex.real_smul, ← mul_assoc]
    congr 1
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hnorm_smul : ‖r • radialUnitVec n hn‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one]
    simp only [radialProfile_apply, hnorm_smul, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ofReal_pow_sub_one_mul_cpow' hn hr]
    congr 2
    ring
  have hcomb : Complex.Gamma (((n : ℂ) - s) / 2) * (sphereArea n : ℂ) *
      mellin (radialProfile hn h) s =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) * Complex.Gamma (s / 2) * (sphereArea n : ℂ) *
        mellin (radialProfile hn (paperFourierPrime h)) ((n : ℂ) - s) := by
    rw [← hlhs_eval, hdouble_eq, hrhs_eval]
  have hG_ne : Complex.Gamma (((n : ℂ) - s) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos hns2_re
  have hS_ne : (sphereArea n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sphereArea_pos hn).ne'
  have hGS_ne : Complex.Gamma (((n : ℂ) - s) / 2) * (sphereArea n : ℂ) ≠ 0 :=
    mul_ne_zero hG_ne hS_ne
  apply mul_left_cancel₀ hGS_ne
  calc Complex.Gamma (((n : ℂ) - s) / 2) * (sphereArea n : ℂ) *
        mellin (radialProfile hn h) s
      = (Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) * Complex.Gamma (s / 2) * (sphereArea n : ℂ) *
          mellin (radialProfile hn (paperFourierPrime h)) ((n : ℂ) - s) := hcomb
    _ = Complex.Gamma (((n : ℂ) - s) / 2) * (sphereArea n : ℂ) *
          ((Real.pi : ℂ) ^ ((n : ℂ) / 2 - s) *
            (Complex.Gamma (s / 2) / Complex.Gamma (((n : ℂ) - s) / 2)) *
            mellin (radialProfile hn (paperFourierPrime h)) ((n : ℂ) - s)) := by
        field_simp [hG_ne, hS_ne]

end IntegrableOrmerod

end Papers.arxiv_2305_04251
