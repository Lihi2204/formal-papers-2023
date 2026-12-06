module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Arsenović, Jelena Gajić,
   "Schwarz-Pick Lemma for $(\alpha, \beta)$-Harmonic Functions in the Unit Disc",
   arXiv:2312.06894, https://arxiv.org/abs/2312.06894. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06894.Defs

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Kernel Regularity, Differential Identities, and $L^p$ Estimates

This module establishes the foundational analytical properties of the fundamental
`(\alpha, \beta)`-harmonic kernel `u_{\alpha,\beta}` (`alphaBetaKernel`), including its smoothness
and `(\alpha, \beta)`-harmonicity on `\mathbb{D}`, first-order Wirtinger derivatives, pointwise and
`L^p` norm estimates via Proposition `\ref{MA}`, and the algebraic derivative identity
`\eqref{identity}` used for `\nabla P_{\alpha,\beta}`.

## Main declarations

* `integral_unitCircleMeasure_inv_norm_one_sub_rpow`, `proposition_MA`:
  Proposition `\ref{MA}` bounding `\frac{1}{2\pi} \int_0^{2\pi} |1 - z e^{-i\theta}|^{-2s} d\theta`
  for `s > 1/2` by `(\Gamma(2s - 1) / \Gamma^2(s)) (1 - |z|^2)^{1 - 2s}` via hypergeometric series
  and Euler's transformation.
* `contDiffOn_alphaBetaKernel`, `planarWirtingerDeriv_alphaBetaKernel`,
  `planarWirtingerDerivBar_alphaBetaKernel`: `C^\infty(\mathbb{D})` regularity and Lemma
  `\ref{partialu}` for `\partial_z u_{\alpha,\beta}` and `\partial_{\bar z} u_{\alpha,\beta}`.
* `isAlphaBetaHarmonic_alphaBetaKernel`, `norm_alphaBetaKernel_le`,
  `integral_norm_alphaBetaKernel_le`, `intervalIntegral_norm_alphaBetaKernel_le`: Theorem
  `\ref{Uab}` (`u_{\alpha,\beta} \in h_{\alpha,\beta}(\mathbb{D})`, `\eqref{procuab}`,
  `\eqref{L1est}`).
* `lemma_estuabp`: Lemma `\ref{estuabp}`, general `L^p(\mathbb{T})` bound on
  `u_{\alpha,\beta}(z \bar\zeta)` for `1 ≤ p < \infty`.
* `kernel_deriv_identity`, `kernel_deriv_conj_identity`, `norm_kernel_deriv_factor_le`,
  `norm_kernel_deriv_conj_factor_le`: identity `\eqref{identity}` and its conjugate twin.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.06894`):
* Section 2 (`main.tex:183-195`, `233-252`, `304-307`): `isAlphaBetaHarmonic_alphaBetaKernel`,
  `norm_alphaBetaKernel_le`, `integral_norm_alphaBetaKernel_le`,
  `intervalIntegral_norm_alphaBetaKernel_le`, `proposition_MA`,
  `planarWirtingerDeriv_alphaBetaKernel`, `planarWirtingerDerivBar_alphaBetaKernel`,
  `kernel_deriv_identity`.
* Section 3 (`main.tex:388-405`): `lemma_estuabp`.

## Formalization Notes

None in the declarations of this module.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Papers.arxiv_2312_06894

private lemma one_sub_norm_sq_pos_of_mem {z : ℂ} (hz : z ∈ openUnitDisk) : 0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  nlinarith [norm_nonneg z]

private lemma one_sub_re_pos_of_mem {z : ℂ} (hz : z ∈ openUnitDisk) : 0 < (1 - z).re := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  simp only [sub_re, one_re, sub_pos]
  exact lt_of_le_of_lt (re_le_norm z) hz1

private lemma one_sub_star_re_pos_of_mem {z : ℂ} (hz : z ∈ openUnitDisk) :
    0 < (1 - star z).re := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  simp only [sub_re, one_re, star_def, conj_re, sub_pos]
  exact lt_of_le_of_lt (re_le_norm z) hz1

private lemma one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ openUnitDisk) : 1 - z ∈ slitPlane :=
  Or.inl (one_sub_re_pos_of_mem hz)

private lemma one_sub_star_mem_slitPlane {z : ℂ} (hz : z ∈ openUnitDisk) :
    1 - star z ∈ slitPlane :=
  Or.inl (one_sub_star_re_pos_of_mem hz)

private lemma one_sub_mul_star_mem_slitPlane {z : ℂ} (hz : z ∈ openUnitDisk) :
    1 - z * star z ∈ slitPlane := by
  have h : 1 - z * star z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    change 1 - z * starRingEnd ℂ z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [h]
  exact ofReal_mem_slitPlane.mpr (one_sub_norm_sq_pos_of_mem hz)

/-! ### Proposition `MA` and Hypergeometric Moment Bound -/

section PropositionMA

private lemma integral_unitCircleMeasure_star_pow_mul_pow (m n : ℕ) :
    ∫ ζ : ℂ, (star ζ) ^ m * ζ ^ n ∂unitCircleMeasure = if m = n then (1 : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
    have hae : (fun ζ : ℂ ↦ (star ζ) ^ m * ζ ^ m) =ᵐ[unitCircleMeasure] fun _ ↦ (1 : ℂ) := by
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hmul : star ζ * ζ = (1 : ℂ) := by
        rw [star_eq_inv_of_mem_unitCircleSet hζ, inv_mul_cancel₀]
        intro h0
        rw [mem_unitCircleSet_iff, h0, norm_zero] at hζ
        exact zero_ne_one hζ
      rw [← mul_pow, hmul, one_pow]
    rw [integral_congr_ae hae, integral_const]
    simp
  · simp only [hmn, ↓reduceIte]
    rw [Complex.integral_unitCircleMeasure_eq]
    set k : ℤ := (n : ℤ) - (m : ℤ)
    have hk : k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hmn)
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hfun : (fun θ : ℝ ↦ (star (unitCircleParam θ)) ^ m * (unitCircleParam θ) ^ n) =
        fun θ : ℝ ↦ Complex.exp (I * ((k : ℂ) * (θ : ℂ))) := by
      ext θ
      rw [star_unitCircleParam, unitCircleParam_def, unitCircleParam_def]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [k]
      push_cast
      ring
    rw [hfun]
    let F : ℝ → ℂ := fun θ ↦ (I * (k : ℂ))⁻¹ * Complex.exp (I * ((k : ℂ) * (θ : ℂ)))
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt F (Complex.exp (I * ((k : ℂ) * (θ : ℂ)))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ ↦ I * ((k : ℂ) * (t : ℂ))) (I * (k : ℂ)) θ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        simpa [mul_assoc] using h1.const_mul (I * (k : ℂ))
      have hexp := hlin.cexp.const_mul (I * (k : ℂ))⁻¹
      refine hexp.congr_deriv ?_
      have hik : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hkC
      field_simp [hik]
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (I * ((k : ℂ) * (θ : ℂ))))
        volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp (I * ((k : ℂ) * (((2 * π : ℝ) : ℂ)))) = 1 := by
      have harg : I * ((k : ℂ) * ((2 * π : ℝ) : ℂ)) = (k : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    push_cast at h2pi ⊢
    dsimp only [F]
    push_cast
    rw [h2pi]
    simp

private lemma ascPochhammer_eval_eq_gamma_div_real {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = Real.Gamma (a + n) / Real.Gamma a := by
  have hprod : (ascPochhammer ℝ n).eval a = ∏ i ∈ Finset.range n, (a + i) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]
  rw [hprod, Real.Gamma_add_nat_div ha n]

private lemma norm_one_sub_cpow_neg_le {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖(1 - w) ^ (-(s : ℂ))‖ ≤ (1 - ‖w‖) ^ (-s) := by
  let c : ℕ → ℝ := fun m ↦ Real.Gamma (s + m) / (Real.Gamma s * (m.factorial : ℝ))
  have hc_nn : ∀ m : ℕ, 0 ≤ c m := fun m ↦
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (mul_nonneg (Real.Gamma_pos_of_pos hs).le (Nat.cast_nonneg _))
  have hsumC := Complex.hasSum_negBinom hs hw
  have hsumR := Real.hasSum_negBinom hs (norm_nonneg w) hw
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖((c m : ℝ) : ℂ) * w ^ m‖) := by
    refine hsumR.summable.congr fun m ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nn m), norm_pow]
  have hle := norm_tsum_le_tsum_norm hnorm_sum
  rw [hsumC.tsum_eq] at hle
  refine hle.trans_eq ?_
  rw [← hsumR.tsum_eq]
  congr 1
  ext m
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nn m), norm_pow]

private lemma integral_unitCircleMeasure_inv_norm_one_sub_rpow_eq_hypergeom {s : ℝ} (hs : 0 < s)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∫ ζ, ‖1 - z * star ζ‖ ^ (-2 * s) ∂unitCircleMeasure =
      ₂F₁ s s 1 (‖z‖ ^ 2) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  let c : ℕ → ℝ := fun m ↦ Real.Gamma (s + m) / (Real.Gamma s * (m.factorial : ℝ))
  have hc_nn : ∀ m : ℕ, 0 ≤ c m := fun m ↦
    div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
      (mul_nonneg (Real.Gamma_pos_of_pos hs).le (Nat.cast_nonneg _))
  have hsumR := Real.hasSum_negBinom hs (norm_nonneg z) hz1
  have hc_summ : Summable (fun m : ℕ ↦ c m * ‖z‖ ^ m) := hsumR.summable
  let B : ℝ := (1 - ‖z‖) ^ (-s)
  have hboundF : ∀ ζ ∈ unitCircleSet, ‖(1 - z * star ζ) ^ (-(s : ℂ))‖ ≤ B := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
    have hw1 : ‖z * star ζ‖ < 1 := by simpa [hζ1] using hz1
    have hle := norm_one_sub_cpow_neg_le hs hw1
    have hnormw : ‖z * star ζ‖ = ‖z‖ := by simp [hζ1]
    rw [hnormw] at hle
    exact hle
  have hcont_pow : Continuous fun θ : ℝ ↦ (1 - z * star (unitCircleParam θ)) ^ (-(s : ℂ)) := by
    refine continuous_iff_continuousAt.mpr fun θ ↦ ?_
    have hmem : z * star (unitCircleParam θ) ∈ openUnitDisk := by
      rw [mem_openUnitDisk_iff, norm_mul, norm_star, Complex.norm_unitCircleParam, mul_one]
      exact hz1
    have hlin : Continuous fun t : ℝ ↦ 1 - z * star (unitCircleParam t) :=
      continuous_const.sub
        (continuous_const.mul (continuous_star.comp Complex.continuous_unitCircleParam))
    exact ContinuousAt.comp (g := fun u : ℂ ↦ u ^ (-(s : ℂ)))
      (f := fun t : ℝ ↦ 1 - z * star (unitCircleParam t))
      ((Complex.hasStrictDerivAt_cpow_const
        (one_sub_mem_slitPlane hmem)).hasDerivAt.differentiableAt.continuousAt)
      hlin.continuousAt
  have hofReal : ((∫ ζ, ‖1 - z * star ζ‖ ^ (-2 * s) ∂unitCircleMeasure : ℝ) : ℂ) =
      ∫ ζ, ((1 - z * star ζ) ^ (-(s : ℂ))) * ((1 - star z * ζ) ^ (-(s : ℂ)))
        ∂unitCircleMeasure := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hw1 : ‖z * star ζ‖ < 1 := by
      simpa [norm_mul, norm_star, mem_unitCircleSet_iff.mp hζ] using hz1
    have hfac := Complex.norm_one_sub_rpow_neg_two_mul (a := s) hw1
    rw [star_mul, star_star, mul_comm ζ (star z)] at hfac
    exact hfac
  have hstep1 :
      HasSum
        (fun n : ℕ ↦
          ((c n : ℝ) : ℂ) * (star z) ^ n *
            ∫ ζ, ((1 - z * star ζ) ^ (-(s : ℂ))) * ζ ^ n ∂unitCircleMeasure)
        (∫ ζ, ((1 - z * star ζ) ^ (-(s : ℂ))) * ((1 - star z * ζ) ^ (-(s : ℂ)))
          ∂unitCircleMeasure) := by
    let F : ℕ → ℂ → ℂ := fun n ζ ↦
      ((1 - z * star ζ) ^ (-(s : ℂ))) * (((c n : ℝ) : ℂ) * (star z * ζ) ^ n)
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) unitCircleMeasure := by
      intro n
      rw [Complex.aestronglyMeasurable_unitCircleMeasure_iff]
      refine (hcont_pow.mul (continuous_const.mul
        ((continuous_const.mul Complex.continuous_unitCircleParam).pow n))).aestronglyMeasurable
    have hbd : ∀ n : ℕ, ∀ᵐ ζ ∂unitCircleMeasure, ‖F n ζ‖ ≤ B * (c n * ‖z‖ ^ n) := by
      intro n
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
      have hFζ := hboundF ζ hζ
      have hterm : ‖((c n : ℝ) : ℂ) * (star z * ζ) ^ n‖ = c n * ‖z‖ ^ n := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nn n), norm_pow,
          norm_mul, norm_star, hζ1, mul_one]
      calc ‖F n ζ‖ = ‖(1 - z * star ζ) ^ (-(s : ℂ))‖ * ‖((c n : ℝ) : ℂ) * (star z * ζ) ^ n‖ :=
            norm_mul _ _
        _ ≤ B * (c n * ‖z‖ ^ n) := by
            rw [hterm]
            exact mul_le_mul_of_nonneg_right hFζ (by positivity)
    have hsum_bd : Summable (fun n : ℕ ↦ B * (c n * ‖z‖ ^ n)) := hc_summ.mul_left B
    have hpt : ∀ᵐ ζ ∂unitCircleMeasure,
        HasSum (fun n : ℕ ↦ F n ζ)
          (((1 - z * star ζ) ^ (-(s : ℂ))) * ((1 - star z * ζ) ^ (-(s : ℂ)))) := by
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hw1 : ‖star z * ζ‖ < 1 := by
        simpa [norm_mul, norm_star, mem_unitCircleSet_iff.mp hζ] using hz1
      exact (Complex.hasSum_negBinom hs hw1).mul_left _
    have hsInt := MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ B * (c n * ‖z‖ ^ n)) hmeas hbd
      (ae_of_all _ fun _ ↦ hsum_bd) (integrable_const _) hpt
    refine hsInt.congr_fun fun n ↦ ?_
    have hF_eq : (fun ζ ↦ F n ζ) = fun ζ ↦
        (((c n : ℝ) : ℂ) * (star z) ^ n) * (((1 - z * star ζ) ^ (-(s : ℂ))) * ζ ^ n) := by
      ext ζ
      dsimp only [F]
      rw [mul_pow]
      ring
    rw [hF_eq, integral_const_mul]
  have hstep2 : ∀ n : ℕ,
      ∫ ζ, ((1 - z * star ζ) ^ (-(s : ℂ))) * ζ ^ n ∂unitCircleMeasure =
        ((c n : ℝ) : ℂ) * z ^ n := by
    intro n
    let G : ℕ → ℂ → ℂ := fun m ζ ↦ (((c m : ℝ) : ℂ) * (z * star ζ) ^ m) * ζ ^ n
    have hmeas : ∀ m : ℕ, AEStronglyMeasurable (G m) unitCircleMeasure := by
      intro m
      rw [Complex.aestronglyMeasurable_unitCircleMeasure_iff]
      refine ((continuous_const.mul ((continuous_const.mul
        (continuous_star.comp Complex.continuous_unitCircleParam)).pow m)).mul
        (Complex.continuous_unitCircleParam.pow n)).aestronglyMeasurable
    have hbd : ∀ m : ℕ, ∀ᵐ ζ ∂unitCircleMeasure, ‖G m ζ‖ ≤ c m * ‖z‖ ^ m := by
      intro m
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc_nn m),
        norm_pow, norm_pow, norm_mul, norm_star, hζ1, mul_one, one_pow, mul_one]
    have hpt : ∀ᵐ ζ ∂unitCircleMeasure,
        HasSum (fun m : ℕ ↦ G m ζ) (((1 - z * star ζ) ^ (-(s : ℂ))) * ζ ^ n) := by
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      have hw1 : ‖z * star ζ‖ < 1 := by
        simpa [norm_mul, norm_star, mem_unitCircleSet_iff.mp hζ] using hz1
      exact (Complex.hasSum_negBinom hs hw1).mul_right _
    have hsInt := MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ c m * ‖z‖ ^ m) hmeas hbd
      (ae_of_all _ fun _ ↦ hc_summ) (integrable_const _) hpt
    have hterm_eq : ∀ m : ℕ,
        ∫ ζ, G m ζ ∂unitCircleMeasure =
          if m = n then ((c n : ℝ) : ℂ) * z ^ n else 0 := by
      intro m
      have hG_eq : (fun ζ ↦ G m ζ) = fun ζ ↦
          (((c m : ℝ) : ℂ) * z ^ m) * ((star ζ) ^ m * ζ ^ n) := by
        ext ζ
        dsimp only [G]
        rw [mul_pow]
        ring
      rw [hG_eq, integral_const_mul, integral_unitCircleMeasure_star_pow_mul_pow m n]
      split_ifs with hmn
      · subst hmn; ring
      · ring
    have hsum_single :
        HasSum (fun m : ℕ ↦ ∫ ζ, G m ζ ∂unitCircleMeasure) (((c n : ℝ) : ℂ) * z ^ n) := by
      have hs0 := hasSum_ite_eq n (((c n : ℝ) : ℂ) * z ^ n)
      refine hs0.congr_fun fun m ↦ ?_
      rw [hterm_eq m]
    exact hsInt.unique hsum_single
  have hsum_terms :
      HasSum (fun n : ℕ ↦ (((c n ^ 2 * (‖z‖ ^ 2) ^ n : ℝ) : ℂ)))
        ((∫ ζ, ‖1 - z * star ζ‖ ^ (-2 * s) ∂unitCircleMeasure : ℝ) : ℂ) := by
    rw [hofReal]
    refine hstep1.congr_fun fun n ↦ ?_
    rw [hstep2 n]
    have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      change starRingEnd ℂ z * z = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    symm
    calc ((c n : ℝ) : ℂ) * (star z) ^ n * (((c n : ℝ) : ℂ) * z ^ n)
        = (((c n * c n : ℝ) : ℂ)) * (star z * z) ^ n := by
          push_cast; rw [mul_pow]; ring
      _ = ((c n ^ 2 * (‖z‖ ^ 2) ^ n : ℝ) : ℂ) := by
          rw [hzz, ← sq, ← ofReal_pow, ← ofReal_mul]
  have hsum_real :
      HasSum (fun n : ℕ ↦ c n ^ 2 * (‖z‖ ^ 2) ^ n)
        (∫ ζ, ‖1 - z * star ζ‖ ^ (-2 * s) ∂unitCircleMeasure) := by
    have hre := Complex.reCLM.hasSum hsum_terms
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using hre
  have h2f1_hasSum :
      HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient s s 1 n * (‖z‖ ^ 2) ^ n)
        (₂F₁ s s 1 (‖z‖ ^ 2)) := by
    refine hasSum_ordinaryHypergeometric s s 1 ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_lt_one_iff_abs_lt_one _).mpr (by simpa [abs_norm] using hz1)
  have hcoeff_eq : ∀ n : ℕ, c n ^ 2 = ordinaryHypergeometricCoefficient s s 1 n := by
    intro n
    dsimp only [ordinaryHypergeometricCoefficient]
    rw [ascPochhammer_eval_eq_gamma_div_real hs n, ascPochhammer_eval_one]
    dsimp only [c]
    have hg : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hg, hfac]
  have h2f1_eq : HasSum (fun n : ℕ ↦ c n ^ 2 * (‖z‖ ^ 2) ^ n) (₂F₁ s s 1 (‖z‖ ^ 2)) :=
    h2f1_hasSum.congr_fun fun n ↦ by rw [hcoeff_eq n]
  exact hsum_real.unique h2f1_eq

private lemma ordinaryHypergeometric_sq_le_gamma_limit {s x : ℝ} (hs : 1 / 2 < s)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ₂F₁ (1 - s) (1 - s) 1 x ≤ Real.Gamma (2 * s - 1) / Real.Gamma s ^ 2 := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hcab : 0 < (1 : ℝ) - (1 - s) - (1 - s) := by linarith
  have htend := Real.tendsto_ordinaryHypergeometric_one_left (a := 1 - s) (b := 1 - s) (c := 1)
    hc hcab
  have hlim_eq : Real.Gamma 1 * Real.Gamma (1 - (1 - s) - (1 - s)) /
      (Real.Gamma (1 - (1 - s)) * Real.Gamma (1 - (1 - s))) =
      Real.Gamma (2 * s - 1) / Real.Gamma s ^ 2 := by
    rw [Real.Gamma_one, one_mul]
    congr 1
    · congr 1; ring
    · rw [show (1 : ℝ) - (1 - s) = s by ring, sq]
  rw [hlim_eq] at htend
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hx1] with y hy
  have hy0 : 0 ≤ y := le_trans hx0 hy.1.le
  have hy1 : ‖y‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hy0]
    exact hy.2
  have hx1' : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hx1
  have hsx := hasSum_ordinaryHypergeometric (1 - s) (1 - s) 1 hx1'
  have hsy := hasSum_ordinaryHypergeometric (1 - s) (1 - s) 1 hy1
  refine hasSum_le (fun n ↦ ?_) hsx hsy
  have hcoeff_nn : 0 ≤ ordinaryHypergeometricCoefficient (1 - s) (1 - s) 1 n := by
    dsimp only [ordinaryHypergeometricCoefficient]
    rw [ascPochhammer_eval_one]
    have hsq : (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 - s) *
        (ascPochhammer ℝ n).eval (1 - s) * (n.factorial : ℝ)⁻¹ =
        ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 - s)) ^ 2 := by ring
    rw [hsq]
    exact sq_nonneg _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hy.1.le n) hcoeff_nn

/-- **Proposition `\ref{MA}` (`unitCircleMeasure` form)**: for `m ∈ \mathbb{R}`, `s > 1/2`, and
`z ∈ \mathbb{D}`, `\int_{\mathbb{T}} (1 - |z|^2)^m |1 - z \bar\zeta|^{-2s} dm(\zeta) \le
\frac{\Gamma(2s - 1)}{\Gamma^2(s)} (1 - |z|^2)^{m - 2s + 1}`. -/
theorem integral_unitCircleMeasure_inv_norm_one_sub_rpow {m s : ℝ} (hs : 1 / 2 < s)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∫ ζ, (1 - ‖z‖ ^ 2) ^ m / ‖1 - z * star ζ‖ ^ (2 * s) ∂unitCircleMeasure ≤
      Real.Gamma (2 * s - 1) / Real.Gamma s ^ 2 * (1 - ‖z‖ ^ 2) ^ (m - 2 * s + 1) := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1r : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hs_pos : 0 < s := by linarith
  have heq : (fun ζ : ℂ ↦ (1 - ‖z‖ ^ 2) ^ m / ‖1 - z * star ζ‖ ^ (2 * s)) =
      fun ζ : ℂ ↦ (1 - ‖z‖ ^ 2) ^ m * ‖1 - z * star ζ‖ ^ (-2 * s) := by
    ext ζ
    rw [div_eq_mul_inv, neg_mul, Real.rpow_neg (norm_nonneg _)]
  rw [heq, integral_const_mul,
    integral_unitCircleMeasure_inv_norm_one_sub_rpow_eq_hypergeom hs_pos hz]
  have hx1 : |‖z‖ ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_lt_one_iff_abs_lt_one _).mpr (by simpa [abs_norm] using hz1)
  have heuler := Real.ordinaryHypergeometric_euler_transform s s (c := 1)
    (fun n ↦ by positivity) hx1
  rw [heuler]
  have hexp : (1 - ‖z‖ ^ 2) ^ m *
      ((1 - ‖z‖ ^ 2) ^ (1 - s - s) * ₂F₁ (1 - s) (1 - s) 1 (‖z‖ ^ 2)) =
      (1 - ‖z‖ ^ 2) ^ (m - 2 * s + 1) * ₂F₁ (1 - s) (1 - s) 1 (‖z‖ ^ 2) := by
    rw [← mul_assoc, ← Real.rpow_add h1r]
    congr 2
    ring
  rw [hexp, mul_comm (Real.Gamma (2 * s - 1) / Real.Gamma s ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h1r.le _)
  exact ordinaryHypergeometric_sq_le_gamma_limit hs (sq_nonneg _) (by
    rw [abs_of_nonneg (sq_nonneg _)] at hx1; exact hx1)

/-- **Proposition `\ref{MA}`**: for `m ∈ \mathbb{R}`, `s > 1/2`, and `z ∈ \mathbb{D}`,
`\frac{1}{2\pi}\int_0^{2\pi} \frac{(1 - |z|^2)^m}{|1 - z e^{-i\theta}|^{2s}} d\theta \le
\frac{\Gamma(2s - 1)}{\Gamma^2(s)} (1 - |z|^2)^{m - 2s + 1}`. -/
theorem proposition_MA {m s : ℝ} (hs : 1 / 2 < s) {z : ℂ} (hz : z ∈ openUnitDisk) :
    (2 * π)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * π),
          (1 - ‖z‖ ^ 2) ^ m / ‖1 - z * Complex.exp (-(θ : ℂ) * I)‖ ^ (2 * s) ≤
      Real.Gamma (2 * s - 1) / Real.Gamma s ^ 2 * (1 - ‖z‖ ^ 2) ^ (m - 2 * s + 1) := by
  have hle := integral_unitCircleMeasure_inv_norm_one_sub_rpow (m := m) hs hz
  rw [Complex.integral_unitCircleMeasure_eq, smul_eq_mul] at hle
  refine le_trans (le_of_eq ?_) hle
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [star_unitCircleParam, unitCircleParam_def]
  rw [show Complex.exp (I * ((-θ : ℝ) : ℂ)) = Complex.exp (-(θ : ℂ) * I) by
    congr 1; push_cast; ring]

end PropositionMA

/-! ### Wirtinger Derivatives and Harmonicity of $u_{\alpha,\beta}$ -/

section KernelWirtingerAndHarmonic

private lemma contDiffAt_cpow_const_of_slitPlane (c : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    ContDiffAt ℂ ⊤ (fun u : ℂ ↦ u ^ c) w := by
  have hd : DifferentiableOn ℂ (fun u : ℂ ↦ u ^ c) slitPlane := fun u hu ↦
    (Complex.hasStrictDerivAt_cpow_const hu).hasDerivAt.differentiableAt.differentiableWithinAt
  exact (hd.contDiffOn Complex.isOpen_slitPlane).contDiffAt (Complex.isOpen_slitPlane.mem_nhds hw)

private lemma differentiableAt_cpow_const_of_slitPlane (c : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    DifferentiableAt ℂ (fun u : ℂ ↦ u ^ c) w :=
  (Complex.hasStrictDerivAt_cpow_const hw).hasDerivAt.differentiableAt

private lemma deriv_cpow_const_of_slitPlane (c : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    deriv (fun u : ℂ ↦ u ^ c) w = c * w ^ (c - 1) :=
  (Complex.hasStrictDerivAt_cpow_const hw).hasDerivAt.deriv

private lemma differentiableAt_one_sub_mul_star (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w * star w) z :=
  (differentiableAt_const 1).sub (differentiableAt_id.mul Complex.conjCLE.differentiableAt)

private lemma planarWirtingerDeriv_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDeriv (fun w ↦ f w * g w) z =
      f z * planarWirtingerDeriv g z + planarWirtingerDeriv f z * g z := by
  simpa only [planarWirtingerDeriv_apply, smul_eq_mul] using
    TauCeti.wirtingerDeriv_smul_apply hf hg (1 : ℂ)

private lemma planarWirtingerDerivBar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDerivBar (fun w ↦ f w * g w) z =
      f z * planarWirtingerDerivBar g z + planarWirtingerDerivBar f z * g z := by
  simpa only [planarWirtingerDerivBar_apply, smul_eq_mul] using
    TauCeti.conjWirtingerDeriv_smul_apply hf hg (1 : ℂ)

private lemma planarWirtingerDeriv_inv_comp {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hfz : f z ≠ 0) :
    planarWirtingerDeriv (fun w ↦ (f w)⁻¹) z = -planarWirtingerDeriv f z / (f z) ^ 2 := by
  have hinv : HasDerivAt (fun u : ℂ ↦ u⁻¹) (-(f z ^ 2)⁻¹) (f z) := hasDerivAt_inv hfz
  rw [show (fun w ↦ (f w)⁻¹) = (fun u : ℂ ↦ u⁻¹) ∘ f from rfl,
    planarWirtingerDeriv_comp_of_differentiableAt_left hinv.differentiableAt hf, hinv.deriv]
  ring

private lemma planarWirtingerDeriv_const_sub (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ c - f w) z = -planarWirtingerDeriv f z := by
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, fderiv_const_sub]
  simp only [neg_apply]
  ring

private lemma planarWirtingerDerivBar_const_sub (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ c - f w) z = -planarWirtingerDerivBar f z := by
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, fderiv_const_sub]
  simp only [neg_apply]
  ring

private lemma planarWirtingerDeriv_one_sub (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ 1 - w) z = -1 := by
  rw [planarWirtingerDeriv_const_sub, planarWirtingerDeriv_id]

private lemma planarWirtingerDerivBar_one_sub (z : ℂ) :
    planarWirtingerDerivBar (fun w : ℂ ↦ 1 - w) z = 0 := by
  rw [planarWirtingerDerivBar_const_sub, planarWirtingerDerivBar_id, neg_zero]

private lemma planarWirtingerDeriv_one_sub_star (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ 1 - star w) z = 0 := by
  rw [planarWirtingerDeriv_const_sub]
  change -planarWirtingerDeriv conj z = 0
  rw [planarWirtingerDeriv_conj, neg_zero]

private lemma planarWirtingerDerivBar_one_sub_star (z : ℂ) :
    planarWirtingerDerivBar (fun w : ℂ ↦ 1 - star w) z = -1 := by
  rw [planarWirtingerDerivBar_const_sub]
  change -planarWirtingerDerivBar conj z = -1
  rw [planarWirtingerDerivBar_conj]

private lemma planarWirtingerDeriv_one_sub_mul_star (z : ℂ) :
    planarWirtingerDeriv (fun w : ℂ ↦ 1 - w * star w) z = -star z := by
  rw [planarWirtingerDeriv_const_sub,
    planarWirtingerDeriv_mul (f := fun w : ℂ ↦ w) (g := fun w : ℂ ↦ star w)
      differentiableAt_id Complex.conjCLE.differentiableAt,
    planarWirtingerDeriv_id]
  change -(z * planarWirtingerDeriv conj z + 1 * star z) = -star z
  rw [planarWirtingerDeriv_conj]
  ring

private lemma planarWirtingerDerivBar_one_sub_mul_star (z : ℂ) :
    planarWirtingerDerivBar (fun w : ℂ ↦ 1 - w * star w) z = -z := by
  rw [planarWirtingerDerivBar_const_sub,
    planarWirtingerDerivBar_mul (f := fun w : ℂ ↦ w) (g := fun w : ℂ ↦ star w)
      differentiableAt_id Complex.conjCLE.differentiableAt,
    planarWirtingerDerivBar_id]
  change -(z * planarWirtingerDerivBar conj z + 0 * star z) = -z
  rw [planarWirtingerDerivBar_conj]
  ring

private lemma alphaBetaKernel_eq_cpow_prod (α β z : ℂ) :
    alphaBetaKernel α β z =
      (1 - z * star z) ^ (α + β + 1) * (1 - z) ^ (-(α + 1)) * (1 - star z) ^ (-(β + 1)) := by
  have hns : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * star z := by
    change _ = 1 - z * starRingEnd ℂ z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [alphaBetaKernel_apply, hns, div_eq_mul_inv, mul_inv,
    ← Complex.cpow_neg (1 - z), ← Complex.cpow_neg (1 - star z)]
  ring

/-- The fundamental `(\alpha, \beta)`-harmonic kernel `u_{\alpha,\beta}` is `C^\infty` on the open
unit disc `\mathbb{D}`. -/
theorem contDiffOn_alphaBetaKernel (α β : ℂ) :
    ContDiffOn ℝ ⊤ (alphaBetaKernel α β) openUnitDisk := by
  intro z hz
  have h1 : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ (1 - w * star w) ^ (α + β + 1)) z := by
    have houter : ContDiffAt ℝ ⊤ (fun u : ℂ ↦ u ^ (α + β + 1)) (1 - z * star z) :=
      (contDiffAt_cpow_const_of_slitPlane (α + β + 1)
        (one_sub_mul_star_mem_slitPlane hz)).restrict_scalars ℝ
    have hinner : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ 1 - w * star w) z :=
      contDiffAt_const.sub (contDiffAt_id.mul Complex.conjCLE.contDiff.contDiffAt)
    exact houter.comp z hinner
  have h2 : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ (1 - w) ^ (-(α + 1))) z := by
    have houter : ContDiffAt ℝ ⊤ (fun u : ℂ ↦ u ^ (-(α + 1))) (1 - z) :=
      (contDiffAt_cpow_const_of_slitPlane (-(α + 1))
        (one_sub_mem_slitPlane hz)).restrict_scalars ℝ
    exact houter.comp z (contDiffAt_const.sub contDiffAt_id)
  have h3 : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ (1 - star w) ^ (-(β + 1))) z := by
    have houter : ContDiffAt ℝ ⊤ (fun u : ℂ ↦ u ^ (-(β + 1))) (1 - star z) :=
      (contDiffAt_cpow_const_of_slitPlane (-(β + 1))
        (one_sub_star_mem_slitPlane hz)).restrict_scalars ℝ
    exact houter.comp z (contDiffAt_const.sub Complex.conjCLE.contDiff.contDiffAt)
  have hprod : ContDiffAt ℝ ⊤
      (fun w : ℂ ↦ (1 - w * star w) ^ (α + β + 1) * (1 - w) ^ (-(α + 1)) *
        (1 - star w) ^ (-(β + 1))) z := (h1.mul h2).mul h3
  have heq : alphaBetaKernel α β = fun w : ℂ ↦
      (1 - w * star w) ^ (α + β + 1) * (1 - w) ^ (-(α + 1)) * (1 - star w) ^ (-(β + 1)) :=
    funext fun w ↦ alphaBetaKernel_eq_cpow_prod α β w
  rw [heq]
  exact hprod.contDiffWithinAt

/-- **Lemma `\ref{partialu}` (holomorphic Wirtinger derivative)**: for `z \in \mathbb{D}`,
`\partial_z u_{\alpha,\beta}(z) = \left(-(\alpha+\beta+1)\frac{\bar z}{1-|z|^2} +`
`\frac{\alpha+1}{1-z}\right) u_{\alpha,\beta}(z)`. -/
theorem planarWirtingerDeriv_alphaBetaKernel (α β : ℂ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDeriv (alphaBetaKernel α β) z =
      (-(α + β + 1) * (star z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) + (α + 1) / (1 - z)) *
        alphaBetaKernel α β z := by
  let f1 : ℂ → ℂ := fun w ↦ (1 - w * star w) ^ (α + β + 1)
  let f2 : ℂ → ℂ := fun w ↦ (1 - w) ^ (-(α + 1))
  let f3 : ℂ → ℂ := fun w ↦ (1 - star w) ^ (-(β + 1))
  have hs0 : 1 - z * star z ∈ slitPlane := one_sub_mul_star_mem_slitPlane hz
  have hs1 : 1 - z ∈ slitPlane := one_sub_mem_slitPlane hz
  have hs2 : 1 - star z ∈ slitPlane := one_sub_star_mem_slitPlane hz
  have hne0 : 1 - z * star z ≠ 0 := slitPlane_ne_zero hs0
  have hne1 : 1 - z ≠ 0 := slitPlane_ne_zero hs1
  have hd_in1 : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w * star w) z :=
    differentiableAt_one_sub_mul_star z
  have hd_in2 : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w) z :=
    (differentiableAt_const 1).sub differentiableAt_id
  have hd_in3 : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - star w) z :=
    (differentiableAt_const 1).sub Complex.conjCLE.differentiableAt
  have hd_out1 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ (α + β + 1)) (1 - z * star z) :=
    differentiableAt_cpow_const_of_slitPlane _ hs0
  have hd_out2 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ (-(α + 1))) (1 - z) :=
    differentiableAt_cpow_const_of_slitPlane _ hs1
  have hd_out3 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ (-(β + 1))) (1 - star z) :=
    differentiableAt_cpow_const_of_slitPlane _ hs2
  have hf1 : DifferentiableAt ℝ f1 z :=
    (hd_out1.restrictScalars ℝ).comp (f := fun w : ℂ ↦ 1 - w * star w) z hd_in1
  have hf2 : DifferentiableAt ℝ f2 z :=
    (hd_out2.restrictScalars ℝ).comp (f := fun w : ℂ ↦ 1 - w) z hd_in2
  have hf3 : DifferentiableAt ℝ f3 z :=
    (hd_out3.restrictScalars ℝ).comp (f := fun w : ℂ ↦ 1 - star w) z hd_in3
  have hp1 : planarWirtingerDeriv f1 z =
      (-(α + β + 1) * (star z / (1 - z * star z))) * f1 z := by
    rw [show f1 = (fun u : ℂ ↦ u ^ (α + β + 1)) ∘ (fun w : ℂ ↦ 1 - w * star w) from rfl,
      planarWirtingerDeriv_comp_of_differentiableAt_left
        (g := fun u : ℂ ↦ u ^ (α + β + 1)) (F := fun w : ℂ ↦ 1 - w * star w) hd_out1 hd_in1,
      deriv_cpow_const_of_slitPlane _ hs0, planarWirtingerDeriv_one_sub_mul_star]
    have hpow : (1 - z * star z) ^ (α + β + 1 - 1) * (1 - z * star z) =
        (1 - z * star z) ^ (α + β + 1) := by
      have := Complex.cpow_add (x := 1 - z * star z) (α + β + 1 - 1) 1 hne0
      simpa using this.symm
    dsimp only [Function.comp_def]
    rw [← hpow]
    field_simp [hne0]
  have hp2 : planarWirtingerDeriv f2 z = ((α + 1) / (1 - z)) * f2 z := by
    rw [show f2 = (fun u : ℂ ↦ u ^ (-(α + 1))) ∘ (fun w : ℂ ↦ 1 - w) from rfl,
      planarWirtingerDeriv_comp_of_differentiableAt_left
        (g := fun u : ℂ ↦ u ^ (-(α + 1))) (F := fun w : ℂ ↦ 1 - w) hd_out2 hd_in2,
      deriv_cpow_const_of_slitPlane _ hs1, planarWirtingerDeriv_one_sub]
    have hpow : (1 - z) ^ (-(α + 1) - 1) * (1 - z) = (1 - z) ^ (-(α + 1)) := by
      have := Complex.cpow_add (x := 1 - z) (-(α + 1) - 1) 1 hne1
      simpa using this.symm
    dsimp only [Function.comp_def]
    rw [← hpow]
    field_simp [hne1]
  have hp3 : planarWirtingerDeriv f3 z = 0 := by
    rw [show f3 = (fun u : ℂ ↦ u ^ (-(β + 1))) ∘ (fun w : ℂ ↦ 1 - star w) from rfl,
      planarWirtingerDeriv_comp_of_differentiableAt_left
        (g := fun u : ℂ ↦ u ^ (-(β + 1))) (F := fun w : ℂ ↦ 1 - star w) hd_out3 hd_in3,
      planarWirtingerDeriv_one_sub_star, mul_zero]
  have heq : alphaBetaKernel α β = fun w ↦ (f1 w * f2 w) * f3 w :=
    funext fun w ↦ alphaBetaKernel_eq_cpow_prod α β w
  have hns : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * star z := by
    change _ = 1 - z * starRingEnd ℂ z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [alphaBetaKernel_eq_cpow_prod, heq,
    planarWirtingerDeriv_mul (f := fun w ↦ f1 w * f2 w) (g := f3) (hf1.mul hf2) hf3,
    hp3, mul_zero, zero_add, planarWirtingerDeriv_mul (f := f1) (g := f2) hf1 hf2, hp1, hp2, hns]
  change _ = _ * (f1 z * f2 z * f3 z)
  ring

/-- **Lemma `\ref{partialu}` (conjugate Wirtinger derivative)**: for `z \in \mathbb{D}`,
`\partial_{\bar z} u_{\alpha,\beta}(z) = \left(-(\alpha+\beta+1)\frac{z}{1-|z|^2} +`
`\frac{\beta+1}{1-\bar z}\right) u_{\alpha,\beta}(z)`. -/
theorem planarWirtingerDerivBar_alphaBetaKernel (α β : ℂ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDerivBar (alphaBetaKernel α β) z =
      (-(α + β + 1) * (z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) + (β + 1) / (1 - star z)) *
        alphaBetaKernel α β z := by
  let f1 : ℂ → ℂ := fun w ↦ (1 - w * star w) ^ (α + β + 1)
  let f2 : ℂ → ℂ := fun w ↦ (1 - w) ^ (-(α + 1))
  let f3 : ℂ → ℂ := fun w ↦ (1 - star w) ^ (-(β + 1))
  have hs0 : 1 - z * star z ∈ slitPlane := one_sub_mul_star_mem_slitPlane hz
  have hs1 : 1 - z ∈ slitPlane := one_sub_mem_slitPlane hz
  have hs2 : 1 - star z ∈ slitPlane := one_sub_star_mem_slitPlane hz
  have hne0 : 1 - z * star z ≠ 0 := slitPlane_ne_zero hs0
  have hne2 : 1 - star z ≠ 0 := slitPlane_ne_zero hs2
  have hd_in1 : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w * star w) z :=
    differentiableAt_one_sub_mul_star z
  have hd_in2 : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w) z :=
    (differentiableAt_const 1).sub differentiableAt_id
  have hd_in3 : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - star w) z :=
    (differentiableAt_const 1).sub Complex.conjCLE.differentiableAt
  have hd_out1 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ (α + β + 1)) (1 - z * star z) :=
    differentiableAt_cpow_const_of_slitPlane _ hs0
  have hd_out2 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ (-(α + 1))) (1 - z) :=
    differentiableAt_cpow_const_of_slitPlane _ hs1
  have hd_out3 : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ (-(β + 1))) (1 - star z) :=
    differentiableAt_cpow_const_of_slitPlane _ hs2
  have hf1 : DifferentiableAt ℝ f1 z :=
    (hd_out1.restrictScalars ℝ).comp (f := fun w : ℂ ↦ 1 - w * star w) z hd_in1
  have hf2 : DifferentiableAt ℝ f2 z :=
    (hd_out2.restrictScalars ℝ).comp (f := fun w : ℂ ↦ 1 - w) z hd_in2
  have hf3 : DifferentiableAt ℝ f3 z :=
    (hd_out3.restrictScalars ℝ).comp (f := fun w : ℂ ↦ 1 - star w) z hd_in3
  have hp1 : planarWirtingerDerivBar f1 z =
      (-(α + β + 1) * (z / (1 - z * star z))) * f1 z := by
    rw [show f1 = (fun u : ℂ ↦ u ^ (α + β + 1)) ∘ (fun w : ℂ ↦ 1 - w * star w) from rfl,
      planarWirtingerDerivBar_comp_of_differentiableAt_left
        (g := fun u : ℂ ↦ u ^ (α + β + 1)) (F := fun w : ℂ ↦ 1 - w * star w) hd_out1 hd_in1,
      deriv_cpow_const_of_slitPlane _ hs0, planarWirtingerDerivBar_one_sub_mul_star]
    have hpow : (1 - z * star z) ^ (α + β + 1 - 1) * (1 - z * star z) =
        (1 - z * star z) ^ (α + β + 1) := by
      have := Complex.cpow_add (x := 1 - z * star z) (α + β + 1 - 1) 1 hne0
      simpa using this.symm
    dsimp only [Function.comp_def]
    rw [← hpow]
    field_simp [hne0]
  have hp2 : planarWirtingerDerivBar f2 z = 0 := by
    rw [show f2 = (fun u : ℂ ↦ u ^ (-(α + 1))) ∘ (fun w : ℂ ↦ 1 - w) from rfl,
      planarWirtingerDerivBar_comp_of_differentiableAt_left
        (g := fun u : ℂ ↦ u ^ (-(α + 1))) (F := fun w : ℂ ↦ 1 - w) hd_out2 hd_in2,
      planarWirtingerDerivBar_one_sub, mul_zero]
  have hp3 : planarWirtingerDerivBar f3 z = ((β + 1) / (1 - star z)) * f3 z := by
    rw [show f3 = (fun u : ℂ ↦ u ^ (-(β + 1))) ∘ (fun w : ℂ ↦ 1 - star w) from rfl,
      planarWirtingerDerivBar_comp_of_differentiableAt_left
        (g := fun u : ℂ ↦ u ^ (-(β + 1))) (F := fun w : ℂ ↦ 1 - star w) hd_out3 hd_in3,
      deriv_cpow_const_of_slitPlane _ hs2, planarWirtingerDerivBar_one_sub_star]
    have hpow : (1 - star z) ^ (-(β + 1) - 1) * (1 - star z) = (1 - star z) ^ (-(β + 1)) := by
      have := Complex.cpow_add (x := 1 - star z) (-(β + 1) - 1) 1 hne2
      simpa using this.symm
    dsimp only [Function.comp_def]
    rw [← hpow]
    field_simp [hne2]
  have heq : alphaBetaKernel α β = fun w ↦ (f1 w * f2 w) * f3 w :=
    funext fun w ↦ alphaBetaKernel_eq_cpow_prod α β w
  have hns : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * star z := by
    change _ = 1 - z * starRingEnd ℂ z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [alphaBetaKernel_eq_cpow_prod, heq,
    planarWirtingerDerivBar_mul (f := fun w ↦ f1 w * f2 w) (g := f3) (hf1.mul hf2) hf3,
    hp3, planarWirtingerDerivBar_mul (f := f1) (g := f2) hf1 hf2, hp1, hp2, mul_zero, zero_add, hns]
  change _ = _ * (f1 z * f2 z * f3 z)
  ring

/-- **Theorem `\ref{Uab}` (harmonicity)**: for all `\alpha, \beta \in \mathbb{C}`,
`u_{\alpha,\beta} \in h_{\alpha,\beta}(\mathbb{D})`. -/
theorem isAlphaBetaHarmonic_alphaBetaKernel (α β : ℂ) :
    IsAlphaBetaHarmonic α β (alphaBetaKernel α β) := by
  rw [isAlphaBetaHarmonic_iff]
  refine ⟨(contDiffOn_alphaBetaKernel α β).of_le le_top, fun z hz ↦ ?_⟩
  let A : ℂ → ℂ := fun w ↦
    -(α + β + 1) * (w / (1 - w * star w)) + (β + 1) / (1 - star w)
  have hns : ∀ w : ℂ, ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) = 1 - w * star w := fun w ↦ by
    change _ = 1 - w * starRingEnd ℂ w
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hev : planarWirtingerDerivBar (alphaBetaKernel α β) =ᶠ[𝓝 z]
      fun w ↦ A w * alphaBetaKernel α β w := by
    filter_upwards [isOpen_openUnitDisk.mem_nhds hz] with w hw
    rw [planarWirtingerDerivBar_alphaBetaKernel α β hw]
    dsimp only [A]
    rw [hns w]
  have hne0 : 1 - z * star z ≠ 0 := slitPlane_ne_zero (one_sub_mul_star_mem_slitPlane hz)
  have hne1 : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane hz)
  have hne2 : 1 - star z ≠ 0 := slitPlane_ne_zero (one_sub_star_mem_slitPlane hz)
  have hd_denom : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w * star w) z :=
    differentiableAt_one_sub_mul_star z
  have hd_inv0 : DifferentiableAt ℝ (fun w : ℂ ↦ (1 - w * star w)⁻¹) z := by
    change DifferentiableAt ℝ ((fun u : ℂ ↦ u⁻¹) ∘ fun w ↦ 1 - w * star w) z
    exact ((hasDerivAt_inv hne0).differentiableAt.restrictScalars ℝ).comp
      (f := fun w ↦ 1 - w * star w) z hd_denom
  have hd_q : DifferentiableAt ℝ (fun w : ℂ ↦ w * (1 - w * star w)⁻¹) z :=
    differentiableAt_id.mul hd_inv0
  have hd_conj_inv : DifferentiableAt ℝ (fun w : ℂ ↦ (1 - star w)⁻¹) z := by
    change DifferentiableAt ℝ ((fun u : ℂ ↦ u⁻¹) ∘ fun w ↦ 1 - star w) z
    exact ((hasDerivAt_inv hne2).differentiableAt.restrictScalars ℝ).comp
      (f := fun w ↦ 1 - star w) z
      ((differentiableAt_const 1).sub Complex.conjCLE.differentiableAt)
  have hd_A : DifferentiableAt ℝ A z := by
    have hA_eq : A = fun w ↦ -(α + β + 1) * (w * (1 - w * star w)⁻¹) +
        (β + 1) * (1 - star w)⁻¹ := by
      ext w; simp only [A, div_eq_mul_inv]
    rw [hA_eq]
    exact ((differentiableAt_const _).mul hd_q).add ((differentiableAt_const _).mul hd_conj_inv)
  have hd_u : DifferentiableAt ℝ (alphaBetaKernel α β) z :=
    ((contDiffOn_alphaBetaKernel α β).contDiffAt
      (isOpen_openUnitDisk.mem_nhds hz)).differentiableAt (by norm_num)
  have hp_q : planarWirtingerDeriv (fun w : ℂ ↦ w * (1 - w * star w)⁻¹) z =
      1 / (1 - z * star z) ^ 2 := by
    rw [planarWirtingerDeriv_mul (f := fun w : ℂ ↦ w) (g := fun w : ℂ ↦ (1 - w * star w)⁻¹)
        differentiableAt_id hd_inv0,
      planarWirtingerDeriv_id, planarWirtingerDeriv_inv_comp hd_denom hne0,
      planarWirtingerDeriv_one_sub_mul_star]
    field_simp [hne0]
    ring
  have hp_conj_inv : planarWirtingerDeriv (fun w : ℂ ↦ (1 - star w)⁻¹) z = 0 := by
    rw [planarWirtingerDeriv_inv_comp (f := fun w : ℂ ↦ 1 - star w)
        ((differentiableAt_const 1).sub Complex.conjCLE.differentiableAt) hne2,
      planarWirtingerDeriv_one_sub_star]
    ring
  have hp_A : planarWirtingerDeriv A z = -(α + β + 1) / (1 - z * star z) ^ 2 := by
    have hA_eq : A = fun w ↦ -(α + β + 1) * (w * (1 - w * star w)⁻¹) +
        (β + 1) * (1 - star w)⁻¹ := by
      ext w; simp only [A, div_eq_mul_inv]
    rw [hA_eq,
      planarWirtingerDeriv_add
        (f₁ := fun w : ℂ ↦ -(α + β + 1) * (w * (1 - w * star w)⁻¹))
        (f₂ := fun w : ℂ ↦ (β + 1) * (1 - star w)⁻¹)
        ((differentiableAt_const _).mul hd_q) ((differentiableAt_const _).mul hd_conj_inv),
      planarWirtingerDeriv_mul (f := fun _ : ℂ ↦ -(α + β + 1))
        (g := fun w : ℂ ↦ w * (1 - w * star w)⁻¹) (differentiableAt_const _) hd_q,
      planarWirtingerDeriv_const, zero_mul, add_zero, hp_q,
      planarWirtingerDeriv_mul (f := fun _ : ℂ ↦ β + 1) (g := fun w : ℂ ↦ (1 - star w)⁻¹)
        (differentiableAt_const _) hd_conj_inv,
      planarWirtingerDeriv_const, zero_mul, add_zero, hp_conj_inv, mul_zero, add_zero]
    ring
  have hmixed : planarWirtingerDeriv (planarWirtingerDerivBar (alphaBetaKernel α β)) z =
      planarWirtingerDeriv A z * alphaBetaKernel α β z +
        A z * planarWirtingerDeriv (alphaBetaKernel α β) z := by
    rw [hev.planarWirtingerDeriv, planarWirtingerDeriv_mul hd_A hd_u]
    ring
  rw [alphaBetaLaplacian_apply, hmixed, hp_A, planarWirtingerDeriv_alphaBetaKernel α β hz,
    planarWirtingerDerivBar_alphaBetaKernel α β hz]
  dsimp only [A]
  rw [hns z]
  field_simp [hne0, hne1, hne2]
  ring

end KernelWirtingerAndHarmonic

/-! ### Pointwise and $L^p$ Estimates for $u_{\alpha,\beta}$ -/

section KernelNormEstimates

/-- **Theorem `\ref{Uab}`, `\eqref{procuab}`**: for all `\alpha, \beta \in \mathbb{C}` and
`z \in \mathbb{D}`, `|u_{\alpha,\beta}(z)| \le e^{\frac{\pi}{2} |\Im \alpha - \Im \beta|}
\frac{(1 - |z|^2)^{\Re \alpha + \Re \beta + 1}}{|1 - z|^{\Re \alpha + \Re \beta + 2}}`. -/
theorem norm_alphaBetaKernel_le (α β : ℂ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖alphaBetaKernel α β z‖ ≤
      Real.exp (π / 2 * |α.im - β.im|) *
        (1 - ‖z‖ ^ 2) ^ (α.re + β.re + 1) / ‖1 - z‖ ^ (α.re + β.re + 2) := by
  have h1r : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_of_mem hz
  have hre1 : 0 < (1 - z).re := one_sub_re_pos_of_mem hz
  have hre2 : 0 < (1 - star z).re := one_sub_star_re_pos_of_mem hz
  have hne0 : (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr h1r.ne'
  have hne1 : 1 - z ≠ 0 := fun h ↦ by rw [h, zero_re] at hre1; exact hre1.false
  have hne2 : 1 - star z ≠ 0 := fun h ↦ by rw [h, zero_re] at hre2; exact hre2.false
  have harg0 : (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg h1r.le
  have harg_ne : (1 - z).arg ≠ π := Complex.slitPlane_arg_ne_pi (Or.inl hre1)
  have harg_conj : (1 - star z).arg = -(1 - z).arg := by
    have hs : 1 - star z = star (1 - z) := by simp
    rw [hs]
    change ((starRingEnd ℂ) (1 - z)).arg = _
    rw [Complex.arg_conj, ite_eq_right (fun heq ↦ absurd heq harg_ne)]
  have hnorm_conj : ‖1 - star z‖ = ‖1 - z‖ := by
    have hs : 1 - star z = star (1 - z) := by simp
    rw [hs, norm_star]
  have hn0 : ‖(((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) ^ (α + β + 1)‖ =
      (1 - ‖z‖ ^ 2) ^ (α.re + β.re + 1) := by
    rw [Complex.norm_cpow_of_ne_zero hne0, harg0, zero_mul, Real.exp_zero, div_one,
      Complex.norm_real, Real.norm_of_nonneg h1r.le]
    simp
  have hn1 : ‖(1 - z) ^ (α + 1)‖ =
      ‖1 - z‖ ^ (α.re + 1) / Real.exp ((1 - z).arg * α.im) := by
    rw [Complex.norm_cpow_of_ne_zero hne1]
    simp
  have hn2 : ‖(1 - star z) ^ (β + 1)‖ =
      ‖1 - z‖ ^ (β.re + 1) / Real.exp (-(1 - z).arg * β.im) := by
    rw [Complex.norm_cpow_of_ne_zero hne2, hnorm_conj, harg_conj]
    simp
  have hpow_den : ‖1 - z‖ ^ (α.re + 1) * ‖1 - z‖ ^ (β.re + 1) =
      ‖1 - z‖ ^ (α.re + β.re + 2) := by
    rw [← Real.rpow_add (norm_pos_iff.mpr hne1)]
    congr 1
    ring
  have hexp_eq : Real.exp ((1 - z).arg * α.im) * Real.exp (-(1 - z).arg * β.im) =
      Real.exp ((1 - z).arg * (α.im - β.im)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hnorm_u : ‖alphaBetaKernel α β z‖ =
      Real.exp ((1 - z).arg * (α.im - β.im)) *
        (1 - ‖z‖ ^ 2) ^ (α.re + β.re + 1) / ‖1 - z‖ ^ (α.re + β.re + 2) := by
    rw [alphaBetaKernel_apply, norm_div, norm_mul, hn0, hn1, hn2, div_mul_div_comm,
      hpow_den, hexp_eq, div_div_eq_mul_div, mul_comm ((1 - ‖z‖ ^ 2) ^ (α.re + β.re + 1))]
  rw [hnorm_u]
  have harg_bd : |(1 - z).arg| ≤ π / 2 := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre1)).le
  have hexp_le : Real.exp ((1 - z).arg * (α.im - β.im)) ≤ Real.exp (π / 2 * |α.im - β.im|) := by
    refine Real.exp_le_exp.mpr ?_
    calc (1 - z).arg * (α.im - β.im)
        ≤ |(1 - z).arg * (α.im - β.im)| := le_abs_self _
      _ = |(1 - z).arg| * |α.im - β.im| := abs_mul _ _
      _ ≤ (π / 2) * |α.im - β.im| := mul_le_mul_of_nonneg_right harg_bd (abs_nonneg _)
  gcongr

/-- **Theorem `\ref{Uab}`, `\eqref{L1est}` (`unitCircleMeasure` form)**: for
`\Re\alpha + \Re\beta > -1` and `z \in \mathbb{D}`,
`\int_{\mathbb{T}} |u_{\alpha,\beta}(z \bar\zeta)| dm(\zeta) \le
e^{\frac{\pi}{2}|\Im\alpha - \Im\beta|} \frac{\Gamma(\Re\alpha + \Re\beta + 1)}
{\Gamma^2(\frac{\Re\alpha + \Re\beta}{2} + 1)}`. -/
theorem integral_norm_alphaBetaKernel_le {α β : ℂ} (hre : -1 < α.re + β.re)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ ∂unitCircleMeasure ≤
      Real.exp (π / 2 * |α.im - β.im|) *
        Real.Gamma (α.re + β.re + 1) / Real.Gamma ((α.re + β.re) / 2 + 1) ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  set C : ℝ := Real.exp (π / 2 * |α.im - β.im|)
  set m : ℝ := α.re + β.re + 1
  set s : ℝ := (α.re + β.re + 2) / 2
  have hs : 1 / 2 < s := by dsimp only [s]; linarith
  have hm2s : m - 2 * s + 1 = 0 := by dsimp only [m, s]; ring
  have h2s1 : 2 * s - 1 = α.re + β.re + 1 := by dsimp only [s]; ring
  have hs_eq : s = (α.re + β.re) / 2 + 1 := by dsimp only [s]; ring
  have hpt : ∀ᵐ ζ ∂unitCircleMeasure,
      ‖alphaBetaKernel α β (z * star ζ)‖ ≤
        C * ((1 - ‖z‖ ^ 2) ^ m / ‖1 - z * star ζ‖ ^ (2 * s)) := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
    have hw : z * star ζ ∈ openUnitDisk := by
      rw [mem_openUnitDisk_iff, norm_mul, norm_star, hζ1, mul_one]
      exact hz1
    have hle := norm_alphaBetaKernel_le α β hw
    have hnormw : ‖z * star ζ‖ = ‖z‖ := by rw [norm_mul, norm_star, hζ1, mul_one]
    rw [hnormw] at hle
    simpa only [C, m, show 2 * s = α.re + β.re + 2 by dsimp only [s]; ring, mul_div_assoc]
      using hle
  have hint_lhs : Integrable (fun ζ ↦ ‖alphaBetaKernel α β (z * star ζ)‖) unitCircleMeasure := by
    rw [Complex.integrable_unitCircleMeasure_iff]
    have hcont : Continuous (fun θ : ℝ ↦ ‖alphaBetaKernel α β (z * star (unitCircleParam θ))‖) := by
      refine Continuous.norm (continuous_iff_continuousAt.mpr fun θ ↦ ?_)
      have hθ : z * star (unitCircleParam θ) ∈ openUnitDisk := by
        rw [mem_openUnitDisk_iff, norm_mul, norm_star, Complex.norm_unitCircleParam, mul_one]
        exact hz1
      have hlin : Continuous fun t : ℝ ↦ z * star (unitCircleParam t) :=
        continuous_const.mul (continuous_star.comp Complex.continuous_unitCircleParam)
      exact ContinuousAt.comp (g := alphaBetaKernel α β)
        (f := fun t : ℝ ↦ z * star (unitCircleParam t))
        ((contDiffOn_alphaBetaKernel α β).continuousOn.continuousAt
          (isOpen_openUnitDisk.mem_nhds hθ))
        hlin.continuousAt
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_rhs :
      Integrable (fun ζ ↦ C * ((1 - ‖z‖ ^ 2) ^ m / ‖1 - z * star ζ‖ ^ (2 * s)))
        unitCircleMeasure := by
    rw [Complex.integrable_unitCircleMeasure_iff]
    have hlin : Continuous fun θ : ℝ ↦ 1 - z * star (unitCircleParam θ) :=
      continuous_const.sub
        (continuous_const.mul (continuous_star.comp Complex.continuous_unitCircleParam))
    have hcont : Continuous
        (fun θ : ℝ ↦ C * ((1 - ‖z‖ ^ 2) ^ m / ‖1 - z * star (unitCircleParam θ)‖ ^ (2 * s))) := by
      refine Continuous.mul continuous_const (Continuous.div continuous_const ?_ fun θ ↦ ?_)
      · exact Continuous.rpow_const hlin.norm fun _ ↦ Or.inr (by linarith)
      · have hpos : 0 < ‖1 - z * star (unitCircleParam θ)‖ := by
          refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
          intro h1
          have : ‖z * star (unitCircleParam θ)‖ = 1 := by rw [← h1, norm_one]
          rw [norm_mul, norm_star, Complex.norm_unitCircleParam, mul_one] at this
          linarith
        exact (Real.rpow_pos_of_pos hpos _).ne'
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono := integral_mono_ae hint_lhs hint_rhs hpt
  rw [integral_const_mul] at hmono
  have hma := integral_unitCircleMeasure_inv_norm_one_sub_rpow (m := m) hs hz
  rw [hm2s, Real.rpow_zero, mul_one, h2s1] at hma
  calc ∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ ∂unitCircleMeasure
      ≤ C * ∫ ζ, (1 - ‖z‖ ^ 2) ^ m / ‖1 - z * star ζ‖ ^ (2 * s) ∂unitCircleMeasure := hmono
    _ ≤ C * (Real.Gamma (α.re + β.re + 1) / Real.Gamma s ^ 2) :=
        mul_le_mul_of_nonneg_left hma (Real.exp_pos _).le
    _ = Real.exp (π / 2 * |α.im - β.im|) *
          Real.Gamma (α.re + β.re + 1) / Real.Gamma ((α.re + β.re) / 2 + 1) ^ 2 := by
        rw [hs_eq, mul_div_assoc]

/-- **Theorem `\ref{Uab}`, `\eqref{L1est}` (radial interval integral form)**: for
`\Re\alpha + \Re\beta > -1` and `0 \le r < 1`,
`\frac{1}{2\pi}\int_{-\pi}^{\pi} |u_{\alpha,\beta}(r e^{i\theta})| d\theta \le
e^{\frac{\pi}{2}|\Im\alpha - \Im\beta|} \frac{\Gamma(\Re\alpha + \Re\beta + 1)}
{\Gamma^2(\frac{\Re\alpha + \Re\beta}{2} + 1)}`. -/
theorem intervalIntegral_norm_alphaBetaKernel_le {α β : ℂ} (hre : -1 < α.re + β.re)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (2 * π)⁻¹ * ∫ θ in (-π)..π, ‖alphaBetaKernel α β ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤
      Real.exp (π / 2 * |α.im - β.im|) *
        Real.Gamma (α.re + β.re + 1) / Real.Gamma ((α.re + β.re) / 2 + 1) ^ 2 := by
  have hz : (r : ℂ) ∈ openUnitDisk := by
    rw [mem_openUnitDisk_iff, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hle := integral_norm_alphaBetaKernel_le hre hz
  rw [Complex.integral_comp_star_unitCircleMeasure
      (fun ζ ↦ ‖alphaBetaKernel α β ((r : ℂ) * ζ)‖),
    Complex.integral_unitCircleMeasure_eq, smul_eq_mul] at hle
  have hper : Function.Periodic
      (fun θ : ℝ ↦ ‖alphaBetaKernel α β ((r : ℂ) * unitCircleParam θ)‖) (2 * π) := by
    intro θ
    simp only [unitCircleParam_def]
    rw [show I * ((θ + 2 * π : ℝ) : ℂ) = I * (θ : ℂ) + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hint_eq := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at hint_eq
  refine le_trans (le_of_eq ?_) hle
  congr 1
  rw [show (fun θ : ℝ ↦ ‖alphaBetaKernel α β ((r : ℂ) * Complex.exp ((θ : ℂ) * I))‖) =
      fun θ : ℝ ↦ ‖alphaBetaKernel α β ((r : ℂ) * unitCircleParam θ)‖ from by
        ext θ; rw [unitCircleParam_def, mul_comm I (θ : ℂ)],
    hint_eq]

/-- **Lemma `\ref{estuabp}`**: for `\Re\alpha + \Re\beta > -1`, `1 \le p < \infty`, and
`z \in \mathbb{D}`, `\int_{\mathbb{T}} |u_{\alpha,\beta}(z \bar\zeta)|^p dm(\zeta) \le
e^{\frac{p\pi}{2}|\Im\alpha - \Im\beta|} \frac{\Gamma(p(\Re\alpha + \Re\beta + 2) - 1)}
{\Gamma^2(\frac{p(\Re\alpha + \Re\beta + 2)}{2})} (1 - |z|^2)^{1 - p}`. -/
theorem lemma_estuabp {α β : ℂ} (hre : -1 < α.re + β.re) {p : ℝ} (hp : 1 ≤ p)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ ^ p ∂unitCircleMeasure ≤
      Real.exp (p * π / 2 * |α.im - β.im|) *
        Real.Gamma (p * (α.re + β.re + 2) - 1) /
          Real.Gamma (p * (α.re + β.re + 2) / 2) ^ 2 *
        (1 - ‖z‖ ^ 2) ^ (1 - p) := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hp_pos : 0 < p := by linarith
  set C : ℝ := Real.exp (π / 2 * |α.im - β.im|)
  set m : ℝ := p * (α.re + β.re + 1)
  set s : ℝ := p * (α.re + β.re + 2) / 2
  have hs : 1 / 2 < s := by
    dsimp only [s]
    have h1 : 1 < α.re + β.re + 2 := by linarith
    nlinarith
  have hm2s : m - 2 * s + 1 = 1 - p := by dsimp only [m, s]; ring
  have h2s1 : 2 * s - 1 = p * (α.re + β.re + 2) - 1 := by dsimp only [s]; ring
  have hCp : C ^ p = Real.exp (p * π / 2 * |α.im - β.im|) := by
    dsimp only [C]
    rw [← Real.exp_mul]
    congr 1
    ring
  have hpt : ∀ᵐ ζ ∂unitCircleMeasure,
      ‖alphaBetaKernel α β (z * star ζ)‖ ^ p ≤
        C ^ p * ((1 - ‖z‖ ^ 2) ^ m / ‖1 - z * star ζ‖ ^ (2 * s)) := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
    have hw : z * star ζ ∈ openUnitDisk := by
      rw [mem_openUnitDisk_iff, norm_mul, norm_star, hζ1, mul_one]
      exact hz1
    have hle := norm_alphaBetaKernel_le α β hw
    have hnormw : ‖z * star ζ‖ = ‖z‖ := by rw [norm_mul, norm_star, hζ1, mul_one]
    rw [hnormw] at hle
    have h1r := one_sub_norm_sq_pos_of_mem hz
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hle hp_pos.le
    refine hpow.trans_eq ?_
    have hden_nn : 0 ≤ ‖1 - z * star ζ‖ ^ (α.re + β.re + 2) :=
      Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.div_rpow (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h1r.le _)) hden_nn,
      Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg h1r.le _),
      ← Real.rpow_mul h1r.le, ← Real.rpow_mul (norm_nonneg _), mul_div_assoc]
    congr 2
    · congr 1; dsimp only [m]; ring
    · congr 1; dsimp only [s]; ring
  have hint_lhs :
      Integrable (fun ζ ↦ ‖alphaBetaKernel α β (z * star ζ)‖ ^ p) unitCircleMeasure := by
    rw [Complex.integrable_unitCircleMeasure_iff]
    have hcont : Continuous
        (fun θ : ℝ ↦ ‖alphaBetaKernel α β (z * star (unitCircleParam θ))‖ ^ p) := by
      refine Continuous.rpow_const ?_ fun _ ↦ Or.inr hp_pos.le
      refine Continuous.norm (continuous_iff_continuousAt.mpr fun θ ↦ ?_)
      have hθ : z * star (unitCircleParam θ) ∈ openUnitDisk := by
        rw [mem_openUnitDisk_iff, norm_mul, norm_star, Complex.norm_unitCircleParam, mul_one]
        exact hz1
      have hlin : Continuous fun t : ℝ ↦ z * star (unitCircleParam t) :=
        continuous_const.mul (continuous_star.comp Complex.continuous_unitCircleParam)
      exact ContinuousAt.comp (g := alphaBetaKernel α β)
        (f := fun t : ℝ ↦ z * star (unitCircleParam t))
        ((contDiffOn_alphaBetaKernel α β).continuousOn.continuousAt
          (isOpen_openUnitDisk.mem_nhds hθ))
        hlin.continuousAt
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_rhs :
      Integrable (fun ζ ↦ C ^ p * ((1 - ‖z‖ ^ 2) ^ m / ‖1 - z * star ζ‖ ^ (2 * s)))
        unitCircleMeasure := by
    rw [Complex.integrable_unitCircleMeasure_iff]
    have hlin : Continuous fun θ : ℝ ↦ 1 - z * star (unitCircleParam θ) :=
      continuous_const.sub
        (continuous_const.mul (continuous_star.comp Complex.continuous_unitCircleParam))
    have hcont : Continuous
        (fun θ : ℝ ↦ C ^ p * ((1 - ‖z‖ ^ 2) ^ m /
          ‖1 - z * star (unitCircleParam θ)‖ ^ (2 * s))) := by
      refine Continuous.mul continuous_const (Continuous.div continuous_const ?_ fun θ ↦ ?_)
      · exact Continuous.rpow_const hlin.norm fun _ ↦ Or.inr (by linarith)
      · have hpos : 0 < ‖1 - z * star (unitCircleParam θ)‖ := by
          refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
          intro h1
          have : ‖z * star (unitCircleParam θ)‖ = 1 := by rw [← h1, norm_one]
          rw [norm_mul, norm_star, Complex.norm_unitCircleParam, mul_one] at this
          linarith
        exact (Real.rpow_pos_of_pos hpos _).ne'
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono := integral_mono_ae hint_lhs hint_rhs hpt
  rw [integral_const_mul] at hmono
  have hma := integral_unitCircleMeasure_inv_norm_one_sub_rpow (m := m) hs hz
  rw [hm2s, h2s1] at hma
  calc ∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ ^ p ∂unitCircleMeasure
      ≤ C ^ p * ∫ ζ, (1 - ‖z‖ ^ 2) ^ m / ‖1 - z * star ζ‖ ^ (2 * s) ∂unitCircleMeasure := hmono
    _ ≤ C ^ p * (Real.Gamma (p * (α.re + β.re + 2) - 1) / Real.Gamma s ^ 2 *
          (1 - ‖z‖ ^ 2) ^ (1 - p)) :=
        mul_le_mul_of_nonneg_left hma (Real.rpow_nonneg (Real.exp_pos _).le _)
    _ = Real.exp (p * π / 2 * |α.im - β.im|) *
          Real.Gamma (p * (α.re + β.re + 2) - 1) /
            Real.Gamma (p * (α.re + β.re + 2) / 2) ^ 2 *
          (1 - ‖z‖ ^ 2) ^ (1 - p) := by
        rw [hCp]; dsimp only [s]; ring

end KernelNormEstimates

/-! ### Algebraic Kernel Derivative Identity `\eqref{identity}` -/

section KernelDerivativeIdentities

/-- **Identity `\eqref{identity}`**: for `\zeta \in \mathbb{T}` and `z \in \mathbb{D}`,
`-\frac{(\alpha+\beta+1)\bar z}{1-|z|^2} + \frac{\alpha+1}{1-z\bar\zeta}\bar\zeta =
\frac{(\alpha+1)\bar\zeta(1-\bar z\zeta) - \beta\bar z(1-\bar\zeta z)}{(1-|z|^2)(1-z\bar\zeta)}`. -/
theorem kernel_deriv_identity (α β : ℂ) {z ζ : ℂ} (hz : z ∈ openUnitDisk)
    (hζ : ζ ∈ unitCircleSet) :
    -((α + β + 1) * star z) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) +
        (α + 1) / (1 - z * star ζ) * star ζ =
      ((α + 1) * star ζ * (1 - star z * ζ) - β * star z * (1 - star ζ * z)) /
        (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - z * star ζ)) := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
  have h1r : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (one_sub_norm_sq_pos_of_mem hz).ne'
  have h1zζ : 1 - z * star ζ ≠ 0 := by
    have hw : ‖z * star ζ‖ < 1 := by simpa [norm_mul, norm_star, hζ1] using hz1
    exact slitPlane_ne_zero (one_sub_mem_slitPlane (mem_openUnitDisk_iff.mpr hw))
  have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    change z * starRingEnd ℂ z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hζζ : ζ * star ζ = (1 : ℂ) := by
    rw [star_eq_inv_of_mem_unitCircleSet hζ, mul_inv_cancel₀]
    intro h0
    rw [h0, norm_zero] at hζ1
    exact zero_ne_one hζ1
  field_simp [h1r, h1zζ]
  have h1r_eq : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * star z := by
    rw [hzz]; push_cast; rfl
  rw [h1r_eq]
  calc -((α + β + 1) * star z * (1 - z * star ζ)) + (1 - z * star z) * (α + 1) * star ζ
      = ((α + 1) * star ζ - (α + 1) * star z * (ζ * star ζ) - β * star z +
          β * star z * star ζ * z) := by
        rw [hζζ]; ring
    _ = (α + 1) * star ζ * (1 - star z * ζ) - β * star z * (1 - z * star ζ) := by ring

/-- Conjugate twin of `\eqref{identity}` for `\partial_{\bar z} P_{\alpha,\beta}`:
`-\frac{(\alpha+\beta+1)z}{1-|z|^2} + \frac{\beta+1}{1-\bar z\zeta}\zeta =
\frac{(\beta+1)\zeta(1-z\bar\zeta) - \alpha z(1-\zeta\bar z)}{(1-|z|^2)(1-\bar z\zeta)}`. -/
theorem kernel_deriv_conj_identity (α β : ℂ) {z ζ : ℂ} (hz : z ∈ openUnitDisk)
    (hζ : ζ ∈ unitCircleSet) :
    -((α + β + 1) * z) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) +
        (β + 1) / (1 - star z * ζ) * ζ =
      ((β + 1) * ζ * (1 - z * star ζ) - α * z * (1 - ζ * star z)) /
        (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - star z * ζ)) := by
  have h := kernel_deriv_identity β α (z := star z) (ζ := star ζ)
    (by simpa [mem_openUnitDisk_iff] using hz) (by simpa [mem_unitCircleSet_iff] using hζ)
  simpa only [norm_star, star_star, add_comm β α] using h

/-- Pointwise bound on the `\partial_z` kernel multiplier via `\eqref{identity}`. -/
theorem norm_kernel_deriv_factor_le (α β : ℂ) {z ζ : ℂ} (hz : z ∈ openUnitDisk)
    (hζ : ζ ∈ unitCircleSet) :
    ‖-((α + β + 1) * star z) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) +
        (α + 1) / (1 - z * star ζ) * star ζ‖ ≤
      (‖α + 1‖ + ‖β * star z‖) / (1 - ‖z‖ ^ 2) := by
  have hz1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have hζ1 : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
  have h1r : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_of_mem hz
  have h1zζ : ‖1 - z * star ζ‖ ≠ 0 := by
    have hw : ‖z * star ζ‖ < 1 := by simpa [norm_mul, norm_star, hζ1] using hz1
    have hmem : z * star ζ ∈ openUnitDisk := mem_openUnitDisk_iff.mpr hw
    exact norm_ne_zero_iff.mpr (slitPlane_ne_zero (one_sub_mem_slitPlane hmem))
  have hconj_eq : ‖1 - star z * ζ‖ = ‖1 - z * star ζ‖ := by
    have : 1 - star z * ζ = star (1 - z * star ζ) := by simp [mul_comm]
    rw [this, norm_star]
  rw [kernel_deriv_identity α β hz hζ, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg h1r.le]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans_eq ?_
  rw [norm_mul, norm_mul, norm_star, hζ1, mul_one, norm_mul, hconj_eq,
    show 1 - star ζ * z = 1 - z * star ζ by ring]
  have hnum : ‖α + 1‖ * ‖1 - z * star ζ‖ + ‖β * star z‖ * ‖1 - z * star ζ‖ =
      (‖α + 1‖ + ‖β * star z‖) * ‖1 - z * star ζ‖ := by ring
  rw [hnum]
  field_simp [h1r.ne', h1zζ]

/-- Pointwise bound on the `\partial_{\bar z}` kernel multiplier via the conjugate twin of
`\eqref{identity}`. -/
theorem norm_kernel_deriv_conj_factor_le (α β : ℂ) {z ζ : ℂ} (hz : z ∈ openUnitDisk)
    (hζ : ζ ∈ unitCircleSet) :
    ‖-((α + β + 1) * z) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) +
        (β + 1) / (1 - star z * ζ) * ζ‖ ≤
      (‖β + 1‖ + ‖α * z‖) / (1 - ‖z‖ ^ 2) := by
  have h := norm_kernel_deriv_factor_le β α (z := star z) (ζ := star ζ)
    (by simpa [mem_openUnitDisk_iff] using hz) (by simpa [mem_unitCircleSet_iff] using hζ)
  simpa only [norm_star, star_star, add_comm β α] using h

end KernelDerivativeIdentities

end Papers.arxiv_2312_06894
