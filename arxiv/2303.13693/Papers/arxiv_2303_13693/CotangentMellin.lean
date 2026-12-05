module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Cotangent and Beta Mellin Integrals (Section 2.2)

This module establishes the Mellin-type cotangent and Beta principal-value integrals used in
Section 2.2 of Martin Costabel's *Convergence of a simple discretization of the
finite Hilbert transformation* (`arXiv:2303.13693v2`):

1. `sin_pi_mul_ne_zero_of_re_Ioo` and `norm_complex_exp_sub_one_le`: auxiliary bounds in the strip
   $0 < \mathrm{Re}\,\alpha < 1$.
2. `integral_exp_sub_div_one_sub_exp`:
   $\int_0^\infty \frac{e^{-\alpha u} - e^{-(1 - \alpha) u}}{1 - e^{-u}}\,du =
   \pi \cot(\pi\alpha)$.
3. `pv_rpow_div_sub_one`:
   $\mathrm{p.v.}\int_0^\infty \frac{w^{-\alpha}}{w - 1}\,dw = \pi \cot(\pi\alpha)$.
4. `integral_Ioi_rpow_div_one_add`:
   $\int_0^\infty \frac{t^{\alpha - 1}}{1 + t}\,dt = \frac{\pi}{\sin(\pi\alpha)}$.

## Main declarations

- `Papers.arxiv_2303_13693.sin_pi_mul_ne_zero_of_re_Ioo`,
  `Papers.arxiv_2303_13693.norm_complex_exp_sub_one_le`,
  `Papers.arxiv_2303_13693.integral_exp_sub_div_one_sub_exp`,
  `Papers.arxiv_2303_13693.pv_rpow_div_sub_one`,
  `Papers.arxiv_2303_13693.integral_Ioi_rpow_div_one_add`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.2: Mellin/cotangent evaluation supporting
  $L^p$ eigenfunctions.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Interval
open Complex MeasureTheory Set Filter Topology

namespace Papers.arxiv_2303_13693

private def cotMellinIntegrand (α : ℂ) (u : ℝ) : ℂ :=
  (Complex.exp (-α * u) - Complex.exp (-(1 - α) * u)) / (1 - Complex.exp (-u))

private lemma mem_integerComplement_of_re_Ioo {α : ℂ} (h0 : 0 < α.re) (h1 : α.re < 1) :
    α ∈ Complex.integerComplement := by
  rintro ⟨k, hk⟩
  have hre : α.re = (k : ℝ) := by
    simpa using (congrArg Complex.re hk).symm
  rw [hre] at h0 h1
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- Nonvanishing of $\sin(\pi\alpha)$ for $0 < \mathrm{Re}\,\alpha < 1$. -/
theorem sin_pi_mul_ne_zero_of_re_Ioo {α : ℂ} (h0 : 0 < α.re) (h1 : α.re < 1) :
    Complex.sin (Real.pi * α) ≠ 0 := by
  intro hsin
  rw [Complex.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hre := congrArg Complex.re hk
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.intCast_re] at hre
  have hα : α.re = (k : ℝ) := by
    have hmul : (Real.pi : ℝ) * α.re = (Real.pi : ℝ) * (k : ℝ) := by linarith
    exact mul_left_cancel₀ hpi hmul
  rw [hα] at h0 h1
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- Exponential difference bound $\|e^z - 1\| \le \|z\| e^{\|z\|}$ for $z \in \mathbb{C}$. -/
theorem norm_complex_exp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t := by
    intro t _
    have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    simpa [mul_comm] using hmul.cexp
  have hint : IntervalIntegrable (fun s : ℝ ↦ z * Complex.exp ((s : ℂ) * z)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1, ‖z * Complex.exp ((t : ℂ) * z)‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
    calc ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
      _ = |t| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = t * ‖z‖ := by rw [abs_of_pos ht.1]
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖z‖ * Real.exp ‖z‖) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      exact hbound t ht
  simpa using hle

private lemma one_sub_exp_neg_ge_half_of_mem_Ioc {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have hadd : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hexp_inv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) hadd
  have hdiv : u / 2 ≤ 1 - (1 + u)⁻¹ := by
    have h1 : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      have hpos : (1 + u : ℝ) ≠ 0 := by linarith
      field_simp [hpos]
      ring
    rw [h1]
    exact div_le_div_of_nonneg_left hu0.le (by linarith) (by linarith)
  linarith

private lemma aestronglyMeasurable_cotMellinIntegrand (α : ℂ) :
    AEStronglyMeasurable (cotMellinIntegrand α) (volume.restrict (Ioi (0 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioi
  have hu_pos : 0 < u := hu
  have hden : 1 - Complex.exp (-(u : ℂ)) ≠ 0 := by
    intro h0
    have h1 : Complex.exp (-(u : ℂ)) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm h1
    rw [Complex.norm_exp, norm_one] at hnorm
    have hre : (-(u : ℂ)).re = -u := by simp
    rw [hre] at hnorm
    have hlt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)
    linarith
  have hc_num : ContinuousAt (fun t : ℝ ↦
      Complex.exp (-α * (t : ℂ)) - Complex.exp (-(1 - α) * (t : ℂ))) u :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousAt
  have hc_den : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) - Complex.exp (-(t : ℂ))) u :=
    (continuous_const.sub (Complex.continuous_exp.comp
      Complex.continuous_ofReal.neg)).continuousAt
  exact (hc_num.div hc_den hden).continuousWithinAt

private lemma integrableOn_cotMellinIntegrand {α : ℂ} (h0 : 0 < α.re) (h1 : α.re < 1) :
    IntegrableOn (cotMellinIntegrand α) (Ioi (0 : ℝ)) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ)), integrableOn_union]
  have hmeas := aestronglyMeasurable_cotMellinIntegrand α
  constructor
  · set C₁ : ℝ := 2 * ‖2 * α - 1‖ * Real.exp ‖2 * α - 1‖
    have hint_const : IntegrableOn (fun _ : ℝ ↦ C₁) (Ioc (0 : ℝ) 1) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hint_const.mono' (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hnum_id : Complex.exp (-α * u) - Complex.exp (-(1 - α) * u) =
        Complex.exp (-α * u) * (1 - Complex.exp ((2 * α - 1) * u)) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; ring
    have hnum_bd : ‖Complex.exp (-α * u) - Complex.exp (-(1 - α) * u)‖ ≤
        (‖2 * α - 1‖ * Real.exp ‖2 * α - 1‖) * u := by
      rw [hnum_id, norm_mul, norm_sub_rev]
      have hexp1 : ‖Complex.exp (-α * u)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hre : (-α * (u : ℂ)).re = -α.re * u := by simp
        rw [hre, Real.exp_le_one_iff]
        nlinarith
      have hsub := norm_complex_exp_sub_one_le ((2 * α - 1) * u)
      have hnorm_z : ‖(2 * α - 1) * (u : ℂ)‖ = ‖2 * α - 1‖ * u := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le]
      rw [hnorm_z] at hsub
      have hexp2 : Real.exp (‖2 * α - 1‖ * u) ≤ Real.exp ‖2 * α - 1‖ :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_right (norm_nonneg _) hu1)
      calc ‖Complex.exp (-α * u)‖ * ‖Complex.exp ((2 * α - 1) * u) - 1‖
          ≤ 1 * (‖2 * α - 1‖ * u * Real.exp ‖2 * α - 1‖) := by
            refine mul_le_mul hexp1 (hsub.trans ?_) (norm_nonneg _) zero_le_one
            exact mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ = (‖2 * α - 1‖ * Real.exp ‖2 * α - 1‖) * u := by ring
    have hden_eq : ‖1 - Complex.exp (-(u : ℂ))‖ = 1 - Real.exp (-u) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg]
      linarith [Real.exp_le_one_iff.mpr (show -u ≤ 0 by linarith)]
    have hden_low := one_sub_exp_neg_ge_half_of_mem_Ioc hu0 hu1
    unfold cotMellinIntegrand
    rw [norm_div, hden_eq, div_le_iff₀ (by linarith)]
    calc ‖Complex.exp (-α * u) - Complex.exp (-(1 - α) * u)‖
        ≤ (‖2 * α - 1‖ * Real.exp ‖2 * α - 1‖) * u := hnum_bd
      _ = C₁ * (u / 2) := by simp only [C₁]; ring
      _ ≤ C₁ * (1 - Real.exp (-u)) := mul_le_mul_of_nonneg_left hden_low (by positivity)
  · set c₀ : ℝ := (1 - Real.exp (-1))⁻¹
    have hc₀_pos : 0 < c₀ := by
      have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact inv_pos.mpr (by linarith)
    have hint1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-α.re * u)) (Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos h0) 0).mono_set (Ioi_subset_Ioi zero_le_one)
    have hint2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(1 - α.re) * u)) (Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos (sub_pos.mpr h1)) 0).mono_set
        (Ioi_subset_Ioi zero_le_one)
    have hint_dom := (hint1.add hint2).const_mul c₀
    refine hint_dom.mono'
      (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 < u := hu
    have hexp_le : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hden_pos : 0 < 1 - Real.exp (-1) := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    have hden_eq : ‖1 - Complex.exp (-(u : ℂ))‖ = 1 - Real.exp (-u) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hnum_bd : ‖Complex.exp (-α * u) - Complex.exp (-(1 - α) * u)‖ ≤
        Real.exp (-α.re * u) + Real.exp (-(1 - α.re) * u) := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-α * (u : ℂ)).re = -α.re * u := by simp
      have hre2 : (-(1 - α) * (u : ℂ)).re = -(1 - α.re) * u := by simp
      rw [hre1, hre2]
    unfold cotMellinIntegrand
    rw [norm_div, hden_eq, div_eq_mul_inv, mul_comm _ (1 - Real.exp (-u))⁻¹]
    refine mul_le_mul (inv_anti₀ hden_pos (by linarith)) hnum_bd (norm_nonneg _) hc₀_pos.le

/-- Mellin-cotangent exponential integral: for $0 < \mathrm{Re}\,\alpha < 1$,
$$\int_0^\infty \frac{e^{-\alpha u} - e^{-(1 - \alpha) u}}{1 - e^{-u}}\,du =
\pi \cot(\pi\alpha).$$ -/
theorem integral_exp_sub_div_one_sub_exp {α : ℂ} (h0 : 0 < α.re) (h1 : α.re < 1) :
    ∫ u in Ioi (0 : ℝ),
      (Complex.exp (-α * u) - Complex.exp (-(1 - α) * u)) / (1 - Complex.exp (-u)) =
      Real.pi * Complex.cot (Real.pi * α) := by
  let F : ℕ → ℝ → ℂ := fun N u ↦
    ∑ n ∈ Finset.range (N + 1),
      (Complex.exp (-((n : ℂ) + α) * u) - Complex.exp (-((n : ℂ) + 1 - α) * u))
  have hF_eq : ∀ (N : ℕ) {u : ℝ}, 0 < u →
      F N u = cotMellinIntegrand α u * (1 - Complex.exp (-(u : ℂ)) ^ (N + 1)) := by
    intro N u hu
    have hq_ne : Complex.exp (-(u : ℂ)) ≠ 1 := by
      intro h0'
      have hnorm := congrArg norm h0'
      rw [Complex.norm_exp, norm_one] at hnorm
      have hre : (-(u : ℂ)).re = -u := by simp
      rw [hre] at hnorm
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)]
    have hfac : ∀ n : ℕ,
        Complex.exp (-((n : ℂ) + α) * u) - Complex.exp (-((n : ℂ) + 1 - α) * u) =
        (Complex.exp (-α * u) - Complex.exp (-(1 - α) * u)) * (Complex.exp (-(u : ℂ))) ^ n := by
      intro n
      rw [← Complex.exp_nat_mul, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1 <;> congr 1 <;> ring
    dsimp [F]
    simp_rw [hfac, ← Finset.mul_sum, geom_sum_eq hq_ne, cotMellinIntegrand]
    have hden_ne : 1 - Complex.exp (-(u : ℂ)) ≠ 0 := sub_ne_zero.mpr hq_ne.symm
    have hden_ne' : Complex.exp (-(u : ℂ)) - 1 ≠ 0 := sub_ne_zero.mpr hq_ne
    field_simp [hden_ne, hden_ne']
    ring
  have hF_meas : ∀ N : ℕ,
      AEStronglyMeasurable (F N) (volume.restrict (Ioi (0 : ℝ))) := fun N ↦
    (by unfold F; fun_prop : Continuous (F N)).aestronglyMeasurable
  have hdom_int : IntegrableOn (fun u : ℝ ↦ 2 * ‖cotMellinIntegrand α u‖) (Ioi (0 : ℝ)) volume :=
    (integrableOn_cotMellinIntegrand h0 h1).norm.const_mul 2
  have hF_bound : ∀ N : ℕ, ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖F N u‖ ≤ 2 * ‖cotMellinIntegrand α u‖ := by
    intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [hF_eq N hu, norm_mul]
    have hq_le : ‖Complex.exp (-(u : ℂ)) ^ (N + 1)‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_exp]
      have hre : (-(u : ℂ)).re = -u := by simp
      rw [hre]
      exact pow_le_one₀ (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by linarith [show 0 < u from hu]))
    have hfac_le : ‖1 - Complex.exp (-(u : ℂ)) ^ (N + 1)‖ ≤ 2 := by
      calc ‖1 - Complex.exp (-(u : ℂ)) ^ (N + 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(u : ℂ)) ^ (N + 1)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    calc ‖cotMellinIntegrand α u‖ * ‖1 - Complex.exp (-(u : ℂ)) ^ (N + 1)‖
        ≤ ‖cotMellinIntegrand α u‖ * 2 := mul_le_mul_of_nonneg_left hfac_le (norm_nonneg _)
      _ = 2 * ‖cotMellinIntegrand α u‖ := mul_comm _ _
  have hF_lim : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun N ↦ F N u) atTop (𝓝 (cotMellinIntegrand α u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hpow_lim : Tendsto (fun N : ℕ ↦ Complex.exp (-(u : ℂ)) ^ (N + 1)) atTop (𝓝 0) := by
      have hlt1 : ‖Complex.exp (-(u : ℂ))‖ < 1 := by
        rw [Complex.norm_exp]
        have hre : (-(u : ℂ)).re = -u := by simp
        rw [hre]
        exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
      exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt1).comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun N : ℕ ↦
        cotMellinIntegrand α u * (1 - Complex.exp (-(u : ℂ)) ^ (N + 1)))
        atTop (𝓝 (cotMellinIntegrand α u * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow_lim)
    rw [sub_zero, mul_one] at hlim
    refine hlim.congr fun N ↦ (hF_eq N hu).symm
  have h_dct := tendsto_integral_of_dominated_convergence
    (fun u ↦ 2 * ‖cotMellinIntegrand α u‖) hF_meas hdom_int hF_bound hF_lim
  let term : ℕ → ℝ → ℂ := fun n u ↦
    Complex.exp (-((n : ℂ) + α) * u) - Complex.exp (-((n : ℂ) + 1 - α) * u)
  have hint_term : ∀ n : ℕ, IntegrableOn (term n) (Ioi 0) volume := fun n ↦
    (integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0).sub
      (integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0)
  have hint_sum : ∀ M : ℕ, IntegrableOn
      (fun u : ℝ ↦ ∑ n ∈ Finset.range M, term n u) (Ioi 0) volume := by
    intro M
    induction M with
    | zero => exact integrableOn_zero
    | succ m ihm =>
      simp only [Finset.sum_range_succ]
      exact ihm.add (hint_term m)
  have hterm_val : ∀ n : ℕ, (∫ u in Ioi (0 : ℝ), term n u) =
      1 / ((n : ℂ) + α) - 1 / ((n : ℂ) + 1 - α) := by
    intro n
    dsimp [term]
    have hint1 : IntegrableOn (fun u : ℝ ↦ Complex.exp (-((n : ℂ) + α) * u)) (Ioi 0) volume :=
      integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
    have hint2 : IntegrableOn (fun u : ℝ ↦ Complex.exp (-((n : ℂ) + 1 - α) * u))
        (Ioi 0) volume :=
      integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
    rw [integral_sub hint1 hint2,
      integral_exp_mul_complex_Ioi (by simp; linarith) 0,
      integral_exp_mul_complex_Ioi (by simp; linarith) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [neg_div, div_neg, neg_neg, neg_div, div_neg, neg_neg, one_div, one_div]
  have h_eval_gen : ∀ M : ℕ, (∫ u in Ioi (0 : ℝ), ∑ n ∈ Finset.range M, term n u) =
      ∑ n ∈ Finset.range M, (1 / ((n : ℂ) + α) - 1 / ((n : ℂ) + 1 - α)) := by
    intro M
    induction M with
    | zero => simp
    | succ m ihm =>
      simp only [Finset.sum_range_succ]
      rw [integral_add (hint_sum m) (hint_term m), ihm, hterm_val m]
  have h_eval : ∀ N : ℕ, (∫ u in Ioi (0 : ℝ), F N u) =
      ∑ n ∈ Finset.range (N + 1), (1 / ((n : ℂ) + α) - 1 / ((n : ℂ) + 1 - α)) :=
    fun N ↦ h_eval_gen (N + 1)
  have hsum_id : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1), (1 / ((n : ℂ) + α) - 1 / ((n : ℂ) + 1 - α))) =
      1 / α + (∑ j ∈ Finset.range N, (1 / (α - ((j : ℂ) + 1)) + 1 / (α + ((j : ℂ) + 1)))) -
        1 / ((N : ℂ) + 1 - α) := by
    intro N
    induction N with
    | zero =>
      simp [sub_eq_add_neg]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      push_cast
      have h1 : 1 / ((k : ℂ) + 1 + α) = 1 / (α + ((k : ℂ) + 1)) := by ring_nf
      have h3 : 1 / ((k : ℂ) + 1 - α) = -(1 / (α - ((k : ℂ) + 1))) := by
        have hne : α - ((k : ℂ) + 1) ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith
        have hne' : (k : ℂ) + 1 - α ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith
        field_simp [hne, hne']; ring
      rw [h1, h3]
      ring
  have hcomp_lim : Tendsto (fun N : ℕ ↦ ∫ u in Ioi (0 : ℝ), F N u)
      atTop (𝓝 (Real.pi * Complex.cot (Real.pi * α))) := by
    simp_rw [h_eval, hsum_id]
    have hcot := tendsto_logDeriv_euler_cot_sub (mem_integerComplement_of_re_Ioo h0 h1)
    have htail : Tendsto (fun N : ℕ ↦ 1 / ((N : ℂ) + 1 - α)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ᶠ N : ℕ in atTop,
          ‖1 / ((N : ℂ) + 1 - α)‖ ≤ ((N : ℝ) + 1 - α.re)⁻¹ := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        have hre_pos : 0 < (N : ℝ) + 1 - α.re := by linarith
        rw [one_div, norm_inv]
        refine inv_anti₀ hre_pos ?_
        have hre : ((N : ℂ) + 1 - α).re = (N : ℝ) + 1 - α.re := by simp
        calc (N : ℝ) + 1 - α.re = |((N : ℂ) + 1 - α).re| := by rw [hre, abs_of_pos hre_pos]
          _ ≤ ‖(N : ℂ) + 1 - α‖ := Complex.abs_re_le_norm _
      have hlim_r : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1 - α.re)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((Filter.tendsto_atTop_add_const_right atTop (1 - α.re)
          tendsto_natCast_atTop_atTop).congr (fun N ↦ by ring))
      exact squeeze_zero_norm' (by
        filter_upwards [hbd] with N hN; simpa [Real.norm_of_nonneg (norm_nonneg _)] using hN)
        hlim_r
    have hcomb := ((tendsto_const_nhds (x := 1 / α)).add hcot).sub htail
    have hval : 1 / α + (Real.pi * Complex.cot (Real.pi * α) - 1 / α) - 0 =
        Real.pi * Complex.cot (Real.pi * α) := by ring
    rw [hval] at hcomb
    simpa [cotTerm] using hcomb
  exact tendsto_nhds_unique h_dct hcomp_lim

/-- Symmetric-cutoff principal value integral
$\mathrm{p.v.}\int_0^\infty \frac{w^{-\alpha}}{w - 1}\,dw = \pi \cot(\pi\alpha)$
for $0 < \mathrm{Re}\,\alpha < 1$. -/
theorem pv_rpow_div_sub_one {α : ℂ} (h0 : 0 < α.re) (h1 : α.re < 1) :
    Tendsto (fun ε : ℝ ↦
      (∫ w in (0 : ℝ)..(1 - ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1)) +
        (∫ w in Ioi (1 + ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.pi * Complex.cot (Real.pi * α))) := by
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      (∫ w in (0 : ℝ)..(1 - ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1)) +
        (∫ w in Ioi (1 + ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1)) =
      (∫ u in Ioi (-Real.log (1 - ε)), cotMellinIntegrand α u) +
        ∫ u in Ioc (Real.log (1 + ε)) (-Real.log (1 - ε)),
          Complex.exp (-α * u) / (1 - Complex.exp (-u)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε12 : ε < 1 / 2 := hε.2
    have h1ε_pos : 0 < 1 - ε := by linarith
    have h1ε_lt : 1 - ε < 1 := by linarith
    have hpε_gt : 1 < 1 + ε := by linarith
    set δ₁ : ℝ := -Real.log (1 - ε)
    set δ₂ : ℝ := Real.log (1 + ε)
    have hδ₁_pos : 0 < δ₁ := neg_pos.mpr (Real.log_neg h1ε_pos h1ε_lt)
    have hδ₂_pos : 0 < δ₂ := Real.log_pos hpε_gt
    have hδ₂_lt_δ₁ : δ₂ < δ₁ := by
      have hprod : (1 - ε) * (1 + ε) < 1 := by nlinarith
      have hlog : Real.log ((1 - ε) * (1 + ε)) < 0 :=
        Real.log_neg (mul_pos h1ε_pos (by linarith)) hprod
      rw [Real.log_mul h1ε_pos.ne' (by linarith)] at hlog
      dsimp [δ₁, δ₂]; linarith
    have hL : (∫ w in (0 : ℝ)..(1 - ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1)) =
        ∫ u in Ioi δ₁, -Complex.exp (-(1 - α) * u) / (1 - Complex.exp (-u)) := by
      rw [intervalIntegral.integral_of_le h1ε_pos.le, integral_Ioc_eq_integral_Ioo]
      have himg : Real.exp '' Iio (-δ₁) = Ioo 0 (1 - ε) := by
        ext w
        simp only [mem_image, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨Real.exp_pos x, ?_⟩
          calc Real.exp x < Real.exp (-δ₁) := Real.exp_lt_exp.mpr hx
            _ = 1 - ε := by simp only [δ₁, neg_neg, Real.exp_log h1ε_pos]
        · rintro ⟨hw0, hw1⟩
          refine ⟨Real.log w, ?_, Real.exp_log hw0⟩
          have : Real.log w < Real.log (1 - ε) := Real.log_lt_log hw0 hw1
          dsimp [δ₁]; linarith
      rw [← himg, MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
        measurableSet_Iio (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
        (Real.exp_monotone.monotoneOn _)]
      have hcongr_neg : (∫ x in Iio (-δ₁), Real.exp x •
            (((Real.exp x : ℝ) : ℂ) ^ (-α) / ((Real.exp x : ℂ) - 1))) =
          ∫ x in Iio (-δ₁),
            -Complex.exp (-(1 - α) * (-x)) / (1 - Complex.exp (-(-x))) := by
        refine setIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_
        have hexp_pos : 0 < Real.exp x := Real.exp_pos x
        have hlt1 : Real.exp x < 1 := by
          have : x < 0 := lt_trans hx (by linarith)
          exact Real.exp_lt_one_iff.mpr this
        have hcpow : ((Real.exp x : ℝ) : ℂ) ^ (-α) = Complex.exp (-α * x) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
            ← Complex.ofReal_log hexp_pos.le, Real.log_exp, mul_comm]
        rw [Complex.real_smul, hcpow, Complex.ofReal_exp, neg_neg]
        have hden1 : Complex.exp (x : ℂ) - 1 ≠ 0 := by
          rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.mpr (by linarith)
        have hden2 : 1 - Complex.exp (x : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.mpr (by linarith)
        have hexp_mul : Complex.exp (x : ℂ) * Complex.exp (-α * x) =
            Complex.exp (-(1 - α) * (-x)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [mul_div_assoc', hexp_mul]
        field_simp [hden1, hden2]
        ring
      rw [hcongr_neg]
      have hc := integral_comp_neg_Iic (-δ₁)
        (fun u : ℝ ↦ -Complex.exp (-(1 - α) * u) / (1 - Complex.exp (-u)))
      simp only [neg_neg] at hc
      rw [← hc, integral_Iic_eq_integral_Iio]
      refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
      push_cast
      rfl
    have hR : (∫ w in Ioi (1 + ε), (w : ℂ) ^ (-α) / ((w : ℂ) - 1)) =
        ∫ u in Ioi δ₂, Complex.exp (-α * u) / (1 - Complex.exp (-u)) := by
      have himg : Real.exp '' Ioi δ₂ = Ioi (1 + ε) := by
        ext w
        simp only [mem_image, mem_Ioi]
        constructor
        · rintro ⟨u, hu, rfl⟩
          calc 1 + ε = Real.exp δ₂ := (Real.exp_log (by linarith)).symm
            _ < Real.exp u := Real.exp_lt_exp.mpr hu
        · intro hw
          refine ⟨Real.log w, ?_, Real.exp_log (by linarith)⟩
          exact Real.log_lt_log (by linarith) hw
      rw [← himg, MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
        measurableSet_Ioi (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
        (Real.exp_monotone.monotoneOn _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := lt_trans hδ₂_pos hu
      have hexp_pos : 0 < Real.exp u := Real.exp_pos u
      have hgt1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu_pos
      have hcpow : ((Real.exp u : ℝ) : ℂ) ^ (-α) = Complex.exp (-α * u) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
          ← Complex.ofReal_log hexp_pos.le, Real.log_exp, mul_comm]
      rw [Complex.real_smul, hcpow, Complex.ofReal_exp]
      have hden2 : 1 - Complex.exp (-(u : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr
          (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)])
      have hprod : (Complex.exp (u : ℂ) - 1) =
          Complex.exp (u : ℂ) * (1 - Complex.exp (-(u : ℂ))) := by
        rw [mul_sub, mul_one, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [hprod]
      field_simp [Complex.exp_ne_zero (u : ℂ), hden2]
    have hint_g1_full : IntegrableOn (fun u : ℝ ↦ Complex.exp (-α * u) / (1 - Complex.exp (-u)))
        (Ioi δ₂) volume := by
      have hdom : IntegrableOn (fun u : ℝ ↦
          ((1 - Real.exp (-δ₂))⁻¹) * Real.exp (-α.re * u)) (Ioi δ₂) volume :=
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos h0) 0).mono_set
          (Ioi_subset_Ioi hδ₂_pos.le) |>.const_mul _
      have hmeas : AEStronglyMeasurable
          (fun u : ℝ ↦ Complex.exp (-α * u) / (1 - Complex.exp (-u)))
          (volume.restrict (Ioi δ₂)) := by
        refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioi
        have hup : 0 < u := lt_trans hδ₂_pos hu
        have hden : 1 - Complex.exp (-(u : ℂ)) ≠ 0 := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_exp,
            ← Complex.ofReal_one, ← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.mpr
            (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hup)])
        have hc_num : ContinuousAt (fun t : ℝ ↦ Complex.exp (-α * (t : ℂ))) u :=
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).continuousAt
        have hc_den : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) - Complex.exp (-(t : ℂ))) u :=
          (continuous_const.sub
            (Complex.continuous_exp.comp Complex.continuous_ofReal.neg)).continuousAt
        exact (hc_num.div hc_den hden).continuousWithinAt
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hup : 0 < u := lt_trans hδ₂_pos hu
      have hden_pos : 0 < 1 - Real.exp (-δ₂) :=
        by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ₂_pos)]
      have hden_eq : ‖1 - Complex.exp (-(u : ℂ))‖ = 1 - Real.exp (-u) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hup)])]
      have hexp_le : Real.exp (-u) ≤ Real.exp (-δ₂) :=
        Real.exp_le_exp.mpr (by linarith [show δ₂ < u from hu])
      rw [norm_div, Complex.norm_exp, hden_eq, show (-α * (u : ℂ)).re = -α.re * u by simp,
        div_eq_mul_inv, mul_comm _ (1 - Real.exp (-u))⁻¹]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hden_pos (by linarith)) (Real.exp_pos _).le
    have hint_g2 : IntegrableOn (fun u : ℝ ↦ -Complex.exp (-(1 - α) * u) / (1 - Complex.exp (-u)))
        (Ioi δ₁) volume := by
      have hdom : IntegrableOn (fun u : ℝ ↦
          ((1 - Real.exp (-δ₁))⁻¹) * Real.exp (-(1 - α.re) * u)) (Ioi δ₁) volume :=
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos (sub_pos.mpr h1)) 0).mono_set
          (Ioi_subset_Ioi hδ₁_pos.le) |>.const_mul _
      have hmeas : AEStronglyMeasurable
          (fun u : ℝ ↦ -Complex.exp (-(1 - α) * u) / (1 - Complex.exp (-u)))
          (volume.restrict (Ioi δ₁)) := by
        refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioi
        have hup : 0 < u := lt_trans hδ₁_pos hu
        have hden : 1 - Complex.exp (-(u : ℂ)) ≠ 0 := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_exp,
            ← Complex.ofReal_one, ← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.mpr
            (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hup)])
        have hc_num : ContinuousAt (fun t : ℝ ↦ -Complex.exp (-(1 - α) * (t : ℂ))) u :=
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).neg.continuousAt
        have hc_den : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) - Complex.exp (-(t : ℂ))) u :=
          (continuous_const.sub
            (Complex.continuous_exp.comp Complex.continuous_ofReal.neg)).continuousAt
        exact (hc_num.div hc_den hden).continuousWithinAt
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hup : 0 < u := lt_trans hδ₁_pos hu
      have hden_pos : 0 < 1 - Real.exp (-δ₁) :=
        by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ₁_pos)]
      have hden_eq : ‖1 - Complex.exp (-(u : ℂ))‖ = 1 - Real.exp (-u) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hup)])]
      have hexp_le : Real.exp (-u) ≤ Real.exp (-δ₁) :=
        Real.exp_le_exp.mpr (by linarith [show δ₁ < u from hu])
      rw [norm_div, norm_neg, Complex.norm_exp, hden_eq,
        show (-(1 - α) * (u : ℂ)).re = -(1 - α.re) * u by simp,
        div_eq_mul_inv, mul_comm _ (1 - Real.exp (-u))⁻¹]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hden_pos (by linarith)) (Real.exp_pos _).le
    have hsplit_R : (∫ u in Ioi δ₂, Complex.exp (-α * u) / (1 - Complex.exp (-u))) =
        (∫ u in Ioc δ₂ δ₁, Complex.exp (-α * u) / (1 - Complex.exp (-u))) +
          ∫ u in Ioi δ₁, Complex.exp (-α * u) / (1 - Complex.exp (-u)) := by
      rw [← Ioc_union_Ioi_eq_Ioi hδ₂_lt_δ₁.le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_g1_full.mono_set Ioc_subset_Ioi_self)
          (hint_g1_full.mono_set (Ioi_subset_Ioi hδ₂_lt_δ₁.le))]
    have hint_g1 : IntegrableOn (fun u : ℝ ↦ Complex.exp (-α * u) / (1 - Complex.exp (-u)))
        (Ioi δ₁) volume := hint_g1_full.mono_set (Ioi_subset_Ioi hδ₂_lt_δ₁.le)
    rw [hL, hR, hsplit_R]
    have hadd_main : (∫ u in Ioi δ₁, -Complex.exp (-(1 - α) * u) / (1 - Complex.exp (-u))) +
          (∫ u in Ioi δ₁, Complex.exp (-α * u) / (1 - Complex.exp (-u))) =
        ∫ u in Ioi δ₁, cotMellinIntegrand α u := by
      rw [← integral_add hint_g2 hint_g1]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      unfold cotMellinIntegrand
      ring
    linear_combination hadd_main
  have hlim1 : Tendsto (fun ε : ℝ ↦ ∫ u in Ioi (-Real.log (1 - ε)), cotMellinIntegrand α u)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.pi * Complex.cot (Real.pi * α))) := by
    rw [← integral_exp_sub_div_one_sub_exp h0 h1]
    have h_ae_lim : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
        Tendsto (fun ε : ℝ ↦ (Ioi (-Real.log (1 - ε))).indicator (cotMellinIntegrand α) u)
          (nhdsWithin 0 (Ioi 0)) (𝓝 (cotMellinIntegrand α u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hlog_lim : Tendsto (fun ε : ℝ ↦ -Real.log (1 - ε)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
        have hc : ContinuousAt (fun ε : ℝ ↦ -Real.log (1 - ε)) 0 :=
          (((Real.continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).comp_of_eq
            ((continuous_const (X := ℝ) (y := (1 : ℝ))).sub continuous_id).continuousAt
            (by norm_num)).neg)
        simpa [Real.log_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hev_u : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
          (Ioi (-Real.log (1 - ε))).indicator (cotMellinIntegrand α) u =
            cotMellinIntegrand α u := by
        filter_upwards [hlog_lim (gt_mem_nhds (show (0 : ℝ) < u from hu))] with ε hlt
        exact indicator_of_mem (by simpa [mem_Ioi] using hlt) _
      exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hev_u)
    have h_dct := tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ ‖cotMellinIntegrand α u‖)
      (Eventually.of_forall fun ε ↦
        (aestronglyMeasurable_cotMellinIntegrand α).indicator measurableSet_Ioi)
      (Eventually.of_forall fun ε ↦
        ae_of_all _ fun u ↦ norm_indicator_le_norm_self _ _)
      (integrableOn_cotMellinIntegrand h0 h1).norm
      h_ae_lim
    refine h_dct.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hδ : 0 < -Real.log (1 - ε) :=
      neg_pos.mpr (Real.log_neg (by linarith [hε.1, hε.2]) (by linarith [hε.1, hε.2]))
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi hδ.le)]
  have hlim2 : Tendsto (fun ε : ℝ ↦
      ∫ u in Ioc (Real.log (1 + ε)) (-Real.log (1 - ε)),
        Complex.exp (-α * u) / (1 - Complex.exp (-u)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
        ‖∫ u in Ioc (Real.log (1 + ε)) (-Real.log (1 - ε)),
          Complex.exp (-α * u) / (1 - Complex.exp (-u))‖ ≤ 4 * ε := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      have hε0 : 0 < ε := hε.1
      have hε12 : ε < 1 / 2 := hε.2
      have h1ε_pos : 0 < 1 - ε := by linarith
      set δ₁ : ℝ := -Real.log (1 - ε)
      set δ₂ : ℝ := Real.log (1 + ε)
      have hδ₂_lt_δ₁ : δ₂ ≤ δ₁ := by
        have hprod : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
        have hlog := Real.log_nonpos (mul_pos h1ε_pos (by linarith)).le hprod
        rw [Real.log_mul h1ε_pos.ne' (by linarith)] at hlog
        dsimp [δ₁, δ₂]; linarith
      have hlen : δ₁ - δ₂ ≤ 2 * ε ^ 2 := by
        have hsub : δ₁ - δ₂ = Real.log (((1 - ε) * (1 + ε))⁻¹) := by
          dsimp [δ₁, δ₂]
          rw [Real.log_inv, Real.log_mul h1ε_pos.ne' (by linarith)]
          ring
        have hpos_prod : 0 < (1 - ε) * (1 + ε) := mul_pos h1ε_pos (by linarith)
        have hge_half : 1 / 2 ≤ (1 - ε) * (1 + ε) := by nlinarith
        have hle1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos_prod)
        have h1me2 : (1 - ε) * (1 + ε) = 1 - ε ^ 2 := by ring
        rw [hsub]
        calc Real.log (((1 - ε) * (1 + ε))⁻¹)
            ≤ ((1 - ε) * (1 + ε))⁻¹ - 1 := hle1
          _ = ε ^ 2 / ((1 - ε) * (1 + ε)) := by
              rw [h1me2]; field_simp [show 1 - ε ^ 2 ≠ 0 by nlinarith]; ring
          _ ≤ ε ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hge_half
          _ = 2 * ε ^ 2 := by ring
      have hpt : ∀ u ∈ Ioc δ₂ δ₁,
          ‖Complex.exp (-α * u) / (1 - Complex.exp (-u))‖ ≤ 2 / ε := by
        intro u hu
        have hu_pos : 0 < u := lt_of_le_of_lt (Real.log_nonneg (by linarith)) hu.1
        have hden_ge : ε / 2 ≤ 1 - Real.exp (-u) := by
          have hexp_le : Real.exp (-u) ≤ Real.exp (-δ₂) := Real.exp_le_exp.mpr (by linarith [hu.1])
          have heq_d2 : Real.exp (-δ₂) = (1 + ε)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by linarith)]
          rw [heq_d2] at hexp_le
          have h1 : ε / 2 ≤ 1 - (1 + ε)⁻¹ := by
            rw [show 1 - (1 + ε)⁻¹ = ε / (1 + ε) by
              field_simp [show (1 + ε) ≠ 0 by linarith]; ring]
            exact div_le_div_of_nonneg_left hε0.le (by linarith) (by linarith)
          linarith
        have hden_eq : ‖1 - Complex.exp (-(u : ℂ))‖ = 1 - Real.exp (-u) := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
            ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)])]
        have hnum_le : ‖Complex.exp (-α * u)‖ ≤ 1 := by
          rw [Complex.norm_exp]
          have hre : (-α * (u : ℂ)).re = -α.re * u := by simp
          rw [hre, Real.exp_le_one_iff]
          nlinarith
        rw [norm_div, hden_eq, div_le_div_iff₀ (by linarith) hε0]
        calc ‖Complex.exp (-α * u)‖ * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hnum_le hε0.le
          _ = 2 * (ε / 2) := by ring
          _ ≤ 2 * (1 - Real.exp (-u)) := mul_le_mul_of_nonneg_left hden_ge zero_le_two
      have hnorm_int := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (μ := volume) (s := Ioc δ₂ δ₁) (C := 2 / ε) (measure_Ioc_lt_top (μ := volume)) hpt
      rw [Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₂_lt_δ₁)] at hnorm_int
      calc ‖∫ u in Ioc δ₂ δ₁, Complex.exp (-α * u) / (1 - Complex.exp (-u))‖
          ≤ (2 / ε) * (δ₁ - δ₂) := hnorm_int
        _ ≤ (2 / ε) * (2 * ε ^ 2) := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = 4 * ε := by field_simp [hε0.ne']; ring
    have h4lim : Tendsto (fun ε : ℝ ↦ 4 * ε) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
    exact squeeze_zero_norm' (by
      filter_upwards [hbound] with ε hε; simpa [Real.norm_of_nonneg (norm_nonneg _)] using hε)
      h4lim
  have hsum := hlim1.add hlim2
  rw [add_zero] at hsum
  exact hsum.congr' (Filter.EventuallyEq.symm hev)

/-- Euler Beta-function reflection identity $\int_0^\infty \frac{t^{\alpha - 1}}{1 + t}\,dt =
\frac{\pi}{\sin(\pi\alpha)}$ for $0 < \mathrm{Re}\,\alpha < 1$. -/
theorem integral_Ioi_rpow_div_one_add {α : ℂ} (h0 : 0 < α.re) (h1 : α.re < 1) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) / (1 + (t : ℂ)) =
      Real.pi / Complex.sin (Real.pi * α) := by
  have heq_exp : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) / (1 + (t : ℂ))) =
      ∫ u : ℝ, Complex.exp (α * u) / (1 + Complex.exp u) := by
    rw [← Real.range_exp, ← Set.image_univ,
      MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) (Real.exp_monotone.monotoneOn univ),
      MeasureTheory.setIntegral_univ]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    dsimp only
    have hcpow : ((Real.exp u : ℝ) : ℂ) ^ (α - 1) = Complex.exp ((α - 1) * u) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
        ← Complex.ofReal_log hexp_pos.le, Real.log_exp, mul_comm]
    rw [Complex.real_smul, hcpow, Complex.ofReal_exp, mul_div_assoc', ← Complex.exp_add]
    congr 2; ring
  have hmeas_u : AEStronglyMeasurable
      (fun u : ℝ ↦ Complex.exp (α * u) / (1 + Complex.exp u)) volume := by
    refine Continuous.aestronglyMeasurable (Continuous.div₀ (by fun_prop) (by fun_prop) fun u ↦ ?_)
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hint_pos : IntegrableOn (fun u : ℝ ↦ Complex.exp (α * u) / (1 + Complex.exp u))
      (Ioi 0) volume := by
    have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (-(1 - α.re) * u)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos (sub_pos.mpr h1)) 0
    refine hdom.mono' (hmeas_u.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hden_eq : ‖1 + Complex.exp (u : ℂ)‖ = 1 + Real.exp u := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnum_eq : ‖Complex.exp (α * u)‖ = Real.exp (α.re * u) := by
      rw [Complex.norm_exp]; simp
    have hexp_le : Real.exp u ≤ 1 + Real.exp u := by linarith
    rw [norm_div, hnum_eq, hden_eq, div_le_iff₀ (by positivity)]
    calc Real.exp (α.re * u) = Real.exp (-(1 - α.re) * u) * Real.exp u := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 - α.re) * u) * (1 + Real.exp u) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
  have hint_neg : IntegrableOn (fun u : ℝ ↦ Complex.exp (α * u) / (1 + Complex.exp u))
      (Iic 0) volume := by
    have hdom : IntegrableOn (fun u : ℝ ↦ Real.exp (α.re * u)) (Iic 0) volume :=
      integrableOn_exp_mul_Iic h0 0
    refine hdom.mono' (hmeas_u.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u _
    have hden_eq : ‖1 + Complex.exp (u : ℂ)‖ = 1 + Real.exp u := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnum_eq : ‖Complex.exp (α * u)‖ = Real.exp (α.re * u) := by
      rw [Complex.norm_exp]; simp
    rw [norm_div, hnum_eq, hden_eq, div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (α.re * u), Real.exp_pos u]
  have hsplit : (∫ u : ℝ, Complex.exp (α * u) / (1 + Complex.exp u)) =
      (∫ u in Iic (0 : ℝ), Complex.exp (α * u) / (1 + Complex.exp u)) +
        ∫ u in Ioi (0 : ℝ), Complex.exp (α * u) / (1 + Complex.exp u) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg hint_pos]
  have hfold_neg : (∫ u in Iic (0 : ℝ), Complex.exp (α * u) / (1 + Complex.exp u)) =
      ∫ u in Ioi (0 : ℝ), Complex.exp (-α * u) / (1 + Complex.exp (-u)) := by
    have hc := integral_comp_neg_Iic (0 : ℝ)
      (fun u : ℝ ↦ Complex.exp (-α * u) / (1 + Complex.exp (-u)))
    simp only [neg_zero] at hc
    rw [← hc]
    refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
    push_cast
    simp [mul_neg, neg_mul]
  have hfold_pos : (∫ u in Ioi (0 : ℝ), Complex.exp (α * u) / (1 + Complex.exp u)) =
      ∫ u in Ioi (0 : ℝ), Complex.exp (-(1 - α) * u) / (1 + Complex.exp (-u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hexp_ne : Complex.exp (-(u : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hnum : Complex.exp (-(u : ℂ)) * Complex.exp (α * u) = Complex.exp (-(1 - α) * u) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hden : Complex.exp (-(u : ℂ)) * (1 + Complex.exp u) = 1 + Complex.exp (-u) := by
      rw [mul_add, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, add_comm]
    rw [← hnum, ← hden, mul_div_mul_left _ _ hexp_ne]
  have hfold_pos_int : IntegrableOn
      (fun u : ℝ ↦ Complex.exp (-(1 - α) * u) / (1 + Complex.exp (-u))) (Ioi 0) volume := by
    refine hint_pos.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hexp_ne : Complex.exp (-(u : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hnum : Complex.exp (-(u : ℂ)) * Complex.exp (α * u) = Complex.exp (-(1 - α) * u) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hden : Complex.exp (-(u : ℂ)) * (1 + Complex.exp u) = 1 + Complex.exp (-u) := by
      rw [mul_add, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, add_comm]
    rw [← hnum, ← hden, mul_div_mul_left _ _ hexp_ne]
  have hfold_neg_int : IntegrableOn
      (fun u : ℝ ↦ Complex.exp (-α * u) / (1 + Complex.exp (-u))) (Ioi 0) volume := by
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ ↦ Complex.exp (-α * u) / (1 + Complex.exp (-u)))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun u _ ↦ ?_) measurableSet_Ioi
      have hden : 1 + Complex.exp (-(u : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      have hc_num : ContinuousAt (fun t : ℝ ↦ Complex.exp (-α * (t : ℂ))) u :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      have hc_den : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) + Complex.exp (-(t : ℂ))) u :=
        (continuous_const.add
          (Complex.continuous_exp.comp Complex.continuous_ofReal.neg)).continuousAt
      exact (hc_num.div hc_den hden).continuousWithinAt
    refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos h0) 0).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hden_eq : ‖1 + Complex.exp (-(u : ℂ))‖ = 1 + Real.exp (-u) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnum_eq : ‖Complex.exp (-α * u)‖ = Real.exp (-α.re * u) := by
      rw [Complex.norm_exp]; simp
    rw [norm_div, hnum_eq, hden_eq, div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (-α.re * u), Real.exp_pos (-u)]
  have hcomb_u :
      (∫ u in Ioi (0 : ℝ),
        (Complex.exp (-α * u) + Complex.exp (-(1 - α) * u)) / (1 + Complex.exp (-u))) =
      (1 / 2 : ℂ) * (Real.pi * Complex.cot (Real.pi * (α / 2)) +
        Real.pi * Complex.cot (Real.pi * ((1 - α) / 2))) := by
    have hsum_cot : (∫ v in Ioi (0 : ℝ),
        (cotMellinIntegrand (α / 2) v + cotMellinIntegrand ((1 - α) / 2) v)) =
        Real.pi * Complex.cot (Real.pi * (α / 2)) +
          Real.pi * Complex.cot (Real.pi * ((1 - α) / 2)) := by
      have ha2_0 : 0 < (α / 2).re := by simp; linarith
      have ha2_1 : (α / 2).re < 1 := by simp; linarith
      have hb2_0 : 0 < ((1 - α) / 2).re := by simp; linarith
      have hb2_1 : ((1 - α) / 2).re < 1 := by simp; linarith
      rw [integral_add (integrableOn_cotMellinIntegrand ha2_0 ha2_1)
          (integrableOn_cotMellinIntegrand hb2_0 hb2_1)]
      unfold cotMellinIntegrand
      rw [integral_exp_sub_div_one_sub_exp ha2_0 ha2_1,
        integral_exp_sub_div_one_sub_exp hb2_0 hb2_1]
    have hscale : (∫ u in Ioi (0 : ℝ),
        (Complex.exp (-α * u) + Complex.exp (-(1 - α) * u)) / (1 + Complex.exp (-u))) =
        (1 / 2 : ℂ) * ∫ v in Ioi (0 : ℝ),
          (cotMellinIntegrand (α / 2) v + cotMellinIntegrand ((1 - α) / 2) v) := by
      have him2 : (fun u : ℝ ↦ 2 * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext v; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨u, hu, huv⟩ ↦ by linarith, fun hv ↦ ⟨v / 2, by linarith, by ring⟩⟩
      have hsub2 := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
        (f := fun u : ℝ ↦ 2 * u) (f' := fun _ : ℝ ↦ 2)
        (g := fun v : ℝ ↦ cotMellinIntegrand (α / 2) v + cotMellinIntegrand ((1 - α) / 2) v)
        (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
        (fun (u : ℝ) (_ : u ∈ Ioi (0 : ℝ)) ↦
          ((hasDerivAt_id' u).const_mul 2).congr_deriv (by ring) |>.hasDerivWithinAt)
        ((show Monotone (fun u : ℝ ↦ 2 * u) from fun _ _ h ↦ by linarith).monotoneOn _)
      rw [him2] at hsub2
      rw [hsub2]
      have hpull : (∫ u in Ioi (0 : ℝ), (2 : ℝ) •
            (cotMellinIntegrand (α / 2) (2 * u) + cotMellinIntegrand ((1 - α) / 2) (2 * u))) =
          (2 : ℂ) * ∫ u in Ioi (0 : ℝ),
            (cotMellinIntegrand (α / 2) (2 * u) + cotMellinIntegrand ((1 - α) / 2) (2 * u)) := by
        rw [integral_smul, Complex.real_smul]
        norm_cast
      rw [hpull, ← mul_assoc, one_div, inv_mul_cancel₀ two_ne_zero, one_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hu
      have h1p : 1 + Complex.exp (-(u : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      have h1m : 1 - Complex.exp (-(u : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
        have hlt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      have hfac2 : 1 - Complex.exp (-((2 * u : ℝ) : ℂ)) =
          (1 - Complex.exp (-(u : ℂ))) * (1 + Complex.exp (-(u : ℂ))) := by
        have hsq : Complex.exp (-((2 * u : ℝ) : ℂ)) =
            Complex.exp (-(u : ℂ)) * Complex.exp (-(u : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hsq]; ring
      unfold cotMellinIntegrand
      push_cast at hfac2 ⊢
      have he1 : -(α / 2) * (2 * (u : ℂ)) = -α * u := by ring
      have he2 : -(1 - α / 2) * (2 * (u : ℂ)) = -(1 - α) * u - u := by ring
      have he3 : -((1 - α) / 2) * (2 * (u : ℂ)) = -(1 - α) * u := by ring
      have he4 : -(1 - (1 - α) / 2) * (2 * (u : ℂ)) = -α * u - u := by ring
      have hexp2a : Complex.exp (-(1 - α) * u - u) =
          Complex.exp (-(1 - α) * u) * Complex.exp (-u) := by
        rw [sub_eq_add_neg, Complex.exp_add]
      have hexp4a : Complex.exp (-α * u - u) = Complex.exp (-α * u) * Complex.exp (-u) := by
        rw [sub_eq_add_neg, Complex.exp_add]
      rw [he1, he2, he3, he4, hexp2a, hexp4a, hfac2]
      field_simp [h1p, h1m]
      ring
    rw [hscale, hsum_cot]
  have htrig : (1 / 2 : ℂ) * (Real.pi * Complex.cot (Real.pi * (α / 2)) +
      Real.pi * Complex.cot (Real.pi * ((1 - α) / 2))) = Real.pi / Complex.sin (Real.pi * α) := by
    have hhalf : Complex.sin (Real.pi * α) =
        2 * Complex.sin (Real.pi * (α / 2)) * Complex.cos (Real.pi * (α / 2)) := by
      have h2 := Complex.sin_two_mul (Real.pi * (α / 2))
      rwa [show 2 * ((Real.pi : ℂ) * (α / 2)) = Real.pi * α by ring] at h2
    have hsin_ne : Complex.sin (Real.pi * α) ≠ 0 := sin_pi_mul_ne_zero_of_re_Ioo h0 h1
    have hsin_half_ne : Complex.sin (Real.pi * (α / 2)) ≠ 0 := by
      intro h0'
      rw [h0', mul_zero, zero_mul] at hhalf
      exact hsin_ne hhalf
    have hcos_half_ne : Complex.cos (Real.pi * (α / 2)) ≠ 0 := by
      intro h0'
      rw [h0', mul_zero] at hhalf
      exact hsin_ne hhalf
    set w : ℂ := Real.pi * (α / 2)
    have hcomp : (Real.pi : ℂ) * ((1 - α) / 2) = Real.pi / 2 - w := by dsimp [w]; ring
    have hcot_comp : Complex.cot (Real.pi / 2 - w) = Complex.sin w / Complex.cos w := by
      rw [Complex.cot_eq_cos_div_sin, Complex.cos_pi_div_two_sub, Complex.sin_pi_div_two_sub]
    rw [hcomp, hcot_comp, Complex.cot_eq_cos_div_sin, hhalf]
    have hpyth := Complex.sin_sq_add_cos_sq w
    have hsum_mul : (Complex.cos w / Complex.sin w + Complex.sin w / Complex.cos w) *
        (Complex.sin w * Complex.cos w) = 1 := by
      field_simp [hsin_half_ne, hcos_half_ne]
      rw [add_comm]
      exact hpyth
    have hprod_ne : Complex.sin w * Complex.cos w ≠ 0 := mul_ne_zero hsin_half_ne hcos_half_ne
    have hsum : Complex.cos w / Complex.sin w + Complex.sin w / Complex.cos w =
        (Complex.sin w * Complex.cos w)⁻¹ := by
      rw [← one_div, eq_div_iff hprod_ne]
      exact hsum_mul
    have hpi_fac : (1 / 2 : ℂ) * (Real.pi * (Complex.cos w / Complex.sin w) +
          Real.pi * (Complex.sin w / Complex.cos w)) =
        (Real.pi / 2) * (Complex.cos w / Complex.sin w + Complex.sin w / Complex.cos w) := by
      ring
    rw [hpi_fac, hsum]
    field_simp [hsin_half_ne, hcos_half_ne]
  rw [heq_exp, hsplit, hfold_neg, hfold_pos, ← integral_add hfold_neg_int hfold_pos_int]
  have hadd_eq : (∫ u in Ioi (0 : ℝ),
      (Complex.exp (-α * u) / (1 + Complex.exp (-u)) +
        Complex.exp (-(1 - α) * u) / (1 + Complex.exp (-u)))) =
      ∫ u in Ioi (0 : ℝ),
        (Complex.exp (-α * u) + Complex.exp (-(1 - α) * u)) / (1 + Complex.exp (-u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  rw [hadd_eq, hcomb_u, htrig]

end Papers.arxiv_2303_13693
