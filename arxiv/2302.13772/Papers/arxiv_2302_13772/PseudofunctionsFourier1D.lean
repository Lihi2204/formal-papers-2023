module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.Pseudofunctions1D

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# Fourier Transform of `(x + i0)^λ` for All `λ < 0`

This module proves the explicit distributional Fourier transform formula for `(x + i0)^λ`
(`λ < 0`) from Section 2 of Heiko Gimperlein and Michael Oberguggenberger, *"Solutions to
semilinear wave equations of very low regularity"* (`arXiv:2302.13772`):

* `fourier_xPlusI0Tempered`: for every `λ < 0`,
  `\mathcal{F}((x + i0)^λ) = \frac{(2π)^{-λ}}{\Gamma(-λ)} e^{i λ π / 2} \xi_+^{-λ - 1}`
  in `\mathcal{S}'(\mathbb{R}, \mathbb{C})`, proved first for `-1 < λ < 0` via the
  Schwinger-Laplace integral representation and Fubini's theorem, extended to `λ = -1` via
  differentiating the logarithmic kernel `xPlusI0LogTempered`, and extended inductively to all
  `λ < 0` via `\frac{d}{dx}(x + i0)^{λ + 1} = (λ + 1)(x + i0)^λ`.

## Source correspondence

`main.tex`:
* Section 2 (`\label{sec:notations}`, line 251): `fourier_xPlusI0Tempered`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section FourierPseudofunctions1D

/-- Integrability of `t ↦ t ^ b * exp (-c * t)` on `(0, ∞)` for `-1 < b` and `0 < c`. -/
private theorem integrableOn_Ioi_rpow_mul_exp_neg_mul {b c : ℝ} (hb : -1 < b) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ b * Real.exp (-c * t)) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ b * Real.exp (-c * t))
      (volume.restrict (Set.Ioi 0)) :=
    ((continuous_id.measurable.pow_const b).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul continuous_id.measurable))).aestronglyMeasurable
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h1 := (intervalIntegral.intervalIntegrable_rpow' (r := b) hb (a := 0) (b := 1)).1
    refine h1.mono' (hmeas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _))]
    have hexp1 : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hexp1
  · let k : ℕ := Nat.ceil (max 0 (b + 2)) + 1
    have hk_ge : b + 2 ≤ (k : ℝ) := by
      have h1 : b + 2 ≤ (Nat.ceil (max 0 (b + 2)) : ℝ) :=
        le_trans (le_max_right 0 _) (Nat.le_ceil _)
      dsimp [k]; push_cast; linarith
    have hc2 : 0 < c / 2 := half_pos hc
    have hpow_pos : 0 < (c / 2) ^ k := pow_pos hc2 k
    let C : ℝ := (k.factorial : ℝ) / (c / 2) ^ k
    have h2 := (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).const_mul C
    refine h2.mono'
      (hmeas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _))]
    have hct : 0 ≤ (c / 2) * t := mul_nonneg hc2.le ht0.le
    have hsum_le := Real.sum_le_exp_of_nonneg hct (k + 1)
    have hterm_le : ((c / 2) * t) ^ k / (k.factorial : ℝ) ≤ Real.exp ((c / 2) * t) :=
      le_trans (Finset.single_le_sum
        (fun i _ ↦ div_nonneg (pow_nonneg hct i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))) hsum_le
    have hexp_bound : t ^ (k : ℝ) * Real.exp (-c * t) ≤ C * Real.exp (-(c / 2) * t) := by
      rw [Real.rpow_natCast]
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have h1 : (c / 2) ^ k * t ^ k ≤ (k.factorial : ℝ) * Real.exp ((c / 2) * t) := by
        rw [mul_pow, div_le_iff₀ hfac_pos] at hterm_le
        linarith
      have h2' : t ^ k ≤ C * Real.exp ((c / 2) * t) := by
        dsimp [C]
        rw [div_mul_eq_mul_div, le_div_iff₀' hpow_pos]
        exact h1
      calc
        t ^ k * Real.exp (-c * t) ≤ (C * Real.exp ((c / 2) * t)) * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_right h2' (Real.exp_nonneg _)
        _ = C * (Real.exp ((c / 2) * t) * Real.exp (-c * t)) := by ring
        _ = C * Real.exp (-(c / 2) * t) := by
          rw [← Real.exp_add]; congr 2; ring
    have hexp_le1 : Real.exp (-(c / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc
      t ^ b * Real.exp (-c * t) = (t ^ (b + 2) * Real.exp (-c * t)) * t ^ (-2 : ℝ) := by
        rw [mul_right_comm, ← Real.rpow_add ht0]; congr 2; ring
      _ ≤ (t ^ (k : ℝ) * Real.exp (-c * t)) * t ^ (-2 : ℝ) := by
        gcongr
        exact ht1.le
      _ ≤ (C * Real.exp (-(c / 2) * t)) * t ^ (-2 : ℝ) := by gcongr
      _ ≤ (C * 1) * t ^ (-2 : ℝ) := by gcongr
      _ = C * t ^ (-2 : ℝ) := by ring

/-- Laplace-Gamma identity on the open right half-plane `{z : ℂ | 0 < z.re}`:
`\int_0^\infty t^{a - 1} e^{-z t} dt = \Gamma(a) z^{-a}` for `0 < a` and `0 < z.re`. -/
private theorem integral_Ioi_rpow_mul_exp_neg_complex {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi 0,
      ((t : ℂ) ^ ((a - 1 : ℝ) : ℂ)) * Complex.exp (-z * (t : ℂ))) =
      ((Real.Gamma a : ℝ) : ℂ) * (z ^ ((-a : ℝ) : ℂ)) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro w₁ hw₁ w₂ hw₂ c₁ c₂ hc₁ hc₂ hsum
    change 0 < (c₁ • w₁ + c₂ • w₂).re
    rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
    · have hc₂1 : c₂ = 1 := by linarith
      subst hc₂1; change 0 < w₂.re at hw₂; linarith
    · have h1 : 0 < c₁ * w₁.re := mul_pos hc₁' hw₁
      have h2 : 0 ≤ c₂ * w₂.re := mul_nonneg hc₂ (le_of_lt hw₂)
      linarith
  let F : ℂ → ℂ := fun w ↦
    ∫ t : ℝ in Set.Ioi 0, ((t : ℂ) ^ ((a - 1 : ℝ) : ℂ)) * Complex.exp (-w * (t : ℂ))
  let G : ℂ → ℂ := fun w ↦ ((Real.Gamma a : ℝ) : ℂ) * (w ^ ((-a : ℝ) : ℂ))
  have hG_diff : DifferentiableOn ℂ G U := by
    intro w hw
    have hw_slit : w ∈ Complex.slitPlane := Or.inl hw
    exact (((hasDerivAt_id w).cpow_const hw_slit).differentiableAt.const_mul
      _).differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z₀ hz₀
    have hz₀_re : 0 < z₀.re := hz₀
    let r : ℝ := z₀.re / 2
    have hr : 0 < r := half_pos hz₀_re
    let F_int : ℂ → ℝ → ℂ := fun w t ↦
      ((t : ℂ) ^ ((a - 1 : ℝ) : ℂ)) * Complex.exp (-w * (t : ℂ))
    let F'_int : ℂ → ℝ → ℂ := fun w t ↦
      ((t : ℂ) ^ ((a - 1 : ℝ) : ℂ)) * (-(t : ℂ) * Complex.exp (-w * (t : ℂ)))
    let bound : ℝ → ℝ := fun t ↦ t ^ a * Real.exp (-r * t)
    have h1 : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (F_int w) (volume.restrict (Set.Ioi 0)) := by
      refine Filter.Eventually.of_forall fun w ↦ ?_
      exact ((continuous_ofReal.measurable.pow_const _).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul continuous_ofReal.measurable))).aestronglyMeasurable
    have h2 : Integrable (F_int z₀) (volume.restrict (Set.Ioi 0)) := by
      refine (integrableOn_Ioi_rpow_mul_exp_neg_mul (b := a - 1) (by linarith) hz₀_re).mono'
        (by
          exact ((continuous_ofReal.measurable.pow_const _).mul
            (Complex.continuous_exp.measurable.comp
              (measurable_const.mul continuous_ofReal.measurable))).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      dsimp [F_int]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.ofReal_re, Complex.norm_exp]
      have hre : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp [mul_comm]
      rw [hre]
    have h3 : AEStronglyMeasurable (F'_int z₀) (volume.restrict (Set.Ioi 0)) := by
      exact ((continuous_ofReal.measurable.pow_const _).mul
        ((continuous_ofReal.measurable.neg).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul continuous_ofReal.measurable)))).aestronglyMeasurable
    have h4 : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0), ∀ w ∈ Metric.ball z₀ r,
        ‖F'_int w t‖ ≤ bound t := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht w hw ↦ ?_
      have ht0 : 0 < t := ht
      have hw_dist : ‖w - z₀‖ < r := by simpa [dist_eq_norm] using hw
      have hw_re : r ≤ w.re := by
        have hre_diff : z₀.re - w.re ≤ ‖w - z₀‖ := by
          calc
            z₀.re - w.re = (z₀ - w).re := by simp
            _ ≤ ‖z₀ - w‖ := Complex.re_le_norm _
            _ = ‖w - z₀‖ := norm_sub_rev z₀ w
        dsimp [r] at hw_dist ⊢
        linarith
      dsimp [F'_int, bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg ht0.le, Complex.norm_exp]
      have hre : (-w * (t : ℂ)).re = -w.re * t := by simp [mul_comm]
      rw [hre]
      have hpow_eq : t ^ (a - 1) * t = t ^ a := by
        conv_lhs => rhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht0]; congr 1; ring
      rw [← mul_assoc, hpow_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_nonneg ht0.le _)
    have h5 : Integrable bound (volume.restrict (Set.Ioi 0)) :=
      integrableOn_Ioi_rpow_mul_exp_neg_mul (by linarith) hr
    have h6 : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0), ∀ w ∈ Metric.ball z₀ r,
        HasDerivAt (fun w ↦ F_int w t) (F'_int w t) w := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ w _ ↦ ?_
      have hd1 : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) w := by
        simpa using ((hasDerivAt_id w).neg.mul_const (t : ℂ))
      exact (hd1.cexp.const_mul _).congr_deriv (by ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
      h1 h2 h3 h4 h5 h6).2.differentiableAt.differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hFG_real : ∀ x : ℝ, 0 < x → F (x : ℂ) = G (x : ℂ) := fun x hx ↦ by
    have hreal := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hx
    have hF_eq : F (x : ℂ) =
        ((∫ t : ℝ in Set.Ioi 0, t ^ (a - 1) * Real.exp (-(x * t)) : ℝ) : ℂ) := by
      have hof : (∫ t : ℝ in Set.Ioi 0, (((t ^ (a - 1) * Real.exp (-(x * t)) : ℝ) : ℂ))) =
          ((∫ t : ℝ in Set.Ioi 0, t ^ (a - 1) * Real.exp (-(x * t)) : ℝ) : ℂ) := integral_ofReal
      rw [← hof]
      dsimp [F]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      have hexp : Complex.exp (-((x : ℝ) : ℂ) * (t : ℂ)) =
          ((Real.exp (-(x * t)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [← Complex.ofReal_cpow ht0.le (a - 1), hexp, ← Complex.ofReal_mul]
    rw [hF_eq, hreal]
    dsimp [G]
    rw [Complex.ofReal_mul, mul_comm, ← Complex.ofReal_cpow hx.le (-a)]
    congr 2
    rw [one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[({1} : Set ℂ)ᶜ] (1 : ℂ), F w = G w := by
    rw [Filter.frequently_iff_seq_forall]
    refine ⟨fun n : ℕ ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ), ?_, fun n ↦ ?_⟩
    · rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop)
        rw [add_zero] at h0
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h0
        simpa only [Function.comp_def, Complex.ofReal_one] using hc
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ← Complex.ofReal_one,
          Complex.ofReal_inj]
        intro h
        linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    · exact hFG_real _ (by positivity)
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_conv.isPreconnected h1_mem hfreq hz

/-- Schwinger-Laplace integral representation of `(x + i ε)^λ` for `λ < 0` and `ε > 0`:
`\int_0^\infty t^{-\lambda - 1} e^{-(\varepsilon - i x) t} dt =
\Gamma(-\lambda) e^{-i\lambda\pi/2} (x + i\varepsilon)^\lambda`. -/
private theorem laplace_xPlusIEps {lam ε : ℝ} (hlam : lam < 0) (hε : 0 < ε) (x : ℝ) :
    (∫ t : ℝ in Set.Ioi 0,
      ((t : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) *
        Complex.exp (-((ε : ℂ) - Complex.I * (x : ℂ)) * (t : ℂ))) =
      ((Real.Gamma (-lam) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (lam : ℂ) * Real.pi / 2) *
        xPlusIEps (lam : ℂ) ε x := by
  let z : ℂ := (ε : ℂ) - Complex.I * (x : ℂ)
  have hz_re : 0 < z.re := by simp [z, hε]
  have hlap := integral_Ioi_rpow_mul_exp_neg_complex (a := -lam) (by linarith) hz_re
  have ha_sub : (-lam - 1 : ℝ) = -lam - 1 := rfl
  have hneg_neg : -(-lam) = lam := neg_neg lam
  rw [hlap, hneg_neg, mul_assoc]
  congr 1
  let w : ℂ := (x : ℂ) + (ε : ℂ) * Complex.I
  have hw_im : 0 < w.im := by simp [w, hε]
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hw_im; exact lt_irrefl 0 hw_im
  have hnegI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hz_eq : z = w * (-Complex.I) := by
    dsimp [z, w]; ring_nf; rw [Complex.I_sq]; ring
  have harg_w_pos : 0 < Complex.arg w := by
    rw [Complex.arg_of_im_pos hw_im]
    refine Real.arccos_pos.mpr ?_
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    rw [div_lt_one hnorm_pos]
    have hsq : w.re ^ 2 < ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [sq_pos_of_pos hw_im]
    nlinarith [norm_nonneg w]
  have harg_w_lt : Complex.arg w < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hw_im.ne')
  have harg_negI : Complex.arg (-Complex.I) = -(Real.pi / 2) := Complex.arg_neg_I
  have harg_sum : Complex.arg w + Complex.arg (-Complex.I) ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [harg_negI]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg_z : Complex.arg z = Complex.arg w - Real.pi / 2 := by
    rw [hz_eq, Complex.arg_mul hw_ne hnegI_ne harg_sum, harg_negI]; ring
  have hnorm_z : ‖z‖ = ‖w‖ := by
    rw [hz_eq, norm_mul, norm_neg, Complex.norm_I, mul_one]
  have hz_ne : z ≠ 0 := by rw [hz_eq]; exact mul_ne_zero hw_ne hnegI_ne
  rw [xPlusIEps_def]
  change z ^ (lam : ℂ) = Complex.exp (-Complex.I * (lam : ℂ) * Real.pi / 2) * (w ^ (lam : ℂ))
  rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.cpow_def_of_ne_zero hw_ne, ← Complex.exp_add]
  congr 1
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.log_re, hnorm_z, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.log_im, harg_z, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_im]
    ring

/-- **Fourier transform of `(x + i0)^λ` for `-1 < λ < 0`** (`Section 2`, line 251):
`\mathcal{F}((x + i0)^λ) = \frac{(2π)^{-λ}}{\Gamma(-λ)} e^{i λ π / 2} \xi_+^{-λ - 1}`. -/
private theorem fourier_xPlusI0Tempered_of_neg_one_lt {lam : ℝ} (hlam0 : -1 < lam)
    (hlam1 : lam < 0) :
    FourierTransform.fourier (xPlusI0Tempered lam) =
      ((((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2)) •
        xiPlusTempered (μ := ((-lam - 1 : ℝ) : ℂ)) (by simp; linarith) := by
  ext φ
  rw [TemperedDistribution.fourier_apply, smul_apply, smul_eq_mul]
  have hlim1 := tendsto_xPlusIEps hlam0 (FourierTransform.fourier φ)
  have hGamma_pos : 0 < Real.Gamma (-lam) := Real.Gamma_pos_of_pos (by linarith)
  have hGamma_ne : ((Real.Gamma (-lam) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hGamma_pos.ne'
  have hexp_ne : Complex.exp (-Complex.I * (lam : ℂ) * Real.pi / 2) ≠ 0 := Complex.exp_ne_zero _
  have h_eps_eq : ∀ ε : ℝ, 0 < ε →
      (∫ x : ℝ, xPlusIEps (lam : ℂ) ε x * (FourierTransform.fourier φ) x) =
        (((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2) *
          (∫ ξ : ℝ in Set.Ioi 0,
            ((ξ : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) *
              Complex.exp (-((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ)) * φ ξ) := by
    intro ε hε
    let g : ℝ × ℝ → ℂ := fun p ↦
      ((p.2 : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) *
        Complex.exp (-((ε : ℂ) - Complex.I * (p.1 : ℂ)) * (p.2 : ℂ)) *
        (FourierTransform.fourier φ) p.1
    have hg_int : Integrable g (volume.prod (volume.restrict (Set.Ioi 0))) := by
      have hx_int : Integrable (fun x : ℝ ↦ ‖(FourierTransform.fourier φ) x‖) volume :=
        (FourierTransform.fourier φ).integrable.norm
      have ht_int : Integrable (fun t : ℝ ↦ t ^ (-lam - 1) * Real.exp (-ε * t))
          (volume.restrict (Set.Ioi 0)) :=
        integrableOn_Ioi_rpow_mul_exp_neg_mul (by linarith) hε
      have hprod := hx_int.mul_prod ht_int
      refine hprod.mono' ?_ ?_
      · exact ((((continuous_ofReal.measurable.comp measurable_snd).pow_const _).mul
          (Complex.continuous_exp.measurable.comp
            ((measurable_const.sub (measurable_const.mul
              (continuous_ofReal.measurable.comp measurable_fst))).neg.mul
              (continuous_ofReal.measurable.comp measurable_snd)))).mul
          ((FourierTransform.fourier φ).continuous.measurable.comp
            measurable_fst)).aestronglyMeasurable
      · have hmeas_prod :
            (volume : Measure ℝ).prod (volume.restrict (Set.Ioi (0 : ℝ))) =
              ((volume : Measure ℝ).prod volume).restrict (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
          conv_lhs => lhs; rw [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
          exact Measure.prod_restrict Set.univ (Set.Ioi (0 : ℝ))
        rw [hmeas_prod]
        refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioi) fun p hp ↦ ?_
        have ht0 : 0 < p.2 := hp.2
        dsimp [g]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.ofReal_re,
          Complex.norm_exp]
        have hre : (-((ε : ℂ) - Complex.I * (p.1 : ℂ)) * (p.2 : ℂ)).re = -ε * p.2 := by
          simp [mul_comm]
        rw [hre]
        ring_nf
        exact le_rfl
    have hfub := MeasureTheory.integral_integral_swap (f := fun x t ↦ g (x, t)) hg_int
    have hlhs : (∫ x : ℝ, ∫ t : ℝ in Set.Ioi 0, g (x, t)) =
        ((Real.Gamma (-lam) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (lam : ℂ) * Real.pi / 2) *
          (∫ x : ℝ, xPlusIEps (lam : ℂ) ε x * (FourierTransform.fourier φ) x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [g]
      rw [integral_mul_const, laplace_xPlusIEps hlam1 hε x]
      ring
    have hrhs : (∫ t : ℝ in Set.Ioi 0, ∫ x : ℝ, g (x, t)) =
        ∫ t : ℝ in Set.Ioi 0,
          ((t : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) * Complex.exp (-(ε : ℂ) * (t : ℂ)) *
            φ (t / (2 * Real.pi)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      dsimp [g]
      have hsplit_exp : ∀ x : ℝ,
          ((t : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) *
              Complex.exp (-((ε : ℂ) - Complex.I * (x : ℂ)) * (t : ℂ)) *
              (FourierTransform.fourier φ) x =
            (((t : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) * Complex.exp (-(ε : ℂ) * (t : ℂ))) *
              (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) *
                ((t / (2 * Real.pi) : ℝ) : ℂ)) * (FourierTransform.fourier φ) x) := by
        intro x
        have hexp_eq : Complex.exp (-((ε : ℂ) - Complex.I * (x : ℂ)) * (t : ℂ)) =
            Complex.exp (-(ε : ℂ) * (t : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) *
                ((t / (2 * Real.pi) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1
          have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          push_cast; field_simp; ring
        rw [hexp_eq]; ring
      simp_rw [hsplit_exp]
      rw [integral_const_mul]
      congr 1
      have hfinv_s : FourierTransform.fourierInv (FourierTransform.fourier φ) = φ :=
        FourierTransform.fourierInv_fourier_eq φ
      have hfinv := congrFun (congrArg DFunLike.coe hfinv_s) (t / (2 * Real.pi))
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hfinv
      refine Eq.trans ?_ hfinv
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]
      congr 2
      push_cast; ring
    let scale : ℝ → ℝ := fun ξ ↦ 2 * Real.pi * ξ
    have hscale_deriv : ∀ ξ ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt scale (2 * Real.pi) (Set.Ioi 0) ξ := fun ξ _ ↦ by
      have hd : HasDerivAt scale (2 * Real.pi) ξ := by
        simpa [scale] using (hasDerivAt_id ξ).const_mul (2 * Real.pi)
      exact hd.hasDerivWithinAt
    have hscale_bij : Set.BijOn scale (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
      refine ⟨fun ξ hξ ↦ mul_pos (by positivity) hξ,
        fun ξ₁ _ ξ₂ _ h ↦ mul_left_cancel₀ (by positivity) h,
        fun t ht ↦ ⟨t / (2 * Real.pi), div_pos ht (by positivity), ?_⟩⟩
      dsimp [scale]; field_simp
    let H : ℝ → ℂ := fun t ↦
      ((t : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) * Complex.exp (-(ε : ℂ) * (t : ℂ)) *
        φ (t / (2 * Real.pi))
    have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hscale_deriv hscale_bij.injOn H
    rw [hscale_bij.image_eq] at himg
    have hH_eq : (∫ ξ : ℝ in Set.Ioi 0, |2 * Real.pi| • H (scale ξ)) =
        (((2 * Real.pi) ^ (-lam) : ℝ) : ℂ) *
          (∫ ξ : ℝ in Set.Ioi 0,
            ((ξ : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) *
              Complex.exp (-((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ)) * φ ξ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
      have hξ0 : 0 < ξ := hξ
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [abs_of_pos h2pi_pos, Complex.real_smul]
      dsimp [H, scale]
      have hdiv_cancel : 2 * Real.pi * ξ / (2 * Real.pi) = ξ := by field_simp
      rw [hdiv_cancel, ← Complex.ofReal_cpow (mul_nonneg h2pi_pos.le hξ0.le) (-lam - 1),
        ← Complex.ofReal_cpow hξ0.le (-lam - 1), Real.mul_rpow h2pi_pos.le hξ0.le]
      have hpow_2pi : (2 * Real.pi) * (2 * Real.pi) ^ (-lam - 1) = (2 * Real.pi) ^ (-lam) := by
        conv_lhs => lhs; rw [← Real.rpow_one (2 * Real.pi)]
        rw [← Real.rpow_add h2pi_pos]; congr 1; ring
      have hexp_eq : Complex.exp (-(ε : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ)) =
          Complex.exp (-((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp_eq]
      calc
        ((2 * Real.pi : ℝ) : ℂ) *
            ((((2 * Real.pi) ^ (-lam - 1) * ξ ^ (-lam - 1) : ℝ) : ℂ) *
              Complex.exp (-((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ)) * φ ξ)
            = (((2 * Real.pi) * (2 * Real.pi) ^ (-lam - 1) : ℝ) : ℂ) *
                (((ξ ^ (-lam - 1) : ℝ) : ℂ) *
                  Complex.exp (-((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ)) * φ ξ) := by
              push_cast; ring
        _ = (((2 * Real.pi) ^ (-lam) : ℝ) : ℂ) *
              (((ξ ^ (-lam - 1) : ℝ) : ℂ) *
                Complex.exp (-((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ)) * φ ξ) := by
              rw [hpow_2pi]
    have hcombine := hlhs.symm.trans (hfub.trans (hrhs.trans (himg.trans hH_eq)))
    have hcoeff_inv :
        (((Real.Gamma (-lam) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (lam : ℂ) * Real.pi / 2))⁻¹ *
          (((2 * Real.pi) ^ (-lam) : ℝ) : ℂ) =
        (((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2) := by
      rw [mul_inv, ← Complex.exp_neg, Complex.ofReal_div]
      have hneg_exp : -(-Complex.I * (lam : ℂ) * Real.pi / 2) =
          Complex.I * (lam : ℂ) * Real.pi / 2 := by ring
      rw [hneg_exp]; ring
    calc
      (∫ x : ℝ, xPlusIEps (lam : ℂ) ε x * (FourierTransform.fourier φ) x)
          = (((Real.Gamma (-lam) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (lam : ℂ) * Real.pi / 2))⁻¹ *
              ((((Real.Gamma (-lam) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (lam : ℂ) * Real.pi / 2)) *
                (∫ x : ℝ, xPlusIEps (lam : ℂ) ε x * (FourierTransform.fourier φ) x)) := by
              rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hGamma_ne hexp_ne), one_mul]
      _ = (((Real.Gamma (-lam) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (lam : ℂ) * Real.pi / 2))⁻¹ *
            ((((2 * Real.pi) ^ (-lam) : ℝ) : ℂ) *
              (∫ ξ : ℝ in Set.Ioi 0,
                ((ξ : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) *
                  Complex.exp (-((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ)) * φ ξ)) := by
            rw [hcombine]
      _ = (((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2) *
            (∫ ξ : ℝ in Set.Ioi 0,
              ((ξ : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) *
                Complex.exp (-((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ)) * φ ξ) := by
            rw [← mul_assoc, hcoeff_inv]
  have hlim2 : Tendsto
      (fun ε : ℝ ↦
        (((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2) *
          (∫ ξ : ℝ in Set.Ioi 0,
            ((ξ : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) *
              Complex.exp (-((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ)) * φ ξ))
      (𝓝[>] 0)
      (𝓝 ((((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2) *
        xiPlusTempered (μ := ((-lam - 1 : ℝ) : ℂ)) (by simp; linarith) φ)) := by
    refine tendsto_const_nhds.mul ?_
    rw [xiPlusTempered_def, temperedOfPolyLocInt_apply]
    have hsplit : (∫ ξ : ℝ, φ ξ * xiPlusFun ((-lam - 1 : ℝ) : ℂ) ξ) =
        ∫ ξ : ℝ in Set.Ioi 0, ((ξ : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) * φ ξ := by
      have hint_all := integrable_schwartz_mul_of_isPolyLocInt
        (isPolyLocInt_xiPlusFun (μ := ((-lam - 1 : ℝ) : ℂ)) (by simp; linarith)) φ
      rw [← integral_add_compl measurableSet_Ioi
        (hint_all.congr (Filter.Eventually.of_forall fun ξ ↦ by simp [mul_comm]))]
      · have hcompl0 :
            (∫ ξ : ℝ in (Set.Ioi 0)ᶜ, φ ξ * xiPlusFun ((-lam - 1 : ℝ) : ℂ) ξ) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
          have hnot : ¬ (0 < ξ) := hξ
          simp [xiPlusFun_def, hnot]
        rw [hcompl0, add_zero]
        refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
        have hξ0 : 0 < ξ := hξ
        simp [xiPlusFun_def, hξ0, mul_comm]
    rw [hsplit]
    let bound : ℝ → ℝ := fun ξ ↦ ξ ^ (-lam - 1) * ‖φ ξ‖
    have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
      have hint_all := (integrable_schwartz_mul_of_isPolyLocInt
        (isPolyLocInt_xiPlusFun (μ := ((-lam - 1 : ℝ) : ℂ)) (by simp; linarith)) φ).norm
      refine hint_all.integrableOn.mono'
        (((continuous_id.measurable.pow_const _).mul
          φ.continuous.norm.measurable).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ ↦ ?_
      have hξ0 : 0 < ξ := hξ
      dsimp [bound]
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hξ0.le _) (norm_nonneg _)),
        norm_mul, mul_comm]
      simp only [xiPlusFun_def, hξ0, ↓reduceIte, Complex.norm_cpow_eq_rpow_re_of_pos hξ0,
        Complex.ofReal_re, mul_comm]
      exact le_rfl
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact ((((continuous_ofReal.measurable.pow_const _).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul continuous_ofReal.measurable))).mul
        φ.continuous.measurable)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ ↦ ?_
      have hξ0 : 0 < ξ := hξ
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξ0, Complex.ofReal_re,
        Complex.norm_exp]
      have hre : (-((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ)).re = -(2 * Real.pi * ε) * ξ := by
        simp
      rw [hre]
      dsimp [bound]
      have hpos_prod : 0 < (2 * Real.pi * ε) * ξ :=
        mul_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) hε) hξ0
      have hexp1 : Real.exp (-(2 * Real.pi * ε) * ξ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (Real.rpow_nonneg hξ0.le _) hexp1) (norm_nonneg _)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ _ ↦ ?_
      have hlim_exp : Tendsto
          (fun ε : ℝ ↦ Complex.exp (-((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ)))
          (𝓝[>] 0) (𝓝 1) := by
        have h1 : Continuous (fun ε : ℝ ↦ -(2 * Real.pi * ε) * ξ) := by fun_prop
        have hr : Tendsto (fun ε : ℝ ↦ -(2 * Real.pi * ε) * ξ) (𝓝[>] 0) (𝓝 0) := by
          convert h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
          ring
        have h0 : Tendsto (fun ε : ℝ ↦ -((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ))
            (𝓝[>] 0) (𝓝 0) := by
          have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
          simp only [Function.comp_def, Complex.ofReal_zero] at hc
          refine hc.congr fun ε ↦ ?_
          push_cast; ring
        have he := Complex.continuous_exp.continuousAt.tendsto.comp h0
        simp only [Function.comp_def, Complex.exp_zero] at he
        exact he
      simpa using ((tendsto_const_nhds.mul hlim_exp).mul tendsto_const_nhds)
  have hlim1' : Tendsto
      (fun ε : ℝ ↦
        (((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2) *
          (∫ ξ : ℝ in Set.Ioi 0,
            ((ξ : ℂ) ^ ((-lam - 1 : ℝ) : ℂ)) *
              Complex.exp (-((2 * Real.pi * ε : ℝ) : ℂ) * (ξ : ℂ)) * φ ξ))
      (𝓝[>] 0)
      (𝓝 (xPlusI0Tempered lam (FourierTransform.fourier φ))) := by
    refine hlim1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h_eps_eq ε hε
  exact tendsto_nhds_unique hlim1' hlim2

/-- Boundary case `λ = -1`: `\mathcal{F}((x + i0)^{-1}) = -2\pi i H(\xi)` where
`H(\xi) = \xi_+^0` is the Heaviside step function. -/
private theorem fourier_xPlusI0Tempered_neg_one :
    FourierTransform.fourier (xPlusI0Tempered (-1)) =
      ((((2 * Real.pi) ^ (-(-1 : ℝ)) / Real.Gamma (-(-1 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-1 : ℝ) : ℂ) * Real.pi / 2)) •
        xiPlusTempered (μ := ((-(-1 : ℝ) - 1 : ℝ) : ℂ)) (by simp) := by
  ext φ
  rw [TemperedDistribution.fourier_apply, smul_apply, smul_eq_mul]
  let ψ : 𝓢(ℝ, ℂ) := FourierTransform.fourier φ
  have hlhs_lim : Tendsto (fun h : ℝ ↦ xPlusI0Tempered (h - 1) ψ) (𝓝[>] 0)
      (𝓝 (xPlusI0Tempered (-1) ψ)) := by
    rw [xPlusI0Tempered_neg_one, TemperedDistribution.lineDerivOp_apply_apply,
      xPlusI0LogTempered_def, temperedOfPolyLocInt_apply]
    let C0 : ℝ := Real.exp (Real.pi / 2)
    let bound : ℝ → ℝ := fun x ↦
      (C0 * (Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x) *
        (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x)) * ‖(-∂_{(1 : ℝ)} ψ) x‖
    have hbound_int : Integrable bound volume := by
      have hbr_cont : Continuous (japaneseBracket : ℝ → ℝ) := continuous_japaneseBracket
      have hpoly : IsPolyLocInt
          (fun x : ℝ ↦
            (((C0 * (Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x) *
              (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x) : ℝ) : ℂ))) := by
        have hmeas : AEStronglyMeasurable
            (fun x : ℝ ↦
              (((C0 * (Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x) *
                (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x) : ℝ) : ℂ))) volume :=
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_const.mul
              ((measurable_const.add
                (measurable_const.mul (continuous_abs.measurable.pow_const _))).add
                hbr_cont.measurable)).mul
              ((continuous_abs.measurable.pow_const _).add
                hbr_cont.measurable))).aestronglyMeasurable
        obtain ⟨N1, hN1⟩ := integrable_poly_rpow_of_gt_neg_one
          (by norm_num : -(1 : ℝ) < -(3 / 4 : ℝ))
        obtain ⟨N2, hN2⟩ := integrable_poly_rpow_of_gt_neg_one
          (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))
        obtain ⟨N3, hN3⟩ := integrable_poly_rpow_of_gt_neg_one
          (by norm_num : -(1 : ℝ) < -(1 / 4 : ℝ))
        let M : ℕ := max (max N1 N2) (max N3 2) + 2
        have hterm_nn_all : ∀ x : ℝ,
            0 ≤ C0 * (Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x) *
              (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x) := fun x ↦ by
          have hC0 : 0 ≤ C0 := Real.exp_nonneg _
          have h1 : 0 ≤ Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x := by
            have := Real.pi_pos
            have := Real.rpow_nonneg (abs_nonneg x) (-(1 / 4 : ℝ))
            have := japaneseBracket_pos x
            linarith
          have h2 : 0 ≤ |x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x :=
            add_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (japaneseBracket_pos x).le
          exact mul_nonneg (mul_nonneg hC0 h1) h2
        refine ⟨hmeas, M, ?_⟩
        have hcomp := integrableOn_abs_rpow_compl_Icc (β := -2) (by norm_num)
        have hterm4 : Integrable
            (fun x : ℝ ↦ if |x| ≤ 1 then (1 : ℝ) else |x| ^ (-2 : ℝ)) volume := by
          rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
          refine IntegrableOn.union ?_ ?_
          · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).congr_fun
              (fun x hx ↦ by simp [abs_le.mpr hx]) measurableSet_Icc
          · refine hcomp.congr_fun (fun x hx ↦ ?_) measurableSet_Icc.compl
            have hx1 : ¬ (|x| ≤ 1) := fun hle ↦ hx (abs_le.mp hle)
            simp [hx1]
        have hbase : Integrable
            (fun x : ℝ ↦
              C0 * (Real.pi + 2 + 2) *
                (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (-(N1 : ℝ)) +
                 |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (-(N2 : ℝ)) +
                 |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (-(N3 : ℝ)) +
                 (if |x| ≤ 1 then (1 : ℝ) else |x| ^ (-2 : ℝ)))) volume := by
          have hsum := ((hN1.add hN2).add (hN3.add hterm4)).const_mul (C0 * (Real.pi + 2 + 2))
          refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only [Pi.add_apply]; ring
        refine hbase.mono' ((Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul
            ((measurable_const.add
              (measurable_const.mul (continuous_abs.measurable.pow_const _))).add
              hbr_cont.measurable)).mul
            ((continuous_abs.measurable.pow_const _).add
              hbr_cont.measurable))).aestronglyMeasurable.norm.mul
          ((hbr_cont.rpow_const fun _ ↦ Or.inl (japaneseBracket_pos _).ne').aestronglyMeasurable))
          (Filter.Eventually.of_forall fun x ↦ ?_)
        have hbr1 : 1 ≤ japaneseBracket x := one_le_japaneseBracket x
        have hbr_pos : 0 < japaneseBracket x := japaneseBracket_pos x
        have hbr_ge_abs : |x| ≤ japaneseBracket x := by
          simpa [Real.norm_eq_abs] using norm_le_japaneseBracket x
        have hterm_nn : 0 ≤ C0 * (Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x) *
            (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x) := hterm_nn_all x
        simp only [Complex.norm_real, Real.norm_of_nonneg hterm_nn]
        rw [Real.norm_of_nonneg (mul_nonneg hterm_nn (Real.rpow_nonneg hbr_pos.le _))]
        have hM1 : (N1 : ℝ) + 2 ≤ M := by
          have : N1 + 2 ≤ M := Nat.add_le_add_right (le_trans (le_max_left _ _) (le_max_left _ _)) 2
          exact_mod_cast this
        have hM2 : (N2 : ℝ) + 2 ≤ M := by
          have : N2 + 2 ≤ M :=
            Nat.add_le_add_right (le_trans (le_max_right _ _) (le_max_left _ _)) 2
          exact_mod_cast this
        have hM3 : (N3 : ℝ) + 2 ≤ M := by
          have : N3 + 2 ≤ M :=
            Nat.add_le_add_right (le_trans (le_max_left _ _) (le_max_right _ _)) 2
          exact_mod_cast this
        have hM4 : (4 : ℝ) ≤ M := by
          have : 4 ≤ M := Nat.add_le_add_right (le_trans (le_max_right _ _) (le_max_right _ _)) 2
          exact_mod_cast this
        by_cases hx0 : x = 0
        · subst hx0
          simp only [abs_zero, Real.zero_rpow (by norm_num : (-(1 / 4 : ℝ)) ≠ 0),
            Real.zero_rpow (by norm_num : (-(1 / 2 : ℝ)) ≠ 0),
            Real.zero_rpow (by norm_num : (-(3 / 4 : ℝ)) ≠ 0),
            mul_zero, add_zero, zero_add, zero_mul,
            show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
          have hbr_le1 : japaneseBracket (0 : ℝ) ≤ 1 := by simp [japaneseBracket_def]
          have hbr_eq1 : japaneseBracket (0 : ℝ) = 1 := le_antisymm hbr_le1 hbr1
          simp only [hbr_eq1, Real.one_rpow, mul_one]
          have hpi_le : Real.pi ≤ Real.pi + 2 + 2 := by linarith
          have hC0_nn : 0 ≤ C0 := Real.exp_nonneg _
          nlinarith
        · have habs_pos : 0 < |x| := abs_pos.mpr hx0
          have h1 : |x| ^ (-(1 / 4 : ℝ)) * |x| ^ (-(1 / 2 : ℝ)) = |x| ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_add habs_pos]; congr 1; ring
          have h2 : |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ≤
              |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg habs_pos.le _)
            conv_lhs => rw [← Real.rpow_one (japaneseBracket x)]
            exact Real.rpow_le_rpow_of_exponent_le hbr1 (by norm_num)
          have h3 : japaneseBracket x * |x| ^ (-(1 / 2 : ℝ)) ≤
              |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) := by
            rw [mul_comm (japaneseBracket x)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg habs_pos.le _)
            conv_lhs => rw [← Real.rpow_one (japaneseBracket x)]
            exact Real.rpow_le_rpow_of_exponent_le hbr1 (by norm_num)
          have h4 : japaneseBracket x * japaneseBracket x ≤ japaneseBracket x ^ (2 : ℝ) := by
            rw [Real.rpow_two, sq]
          have hprod_le : (Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x) *
              (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x) ≤
              (Real.pi + 2 + 2) *
                (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                 |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                 |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                 japaneseBracket x ^ (2 : ℝ)) := by
            have hbr_ge1_a :
                |x| ^ (-(3 / 4 : ℝ)) ≤ |x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) :=
              le_mul_of_one_le_right (Real.rpow_nonneg habs_pos.le _)
                (Real.one_le_rpow hbr1 (by norm_num))
            have hbr_ge1_b :
                |x| ^ (-(1 / 2 : ℝ)) ≤ |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) :=
              le_mul_of_one_le_right (Real.rpow_nonneg habs_pos.le _)
                (Real.one_le_rpow hbr1 (by norm_num))
            have hbr_ge1_c : japaneseBracket x ≤ japaneseBracket x ^ (2 : ℝ) := by
              conv_lhs => rw [← Real.rpow_one (japaneseBracket x)]
              exact Real.rpow_le_rpow_of_exponent_le hbr1 (by norm_num)
            have h1' : 2 * (|x| ^ (-(1 / 4 : ℝ)) * |x| ^ (-(1 / 2 : ℝ))) ≤
                2 * (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ)) := by
              rw [h1]
              exact mul_le_mul_of_nonneg_left hbr_ge1_a (by norm_num)
            have h2' : 2 * (|x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x) ≤
                2 * (|x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (by norm_num)
            have hpi1 : Real.pi * |x| ^ (-(1 / 2 : ℝ)) ≤
                Real.pi * |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hbr_ge1_b Real.pi_pos.le
            have hpi2 : Real.pi * japaneseBracket x ≤
                Real.pi * japaneseBracket x ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_left hbr_ge1_c Real.pi_pos.le
            have hq1_nn : 0 ≤ |x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) :=
              mul_nonneg (Real.rpow_nonneg habs_pos.le _) (Real.rpow_nonneg hbr_pos.le _)
            have hq2_nn : 0 ≤ |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) :=
              mul_nonneg (Real.rpow_nonneg habs_pos.le _) (Real.rpow_nonneg hbr_pos.le _)
            have hq3_nn : 0 ≤ |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) :=
              mul_nonneg (Real.rpow_nonneg habs_pos.le _) (Real.rpow_nonneg hbr_pos.le _)
            have hq4_nn : 0 ≤ japaneseBracket x ^ (2 : ℝ) := Real.rpow_nonneg hbr_pos.le _
            calc
              (Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x) *
                  (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x)
                  = Real.pi * |x| ^ (-(1 / 2 : ℝ)) + Real.pi * japaneseBracket x +
                      2 * (|x| ^ (-(1 / 4 : ℝ)) * |x| ^ (-(1 / 2 : ℝ))) +
                      2 * (|x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x) +
                      japaneseBracket x * |x| ^ (-(1 / 2 : ℝ)) +
                      japaneseBracket x * japaneseBracket x := by ring
              _ ≤ Real.pi * |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                    Real.pi * japaneseBracket x ^ (2 : ℝ) +
                    2 * (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ)) +
                    2 * (|x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ)) +
                    |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                    japaneseBracket x ^ (2 : ℝ) := by
                  exact add_le_add (add_le_add (add_le_add (add_le_add
                    (add_le_add hpi1 hpi2) h1') h2') h3) h4
              _ ≤ (Real.pi + 2 + 2) *
                    (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                     |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                     |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                     japaneseBracket x ^ (2 : ℝ)) := by
                  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
                  have h_expand : (Real.pi + 2 + 2) *
                      (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                       |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                       |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                       japaneseBracket x ^ (2 : ℝ)) =
                      Real.pi * |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                      Real.pi * japaneseBracket x ^ (2 : ℝ) +
                      2 * (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ)) +
                      2 * (|x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ)) +
                      |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                      japaneseBracket x ^ (2 : ℝ) +
                      (Real.pi * (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ)) +
                       Real.pi * (|x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ)) +
                       2 * (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ)) +
                       3 * (|x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ)) +
                       2 * (|x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ)) +
                       3 * japaneseBracket x ^ (2 : ℝ)) := by ring
                  rw [h_expand]
                  nlinarith
          have hbr_M1 : japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) ≤ japaneseBracket x ^ (-(N1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hbr1 (by linarith)
          have hbr_M2 : japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) ≤ japaneseBracket x ^ (-(N2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hbr1 (by linarith)
          have hbr_M3 : japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) ≤ japaneseBracket x ^ (-(N3 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hbr1 (by linarith)
          have hbr_M4 : japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) ≤
              if |x| ≤ 1 then (1 : ℝ) else |x| ^ (-2 : ℝ) := by
            split_ifs with hx1
            · exact Real.rpow_le_one_of_one_le_of_nonpos hbr1 (by linarith)
            · push Not at hx1
              calc
                japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) ≤ |x| ^ ((2 : ℝ) - (M : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos habs_pos hbr_ge_abs (by linarith)
                _ ≤ |x| ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
          have hdist :
              (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
               |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
               |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
               japaneseBracket x ^ (2 : ℝ)) * japaneseBracket x ^ (-(M : ℝ)) =
              |x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) +
              |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) +
              |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) +
              japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) := by
            have hbr_add : japaneseBracket x ^ (2 : ℝ) * japaneseBracket x ^ (-(M : ℝ)) =
                japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) := by
              rw [← Real.rpow_add hbr_pos]; rfl
            calc
              _ = |x| ^ (-(3 / 4 : ℝ)) *
                    (japaneseBracket x ^ (2 : ℝ) * japaneseBracket x ^ (-(M : ℝ))) +
                  |x| ^ (-(1 / 2 : ℝ)) *
                    (japaneseBracket x ^ (2 : ℝ) * japaneseBracket x ^ (-(M : ℝ))) +
                  |x| ^ (-(1 / 4 : ℝ)) *
                    (japaneseBracket x ^ (2 : ℝ) * japaneseBracket x ^ (-(M : ℝ))) +
                  (japaneseBracket x ^ (2 : ℝ) * japaneseBracket x ^ (-(M : ℝ))) := by ring
              _ = _ := by rw [hbr_add]
          calc
            C0 * (Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x) *
                (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x) * japaneseBracket x ^ (-(M : ℝ))
                = C0 * ((Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x) *
                    (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x)) *
                    japaneseBracket x ^ (-(M : ℝ)) := by ring
            _ ≤ C0 * ((Real.pi + 2 + 2) *
                    (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                     |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                     |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                     japaneseBracket x ^ (2 : ℝ))) * japaneseBracket x ^ (-(M : ℝ)) := by
                  gcongr
            _ = C0 * (Real.pi + 2 + 2) *
                  ((|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                    |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                    |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (2 : ℝ) +
                    japaneseBracket x ^ (2 : ℝ)) * japaneseBracket x ^ (-(M : ℝ))) := by ring
            _ = C0 * (Real.pi + 2 + 2) *
                  (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) +
                   |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) +
                   |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ ((2 : ℝ) - (M : ℝ)) +
                   japaneseBracket x ^ ((2 : ℝ) - (M : ℝ))) := by rw [hdist]
            _ ≤ C0 * (Real.pi + 2 + 2) *
                  (|x| ^ (-(3 / 4 : ℝ)) * japaneseBracket x ^ (-(N1 : ℝ)) +
                   |x| ^ (-(1 / 2 : ℝ)) * japaneseBracket x ^ (-(N2 : ℝ)) +
                   |x| ^ (-(1 / 4 : ℝ)) * japaneseBracket x ^ (-(N3 : ℝ)) +
                   (if |x| ≤ 1 then (1 : ℝ) else |x| ^ (-2 : ℝ))) := by
                  have hC0_nn : 0 ≤ C0 := Real.exp_nonneg _
                  have hpi_nn : 0 ≤ Real.pi + 2 + 2 := by linarith [Real.pi_pos]
                  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0_nn hpi_nn)
                  gcongr
      refine (integrable_schwartz_mul_of_isPolyLocInt hpoly (-∂_{(1 : ℝ)} ψ)).norm.congr
        (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [bound]
      have hterm_nn : 0 ≤ C0 * (Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x) *
          (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x) := by
        have hC0 : 0 ≤ C0 := Real.exp_nonneg _
        have h1 : 0 ≤ Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x := by
          have := Real.pi_pos
          have := Real.rpow_nonneg (abs_nonneg x) (-(1 / 4 : ℝ))
          have := japaneseBracket_pos x
          linarith
        have h2 : 0 ≤ |x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x :=
          add_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (japaneseBracket_pos x).le
        exact mul_nonneg (mul_nonneg hC0 h1) h2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hterm_nn, mul_comm]
    have h0_van : ∫ x : ℝ, (-∂_{(1 : ℝ)} ψ) x * (1 : ℂ) = 0 := by
      have hderiv_int : ∫ x : ℝ, (∂_{(1 : ℝ)} ψ) x = 0 := by
        have hint_ψ : Integrable (fun x : ℝ ↦ (∂_{(1 : ℝ)} ψ) x) volume :=
          (∂_{(1 : ℝ)} ψ).integrable
        have hlim_pos : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(n : ℝ), (∂_{(1 : ℝ)} ψ) x)
            atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), (∂_{(1 : ℝ)} ψ) x)) :=
          intervalIntegral_tendsto_integral_Ioi 0 hint_ψ.integrableOn tendsto_natCast_atTop_atTop
        have hlim_neg : Tendsto (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..0, (∂_{(1 : ℝ)} ψ) x)
            atTop (𝓝 (∫ x in Set.Iic (0 : ℝ), (∂_{(1 : ℝ)} ψ) x)) :=
          intervalIntegral_tendsto_integral_Iic 0 hint_ψ.integrableOn
            (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        have hftc_pos : ∀ n : ℕ, (∫ x in (0 : ℝ)..(n : ℝ), (∂_{(1 : ℝ)} ψ) x) = ψ n - ψ 0 := fun n ↦
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ ↦ by
              rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
              exact ψ.differentiableAt.hasFDerivAt.hasDerivAt)
            (hint_ψ.intervalIntegrable (a := 0) (b := n))
        have hftc_neg : ∀ n : ℕ, (∫ x in (-(n : ℝ))..0, (∂_{(1 : ℝ)} ψ) x) = ψ 0 - ψ (-(n : ℝ)) :=
          fun n ↦
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ ↦ by
              rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
              exact ψ.differentiableAt.hasFDerivAt.hasDerivAt)
            (hint_ψ.intervalIntegrable (a := -(n : ℝ)) (b := 0))
        obtain ⟨C_ψ, hC_ψ⟩ := ψ.decay' 1 0
        have hψ_lim : ∀ (u : ℕ → ℝ), Tendsto (fun n ↦ |u n|) atTop atTop →
            Tendsto (fun n ↦ ψ (u n)) atTop (𝓝 0) := fun u hu ↦ by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hdom : Tendsto (fun n : ℕ ↦ C_ψ * |u n|⁻¹) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := C_ψ)).mul hu.inv_tendsto_atTop
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          filter_upwards [hu.eventually (Filter.eventually_gt_atTop 0)] with n habs
          have h1 := hC_ψ (u n)
          simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_one] at h1
          rw [mul_comm, ← le_div_iff₀ habs] at h1
          rwa [div_eq_mul_inv] at h1
        have hψ_atTop : Tendsto (fun n : ℕ ↦ ψ (n : ℝ)) atTop (𝓝 0) :=
          hψ_lim (fun n ↦ (n : ℝ)) (by
            convert tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop using 1
            ext n; simp)
        have hψ_atBot : Tendsto (fun n : ℕ ↦ ψ (-(n : ℝ))) atTop (𝓝 0) :=
          hψ_lim (fun n ↦ -(n : ℝ)) (by
            convert tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop using 1
            ext n; simp)
        have hpos_eq : (∫ x in Set.Ioi (0 : ℝ), (∂_{(1 : ℝ)} ψ) x) = -ψ 0 := by
          have h1 : Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..(n : ℝ), (∂_{(1 : ℝ)} ψ) x)
              atTop (𝓝 (0 - ψ 0)) := by
            simp_rw [hftc_pos]; exact hψ_atTop.sub tendsto_const_nhds
          rw [zero_sub] at h1
          exact tendsto_nhds_unique hlim_pos h1
        have hneg_eq : (∫ x in Set.Iic (0 : ℝ), (∂_{(1 : ℝ)} ψ) x) = ψ 0 := by
          have h1 : Tendsto (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..0, (∂_{(1 : ℝ)} ψ) x)
              atTop (𝓝 (ψ 0 - 0)) := by
            simp_rw [hftc_neg]; exact tendsto_const_nhds.sub hψ_atBot
          rw [sub_zero] at h1
          exact tendsto_nhds_unique hlim_neg h1
        rw [← integral_add_compl measurableSet_Iic hint_ψ, Set.compl_Iic, hneg_eq, hpos_eq,
          add_neg_cancel]
      have heq : (∫ x : ℝ, (-∂_{(1 : ℝ)} ψ) x * (1 : ℂ)) = -(∫ x : ℝ, (∂_{(1 : ℝ)} ψ) x) := by
        rw [← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp
      rw [heq, hderiv_int, neg_zero]
    have h_rew : ∀ h : ℝ, 0 < h →
        xPlusI0Tempered (h - 1) ψ =
          ∫ x : ℝ, (-∂_{(1 : ℝ)} ψ) x * ((xPlusI0Fun (h : ℂ) x - 1) / (h : ℂ)) := by
      intro h hh
      have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      have hderiv := congrFun (congrArg DFunLike.coe (lineDerivOp_xPlusI0Tempered hh.ne')) ψ
      rw [TemperedDistribution.lineDerivOp_apply_apply, smul_apply, smul_eq_mul,
        xPlusI0Tempered_eq_of_neg_one_lt (by linarith : -1 < h),
        temperedOfPolyLocInt_apply] at hderiv
      have h1' : xPlusI0Tempered (h - 1) ψ =
          (h : ℂ)⁻¹ * (∫ x : ℝ, (-∂_{(1 : ℝ)} ψ) x * xPlusI0Fun (h : ℂ) x) := by
        rw [hderiv, ← mul_assoc, inv_mul_cancel₀ hh_ne, one_mul]
      rw [h1', ← integral_const_mul]
      have hsub0 : (∫ x : ℝ, (h : ℂ)⁻¹ * ((-∂_{(1 : ℝ)} ψ) x * xPlusI0Fun (h : ℂ) x)) =
          (∫ x : ℝ, (h : ℂ)⁻¹ * ((-∂_{(1 : ℝ)} ψ) x * xPlusI0Fun (h : ℂ) x)) -
            (h : ℂ)⁻¹ * (∫ x : ℝ, (-∂_{(1 : ℝ)} ψ) x * (1 : ℂ)) := by
        rw [h0_van, mul_zero, sub_zero]
      rw [hsub0, ← integral_const_mul]
      have hint1 : Integrable (fun x : ℝ ↦ (h : ℂ)⁻¹ * ((-∂_{(1 : ℝ)} ψ) x * xPlusI0Fun (h : ℂ) x))
          volume :=
        ((integrable_schwartz_mul_of_isPolyLocInt
          (isPolyLocInt_xPlusI0Fun (lam := (h : ℂ)) (by simpa using (show -1 < h by linarith)))
          (-∂_{(1 : ℝ)} ψ)).congr
            (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])).const_mul _
      have hint2 : Integrable (fun x : ℝ ↦ (h : ℂ)⁻¹ * ((-∂_{(1 : ℝ)} ψ) x * (1 : ℂ))) volume :=
        ((-∂_{(1 : ℝ)} ψ).integrable.mul_const (1 : ℂ)).const_mul _
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      ring
    have hlim_quot : Tendsto
        (fun h : ℝ ↦ ∫ x : ℝ, (-∂_{(1 : ℝ)} ψ) x * ((xPlusI0Fun (h : ℂ) x - 1) / (h : ℂ)))
        (𝓝[>] 0) (𝓝 (∫ x : ℝ, (-∂_{(1 : ℝ)} ψ) x * logXPlusI0Fun x)) := by
      refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
        have hpos : -1 < h := by linarith [hh.1]
        have h1 : Integrable
            (fun x : ℝ ↦ (-∂_{(1 : ℝ)} ψ) x * ((xPlusI0Fun (h : ℂ) x - 1) / (h : ℂ))) volume := by
          have ha : Integrable (fun x : ℝ ↦ (-∂_{(1 : ℝ)} ψ) x * xPlusI0Fun (h : ℂ) x) volume :=
            (integrable_schwartz_mul_of_isPolyLocInt
              (isPolyLocInt_xPlusI0Fun (lam := (h : ℂ)) (by simpa using hpos))
              (-∂_{(1 : ℝ)} ψ)).congr (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
          have hb : Integrable (fun x : ℝ ↦ (-∂_{(1 : ℝ)} ψ) x * (1 : ℂ)) volume :=
            (-∂_{(1 : ℝ)} ψ).integrable.mul_const _
          refine ((ha.sub hb).div_const (h : ℂ)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only [Pi.sub_apply]; ring
        exact h1.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
        have hae0 : ∀ᵐ x : ℝ, x ≠ 0 := ae_iff.mpr (by simp)
        filter_upwards [hae0] with x hx0
        dsimp [bound]
        rw [norm_mul, mul_comm (‖(-∂_{(1 : ℝ)} ψ) x‖)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have habs_pos : 0 < |x| := abs_pos.mpr hx0
        have hlog_le : |Real.log (|x|)| ≤ 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x := by
          by_cases hx1 : |x| ≤ 1
          · have hlog_neg : Real.log |x| ≤ 0 := Real.log_nonpos habs_pos.le hx1
            rw [abs_of_nonpos hlog_neg]
            have hlog_half : Real.log (|x| ^ (-(1 / 4 : ℝ))) ≤ |x| ^ (-(1 / 4 : ℝ)) / 2 := by
              have h1 := Real.log_le_sub_one_of_pos
                (div_pos (Real.rpow_pos_of_pos habs_pos (-(1 / 4 : ℝ))) (Real.exp_pos 1))
              rw [Real.log_div (Real.rpow_pos_of_pos habs_pos (-(1 / 4 : ℝ))).ne'
                (Real.exp_pos 1).ne', Real.log_exp] at h1
              have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
                have := Real.add_one_le_exp (1 : ℝ); linarith
              have hdiv_le : |x| ^ (-(1 / 4 : ℝ)) / Real.exp 1 ≤ |x| ^ (-(1 / 4 : ℝ)) / 2 :=
                div_le_div_of_nonneg_left (Real.rpow_nonneg habs_pos.le _) zero_lt_two hexp_ge2
              linarith
            rw [Real.log_rpow habs_pos] at hlog_half
            linarith [japaneseBracket_pos x]
          · push Not at hx1
            rw [abs_of_pos (Real.log_pos hx1)]
            have h1 := Real.log_le_sub_one_of_pos habs_pos
            have hbr_ge : |x| ≤ japaneseBracket x := by
              simpa [Real.norm_eq_abs] using norm_le_japaneseBracket x
            linarith [Real.rpow_nonneg habs_pos.le (-(1 / 4 : ℝ))]
        have hexp_half_le : Real.exp ((1 / 2 : ℝ) * |Real.log (|x|)|) ≤
            |x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x := by
          by_cases hx1 : |x| ≤ 1
          · rw [abs_of_nonpos (Real.log_nonpos habs_pos.le hx1)]
            have heq : Real.exp ((1 / 2 : ℝ) * -Real.log |x|) = |x| ^ (-(1 / 2 : ℝ)) := by
              rw [Real.rpow_def_of_pos habs_pos]; congr 1; ring
            rw [heq]; linarith [japaneseBracket_pos x]
          · push Not at hx1
            rw [abs_of_pos (Real.log_pos hx1)]
            have heq : Real.exp ((1 / 2 : ℝ) * Real.log |x|) = |x| ^ (1 / 2 : ℝ) := by
              rw [Real.rpow_def_of_pos habs_pos]; congr 1; ring
            rw [heq]
            have hle1 : |x| ^ (1 / 2 : ℝ) ≤ |x| := by
              conv_rhs => rw [← Real.rpow_one |x|]
              exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
            have hbr_ge : |x| ≤ japaneseBracket x := by
              simpa [Real.norm_eq_abs] using norm_le_japaneseBracket x
            linarith [Real.rpow_nonneg habs_pos.le (-(1 / 2 : ℝ))]
        let z : ℂ := logXPlusI0Fun x * (h : ℂ)
        have hrepr : xPlusI0Fun (h : ℂ) x = Complex.exp z := by
          dsimp only [z]
          rw [xPlusI0Fun_def, logXPlusI0Fun_def]
          rcases lt_or_gt_of_ne hx0 with hneg | hpos
          · have hnot : ¬ (0 < x) := not_lt.mpr hneg.le
            have hnx : 0 < -x := neg_pos.mpr hneg
            simp only [hnot, hneg, ↓reduceIte]
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnx.ne'),
              ← Complex.ofReal_log hnx.le, ← Complex.exp_add]
            congr 1; ring
          · simp only [hpos, ↓reduceIte]
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
              ← Complex.ofReal_log hpos.le]
        have hz_norm : ‖z‖ ≤ h * (Real.pi + |Real.log (|x|)|) := by
          dsimp [z]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.1.le, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ hh.1.le
          rw [logXPlusI0Fun_def]
          rcases lt_or_gt_of_ne hx0 with hneg | hpos
          · have hnot : ¬ (0 < x) := not_lt.mpr hneg.le
            simp only [hnot, hneg, ↓reduceIte, abs_of_neg hneg]
            calc
              ‖((Real.log (-x) : ℝ) : ℂ) + Complex.I * Real.pi‖
                  ≤ ‖((Real.log (-x) : ℝ) : ℂ)‖ + ‖Complex.I * Real.pi‖ := norm_add_le _ _
              _ = |Real.log (-x)| + Real.pi := by
                  simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
              _ = Real.pi + |Real.log (-x)| := by ring
          · simp only [hpos, ↓reduceIte, abs_of_pos hpos, Complex.norm_real, Real.norm_eq_abs]
            linarith [Real.pi_pos]
        have hexp_z_le : Real.exp ‖z‖ ≤ C0 * (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x) := by
          dsimp [C0]
          calc
            Real.exp ‖z‖ ≤ Real.exp (h * (Real.pi + |Real.log (|x|)|)) :=
              Real.exp_le_exp.mpr hz_norm
            _ ≤ Real.exp (Real.pi / 2 + (1 / 2 : ℝ) * |Real.log (|x|)|) := by
                  refine Real.exp_le_exp.mpr ?_
                  nlinarith [hh.1, hh.2, Real.pi_pos, abs_nonneg (Real.log |x|)]
            _ = Real.exp (Real.pi / 2) * Real.exp ((1 / 2 : ℝ) * |Real.log (|x|)|) :=
                  Real.exp_add _ _
            _ ≤ Real.exp (Real.pi / 2) * (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x) :=
                  mul_le_mul_of_nonneg_left hexp_half_le (Real.exp_nonneg _)
        rw [hrepr, norm_div, Complex.norm_real, Real.norm_of_nonneg hh.1.le,
          div_le_iff₀ hh.1]
        have hexp_bound : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
          have hftc : Complex.exp z - 1 =
              ∫ t in (0 : ℝ)..1, z * Complex.exp ((t : ℂ) * z) := by
            have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun t : ℝ ↦ Complex.exp ((t : ℂ) * z))
              (f' := fun t : ℝ ↦ z * Complex.exp ((t : ℂ) * z))
              (fun t _ ↦ by
                have hd1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
                  simpa using (Complex.ofRealCLM.hasDerivAt.mul_const z)
                simpa [mul_comm] using hd1.cexp)
              (Continuous.intervalIntegrable (by fun_prop) 0 1)
            simpa using h1.symm
          rw [hftc]
          have hbound_c : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
              ‖z * Complex.exp ((t : ℂ) * z)‖ ≤ ‖z‖ * Real.exp ‖z‖ := fun t ht ↦ by
            rw [Set.uIoc_of_le zero_le_one] at ht
            rw [norm_mul, Complex.norm_exp]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
            have hre_le : ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
            have hnorm_tz : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
              exact mul_le_of_le_one_left (norm_nonneg _) ht.2
            linarith
          have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_c
          simpa using hint_le
        calc
          ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := hexp_bound
          _ ≤ (h * (Real.pi + |Real.log (|x|)|)) *
                (C0 * (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x)) :=
              mul_le_mul hz_norm hexp_z_le (Real.exp_nonneg _)
                (mul_nonneg hh.1.le (by linarith [Real.pi_pos, abs_nonneg (Real.log |x|)]))
          _ ≤ (h * (Real.pi + (2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x))) *
                (C0 * (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x)) := by
              have hC0_nn : 0 ≤ C0 := Real.exp_nonneg _
              have hpow_nn : 0 ≤ |x| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg habs_pos.le _
              have hbr_nn : 0 ≤ japaneseBracket x := (japaneseBracket_pos x).le
              have hr_nn : 0 ≤ |x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x := add_nonneg hpow_nn hbr_nn
              gcongr
              exact hh.1.le
          _ = C0 * (Real.pi + 2 * |x| ^ (-(1 / 4 : ℝ)) + japaneseBracket x) *
                (|x| ^ (-(1 / 2 : ℝ)) + japaneseBracket x) * h := by ring
      · have hae0 : ∀ᵐ x : ℝ, x ≠ 0 := ae_iff.mpr (by simp)
        filter_upwards [hae0] with x hx0
        refine tendsto_const_nhds.mul ?_
        have h0val : xPlusI0Fun (0 : ℂ) x = 1 := by
          rcases lt_or_gt_of_ne hx0 with hneg | hpos
          · have hnot : ¬ (0 < x) := not_lt.mpr hneg.le
            simp [xPlusI0Fun_def, hnot, hneg]
          · simp [xPlusI0Fun_def, hpos]
        have hderiv : HasDerivAt (fun h : ℝ ↦ xPlusI0Fun (h : ℂ) x)
            (logXPlusI0Fun x) 0 := by
          have heq : (fun h : ℝ ↦ xPlusI0Fun (h : ℂ) x) =
              fun h : ℝ ↦ Complex.exp (logXPlusI0Fun x * (h : ℂ)) := by
            ext h
            rw [xPlusI0Fun_def, logXPlusI0Fun_def]
            rcases lt_or_gt_of_ne hx0 with hneg | hpos
            · have hnot : ¬ (0 < x) := not_lt.mpr hneg.le
              have hnx : 0 < -x := neg_pos.mpr hneg
              simp only [hnot, hneg, ↓reduceIte]
              rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnx.ne'),
                ← Complex.ofReal_log hnx.le, ← Complex.exp_add]
              congr 1; ring
            · simp only [hpos, ↓reduceIte]
              rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
                ← Complex.ofReal_log hpos.le]
          rw [heq]
          have hd1 : HasDerivAt (fun h : ℝ ↦ logXPlusI0Fun x * (h : ℂ)) (logXPlusI0Fun x) 0 := by
            simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (logXPlusI0Fun x))
          simpa [mul_comm] using hd1.cexp
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
          (nhdsWithin_mono 0 (fun _ (hh' : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hh'))
        refine hslope.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h _
        rw [slope_def_module]
        simp only [sub_zero, Complex.ofReal_zero, Complex.ofReal_inv, h0val,
          Complex.real_smul, div_eq_inv_mul]
    refine hlim_quot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (h_rew h hh).symm
  have hrhs_lim : Tendsto
      (fun h : ℝ ↦
        (((2 * Real.pi) ^ (-(h - 1)) / Real.Gamma (-(h - 1)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((h - 1 : ℝ) : ℂ) * Real.pi / 2) *
          (∫ ξ : ℝ, φ ξ * xiPlusFun ((-(h - 1) - 1 : ℝ) : ℂ) ξ))
      (𝓝[>] 0)
      (𝓝 ((((2 * Real.pi) ^ (-(-1 : ℝ)) / Real.Gamma (-(-1 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-1 : ℝ) : ℂ) * Real.pi / 2) *
        xiPlusTempered (μ := ((-(-1 : ℝ) - 1 : ℝ) : ℂ)) (by simp) φ)) := by
    refine (Tendsto.mul ?_ ?_)
    · have hlin : Continuous (fun h : ℝ ↦ -(h - 1)) :=
        (continuous_id.sub continuous_const).neg
      have hGamma_cont : ContinuousAt Real.Gamma (-(0 - 1 : ℝ)) :=
        (Real.differentiableAt_Gamma fun m : ℕ ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
      have hcont : ContinuousAt (fun h : ℝ ↦
          (((2 * Real.pi) ^ (-(h - 1)) / Real.Gamma (-(h - 1)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((h - 1 : ℝ) : ℂ) * Real.pi / 2)) 0 := by
        refine (Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.div ?_ ?_ ?_)).mul (by fun_prop)
        · exact ((Real.continuous_const_rpow (by positivity : (2 * Real.pi : ℝ) ≠ 0)).comp
            hlin).continuousAt
        · exact ContinuousAt.comp (g := Real.Gamma) (f := fun h : ℝ ↦ -(h - 1))
            hGamma_cont hlin.continuousAt
        · norm_num [Real.Gamma_one]
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · rw [xiPlusTempered_def, temperedOfPolyLocInt_apply]
      let bound2 : ℝ → ℝ := fun ξ ↦
        ‖φ ξ‖ * (if |ξ| ≤ 1 then |ξ| ^ (-(1 / 2 : ℝ)) else 1)
      have hbound2_int : Integrable bound2 volume := by
        obtain ⟨N1, hN1⟩ := integrable_poly_rpow_of_gt_neg_one
          (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))
        have hpoly2 : IsPolyLocInt
            (fun ξ : ℝ ↦ (((if |ξ| ≤ 1 then |ξ| ^ (-(1 / 2 : ℝ)) else 1 : ℝ) : ℂ))) := by
          have hmeas2 : AEStronglyMeasurable
              (fun ξ : ℝ ↦ (((if |ξ| ≤ 1 then |ξ| ^ (-(1 / 2 : ℝ)) else 1 : ℝ) : ℂ))) volume :=
            (Complex.continuous_ofReal.measurable.comp
              (Measurable.ite (measurableSet_Iic.preimage continuous_abs.measurable)
                (continuous_abs.measurable.pow_const _) measurable_const)).aestronglyMeasurable
          have hbr_cont : Continuous (japaneseBracket : ℝ → ℝ) := continuous_japaneseBracket
          refine ⟨hmeas2, max N1 2, ?_⟩
          refine (hN1.add (integrable_japaneseBracket_rpow (E := ℝ)
            (by norm_num : (-2 : ℝ) < -(Module.finrank ℝ ℝ : ℝ)))).mono'
            (hmeas2.norm.mul
              ((hbr_cont.rpow_const fun _ ↦
                Or.inl (japaneseBracket_pos _).ne').aestronglyMeasurable))
            (Filter.Eventually.of_forall fun ξ ↦ ?_)
          have hbr1 : 1 ≤ japaneseBracket ξ := one_le_japaneseBracket ξ
          have hbr_pos : 0 < japaneseBracket ξ := japaneseBracket_pos ξ
          have hM1 : (N1 : ℝ) ≤ (max N1 2 : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
          have hM2 : (2 : ℝ) ≤ (max N1 2 : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
          have hnn : 0 ≤ (if |ξ| ≤ 1 then |ξ| ^ (-(1 / 2 : ℝ)) else 1) := by
            split_ifs <;> positivity
          have hprod_nn : 0 ≤ (if |ξ| ≤ 1 then |ξ| ^ (-(1 / 2 : ℝ)) else 1) *
              japaneseBracket ξ ^ (-((max N1 2 : ℕ) : ℝ)) :=
            mul_nonneg hnn (Real.rpow_nonneg hbr_pos.le _)
          simp only [Complex.norm_real, Real.norm_of_nonneg hnn]
          rw [Real.norm_of_nonneg hprod_nn]
          dsimp only [Pi.add_apply]
          split_ifs with hξ1
          · have hle : japaneseBracket ξ ^ (-((max N1 2 : ℕ) : ℝ)) ≤
                japaneseBracket ξ ^ (-(N1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hbr1 (neg_le_neg hM1)
            linarith [mul_le_mul_of_nonneg_left hle
                (Real.rpow_nonneg (abs_nonneg ξ) (-(1 / 2 : ℝ))),
              Real.rpow_nonneg (japaneseBracket_pos ξ).le (-2 : ℝ)]
          · have hle : japaneseBracket ξ ^ (-((max N1 2 : ℕ) : ℝ)) ≤
                japaneseBracket ξ ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbr1 (neg_le_neg hM2)
            rw [one_mul]
            linarith [mul_nonneg (Real.rpow_nonneg (abs_nonneg ξ) (-(1 / 2 : ℝ)))
              (Real.rpow_nonneg hbr_pos.le (-(N1 : ℝ)))]
        refine (integrable_schwartz_mul_of_isPolyLocInt hpoly2 φ).norm.congr
          (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp [bound2]
        have hnn : 0 ≤ (if |ξ| ≤ 1 then |ξ| ^ (-(1 / 2 : ℝ)) else 1) := by split_ifs <;> positivity
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, mul_comm]
      refine tendsto_integral_filter_of_dominated_convergence bound2 ?_ ?_ hbound2_int ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
        exact (φ.continuous.aestronglyMeasurable.mul
          (isPolyLocInt_xiPlusFun (μ := ((-(h - 1) - 1 : ℝ) : ℂ))
            (by simp; linarith [hh.2])).1)
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
        refine Filter.Eventually.of_forall fun ξ ↦ ?_
        dsimp [bound2]
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        by_cases hξ0 : 0 < ξ
        · have hexp_eq : -(h - 1) - 1 = -h := by ring
          simp only [xiPlusFun_def, hξ0, ↓reduceIte, hexp_eq,
            Complex.norm_cpow_eq_rpow_re_of_pos hξ0, Complex.ofReal_re, abs_of_pos hξ0]
          split_ifs with hξ1
          · exact Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by linarith [hh.2])
          · push Not at hξ1
            exact Real.rpow_le_one_of_one_le_of_nonpos hξ1.le (by linarith [hh.1])
        · simp only [xiPlusFun_def, hξ0, ↓reduceIte, norm_zero]
          split_ifs <;> positivity
      · refine Filter.Eventually.of_forall fun ξ ↦ ?_
        refine tendsto_const_nhds.mul ?_
        by_cases hξ0 : 0 < ξ
        · simp only [xiPlusFun_def, hξ0, ↓reduceIte]
          have heq : (fun h : ℝ ↦ ((ξ : ℂ) ^ ((-(h - 1) - 1 : ℝ) : ℂ))) =
              fun h : ℝ ↦ (((ξ ^ (-h) : ℝ) : ℂ)) := by
            ext h
            rw [Complex.ofReal_cpow hξ0.le (-h)]
            congr 1; push_cast; ring
          rw [heq]
          have h1 : Continuous (fun h : ℝ ↦ ξ ^ (-h)) :=
            (Real.continuous_const_rpow hξ0.ne').comp continuous_neg
          have h0 : Tendsto (fun h : ℝ ↦ ξ ^ (-h)) (𝓝[>] 0) (𝓝 (ξ ^ (-(0 : ℝ)))) :=
            h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rw [neg_zero, Real.rpow_zero] at h0
          have hlimC := Complex.continuous_ofReal.continuousAt.tendsto.comp h0
          have hpow0 : ((ξ : ℂ) ^ ((-(-1 : ℝ) - 1 : ℝ) : ℂ)) = (1 : ℂ) := by norm_num
          rw [hpow0]
          exact hlimC
        · simp [xiPlusFun_def, hξ0]
  have hlhs_lim' : Tendsto
      (fun h : ℝ ↦
        (((2 * Real.pi) ^ (-(h - 1)) / Real.Gamma (-(h - 1)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((h - 1 : ℝ) : ℂ) * Real.pi / 2) *
          (∫ ξ : ℝ, φ ξ * xiPlusFun ((-(h - 1) - 1 : ℝ) : ℂ) ξ))
      (𝓝[>] 0) (𝓝 (xPlusI0Tempered (-1) ψ)) := by
    refine hlhs_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with h hh
    have hfour := congrFun (congrArg DFunLike.coe
      (fourier_xPlusI0Tempered_of_neg_one_lt (lam := h - 1)
        (by linarith [hh.1]) (by linarith [hh.2]))) φ
    rw [TemperedDistribution.fourier_apply, smul_apply, smul_eq_mul, xiPlusTempered_def,
      temperedOfPolyLocInt_apply] at hfour
    exact hfour
  exact tendsto_nhds_unique hlhs_lim' hrhs_lim

/-- **Fourier transform of `(x + i0)^λ` for all `λ < 0`** (`Section 2`, line 251):
`\mathcal{F}((x + i0)^λ) = \frac{(2π)^{-λ}}{\Gamma(-λ)} e^{i λ π / 2} \xi_+^{-λ - 1}`
in `\mathcal{S}'(\mathbb{R}, \mathbb{C})`. -/
theorem fourier_xPlusI0Tempered {lam : ℝ} (hlam : lam < 0) :
    FourierTransform.fourier (xPlusI0Tempered lam) =
      ((((2 * Real.pi) ^ (-lam) / Real.Gamma (-lam) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lam : ℂ) * Real.pi / 2)) •
        xiPlusTempered (μ := ((-lam - 1 : ℝ) : ℂ))
          (by simp only [Complex.ofReal_re]; linarith) := by
  suffices h : ∀ (k : ℕ) (μ : ℝ) (hμ : μ < 0), Nat.floor (-μ) = k →
      FourierTransform.fourier (xPlusI0Tempered μ) =
        ((((2 * Real.pi) ^ (-μ) / Real.Gamma (-μ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (μ : ℂ) * Real.pi / 2)) •
          xiPlusTempered (μ := ((-μ - 1 : ℝ) : ℂ)) (by simp [hμ]) from
    h (Nat.floor (-lam)) lam hlam rfl
  intro k
  induction k with
  | zero =>
    intro μ hμ hfl
    have hgt : -1 < μ := by
      have h1 : -μ < (0 : ℕ) + 1 := hfl ▸ Nat.lt_floor_add_one (-μ)
      push_cast at h1; linarith
    exact fourier_xPlusI0Tempered_of_neg_one_lt hgt hμ
  | succ k ih =>
    intro μ hμ hfl
    rcases eq_or_lt_of_le (show μ ≤ -1 by
      by_contra hnot
      push Not at hnot
      have hfl0 : Nat.floor (-μ) = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega) with rfl | hlt
    · exact fourier_xPlusI0Tempered_neg_one
    · have hμ1_lt : μ + 1 < 0 := by linarith
      have hμ1_ne : μ + 1 ≠ 0 := hμ1_lt.ne
      have hfl1 : Nat.floor (-(μ + 1)) = k := by
        have h1 : -μ = -(μ + 1) + 1 := by ring
        rw [h1, Nat.floor_add_one (by linarith)] at hfl
        omega
      have hderiv := lineDerivOp_xPlusI0Tempered (lam := μ + 1) hμ1_ne
      have hstep : xPlusI0Tempered μ =
          (((μ + 1 : ℝ) : ℂ)⁻¹) • ∂_{(1 : ℝ)} (xPlusI0Tempered (μ + 1)) := by
        have heq_sub : μ + 1 - 1 = μ := by ring
        rw [hderiv, heq_sub, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hμ1_ne), one_smul]
      ext φ
      rw [hstep, TemperedDistribution.fourier_apply, smul_apply, smul_eq_mul,
        ← TemperedDistribution.fourier_apply, TemperedDistribution.fourier_lineDerivOp_eq,
        ih (μ + 1) hμ1_lt hfl1]
      rw [smul_apply, smul_eq_mul, TemperedDistribution.smulLeftCLM_apply_apply,
        smul_apply, xiPlusTempered_def, xiPlusTempered_def, smul_apply,
        temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply, smul_eq_mul, smul_eq_mul,
        ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (G := ℂ) (Filter.Eventually.of_forall fun ξ ↦ ?_)
      have htemp : Function.HasTemperateGrowth (fun y : ℝ ↦ (⟪y, (1 : ℝ)⟫ : ℂ)) := by
        simp only [RCLike.inner_apply, conj_trivial, one_mul]
        fun_prop
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply (𝕜 := ℂ) (E := ℝ) (F := ℂ) htemp,
        RCLike.inner_apply, conj_trivial, one_mul]
      by_cases hξ0 : 0 < ξ
      · simp only [xiPlusFun_def, hξ0, ↓reduceIte]
        have hpow_ξ : (ξ : ℂ) * ((ξ : ℂ) ^ ((-(μ + 1) - 1 : ℝ) : ℂ)) =
            (ξ : ℂ) ^ ((-μ - 1 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_cpow hξ0.le (-(μ + 1) - 1), ← Complex.ofReal_cpow hξ0.le (-μ - 1),
            ← Complex.ofReal_mul]
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one ξ]
          rw [← Real.rpow_add hξ0]; congr 1; ring
        have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
        have hpow_2pi : (2 * Real.pi) ^ (-μ) = (2 * Real.pi) * (2 * Real.pi) ^ (-(μ + 1)) := by
          conv_lhs => rw [show -μ = 1 + -(μ + 1) by ring, Real.rpow_add h2pi_pos, Real.rpow_one]
        have hGamma_eq : Real.Gamma (-μ) = (-(μ + 1)) * Real.Gamma (-(μ + 1)) := by
          have heq : -μ = -(μ + 1) + 1 := by ring
          rw [heq, Real.Gamma_add_one (by linarith)]
        have hexp_eq : Complex.exp (Complex.I * (μ : ℂ) * Real.pi / 2) =
            (-Complex.I) * Complex.exp (Complex.I * ((μ + 1 : ℝ) : ℂ) * Real.pi / 2) := by
          have heq : Complex.I * (μ : ℂ) * Real.pi / 2 =
              (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I +
                Complex.I * ((μ + 1 : ℝ) : ℂ) * Real.pi / 2 := by
            push_cast; ring
          rw [heq, Complex.exp_add, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
            Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_pi_div_two,
            Complex.sin_pi_div_two]
          simp
        have hμ1_neC : ((μ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ1_ne
        rw [hpow_2pi, hGamma_eq, hexp_eq, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_div,
          Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg,
          mul_right_comm (ξ : ℂ) (φ ξ), hpow_ξ]
        have h_inv_I :
            ((μ + 1 : ℝ) : ℂ)⁻¹ * Complex.I = (-Complex.I) / (-((μ + 1 : ℝ) : ℂ)) := by
          calc
            ((μ + 1 : ℝ) : ℂ)⁻¹ * Complex.I = Complex.I / ((μ + 1 : ℝ) : ℂ) := by ring
            _ = -((-Complex.I) / ((μ + 1 : ℝ) : ℂ)) := by ring
            _ = (-Complex.I) / (-((μ + 1 : ℝ) : ℂ)) := by rw [div_neg]
        calc
          ((μ + 1 : ℝ) : ℂ)⁻¹ *
              (2 * (Real.pi : ℂ) * Complex.I *
                ((((2 * Real.pi) ^ (-(μ + 1)) : ℝ) : ℂ) / ((Real.Gamma (-(μ + 1)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((μ + 1 : ℝ) : ℂ) * Real.pi / 2) *
                  ((ξ : ℂ) ^ ((-μ - 1 : ℝ) : ℂ) * φ ξ)))
              = (((μ + 1 : ℝ) : ℂ)⁻¹ * Complex.I) *
                  (2 * (Real.pi : ℂ) * (((2 * Real.pi) ^ (-(μ + 1)) : ℝ) : ℂ) /
                    ((Real.Gamma (-(μ + 1)) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * ((μ + 1 : ℝ) : ℂ) * Real.pi / 2) *
                    (φ ξ * ((ξ : ℂ) ^ ((-μ - 1 : ℝ) : ℂ)))) := by ring
          _ = ((-Complex.I) / (-((μ + 1 : ℝ) : ℂ))) *
                (2 * (Real.pi : ℂ) * (((2 * Real.pi) ^ (-(μ + 1)) : ℝ) : ℂ) /
                  ((Real.Gamma (-(μ + 1)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((μ + 1 : ℝ) : ℂ) * Real.pi / 2) *
                  (φ ξ * ((ξ : ℂ) ^ ((-μ - 1 : ℝ) : ℂ)))) := by rw [h_inv_I]
          _ = _ := by
              simp only [div_eq_mul_inv, mul_inv]
              push_cast; ring
      · simp [xiPlusFun_def, hξ0]

end FourierPseudofunctions1D

end Papers.arxiv_2302_13772
