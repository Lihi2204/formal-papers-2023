module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Cioslowski, Oliver M. Brown, Tomasz
   Maciazek, "Natural orbitals and their occupation numbers for free anyons in the magnetic
   gauge", arXiv:2309.14023 (v1), https://arxiv.org/abs/2309.14023v1, DOI:
   https://doi.org/10.1103/PhysRevA.109.023316. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2309_14023.Wavefunction

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Oscillatory Asymptotics and Kang–Shao Contour Deformation

Formalization of the corrected Kang–Shao contour-deformed oscillatory integral identity
(Appendix A, –) and leading-order
`\omega^{-(\alpha+2)}` oscillatory cusp asymptotic extraction from Cioslowski, Brown, and Maciążek,
*Natural orbitals and their occupation numbers for free anyons in the magnetic gauge*
(`arXiv:2309.14023v1`).

## Main declarations

* `kangShao_contour_integral`: corrected Kang–Shao contour-deformed oscillatory integral identity
  (, Eq. (A1)).
* `oscillatoryCuspIntegral`, `complexOscillatoryCuspIntegral_split`,
  `oscillatoryCuspIntegral_split`: oscillatory cusp integral `\eqref{eq:integral_real_F}` and
  branch splitting `\eqref{eq:fredholm_integral_sum}` (Eq. (A2)).
* `oscillatoryPhase_factor_eq`, `re_oscillatoryPhase_factor`,
  `re_oscillatoryPhase_factor_shifted`: trigonometric phase identities for the oscillatory cusp.
* `tendsto_complexOscillatoryCuspIntegral_mul_rpow`, `tendsto_oscillatoryCuspIntegral_mul_rpow`,
  `tendsto_phaseShiftedOscillatoryCuspIntegral_mul_rpow`: leading-order `\omega^{-(\alpha+2)}`
  asymptotic limit as `\omega \to \infty` (with and without an arbitrary constant phase shift).
-/

namespace Papers.arxiv_2309_14023

open scoped Real Topology
open MeasureTheory Set Filter

public section

/-! ### Complex power and trigonometric phase identities on vertical contour rays -/

private lemma cpow_unit_mul_ofReal_nonneg {w : ℂ} (hw : w ≠ 0)
    (hw_arg : w.arg ∈ Set.Ioo (-Real.pi) Real.pi) {y : ℝ} (hy : 0 ≤ y) (s : ℂ) :
    (w * (y : ℂ)) ^ s = w ^ s * (y : ℂ) ^ s := by
  rcases eq_or_lt_of_le hy with rfl | hy'
  · by_cases hs : s = 0 <;> simp [hs]
  · have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy'.ne'
    have harg : w.arg + (y : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hy, add_zero]; exact ⟨hw_arg.1, hw_arg.2.le⟩
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hw hyc), Complex.cpow_def_of_ne_zero hw,
      Complex.cpow_def_of_ne_zero hyc, Complex.log_mul hw hyc harg, add_mul, Complex.exp_add]

private lemma leftRayPrefactor_eq {ω : ℝ} (hω : 0 < ω) (α : ℝ) :
    Complex.I * Complex.I ^ (α : ℂ) / ((ω : ℂ) ^ (α : ℂ) * (ω : ℂ)) =
      Complex.I ^ ((α + 1 : ℝ) : ℂ) / (ω : ℂ) ^ ((α + 1 : ℝ) : ℂ) := by
  have hI : Complex.I ^ ((α + 1 : ℝ) : ℂ) = Complex.I * Complex.I ^ (α : ℂ) := by
    push_cast; rw [Complex.cpow_add _ _ Complex.I_ne_zero, Complex.cpow_one, mul_comm]
  have hω' : (ω : ℂ) ^ ((α + 1 : ℝ) : ℂ) = (ω : ℂ) ^ (α : ℂ) * (ω : ℂ) := by
    push_cast; rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hω.ne'), Complex.cpow_one]
  rw [hI, hω']

private lemma rightRayPrefactor_eq {ω : ℝ} (hω : 0 < ω) (β : ℝ) :
    -Complex.I * (-Complex.I) ^ (β : ℂ) / ((ω : ℂ) ^ (β : ℂ) * (ω : ℂ)) =
      -(Complex.I ^ ((β - 1 : ℝ) : ℂ) /
        ((-1 : ℂ) ^ ((β - 1 : ℝ) : ℂ) * (ω : ℂ) ^ ((β + 1 : ℝ) : ℂ))) := by
  have hω' : (ω : ℂ) ^ ((β + 1 : ℝ) : ℂ) = (ω : ℂ) ^ (β : ℂ) * (ω : ℂ) := by
    push_cast; rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hω.ne'), Complex.cpow_one]
  have hnegI : -Complex.I = Complex.exp (-(Real.pi : ℂ) / 2 * Complex.I) := by
    rw [← Complex.exp_log (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]; congr 2; ring
  have h1 : -Complex.I * (-Complex.I) ^ (β : ℂ) =
      Complex.exp (-((Real.pi : ℂ) * ((β : ℂ) + 1) / 2) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I,
      hnegI, ← Complex.exp_add]; congr 1; ring
  have h2 : Complex.I ^ ((β - 1 : ℝ) : ℂ) / (-1 : ℂ) ^ ((β - 1 : ℝ) : ℂ) =
      -Complex.exp (-((Real.pi : ℂ) * ((β : ℂ) + 1) / 2) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero,
      Complex.cpow_def_of_ne_zero (by norm_num),
      Complex.log_I, Complex.log_neg_one, ← Complex.exp_sub]
    have hexp : (Real.pi : ℂ) / 2 * Complex.I * ((β - 1 : ℝ) : ℂ) -
        (Real.pi : ℂ) * Complex.I * ((β - 1 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * ((β : ℂ) + 1) / 2) * Complex.I + (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hω', h1, div_mul_eq_div_div, div_mul_eq_div_div, h2]; ring

/-- Complex phase cancellation identity (, Eq. (A2)):
`-i^α ((-1)^{-α} + 1) = -2 cos(π α / 2)`. -/
theorem oscillatoryPhase_factor_eq (α : ℝ) :
    -Complex.I ^ (α : ℂ) * ((-1 : ℂ) ^ (-(α : ℂ)) + 1) =
      ((-2 * Real.cos (Real.pi * α / 2) : ℝ) : ℂ) := by
  have h1 : Complex.I ^ (α : ℂ) * ((-1 : ℂ) ^ (-(α : ℂ)) + 1) =
      ((2 * Real.cos (Real.pi * α / 2) : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero,
      Complex.cpow_def_of_ne_zero (by norm_num),
      Complex.log_I, Complex.log_neg_one, mul_add, mul_one, ← Complex.exp_add]
    have ha1 : (Real.pi : ℂ) / 2 * Complex.I * (α : ℂ) + (Real.pi : ℂ) * Complex.I * -(α : ℂ) =
        ((-(Real.pi * α / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have ha2 : (Real.pi : ℂ) / 2 * Complex.I * (α : ℂ) =
        ((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha1, ha2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  calc -Complex.I ^ (α : ℂ) * ((-1 : ℂ) ^ (-(α : ℂ)) + 1)
      = -(Complex.I ^ (α : ℂ) * ((-1 : ℂ) ^ (-(α : ℂ)) + 1)) := by ring
    _ = -((2 * Real.cos (Real.pi * α / 2) : ℝ) : ℂ) := by rw [h1]
    _ = ((-2 * Real.cos (Real.pi * α / 2) : ℝ) : ℂ) := by push_cast; ring

/-- Exact trigonometric phase identity (, Eq. (A2)):
`Re(-i^α ((-1)^{-α} + 1) e^{i ω u₁}) = -2 cos(π α / 2) cos(ω u₁)`. -/
theorem re_oscillatoryPhase_factor (α ω u₁ : ℝ) :
    Complex.re (-Complex.I ^ (α : ℂ) * ((-1 : ℂ) ^ (-(α : ℂ)) + 1) *
        Complex.exp (Complex.I * ω * u₁)) =
      -2 * Real.cos (Real.pi * α / 2) * Real.cos (ω * u₁) := by
  have h2 : Complex.exp (Complex.I * (ω : ℂ) * (u₁ : ℂ)) =
      Complex.exp (((ω * u₁ : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  rw [oscillatoryPhase_factor_eq, h2, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, mul_zero]
  ring

/-- Shifted trigonometric phase identity for arbitrary phase offset `φ`:
`Re(-i^α ((-1)^{-α} + 1) e^{i (ω u₁ + φ)}) = -2 cos(π α / 2) cos(ω u₁ + φ)`. -/
theorem re_oscillatoryPhase_factor_shifted (α ω u₁ φ : ℝ) :
    Complex.re (-Complex.I ^ (α : ℂ) * ((-1 : ℂ) ^ (-(α : ℂ)) + 1) *
        Complex.exp (Complex.I * ((ω : ℂ) * u₁ + φ))) =
      -2 * Real.cos (Real.pi * α / 2) * Real.cos (ω * u₁ + φ) := by
  have h2 : Complex.exp (Complex.I * ((ω : ℂ) * (u₁ : ℂ) + (φ : ℂ))) =
      Complex.exp (((ω * u₁ + φ : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  rw [oscillatoryPhase_factor_eq, h2, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, mul_zero]
  ring

/-! ### Appendix A: Kang–Shao contour-deformed oscillatory integral identity -/

private noncomputable def kangShaoIntegrand (a b ω α β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z - (a : ℂ)) ^ (α : ℂ) * ((b : ℂ) - z) ^ (β : ℂ) * f z *
    Complex.exp (Complex.I * (ω : ℂ) * z)

private lemma norm_cpow_ofReal_le_one_add {w : ℂ} {r K : ℝ}
    (hr : 0 < r) (hrw : r ≤ ‖w‖) (hK : 1 ≤ K) {y : ℝ} (hy : 0 ≤ y)
    (hwB : ‖w‖ ≤ K * (1 + y)) (s : ℝ) :
    ‖w ^ (s : ℂ)‖ ≤ max (r ^ s) (K ^ |s|) * (1 + y) ^ |s| := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hrw)
  rw [Complex.norm_cpow_of_ne_zero hw0, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Real.exp_zero, div_one]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    have h1 : ‖w‖ ^ s ≤ (K * (1 + y)) ^ s := Real.rpow_le_rpow (norm_nonneg _) hwB hs
    rw [Real.mul_rpow (by positivity) (by positivity)] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have h1 : ‖w‖ ^ s ≤ r ^ s := Real.rpow_le_rpow_of_nonpos hr hrw hs
    have hge1 : 1 ≤ (1 + y) ^ |s| := Real.one_le_rpow (by linarith) (abs_nonneg s)
    nlinarith [le_max_left (r ^ s) (K ^ |s|), Real.rpow_nonneg hr.le s]

private lemma integrableOn_rpow_mul_one_add_rpow_exp_neg {s q ω : ℝ} (hs : -1 < s) (hω : 0 < ω) :
    IntegrableOn (fun y : ℝ ↦ y ^ s * (1 + y) ^ q * Real.exp (-ω * y)) (Set.Ioi (0 : ℝ)) := by
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ y ^ s * (1 + y) ^ q * Real.exp (-ω * y))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) measurableSet_Ioc
      have h1 : ContinuousAt (fun t : ℝ ↦ t ^ s) y := continuousAt_id.rpow_const (Or.inl hy.1.ne')
      have h2 : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ q) y :=
        (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by dsimp; linarith [hy.1]))
      have h3 : ContinuousAt (fun t : ℝ ↦ Real.exp (-ω * t)) y :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      exact ((h1.mul h2).mul h3).continuousWithinAt
    refine ((intervalIntegral.intervalIntegrable_rpow' hs).1.mul_const
      (max 1 (2 ^ q))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hys_nn : 0 ≤ y ^ s := Real.rpow_nonneg hy.1.le s
    have h1y_nn : 0 ≤ (1 + y) ^ q := Real.rpow_nonneg (by linarith [hy.1]) q
    have h1y : (1 + y) ^ q ≤ max 1 (2 ^ q) := by
      rcases le_total 0 q with hq | hq
      · exact le_trans (Real.rpow_le_rpow (by linarith [hy.1]) (by linarith [hy.2]) hq)
          (le_max_right _ _)
      · simpa using le_trans (Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hy.1]) hq)
          (le_max_left _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hys_nn h1y_nn) (Real.exp_nonneg _))]
    have hexp1 : Real.exp (-ω * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hy.1, hω])
    calc y ^ s * (1 + y) ^ q * Real.exp (-ω * y)
        ≤ y ^ s * (1 + y) ^ q * 1 := mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hys_nn h1y_nn)
      _ ≤ y ^ s * max 1 (2 ^ q) := by rw [mul_one]; gcongr
  · let r := max s 0 + max q 0
    have hr : -1 < r := by linarith [le_max_right s 0, le_max_right q 0]
    have hdom : IntegrableOn (fun y : ℝ ↦ (2 : ℝ) ^ max q 0 * (y ^ r * Real.exp (-ω * y)))
        (Set.Ioi (1 : ℝ)) :=
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hr zero_lt_one hω).congr_fun
        (fun y _ ↦ by simp) measurableSet_Ioi).mono_set (Set.Ioi_subset_Ioi zero_le_one)
        |>.const_mul _
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) measurableSet_Ioi
      have hy1 : 1 < y := hy
      have h1 : ContinuousAt (fun t : ℝ ↦ t ^ s) y :=
        continuousAt_id.rpow_const (Or.inl (by dsimp; linarith))
      have h2 : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ q) y :=
        (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by dsimp; linarith))
      have h3 : ContinuousAt (fun t : ℝ ↦ Real.exp (-ω * t)) y :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      exact ((h1.mul h2).mul h3).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy1 : 1 ≤ y := hy.le
      rw [Real.norm_of_nonneg (by positivity)]
      have hys : y ^ s ≤ y ^ max s 0 := Real.rpow_le_rpow_of_exponent_le hy1 (le_max_left _ _)
      have h1yq : (1 + y) ^ q ≤ (2 * y) ^ max q 0 :=
        le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))
          (Real.rpow_le_rpow (by linarith) (by linarith) (le_max_right _ _))
      rw [Real.mul_rpow zero_le_two (by linarith)] at h1yq
      calc y ^ s * (1 + y) ^ q * Real.exp (-ω * y)
          ≤ y ^ max s 0 * ((2 : ℝ) ^ max q 0 * y ^ max q 0) * Real.exp (-ω * y) := by gcongr
        _ = (2 : ℝ) ^ max q 0 * (y ^ max s 0 * y ^ max q 0) * Real.exp (-ω * y) := by ring
        _ = (2 : ℝ) ^ max q 0 * (y ^ r * Real.exp (-ω * y)) := by
            dsimp [r]; rw [Real.rpow_add (by linarith)]; ring

private lemma kangShao_rect_eq {a b ω α β : ℝ} {f : ℂ → ℂ}
    (hf_holo : AnalyticOn ℂ f {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 ≤ z.im})
    {ε R : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) ((b - a) / 2)) (hR : 0 < R) :
    (∫ x in (a + ε)..(b - ε), kangShaoIntegrand a b ω α β f (x : ℂ)) =
      (∫ x in (a + ε)..(b - ε), kangShaoIntegrand a b ω α β f ((x : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (0 : ℝ)..R,
          kangShaoIntegrand a b ω α β f (((a + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..R,
          kangShaoIntegrand a b ω α β f (((b - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
  let g := kangShaoIntegrand a b ω α β f
  let rect := Set.Icc (a + ε) (b - ε) ×ℂ Set.Icc 0 R
  have hdiff : DifferentiableOn ℂ g (Set.uIcc (a + ε) (b - ε) ×ℂ Set.uIcc 0 R) := by
    rw [Set.uIcc_of_le (by linarith [hε.1, hε.2]), Set.uIcc_of_le hR.le]
    intro z (hz : z ∈ rect)
    have hza : z - (a : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [hz.1.1, hε.1]))
    have hbz : (b : ℂ) - z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [hz.1.2, hε.1]))
    have hd1 : DifferentiableWithinAt ℂ (fun w : ℂ ↦ (w - (a : ℂ)) ^ (α : ℂ)) rect z :=
      ((differentiableWithinAt_id (s := rect)).sub (differentiableWithinAt_const _)).cpow_const hza
    have hd2 : DifferentiableWithinAt ℂ (fun w : ℂ ↦ ((b : ℂ) - w) ^ (β : ℂ)) rect z :=
      ((differentiableWithinAt_const _).sub (differentiableWithinAt_id (s := rect))).cpow_const hbz
    have hd3 : DifferentiableWithinAt ℂ f rect z :=
      (hf_holo.differentiableOn z
        ⟨by linarith [hz.1.1, hε.1], by linarith [hz.1.2, hε.1], hz.2.1⟩).mono
        (fun w (hw : w ∈ rect) ↦ ⟨by linarith [hw.1.1, hε.1], by linarith [hw.1.2, hε.1], hw.2.1⟩)
    have hd4 :
        DifferentiableWithinAt ℂ (fun w : ℂ ↦ Complex.exp (Complex.I * (ω : ℂ) * w)) rect z :=
      (((differentiable_id (𝕜 := ℂ)).const_mul
        (Complex.I * (ω : ℂ))).cexp).differentiableAt.differentiableWithinAt
    exact ((hd1.mul hd2).mul hd3).mul hd4
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    ((a + ε : ℝ) : ℂ) (((b - ε : ℝ) : ℂ) + (R : ℂ) * Complex.I)
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add] at hcauchy hdiff
  have hc0 := hcauchy hdiff
  simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] at hc0
  linear_combination hc0

private lemma kangShao_continuousAt {a b ω α β : ℝ} {f : ℂ → ℂ}
    (hf_holo : AnalyticOn ℂ f {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 ≤ z.im})
    {γ : ℝ → ℂ} {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hγ_cont : Continuous γ)
    (hmap : MapsTo γ s {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 ≤ z.im})
    (hza : γ t - (a : ℂ) ∈ Complex.slitPlane) (hbz : (b : ℂ) - γ t ∈ Complex.slitPlane) :
    ContinuousWithinAt (fun u : ℝ ↦ kangShaoIntegrand a b ω α β f (γ u)) s t := by
  have h1' : ContinuousAt (fun u : ℝ ↦ γ u - (a : ℂ)) t :=
    (hγ_cont.sub continuous_const).continuousAt
  have h1 : ContinuousAt (fun u : ℝ ↦ (γ u - (a : ℂ)) ^ (α : ℂ)) t :=
    ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (α : ℂ)) (continuousAt_cpow_const hza) h1'
  have h2' : ContinuousAt (fun u : ℝ ↦ (b : ℂ) - γ u) t :=
    (continuous_const.sub hγ_cont).continuousAt
  have h2 : ContinuousAt (fun u : ℝ ↦ ((b : ℂ) - γ u) ^ (β : ℂ)) t :=
    ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (β : ℂ)) (continuousAt_cpow_const hbz) h2'
  have h3 := (hf_holo.continuousOn.comp hγ_cont.continuousOn hmap) t ht
  have h4 : ContinuousAt (fun u : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * γ u)) t :=
    (Complex.continuous_exp.comp
      ((continuous_const (y := Complex.I * (ω : ℂ))).mul hγ_cont)).continuousAt
  exact ((h1.continuousWithinAt.mul h2.continuousWithinAt).mul h3).mul h4.continuousWithinAt

private lemma norm_kangShaoIntegrand_vert_le {a b ω α β C : ℝ} {M : ℕ} {f : ℂ → ℂ}
    (hab : a < b)
    (hf_bound : ∀ x ∈ Set.Icc a b, ∀ y : ℝ, 0 ≤ y →
      ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + y) ^ M)
    {x₀ y : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hy : 0 < y) :
    ‖kangShaoIntegrand a b ω α β f ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ((max 1 (((b - a) / 2) ^ min α 0) * max 1 (((b - a) / 2) ^ min β 0) *
          max 1 ((b - a + 1) ^ |α|) * max 1 ((b - a + 1) ^ |β|) * C) *
        ((y ^ min α 0 + y ^ min β 0) * (1 + y) ^ (|α| + |β| + (M : ℝ)) * Real.exp (-ω * y))) := by
  let K₁ := b - a + 1
  have hK₁ : 1 ≤ K₁ := by dsimp [K₁]; linarith
  let d₀ := (b - a) / 2
  have hd₀ : 0 < d₀ := by dsimp [d₀]; linarith
  have hcpow_y : ∀ (w : ℂ) (s : ℝ), y ≤ ‖w‖ → ‖w‖ ≤ K₁ * (1 + y) →
      ‖w ^ (s : ℂ)‖ ≤ max 1 (K₁ ^ |s|) * (y ^ min s 0 * (1 + y) ^ |s|) := by
    intro w s hw_lo hw_hi
    have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hy hw_lo)
    rw [Complex.norm_cpow_of_ne_zero hw0, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      Real.exp_zero, div_one]
    rcases le_total 0 s with hs | hs
    · rw [min_eq_right hs, Real.rpow_zero, one_mul, abs_of_nonneg hs]
      have h1 : ‖w‖ ^ s ≤ (K₁ * (1 + y)) ^ s := Real.rpow_le_rpow (norm_nonneg _) hw_hi hs
      rw [Real.mul_rpow (by positivity) (by positivity)] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · rw [min_eq_left hs]
      have h1 : ‖w‖ ^ s ≤ y ^ s := Real.rpow_le_rpow_of_nonpos hy hw_lo hs
      have hge1 : 1 ≤ (1 + y) ^ |s| := Real.one_le_rpow (by linarith) (abs_nonneg s)
      calc ‖w‖ ^ s ≤ y ^ s := h1
        _ ≤ y ^ s * (1 + y) ^ |s| :=
            le_mul_of_one_le_right (Real.rpow_nonneg hy.le s) hge1
        _ ≤ max 1 (K₁ ^ |s|) * (y ^ s * (1 + y) ^ |s|) :=
            le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have hcpow_d : ∀ (w : ℂ) (s : ℝ), d₀ ≤ ‖w‖ → ‖w‖ ≤ K₁ * (1 + y) →
      ‖w ^ (s : ℂ)‖ ≤ (max 1 (d₀ ^ min s 0) * max 1 (K₁ ^ |s|)) * (1 + y) ^ |s| := by
    intro w s hw_lo hw_hi
    have hd_le : min (d₀ ^ s) 1 ≤ max 1 (d₀ ^ min s 0) := by
      rcases le_total 0 s with hs | hs
      · exact le_trans (min_le_right _ _) (le_max_left _ _)
      · rw [min_eq_left hs]; exact le_trans (min_le_left _ _) (le_max_right _ _)
    have hd_le' : d₀ ^ s ≤ max 1 (d₀ ^ min s 0) * max 1 (K₁ ^ |s|) := by
      rcases le_or_gt d₀ 1 with hd1 | hd1
      · rcases le_total 0 s with hs | hs
        · have hds1 : d₀ ^ s ≤ 1 := Real.rpow_le_one hd₀.le hd1 hs
          exact le_trans hds1 (le_trans (le_max_left 1 _)
            (le_mul_of_one_le_right (by positivity) (le_max_left 1 _)))
        · rw [min_eq_left hs]
          exact le_trans (le_max_right 1 _)
            (le_mul_of_one_le_right (by positivity) (le_max_left 1 _))
      · rcases le_total 0 s with hs | hs
        · have hdK : d₀ ≤ K₁ := by dsimp [d₀, K₁]; linarith
          rw [abs_of_nonneg hs]
          exact le_trans (Real.rpow_le_rpow hd₀.le hdK hs)
            (le_trans (le_max_right 1 _)
              (le_mul_of_one_le_left (by positivity) (le_max_left 1 _)))
        · rw [min_eq_left hs]
          exact le_trans (le_max_right 1 _)
            (le_mul_of_one_le_right (by positivity) (le_max_left 1 _))
    exact le_trans (norm_cpow_ofReal_le_one_add hd₀ hw_lo hK₁ hy.le hw_hi s)
      (mul_le_mul_of_nonneg_right
        (max_le hd_le'
          (le_trans (le_max_right 1 _) (le_mul_of_one_le_left (by positivity) (le_max_left 1 _))))
        (by positivity))
  have hw1_im : y ≤ ‖((x₀ : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ)‖ := by
    have him := Complex.abs_im_le_norm (((x₀ : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ))
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one] at him
    simpa [abs_of_pos hy] using him
  have hw2_im : y ≤ ‖(b : ℂ) - ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ := by
    have him := Complex.abs_im_le_norm ((b : ℂ) - ((x₀ : ℂ) + (y : ℂ) * Complex.I))
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one] at him
    simpa [abs_of_pos hy] using him
  have hw1_hi : ‖((x₀ : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ)‖ ≤ K₁ * (1 + y) := by
    rw [show ((x₀ : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ) =
      ((x₀ - a : ℝ) : ℂ) + (y : ℂ) * Complex.I by push_cast; ring]
    calc ‖((x₀ - a : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
        ≤ ‖((x₀ - a : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = (x₀ - a) + y := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx₀.1]),
            norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
      _ ≤ K₁ * (1 + y) := by dsimp [K₁]; nlinarith [hx₀.2]
  have hw2_hi : ‖(b : ℂ) - ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ K₁ * (1 + y) := by
    rw [show (b : ℂ) - ((x₀ : ℂ) + (y : ℂ) * Complex.I) =
      ((b - x₀ : ℝ) : ℂ) - (y : ℂ) * Complex.I by push_cast; ring]
    calc ‖((b - x₀ : ℝ) : ℂ) - (y : ℂ) * Complex.I‖
        ≤ ‖((b - x₀ : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = (b - x₀) + y := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx₀.2]),
            norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
      _ ≤ K₁ * (1 + y) := by dsimp [K₁]; nlinarith [hx₀.1]
  have hmid : ‖(((x₀ : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ)) ^ (α : ℂ)‖ *
      ‖((b : ℂ) - ((x₀ : ℂ) + (y : ℂ) * Complex.I)) ^ (β : ℂ)‖ ≤
      (max 1 (d₀ ^ min α 0) * max 1 (d₀ ^ min β 0) * max 1 (K₁ ^ |α|) * max 1 (K₁ ^ |β|)) *
        ((y ^ min α 0 + y ^ min β 0) * (1 + y) ^ (|α| + |β|)) := by
    rcases le_or_gt x₀ ((a + b) / 2) with hx_half | hx_half
    · have hw2_re : d₀ ≤ ‖(b : ℂ) - ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ := by
        have hre := Complex.abs_re_le_norm ((b : ℂ) - ((x₀ : ℂ) + (y : ℂ) * Complex.I))
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one] at hre
        rw [abs_of_nonneg (by linarith [hx₀.2])] at hre; dsimp [d₀]; linarith
      have hp1 := hcpow_y _ α hw1_im hw1_hi
      have hp2 := hcpow_d _ β hw2_re hw2_hi
      have hy_le : y ^ min α 0 ≤ y ^ min α 0 + y ^ min β 0 :=
        le_add_of_nonneg_right (Real.rpow_nonneg hy.le _)
      have hd1_le : 1 ≤ max 1 (d₀ ^ min α 0) := le_max_left _ _
      calc ‖(((x₀ : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ)) ^ (α : ℂ)‖ *
            ‖((b : ℂ) - ((x₀ : ℂ) + (y : ℂ) * Complex.I)) ^ (β : ℂ)‖
          ≤ (max 1 (K₁ ^ |α|) * (y ^ min α 0 * (1 + y) ^ |α|)) *
              ((max 1 (d₀ ^ min β 0) * max 1 (K₁ ^ |β|)) * (1 + y) ^ |β|) := by gcongr
        _ = (1 * max 1 (d₀ ^ min β 0) * max 1 (K₁ ^ |α|) * max 1 (K₁ ^ |β|)) *
              (y ^ min α 0 * ((1 + y) ^ |α| * (1 + y) ^ |β|)) := by ring
        _ ≤ (max 1 (d₀ ^ min α 0) * max 1 (d₀ ^ min β 0) * max 1 (K₁ ^ |α|) * max 1 (K₁ ^ |β|)) *
              ((y ^ min α 0 + y ^ min β 0) * (1 + y) ^ (|α| + |β|)) := by
            rw [Real.rpow_add (by linarith)]; gcongr
    · have hw1_re : d₀ ≤ ‖((x₀ : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ)‖ := by
        have hre := Complex.abs_re_le_norm (((x₀ : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ))
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one] at hre
        rw [abs_of_nonneg (by linarith [hx₀.1])] at hre; dsimp [d₀]; linarith
      have hp1 := hcpow_d _ α hw1_re hw1_hi
      have hp2 := hcpow_y _ β hw2_im hw2_hi
      have hy_le : y ^ min β 0 ≤ y ^ min α 0 + y ^ min β 0 :=
        le_add_of_nonneg_left (Real.rpow_nonneg hy.le _)
      have hd2_le : 1 ≤ max 1 (d₀ ^ min β 0) := le_max_left _ _
      calc ‖(((x₀ : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ)) ^ (α : ℂ)‖ *
            ‖((b : ℂ) - ((x₀ : ℂ) + (y : ℂ) * Complex.I)) ^ (β : ℂ)‖
          ≤ ((max 1 (d₀ ^ min α 0) * max 1 (K₁ ^ |α|)) * (1 + y) ^ |α|) *
              (max 1 (K₁ ^ |β|) * (y ^ min β 0 * (1 + y) ^ |β|)) := by gcongr
        _ = (max 1 (d₀ ^ min α 0) * 1 * max 1 (K₁ ^ |α|) * max 1 (K₁ ^ |β|)) *
              (y ^ min β 0 * ((1 + y) ^ |α| * (1 + y) ^ |β|)) := by ring
        _ ≤ (max 1 (d₀ ^ min α 0) * max 1 (d₀ ^ min β 0) * max 1 (K₁ ^ |α|) * max 1 (K₁ ^ |β|)) *
              ((y ^ min α 0 + y ^ min β 0) * (1 + y) ^ (|α| + |β|)) := by
            rw [Real.rpow_add (by linarith)]; gcongr
  have hexp_n : ‖Complex.exp (Complex.I * (ω : ℂ) * ((x₀ : ℂ) + (y : ℂ) * Complex.I))‖ =
      Real.exp (-ω * y) := by rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hfb := hf_bound x₀ hx₀ y hy.le
  dsimp [kangShaoIntegrand, d₀, K₁] at hmid ⊢
  rw [norm_mul, norm_mul, norm_mul, hexp_n]
  calc ‖(((x₀ : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ)) ^ (α : ℂ)‖ *
        ‖((b : ℂ) - ((x₀ : ℂ) + (y : ℂ) * Complex.I)) ^ (β : ℂ)‖ *
        ‖f ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp (-ω * y)
      ≤ ((max 1 (((b - a) / 2) ^ min α 0) * max 1 (((b - a) / 2) ^ min β 0) *
            max 1 ((b - a + 1) ^ |α|) * max 1 ((b - a + 1) ^ |β|)) *
          ((y ^ min α 0 + y ^ min β 0) * (1 + y) ^ (|α| + |β|))) *
        (C * (1 + y) ^ M) * Real.exp (-ω * y) := by gcongr
    _ = (max 1 (((b - a) / 2) ^ min α 0) * max 1 (((b - a) / 2) ^ min β 0) *
          max 1 ((b - a + 1) ^ |α|) * max 1 ((b - a + 1) ^ |β|) * C) *
        ((y ^ min α 0 + y ^ min β 0) * ((1 + y) ^ (|α| + |β|) * (1 + y) ^ (M : ℝ)) *
          Real.exp (-ω * y)) := by rw [← Real.rpow_natCast]; ring
    _ = (max 1 (((b - a) / 2) ^ min α 0) * max 1 (((b - a) / 2) ^ min β 0) *
          max 1 ((b - a + 1) ^ |α|) * max 1 ((b - a + 1) ^ |β|) * C) *
        ((y ^ min α 0 + y ^ min β 0) * (1 + y) ^ (|α| + |β| + (M : ℝ)) * Real.exp (-ω * y)) := by
        rw [← Real.rpow_add (by linarith)]

private lemma kangShao_vert_bound_integrableOn {a b ω α β C : ℝ} (M : ℕ)
    (hω : 0 < ω) (hα : -1 < α) (hβ : -1 < β) :
    IntegrableOn (fun y : ℝ ↦
      (max 1 (((b - a) / 2) ^ min α 0) * max 1 (((b - a) / 2) ^ min β 0) *
        max 1 ((b - a + 1) ^ |α|) * max 1 ((b - a + 1) ^ |β|) * C) *
      ((y ^ min α 0 + y ^ min β 0) * (1 + y) ^ (|α| + |β| + (M : ℝ)) * Real.exp (-ω * y)))
      (Set.Ioi (0 : ℝ)) := by
  have hi1 := integrableOn_rpow_mul_one_add_rpow_exp_neg (q := |α| + |β| + (M : ℝ))
    (lt_min hα (by norm_num : (-1 : ℝ) < 0)) hω
  have hi2 := integrableOn_rpow_mul_one_add_rpow_exp_neg (q := |α| + |β| + (M : ℝ))
    (lt_min hβ (by norm_num : (-1 : ℝ) < 0)) hω
  exact ((hi1.add hi2).congr_fun
    (fun y _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi).const_mul _

private lemma kangShao_ray_aestronglyMeasurable {a b ω α β : ℝ} {f : ℂ → ℂ}
    (hf_holo : AnalyticOn ℂ f {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 ≤ z.im})
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) :
    AEStronglyMeasurable
      (fun y : ℝ ↦ kangShaoIntegrand a b ω α β f ((x₀ : ℂ) + (y : ℂ) * Complex.I))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
  ContinuousOn.aestronglyMeasurable (fun y hy ↦ kangShao_continuousAt hf_holo hy
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    (fun t ht ↦ ⟨by simp [hx₀.1], by simp [hx₀.2], by simp [ht.le]⟩)
    (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hy.ne'])))
    (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hy.ne'])))) measurableSet_Ioi

private lemma kangShao_vert_tendsto {a b ω α β C : ℝ} {M : ℕ} {f : ℂ → ℂ}
    (hab : a < b) (hω : 0 < ω) (hα : -1 < α) (hβ : -1 < β)
    (hf_holo : AnalyticOn ℂ f {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 ≤ z.im})
    (hf_bound : ∀ x ∈ Set.Icc a b, ∀ y : ℝ, 0 ≤ y →
      ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + y) ^ M)
    {x : ℝ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b)
    (hx_lim : Tendsto x (𝓝[>] (0 : ℝ)) (nhds x₀))
    (hx_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x ε ∈ Set.Icc a b) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
        kangShaoIntegrand a b ω α β f ((x ε : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (nhds (∫ y in Set.Ioi (0 : ℝ),
        kangShaoIntegrand a b ω α β f ((x₀ : ℂ) + (y : ℂ) * Complex.I))) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (kangShao_vert_bound_integrableOn (a := a) (b := b) (C := C) M hω hα hβ) ?_
  · filter_upwards [hx_mem] with ε hε; exact kangShao_ray_aestronglyMeasurable hf_holo hε
  · filter_upwards [hx_mem] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact norm_kangShaoIntegrand_vert_le hab hf_bound hε hy
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hc := kangShao_continuousAt (ω := ω) (α := α) (β := β)
      (γ := fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I)
      hf_holo hx₀
      (Complex.continuous_ofReal.add continuous_const)
      (fun t ht ↦ ⟨by dsimp; simp [ht.1], by dsimp; simp [ht.2], by dsimp; simp [hy.le]⟩)
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by dsimp; simp [hy.ne'])))
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by dsimp; simp [hy.ne'])))
    exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx_lim, hx_mem⟩)

private lemma kangShao_horiz_tendsto {a b ω α β : ℝ} {f : ℂ → ℂ}
    (hab : a < b) (hα : -1 < α) (hβ : -1 < β)
    (hf_holo : AnalyticOn ℂ f {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 ≤ z.im}) :
    Tendsto (fun ε : ℝ ↦ ∫ x in (a + ε)..(b - ε), kangShaoIntegrand a b ω α β f (x : ℂ))
      (𝓝[>] (0 : ℝ)) (nhds (∫ x in a..b, kangShaoIntegrand a b ω α β f (x : ℂ))) := by
  let g := kangShaoIntegrand a b ω α β f
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le)
    (continuous_norm.comp_continuousOn
      (hf_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun x hx ↦ ⟨hx.1, hx.2, le_rfl⟩)))
  let M_f := ‖f (x₀ : ℂ)‖
  let c₀ := min 1 ((b - a) / 2)
  let B₀ := max (b - a) 1
  let K_int := max (max (c₀ ^ α) (B₀ ^ α)) (max (c₀ ^ β) (B₀ ^ β)) * M_f
  have hc₀ : 0 < c₀ := lt_min zero_lt_one (by linarith)
  have hbound_ab : ∀ x ∈ Set.Ioo a b, ‖g (x : ℂ)‖ ≤ K_int * ((x - a) ^ α + (b - x) ^ β) := by
    intro x hx
    have hxa : 0 < x - a := by linarith [hx.1]
    have hbx : 0 < b - x := by linarith [hx.2]
    have hexp_n : ‖Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))‖ = 1 := by
      rw [show Complex.I * (ω : ℂ) * (x : ℂ) = (((ω * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    dsimp [g, kangShaoIntegrand]
    rw [norm_mul, norm_mul, norm_mul, hexp_n, mul_one,
      ← Complex.ofReal_sub, Complex.norm_cpow_eq_rpow_re_of_pos hxa, Complex.ofReal_re,
      ← Complex.ofReal_sub, Complex.norm_cpow_eq_rpow_re_of_pos hbx, Complex.ofReal_re]
    have hcase : (x - a) ^ α * (b - x) ^ β ≤
        max (max (c₀ ^ α) (B₀ ^ α)) (max (c₀ ^ β) (B₀ ^ β)) * ((x - a) ^ α + (b - x) ^ β) := by
      rcases le_or_gt (x - a) c₀ with hle | hgt
      · have hbx_bd : (b - x) ^ β ≤ max (c₀ ^ β) (B₀ ^ β) := by
          rcases le_total 0 β with hβ0 | hβ0
          · exact le_trans (Real.rpow_le_rpow hbx.le
              (le_trans (by linarith [hx.1]) (le_max_left _ _)) hβ0) (le_max_right _ _)
          · exact le_trans (Real.rpow_le_rpow_of_nonpos hc₀
              (by linarith [min_le_right 1 ((b - a) / 2)]) hβ0) (le_max_left _ _)
        have hm := le_max_right (max (c₀ ^ α) (B₀ ^ α)) (max (c₀ ^ β) (B₀ ^ β))
        nlinarith [Real.rpow_nonneg hxa.le α, Real.rpow_nonneg hbx.le β,
          mul_le_mul_of_nonneg_left hbx_bd (Real.rpow_nonneg hxa.le α)]
      · have hxa_bd : (x - a) ^ α ≤ max (c₀ ^ α) (B₀ ^ α) := by
          rcases le_total 0 α with hα0 | hα0
          · exact le_trans (Real.rpow_le_rpow hxa.le
              (le_trans (by linarith [hx.2]) (le_max_left _ _)) hα0) (le_max_right _ _)
          · exact le_trans (Real.rpow_le_rpow_of_nonpos hc₀ hgt.le hα0) (le_max_left _ _)
        have hm := le_max_left (max (c₀ ^ α) (B₀ ^ α)) (max (c₀ ^ β) (B₀ ^ β))
        nlinarith [Real.rpow_nonneg hxa.le α, Real.rpow_nonneg hbx.le β,
          mul_le_mul_of_nonneg_right hxa_bd (Real.rpow_nonneg hbx.le β)]
    calc (x - a) ^ α * (b - x) ^ β * ‖f (x : ℂ)‖
        ≤ (max (max (c₀ ^ α) (B₀ ^ α)) (max (c₀ ^ β) (B₀ ^ β)) *
            ((x - a) ^ α + (b - x) ^ β)) * M_f :=
          mul_le_mul hcase (hx₀ ⟨hx.1.le, hx.2.le⟩) (norm_nonneg _) (by positivity)
      _ = K_int * ((x - a) ^ α + (b - x) ^ β) := by dsimp [K_int]; ring
  have hint_ab : IntervalIntegrable (fun x : ℝ ↦ g (x : ℂ)) volume a b := by
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ (x - a) ^ α) volume a b := by
      simpa using (intervalIntegral.intervalIntegrable_rpow' hα :
        IntervalIntegrable (fun t : ℝ ↦ t ^ α) volume (a - a) (b - a)).comp_sub_right a
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (b - x) ^ β) volume a b := by
      simpa [sub_sub_cancel] using (intervalIntegral.intervalIntegrable_rpow' hβ :
        IntervalIntegrable (fun t : ℝ ↦ t ^ β) volume (b - a) (b - b)).comp_sub_left b
    refine ((hi1.add hi2).const_mul K_int).mono_fun' ?_ ?_
    · rw [Set.uIoc_of_le hab.le, ← MeasureTheory.Measure.restrict_congr_set
        MeasureTheory.Ioo_ae_eq_Ioc]
      exact ContinuousOn.aestronglyMeasurable (fun x hx ↦
        kangShao_continuousAt hf_holo hx Complex.continuous_ofReal
          (fun t ht ↦ ⟨ht.1.le, ht.2.le, le_rfl⟩)
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hx.1])))
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hx.2])))) measurableSet_Ioo
    · change ∀ᵐ x ∂volume.restrict (Set.uIoc a b), _
      rw [Set.uIoc_of_le hab.le, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hne_b : ∀ᵐ x ∂volume, x ≠ b := by rw [ae_iff]; simp
      filter_upwards [hne_b] with x hxb hx
      exact hbound_ab x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have hev : (fun ε : ℝ ↦ ∫ x in (a + ε)..(b - ε), g (x : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ∫ x in a..b,
        Set.indicator (Set.Icc (a + ε) (b - ε)) (fun t : ℝ ↦ g (t : ℂ)) x) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (b - a) / 2)] with ε hε
    have hIoc_eq : Set.Ioc a b ∩ Set.Icc (a + ε) (b - ε) = Set.Icc (a + ε) (b - ε) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith [h.1, hε.1], by linarith [h.2, hε.1]⟩, h⟩⟩
    rw [intervalIntegral.integral_of_le hab.le,
      MeasureTheory.setIntegral_indicator measurableSet_Icc, hIoc_eq,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hε.1, hε.2] : a + ε ≤ b - ε)]
  refine Filter.Tendsto.congr' hev.symm
    (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ ‖g (x : ℂ)‖) ?_ ?_ hint_ab.norm ?_)
  · filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (b - a) / 2)] with ε _
    rw [Set.uIoc_of_le hab.le]; exact hint_ab.aestronglyMeasurable.indicator measurableSet_Icc
  · filter_upwards with ε; filter_upwards with x _
    by_cases hx : x ∈ Set.Icc (a + ε) (b - ε)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · have hne_b : ∀ᵐ x ∂volume, x ≠ b := by rw [ae_iff]; simp
    filter_upwards [hne_b] with x hxb hxu
    rw [Set.uIoc_of_le hab.le] at hxu
    have hxoo : x ∈ Set.Ioo a b := ⟨hxu.1, lt_of_le_of_ne hxu.2 hxb⟩
    have hev_mem : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), x ∈ Set.Icc (a + ε) (b - ε) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hxoo.1) (sub_pos.mpr hxoo.2))] with ε hε
      exact ⟨by linarith [lt_of_lt_of_le hε.2 (min_le_left _ _)],
        by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)]⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_mem] with ε hε
    exact (Set.indicator_of_mem hε (fun t : ℝ ↦ g (t : ℂ))).symm

/-- Corrected Kang–Shao contour-deformed oscillatory integral identity (,
Appendix A): for `a < b`, `ω > 0`, `α > -1`, `β > -1`, and `f` holomorphic on the upper half-strip
`{z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 ≤ z.im}` with uniform vertical polynomial growth bound
`‖f(x + i y)‖ ≤ C (1 + y)^M`, the finite-interval oscillatory integral deforms onto the two
vertical rays `a + i p / ω` and `b + i p / ω` (`p ∈ (0, ∞)`). -/
theorem kangShao_contour_integral {a b ω α β C : ℝ} {M : ℕ} {f : ℂ → ℂ}
    (hab : a < b) (hω : 0 < ω) (hα : -1 < α) (hβ : -1 < β) (hC : 0 ≤ C)
    (hf_holo : AnalyticOn ℂ f {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 ≤ z.im})
    (hf_bound : ∀ x ∈ Set.Icc a b, ∀ y : ℝ, 0 ≤ y →
      ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + y) ^ M) :
    ∫ x in a..b, ((x : ℂ) - a) ^ (α : ℂ) * ((b : ℂ) - x) ^ (β : ℂ) *
        f x * Complex.exp (Complex.I * ω * x) =
      (Complex.I ^ ((α + 1 : ℝ) : ℂ) / (ω : ℂ) ^ ((α + 1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ω * a) *
        (∫ p in Set.Ioi (0 : ℝ), ((b : ℂ) - a - Complex.I * (p / ω)) ^ (β : ℂ) *
          f (a + Complex.I * (p / ω)) * (p : ℂ) ^ (α : ℂ) * Complex.exp (-p)) -
      (Complex.I ^ ((β - 1 : ℝ) : ℂ) /
          ((-1 : ℂ) ^ ((β - 1 : ℝ) : ℂ) * (ω : ℂ) ^ ((β + 1 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ω * b) *
        (∫ p in Set.Ioi (0 : ℝ), ((b : ℂ) - a + Complex.I * (p / ω)) ^ (α : ℂ) *
          f (b + Complex.I * (p / ω)) * (p : ℂ) ^ (β : ℂ) * Complex.exp (-p)) := by
  let g := kangShaoIntegrand a b ω α β f
  have h_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) ((b - a) / 2),
      (∫ x in (a + ε)..(b - ε), g (x : ℂ)) =
        Complex.I * (∫ y in Set.Ioi (0 : ℝ), g (((a + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in Set.Ioi (0 : ℝ), g (((b - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    intro ε hε
    have htop : Tendsto (fun R : ℝ ↦ ∫ x in (a + ε)..(b - ε), g ((x : ℂ) + (R : ℂ) * Complex.I))
        atTop (nhds 0) := by
      let C_v := max 1 (((b - a) / 2) ^ min α 0) * max 1 (((b - a) / 2) ^ min β 0) *
        max 1 ((b - a + 1) ^ |α|) * max 1 ((b - a + 1) ^ |β|) * C
      have hCv_nn : 0 ≤ C_v := by positivity
      let K_top := C_v * 2 * (b - a) * Real.exp ω
      have hlim_top : Tendsto (fun R : ℝ ↦
          K_top * ((1 + R) ^ (|α| + |β| + (M : ℝ)) * Real.exp (-ω * (1 + R))))
          atTop (nhds 0) := by
        simpa using
          ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (|α| + |β| + (M : ℝ)) ω hω).comp
            (Filter.tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul K_top
      refine squeeze_zero_norm' ?_ hlim_top
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      have hbd_x : ∀ x ∈ Set.uIoc (a + ε) (b - ε),
          ‖g ((x : ℂ) + (R : ℂ) * Complex.I)‖ ≤
            (C_v * 2 * Real.exp ω) *
              ((1 + R) ^ (|α| + |β| + (M : ℝ)) * Real.exp (-ω * (1 + R))) := by
        intro x hx
        rw [Set.uIoc_of_le (by linarith [hε.1, hε.2])] at hx
        have h1 := norm_kangShaoIntegrand_vert_le (ω := ω) (α := α) (β := β) (x₀ := x)
          hab hf_bound ⟨by linarith [hx.1, hε.1], by linarith [hx.2, hε.1]⟩ (by linarith : 0 < R)
        have hR_sum : R ^ min α 0 + R ^ min β 0 ≤ 2 := by
          have ha := Real.rpow_le_one_of_one_le_of_nonpos hR (min_le_right α 0)
          have hb := Real.rpow_le_one_of_one_le_of_nonpos hR (min_le_right β 0)
          linarith
        have hexp_s : Real.exp ω * Real.exp (-ω * (1 + R)) = Real.exp (-ω * R) := by
          rw [← Real.exp_add]; congr 1; ring
        refine le_trans h1 ?_
        have h1R_nn : 0 ≤ (1 + R) ^ (|α| + |β| + (M : ℝ)) :=
          Real.rpow_nonneg (by linarith) _
        calc C_v * ((R ^ min α 0 + R ^ min β 0) * (1 + R) ^ (|α| + |β| + (M : ℝ)) *
              Real.exp (-ω * R))
            ≤ C_v * (2 * (1 + R) ^ (|α| + |β| + (M : ℝ)) *
                (Real.exp ω * Real.exp (-ω * (1 + R)))) := by
              rw [hexp_s]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hR_sum h1R_nn) (Real.exp_nonneg _)) hCv_nn
          _ = (C_v * 2 * Real.exp ω) *
                ((1 + R) ^ (|α| + |β| + (M : ℝ)) * Real.exp (-ω * (1 + R))) := by ring
      have h1R_nn : 0 ≤ (1 + R) ^ (|α| + |β| + (M : ℝ)) * Real.exp (-ω * (1 + R)) :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_nonneg _)
      have hab_eps : 0 ≤ (b - ε) - (a + ε) := by linarith [hε.1, hε.2]
      calc ‖∫ x in (a + ε)..(b - ε), g ((x : ℂ) + (R : ℂ) * Complex.I)‖
          ≤ ((C_v * 2 * Real.exp ω) *
              ((1 + R) ^ (|α| + |β| + (M : ℝ)) * Real.exp (-ω * (1 + R)))) *
              |(b - ε) - (a + ε)| := intervalIntegral.norm_integral_le_of_norm_le_const hbd_x
        _ ≤ ((C_v * 2 * Real.exp ω) *
              ((1 + R) ^ (|α| + |β| + (M : ℝ)) * Real.exp (-ω * (1 + R)))) * (b - a) := by
            rw [abs_of_nonneg hab_eps]
            exact mul_le_mul_of_nonneg_left (by linarith [hε.1])
              (mul_nonneg (by positivity) h1R_nn)
        _ = K_top * ((1 + R) ^ (|α| + |β| + (M : ℝ)) * Real.exp (-ω * (1 + R))) := by
            dsimp [K_top]; ring
    have h_int : ∀ x₀ ∈ Set.Icc a b,
        IntegrableOn (fun y : ℝ ↦ g ((x₀ : ℂ) + (y : ℂ) * Complex.I)) (Set.Ioi (0 : ℝ)) :=
      fun x₀ hx₀ ↦ (kangShao_vert_bound_integrableOn (a := a) (b := b) (C := C) M hω hα hβ).mono'
        (kangShao_ray_aestronglyMeasurable hf_holo hx₀)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using
          norm_kangShaoIntegrand_vert_le hab hf_bound hx₀ hy)
    have hrhs := (htop.add ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      (h_int (a + ε) ⟨by linarith [hε.1], by linarith [hε.1, hε.2, hab]⟩) tendsto_id).const_mul
      Complex.I)).sub ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      (h_int (b - ε) ⟨by linarith [hε.1, hε.2, hab], by linarith [hε.1]⟩) tendsto_id).const_mul
      Complex.I)
    rw [zero_add] at hrhs
    have hev : (fun _ : ℝ ↦ ∫ x in (a + ε)..(b - ε), g (x : ℂ)) =ᶠ[atTop]
        (fun R : ℝ ↦ (∫ x in (a + ε)..(b - ε), g ((x : ℂ) + (R : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (0 : ℝ)..R,
            g (((a + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (0 : ℝ)..R,
            g (((b - ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      exact kangShao_rect_eq hf_holo hε hR
    exact tendsto_nhds_unique
      (tendsto_const_nhds (x := ∫ x in (a + ε)..(b - ε), g (x : ℂ)).congr' hev) hrhs
  have h0_gt : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hL_tend := kangShao_vert_tendsto hab hω hα hβ hf_holo hf_bound ⟨le_rfl, hab.le⟩
    (by simpa using (tendsto_const_nhds (x := a)).add h0_gt)
    (by filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (b - a) / 2)] with ε hε
        exact ⟨by linarith [hε.1], by linarith [hε.1, hε.2, hab]⟩)
  have hR_tend := kangShao_vert_tendsto hab hω hα hβ hf_holo hf_bound ⟨hab.le, le_rfl⟩
    (by simpa using (tendsto_const_nhds (x := b)).sub h0_gt)
    (by filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (b - a) / 2)] with ε hε
        exact ⟨by linarith [hε.1, hε.2, hab], by linarith [hε.1]⟩)
  have heq_y : ∫ x in a..b, g (x : ℂ) =
      Complex.I * (∫ y in Set.Ioi (0 : ℝ), g ((a : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in Set.Ioi (0 : ℝ), g ((b : ℂ) + (y : ℂ) * Complex.I)) := by
    refine tendsto_nhds_unique (kangShao_horiz_tendsto hab hα hβ hf_holo)
      (((hL_tend.const_mul Complex.I).sub (hR_tend.const_mul Complex.I)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (b - a) / 2)] with ε hε
    exact (h_eps ε hε).symm
  have hL_sub : Complex.I * (∫ y in Set.Ioi (0 : ℝ), g ((a : ℂ) + (y : ℂ) * Complex.I)) =
      (Complex.I ^ ((α + 1 : ℝ) : ℂ) / (ω : ℂ) ^ ((α + 1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ω * a) *
        (∫ p in Set.Ioi (0 : ℝ), ((b : ℂ) - a - Complex.I * (p / ω)) ^ (β : ℂ) *
          f (a + Complex.I * (p / ω)) * (p : ℂ) ^ (α : ℂ) * Complex.exp (-p)) := by
    let intL := ∫ p in Set.Ioi (0 : ℝ), ((b : ℂ) - a - Complex.I * (p / ω)) ^ (β : ℂ) *
      f (a + Complex.I * (p / ω)) * (p : ℂ) ^ (α : ℂ) * Complex.exp (-p)
    have hmul := MeasureTheory.integral_comp_mul_left_Ioi
      (fun p : ℝ ↦ ((b : ℂ) - a - Complex.I * (p / ω)) ^ (β : ℂ) *
        f (a + Complex.I * (p / ω)) * (p : ℂ) ^ (α : ℂ) * Complex.exp (-p)) 0 hω
    rw [mul_zero, Complex.real_smul, Complex.ofReal_inv] at hmul
    have hL_pt : ∀ y ∈ Set.Ioi (0 : ℝ), g ((a : ℂ) + (y : ℂ) * Complex.I) =
        ((Complex.I ^ (α : ℂ) / (ω : ℂ) ^ (α : ℂ)) * Complex.exp (Complex.I * ω * a)) *
          (((b : ℂ) - a - Complex.I * ((ω * y : ℝ) / ω)) ^ (β : ℂ) *
            f (a + Complex.I * ((ω * y : ℝ) / ω)) * ((ω * y : ℝ) : ℂ) ^ (α : ℂ) *
            Complex.exp (-(ω * y : ℝ))) := by
      intro y hy
      have hy0 : 0 < y := hy
      have hω0 : (ω : ℂ) ^ (α : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hω.ne'))
      have hargI : Complex.I.arg ∈ Set.Ioo (-Real.pi) Real.pi := by
        rw [Complex.arg_I]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have h1 : ((a : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ) = Complex.I * (y : ℂ) := by ring
      have h2 : (b : ℂ) - ((a : ℂ) + (y : ℂ) * Complex.I) =
          (b : ℂ) - a - Complex.I * ((ω * y : ℝ) / ω) := by push_cast; field_simp [hω.ne']; ring
      have h3 : Complex.exp (Complex.I * (ω : ℂ) * ((a : ℂ) + (y : ℂ) * Complex.I)) =
          Complex.exp (Complex.I * ω * a) * Complex.exp (-(ω * y : ℝ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast
        linear_combination (ω : ℂ) * (y : ℂ) * Complex.I_mul_I
      have h4 : (a : ℂ) + (y : ℂ) * Complex.I = a + Complex.I * ((ω * y : ℝ) / ω) := by
        push_cast; field_simp [hω.ne']
      have h5 : (Complex.I * (y : ℂ)) ^ (α : ℂ) =
          (Complex.I ^ (α : ℂ) / (ω : ℂ) ^ (α : ℂ)) * ((ω * y : ℝ) : ℂ) ^ (α : ℂ) := by
        rw [cpow_unit_mul_ofReal_nonneg Complex.I_ne_zero hargI hy0.le (α : ℂ), Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hω.le hy0.le (α : ℂ)]; field_simp [hω0]
      dsimp [g, kangShaoIntegrand]; rw [h1, h2, h3, h4, h5]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hL_pt, integral_const_mul, hmul]
    change Complex.I * (((Complex.I ^ (α : ℂ) / (ω : ℂ) ^ (α : ℂ)) *
        Complex.exp (Complex.I * ω * a)) * ((ω : ℂ)⁻¹ * intL)) =
      (Complex.I ^ ((α + 1 : ℝ) : ℂ) / (ω : ℂ) ^ ((α + 1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ω * a) * intL
    rw [← leftRayPrefactor_eq hω α]; ring
  have hR_sub : -Complex.I * (∫ y in Set.Ioi (0 : ℝ), g ((b : ℂ) + (y : ℂ) * Complex.I)) =
      -(Complex.I ^ ((β - 1 : ℝ) : ℂ) /
          ((-1 : ℂ) ^ ((β - 1 : ℝ) : ℂ) * (ω : ℂ) ^ ((β + 1 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ω * b) *
        (∫ p in Set.Ioi (0 : ℝ), ((b : ℂ) - a + Complex.I * (p / ω)) ^ (α : ℂ) *
          f (b + Complex.I * (p / ω)) * (p : ℂ) ^ (β : ℂ) * Complex.exp (-p)) := by
    let intR := ∫ p in Set.Ioi (0 : ℝ), ((b : ℂ) - a + Complex.I * (p / ω)) ^ (α : ℂ) *
      f (b + Complex.I * (p / ω)) * (p : ℂ) ^ (β : ℂ) * Complex.exp (-p)
    have hmul := MeasureTheory.integral_comp_mul_left_Ioi
      (fun p : ℝ ↦ ((b : ℂ) - a + Complex.I * (p / ω)) ^ (α : ℂ) *
        f (b + Complex.I * (p / ω)) * (p : ℂ) ^ (β : ℂ) * Complex.exp (-p)) 0 hω
    rw [mul_zero, Complex.real_smul, Complex.ofReal_inv] at hmul
    have hR_pt : ∀ y ∈ Set.Ioi (0 : ℝ), g ((b : ℂ) + (y : ℂ) * Complex.I) =
        (((-Complex.I) ^ (β : ℂ) / (ω : ℂ) ^ (β : ℂ)) * Complex.exp (Complex.I * ω * b)) *
          (((b : ℂ) - a + Complex.I * ((ω * y : ℝ) / ω)) ^ (α : ℂ) *
            f (b + Complex.I * ((ω * y : ℝ) / ω)) * ((ω * y : ℝ) : ℂ) ^ (β : ℂ) *
            Complex.exp (-(ω * y : ℝ))) := by
      intro y hy
      have hy0 : 0 < y := hy
      have hω0 : (ω : ℂ) ^ (β : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hω.ne'))
      have hargnI : (-Complex.I).arg ∈ Set.Ioo (-Real.pi) Real.pi := by
        rw [Complex.arg_neg_I]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have h1 : ((b : ℂ) + (y : ℂ) * Complex.I) - (a : ℂ) =
          (b : ℂ) - a + Complex.I * ((ω * y : ℝ) / ω) := by push_cast; field_simp [hω.ne']; ring
      have h2 : (b : ℂ) - ((b : ℂ) + (y : ℂ) * Complex.I) = -Complex.I * (y : ℂ) := by ring
      have h3 : Complex.exp (Complex.I * (ω : ℂ) * ((b : ℂ) + (y : ℂ) * Complex.I)) =
          Complex.exp (Complex.I * ω * b) * Complex.exp (-(ω * y : ℝ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast
        linear_combination (ω : ℂ) * (y : ℂ) * Complex.I_mul_I
      have h4 : (b : ℂ) + (y : ℂ) * Complex.I = b + Complex.I * ((ω * y : ℝ) / ω) := by
        push_cast; field_simp [hω.ne']
      have h5 : (-Complex.I * (y : ℂ)) ^ (β : ℂ) =
          ((-Complex.I) ^ (β : ℂ) / (ω : ℂ) ^ (β : ℂ)) * ((ω * y : ℝ) : ℂ) ^ (β : ℂ) := by
        rw [cpow_unit_mul_ofReal_nonneg (neg_ne_zero.mpr Complex.I_ne_zero) hargnI hy0.le (β : ℂ),
          Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hω.le hy0.le (β : ℂ)]; field_simp [hω0]
      dsimp [g, kangShaoIntegrand]; rw [h1, h2, h3, h4, h5]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hR_pt, integral_const_mul, hmul]
    change -Complex.I * ((((-Complex.I) ^ (β : ℂ) / (ω : ℂ) ^ (β : ℂ)) *
        Complex.exp (Complex.I * ω * b)) * ((ω : ℂ)⁻¹ * intR)) =
      -(Complex.I ^ ((β - 1 : ℝ) : ℂ) /
        ((-1 : ℂ) ^ ((β - 1 : ℝ) : ℂ) * (ω : ℂ) ^ ((β + 1 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ω * b) * intR
    rw [← rightRayPrefactor_eq hω β]; ring
  change ∫ x in a..b, g (x : ℂ) = _
  rw [heq_y, sub_eq_add_neg, ← neg_mul, hL_sub, hR_sub]; ring

/-! ### Oscillatory cusp integral splitting and leading-order `ω^{-(α+2)}` asymptotic -/

/-- Real part of the oscillatory cusp integral `\Re \int_0^{u_\infty} F(u_2) |u_1 - u_2|^{\alpha+1}
e^{i \omega u_2}\,du_2`. -/
noncomputable def oscillatoryCuspIntegral (α ω u₁ u_inf : ℝ) (F : ℝ → ℝ) : ℝ :=
  Complex.re (∫ u₂ in (0 : ℝ)..u_inf,
    (F u₂ : ℂ) * (|u₁ - u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * ω * u₂))

@[simp]
theorem oscillatoryCuspIntegral_apply (α ω u₁ u_inf : ℝ) (F : ℝ → ℝ) :
    oscillatoryCuspIntegral α ω u₁ u_inf F =
      Complex.re (∫ u₂ in (0 : ℝ)..u_inf,
        (F u₂ : ℂ) * (|u₁ - u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * ω * u₂)) := by
  unfold oscillatoryCuspIntegral; rfl

/-- Complex branch decomposition of the oscillatory cusp integral around `u₁ ∈ (0, u_∞)`
(, Eq. (A2)). -/
theorem complexOscillatoryCuspIntegral_split {α ω u₁ u_inf : ℝ} {F : ℝ → ℝ}
    (hu₁_pos : 0 < u₁) (hu₁_lt : u₁ < u_inf)
    (hint : IntervalIntegrable (fun u₂ : ℝ ↦
      (F u₂ : ℂ) * (|u₁ - u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * ω * u₂))
      volume 0 u_inf) :
    (∫ u₂ in (0 : ℝ)..u_inf,
        (F u₂ : ℂ) * (|u₁ - u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * ω * u₂)) =
      (∫ u₂ in (0 : ℝ)..u₁,
          (F u₂ : ℂ) * ((u₁ - u₂ : ℝ) : ℂ) ^ ((α + 1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ω * u₂)) +
        (∫ u₂ in u₁..u_inf,
          (F u₂ : ℂ) * ((u₂ - u₁ : ℝ) : ℂ) ^ ((α + 1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ω * u₂)) := by
  have hu₁_mem : u₁ ∈ Set.uIcc (0 : ℝ) u_inf := by
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨hu₁_pos.le, hu₁_lt.le⟩
  obtain ⟨h1, h2⟩ := (IntervalIntegrable.trans_iff hu₁_mem).mp hint
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_; filter_upwards with u₂ hu₂
    rw [Set.uIoc_of_le hu₁_pos.le] at hu₂
    rw [abs_of_nonneg (by linarith [hu₂.2]), Complex.ofReal_cpow (by linarith [hu₂.2])]
  · refine intervalIntegral.integral_congr_ae ?_; filter_upwards with u₂ hu₂
    rw [Set.uIoc_of_le hu₁_lt.le] at hu₂
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hu₂.1]),
      Complex.ofReal_cpow (by linarith [hu₂.1])]

/-- Decomposition `\mathcal{I}_-(u_1) + \mathcal{I}_+(u_1)` of `oscillatoryCuspIntegral` around
the coalescence point `u_1 \in (0, u_\infty)`. -/
theorem oscillatoryCuspIntegral_split {α ω u₁ u_inf : ℝ} {F : ℝ → ℝ}
    (hu₁_pos : 0 < u₁) (hu₁_lt : u₁ < u_inf)
    (hint : IntervalIntegrable (fun u₂ : ℝ ↦
      (F u₂ : ℂ) * (|u₁ - u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * ω * u₂))
      volume 0 u_inf) :
    oscillatoryCuspIntegral α ω u₁ u_inf F =
      Complex.re (∫ u₂ in (0 : ℝ)..u₁,
          (F u₂ : ℂ) * ((u₁ - u₂ : ℝ) : ℂ) ^ ((α + 1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ω * u₂)) +
        Complex.re (∫ u₂ in u₁..u_inf,
          (F u₂ : ℂ) * ((u₂ - u₁ : ℝ) : ℂ) ^ ((α + 1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ω * u₂)) := by
  rw [oscillatoryCuspIntegral_apply, complexOscillatoryCuspIntegral_split hu₁_pos hu₁_lt hint,
    Complex.add_re]

private lemma norm_analytic_ray_bound {F_ℂ : ℂ → ℂ} {c C : ℝ} {M k : ℕ}
    (hF_an : AnalyticAt ℂ F_ℂ (c : ℂ))
    (hF_bound : ∀ y : ℝ, 0 ≤ y → ‖F_ℂ ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + y) ^ M)
    (hF_van : ∀ j < k, iteratedDeriv j F_ℂ (c : ℂ) = 0) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ y : ℝ, 0 ≤ y →
      ‖F_ℂ ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C' * y ^ k * (1 + y) ^ M := by
  let g : ℂ → ℂ := fun w ↦ F_ℂ (w + (c : ℂ))
  have hg_an : AnalyticAt ℂ g 0 := by
    simpa [g, sub_eq_add_neg] using hF_an.comp_sub (-(c : ℂ))
  obtain ⟨G, hGa, hG⟩ := hg_an.exists_eq_sum_add_pow_mul k
  have hg_van : ∀ i ∈ Finset.range k, iteratedDeriv i g 0 = 0 := by
    intro i hi
    have hcomp := congrFun (iteratedDeriv_comp_add_const (n := i) (f := F_ℂ) (s := (c : ℂ))) 0
    simpa [g] using hcomp.trans (by simpa using hF_van i (Finset.mem_range.mp hi))
  obtain ⟨δ, hδ_pos, hG_bd⟩ := Metric.continuousAt_iff.mp hGa.continuousAt 1 zero_lt_one
  let r₀ := min 1 (δ / 2)
  have hr₀ : 0 < r₀ := lt_min zero_lt_one (by linarith)
  let C' := max (‖G 0‖ + 1) (max 0 C / r₀ ^ k)
  refine ⟨C', le_trans (by positivity) (le_max_left _ _), fun y hy ↦ ?_⟩
  rcases le_or_gt y r₀ with hy_le | hy_gt
  · have hy_ball : dist ((y : ℂ) * Complex.I) 0 < δ := by
      rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hy]; linarith [min_le_right 1 (δ / 2)]
    have hGn : ‖G ((y : ℂ) * Complex.I)‖ ≤ ‖G 0‖ + 1 := by
      have h1 := hG_bd hy_ball; rw [dist_eq_norm] at h1
      linarith [norm_sub_norm_le (G ((y : ℂ) * Complex.I)) (G 0)]
    have hF_eq : F_ℂ ((c : ℂ) + (y : ℂ) * Complex.I) =
        ((y : ℂ) * Complex.I) ^ k * G ((y : ℂ) * Complex.I) := by
      have hsum0 : (∑ i ∈ Finset.range k,
          (((y : ℂ) * Complex.I) ^ i / (i.factorial : ℂ)) • iteratedDeriv i g 0) = 0 :=
        Finset.sum_eq_zero (fun i hi ↦ by simp [hg_van i hi])
      have hG0 := hG ((y : ℂ) * Complex.I)
      rw [hsum0, zero_add] at hG0
      simpa [g, add_comm] using hG0
    rw [hF_eq, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hy]
    have h1y : 1 ≤ (1 + y) ^ M := one_le_pow₀ (by linarith)
    calc y ^ k * ‖G ((y : ℂ) * Complex.I)‖
        ≤ (‖G 0‖ + 1) * y ^ k * 1 := by nlinarith [pow_nonneg hy k]
      _ ≤ C' * y ^ k * (1 + y) ^ M := by
          have := le_max_left (‖G 0‖ + 1) (max 0 C / r₀ ^ k); gcongr
  · have hC_le : max 0 C ≤ C' * r₀ ^ k := (div_le_iff₀ (pow_pos hr₀ k)).mp (le_max_right _ _)
    calc ‖F_ℂ ((c : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ C * (1 + y) ^ M := hF_bound y hy
      _ ≤ max 0 C * (1 + y) ^ M := by gcongr; exact le_max_right _ _
      _ ≤ (C' * r₀ ^ k) * (1 + y) ^ M := by gcongr
      _ ≤ C' * y ^ k * (1 + y) ^ M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hy_gt.le k)
              (le_trans (by positivity) (le_max_left _ _)))
            (pow_nonneg (by linarith) M)

private lemma ray_integral_mul_rpow_tendsto_zero {α s C₀ : ℝ} {M k : ℕ}
    {F_ℂ : ℂ → ℂ} {c sign : ℝ}
    (hs : 0 < s) (hk : α + 2 < (k : ℝ)) (hC₀ : 0 ≤ C₀)
    (hbd : ∀ y : ℝ, 0 ≤ y → ‖F_ℂ ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₀ * y ^ k * (1 + y) ^ M) :
    Tendsto (fun ω : ℝ ↦
        (ω ^ (α + 2) : ℝ) * ‖∫ p in Set.Ioi (0 : ℝ),
          ((s : ℂ) + (sign : ℂ) * Complex.I * (p / ω)) ^ ((α + 1 : ℝ) : ℂ) *
            F_ℂ ((c : ℂ) + Complex.I * (p / ω)) * Complex.exp (-p)‖)
      atTop (nhds 0) := by
  let K₁ := max 1 (s + |sign| + 1)
  have hK₁ : 1 ≤ K₁ := le_max_left _ _
  let C_int := C₀ * max (s ^ (α + 1)) (K₁ ^ |α + 1|)
  let dom : ℝ → ℝ := fun p ↦
    C_int * (p ^ (k : ℝ) * (1 + p) ^ (|α + 1| + (M : ℝ)) * Real.exp (-1 * p))
  have hdom_int : IntegrableOn dom (Set.Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_one_add_rpow_exp_neg (by linarith : -1 < (k : ℝ))
      zero_lt_one).const_mul _
  have hlim0 : Tendsto (fun ω : ℝ ↦ (∫ p in Set.Ioi (0 : ℝ), dom p) * ω ^ (α + 2 - (k : ℝ)))
      atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < (k : ℝ) - (α + 2))).congr
      (fun ω ↦ by congr 1; ring)).const_mul (∫ p in Set.Ioi (0 : ℝ), dom p)
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ω hω
  rw [Real.norm_of_nonneg (by positivity)]
  have hω_pos : 0 < ω := by linarith
  have hpt : ∀ p ∈ Set.Ioi (0 : ℝ),
      ‖((s : ℂ) + (sign : ℂ) * Complex.I * (p / ω)) ^ ((α + 1 : ℝ) : ℂ) *
        F_ℂ ((c : ℂ) + Complex.I * (p / ω)) * Complex.exp (-p)‖ ≤ dom p * ω ^ (-(k : ℝ)) := by
    intro p hp
    have hp0 : 0 < p := hp
    have hpw : 0 ≤ p / ω := div_nonneg hp0.le hω_pos.le
    have hw_lo : s ≤ ‖(s : ℂ) + (sign : ℂ) * Complex.I * (p / ω)‖ := by
      have hre := Complex.abs_re_le_norm ((s : ℂ) + (sign : ℂ) * Complex.I * (p / ω))
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero] at hre
      simpa [abs_of_pos hs] using hre
    have hw_hi : ‖(s : ℂ) + (sign : ℂ) * Complex.I * (p / ω)‖ ≤ K₁ * (1 + p) := by
      calc ‖(s : ℂ) + (sign : ℂ) * Complex.I * (p / ω)‖
          ≤ ‖(s : ℂ)‖ + ‖(sign : ℂ) * Complex.I * ((p : ℂ) / (ω : ℂ))‖ := norm_add_le _ _
        _ ≤ s + |sign| * p := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, norm_mul, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, norm_div,
              Complex.norm_real, Real.norm_of_nonneg hp0.le,
              Complex.norm_real, Real.norm_of_nonneg hω_pos.le]
            gcongr; exact div_le_self hp0.le hω
        _ ≤ K₁ * (1 + p) := by
            have := le_max_right (1 : ℝ) (s + |sign| + 1); nlinarith [abs_nonneg sign]
    have hp1 := norm_cpow_ofReal_le_one_add hs hw_lo hK₁ hp0.le hw_hi (α + 1)
    have hF_n : ‖F_ℂ ((c : ℂ) + Complex.I * ((p : ℂ) / (ω : ℂ)))‖ ≤
        C₀ * (p ^ (k : ℝ) * (1 + p) ^ (M : ℝ)) * ω ^ (-(k : ℝ)) := by
      rw [show (c : ℂ) + Complex.I * ((p : ℂ) / (ω : ℂ)) =
        (c : ℂ) + ((p / ω : ℝ) : ℂ) * Complex.I by push_cast; ring]
      calc ‖F_ℂ ((c : ℂ) + ((p / ω : ℝ) : ℂ) * Complex.I)‖
          ≤ C₀ * (p / ω) ^ k * (1 + p / ω) ^ M := hbd (p / ω) hpw
        _ ≤ C₀ * (p / ω) ^ k * (1 + p) ^ M := by gcongr; exact div_le_self hp0.le hω
        _ = C₀ * (p ^ (k : ℝ) * (1 + p) ^ (M : ℝ)) * ω ^ (-(k : ℝ)) := by
            rw [div_pow, ← Real.rpow_natCast p k, ← Real.rpow_natCast ω k,
              ← Real.rpow_natCast (1 + p) M, Real.rpow_neg hω_pos.le, div_eq_mul_inv]; ring
    have hexp_n : ‖Complex.exp (-p)‖ = Real.exp (-1 * p) := by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]; congr 1; ring
    rw [norm_mul, norm_mul, hexp_n]; dsimp [dom, C_int]
    calc ‖((s : ℂ) + (sign : ℂ) * Complex.I * (p / ω)) ^ ((α + 1 : ℝ) : ℂ)‖ *
          ‖F_ℂ ((c : ℂ) + Complex.I * (p / ω))‖ * Real.exp (-1 * p)
        ≤ (max (s ^ (α + 1)) (K₁ ^ |α + 1|) * (1 + p) ^ |α + 1|) *
            (C₀ * (p ^ (k : ℝ) * (1 + p) ^ (M : ℝ)) * ω ^ (-(k : ℝ))) *
              Real.exp (-1 * p) := by gcongr
      _ = C₀ * max (s ^ (α + 1)) (K₁ ^ |α + 1|) *
            (p ^ (k : ℝ) * ((1 + p) ^ |α + 1| * (1 + p) ^ (M : ℝ)) * Real.exp (-1 * p)) *
            ω ^ (-(k : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add (by linarith)]
  calc ω ^ (α + 2) * ‖∫ p in Set.Ioi (0 : ℝ),
        ((s : ℂ) + (sign : ℂ) * Complex.I * (p / ω)) ^ ((α + 1 : ℝ) : ℂ) *
          F_ℂ ((c : ℂ) + Complex.I * (p / ω)) * Complex.exp (-p)‖
      ≤ ω ^ (α + 2) * ∫ p in Set.Ioi (0 : ℝ), dom p * ω ^ (-(k : ℝ)) := by
        gcongr
        exact norm_integral_le_of_norm_le (hdom_int.mul_const _)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp using hpt p hp)
    _ = (∫ p in Set.Ioi (0 : ℝ), dom p) * (ω ^ (α + 2) * ω ^ (-(k : ℝ))) := by
        rw [integral_mul_const]; ring
    _ = (∫ p in Set.Ioi (0 : ℝ), dom p) * ω ^ (α + 2 - (k : ℝ)) := by
        rw [← Real.rpow_add hω_pos, sub_eq_add_neg]

private lemma mid_integral_tendsto {α u₁ u_inf C : ℝ} {M : ℕ} {F_ℂ : ℂ → ℂ}
    (hα : -1 < α) (hu₁_pos : 0 < u₁) (hu₁_lt : u₁ < u_inf) (hC : 0 ≤ C)
    (hF_holo : AnalyticOn ℂ F_ℂ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ u_inf ∧ 0 ≤ z.im})
    (hbd : ∀ y : ℝ, 0 ≤ y → ‖F_ℂ ((u₁ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + y) ^ M) :
    Tendsto (fun ω : ℝ ↦ ∫ p in Set.Ioi (0 : ℝ),
        F_ℂ ((u₁ : ℂ) + Complex.I * (p / ω)) * (p : ℂ) ^ ((α + 1 : ℝ) : ℂ) * Complex.exp (-p))
      atTop (nhds (F_ℂ (u₁ : ℂ) * (Real.Gamma (α + 2) : ℂ))) := by
  let S := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ u_inf ∧ 0 ≤ z.im}
  have hu₁_S : (u₁ : ℂ) ∈ S := ⟨by simp [hu₁_pos.le], by simp [hu₁_lt.le], by simp⟩
  let bound : ℝ → ℝ := fun p ↦ C * (p ^ (α + 1) * (1 + p) ^ (M : ℝ) * Real.exp (-1 * p))
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_one_add_rpow_exp_neg (by linarith) zero_lt_one).const_mul C
  have hlim_val : (∫ p in Set.Ioi (0 : ℝ),
      F_ℂ (u₁ : ℂ) * (p : ℂ) ^ ((α + 1 : ℝ) : ℂ) * Complex.exp (-p)) =
      F_ℂ (u₁ : ℂ) * (Real.Gamma (α + 2) : ℂ) := by
    simp_rw [mul_assoc]; rw [integral_const_mul]; congr 1
    have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < α + 2) zero_lt_one
    rw [div_one, Real.one_rpow, one_mul] at hg
    have hpt : ∀ p ∈ Set.Ioi (0 : ℝ),
        (p : ℂ) ^ ((α + 1 : ℝ) : ℂ) * Complex.exp (-p) =
          ((p ^ ((α + 2) - 1) * Real.exp (-(1 * p)) : ℝ) : ℂ) := by
      intro p hp
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt hp), Complex.ofReal_exp]
      congr 2 <;> push_cast <;> ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hof :
        (∫ p : ℝ in Set.Ioi (0 : ℝ), ((p ^ ((α + 2) - 1) * Real.exp (-(1 * p)) : ℝ) : ℂ)) =
          ((∫ p : ℝ in Set.Ioi (0 : ℝ), p ^ ((α + 2) - 1) * Real.exp (-(1 * p)) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof, hg]
  rw [← hlim_val]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
    refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_) measurableSet_Ioi
    have hp0 : 0 < p := hp
    have hz_cont : Continuous (fun t : ℝ ↦ (u₁ : ℂ) + Complex.I * ((t : ℂ) / (ω : ℂ))) :=
      continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.div_const (ω : ℂ)))
    have hmap :
        MapsTo (fun t : ℝ ↦ (u₁ : ℂ) + Complex.I * ((t : ℂ) / (ω : ℂ))) (Set.Ioi (0 : ℝ)) S :=
      fun t ht ↦ ⟨by simp [hu₁_pos.le], by simp [hu₁_lt.le], by
        dsimp only; rw [← Complex.ofReal_div]; simp [div_nonneg ht.le hω.le]⟩
    have h1 : ContinuousWithinAt
        (fun t : ℝ ↦ F_ℂ ((u₁ : ℂ) + Complex.I * ((t : ℂ) / (ω : ℂ)))) (Set.Ioi (0 : ℝ)) p :=
      (hF_holo.continuousOn.comp hz_cont.continuousOn hmap) p hp
    have h2 : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ ((α + 1 : ℝ) : ℂ)) p :=
      (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hp0)).comp
        Complex.continuous_ofReal.continuousAt
    have h3 : ContinuousAt (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) p :=
      (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousAt
    exact (h1.mul h2.continuousWithinAt).mul h3.continuousWithinAt
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ω hω
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have hp0 : 0 < p := hp
    have hexp_n : ‖Complex.exp (-p)‖ = Real.exp (-1 * p) := by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]; congr 1; ring
    have hp_n : ‖(p : ℂ) ^ ((α + 1 : ℝ) : ℂ)‖ = p ^ (α + 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.ofReal_re]
    have hF_n : ‖F_ℂ ((u₁ : ℂ) + Complex.I * ((p : ℂ) / (ω : ℂ)))‖ ≤ C * (1 + p) ^ (M : ℝ) := by
      rw [show (u₁ : ℂ) + Complex.I * ((p : ℂ) / (ω : ℂ)) =
        (u₁ : ℂ) + ((p / ω : ℝ) : ℂ) * Complex.I by push_cast; ring, Real.rpow_natCast]
      calc ‖F_ℂ ((u₁ : ℂ) + ((p / ω : ℝ) : ℂ) * Complex.I)‖
          ≤ C * (1 + p / ω) ^ M := hbd (p / ω) (div_nonneg hp0.le (by linarith))
        _ ≤ C * (1 + p) ^ M := by gcongr; exact div_le_self hp0.le hω
    rw [norm_mul, norm_mul, hp_n, hexp_n]; dsimp [bound]
    calc ‖F_ℂ ((u₁ : ℂ) + Complex.I * (p / ω))‖ * p ^ (α + 1) * Real.exp (-1 * p)
        ≤ (C * (1 + p) ^ (M : ℝ)) * p ^ (α + 1) * Real.exp (-1 * p) := by gcongr
      _ = C * (p ^ (α + 1) * (1 + p) ^ (M : ℝ) * Real.exp (-1 * p)) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have hlim_arg : Tendsto (fun ω : ℝ ↦ (u₁ : ℂ) + Complex.I * ((p / ω : ℝ) : ℂ))
        atTop (nhds (u₁ : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (u₁ : ℂ))).add
        ((tendsto_const_nhds (x := Complex.I)).mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_const_nhds.div_atTop tendsto_id)))
    have hmem : ∀ᶠ ω : ℝ in atTop, (u₁ : ℂ) + Complex.I * ((p / ω : ℝ) : ℂ) ∈ S := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
      exact ⟨by simp [hu₁_pos.le], by simp [hu₁_lt.le], by simp [div_nonneg hp.le hω.le]⟩
    have hcF : Tendsto (fun ω : ℝ ↦ F_ℂ ((u₁ : ℂ) + Complex.I * ((p / ω : ℝ) : ℂ)))
        atTop (nhds (F_ℂ (u₁ : ℂ))) :=
      (hF_holo.continuousOn (u₁ : ℂ) hu₁_S).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlim_arg, hmem⟩)
    simpa using (hcF.mul tendsto_const_nhds).mul tendsto_const_nhds

/-- Complex leading-order `\omega^{-(\alpha+2)}` asymptotic extraction for the oscillatory cusp
integral (Appendix A): when `F` extends holomorphically to
`{z | 0 ≤ z.re ∧ z.re ≤ u_inf ∧ 0 ≤ z.im}` with polynomial vertical growth and vanishes to order
`k > \alpha + 2` at both `0` and `u_\infty`,
`\omega^{\alpha+2} \int_0^{u_\infty} F(u_2) |u_1 - u_2|^{\alpha+1} e^{i\omega u_2}\,du_2 +
2 \cos(\pi\alpha/2) F(u_1) \Gamma(\alpha+2) e^{i\omega u_1} \to 0` as `\omega \to \infty`. -/
theorem tendsto_complexOscillatoryCuspIntegral_mul_rpow {α u₁ u_inf C : ℝ} {M k : ℕ}
    {F : ℝ → ℝ} {F_ℂ : ℂ → ℂ}
    (hα : -1 < α) (hk : α + 2 < (k : ℝ))
    (hu₁_pos : 0 < u₁) (hu₁_lt : u₁ < u_inf) (hC : 0 ≤ C)
    (hF_ext : ∀ u ∈ Set.Icc (0 : ℝ) u_inf, F_ℂ (u : ℂ) = (F u : ℂ))
    (hF_holo : AnalyticOn ℂ F_ℂ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ u_inf ∧ 0 ≤ z.im})
    (hF_an0 : AnalyticAt ℂ F_ℂ 0) (hF_anu : AnalyticAt ℂ F_ℂ (u_inf : ℂ))
    (hF_bound : ∀ x ∈ Set.Icc (0 : ℝ) u_inf, ∀ y : ℝ, 0 ≤ y →
      ‖F_ℂ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + y) ^ M)
    (hF_van0 : ∀ j < k, iteratedDeriv j F_ℂ 0 = 0)
    (hF_vanu : ∀ j < k, iteratedDeriv j F_ℂ (u_inf : ℂ) = 0) :
    Tendsto (fun ω : ℝ ↦
        ((ω ^ (α + 2) : ℝ) : ℂ) * (∫ u₂ in (0 : ℝ)..u_inf,
          (F u₂ : ℂ) * (|u₁ - u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * ω * u₂)) +
          ((2 * Real.cos (Real.pi * α / 2) * F u₁ * Real.Gamma (α + 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ω * u₁))
      atTop (nhds 0) := by
  have hα1 : -1 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hF_u₁ : F_ℂ (u₁ : ℂ) = (F u₁ : ℂ) := hF_ext u₁ ⟨hu₁_pos.le, hu₁_lt.le⟩
  obtain ⟨C₀, hC₀, hbd0⟩ := norm_analytic_ray_bound (c := 0) (by simpa using hF_an0)
    (fun y hy ↦ by simpa using hF_bound 0 ⟨le_rfl, by linarith⟩ y hy)
    (fun j hj ↦ by simpa using hF_van0 j hj)
  obtain ⟨Cu, hCu, hbdu⟩ := norm_analytic_ray_bound (c := u_inf) hF_anu
    (fun y hy ↦ hF_bound u_inf ⟨by linarith, le_rfl⟩ y hy) hF_vanu
  let L_int : ℝ → ℂ := fun ω ↦
    ∫ p in Set.Ioi (0 : ℝ), ((u₁ : ℂ) - Complex.I * (p / ω)) ^ ((α + 1 : ℝ) : ℂ) *
      F_ℂ ((0 : ℝ) + Complex.I * (p / ω)) * Complex.exp (-p)
  let M_int : ℝ → ℂ := fun ω ↦
    ∫ p in Set.Ioi (0 : ℝ), F_ℂ ((u₁ : ℂ) + Complex.I * (p / ω)) *
      (p : ℂ) ^ ((α + 1 : ℝ) : ℂ) * Complex.exp (-p)
  let R_int : ℝ → ℂ := fun ω ↦
    ∫ p in Set.Ioi (0 : ℝ),
      (((u_inf - u₁ : ℝ) : ℂ) + Complex.I * (p / ω)) ^ ((α + 1 : ℝ) : ℂ) *
        F_ℂ ((u_inf : ℂ) + Complex.I * (p / ω)) * Complex.exp (-p)
  let Φ : ℝ → ℂ := fun ω ↦
    -Complex.I ^ (α : ℂ) * ((-1 : ℂ) ^ (-(α : ℂ)) + 1) * Complex.exp (Complex.I * ω * u₁)
  have hdecomp : ∀ ω : ℝ, 0 < ω →
      (∫ u₂ in (0 : ℝ)..u_inf,
          (F u₂ : ℂ) * (|u₁ - u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * ω * u₂)) =
        (Complex.I / (ω : ℂ)) * L_int ω +
        (Φ ω / (ω : ℂ) ^ ((α + 2 : ℝ) : ℂ)) * M_int ω +
        -(Complex.I / (ω : ℂ)) * Complex.exp (Complex.I * ω * u_inf) * R_int ω := by
    intro ω hω
    have hint_all : IntervalIntegrable (fun u₂ : ℝ ↦
        (F u₂ : ℂ) * (|u₁ - u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * ω * u₂))
        volume 0 u_inf := by
      have hcont : ContinuousOn (fun u₂ : ℝ ↦
          (F u₂ : ℂ) * (|u₁ - u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * ω * u₂))
          (Set.uIcc 0 u_inf) := by
        rw [Set.uIcc_of_le (by linarith)]
        have hmap0 : MapsTo (fun u₂ : ℝ ↦ (u₂ : ℂ)) (Set.Icc 0 u_inf)
            {z : ℂ | 0 ≤ z.re ∧ z.re ≤ u_inf ∧ 0 ≤ z.im} :=
          fun u₂ hu₂ ↦ ⟨by simp [hu₂.1], by simp [hu₂.2], by simp⟩
        have hF_c : ContinuousOn (fun u₂ : ℝ ↦ (F u₂ : ℂ)) (Set.Icc 0 u_inf) :=
          (hF_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn hmap0).congr
            (fun u₂ hu₂ ↦ (hF_ext u₂ hu₂).symm)
        have hp_c :
            ContinuousOn (fun u₂ : ℝ ↦ ((|u₁ - u₂| ^ (α + 1) : ℝ) : ℂ)) (Set.Icc 0 u_inf) :=
          Complex.continuous_ofReal.continuousOn.comp
            (((continuous_const.sub continuous_id).abs.rpow_const
              (fun _ ↦ Or.inr (by linarith))).continuousOn) (mapsTo_univ _ _)
        exact (hF_c.mul hp_c).mul (Complex.continuous_exp.comp
          ((continuous_const (y := Complex.I * (ω : ℂ))).mul
            Complex.continuous_ofReal)).continuousOn
      exact hcont.intervalIntegrable
    rw [complexOscillatoryCuspIntegral_split hu₁_pos hu₁_lt hint_all]
    have hks1 := kangShao_contour_integral (a := 0) (b := u₁) (α := 0) (β := α + 1)
      hu₁_pos hω (by norm_num) hα1 hC
      (hF_holo.mono (fun z hz ↦ ⟨hz.1, le_trans hz.2.1 hu₁_lt.le, hz.2.2⟩))
      (fun x hx y hy ↦ hF_bound x ⟨hx.1, le_trans hx.2 hu₁_lt.le⟩ y hy)
    have hks2 := kangShao_contour_integral (a := u₁) (b := u_inf) (α := α + 1) (β := 0)
      hu₁_lt hω hα1 (by norm_num) hC
      (hF_holo.mono (fun z hz ↦ ⟨le_trans hu₁_pos.le hz.1, hz.2.1, hz.2.2⟩))
      (fun x hx y hy ↦ hF_bound x ⟨le_trans hu₁_pos.le hx.1, hx.2⟩ y hy)
    have h1_lhs : (∫ u₂ in (0 : ℝ)..u₁,
        (F u₂ : ℂ) * ((u₁ - u₂ : ℝ) : ℂ) ^ ((α + 1 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ω * u₂)) =
        ∫ x in (0 : ℝ)..u₁, ((x : ℂ) - (0 : ℝ)) ^ ((0 : ℝ) : ℂ) *
          (((u₁ : ℝ) : ℂ) - x) ^ ((α + 1 : ℝ) : ℂ) * F_ℂ x * Complex.exp (Complex.I * ω * x) := by
      refine intervalIntegral.integral_congr_ae ?_; filter_upwards with x hx
      rw [Set.uIoc_of_le hu₁_pos.le] at hx
      rw [hF_ext x ⟨hx.1.le, le_trans hx.2 hu₁_lt.le⟩]; simp [Complex.cpow_zero]; ring
    have h2_lhs : (∫ u₂ in u₁..u_inf,
        (F u₂ : ℂ) * ((u₂ - u₁ : ℝ) : ℂ) ^ ((α + 1 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ω * u₂)) =
        ∫ x in u₁..u_inf, ((x : ℂ) - (u₁ : ℝ)) ^ ((α + 1 : ℝ) : ℂ) *
          (((u_inf : ℝ) : ℂ) - x) ^ ((0 : ℝ) : ℂ) * F_ℂ x * Complex.exp (Complex.I * ω * x) := by
      refine intervalIntegral.integral_congr_ae ?_; filter_upwards with x hx
      rw [Set.uIoc_of_le hu₁_lt.le] at hx
      rw [hF_ext x ⟨le_trans hu₁_pos.le hx.1.le, hx.2⟩]; simp [Complex.cpow_zero]; ring
    have hpre1b : Complex.I ^ ((α + 1 - 1 : ℝ) : ℂ) /
        ((-1 : ℂ) ^ ((α + 1 - 1 : ℝ) : ℂ) * (ω : ℂ) ^ ((α + 1 + 1 : ℝ) : ℂ)) =
        Complex.I ^ (α : ℂ) * (-1 : ℂ) ^ (-(α : ℂ)) / (ω : ℂ) ^ ((α + 2 : ℝ) : ℂ) := by
      rw [show (α + 1 - 1 : ℝ) = α by ring, show (α + 1 + 1 : ℝ) = α + 2 by ring, Complex.cpow_neg]
      ring
    have hpre2a : Complex.I ^ ((α + 1 + 1 : ℝ) : ℂ) / (ω : ℂ) ^ ((α + 1 + 1 : ℝ) : ℂ) =
        -Complex.I ^ (α : ℂ) / (ω : ℂ) ^ ((α + 2 : ℝ) : ℂ) := by
      have hI2 : Complex.I ^ ((α + 2 : ℝ) : ℂ) = -Complex.I ^ (α : ℂ) := by
        rw [show ((α + 2 : ℝ) : ℂ) = (α : ℂ) + ((2 : ℕ) : ℂ) by push_cast; ring,
          Complex.cpow_add _ _ Complex.I_ne_zero, Complex.cpow_natCast, Complex.I_sq]; ring
      rw [show (α + 1 + 1 : ℝ) = α + 2 by ring, hI2]
    have hpre2b : Complex.I ^ ((0 - 1 : ℝ) : ℂ) / ((-1 : ℂ) ^ ((0 - 1 : ℝ) : ℂ) * (ω : ℂ)) =
        Complex.I / (ω : ℂ) := by
      have h1 : ((0 - 1 : ℝ) : ℂ) = -1 := by norm_num
      have hneg1 : ((-1 : ℂ))⁻¹ = -1 := by norm_num
      rw [h1, Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.inv_I, hneg1]; ring
    simp only [zero_add, Complex.ofReal_one, Complex.cpow_one, Complex.ofReal_zero, sub_zero,
      Complex.cpow_zero, mul_zero, Complex.exp_zero, mul_one, one_mul] at h1_lhs h2_lhs hks1 hks2
    rw [h1_lhs, h2_lhs, hks1, hks2, hpre1b, hpre2a, hpre2b]
    dsimp only [L_int, M_int, R_int, Φ]
    simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_sub]
    ring
  have hray_tend : ∀ (Z : ℝ → ℂ) (I : ℝ → ℂ),
      (∀ ω : ℝ, 1 ≤ ω → ‖Z ω‖ ≤ 1) →
      Tendsto (fun ω : ℝ ↦ ω ^ (α + 2) * ‖I ω‖) atTop (nhds 0) →
      Tendsto (fun ω : ℝ ↦ ((ω ^ (α + 2) : ℝ) : ℂ) * (Z ω * I ω)) atTop (nhds 0) := by
    intro Z I hZ hI
    refine squeeze_zero_norm' ?_ hI
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with ω hω
    have hω0 : 0 < ω := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hω0.le _), norm_mul]
    calc ω ^ (α + 2) * (‖Z ω‖ * ‖I ω‖)
        ≤ ω ^ (α + 2) * (1 * ‖I ω‖) := by gcongr; exact hZ ω hω
      _ = ω ^ (α + 2) * ‖I ω‖ := by ring
  have hL_tend := hray_tend (fun ω ↦ Complex.I / (ω : ℂ)) L_int
    (fun ω hω ↦ by
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact div_le_one_of_le₀ hω (by linarith))
    (by
      have h0 := ray_integral_mul_rpow_tendsto_zero (α := α) (s := u₁) (C₀ := C₀) (M := M)
        (k := k) (F_ℂ := F_ℂ) (c := 0) (sign := -1) hu₁_pos hk hC₀ hbd0
      simpa [L_int, sub_eq_add_neg] using h0)
  have hR_tend := hray_tend
    (fun ω ↦ -(Complex.I / (ω : ℂ)) * Complex.exp (Complex.I * ω * u_inf)) R_int
    (fun ω hω ↦ by
      have hexp1 : ‖Complex.exp (Complex.I * (ω : ℂ) * (u_inf : ℂ))‖ = 1 := by
        rw [show Complex.I * (ω : ℂ) * (u_inf : ℂ) = (((ω * u_inf : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), hexp1, mul_one]
      exact div_le_one_of_le₀ hω (by linarith))
    (by
      have h0 := ray_integral_mul_rpow_tendsto_zero (α := α) (s := u_inf - u₁) (C₀ := Cu) (M := M)
        (k := k) (F_ℂ := F_ℂ) (c := u_inf) (sign := 1) (sub_pos.mpr hu₁_lt) hk hCu hbdu
      simpa [R_int, Complex.ofReal_sub] using h0)
  have hM_tend : Tendsto (fun ω : ℝ ↦
      ((ω ^ (α + 2) : ℝ) : ℂ) * ((Φ ω / (ω : ℂ) ^ ((α + 2 : ℝ) : ℂ)) * M_int ω) +
        ((2 * Real.cos (Real.pi * α / 2) * F u₁ * Real.Gamma (α + 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ω * u₁))
      atTop (nhds 0) := by
    have hrem_norm := tendsto_iff_norm_sub_tendsto_zero.mp
      (mid_integral_tendsto hα hu₁_pos hu₁_lt hC hF_holo
        (fun y hy ↦ hF_bound u₁ ⟨hu₁_pos.le, hu₁_lt.le⟩ y hy))
    have hΦ_bd : ∀ ω : ℝ, ‖Φ ω‖ ≤ 4 := by
      intro ω
      have hI : ‖Complex.I ^ (α : ℂ)‖ = 1 := by
        rw [Complex.norm_cpow_of_ne_zero Complex.I_ne_zero, Complex.norm_I, Complex.ofReal_re,
          Real.one_rpow, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
      have hn1 : ‖(-1 : ℂ) ^ (-(α : ℂ))‖ = 1 := by
        rw [Complex.norm_cpow_of_ne_zero (by norm_num), norm_neg, norm_one, Complex.neg_re,
          Complex.ofReal_re, Real.one_rpow, Complex.neg_im, Complex.ofReal_im, neg_zero, mul_zero,
          Real.exp_zero, div_one]
      have hexp : ‖Complex.exp (Complex.I * (ω : ℂ) * (u₁ : ℂ))‖ = 1 := by
        rw [show Complex.I * (ω : ℂ) * (u₁ : ℂ) = (((ω * u₁ : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      dsimp [Φ]; rw [norm_mul, norm_mul, norm_neg, hI, hexp, one_mul, mul_one]
      calc ‖(-1 : ℂ) ^ (-(α : ℂ)) + 1‖ ≤ ‖(-1 : ℂ) ^ (-(α : ℂ))‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 4 := by rw [hn1, norm_one]; norm_num
    refine squeeze_zero_norm' ?_ (by simpa using hrem_norm.const_mul 4)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
    have hω_pow : ((ω ^ (α + 2) : ℝ) : ℂ) = (ω : ℂ) ^ ((α + 2 : ℝ) : ℂ) :=
      Complex.ofReal_cpow hω.le _
    have hω_ne : (ω : ℂ) ^ ((α + 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hω.ne'))
    have hcancel : ((ω ^ (α + 2) : ℝ) : ℂ) * ((Φ ω / (ω : ℂ) ^ ((α + 2 : ℝ) : ℂ)) * M_int ω) =
        Φ ω * M_int ω := by
      rw [hω_pow]; field_simp [hω_ne]
    have hlead : Φ ω * (F_ℂ (u₁ : ℂ) * (Real.Gamma (α + 2) : ℂ)) =
        -(((2 * Real.cos (Real.pi * α / 2) * F u₁ * Real.Gamma (α + 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ω * u₁)) := by
      dsimp [Φ]; rw [hF_u₁]
      calc (-Complex.I ^ (α : ℂ) * ((-1 : ℂ) ^ (-(α : ℂ)) + 1) *
              Complex.exp (Complex.I * (ω : ℂ) * (u₁ : ℂ))) *
            ((F u₁ : ℂ) * (Real.Gamma (α + 2) : ℂ))
          = (-Complex.I ^ (α : ℂ) * ((-1 : ℂ) ^ (-(α : ℂ)) + 1)) *
              (((F u₁ : ℂ) * (Real.Gamma (α + 2) : ℂ)) *
                Complex.exp (Complex.I * (ω : ℂ) * (u₁ : ℂ))) := by ring
        _ = ((-2 * Real.cos (Real.pi * α / 2) : ℝ) : ℂ) *
              (((F u₁ : ℂ) * (Real.Gamma (α + 2) : ℂ)) *
                Complex.exp (Complex.I * (ω : ℂ) * (u₁ : ℂ))) := by
              rw [oscillatoryPhase_factor_eq]
        _ = _ := by push_cast; ring
    rw [hcancel, ← sub_neg_eq_add, ← hlead, ← mul_sub, norm_mul]
    have h4 : 4 * ‖M_int ω - F_ℂ (u₁ : ℂ) * (Real.Gamma (α + 2) : ℂ)‖ =
        4 * ‖(∫ p in Set.Ioi (0 : ℝ), F_ℂ ((u₁ : ℂ) + Complex.I * (p / ω)) *
            (p : ℂ) ^ ((α : ℂ) + 1) * Complex.exp (-p)) -
          F_ℂ (u₁ : ℂ) * (Real.Gamma (α + 2) : ℂ)‖ := by
      dsimp only [M_int]; push_cast; rfl
    rw [← h4]
    exact mul_le_mul_of_nonneg_right (hΦ_bd ω) (norm_nonneg _)
  have hsum : Tendsto (fun ω : ℝ ↦
      (((ω ^ (α + 2) : ℝ) : ℂ) * ((Complex.I / (ω : ℂ)) * L_int ω)) +
      (((ω ^ (α + 2) : ℝ) : ℂ) * ((Φ ω / (ω : ℂ) ^ ((α + 2 : ℝ) : ℂ)) * M_int ω) +
        ((2 * Real.cos (Real.pi * α / 2) * F u₁ * Real.Gamma (α + 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ω * u₁)) +
      (((ω ^ (α + 2) : ℝ) : ℂ) *
        (-(Complex.I / (ω : ℂ)) * Complex.exp (Complex.I * ω * u_inf) * R_int ω)))
      atTop (nhds 0) := by
    simpa only [add_zero] using (hL_tend.add hM_tend).add hR_tend
  refine Tendsto.congr' ?_ hsum
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
  rw [hdecomp ω hω]; ring

/-- Phase-shifted leading-order `\omega^{-(\alpha+2)}` asymptotic extraction for an oscillatory cusp
integral with constant phase offset `\varphi`, showing that ignoring the `-(2l+1)\pi/4` Bessel
phase shift in `\eqref{eq:fredholminteqcos}` does not alter the consistency relation. -/
theorem tendsto_phaseShiftedOscillatoryCuspIntegral_mul_rpow {α u₁ u_inf C : ℝ} {M k : ℕ}
    {F : ℝ → ℝ} {F_ℂ : ℂ → ℂ} (φ : ℝ)
    (hα : -1 < α) (hk : α + 2 < (k : ℝ))
    (hu₁_pos : 0 < u₁) (hu₁_lt : u₁ < u_inf) (hC : 0 ≤ C)
    (hF_ext : ∀ u ∈ Set.Icc (0 : ℝ) u_inf, F_ℂ (u : ℂ) = (F u : ℂ))
    (hF_holo : AnalyticOn ℂ F_ℂ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ u_inf ∧ 0 ≤ z.im})
    (hF_an0 : AnalyticAt ℂ F_ℂ 0) (hF_anu : AnalyticAt ℂ F_ℂ (u_inf : ℂ))
    (hF_bound : ∀ x ∈ Set.Icc (0 : ℝ) u_inf, ∀ y : ℝ, 0 ≤ y →
      ‖F_ℂ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + y) ^ M)
    (hF_van0 : ∀ j < k, iteratedDeriv j F_ℂ 0 = 0)
    (hF_vanu : ∀ j < k, iteratedDeriv j F_ℂ (u_inf : ℂ) = 0) :
    Tendsto (fun ω : ℝ ↦
        ω ^ (α + 2) * Complex.re (∫ u₂ in (0 : ℝ)..u_inf,
          (F u₂ : ℂ) * (|u₁ - u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * (ω * u₂ + φ))) +
          2 * Real.cos (Real.pi * α / 2) * Real.cos (ω * u₁ + φ) * F u₁ * Real.Gamma (α + 2))
      atTop (nhds 0) := by
  have hc := (tendsto_complexOscillatoryCuspIntegral_mul_rpow hα hk hu₁_pos hu₁_lt hC hF_ext
    hF_holo hF_an0 hF_anu hF_bound hF_van0 hF_vanu).mul_const (Complex.exp (Complex.I * φ))
  rw [zero_mul] at hc
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hc
  rw [Function.comp_def, Complex.zero_re] at hre
  refine hre.congr fun ω ↦ ?_
  have hint_shift :
      (∫ u₂ in (0 : ℝ)..u_inf,
          (F u₂ : ℂ) * (|u₁ - u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * ω * u₂)) *
        Complex.exp (Complex.I * φ) =
        ∫ u₂ in (0 : ℝ)..u_inf,
          (F u₂ : ℂ) * (|u₁ - u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * (ω * u₂ + φ)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u₂ _ ↦ ?_
    rw [mul_assoc ((F u₂ : ℂ) * ((|u₁ - u₂| ^ (α + 1) : ℝ) : ℂ)), ← Complex.exp_add,
      show Complex.I * (ω : ℂ) * (u₂ : ℂ) + Complex.I * (φ : ℂ) =
        Complex.I * ((ω : ℂ) * (u₂ : ℂ) + (φ : ℂ)) by ring]
  have hexp_u₁ : Complex.exp (Complex.I * (ω : ℂ) * (u₁ : ℂ)) * Complex.exp (Complex.I * φ) =
      Complex.exp (((ω * u₁ + φ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [add_mul, Complex.add_re, mul_assoc, hint_shift, Complex.re_ofReal_mul,
    mul_assoc _ (Complex.exp _) (Complex.exp _), hexp_u₁, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, mul_zero]
  ring

/-- Leading-order `\omega^{-(\alpha+2)}` asymptotic extraction for `oscillatoryCuspIntegral`
(Appendix A): `\omega^{\alpha+2} \mathcal{I}(u_1) +
2 \cos(\pi\alpha/2) \cos(\omega u_1) F(u_1) \Gamma(\alpha+2) \to 0` as `\omega \to \infty`. -/
theorem tendsto_oscillatoryCuspIntegral_mul_rpow {α u₁ u_inf C : ℝ} {M k : ℕ}
    {F : ℝ → ℝ} {F_ℂ : ℂ → ℂ}
    (hα : -1 < α) (hk : α + 2 < (k : ℝ))
    (hu₁_pos : 0 < u₁) (hu₁_lt : u₁ < u_inf) (hC : 0 ≤ C)
    (hF_ext : ∀ u ∈ Set.Icc (0 : ℝ) u_inf, F_ℂ (u : ℂ) = (F u : ℂ))
    (hF_holo : AnalyticOn ℂ F_ℂ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ u_inf ∧ 0 ≤ z.im})
    (hF_an0 : AnalyticAt ℂ F_ℂ 0) (hF_anu : AnalyticAt ℂ F_ℂ (u_inf : ℂ))
    (hF_bound : ∀ x ∈ Set.Icc (0 : ℝ) u_inf, ∀ y : ℝ, 0 ≤ y →
      ‖F_ℂ ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + y) ^ M)
    (hF_van0 : ∀ j < k, iteratedDeriv j F_ℂ 0 = 0)
    (hF_vanu : ∀ j < k, iteratedDeriv j F_ℂ (u_inf : ℂ) = 0) :
    Tendsto (fun ω : ℝ ↦
        ω ^ (α + 2) * oscillatoryCuspIntegral α ω u₁ u_inf F +
          2 * Real.cos (Real.pi * α / 2) * Real.cos (ω * u₁) * F u₁ * Real.Gamma (α + 2))
      atTop (nhds 0) := by
  refine (tendsto_phaseShiftedOscillatoryCuspIntegral_mul_rpow 0 hα hk hu₁_pos hu₁_lt hC hF_ext
    hF_holo hF_an0 hF_anu hF_bound hF_van0 hF_vanu).congr fun ω ↦ ?_
  simp [oscillatoryCuspIntegral_apply, mul_assoc]

end

end Papers.arxiv_2309_14023
