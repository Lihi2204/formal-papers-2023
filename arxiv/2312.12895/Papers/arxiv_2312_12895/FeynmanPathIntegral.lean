module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12895.DunklFreePropagator
public import Papers.arxiv_2312_12895.DunklTransform
public import Papers.arxiv_2312_12895.DunklHeatProcess
public import Papers.arxiv_2312_12895.GaussianWavePacket
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.BanachAlgebra.LieTrotter
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2312_12895.DunklKernelAsymptotics

/-!
# Feynman Path Integral, Lie–Trotter Splitting, and Short-Time Asymptotics

Formalization of the remaining general Feynman path integral material from Section 4 of Georg
Junker, *"On the Path Integral Formulation of Wigner-Dunkl Quantum Mechanics"*
(`arXiv:2312.12895v1`), under standard Lean axioms:

* Initial-condition delta-function limits of `dunklFreeKernel` (`\eqref{NormK}`):
  `dunklFreeKernel_I_mul_eq_dunklHeatKernel`, `tendsto_integral_dunklFreeKernel_I_mul`,
  `integral_dunklFreeKernel_mul_dunklKernel`, `integral_dunklFreeKernel_mul_dunklInvIntegral`,
  `tendsto_integral_dunklFreeKernel_of_dunklInvIntegral`, and
  `tendsto_integral_dunklFreeKernel_of_dunklInvIntegral_of_nonneg`.
* Time-sliced Feynman path integrals (`\eqref{unitiy}`, `\eqref{KPI}`, symmetric slicing for
  `\eqref{KPIHO}`) and the Lie–Trotter product formula (`\eqref{LieTrotter}`):
  `feynmanStepKernel`, `feynmanIterKernel`, `feynmanPathIntegralN`,
  `feynmanPathIntegralN_zero_potential`, `feynmanSymStepKernel`, `feynmanSymIterKernel`,
  `feynmanSymPathIntegralN`, `feynmanSymPathIntegralN_zero_potential`, `tendsto_lieTrotter_exp`,
  `dunklPotentialEvolution`, and `dunklTrotterOp`.
* Short-time asymptotic expansion (`\eqref{Kshort}`), classical action (`\eqref{S}`), corrected
  effective centrifugal potential (`\eqref{Veff}`), and Erratum #5 witness:
  `dunklEffPotential`, `dunklAction`, `dunklFreeKernel_shortTime_asymptotic`,
  `dunklFreeKernel_shortTime_exp_asymptotic`, and `erratum_short_time_centrifugal_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2312_12895

/-! ### 1. Initial-Condition / Delta-Function Limit (`\eqref{NormK}`) -/

private lemma re_I_mul_div_two_mul_pos' {ħ t : ℝ} (hht : 0 < ħ * t) {m : ℂ} (hm : 0 < m.im) :
    0 < (Complex.I * ((ħ * t : ℝ) : ℂ) / (2 * m)).re := by
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  rw [Complex.div_re]; simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_div, zero_add, Complex.mul_im,
    one_mul, Complex.re_ofNat, Complex.im_ofNat]
  have : 0 < Complex.normSq (2 * m) := Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero hm0)
  positivity

private lemma div_I_mul_re' {ħ t : ℝ} (hht : 0 < ħ * t) (m : ℂ) :
    (m / (Complex.I * ((ħ * t : ℝ) : ℂ))).re = m.im / (ħ * t) := by
  have hhtC : ((ħ * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hht.ne'
  rw [show m / (Complex.I * ((ħ * t : ℝ) : ℂ)) = (-Complex.I * m) * (((ħ * t)⁻¹ : ℝ) : ℂ) by
      push_cast; field_simp [Complex.I_ne_zero, hhtC]; rw [Complex.I_sq]; ring,
    Complex.re_mul_ofReal, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, div_eq_mul_inv]

private lemma integrable_abs_rpow_mul_exp_dunkl {ν c : ℝ} (hν : -1 / 2 < ν) (hc : 0 < c)
    (n : ℕ) : Integrable (fun y : ℝ ↦ |y| ^ n * Real.exp (-c * y ^ 2)) (dunklMeasure ν) := by
  rw [integrable_dunklMeasure_iff]
  have hIoi : IntegrableOn (fun y : ℝ ↦ y ^ (2 * ν + (n : ℝ)) * Real.exp (-c * y ^ 2))
      (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_sq hc (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hIci : IntegrableOn (fun y : ℝ ↦ |y| ^ (2 * ν + (n : ℝ)) * Real.exp (-c * y ^ 2))
      (Set.Ici 0) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact hIoi.congr_fun (fun y (hy : 0 < y) ↦ by rw [abs_of_pos hy]) measurableSet_Ioi
  have hIic : IntegrableOn (fun y : ℝ ↦ |y| ^ (2 * ν + (n : ℝ)) * Real.exp (-c * y ^ 2))
      (Set.Iic 0) volume := by
    have hmap : (volume : Measure ℝ) = Measure.map (Homeomorph.neg ℝ) volume :=
      (Measure.map_neg_eq_self (volume : Measure ℝ)).symm
    rw [hmap, (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff,
      show (Homeomorph.neg ℝ : ℝ → ℝ) ⁻¹' Set.Iic 0 = Set.Ici 0 by ext y; simp]
    exact hIci.congr_fun (fun y _ ↦ by simp [abs_neg]) measurableSet_Ici
  have hall : Integrable (fun y : ℝ ↦ |y| ^ (2 * ν + (n : ℝ)) * Real.exp (-c * y ^ 2)) volume := by
    simpa [Set.Iic_union_Ici, integrableOn_univ] using hIic.union hIci
  refine hall.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy0
  rw [smul_eq_mul, ← mul_assoc, Real.rpow_add (abs_pos.mpr hy0), Real.rpow_natCast]

private lemma norm_dunklFreeKernel_le_gauss {ν ħ t : ℝ} (hν : -1 / 2 < ν) (ht : 0 < ħ * t)
    {m : ℂ} (hm : 0 < m.im) (x : ℝ) :
    ∃ C > 0, ∀ y : ℝ,
      ‖dunklFreeKernel ν ħ t m x y‖ ≤
        C * (1 + |y|) * Real.exp (-(m.im / (4 * (ħ * t))) * y ^ 2) := by
  set w : ℂ := m / (Complex.I * ((ħ * t : ℝ) : ℂ))
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  have hw_re : w.re = m.im / (ħ * t) := div_I_mul_re' ht m
  have hw_pos : 0 < w.re := by rw [hw_re]; positivity
  have h2ν : 0 < 2 * ν + 1 := by linarith
  set A : ℝ := (dunklNormConst ν)⁻¹ * ‖w ^ ((ν + 1 / 2 : ℝ) : ℂ)‖ *
    (1 + ‖w‖ * |x| / (2 * ν + 1)) * Real.exp (w.re / 2 * x ^ 2)
  have hA_pos : 0 < A := by
    have hnc := dunklNormConst_pos hν
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
    have hpow : 0 < ‖w ^ ((ν + 1 / 2 : ℝ) : ℂ)‖ :=
      norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hw0))
    positivity
  refine ⟨A, hA_pos, fun y ↦ ?_⟩
  rw [dunklFreeKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hm0⟩ h,
    show m / (Complex.I * ((ħ * t : ℝ) : ℂ)) = w from rfl,
    show -m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * t : ℝ) : ℂ)) =
      -w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2 by dsimp [w]; ring,
    show m * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ)) =
      w * ((x * y : ℝ) : ℂ) by dsimp [w]; ring,
    norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (dunklNormConst_pos hν).le]
  have hE : ‖dunklKernel ν (w * ((x * y : ℝ) : ℂ))‖ ≤
      (1 + ‖w‖ * |x| / (2 * ν + 1)) * (1 + |y|) * Real.exp (w.re * (|x| * |y|)) := by
    refine (norm_dunklKernel_le hν _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.re_mul_ofReal, abs_mul,
      abs_of_pos hw_pos, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : ‖w‖ * (|x| * |y|) / (2 * ν + 1) = (‖w‖ * |x| / (2 * ν + 1)) * |y| := by ring
    rw [h1]; nlinarith [abs_nonneg y, show 0 ≤ ‖w‖ * |x| / (2 * ν + 1) by positivity]
  have hexp : ‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
      Real.exp (w.re * (|x| * |y|)) ≤
      Real.exp (w.re / 2 * x ^ 2) * Real.exp (-(m.im / (4 * (ħ * t))) * y ^ 2) := by
    rw [Complex.norm_exp, show -w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2 =
        (-w / 2) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) by ring, Complex.re_mul_ofReal,
      show (-w / 2).re = -w.re / 2 by simp [Complex.div_ofNat_re], ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ w.re / 4 * (|y| - 2 * |x|) ^ 2 := by positivity
    have hw4 : m.im / (4 * (ħ * t)) = w.re / 4 := by rw [hw_re]; ring
    rw [hw4]; nlinarith [sq_abs x, sq_abs y]
  have hnc_pos : 0 < dunklNormConst ν := dunklNormConst_pos hν
  calc (dunklNormConst ν)⁻¹ * ‖w ^ ((ν + 1 / 2 : ℝ) : ℂ)‖ *
        ‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
        ‖dunklKernel ν (w * ((x * y : ℝ) : ℂ))‖
      ≤ (dunklNormConst ν)⁻¹ * ‖w ^ ((ν + 1 / 2 : ℝ) : ℂ)‖ *
          ‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
          ((1 + ‖w‖ * |x| / (2 * ν + 1)) * (1 + |y|) * Real.exp (w.re * (|x| * |y|))) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = (dunklNormConst ν)⁻¹ * ‖w ^ ((ν + 1 / 2 : ℝ) : ℂ)‖ *
          (1 + ‖w‖ * |x| / (2 * ν + 1)) * (1 + |y|) *
          (‖Complex.exp (-w * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / 2)‖ *
            Real.exp (w.re * (|x| * |y|))) := by ring
    _ ≤ (dunklNormConst ν)⁻¹ * ‖w ^ ((ν + 1 / 2 : ℝ) : ℂ)‖ *
          (1 + ‖w‖ * |x| / (2 * ν + 1)) * (1 + |y|) *
          (Real.exp (w.re / 2 * x ^ 2) * Real.exp (-(m.im / (4 * (ħ * t))) * y ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = A * (1 + |y|) * Real.exp (-(m.im / (4 * (ħ * t))) * y ^ 2) := by dsimp [A]; ring

/-- Wick-rotation identification: for purely imaginary mass `m = i s` (`s > 0`),
`dunklFreeKernel ν ħ t (i s) x y` equals the real Dunkl heat kernel `dunklHeatKernel ν (ħ t / s)`.
-/
theorem dunklFreeKernel_I_mul_eq_dunklHeatKernel {ν ħ t s : ℝ} (hν : -1 / 2 < ν)
    (ht : 0 < ħ * t) (hs : 0 < s) (x y : ℝ) :
    dunklFreeKernel ν ħ t (Complex.I * (s : ℂ)) x y =
      (dunklHeatKernel ν (ħ * t / s) x y : ℂ) := by
  set τ : ℝ := ħ * t / s
  have hτ : 0 < τ := div_pos ht hs
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hm0 : Complex.I * (s : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hsC
  have hhtC : ((ħ * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [dunklFreeKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hm0⟩ h,
    dunklHeatKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
  have hw : Complex.I * (s : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ)) = ((τ⁻¹ : ℝ) : ℂ) := by
    dsimp [τ]; push_cast; field_simp [Complex.I_ne_zero, hsC, hhtC]
  have hexp : -(Complex.I * (s : ℂ)) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) /
      (2 * Complex.I * ((ħ * t : ℝ) : ℂ)) = ((-(x ^ 2 + y ^ 2) / (2 * τ) : ℝ) : ℂ) := by
    dsimp [τ]; push_cast; field_simp [Complex.I_ne_zero, hsC, hhtC]
  have hz : Complex.I * (s : ℂ) * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ)) =
      ((x * y / τ : ℝ) : ℂ) := by
    dsimp [τ]; push_cast; field_simp [Complex.I_ne_zero, hsC, hhtC]
  have hker : dunklKernel ν ((x * y / τ : ℝ) : ℂ) =
      (((dunklKernel ν ((x * y / τ : ℝ) : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact dunklKernel_ofReal_im hν _)
  rw [hw, hexp, hz, ← Complex.ofReal_cpow (inv_nonneg.mpr hτ.le), Real.inv_rpow hτ.le,
    ← Complex.ofReal_exp]
  conv_lhs => rw [hker]
  push_cast; ring

/-- Short-time delta-function limit (`\eqref{NormK}`) for purely imaginary mass `m = i s` (`s > 0`)
and any bounded continuous function `f : ℝ → ℂ`. -/
theorem tendsto_integral_dunklFreeKernel_I_mul {ν ħ s : ℝ} (hν : -1 / 2 < ν) (hħ : 0 < ħ)
    (hs : 0 < s) (x : ℝ) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_bd : ∃ M : ℝ, ∀ y : ℝ, ‖f y‖ ≤ M) :
    Tendsto (fun t : ℝ ↦
        ∫ y : ℝ, dunklFreeKernel ν ħ t (Complex.I * (s : ℂ)) x y * f y ∂(dunklMeasure ν))
      (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨M, hM⟩ := hf_bd
  have hre : Tendsto (fun τ : ℝ ↦
      ∫ y : ℝ, dunklHeatKernel ν τ x y * (f y).re ∂(dunklMeasure ν))
      (𝓝[>] 0) (𝓝 (f x).re) :=
    tendsto_integral_dunklHeatKernel hν x (Complex.continuous_re.comp hf_cont)
      ⟨M, fun y ↦ (Complex.abs_re_le_norm (f y)).trans (hM y)⟩
  have him : Tendsto (fun τ : ℝ ↦
      ∫ y : ℝ, dunklHeatKernel ν τ x y * (f y).im ∂(dunklMeasure ν))
      (𝓝[>] 0) (𝓝 (f x).im) :=
    tendsto_integral_dunklHeatKernel hν x (Complex.continuous_im.comp hf_cont)
      ⟨M, fun y ↦ (Complex.abs_im_le_norm (f y)).trans (hM y)⟩
  have hscale : Tendsto (fun t : ℝ ↦ ħ * t / s) (𝓝[>] 0) (𝓝[>] 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ ħ * t / s) (𝓝 0) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul ħ).div_const s
    exact tendsto_nhdsWithin_iff.mpr
      ⟨h0.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ div_pos (mul_pos hħ ht) hs⟩
  have hcomb : Tendsto (fun t : ℝ ↦
      ((∫ y : ℝ, dunklHeatKernel ν (ħ * t / s) x y * (f y).re ∂(dunklMeasure ν) : ℝ) : ℂ) +
        Complex.I *
          ((∫ y : ℝ, dunklHeatKernel ν (ħ * t / s) x y * (f y).im ∂(dunklMeasure ν) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (f x)) := by
    have hfx : ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) = f x := by
      simp [mul_comm Complex.I]
    rw [← hfx]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hre.comp hscale)).add
      (tendsto_const_nhds.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (him.comp hscale)))
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hre_int : Integrable (fun y : ℝ ↦
      ((dunklHeatKernel ν (ħ * t / s) x y * (f y).re : ℝ) : ℂ)) (dunklMeasure ν) := by
    have h := (integrable_dunklHeatKernel hν (ħ * t / s) x).norm.const_mul M
    refine (h.mono' (Continuous.aestronglyMeasurable (by
      exact Complex.continuous_ofReal.comp
        (((continuous_dunklHeatKernel hν (div_pos (mul_pos hħ ht) hs)).comp
          (continuous_const.prodMk continuous_id)).mul
          (Complex.continuous_re.comp hf_cont)))) (ae_of_all _ fun y ↦ ?_))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm (f y)).trans (hM y)) (abs_nonneg _)
  have him_int : Integrable (fun y : ℝ ↦
      Complex.I * ((dunklHeatKernel ν (ħ * t / s) x y * (f y).im : ℝ) : ℂ)) (dunklMeasure ν) := by
    have h := (integrable_dunklHeatKernel hν (ħ * t / s) x).norm.const_mul M
    refine (h.mono' (Continuous.aestronglyMeasurable (by
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_dunklHeatKernel hν (div_pos (mul_pos hħ ht) hs)).comp
          (continuous_const.prodMk continuous_id)).mul
          (Complex.continuous_im.comp hf_cont))))) (ae_of_all _ fun y ↦ ?_))
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm (f y)).trans (hM y)) (abs_nonneg _)
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add hre_int him_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [dunklFreeKernel_I_mul_eq_dunklHeatKernel hν (mul_pos hħ ht) hs x y]
  have hfy : f y = ((f y).re : ℂ) + Complex.I * ((f y).im : ℂ) := by
    simp [mul_comm Complex.I]
  conv_rhs => rw [hfy]
  push_cast; ring

private lemma continuous_dunklFreeKernel_right {ν ħ t : ℝ} (hν : -1 / 2 < ν) (ht : 0 < ħ * t)
    {m : ℂ} (hm : 0 < m.im) (x : ℝ) :
    Continuous (fun y : ℝ ↦ dunklFreeKernel ν ħ t m x y) := by
  have hm0 : m ≠ 0 := fun h ↦ by simp [h] at hm
  have hE_cont : Continuous (dunklKernel ν) := (differentiable_dunklKernel hν).continuous
  have heq : (fun y : ℝ ↦ dunklFreeKernel ν ħ t m x y) = fun y ↦
      ((dunklNormConst ν)⁻¹ : ℂ) *
        (m / (Complex.I * ((ħ * t : ℝ) : ℂ))) ^ ((ν + 1 / 2 : ℝ) : ℂ) *
        Complex.exp (-m * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (2 * Complex.I * ((ħ * t : ℝ) : ℂ))) *
        dunklKernel ν (m * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * t : ℝ) : ℂ))) :=
    funext fun y ↦ by rw [dunklFreeKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, hm0⟩ h]
  rw [heq]; fun_prop

/-- Action of the free Dunkl propagator on plane-wave kernels:
`∫ y, K_ν(x, y; t) E_ν(i k y) dμ_ν(y) = exp(-i ħ t k^2 / (2 m)) E_ν(i k x)`. -/
theorem integral_dunklFreeKernel_mul_dunklKernel {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ}
    (ht : 0 < ħ * t) {m : ℂ} (hm : 0 < m.im) (x k : ℝ) :
    ∫ y : ℝ, dunklFreeKernel ν ħ t m x y * dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ))
        ∂(dunklMeasure ν) =
      Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
        dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) := by
  set α : ℂ := Complex.I * ((ħ * t : ℝ) : ℂ) / (2 * m)
  have hα : 0 < α.re := re_I_mul_div_two_mul_pos' ht hm
  let φ : ℝ → ℂ := fun ξ ↦ ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
    Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / (2 * m)) *
    starRingEnd ℂ (dunklKernel ν (Complex.I * (ξ : ℂ) * (x : ℂ)))
  have hE_cont : Continuous (dunklKernel ν) := (differentiable_dunklKernel hν).continuous
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hφ_mem : MemLp φ 2 (dunklMeasure ν) := by
    rw [memLp_two_iff_integrable_sq_norm hφ_cont.aestronglyMeasurable]
    let B : ℝ := (dunklNormConst ν)⁻¹
    let a : ℝ := |x| / (2 * ν + 1)
    have hdom : Integrable (fun ξ : ℝ ↦
        (2 * B ^ 2) * (|ξ| ^ 0 * Real.exp (-(2 * α.re) * ξ ^ 2)) +
          (2 * B ^ 2 * a ^ 2) * (|ξ| ^ 2 * Real.exp (-(2 * α.re) * ξ ^ 2))) (dunklMeasure ν) :=
      ((integrable_abs_rpow_mul_exp_dunkl hν (by positivity) 0).const_mul _).add
        ((integrable_abs_rpow_mul_exp_dunkl hν (by positivity) 2).const_mul _)
    refine hdom.mono' (hφ_cont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    have hexp_re : (-Complex.I * ((ħ * t : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / (2 * m)).re =
        -α.re * ξ ^ 2 := by
      rw [show -Complex.I * ((ħ * t : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / (2 * m) = -α * (ξ : ℂ) ^ 2 by
        dsimp [α]; ring, ← Complex.ofReal_pow, neg_mul, Complex.neg_re, Complex.re_mul_ofReal,
        ← neg_mul]
    have hbd := norm_dunklKernel_I_mul_ofReal_le hν (ξ * x)
    rw [Complex.ofReal_mul, ← mul_assoc, abs_mul, mul_comm |ξ| |x|, mul_div_right_comm] at hbd
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [φ]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (dunklNormConst_pos hν).le, Complex.norm_exp, hexp_re,
      Complex.norm_conj, mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add,
      show -α.re * ξ ^ 2 + -α.re * ξ ^ 2 = -(2 * α.re) * ξ ^ 2 by ring]
    have hsq : ‖dunklKernel ν (Complex.I * (ξ : ℂ) * (x : ℂ))‖ ^ 2 ≤ 2 + 2 * a ^ 2 * |ξ| ^ 2 := by
      have h1 : ‖dunklKernel ν (Complex.I * (ξ : ℂ) * (x : ℂ))‖ ^ 2 ≤ (1 + a * |ξ|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbd 2
      nlinarith [sq_nonneg (1 - a * |ξ|)]
    calc B ^ 2 * Real.exp (-(2 * α.re) * ξ ^ 2) *
          ‖dunklKernel ν (Complex.I * (ξ : ℂ) * (x : ℂ))‖ ^ 2
        ≤ B ^ 2 * Real.exp (-(2 * α.re) * ξ ^ 2) * (2 + 2 * a ^ 2 * |ξ| ^ 2) := by gcongr
      _ = (2 * B ^ 2) * (|ξ| ^ 0 * Real.exp (-(2 * α.re) * ξ ^ 2)) +
          (2 * B ^ 2 * a ^ 2) * (|ξ| ^ 2 * Real.exp (-(2 * α.re) * ξ ^ 2)) := by
          simp [pow_zero]; ring
  let φLp : Lp ℂ 2 (dunklMeasure ν) := hφ_mem.toLp φ
  have hK_eq_inv (y : ℝ) : dunklFreeKernel ν ħ t m x y = dunklInvIntegral ν φ y := by
    rw [dunklFreeKernel_eq_spectral hν ht hm x y, dunklInvIntegral_apply]
    have hpull : ∫ ξ : ℝ, φ ξ * dunklKernel ν (Complex.I * (ξ : ℂ) * (y : ℂ)) ∂(dunklMeasure ν) =
        ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
          ∫ ξ : ℝ, Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / (2 * m)) *
            dunklKernel ν (Complex.I * (ξ : ℂ) * (y : ℂ)) *
            starRingEnd ℂ (dunklKernel ν (Complex.I * (ξ : ℂ) * (x : ℂ))) ∂(dunklMeasure ν) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp [φ]; ring)
    rw [hpull, ← mul_assoc, ← mul_inv, ← sq, Complex.ofReal_pow]
  have hsymm_ae : ⇑((dunklTransform ν hν).symm φLp) =ᵐ[dunklMeasure ν]
      fun y : ℝ ↦ dunklFreeKernel ν ħ t m x y := by
    rw [dunklTransform_symm_eq_comp_reflection]
    have hdom : ∀ᵐ y : ℝ ∂(dunklMeasure ν), Integrable (fun ξ : ℝ ↦
        (dunklReflection ν φLp : ℝ → ℂ) ξ * dunklKernel ν (-(Complex.I * (y : ℂ) * (ξ : ℂ))))
        (dunklMeasure ν) := by
      refine ae_of_all _ fun y ↦ ?_
      have hsp := (integrable_dunklFreeKernel_spectral hν ht hm x y).const_mul
        ((dunklNormConst ν : ℝ) : ℂ)⁻¹
      have hneg := (measurePreserving_neg_dunklMeasure ν).integrable_comp_of_integrable hsp
      refine hneg.congr ?_
      filter_upwards [dunklReflection_ae ν φLp,
        (measurePreserving_neg_dunklMeasure ν).quasiMeasurePreserving.ae hφ_mem.coeFn_toLp]
        with ξ h1 h2
      rw [h1, h2]
      dsimp only [Function.comp_apply, φ]
      rw [show -(Complex.I * (y : ℂ) * (ξ : ℂ)) = Complex.I * ((-ξ : ℝ) : ℂ) * (y : ℂ) by
        push_cast; ring]
      ring
    filter_upwards [dunklTransform_eq_dunklIntegral_of_dominated hν (dunklReflection ν φLp) hdom]
      with y hy
    rw [hy, hK_eq_inv y, dunklInvIntegral_eq_dunklIntegral_reflectionOp]
    refine dunklIntegral_congr_ae ν ?_ y
    filter_upwards [dunklReflection_ae ν φLp,
      (measurePreserving_neg_dunklMeasure ν).quasiMeasurePreserving.ae hφ_mem.coeFn_toLp]
      with ξ h1 h2
    rw [h1, h2, reflectionOp_apply]
  obtain ⟨CK, hCK, hK_bd⟩ := norm_dunklFreeKernel_le_gauss hν ht hm x
  set cK : ℝ := m.im / (4 * (ħ * t))
  have hcK : 0 < cK := by positivity
  have hK_int_all (ξ : ℝ) : Integrable (fun y : ℝ ↦
      dunklFreeKernel ν ħ t m x y * dunklKernel ν (-(Complex.I * (ξ : ℂ) * (y : ℂ))))
      (dunklMeasure ν) := by
    have hK_cont : Continuous (fun y : ℝ ↦ dunklFreeKernel ν ħ t m x y) :=
      continuous_dunklFreeKernel_right hν ht hm x
    let aξ : ℝ := |ξ| / (2 * ν + 1)
    have hdom : Integrable (fun y : ℝ ↦
        CK * (|y| ^ 0 * Real.exp (-cK * y ^ 2)) +
          (CK * (1 + aξ)) * (|y| ^ 1 * Real.exp (-cK * y ^ 2)) +
          (CK * aξ) * (|y| ^ 2 * Real.exp (-cK * y ^ 2))) (dunklMeasure ν) :=
      (((integrable_abs_rpow_mul_exp_dunkl hν hcK 0).const_mul _).add
        ((integrable_abs_rpow_mul_exp_dunkl hν hcK 1).const_mul _)).add
        ((integrable_abs_rpow_mul_exp_dunkl hν hcK 2).const_mul _)
    refine hdom.mono' (hK_cont.mul (hE_cont.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hE := norm_dunklKernel_I_mul_ofReal_le hν (-ξ * y)
    rw [show -(Complex.I * (ξ : ℂ) * (y : ℂ)) = Complex.I * ((-ξ * y : ℝ) : ℂ) by push_cast; ring,
      norm_mul]
    rw [abs_mul, abs_neg, mul_div_right_comm] at hE
    calc ‖dunklFreeKernel ν ħ t m x y‖ * ‖dunklKernel ν (Complex.I * ((-ξ * y : ℝ) : ℂ))‖
        ≤ (CK * (1 + |y|) * Real.exp (-cK * y ^ 2)) * (1 + aξ * |y|) :=
          mul_le_mul (hK_bd y) hE (norm_nonneg _) (by positivity)
      _ = _ := by simp only [pow_zero, pow_one]; ring
  let KLp : Lp ℂ 2 (dunklMeasure ν) := (dunklTransform ν hν).symm φLp
  have hD_ae : (fun ξ : ℝ ↦ dunklIntegral ν (dunklFreeKernel ν ħ t m x) ξ) =ᵐ[dunklMeasure ν]
      φ := by
    have hdom : ∀ᵐ ξ : ℝ ∂(dunklMeasure ν), Integrable (fun y : ℝ ↦
        (KLp : ℝ → ℂ) y * dunklKernel ν (-(Complex.I * (ξ : ℂ) * (y : ℂ)))) (dunklMeasure ν) :=
      ae_of_all _ fun ξ ↦ (hK_int_all ξ).congr (hsymm_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    have h1 := dunklTransform_eq_dunklIntegral_of_dominated hν KLp hdom
    have h2 : dunklTransform ν hν KLp = φLp := (dunklTransform ν hν).apply_symm_apply φLp
    rw [h2] at h1
    filter_upwards [h1, hφ_mem.coeFn_toLp] with ξ hξ1 hξ2
    rw [← dunklIntegral_congr_ae ν hsymm_ae ξ, ← hξ1, hξ2]
  have hD_cont : Continuous (fun ξ : ℝ ↦ dunklIntegral ν (dunklFreeKernel ν ħ t m x) ξ) := by
    simp_rw [dunklIntegral_apply]
    rw [continuous_iff_continuousAt]; intro ξ₀
    have hK_cont : Continuous (fun y : ℝ ↦ dunklFreeKernel ν ħ t m x y) :=
      continuous_dunklFreeKernel_right hν ht hm x
    let R : ℝ := |ξ₀| + 1
    let aR : ℝ := R / (2 * ν + 1)
    let bound : ℝ → ℝ := fun y ↦
      CK * (|y| ^ 0 * Real.exp (-cK * y ^ 2)) +
        (CK * (1 + aR)) * (|y| ^ 1 * Real.exp (-cK * y ^ 2)) +
        (CK * aR) * (|y| ^ 2 * Real.exp (-cK * y ^ 2))
    have hbd_int : Integrable bound (dunklMeasure ν) :=
      (((integrable_abs_rpow_mul_exp_dunkl hν hcK 0).const_mul _).add
        ((integrable_abs_rpow_mul_exp_dunkl hν hcK 1).const_mul _)).add
        ((integrable_abs_rpow_mul_exp_dunkl hν hcK 2).const_mul _)
    have hcont_int : ContinuousAt (fun ξ : ℝ ↦
        ∫ y : ℝ, dunklFreeKernel ν ħ t m x y *
          dunklKernel ν (-(Complex.I * (ξ : ℂ) * (y : ℂ))) ∂(dunklMeasure ν)) ξ₀ := by
      refine continuousAt_of_dominated (bound := bound)
        (Eventually.of_forall fun ξ ↦
          (hK_cont.mul (hE_cont.comp (by fun_prop))).aestronglyMeasurable)
        ?_ hbd_int (ae_of_all _ fun y ↦ (continuous_const.mul
          (hE_cont.comp (by fun_prop : Continuous fun ξ : ℝ ↦
            -(Complex.I * (ξ : ℂ) * (y : ℂ))))).continuousAt)
      filter_upwards [Metric.ball_mem_nhds ξ₀ zero_lt_one] with ξ hξ
      refine ae_of_all _ fun y ↦ ?_
      have hξR : |ξ| ≤ R := by
        have hdist : |ξ - ξ₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hξ
        have htri : |ξ| ≤ |ξ - ξ₀| + |ξ₀| := by simpa using abs_add_le (ξ - ξ₀) ξ₀
        linarith
      have hE := norm_dunklKernel_I_mul_ofReal_le hν (-ξ * y)
      rw [show -(Complex.I * (ξ : ℂ) * (y : ℂ)) = Complex.I * ((-ξ * y : ℝ) : ℂ) by push_cast; ring,
        norm_mul]
      rw [abs_mul, abs_neg, mul_div_right_comm] at hE
      have hE' : ‖dunklKernel ν (Complex.I * ((-ξ * y : ℝ) : ℂ))‖ ≤ 1 + aR * |y| := by
        have hdiv : |ξ| / (2 * ν + 1) ≤ R / (2 * ν + 1) :=
          div_le_div_of_nonneg_right hξR (by linarith)
        have hmul : |ξ| / (2 * ν + 1) * |y| ≤ R / (2 * ν + 1) * |y| :=
          mul_le_mul_of_nonneg_right hdiv (abs_nonneg y)
        exact hE.trans (add_le_add le_rfl hmul)
      calc ‖dunklFreeKernel ν ħ t m x y‖ * ‖dunklKernel ν (Complex.I * ((-ξ * y : ℝ) : ℂ))‖
          ≤ (CK * (1 + |y|) * Real.exp (-cK * y ^ 2)) * (1 + aR * |y|) :=
            mul_le_mul (hK_bd y) hE' (norm_nonneg _) (by positivity)
        _ = bound y := by dsimp [bound]; simp only [pow_zero, pow_one]; ring
    exact (continuousAt_const.mul hcont_int)
  have hD_eq : ∀ ξ : ℝ, dunklIntegral ν (dunklFreeKernel ν ħ t m x) ξ = φ ξ :=
    congrFun (Continuous.ae_eq_iff_eq volume hD_cont hφ_cont |>.mp
      (hD_ae.filter_mono (volume_absolutelyContinuous_dunklMeasure ν).ae_le))
  have hval := congrArg (((dunklNormConst ν : ℝ) : ℂ) * ·) (hD_eq (-k))
  have hnc : ((dunklNormConst ν : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dunklNormConst_pos hν).ne'
  rw [dunklIntegral_apply, ← mul_assoc, mul_inv_cancel₀ hnc, one_mul] at hval
  dsimp only [φ] at hval
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hnc, one_mul] at hval
  have hconj : starRingEnd ℂ (dunklKernel ν (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ))) =
      dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) := by
    rw [show Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ) = -Complex.I * ((k * x : ℝ) : ℂ) by
        push_cast; ring, dunklKernel_neg_I_mul_ofReal hν, Complex.conj_conj,
      Complex.ofReal_mul, ← mul_assoc]
  rw [hconj, Complex.ofReal_neg, neg_sq] at hval
  refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans hval
  congr 2; ring

/-- Spectral convolution identity for `dunklFreeKernel` applied to `dunklInvIntegral ν g`
when `-1 / 2 < ν`, `g ∈ L¹(μ_ν)`, and `|k| ‖g k‖ ∈ L¹(μ_ν)`. -/
theorem integral_dunklFreeKernel_mul_dunklInvIntegral {ν : ℝ} (hν : -1 / 2 < ν) {ħ t : ℝ}
    (ht : 0 < ħ * t) {m : ℂ} (hm : 0 < m.im) (x : ℝ) {g : ℝ → ℂ}
    (hg : Integrable g (dunklMeasure ν))
    (hg_mom : Integrable (fun k : ℝ ↦ |k| * ‖g k‖) (dunklMeasure ν)) :
    ∫ y : ℝ, dunklFreeKernel ν ħ t m x y * dunklInvIntegral ν g y ∂(dunklMeasure ν) =
      ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
        ∫ k : ℝ, Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
          g k * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) ∂(dunklMeasure ν) := by
  have : SigmaFinite (dunklMeasure ν) := sigmaFinite_dunklMeasure hν
  obtain ⟨CK, hCK, hK_bd⟩ := norm_dunklFreeKernel_le_gauss hν ht hm x
  set cK : ℝ := m.im / (4 * (ħ * t))
  have hcK : 0 < cK := by positivity
  have hE_cont : Continuous (dunklKernel ν) := (differentiable_dunklKernel hν).continuous
  have hK_cont : Continuous (fun y : ℝ ↦ dunklFreeKernel ν ħ t m x y) :=
    continuous_dunklFreeKernel_right hν ht hm x
  have hprod_int : Integrable (Function.uncurry fun y k : ℝ ↦
      dunklFreeKernel ν ħ t m x y * (g k * dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ))))
      ((dunklMeasure ν).prod (dunklMeasure ν)) := by
    have hK0 : Integrable (fun y : ℝ ↦ CK * (1 + |y|) * Real.exp (-cK * y ^ 2))
        (dunklMeasure ν) := by
      have h0 := (integrable_abs_rpow_mul_exp_dunkl hν hcK 0).const_mul CK
      have h1 := (integrable_abs_rpow_mul_exp_dunkl hν hcK 1).const_mul CK
      exact (h0.add h1).congr (ae_of_all _ fun y ↦ by simp [pow_zero, pow_one]; ring)
    have hK1 : Integrable (fun y : ℝ ↦
        (CK / (2 * ν + 1)) * (1 + |y|) * |y| * Real.exp (-cK * y ^ 2)) (dunklMeasure ν) := by
      have h1 := (integrable_abs_rpow_mul_exp_dunkl hν hcK 1).const_mul (CK / (2 * ν + 1))
      have h2 := (integrable_abs_rpow_mul_exp_dunkl hν hcK 2).const_mul (CK / (2 * ν + 1))
      exact (h1.add h2).congr
        (ae_of_all _ fun y ↦ by dsimp only [Pi.add_apply]; simp only [pow_one]; ring)
    have hdom := (hK0.mul_prod hg.norm).add (hK1.mul_prod hg_mom)
    have hmeas : AEStronglyMeasurable (Function.uncurry fun y k : ℝ ↦
        dunklFreeKernel ν ħ t m x y * (g k * dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ))))
        ((dunklMeasure ν).prod (dunklMeasure ν)) :=
      (hK_cont.comp continuous_fst).aestronglyMeasurable.mul
        ((hg.aestronglyMeasurable.comp_snd (μ := dunklMeasure ν)).mul
          (hE_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
            Complex.I * (p.2 : ℂ) * (p.1 : ℂ))).aestronglyMeasurable)
    refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
    have hE := norm_dunklKernel_I_mul_ofReal_le hν (p.2 * p.1)
    rw [Complex.ofReal_mul, ← mul_assoc, abs_mul] at hE
    dsimp only [Function.uncurry_def, Pi.add_apply]
    rw [norm_mul, norm_mul]
    calc ‖dunklFreeKernel ν ħ t m x p.1‖ * (‖g p.2‖ * ‖dunklKernel ν (Complex.I * ↑p.2 * ↑p.1)‖)
        ≤ (CK * (1 + |p.1|) * Real.exp (-cK * p.1 ^ 2)) *
            (‖g p.2‖ * (1 + |p.2| * |p.1| / (2 * ν + 1))) :=
          mul_le_mul (hK_bd p.1) (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
            (by positivity) (by positivity)
      _ = _ := by ring
  calc ∫ y : ℝ, dunklFreeKernel ν ħ t m x y * dunklInvIntegral ν g y ∂(dunklMeasure ν)
      = ((dunklNormConst ν : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, ∫ k : ℝ,
          dunklFreeKernel ν ħ t m x y * (g k * dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)))
            ∂(dunklMeasure ν) ∂(dunklMeasure ν) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [dunklInvIntegral_apply, ← mul_assoc, mul_comm (dunklFreeKernel _ _ _ _ _ _), mul_assoc,
          ← integral_const_mul]
    _ = ((dunklNormConst ν : ℝ) : ℂ)⁻¹ * ∫ k : ℝ, ∫ y : ℝ,
          dunklFreeKernel ν ħ t m x y * (g k * dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)))
            ∂(dunklMeasure ν) ∂(dunklMeasure ν) := by
        rw [integral_integral_swap hprod_int]
    _ = ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
          ∫ k : ℝ, Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
            g k * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) ∂(dunklMeasure ν) := by
        congr 1; refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
        have hpull : ∫ y : ℝ, dunklFreeKernel ν ħ t m x y *
            (g k * dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ))) ∂(dunklMeasure ν) =
            g k * ∫ y : ℝ, dunklFreeKernel ν ħ t m x y *
              dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)) ∂(dunklMeasure ν) := by
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
        dsimp only
        rw [hpull, integral_dunklFreeKernel_mul_dunklKernel hν ht hm x k]; ring

/-- Short-time delta-function limit (`\eqref{NormK}`) for all `-1 / 2 < ν`, `0 < ħ`, `0 < m.im`,
and `f = dunklInvIntegral ν g` with `g, |k| ‖g k‖ ∈ L¹(dunklMeasure ν)`. -/
theorem tendsto_integral_dunklFreeKernel_of_dunklInvIntegral {ν ħ : ℝ} (hν : -1 / 2 < ν)
    (hħ : 0 < ħ) {m : ℂ} (hm : 0 < m.im) (x : ℝ) {g : ℝ → ℂ}
    (hg : Integrable g (dunklMeasure ν))
    (hg_mom : Integrable (fun k : ℝ ↦ |k| * ‖g k‖) (dunklMeasure ν)) :
    Tendsto (fun t : ℝ ↦
        ∫ y : ℝ, dunklFreeKernel ν ħ t m x y * dunklInvIntegral ν g y ∂(dunklMeasure ν))
      (𝓝[>] 0) (𝓝 (dunklInvIntegral ν g x)) := by
  have hE_cont : Continuous (dunklKernel ν) := (differentiable_dunklKernel hν).continuous
  let bound : ℝ → ℝ := fun k ↦ ‖g k‖ + (|x| / (2 * ν + 1)) * (|k| * ‖g k‖)
  have hbd_int : Integrable bound (dunklMeasure ν) :=
    hg.norm.add (hg_mom.const_mul (|x| / (2 * ν + 1)))
  have hdom : Tendsto (fun t : ℝ ↦ ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
      ∫ k : ℝ, Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
        g k * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) ∂(dunklMeasure ν))
      (𝓝[>] 0) (𝓝 (dunklInvIntegral ν g x)) := by
    rw [dunklInvIntegral_apply]
    refine tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun t ↦
        (((by fun_prop : Continuous fun k : ℝ ↦
          Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m))
            ).aestronglyMeasurable.mul
            hg.aestronglyMeasurable).mul (hE_cont.comp (by fun_prop)).aestronglyMeasurable))
      ?_ hbd_int (ae_of_all _ fun k ↦ ?_))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      refine ae_of_all _ fun k ↦ ?_
      have hα : 0 < (Complex.I * ((ħ * t : ℝ) : ℂ) / (2 * m)).re :=
        re_I_mul_div_two_mul_pos' (mul_pos hħ ht) hm
      have hexp_le : ‖Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m))‖ ≤
        1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff,
          show -Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m) =
            -(Complex.I * ((ħ * t : ℝ) : ℂ) / (2 * m)) * ((k ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.re_mul_ofReal, Complex.neg_re, neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hα.le (sq_nonneg k))
      have hE := norm_dunklKernel_I_mul_ofReal_le hν (k * x)
      rw [Complex.ofReal_mul, ← mul_assoc, abs_mul] at hE
      rw [norm_mul, norm_mul]
      calc ‖Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m))‖ *
            ‖g k‖ * ‖dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ))‖
          ≤ 1 * ‖g k‖ * (1 + |k| * |x| / (2 * ν + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)) hE (norm_nonneg _)
              (by positivity)
        _ = bound k := by dsimp [bound]; ring
    · have hc : Continuous fun t : ℝ ↦
          Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
            g k * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (integral_dunklFreeKernel_mul_dunklInvIntegral hν (mul_pos hħ ht) hm x hg hg_mom).symm

/-- Short-time delta-function limit (`\eqref{NormK}`) for `0 ≤ ν`, `0 < ħ`, `0 < m.im`, and any
`g ∈ L¹(dunklMeasure ν)` (without a first-moment hypothesis, since `‖E_ν(i k y)‖ ≤ 1`). -/
theorem tendsto_integral_dunklFreeKernel_of_dunklInvIntegral_of_nonneg {ν ħ : ℝ} (hν : 0 ≤ ν)
    (hħ : 0 < ħ) {m : ℂ} (hm : 0 < m.im) (x : ℝ) {g : ℝ → ℂ}
    (hg : Integrable g (dunklMeasure ν)) :
    Tendsto (fun t : ℝ ↦
        ∫ y : ℝ, dunklFreeKernel ν ħ t m x y * dunklInvIntegral ν g y ∂(dunklMeasure ν))
      (𝓝[>] 0) (𝓝 (dunklInvIntegral ν g x)) := by
  have hν' : -1 / 2 < ν := by linarith
  have : SigmaFinite (dunklMeasure ν) := sigmaFinite_dunklMeasure hν'
  have hE_cont : Continuous (dunklKernel ν) := (differentiable_dunklKernel hν').continuous
  have hconv (t : ℝ) (ht : 0 < t) :
      ∫ y : ℝ, dunklFreeKernel ν ħ t m x y * dunklInvIntegral ν g y ∂(dunklMeasure ν) =
        ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
          ∫ k : ℝ, Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
            g k * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) ∂(dunklMeasure ν) := by
    have hht : 0 < ħ * t := mul_pos hħ ht
    have hK_int := integrable_dunklFreeKernel hν' hht hm x
    have hprod_int : Integrable (Function.uncurry fun y k : ℝ ↦
        dunklFreeKernel ν ħ t m x y * (g k * dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ))))
        ((dunklMeasure ν).prod (dunklMeasure ν)) := by
      have hK_cont : Continuous (fun y : ℝ ↦ dunklFreeKernel ν ħ t m x y) :=
        continuous_dunklFreeKernel_right hν' hht hm x
      refine (hK_int.norm.mul_prod hg.norm).mono'
        ((hK_cont.comp continuous_fst).aestronglyMeasurable.mul
          ((hg.aestronglyMeasurable.comp_snd (μ := dunklMeasure ν)).mul
            (hE_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
              Complex.I * (p.2 : ℂ) * (p.1 : ℂ))).aestronglyMeasurable))
        (ae_of_all _ fun p ↦ ?_)
      have hE := norm_dunklKernel_I_mul_ofReal_le_one hν (p.2 * p.1)
      rw [Complex.ofReal_mul, ← mul_assoc] at hE
      dsimp only [Function.uncurry_def]; rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (norm_nonneg _) hE) (norm_nonneg _)
    calc ∫ y : ℝ, dunklFreeKernel ν ħ t m x y * dunklInvIntegral ν g y ∂(dunklMeasure ν)
        = ((dunklNormConst ν : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, ∫ k : ℝ,
            dunklFreeKernel ν ħ t m x y * (g k * dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)))
              ∂(dunklMeasure ν) ∂(dunklMeasure ν) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [dunklInvIntegral_apply, ← mul_assoc, mul_comm (dunklFreeKernel _ _ _ _ _ _),
            mul_assoc, ← integral_const_mul]
      _ = ((dunklNormConst ν : ℝ) : ℂ)⁻¹ * ∫ k : ℝ, ∫ y : ℝ,
            dunklFreeKernel ν ħ t m x y * (g k * dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)))
              ∂(dunklMeasure ν) ∂(dunklMeasure ν) := by rw [integral_integral_swap hprod_int]
      _ = _ := by
          congr 1; refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
          have hpull : ∫ y : ℝ, dunklFreeKernel ν ħ t m x y *
              (g k * dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ))) ∂(dunklMeasure ν) =
              g k * ∫ y : ℝ, dunklFreeKernel ν ħ t m x y *
                dunklKernel ν (Complex.I * (k : ℂ) * (y : ℂ)) ∂(dunklMeasure ν) := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
          dsimp only
          rw [hpull, integral_dunklFreeKernel_mul_dunklKernel hν' hht hm x k]; ring
  have hdom : Tendsto (fun t : ℝ ↦ ((dunklNormConst ν : ℝ) : ℂ)⁻¹ *
      ∫ k : ℝ, Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
        g k * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) ∂(dunklMeasure ν))
      (𝓝[>] 0) (𝓝 (dunklInvIntegral ν g x)) := by
    rw [dunklInvIntegral_apply]
    refine tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence (fun k ↦ ‖g k‖)
      (Eventually.of_forall fun t ↦
        (((by fun_prop : Continuous fun k : ℝ ↦
          Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m))
            ).aestronglyMeasurable.mul
            hg.aestronglyMeasurable).mul (hE_cont.comp (by fun_prop)).aestronglyMeasurable))
      ?_ hg.norm (ae_of_all _ fun k ↦ ?_))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      refine ae_of_all _ fun k ↦ ?_
      have hα : 0 < (Complex.I * ((ħ * t : ℝ) : ℂ) / (2 * m)).re :=
        re_I_mul_div_two_mul_pos' (mul_pos hħ ht) hm
      have hexp_le : ‖Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m))‖ ≤
        1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff,
          show -Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m) =
            -(Complex.I * ((ħ * t : ℝ) : ℂ) / (2 * m)) * ((k ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.re_mul_ofReal, Complex.neg_re, neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hα.le (sq_nonneg k))
      have hE := norm_dunklKernel_I_mul_ofReal_le_one hν (k * x)
      rw [Complex.ofReal_mul, ← mul_assoc] at hE
      rw [norm_mul, norm_mul]
      exact (mul_le_of_le_one_right (by positivity) hE).trans
        (mul_le_of_le_one_left (norm_nonneg _) hexp_le)
    · have hc : Continuous fun t : ℝ ↦
          Complex.exp (-Complex.I * ((ħ * t : ℝ) : ℂ) * (k : ℂ) ^ 2 / (2 * m)) *
            g k * dunklKernel ν (Complex.I * (k : ℂ) * (x : ℂ)) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (hconv t ht).symm

/-! ### 2. Time-Sliced Path Integrals (`\eqref{unitiy}`, `\eqref{KPI}`) & Lie–Trotter -/

/-- Single short-time right-endpoint Feynman step kernel
`K_ν(x, y; ε) exp(-(i / ħ) V(x) ε)` (`\eqref{KPI}`). -/
def feynmanStepKernel (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) (x y : ℝ) : ℂ :=
  dunklFreeKernel ν ħ ε m x y * Complex.exp (-(Complex.I / (ħ : ℂ)) * (V x : ℂ) * (ε : ℂ))

/-- Definitional unfolding of `feynmanStepKernel`. -/
theorem feynmanStepKernel_def (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) (x y : ℝ) :
    feynmanStepKernel ν ħ ε m V x y =
      dunklFreeKernel ν ħ ε m x y *
        Complex.exp (-(Complex.I / (ħ : ℂ)) * (V x : ℂ) * (ε : ℂ)) := by rfl

/-- `n`-step iterated right-endpoint time-sliced kernel with respect to `dunklMeasure ν`
(`\eqref{unitiy}`, `\eqref{KPI}`). -/
def feynmanIterKernel (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) : ℕ → ℝ → ℝ → ℂ
  | 0, _, _ => 0
  | 1, x, y => feynmanStepKernel ν ħ ε m V x y
  | n + 2, x, y =>
      ∫ z : ℝ, feynmanStepKernel ν ħ ε m V x z * feynmanIterKernel ν ħ ε m V (n + 1) z y
        ∂(dunklMeasure ν)

/-- Definitional unfolding of `feynmanIterKernel`. -/
theorem feynmanIterKernel_def (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    feynmanIterKernel ν ħ ε m V n x y =
      match n with
      | 0 => 0
      | 1 => feynmanStepKernel ν ħ ε m V x y
      | k + 2 =>
          ∫ z : ℝ, feynmanStepKernel ν ħ ε m V x z * feynmanIterKernel ν ħ ε m V (k + 1) z y
            ∂(dunklMeasure ν) := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Zero-step value of `feynmanIterKernel`. -/
@[simp] theorem feynmanIterKernel_zero (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) (x y : ℝ) :
    feynmanIterKernel ν ħ ε m V 0 x y = 0 := by rfl

/-- Single-step value of `feynmanIterKernel`. -/
@[simp] theorem feynmanIterKernel_one (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) (x y : ℝ) :
    feynmanIterKernel ν ħ ε m V 1 x y = feynmanStepKernel ν ħ ε m V x y := by rfl

/-- Recursive convolution step of `feynmanIterKernel`. -/
theorem feynmanIterKernel_succ (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    feynmanIterKernel ν ħ ε m V (n + 2) x y =
      ∫ z : ℝ, feynmanStepKernel ν ħ ε m V x z * feynmanIterKernel ν ħ ε m V (n + 1) z y
        ∂(dunklMeasure ν) := by rfl

/-- `N`-slice right-endpoint Feynman path integral approximation (`\eqref{KPI}`). -/
def feynmanPathIntegralN (ν ħ t : ℝ) (m : ℂ) (V : ℝ → ℝ) (N : ℕ) (x y : ℝ) : ℂ :=
  feynmanIterKernel ν ħ (t / (N : ℝ)) m V N x y

/-- Definitional unfolding of `feynmanPathIntegralN`. -/
theorem feynmanPathIntegralN_def (ν ħ t : ℝ) (m : ℂ) (V : ℝ → ℝ) (N : ℕ) (x y : ℝ) :
    feynmanPathIntegralN ν ħ t m V N x y =
      feynmanIterKernel ν ħ (t / (N : ℝ)) m V N x y := by rfl

private lemma feynmanIterKernel_zero_potential {ν ħ ε : ℝ} (hν : -1 / 2 < ν) (hħ : 0 < ħ)
    (hε : 0 < ε) {m : ℂ} (hm : 0 < m.im) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ x y : ℝ,
      feynmanIterKernel ν ħ ε m 0 k x y = dunklFreeKernel ν ħ ((k : ℝ) * ε) m x y
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, x, y => by
      simp [feynmanIterKernel_one, feynmanStepKernel_def]
  | k + 2, _, x, y => by
      rw [feynmanIterKernel_succ]
      have ih : ∀ z : ℝ, feynmanIterKernel ν ħ ε m 0 (k + 1) z y =
          dunklFreeKernel ν ħ (((k + 1 : ℕ) : ℝ) * ε) m z y :=
        fun z ↦ feynmanIterKernel_zero_potential hν hħ hε hm (Nat.succ_pos k) z y
      simp_rw [ih, feynmanStepKernel_def, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul,
        Complex.exp_zero, mul_one]
      have hpos : 0 < ((k + 1 : ℕ) : ℝ) * ε := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hε
      rw [← dunklFreeKernel_add hν hħ hpos hε hm x y]
      congr 1; push_cast; ring

/-- For zero potential `V = 0`, the `N`-slice Feynman path integral reproduces `dunklFreeKernel`
exactly for every `N ≥ 1`. -/
theorem feynmanPathIntegralN_zero_potential {ν ħ t : ℝ} (hν : -1 / 2 < ν) (hħ : 0 < ħ)
    (ht : 0 < t) {m : ℂ} (hm : 0 < m.im) {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    feynmanPathIntegralN ν ħ t m 0 N x y = dunklFreeKernel ν ħ t m x y := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [feynmanPathIntegralN_def, feynmanIterKernel_zero_potential hν hħ (div_pos ht hN_pos) hm hN,
    mul_div_cancel₀ t hN_pos.ne']

/-- Single short-time symmetric arithmetic-mean Feynman step kernel
`K_ν(x, y; ε) exp(-(i / ħ) ((V x + V y) / 2) ε)` (used in `\eqref{KPIHO}`). -/
def feynmanSymStepKernel (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) (x y : ℝ) : ℂ :=
  dunklFreeKernel ν ħ ε m x y *
    Complex.exp (-(Complex.I / (ħ : ℂ)) * (((V x + V y) / 2 : ℝ) : ℂ) * (ε : ℂ))

/-- Definitional unfolding of `feynmanSymStepKernel`. -/
theorem feynmanSymStepKernel_def (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) (x y : ℝ) :
    feynmanSymStepKernel ν ħ ε m V x y =
      dunklFreeKernel ν ħ ε m x y *
        Complex.exp (-(Complex.I / (ħ : ℂ)) * (((V x + V y) / 2 : ℝ) : ℂ) * (ε : ℂ)) := by rfl

/-- `n`-step iterated symmetric arithmetic-mean time-sliced kernel (`\eqref{KPIHO}`). -/
def feynmanSymIterKernel (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) : ℕ → ℝ → ℝ → ℂ
  | 0, _, _ => 0
  | 1, x, y => feynmanSymStepKernel ν ħ ε m V x y
  | n + 2, x, y =>
      ∫ z : ℝ, feynmanSymStepKernel ν ħ ε m V x z * feynmanSymIterKernel ν ħ ε m V (n + 1) z y
        ∂(dunklMeasure ν)

/-- Definitional unfolding of `feynmanSymIterKernel`. -/
theorem feynmanSymIterKernel_def (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    feynmanSymIterKernel ν ħ ε m V n x y =
      match n with
      | 0 => 0
      | 1 => feynmanSymStepKernel ν ħ ε m V x y
      | k + 2 =>
          ∫ z : ℝ, feynmanSymStepKernel ν ħ ε m V x z *
            feynmanSymIterKernel ν ħ ε m V (k + 1) z y ∂(dunklMeasure ν) := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Zero-step value of `feynmanSymIterKernel`. -/
@[simp] theorem feynmanSymIterKernel_zero (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) (x y : ℝ) :
    feynmanSymIterKernel ν ħ ε m V 0 x y = 0 := by rfl

/-- Single-step value of `feynmanSymIterKernel`. -/
@[simp] theorem feynmanSymIterKernel_one (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) (x y : ℝ) :
    feynmanSymIterKernel ν ħ ε m V 1 x y = feynmanSymStepKernel ν ħ ε m V x y := by rfl

/-- Recursive convolution step of `feynmanSymIterKernel`. -/
theorem feynmanSymIterKernel_succ (ν ħ ε : ℝ) (m : ℂ) (V : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    feynmanSymIterKernel ν ħ ε m V (n + 2) x y =
      ∫ z : ℝ, feynmanSymStepKernel ν ħ ε m V x z * feynmanSymIterKernel ν ħ ε m V (n + 1) z y
        ∂(dunklMeasure ν) := by rfl

/-- `N`-slice symmetric arithmetic-mean Feynman path integral approximation (`\eqref{KPIHO}`). -/
def feynmanSymPathIntegralN (ν ħ t : ℝ) (m : ℂ) (V : ℝ → ℝ) (N : ℕ) (x y : ℝ) : ℂ :=
  feynmanSymIterKernel ν ħ (t / (N : ℝ)) m V N x y

/-- Definitional unfolding of `feynmanSymPathIntegralN`. -/
theorem feynmanSymPathIntegralN_def (ν ħ t : ℝ) (m : ℂ) (V : ℝ → ℝ) (N : ℕ) (x y : ℝ) :
    feynmanSymPathIntegralN ν ħ t m V N x y =
      feynmanSymIterKernel ν ħ (t / (N : ℝ)) m V N x y := by rfl

private lemma feynmanSymIterKernel_zero_potential {ν ħ ε : ℝ} (hν : -1 / 2 < ν) (hħ : 0 < ħ)
    (hε : 0 < ε) {m : ℂ} (hm : 0 < m.im) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ x y : ℝ,
      feynmanSymIterKernel ν ħ ε m 0 k x y = dunklFreeKernel ν ħ ((k : ℝ) * ε) m x y
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, x, y => by
      simp [feynmanSymIterKernel_one, feynmanSymStepKernel_def]
  | k + 2, _, x, y => by
      rw [feynmanSymIterKernel_succ]
      have ih : ∀ z : ℝ, feynmanSymIterKernel ν ħ ε m 0 (k + 1) z y =
          dunklFreeKernel ν ħ (((k + 1 : ℕ) : ℝ) * ε) m z y :=
        fun z ↦ feynmanSymIterKernel_zero_potential hν hħ hε hm (Nat.succ_pos k) z y
      simp_rw [ih, feynmanSymStepKernel_def, Pi.zero_apply, add_zero, zero_div,
        Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      have hpos : 0 < ((k + 1 : ℕ) : ℝ) * ε := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hε
      rw [← dunklFreeKernel_add hν hħ hpos hε hm x y]
      congr 1; push_cast; ring

/-- For zero potential `V = 0`, the `N`-slice symmetric Feynman path integral reproduces
`dunklFreeKernel` exactly for every `N ≥ 1`. -/
theorem feynmanSymPathIntegralN_zero_potential {ν ħ t : ℝ} (hν : -1 / 2 < ν) (hħ : 0 < ħ)
    (ht : 0 < t) {m : ℂ} (hm : 0 < m.im) {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) :
    feynmanSymPathIntegralN ν ħ t m 0 N x y = dunklFreeKernel ν ħ t m x y := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [feynmanSymPathIntegralN_def,
    feynmanSymIterKernel_zero_potential hν hħ (div_pos ht hN_pos) hm hN,
    mul_div_cancel₀ t hN_pos.ne']

/-- **Bounded-operator Lie–Trotter product formula** (`\eqref{LieTrotter}`): in any complete
complex normed algebra `A` (in particular `E →L[ℂ] E`),
`(exp ((n : ℂ)⁻¹ • a) * exp ((n : ℂ)⁻¹ • b)) ^ n → exp (a + b)` as `n → ∞`. -/
theorem tendsto_lieTrotter_exp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (a b : A) :
    Tendsto (fun n : ℕ ↦
        (NormedSpace.exp (((n : ℂ)⁻¹) • a) * NormedSpace.exp (((n : ℂ)⁻¹) • b)) ^ n)
      atTop (𝓝 (NormedSpace.exp (a + b))) := by
  let _ : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A
  have h := NormedSpace.tendsto_exp_mul_exp_div_pow a b (1 : ℝ)
  rw [one_smul] at h
  refine h.congr fun n ↦ ?_
  have hsmul (u : A) : (1 / (n : ℝ)) • u = ((n : ℂ)⁻¹) • u := by
    rw [one_div, ← Complex.coe_smul (n : ℝ)⁻¹ u, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hsmul a, hsmul b]

private lemma norm_potential_phase (ħ t v : ℝ) :
    ‖Complex.exp (-(Complex.I / (ħ : ℂ)) * (v : ℂ) * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show -(Complex.I / (ħ : ℂ)) * (v : ℂ) * (t : ℂ) =
      Complex.I * ((-(v * t / ħ) : ℝ) : ℂ) by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv]; push_cast; ring,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
  norm_num

/-- Multiplying an `L²(dunklMeasure ν)` function by the unitary phase `exp(-(i / ħ) V(x) t)`
preserves `MemLp ... 2 (dunklMeasure ν)`. -/
theorem memLp_potential_phase_mul (ν ħ t : ℝ) {V : ℝ → ℝ} (hV : Measurable V)
    (f : Lp ℂ 2 (dunklMeasure ν)) :
    MemLp (fun x : ℝ ↦
      Complex.exp (-(Complex.I / (ħ : ℂ)) * (V x : ℂ) * (t : ℂ)) * f x) 2 (dunklMeasure ν) := by
  have hmeas : Measurable (fun x : ℝ ↦
      Complex.exp (-(Complex.I / (ħ : ℂ)) * (V x : ℂ) * (t : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hV)).mul measurable_const))
  exact (Lp.memLp f).mono (hmeas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x ↦ by rw [norm_mul, norm_potential_phase, one_mul])

/-- Unitary potential multiplication operator `f ↦ exp(-(i / ħ) V t) f` on
`L²(ℝ, |x|^{2ν} dx)` for measurable real-valued potential `V`. -/
def dunklPotentialEvolution (ν ħ t : ℝ) (V : ℝ → ℝ) (hV : Measurable V) :
    Lp ℂ 2 (dunklMeasure ν) →L[ℂ] Lp ℂ 2 (dunklMeasure ν) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_potential_phase_mul ν ħ t hV f).toLp _
      map_add' := fun f g ↦ by
        ext
        filter_upwards [(memLp_potential_phase_mul ν ħ t hV (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_potential_phase_mul ν ħ t hV f).toLp _)
            ((memLp_potential_phase_mul ν ħ t hV g).toLp _),
          (memLp_potential_phase_mul ν ħ t hV f).coeFn_toLp,
          (memLp_potential_phase_mul ν ħ t hV g).coeFn_toLp, Lp.coeFn_add f g]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext
        filter_upwards [(memLp_potential_phase_mul ν ħ t hV (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_potential_phase_mul ν ħ t hV f).toLp _),
          (memLp_potential_phase_mul ν ħ t hV f).coeFn_toLp, Lp.coeFn_smul c f]
          with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply,
          smul_eq_mul]
        ring }
    1 fun f ↦ by
      rw [one_mul]; change ‖(memLp_potential_phase_mul ν ħ t hV f).toLp _‖ ≤ ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      refine le_of_eq (congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
        (memLp_potential_phase_mul ν ħ t hV f).aestronglyMeasurable (Lp.aestronglyMeasurable f)
        (ae_of_all _ fun x ↦ by rw [norm_mul, norm_potential_phase, one_mul])))

/-- Definitional unfolding of `dunklPotentialEvolution`. -/
theorem dunklPotentialEvolution_def (ν ħ t : ℝ) (V : ℝ → ℝ) (hV : Measurable V)
    (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklPotentialEvolution ν ħ t V hV f =
      (memLp_potential_phase_mul ν ħ t hV f).toLp _ := by rfl

/-- Almost-everywhere evaluation of `dunklPotentialEvolution`. -/
theorem dunklPotentialEvolution_coeFn_ae (ν ħ t : ℝ) (V : ℝ → ℝ) (hV : Measurable V)
    (f : Lp ℂ 2 (dunklMeasure ν)) :
    ⇑(dunklPotentialEvolution ν ħ t V hV f) =ᵐ[dunklMeasure ν]
      fun x : ℝ ↦ Complex.exp (-(Complex.I / (ħ : ℂ)) * (V x : ℂ) * (t : ℂ)) * f x :=
  (memLp_potential_phase_mul ν ħ t hV f).coeFn_toLp

/-- Isometry (norm preservation) of `dunklPotentialEvolution`. -/
theorem norm_dunklPotentialEvolution (ν ħ t : ℝ) (V : ℝ → ℝ) (hV : Measurable V)
    (f : Lp ℂ 2 (dunklMeasure ν)) :
    ‖dunklPotentialEvolution ν ħ t V hV f‖ = ‖f‖ := by
  rw [dunklPotentialEvolution_def, Lp.norm_toLp, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (memLp_potential_phase_mul ν ħ t hV f).aestronglyMeasurable (Lp.aestronglyMeasurable f)
    (ae_of_all _ fun x ↦ by rw [norm_mul, norm_potential_phase, one_mul]))

/-- Identity at `t = 0` for `dunklPotentialEvolution`. -/
theorem dunklPotentialEvolution_zero (ν ħ : ℝ) (V : ℝ → ℝ) (hV : Measurable V) :
    dunklPotentialEvolution ν ħ 0 V hV = ContinuousLinearMap.id ℂ _ := by
  ext1 f; ext
  filter_upwards [dunklPotentialEvolution_coeFn_ae ν ħ 0 V hV f] with x hx
  rw [hx, ContinuousLinearMap.id_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

/-- One-parameter group law for `dunklPotentialEvolution`. -/
theorem dunklPotentialEvolution_add (ν ħ t₁ t₂ : ℝ) (V : ℝ → ℝ) (hV : Measurable V) :
    dunklPotentialEvolution ν ħ (t₁ + t₂) V hV =
      dunklPotentialEvolution ν ħ t₁ V hV ∘L dunklPotentialEvolution ν ħ t₂ V hV := by
  ext1 f; ext
  filter_upwards [dunklPotentialEvolution_coeFn_ae ν ħ (t₁ + t₂) V hV f,
    dunklPotentialEvolution_coeFn_ae ν ħ t₁ V hV (dunklPotentialEvolution ν ħ t₂ V hV f),
    dunklPotentialEvolution_coeFn_ae ν ħ t₂ V hV f] with x h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- For zero potential `V = 0`, `dunklPotentialEvolution` is the identity operator. -/
theorem dunklPotentialEvolution_zero_potential (ν ħ t : ℝ) :
    dunklPotentialEvolution ν ħ t 0 measurable_const = ContinuousLinearMap.id ℂ _ := by
  ext1 f; ext
  filter_upwards [dunklPotentialEvolution_coeFn_ae ν ħ t 0 measurable_const f] with x hx
  rw [hx, ContinuousLinearMap.id_apply, Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, one_mul]

/-- `N`-step Lie–Trotter time-evolution operator on `L²(ℝ, |x|^{2ν} dx)` (`\eqref{LieTrotter}`):
`(U_0(t / N) ∘ exp(-(i / ħ) V t / N)) ^ N`. -/
def dunklTrotterOp (ν : ℝ) (hν : -1 / 2 < ν) (ħ m t : ℝ) (V : ℝ → ℝ) (hV : Measurable V)
    (N : ℕ) : Lp ℂ 2 (dunklMeasure ν) →L[ℂ] Lp ℂ 2 (dunklMeasure ν) :=
  ((dunklFreeEvolution ν hν ħ m (t / (N : ℝ))).toLinearIsometry.toContinuousLinearMap ∘L
    dunklPotentialEvolution ν ħ (t / (N : ℝ)) V hV) ^ N

/-- Definitional unfolding of `dunklTrotterOp`. -/
theorem dunklTrotterOp_def (ν : ℝ) (hν : -1 / 2 < ν) (ħ m t : ℝ) (V : ℝ → ℝ) (hV : Measurable V)
    (N : ℕ) :
    dunklTrotterOp ν hν ħ m t V hV N =
      ((dunklFreeEvolution ν hν ħ m (t / (N : ℝ))).toLinearIsometry.toContinuousLinearMap ∘L
        dunklPotentialEvolution ν ħ (t / (N : ℝ)) V hV) ^ N := by rfl

/-- `dunklTrotterOp` is an isometry on `L²(ℝ, |x|^{2ν} dx)` for every `N : ℕ`. -/
theorem norm_dunklTrotterOp {ν : ℝ} (hν : -1 / 2 < ν) (ħ m t : ℝ) (V : ℝ → ℝ) (hV : Measurable V)
    (N : ℕ) (f : Lp ℂ 2 (dunklMeasure ν)) :
    ‖dunklTrotterOp ν hν ħ m t V hV N f‖ = ‖f‖ := by
  let T : Lp ℂ 2 (dunklMeasure ν) →L[ℂ] Lp ℂ 2 (dunklMeasure ν) :=
    (dunklFreeEvolution ν hν ħ m (t / (N : ℝ))).toLinearIsometry.toContinuousLinearMap ∘L
      dunklPotentialEvolution ν ħ (t / (N : ℝ)) V hV
  have hT : ∀ g, ‖T g‖ = ‖g‖ := fun g ↦ by
    dsimp only [T]
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, norm_dunklFreeEvolution,
      norm_dunklPotentialEvolution]
  have hpow : ∀ k : ℕ, ∀ g, ‖(T ^ k) g‖ = ‖g‖ := by
    intro k; induction k with
    | zero => intro g; simp
    | succ k ih =>
        intro g
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hT, ih]
  exact hpow N f

/-- For zero potential `V = 0` and `N ≥ 1`, `dunklTrotterOp` reduces identically to
`dunklFreeEvolution ν hν ħ m t`. -/
theorem dunklTrotterOp_zero_potential {ν : ℝ} (hν : -1 / 2 < ν) (ħ m t : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (f : Lp ℂ 2 (dunklMeasure ν)) :
    dunklTrotterOp ν hν ħ m t 0 measurable_const N f = dunklFreeEvolution ν hν ħ m t f := by
  dsimp only [dunklTrotterOp]
  rw [show dunklPotentialEvolution ν ħ (t / (N : ℝ)) 0 measurable_const =
      ContinuousLinearMap.id ℂ _ from dunklPotentialEvolution_zero_potential ν ħ (t / (N : ℝ)),
    ContinuousLinearMap.comp_id]
  have hpow : ∀ k : ℕ, ∀ ε : ℝ,
      (((dunklFreeEvolution ν hν ħ m ε).toLinearIsometry.toContinuousLinearMap) ^ k) f =
        dunklFreeEvolution ν hν ħ m ((k : ℝ) * ε) f := by
    intro k ε; induction k with
    | zero => simp [dunklFreeEvolution_zero]
    | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
          ← dunklFreeEvolution_add]
        congr 1; push_cast; ring
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hpow N (t / (N : ℝ)), mul_div_cancel₀ t hN0]

/-! ### 3. Short-Time Asymptotic (`\eqref{Kshort}`), Action (`\eqref{S}`), Effective Potential -/

/-- Corrected effective potential `V_eff(x) = ħ^2 ν^2 / (2 m x^2) + V(x)` (`\eqref{Veff}`, with
the missing `ħ^2 / 2` factor restored). -/
def dunklEffPotential (ħ m ν : ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  ħ ^ 2 * ν ^ 2 / (2 * m * x ^ 2) + V x

/-- Definitional unfolding of `dunklEffPotential`. -/
theorem dunklEffPotential_def (ħ m ν : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    dunklEffPotential ħ m ν V x = ħ ^ 2 * ν ^ 2 / (2 * m * x ^ 2) + V x := by rfl

/-- At `ν = 0`, `dunklEffPotential` reduces to the bare potential `V`. -/
@[simp] theorem dunklEffPotential_zero_order (ħ m : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    dunklEffPotential ħ m 0 V x = V x := by
  simp [dunklEffPotential_def]

/-- Classical action functional `S[γ] = ∫_0^t (m / 2 * (γ'(s))^2 - V_eff(γ(s))) ds`
(`\eqref{S}`). -/
def dunklAction (m : ℝ) (V_eff : ℝ → ℝ) (t : ℝ) (γ : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (m / 2 * (deriv γ s) ^ 2 - V_eff (γ s))

/-- Definitional unfolding of `dunklAction`. -/
theorem dunklAction_def (m : ℝ) (V_eff : ℝ → ℝ) (t : ℝ) (γ : ℝ → ℝ) :
    dunklAction m V_eff t γ =
      ∫ s in (0 : ℝ)..t, (m / 2 * (deriv γ s) ^ 2 - V_eff (γ s)) := by rfl

private lemma dunklFreeKernel_div_leading_eq {ν ħ s x y ε : ℝ} (hν : -1 / 2 < ν) (hħ : 0 < ħ)
    (hs : 0 < s) (hxy : 0 < x * y) (hε : 0 < ε) :
    let L : ℝ := (|x * y| ^ ν)⁻¹ * Real.sqrt (s / (2 * Real.pi * ħ * ε)) *
      Real.exp (-(s / (2 * ħ * ε)) * (x - y) ^ 2)
    let z : ℝ := s * (x * y) / (ħ * ε)
    dunklFreeKernel ν ħ ε (Complex.I * (s : ℂ)) x y / (L : ℂ) =
      dunklKernel ν (z : ℂ) /
        (((dunklNormConst ν / √(2 * Real.pi)) * Real.exp z * z ^ (-ν) : ℝ) : ℂ) := by
  intro L z
  have hht : 0 < ħ * ε := mul_pos hħ hε
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hm0 : Complex.I * (s : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hsC
  have hhtC : ((ħ * ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hht.ne'
  have hz_pos : 0 < z := div_pos (mul_pos hs hxy) hht
  have hsh : 0 < s / (ħ * ε) := div_pos hs hht
  have hw : Complex.I * (s : ℂ) / (Complex.I * ((ħ * ε : ℝ) : ℂ)) = ((s / (ħ * ε) : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.I_ne_zero, hsC, hhtC]
  have hexp_arg : -(Complex.I * (s : ℂ)) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) /
      (2 * Complex.I * ((ħ * ε : ℝ) : ℂ)) =
      ((-(s / (2 * ħ * ε)) * (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.I_ne_zero, hsC, hhtC]
  have hz_arg : Complex.I * (s : ℂ) * ((x * y : ℝ) : ℂ) / (Complex.I * ((ħ * ε : ℝ) : ℂ)) =
      (z : ℂ) := by
    dsimp [z]; push_cast; field_simp [Complex.I_ne_zero, hsC, hhtC]
  rw [dunklFreeKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hht, hm0⟩ h, hw, hexp_arg, hz_arg,
    ← Complex.ofReal_cpow hsh.le, ← Complex.ofReal_exp]
  have hreal_pref :
      ((dunklNormConst ν)⁻¹ * (s / (ħ * ε)) ^ (ν + 1 / 2) *
          Real.exp (-(s / (2 * ħ * ε)) * (x ^ 2 + y ^ 2))) / L =
        ((dunklNormConst ν / √(2 * Real.pi)) * Real.exp z * z ^ (-ν))⁻¹ := by
    have hnc : dunklNormConst ν ≠ 0 := (dunklNormConst_pos hν).ne'
    have hpi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hD_pos : 0 < (dunklNormConst ν / √(2 * Real.pi)) * Real.exp z * z ^ (-ν) := by
      have := dunklNormConst_pos hν; positivity
    rw [div_eq_iff hL_pos.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hD_pos.ne', eq_comm]
    have hpow : (s / (ħ * ε)) ^ (ν + 1 / 2) * z ^ (-ν) =
        (|x * y| ^ ν)⁻¹ * Real.sqrt (s / (ħ * ε)) := by
      have hz_eq : z = (s / (ħ * ε)) * (x * y) := by dsimp [z]; ring
      rw [hz_eq, Real.mul_rpow hsh.le hxy.le, ← mul_assoc, ← Real.rpow_add hsh,
        show ν + 1 / 2 + -ν = (1 / 2 : ℝ) by ring, ← Real.sqrt_eq_rpow, abs_of_pos hxy,
        Real.rpow_neg hxy.le, mul_comm]
    have hsqrt : Real.sqrt (s / (2 * Real.pi * ħ * ε)) =
        Real.sqrt (s / (ħ * ε)) / √(2 * Real.pi) := by
      rw [show s / (2 * Real.pi * ħ * ε) = (s / (ħ * ε)) / (2 * Real.pi) by ring,
        Real.sqrt_div hsh.le]
    have hexp_mul : Real.exp (-(s / (2 * ħ * ε)) * (x ^ 2 + y ^ 2)) * Real.exp z =
        Real.exp (-(s / (2 * ħ * ε)) * (x - y) ^ 2) := by
      rw [← Real.exp_add]; congr 1; dsimp [z]; field_simp [hħ.ne', hε.ne']; ring
    dsimp [L]
    calc (dunklNormConst ν / √(2 * Real.pi)) * Real.exp z * z ^ (-ν) *
          ((dunklNormConst ν)⁻¹ * (s / (ħ * ε)) ^ (ν + 1 / 2) *
            Real.exp (-(s / (2 * ħ * ε)) * (x ^ 2 + y ^ 2)))
        = (dunklNormConst ν * (dunklNormConst ν)⁻¹) * (√(2 * Real.pi))⁻¹ *
            ((s / (ħ * ε)) ^ (ν + 1 / 2) * z ^ (-ν)) *
            (Real.exp (-(s / (2 * ħ * ε)) * (x ^ 2 + y ^ 2)) * Real.exp z) := by ring
      _ = (|x * y| ^ ν)⁻¹ * (Real.sqrt (s / (ħ * ε)) / √(2 * Real.pi)) *
            Real.exp (-(s / (2 * ħ * ε)) * (x - y) ^ 2) := by
          rw [mul_inv_cancel₀ hnc, one_mul, hpow, hexp_mul]; ring
      _ = _ := by rw [← hsqrt]
  have hC : (((dunklNormConst ν)⁻¹ : ℝ) : ℂ) * (((s / (ħ * ε)) ^ (ν + 1 / 2) : ℝ) : ℂ) *
      ((Real.exp (-(s / (2 * ħ * ε)) * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) / (L : ℂ) =
      (((dunklNormConst ν / √(2 * Real.pi)) * Real.exp z * z ^ (-ν) : ℝ) : ℂ)⁻¹ := by
    exact_mod_cast hreal_pref
  calc (((dunklNormConst ν)⁻¹ : ℂ) * (((s / (ħ * ε)) ^ (ν + 1 / 2) : ℝ) : ℂ) *
        ((Real.exp (-(s / (2 * ħ * ε)) * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) *
        dunklKernel ν (z : ℂ)) / (L : ℂ)
      = ((((dunklNormConst ν)⁻¹ : ℝ) : ℂ) * (((s / (ħ * ε)) ^ (ν + 1 / 2) : ℝ) : ℂ) *
          ((Real.exp (-(s / (2 * ħ * ε)) * (x ^ 2 + y ^ 2)) : ℝ) : ℂ) / (L : ℂ)) *
          dunklKernel ν (z : ℂ) := by push_cast; ring
    _ = _ := by rw [hC, mul_comm, ← div_eq_mul_inv]

/-- Exact short-time asymptotic expansion of `dunklFreeKernel` as `ε → 0⁺` for `x * y > 0`
(corrected `\eqref{Kshort}`): the `O(ε)` term has coefficient `-ħ ν^2 / (2 s x y)`. -/
theorem dunklFreeKernel_shortTime_asymptotic {ν ħ s x y : ℝ} (hν : -1 / 2 < ν) (hħ : 0 < ħ)
    (hs : 0 < s) (hxy : 0 < x * y) :
    let L : ℝ → ℝ := fun ε ↦
      (|x * y| ^ ν)⁻¹ * Real.sqrt (s / (2 * Real.pi * ħ * ε)) *
        Real.exp (-(s / (2 * ħ * ε)) * (x - y) ^ 2)
    (fun ε : ℝ ↦ dunklFreeKernel ν ħ ε (Complex.I * (s : ℂ)) x y / (L ε : ℂ) -
      (1 - ((ħ * ν ^ 2 / (2 * s * (x * y)) : ℝ) : ℂ) * (ε : ℂ)))
      =O[𝓝[>] 0] fun ε : ℝ ↦ ε ^ 2 := by
  intro L
  let c : ℝ := s * (x * y) / ħ
  have hc : 0 < c := div_pos (mul_pos hs hxy) hħ
  have htend : Tendsto (fun ε : ℝ ↦ s * (x * y) / (ħ * ε)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun ε : ℝ ↦ c * ε⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
    exact h1.congr fun ε ↦ by dsimp [c]; ring
  have hO := (dunklKernel_asymptotic_pos hν).comp_tendsto htend
  have hO' : (fun ε : ℝ ↦ dunklFreeKernel ν ħ ε (Complex.I * (s : ℂ)) x y / (L ε : ℂ) -
      (1 - ((ħ * ν ^ 2 / (2 * s * (x * y)) : ℝ) : ℂ) * (ε : ℂ))) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ (c⁻¹ * ε) ^ 2) := by
    refine hO.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [Function.comp_apply]
      rw [dunklFreeKernel_div_leading_eq hν hħ hs hxy hε]
      congr 2
      have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      have hxyC : ((x * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxy.ne'
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      push_cast; field_simp [hħC, hsC, hxyC, hεC]
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [Function.comp_apply]
      have hz : 0 < s * (x * y) / (ħ * ε) := div_pos (mul_pos hs hxy) (mul_pos hħ hε)
      rw [Real.rpow_neg hz.le, Real.rpow_two, ← inv_pow, inv_div]
      change (ħ * ε / (s * (x * y))) ^ 2 = (c⁻¹ * ε) ^ 2
      dsimp [c]; field_simp [hħ.ne', hs.ne', hxy.ne']
  refine hO'.trans (Asymptotics.IsBigO.of_bound (c⁻¹ ^ 2) ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), mul_pow]

/-- Exponential short-time asymptotic of `dunklFreeKernel` as `ε → 0⁺` for `x * y > 0`
(corrected `\eqref{Kshort}` with the centrifugal potential `ħ^2 ν^2 / (2 m x y)`). -/
theorem dunklFreeKernel_shortTime_exp_asymptotic {ν ħ s x y : ℝ} (hν : -1 / 2 < ν) (hħ : 0 < ħ)
    (hs : 0 < s) (hxy : 0 < x * y) :
    let L : ℝ → ℝ := fun ε ↦
      (|x * y| ^ ν)⁻¹ * Real.sqrt (s / (2 * Real.pi * ħ * ε)) *
        Real.exp (-(s / (2 * ħ * ε)) * (x - y) ^ 2)
    (fun ε : ℝ ↦ dunklFreeKernel ν ħ ε (Complex.I * (s : ℂ)) x y / (L ε : ℂ) -
      Complex.exp (-(Complex.I / (ħ : ℂ)) *
        (((ħ ^ 2 * ν ^ 2 : ℝ) : ℂ) / (2 * (Complex.I * (s : ℂ)) * ((x * y : ℝ) : ℂ))) *
        (ε : ℂ)))
      =O[𝓝[>] 0] fun ε : ℝ ↦ ε ^ 2 := by
  intro L
  let α : ℝ := ħ * ν ^ 2 / (2 * s * (x * y))
  have hα_nn : 0 ≤ α := by positivity
  have hexp_O : (fun ε : ℝ ↦ Complex.exp (-((α : ℂ) * (ε : ℂ))) -
      (1 - (α : ℂ) * (ε : ℂ))) =O[𝓝[>] 0] fun ε : ℝ ↦ ε ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (α ^ 2) ?_
    have hmem : Set.Ioo (0 : ℝ) (1 / (α + 1)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hmem] with ε ⟨hε0, hε1⟩
    have hαε : |-(α * ε)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hα_nn hε0.le)]
      have h1 : α * ε ≤ α * (1 / (α + 1)) := mul_le_mul_of_nonneg_left hε1.le hα_nn
      have h2 : α * (1 / (α + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      linarith
    have hb := Real.abs_exp_sub_one_sub_id_le hαε
    rw [show -((α : ℂ) * (ε : ℂ)) = ((-(α * ε) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, show (1 : ℂ) - (α : ℂ) * (ε : ℂ) = ((1 + -(α * ε) : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (sq_nonneg _), show Real.exp (-(α * ε)) - (1 + -(α * ε)) =
        Real.exp (-(α * ε)) - 1 - -(α * ε) by ring]
    exact hb.trans_eq (by ring)
  have hsub := (dunklFreeKernel_shortTime_asymptotic hν hħ hs hxy).sub hexp_O
  refine hsub.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with ε _
  have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hxyC : ((x * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxy.ne'
  have harg : -(Complex.I / (ħ : ℂ)) *
      (((ħ ^ 2 * ν ^ 2 : ℝ) : ℂ) / (2 * (Complex.I * (s : ℂ)) * ((x * y : ℝ) : ℂ))) * (ε : ℂ) =
      -((α : ℂ) * (ε : ℂ)) := by
    dsimp [α]; push_cast; field_simp [Complex.I_ne_zero, hħC, hsC, hxyC]
  rw [harg]; dsimp [L, α]; ring

private lemma tendsto_printed_shortTime_diff_div {ħ : ℝ} (hħ : 0 < ħ) :
    let L : ℝ → ℝ := fun ε ↦
      (|(1 : ℝ) * 1| ^ (1 : ℝ))⁻¹ * Real.sqrt (1 / (2 * Real.pi * ħ * ε)) *
        Real.exp (-(1 / (2 * ħ * ε)) * ((1 : ℝ) - 1) ^ 2)
    let printedExp : ℝ → ℂ := fun ε ↦
      Complex.exp (-(Complex.I / (ħ : ℂ)) *
        (((1 : ℝ) ^ 2 : ℝ) / ((Complex.I * (1 : ℂ)) * ((1 * 1 : ℝ) : ℂ))) * (ε : ℂ))
    Tendsto (fun ε : ℝ ↦
      (dunklFreeKernel 1 ħ ε (Complex.I * (1 : ℂ)) 1 1 / (L ε : ℂ) - printedExp ε) / (ε : ℂ))
      (𝓝[>] 0) (𝓝 (((1 / ħ - ħ / 2 : ℝ) : ℂ))) := by
  intro L printedExp
  have hO := dunklFreeKernel_shortTime_asymptotic (ν := 1) (ħ := ħ) (s := 1) (x := 1) (y := 1)
    (by norm_num : (-1 / 2 : ℝ) < 1) hħ (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 * 1)
  have hexp_O : (fun ε : ℝ ↦ printedExp ε - (1 - ((1 / ħ : ℝ) : ℂ) * (ε : ℂ))) =O[𝓝[>] 0]
      fun ε : ℝ ↦ ε ^ 2 := by
    refine Asymptotics.IsBigO.of_bound ((1 / ħ) ^ 2) ?_
    filter_upwards [Ioo_mem_nhdsGT hħ] with ε ⟨hε0, hε1⟩
    have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
    have harg : -(Complex.I / (ħ : ℂ)) *
        (((1 : ℝ) ^ 2 : ℝ) / ((Complex.I * (1 : ℂ)) * ((1 * 1 : ℝ) : ℂ))) * (ε : ℂ) =
        ((-(1 / ħ * ε) : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.I_ne_zero, hħC]
    have hbd_arg : |-(1 / ħ * ε)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hħ,
        mul_one]; exact hε1.le
    have hb := Real.abs_exp_sub_one_sub_id_le hbd_arg
    dsimp [printedExp]
    rw [harg, ← Complex.ofReal_exp,
      show (1 : ℂ) - ((1 / ħ : ℝ) : ℂ) * (ε : ℂ) = ((1 + -(1 / ħ * ε) : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_sub, Complex.norm_real]
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
    rw [show Real.exp (-(1 / ħ * ε)) - (1 + -(1 / ħ * ε)) =
      Real.exp (-(1 / ħ * ε)) - 1 - -(1 / ħ * ε) by ring]
    exact hb.trans_eq (by ring)
  have hdiff_O : (fun ε : ℝ ↦ (dunklFreeKernel 1 ħ ε (Complex.I * (1 : ℂ)) 1 1 / (L ε : ℂ) -
      printedExp ε) / (ε : ℂ) - ((1 / ħ - ħ / 2 : ℝ) : ℂ)) =O[𝓝[>] 0] fun ε : ℝ ↦ ε := by
    have hcomb := hO.sub hexp_O
    obtain ⟨C, hC⟩ := hcomb.bound
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, self_mem_nhdsWithin] with ε hε (hεpos : 0 < ε)
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hεpos.ne'
    have hħC : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
    have halg : (dunklFreeKernel 1 ħ ε (Complex.I * (1 : ℂ)) 1 1 / (L ε : ℂ) - printedExp ε) /
        (ε : ℂ) - ((1 / ħ - ħ / 2 : ℝ) : ℂ) =
        ((dunklFreeKernel 1 ħ ε (Complex.I * (1 : ℂ)) 1 1 / (L ε : ℂ) -
          (1 - ((ħ * 1 ^ 2 / (2 * 1 * (1 * 1)) : ℝ) : ℂ) * (ε : ℂ))) -
          (printedExp ε - (1 - ((1 / ħ : ℝ) : ℂ) * (ε : ℂ)))) / (ε : ℂ) := by
      push_cast; field_simp [hεC, hħC]; ring
    rw [halg, norm_div, Complex.norm_real, Real.norm_of_nonneg hεpos.le,
      div_le_iff₀ hεpos]
    dsimp only [L]
    rw [Real.norm_of_nonneg (sq_nonneg ε)] at hε
    exact hε.trans_eq (by ring)
  have hzero : Tendsto (fun ε : ℝ ↦ (dunklFreeKernel 1 ħ ε (Complex.I * (1 : ℂ)) 1 1 / (L ε : ℂ) -
      printedExp ε) / (ε : ℂ) - ((1 / ħ - ħ / 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    hdiff_O.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa using hzero.add_const (((1 / ħ - ħ / 2 : ℝ) : ℂ))

/-- **Erratum #5 counterexample** (`\eqref{Kshort}`, `\eqref{Veff}`):
1. At `ν = 1, ħ = 1, s = 1, x = 1, y = 1`, the discrepancy `(K_1 / L - printedExp) / ε` tends to
   `1 / 2 ≠ 0` as `ε → 0⁺` (reflecting the missing factor `1 / 2`).
2. At `ν = 1, ħ = 2, s = 1, x = 1, y = 1`, the discrepancy `(K_1 / L - printedExp) / ε` tends to
   `-1 / 2 ≠ 0` as `ε → 0⁺` (reflecting the missing factor `ħ^2 / 2`).
3. For opposite-sign endpoints `x = 1, y = -1` (`ν = 1, ħ = 1, s = 1`),
   `‖K_1(1, -1; ε) / L(ε)‖ → +∞` as `ε → 0⁺`, so `K_1 / L` does not tend to `1`. -/
theorem erratum_short_time_centrifugal_counterexample :
    let L (ħ x y ε : ℝ) : ℝ :=
      (|x * y| ^ (1 : ℝ))⁻¹ * Real.sqrt (1 / (2 * Real.pi * ħ * ε)) *
        Real.exp (-(1 / (2 * ħ * ε)) * (x - y) ^ 2)
    let printedExp (ħ ε : ℝ) : ℂ :=
      Complex.exp (-(Complex.I / (ħ : ℂ)) *
        (((1 : ℝ) ^ 2 : ℝ) / ((Complex.I * (1 : ℂ)) * ((1 * 1 : ℝ) : ℂ))) * (ε : ℂ))
    (Tendsto (fun ε : ℝ ↦
        (dunklFreeKernel 1 1 ε (Complex.I * (1 : ℂ)) 1 1 / (L 1 1 1 ε : ℂ) - printedExp 1 ε) /
          (ε : ℂ)) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) : ℂ)) ∧
      ((1 / 2 : ℝ) : ℂ) ≠ 0) ∧
    (Tendsto (fun ε : ℝ ↦
        (dunklFreeKernel 1 2 ε (Complex.I * (1 : ℂ)) 1 1 / (L 2 1 1 ε : ℂ) - printedExp 2 ε) /
          (ε : ℂ)) (𝓝[>] 0) (𝓝 ((-1 / 2 : ℝ) : ℂ)) ∧
      ((-1 / 2 : ℝ) : ℂ) ≠ 0) ∧
    (Tendsto (fun ε : ℝ ↦
        ‖dunklFreeKernel 1 1 ε (Complex.I * (1 : ℂ)) 1 (-1) / (L 1 1 (-1) ε : ℂ)‖)
        (𝓝[>] 0) atTop ∧
      ¬ Tendsto (fun ε : ℝ ↦
        dunklFreeKernel 1 1 ε (Complex.I * (1 : ℂ)) 1 (-1) / (L 1 1 (-1) ε : ℂ))
        (𝓝[>] 0) (𝓝 1)) := by
  intro L printedExp
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩, ?_⟩
  · have h1 := tendsto_printed_shortTime_diff_div (ħ := 1) one_pos
    rw [show (1 / 1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h1
    simpa [L, printedExp] using h1
  · have h2 := tendsto_printed_shortTime_diff_div (ħ := 2) two_pos
    rw [show (1 / 2 - 2 / 2 : ℝ) = -1 / 2 by norm_num] at h2
    simpa [L, printedExp] using h2
  · have hO_neg := (dunklKernel_asymptotic_neg (ν := 1) (by norm_num) one_ne_zero).comp_tendsto
      tendsto_inv_nhdsGT_zero
    have hE_lim : Tendsto (fun ε : ℝ ↦
        dunklKernel 1 ((-(ε⁻¹) : ℝ) : ℂ) /
          (((1 * dunklNormConst 1 / (2 * √(2 * Real.pi))) * Real.exp ε⁻¹ *
            (ε⁻¹) ^ (-(1 + 1 : ℝ)) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun ε : ℝ ↦
          dunklKernel 1 ((-(ε⁻¹) : ℝ) : ℂ) /
            (((1 * dunklNormConst 1 / (2 * √(2 * Real.pi))) * Real.exp ε⁻¹ *
              (ε⁻¹) ^ (-(1 + 1 : ℝ)) : ℝ) : ℂ) -
            (1 - (((1 ^ 2 - 1 : ℝ) : ℂ) / (2 * ((ε⁻¹ : ℝ) : ℂ))))) (𝓝[>] 0) (𝓝 0) :=
        hO_neg.trans_tendsto ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          tendsto_inv_nhdsGT_zero)
      have h0' : Tendsto (fun ε : ℝ ↦
          dunklKernel 1 ((-(ε⁻¹) : ℝ) : ℂ) /
            (((1 * dunklNormConst 1 / (2 * √(2 * Real.pi))) * Real.exp ε⁻¹ *
              (ε⁻¹) ^ (-(1 + 1 : ℝ)) : ℝ) : ℂ) - 1) (𝓝[>] 0) (𝓝 0) :=
        h0.congr fun ε ↦ by simp
      simpa using h0'.add_const (1 : ℂ)
    have hnorm_lim : Tendsto (fun ε : ℝ ↦
        ‖dunklKernel 1 ((-(ε⁻¹) : ℝ) : ℂ) /
          (((1 * dunklNormConst 1 / (2 * √(2 * Real.pi))) * Real.exp ε⁻¹ *
            (ε⁻¹) ^ (-(1 + 1 : ℝ)) : ℝ) : ℂ)‖) (𝓝[>] 0) (𝓝 1) := by
      simpa using hE_lim.norm
    have hfactor : Tendsto (fun ε : ℝ ↦ (ε / 2) * Real.exp (2 / ε)) (𝓝[>] 0) atTop := by
      have hsub : ∀ᶠ ε : ℝ in 𝓝[>] 0, (1 / 2 : ℝ) * (2 / ε) ≤ (ε / 2) * Real.exp (2 / ε) := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 / ε by positivity) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial] at hexp
        have hsq : (2 / ε) ^ 2 / 2 ≤ Real.exp (2 / ε) := by
          have : 0 ≤ 1 + 2 / ε := by positivity
          norm_num at hexp; linarith
        calc (1 / 2 : ℝ) * (2 / ε) = (ε / 2) * ((2 / ε) ^ 2 / 2) := by field_simp [hε.ne']
          _ ≤ (ε / 2) * Real.exp (2 / ε) := mul_le_mul_of_nonneg_left hsq (by positivity)
      exact tendsto_atTop_mono' _ hsub
        (by simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero)
    have hdiv_atTop : Tendsto (fun ε : ℝ ↦
        ‖dunklFreeKernel 1 1 ε (Complex.I * (1 : ℂ)) 1 (-1) / (L 1 1 (-1) ε : ℂ)‖)
        (𝓝[>] 0) atTop := by
      have hmul : Tendsto (fun ε : ℝ ↦
          ((ε / 2) * Real.exp (2 / ε)) *
            ‖dunklKernel 1 ((-(ε⁻¹) : ℝ) : ℂ) /
              (((1 * dunklNormConst 1 / (2 * √(2 * Real.pi))) * Real.exp ε⁻¹ *
                (ε⁻¹) ^ (-(1 + 1 : ℝ)) : ℝ) : ℂ)‖) (𝓝[>] 0) atTop :=
        hfactor.atTop_mul_pos zero_lt_one hnorm_lim
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      have hnc : 0 < dunklNormConst 1 := dunklNormConst_pos (by norm_num)
      have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hL_pos : 0 < L 1 1 (-1) ε := by dsimp [L]; positivity
      have hK_eq : dunklFreeKernel 1 1 ε (Complex.I * (1 : ℂ)) 1 (-1) =
          (((dunklNormConst 1)⁻¹ * (ε⁻¹) ^ ((1 : ℝ) + 1 / 2) * Real.exp (-(ε⁻¹)) : ℝ) : ℂ) *
            dunklKernel 1 ((-(ε⁻¹) : ℝ) : ℂ) := by
        rw [dunklFreeKernel_def,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨by simpa using hε, by simp⟩ h,
          show Complex.I * (1 : ℂ) / (Complex.I * ((1 * ε : ℝ) : ℂ)) = ((ε⁻¹ : ℝ) : ℂ) by
            push_cast; field_simp [Complex.I_ne_zero, hεC],
          show -(Complex.I * (1 : ℂ)) * (((1 : ℝ) ^ 2 + (-1) ^ 2 : ℝ) : ℂ) /
            (2 * Complex.I * ((1 * ε : ℝ) : ℂ)) = ((-(ε⁻¹) : ℝ) : ℂ) by
            push_cast; field_simp [Complex.I_ne_zero, hεC]; norm_num,
          show Complex.I * (1 : ℂ) * (((1 : ℝ) * (-1) : ℝ) : ℂ) /
            (Complex.I * ((1 * ε : ℝ) : ℂ)) = ((-(ε⁻¹) : ℝ) : ℂ) by
            push_cast; field_simp [Complex.I_ne_zero, hεC],
          ← Complex.ofReal_cpow (inv_nonneg.mpr hε.le), ← Complex.ofReal_exp]
        push_cast; ring
      have hratio : ((dunklNormConst 1)⁻¹ * (ε⁻¹) ^ ((1 : ℝ) + 1 / 2) * Real.exp (-(ε⁻¹))) /
          L 1 1 (-1) ε *
          ((1 * dunklNormConst 1 / (2 * √(2 * Real.pi))) * Real.exp ε⁻¹ *
            (ε⁻¹) ^ (-(1 + 1 : ℝ))) = (ε / 2) * Real.exp (2 / ε) := by
        have hL_eq : L 1 1 (-1) ε = (√(2 * Real.pi))⁻¹ * Real.sqrt ε⁻¹ * Real.exp (-(2 / ε)) := by
          dsimp [L]
          rw [show |(1 : ℝ) * -1| = 1 by norm_num, Real.one_rpow, inv_one, one_mul,
            show (1 : ℝ) / (2 * Real.pi * 1 * ε) = (2 * Real.pi)⁻¹ * ε⁻¹ by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_inv]
          congr 2; ring
        have hpow : (ε⁻¹) ^ ((1 : ℝ) + 1 / 2) * (ε⁻¹) ^ (-(1 + 1 : ℝ)) =
            Real.sqrt ε⁻¹ * ε := by
          rw [← Real.rpow_add (inv_pos.mpr hε), show (1 : ℝ) + 1 / 2 + -(1 + 1) = -(1 / 2 : ℝ) by
              norm_num, Real.rpow_neg (inv_nonneg.mpr hε.le), ← Real.sqrt_eq_rpow,
            Real.sqrt_inv, inv_inv]
          have hsq : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
          field_simp [hsq]; exact Real.sq_sqrt hε.le
        have hexp_eq : Real.exp (-(ε⁻¹)) * Real.exp ε⁻¹ = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hexp2 : (Real.exp (-(2 / ε)))⁻¹ = Real.exp (2 / ε) := by rw [Real.exp_neg, inv_inv]
        rw [hL_eq]
        have hsε : Real.sqrt ε⁻¹ ≠ 0 := (Real.sqrt_pos.mpr (inv_pos.mpr hε)).ne'
        calc ((dunklNormConst 1)⁻¹ * (ε⁻¹) ^ ((1 : ℝ) + 1 / 2) * Real.exp (-(ε⁻¹))) /
              ((√(2 * Real.pi))⁻¹ * Real.sqrt ε⁻¹ * Real.exp (-(2 / ε))) *
              ((1 * dunklNormConst 1 / (2 * √(2 * Real.pi))) * Real.exp ε⁻¹ *
                (ε⁻¹) ^ (-(1 + 1 : ℝ)))
            = ((dunklNormConst 1)⁻¹ * dunklNormConst 1) *
                ((√(2 * Real.pi))⁻¹ * √(2 * Real.pi)) *
                (Real.exp (-(ε⁻¹)) * Real.exp ε⁻¹) *
                ((ε⁻¹) ^ ((1 : ℝ) + 1 / 2) * (ε⁻¹) ^ (-(1 + 1 : ℝ))) *
                (Real.sqrt ε⁻¹)⁻¹ * (Real.exp (-(2 / ε)))⁻¹ / 2 := by
                field_simp [hpi.ne', hsε, (Real.exp_pos _).ne']
          _ = (Real.sqrt ε⁻¹ * ε) * (Real.sqrt ε⁻¹)⁻¹ * Real.exp (2 / ε) / 2 := by
                rw [inv_mul_cancel₀ hnc.ne', inv_mul_cancel₀ hpi.ne', hexp_eq, hpow, hexp2]; ring
          _ = (ε / 2) * Real.exp (2 / ε) := by
                rw [mul_right_comm (Real.sqrt ε⁻¹), mul_inv_cancel₀ hsε, one_mul]; ring
      rw [hK_eq]
      conv_rhs =>
        rw [mul_div_right_comm, norm_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ (dunklNormConst 1)⁻¹ *
            (ε⁻¹) ^ ((1 : ℝ) + 1 / 2) * Real.exp (-(ε⁻¹))),
          Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
      conv_lhs =>
        rw [norm_div, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ (1 * dunklNormConst 1 / (2 * √(2 * Real.pi))) *
            Real.exp ε⁻¹ * (ε⁻¹) ^ (-(1 + 1 : ℝ)))]
      rw [← hratio]
      have hd_ne : (1 * dunklNormConst 1 / (2 * √(2 * Real.pi))) * Real.exp ε⁻¹ *
          (ε⁻¹) ^ (-(1 + 1 : ℝ)) ≠ 0 := by positivity
      field_simp [hd_ne]
    refine ⟨hdiv_atTop, fun h1 ↦ ?_⟩
    have hbn : Tendsto (fun ε : ℝ ↦
        ‖dunklFreeKernel 1 1 ε (Complex.I * (1 : ℂ)) 1 (-1) / (L 1 1 (-1) ε : ℂ)‖)
        (𝓝[>] 0) (𝓝 1) := by simpa using h1.norm
    have hcontra := (hdiv_atTop.eventually (eventually_gt_atTop (2 : ℝ))).and
      (hbn.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
    obtain ⟨ε, hgt, hlt⟩ := hcontra.exists
    linarith

end Papers.arxiv_2312_12895

end
