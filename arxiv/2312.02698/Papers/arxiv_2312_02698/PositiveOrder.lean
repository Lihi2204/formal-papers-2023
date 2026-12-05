module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, Yoshiki Otobe, "Power means
   of random variables and characterizations of distributions via fractional calculus",
   arXiv:2312.02698v2, https://arxiv.org/abs/2312.02698v2, DOI:
   https://doi.org/10.37190/0208-4147.00175. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2312_02698.Basic

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Kernel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fractional Derivatives of Positive Order and Complex Power Means

Formalization of Section 3 (`sec:pos`, `main.tex:381-508`) of *Power means of random variables and
characterizations of distributions via fractional calculus* (`arXiv:2312.02698`), covering
complex-argument Gamma identities `(3.3)`, Marchaud left fractional derivatives of positive real
part order, fractional moments via characteristic functions, and the fractional derivative and
continuity of expectations of complex power means for `0 ≤ p ≤ 1`.

## Main declarations

- `integral_one_sub_exp_I_mul_div_cpow`, `integral_one_sub_exp_neg_I_mul_div_cpow`:
  complex-argument Gamma identity `(3.3)` on `\overline{\mathbb{H}}` and on
  `\overline{-\mathbb{H}} \setminus (-\infty, 0)`.
- `marchaudDerivPos`, `leftFracDerivPos`: Marchaud's left fractional derivative at `0` for
  `\lambda \in V` (`\mathrm{Re}(\lambda) > 0`), unified with the integer-order derivative along
  `(-\infty, 0]` at `\lambda = m \in \mathbb{N}`.
- `marchaudDerivPos_charFun_closedUpperHalfPlane`,
  `marchaudDerivPos_charFun_closedLowerHalfPlane`: fractional derivative identities for
  characteristic functions on `\overline{\mathbb{H}}` and `\overline{-\mathbb{H}} \setminus
  (-\infty, 0)` (Lemma 3.2).
- `expect_add_cpow_eq_integral_charFun_pos`: integral representation of `E[(X + \alpha)^\lambda]`
  for `\alpha \in \overline{\mathbb{H}}` and `\lambda \in V` with `\mathrm{Re}(\lambda) \notin
  \mathbb{N}` (Proposition 3.3).
- `leftFracDerivPos_powerMean_closedUpperHalfPlane`, `continuousOn_expect_complexPowerMean_pos`:
  fractional derivative formula and continuity on `[0, 1]` for expectations of complex power
  means of i.i.d. `\overline{\mathbb{H}}`-valued random variables in `L^1` (Theorem 3.4).
- `integrable_powerMean_shift`, `leftFracDerivPos_powerMean_shift`,
  `continuousOn_expect_complexPowerMean_shift`: specialization to shifted random variables
  `X_j + \alpha` with `\alpha \in \overline{\mathbb{H}}` (Corollary 3.5).

## Source correspondence

- Equation `(3.3)` (`main.tex:438-441`): `integral_one_sub_exp_I_mul_div_cpow`,
  `integral_one_sub_exp_neg_I_mul_div_cpow`.
- Definition 3.1 (`main.tex:390-396, 472`): `marchaudDerivPos`, `leftFracDerivPos`.
- Lemma 3.2 (`main.tex:399-411`, `lem:positive-basic-1`):
  `marchaudDerivPos_charFun_closedUpperHalfPlane`,
  `marchaudDerivPos_charFun_closedLowerHalfPlane`.
- Proposition 3.3 (`main.tex:449-455`, `prop:integral-posi-fractional`):
  `expect_add_cpow_eq_integral_charFun_pos`.
- Theorem 3.4 (`main.tex:462-491`, `thm:QAM-posi-upper`):
  `leftFracDerivPos_powerMean_closedUpperHalfPlane`, `continuousOn_expect_complexPowerMean_pos`.
- Corollary 3.5 (`main.tex:496-504`, `cor:QAM-posi-upper`): `integrable_powerMean_shift`,
  `leftFracDerivPos_powerMean_shift`, `continuousOn_expect_complexPowerMean_shift`.

## Formalization notes

- In Lemma 3.2 (ii) (`main.tex:407-410`), under the paper's principal branch `-\pi < \arg z \le \pi`
  (`main.tex:147`), negative real values `z \in (-\infty, 0) \subset \overline{-\mathbb{H}}` carry
  `\arg z = +\pi` rather than `-\pi`, so `(-z)^\delta i^{-\delta} = e^{-2\pi i \delta} z^\delta
  (-i)^{-\delta} \ne z^\delta (-i)^{-\delta}` when `0 < \mathrm{Re}(\delta) < 1`. Excluding the
  negative real branch cut `(Z \omega).\mathrm{arg} \ne \pi` restores equality.
-/

public section

namespace Papers.arxiv_2312_02698

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Real Interval

/-! ### Complex-argument Gamma integrals `(3.3)` -/

private lemma measurable_cpow_const {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℂ}
    (hf : Measurable f) (c : ℂ) : Measurable (fun ω ↦ f ω ^ c) := by
  have heq : (fun ω ↦ f ω ^ c) = fun ω ↦ if f ω = 0 then (if c = 0 then (1 : ℂ) else 0) else
      Complex.exp (Complex.log (f ω) * c) := by
    ext ω; by_cases h : f ω = 0 <;> simp [Complex.cpow_def, h]
  rw [heq]
  exact Measurable.ite (hf (measurableSet_singleton 0)) measurable_const
    (Complex.measurable_exp.comp ((Complex.measurable_log.comp hf).mul_const c))

private lemma norm_exp_sub_one_le_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t := by
    intro t _
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).cexp
  have hftc : ∫ t in (0 : ℝ)..1, z * Complex.exp ((t : ℂ) * z) = Complex.exp z - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ ↦ z * Complex.exp ((t : ℂ) * z)) (a := (0 : ℝ)) (b := 1)
    (C := ‖z‖) fun t ht ↦ ?_).trans_eq (by norm_num)
  rw [uIoc_of_le zero_le_one] at ht
  rw [norm_mul, Complex.norm_exp]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by simpa using mul_nonpos_of_nonneg_of_nonpos ht.1.le hz))

private lemma integrableOn_and_integral_norm_one_sub_exp_neg_mul_div_cpow
    {delta w : ℂ} (hdelta0 : 0 < delta.re) (hdelta1 : delta.re < 1) (hw : 0 ≤ w.re) :
    IntegrableOn (fun u : ℝ ↦ (1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) ^ (1 + delta)) (Ioi 0) ∧
      (∫ u : ℝ in Ioi (0 : ℝ),
        ‖(1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) ^ (1 + delta)‖) ≤
        ‖w‖ ^ delta.re * (1 / (1 - delta.re) + 2 / delta.re) := by
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ (1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) ^ (1 + delta))
      (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦
      (ContinuousAt.div (by fun_prop) (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne'))
        (Complex.cpow_ne_zero_iff.mpr
          (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne')))).continuousWithinAt)
      measurableSet_Ioi
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : EqOn (fun u : ℝ ↦ (1 - Complex.exp (-(0 : ℂ) * (u : ℂ))) / (u : ℂ) ^ (1 + delta))
        (fun _ ↦ 0) (Ioi 0) := fun _ _ ↦ by simp
    refine ⟨(integrableOn_zero (μ := volume) (s := Ioi 0)).congr_fun h0.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ by simp),
      integral_zero, norm_zero, Real.zero_rpow hdelta0.ne', zero_mul]
  · let R : ℝ := ‖w‖
    have hR : 0 < R := norm_pos_iff.mpr hw0
    let c : ℝ := 1 / R
    have hc : 0 < c := one_div_pos.mpr hR
    have h_small_dom : IntegrableOn (fun u : ℝ ↦ R * u ^ (-delta.re)) (Ioc 0 c) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -delta.re)).1.congr_fun
        (fun _ _ ↦ rfl) measurableSet_Ioc).const_mul R
    have h_large_dom : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (-delta.re - 1)) (Ioi c) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hc).const_mul 2
    have h_small_le : ∀ u ∈ Ioc (0 : ℝ) c,
        ‖(1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) ^ (1 + delta)‖ ≤ R * u ^ (-delta.re) := by
      intro u hu
      have hu0 : 0 < u := hu.1
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0, norm_sub_rev]
      have hre : (-w * (u : ℂ)).re ≤ 0 := by
        simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) hu0.le
      have hnum : ‖Complex.exp (-w * (u : ℂ)) - 1‖ ≤ R * u :=
        (norm_exp_sub_one_le_of_re_nonpos hre).trans_eq
          (by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu0.le])
      have hpow : u ^ (1 + delta).re = u * u ^ delta.re := by
        have hre1 : (1 + delta).re = 1 + delta.re := by simp
        rw [hre1, Real.rpow_add hu0, Real.rpow_one]
      rw [hpow, ← div_div, div_le_iff₀ (Real.rpow_pos_of_pos hu0 _)]
      calc
        ‖Complex.exp (-w * (u : ℂ)) - 1‖ / u ≤ (R * u) / u :=
          div_le_div_of_nonneg_right hnum hu0.le
        _ = R * (u ^ (-delta.re) * u ^ delta.re) := by
          rw [mul_div_cancel_right₀ R hu0.ne', ← Real.rpow_add hu0, neg_add_cancel,
            Real.rpow_zero, mul_one]
        _ = R * u ^ (-delta.re) * u ^ delta.re := by ring
    have h_large_le : ∀ u ∈ Ioi c,
        ‖(1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) ^ (1 + delta)‖ ≤ 2 * u ^ (-delta.re - 1) := by
      intro u hu
      have hu0 : 0 < u := hc.trans hu
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre : (-w * (u : ℂ)).re ≤ 0 := by
        simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) hu0.le
      have hnum : ‖1 - Complex.exp (-w * (u : ℂ))‖ ≤ 2 := by
        calc
          ‖1 - Complex.exp (-w * (u : ℂ))‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-w * (u : ℂ))‖ :=
            norm_sub_le _ _
          _ ≤ 1 + 1 := by
            rw [norm_one, Complex.norm_exp]
            exact add_le_add_right (Real.exp_le_one_iff.mpr hre) 1
          _ = 2 := by norm_num
      have hre1 : (1 + delta).re = 1 + delta.re := by simp
      rw [hre1, div_eq_mul_inv, ← Real.rpow_neg hu0.le]
      have hneg : -(1 + delta.re) = -delta.re - 1 := by ring
      rw [hneg]
      exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hu0.le _)
    have h_small_int : IntegrableOn
        (fun u : ℝ ↦ (1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) ^ (1 + delta)) (Ioc 0 c) :=
      h_small_dom.mono' (hmeas.mono_set Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc h_small_le)
    have h_large_int : IntegrableOn
        (fun u : ℝ ↦ (1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) ^ (1 + delta)) (Ioi c) :=
      h_large_dom.mono' (hmeas.mono_set (Ioi_subset_Ioi hc.le))
        (ae_restrict_of_forall_mem measurableSet_Ioi h_large_le)
    have hunion : Ioc 0 c ∪ Ioi c = Ioi 0 := Ioc_union_Ioi_eq_Ioi hc.le
    refine ⟨by rw [← hunion]; exact h_small_int.union h_large_int, ?_⟩
    rw [← hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      h_small_int.norm h_large_int.norm]
    have h_int1 : (∫ u : ℝ in Ioc 0 c,
        ‖(1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) ^ (1 + delta)‖) ≤
        R ^ delta.re * (1 / (1 - delta.re)) := by
      calc
        (∫ u : ℝ in Ioc 0 c, ‖(1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) ^ (1 + delta)‖)
            ≤ ∫ u : ℝ in Ioc 0 c, R * u ^ (-delta.re) :=
          setIntegral_mono_on h_small_int.norm h_small_dom measurableSet_Ioc h_small_le
        _ = R * (c ^ (-delta.re + 1) / (-delta.re + 1)) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hc.le,
            integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
        _ = R ^ delta.re * (1 / (1 - delta.re)) := by
          dsimp [c]; rw [one_div, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le]
          have h1 : R * R ^ (-(-delta.re + 1)) = R ^ delta.re := by
            nth_rw 1 [← Real.rpow_one R]; rw [← Real.rpow_add hR]; congr 1; ring
          calc
            R * (R ^ (-(-delta.re + 1)) / (-delta.re + 1))
                = (R * R ^ (-(-delta.re + 1))) / (-delta.re + 1) := (mul_div_assoc _ _ _).symm
            _ = R ^ delta.re * (1 / (1 - delta.re)) := by
                rw [h1, div_eq_mul_one_div]; congr 2; ring
    have h_int2 : (∫ u : ℝ in Ioi c,
        ‖(1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) ^ (1 + delta)‖) ≤
        R ^ delta.re * (2 / delta.re) := by
      calc
        (∫ u : ℝ in Ioi c, ‖(1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) ^ (1 + delta)‖)
            ≤ ∫ u : ℝ in Ioi c, 2 * u ^ (-delta.re - 1) :=
          setIntegral_mono_on h_large_int.norm h_large_dom measurableSet_Ioi h_large_le
        _ = 2 * (-c ^ (-delta.re - 1 + 1) / (-delta.re - 1 + 1)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hc]
        _ = R ^ delta.re * (2 / delta.re) := by
          have he1 : -delta.re - 1 + 1 = -delta.re := by ring
          rw [he1]; dsimp [c]
          rw [one_div, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, neg_neg, neg_div_neg_eq]
          ring
    linarith

private lemma integral_one_sub_exp_neg_mul_div_cpow_of_re_pos
    {delta w : ℂ} (hdelta0 : 0 < delta.re) (hdelta1 : delta.re < 1) (hw : 0 < w.re) :
    (∫ u : ℝ in Ioi (0 : ℝ), (1 - Complex.exp (-w * (u : ℂ))) / (u : ℂ) ^ (1 + delta)) =
      Complex.Gamma (1 - delta) / delta * w ^ delta := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℂ → ℝ → ℂ := fun z u ↦ (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ) ^ (1 + delta)
  let F : ℂ → ℂ := fun z ↦ ∫ u : ℝ, K z u ∂μ
  let G : ℂ → ℂ := fun z ↦ Complex.Gamma (1 - delta) / delta * z ^ delta
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdelta_ne : delta ≠ 0 := fun h ↦ by simp [h] at hdelta0
  have hF_deriv : ∀ z ∈ U, HasDerivAt F (Complex.Gamma (1 - delta) * z ^ (delta - 1)) z := by
    intro z₀ (hz₀_pos : 0 < z₀.re)
    let S : Set ℂ := {z : ℂ | z₀.re / 2 < z.re}
    have hS_nhds : S ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz₀_pos)
    let bound : ℝ → ℝ := fun u ↦ u ^ ((1 - delta.re) - 1) * Real.exp (-(z₀.re / 2 * u))
    let F' : ℂ → ℝ → ℂ := fun z u ↦ (u : ℂ) ^ ((1 - delta) - 1) * Complex.exp (-z * (u : ℂ))
    have hmeas_K : ∀ z : ℂ, AEStronglyMeasurable (K z) μ := fun z ↦
      ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦
        (ContinuousAt.div (by fun_prop) (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne'))
          (Complex.cpow_ne_zero_iff.mpr
            (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne')))).continuousWithinAt)
        measurableSet_Ioi
    have hmeas_F' : AEStronglyMeasurable (F' z₀) μ :=
      ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦
        ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne')).mul
          (by fun_prop)).continuousWithinAt) measurableSet_Ioi
    have hderiv_le : ∀ᵐ u ∂μ, ∀ z ∈ S, ‖F' z u‖ ≤ bound u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z
        (hz : z₀.re / 2 < z.re)
      dsimp only [F', bound]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
      have hre1 : ((1 - delta) - 1).re = (1 - delta.re) - 1 := by simp
      have hre2 : (-z * (u : ℂ)).re = -(z.re * u) := by simp
      rw [hre1, hre2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_pos_of_pos hu _).le
    have hderiv : ∀ᵐ u ∂μ, ∀ z ∈ S, HasDerivAt (fun y : ℂ ↦ K y u) (F' z u) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z _
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      have hlin : HasDerivAt (fun y : ℂ ↦ -y * (u : ℂ)) (-(u : ℂ)) z :=
        (((hasDerivAt_id z).neg).mul_const (u : ℂ)).congr_deriv (by ring)
      have hnum : HasDerivAt (fun y : ℂ ↦ 1 - Complex.exp (-y * (u : ℂ)))
          ((u : ℂ) * Complex.exp (-z * (u : ℂ))) z := by
        simpa [neg_mul, mul_comm] using hlin.cexp.const_sub 1
      refine (hnum.div_const ((u : ℂ) ^ (1 + delta))).congr_deriv ?_
      dsimp only [F']
      have hpow : (u : ℂ) / (u : ℂ) ^ (1 + delta) = (u : ℂ) ^ ((1 - delta) - 1) := by
        rw [div_eq_mul_inv, ← Complex.cpow_neg]
        nth_rw 1 [← Complex.cpow_one (u : ℂ)]
        rw [← Complex.cpow_add _ _ hu_ne]; congr 1; ring
      calc
        (u : ℂ) * Complex.exp (-z * (u : ℂ)) / (u : ℂ) ^ (1 + delta)
            = ((u : ℂ) / (u : ℂ) ^ (1 + delta)) * Complex.exp (-z * (u : ℂ)) := by ring
        _ = (u : ℂ) ^ ((1 - delta) - 1) * Complex.exp (-z * (u : ℂ)) := by rw [hpow]
    have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := F') hS_nhds
      (Eventually.of_forall hmeas_K)
      (integrableOn_and_integral_norm_one_sub_exp_neg_mul_div_cpow hdelta0 hdelta1 hz₀_pos.le).1
      hmeas_F' hderiv_le
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) (half_pos hz₀_pos)) hderiv).2
    have hlap := LaplaceTransform.integral_cpow_mul_exp_neg_mul_Ioi_complex
      (s := 1 - delta) (w := z₀) (by simp; linarith) hz₀_pos
    have hneg : -(1 - delta) = delta - 1 := by ring
    rw [hlap, hneg, mul_comm] at h1; exact h1
  have hG_deriv : ∀ z ∈ U, HasDerivAt G (Complex.Gamma (1 - delta) * z ^ (delta - 1)) z := by
    intro z hz
    refine (((hasDerivAt_id z).cpow_const (Or.inl hz)).const_mul
      (Complex.Gamma (1 - delta) / delta)).congr_deriv ?_
    calc
      Complex.Gamma (1 - delta) / delta * (delta * z ^ (delta - 1) * 1)
          = (Complex.Gamma (1 - delta) * delta / delta) * z ^ (delta - 1) := by ring
      _ = Complex.Gamma (1 - delta) * z ^ (delta - 1) := by rw [mul_div_cancel_right₀ _ hdelta_ne]
  have hdiff_on : DifferentiableOn ℝ (F - G) U := fun z hz ↦
    (((hF_deriv z hz).sub (hG_deriv z hz)).differentiableAt.restrictScalars
      ℝ).differentiableWithinAt
  have hdiff_zero : ∀ z ∈ U, fderivWithin ℝ (F - G) U z = 0 := by
    intro z hz
    have hFG : HasDerivAt (F - G) 0 z := by simpa using (hF_deriv z hz).sub (hG_deriv z hz)
    have hFG_r : HasFDerivAt (F - G) (0 : ℂ →L[ℝ] ℂ) z :=
      (hFG.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext; simp)
    rw [hFG_r.hasFDerivWithinAt.fderivWithin (hU_open.uniqueDiffOn z hz)]
  have h_rpow_lim : Tendsto (fun r : ℝ ↦ r ^ delta.re) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ r ^ delta.re) (𝓝 0) (𝓝 ((0 : ℝ) ^ delta.re)) :=
      (Real.continuousAt_rpow_const (0 : ℝ) delta.re (Or.inr hdelta0.le)).tendsto
    rw [Real.zero_rpow hdelta0.ne'] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hF_lim : Tendsto (fun r : ℝ ↦ F (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h_rpow_lim.mul_const (1 / (1 - delta.re) + 2 / delta.re))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hb := (integrableOn_and_integral_norm_one_sub_exp_neg_mul_div_cpow
      (w := (r : ℂ)) hdelta0 hdelta1 (by simp only [Complex.ofReal_re]; exact hr.le)).2
    have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [hnorm_r, one_div] at hb
    change (∫ u : ℝ, ‖K (r : ℂ) u‖ ∂μ) ≤ _ at hb
    exact (norm_integral_le_integral_norm _).trans hb
  have hG_lim : Tendsto (fun r : ℝ ↦ G (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    dsimp [G]; rw [tendsto_zero_iff_norm_tendsto_zero]
    refine Tendsto.congr' ?_
      (by simpa using h_rpow_lim.mul_const ‖Complex.Gamma (1 - delta) / delta‖)
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hr]; ring
  have hFG_lim : Tendsto (fun r : ℝ ↦ (F - G) (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hF_lim.sub hG_lim
  have hev : (fun r : ℝ ↦ (F - G) (r : ℂ)) =ᶠ[𝓝[>] 0] fun _ ↦ (F - G) w := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (convex_halfSpace_re_gt 0).is_const_of_fderivWithin_eq_zero hdiff_on hdiff_zero hr hw
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds (hFG_lim.congr' hev))

private lemma tendsto_cpow_of_mem_closedUpperHalfPlane
    {ι : Type*} {l : Filter ι} {w : ι → ℂ} {z : ℂ} {c : ι → ℂ} {c₀ : ℂ}
    (hw : Tendsto w l (𝓝 z)) (hw_im : ∀ᶠ i in l, w i ∈ closedUpperHalfPlane)
    (hc : Tendsto c l (𝓝 c₀)) (hc₀ : 0 < c₀.re) :
    Tendsto (fun i ↦ w i ^ c i) l (𝓝 (z ^ c₀)) := by
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ by simp [h] at hc₀
  by_cases hz0 : z = 0
  · subst hz0; rw [Complex.zero_cpow hc₀_ne, tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun i ↦ ‖w i‖ ^ (c i).re) l (𝓝 0) := by
      simpa [Real.zero_rpow hc₀.ne'] using Filter.Tendsto.rpow
        ((continuous_norm.tendsto 0).comp hw) ((Complex.continuous_re.tendsto c₀).comp hc)
        (Or.inr hc₀)
    have h2 : Tendsto (fun i ↦ Real.exp (π * |(c i).im|)) l (𝓝 (Real.exp (π * |c₀.im|))) :=
      (Real.continuous_exp.tendsto _).comp
        (((continuous_abs.tendsto _).comp ((Complex.continuous_im.tendsto c₀).comp hc)).const_mul π)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using h1.mul h2)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [((Complex.continuous_re.tendsto c₀).comp hc).eventually (lt_mem_nhds hc₀)]
      with i hci
    by_cases hwi : w i = 0
    · rw [hwi, Complex.zero_cpow (fun h ↦ by simp [h] at hci), norm_zero]
      exact mul_nonneg (Real.rpow_nonneg le_rfl (c i).re) (Real.exp_pos _).le
    · exact norm_cpow_le_norm_rpow_mul_exp hwi
  · by_cases harg : z.arg = π
    · obtain ⟨hz_re, hz_im0⟩ := Complex.arg_eq_pi_iff.mp harg
      have hne_ev : ∀ᶠ i in l, w i ≠ 0 := hw.eventually_ne hz0
      have hw_arg_lim : Tendsto (fun i ↦ (w i).arg) l (𝓝 π) := by
        have h_cos : Tendsto (fun i ↦ (w i).re / ‖w i‖) l (𝓝 (-1)) := by
          have h1 := ((Complex.continuous_re.tendsto z).comp hw).div
            ((continuous_norm.tendsto z).comp hw) (norm_ne_zero_iff.mpr hz0)
          have hnorm_z : ‖z‖ = -z.re := by
            rw [Complex.norm_def, Complex.normSq_apply, hz_im0]
            simp [Real.sqrt_mul_self_eq_abs, abs_of_neg hz_re]
          rwa [hnorm_z, div_neg, div_self hz_re.ne] at h1
        have harccos := (Real.continuous_arccos.tendsto (-1)).comp h_cos
        rw [Real.arccos_neg_one] at harccos
        refine harccos.congr' ?_
        filter_upwards [hne_ev, hw_im] with i hwi hwi_im
        dsimp only [Function.comp_def]
        rw [← Complex.cos_arg hwi, Real.arccos_cos
          (arg_nonneg_of_mem_closedUpperHalfPlane hwi_im) (Complex.arg_le_pi _)]
      have h_log_lim : Tendsto (fun i ↦ Complex.log (w i)) l (𝓝 (Complex.log z)) := by
        have h_re_lim : Tendsto (fun i ↦ (Real.log ‖w i‖ : ℂ)) l (𝓝 (Real.log ‖z‖ : ℂ)) :=
          (Complex.continuous_ofReal.tendsto _).comp
            ((Real.continuousAt_log (norm_ne_zero_iff.mpr hz0)).tendsto.comp
              ((continuous_norm.tendsto z).comp hw))
        have h_im_lim : Tendsto (fun i ↦ ((w i).arg : ℂ) * I) l (𝓝 ((z.arg : ℂ) * I)) := by
          rw [harg]; exact ((Complex.continuous_ofReal.tendsto π).comp hw_arg_lim).mul_const I
        exact (h_re_lim.add h_im_lim).congr fun _ ↦ rfl
      rw [Complex.cpow_def_of_ne_zero hz0]
      refine ((Complex.continuous_exp.tendsto _).comp (h_log_lim.mul hc)).congr' ?_
      filter_upwards [hne_ev] with i hwi
      dsimp only [Function.comp_def]
      rw [Complex.cpow_def_of_ne_zero hwi]
    · have hslit : z ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases him : z.im = 0
        · left
          by_contra hre
          push Not at hre
          rcases eq_or_lt_of_le hre with h0 | hlt
          · exact hz0 (Complex.ext h0 him)
          · exact harg (Complex.arg_eq_pi_iff.mpr ⟨hlt, him⟩)
        · exact Or.inr him
      exact (ContinuousAt.cpow continuousAt_fst continuousAt_snd hslit).tendsto.comp
        (hw.prodMk_nhds hc)

/-- Equation `(3.3)` (`main.tex:438-441`) on `\overline{\mathbb{H}}`: for
`0 < \mathrm{Re}(\delta) < 1` and `z \in \overline{\mathbb{H}}`,
`\int_0^\infty \frac{1 - \exp(i u z)}{u^{1 + \delta}}\,du = \frac{\Gamma(1-\delta)}{\delta}
z^\delta i^{-\delta}`. -/
theorem integral_one_sub_exp_I_mul_div_cpow {delta z : ℂ}
    (hdelta0 : 0 < delta.re) (hdelta1 : delta.re < 1)
    (hz : z ∈ closedUpperHalfPlane) :
    (∫ u : ℝ in Ioi (0 : ℝ), (1 - Complex.exp (I * (u : ℂ) * z)) / (u : ℂ) ^ (1 + delta)) =
      Complex.Gamma (1 - delta) / delta * z ^ delta * (I : ℂ) ^ (-delta) := by
  have hz_im : 0 ≤ z.im := mem_closedUpperHalfPlane_iff.mp hz
  have h_approx : ∀ n : ℕ,
      (∫ u : ℝ in Ioi (0 : ℝ),
        (1 - Complex.exp (I * (u : ℂ) * (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I))) /
          (u : ℂ) ^ (1 + delta)) =
        Complex.Gamma (1 - delta) / delta *
          (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) ^ delta * (I : ℂ) ^ (-delta) := by
    intro n
    let zn : ℂ := z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I
    have hzn : zn ∈ upperHalfPlane := by
      rw [mem_upperHalfPlane_iff]
      simp only [zn, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hzn_re : 0 < (-I * zn).re := by
      have : (-I * zn).re = zn.im := by simp [Complex.mul_re]
      rw [this]; exact mem_upperHalfPlane_iff.mp hzn
    have h1 := integral_one_sub_exp_neg_mul_div_cpow_of_re_pos hdelta0 hdelta1 hzn_re
    have hcongr : EqOn
        (fun u : ℝ ↦ (1 - Complex.exp (I * (u : ℂ) * zn)) / (u : ℂ) ^ (1 + delta))
        (fun u : ℝ ↦ (1 - Complex.exp (-((-I) * zn) * (u : ℂ))) / (u : ℂ) ^ (1 + delta))
        (Ioi 0) := fun u _ ↦ by dsimp only; congr 2; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, h1,
      cpow_I_mul_of_mem_upperHalfPlane hzn delta]
    have h_I_cancel : (I : ℂ) ^ delta * (I : ℂ) ^ (-delta) = 1 := by
      rw [← Complex.cpow_add _ _ I_ne_zero, add_neg_cancel, Complex.cpow_zero]
    calc
      Complex.Gamma (1 - delta) / delta * ((-I) * zn) ^ delta
          = Complex.Gamma (1 - delta) / delta * ((-I) * zn) ^ delta *
              ((I : ℂ) ^ delta * (I : ℂ) ^ (-delta)) := by rw [h_I_cancel, mul_one]
      _ = Complex.Gamma (1 - delta) / delta * ((I : ℂ) ^ delta * ((-I) * zn) ^ delta) *
            (I : ℂ) ^ (-delta) := by ring
  have h_z_lim : Tendsto (fun n : ℕ ↦ z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 z) := by
    have h_eps : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
    simpa using tendsto_const_nhds.add h_eps
  have h_zn_mem : ∀ᶠ n : ℕ in atTop,
      (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I) ∈ closedUpperHalfPlane :=
    Eventually.of_forall fun n ↦ by
      rw [mem_closedUpperHalfPlane_iff]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
      linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
  let bound : ℝ → ℝ := fun u ↦
    if u ≤ 1 then 2 * (‖z‖ + 1) * u ^ (-delta.re) else 2 * u ^ (-delta.re - 1)
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ 2 * (‖z‖ + 1) * u ^ (-delta.re)) (Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -delta.re)).1.congr_fun
        (fun _ _ ↦ rfl) measurableSet_Ioc).const_mul _
    have h2 : IntegrableOn (fun u : ℝ ↦ 2 * u ^ (-delta.re - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 2
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact (h1.congr_fun (fun u hu ↦ by simp [bound, hu.2]) measurableSet_Ioc).union
      (h2.congr_fun (fun u (hu : 1 < u) ↦ by simp [bound, not_le.mpr hu]) measurableSet_Ioi)
  have h_lhs_lim : Tendsto
      (fun n : ℕ ↦ ∫ u : ℝ in Ioi (0 : ℝ),
        (1 - Complex.exp (I * (u : ℂ) * (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I))) /
          (u : ℂ) ^ (1 + delta))
      atTop
      (𝓝 (∫ u : ℝ in Ioi (0 : ℝ),
        (1 - Complex.exp (I * (u : ℂ) * z)) / (u : ℂ) ^ (1 + delta))) := by
    refine tendsto_integral_of_dominated_convergence bound
      (fun n ↦ ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦
        (ContinuousAt.div (by fun_prop) (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne'))
          (Complex.cpow_ne_zero_iff.mpr
            (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne')))).continuousWithinAt)
        measurableSet_Ioi) hbound_int (fun n ↦ ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu]
      have hre1 : (1 + delta).re = 1 + delta.re := by simp
      rw [hre1]
      let zn : ℂ := z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I
      have hzn_im : 0 ≤ zn.im := by
        simp only [zn, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
        linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
      have hre_exp : (I * (u : ℂ) * zn).re ≤ 0 := by
        have : (I * (u : ℂ) * zn).re = -u * zn.im := by simp [Complex.mul_re]
        rw [this]; nlinarith
      by_cases hu1 : u ≤ 1
      · simp only [bound, hu1, ↓reduceIte]
        have hzn_norm : ‖zn‖ ≤ ‖z‖ + 1 := by
          calc
            ‖zn‖ ≤ ‖z‖ + ‖((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I‖ := norm_add_le _ _
            _ = ‖z‖ + 1 / ((n : ℝ) + 1) := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_of_nonneg (by positivity)]
            _ ≤ ‖z‖ + 1 := by
              gcongr
              exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        have hnum : ‖1 - Complex.exp (I * (u : ℂ) * zn)‖ ≤ 2 * (‖z‖ + 1) * u := by
          rw [norm_sub_rev]
          calc
            ‖Complex.exp (I * (u : ℂ) * zn) - 1‖ ≤ ‖I * (u : ℂ) * zn‖ :=
              norm_exp_sub_one_le_of_re_nonpos hre_exp
            _ = u * ‖zn‖ := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_of_nonneg hu.le]
            _ ≤ u * (‖z‖ + 1) := mul_le_mul_of_nonneg_left hzn_norm hu.le
            _ ≤ 2 * (‖z‖ + 1) * u := by
              linarith [mul_nonneg hu.le (by positivity : 0 ≤ ‖z‖ + 1)]
        have hpow : u ^ (1 + delta.re) = u * u ^ delta.re := by
          rw [Real.rpow_add hu, Real.rpow_one]
        rw [hpow, ← div_div, div_le_iff₀ (Real.rpow_pos_of_pos hu _)]
        calc
          ‖1 - Complex.exp (I * (u : ℂ) * zn)‖ / u ≤ (2 * (‖z‖ + 1) * u) / u :=
            div_le_div_of_nonneg_right hnum hu.le
          _ = 2 * (‖z‖ + 1) * (u ^ (-delta.re) * u ^ delta.re) := by
            rw [mul_div_cancel_right₀ _ hu.ne', ← Real.rpow_add hu, neg_add_cancel,
              Real.rpow_zero, mul_one]
          _ = 2 * (‖z‖ + 1) * u ^ (-delta.re) * u ^ delta.re := by ring
      · simp only [bound, hu1, ↓reduceIte]
        have hnum : ‖1 - Complex.exp (I * (u : ℂ) * zn)‖ ≤ 2 := by
          calc
            ‖1 - Complex.exp (I * (u : ℂ) * zn)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (I * (u : ℂ) * zn)‖ :=
              norm_sub_le _ _
            _ ≤ 1 + 1 := by
              rw [norm_one, Complex.norm_exp, add_comm (1 : ℝ)]
              exact add_le_add_left (Real.exp_le_one_iff.mpr hre_exp) 1
            _ = 2 := by norm_num
        rw [div_eq_mul_inv, ← Real.rpow_neg hu.le]
        have hneg : -(1 + delta.re) = -delta.re - 1 := by ring
        rw [hneg]
        exact mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hu.le _)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_
      exact (((Complex.continuous_exp.tendsto _).comp
        (by simpa using h_z_lim.const_mul (I * (u : ℂ)))).const_sub 1).div_const _
  exact tendsto_nhds_unique (h_lhs_lim.congr fun n ↦ h_approx n)
    (((tendsto_cpow_of_mem_closedUpperHalfPlane h_z_lim h_zn_mem tendsto_const_nhds
      hdelta0).const_mul _).mul_const _)

/-- Companion to `(3.3)` on `\overline{-\mathbb{H}} \setminus (-\infty, 0)`: for
`0 < \mathrm{Re}(\delta) < 1` and `z \in \overline{-\mathbb{H}}` with `\arg z \ne \pi`,
`\int_0^\infty \frac{1 - \exp(-i u z)}{u^{1 + \delta}}\,du = \frac{\Gamma(1-\delta)}{\delta}
z^\delta (-i)^{-\delta}`. -/
theorem integral_one_sub_exp_neg_I_mul_div_cpow {delta z : ℂ}
    (hdelta0 : 0 < delta.re) (hdelta1 : delta.re < 1)
    (hz : z ∈ closedLowerHalfPlane) (hz_arg : z.arg ≠ π) :
    (∫ u : ℝ in Ioi (0 : ℝ), (1 - Complex.exp (-I * (u : ℂ) * z)) / (u : ℂ) ^ (1 + delta)) =
      Complex.Gamma (1 - delta) / delta * z ^ delta * (-I : ℂ) ^ (-delta) := by
  have hz_im_le : z.im ≤ 0 := mem_closedLowerHalfPlane_iff.mp hz
  have hneg_mem : -z ∈ closedUpperHalfPlane := by
    rw [mem_closedUpperHalfPlane_iff]; simp [hz_im_le]
  have h1 := integral_one_sub_exp_I_mul_div_cpow hdelta0 hdelta1 hneg_mem
  have hcongr : EqOn
      (fun u : ℝ ↦ (1 - Complex.exp (-I * (u : ℂ) * z)) / (u : ℂ) ^ (1 + delta))
      (fun u : ℝ ↦ (1 - Complex.exp (I * (u : ℂ) * (-z))) / (u : ℂ) ^ (1 + delta))
      (Ioi 0) := fun u _ ↦ by dsimp only; congr 2; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, h1]
  have hdelta_ne : delta ≠ 0 := fun h ↦ by simp [h] at hdelta0
  by_cases hz0 : z = 0
  · subst hz0; simp [Complex.zero_cpow hdelta_ne]
  · have harg_neg : (-z).arg = z.arg + π := by
      rcases lt_or_eq_of_le hz_im_le with hz_im | hz_im
      · exact Complex.arg_neg_eq_arg_add_pi_of_im_neg hz_im
      · have hz_re : 0 < z.re := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with h0 | hlt
          · exact hz0 (Complex.ext h0 hz_im)
          · exact hz_arg (Complex.arg_eq_pi_iff.mpr ⟨hlt, hz_im⟩)
        have harg0 : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hz_re.le, hz_im⟩
        have hneg_arg : (-z).arg = π :=
          Complex.arg_eq_pi_iff.mpr ⟨by simp [hz_re], by simp [hz_im]⟩
        linarith
    have hpow_neg : (-z) ^ delta = z ^ delta * Complex.exp (I * π * delta) := by
      rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hz0),
        Complex.cpow_def_of_ne_zero hz0, ← Complex.exp_add]
      congr 1; apply Complex.ext
      · simp [Complex.mul_re, Complex.log_re, Complex.log_im, harg_neg]; ring
      · simp [Complex.mul_im, Complex.log_re, Complex.log_im, harg_neg]; ring
    have h_I_neg : (-I : ℂ) ^ (-delta) = Complex.exp (I * π * delta) * (I : ℂ) ^ (-delta) := by
      have h2 := cpow_neg_of_mem_lowerHalfPlane
        (by rw [mem_lowerHalfPlane_iff]; simp : (-I : ℂ) ∈ lowerHalfPlane) (-delta)
      rw [neg_neg] at h2
      have hneg_pi : I * π * (-delta) = -(I * π * delta) := by ring
      have hexp1 : Complex.exp (I * π * delta) * Complex.exp (-(I * π * delta)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [hneg_pi] at h2
      rw [← mul_one ((-I : ℂ) ^ (-delta)), ← hexp1, ← mul_assoc,
        mul_comm ((-I : ℂ) ^ (-delta)) (Complex.exp (I * π * delta)), mul_assoc, ← h2]
    rw [hpow_neg, h_I_neg]; ring

/-! ### Definition 3.1: Marchaud left fractional derivative of positive order -/

/-- Marchaud's left fractional derivative at `0` of complex order `\lambda \in V`
(`main.tex:390-396`): with `k = \lfloor \mathrm{Re}(\lambda) \rfloor` and `\delta = \lambda - k`,
`\frac{\delta}{\Gamma(1-\delta)} \int_0^\infty \frac{f^{(k)}(0) - f^{(k)}(-u)}{u^{1+\delta}}\,du`,
where `f^{(k)}` is the `k`-th derivative along `(-\infty, 0]`. -/
noncomputable def marchaudDerivPos (lam : ℂ) (f : ℝ → ℂ) : ℂ :=
  let k : ℕ := Nat.floor lam.re
  let delta : ℂ := lam - (k : ℂ)
  (delta / Complex.Gamma (1 - delta)) *
    ∫ u : ℝ in Ioi (0 : ℝ),
      (iteratedDerivWithin k f (Iic 0) 0 - iteratedDerivWithin k f (Iic 0) (-u)) /
        (u : ℂ) ^ (1 + delta)

/-- Unified left fractional derivative at `0` of positive-real-part order `\lambda \in V`: equals
the ordinary `m`-th derivative along `(-\infty, 0]` (`iteratedDerivWithin m f (Iic 0) 0`, which
coincides with `iteratedDeriv m f 0` whenever `f` is `C^m` at `0`) when `\lambda = m` (`m : ℕ`),
and `marchaudDerivPos lam f` otherwise (`main.tex:390-396, 472`). -/
noncomputable def leftFracDerivPos (lam : ℂ) (f : ℝ → ℂ) : ℂ := by
  classical
  exact if h : ∃ m : ℕ, lam = (m : ℂ) then
    iteratedDerivWithin (Classical.choose h) f (Iic 0) 0
  else
    marchaudDerivPos lam f

theorem marchaudDerivPos_eq {lam delta : ℂ} {k : ℕ} (hlam : lam = (k : ℂ) + delta)
    (hdelta0 : 0 < delta.re) (hdelta1 : delta.re < 1) (f : ℝ → ℂ) :
    marchaudDerivPos lam f =
      (delta / Complex.Gamma (1 - delta)) *
        ∫ u : ℝ in Ioi (0 : ℝ),
          (iteratedDerivWithin k f (Iic 0) 0 - iteratedDerivWithin k f (Iic 0) (-u)) /
            (u : ℂ) ^ (1 + delta) := by
  have hre : lam.re = (k : ℝ) + delta.re := by simp [hlam]
  have hk : Nat.floor lam.re = k := by
    rw [Nat.floor_eq_iff (by rw [hre]; positivity)]
    exact ⟨by linarith, by linarith⟩
  have hdelta : lam - (k : ℂ) = delta := by rw [hlam]; ring
  simp only [marchaudDerivPos, hk, hdelta]

theorem marchaudDerivPos_congr {lam : ℂ} {f g : ℝ → ℂ} (hfg : EqOn f g (Iic 0)) :
    marchaudDerivPos lam f = marchaudDerivPos lam g := by
  dsimp only [marchaudDerivPos]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hc := iteratedDerivWithin_congr (n := Nat.floor lam.re) hfg
  rw [hc (show (0 : ℝ) ∈ Iic 0 by simp), hc (show -u ∈ Iic 0 by simp; linarith)]

@[simp]
theorem leftFracDerivPos_natCast (m : ℕ) (f : ℝ → ℂ) :
    leftFracDerivPos (m : ℂ) f = iteratedDerivWithin m f (Iic 0) 0 := by
  classical
  have hex : ∃ k : ℕ, (m : ℂ) = (k : ℂ) := ⟨m, rfl⟩
  simp only [leftFracDerivPos, hex, ↓reduceDIte]
  rw [Nat.cast_injective (Classical.choose_spec hex).symm]

theorem leftFracDerivPos_natCast_of_contDiffAt {m : ℕ} {f : ℝ → ℂ} (hf : ContDiffAt ℝ m f 0) :
    leftFracDerivPos (m : ℂ) f = iteratedDeriv m f 0 := by
  rw [leftFracDerivPos_natCast,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) hf (by simp)]

theorem leftFracDerivPos_of_not_natCast {lam : ℂ} (h : ∀ m : ℕ, lam ≠ (m : ℂ)) (f : ℝ → ℂ) :
    leftFracDerivPos lam f = marchaudDerivPos lam f := by
  classical
  have hex : ¬ ∃ m : ℕ, lam = (m : ℂ) := by rintro ⟨m, hm⟩; exact h m hm
  simp only [leftFracDerivPos, hex, ↓reduceDIte]

theorem leftFracDerivPos_of_re_not_nat {lam : ℂ} (h : ∀ m : ℕ, lam.re ≠ (m : ℝ)) (f : ℝ → ℂ) :
    leftFracDerivPos lam f = marchaudDerivPos lam f :=
  leftFracDerivPos_of_not_natCast (fun m hm ↦ h m (by simp [hm])) f

theorem leftFracDerivPos_congr {lam : ℂ} {f g : ℝ → ℂ} (hfg : EqOn f g (Iic 0)) :
    leftFracDerivPos lam f = leftFracDerivPos lam g := by
  by_cases h : ∃ m : ℕ, lam = (m : ℂ)
  · obtain ⟨m, rfl⟩ := h
    rw [leftFracDerivPos_natCast, leftFracDerivPos_natCast]
    exact iteratedDerivWithin_congr hfg (by simp)
  · have h' : ∀ m : ℕ, lam ≠ (m : ℂ) := fun m hm ↦ h ⟨m, hm⟩
    rw [leftFracDerivPos_of_not_natCast h', leftFracDerivPos_of_not_natCast h']
    exact marchaudDerivPos_congr hfg

/-! ### Lemma 3.2: Marchaud fractional derivatives of characteristic functions -/

private lemma integrable_norm_pow_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℂ} (hZ_meas : Measurable Z) {r : ℝ}
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ r) P) {j : ℕ} (hj : (j : ℝ) ≤ r) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ j) P := by
  refine ((integrable_const (1 : ℝ)).add hZ_int).mono'
    (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  simp only [Pi.add_apply]
  rcases le_or_gt ‖Z ω‖ 1 with h1 | h1
  · linarith [pow_le_one₀ (norm_nonneg _) h1 (n := j), Real.rpow_nonneg (norm_nonneg (Z ω)) r]
  · calc
      ‖Z ω‖ ^ j = ‖Z ω‖ ^ (j : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ‖Z ω‖ ^ r := Real.rpow_le_rpow_of_exponent_le h1.le hj
      _ ≤ 1 + ‖Z ω‖ ^ r := le_add_of_nonneg_left zero_le_one

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = f a + fun ω ↦ ∑ i ∈ t, f i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma iteratedDerivWithin_expect_exp_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℂ} {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hcZ : ∀ ω, 0 ≤ (c * Z ω).re) {k : ℕ} (hZk : Integrable (fun ω ↦ ‖Z ω‖ ^ k) P) :
    ∀ j ≤ k, ∀ t ∈ Iic (0 : ℝ),
      iteratedDerivWithin j (fun s : ℝ ↦ ∫ ω, Complex.exp (c * (s : ℂ) * Z ω) ∂P) (Iic 0) t =
        ∫ ω, (c * Z ω) ^ j * Complex.exp (c * (t : ℂ) * Z ω) ∂P := by
  have hint_j : ∀ j ≤ k, Integrable (fun ω ↦ ‖Z ω‖ ^ j) P := fun j hj ↦
    integrable_norm_pow_of_le hZ_meas (by simpa [Real.rpow_natCast] using hZk)
      (Nat.cast_le.mpr hj)
  intro j
  induction j with
  | zero => intro _ t _; simp
  | succ j ih =>
      intro hjk t ht
      have h_eq : EqOn
          (iteratedDerivWithin j (fun s : ℝ ↦ ∫ ω, Complex.exp (c * (s : ℂ) * Z ω) ∂P) (Iic 0))
          (fun s : ℝ ↦ ∫ ω, (c * Z ω) ^ j * Complex.exp (c * (s : ℂ) * Z ω) ∂P) (Iic 0) :=
        fun s hs ↦ ih (Nat.le_of_succ_le hjk) s hs
      rw [iteratedDerivWithin_succ, derivWithin_congr h_eq (h_eq ht)]
      have h_diff_eq : ∀ s ∈ Iic (0 : ℝ) \ {t},
          slope (fun r : ℝ ↦ ∫ ω, (c * Z ω) ^ j * Complex.exp (c * (r : ℂ) * Z ω) ∂P) t s =
            ∫ ω, (c * Z ω) ^ j *
              ((Complex.exp (c * (s : ℂ) * Z ω) - Complex.exp (c * (t : ℂ) * Z ω)) /
                ((s - t : ℝ) : ℂ)) ∂P := by
        intro s hs
        have h_ints : ∀ r : ℝ, r ≤ 0 →
            Integrable (fun ω ↦ (c * Z ω) ^ j * Complex.exp (c * (r : ℂ) * Z ω)) P := by
          intro r hr
          refine ((hint_j j (Nat.le_of_succ_le hjk)).const_mul (‖c‖ ^ j)).mono'
            (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
          rw [norm_mul, norm_pow, norm_mul, Complex.norm_exp]
          have hre : (c * (r : ℂ) * Z ω).re ≤ 0 := by
            have : (c * (r : ℂ) * Z ω).re = r * (c * Z ω).re := by simp [Complex.mul_re]; ring
            rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hr (hcZ ω)
          rw [← mul_pow]
          exact mul_le_of_le_one_right
            (pow_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg (Z ω))) j)
            (Real.exp_le_one_iff.mpr hre)
        rw [slope_def_module, ← integral_sub (h_ints s hs.1) (h_ints t ht), ← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]; ring
      have h_lim_fun : Tendsto
          (fun s : ℝ ↦ ∫ ω, (c * Z ω) ^ j *
            ((Complex.exp (c * (s : ℂ) * Z ω) - Complex.exp (c * (t : ℂ) * Z ω)) /
              ((s - t : ℝ) : ℂ)) ∂P)
          (𝓝[Iic 0 \ {t}] t)
          (𝓝 (∫ ω, (c * Z ω) ^ (j + 1) * Complex.exp (c * (t : ℂ) * Z ω) ∂P)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun ω ↦ ‖c‖ ^ (j + 1) * ‖Z ω‖ ^ (j + 1))
          (Eventually.of_forall fun _ ↦ by fun_prop) ?_
          ((hint_j (j + 1) hjk).const_mul _) ?_
        · filter_upwards [self_mem_nhdsWithin] with s (hs : s ∈ Iic 0 \ {t})
          refine Eventually.of_forall fun ω ↦ ?_
          have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hs.2
          have h_quo :
              ‖(Complex.exp (c * (s : ℂ) * Z ω) - Complex.exp (c * (t : ℂ) * Z ω)) /
                ((s - t : ℝ) : ℂ)‖ ≤ ‖c‖ * ‖Z ω‖ := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
              div_le_iff₀ (abs_pos.mpr hst_ne)]
            rcases lt_or_gt_of_ne hst_ne with hlt | hgt
            · have hexp_fac :
                  Complex.exp (c * (s : ℂ) * Z ω) - Complex.exp (c * (t : ℂ) * Z ω) =
                    Complex.exp (c * (t : ℂ) * Z ω) *
                      (Complex.exp (c * ((s - t : ℝ) : ℂ) * Z ω) - 1) := by
                rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
              have hre_t : (c * (t : ℂ) * Z ω).re ≤ 0 := by
                have : (c * (t : ℂ) * Z ω).re = t * (c * Z ω).re := by simp [Complex.mul_re]; ring
                rw [this]; exact mul_nonpos_of_nonpos_of_nonneg ht (hcZ ω)
              have hre_st : (c * ((s - t : ℝ) : ℂ) * Z ω).re ≤ 0 := by
                have : (c * ((s - t : ℝ) : ℂ) * Z ω).re = (s - t) * (c * Z ω).re := by
                  simp [Complex.mul_re]; ring
                rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hlt.le (hcZ ω)
              rw [hexp_fac, norm_mul, Complex.norm_exp]
              calc
                Real.exp (c * (t : ℂ) * Z ω).re *
                    ‖Complex.exp (c * ((s - t : ℝ) : ℂ) * Z ω) - 1‖
                    ≤ 1 * ‖c * ((s - t : ℝ) : ℂ) * Z ω‖ :=
                  mul_le_mul (Real.exp_le_one_iff.mpr hre_t)
                    (norm_exp_sub_one_le_of_re_nonpos hre_st) (norm_nonneg _) zero_le_one
                _ = ‖c‖ * ‖Z ω‖ * |s - t| := by
                  rw [one_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
            · have hexp_fac :
                  Complex.exp (c * (s : ℂ) * Z ω) - Complex.exp (c * (t : ℂ) * Z ω) =
                    -(Complex.exp (c * (s : ℂ) * Z ω) *
                      (Complex.exp (c * ((t - s : ℝ) : ℂ) * Z ω) - 1)) := by
                rw [mul_sub, mul_one, ← Complex.exp_add]
                have : c * (s : ℂ) * Z ω + c * ((t - s : ℝ) : ℂ) * Z ω =
                    c * (t : ℂ) * Z ω := by push_cast; ring
                rw [this]; ring
              have hre_s : (c * (s : ℂ) * Z ω).re ≤ 0 := by
                have : (c * (s : ℂ) * Z ω).re = s * (c * Z ω).re := by simp [Complex.mul_re]; ring
                rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hs.1 (hcZ ω)
              have hre_ts : (c * ((t - s : ℝ) : ℂ) * Z ω).re ≤ 0 := by
                have : (c * ((t - s : ℝ) : ℂ) * Z ω).re = (t - s) * (c * Z ω).re := by
                  simp [Complex.mul_re]; ring
                rw [this]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hcZ ω)
              rw [hexp_fac, norm_neg, norm_mul, Complex.norm_exp]
              calc
                Real.exp (c * (s : ℂ) * Z ω).re *
                    ‖Complex.exp (c * ((t - s : ℝ) : ℂ) * Z ω) - 1‖
                    ≤ 1 * ‖c * ((t - s : ℝ) : ℂ) * Z ω‖ :=
                  mul_le_mul (Real.exp_le_one_iff.mpr hre_s)
                    (norm_exp_sub_one_le_of_re_nonpos hre_ts) (norm_nonneg _) zero_le_one
                _ = ‖c‖ * ‖Z ω‖ * |s - t| := by
                  rw [one_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    abs_sub_comm]; ring
          rw [norm_mul, norm_pow, norm_mul, mul_pow]
          calc
            ‖c‖ ^ j * ‖Z ω‖ ^ j *
                ‖(Complex.exp (c * (s : ℂ) * Z ω) - Complex.exp (c * (t : ℂ) * Z ω)) /
                  ((s - t : ℝ) : ℂ)‖
                ≤ ‖c‖ ^ j * ‖Z ω‖ ^ j * (‖c‖ * ‖Z ω‖) :=
              mul_le_mul_of_nonneg_left h_quo (by positivity)
            _ = ‖c‖ ^ (j + 1) * ‖Z ω‖ ^ (j + 1) := by rw [pow_succ, pow_succ]; ring
        · refine Eventually.of_forall fun ω ↦ ?_
          have hderiv : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ) * Z ω))
              ((c * Z ω) * Complex.exp (c * (t : ℂ) * Z ω)) t := by
            simpa [mul_comm] using
              (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).mul_const (Z ω)).cexp
          have hdw := hderiv.hasDerivWithinAt (s := Iic 0)
          rw [hasDerivWithinAt_iff_tendsto_slope] at hdw
          have h_lim_eq :
              (c * Z ω) ^ (j + 1) * Complex.exp (c * (t : ℂ) * Z ω) =
                (c * Z ω) ^ j * ((c * Z ω) * Complex.exp (c * (t : ℂ) * Z ω)) := by
            rw [pow_succ, mul_assoc]
          rw [h_lim_eq]
          refine (hdw.const_mul ((c * Z ω) ^ j)).congr fun s ↦ ?_
          rw [slope_def_module, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
      have h_tendsto := h_lim_fun.congr'
        (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ (h_diff_eq s hs).symm)
      exact (hasDerivWithinAt_iff_tendsto_slope.mpr h_tendsto).derivWithin
        ((uniqueDiffOn_Iic 0) t ht)

private lemma iteratedDerivWithin_expect_exp_Iic_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℂ} {Z : Ω → ℂ} (hZ_meas : Measurable Z) (hcZ : ∀ ω, 0 ≤ (c * Z ω).re)
    {k : ℕ} (hZk : Integrable (fun ω ↦ ‖Z ω‖ ^ k) P) {u : ℝ} (hu : 0 < u) :
    iteratedDerivWithin k (fun s : ℝ ↦ ∫ ω, Complex.exp (c * (s : ℂ) * Z ω) ∂P) (Iic 0) 0 -
      iteratedDerivWithin k (fun s : ℝ ↦ ∫ ω, Complex.exp (c * (s : ℂ) * Z ω) ∂P) (Iic 0) (-u) =
      ∫ ω, (c * Z ω) ^ k * (1 - Complex.exp (-c * (u : ℂ) * Z ω)) ∂P := by
  have h_id := iteratedDerivWithin_expect_exp_Iic hZ_meas hcZ hZk k le_rfl
  rw [h_id 0 (by simp), h_id (-u) (by simp; linarith), Complex.ofReal_zero]
  have h1 : Integrable (fun ω ↦ (c * Z ω) ^ k * Complex.exp (c * (0 : ℂ) * Z ω)) P :=
    (hZk.const_mul (‖c‖ ^ k)).mono' (by fun_prop)
      (Eventually.of_forall fun ω ↦ by simp [norm_pow, mul_pow])
  have h2 : Integrable (fun ω ↦ (c * Z ω) ^ k * Complex.exp (c * ((-u : ℝ) : ℂ) * Z ω)) P := by
    refine (hZk.const_mul (‖c‖ ^ k)).mono' (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_exp]
    have hre : (c * ((-u : ℝ) : ℂ) * Z ω).re ≤ 0 := by
      have : (c * ((-u : ℝ) : ℂ) * Z ω).re = (-u) * (c * Z ω).re := by simp [Complex.mul_re]; ring
      rw [this]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hcZ ω)
    rw [← mul_pow]
    exact mul_le_of_le_one_right
      (pow_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg (Z ω))) k)
      (Real.exp_le_one_iff.mpr hre)
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hexp : c * ((-u : ℝ) : ℂ) * Z ω = -c * (u : ℂ) * Z ω := by push_cast; ring
  dsimp only; rw [mul_zero, zero_mul, Complex.exp_zero, mul_one, hexp]; ring

private lemma marchaudDerivPos_charFun_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℂ} {lam : ℂ} (hlam : lam ∈ rightHalfPlane) (hlam_nat : ∀ m : ℕ, lam.re ≠ (m : ℝ))
    {Z : Ω → ℂ} (hZ_meas : Measurable Z) (hcZ : ∀ ω, 0 ≤ (c * Z ω).re)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ lam.re) P) :
    let k : ℕ := Nat.floor lam.re
    let delta : ℂ := lam - (k : ℂ)
    marchaudDerivPos lam (fun t : ℝ ↦ ∫ ω, Complex.exp (c * (t : ℂ) * Z ω) ∂P) =
      (delta / Complex.Gamma (1 - delta)) *
        ∫ ω, (c * Z ω) ^ k *
          (∫ u : ℝ in Ioi (0 : ℝ),
            (1 - Complex.exp (-c * (u : ℂ) * Z ω)) / (u : ℂ) ^ (1 + delta)) ∂P := by
  intro k delta
  have hlam_pos : 0 < lam.re := mem_rightHalfPlane_iff.mp hlam
  have hk_le : (k : ℝ) ≤ lam.re := Nat.floor_le hlam_pos.le
  have hdelta0 : 0 < delta.re := by
    have : (k : ℝ) < lam.re := lt_of_le_of_ne hk_le (fun h ↦ hlam_nat k h.symm)
    simp [delta]; linarith
  have hdelta1 : delta.re < 1 := by
    have : lam.re < (k : ℝ) + 1 := Nat.lt_floor_add_one lam.re
    simp [delta]; linarith
  have hZk : Integrable (fun ω ↦ ‖Z ω‖ ^ k) P :=
    integrable_norm_pow_of_le hZ_meas hZ_int hk_le
  dsimp only [marchaudDerivPos]; congr 1
  have h_congr_u : EqOn
      (fun u : ℝ ↦
        (iteratedDerivWithin k (fun s : ℝ ↦ ∫ ω, Complex.exp (c * (s : ℂ) * Z ω) ∂P) (Iic 0) 0 -
          iteratedDerivWithin k (fun s : ℝ ↦ ∫ ω, Complex.exp (c * (s : ℂ) * Z ω) ∂P)
            (Iic 0) (-u)) / (u : ℂ) ^ (1 + delta))
      (fun u : ℝ ↦ ∫ ω, (c * Z ω) ^ k *
        ((1 - Complex.exp (-c * (u : ℂ) * Z ω)) / (u : ℂ) ^ (1 + delta)) ∂P)
      (Ioi 0) := by
    intro u (hu : 0 < u); dsimp only
    rw [iteratedDerivWithin_expect_exp_Iic_sub hZ_meas hcZ hZk hu, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
  rw [setIntegral_congr_fun measurableSet_Ioi h_congr_u]
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let G : ℝ × Ω → ℂ := fun p ↦
    (c * Z p.2) ^ k * ((1 - Complex.exp (-c * (p.1 : ℂ) * Z p.2)) / (p.1 : ℂ) ^ (1 + delta))
  have hG_meas_raw : Measurable G := by
    have hm1 : Measurable (fun p : ℝ × Ω ↦ (c * Z p.2) ^ k) :=
      ((hZ_meas.comp measurable_snd).const_mul c).pow_const k
    have hm2 : Measurable (fun p : ℝ × Ω ↦
        (1 - Complex.exp (-c * (p.1 : ℂ) * Z p.2)) / (p.1 : ℂ) ^ (1 + delta)) :=
      (measurable_const.sub (Complex.measurable_exp.comp
        (((Complex.measurable_ofReal.comp measurable_fst).const_mul (-c)).mul
          (hZ_meas.comp measurable_snd)))).div (by fun_prop)
    exact hm1.mul hm2
  have hG_meas : AEStronglyMeasurable G (μ.prod P) := hG_meas_raw.aestronglyMeasurable
  have hG_int : Integrable G (μ.prod P) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨Eventually.of_forall fun ω ↦ ?_, ?_⟩
    · have h1 := (integrableOn_and_integral_norm_one_sub_exp_neg_mul_div_cpow
        hdelta0 hdelta1 (hcZ ω)).1
      have hcongr_w : EqOn
          (fun u : ℝ ↦ (1 - Complex.exp (-(c * Z ω) * (u : ℂ))) / (u : ℂ) ^ (1 + delta))
          (fun u : ℝ ↦ (1 - Complex.exp (-c * (u : ℂ) * Z ω)) / (u : ℂ) ^ (1 + delta))
          (Ioi 0) := fun u _ ↦ by dsimp only; congr 2; ring_nf
      have h2 : Integrable
          (fun u : ℝ ↦ (1 - Complex.exp (-c * (u : ℂ) * Z ω)) / (u : ℂ) ^ (1 + delta)) μ :=
        h1.congr_fun hcongr_w measurableSet_Ioi
      exact h2.const_mul ((c * Z ω) ^ k)
    · let C : ℝ := ‖c‖ ^ k * (‖c‖ ^ delta.re * (1 / (1 - delta.re) + 2 / delta.re))
      refine (hZ_int.const_mul C).mono'
        (hG_meas_raw.norm.stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hb := (integrableOn_and_integral_norm_one_sub_exp_neg_mul_div_cpow
        hdelta0 hdelta1 (hcZ ω)).2
      have hcongr_w : EqOn
          (fun u : ℝ ↦ ‖(1 - Complex.exp (-c * (u : ℂ) * Z ω)) / (u : ℂ) ^ (1 + delta)‖)
          (fun u : ℝ ↦ ‖(1 - Complex.exp (-(c * Z ω) * (u : ℂ))) / (u : ℂ) ^ (1 + delta)‖)
          (Ioi 0) := fun u _ ↦ by dsimp only; congr 3; ring_nf
      have hint_norm :
          (∫ u : ℝ in Ioi (0 : ℝ), ‖G (u, ω)‖) =
            ‖c‖ ^ k * (‖Z ω‖ ^ k *
              ∫ u : ℝ in Ioi (0 : ℝ),
                ‖(1 - Complex.exp (-c * (u : ℂ) * Z ω)) / (u : ℂ) ^ (1 + delta)‖) := by
        dsimp only [G]
        simp_rw [norm_mul, norm_pow, norm_mul, mul_pow, mul_assoc]
        rw [integral_const_mul, integral_const_mul]
      change (∫ u : ℝ in Ioi (0 : ℝ), ‖G (u, ω)‖) ≤ C * ‖Z ω‖ ^ lam.re
      rw [hint_norm, setIntegral_congr_fun measurableSet_Ioi hcongr_w]
      calc
        ‖c‖ ^ k * (‖Z ω‖ ^ k *
            ∫ u : ℝ in Ioi (0 : ℝ),
              ‖(1 - Complex.exp (-(c * Z ω) * (u : ℂ))) / (u : ℂ) ^ (1 + delta)‖)
            ≤ ‖c‖ ^ k * (‖Z ω‖ ^ k *
                (‖c * Z ω‖ ^ delta.re * (1 / (1 - delta.re) + 2 / delta.re))) := by gcongr
        _ = C * ‖Z ω‖ ^ lam.re := by
          rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          have hre_lam : (k : ℝ) + delta.re = lam.re := by simp [delta]
          by_cases hZ0 : Z ω = 0
          · simp [hZ0, Real.zero_rpow hdelta0.ne', Real.zero_rpow hlam_pos.ne']
          · have hpos : 0 < ‖Z ω‖ := norm_pos_iff.mpr hZ0
            have hpow : ‖Z ω‖ ^ k * ‖Z ω‖ ^ delta.re = ‖Z ω‖ ^ lam.re := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hpos, hre_lam]
            dsimp [C]; calc
              ‖c‖ ^ k * (‖Z ω‖ ^ k *
                  (‖c‖ ^ delta.re * ‖Z ω‖ ^ delta.re * (1 / (1 - delta.re) + 2 / delta.re)))
                  = ‖c‖ ^ k * (‖c‖ ^ delta.re * (1 / (1 - delta.re) + 2 / delta.re)) *
                      (‖Z ω‖ ^ k * ‖Z ω‖ ^ delta.re) := by ring
              _ = C * ‖Z ω‖ ^ lam.re := by rw [hpow]
  rw [integral_integral_swap hG_int]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ integral_const_mul _ _)

private lemma marchaudDerivPos_charFun_of_integral_formula
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c d : ℂ} (hc_ne : c ≠ 0) (hd_eq : d = c⁻¹) (hd_arg : d.arg ≠ π)
    {lam : ℂ} (hlam : lam ∈ rightHalfPlane) (hlam_nat : ∀ m : ℕ, lam.re ≠ (m : ℝ))
    {Z : Ω → ℂ} (hZ_meas : Measurable Z) (hcZ : ∀ ω, 0 ≤ (c * Z ω).re)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ lam.re) P)
    (h_int_eval : ∀ ω : Ω, ∀ delta : ℂ, 0 < delta.re → delta.re < 1 →
      (∫ u : ℝ in Ioi (0 : ℝ),
        (1 - Complex.exp (-c * (u : ℂ) * Z ω)) / (u : ℂ) ^ (1 + delta)) =
        Complex.Gamma (1 - delta) / delta * Z ω ^ delta * d ^ (-delta)) :
    marchaudDerivPos lam (fun t : ℝ ↦ ∫ ω, Complex.exp (c * (t : ℂ) * Z ω) ∂P) =
      c ^ lam * ∫ ω, Z ω ^ lam ∂P := by
  have hlam_pos : 0 < lam.re := mem_rightHalfPlane_iff.mp hlam
  rw [marchaudDerivPos_charFun_aux hlam hlam_nat hZ_meas hcZ hZ_int]
  let k : ℕ := Nat.floor lam.re
  let delta : ℂ := lam - (k : ℂ)
  have hk_le : (k : ℝ) ≤ lam.re := Nat.floor_le hlam_pos.le
  have hdelta0 : 0 < delta.re := by
    have : (k : ℝ) < lam.re := lt_of_le_of_ne hk_le (fun h ↦ hlam_nat k h.symm)
    simp [delta]; linarith
  have hdelta1 : delta.re < 1 := by
    have : lam.re < (k : ℝ) + 1 := Nat.lt_floor_add_one lam.re
    simp [delta]; linarith
  have hdelta_ne : delta ≠ 0 := fun h ↦ by simp [h] at hdelta0
  have hGamma_ne : Complex.Gamma (1 - delta) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm; simp at hre; linarith
  have h_c_pow : c ^ k * d ^ (-delta) = c ^ lam := by
    have harg_c : c.arg ≠ π := by
      rw [hd_eq] at hd_arg
      intro hc_pi
      have : c⁻¹.arg = π := by
        obtain ⟨hcre, hcim⟩ := Complex.arg_eq_pi_iff.mp hc_pi
        refine Complex.arg_eq_pi_iff.mpr ⟨?_, by simp [Complex.inv_im, hcim]⟩
        simp only [Complex.inv_re]
        exact div_neg_of_neg_of_pos hcre (Complex.normSq_pos.mpr hc_ne)
      exact hd_arg this
    have h_inv : d ^ (-delta) = c ^ delta := by
      rw [hd_eq, Complex.cpow_def_of_ne_zero (inv_ne_zero hc_ne),
        Complex.cpow_def_of_ne_zero hc_ne, Complex.log_inv c harg_c]
      ring_nf
    rw [h_inv, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hc_ne]
    congr 1; simp [delta]
  have h_integrand : ∀ ω : Ω,
      (c * Z ω) ^ k *
        (∫ u : ℝ in Ioi (0 : ℝ),
          (1 - Complex.exp (-c * (u : ℂ) * Z ω)) / (u : ℂ) ^ (1 + delta)) =
        (Complex.Gamma (1 - delta) / delta) * (c ^ lam * Z ω ^ lam) := by
    intro ω
    rw [h_int_eval ω delta hdelta0 hdelta1, mul_pow]
    have hZ_pow : Z ω ^ k * Z ω ^ delta = Z ω ^ lam := by
      by_cases hZ0 : Z ω = 0
      · rw [hZ0, Complex.zero_cpow hdelta_ne, mul_zero,
          Complex.zero_cpow (fun h ↦ by simp [h] at hlam_pos)]
      · rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hZ0]
        congr 1; simp [delta]
    calc
      c ^ k * Z ω ^ k * (Complex.Gamma (1 - delta) / delta * Z ω ^ delta * d ^ (-delta))
          = (Complex.Gamma (1 - delta) / delta) *
              ((c ^ k * d ^ (-delta)) * (Z ω ^ k * Z ω ^ delta)) := by ring
      _ = (Complex.Gamma (1 - delta) / delta) * (c ^ lam * Z ω ^ lam) := by rw [h_c_pow, hZ_pow]
  have h_eq_fn :
      (fun ω ↦ (c * Z ω) ^ k *
        (∫ u : ℝ in Ioi (0 : ℝ),
          (1 - Complex.exp (-c * (u : ℂ) * Z ω)) / (u : ℂ) ^ (1 + delta))) =
        fun ω ↦ (Complex.Gamma (1 - delta) / delta) * (c ^ lam * Z ω ^ lam) :=
    funext h_integrand
  rw [h_eq_fn, integral_const_mul, integral_const_mul, ← mul_assoc,
    div_mul_div_cancel₀ hGamma_ne, div_self hdelta_ne, one_mul]

/-- Lemma 3.2 (i) (`main.tex:399-406`, `lem:positive-basic-1`): for `\lambda \in V` with
`\mathrm{Re}(\lambda) \notin \mathbb{N}` and an `\overline{\mathbb{H}}`-valued random variable `Z`
with `E[|Z|^{\mathrm{Re}(\lambda)}] < \infty`,
`\left.\frac{\partial^\lambda}{\partial t^\lambda} E[\exp(-i t Z)]\right|_{t=0} = (-i)^\lambda
E[Z^\lambda]`. -/
theorem marchaudDerivPos_charFun_closedUpperHalfPlane
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ rightHalfPlane) (hlam_nat : ∀ m : ℕ, lam.re ≠ (m : ℝ))
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ closedUpperHalfPlane)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ lam.re) P) :
    marchaudDerivPos lam (fun t : ℝ ↦ ∫ ω, Complex.exp (-I * (t : ℂ) * Z ω) ∂P) =
      (-I : ℂ) ^ lam * ∫ ω, Z ω ^ lam ∂P :=
  marchaudDerivPos_charFun_of_integral_formula (neg_ne_zero.mpr I_ne_zero) (d := I) (by simp)
    (by rw [Complex.arg_I]; linarith [Real.pi_pos]) hlam hlam_nat hZ_meas
    (fun ω ↦ by simpa [Complex.mul_re] using mem_closedUpperHalfPlane_iff.mp (hZ_mem ω)) hZ_int
    fun ω delta hd0 hd1 ↦ by
      have hcongr : EqOn
          (fun u : ℝ ↦ (1 - Complex.exp (-(-I) * (u : ℂ) * Z ω)) / (u : ℂ) ^ (1 + delta))
          (fun u : ℝ ↦ (1 - Complex.exp (I * (u : ℂ) * Z ω)) / (u : ℂ) ^ (1 + delta))
          (Ioi 0) := fun u _ ↦ by simp
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_one_sub_exp_I_mul_div_cpow hd0 hd1 (hZ_mem ω)]

/-- Lemma 3.2 (ii) (`main.tex:407-410`, `lem:positive-basic-1`): for `\lambda \in V` with
`\mathrm{Re}(\lambda) \notin \mathbb{N}` and an `\overline{-\mathbb{H}}`-valued random variable `Z`
avoiding the negative real branch cut (`\arg Z \ne \pi`) with `E[|Z|^{\mathrm{Re}(\lambda)}] <
\infty`, `\left.\frac{\partial^\lambda}{\partial t^\lambda} E[\exp(i t Z)]\right|_{t=0} =
i^\lambda E[Z^\lambda]`. -/
theorem marchaudDerivPos_charFun_closedLowerHalfPlane
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ rightHalfPlane) (hlam_nat : ∀ m : ℕ, lam.re ≠ (m : ℝ))
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ closedLowerHalfPlane)
    (hZ_arg : ∀ ω, (Z ω).arg ≠ π)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ lam.re) P) :
    marchaudDerivPos lam (fun t : ℝ ↦ ∫ ω, Complex.exp (I * (t : ℂ) * Z ω) ∂P) =
      (I : ℂ) ^ lam * ∫ ω, Z ω ^ lam ∂P :=
  marchaudDerivPos_charFun_of_integral_formula I_ne_zero (d := -I) (by simp)
    (by rw [Complex.arg_neg_I]; linarith [Real.pi_pos]) hlam hlam_nat hZ_meas
    (fun ω ↦ by
      have : (I * Z ω).re = -(Z ω).im := by simp [Complex.mul_re]
      rw [this]; exact neg_nonneg.mpr (mem_closedLowerHalfPlane_iff.mp (hZ_mem ω))) hZ_int
    fun ω delta hd0 hd1 ↦ integral_one_sub_exp_neg_I_mul_div_cpow hd0 hd1 (hZ_mem ω) (hZ_arg ω)

private lemma leftFracDerivPos_charFun_closedUpperHalfPlane
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℂ} (hlam : lam ∈ rightHalfPlane)
    (hlam_int : ∀ m : ℕ, lam.re = (m : ℝ) → lam = (m : ℂ))
    {Z : Ω → ℂ} (hZ_meas : Measurable Z)
    (hZ_mem : ∀ ω, Z ω ∈ closedUpperHalfPlane)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ lam.re) P) :
    leftFracDerivPos lam (fun t : ℝ ↦ ∫ ω, Complex.exp (-I * (t : ℂ) * Z ω) ∂P) =
      (-I : ℂ) ^ lam * ∫ ω, Z ω ^ lam ∂P := by
  by_cases hex : ∃ m : ℕ, lam = (m : ℂ)
  · obtain ⟨m, rfl⟩ := hex
    rw [leftFracDerivPos_natCast,
      iteratedDerivWithin_expect_exp_Iic hZ_meas
        (fun ω ↦ by simpa [Complex.mul_re] using mem_closedUpperHalfPlane_iff.mp (hZ_mem ω))
        (by simpa [Real.rpow_natCast] using hZ_int) m le_rfl 0 (by simp)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, mul_pow,
      Complex.cpow_natCast]
    exact integral_const_mul _ _
  · rw [leftFracDerivPos_of_not_natCast (fun m hm ↦ hex ⟨m, hm⟩)]
    exact marchaudDerivPos_charFun_closedUpperHalfPlane hlam
      (fun m hm ↦ hex ⟨m, hlam_int m hm⟩) hZ_meas hZ_mem hZ_int

/-! ### Proposition 3.3, Theorem 3.4, and Corollary 3.5 -/

/-- Proposition 3.3 (`main.tex:449-455`, `prop:integral-posi-fractional`): for
`\alpha \in \overline{\mathbb{H}}`, `\lambda \in V` with `\mathrm{Re}(\lambda) \notin \mathbb{N}`,
and a real-valued random variable `X \in L^{\mathrm{Re}(\lambda)}`, with
`k = \lfloor \mathrm{Re}(\lambda) \rfloor` and `\delta = \lambda - k`,
`E[(X + \alpha)^\lambda] = \frac{i^\delta \delta}{\Gamma(1 - \delta)} \int_0^\infty
\frac{E[(X + \alpha)^k (1 - \exp(i u (X + \alpha)))]}{u^{1 + \delta}}\,du`. -/
theorem expect_add_cpow_eq_integral_charFun_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α lam : ℂ} (hα : α ∈ closedUpperHalfPlane)
    (hlam : lam ∈ rightHalfPlane) (hlam_nat : ∀ m : ℕ, lam.re ≠ (m : ℝ))
    {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_int : Integrable (fun ω ↦ |X ω| ^ lam.re) P) :
    let k : ℕ := Nat.floor lam.re
    let delta : ℂ := lam - (k : ℂ)
    (∫ ω, ((X ω : ℂ) + α) ^ lam ∂P) =
      ((I : ℂ) ^ delta * delta / Complex.Gamma (1 - delta)) *
        ∫ u : ℝ in Ioi (0 : ℝ),
          (∫ ω, ((X ω : ℂ) + α) ^ k *
            (1 - Complex.exp (I * (u : ℂ) * ((X ω : ℂ) + α))) ∂P) /
            (u : ℂ) ^ (1 + delta) := by
  intro k delta
  have hlam_pos : 0 < lam.re := mem_rightHalfPlane_iff.mp hlam
  let Z : Ω → ℂ := fun ω ↦ (X ω : ℂ) + α
  have hZ_meas : Measurable Z := (Complex.measurable_ofReal.comp hX_meas).add_const α
  have hZ_mem : ∀ ω, Z ω ∈ closedUpperHalfPlane := fun ω ↦ by
    rw [mem_closedUpperHalfPlane_iff]; simpa [Z] using mem_closedUpperHalfPlane_iff.mp hα
  have hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ lam.re) P := by
    refine ((hX_int.add (integrable_const (‖α‖ ^ lam.re))).const_mul ((2 : ℝ) ^ lam.re)).mono'
      (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    simp only [Pi.add_apply]
    have hnorm : ‖Z ω‖ ≤ 2 * max |X ω| ‖α‖ := by
      calc
        ‖(X ω : ℂ) + α‖ ≤ |X ω| + ‖α‖ := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using norm_add_le (X ω : ℂ) α
        _ ≤ 2 * max |X ω| ‖α‖ := by linarith [le_max_left |X ω| ‖α‖, le_max_right |X ω| ‖α‖]
    calc
      ‖Z ω‖ ^ lam.re ≤ (2 * max |X ω| ‖α‖) ^ lam.re :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm hlam_pos.le
      _ = 2 ^ lam.re * (max |X ω| ‖α‖) ^ lam.re :=
        Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))
      _ ≤ 2 ^ lam.re * (|X ω| ^ lam.re + ‖α‖ ^ lam.re) := by
        gcongr
        rcases le_total |X ω| ‖α‖ with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  have hcZ : ∀ ω, 0 ≤ (-I * Z ω).re := fun ω ↦ by
    simpa [Complex.mul_re] using mem_closedUpperHalfPlane_iff.mp (hZ_mem ω)
  have h1 := marchaudDerivPos_charFun_closedUpperHalfPlane hlam hlam_nat hZ_meas hZ_mem hZ_int
  have h2 := marchaudDerivPos_charFun_aux hlam hlam_nat hZ_meas hcZ hZ_int
  rw [h2] at h1
  have harg_I : (I : ℂ).arg ≠ π := by rw [Complex.arg_I]; linarith [Real.pi_pos]
  have h_I_cancel : (I : ℂ) ^ lam * (-I : ℂ) ^ lam = 1 := by
    have hnegI_eq : (-I : ℂ) = (I : ℂ)⁻¹ := by simp
    rw [hnegI_eq, Complex.cpow_def_of_ne_zero (inv_ne_zero I_ne_zero),
      Complex.cpow_def_of_ne_zero I_ne_zero, Complex.log_inv I harg_I, ← Complex.exp_add]
    have : Complex.log I * lam + -(Complex.log I) * lam = 0 := by ring
    rw [this, Complex.exp_zero]
  have h_I_k : (I : ℂ) ^ lam * (-I : ℂ) ^ k = (I : ℂ) ^ delta := by
    have hnegI_eq : (-I : ℂ) = (I : ℂ)⁻¹ := by simp
    rw [hnegI_eq, inv_pow, ← Complex.cpow_natCast, ← Complex.cpow_neg,
      ← Complex.cpow_add _ _ I_ne_zero]
    congr 1
  have hk_le : (k : ℝ) ≤ lam.re := Nat.floor_le hlam_pos.le
  have hZk : Integrable (fun ω ↦ ‖Z ω‖ ^ k) P := integrable_norm_pow_of_le hZ_meas hZ_int hk_le
  have hdelta_ne : delta ≠ 0 := by
    have hlt : (k : ℝ) < lam.re := lt_of_le_of_ne hk_le (fun h ↦ hlam_nat k h.symm)
    intro h
    have hre0 : delta.re = 0 := by simp [h]
    simp [delta] at hre0; linarith
  have hGamma_ne : Complex.Gamma (1 - delta) ≠ 0 := by
    have : delta.re < 1 := by
      have : lam.re < (k : ℝ) + 1 := Nat.lt_floor_add_one lam.re
      simp [delta]; linarith
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm; simp at hre; linarith
  have h_eq_int :
      (∫ u : ℝ in Ioi (0 : ℝ),
        (∫ ω, (-I * Z ω) ^ k * (1 - Complex.exp (I * (u : ℂ) * Z ω)) ∂P) /
          (u : ℂ) ^ (1 + delta)) =
        ∫ ω, (-I * Z ω) ^ k *
          (∫ u : ℝ in Ioi (0 : ℝ),
            (1 - Complex.exp (-(-I) * (u : ℂ) * Z ω)) / (u : ℂ) ^ (1 + delta)) ∂P := by
    have h_inner_eq :
        (∫ u : ℝ in Ioi (0 : ℝ),
          (iteratedDerivWithin k (fun s : ℝ ↦ ∫ ω, Complex.exp (-I * (s : ℂ) * Z ω) ∂P)
            (Iic 0) 0 -
            iteratedDerivWithin k (fun s : ℝ ↦ ∫ ω, Complex.exp (-I * (s : ℂ) * Z ω) ∂P)
            (Iic 0) (-u)) / (u : ℂ) ^ (1 + delta)) =
          ∫ u : ℝ in Ioi (0 : ℝ),
            (∫ ω, (-I * Z ω) ^ k * (1 - Complex.exp (I * (u : ℂ) * Z ω)) ∂P) /
              (u : ℂ) ^ (1 + delta) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [iteratedDerivWithin_expect_exp_Iic_sub hZ_meas hcZ hZk hu]
      congr 2; ext ω; congr 2; ring_nf
    rw [← h_inner_eq]
    exact mul_left_cancel₀ (div_ne_zero hdelta_ne hGamma_ne) h2
  have h_pull : ∀ u : ℝ,
      (∫ ω, (-I * Z ω) ^ k * (1 - Complex.exp (I * (u : ℂ) * Z ω)) ∂P) =
        (-I : ℂ) ^ k * ∫ ω, Z ω ^ k * (1 - Complex.exp (I * (u : ℂ) * Z ω)) ∂P := fun u ↦ by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [mul_pow]; ring)
  have h1' : delta / Complex.Gamma (1 - delta) *
      ∫ u : ℝ in Ioi (0 : ℝ),
        (∫ ω, (-I * Z ω) ^ k * (1 - Complex.exp (I * (u : ℂ) * Z ω)) ∂P) /
          (u : ℂ) ^ (1 + delta) =
      (-I : ℂ) ^ lam * ∫ ω, Z ω ^ lam ∂P := by rw [h_eq_int]; exact h1
  have h_swap_coeff :
      (∫ u : ℝ in Ioi (0 : ℝ),
        (∫ ω, (-I * Z ω) ^ k * (1 - Complex.exp (I * (u : ℂ) * Z ω)) ∂P) /
          (u : ℂ) ^ (1 + delta)) =
        (-I : ℂ) ^ k *
          ∫ u : ℝ in Ioi (0 : ℝ),
            (∫ ω, Z ω ^ k * (1 - Complex.exp (I * (u : ℂ) * Z ω)) ∂P) /
              (u : ℂ) ^ (1 + delta) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [h_pull u]; ring
  calc
    (∫ ω, Z ω ^ lam ∂P) = 1 * ∫ ω, Z ω ^ lam ∂P := (one_mul _).symm
    _ = (I : ℂ) ^ lam * ((-I : ℂ) ^ lam * ∫ ω, Z ω ^ lam ∂P) := by rw [← h_I_cancel, mul_assoc]
    _ = (I : ℂ) ^ lam * (delta / Complex.Gamma (1 - delta) * ((-I : ℂ) ^ k *
          ∫ u : ℝ in Ioi (0 : ℝ),
            (∫ ω, Z ω ^ k * (1 - Complex.exp (I * (u : ℂ) * Z ω)) ∂P) /
              (u : ℂ) ^ (1 + delta))) := by rw [← h1', h_swap_coeff]
    _ = (((I : ℂ) ^ lam * (-I : ℂ) ^ k) * delta / Complex.Gamma (1 - delta)) *
          ∫ u : ℝ in Ioi (0 : ℝ),
            (∫ ω, Z ω ^ k * (1 - Complex.exp (I * (u : ℂ) * Z ω)) ∂P) /
              (u : ℂ) ^ (1 + delta) := by ring
    _ = ((I : ℂ) ^ delta * delta / Complex.Gamma (1 - delta)) *
          ∫ u : ℝ in Ioi (0 : ℝ),
            (∫ ω, Z ω ^ k * (1 - Complex.exp (I * (u : ℂ) * Z ω)) ∂P) /
              (u : ℂ) ^ (1 + delta) := by rw [h_I_k]

/-- Theorem 3.4 (a) (`main.tex:462-468`, `thm:QAM-posi-upper`): for `0 < p \le 1`, `n \ge 1`, and
i.i.d. `\overline{\mathbb{H}}`-valued random variables `Z_1, \dots, Z_n \in L^1`,
`\left.\frac{\partial^{1/p}}{\partial t^{1/p}} E\!\left[\exp\!\left(-i \frac{t}{n}
Z_1^p\right)\right]^n\right|_{t=0} = (-i)^{1/p} E\!\left[\left(\frac{1}{n} \sum_{j=1}^n Z_j^p
\right)^{1/p}\right]`. -/
theorem leftFracDerivPos_powerMean_closedUpperHalfPlane
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {Z : Fin n → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z ⟨0, hn⟩) P P)
    (hZ_mem : ∀ j ω, Z j ω ∈ closedUpperHalfPlane)
    (hZ_int : Integrable (Z ⟨0, hn⟩) P) :
    leftFracDerivPos ((1 / p : ℝ) : ℂ)
        (fun t : ℝ ↦
          (∫ ω, Complex.exp (-I * ((t / (n : ℝ) : ℝ) : ℂ) * Z ⟨0, hn⟩ ω ^ (p : ℂ)) ∂P) ^ n) =
      (-I : ℂ) ^ (1 / (p : ℂ)) * ∫ ω, complexPowerMean p (fun j ↦ Z j ω) ∂P := by
  let W : Ω → ℂ := fun ω ↦ ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, Z j ω ^ (p : ℂ)
  have hW_meas : Measurable W :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_cpow_const (hZ_meas j) (p : ℂ)).const_mul _
  have hW_mem : ∀ ω, W ω ∈ closedUpperHalfPlane := fun ω ↦
    complexPowerMean_mem_closedUpperHalfPlane hp0 hp1 (fun j ↦ hZ_mem j ω)
  have hW_int : Integrable (fun ω ↦ ‖W ω‖ ^ (((1 / p : ℝ) : ℂ).re)) P := by
    have hre : (((1 / p : ℝ) : ℂ).re) = 1 / p := by simp
    rw [hre]
    have hdom : Integrable (fun ω ↦ (1 / (n : ℝ)) * ∑ j : Fin n, ‖Z j ω‖) P :=
      (integrable_finset_sum_real Finset.univ fun j _ ↦
        ((hZ_ident j).integrable_iff.mpr hZ_int).norm).const_mul _
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← norm_cpow_ofReal (one_div_ne_zero hp0.ne'), ← complexPowerMean_of_ne_zero hp0.ne']
    exact norm_complexPowerMean_le hn hp0 hp1 (fun j ↦ Z j ω)
  have h_eq_Iic : EqOn
      (fun t : ℝ ↦
        (∫ ω, Complex.exp (-I * ((t / (n : ℝ) : ℝ) : ℂ) * Z ⟨0, hn⟩ ω ^ (p : ℂ)) ∂P) ^ n)
      (fun t : ℝ ↦ ∫ ω, Complex.exp (-I * (t : ℂ) * W ω) ∂P) (Iic 0) := by
    intro t _; dsimp only
    let g : Fin n → ℂ → ℂ := fun _ z ↦ Complex.exp (-I * ((t / (n : ℝ) : ℝ) : ℂ) * z ^ (p : ℂ))
    have hg_meas : ∀ j : Fin n, Measurable (g j) := fun _ ↦
      Complex.measurable_exp.comp
        ((measurable_cpow_const measurable_id (p : ℂ)).const_mul (-I * ((t / (n : ℝ) : ℝ) : ℂ)))
    have h_prod_eq : (fun ω ↦ Complex.exp (-I * (t : ℂ) * W ω)) =
        fun ω ↦ ∏ j : Fin n, g j (Z j ω) := by
      ext ω; dsimp only [g, W]; rw [← Complex.exp_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
    rw [h_prod_eq, hZ_indep.integral_fun_prod_comp (fun j ↦ (hZ_meas j).aemeasurable)
      (fun j ↦ (hg_meas j).aestronglyMeasurable)]
    have h_ident_j : ∀ j : Fin n,
        (∫ ω, g j (Z j ω) ∂P) =
          ∫ ω, Complex.exp (-I * ((t / (n : ℝ) : ℝ) : ℂ) * Z ⟨0, hn⟩ ω ^ (p : ℂ)) ∂P := fun j ↦
      ((hZ_ident j).comp (hg_meas j)).integral_eq
    simp_rw [h_ident_j, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlam : ((1 / p : ℝ) : ℂ) ∈ rightHalfPlane := by
    rw [mem_rightHalfPlane_iff]; exact one_div_pos.mpr hp0
  rw [leftFracDerivPos_congr
      (f := fun t : ℝ ↦
        (∫ ω, Complex.exp (-I * ((t / (n : ℝ) : ℝ) : ℂ) * Z ⟨0, hn⟩ ω ^ (p : ℂ)) ∂P) ^ n)
      (g := fun t : ℝ ↦ ∫ ω, Complex.exp (-I * (t : ℂ) * W ω) ∂P) h_eq_Iic,
    leftFracDerivPos_charFun_closedUpperHalfPlane hlam
      (fun m hm ↦ by rw [← Complex.ofReal_natCast]; congr 1)
      hW_meas hW_mem hW_int]
  dsimp only [W]
  simp_rw [(complexPowerMean_of_ne_zero hp0.ne' _).symm]
  congr 1; push_cast; rfl

private lemma continuousOn_complexPowerMean_pos {n : ℕ} (hn : 0 < n)
    {z : Fin n → ℂ} (hz : ∀ j, z j ∈ closedUpperHalfPlane) :
    ContinuousOn (fun p : ℝ ↦ complexPowerMean p z) (Icc 0 1) := by
  intro p₀ hp₀
  rcases eq_or_lt_of_le hp₀.1 with rfl | hp₀_pos
  · have h_tend := tendsto_complexPowerMean_nhdsWithin_zero hn hz
    rw [Metric.tendsto_nhdsWithin_nhds] at h_tend; rw [Metric.continuousWithinAt_iff]
    intro ε hε; obtain ⟨δ, hδ, hN⟩ := h_tend ε hε
    refine ⟨δ, hδ, fun {p} hp_mem hp_dist ↦ ?_⟩
    rcases eq_or_lt_of_le hp_mem.1 with rfl | hp_pos
    · simpa using hε
    · exact hN hp_pos hp_dist
  · let S : ℝ → ℂ := fun p ↦ ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)
    have h_inner_cont : ContinuousOn S (Ioi 0) := by
      refine ContinuousOn.mul continuousOn_const ?_
      have hterm : ∀ j : Fin n, ContinuousOn (fun p : ℝ ↦ z j ^ (p : ℂ)) (Ioi 0) := fun j ↦ by
        by_cases hj : z j = 0
        · exact (continuousOn_const (c := (0 : ℂ))).congr fun p (hp : 0 < p) ↦ by
            simp [hj, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp.ne')]
        · exact (Continuous.const_cpow continuous_ofReal (Or.inl hj)).continuousOn
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using continuousOn_const (c := (0 : ℂ))
      | @insert a s ha ih =>
          have hsum : ContinuousOn (fun p : ℝ ↦ z a ^ (p : ℂ) + ∑ j ∈ s, z j ^ (p : ℂ)) (Ioi 0) :=
            (hterm a).add ih
          simpa [Finset.sum_insert ha] using hsum
    have h_eq_Ioi : EqOn (fun p : ℝ ↦ complexPowerMean p z)
        (fun p : ℝ ↦ S p ^ ((1 / p : ℝ) : ℂ)) (Ioi 0) := fun p (hp : 0 < p) ↦
      complexPowerMean_of_ne_zero hp.ne' z
    have h_cont_Ioi : ContinuousWithinAt (fun p : ℝ ↦ S p ^ ((1 / p : ℝ) : ℂ)) (Ioc 0 1) p₀ :=
      tendsto_cpow_of_mem_closedUpperHalfPlane
        ((h_inner_cont p₀ hp₀_pos).mono_left (nhdsWithin_mono p₀ Ioc_subset_Ioi_self))
        (eventually_nhdsWithin_of_forall fun p hp ↦
          complexPowerMean_mem_closedUpperHalfPlane hp.1 hp.2 hz)
        (((Complex.continuous_ofReal.tendsto _).comp
          ((continuousAt_const.div continuousAt_id hp₀_pos.ne').tendsto)).mono_left
            nhdsWithin_le_nhds)
        (by simp only [Complex.ofReal_re]; exact one_div_pos.mpr hp₀_pos)
    have h_cont_Ioc : ContinuousWithinAt (fun p : ℝ ↦ complexPowerMean p z) (Ioc 0 1) p₀ :=
      h_cont_Ioi.congr_of_eventuallyEq
        (eventuallyEq_nhdsWithin_of_eqOn (h_eq_Ioi.mono Ioc_subset_Ioi_self))
        (h_eq_Ioi hp₀_pos)
    have h_eq_nhds : 𝓝[Icc (0 : ℝ) 1] p₀ = 𝓝[Ioc (0 : ℝ) 1] p₀ := by
      rw [← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hp₀_pos))]
      congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.le, h.2⟩⟩
    rwa [ContinuousWithinAt, h_eq_nhds]

private lemma norm_complexPowerMean_le_of_nonneg {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {z : Fin n → ℂ} (hz : ∀ j, z j ∈ closedUpperHalfPlane) :
    ‖complexPowerMean p z‖ ≤ (1 / (n : ℝ)) * ∑ j : Fin n, ‖z j‖ := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have h_tend : Tendsto (fun q : ℝ ↦ ‖complexPowerMean q z‖)
        (𝓝[>] 0) (𝓝 ‖complexPowerMean 0 z‖) :=
      (continuous_norm.tendsto _).comp (tendsto_complexPowerMean_nhdsWithin_zero hn hz)
    have h_ev : ∀ᶠ q : ℝ in 𝓝[>] 0,
        ‖complexPowerMean q z‖ ≤ (1 / (n : ℝ)) * ∑ j : Fin n, ‖z j‖ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
      exact norm_complexPowerMean_le hn hq.1 hq.2.le z
    exact le_of_tendsto h_tend h_ev
  · exact norm_complexPowerMean_le hn hp_pos hp1 z

private lemma integrable_complexPowerMean_of_mem_closedUpperHalfPlane
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {Z : Fin n → Ω → ℂ}
    (hZ_meas : ∀ j, Measurable (Z j)) (hZ_mem : ∀ j ω, Z j ω ∈ closedUpperHalfPlane)
    (hZ_int : ∀ j, Integrable (Z j) P) :
    Integrable (fun ω ↦ complexPowerMean p (fun j ↦ Z j ω)) P := by
  have hbound_int : Integrable (fun ω ↦ (1 / (n : ℝ)) * ∑ j : Fin n, ‖Z j ω‖) P :=
    (integrable_finset_sum_real Finset.univ fun j _ ↦ (hZ_int j).norm).const_mul _
  refine hbound_int.mono' ?_ (Eventually.of_forall fun ω ↦
    norm_complexPowerMean_le_of_nonneg hn hp0 hp1 (fun j ↦ hZ_mem j ω))
  by_cases hp : p = 0
  · subst hp
    rw [show (fun ω ↦ complexPowerMean 0 (fun j ↦ Z j ω)) =
        fun ω ↦ ∏ j : Fin n, Z j ω ^ ((1 / (n : ℝ) : ℝ) : ℂ) from
      funext fun ω ↦ complexPowerMean_zero _]
    exact (Finset.measurable_prod Finset.univ fun j _ ↦
      measurable_cpow_const (hZ_meas j) _).aestronglyMeasurable
  · rw [show (fun ω ↦ complexPowerMean p (fun j ↦ Z j ω)) =
        fun ω ↦ (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, Z j ω ^ (p : ℂ)) ^ ((1 / p : ℝ) : ℂ) from
      funext fun ω ↦ complexPowerMean_of_ne_zero hp _]
    exact (measurable_cpow_const
      ((Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_cpow_const (hZ_meas j) _).const_mul _) _).aestronglyMeasurable

/-- Theorem 3.4 (b) (`main.tex:469`, `thm:QAM-posi-upper`): for `n \ge 1` and
`\overline{\mathbb{H}}`-valued integrable random variables `Z_1, \dots, Z_n`, the expectation
`p \mapsto E\!\left[\left(\frac{1}{n} \sum_{j=1}^n Z_j^p\right)^{1/p}\right]` is continuous on
`[0, 1]`. -/
theorem continuousOn_expect_complexPowerMean_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_mem : ∀ j ω, Z j ω ∈ closedUpperHalfPlane) (hZ_int : ∀ j, Integrable (Z j) P) :
    ContinuousOn (fun p : ℝ ↦ ∫ ω, complexPowerMean p (fun j ↦ Z j ω) ∂P) (Icc 0 1) :=
  MeasureTheory.continuousOn_of_dominated
    (fun _ hp ↦ (integrable_complexPowerMean_of_mem_closedUpperHalfPlane
      hn hp.1 hp.2 hZ_meas hZ_mem hZ_int).aestronglyMeasurable)
    (fun _ hp ↦ Eventually.of_forall fun ω ↦
      norm_complexPowerMean_le_of_nonneg hn hp.1 hp.2 (fun j ↦ hZ_mem j ω))
    ((integrable_finset_sum_real Finset.univ fun j _ ↦ (hZ_int j).norm).const_mul _)
    (Eventually.of_forall fun ω ↦ continuousOn_complexPowerMean_pos hn (fun j ↦ hZ_mem j ω))

private lemma add_mem_closedUpperHalfPlane {z α : ℂ}
    (hz : z ∈ closedUpperHalfPlane) (hα : α ∈ closedUpperHalfPlane) :
    z + α ∈ closedUpperHalfPlane := by
  rw [mem_closedUpperHalfPlane_iff]
  exact add_nonneg (mem_closedUpperHalfPlane_iff.mp hz) (mem_closedUpperHalfPlane_iff.mp hα)

/-- Corollary 3.5 (integrability) (`main.tex:496-500`, `cor:QAM-posi-upper`): for `0 \le p \le 1`,
`n \ge 1`, `\alpha \in \overline{\mathbb{H}}`, and `\overline{\mathbb{H}}`-valued integrable
random variables `X_1, \dots, X_n`, the shifted power mean
`\left(\frac{1}{n} \sum_{j=1}^n (X_j + \alpha)^p\right)^{1/p}` is Bochner integrable. -/
theorem integrable_powerMean_shift
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {α : ℂ} (hα : α ∈ closedUpperHalfPlane) {X : Fin n → Ω → ℂ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_mem : ∀ j ω, X j ω ∈ closedUpperHalfPlane)
    (hX_int : ∀ j, Integrable (X j) P) :
    Integrable (fun ω ↦ complexPowerMean p (fun j ↦ X j ω + α)) P :=
  integrable_complexPowerMean_of_mem_closedUpperHalfPlane hn hp0 hp1
    (fun j ↦ (hX_meas j).add_const α)
    (fun j ω ↦ add_mem_closedUpperHalfPlane (hX_mem j ω) hα)
    (fun j ↦ (hX_int j).add (integrable_const α))

/-- Corollary 3.5 (fractional derivative) (`main.tex:496-502`, `cor:QAM-posi-upper`): for
`0 < p \le 1`, `n \ge 1`, `\alpha \in \overline{\mathbb{H}}`, and i.i.d.
`\overline{\mathbb{H}}`-valued random variables `X_1, \dots, X_n \in L^1`,
`\left.\frac{\partial^{1/p}}{\partial t^{1/p}} E\!\left[\exp\!\left(-i \frac{t}{n}
(X_1 + \alpha)^p\right)\right]^n\right|_{t=0} = (-i)^{1/p} E\!\left[\left(\frac{1}{n}
\sum_{j=1}^n (X_j + \alpha)^p\right)^{1/p}\right]`. -/
theorem leftFracDerivPos_powerMean_shift
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {α : ℂ} (hα : α ∈ closedUpperHalfPlane) {X : Fin n → Ω → ℂ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ j, IdentDistrib (X j) (X ⟨0, hn⟩) P P)
    (hX_mem : ∀ j ω, X j ω ∈ closedUpperHalfPlane) (hX_int : Integrable (X ⟨0, hn⟩) P) :
    leftFracDerivPos ((1 / p : ℝ) : ℂ)
        (fun t : ℝ ↦
          (∫ ω, Complex.exp (-I * ((t / (n : ℝ) : ℝ) : ℂ) *
            (X ⟨0, hn⟩ ω + α) ^ (p : ℂ)) ∂P) ^ n) =
      (-I : ℂ) ^ (1 / (p : ℂ)) * ∫ ω, complexPowerMean p (fun j ↦ X j ω + α) ∂P :=
  leftFracDerivPos_powerMean_closedUpperHalfPlane hn hp0 hp1 (Z := fun j ω ↦ X j ω + α)
    (fun j ↦ (hX_meas j).add_const α)
    (hX_indep.comp (fun _ z ↦ z + α) (fun _ ↦ measurable_id.add_const α))
    (fun j ↦ (hX_ident j).comp (measurable_id.add_const α))
    (fun j ω ↦ add_mem_closedUpperHalfPlane (hX_mem j ω) hα) (hX_int.add (integrable_const α))

/-- Corollary 3.5 (continuity) (`main.tex:503`, `cor:QAM-posi-upper`): for `n \ge 1`,
`\alpha \in \overline{\mathbb{H}}`, and `\overline{\mathbb{H}}`-valued integrable random
variables `X_1, \dots, X_n`, the expectation
`p \mapsto E\!\left[\left(\frac{1}{n} \sum_{j=1}^n (X_j + \alpha)^p\right)^{1/p}\right]` is
continuous on `[0, 1]`. -/
theorem continuousOn_expect_complexPowerMean_shift
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {α : ℂ} (hα : α ∈ closedUpperHalfPlane) {X : Fin n → Ω → ℂ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_mem : ∀ j ω, X j ω ∈ closedUpperHalfPlane)
    (hX_int : ∀ j, Integrable (X j) P) :
    ContinuousOn (fun p : ℝ ↦ ∫ ω, complexPowerMean p (fun j ↦ X j ω + α) ∂P) (Icc 0 1) :=
  continuousOn_expect_complexPowerMean_pos hn (fun j ↦ (hX_meas j).add_const α)
    (fun j ω ↦ add_mem_closedUpperHalfPlane (hX_mem j ω) hα)
    (fun j ↦ (hX_int j).add (integrable_const α))

end Papers.arxiv_2312_02698
