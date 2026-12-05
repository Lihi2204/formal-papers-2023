module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2310_03467.Defs
public import Papers.arxiv_2310_03467.SobolevEmbedding

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# 1D Periodic Sobolev Regularity and Classical Lifting (arXiv:2310.03467)

This module establishes the classical-to-Sobolev embedding of $C^1$/$C^2$ $L$-periodic functions
into `H1Per L`/`H2Per L`, parity invariance of even potential multiplication on
$L^2_{\mathrm{per}}$, and 1D elliptic regularity lifting weak $H^1$ Laplacian equations to strong
$H^2$ and classical $C^2$ ODE solutions.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

private theorem ne_neg_of_ne_zero_oneD {k : Fin 1 → ℤ} (hk : k ≠ 0) : k ≠ -k := fun h ↦
  hk (funext fun i ↦ eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))

private theorem mFourier_neg_toTorus1_re_im {L : ℝ} (k : Fin 1 → ℤ) (x : ℝ) :
    (mFourier (-k) (toTorus1 L x)).re = Real.cos (2 * Real.pi * (k 0 : ℝ) * x / L) ∧
    (mFourier (-k) (toTorus1 L x)).im = -Real.sin (2 * Real.pi * (k 0 : ℝ) * x / L) := by
  have hexp : 2 * ↑Real.pi * I * (-(↑(k 0) : ℂ) * ↑(x / L)) =
      (-(2 * Real.pi * (k 0 : ℝ) * x / L) : ℝ) * I := by push_cast; ring
  simp only [toTorus1_def, TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_one,
    Pi.neg_apply, Int.cast_neg, hexp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg, and_self]

/-- Cosine Fourier coefficient of a lifted $L$-periodic function as an interval integral. -/
theorem torusCosCoeff_liftPeriodicToTorus {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f L) (k : Fin 1 → ℤ) :
    torusCosCoeff (liftPeriodicToTorus L f hf_per) k =
      L⁻¹ * ∫ x in (0 : ℝ)..L, Real.cos (2 * Real.pi * (k 0 : ℝ) * x / L) * f x := by
  rw [torusCosCoeff_def]
  have hbox := integral_periodicBoxMeasure_eq_intervalIntegral hL
    (fun z ↦ (mFourier (-k) z).re • liftPeriodicToTorus L f hf_per z)
  rw [integral_periodicBoxMeasure_real hL.le, pow_one] at hbox
  have h1 : ∫ z, (mFourier (-k) z).re • liftPeriodicToTorus L f hf_per z =
      L⁻¹ * ∫ x in (0 : ℝ)..L, ((mFourier (-k) (toTorus1 L x)).re •
        liftPeriodicToTorus L f hf_per (toTorus1 L x)) := by
    rw [← hbox, inv_mul_cancel_left₀ hL.ne']
  rw [h1]
  congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [smul_eq_mul, (mFourier_neg_toTorus1_re_im k x).1, liftPeriodicToTorus_toTorus1 hL.ne']

/-- Sine Fourier coefficient of a lifted $L$-periodic function as an interval integral. -/
theorem torusSinCoeff_liftPeriodicToTorus {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f L) (k : Fin 1 → ℤ) :
    torusSinCoeff (liftPeriodicToTorus L f hf_per) k =
      L⁻¹ * ∫ x in (0 : ℝ)..L, (-Real.sin (2 * Real.pi * (k 0 : ℝ) * x / L)) * f x := by
  rw [torusSinCoeff_def]
  have hbox := integral_periodicBoxMeasure_eq_intervalIntegral hL
    (fun z ↦ (mFourier (-k) z).im • liftPeriodicToTorus L f hf_per z)
  rw [integral_periodicBoxMeasure_real hL.le, pow_one] at hbox
  have h1 : ∫ z, (mFourier (-k) z).im • liftPeriodicToTorus L f hf_per z =
      L⁻¹ * ∫ x in (0 : ℝ)..L, ((mFourier (-k) (toTorus1 L x)).im •
        liftPeriodicToTorus L f hf_per (toTorus1 L x)) := by
    rw [← hbox, inv_mul_cancel_left₀ hL.ne']
  rw [h1]
  congr 1
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [smul_eq_mul, (mFourier_neg_toTorus1_re_im k x).2, liftPeriodicToTorus_toTorus1 hL.ne']

private theorem torusCoeff_lift_deriv {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf_per : Function.Periodic f L) (k : Fin 1 → ℤ) :
    torusCosCoeff (liftPeriodicToTorus L (deriv f) hf_per.deriv) k =
      -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff (liftPeriodicToTorus L f hf_per) k ∧
    torusSinCoeff (liftPeriodicToTorus L (deriv f) hf_per.deriv) k =
      (2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff (liftPeriodicToTorus L f hf_per) k := by
  let ω : ℝ := 2 * Real.pi * (k 0 : ℝ) / L
  have harg (x : ℝ) : 2 * Real.pi * (k 0 : ℝ) * x / L = ω * x := by dsimp [ω]; ring
  have hωL : ω * L = (k 0 : ℝ) * (2 * Real.pi) := by dsimp [ω]; field_simp [hL.ne']
  have hcos_L : Real.cos (ω * L) = 1 := by
    rw [hωL]; simpa only [zero_add, Real.cos_zero] using Real.cos_add_int_mul_two_pi 0 (k 0)
  have hsin_L : Real.sin (ω * L) = 0 := by
    rw [hωL]; simpa only [zero_add, Real.sin_zero] using Real.sin_add_int_mul_two_pi 0 (k 0)
  have hf_diff : ∀ x, HasDerivAt f (deriv f x) x := fun x ↦
    (hf_c1.differentiable one_ne_zero x).hasDerivAt
  have hf'_int : IntervalIntegrable (deriv f) volume 0 L :=
    (hf_c1.continuous_deriv le_rfl).intervalIntegrable 0 L
  have hfL : f L = f 0 := by simpa using hf_per 0
  constructor
  · rw [torusCosCoeff_liftPeriodicToTorus hL, torusSinCoeff_liftPeriodicToTorus hL]
    simp_rw [harg]
    have hdu : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t ↦ Real.cos (ω * t)) (-ω * Real.sin (ω * x)) x := fun x _ ↦ by
      have h := (Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)
      simpa only [Function.comp_def, mul_one, one_mul, mul_neg, neg_mul, mul_comm ω] using h
    have hu' : IntervalIntegrable (fun t ↦ -ω * Real.sin (ω * t)) volume 0 L :=
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 L
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hdu (fun x _ ↦ hf_diff x) hu' hf'_int,
      hcos_L, mul_zero, Real.cos_zero, hfL, sub_self, zero_sub,
      show (∫ x in (0 : ℝ)..L, -ω * Real.sin (ω * x) * f x) =
        ω * ∫ x in (0 : ℝ)..L, (-Real.sin (ω * x)) * f x by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun x _ ↦ by ring]
    ring
  · rw [torusSinCoeff_liftPeriodicToTorus hL, torusCosCoeff_liftPeriodicToTorus hL]
    simp_rw [harg]
    have hdu : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t ↦ Real.sin (ω * t)) (ω * Real.cos (ω * x)) x := fun x _ ↦ by
      have h := (Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)
      simpa only [Function.comp_def, mul_one, one_mul, mul_comm ω] using h
    have hu' : IntervalIntegrable (fun t ↦ ω * Real.cos (ω * t)) volume 0 L :=
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 L
    rw [show (∫ x in (0 : ℝ)..L, (-Real.sin (ω * x)) * deriv f x) =
        -(∫ x in (0 : ℝ)..L, Real.sin (ω * x) * deriv f x) by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring,
      intervalIntegral.integral_mul_deriv_eq_deriv_mul hdu (fun x _ ↦ hf_diff x) hu' hf'_int,
      hsin_L, mul_zero, Real.sin_zero, zero_mul, zero_mul, sub_self, zero_sub, neg_neg,
      show (∫ x in (0 : ℝ)..L, ω * Real.cos (ω * x) * f x) =
        ω * ∫ x in (0 : ℝ)..L, Real.cos (ω * x) * f x by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun x _ ↦ by ring]
    ring

private def liftToL2 {L : ℝ} (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f L) : L2Per L :=
  ((continuous_liftPeriodicToTorus hf_cont hf_per).memLp_of_hasCompactSupport
    (.of_compactSpace _)).toLp (liftPeriodicToTorus L f hf_per)

private theorem liftToL2_coeFn {L : ℝ} (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f L) :
    (liftToL2 f hf_cont hf_per : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      liftPeriodicToTorus L f hf_per :=
  MemLp.coeFn_toLp _

private theorem torusCoeff_liftToL2 {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_per : Function.Periodic f L) (k : Fin 1 → ℤ) :
    torusCosCoeff (liftToL2 f hf_cont hf_per) k =
      torusCosCoeff (liftPeriodicToTorus L f hf_per) k ∧
    torusSinCoeff (liftToL2 f hf_cont hf_per) k =
      torusSinCoeff (liftPeriodicToTorus L f hf_per) k :=
  ⟨torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (liftToL2_coeFn f hf_cont hf_per)) k,
   torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 (liftToL2_coeFn f hf_cont hf_per)) k⟩

private theorem summable_torusCoeff_sq_L2 {L : ℝ} (hL : 0 < L) (u : L2Per L) :
    Summable fun k : Fin 1 → ℤ ↦ torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2 :=
  ((hasSum_norm_sq_periodicBoxMeasure hL u).summable.mul_left L⁻¹).congr fun k ↦ by
    rw [pow_one, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

/-- Embed a $C^1$ $L$-periodic function `f : ℝ → ℝ` into `H1Per L`. -/
def ofContDiffPeriodicH1 {L : ℝ} [hL : Fact (0 < L)] (f : ℝ → ℝ)
    (hf_c1 : ContDiff ℝ 1 f) (hf_per : Function.Periodic f L) : H1Per L :=
  ⟨liftToL2 f hf_c1.continuous hf_per, by
    rw [memPeriodicSobolev_iff]
    let u := liftToL2 f hf_c1.continuous hf_per
    let du := liftToL2 (deriv f) (hf_c1.continuous_deriv le_rfl) hf_per.deriv
    refine ((summable_torusCoeff_sq_L2 hL.out u).add
      (summable_torusCoeff_sq_L2 hL.out du)).congr fun k ↦ ?_
    obtain ⟨hcu, hsu⟩ := torusCoeff_liftToL2 hL.out f hf_c1.continuous hf_per k
    obtain ⟨hcdu, hsdu⟩ := torusCoeff_liftToL2 hL.out (deriv f)
      (hf_c1.continuous_deriv le_rfl) hf_per.deriv k
    obtain ⟨hdc, hds⟩ := torusCoeff_lift_deriv hL.out hf_c1 hf_per k
    rw [pow_one, hcdu, hsdu, hdc, hds, ← hcu, ← hsu, periodicFreqSq_def, Fin.sum_univ_one]; ring⟩

private theorem ofContDiffPeriodicH1_val {L : ℝ} [Fact (0 < L)] (f : ℝ → ℝ)
    (hf_c1 : ContDiff ℝ 1 f) (hf_per : Function.Periodic f L) :
    (ofContDiffPeriodicH1 f hf_c1 hf_per).val = liftToL2 f hf_c1.continuous hf_per := rfl

private theorem eval1D_eq_of_ae_lift {L : ℝ} [hL : Fact (0 < L)] (u : H1Per L)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f L)
    (hae : (u.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      liftPeriodicToTorus L f hf_per) : eval1D u = f := by
  have hae_vol : evalTorus u =ᵐ[volume] liftPeriodicToTorus L f hf_per :=
    (ae_periodicBoxMeasure_iff hL.out).1 ((evalTorus_ae_eq u).symm.trans hae)
  have heq : evalTorus u = liftPeriodicToTorus L f hf_per :=
    ((continuous_evalTorus u).ae_eq_iff_eq volume
      (continuous_liftPeriodicToTorus hf_cont hf_per)).1 hae_vol
  funext x
  rw [eval1D_eq_evalTorus, heq, liftPeriodicToTorus_toTorus1 hL.out.ne']

/-- Pointwise evaluation of `ofContDiffPeriodicH1` recovers `f` everywhere on `ℝ`. -/
theorem eval1D_ofContDiffPeriodicH1 {L : ℝ} [Fact (0 < L)] (f : ℝ → ℝ)
    (hf_c1 : ContDiff ℝ 1 f) (hf_per : Function.Periodic f L) :
    eval1D (ofContDiffPeriodicH1 f hf_c1 hf_per) = f :=
  eval1D_eq_of_ae_lift _ hf_c1.continuous hf_per (liftToL2_coeFn f hf_c1.continuous hf_per)

/-- The gradient energy of `ofContDiffPeriodicH1 f` equals $\int_0^L (f'(x))^2\,dx$. -/
theorem periodicGradEnergy_ofContDiffPeriodicH1 {L : ℝ} [hL : Fact (0 < L)] (f : ℝ → ℝ)
    (hf_c1 : ContDiff ℝ 1 f) (hf_per : Function.Periodic f L) :
    periodicGradEnergy 1 L (ofContDiffPeriodicH1 f hf_c1 hf_per) =
      ∫ x in (0 : ℝ)..L, (deriv f x) ^ 2 := by
  let u := ofContDiffPeriodicH1 f hf_c1 hf_per
  let du := liftToL2 (deriv f) (hf_c1.continuous_deriv le_rfl) hf_per.deriv
  have hsum_eq : periodicGradEnergy 1 L u = ‖du‖ ^ 2 := by
    refine (hasSum_periodicGradEnergy u).unique
      ((hasSum_norm_sq_periodicBoxMeasure hL.out du).congr_fun fun k ↦ ?_)
    obtain ⟨hcu, hsu⟩ := torusCoeff_liftToL2 hL.out f hf_c1.continuous hf_per k
    obtain ⟨hcdu, hsdu⟩ := torusCoeff_liftToL2 hL.out (deriv f)
      (hf_c1.continuous_deriv le_rfl) hf_per.deriv k
    obtain ⟨hdc, hds⟩ := torusCoeff_lift_deriv hL.out hf_c1 hf_per k
    dsimp [u]
    rw [ofContDiffPeriodicH1_val, hcdu, hsdu, hdc, hds, ← hcu, ← hsu, periodicFreqSq_def,
      Fin.sum_univ_one]
    ring
  rw [hsum_eq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun z : UnitAddTorus (Fin 1) ↦ ⟪(du : UnitAddTorus (Fin 1) → ℝ) z,
      (du : UnitAddTorus (Fin 1) → ℝ) z⟫_ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun z ↦ (liftPeriodicToTorus L (deriv f) hf_per.deriv z) ^ 2 := by
    filter_upwards [liftToL2_coeFn (deriv f) (hf_c1.continuous_deriv le_rfl) hf_per.deriv] with z hz
    rw [hz]; simp only [RCLike.inner_apply, conj_trivial, sq]
  rw [integral_congr_ae hae, integral_periodicBoxMeasure_eq_intervalIntegral hL.out]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [liftPeriodicToTorus_toTorus1 hL.out.ne']

/-- Embed a $C^2$ $L$-periodic function `f : ℝ → ℝ` into `H2Per L`. -/
def ofContDiffPeriodicH2 {L : ℝ} [hL : Fact (0 < L)] (f : ℝ → ℝ)
    (hf_c2 : ContDiff ℝ 2 f) (hf_per : Function.Periodic f L) : H2Per L :=
  let hf_c1 : ContDiff ℝ 1 f := hf_c2.of_le one_le_two
  let hf'_c1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf_c2).2.2
  let u := liftToL2 f hf_c2.continuous hf_per
  let d2u := liftToL2 (deriv (deriv f)) (hf'_c1.continuous_deriv le_rfl) hf_per.deriv.deriv
  ⟨u, by
    rw [memPeriodicSobolev_iff]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L 2 k).le (by positivity))
      (fun k ↦ ?_) (((summable_torusCoeff_sq_L2 hL.out u).add
        (summable_torusCoeff_sq_L2 hL.out d2u)).mul_left 2)
    obtain ⟨hcu, hsu⟩ := torusCoeff_liftToL2 hL.out f hf_c2.continuous hf_per k
    obtain ⟨hc2, hs2⟩ := torusCoeff_liftToL2 hL.out (deriv (deriv f))
      (hf'_c1.continuous_deriv le_rfl) hf_per.deriv.deriv k
    obtain ⟨hc1, hs1⟩ := torusCoeff_lift_deriv hL.out hf_c1 hf_per k
    obtain ⟨hcc, hss⟩ := torusCoeff_lift_deriv hL.out hf'_c1 hf_per.deriv k
    have hlap : periodicFreqSq L k ^ 2 * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2) =
        torusCosCoeff d2u k ^ 2 + torusSinCoeff d2u k ^ 2 := by
      rw [hc2, hs2, hcc, hss, hc1, hs1, ← hcu, ← hsu, periodicFreqSq_def, Fin.sum_univ_one]; ring
    have hsq_le : (1 + periodicFreqSq L k) ^ 2 ≤ 2 * (1 + periodicFreqSq L k ^ 2) := by
      nlinarith [sq_nonneg (1 - periodicFreqSq L k)]
    calc (1 + periodicFreqSq L k) ^ 2 * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)
        ≤ 2 * (1 + periodicFreqSq L k ^ 2) * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2) :=
          mul_le_mul_of_nonneg_right hsq_le (by positivity)
      _ = 2 * ((torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2) +
            (torusCosCoeff d2u k ^ 2 + torusSinCoeff d2u k ^ 2)) := by rw [← hlap]; ring⟩

private theorem ofContDiffPeriodicH2_val {L : ℝ} [Fact (0 < L)] (f : ℝ → ℝ)
    (hf_c2 : ContDiff ℝ 2 f) (hf_per : Function.Periodic f L) :
    (ofContDiffPeriodicH2 f hf_c2 hf_per).val = liftToL2 f hf_c2.continuous hf_per := rfl

/-- Compatibility of `ofContDiffPeriodicH2` with `ofContDiffPeriodicH1` under `toLower`. -/
theorem toLower_ofContDiffPeriodicH2 {L : ℝ} [Fact (0 < L)] (f : ℝ → ℝ)
    (hf_c2 : ContDiff ℝ 2 f) (hf_per : Function.Periodic f L) :
    PeriodicSobolev.toLower (by omega) (ofContDiffPeriodicH2 f hf_c2 hf_per) =
      ofContDiffPeriodicH1 f (hf_c2.of_le one_le_two) hf_per :=
  PeriodicSobolev.ext (by rw [PeriodicSobolev.val_toLower]; rfl)

/-- Pointwise evaluation of `ofContDiffPeriodicH2` recovers `f` everywhere on `ℝ`. -/
theorem eval1D_ofContDiffPeriodicH2 {L : ℝ} [Fact (0 < L)] (f : ℝ → ℝ)
    (hf_c2 : ContDiff ℝ 2 f) (hf_per : Function.Periodic f L) :
    eval1D (PeriodicSobolev.toLower (by omega) (ofContDiffPeriodicH2 f hf_c2 hf_per)) = f := by
  rw [toLower_ofContDiffPeriodicH2]
  exact eval1D_ofContDiffPeriodicH1 f (hf_c2.of_le one_le_two) hf_per

/-- For a $C^2$ $L$-periodic function `f`, `-toL2 (periodicLaplacianL 1 L 0 u)` agrees a.e.
with the torus lift of `-f''`. -/
theorem neg_periodicLaplacianL_ofContDiffPeriodicH2_ae_eq {L : ℝ} [hL : Fact (0 < L)]
    (f : ℝ → ℝ) (hf_c2 : ContDiff ℝ 2 f) (hf_per : Function.Periodic f L) :
    ((-(PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 (ofContDiffPeriodicH2 f hf_c2 hf_per))) :
        L2Per L) : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      liftPeriodicToTorus L (fun x ↦ -deriv (deriv f) x) (fun x ↦ by
        dsimp only; rw [hf_per.deriv.deriv x]) := by
  have hLpos : 0 < L := hL.out
  let hf_c1 : ContDiff ℝ 1 f := hf_c2.of_le one_le_two
  let hf'_c1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf_c2).2.2
  have hneg_per : Function.Periodic (fun x ↦ -deriv (deriv f) x) L := fun x ↦ by
    dsimp only; rw [hf_per.deriv.deriv x]
  let negd2 := liftToL2 (fun x ↦ -deriv (deriv f) x) (hf'_c1.continuous_deriv le_rfl).neg hneg_per
  have heq : -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0
      (ofContDiffPeriodicH2 f hf_c2 hf_per)) = negd2 := by
    refine eq_of_torusCoeff_eq_periodic hLpos (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_neg_periodic hLpos, PeriodicSobolev.toL2_apply,
        torusCosCoeff_periodicLaplacianL, neg_neg, ofContDiffPeriodicH2_val,
        (torusCoeff_liftToL2 hLpos _ _ hneg_per k).1,
        (torusCoeff_liftToL2 hLpos f hf_c2.continuous hf_per k).1]
      have hneg_c : torusCosCoeff (liftPeriodicToTorus L (fun x ↦ -deriv (deriv f) x) hneg_per) k =
          -torusCosCoeff (liftPeriodicToTorus L (deriv (deriv f)) hf_per.deriv.deriv) k := by
        rw [torusCosCoeff_liftPeriodicToTorus hLpos, torusCosCoeff_liftPeriodicToTorus hLpos,
          show (∫ x in (0 : ℝ)..L,
              Real.cos (2 * Real.pi * (k 0 : ℝ) * x / L) * -deriv (deriv f) x) =
            -(∫ x in (0 : ℝ)..L,
              Real.cos (2 * Real.pi * (k 0 : ℝ) * x / L) * deriv (deriv f) x) by
              rw [← intervalIntegral.integral_neg]
              exact intervalIntegral.integral_congr fun x _ ↦ by ring]
        ring
      obtain ⟨_, hs1⟩ := torusCoeff_lift_deriv hLpos hf_c1 hf_per k
      obtain ⟨hcc, _⟩ := torusCoeff_lift_deriv hLpos hf'_c1 hf_per.deriv k
      rw [hneg_c, hcc, hs1, periodicFreqSq_def, Fin.sum_univ_one]; ring
    · rw [torusSinCoeff_neg_periodic hLpos, PeriodicSobolev.toL2_apply,
        torusSinCoeff_periodicLaplacianL, neg_neg, ofContDiffPeriodicH2_val,
        (torusCoeff_liftToL2 hLpos _ _ hneg_per k).2,
        (torusCoeff_liftToL2 hLpos f hf_c2.continuous hf_per k).2]
      have hneg_s : torusSinCoeff (liftPeriodicToTorus L (fun x ↦ -deriv (deriv f) x) hneg_per) k =
          -torusSinCoeff (liftPeriodicToTorus L (deriv (deriv f)) hf_per.deriv.deriv) k := by
        rw [torusSinCoeff_liftPeriodicToTorus hLpos, torusSinCoeff_liftPeriodicToTorus hLpos,
          show (∫ x in (0 : ℝ)..L,
              (-Real.sin (2 * Real.pi * (k 0 : ℝ) * x / L)) * -deriv (deriv f) x) =
            -(∫ x in (0 : ℝ)..L,
              (-Real.sin (2 * Real.pi * (k 0 : ℝ) * x / L)) * deriv (deriv f) x) by
              rw [← intervalIntegral.integral_neg]
              exact intervalIntegral.integral_congr fun x _ ↦ by ring]
        ring
      obtain ⟨hc1, _⟩ := torusCoeff_lift_deriv hLpos hf_c1 hf_per k
      obtain ⟨_, hss⟩ := torusCoeff_lift_deriv hLpos hf'_c1 hf_per.deriv k
      rw [hneg_s, hss, hc1, periodicFreqSq_def, Fin.sum_univ_one]; ring
  rw [heq]; exact liftToL2_coeFn _ (hf'_c1.continuous_deriv le_rfl).neg hneg_per

private theorem intervalIntegral_odd_periodic_eq_zero {L : ℝ} {h : ℝ → ℝ}
    (hper : Function.Periodic h L) (hodd : ∀ x, h (-x) = -h x) :
    ∫ x in (0 : ℝ)..L, h x = 0 := by
  have h1 : ∫ x in (-L)..(0 : ℝ), h x = ∫ x in (0 : ℝ)..L, h x := by
    simpa only [neg_add_cancel, zero_add] using hper.intervalIntegral_add_eq (-L) 0
  have hcomp := intervalIntegral.integral_comp_neg (a := -L) (b := (0 : ℝ)) h
  rw [neg_zero, neg_neg] at hcomp
  have hneg : (∫ x in (-L)..(0 : ℝ), h (-x)) = -(∫ x in (-L)..(0 : ℝ), h x) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ hodd x
  linarith

private theorem torusSinCoeff_lift_eq_zero_of_even {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f L) (heven : ∀ x, f (-x) = f x) (k : Fin 1 → ℤ) :
    torusSinCoeff (liftPeriodicToTorus L f hf_per) k = 0 := by
  rw [torusSinCoeff_liftPeriodicToTorus hL, intervalIntegral_odd_periodic_eq_zero (L := L)
    (fun x ↦ by
      have harg : 2 * Real.pi * (k 0 : ℝ) * (x + L) / L =
          2 * Real.pi * (k 0 : ℝ) * x / L + (k 0 : ℝ) * (2 * Real.pi) := by
        field_simp [hL.ne']
      rw [harg, Real.sin_add_int_mul_two_pi, hf_per x])
    (fun x ↦ by
      rw [show 2 * Real.pi * (k 0 : ℝ) * (-x) / L = -(2 * Real.pi * (k 0 : ℝ) * x / L) by ring,
        Real.sin_neg, heven x]; ring), mul_zero]

private theorem torusCosCoeff_lift_eq_zero_of_odd {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f L) (hodd : ∀ x, f (-x) = -f x) (k : Fin 1 → ℤ) :
    torusCosCoeff (liftPeriodicToTorus L f hf_per) k = 0 := by
  rw [torusCosCoeff_liftPeriodicToTorus hL, intervalIntegral_odd_periodic_eq_zero (L := L)
    (fun x ↦ by
      have harg : 2 * Real.pi * (k 0 : ℝ) * (x + L) / L =
          2 * Real.pi * (k 0 : ℝ) * x / L + (k 0 : ℝ) * (2 * Real.pi) := by
        field_simp [hL.ne']
      rw [harg, Real.cos_add_int_mul_two_pi, hf_per x])
    (fun x ↦ by
      rw [show 2 * Real.pi * (k 0 : ℝ) * (-x) / L = -(2 * Real.pi * (k 0 : ℝ) * x / L) by ring,
        Real.cos_neg, hodd x]; ring), mul_zero]

/-- An even $C^1$ $L$-periodic function embeds into the even subspace (`IsEvenL2`). -/
theorem isEvenL2_of_even_contDiff {L : ℝ} [hL : Fact (0 < L)] {f : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf_per : Function.Periodic f L) (heven : ∀ x, f (-x) = f x) :
    IsEvenL2 (ofContDiffPeriodicH1 f hf_c1 hf_per).val := by
  rw [isEvenL2_def]; intro k
  rw [ofContDiffPeriodicH1_val, (torusCoeff_liftToL2 hL.out f hf_c1.continuous hf_per k).2]
  exact torusSinCoeff_lift_eq_zero_of_even hL.out hf_per heven k

/-- An odd $C^1$ $L$-periodic function embeds into the odd subspace (`IsOddL2`). -/
theorem isOddL2_of_odd_contDiff {L : ℝ} [hL : Fact (0 < L)] {f : ℝ → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) (hf_per : Function.Periodic f L) (hodd : ∀ x, f (-x) = -f x) :
    IsOddL2 (ofContDiffPeriodicH1 f hf_c1 hf_per).val := by
  rw [isOddL2_def]; intro k
  rw [ofContDiffPeriodicH1_val, (torusCoeff_liftToL2 hL.out f hf_c1.continuous hf_per k).1]
  exact torusCosCoeff_lift_eq_zero_of_odd hL.out hf_per hodd k

private theorem continuous_torusCoeffs_L2 {L : ℝ} (hL : 0 < L) (k : Fin 1 → ℤ) :
    Continuous (fun w : L2Per L ↦ torusCosCoeff w k) ∧
    Continuous (fun w : L2Per L ↦ torusSinCoeff w k) := by
  refine ⟨?_, ?_⟩
  · let φ : L2Per L →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ torusCosCoeff w k
        map_add' := fun w₁ w₂ ↦ torusCosCoeff_add_periodic hL w₁ w₂ k
        map_smul' := fun c w ↦ by
          rw [RingHom.id_apply, smul_eq_mul, torusCosCoeff_smul_periodic hL] }
    exact (φ.mkContinuous (Real.sqrt L)⁻¹ fun w ↦ by
      rw [Real.norm_eq_abs, inv_mul_eq_div]
      exact (abs_torusCoeff_le_norm_div_sqrt hL w k).1).continuous
  · let φ : L2Per L →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ torusSinCoeff w k
        map_add' := fun w₁ w₂ ↦ torusSinCoeff_add_periodic hL w₁ w₂ k
        map_smul' := fun c w ↦ by
          rw [RingHom.id_apply, smul_eq_mul, torusSinCoeff_smul_periodic hL] }
    exact (φ.mkContinuous (Real.sqrt L)⁻¹ fun w ↦ by
      rw [Real.norm_eq_abs, inv_mul_eq_div]
      exact (abs_torusCoeff_le_norm_div_sqrt hL w k).2).continuous

/-- `evenL2Submodule L` is a closed subspace of `L2Per L`. -/
theorem isClosed_evenL2Submodule (L : ℝ) [hL : Fact (0 < L)] :
    IsClosed (evenL2Submodule L : Set (L2Per L)) := by
  rw [show (evenL2Submodule L : Set (L2Per L)) =
      ⋂ k : Fin 1 → ℤ, { w : L2Per L | torusSinCoeff w k = 0 } by
    ext w; simp [mem_evenL2Submodule_iff, isEvenL2_def]]
  exact isClosed_iInter fun k ↦ isClosed_eq (continuous_torusCoeffs_L2 hL.out k).2 continuous_const

/-- `evenL2Submodule L` is a complete Hilbert space. -/
instance instCompleteSpaceEvenL2Submodule (L : ℝ) [Fact (0 < L)] :
    CompleteSpace (evenL2Submodule L) :=
  (isClosed_evenL2Submodule L).completeSpace_coe

/-- `oddL2Submodule L` is a closed subspace of `L2Per L`. -/
theorem isClosed_oddL2Submodule (L : ℝ) [hL : Fact (0 < L)] :
    IsClosed (oddL2Submodule L : Set (L2Per L)) := by
  rw [show (oddL2Submodule L : Set (L2Per L)) =
      ⋂ k : Fin 1 → ℤ, { w : L2Per L | torusCosCoeff w k = 0 } by
    ext w; simp [mem_oddL2Submodule_iff, isOddL2_def]]
  exact isClosed_iInter fun k ↦ isClosed_eq (continuous_torusCoeffs_L2 hL.out k).1 continuous_const

/-- `oddL2Submodule L` is a complete Hilbert space. -/
instance instCompleteSpaceOddL2Submodule (L : ℝ) [Fact (0 < L)] :
    CompleteSpace (oddL2Submodule L) :=
  (isClosed_oddL2Submodule L).completeSpace_coe

private theorem mulPotentialCLM_ae_lift_prod {L : ℝ} [hL : Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (w : H1Per L) :
    (mulPotentialCLM L q hq_cont hq_per w.val : UnitAddTorus (Fin 1) → ℝ)
      =ᵐ[periodicBoxMeasure 1 L]
      liftPeriodicToTorus L (fun x ↦ q x * eval1D w x)
        (hq_per.mul (eval1D_periodic hL.out.ne' w)) := by
  filter_upwards [mulPotentialCLM_coeFn hq_cont hq_per w.val, evalTorus_ae_eq w] with z hqz hwz
  rw [hqz, hwz]
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (z 0)
  have hz : z = toTorus1 L (L * a) := funext fun i ↦ by
    rw [Subsingleton.elim i 0, toTorus1_def, mul_div_cancel_left₀ a hL.out.ne', ha]
  rw [hz, liftPeriodicToTorus_toTorus1 hL.out.ne', ← eval1D_eq_evalTorus]
  exact (liftPeriodicToTorus_toTorus1 hL.out.ne' (fun x ↦ q x * eval1D w x) _ (L * a)).symm

/-- Every finite Fourier frequency truncation of an $L^2_{\mathrm{per}}$ function belongs to
$H^1_{\mathrm{per}}(\mathbb{T}_L)$. -/
theorem memH1_freqTrunc_L2 {L : ℝ} [hL : Fact (0 < L)]
    (u0 : PeriodicSobolev 1 L 0) (S : Finset (Fin 1 → ℤ)) :
    MemPeriodicSobolev L 1 (PeriodicSobolev.freqTrunc S u0).val := by
  rw [memPeriodicSobolev_iff]
  refine summable_of_ne_finset_zero (s := S ∪ S.image Neg.neg) fun k hk ↦ ?_
  rw [PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.torusSinCoeff_freqTrunc]; simp [hk]

private theorem tendsto_mulPotential_freqTrunc {L : ℝ} [hL : Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (u : L2Per L) :
    Tendsto (fun S : Finset (Fin 1 → ℤ) ↦
        mulPotentialCLM L q hq_cont hq_per
          (PeriodicSobolev.freqTrunc S ⟨u, memPeriodicSobolev_zero_order hL.out u⟩).val)
      atTop (𝓝 (mulPotentialCLM L q hq_cont hq_per u)) := by
  let u0 : PeriodicSobolev 1 L 0 := ⟨u, memPeriodicSobolev_zero_order hL.out u⟩
  have h := ((mulPotentialCLM L q hq_cont hq_per).continuous.tendsto (PeriodicSobolev.toL2 u0)).comp
    (((PeriodicSobolev.toL2 (d := 1) (L := L) (m := 0)).continuous.tendsto u0).comp
      (PeriodicSobolev.tendsto_freqTrunc u0))
  simpa only [Function.comp_def, PeriodicSobolev.toL2_apply] using h

/-- Multiplication by an even continuous $L$-periodic potential preserves `evenL2Submodule L`. -/
theorem mulPotentialCLM_maps_even {L : ℝ} [hL : Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    (hq_even : ∀ x, q (-x) = q x) {u : L2Per L} (hu : u ∈ evenL2Submodule L) :
    mulPotentialCLM L q hq_cont hq_per u ∈ evenL2Submodule L := by
  let u0 : PeriodicSobolev 1 L 0 := ⟨u, memPeriodicSobolev_zero_order hL.out u⟩
  refine (isClosed_evenL2Submodule L).mem_of_tendsto
    (tendsto_mulPotential_freqTrunc hq_cont hq_per u) (Filter.Eventually.of_forall fun S ↦ ?_)
  let w : H1Per L := ⟨(PeriodicSobolev.freqTrunc S u0).val, memH1_freqTrunc_L2 u0 S⟩
  have hw_even : IsEvenL2 w.val := by
    rw [isEvenL2_def]; intro k
    change torusSinCoeff (PeriodicSobolev.freqTrunc S u0).val k = 0
    rw [PeriodicSobolev.torusSinCoeff_freqTrunc]
    split_ifs
    · exact (isEvenL2_def u).1 ((mem_evenL2Submodule_iff u).1 hu) k
    · rfl
  rw [SetLike.mem_coe, mem_evenL2Submodule_iff, isEvenL2_def]; intro k
  change torusSinCoeff (mulPotentialCLM L q hq_cont hq_per w.val) k = 0
  rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1
    (mulPotentialCLM_ae_lift_prod hq_cont hq_per w))]
  exact torusSinCoeff_lift_eq_zero_of_even hL.out _ (fun x ↦ by
    rw [hq_even x, eval1D_even_of_isEvenL2 hw_even x]) k

/-- Multiplication by an even continuous $L$-periodic potential preserves `oddL2Submodule L`. -/
theorem mulPotentialCLM_maps_odd {L : ℝ} [hL : Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    (hq_even : ∀ x, q (-x) = q x) {u : L2Per L} (hu : u ∈ oddL2Submodule L) :
    mulPotentialCLM L q hq_cont hq_per u ∈ oddL2Submodule L := by
  let u0 : PeriodicSobolev 1 L 0 := ⟨u, memPeriodicSobolev_zero_order hL.out u⟩
  refine (isClosed_oddL2Submodule L).mem_of_tendsto
    (tendsto_mulPotential_freqTrunc hq_cont hq_per u) (Filter.Eventually.of_forall fun S ↦ ?_)
  let w : H1Per L := ⟨(PeriodicSobolev.freqTrunc S u0).val, memH1_freqTrunc_L2 u0 S⟩
  have hw_odd : IsOddL2 w.val := by
    rw [isOddL2_def]; intro k
    change torusCosCoeff (PeriodicSobolev.freqTrunc S u0).val k = 0
    rw [PeriodicSobolev.torusCosCoeff_freqTrunc]
    split_ifs
    · exact (isOddL2_def u).1 ((mem_oddL2Submodule_iff u).1 hu) k
    · rfl
  rw [SetLike.mem_coe, mem_oddL2Submodule_iff, isOddL2_def]; intro k
  change torusCosCoeff (mulPotentialCLM L q hq_cont hq_per w.val) k = 0
  rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1
    (mulPotentialCLM_ae_lift_prod hq_cont hq_per w))]
  exact torusCosCoeff_lift_eq_zero_of_odd hL.out _ (fun x ↦ by
    rw [hq_even x, eval1D_odd_of_isOddL2 hw_odd x]; ring) k

/-! ### 3. 1D Elliptic Regularity, Hill Forms, and Discrete Spectral Resolution -/

private def cosModeH1 {L : ℝ} [Fact (0 < L)] (k : Fin 1 → ℤ) : H1Per L :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun j ↦ if j = k ∨ j = -k then 1 else 0) (fun _ ↦ 0)
    (fun j ↦ by
      have h : (-j = k ∨ -j = -k) ↔ (j = k ∨ j = -k) := by
        constructor <;> rintro (h | h)
        · exact Or.inr (neg_eq_iff_eq_neg.1 h)
        · exact Or.inl (neg_inj.1 h)
        · exact Or.inr (by rw [h])
        · exact Or.inl (by rw [h, neg_neg])
      simp only [h])
    (fun _ ↦ by simp)
    (summable_of_ne_finset_zero (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [hj.1, hj.2])

private def sinModeH1 {L : ℝ} [Fact (0 < L)] (k : Fin 1 → ℤ) : H1Per L :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun _ ↦ 0) (fun j ↦ if k = 0 then 0 else if j = k then 1 else if j = -k then -1 else 0)
    (fun _ ↦ rfl)
    (fun j ↦ by
      by_cases hk : k = 0
      · simp [hk]
      · have hne := ne_neg_of_ne_zero_oneD hk
        by_cases hjk : j = k
        · subst hjk; simp [hk, hne.symm]
        · by_cases hjnk : j = -k
          · subst hjnk; simp [hk, hjk]
          · have h1 : -j ≠ k := fun h ↦ hjnk (neg_eq_iff_eq_neg.1 h)
            have h2 : -j ≠ -k := fun h ↦ hjk (neg_inj.1 h)
            simp [hk, hjk, hjnk, h1, h2])
    (summable_of_ne_finset_zero (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      by_cases hk : k = 0 <;> simp [hk, hj.1, hj.2])

private theorem cosModeH1_mem_even {L : ℝ} [Fact (0 < L)] (k : Fin 1 → ℤ) :
    cosModeH1 (L := L) k ∈ evenSubmodule L 1 := by
  rw [mem_evenSubmodule_iff, isEvenL2_def]; intro j
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ j

private theorem sinModeH1_mem_odd {L : ℝ} [Fact (0 < L)] (k : Fin 1 → ℤ) :
    sinModeH1 (L := L) k ∈ oddSubmodule L 1 := by
  rw [mem_oddSubmodule_iff, isOddL2_def]; intro j
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ j

private theorem coeff_eq_of_test_cosMode {L : ℝ} [hL : Fact (0 < L)] {u : H1Per L} {f : L2Per L}
    (k : Fin 1 → ℤ)
    (htest : periodicGradInner 1 L u (cosModeH1 k) = ⟪f, PeriodicSobolev.toL2 (cosModeH1 k)⟫_ℝ) :
    periodicFreqSq L k * torusCosCoeff u.val k = torusCosCoeff f k := by
  have hLpos : 0 < L := hL.out
  have hgrad' : periodicGradInner 1 L u (cosModeH1 k) =
      if k = 0 then 0 else 2 * L * periodicFreqSq L k * torusCosCoeff u.val k := by
    rw [periodicGradInner_def, tsum_eq_sum (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [cosModeH1, hj.1, hj.2]]
    by_cases hk : k = 0
    · subst hk; simp [cosModeH1]
    · rw [Finset.sum_pair (ne_neg_of_ne_zero_oneD hk)]
      simp [cosModeH1, hk, torusCosCoeff_neg, periodicFreqSq_neg]; ring
  have hL2 : ⟪f, PeriodicSobolev.toL2 (cosModeH1 k)⟫_ℝ =
      if k = 0 then L * torusCosCoeff f 0 else 2 * L * torusCosCoeff f k := by
    rw [PeriodicSobolev.toL2_apply, ← (hasSum_inner_periodicBoxMeasure hLpos f _).tsum_eq,
      tsum_eq_sum (s := {k, -k}) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [cosModeH1, hj.1, hj.2]]
    by_cases hk : k = 0
    · subst hk; simp [cosModeH1]
    · rw [Finset.sum_pair (ne_neg_of_ne_zero_oneD hk)]
      simp [cosModeH1, hk, torusCosCoeff_neg]; ring
  rw [hgrad', hL2] at htest
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, periodicFreqSq_zero, zero_mul] at htest ⊢
    exact ((mul_eq_zero.1 htest.symm).resolve_left hLpos.ne').symm
  · simp only [hk, ↓reduceIte] at htest
    apply mul_left_cancel₀ (show (2 * L : ℝ) ≠ 0 by positivity); linarith

private theorem coeff_eq_of_test_sinMode {L : ℝ} [hL : Fact (0 < L)] {u : H1Per L} {f : L2Per L}
    (k : Fin 1 → ℤ)
    (htest : periodicGradInner 1 L u (sinModeH1 k) = ⟪f, PeriodicSobolev.toL2 (sinModeH1 k)⟫_ℝ) :
    periodicFreqSq L k * torusSinCoeff u.val k = torusSinCoeff f k := by
  by_cases hk : k = 0
  · subst hk; simp [torusSinCoeff_zero]
  · have hLpos : 0 < L := hL.out
    have hne := ne_neg_of_ne_zero_oneD hk
    have hgrad : periodicGradInner 1 L u (sinModeH1 k) =
        2 * L * periodicFreqSq L k * torusSinCoeff u.val k := by
      rw [periodicGradInner_def, tsum_eq_sum (s := {k, -k}) fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [sinModeH1, hk, hj.1, hj.2], Finset.sum_pair hne]
      simp [sinModeH1, hk, torusSinCoeff_neg, periodicFreqSq_neg]; ring
    have hL2 : ⟪f, PeriodicSobolev.toL2 (sinModeH1 k)⟫_ℝ = 2 * L * torusSinCoeff f k := by
      rw [PeriodicSobolev.toL2_apply, ← (hasSum_inner_periodicBoxMeasure hLpos f _).tsum_eq,
        tsum_eq_sum (s := {k, -k}) fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [sinModeH1, hk, hj.1, hj.2], Finset.sum_pair hne]
      simp [sinModeH1, hk, torusSinCoeff_neg]; ring
    rw [hgrad, hL2] at htest
    apply mul_left_cancel₀ (show (2 * L : ℝ) ≠ 0 by positivity); linarith

private theorem exists_H2_of_coeff_eq {L : ℝ} [hL : Fact (0 < L)] {u : H1Per L} {f : L2Per L}
    (hcos : ∀ k : Fin 1 → ℤ, periodicFreqSq L k * torusCosCoeff u.val k = torusCosCoeff f k)
    (hsin : ∀ k : Fin 1 → ℤ, periodicFreqSq L k * torusSinCoeff u.val k = torusSinCoeff f k) :
    ∃ u2 : H2Per L, PeriodicSobolev.toLower (by omega) u2 = u ∧
      -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 u2) = f := by
  have hLpos : 0 < L := hL.out
  have hmem : MemPeriodicSobolev L 2 u.val := by
    rw [memPeriodicSobolev_iff]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L 2 k).le (by positivity))
      (fun k ↦ ?_) (((summable_torusCoeff_sq_L2 hLpos u.val).add
        (summable_torusCoeff_sq_L2 hLpos f)).mul_left 2)
    have hsq_le : (1 + periodicFreqSq L k) ^ 2 ≤ 2 * (1 + periodicFreqSq L k ^ 2) := by
      nlinarith [sq_nonneg (1 - periodicFreqSq L k)]
    calc (1 + periodicFreqSq L k) ^ 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
        ≤ 2 * (1 + periodicFreqSq L k ^ 2) *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
          mul_le_mul_of_nonneg_right hsq_le (by positivity)
      _ = 2 * ((torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) +
            (torusCosCoeff f k ^ 2 + torusSinCoeff f k ^ 2)) := by
          rw [← hcos k, ← hsin k]; ring
  refine ⟨⟨u.val, hmem⟩, PeriodicSobolev.ext (by rw [PeriodicSobolev.val_toLower]),
    eq_of_torusCoeff_eq_periodic hLpos
    (fun k ↦ by
      rw [torusCosCoeff_neg_periodic hLpos, PeriodicSobolev.toL2_apply,
        torusCosCoeff_periodicLaplacianL, neg_neg]; exact hcos k)
    (fun k ↦ by
      rw [torusSinCoeff_neg_periodic hLpos, PeriodicSobolev.toL2_apply,
        torusSinCoeff_periodicLaplacianL, neg_neg]; exact hsin k)⟩

/-- 1D elliptic regularity: every $H^1_{\mathrm{per}}$ weak solution of $-\partial_x^2 u = f$
with $f \in L^2_{\mathrm{per}}$ lies in $H^2_{\mathrm{per}}$ and solves the equation strongly. -/
theorem exists_H2_of_weak_laplacian {L : ℝ} [Fact (0 < L)] {u : H1Per L} {f : L2Per L}
    (hweak : ∀ v : H1Per L, periodicGradInner 1 L u v = ⟪f, PeriodicSobolev.toL2 v⟫_ℝ) :
    ∃ u2 : H2Per L, PeriodicSobolev.toLower (by omega) u2 = u ∧
      -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 u2) = f :=
  exists_H2_of_coeff_eq (fun k ↦ coeff_eq_of_test_cosMode k (hweak (cosModeH1 k)))
    (fun k ↦ coeff_eq_of_test_sinMode k (hweak (sinModeH1 k)))

/-- Even 1D elliptic regularity: an even $H^1_{\mathrm{per}}$ weak solution tested against even
functions lifts to an even $H^2_{\mathrm{per}}$ strong solution. -/
theorem exists_H2_even_of_weak_laplacian_even {L : ℝ} [Fact (0 < L)] {u : H1Per L} {f : L2Per L}
    (hu : IsEvenL2 u.val) (hf : IsEvenL2 f)
    (hweak : ∀ v : H1Per L, v ∈ evenSubmodule L 1 →
      periodicGradInner 1 L u v = ⟪f, PeriodicSobolev.toL2 v⟫_ℝ) :
    ∃ u2 : H2Per L, u2 ∈ evenSubmodule L 2 ∧ PeriodicSobolev.toLower (by omega) u2 = u ∧
      -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 u2) = f := by
  obtain ⟨u2, hlo, hlap⟩ := exists_H2_of_coeff_eq
    (fun k ↦ coeff_eq_of_test_cosMode k (hweak (cosModeH1 k) (cosModeH1_mem_even k)))
    (fun k ↦ by rw [(isEvenL2_def u.val).1 hu k, (isEvenL2_def f).1 hf k, mul_zero])
  have hval : u2.val = u.val := by rw [← PeriodicSobolev.val_toLower (by omega : 1 ≤ 2) u2, hlo]
  exact ⟨u2, by rw [mem_evenSubmodule_iff, hval]; exact hu, hlo, hlap⟩

/-- Odd 1D elliptic regularity: an odd $H^1_{\mathrm{per}}$ weak solution tested against odd
functions lifts to an odd $H^2_{\mathrm{per}}$ strong solution. -/
theorem exists_H2_odd_of_weak_laplacian_odd {L : ℝ} [Fact (0 < L)] {u : H1Per L} {f : L2Per L}
    (hu : IsOddL2 u.val) (hf : IsOddL2 f)
    (hweak : ∀ v : H1Per L, v ∈ oddSubmodule L 1 →
      periodicGradInner 1 L u v = ⟪f, PeriodicSobolev.toL2 v⟫_ℝ) :
    ∃ u2 : H2Per L, u2 ∈ oddSubmodule L 2 ∧ PeriodicSobolev.toLower (by omega) u2 = u ∧
      -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 u2) = f := by
  obtain ⟨u2, hlo, hlap⟩ := exists_H2_of_coeff_eq
    (fun k ↦ by rw [(isOddL2_def u.val).1 hu k, (isOddL2_def f).1 hf k, mul_zero])
    (fun k ↦ coeff_eq_of_test_sinMode k (hweak (sinModeH1 k) (sinModeH1_mem_odd k)))
  have hval : u2.val = u.val := by rw [← PeriodicSobolev.val_toLower (by omega : 1 ≤ 2) u2, hlo]
  exact ⟨u2, by rw [mem_oddSubmodule_iff, hval]; exact hu, hlo, hlap⟩

/-- Classical $C^2$ bootstrap: if $u \in H^2_{\mathrm{per}}(\mathbb{T}_L)$ satisfies
$-\partial_x^2 u = F$ a.e. for continuous $L$-periodic $F$, then `eval1D u` is $C^2$ on `ℝ` and
solves $-u''(x) = F(x)$ everywhere. -/
theorem contDiff_two_of_H2_laplacian_eq_cont {L : ℝ} [hL : Fact (0 < L)]
    (u2 : H2Per L) {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_per : Function.Periodic F L)
    (hEq : ((-(PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 u2)) : L2Per L) :
        UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      liftPeriodicToTorus L F hF_per) :
    ContDiff ℝ 2 (eval1D (PeriodicSobolev.toLower (by omega) u2)) ∧
    ∀ x : ℝ, -(deriv (deriv (eval1D (PeriodicSobolev.toLower (by omega) u2))) x) = F x := by
  have hLpos : 0 < L := hL.out
  have hcoeff_c (k : Fin 1 → ℤ) :
      periodicFreqSq L k * torusCosCoeff u2.val k =
        torusCosCoeff (liftPeriodicToTorus L F hF_per) k := by
    have h1 := torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hLpos).1 hEq) k
    rwa [torusCosCoeff_neg_periodic hLpos, PeriodicSobolev.toL2_apply,
      torusCosCoeff_periodicLaplacianL, neg_neg] at h1
  have hcoeff_s (k : Fin 1 → ℤ) :
      periodicFreqSq L k * torusSinCoeff u2.val k =
        torusSinCoeff (liftPeriodicToTorus L F hF_per) k := by
    have h1 := torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hLpos).1 hEq) k
    rwa [torusSinCoeff_neg_periodic hLpos, PeriodicSobolev.toL2_apply,
      torusSinCoeff_periodicLaplacianL, neg_neg] at h1
  have hF_int0 : ∫ x in (0 : ℝ)..L, F x = 0 := by
    have h0 := hcoeff_c 0
    rw [periodicFreqSq_zero, zero_mul, torusCosCoeff_liftPeriodicToTorus hLpos] at h0
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
      one_mul] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left (inv_ne_zero hLpos.ne')
  let g₀ : ℝ → ℝ := fun x ↦ -(∫ t in (0 : ℝ)..x, F t)
  have hg₀_d (x : ℝ) : HasDerivAt g₀ (-F x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 x)
      (hF_cont.stronglyMeasurableAtFilter _ _) hF_cont.continuousAt).neg
  have hg₀_per : Function.Periodic g₀ L := fun x ↦ by
    dsimp [g₀]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) 0 x)
      (hF_cont.intervalIntegrable (μ := volume) x (x + L))
    have hpi : ∫ t in x..(x + L), F t = ∫ t in (0 : ℝ)..L, F t := by
      simpa only [zero_add] using hF_per.intervalIntegral_add_eq x 0
    rw [← hadd, hpi, hF_int0, add_zero]
  have hg₀_cont : Continuous g₀ := continuous_iff_continuousAt.2 fun x ↦ (hg₀_d x).continuousAt
  let c₁ : ℝ := -(L⁻¹ * ∫ t in (0 : ℝ)..L, g₀ t)
  let g : ℝ → ℝ := fun x ↦ g₀ x + c₁
  have hg_d (x : ℝ) : HasDerivAt g (-F x) x := by
    simpa only [add_zero] using (hg₀_d x).fun_add (hasDerivAt_const x c₁)
  have hg_per : Function.Periodic g L := fun x ↦ by dsimp [g]; rw [hg₀_per x]
  have hg_c1 : ContDiff ℝ 1 g := contDiff_one_iff_deriv.2 ⟨fun x ↦ (hg_d x).differentiableAt,
    by rw [show deriv g = fun x ↦ -F x from funext fun x ↦ (hg_d x).deriv]; exact hF_cont.neg⟩
  have hg_int0 : ∫ x in (0 : ℝ)..L, g x = 0 := by
    dsimp [g, c₁]
    rw [intervalIntegral.integral_add (hg₀_cont.intervalIntegrable 0 L)
      (continuous_const.intervalIntegrable 0 L), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    have hmul : L * -(L⁻¹ * ∫ t in (0 : ℝ)..L, g₀ t) = -(∫ t in (0 : ℝ)..L, g₀ t) := by
      field_simp [hLpos.ne']
    linarith
  let w₀ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  have hw₀_d (x : ℝ) : HasDerivAt w₀ (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg_c1.continuous.intervalIntegrable 0 x)
      (hg_c1.continuous.stronglyMeasurableAtFilter _ _) hg_c1.continuous.continuousAt
  have hw₀_per : Function.Periodic w₀ L := fun x ↦ by
    dsimp [w₀]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_c1.continuous.intervalIntegrable (μ := volume) 0 x)
      (hg_c1.continuous.intervalIntegrable (μ := volume) x (x + L))
    have hpi : ∫ t in x..(x + L), g t = ∫ t in (0 : ℝ)..L, g t := by
      simpa only [zero_add] using hg_per.intervalIntegral_add_eq x 0
    rw [← hadd, hpi, hg_int0, add_zero]
  have hw₀_cont : Continuous w₀ := continuous_iff_continuousAt.2 fun x ↦ (hw₀_d x).continuousAt
  let c₂ : ℝ := torusCosCoeff u2.val 0 - L⁻¹ * ∫ t in (0 : ℝ)..L, w₀ t
  let w : ℝ → ℝ := fun x ↦ w₀ x + c₂
  have hw_d (x : ℝ) : HasDerivAt w (g x) x := by
    simpa only [add_zero] using (hw₀_d x).fun_add (hasDerivAt_const x c₂)
  have hw_per : Function.Periodic w L := fun x ↦ by dsimp [w]; rw [hw₀_per x]
  have hw_deq : deriv w = g := funext fun x ↦ (hw_d x).deriv
  have hw_c2 : ContDiff ℝ 2 w := (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).2
    ⟨fun x ↦ (hw_d x).differentiableAt, by simp, by rwa [hw_deq]⟩
  have hw_ode (x : ℝ) : -(deriv (deriv w) x) = F x := by rw [hw_deq, (hg_d x).deriv, neg_neg]
  let w2 : H2Per L := ofContDiffPeriodicH2 w hw_c2 hw_per
  have hlift_eq : liftPeriodicToTorus L (fun x ↦ -deriv (deriv w) x)
      (fun x ↦ by dsimp only; rw [hw_per.deriv.deriv x]) = liftPeriodicToTorus L F hF_per := by
    funext z; obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (z 0)
    have hz : z = toTorus1 L (L * a) := funext fun i ↦ by
      rw [Subsingleton.elim i 0, toTorus1_def, mul_div_cancel_left₀ a hLpos.ne', ha]
    rw [hz, liftPeriodicToTorus_toTorus1 hLpos.ne']
    exact (liftPeriodicToTorus_toTorus1 hLpos.ne' _ _ (L * a)).trans (hw_ode (L * a))
  have hw2_eq_u2 : w2 = u2 := by
    refine PeriodicSobolev.ext (eq_of_torusCoeff_eq_periodic hLpos (fun k ↦ ?_) (fun k ↦ ?_))
    · by_cases hk : k = 0
      · subst hk
        rw [show w2.val = liftToL2 w hw_c2.continuous hw_per from rfl,
          (torusCoeff_liftToL2 hLpos w hw_c2.continuous hw_per 0).1,
          torusCosCoeff_liftPeriodicToTorus hLpos]
        simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
          one_mul, w]
        rw [intervalIntegral.integral_add (hw₀_cont.intervalIntegrable 0 L)
          (continuous_const.intervalIntegrable 0 L), intervalIntegral.integral_const, sub_zero,
          smul_eq_mul]
        dsimp [c₂]; field_simp [hLpos.ne']; ring
      · have hw_c := torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hLpos).1
          (neg_periodicLaplacianL_ofContDiffPeriodicH2_ae_eq w hw_c2 hw_per)) k
        rw [torusCosCoeff_neg_periodic hLpos, PeriodicSobolev.toL2_apply,
          torusCosCoeff_periodicLaplacianL, neg_neg, hlift_eq, ← hcoeff_c k] at hw_c
        exact mul_left_cancel₀ (periodicFreqSq_pos_of_ne_zero hLpos.ne' hk).ne' hw_c
    · by_cases hk : k = 0
      · subst hk; simp [torusSinCoeff_zero]
      · have hw_s := torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hLpos).1
          (neg_periodicLaplacianL_ofContDiffPeriodicH2_ae_eq w hw_c2 hw_per)) k
        rw [torusSinCoeff_neg_periodic hLpos, PeriodicSobolev.toL2_apply,
          torusSinCoeff_periodicLaplacianL, neg_neg, hlift_eq, ← hcoeff_s k] at hw_s
        exact mul_left_cancel₀ (periodicFreqSq_pos_of_ne_zero hLpos.ne' hk).ne' hw_s
  have heval_eq : eval1D (PeriodicSobolev.toLower (by omega) u2) = w := by
    rw [← hw2_eq_u2]; exact eval1D_ofContDiffPeriodicH2 w hw_c2 hw_per
  rw [heval_eq]
  exact ⟨hw_c2, hw_ode⟩

end Papers.arxiv_2310_03467

end
