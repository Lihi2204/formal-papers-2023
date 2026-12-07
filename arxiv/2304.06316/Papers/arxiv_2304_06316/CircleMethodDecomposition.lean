module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.BesselIntegrals
public import Papers.arxiv_2304_06316.FareyArcs
public import Papers.arxiv_2304_06316.ModularTransform

import Papers.arxiv_2304_06316.ParameterBounds
import Papers.arxiv_2304_06316.Transformation

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Circle-Method Farey Decomposition for $k$-Crank Root Coefficients

This module defines the Farey-dissection decomposition of the root-of-unity Fourier coefficient
$A_k(a/c; n)$ (`kCrankRootCoeff`) into its main modified-Bessel sums ($\Sigma_1$ and $\Sigma_2$
leading terms) and six remainder pieces ($S_2$, $T_{\mathrm{err}}$, $S_{1\mathrm{err}}$,
$S_{2\mathrm{err}}$, $\hat{S}_{1\mathrm{err}}$, $\hat{S}_{2\mathrm{err}}$) from Proposition 3.2
and Section 4 of `main.tex` (`arXiv:2304.06316v1`) under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».crankCircleIntegrand`,
  `Papers.«arxiv-2304.06316».chordMainIntegrand`
- `Papers.«arxiv-2304.06316».sigmaOnePrefactor`, `Papers.«arxiv-2304.06316».sigmaTwoBranchKernel`,
  `Papers.«arxiv-2304.06316».sigmaTwoErrIntegrand`
- `Papers.«arxiv-2304.06316».rootSigmaOneMain`, `Papers.«arxiv-2304.06316».rootSigmaTwoMain`,
  `Papers.«arxiv-2304.06316».crankS2`, `Papers.«arxiv-2304.06316».crankTerr`,
  `Papers.«arxiv-2304.06316».crankS1Tail`, `Papers.«arxiv-2304.06316».crankS2Tail`,
  `Papers.«arxiv-2304.06316».crankHatS1Err`, `Papers.«arxiv-2304.06316».crankHatS2Err`
- `Papers.«arxiv-2304.06316».kCrankRootCoeff_eq_decomp`,
  `Papers.«arxiv-2304.06316».rootSigmaOneMain_eq_besselSum`,
  `Papers.«arxiv-2304.06316».rootSigmaTwoMain_eq_besselSum`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Cauchy circle integral and Farey dissection (`L528–555`):
    `crankCircleIntegrand`, `continuous_crankCircleIntegrand`, `periodic_crankCircleIntegrand`.
  - $\Sigma_1$ and $\Sigma_2$ decompositions (`L556–763`, `L1058–1070`):
    `rootSigmaOneMain`, `rootSigmaTwoMain`, `crankS2`, `crankTerr`, `crankS1Tail`,
    `crankS2Tail`, `crankHatS1Err`, `crankHatS2Err`, `kCrankRootCoeff_eq_decomp`.

-/

public section

namespace Papers.arxiv_2304_06316

open Complex Filter Finset MeasureTheory Set
open scoped BigOperators Nat Real Topology

/-! ### 1. Circle Integrand, Chord Integrand, and Farey Continuity -/

/-- Circle-method integrand `C_k(e^{2π i r}; e^{-2π/n + 2π i t}) e^{2π - 2π i n t}` (`L531`). -/
noncomputable def crankCircleIntegrand (k : ℕ) (r : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  kCrankGenSeries k (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)))
    (Complex.exp (-2 * Real.pi / (n : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))) *
    Complex.exp (2 * Real.pi - 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))

/-- Definitional unfolding of `crankCircleIntegrand`. -/
theorem crankCircleIntegrand_def (k : ℕ) (r : ℝ) (n : ℕ) (t : ℝ) :
    crankCircleIntegrand k r n t =
      kCrankGenSeries k (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)))
        (Complex.exp (-2 * Real.pi / (n : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))) *
        Complex.exp (2 * Real.pi - 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by rfl

/-- Chord integrand `z^{k/2 - 1} exp(2π/p * (z(n - k/24) + t/z))` with `z = chordZ p n Φ`
(`L738`). -/
noncomputable def chordMainIntegrand (k p n : ℕ) (t Φ : ℝ) : ℂ :=
  chordZ p n Φ ^ ((k : ℂ) / 2 - 1) *
    Complex.exp (2 * Real.pi / (p : ℂ) *
      (chordZ p n Φ * ((n : ℂ) - (k : ℂ) / 24) + (t : ℂ) / chordZ p n Φ))

/-- Definitional unfolding of `chordMainIntegrand`. -/
theorem chordMainIntegrand_def (k p n : ℕ) (t Φ : ℝ) :
    chordMainIntegrand k p n t Φ =
      chordZ p n Φ ^ ((k : ℂ) / 2 - 1) *
        Complex.exp (2 * Real.pi / (p : ℂ) *
          (chordZ p n Φ * ((n : ℂ) - (k : ℂ) / 24) + (t : ℂ) / chordZ p n Φ)) := by rfl

/-- Integral of `chordMainIntegrand k p n t` over `[-1/(pN), 1/(pN)]` is `chordBesselIntegral`. -/
theorem integral_chordMainIntegrand_eq (k p n N : ℕ) (t : ℝ) :
    ∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..(1 / ((p : ℝ) * (N : ℝ))),
        chordMainIntegrand k p n t Φ =
      chordBesselIntegral k p n N t := by
  rw [chordBesselIntegral_def]
  refine intervalIntegral.integral_congr fun Φ _ ↦ ?_
  rw [chordMainIntegrand_def, chordZ_def]

/-- Continuity of `crankCircleIntegrand k r n` on `ℝ` for `n ≥ 1`. -/
theorem continuous_crankCircleIntegrand (k : ℕ) (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Continuous (crankCircleIntegrand k r n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))
  have hx_norm : ‖x‖ = 1 := by
    dsimp [x]
    rw [show 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  let q_fn : ℝ → ℂ := fun t ↦
    Complex.exp (-2 * Real.pi / (n : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))
  have hq_norm : ∀ t : ℝ, ‖q_fn t‖ < 1 := fun t ↦ by
    have hre : (-2 * (Real.pi : ℂ) / (n : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)).re =
        -2 * Real.pi / (n : ℝ) := by
      rw [show -2 * (Real.pi : ℂ) / (n : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ) =
          (((-2 * Real.pi / (n : ℝ) : ℝ) : ℂ)) + (((2 * Real.pi * t : ℝ) : ℂ)) * Complex.I by
        push_cast; ring]
      simp
    rw [Complex.norm_exp, hre, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hn_pos
  have hxq_norm : ∀ t : ℝ, ‖x * q_fn t‖ < 1 := fun t ↦ by
    rw [norm_mul, hx_norm, one_mul]; exact hq_norm t
  have hxinv_norm : ∀ t : ℝ, ‖x⁻¹ * q_fn t‖ < 1 := fun t ↦ by
    rw [norm_mul, norm_inv, hx_norm, inv_one, one_mul]; exact hq_norm t
  have hP_diff : DifferentiableOn ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf z z)
      (Metric.ball 0 1) := by
    have htprod := TauCeti.differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball
      differentiableOn_id (fun z hz ↦ by rwa [Metric.mem_ball, dist_zero_right] at hz)
      differentiableOn_id
    refine ((differentiableOn_const 1).sub differentiableOn_id |>.mul htprod).congr fun z _ ↦ ?_
    rw [TauCeti.qPochhammerInf_def]; simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
  have hP_diff_x : DifferentiableOn ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf (x * z) z)
      (Metric.ball 0 1) := by
    have htprod := TauCeti.differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball
      differentiableOn_id (fun z hz ↦ by rwa [Metric.mem_ball, dist_zero_right] at hz)
      (differentiableOn_id.const_mul x)
    refine (((differentiableOn_const 1).sub (differentiableOn_id.const_mul x)).mul htprod).congr
      fun z _ ↦ ?_
    rw [TauCeti.qPochhammerInf_def]
    simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
  have hP_diff_xi : DifferentiableOn ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf (x⁻¹ * z) z)
      (Metric.ball 0 1) := by
    have htprod := TauCeti.differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball
      differentiableOn_id (fun z hz ↦ by rwa [Metric.mem_ball, dist_zero_right] at hz)
      (differentiableOn_id.const_mul x⁻¹)
    refine (((differentiableOn_const 1).sub (differentiableOn_id.const_mul x⁻¹)).mul htprod).congr
      fun z _ ↦ ?_
    rw [TauCeti.qPochhammerInf_def]
    simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
  have hcont_P : Continuous (fun t : ℝ ↦ TauCeti.qPochhammerInf (q_fn t) (q_fn t)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hP_diff.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds
        (by rw [Metric.mem_ball, dist_zero_right]; exact hq_norm t))).comp
      (by fun_prop : Continuous q_fn).continuousAt
  have hcont_Px : Continuous (fun t : ℝ ↦ TauCeti.qPochhammerInf (x * q_fn t) (q_fn t)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hP_diff_x.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds
        (by rw [Metric.mem_ball, dist_zero_right]; exact hq_norm t))).comp
      (by fun_prop : Continuous q_fn).continuousAt
  have hcont_Pxi : Continuous (fun t : ℝ ↦ TauCeti.qPochhammerInf (x⁻¹ * q_fn t) (q_fn t)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hP_diff_xi.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds
        (by rw [Metric.mem_ball, dist_zero_right]; exact hq_norm t))).comp
      (by fun_prop : Continuous q_fn).continuousAt
  have hP0 : ∀ t : ℝ, TauCeti.qPochhammerInf (q_fn t) (q_fn t) ≠ 0 := fun t ↦
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hq_norm t) (hq_norm t)
  have hden0 : ∀ t : ℝ,
      TauCeti.qPochhammerInf (x * q_fn t) (q_fn t) *
        TauCeti.qPochhammerInf (x⁻¹ * q_fn t) (q_fn t) ≠ 0 := fun t ↦
    mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hq_norm t) (hxq_norm t))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hq_norm t) (hxinv_norm t))
  have hnum_cont : Continuous (fun t : ℝ ↦
      TauCeti.qPochhammerInf (q_fn t) (q_fn t) ^ (2 - (k : ℤ))) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hcont_P.continuousAt).zpow₀ (2 - (k : ℤ)) (Or.inl (hP0 t))
  have hC_cont : Continuous (fun t : ℝ ↦ kCrankGenSeries k x (q_fn t)) := by
    simp_rw [kCrankGenSeries_def]
    exact hnum_cont.div (hcont_Px.mul hcont_Pxi) hden0
  exact hC_cont.mul (by fun_prop)

/-- Unit periodicity of `crankCircleIntegrand k r n`. -/
theorem periodic_crankCircleIntegrand (k : ℕ) (r : ℝ) (n : ℕ) :
    Function.Periodic (crankCircleIntegrand k r n) 1 := fun t ↦ by
  dsimp only [crankCircleIntegrand]
  have hq : Complex.exp (-2 * Real.pi / (n : ℂ) + 2 * Real.pi * Complex.I * ((t + 1 : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi / (n : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)) := by
    rw [show -2 * Real.pi / (n : ℂ) + 2 * Real.pi * Complex.I * ((t + 1 : ℝ) : ℂ) =
        (-2 * Real.pi / (n : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)) +
          ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hw : Complex.exp (2 * Real.pi - 2 * Real.pi * Complex.I * (n : ℂ) * ((t + 1 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi - 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := by
    rw [show 2 * Real.pi - 2 * Real.pi * Complex.I * (n : ℂ) * ((t + 1 : ℝ) : ℂ) =
        (2 * Real.pi - 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) +
          ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hq, hw]

/-- Continuity of `chordMainIntegrand k p n t` on `ℝ` for `1 ≤ p` and `1 ≤ n`. -/
theorem continuous_chordMainIntegrand (k p n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) (t : ℝ) :
    Continuous (chordMainIntegrand k p n t) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_cont : Continuous (fun Φ : ℝ ↦ chordZ p n Φ) := by
    simp_rw [chordZ_def]
    exact continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  refine continuous_iff_continuousAt.mpr fun Φ ↦ ?_
  have hz_re : 0 < (chordZ p n Φ).re := by rw [chordZ_re]; positivity
  rw [show chordMainIntegrand k p n t = fun u : ℝ ↦
      chordZ p n u ^ ((k : ℂ) / 2 - 1) *
        Complex.exp (2 * Real.pi / (p : ℂ) *
          (chordZ p n u * ((n : ℂ) - (k : ℂ) / 24) + (t : ℂ) / chordZ p n u)) from rfl]
  exact (ContinuousAt.cpow hz_cont.continuousAt continuousAt_const (Or.inl hz_re)).mul
    (ContinuousAt.cexp (continuousAt_const.mul
      ((hz_cont.mul continuous_const).continuousAt.add
        (continuousAt_const.div hz_cont.continuousAt (chordZ_ne_zero hp hn Φ)))))

/-! ### 2. Farey-Chord Kernels and Explicit Decomposition Terms -/

/-- $\Sigma_1$ residue-level prefactor (`c ∣ p`) multiplying the chord integral for `h` mod `p`. -/
noncomputable def sigmaOnePrefactor (k a c p h n : ℕ) : ℂ :=
  let h' : ℤ := modNegInv (h : ℤ) p
  Complex.I * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
    (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + 1) *
    (dedekindOmega (h : ℤ) p ^ k /
      (Real.sin (Real.pi * (a : ℝ) * (h' : ℝ) / (c : ℝ)) : ℂ)) *
    Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
      (h' : ℂ) / (c : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * ((-(n : ℤ) : ℂ) * (h : ℂ)))

/-- Definitional unfolding of `sigmaOnePrefactor`. -/
theorem sigmaOnePrefactor_def (k a c p h n : ℕ) :
    sigmaOnePrefactor k a c p h n =
      Complex.I * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
        (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + 1) *
        (dedekindOmega (h : ℤ) p ^ k /
          (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * ((-(n : ℤ) : ℂ) * (h : ℂ))) := by rfl

/-- Sum of `sigmaOnePrefactor` over `coprimeResidues p` equals `Complex.I * sumB a c p k (-n) 0`.
-/
theorem sum_sigmaOnePrefactor_eq (k a c p n : ℕ) :
    ∑ h ∈ coprimeResidues p, sigmaOnePrefactor k a c p h n =
      Complex.I * sumB (a : ℤ) c p k (-n) 0 := by
  rw [sumB_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [sigmaOnePrefactor_def]
  simp only [Int.cast_neg, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
  ring

/-- $\Sigma_2$ branch kernel `2 sin(π a/c) (-1)^{ap+l} ω_{h,p}^k exp(2πi/p (-n h + m h'))`. -/
noncomputable def sigmaTwoBranchKernel (k a c p h n : ℕ) (m : ℤ) : ℂ :=
  2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
    (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + paramL (a : ℤ) p c) *
    dedekindOmega (h : ℤ) p ^ k *
    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
      ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))

/-- Definitional unfolding of `sigmaTwoBranchKernel`. -/
theorem sigmaTwoBranchKernel_def (k a c p h n : ℕ) (m : ℤ) :
    sigmaTwoBranchKernel k a c p h n m =
      2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
        (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + paramL (a : ℤ) p c) *
        dedekindOmega (h : ℤ) p ^ k *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) := by rfl

/-- Sum of `sigmaTwoBranchKernel` over `coprimeResidues p` equals
`2 * sin(π a/c) * sumD a c p k (-n) m`. -/
theorem sum_sigmaTwoBranchKernel_eq (k a c p n : ℕ) (m : ℤ) :
    ∑ h ∈ coprimeResidues p, sigmaTwoBranchKernel k a c p h n m =
      2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * sumD (a : ℤ) c p k (-n) m := by
  rw [sumD_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [sigmaTwoBranchKernel_def]
  simp only [Int.cast_neg, Int.cast_natCast]
  ring

/-- Non-principal remainder integrand in $\Sigma_2$ (`c ∤ p`), equal to the Farey integrand minus
all positive-`δ^±` main-branch terms. -/
noncomputable def sigmaTwoErrIntegrand (k a c p h n : ℕ) (Φ : ℝ) : ℂ :=
  crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ) -
    ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
        sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
          chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ) +
     (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
        sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
          chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ))

/-- Definitional unfolding of `sigmaTwoErrIntegrand`. -/
theorem sigmaTwoErrIntegrand_def (k a c p h n : ℕ) (Φ : ℝ) :
    sigmaTwoErrIntegrand k a c p h n Φ =
      crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ) -
        ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
            sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
              chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ) +
         (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
            sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
              chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ)) := by rfl

/-- Leading $\Sigma_1$ modified-Bessel sum in Proposition 3.2 (`L521`). -/
noncomputable def rootSigmaOneMain (k a c n : ℕ) : ℂ :=
  Complex.I * ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p),
    sumB (a : ℤ) c p k (-n) 0 * mainBesselTerm k p n ((k : ℝ) / 24)

/-- Definitional unfolding of `rootSigmaOneMain`. -/
theorem rootSigmaOneMain_def (k a c n : ℕ) :
    rootSigmaOneMain k a c n =
      Complex.I * ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p),
        sumB (a : ℤ) c p k (-n) 0 * mainBesselTerm k p n ((k : ℝ) / 24) := by rfl

/-- Leading $\Sigma_2$ modified-Bessel sum in Proposition 3.2 (`L521–523`). -/
noncomputable def rootSigmaTwoMain (k a c n : ℕ) : ℂ :=
  2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
    ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p),
      ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
          sumD (a : ℤ) c p k (-n) (mPlus (a : ℤ) c p r) *
            mainBesselTerm k p n (deltaPlus (a : ℤ) c p r k)) +
       (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
          sumD (a : ℤ) c p k (-n) (mMinus (a : ℤ) c p r) *
            mainBesselTerm k p n (deltaMinus (a : ℤ) c p r k)))

/-- Definitional unfolding of `rootSigmaTwoMain`. -/
theorem rootSigmaTwoMain_def (k a c n : ℕ) :
    rootSigmaTwoMain k a c n =
      2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
        ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p),
          ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
              sumD (a : ℤ) c p k (-n) (mPlus (a : ℤ) c p r) *
                mainBesselTerm k p n (deltaPlus (a : ℤ) c p r k)) +
           (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
              sumD (a : ℤ) c p k (-n) (mMinus (a : ℤ) c p r) *
                mainBesselTerm k p n (deltaMinus (a : ℤ) c p r k))) := by rfl

/-- Small-arc contour error $\hat{S}_{1\mathrm{err}}$ from $\Sigma_1$ (`L745`, `L1127`). -/
noncomputable def crankHatS1Err (k a c n : ℕ) : ℂ :=
  Complex.I * ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p),
    sumB (a : ℤ) c p k (-n) 0 * chordBesselError k p n (Nat.sqrt n) ((k : ℝ) / 24)

/-- Definitional unfolding of `crankHatS1Err`. -/
theorem crankHatS1Err_def (k a c n : ℕ) :
    crankHatS1Err k a c n =
      Complex.I * ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p),
        sumB (a : ℤ) c p k (-n) 0 * chordBesselError k p n (Nat.sqrt n) ((k : ℝ) / 24) := by
  rfl

/-- Small-arc contour error $\hat{S}_{2\mathrm{err}}$ from $\Sigma_2$ (`L745`, `L1131`). -/
noncomputable def crankHatS2Err (k a c n : ℕ) : ℂ :=
  2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
    ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p),
      ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
          sumD (a : ℤ) c p k (-n) (mPlus (a : ℤ) c p r) *
            chordBesselError k p n (Nat.sqrt n) (deltaPlus (a : ℤ) c p r k)) +
       (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
          sumD (a : ℤ) c p k (-n) (mMinus (a : ℤ) c p r) *
            chordBesselError k p n (Nat.sqrt n) (deltaMinus (a : ℤ) c p r k)))

/-- Definitional unfolding of `crankHatS2Err`. -/
theorem crankHatS2Err_def (k a c n : ℕ) :
    crankHatS2Err k a c n =
      2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
        ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p),
          ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
              sumD (a : ℤ) c p k (-n) (mPlus (a : ℤ) c p r) *
                chordBesselError k p n (Nat.sqrt n) (deltaPlus (a : ℤ) c p r k)) +
           (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
              sumD (a : ℤ) c p k (-n) (mMinus (a : ℤ) c p r) *
                chordBesselError k p n (Nat.sqrt n) (deltaMinus (a : ℤ) c p r k))) := by rfl

/-- Symmetric Farey-tail error term $S_{1\mathrm{err}} = -(S_{12} + S_{13})$ (`L655`, `L1058`). -/
noncomputable def crankS1Tail (k a c n : ℕ) : ℂ :=
  let N : ℕ := Nat.sqrt n;
  -∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
    ∑ h ∈ coprimeResidues p,
      sigmaOnePrefactor k a c p h n *
        ((∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
            (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
          chordMainIntegrand k p n ((k : ℝ) / 24) Φ) +
         (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
            (1 / ((p : ℝ) * (N : ℝ))),
          chordMainIntegrand k p n ((k : ℝ) / 24) Φ))

/-- Definitional unfolding of `crankS1Tail`. -/
theorem crankS1Tail_def (k a c n : ℕ) :
    crankS1Tail k a c n =
      let N : ℕ := Nat.sqrt n;
      -∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
        ∑ h ∈ coprimeResidues p,
          sigmaOnePrefactor k a c p h n *
            ((∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
                (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
              chordMainIntegrand k p n ((k : ℝ) / 24) Φ) +
             (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
                (1 / ((p : ℝ) * (N : ℝ))),
              chordMainIntegrand k p n ((k : ℝ) / 24) Φ)) := by rfl

/-- Symmetric Farey-tail error term $S_{2\mathrm{err}}$ from $\Sigma_2$ (`L1066`). -/
noncomputable def crankS2Tail (k a c n : ℕ) : ℂ :=
  let N : ℕ := Nat.sqrt n;
  -∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
    ∑ h ∈ coprimeResidues p,
      ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
          sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
            ((∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
                (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
              chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ) +
             (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
                (1 / ((p : ℝ) * (N : ℝ))),
              chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ))) +
       (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
          sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
            ((∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
                (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
              chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ) +
             (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
                (1 / ((p : ℝ) * (N : ℝ))),
              chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ))))

/-- Definitional unfolding of `crankS2Tail`. -/
theorem crankS2Tail_def (k a c n : ℕ) :
    crankS2Tail k a c n =
      let N : ℕ := Nat.sqrt n;
      -∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
        ∑ h ∈ coprimeResidues p,
          ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
              sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
                ((∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
                    (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
                  chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ) +
                 (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
                    (1 / ((p : ℝ) * (N : ℝ))),
                  chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ))) +
           (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
              sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
                ((∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
                    (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
                  chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ) +
                 (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
                    (1 / ((p : ℝ) * (N : ℝ))),
                  chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ)))) := by rfl

/-- Non-constant $q_1$-series error term $S_2$ from $\Sigma_1$ (`L574`, `L971`). -/
noncomputable def crankS2 (k a c n : ℕ) : ℂ :=
  let N : ℕ := Nat.sqrt n
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
    ∑ h ∈ coprimeResidues p,
      let h' : ℤ := modNegInv (h : ℤ) p
      sigmaOnePrefactor k a c p h n *
        ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
            (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
          chordMainIntegrand k p n ((k : ℝ) / 24) Φ *
            (kCrankGenSeries k
              (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ) / (c : ℂ))))
              (Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p (chordZ p n Φ))) - 1)

/-- Definitional unfolding of `crankS2`. -/
theorem crankS2_def (k a c n : ℕ) :
    crankS2 k a c n =
      let N : ℕ := Nat.sqrt n
      ∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
        ∑ h ∈ coprimeResidues p,
          let h' : ℤ := modNegInv (h : ℤ) p
          sigmaOnePrefactor k a c p h n *
            ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
                (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
              chordMainIntegrand k p n ((k : ℝ) / 24) Φ *
                (kCrankGenSeries k
                  (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ) / (c : ℂ))))
                  (Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p (chordZ p n Φ))) - 1) := by
  rfl

/-- Non-principal remainder error term $T_{\mathrm{err}}$ from $\Sigma_2$ (`L1006`). -/
noncomputable def crankTerr (k a c n : ℕ) : ℂ :=
  let N : ℕ := Nat.sqrt n
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
    ∑ h ∈ coprimeResidues p,
      ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
          (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
        sigmaTwoErrIntegrand k a c p h n Φ

/-- Definitional unfolding of `crankTerr`. -/
theorem crankTerr_def (k a c n : ℕ) :
    crankTerr k a c n =
      let N : ℕ := Nat.sqrt n
      ∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
        ∑ h ∈ coprimeResidues p,
          ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
              (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
            sigmaTwoErrIntegrand k a c p h n Φ := by rfl

/-! ### 3. Pointwise Farey Transformation and Exact Decomposition Identity -/

private lemma cop_nat_gcd_eq_one {a c : ℕ} (hcop : Nat.Coprime a c) :
    Int.gcd (a : ℤ) c = 1 := by
  simpa [Int.gcd_natCast_natCast] using hcop

private lemma not_dvd_of_lt_pos {a c : ℕ} (ha : 0 < a) (hac : a < c) :
    ¬ (c : ℤ) ∣ (a : ℤ) := fun hdvd ↦ by
  have : c ∣ a := Int.natCast_dvd_natCast.mp hdvd
  exact absurd (Nat.le_of_dvd ha this) (by omega)

/-- Exact Farey-arc identity in the $\Sigma_1$ case (`c ∣ p`, `L545–548`). -/
theorem crankCircleIntegrand_farey_eq_dvd (k : ℕ) {a c p h n : ℕ} (hc : 0 < c)
    (hc_odd : Odd c) (hp : 1 ≤ p) (hn : 1 ≤ n) (hdvd : c ∣ p) (ha : 0 < a) (hac : a < c)
    (hh : h ∈ coprimeResidues p) (Φ : ℝ) :
    let h' : ℤ := modNegInv (h : ℤ) p
    crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ) =
      sigmaOnePrefactor k a c p h n *
        (chordMainIntegrand k p n ((k : ℝ) / 24) Φ *
          kCrankGenSeries k
            (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ) / (c : ℂ))))
            (Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p (chordZ p n Φ)))) := by
  intro h'
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set z : ℂ := chordZ p n Φ
  have hz_re : 0 < z.re := by dsimp [z]; rw [chordZ_re]; positivity
  have hz0 : z ≠ 0 := chordZ_ne_zero hp hn Φ
  have hcop_hp : Nat.Coprime h p := by
    rw [coprimeResidues_def, Finset.mem_filter] at hh; exact hh.2
  have hh' : (h : ℤ) * h' ≡ -1 [ZMOD (p : ℤ)] :=
    mul_modNegInv_modEq_neg_one (cop_nat_gcd_eq_one hcop_hp)
  have hndvd : ¬ (c : ℤ) ∣ (a : ℤ) := not_dvd_of_lt_pos ha hac
  have hq : Complex.exp (-2 * Real.pi / (n : ℂ) +
        2 * Real.pi * Complex.I * (((h : ℝ) / (p : ℝ) + Φ : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * tauOne (h : ℤ) p z) := by
    congr 1; dsimp [z]; rw [tauOne_def, chordZ_def]; push_cast; field_simp [hpC, hnC]
    ring_nf; simp [Complex.I_sq]; ring
  have hw : Complex.exp (2 * Real.pi -
        2 * Real.pi * Complex.I * (n : ℂ) * (((h : ℝ) / (p : ℝ) + Φ : ℝ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) +
        2 * Real.pi * (n : ℂ) * z / (p : ℂ)) := by
    congr 1; dsimp [z]; rw [chordZ_def]; push_cast; field_simp [hpC, hnC]; ring
  have hc1_eq : reducedC1 p c = 1 := by
    rw [reducedC1_def, Nat.gcd_eq_right hdvd, Nat.div_self hc]
  have hr_eq : (((a : ℝ) / (c : ℝ) : ℝ) : ℂ) = ((a : ℤ) : ℂ) / (c : ℂ) := by
    push_cast; rfl
  have hsin1 : Complex.sin (Real.pi * ((a : ℂ) / (c : ℂ))) =
      (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) := by
    rw [show Real.pi * ((a : ℂ) / (c : ℂ)) = ((Real.pi * (a : ℝ) / (c : ℝ) : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_sin]
  have hsin2 : Complex.sin (Real.pi * ((a : ℂ) * (h' : ℂ) / (c : ℂ))) =
      (Real.sin (Real.pi * (a : ℝ) * (h' : ℝ) / (c : ℝ)) : ℂ) := by
    rw [show Real.pi * ((a : ℂ) * (h' : ℂ) / (c : ℂ)) =
        ((Real.pi * (a : ℝ) * (h' : ℝ) / (c : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin]
  rw [crankCircleIntegrand_def, hq, hw, hr_eq]
  rw [kCrankGenSeries_tauOne_eq_dvd k hc hc_odd hp hdvd hndvd hh' hz_re]
  rw [hc1_eq]
  simp only [Int.cast_natCast, Nat.cast_one, mul_one, hsin1, hsin2]
  set E_phase := Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
    (h' : ℂ) / (c : ℂ))
  set C₂ := kCrankGenSeries k
    (Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ) / (c : ℂ))))
    (Complex.exp (2 * Real.pi * Complex.I * tauTwo h' p z))
  have hexp_split :
      Complex.exp ((k : ℂ) * Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z) -
          Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (h' : ℂ) / (c : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) +
          2 * Real.pi * (n : ℂ) * z / (p : ℂ)) =
      E_phase *
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * ((-(n : ℤ) : ℂ) * (h : ℂ))) *
        Complex.exp (2 * Real.pi / (p : ℂ) *
          (z * ((n : ℂ) - (k : ℂ) / 24) + (((k : ℝ) / 24 : ℝ) : ℂ) / z)) := by
    dsimp [E_phase]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hcC, hpC, hz0]; ring
  rw [sigmaOnePrefactor_def, chordMainIntegrand_def]
  change (Complex.I * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * z ^ ((k : ℂ) / 2 - 1) /
      (Real.sin (Real.pi * (a : ℝ) * (h' : ℝ) / (c : ℝ)) : ℂ) *
      (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + 1) * dedekindOmega (h : ℤ) p ^ k *
      Complex.exp ((k : ℂ) * Real.pi / (12 * (p : ℂ)) * (z⁻¹ - z) -
        Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (h' : ℂ) / (c : ℂ)) * C₂) *
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) +
        2 * Real.pi * (n : ℂ) * z / (p : ℂ)) =
    (Complex.I * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
      (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + 1) *
      (dedekindOmega (h : ℤ) p ^ k /
        (Real.sin (Real.pi * (a : ℝ) * (h' : ℝ) / (c : ℝ)) : ℂ)) * E_phase *
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * ((-(n : ℤ) : ℂ) * (h : ℂ)))) *
      (z ^ ((k : ℂ) / 2 - 1) *
        Complex.exp (2 * Real.pi / (p : ℂ) *
          (z * ((n : ℂ) - (k : ℂ) / 24) + (((k : ℝ) / 24 : ℝ) : ℂ) / z)) * C₂)
  linear_combination
    (Complex.I * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * z ^ ((k : ℂ) / 2 - 1) /
      (Real.sin (Real.pi * (a : ℝ) * (h' : ℝ) / (c : ℝ)) : ℂ) *
      (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + 1) * dedekindOmega (h : ℤ) p ^ k * C₂) * hexp_split

/-- Exact decomposition of `kCrankRootCoeff k ((a : ℝ) / (c : ℝ)) n` into the two main Bessel
sums and the six error terms (`L520–763`). -/
theorem kCrankRootCoeff_eq_decomp {k a c n : ℕ} (hc_odd : Odd c) (ha : 0 < a) (hac : a < c)
    (hn : 1 ≤ n) :
    kCrankRootCoeff k ((a : ℝ) / (c : ℝ)) n =
      rootSigmaOneMain k a c n + rootSigmaTwoMain k a c n +
        crankS2 k a c n + crankTerr k a c n +
        crankS1Tail k a c n + crankS2Tail k a c n +
        crankHatS1Err k a c n + crankHatS2Err k a c n := by
  have hc : 0 < c := hc_odd.pos
  set N : ℕ := Nat.sqrt n
  have hN : 1 ≤ N := Nat.sqrt_pos.mpr hn
  have hcauchy := kCrankRootCoeff_eq_integral k ((a : ℝ) / (c : ℝ)) hn
  have hfarey := intervalIntegral_zero_one_eq_sum_fareyArc hN
    (continuous_crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) hn)
    (periodic_crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n)
  have hcirc : (∫ t in (0 : ℝ)..1, crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n t) =
      kCrankRootCoeff k ((a : ℝ) / (c : ℝ)) n := by
    rw [hcauchy]; refine intervalIntegral.integral_congr fun t _ ↦ rfl
  rw [← hcirc, hfarey]
  have hsplit_p : Finset.Icc 1 N =
      (Finset.Icc 1 N).filter (fun p ↦ c ∣ p) ∪
        (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p) :=
    (Finset.filter_union_filter_not_eq (fun p ↦ c ∣ p) (Finset.Icc 1 N)).symm
  have hdisj_p : Disjoint ((Finset.Icc 1 N).filter (fun p ↦ c ∣ p))
      ((Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  rw [hsplit_p, Finset.sum_union hdisj_p]
  have hσ₁ :
      (∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
        ∑ h ∈ coprimeResidues p,
          ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
              (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
            crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ)) =
      rootSigmaOneMain k a c n + crankHatS1Err k a c n +
        crankS1Tail k a c n + crankS2 k a c n := by
    have hterm_eq : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
        ∀ h ∈ coprimeResidues p,
          (∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
              (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
            crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ)) =
          sigmaOnePrefactor k a c p h n *
            (chordBesselIntegral k p n N ((k : ℝ) / 24) -
              ((∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
                  (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
                chordMainIntegrand k p n ((k : ℝ) / 24) Φ) +
               (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
                  (1 / ((p : ℝ) * (N : ℝ))),
                chordMainIntegrand k p n ((k : ℝ) / 24) Φ))) +
          sigmaOnePrefactor k a c p h n *
            ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
                (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
              chordMainIntegrand k p n ((k : ℝ) / 24) Φ *
                (kCrankGenSeries k
                  (Complex.exp (2 * Real.pi * Complex.I *
                    ((a : ℂ) * (modNegInv (h : ℤ) p : ℂ) / (c : ℂ))))
                  (Complex.exp (2 * Real.pi * Complex.I *
                    tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))) - 1) := by
      intro p hp_mem h hh
      rw [Finset.mem_filter, Finset.mem_Icc] at hp_mem
      have hp1 : 1 ≤ p := hp_mem.1.1
      have hdvd : c ∣ p := hp_mem.2
      set aL := 1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))
      set bR := 1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))
      set dN := 1 / ((p : ℝ) * (N : ℝ))
      set K := sigmaOnePrefactor k a c p h n
      set g₀ := fun Φ : ℝ ↦ chordMainIntegrand k p n ((k : ℝ) / 24) Φ
      set g_tail := fun Φ : ℝ ↦ chordMainIntegrand k p n ((k : ℝ) / 24) Φ *
        (kCrankGenSeries k
          (Complex.exp (2 * Real.pi * Complex.I *
            ((a : ℂ) * (modNegInv (h : ℤ) p : ℂ) / (c : ℂ))))
          (Complex.exp (2 * Real.pi * Complex.I *
            tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))) - 1)
      have hcon : (fun Φ : ℝ ↦
            crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ)) =
          fun Φ : ℝ ↦ K * (g₀ Φ + g_tail Φ) := by
        ext Φ
        rw [crankCircleIntegrand_farey_eq_dvd k hc hc_odd hp1 hn hdvd ha hac hh Φ]
        dsimp only [K, g₀, g_tail]; ring
      have hg0_cont : Continuous g₀ := continuous_chordMainIntegrand k p n hp1 hn ((k : ℝ) / 24)
      have hsum_cont : Continuous (fun Φ : ℝ ↦ K * (g₀ Φ + g_tail Φ)) := by
        rw [← hcon]
        exact (continuous_crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) hn).comp
          (continuous_const.add continuous_id)
      have htot_int : IntervalIntegrable (fun Φ : ℝ ↦ K * (g₀ Φ + g_tail Φ)) volume (-aL) bR :=
        hsum_cont.intervalIntegrable _ _
      have hg0_int : IntervalIntegrable (fun Φ : ℝ ↦ K * g₀ Φ) volume (-aL) bR :=
        (continuous_const.mul hg0_cont).intervalIntegrable _ _
      have htail_int : IntervalIntegrable (fun Φ : ℝ ↦ K * g_tail Φ) volume (-aL) bR := by
        have hsub_eq : (fun Φ : ℝ ↦ K * g_tail Φ) =
            (fun Φ : ℝ ↦ K * (g₀ Φ + g_tail Φ) - K * g₀ Φ) := funext fun Φ ↦ by ring
        rw [hsub_eq]
        exact htot_int.sub hg0_int
      have hsplit_int :
          (∫ Φ in (-aL)..bR, K * (g₀ Φ + g_tail Φ)) =
            K * (∫ Φ in (-aL)..bR, g₀ Φ) + K * (∫ Φ in (-aL)..bR, g_tail Φ) := by
        have hlin : (fun Φ : ℝ ↦ K * (g₀ Φ + g_tail Φ)) =
            (fun Φ : ℝ ↦ K * g₀ Φ + K * g_tail Φ) := funext fun Φ ↦ mul_add _ _ _
        rw [hlin, intervalIntegral.integral_add hg0_int htail_int,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have harc_split := integral_neg_pos_sub_split g₀ hg0_cont aL bR dN
      rw [hcon, hsplit_int, harc_split, ← integral_chordMainIntegrand_eq k p n N ((k : ℝ) / 24)]
      dsimp only [dN, aL, bR, g₀]
      ring
    have hsum_congr :
        (∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
          ∑ h ∈ coprimeResidues p,
            ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
                (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
              crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ)) =
        (∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
          (∑ h ∈ coprimeResidues p, sigmaOnePrefactor k a c p h n) *
            chordBesselIntegral k p n N ((k : ℝ) / 24)) +
        crankS1Tail k a c n + crankS2 k a c n := by
      calc _ = ∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
              ∑ h ∈ coprimeResidues p,
                (sigmaOnePrefactor k a c p h n *
                    chordBesselIntegral k p n N ((k : ℝ) / 24) -
                  sigmaOnePrefactor k a c p h n *
                    ((∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
                        (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
                      chordMainIntegrand k p n ((k : ℝ) / 24) Φ) +
                     (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
                        (1 / ((p : ℝ) * (N : ℝ))),
                      chordMainIntegrand k p n ((k : ℝ) / 24) Φ)) +
                  sigmaOnePrefactor k a c p h n *
                    ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
                        (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
                      chordMainIntegrand k p n ((k : ℝ) / 24) Φ *
                        (kCrankGenSeries k
                          (Complex.exp (2 * Real.pi * Complex.I *
                            ((a : ℂ) * (modNegInv (h : ℤ) p : ℂ) / (c : ℂ))))
                          (Complex.exp (2 * Real.pi * Complex.I *
                            tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))) - 1)) := by
            refine Finset.sum_congr rfl fun p hp_mem ↦
              Finset.sum_congr rfl fun h hh ↦ ?_
            rw [hterm_eq p hp_mem h hh]; ring
        _ = (∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
              (∑ h ∈ coprimeResidues p, sigmaOnePrefactor k a c p h n) *
                chordBesselIntegral k p n N ((k : ℝ) / 24)) +
              crankS1Tail k a c n + crankS2 k a c n := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
            rw [crankS1Tail_def, crankS2_def]
            dsimp only [N]
            ring
    have hmain_split :
        (∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
            (∑ h ∈ coprimeResidues p, sigmaOnePrefactor k a c p h n) *
              chordBesselIntegral k p n N ((k : ℝ) / 24)) =
          rootSigmaOneMain k a c n + crankHatS1Err k a c n := by
      have hcon : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ c ∣ p),
          (∑ h ∈ coprimeResidues p, sigmaOnePrefactor k a c p h n) *
            chordBesselIntegral k p n N ((k : ℝ) / 24) =
          Complex.I * (sumB (a : ℤ) c p k (-n) 0 * mainBesselTerm k p n ((k : ℝ) / 24)) +
            Complex.I * (sumB (a : ℤ) c p k (-n) 0 *
              chordBesselError k p n N ((k : ℝ) / 24)) := fun p _ ↦ by
        rw [sum_sigmaOnePrefactor_eq, chordBesselError_def]
        ring
      rw [Finset.sum_congr rfl hcon, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, rootSigmaOneMain_def, crankHatS1Err_def]
    rw [hsum_congr, hmain_split]
  have hσ₂ :
      (∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
        ∑ h ∈ coprimeResidues p,
          ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
              (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
            crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ)) =
      rootSigmaTwoMain k a c n + crankHatS2Err k a c n +
        crankS2Tail k a c n + crankTerr k a c n := by
    have hterm_eq : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
        ∀ h ∈ coprimeResidues p,
          (∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
              (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
            crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ)) =
          ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
              sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
                (chordBesselIntegral k p n N (deltaPlus (a : ℤ) c p r k) -
                  ((∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
                      (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
                    chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ) +
                   (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
                      (1 / ((p : ℝ) * (N : ℝ))),
                    chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ)))) +
           (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
              sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
                (chordBesselIntegral k p n N (deltaMinus (a : ℤ) c p r k) -
                  ((∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
                      (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
                    chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ) +
                   (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
                      (1 / ((p : ℝ) * (N : ℝ))),
                    chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ))))) +
          ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
              (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
            sigmaTwoErrIntegrand k a c p h n Φ := by
      intro p hp_mem h _
      rw [Finset.mem_filter, Finset.mem_Icc] at hp_mem
      have hp1 : 1 ≤ p := hp_mem.1.1
      set aL := 1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))
      set bR := 1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))
      set dN := 1 / ((p : ℝ) * (N : ℝ))
      set f := fun Φ : ℝ ↦ crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ)
      let gp : ℕ → ℝ → ℂ := fun r Φ ↦
        sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
          chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ
      let gm : ℕ → ℝ → ℂ := fun r Φ ↦
        sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
          chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ
      have hf_cont : Continuous f := (continuous_crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) hn).comp
        (continuous_const.add continuous_id)
      have hgp_cont : ∀ r : ℕ, Continuous (gp r) := fun r ↦
        continuous_const.mul (continuous_chordMainIntegrand k p n hp1 hn _)
      have hgm_cont : ∀ r : ℕ, Continuous (gm r) := fun r ↦
        continuous_const.mul (continuous_chordMainIntegrand k p n hp1 hn _)
      have hmain_cont : Continuous (fun Φ : ℝ ↦
          (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
            gp r Φ) +
          (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
            gm r Φ)) :=
        (continuous_finsetSum _ fun r _ ↦ hgp_cont r).add
          (continuous_finsetSum _ fun r _ ↦ hgm_cont r)
      have hsub_int : ∫ Φ in (-aL)..bR, sigmaTwoErrIntegrand k a c p h n Φ =
          (∫ Φ in (-aL)..bR, f Φ) -
            ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
                ∫ Φ in (-aL)..bR, gp r Φ) +
             (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
                ∫ Φ in (-aL)..bR, gm r Φ)) := by
        simp_rw [sigmaTwoErrIntegrand_def]
        rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _)
              (hmain_cont.intervalIntegrable _ _),
          intervalIntegral.integral_add
            ((continuous_finsetSum _ fun r _ ↦ hgp_cont r).intervalIntegrable _ _)
            ((continuous_finsetSum _ fun r _ ↦ hgm_cont r).intervalIntegrable _ _),
          intervalIntegral.integral_finsetSum fun r _ ↦ (hgp_cont r).intervalIntegrable _ _,
          intervalIntegral.integral_finsetSum fun r _ ↦ (hgm_cont r).intervalIntegrable _ _]
      have hgp_split : ∀ r : ℕ,
          (∫ Φ in (-aL)..bR, gp r Φ) =
            sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
              (chordBesselIntegral k p n N (deltaPlus (a : ℤ) c p r k) -
                ((∫ Φ in (-dN)..(-aL), chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ) +
                 (∫ Φ in bR..dN, chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ))) :=
        fun r ↦ by
          dsimp only [gp]
          rw [intervalIntegral.integral_const_mul,
            integral_neg_pos_sub_split _ (continuous_chordMainIntegrand k p n hp1 hn _) aL bR dN,
            ← integral_chordMainIntegrand_eq]
          ring
      have hgm_split : ∀ r : ℕ,
          (∫ Φ in (-aL)..bR, gm r Φ) =
            sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
              (chordBesselIntegral k p n N (deltaMinus (a : ℤ) c p r k) -
                ((∫ Φ in (-dN)..(-aL), chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ) +
                 (∫ Φ in bR..dN, chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ))) :=
        fun r ↦ by
          dsimp only [gm]
          rw [intervalIntegral.integral_const_mul,
            integral_neg_pos_sub_split _ (continuous_chordMainIntegrand k p n hp1 hn _) aL bR dN,
            ← integral_chordMainIntegrand_eq]
          ring
      rw [hsub_int]
      simp_rw [hgp_split, hgm_split]
      dsimp only [f, aL, bR, dN]
      ring
    have hsum_congr :
        (∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
          ∑ h ∈ coprimeResidues p,
            ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
                (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
              crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ)) =
        (∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
          ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
              (∑ h ∈ coprimeResidues p,
                sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r)) *
                chordBesselIntegral k p n N (deltaPlus (a : ℤ) c p r k)) +
           (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
              (∑ h ∈ coprimeResidues p,
                sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r)) *
                chordBesselIntegral k p n N (deltaMinus (a : ℤ) c p r k)))) +
        crankS2Tail k a c n + crankTerr k a c n := by
      have hstep1 :
          (∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
            ∑ h ∈ coprimeResidues p,
              ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
                  (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
                crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ)) =
          (∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
            ∑ h ∈ coprimeResidues p,
              ((∑ r ∈ (Finset.range (k * c + 1)).filter
                  (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
                  sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
                    chordBesselIntegral k p n N (deltaPlus (a : ℤ) c p r k)) +
               (∑ r ∈ (Finset.range (k * c + 1)).filter
                  (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
                  sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
                    chordBesselIntegral k p n N (deltaMinus (a : ℤ) c p r k)))) +
          crankS2Tail k a c n + crankTerr k a c n := by
        have hcon :
            (∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
              ∑ h ∈ coprimeResidues p,
                ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
                    (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
                  crankCircleIntegrand k ((a : ℝ) / (c : ℝ)) n ((h : ℝ) / (p : ℝ) + Φ)) =
            ∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
              ∑ h ∈ coprimeResidues p,
                (((∑ r ∈ (Finset.range (k * c + 1)).filter
                    (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
                    sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
                      chordBesselIntegral k p n N (deltaPlus (a : ℤ) c p r k)) +
                  (∑ r ∈ (Finset.range (k * c + 1)).filter
                    (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
                    sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
                      chordBesselIntegral k p n N (deltaMinus (a : ℤ) c p r k))) -
                 ((∑ r ∈ (Finset.range (k * c + 1)).filter
                    (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
                    sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r) *
                      ((∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
                          (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
                        chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ) +
                       (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
                          (1 / ((p : ℝ) * (N : ℝ))),
                        chordMainIntegrand k p n (deltaPlus (a : ℤ) c p r k) Φ))) +
                  (∑ r ∈ (Finset.range (k * c + 1)).filter
                    (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
                    sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r) *
                      ((∫ Φ in (-(1 / ((p : ℝ) * (N : ℝ))))..
                          (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ))))),
                        chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ) +
                       (∫ Φ in (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ))))..
                          (1 / ((p : ℝ) * (N : ℝ))),
                        chordMainIntegrand k p n (deltaMinus (a : ℤ) c p r k) Φ)))) +
                 ∫ Φ in (-(1 / ((p : ℝ) * ((fareyLeftDenom (h : ℤ) p N : ℝ) + (p : ℝ)))))..
                     (1 / ((p : ℝ) * ((fareyRightDenom (h : ℤ) p N : ℝ) + (p : ℝ)))),
                   sigmaTwoErrIntegrand k a c p h n Φ) := by
          refine Finset.sum_congr rfl fun p hp_mem ↦
            Finset.sum_congr rfl fun h hh ↦ ?_
          rw [hterm_eq p hp_mem h hh]
          simp only [mul_sub, Finset.sum_sub_distrib]
          ring
        have hsplit3 (s : Finset ℕ) (P Q R : ℕ → ℕ → ℂ) :
            (∑ p ∈ s, ∑ h ∈ coprimeResidues p, (P p h - Q p h + R p h)) =
              (∑ p ∈ s, ∑ h ∈ coprimeResidues p, P p h) +
                (-∑ p ∈ s, ∑ h ∈ coprimeResidues p, Q p h) +
                ∑ p ∈ s, ∑ h ∈ coprimeResidues p, R p h := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          ring
        rw [hcon, crankS2Tail_def, crankTerr_def]
        dsimp only
        exact hsplit3 _ _ _ _
      rw [hstep1]
      congr 2
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_add_distrib]
      congr 1 <;>
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_mul]
    have hmain_split :
        (∑ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
          ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
              (∑ h ∈ coprimeResidues p,
                sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r)) *
                chordBesselIntegral k p n N (deltaPlus (a : ℤ) c p r k)) +
           (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
              (∑ h ∈ coprimeResidues p,
                sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r)) *
                chordBesselIntegral k p n N (deltaMinus (a : ℤ) c p r k)))) =
        rootSigmaTwoMain k a c n + crankHatS2Err k a c n := by
      have hcon : ∀ p ∈ (Finset.Icc 1 N).filter (fun p ↦ ¬ c ∣ p),
          ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
              (∑ h ∈ coprimeResidues p,
                sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p r)) *
                chordBesselIntegral k p n N (deltaPlus (a : ℤ) c p r k)) +
           (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
              (∑ h ∈ coprimeResidues p,
                sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p r)) *
                chordBesselIntegral k p n N (deltaMinus (a : ℤ) c p r k))) =
          2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
            ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
                sumD (a : ℤ) c p k (-n) (mPlus (a : ℤ) c p r) *
                  mainBesselTerm k p n (deltaPlus (a : ℤ) c p r k)) +
             (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
                sumD (a : ℤ) c p k (-n) (mMinus (a : ℤ) c p r) *
                  mainBesselTerm k p n (deltaMinus (a : ℤ) c p r k))) +
          2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
            ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
                sumD (a : ℤ) c p k (-n) (mPlus (a : ℤ) c p r) *
                  chordBesselError k p n N (deltaPlus (a : ℤ) c p r k)) +
             (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
                sumD (a : ℤ) c p k (-n) (mMinus (a : ℤ) c p r) *
                  chordBesselError k p n N (deltaMinus (a : ℤ) c p r k))) := fun p _ ↦ by
        have hCE : ∀ t : ℝ,
            chordBesselIntegral k p n N t =
              mainBesselTerm k p n t + chordBesselError k p n N t := fun t ↦ by
          rw [chordBesselError_def]; ring
        have hsplit : ∀ (s : Finset ℕ) (f m e : ℕ → ℂ),
            ∑ r ∈ s, (2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * f r) * (m r + e r) =
              2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * (∑ r ∈ s, f r * m r) +
              2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * (∑ r ∈ s, f r * e r) := by
          intro s f m e
          have hterm : ∀ r,
              (2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * f r) * (m r + e r) =
                2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * (f r * m r) +
                2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * (f r * e r) := fun r ↦ by
            ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp_rw [sum_sigmaTwoBranchKernel_eq, hCE]
        rw [hsplit, hsplit]
        ring
      rw [Finset.sum_congr rfl hcon, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, rootSigmaTwoMain_def, crankHatS2Err_def]
    rw [hsum_congr, hmain_split]
  rw [hσ₁, hσ₂]
  ring

/-! ### 4. Paper-Form Bessel Identities for `rootSigmaOneMain` and `rootSigmaTwoMain` -/

/-- Exact Proposition 3.2 (`L521`) formula for `rootSigmaOneMain` when `1 ≤ k ≤ 12` and
`1 ≤ n`. -/
theorem rootSigmaOneMain_eq_besselSum {k a c n : ℕ} (hk12 : k ≤ 12) (hn : 1 ≤ n) :
    rootSigmaOneMain k a c n =
      2 * Real.pi * Complex.I *
          ((((k : ℝ) / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
        ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ c ∣ p),
          (sumB (a : ℤ) c p k (-n) 0 / (p : ℂ)) *
            (Real.besselI ((k : ℝ) / 2)
              (Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) /
                (6 * (p : ℝ))) : ℂ) := by
  have h24nk_pos : 0 < 24 * (n : ℝ) - (k : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
    have : (k : ℝ) ≤ 12 := mod_cast hk12
    linarith
  rw [rootSigmaOneMain_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp_mem ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hp_mem
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have harg : Real.pi / (p : ℝ) * Real.sqrt (2 * ((k : ℝ) / 24) * (24 * (n : ℝ) - (k : ℝ)) / 3) =
      Real.pi * Real.sqrt ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) / (6 * (p : ℝ)) := by
    have hrad : 2 * ((k : ℝ) / 24) * (24 * (n : ℝ) - (k : ℝ)) / 3 =
        ((k : ℝ) * (24 * (n : ℝ) - (k : ℝ))) * (1 / 6 : ℝ) ^ 2 := by ring
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have h24t : 24 * ((k : ℝ) / 24) / (24 * (n : ℝ) - (k : ℝ)) =
      (k : ℝ) / (24 * (n : ℝ) - (k : ℝ)) := by ring
  rw [mainBesselTerm_def, h24t, harg]
  push_cast
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
  field_simp [hpC]

/-- Exact Proposition 3.2 (`L521–523`) formula for `rootSigmaTwoMain` when `1 ≤ k ≤ 12`
and `1 ≤ n`. -/
theorem rootSigmaTwoMain_eq_besselSum {k a c n : ℕ} (hk12 : k ≤ 12) (hn : 1 ≤ n) :
    rootSigmaTwoMain k a c n =
      ((4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) /
          (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
        ∑ p ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun p ↦ ¬ c ∣ p),
          ((∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k),
              ((deltaPlus (a : ℤ) c p r k ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                sumD (a : ℤ) c p k (-n) (mPlus (a : ℤ) c p r) / (p : ℂ) *
                (Real.besselI ((k : ℝ) / 2)
                  (Real.pi / (p : ℝ) * Real.sqrt
                    (2 * deltaPlus (a : ℤ) c p r k *
                      (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ)) +
           (∑ r ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k),
              ((deltaMinus (a : ℤ) c p r k ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
                sumD (a : ℤ) c p k (-n) (mMinus (a : ℤ) c p r) / (p : ℂ) *
                (Real.besselI ((k : ℝ) / 2)
                  (Real.pi / (p : ℝ) * Real.sqrt
                    (2 * deltaMinus (a : ℤ) c p r k *
                      (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ))) := by
  have h24nk_pos : 0 < 24 * (n : ℝ) - (k : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := mod_cast hn
    have : (k : ℝ) ≤ 12 := mod_cast hk12
    linarith
  rw [rootSigmaTwoMain_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp_mem ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hp_mem
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
  have hterm : ∀ (δ : ℝ) (D : ℂ), 0 < δ →
      2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * (D * mainBesselTerm k p n δ) =
        ((4 * (24 : ℝ) ^ ((k : ℝ) / 4) * Real.pi * Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) /
            (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) : ℝ) : ℂ) *
          (((δ ^ ((k : ℝ) / 4) : ℝ) : ℂ) * D / (p : ℂ) *
            (Real.besselI ((k : ℝ) / 2) (Real.pi / (p : ℝ) *
              Real.sqrt (2 * δ * (24 * (n : ℝ) - (k : ℝ)) / 3)) : ℂ)) := by
    intro δ D hδ
    rw [mainBesselTerm_def]
    have hpow : (24 * δ / (24 * (n : ℝ) - (k : ℝ))) ^ ((k : ℝ) / 4) =
        (24 : ℝ) ^ ((k : ℝ) / 4) * δ ^ ((k : ℝ) / 4) /
          (24 * (n : ℝ) - (k : ℝ)) ^ ((k : ℝ) / 4) := by
      rw [Real.div_rpow (by positivity) h24nk_pos.le, Real.mul_rpow (by norm_num) hδ.le]
    rw [hpow]
    push_cast
    field_simp [hpC]
    ring
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    exact hterm _ _ (Finset.mem_filter.mp hr).2
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    exact hterm _ _ (Finset.mem_filter.mp hr).2

end Papers.arxiv_2304_06316
