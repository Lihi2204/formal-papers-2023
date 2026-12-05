module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. A. Sakran, "On the Approximate
   Solution of Integral Equations with Logarithmic Kernels Using the Third Kind of Chebyshev
   Polynomials", arXiv:2307.09419 (2023-07-18), https://arxiv.org/abs/2307.09419.
   Original paper copyright (c) 2023 M. R. A. Sakran, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Logarithmic Chebyshev-IV Integrals, Closed Forms, and Five-Term Recurrence (`arXiv:2307.09419`)

Formalizes the shifted fourth-kind Chebyshev integrals `chebFourthShiftIntegral` (`Q_r(η)`),
logarithmic Chebyshev-IV moments `logChebMoment` (`I_r(h, η)`), auxiliary weighted
logarithmic integrals `logChebAuxG` (`G(h, η, r)`), polynomial antiderivatives
`chebFourthAntideriv`, closed-form base values for `r = 0, 1, 2, 3`, and the five-term
recurrence relation from Section 2 of M. R. A. Sakran, *On the Approximate Solution of Integral
Equations with Logarithmic Kernels Using the Third Kind of Chebyshev Polynomials*
(`arXiv:2307.09419v1`). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* Elementary integrability and monomial logarithmic moments:
  `Papers.«arxiv-2307.09419».intervalIntegrable_log_mul_poly`,
  `Papers.«arxiv-2307.09419».integral_log_mul_pow`.
* Polynomial derivative identity and formal antiderivative for `Polynomial.Chebyshev.W`:
  `Papers.«arxiv-2307.09419».natCast_mul_derivative_W_add_one`,
  `Papers.«arxiv-2307.09419».chebFourthAntideriv`,
  `Papers.«arxiv-2307.09419».chebFourthAntideriv_def`,
  `Papers.«arxiv-2307.09419».chebFourthAntideriv_zero`,
  `Papers.«arxiv-2307.09419».chebFourthAntideriv_of_one_le`,
  `Papers.«arxiv-2307.09419».chebFourthAntideriv_derivative`,
  `Papers.«arxiv-2307.09419».chebFourthAntideriv_eval_one_zero`,
  `Papers.«arxiv-2307.09419».chebFourthAntideriv_eval_one`.
* Shifted fourth-kind Chebyshev integrals `Q_r(η)`, logarithmic moments `I_r(h, η)`, and `G`:
  `Papers.«arxiv-2307.09419».chebFourthShiftIntegral`,
  `Papers.«arxiv-2307.09419».chebFourthShiftIntegral_def`,
  `Papers.«arxiv-2307.09419».chebFourthShiftIntegral_at_one`,
  `Papers.«arxiv-2307.09419».chebFourthShiftIntegral_zero`,
  `Papers.«arxiv-2307.09419».chebFourthShiftIntegral_one`,
  `Papers.«arxiv-2307.09419».chebFourthShiftIntegral_eq`,
  `Papers.«arxiv-2307.09419».logChebMoment`, `Papers.«arxiv-2307.09419».logChebMoment_def`,
  `Papers.«arxiv-2307.09419».logChebMoment_at_one`,
  `Papers.«arxiv-2307.09419».logChebMoment_zero`, `Papers.«arxiv-2307.09419».logChebMoment_one`,
  `Papers.«arxiv-2307.09419».logChebMoment_two`, `Papers.«arxiv-2307.09419».logChebMoment_three`,
  `Papers.«arxiv-2307.09419».logChebAuxG`, `Papers.«arxiv-2307.09419».logChebAuxG_def`,
  `Papers.«arxiv-2307.09419».logChebAuxG_at_one`,
  `Papers.«arxiv-2307.09419».logChebAuxG_eq_algebraic`,
  `Papers.«arxiv-2307.09419».logChebAuxG_eq_ibp`,
  `Papers.«arxiv-2307.09419».logChebMoment_recurrence`.

## Source correspondence

* `main.tex` (`arXiv:2307.09419v1`, Section 2):
  - Eq. (6) (line 77): `logChebMoment`.
  - Eq. (7) (line 83): `logChebAuxG`.
  - Eq. (8) (lines 91–92): `logChebAuxG_eq_algebraic`.
  - Eq. (9) (lines 95–119): `logChebAuxG_eq_ibp`.
  - Eq. (10) (lines 123–126): `logChebMoment_recurrence`.
  - Eqs. (11)–(12) (lines 130–135): `chebFourthShiftIntegral`, `chebFourthShiftIntegral_zero`,
    `chebFourthShiftIntegral_one`, `chebFourthShiftIntegral_eq`.
  - Eqs. (13)–(16) (lines 139–143): `logChebMoment_zero`, `logChebMoment_one`, `logChebMoment_two`,
    `logChebMoment_three`.
-/

@[expose] public section

namespace Papers.arxiv_2307_09419

open scoped Polynomial Topology

/-! ### Section 1: Integrability and Elementary Logarithmic Monomial Moments -/

section LogarithmicMoments

/-- For any real scale `c`, interval endpoints `a, b`, and real polynomial `p`, the weighted
logarithmic function `t ↦ Real.log (c * t) * p.eval t` is interval integrable on `a..b`. -/
theorem intervalIntegrable_log_mul_poly (c a b : ℝ) (p : ℝ[X]) :
    IntervalIntegrable (fun t ↦ Real.log (c * t) * p.eval t) MeasureTheory.volume a b := by
  by_cases hc : c = 0
  · subst hc
    simp
  · have hbase : IntervalIntegrable (fun t : ℝ ↦ (Real.log c + Real.log t) * p.eval t)
        MeasureTheory.volume a b :=
      ((intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log').mul_continuousOn
        p.differentiable.continuous.continuousOn)
    refine hbase.congr_ae ?_
    have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (0 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [MeasureTheory.ae_restrict_of_ae hne] with t ht
    rw [Real.log_mul hc ht]

/-- Exact logarithmic monomial moment on `(0, b)` for `0 < c` and `0 < b`:
`∫ t in 0..b, log (c * t) * t ^ n = b ^ (n + 1) / (n + 1) * (log (c * b) - 1 / (n + 1))`. -/
theorem integral_log_mul_pow (c b : ℝ) (hc : 0 < c) (hb : 0 < b) (n : ℕ) :
    ∫ t in (0 : ℝ)..b, Real.log (c * t) * t ^ n =
      b ^ (n + 1) / ((n : ℝ) + 1) * (Real.log (c * b) - 1 / ((n : ℝ) + 1)) := by
  let F : ℝ → ℝ := fun t ↦
    t ^ (n + 1) / ((n : ℝ) + 1) * (Real.log (c * t) - 1 / ((n : ℝ) + 1))
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hint : IntervalIntegrable (fun t ↦ Real.log (c * t) * t ^ n) MeasureTheory.volume 0 b := by
    simpa using intervalIntegrable_log_mul_poly c 0 b (Polynomial.X ^ n)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) b, HasDerivAt F (Real.log (c * t) * t ^ n) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1)) (t ^ n) t := by
      have hp := (hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)
      convert hp using 1
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp [hn1]
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (c * x) - 1 / ((n : ℝ) + 1)) t⁻¹ t := by
      have hm : HasDerivAt (fun x : ℝ ↦ c * x) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      have hct : c * t ≠ 0 := (mul_pos hc ht0).ne'
      have hl := (hm.log hct).sub_const (1 / ((n : ℝ) + 1))
      convert hl using 1
      field_simp [hc.ne', ht0.ne']
    have hmul := hpow.mul hlog
    convert hmul using 1
    field_simp [ht0.ne', hn1]
    ring
  have hlim0 : Filter.Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hlog_pow : Filter.Tendsto (fun t : ℝ ↦ Real.log t * t ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hr := tendsto_log_mul_rpow_nhdsGT_zero (r := (n : ℝ) + 1) (by positivity)
      refine hr.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
      rw [← Real.rpow_natCast t (n + 1)]
      simp [Nat.cast_add, Nat.cast_one]
    have hpow0 : Filter.Tendsto (fun t : ℝ ↦ t ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ t ^ (n + 1)) := continuous_pow (n + 1)
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hcomb : Filter.Tendsto
        (fun t : ℝ ↦
          (Real.log t * t ^ (n + 1) + (Real.log c - 1 / ((n : ℝ) + 1)) * t ^ (n + 1)) /
            ((n : ℝ) + 1))
        (𝓝[>] 0) (𝓝 ((0 + (Real.log c - 1 / ((n : ℝ) + 1)) * 0) / ((n : ℝ) + 1))) :=
      (hlog_pow.add (hpow0.const_mul _)).div_const _
    rw [mul_zero, add_zero, zero_div] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    dsimp only [F]
    rw [Real.log_mul hc.ne' ht0.ne']
    ring
  have hlimb : Filter.Tendsto F (𝓝[<] b) (𝓝 (F b)) := by
    have hcb : c * b ≠ 0 := (mul_pos hc hb).ne'
    have hcont : ContinuousAt F b :=
      ((continuous_pow (n + 1)).continuousAt.div_const _).mul
        (((Real.continuousAt_log hcb).comp (continuousAt_const.mul continuousAt_id)).sub
          continuousAt_const)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb hderiv hint hlim0 hlimb
  simpa [F] using hres

end LogarithmicMoments

/-! ### Section 2: Polynomial Derivative Identity and Antiderivative for `W_r` -/

section Antiderivative

/-- Over any commutative ring `R`, consecutive derivatives of fourth-kind Chebyshev polynomials
satisfy `(r + 1) * W_{r + 2}' + W_{r + 1}' - (r + 2) * W_r' = 2 * (r + 1) * (r + 2) * W_{r + 1}`. -/
theorem natCast_mul_derivative_W_add_one {R : Type*} [CommRing R] (r : ℕ) :
    ((r + 1 : ℕ) : R[X]) * (Polynomial.Chebyshev.W R (r + 2)).derivative +
        (Polynomial.Chebyshev.W R (r + 1)).derivative -
        ((r + 2 : ℕ) : R[X]) * (Polynomial.Chebyshev.W R r).derivative =
      2 * ((r + 1 : ℕ) : R[X]) * ((r + 2 : ℕ) : R[X]) * Polynomial.Chebyshev.W R (r + 1) := by
  have hU_diff : ∀ k : ℤ,
      (Polynomial.Chebyshev.U R (k + 2)).derivative -
          (Polynomial.Chebyshev.U R k).derivative =
        2 * ((k + 2 : ℤ) : R[X]) * Polynomial.Chebyshev.U R (k + 1) := by
    intro k
    have hT := congrArg Polynomial.derivative (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U R k)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
      Polynomial.derivative_sub, Polynomial.Chebyshev.T_derivative_eq_U] at hT
    rw [show k + 2 - 1 = k + 1 by ring] at hT
    rw [← hT]
    push_cast
    ring
  have h1 := hU_diff (r : ℤ)
  have h2 := hU_diff ((r : ℤ) - 1)
  have harg1 : (r : ℤ) - 1 + 2 = (r : ℤ) + 1 := by ring
  have harg2 : (r : ℤ) - 1 + 1 = (r : ℤ) := by ring
  rw [harg1, harg2] at h2
  simp only [Polynomial.Chebyshev.W_def]
  have hc21 : ((r + 2 : ℕ) : ℤ) - 1 = (r : ℤ) + 1 := by push_cast; ring
  have hc2 : ((r + 2 : ℕ) : ℤ) = (r : ℤ) + 2 := by push_cast; ring
  have hc11 : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
  have hc1 : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
  rw [hc21, hc2, hc11, hc1]
  simp only [Polynomial.derivative_add]
  push_cast at h1 h2 ⊢
  linear_combination ((r : R[X]) + 1) * h1 + ((r : R[X]) + 2) * h2

/-- Explicit polynomial antiderivative of the `r`-th fourth-kind Chebyshev polynomial `W ℝ r`:
`X` for `r = 0`, and `1 / (2(r + 1)) * W_{r + 1} + 1 / (2r(r + 1)) * W_r - 1 / (2r) * W_{r - 1}`
for `r ≥ 1`. -/
noncomputable def chebFourthAntideriv (r : ℕ) : ℝ[X] :=
  if r = 0 then Polynomial.X
  else
    Polynomial.C (1 / (2 * ((r : ℝ) + 1))) * Polynomial.Chebyshev.W ℝ (r + 1) +
      Polynomial.C (1 / (2 * (r : ℝ) * ((r : ℝ) + 1))) * Polynomial.Chebyshev.W ℝ r -
      Polynomial.C (1 / (2 * (r : ℝ))) * Polynomial.Chebyshev.W ℝ (r - 1)

/-- Definitional unfolding of `chebFourthAntideriv`. -/
theorem chebFourthAntideriv_def (r : ℕ) :
    chebFourthAntideriv r =
      if r = 0 then Polynomial.X
      else
        Polynomial.C (1 / (2 * ((r : ℝ) + 1))) * Polynomial.Chebyshev.W ℝ (r + 1) +
          Polynomial.C (1 / (2 * (r : ℝ) * ((r : ℝ) + 1))) * Polynomial.Chebyshev.W ℝ r -
          Polynomial.C (1 / (2 * (r : ℝ))) * Polynomial.Chebyshev.W ℝ (r - 1) := rfl

@[simp, grind =]
theorem chebFourthAntideriv_zero : chebFourthAntideriv 0 = Polynomial.X := by
  simp [chebFourthAntideriv_def]

/-- Explicit expansion of `chebFourthAntideriv r` for `1 ≤ r`. -/
theorem chebFourthAntideriv_of_one_le {r : ℕ} (hr : 1 ≤ r) :
    chebFourthAntideriv r =
      Polynomial.C (1 / (2 * ((r : ℝ) + 1))) * Polynomial.Chebyshev.W ℝ (r + 1) +
        Polynomial.C (1 / (2 * (r : ℝ) * ((r : ℝ) + 1))) * Polynomial.Chebyshev.W ℝ r -
        Polynomial.C (1 / (2 * (r : ℝ))) * Polynomial.Chebyshev.W ℝ (r - 1) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- The formal derivative of `chebFourthAntideriv r` equals `W ℝ r` for every `r : ℕ`. -/
@[simp]
theorem chebFourthAntideriv_derivative (r : ℕ) :
    (chebFourthAntideriv r).derivative = Polynomial.Chebyshev.W ℝ r := by
  cases r with
  | zero => simp
  | succ k =>
    rw [chebFourthAntideriv_of_one_le (Nat.succ_pos k)]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_C_mul]
    have hW := natCast_mul_derivative_W_add_one (R := ℝ) k
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hden : Polynomial.C (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (by positivity)
    apply mul_left_cancel₀ hden
    have h1 : Polynomial.C (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        Polynomial.C (1 / (2 * (((k + 1 : ℕ) : ℝ) + 1))) =
        (((k + 1 : ℕ) : ℝ[X])) := by
      rw [← Polynomial.C_mul]
      have hval : 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
          (1 / (2 * (((k + 1 : ℕ) : ℝ) + 1))) = ((k + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [hk2]
        ring
      rw [hval, Polynomial.C_eq_natCast]
    have h2 : Polynomial.C (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        Polynomial.C (1 / (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) = 1 := by
      rw [← Polynomial.C_mul]
      have hval : 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
          (1 / (2 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))) = 1 := by
        push_cast
        field_simp [hk1, hk2]
        ring
      rw [hval, Polynomial.C_1]
    have h3 : Polynomial.C (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        Polynomial.C (1 / (2 * ((k + 1 : ℕ) : ℝ))) =
        (((k + 2 : ℕ) : ℝ[X])) := by
      rw [← Polynomial.C_mul]
      have hval : 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
          (1 / (2 * ((k + 1 : ℕ) : ℝ))) = ((k + 2 : ℕ) : ℝ) := by
        push_cast
        field_simp [hk1]
      rw [hval, Polynomial.C_eq_natCast]
    have h4 : Polynomial.C (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        Polynomial.Chebyshev.W ℝ (k + 1) =
        2 * ((k + 1 : ℕ) : ℝ[X]) * ((k + 2 : ℕ) : ℝ[X]) * Polynomial.Chebyshev.W ℝ (k + 1) := by
      have hC : Polynomial.C (2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) =
          2 * ((k + 1 : ℕ) : ℝ[X]) * ((k + 2 : ℕ) : ℝ[X]) := by
        simp only [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_ofNat, Polynomial.C_1,
          Polynomial.C_eq_natCast]
        push_cast
        ring
      rw [hC]
    rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, h1, h2, h3, h4]
    simpa [Nat.succ_eq_add_one] using hW

/-- Value of `chebFourthAntideriv 0` at `1`. -/
theorem chebFourthAntideriv_eval_one_zero : (chebFourthAntideriv 0).eval 1 = 1 := by
  simp

/-- Value of `chebFourthAntideriv r` at `1` for `1 ≤ r`: `(2r + 1) / (r * (r + 1))`. -/
theorem chebFourthAntideriv_eval_one {r : ℕ} (hr : 1 ≤ r) :
    (chebFourthAntideriv r).eval 1 = (2 * (r : ℝ) + 1) / ((r : ℝ) * ((r : ℝ) + 1)) := by
  rw [chebFourthAntideriv_of_one_le hr]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.Chebyshev.W_eval_one]
  rw [Nat.cast_sub hr]
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hr0, hr1]
  ring

end Antiderivative

/-! ### Section 3: Definitions and Closed Forms for `Q_r(η)` and `I_r(h, η)` -/

section ClosedForms

/-- Shifted integral of the `r`-th fourth-kind Chebyshev polynomial:
`Q_r(η) = ∫ t in 0..(1 - η), W_r(t + η)`. -/
noncomputable def chebFourthShiftIntegral (η : ℝ) (r : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..(1 - η), (Polynomial.Chebyshev.W ℝ r).eval (t + η)

/-- Definitional unfolding of `chebFourthShiftIntegral`. -/
theorem chebFourthShiftIntegral_def (η : ℝ) (r : ℕ) :
    chebFourthShiftIntegral η r =
      ∫ t in (0 : ℝ)..(1 - η), (Polynomial.Chebyshev.W ℝ r).eval (t + η) := rfl

@[simp, grind =]
theorem chebFourthShiftIntegral_at_one (r : ℕ) : chebFourthShiftIntegral 1 r = 0 := by
  simp [chebFourthShiftIntegral_def]

/-- Logarithmic Chebyshev-IV moment:
`I_r(h, η) = ∫ t in 0..(1 - η), log ((h / 2) * t) * W_r(t + η)`. -/
noncomputable def logChebMoment (h η : ℝ) (r : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..(1 - η), Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ r).eval (t + η)

/-- Definitional unfolding of `logChebMoment`. -/
theorem logChebMoment_def (h η : ℝ) (r : ℕ) :
    logChebMoment h η r =
      ∫ t in (0 : ℝ)..(1 - η),
        Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ r).eval (t + η) := rfl

@[simp, grind =]
theorem logChebMoment_at_one (h : ℝ) (r : ℕ) : logChebMoment h 1 r = 0 := by
  simp [logChebMoment_def]

/-- Auxiliary weighted logarithmic Chebyshev-IV integral:
`G(h, η, r) = ∫ t in 0..(1 - η), t * (t + η - 1) * log ((h / 2) * t) * W_r(t + η)`. -/
noncomputable def logChebAuxG (h η : ℝ) (r : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..(1 - η),
    t * (t + η - 1) * Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ r).eval (t + η)

/-- Definitional unfolding of `logChebAuxG`. -/
theorem logChebAuxG_def (h η : ℝ) (r : ℕ) :
    logChebAuxG h η r =
      ∫ t in (0 : ℝ)..(1 - η),
        t * (t + η - 1) * Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ r).eval (t + η) := rfl

@[simp, grind =]
theorem logChebAuxG_at_one (h : ℝ) (r : ℕ) : logChebAuxG h 1 r = 0 := by
  simp [logChebAuxG_def]

private lemma hasDerivAt_poly_shift (p : ℝ[X]) (η t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ p.eval (x + η)) (p.derivative.eval (t + η)) t := by
  have hcomp := (p.hasDerivAt (t + η)).comp t ((hasDerivAt_id' t).add_const η)
  rw [mul_one] at hcomp
  exact hcomp

private lemma chebFourthShiftIntegral_eq_sub (η : ℝ) (r : ℕ) :
    chebFourthShiftIntegral η r =
      (chebFourthAntideriv r).eval 1 - (chebFourthAntideriv r).eval η := by
  rw [chebFourthShiftIntegral_def]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - η),
      HasDerivAt (fun x : ℝ ↦ (chebFourthAntideriv r).eval (x + η))
        ((Polynomial.Chebyshev.W ℝ r).eval (t + η)) t := by
    intro t _
    simpa only [chebFourthAntideriv_derivative] using
      hasDerivAt_poly_shift (chebFourthAntideriv r) η t
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Polynomial.Chebyshev.W ℝ r).eval (t + η))
      MeasureTheory.volume 0 (1 - η) :=
    ((Polynomial.Chebyshev.W ℝ r).differentiable.continuous.comp
      (continuous_id.add continuous_const)).intervalIntegrable 0 (1 - η)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa using hftc

/-- Closed form for `chebFourthShiftIntegral η 0 = 1 - η`. -/
theorem chebFourthShiftIntegral_zero (η : ℝ) : chebFourthShiftIntegral η 0 = 1 - η := by
  rw [chebFourthShiftIntegral_eq_sub, chebFourthAntideriv_zero]
  simp

/-- Closed form for `chebFourthShiftIntegral η 1 = (1 - η) * (2 + η)`. -/
theorem chebFourthShiftIntegral_one (η : ℝ) :
    chebFourthShiftIntegral η 1 = (1 - η) * (2 + η) := by
  rw [chebFourthShiftIntegral_eq_sub, chebFourthAntideriv_of_one_le le_rfl]
  norm_num only
  simp only [Polynomial.Chebyshev.W_zero, Polynomial.Chebyshev.W_one,
    Polynomial.Chebyshev.W_two, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

/-- Cleared closed-form expression for `chebFourthShiftIntegral η r` when `1 ≤ r`:
`2 * r * (r + 1) * Q_r(η) = 2 * (2r + 1) - r * W_{r + 1}(η) - W_r(η) + (r + 1) * W_{r - 1}(η)`. -/
theorem chebFourthShiftIntegral_eq {r : ℕ} (hr : 1 ≤ r) (η : ℝ) :
    2 * (r : ℝ) * ((r : ℝ) + 1) * chebFourthShiftIntegral η r =
      2 * (2 * (r : ℝ) + 1) - (r : ℝ) * (Polynomial.Chebyshev.W ℝ (r + 1)).eval η -
        (Polynomial.Chebyshev.W ℝ r).eval η +
        ((r : ℝ) + 1) * (Polynomial.Chebyshev.W ℝ (r - 1)).eval η := by
  rw [chebFourthShiftIntegral_eq_sub, chebFourthAntideriv_eval_one hr,
    chebFourthAntideriv_of_one_le hr]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hr0, hr1]
  ring

private lemma intervalIntegrable_log_mul_monomial (c b a : ℝ) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (c * t) * (a * t ^ k))
      MeasureTheory.volume 0 b := by
  have heq : (fun t : ℝ ↦ Real.log (c * t) * (a * t ^ k)) =
      fun t : ℝ ↦ Real.log (c * t) * (Polynomial.C a * Polynomial.X ^ k).eval t := by
    ext t
    simp
  rw [heq]
  exact intervalIntegrable_log_mul_poly c 0 b (Polynomial.C a * Polynomial.X ^ k)

private lemma integral_log_mul_cubic {c b a₀ a₁ a₂ a₃ : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..b, Real.log (c * t) * (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) =
      a₀ * (b * (Real.log (c * b) - 1)) +
        a₁ * (b ^ 2 / 2 * (Real.log (c * b) - 1 / 2)) +
        a₂ * (b ^ 3 / 3 * (Real.log (c * b) - 1 / 3)) +
        a₃ * (b ^ 4 / 4 * (Real.log (c * b) - 1 / 4)) := by
  have hsplit : (fun t : ℝ ↦ Real.log (c * t) * (a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3)) =
      fun t : ℝ ↦
        (Real.log (c * t) * (a₀ * t ^ 0) + Real.log (c * t) * (a₁ * t ^ 1)) +
          Real.log (c * t) * (a₂ * t ^ 2) + Real.log (c * t) * (a₃ * t ^ 3) := by
    ext t
    ring
  rw [hsplit]
  have hi0 := intervalIntegrable_log_mul_monomial c b a₀ 0
  have hi1 := intervalIntegrable_log_mul_monomial c b a₁ 1
  have hi2 := intervalIntegrable_log_mul_monomial c b a₂ 2
  have hi3 := intervalIntegrable_log_mul_monomial c b a₃ 3
  rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1]
  have hterm : ∀ (a : ℝ) (k : ℕ),
      ∫ t in (0 : ℝ)..b, Real.log (c * t) * (a * t ^ k) =
        a * (b ^ (k + 1) / ((k : ℝ) + 1) * (Real.log (c * b) - 1 / ((k : ℝ) + 1))) := by
    intro a k
    have heq : (fun t : ℝ ↦ Real.log (c * t) * (a * t ^ k)) =
        fun t : ℝ ↦ a * (Real.log (c * t) * t ^ k) := by
      ext t
      ring
    rw [heq, intervalIntegral.integral_const_mul, integral_log_mul_pow c b hc hb k]
  rw [hterm a₀ 0, hterm a₁ 1, hterm a₂ 2, hterm a₃ 3]
  norm_num

private lemma W_three_eq :
    Polynomial.Chebyshev.W ℝ 3 =
      8 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 - 4 * Polynomial.X - 1 := by
  have h := Polynomial.Chebyshev.W_add_two ℝ 1
  rw [Polynomial.Chebyshev.W_two, Polynomial.Chebyshev.W_one] at h
  convert h using 1
  ring

/-- Closed-form logarithmic moment at `r = 0` for `0 < h` and `η < 1`. -/
theorem logChebMoment_zero {h η : ℝ} (hh : 0 < h) (hη : η < 1) :
    let β : ℝ := (1 - η) / 2
    logChebMoment h η 0 = 2 * β * (Real.log (h * β) - 1) := by
  intro β
  rw [logChebMoment_def]
  have heq : (fun t : ℝ ↦ Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ 0).eval (t + η)) =
      fun t : ℝ ↦ Real.log (h / 2 * t) * (1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3) := by
    ext t
    simp [Polynomial.Chebyshev.W_zero]
  rw [heq, integral_log_mul_cubic (half_pos hh) (sub_pos.mpr hη)]
  have harg : h / 2 * (1 - η) = h * β := by
    dsimp only [β]
    ring
  rw [harg]
  dsimp only [β]
  ring

/-- Closed-form logarithmic moment at `r = 1` for `0 < h` and `η < 1`. -/
theorem logChebMoment_one {h η : ℝ} (hh : 0 < h) (hη : η < 1) :
    let β : ℝ := (1 - η) / 2
    logChebMoment h η 1 = β * (2 * (2 + η) * Real.log (h * β) - 3 * (1 + η)) := by
  intro β
  rw [logChebMoment_def]
  have heq : (fun t : ℝ ↦ Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ 1).eval (t + η)) =
      fun t : ℝ ↦ Real.log (h / 2 * t) * ((2 * η + 1) + 2 * t + 0 * t ^ 2 + 0 * t ^ 3) := by
    ext t
    simp only [Polynomial.Chebyshev.W_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    ring
  rw [heq, integral_log_mul_cubic (half_pos hh) (sub_pos.mpr hη)]
  have harg : h / 2 * (1 - η) = h * β := by
    dsimp only [β]
    ring
  rw [harg]
  dsimp only [β]
  ring

/-- Closed-form logarithmic moment at `r = 2` for `0 < h` and `η < 1`. -/
theorem logChebMoment_two {h η : ℝ} (hh : 0 < h) (hη : η < 1) :
    let β : ℝ := (1 - η) / 2
    logChebMoment h η 2 =
      (1 / 9 : ℝ) * β *
        (6 * (4 * η ^ 2 + 7 * η + 4) * Real.log (h * β) - (44 * η ^ 2 + 47 * η - 1)) := by
  intro β
  rw [logChebMoment_def]
  have heq : (fun t : ℝ ↦ Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ 2).eval (t + η)) =
      fun t : ℝ ↦
        Real.log (h / 2 * t) *
          ((4 * η ^ 2 + 2 * η - 1) + (8 * η + 2) * t + 4 * t ^ 2 + 0 * t ^ 3) := by
    ext t
    simp only [Polynomial.Chebyshev.W_two, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_one]
    ring
  rw [heq, integral_log_mul_cubic (half_pos hh) (sub_pos.mpr hη)]
  have harg : h / 2 * (1 - η) = h * β := by
    dsimp only [β]
    ring
  rw [harg]
  dsimp only [β]
  ring

/-- Closed-form logarithmic moment at `r = 3` for `0 < h` and `η < 1`. -/
theorem logChebMoment_three {h η : ℝ} (hh : 0 < h) (hη : η < 1) :
    let β : ℝ := (1 - η) / 2
    logChebMoment h η 3 =
      (1 / 9 : ℝ) * β *
        (6 * (6 * η ^ 3 + 10 * η ^ 2 + 4 * η + 1) * Real.log (h * β) -
          (75 * η ^ 3 + 83 * η ^ 2 - 13 * η - 19)) := by
  intro β
  rw [logChebMoment_def]
  have heq : (fun t : ℝ ↦ Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ 3).eval (t + η)) =
      fun t : ℝ ↦
        Real.log (h / 2 * t) *
          ((8 * η ^ 3 + 4 * η ^ 2 - 4 * η - 1) + (24 * η ^ 2 + 8 * η - 4) * t +
            (24 * η + 4) * t ^ 2 + 8 * t ^ 3) := by
    ext t
    rw [W_three_eq]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    ring
  rw [heq, integral_log_mul_cubic (half_pos hh) (sub_pos.mpr hη)]
  have harg : h / 2 * (1 - η) = h * β := by
    dsimp only [β]
    ring
  rw [harg]
  dsimp only [β]
  ring

end ClosedForms

/-! ### Section 4: Auxiliary Integral `G` and Five-Term Recurrence Relation -/

section Recurrence

private lemma two_mul_X_mul_W_eval {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    2 * x * (Polynomial.Chebyshev.W ℝ k).eval x =
      (Polynomial.Chebyshev.W ℝ (k + 1)).eval x + (Polynomial.Chebyshev.W ℝ (k - 1)).eval x := by
  have hrec := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.W_add_two ℝ (k - 1))
  rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hrec
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at hrec
  linarith

private lemma intervalIntegrable_log_mul_W_shift (h η : ℝ) (k : ℕ) :
    IntervalIntegrable
      (fun t : ℝ ↦ Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ k).eval (t + η))
      MeasureTheory.volume 0 (1 - η) := by
  have heq : (fun t : ℝ ↦ Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ k).eval (t + η)) =
      fun t : ℝ ↦
        Real.log (h / 2 * t) *
          ((Polynomial.Chebyshev.W ℝ k).comp (Polynomial.X + Polynomial.C η)).eval t := by
    ext t
    simp
  rw [heq]
  exact intervalIntegrable_log_mul_poly (h / 2) 0 (1 - η)
    ((Polynomial.Chebyshev.W ℝ k).comp (Polynomial.X + Polynomial.C η))

private lemma intervalIntegrable_W_shift (η : ℝ) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ (Polynomial.Chebyshev.W ℝ k).eval (t + η))
      MeasureTheory.volume 0 (1 - η) :=
  ((Polynomial.Chebyshev.W ℝ k).differentiable.continuous.comp
    (continuous_id.add continuous_const)).intervalIntegrable 0 (1 - η)

/-- Algebraic expansion of `logChebAuxG h η r` in terms of `logChebMoment` for `2 ≤ r`. -/
theorem logChebAuxG_eq_algebraic {r : ℕ} (hr : 2 ≤ r) (h η : ℝ) :
    logChebAuxG h η r =
      (1 / 4 : ℝ) *
          (logChebMoment h η (r + 2) + 2 * logChebMoment h η r + logChebMoment h η (r - 2)) -
        (1 + η) / 2 * (logChebMoment h η (r + 1) + logChebMoment h η (r - 1)) +
        η * logChebMoment h η r := by
  rw [logChebAuxG_def]
  have hpoint : ∀ t : ℝ,
      t * (t + η - 1) * Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ r).eval (t + η) =
        (1 / 4 : ℝ) *
            ((Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ (r + 2)).eval (t + η) +
              2 * (Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ r).eval (t + η))) +
              Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ (r - 2)).eval (t + η)) -
          (1 + η) / 2 *
            (Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ (r + 1)).eval (t + η) +
              Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ (r - 1)).eval (t + η)) +
          η * (Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ r).eval (t + η)) := by
    intro t
    have hw0 := two_mul_X_mul_W_eval (by omega : 1 ≤ r) (t + η)
    have hwp := two_mul_X_mul_W_eval (by omega : 1 ≤ r + 1) (t + η)
    have hwm := two_mul_X_mul_W_eval (by omega : 1 ≤ r - 1) (t + η)
    rw [show r + 1 + 1 = r + 2 by omega, show r + 1 - 1 = r by omega] at hwp
    rw [show r - 1 + 1 = r by omega, show r - 1 - 1 = r - 2 by omega] at hwm
    have hsq : 4 * (t + η) ^ 2 * (Polynomial.Chebyshev.W ℝ r).eval (t + η) =
        (Polynomial.Chebyshev.W ℝ (r + 2)).eval (t + η) +
          2 * (Polynomial.Chebyshev.W ℝ r).eval (t + η) +
          (Polynomial.Chebyshev.W ℝ (r - 2)).eval (t + η) := by
      linear_combination 2 * (t + η) * hw0 + hwp + hwm
    have hpoly : t * (t + η - 1) * (Polynomial.Chebyshev.W ℝ r).eval (t + η) =
        (1 / 4 : ℝ) *
            ((Polynomial.Chebyshev.W ℝ (r + 2)).eval (t + η) +
              2 * (Polynomial.Chebyshev.W ℝ r).eval (t + η) +
              (Polynomial.Chebyshev.W ℝ (r - 2)).eval (t + η)) -
          (1 + η) / 2 *
            ((Polynomial.Chebyshev.W ℝ (r + 1)).eval (t + η) +
              (Polynomial.Chebyshev.W ℝ (r - 1)).eval (t + η)) +
          η * (Polynomial.Chebyshev.W ℝ r).eval (t + η) := by
      have hquad : t * (t + η - 1) = (t + η) ^ 2 - (1 + η) * (t + η) + η := by ring
      rw [hquad]
      linear_combination (1 / 4 : ℝ) * hsq - (1 + η) / 2 * hw0
    linear_combination Real.log (h / 2 * t) * hpoly
  simp_rw [hpoint]
  have hi2 := intervalIntegrable_log_mul_W_shift h η (r + 2)
  have hi1 := intervalIntegrable_log_mul_W_shift h η (r + 1)
  have hi0 := intervalIntegrable_log_mul_W_shift h η r
  have him1 := intervalIntegrable_log_mul_W_shift h η (r - 1)
  have him2 := intervalIntegrable_log_mul_W_shift h η (r - 2)
  rw [intervalIntegral.integral_add
      (((hi2.add (hi0.const_mul 2)).add him2).const_mul (1 / 4) |>.sub
        ((hi1.add him1).const_mul ((1 + η) / 2)))
      (hi0.const_mul η),
    intervalIntegral.integral_sub
      (((hi2.add (hi0.const_mul 2)).add him2).const_mul (1 / 4))
      ((hi1.add him1).const_mul ((1 + η) / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi2.add (hi0.const_mul 2)) him2,
    intervalIntegral.integral_add hi2 (hi0.const_mul 2),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi1 him1]
  simp only [logChebMoment_def]

private lemma integral_u'_mul_W {k : ℕ} (hk : 1 ≤ k) (h η : ℝ) :
    ∫ t in (0 : ℝ)..(1 - η),
      ((t + η - 1) * Real.log (h / 2 * t) + t * Real.log (h / 2 * t) + (t + η - 1)) *
        (Polynomial.Chebyshev.W ℝ k).eval (t + η) =
      (1 / 2 : ℝ) * (logChebMoment h η (k + 1) + logChebMoment h η (k - 1)) -
        logChebMoment h η k +
      ((1 / 2 : ℝ) * (logChebMoment h η (k + 1) + logChebMoment h η (k - 1)) -
        η * logChebMoment h η k) +
      ((1 / 2 : ℝ) *
          (chebFourthShiftIntegral η (k + 1) + chebFourthShiftIntegral η (k - 1)) -
        chebFourthShiftIntegral η k) := by
  have hpoint : ∀ t : ℝ,
      ((t + η - 1) * Real.log (h / 2 * t) + t * Real.log (h / 2 * t) + (t + η - 1)) *
          (Polynomial.Chebyshev.W ℝ k).eval (t + η) =
        ((1 / 2 : ℝ) *
            (Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ (k + 1)).eval (t + η) +
              Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ (k - 1)).eval (t + η)) -
          Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ k).eval (t + η)) +
        ((1 / 2 : ℝ) *
            (Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ (k + 1)).eval (t + η) +
              Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ (k - 1)).eval (t + η)) -
          η * (Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ k).eval (t + η))) +
        ((1 / 2 : ℝ) *
            ((Polynomial.Chebyshev.W ℝ (k + 1)).eval (t + η) +
              (Polynomial.Chebyshev.W ℝ (k - 1)).eval (t + η)) -
          (Polynomial.Chebyshev.W ℝ k).eval (t + η)) := by
    intro t
    have hw := two_mul_X_mul_W_eval hk (t + η)
    have h1 : (t + η - 1) * (Polynomial.Chebyshev.W ℝ k).eval (t + η) =
        (1 / 2 : ℝ) *
            ((Polynomial.Chebyshev.W ℝ (k + 1)).eval (t + η) +
              (Polynomial.Chebyshev.W ℝ (k - 1)).eval (t + η)) -
          (Polynomial.Chebyshev.W ℝ k).eval (t + η) := by
      linear_combination (1 / 2 : ℝ) * hw
    have h2 : t * (Polynomial.Chebyshev.W ℝ k).eval (t + η) =
        (1 / 2 : ℝ) *
            ((Polynomial.Chebyshev.W ℝ (k + 1)).eval (t + η) +
              (Polynomial.Chebyshev.W ℝ (k - 1)).eval (t + η)) -
          η * (Polynomial.Chebyshev.W ℝ k).eval (t + η) := by
      linear_combination (1 / 2 : ℝ) * hw
    linear_combination Real.log (h / 2 * t) * h1 + Real.log (h / 2 * t) * h2 + h1
  simp_rw [hpoint]
  have hip := intervalIntegrable_log_mul_W_shift h η (k + 1)
  have hi0 := intervalIntegrable_log_mul_W_shift h η k
  have him := intervalIntegrable_log_mul_W_shift h η (k - 1)
  have hqp := intervalIntegrable_W_shift η (k + 1)
  have hq0 := intervalIntegrable_W_shift η k
  have hqm := intervalIntegrable_W_shift η (k - 1)
  have hA : IntervalIntegrable
      (fun t : ℝ ↦
        (1 / 2 : ℝ) *
            (Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ (k + 1)).eval (t + η) +
              Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ (k - 1)).eval (t + η)) -
          Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ k).eval (t + η))
      MeasureTheory.volume 0 (1 - η) :=
    ((hip.add him).const_mul (1 / 2)).sub hi0
  have hB : IntervalIntegrable
      (fun t : ℝ ↦
        (1 / 2 : ℝ) *
            (Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ (k + 1)).eval (t + η) +
              Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ (k - 1)).eval (t + η)) -
          η * (Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ k).eval (t + η)))
      MeasureTheory.volume 0 (1 - η) :=
    ((hip.add him).const_mul (1 / 2)).sub (hi0.const_mul η)
  have hC : IntervalIntegrable
      (fun t : ℝ ↦
        (1 / 2 : ℝ) *
            ((Polynomial.Chebyshev.W ℝ (k + 1)).eval (t + η) +
              (Polynomial.Chebyshev.W ℝ (k - 1)).eval (t + η)) -
          (Polynomial.Chebyshev.W ℝ k).eval (t + η))
      MeasureTheory.volume 0 (1 - η) :=
    ((hqp.add hqm).const_mul (1 / 2)).sub hq0
  rw [intervalIntegral.integral_add (hA.add hB) hC, intervalIntegral.integral_add hA hB]
  rw [intervalIntegral.integral_sub ((hip.add him).const_mul (1 / 2)) hi0,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hip him]
  rw [intervalIntegral.integral_sub ((hip.add him).const_mul (1 / 2)) (hi0.const_mul η),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hip him]
  rw [intervalIntegral.integral_sub ((hqp.add hqm).const_mul (1 / 2)) hq0,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hqp hqm]
  simp only [logChebMoment_def, chebFourthShiftIntegral_def]

/-- Integration-by-parts expansion of `logChebAuxG h η r` for `2 ≤ r`, `0 < h`, and `η ≤ 1`. -/
theorem logChebAuxG_eq_ibp {r : ℕ} (hr : 2 ≤ r) {h η : ℝ} (hh : 0 < h) (hη : η ≤ 1) :
    logChebAuxG h η r =
      -(1 / (4 * ((r : ℝ) + 1))) * (logChebMoment h η (r + 2) + logChebMoment h η r) +
        1 / (2 * ((r : ℝ) + 1)) * logChebMoment h η (r + 1) -
        1 / (4 * (r : ℝ) * ((r : ℝ) + 1)) *
          (logChebMoment h η (r + 1) + logChebMoment h η (r - 1)) +
        1 / (2 * (r : ℝ) * ((r : ℝ) + 1)) * logChebMoment h η r +
        1 / (4 * (r : ℝ)) * (logChebMoment h η r + logChebMoment h η (r - 2)) -
        1 / (2 * (r : ℝ)) * logChebMoment h η (r - 1) -
        1 / (4 * ((r : ℝ) + 1)) * (logChebMoment h η (r + 2) + logChebMoment h η r) +
        η / (2 * ((r : ℝ) + 1)) * logChebMoment h η (r + 1) -
        1 / (4 * (r : ℝ) * ((r : ℝ) + 1)) *
          (logChebMoment h η (r + 1) + logChebMoment h η (r - 1)) +
        η / (2 * (r : ℝ) * ((r : ℝ) + 1)) * logChebMoment h η r +
        1 / (4 * (r : ℝ)) * (logChebMoment h η r + logChebMoment h η (r - 2)) -
        η / (2 * (r : ℝ)) * logChebMoment h η (r - 1) -
        1 / (4 * ((r : ℝ) + 1)) *
          (chebFourthShiftIntegral η (r + 2) + chebFourthShiftIntegral η r) +
        1 / (2 * ((r : ℝ) + 1)) * chebFourthShiftIntegral η (r + 1) -
        1 / (4 * (r : ℝ) * ((r : ℝ) + 1)) *
          (chebFourthShiftIntegral η (r + 1) + chebFourthShiftIntegral η (r - 1)) +
        1 / (2 * (r : ℝ) * ((r : ℝ) + 1)) * chebFourthShiftIntegral η r +
        1 / (4 * (r : ℝ)) *
          (chebFourthShiftIntegral η r + chebFourthShiftIntegral η (r - 2)) -
        1 / (2 * (r : ℝ)) * chebFourthShiftIntegral η (r - 1) := by
  by_cases hη1 : η = 1
  · subst hη1
    simp
  have hη_lt : η < 1 := lt_of_le_of_ne hη hη1
  have hb : 0 < 1 - η := sub_pos.mpr hη_lt
  let u : ℝ → ℝ := fun t ↦ t * (t + η - 1) * Real.log (h / 2 * t)
  let u' : ℝ → ℝ := fun t ↦
    (t + η - 1) * Real.log (h / 2 * t) + t * Real.log (h / 2 * t) + (t + η - 1)
  let v : ℝ → ℝ := fun t ↦ (chebFourthAntideriv r).eval (t + η)
  let v' : ℝ → ℝ := fun t ↦ (Polynomial.Chebyshev.W ℝ r).eval (t + η)
  have hu_cont : Continuous u := by
    have heq : u = fun t : ℝ ↦
        (2 / h) * ((h / 2 * t) * Real.log (h / 2 * t)) * (t + η - 1) := by
      ext t
      dsimp only [u]
      field_simp [hh.ne']
    rw [heq]
    have hml : Continuous (fun t : ℝ ↦ (h / 2 * t) * Real.log (h / 2 * t)) :=
      Real.continuous_mul_log.comp (continuous_const.mul continuous_id)
    exact (continuous_const.mul hml).mul ((continuous_id.add continuous_const).sub continuous_const)
  have hv_cont : Continuous v :=
    (chebFourthAntideriv r).differentiable.continuous.comp (continuous_id.add continuous_const)
  have hu_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) (1 - η)) (max (0 : ℝ) (1 - η)),
      HasDerivAt u (u' t) t := by
    intro t ht
    rw [min_eq_left hb.le, max_eq_right hb.le] at ht
    have ht0 : 0 < t := ht.1
    have hpoly : HasDerivAt (fun x : ℝ ↦ x * (x + η - 1)) ((t + η - 1) + t) t := by
      have hp := (hasDerivAt_id' t).fun_mul (((hasDerivAt_id' t).add_const η).sub_const 1)
      convert hp using 1
      ring
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (h / 2 * x)) t⁻¹ t := by
      have hm : HasDerivAt (fun x : ℝ ↦ h / 2 * x) (h / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (h / 2)
      have hht : h / 2 * t ≠ 0 := (mul_pos (half_pos hh) ht0).ne'
      convert hm.log hht using 1
      field_simp [hh.ne', ht0.ne']
    have hmul := hpoly.mul hlog
    convert hmul using 1
    dsimp only [u']
    field_simp [ht0.ne']
  have hv_deriv : ∀ t ∈ Set.Ioo (min (0 : ℝ) (1 - η)) (max (0 : ℝ) (1 - η)),
      HasDerivAt v (v' t) t := by
    intro t _
    simpa only [v, v', chebFourthAntideriv_derivative] using
      hasDerivAt_poly_shift (chebFourthAntideriv r) η t
  have hu'_int : IntervalIntegrable u' MeasureTheory.volume 0 (1 - η) := by
    have h1eq : (fun t : ℝ ↦ Real.log (h / 2 * t) * (t + η - 1)) =
        fun t : ℝ ↦ Real.log (h / 2 * t) * (Polynomial.X + Polynomial.C (η - 1)).eval t := by
      ext t
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      ring
    have h1 : IntervalIntegrable (fun t : ℝ ↦ Real.log (h / 2 * t) * (t + η - 1))
        MeasureTheory.volume 0 (1 - η) := by
      rw [h1eq]
      exact intervalIntegrable_log_mul_poly (h / 2) 0 (1 - η)
        (Polynomial.X + Polynomial.C (η - 1))
    have h2eq : (fun t : ℝ ↦ Real.log (h / 2 * t) * t) =
        fun t : ℝ ↦ Real.log (h / 2 * t) * Polynomial.X.eval t := by
      ext t
      simp
    have h2 : IntervalIntegrable (fun t : ℝ ↦ Real.log (h / 2 * t) * t)
        MeasureTheory.volume 0 (1 - η) := by
      rw [h2eq]
      exact intervalIntegrable_log_mul_poly (h / 2) 0 (1 - η) Polynomial.X
    have h3 : IntervalIntegrable (fun t : ℝ ↦ t + η - 1) MeasureTheory.volume 0 (1 - η) :=
      ((continuous_id.add continuous_const).sub continuous_const).intervalIntegrable 0 (1 - η)
    have hueq : u' = fun t : ℝ ↦
        Real.log (h / 2 * t) * (t + η - 1) + Real.log (h / 2 * t) * t + (t + η - 1) := by
      ext t
      dsimp only [u']
      ring
    rw [hueq]
    exact (h1.add h2).add h3
  have hv'_int : IntervalIntegrable v' MeasureTheory.volume 0 (1 - η) :=
    intervalIntegrable_W_shift η r
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont.continuousOn hv_cont.continuousOn hu_deriv hv_deriv hu'_int hv'_int
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u (1 - η) = 0 := by simp [u]
  have hlhs : ∫ t in (0 : ℝ)..(1 - η), u t * v' t = logChebAuxG h η r := by
    rw [logChebAuxG_def]
  rw [hlhs, hu0, hu1, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hr1 : 1 ≤ r := by omega
  have hu'k_int : ∀ k : ℕ,
      IntervalIntegrable (fun t : ℝ ↦ u' t * (Polynomial.Chebyshev.W ℝ k).eval (t + η))
        MeasureTheory.volume 0 (1 - η) := by
    intro k
    have hcont : ContinuousOn (fun t : ℝ ↦ (Polynomial.Chebyshev.W ℝ k).eval (t + η))
        (Set.uIcc 0 (1 - η)) :=
      ((Polynomial.Chebyshev.W ℝ k).differentiable.continuous.comp
        (continuous_id.add continuous_const)).continuousOn
    exact hu'_int.mul_continuousOn hcont
  have hsplit : (fun t : ℝ ↦ u' t * v t) = fun t : ℝ ↦
      (1 / (2 * ((r : ℝ) + 1))) * (u' t * (Polynomial.Chebyshev.W ℝ (r + 1)).eval (t + η)) +
      (1 / (2 * (r : ℝ) * ((r : ℝ) + 1))) * (u' t * (Polynomial.Chebyshev.W ℝ r).eval (t + η)) -
      (1 / (2 * (r : ℝ))) * (u' t * (Polynomial.Chebyshev.W ℝ (r - 1)).eval (t + η)) := by
    ext t
    dsimp only [v]
    rw [chebFourthAntideriv_of_one_le hr1]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rw [hsplit, intervalIntegral.integral_sub
      (((hu'k_int (r + 1)).const_mul _).add ((hu'k_int r).const_mul _))
      ((hu'k_int (r - 1)).const_mul _),
    intervalIntegral.integral_add ((hu'k_int (r + 1)).const_mul _) ((hu'k_int r).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hibp
  have hi_p1 := integral_u'_mul_W (by omega : 1 ≤ r + 1) h η
  have hi_0 := integral_u'_mul_W hr1 h η
  have hi_m1 := integral_u'_mul_W (by omega : 1 ≤ r - 1) h η
  rw [show r + 1 + 1 = r + 2 by omega, show r + 1 - 1 = r by omega] at hi_p1
  rw [show r - 1 + 1 = r by omega, show r - 1 - 1 = r - 2 by omega] at hi_m1
  change _ = -(1 / (2 * ((r : ℝ) + 1)) *
      (∫ t in (0 : ℝ)..(1 - η), u' t * (Polynomial.Chebyshev.W ℝ (r + 1)).eval (t + η)) +
    1 / (2 * (r : ℝ) * ((r : ℝ) + 1)) *
      (∫ t in (0 : ℝ)..(1 - η), u' t * (Polynomial.Chebyshev.W ℝ r).eval (t + η)) -
    1 / (2 * (r : ℝ)) *
      (∫ t in (0 : ℝ)..(1 - η), u' t * (Polynomial.Chebyshev.W ℝ (r - 1)).eval (t + η))) at hibp
  rw [hibp, hi_p1, hi_0, hi_m1]
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hr0, hr1_ne]
  ring

/-- Five-term recurrence relation for the logarithmic Chebyshev-IV moments `logChebMoment h η r`
when `2 ≤ r`, `0 < h`, and `η ≤ 1`. -/
theorem logChebMoment_recurrence {r : ℕ} (hr : 2 ≤ r) {h η : ℝ} (hh : 0 < h) (hη : η ≤ 1) :
    (r : ℝ) * ((r : ℝ) + 3) * logChebMoment h η (r + 2) +
        2 * (1 - (1 + η) * (r : ℝ) * ((r : ℝ) + 2)) * logChebMoment h η (r + 1) +
        2 * ((1 + 2 * η) * (r : ℝ) * ((r : ℝ) + 1) - η - 2) * logChebMoment h η r +
        2 * (1 - (1 + η) * ((r : ℝ) ^ 2 - 1)) * logChebMoment h η (r - 1) +
        ((r : ℝ) + 1) * ((r : ℝ) - 2) * logChebMoment h η (r - 2) =
      -(r : ℝ) * chebFourthShiftIntegral η (r + 2) +
        (2 * (r : ℝ) - 1) * chebFourthShiftIntegral η (r + 1) +
        3 * chebFourthShiftIntegral η r -
        (2 * (r : ℝ) + 3) * chebFourthShiftIntegral η (r - 1) +
        ((r : ℝ) + 1) * chebFourthShiftIntegral η (r - 2) := by
  have heq := (logChebAuxG_eq_algebraic hr h η).symm.trans (logChebAuxG_eq_ibp hr hh hη)
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [← sub_eq_zero] at heq ⊢
  have hscale :
      ((r : ℝ) * ((r : ℝ) + 3) * logChebMoment h η (r + 2) +
          2 * (1 - (1 + η) * (r : ℝ) * ((r : ℝ) + 2)) * logChebMoment h η (r + 1) +
          2 * ((1 + 2 * η) * (r : ℝ) * ((r : ℝ) + 1) - η - 2) * logChebMoment h η r +
          2 * (1 - (1 + η) * ((r : ℝ) ^ 2 - 1)) * logChebMoment h η (r - 1) +
          ((r : ℝ) + 1) * ((r : ℝ) - 2) * logChebMoment h η (r - 2)) -
        (-(r : ℝ) * chebFourthShiftIntegral η (r + 2) +
          (2 * (r : ℝ) - 1) * chebFourthShiftIntegral η (r + 1) +
          3 * chebFourthShiftIntegral η r -
          (2 * (r : ℝ) + 3) * chebFourthShiftIntegral η (r - 1) +
          ((r : ℝ) + 1) * chebFourthShiftIntegral η (r - 2)) =
      4 * (r : ℝ) * ((r : ℝ) + 1) *
        (((1 / 4 : ℝ) *
            (logChebMoment h η (r + 2) + 2 * logChebMoment h η r + logChebMoment h η (r - 2)) -
          (1 + η) / 2 * (logChebMoment h η (r + 1) + logChebMoment h η (r - 1)) +
          η * logChebMoment h η r) -
         (-(1 / (4 * ((r : ℝ) + 1))) * (logChebMoment h η (r + 2) + logChebMoment h η r) +
          1 / (2 * ((r : ℝ) + 1)) * logChebMoment h η (r + 1) -
          1 / (4 * (r : ℝ) * ((r : ℝ) + 1)) *
            (logChebMoment h η (r + 1) + logChebMoment h η (r - 1)) +
          1 / (2 * (r : ℝ) * ((r : ℝ) + 1)) * logChebMoment h η r +
          1 / (4 * (r : ℝ)) * (logChebMoment h η r + logChebMoment h η (r - 2)) -
          1 / (2 * (r : ℝ)) * logChebMoment h η (r - 1) -
          1 / (4 * ((r : ℝ) + 1)) * (logChebMoment h η (r + 2) + logChebMoment h η r) +
          η / (2 * ((r : ℝ) + 1)) * logChebMoment h η (r + 1) -
          1 / (4 * (r : ℝ) * ((r : ℝ) + 1)) *
            (logChebMoment h η (r + 1) + logChebMoment h η (r - 1)) +
          η / (2 * (r : ℝ) * ((r : ℝ) + 1)) * logChebMoment h η r +
          1 / (4 * (r : ℝ)) * (logChebMoment h η r + logChebMoment h η (r - 2)) -
          η / (2 * (r : ℝ)) * logChebMoment h η (r - 1) -
          1 / (4 * ((r : ℝ) + 1)) *
            (chebFourthShiftIntegral η (r + 2) + chebFourthShiftIntegral η r) +
          1 / (2 * ((r : ℝ) + 1)) * chebFourthShiftIntegral η (r + 1) -
          1 / (4 * (r : ℝ) * ((r : ℝ) + 1)) *
            (chebFourthShiftIntegral η (r + 1) + chebFourthShiftIntegral η (r - 1)) +
          1 / (2 * (r : ℝ) * ((r : ℝ) + 1)) * chebFourthShiftIntegral η r +
          1 / (4 * (r : ℝ)) *
            (chebFourthShiftIntegral η r + chebFourthShiftIntegral η (r - 2)) -
          1 / (2 * (r : ℝ)) * chebFourthShiftIntegral η (r - 1))) := by
    field_simp [hr0, hr1]
    ring
  rw [hscale, heq, mul_zero]

end Recurrence

end Papers.arxiv_2307_09419
