module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.DiffusionKernels
public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import Mathlib.Order.Filter.Basic
public import Papers.arxiv_2305_12911.ExampleTent
public import Papers.arxiv_2305_12911.ExampleTentLaplace
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example 6.1: Short-Time `erf` Approximations and Boundary Derivative Limits

Formalization under standard Lean axioms of the time-domain short-time analytical approximations
and boundary derivative limits in Section 6.1 (Example 6.1, eqs. 52--55) of Anani Kwassi (2023),
building on `Papers/arxiv_2305_12911/ExampleTent.lean` and
`Papers/arxiv_2305_12911/ExampleTentLaplace.lean`:

1. **Short-time analytical remainder** (eq. 52): closed-form `erf` and Gaussian representation
   `tentRemainder10`, exact Gaussian integral verification `tentRemainder10_eq_gaussian_integral`,
   left boundary time-derivative identity `hasDerivAt_tentRemainder10_zero`, and short-time
   convergence `tendsto_tentRemainder10_nhdsGT` to `tentPhi10 x` as `t -> 0+`.
2. **Short-time boundary flux approximations and Volterra convolution** (eq. 53): definitions
   `tentFluxApprox010` and `tentFluxApprox1010`, exact Laplace transform
   `realLaplaceTransform_tentFluxApprox010` matching the reduced numerator of `tentLaplaceUx010 p`,
   and causal Volterra convolution representation `tentFluxApprox010_eq_convolution` via Lerch's
   uniqueness theorem.
3. **Short-time boundary derivative limits and eq. (55) erratum** (eqs. 54--55): right-hand
   limits `tendsto_tentFluxApprox010_nhdsGT` and `tendsto_tentFluxApprox1010_nhdsGT` matching the
   one-sided initial slopes `derivWithin tentPhi10 (Set.Ici 0) 0 = 1 / 2` and
   `derivWithin tentPhi10 (Set.Iic 10) 10 = -1 / 2` as `t -> 0+`, together with rigorous
   refutation of the printed `t -> 10` limit typo in eq. (55) (`tentFluxApprox1010_ten_ne`,
   `not_tendsto_tentFluxApprox1010_ten`).

## Main declarations

* `Papers.arxiv_2305_12911.tentRemainder10`,
  `Papers.arxiv_2305_12911.tentRemainder10_eq_gaussian_integral`,
  `Papers.arxiv_2305_12911.hasDerivAt_tentRemainder10_zero`,
  `Papers.arxiv_2305_12911.tendsto_tentRemainder10_nhdsGT`: closed-form short-time `erf`
  remainder, exact Gaussian integral identity, boundary time derivative, and `t -> 0+` limit.
* `Papers.arxiv_2305_12911.tentFluxApprox010`, `Papers.arxiv_2305_12911.tentFluxApprox1010`,
  `Papers.arxiv_2305_12911.realLaplaceTransform_tentFluxApprox010`,
  `Papers.arxiv_2305_12911.tentFluxApprox010_eq_convolution`: short-time boundary flux
  approximations, Laplace transform, and Volterra convolution representation.
* `Papers.arxiv_2305_12911.derivWithin_tentPhi10_zero`,
  `Papers.arxiv_2305_12911.derivWithin_tentPhi10_ten`,
  `Papers.arxiv_2305_12911.tendsto_tentFluxApprox010_nhdsGT`,
  `Papers.arxiv_2305_12911.tendsto_tentFluxApprox1010_nhdsGT`,
  `Papers.arxiv_2305_12911.tentFluxApprox1010_ten_ne`,
  `Papers.arxiv_2305_12911.not_tendsto_tentFluxApprox1010_ten`: short-time boundary flux
  limits and eq. (55) refutation.

## Source correspondence

* Compiled `template.tex`, Section 6 (`\label{sec:6}`,
  Example 6.1, eqs. 52--55), `arXiv:2305.12911`.

## Formalization Notes

* In compiled eq. (55) (`template.tex`, line 927), the right-hand
  boundary flux limit is printed as `\lim_{t \to 10} u_x^a(10, t) = \varphi'(10) = -1/2`, a
  typographical error for the short-time limit `t -> 0+`. We prove
  `tendsto_tentFluxApprox1010_nhdsGT` for `t -> 0+` and refute the `t = 10` evaluation and limit
  in `tentFluxApprox1010_ten_ne` and `not_tendsto_tentFluxApprox1010_ten`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### Section 1: Short-Time `erf` Remainder and Gaussian Integral Identity (Eq. 52) -/

/-- Closed-form short-time analytical remainder `u^a(x, t) ≃ r(x, t)` in eq. (52) of
Example 6.1 (`l = 10`, `u₀ = 5`, `a = 1 / 2`). -/
def tentRemainder10 (x t : ℝ) : ℝ :=
  (1 / 4 : ℝ) *
    ((x - 10) * TauCeti.Real.erf ((-10 + x) / Real.sqrt t) +
      (-2 * x + 10) * TauCeti.Real.erf ((-5 + x) / Real.sqrt t) +
      x * TauCeti.Real.erf (x / Real.sqrt t)) +
    (Real.sqrt t / (4 * Real.sqrt Real.pi)) *
      (-2 * Real.exp (-((x - 5) ^ 2 / t)) +
        Real.exp (-((x - 10) ^ 2 / t)) +
        Real.exp (-(x ^ 2 / t)))

/-- Unfolding lemma for `tentRemainder10`. -/
theorem tentRemainder10_def (x t : ℝ) :
    tentRemainder10 x t =
      (1 / 4 : ℝ) *
        ((x - 10) * TauCeti.Real.erf ((-10 + x) / Real.sqrt t) +
          (-2 * x + 10) * TauCeti.Real.erf ((-5 + x) / Real.sqrt t) +
          x * TauCeti.Real.erf (x / Real.sqrt t)) +
        (Real.sqrt t / (4 * Real.sqrt Real.pi)) *
          (-2 * Real.exp (-((x - 5) ^ 2 / t)) +
            Real.exp (-((x - 10) ^ 2 / t)) +
            Real.exp (-(x ^ 2 / t))) :=
  rfl

private lemma hasDerivAt_gaussAffineAntideriv (A B x : ℝ) {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    HasDerivAt
      (fun z : ℝ ↦
        -(A * Real.sqrt t / (2 * Real.sqrt Real.pi)) * Real.exp (-((z - x) ^ 2 / t)) +
          ((A * x + B) / 2) * TauCeti.Real.erf ((z - x) / Real.sqrt t))
      (((A * ξ + B) / Real.sqrt (Real.pi * t)) * Real.exp (-((ξ - x) ^ 2 / t))) ξ := by
  have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsub : HasDerivAt (fun z : ℝ ↦ z - x) 1 ξ := (hasDerivAt_id' ξ).sub_const x
  have hexp_arg : HasDerivAt (fun z : ℝ ↦ -((z - x) ^ 2 / t)) (-2 * (ξ - x) / t) ξ := by
    convert ((hsub.pow 2).div_const t).neg using 1
    ring
  have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-((z - x) ^ 2 / t)))
      ((-2 * (ξ - x) / t) * Real.exp (-((ξ - x) ^ 2 / t))) ξ := by
    simpa only [mul_comm (Real.exp _)] using hexp_arg.exp
  have h2 : HasDerivAt (fun z : ℝ ↦ TauCeti.Real.erf ((z - x) / Real.sqrt t))
      ((2 / Real.sqrt Real.pi * Real.exp (-((ξ - x) ^ 2 / t))) * (1 / Real.sqrt t)) ξ := by
    have hcomp := (TauCeti.Real.hasDerivAt_erf ((ξ - x) / Real.sqrt t)).comp ξ
      (hsub.div_const (Real.sqrt t))
    rw [div_pow, Real.sq_sqrt ht.le] at hcomp
    exact hcomp
  refine ((h1.const_mul (-(A * Real.sqrt t / (2 * Real.sqrt Real.pi)))).add
    (h2.const_mul ((A * x + B) / 2))).congr_deriv ?_
  rw [Real.sqrt_mul Real.pi_pos.le t]
  field_simp [ht.ne', hst_ne, hspi_ne]
  rw [Real.sq_sqrt ht.le]
  ring

/-- Exact Gaussian integral evaluation of `tentRemainder10 x t` matching eq. (52) for all `x : ℝ`
and `0 < t`. -/
theorem tentRemainder10_eq_gaussian_integral (x : ℝ) {t : ℝ} (ht : 0 < t) :
    tentRemainder10 x t = tentRemainder (1 / 2) 10 5 x t := by
  rw [tentRemainder_def]
  have hpref : 1 / (2 * (1 / 2 : ℝ) * Real.sqrt (Real.pi * t)) = 1 / Real.sqrt (Real.pi * t) := by
    ring
  rw [hpref]
  have hcont : Continuous (fun ξ : ℝ ↦
      tentPhi 10 5 ξ * Real.exp (-((ξ - x) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2 * t)))) :=
    (continuous_tentPhi 10 5).mul (by fun_prop)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 5) (hcont.intervalIntegrable (μ := volume) 5 10)
  have hI1 : (1 / Real.sqrt (Real.pi * t)) *
      (∫ ξ in (0 : ℝ)..5,
        tentPhi 10 5 ξ * Real.exp (-((ξ - x) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2 * t)))) =
      (∫ ξ in (0 : ℝ)..5,
        (((1 / 2 : ℝ) * ξ + 0) / Real.sqrt (Real.pi * t)) * Real.exp (-((ξ - x) ^ 2 / t))) := by
    rw [← intervalIntegral.integral_const_mul (μ := volume)]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hξ
    change (1 / Real.sqrt (Real.pi * t)) *
        (tentPhi10 ξ * Real.exp (-((ξ - x) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2 * t)))) = _
    rw [tentPhi10_le hξ.2]
    ring_nf
  have hI2 : (1 / Real.sqrt (Real.pi * t)) *
      (∫ ξ in (5 : ℝ)..10,
        tentPhi 10 5 ξ * Real.exp (-((ξ - x) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2 * t)))) =
      (∫ ξ in (5 : ℝ)..10,
        (((-1 / 2 : ℝ) * ξ + 5) / Real.sqrt (Real.pi * t)) * Real.exp (-((ξ - x) ^ 2 / t))) := by
    rw [← intervalIntegral.integral_const_mul (μ := volume)]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hξ
    change (1 / Real.sqrt (Real.pi * t)) *
        (tentPhi10 ξ * Real.exp (-((ξ - x) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2 * t)))) = _
    rcases eq_or_lt_of_le hξ.1 with rfl | hgt
    · rw [tentPhi10_five]
      ring_nf
    · rw [tentPhi10_gt hgt]
      ring_nf
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ _ ↦ hasDerivAt_gaussAffineAntideriv (1 / 2) 0 x ht ξ)
    (Continuous.intervalIntegrable (by fun_prop) 0 5)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ _ ↦ hasDerivAt_gaussAffineAntideriv (-1 / 2) 5 x ht ξ)
    (Continuous.intervalIntegrable (by fun_prop) 5 10)
  rw [← hsplit, mul_add, hI1, hI2, hftc1, hftc2, tentRemainder10_def]
  rw [show (0 - x) / Real.sqrt t = -(x / Real.sqrt t) by ring,
    show (5 - x) / Real.sqrt t = -((-5 + x) / Real.sqrt t) by ring,
    show (10 - x) / Real.sqrt t = -((-10 + x) / Real.sqrt t) by ring,
    TauCeti.Real.erf_neg, TauCeti.Real.erf_neg, TauCeti.Real.erf_neg,
    show (0 - x) ^ 2 = x ^ 2 by ring,
    show (5 - x) ^ 2 = (x - 5) ^ 2 by ring,
    show (10 - x) ^ 2 = (x - 10) ^ 2 by ring]
  ring

/-- Left boundary evaluation of `tentRemainder10` at `x = 0`. -/
theorem tentRemainder10_zero_x (t : ℝ) :
    tentRemainder10 0 t =
      (5 / 2 : ℝ) * TauCeti.Real.erf (10 / Real.sqrt t) -
        (5 / 2 : ℝ) * TauCeti.Real.erf (5 / Real.sqrt t) +
        (Real.sqrt t / (4 * Real.sqrt Real.pi)) *
          (1 - 2 * Real.exp (-25 / t) + Real.exp (-100 / t)) := by
  rw [tentRemainder10_def]
  simp only [zero_sub, add_zero, mul_zero, zero_mul, zero_pow two_ne_zero, zero_div, neg_zero,
    Real.exp_zero]
  rw [show (-10 : ℝ) / Real.sqrt t = -(10 / Real.sqrt t) by ring,
    show (-5 : ℝ) / Real.sqrt t = -(5 / Real.sqrt t) by ring,
    TauCeti.Real.erf_neg, TauCeti.Real.erf_neg]
  simp only [neg_sq, ← neg_div]
  norm_num
  ring

/-- Exact time derivative of `tentRemainder10 0` on `(0, ∞)`:
`d/dt r(0, t) = (1 / (8 √(π t))) (1 - 2 exp(-25 / t) + exp(-100 / t))`. -/
theorem hasDerivAt_tentRemainder10_zero {t : ℝ} (ht : 0 < t) :
    HasDerivAt (tentRemainder10 0)
      ((1 / (8 * Real.sqrt (Real.pi * t))) *
        (1 - 2 * Real.exp (-25 / t) + Real.exp (-100 / t))) t := by
  have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have herf_deriv : ∀ c : ℝ,
      HasDerivAt (fun τ : ℝ ↦ TauCeti.Real.erf (c / Real.sqrt τ))
        (-(c / (Real.sqrt Real.pi * t * Real.sqrt t)) * Real.exp (-c ^ 2 / t)) t := fun c ↦ by
    have hinv : HasDerivAt (fun τ : ℝ ↦ c / Real.sqrt τ) (-c / (2 * t * Real.sqrt t)) t := by
      refine ((((Real.hasDerivAt_sqrt ht.ne').inv hst_ne).const_mul c).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ (div_eq_mul_inv c (Real.sqrt τ)).symm)).congr_deriv ?_
      field_simp [hst_ne]
      rw [Real.sq_sqrt ht.le]
    have hcomp := (TauCeti.Real.hasDerivAt_erf (c / Real.sqrt t)).comp t hinv
    refine hcomp.congr_deriv ?_
    rw [div_pow, Real.sq_sqrt ht.le]
    field_simp [ht.ne', hst_ne, hspi_ne]
  have hexp_deriv : ∀ c : ℝ,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (-c / τ)) ((c / t ^ 2) * Real.exp (-c / t)) t := fun c ↦ by
    have harg : HasDerivAt (fun τ : ℝ ↦ -c / τ) (c / t ^ 2) t := by
      refine ((((hasDerivAt_id' t).inv ht.ne').const_mul (-c)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ (div_eq_mul_inv (-c) τ).symm)).congr_deriv ?_
      ring
    simpa only [mul_comm (Real.exp _)] using harg.exp
  have hsqrt_deriv : HasDerivAt (fun τ : ℝ ↦ Real.sqrt τ / (4 * Real.sqrt Real.pi))
      ((2 * Real.sqrt t)⁻¹ / (4 * Real.sqrt Real.pi)) t :=
    ((Real.hasDerivAt_sqrt ht.ne').div_const (4 * Real.sqrt Real.pi)).congr_deriv
      (by rw [one_div])
  have hbracket : HasDerivAt (fun τ : ℝ ↦ 1 - 2 * Real.exp (-25 / τ) + Real.exp (-100 / τ))
      (-(2 * ((25 / t ^ 2) * Real.exp (-25 / t))) + (100 / t ^ 2) * Real.exp (-100 / t)) t :=
    (((hexp_deriv 25).const_mul 2).const_sub 1).add (hexp_deriv 100)
  have hcomb := (((herf_deriv 10).const_mul (5 / 2 : ℝ)).sub
    ((herf_deriv 5).const_mul (5 / 2 : ℝ))).add (hsqrt_deriv.mul hbracket)
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    rw [tentRemainder10_zero_x τ]
  · rw [Real.sqrt_mul Real.pi_pos.le t, show (10 : ℝ) ^ 2 = 100 by norm_num,
      show (5 : ℝ) ^ 2 = 25 by norm_num]
    generalize Real.exp (-100 / t) = E1
    generalize Real.exp (-25 / t) = E2
    field_simp [ht.ne', hst_ne, hspi_ne]
    rw [Real.sq_sqrt ht.le]
    ring

private lemma tendsto_const_div_sqrt_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ c / Real.sqrt t) (𝓝[>] 0) atTop := by
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hsqrt0, eventually_nhdsWithin_of_forall fun t ht ↦ Real.sqrt_pos.mpr ht⟩
  have hmul : Tendsto (fun t : ℝ ↦ c * (Real.sqrt t)⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_inv_nhdsGT_zero.comp hsqrt)
  exact hmul.congr' (Eventually.of_forall fun t ↦ (div_eq_mul_inv c (Real.sqrt t)).symm)

private lemma tendsto_const_div_sqrt_atBot {c : ℝ} (hc : c < 0) :
    Tendsto (fun t : ℝ ↦ c / Real.sqrt t) (𝓝[>] 0) atBot := by
  simpa only [neg_div, neg_neg] using
    Filter.tendsto_neg_atBot_iff.mpr (tendsto_const_div_sqrt_atTop (neg_pos.mpr hc))

private lemma tendsto_sqrt_mul_exp_nhdsGT (d : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sqrt t * Real.exp (-(d ^ 2 / t))) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt0 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t _ ↦ by positivity)
    (eventually_nhdsWithin_of_forall fun t ht ↦ ?_) hsqrt0
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hexp : Real.exp (-(d ^ 2 / t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg t)).trans_eq (mul_one _)

/-- Short-time convergence of `tentRemainder10 x t` to the initial tent profile `tentPhi10 x`
as `t -> 0+` for every `x ∈ [0, 10]`. -/
theorem tendsto_tentRemainder10_nhdsGT {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 10) :
    Tendsto (tentRemainder10 x) (𝓝[>] 0) (𝓝 (tentPhi10 x)) := by
  have hgauss : Tendsto (fun t : ℝ ↦
      (Real.sqrt t / (4 * Real.sqrt Real.pi)) *
        (-2 * Real.exp (-((x - 5) ^ 2 / t)) +
          Real.exp (-((x - 10) ^ 2 / t)) +
          Real.exp (-(x ^ 2 / t)))) (𝓝[>] 0) (𝓝 0) := by
    have hsum := (((tendsto_sqrt_mul_exp_nhdsGT (x - 5)).const_mul (-2 : ℝ)).add
      (tendsto_sqrt_mul_exp_nhdsGT (x - 10))).add (tendsto_sqrt_mul_exp_nhdsGT x)
    convert hsum.div_const (4 * Real.sqrt Real.pi) using 1
    · ext t
      ring
    · norm_num
  have herf1 : Tendsto (fun t : ℝ ↦ TauCeti.Real.erf ((-10 + x) / Real.sqrt t))
      (𝓝[>] 0) (𝓝 (if x = 10 then 0 else -1)) := by
    rcases eq_or_lt_of_le hx.2 with rfl | hx10
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx10.ne]
      exact TauCeti.Real.tendsto_erf_atBot.comp (tendsto_const_div_sqrt_atBot (by linarith))
  have herf2 : Tendsto (fun t : ℝ ↦ TauCeti.Real.erf ((-5 + x) / Real.sqrt t))
      (𝓝[>] 0) (𝓝 (if x < 5 then -1 else if x = 5 then 0 else 1)) := by
    rcases lt_trichotomy x 5 with hx5 | rfl | hx5
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx5 h]
      exact TauCeti.Real.tendsto_erf_atBot.comp (tendsto_const_div_sqrt_atBot (by linarith))
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hx5),
        ite_eq_right_iff.mpr fun h ↦ absurd h hx5.ne']
      exact TauCeti.Real.tendsto_erf_atTop.comp (tendsto_const_div_sqrt_atTop (by linarith))
  have herf3 : Tendsto (fun t : ℝ ↦ TauCeti.Real.erf (x / Real.sqrt t))
      (𝓝[>] 0) (𝓝 (if x = 0 then 0 else 1)) := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0.ne']
      exact TauCeti.Real.tendsto_erf_atTop.comp (tendsto_const_div_sqrt_atTop hx0)
  have hmain := ((((herf1.const_mul (x - 10)).add
    (herf2.const_mul (-2 * x + 10))).add
    (herf3.const_mul x)).const_mul (1 / 4 : ℝ)).add hgauss
  convert hmain.congr' (Eventually.of_forall fun t ↦ (tentRemainder10_def x t).symm) using 2
  rcases lt_trichotomy x 5 with hx5 | rfl | hx5
  · rw [tentPhi10_le hx5.le, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith : x ≠ 10),
      ite_eq_left_iff.mpr fun h ↦ absurd hx5 h]
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0.ne']
      ring
  · norm_num
  · rw [tentPhi10_gt hx5, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hx5),
      ite_eq_right_iff.mpr fun h ↦ absurd h hx5.ne',
      ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith : x ≠ 0)]
    rcases eq_or_lt_of_le hx.2 with rfl | hx10
    · norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx10.ne]
      ring

/-! ### Section 2: Short-Time Boundary Flux Approximations and Volterra Convolution (Eq. 53) -/

/-- Short-time left boundary flux approximation `u_x^a(0, t)` in eq. (53) of Example 6.1:
`u_x^a(0, t) = -(1 / 2) erf(10 / √t) + erf(5 / √t)`. -/
def tentFluxApprox010 (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * TauCeti.Real.erf (10 / Real.sqrt t) +
    TauCeti.Real.erf (5 / Real.sqrt t)

/-- Unfolding lemma for `tentFluxApprox010`. -/
theorem tentFluxApprox010_def (t : ℝ) :
    tentFluxApprox010 t =
      -(1 / 2 : ℝ) * TauCeti.Real.erf (10 / Real.sqrt t) +
        TauCeti.Real.erf (5 / Real.sqrt t) :=
  rfl

/-- Short-time right boundary flux approximation `u_x^a(10, t) = -u_x^a(0, t)` in eq. (53) of
Example 6.1. -/
def tentFluxApprox1010 (t : ℝ) : ℝ := -tentFluxApprox010 t

/-- Unfolding lemma for `tentFluxApprox1010`. -/
theorem tentFluxApprox1010_def (t : ℝ) :
    tentFluxApprox1010 t = -tentFluxApprox010 t :=
  rfl

/-- Antisymmetry `tentFluxApprox010 t = -tentFluxApprox1010 t` from eq. (53). -/
@[simp]
theorem tentFluxApprox010_eq_neg_tentFluxApprox1010 (t : ℝ) :
    tentFluxApprox010 t = -tentFluxApprox1010 t := by
  rw [tentFluxApprox1010_def, neg_neg]

private lemma tentFluxApprox010_eq_erfc (t : ℝ) :
    tentFluxApprox010 t =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * TauCeti.Real.erfc (20 / (2 * Real.sqrt t)) -
        TauCeti.Real.erfc (10 / (2 * Real.sqrt t)) := by
  rw [tentFluxApprox010_def, TauCeti.Real.erfc_def, TauCeti.Real.erfc_def,
    show (20 : ℝ) / (2 * Real.sqrt t) = 10 / Real.sqrt t by ring,
    show (10 : ℝ) / (2 * Real.sqrt t) = 5 / Real.sqrt t by ring]
  ring

private lemma integrableOn_exp_neg_mul_erfc_div_two_sqrt {c p : ℝ} (hp : 0 < p) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-p * t) * TauCeti.Real.erfc (c / (2 * Real.sqrt t))) (Ioi 0) := by
  refine LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi (C := 2) (σ := 0) ?_
    (fun t _ ↦ ?_) hp
  · exact (TauCeti.Real.continuous_erfc.measurable.comp
      (measurable_const.div (measurable_const.mul continuous_sqrt.measurable))).aestronglyMeasurable
  · rw [abs_of_pos (TauCeti.Real.erfc_pos _), zero_mul, Real.exp_zero, mul_one]
    exact (TauCeti.Real.erfc_lt_two _).le

private lemma integrableOn_exp_neg_mul_tentFluxApprox010 {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * tentFluxApprox010 t) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (1 / 2 : ℝ)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hp).mul_const _
  have h2 : IntegrableOn
      (fun t : ℝ ↦
        Real.exp (-p * t) * ((1 / 2 : ℝ) * TauCeti.Real.erfc (20 / (2 * Real.sqrt t))))
      (Ioi 0) :=
    ((integrableOn_exp_neg_mul_erfc_div_two_sqrt hp).const_mul (1 / 2 : ℝ)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by ring)
  have h3 : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-p * t) * TauCeti.Real.erfc (10 / (2 * Real.sqrt t))) (Ioi 0) :=
    integrableOn_exp_neg_mul_erfc_div_two_sqrt hp
  refine ((h1.add h2).sub h3).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [tentFluxApprox010_eq_erfc]
  ring

/-- Exact unilateral real Laplace transform of the short-time boundary flux `tentFluxApprox010` for
`0 < p`, matching the reduced-denominator Laplace transform `(1 + exp(-20 √p)) * tentLaplaceUx010 p`
from eq. (51). -/
theorem realLaplaceTransform_tentFluxApprox010 {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform tentFluxApprox010 p =
      (1 - 2 * Real.exp (-10 * Real.sqrt p) + Real.exp (-20 * Real.sqrt p)) / (2 * p) := by
  let f1 : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ) * (1 : ℝ)
  let f2 : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * TauCeti.Real.erfc (20 / (2 * Real.sqrt t))
  let f3 : ℝ → ℝ := fun t ↦ TauCeti.Real.erfc (10 / (2 * Real.sqrt t))
  have hcongr : EqOn tentFluxApprox010 ((f1 + f2) - f3) (Ioi 0) := fun t _ ↦ by
    dsimp [f1, f2, f3]
    rw [tentFluxApprox010_eq_erfc]
    ring
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * f1 t) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hp).mul_const _
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * f2 t) (Ioi 0) :=
    ((integrableOn_exp_neg_mul_erfc_div_two_sqrt hp).const_mul (1 / 2 : ℝ)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by dsimp [f2]; ring)
  have h12 : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (f1 + f2) t) (Ioi 0) :=
    (h1.add h2).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
      dsimp only [Pi.add_apply]; ring)
  have h3 : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * f3 t) (Ioi 0) :=
    integrableOn_exp_neg_mul_erfc_div_two_sqrt hp
  rw [LaplaceTransform.realLaplaceTransform_congr hcongr p,
    LaplaceTransform.realLaplaceTransform_sub h12 h3,
    LaplaceTransform.realLaplaceTransform_add h1 h2]
  dsimp only [f1, f2, f3]
  rw [LaplaceTransform.realLaplaceTransform_const_mul,
    LaplaceTransform.realLaplaceTransform_const_mul,
    LaplaceTransform.realLaplaceTransform_one hp,
    LaplaceTransform.realLaplaceTransform_erfc_div_two_sqrt (by norm_num) hp,
    LaplaceTransform.realLaplaceTransform_erfc_div_two_sqrt (by norm_num) hp]
  field_simp [hp.ne']
  ring

/-- Relation between the Laplace transform of the short-time boundary flux `tentFluxApprox010` and
the exact Laplace-domain boundary derivative `tentLaplaceUx010 p` in eq. (51):
`L{u_x^a(0, ·)}(p) = (1 + exp(-20 √p)) * U_x(0, p)`. -/
theorem realLaplaceTransform_tentFluxApprox010_eq_mul_tentLaplaceUx010 {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform tentFluxApprox010 p =
      (Real.exp (-20 * Real.sqrt p) + 1) * tentLaplaceUx010 p := by
  have hden : Real.exp (-20 * Real.sqrt p) + 1 ≠ 0 := (add_pos (Real.exp_pos _) one_pos).ne'
  rw [realLaplaceTransform_tentFluxApprox010 hp, tentLaplaceUx010_def]
  field_simp [hp.ne', hden]
  ring

private noncomputable def fluxKernel0 (τ : ℝ) : ℝ :=
  (1 / (8 * Real.sqrt (Real.pi * τ))) *
    (1 - 2 * Real.exp (-25 / τ) + Real.exp (-100 / τ))

private lemma fluxKernel0_eq_heatSingleLayerKernel {τ : ℝ} (hτ : 0 < τ) :
    fluxKernel0 τ =
      (1 / 2 : ℝ) *
        (LaplaceTransform.heatSingleLayerKernel (1 / 2) 0 0 τ -
          2 * LaplaceTransform.heatSingleLayerKernel (1 / 2) 0 5 τ +
          LaplaceTransform.heatSingleLayerKernel (1 / 2) 0 10 τ) := by
  dsimp [fluxKernel0]
  simp only [LaplaceTransform.heatSingleLayerKernel_def, neg_zero, zero_mul, zero_sub]
  have hpi : 0 < Real.sqrt (Real.pi * τ) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hτ)
  rw [show (0 : ℝ) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2 * τ) = 0 by ring, neg_zero, Real.exp_zero,
    show (5 : ℝ) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2 * τ) = 25 / τ by ring,
    show (10 : ℝ) ^ 2 / (4 * (1 / 2 : ℝ) ^ 2 * τ) = 100 / τ by ring]
  field_simp [hpi.ne']
  ring

private lemma intervalIntegrable_inv_sqrt_one_sub_mul :
    IntervalIntegrable (fun θ : ℝ ↦ 4 / Real.sqrt ((1 - θ) * θ)) volume 0 1 := by
  have hleft : IntervalIntegrable (fun θ : ℝ ↦ 4 / Real.sqrt ((1 - θ) * θ)) volume 0 (1 / 2) := by
    have hdom : IntervalIntegrable (fun θ : ℝ ↦ (4 * Real.sqrt 2) * θ ^ (-(1 / 2 : ℝ)))
        volume 0 (1 / 2) :=
      (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := 1 / 2) (r := -(1 / 2 : ℝ)) (by norm_num)).const_mul _
    refine hdom.mono_fun
      (by fun_prop : Measurable fun θ : ℝ ↦ 4 / Real.sqrt ((1 - θ) * θ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le (by norm_num)] at hθ
    have hθ_pos : 0 < θ := hθ.1
    have hsq : Real.sqrt θ / Real.sqrt 2 ≤ Real.sqrt ((1 - θ) * θ) := by
      rw [← Real.sqrt_div hθ_pos.le 2]
      exact Real.sqrt_le_sqrt (by nlinarith [hθ.2])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hstep : 4 / Real.sqrt ((1 - θ) * θ) ≤ 4 / (Real.sqrt θ / Real.sqrt 2) :=
      div_le_div_of_nonneg_left (by norm_num)
        (div_pos (Real.sqrt_pos.mpr hθ_pos) (Real.sqrt_pos.mpr zero_lt_two)) hsq
    refine hstep.trans_eq ?_
    rw [Real.rpow_neg hθ_pos.le, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity)]
    field_simp [(Real.sqrt_pos.mpr hθ_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  have hright : IntervalIntegrable (fun θ : ℝ ↦ 4 / Real.sqrt ((1 - θ) * θ)) volume (1 / 2) 1 := by
    have hdom : IntervalIntegrable (fun θ : ℝ ↦ (4 * Real.sqrt 2) * (1 - θ) ^ (-(1 / 2 : ℝ)))
        volume (1 / 2) 1 := by
      have hr := (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := 1 / 2) (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left 1
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at hr
      exact hr.symm.const_mul _
    refine hdom.mono_fun
      (by fun_prop : Measurable fun θ : ℝ ↦ 4 / Real.sqrt ((1 - θ) * θ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le (by norm_num)] at hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
    · simp
    · have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
      have hsq : Real.sqrt (1 - θ) / Real.sqrt 2 ≤ Real.sqrt ((1 - θ) * θ) := by
        rw [← Real.sqrt_div h1θ_pos.le 2]
        exact Real.sqrt_le_sqrt (by nlinarith [hθ.1])
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hstep : 4 / Real.sqrt ((1 - θ) * θ) ≤ 4 / (Real.sqrt (1 - θ) / Real.sqrt 2) :=
        div_le_div_of_nonneg_left (by norm_num)
          (div_pos (Real.sqrt_pos.mpr h1θ_pos) (Real.sqrt_pos.mpr zero_lt_two)) hsq
      refine hstep.trans_eq ?_
      rw [Real.rpow_neg h1θ_pos.le, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity)]
      field_simp [(Real.sqrt_pos.mpr h1θ_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  exact hleft.trans hright

private lemma continuousOn_conv_fluxKernel0 :
    ContinuousOn
      (fun t : ℝ ↦
        4 * MeasureTheory.posConvolution (fun τ : ℝ ↦ (Real.sqrt (Real.pi * τ))⁻¹)
          fluxKernel0 (ContinuousLinearMap.mul ℝ ℝ) volume t)
      (Ioi 0) := by
  let F : ℝ → ℝ → ℝ := fun t θ ↦
    (1 / Real.sqrt ((1 - θ) * θ)) *
      (1 - 2 * Real.exp (-25 / (t * θ)) + Real.exp (-100 / (t * θ)))
  have hconv_eq : ∀ t : ℝ, 0 < t →
      4 * MeasureTheory.posConvolution (fun τ : ℝ ↦ (Real.sqrt (Real.pi * τ))⁻¹)
        fluxKernel0 (ContinuousLinearMap.mul ℝ ℝ) volume t =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..1, F t θ := fun t ht ↦ by
    rw [posConvolution_mul_eq_intervalIntegral_swap_of_nonneg _ _ ht.le]
    have hsub : (∫ θ in (0 : ℝ)..1,
        (Real.sqrt (Real.pi * (t - t * θ)))⁻¹ * fluxKernel0 (t * θ)) =
        t⁻¹ * ∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * (t - τ)))⁻¹ * fluxKernel0 τ := by
      have hc := intervalIntegral.integral_comp_mul_left
        (fun τ : ℝ ↦ (Real.sqrt (Real.pi * (t - τ)))⁻¹ * fluxKernel0 τ) ht.ne'
        (a := (0 : ℝ)) (b := 1)
      simpa [mul_zero, mul_one, smul_eq_mul] using hc
    have hmul : (∫ τ in (0 : ℝ)..t, (Real.sqrt (Real.pi * (t - τ)))⁻¹ * fluxKernel0 τ) =
        t * ∫ θ in (0 : ℝ)..1,
          (Real.sqrt (Real.pi * (t - t * θ)))⁻¹ * fluxKernel0 (t * θ) := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    rw [hmul, ← intervalIntegral.integral_const_mul (1 / (2 * Real.pi)),
      ← intervalIntegral.integral_const_mul t, ← intervalIntegral.integral_const_mul (4 : ℝ)]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
    · simp [F, fluxKernel0]
    · rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
      · simp [F, fluxKernel0]
      · have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
        dsimp [F, fluxKernel0]
        rw [show Real.pi * (t - t * θ) = (Real.pi * t) * (1 - θ) by ring,
          show Real.pi * (t * θ) = (Real.pi * t) * θ by ring,
          Real.sqrt_mul (mul_pos Real.pi_pos ht).le (1 - θ),
          Real.sqrt_mul (mul_pos Real.pi_pos ht).le θ,
          Real.sqrt_mul h1θ.le θ]
        have hst : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)
        have hs1 : 0 < Real.sqrt (1 - θ) := Real.sqrt_pos.mpr h1θ
        have hs2 : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ0
        generalize Real.exp (-25 / (t * θ)) = E1
        generalize Real.exp (-100 / (t * θ)) = E2
        field_simp [ht.ne', hθ0.ne', h1θ.ne', hst.ne', hs1.ne', hs2.ne']
        rw [Real.sq_sqrt (mul_pos ht Real.pi_pos).le]
        ring
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := mem_Ioi.mp ht₀
  have hint_cont : ContinuousAt (fun t : ℝ ↦ ∫ θ in (0 : ℝ)..1, F t θ) t₀ := by
    have ht₀_half : t₀ / 2 < t₀ := half_lt_self ht₀_pos
    have ht₀_two : t₀ < 2 * t₀ := lt_two_mul_self ht₀_pos
    refine intervalIntegral.continuousAt_of_dominated_interval
      (Eventually.of_forall fun t ↦ (by fun_prop : Measurable (F t)).aestronglyMeasurable)
      ?_ intervalIntegrable_inv_sqrt_one_sub_mul ?_
    · filter_upwards [Ioo_mem_nhds ht₀_half ht₀_two] with t ht
      refine Eventually.of_forall fun θ hθ ↦ ?_
      rw [uIoc_of_le zero_le_one] at hθ
      have ht_pos : 0 < t := by linarith [ht.1]
      have hθ_pos : 0 < θ := hθ.1
      have hsqrt_nn : 0 ≤ Real.sqrt ((1 - θ) * θ) := Real.sqrt_nonneg _
      have he1 : Real.exp (-25 / (t * θ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      have he2 : Real.exp (-100 / (t * θ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      have hbr : |1 - 2 * Real.exp (-25 / (t * θ)) + Real.exp (-100 / (t * θ))| ≤ 4 := by
        rw [abs_le]
        exact ⟨by linarith [Real.exp_pos (-25 / (t * θ)), Real.exp_pos (-100 / (t * θ))],
          by linarith [Real.exp_pos (-25 / (t * θ))]⟩
      rw [Real.norm_eq_abs]
      dsimp [F]
      rw [abs_mul, abs_div, abs_one, abs_of_nonneg hsqrt_nn, div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right hbr hsqrt_nn
    · refine Eventually.of_forall fun θ hθ ↦ ?_
      rw [uIoc_of_le zero_le_one] at hθ
      have hne : t₀ * θ ≠ 0 := mul_ne_zero ht₀_pos.ne' hθ.1.ne'
      dsimp [F]
      fun_prop (disch := exact hne)
  exact ((continuousAt_const.mul hint_cont).continuousWithinAt.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun t ht ↦ hconv_eq t (mem_Ioi.mp ht))
    (hconv_eq t₀ ht₀_pos))

/-- Causal Volterra convolution representation of the short-time boundary flux `tentFluxApprox010`
for all `0 < t`:
`u_x^a(0, t) = 4 * ((τ ↦ (√(π τ))⁻¹) *_+ (τ ↦ d/dτ r(0, τ)))(t)`. -/
theorem tentFluxApprox010_eq_convolution {t : ℝ} (ht : 0 < t) :
    tentFluxApprox010 t =
      4 * MeasureTheory.posConvolution
        (fun τ : ℝ ↦ (Real.sqrt (Real.pi * τ))⁻¹)
        (fun τ : ℝ ↦ deriv (tentRemainder10 0) τ)
        (ContinuousLinearMap.mul ℝ ℝ) volume t := by
  let f : ℝ → ℝ := fun τ ↦ (Real.sqrt (Real.pi * τ))⁻¹
  let g₁ : ℝ → ℝ := fun τ ↦ deriv (tentRemainder10 0) τ
  let g₂ : ℝ → ℝ := fluxKernel0
  let lhs : ℝ → ℝ := tentFluxApprox010
  let rhs : ℝ → ℝ := fun τ ↦
    4 * MeasureTheory.posConvolution f g₂ (ContinuousLinearMap.mul ℝ ℝ) volume τ
  have hconv_eq : MeasureTheory.posConvolution f g₁ (ContinuousLinearMap.mul ℝ ℝ) volume t =
      MeasureTheory.posConvolution f g₂ (ContinuousLinearMap.mul ℝ ℝ) volume t := by
    rw [posConvolution_mul_eq_intervalIntegral_swap_of_nonneg f g₁ ht.le,
      posConvolution_mul_eq_intervalIntegral_swap_of_nonneg f g₂ ht.le,
      intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    dsimp only [g₁, g₂]
    rw [(hasDerivAt_tentRemainder10_zero hτ.1).deriv]
    rfl
  rw [hconv_eq]
  change lhs t = rhs t
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) :=
    (by fun_prop : Measurable f).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g₂ (volume.restrict (Ioi (0 : ℝ))) := by
    unfold g₂ fluxKernel0
    fun_prop
  have hf_int : ∀ p : ℝ, 0 < p →
      IntegrableOn (fun τ : ℝ ↦ Real.exp (-p * τ) * f τ) (Ioi 0) := fun p hp ↦ by
    have hp0 : 0 < 0 + p := by simpa only [zero_add] using hp
    refine (LaplaceTransform.integrableOn_exp_neg_mul_heatSingleLayerKernel
      zero_lt_two le_rfl hp0).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_)
    dsimp only [f]
    rw [LaplaceTransform.heatSingleLayerKernel_def, neg_zero, zero_mul, zero_sub,
      zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    have hpi : 0 < Real.sqrt (Real.pi * τ) :=
      Real.sqrt_pos.mpr (mul_pos Real.pi_pos (mem_Ioi.mp hτ))
    field_simp [hpi.ne']
  have hg_int : ∀ p : ℝ, 0 < p →
      IntegrableOn (fun τ : ℝ ↦ Real.exp (-p * τ) * g₂ τ) (Ioi 0) := fun p hp ↦ by
    have hp0 : 0 < 0 + p := by simpa only [zero_add] using hp
    have hk0 := LaplaceTransform.integrableOn_exp_neg_mul_heatSingleLayerKernel
      (a := 1 / 2) (b := 0) (c := 0) (p := p) (by norm_num) le_rfl hp0
    have hk5 := LaplaceTransform.integrableOn_exp_neg_mul_heatSingleLayerKernel
      (a := 1 / 2) (b := 0) (c := 5) (p := p) (by norm_num) (by norm_num) hp0
    have hk10 := LaplaceTransform.integrableOn_exp_neg_mul_heatSingleLayerKernel
      (a := 1 / 2) (b := 0) (c := 10) (p := p) (by norm_num) (by norm_num) hp0
    refine (((hk0.sub (hk5.const_mul 2)).add hk10).const_mul (1 / 2 : ℝ)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply, g₂]
    rw [fluxKernel0_eq_heatSingleLayerKernel (mem_Ioi.mp hτ)]
    ring
  have hconv_spec : ∀ p : ℝ, 0 < p →
      IntegrableOn (fun τ : ℝ ↦ Real.exp (-p * τ) * rhs τ) (Ioi 0) ∧
        LaplaceTransform.realLaplaceTransform rhs p =
          (1 - 2 * Real.exp (-10 * Real.sqrt p) + Real.exp (-20 * Real.sqrt p)) / (2 * p) := by
    intro p hp
    have hp0 : 0 < 0 + p := by simpa only [zero_add] using hp
    obtain ⟨hint, hval⟩ := LaplaceTransform.realLaplaceTransform_posConvolution
      hf_meas hg_meas (hf_int p hp) (hg_int p hp)
    refine ⟨(hint.const_mul 4).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ by dsimp [rhs]; ring), ?_⟩
    have hg_lap : LaplaceTransform.realLaplaceTransform g₂ p =
        (1 - 2 * Real.exp (-10 * Real.sqrt p) + Real.exp (-20 * Real.sqrt p)) /
          (8 * Real.sqrt p) := by
      let K0 : ℝ → ℝ := LaplaceTransform.heatSingleLayerKernel (1 / 2) 0 0
      let K5 : ℝ → ℝ := LaplaceTransform.heatSingleLayerKernel (1 / 2) 0 5
      let K10 : ℝ → ℝ := LaplaceTransform.heatSingleLayerKernel (1 / 2) 0 10
      have hk0 := LaplaceTransform.integrableOn_exp_neg_mul_heatSingleLayerKernel
        (a := 1 / 2) (b := 0) (c := 0) (p := p) (by norm_num) le_rfl hp0
      have hk5 := LaplaceTransform.integrableOn_exp_neg_mul_heatSingleLayerKernel
        (a := 1 / 2) (b := 0) (c := 5) (p := p) (by norm_num) (by norm_num) hp0
      have hk10 := LaplaceTransform.integrableOn_exp_neg_mul_heatSingleLayerKernel
        (a := 1 / 2) (b := 0) (c := 10) (p := p) (by norm_num) (by norm_num) hp0
      have hk5' : IntegrableOn (fun τ : ℝ ↦ Real.exp (-p * τ) * (2 * K5 τ)) (Ioi 0) :=
        (hk5.const_mul 2).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ by
          dsimp only [K5]; ring)
      have hk05 : IntegrableOn
          (fun τ : ℝ ↦ Real.exp (-p * τ) * (K0 - fun t ↦ 2 * K5 t) τ) (Ioi 0) :=
        (hk0.sub (hk5.const_mul 2)).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ by
          dsimp only [Pi.sub_apply]; ring)
      have hcongr_g2 : EqOn g₂
          (fun τ ↦ (1 / 2 : ℝ) * (((K0 - fun t ↦ 2 * K5 t) + K10) τ)) (Ioi 0) :=
        fun τ hτ ↦ by
          dsimp only [Pi.add_apply, Pi.sub_apply, K0, K5, K10, g₂]
          exact fluxKernel0_eq_heatSingleLayerKernel (mem_Ioi.mp hτ)
      rw [LaplaceTransform.realLaplaceTransform_congr hcongr_g2 p,
        LaplaceTransform.realLaplaceTransform_const_mul,
        LaplaceTransform.realLaplaceTransform_add hk05 hk10,
        LaplaceTransform.realLaplaceTransform_sub hk0 hk5',
        LaplaceTransform.realLaplaceTransform_const_mul]
      dsimp only [K0, K5, K10]
      rw [LaplaceTransform.realLaplaceTransform_heatSingleLayerKernel (by norm_num) le_rfl hp0,
        LaplaceTransform.realLaplaceTransform_heatSingleLayerKernel (by norm_num) (by norm_num) hp0,
        LaplaceTransform.realLaplaceTransform_heatSingleLayerKernel (by norm_num) (by norm_num) hp0]
      have hs_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      rw [show (0 + p : ℝ) = p by ring, neg_zero, zero_mul, zero_div, Real.exp_zero,
        show (-5 : ℝ) * Real.sqrt p / (1 / 2 : ℝ) = -10 * Real.sqrt p by ring,
        show (-10 : ℝ) * Real.sqrt p / (1 / 2 : ℝ) = -20 * Real.sqrt p by ring]
      field_simp [hs_ne]
      ring
    dsimp [rhs]
    rw [LaplaceTransform.realLaplaceTransform_const_mul, hval,
      LaplaceTransform.realLaplaceTransform_inv_sqrt_pi_eq_inv_sqrt hp, hg_lap]
    have hs_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    generalize Real.exp (-10 * Real.sqrt p) = E1
    generalize Real.exp (-20 * Real.sqrt p) = E2
    field_simp [hs_ne, hp.ne']
    rw [Real.sq_sqrt hp.le]
    ring
  have hlhs_cont : ContinuousOn lhs (Ioi 0) := by
    unfold lhs tentFluxApprox010
    intro τ hτ
    have hst_ne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr (mem_Ioi.mp hτ)).ne'
    fun_prop (disch := exact hst_ne)
  have hlerch : EqOn lhs rhs (Ioi 0) := by
    refine eq_of_laplace_eq_of_continuousOn (s₀ := 1) hlhs_cont continuousOn_conv_fluxKernel0
      ((integrableOn_exp_neg_mul_tentFluxApprox010 one_pos).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ by
          dsimp [lhs]; simp only [neg_mul]))
      ((hconv_spec 1 one_pos).1.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ by simp only [neg_mul])) ?_
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs
    have hL := realLaplaceTransform_tentFluxApprox010 hs_pos
    have hR := (hconv_spec s hs_pos).2
    rw [LaplaceTransform.realLaplaceTransform_def] at hL hR
    simpa only [← neg_mul] using hL.trans hR.symm
  exact hlerch ht

/-! ### Section 3: Short-Time Boundary Derivative Limits and Eq. (55) Erratum (Eqs. 54--55) -/

/-- Right-hand spatial derivative of `tentPhi10` at the left endpoint `x = 0`:
`∂_x^+ φ(0) = 1 / 2`. -/
theorem derivWithin_tentPhi10_zero :
    derivWithin tentPhi10 (Set.Ici 0) 0 = 1 / 2 := by
  have hlin : HasDerivWithinAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x) (1 / 2) (Set.Ici 0) 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul (1 / 2 : ℝ)).hasDerivWithinAt
  have hev : tentPhi10 =ᶠ[𝓝[≥] (0 : ℝ)] (fun x : ℝ ↦ (1 / 2 : ℝ) * x) :=
    eventuallyEq_of_mem (Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 5)) fun _ hx ↦ tentPhi10_le hx.2
  exact (hlin.congr_of_eventuallyEq hev (by simp)).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Left-hand spatial derivative of `tentPhi10` at the right endpoint `x = 10`:
`∂_x^- φ(10) = -1 / 2`. -/
theorem derivWithin_tentPhi10_ten :
    derivWithin tentPhi10 (Set.Iic 10) 10 = -1 / 2 := by
  have hlin : HasDerivWithinAt (fun x : ℝ ↦ 5 - (1 / 2 : ℝ) * x) (-1 / 2) (Set.Iic 10) 10 := by
    simpa only [mul_one, zero_sub, neg_div] using
      (((hasDerivAt_id' (10 : ℝ)).const_mul (1 / 2 : ℝ)).const_sub 5).hasDerivWithinAt
  have hev : tentPhi10 =ᶠ[𝓝[≤] (10 : ℝ)] (fun x : ℝ ↦ 5 - (1 / 2 : ℝ) * x) :=
    eventuallyEq_of_mem (Ioc_mem_nhdsLE (by norm_num : (5 : ℝ) < 10)) fun _ hx ↦ tentPhi10_gt hx.1
  exact (hlin.congr_of_eventuallyEq hev (by simp; norm_num)).derivWithin
    (uniqueDiffWithinAt_Iic 10)

/-- Short-time limit of `tentFluxApprox010` as `t -> 0+` in eq. (54):
`lim_{t -> 0+} u_x^a(0, t) = 1 / 2 = ∂_x^+ φ(0)`. -/
theorem tendsto_tentFluxApprox010_nhdsGT :
    Tendsto tentFluxApprox010 (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun t : ℝ ↦ TauCeti.Real.erf (10 / Real.sqrt t)) (𝓝[>] 0) (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp (tendsto_const_div_sqrt_atTop (by norm_num))
  have h2 : Tendsto (fun t : ℝ ↦ TauCeti.Real.erf (5 / Real.sqrt t)) (𝓝[>] 0) (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp (tendsto_const_div_sqrt_atTop (by norm_num))
  have hcomb := (h1.const_mul (-(1 / 2 : ℝ))).add h2
  refine (hcomb.congr' (Eventually.of_forall fun t ↦ (tentFluxApprox010_def t).symm)).trans_eq ?_
  norm_num

/-- Short-time limit of `tentFluxApprox1010` as `t -> 0+` (repaired eq. (55)):
`lim_{t -> 0+} u_x^a(10, t) = -1 / 2 = ∂_x^- φ(10)`. -/
theorem tendsto_tentFluxApprox1010_nhdsGT :
    Tendsto tentFluxApprox1010 (𝓝[>] 0) (𝓝 (-1 / 2)) := by
  refine (tendsto_tentFluxApprox010_nhdsGT.neg.congr'
    (Eventually.of_forall fun t ↦ (tentFluxApprox1010_def t).symm)).trans_eq ?_
  norm_num

/-- Strict lower bound `-(1 / 2) < tentFluxApprox1010 t` for every `0 < t`. -/
theorem neg_half_lt_tentFluxApprox1010 {t : ℝ} (ht : 0 < t) :
    -(1 / 2 : ℝ) < tentFluxApprox1010 t := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hlt : 5 / Real.sqrt t < 10 / Real.sqrt t := div_lt_div_of_pos_right (by norm_num) hst
  have herf_lt : TauCeti.Real.erf (5 / Real.sqrt t) < TauCeti.Real.erf (10 / Real.sqrt t) :=
    TauCeti.Real.strictMono_erf hlt
  have herf_one : TauCeti.Real.erf (10 / Real.sqrt t) < 1 :=
    (abs_lt.mp (TauCeti.Real.abs_erf_lt_one (10 / Real.sqrt t))).2
  rw [tentFluxApprox1010_def, tentFluxApprox010_def]
  linarith

/-- Refutation of the `t = 10` evaluation in compiled eq. (55):
`tentFluxApprox1010 10 ≠ -(1 / 2)`. -/
theorem tentFluxApprox1010_ten_ne : tentFluxApprox1010 10 ≠ -(1 / 2 : ℝ) :=
  (neg_half_lt_tentFluxApprox1010 (by norm_num)).ne'

/-- Refutation of the printed `t -> 10` limit in compiled eq. (55):
`¬ Tendsto tentFluxApprox1010 (𝓝 10) (𝓝 (-1 / 2))`. -/
theorem not_tendsto_tentFluxApprox1010_ten :
    ¬ Tendsto tentFluxApprox1010 (𝓝 10) (𝓝 (-1 / 2)) := by
  intro hlim
  have hst : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : ContinuousAt (fun z : ℝ ↦ TauCeti.Real.erf (10 / Real.sqrt z)) 10 :=
    TauCeti.Real.continuous_erf.continuousAt.comp
      (continuousAt_const.div Real.continuous_sqrt.continuousAt hst)
  have h2 : ContinuousAt (fun z : ℝ ↦ TauCeti.Real.erf (5 / Real.sqrt z)) 10 :=
    TauCeti.Real.continuous_erf.continuousAt.comp
      (continuousAt_const.div Real.continuous_sqrt.continuousAt hst)
  have hcont : ContinuousAt tentFluxApprox1010 10 :=
    ((h1.const_mul (-(1 / 2 : ℝ))).add h2).neg
  have hlim' : Tendsto tentFluxApprox1010 (𝓝 10) (𝓝 (-(1 / 2 : ℝ))) := by
    simpa only [neg_div] using hlim
  exact tentFluxApprox1010_ten_ne (tendsto_nhds_unique hcont.tendsto hlim')

end Papers.arxiv_2305_12911
