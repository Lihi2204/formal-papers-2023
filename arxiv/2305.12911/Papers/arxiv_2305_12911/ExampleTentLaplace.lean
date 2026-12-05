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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.Basic
public import Papers.arxiv_2305_12911.ExampleTent
public import Papers.arxiv_2305_12911.Problem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Example 6.1: Laplace-Domain Exact Operational Solution and Operational Matching

Formalization under standard Lean axioms of the Laplace-domain operational solution in
Section 6.1 (Example 6.1, eqs. 48, 50--51) of Anani Kwassi (2023), building on
`Papers/arxiv_2305_12911/ExampleTent.lean`:

1. **General operational remainder and representation** (eq. 48): time-domain Gaussian remainder
   integral `tentRemainder`, representation via `LaplaceTransform.heatSingleLayerKernel`, exact
   Laplace transform `realLaplaceTransform_tentRemainder`, and general operational formula
   `tentLaplaceOperationalRHS`.
2. **Closed-form Laplace-domain operational solution** (eqs. 50--51): piecewise remainder
   `tentLaplaceR10`, exact evaluation of the Laplace remainder
   `tentLaplaceR10_eq_realLaplaceTransform_tentRemainder`, boundary derivatives `tentLaplaceUx010`
   and `tentLaplaceUx1010`, operational solution `tentLaplaceU10`, global $C^1$ regularity
   `contDiff_tentLaplaceU10`, boundary derivative matching, and second-order ODE verification
   `isLaplaceReactionDiffusionBVP_tentLaplaceU10`.
3. **Operational matching with the Fourier series solution**: term-by-term Laplace transform of
   `tentSeries10` and 1D Dirichlet energy uniqueness proving
   `realLaplaceTransform_tentSeries10`.

Time-domain short-time `erf` approximations, causal Volterra convolution, and boundary derivative
limits (eqs. 52--55) are formalized in `Papers/arxiv_2305_12911/ExampleTentShortTime.lean`.

## Main declarations

* `Papers.arxiv_2305_12911.tentRemainder`,
  `Papers.arxiv_2305_12911.realLaplaceTransform_tentRemainder`,
  `Papers.arxiv_2305_12911.tentLaplaceOperationalRHS`: general operational remainder and
  Laplace-domain representation from eq. (48).
* `Papers.arxiv_2305_12911.tentLaplaceR10`, `Papers.arxiv_2305_12911.tentLaplaceUx010`,
  `Papers.arxiv_2305_12911.tentLaplaceUx1010`, `Papers.arxiv_2305_12911.tentLaplaceU10`:
  closed-form Laplace-domain operational solution and boundary fluxes from eqs. (50)--(51).
* `Papers.arxiv_2305_12911.contDiff_tentLaplaceU10`,
  `Papers.arxiv_2305_12911.deriv_tentLaplaceU10_zero`,
  `Papers.arxiv_2305_12911.deriv_tentLaplaceU10_ten`,
  `Papers.arxiv_2305_12911.isLaplaceReactionDiffusionBVP_tentLaplaceU10`,
  `Papers.arxiv_2305_12911.realLaplaceTransform_tentSeries10`: regularity, BVP verification,
  and operational matching theorem.

## Source correspondence

* Compiled `template.tex`, Section 6 (`\label{sec:6}`,
  Example 6.1, eqs. 48, 50--51), `arXiv:2305.12911`.

## Formalization Notes

None in eqs. 48, 50--51 (see `Papers/arxiv_2305_12911/ExampleTentShortTime.lean` for eq. 55).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### Section 1: General Operational Remainder and Representation (Eq. 48) -/

/-- Time-domain Gaussian initial-datum remainder term `r(x, t)` in eqs. (48) and (52):
`(1 / (2 a √(π t))) ∫ ξ in 0..l, φ(ξ) exp(-((ξ - x)² / (4 a² t)))`. -/
def tentRemainder (a l u₀ x t : ℝ) : ℝ :=
  (1 / (2 * a * Real.sqrt (Real.pi * t))) *
    ∫ ξ in (0 : ℝ)..l, tentPhi l u₀ ξ * Real.exp (-((ξ - x) ^ 2 / (4 * a ^ 2 * t)))

/-- Unfolding lemma for `tentRemainder`. -/
theorem tentRemainder_def (a l u₀ x t : ℝ) :
    tentRemainder a l u₀ x t =
      (1 / (2 * a * Real.sqrt (Real.pi * t))) *
        ∫ ξ in (0 : ℝ)..l, tentPhi l u₀ ξ * Real.exp (-((ξ - x) ^ 2 / (4 * a ^ 2 * t))) :=
  rfl

/-- Representation of `tentRemainder` via `LaplaceTransform.heatSingleLayerKernel` for `a ≠ 0` and
`0 < t`. -/
theorem tentRemainder_eq_integral_heatSingleLayerKernel
    {a : ℝ} (ha : a ≠ 0) (l u₀ x : ℝ) {t : ℝ} (ht : 0 < t) :
    tentRemainder a l u₀ x t =
      (a ^ 2)⁻¹ * ∫ ξ in (0 : ℝ)..l,
        tentPhi l u₀ ξ * LaplaceTransform.heatSingleLayerKernel a 0 |ξ - x| t := by
  rw [tentRemainder_def, ← intervalIntegral.integral_const_mul (μ := volume)]
  conv_rhs => rw [← intervalIntegral.integral_const_mul (μ := volume)]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  rw [LaplaceTransform.heatSingleLayerKernel_def, sq_abs]
  simp only [neg_zero, zero_mul, zero_sub]
  have hpi : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht)
  field_simp [ha, hpi.ne']

private lemma abs_tentPhi_le {l : ℝ} (hl : 0 < l) (u₀ : ℝ) {ξ : ℝ}
    (hξ0 : 0 ≤ ξ) (hξl : ξ ≤ l) :
    |tentPhi l u₀ ξ| ≤ |u₀| := by
  rw [tentPhi_def]
  split_ifs with h
  · rw [abs_mul]
    have h1 : |ξ / l| ≤ 1 := by
      rw [abs_div, abs_of_nonneg hξ0, abs_of_pos hl, div_le_one hl]
      exact hξl
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg u₀)).trans_eq (one_mul _)
  · rw [abs_mul]
    have h1 : |(l - ξ) / l| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (sub_nonneg.mpr hξl), abs_of_pos hl, div_le_one hl]
      linarith
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg u₀)).trans_eq (one_mul _)

/-- Exact unilateral real Laplace transform of `t ↦ tentRemainder a l u₀ x t` for `0 < a`, `0 < l`,
and `0 < p`, matching the operational remainder term in eq. (48). -/
theorem realLaplaceTransform_tentRemainder
    {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (u₀ x : ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ tentRemainder a l u₀ x t) p =
      ∫ ξ in (0 : ℝ)..l,
        tentPhi l u₀ ξ * ((1 / (2 * a * Real.sqrt p)) * Real.exp (-|ξ - x| * Real.sqrt p / a)) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) l)
  have : IsFiniteMeasure ν :=
    ⟨by
      dsimp [ν]
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top⟩
  let K : ℝ × ℝ → ℝ := fun q ↦
    Real.exp (-p * q.1) *
      (tentPhi l u₀ q.2 * ((a ^ 2)⁻¹ * LaplaceTransform.heatSingleLayerKernel a 0 |q.2 - x| q.1))
  have hK_meas : Measurable K := by
    refine (by fun_prop : Measurable fun q : ℝ × ℝ ↦ Real.exp (-p * q.1)).mul ?_
    refine ((continuous_tentPhi l u₀).measurable.comp measurable_snd).mul ?_
    refine measurable_const.mul ?_
    simp only [LaplaceTransform.heatSingleLayerKernel_def, neg_zero, zero_mul, zero_sub]
    fun_prop
  have hp0 : 0 < 0 + p := by simpa only [zero_add] using hp
  have hbound_int : IntegrableOn
      (fun t : ℝ ↦
        (l * (|u₀| / (2 * a))) *
          (Real.exp (-p * t) * LaplaceTransform.heatSingleLayerKernel 2 0 0 t))
      (Ioi 0) :=
    (LaplaceTransform.integrableOn_exp_neg_mul_heatSingleLayerKernel
      zero_lt_two le_rfl hp0).const_mul (l * (|u₀| / (2 * a)))
  have hK_int : Integrable K (μ.prod ν) := by
    rw [integrable_prod_iff hK_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ ↦ ?_)
      have hcont : Continuous (fun ξ : ℝ ↦ K (t, ξ)) := by
        dsimp [K]
        simp only [LaplaceTransform.heatSingleLayerKernel_def, neg_zero, zero_mul, zero_sub]
        exact continuous_const.mul ((continuous_tentPhi l u₀).mul
          (continuous_const.mul (continuous_const.mul (by fun_prop))))
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · refine hbound_int.mono' ?_ ?_
      · exact hK_meas.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        have hpt_le : ∀ ξ ∈ Ioc (0 : ℝ) l,
            ‖K (t, ξ)‖ ≤
              (|u₀| / (2 * a)) *
                (Real.exp (-p * t) * LaplaceTransform.heatSingleLayerKernel 2 0 0 t) := by
          intro ξ hξ
          rw [Real.norm_eq_abs]
          dsimp [K]
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (inv_pos.mpr (sq_pos_of_pos ha))]
          have hφ : |tentPhi l u₀ ξ| ≤ |u₀| := abs_tentPhi_le hl u₀ hξ.1.le hξ.2
          have hk1 : |LaplaceTransform.heatSingleLayerKernel a 0 |ξ - x| t| ≤
              a / (2 * Real.sqrt (Real.pi * t)) := by
            rw [LaplaceTransform.heatSingleLayerKernel_def, abs_of_nonneg (by positivity)]
            have hexp : Real.exp (-0 * t - |ξ - x| ^ 2 / (4 * a ^ 2 * t)) ≤ 1 := by
              rw [neg_zero, zero_mul, zero_sub]
              exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
            exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)
          have hk2 : LaplaceTransform.heatSingleLayerKernel 2 0 0 t =
              1 / Real.sqrt (Real.pi * t) := by
            rw [LaplaceTransform.heatSingleLayerKernel_zero_third, neg_zero, zero_mul,
              Real.exp_zero, mul_one]
            have hpi : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos ht_pos)
            field_simp [hpi.ne']
          calc Real.exp (-p * t) * (|tentPhi l u₀ ξ| *
                ((a ^ 2)⁻¹ * |LaplaceTransform.heatSingleLayerKernel a 0 |ξ - x| t|))
              ≤ Real.exp (-p * t) *
                  (|u₀| * ((a ^ 2)⁻¹ * (a / (2 * Real.sqrt (Real.pi * t))))) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                exact mul_le_mul hφ
                  (mul_le_mul_of_nonneg_left hk1 (inv_nonneg.mpr (sq_nonneg a)))
                  (by positivity) (by positivity)
            _ = (|u₀| / (2 * a)) *
                  (Real.exp (-p * t) * LaplaceTransform.heatSingleLayerKernel 2 0 0 t) := by
                rw [hk2]
                field_simp [ha.ne']
        have hcont_t : Continuous (fun ξ : ℝ ↦ ‖K (t, ξ)‖) := by
          dsimp [K]
          simp only [LaplaceTransform.heatSingleLayerKernel_def, neg_zero, zero_mul, zero_sub]
          exact Continuous.norm (continuous_const.mul
            ((continuous_tentPhi l u₀).mul
              (continuous_const.mul (continuous_const.mul (by fun_prop)))))
        have hint_norm : Integrable (fun ξ : ℝ ↦ ‖K (t, ξ)‖) ν :=
          hcont_t.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have hint_le : (∫ ξ : ℝ, ‖K (t, ξ)‖ ∂ν) ≤
            l * ((|u₀| / (2 * a)) *
              (Real.exp (-p * t) * LaplaceTransform.heatSingleLayerKernel 2 0 0 t)) := by
          have h1 := integral_mono_ae hint_norm
            (integrable_const ((|u₀| / (2 * a)) *
              (Real.exp (-p * t) * LaplaceTransform.heatSingleLayerKernel 2 0 0 t)))
            (ae_restrict_of_forall_mem measurableSet_Ioc hpt_le)
          rw [integral_const, smul_eq_mul, Measure.real_def,
            show ν = volume.restrict (Ioc (0 : ℝ) l) from rfl,
            Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hl.le] at h1
          dsimp [ν]
          exact h1
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ξ ↦ norm_nonneg _)]
        exact hint_le.trans_eq (by ring)
  have hswap := integral_integral_swap (f := Function.curry K) hK_int
  have hlhs : (∫ t in Ioi (0 : ℝ), Real.exp (-p * t) * tentRemainder a l u₀ x t) =
      ∫ t : ℝ, ∫ ξ : ℝ, K (t, ξ) ∂ν ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [tentRemainder_eq_integral_heatSingleLayerKernel ha.ne' l u₀ x ht_pos,
      intervalIntegral.integral_of_le hl.le]
    dsimp [K, ν]
    rw [← integral_const_mul ((a ^ 2)⁻¹), ← integral_const_mul (Real.exp (-p * t))]
    refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
    ring
  have hrhs : (∫ ξ : ℝ, ∫ t : ℝ, K (t, ξ) ∂μ ∂ν) =
      ∫ ξ in (0 : ℝ)..l,
        tentPhi l u₀ ξ *
          ((1 / (2 * a * Real.sqrt p)) * Real.exp (-|ξ - x| * Real.sqrt p / a)) := by
    rw [intervalIntegral.integral_of_le hl.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
    have hpull : (∫ t in Ioi (0 : ℝ), K (t, ξ)) =
        (tentPhi l u₀ ξ * (a ^ 2)⁻¹) *
          LaplaceTransform.realLaplaceTransform
            (LaplaceTransform.heatSingleLayerKernel a 0 |ξ - x|) p := by
      rw [LaplaceTransform.realLaplaceTransform_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp [K]
      ring
    rw [hpull, LaplaceTransform.realLaplaceTransform_heatSingleLayerKernel ha (abs_nonneg _) hp0]
    simp only [zero_add]
    field_simp [ha.ne']
  exact hlhs.trans (hswap.trans hrhs)

/-- General Laplace-domain operational solution formula from eq. (48) for the homogeneous
Dirichlet heat problem on `[0, l]` with boundary fluxes `Ux0 = U_x(0, p)`, `Uxl = U_x(l, p)`,
and operational remainder `R = R(x, p)`. -/
def tentLaplaceOperationalRHS (a l x p Ux0 Uxl R : ℝ) : ℝ :=
  (a / (2 * Real.sqrt p)) *
    (Uxl * Real.exp (-(l - x) * Real.sqrt p / a) -
      Ux0 * Real.exp (-x * Real.sqrt p / a)) + R

/-- Unfolding lemma for `tentLaplaceOperationalRHS`. -/
theorem tentLaplaceOperationalRHS_def (a l x p Ux0 Uxl R : ℝ) :
    tentLaplaceOperationalRHS a l x p Ux0 Uxl R =
      (a / (2 * Real.sqrt p)) *
        (Uxl * Real.exp (-(l - x) * Real.sqrt p / a) -
          Ux0 * Real.exp (-x * Real.sqrt p / a)) + R :=
  rfl

/-- Specialization of `tentLaplaceOperationalRHS` to `a = 1 / 2` and `l = 10` matching eq. (50). -/
theorem tentLaplaceOperationalRHS_ten (x p Ux0 Ux10 R : ℝ) :
    tentLaplaceOperationalRHS (1 / 2) 10 x p Ux0 Ux10 R =
      (1 / (4 * Real.sqrt p)) *
        (Ux10 * Real.exp (-2 * (10 - x) * Real.sqrt p) -
          Ux0 * Real.exp (-2 * x * Real.sqrt p)) + R := by
  rw [tentLaplaceOperationalRHS_def]
  ring_nf

/-! ### Section 2: Closed-Form Operational Solution for Example 6.1 (Eqs. 50--51) -/

private lemma rpow_three_halves {p : ℝ} (hp : 0 < p) : p ^ (3 / 2 : ℝ) = p * Real.sqrt p := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- Closed-form piecewise Laplace remainder `R(x, p)` in Example 6.1 (`l = 10`, `u₀ = 5`,
`a = 1 / 2`). -/
def tentLaplaceR10 (x p : ℝ) : ℝ :=
  if x ≤ 5 then
    -(1 / 8 : ℝ) *
      ((-4 * x * Real.sqrt p +
          2 * Real.exp (2 * (-5 + x) * Real.sqrt p) -
          Real.exp (-2 * x * Real.sqrt p) -
          Real.exp (2 * (-10 + x) * Real.sqrt p)) /
        p ^ (3 / 2 : ℝ))
  else
    -(1 / 8 : ℝ) *
      ((4 * x * Real.sqrt p - 40 * Real.sqrt p +
          2 * Real.exp (-2 * (-5 + x) * Real.sqrt p) -
          Real.exp (-2 * x * Real.sqrt p) -
          Real.exp (2 * (-10 + x) * Real.sqrt p)) /
        p ^ (3 / 2 : ℝ))

/-- Unfolding lemma for `tentLaplaceR10`. -/
theorem tentLaplaceR10_def (x p : ℝ) :
    tentLaplaceR10 x p =
      if x ≤ 5 then
        -(1 / 8 : ℝ) *
          ((-4 * x * Real.sqrt p +
              2 * Real.exp (2 * (-5 + x) * Real.sqrt p) -
              Real.exp (-2 * x * Real.sqrt p) -
              Real.exp (2 * (-10 + x) * Real.sqrt p)) /
            p ^ (3 / 2 : ℝ))
      else
        -(1 / 8 : ℝ) *
          ((4 * x * Real.sqrt p - 40 * Real.sqrt p +
              2 * Real.exp (-2 * (-5 + x) * Real.sqrt p) -
              Real.exp (-2 * x * Real.sqrt p) -
              Real.exp (2 * (-10 + x) * Real.sqrt p)) /
            p ^ (3 / 2 : ℝ)) :=
  rfl

/-- Evaluation of `tentLaplaceR10` on the left half `x ≤ 5`. -/
@[simp]
theorem tentLaplaceR10_le {x : ℝ} (hx : x ≤ 5) (p : ℝ) :
    tentLaplaceR10 x p =
      -(1 / 8 : ℝ) *
        ((-4 * x * Real.sqrt p +
            2 * Real.exp (2 * (-5 + x) * Real.sqrt p) -
            Real.exp (-2 * x * Real.sqrt p) -
            Real.exp (2 * (-10 + x) * Real.sqrt p)) /
          p ^ (3 / 2 : ℝ)) := by
  dsimp [tentLaplaceR10]
  split_ifs with h
  · rfl
  · exact absurd hx h

/-- Evaluation of `tentLaplaceR10` on the right half `5 < x`. -/
@[simp]
theorem tentLaplaceR10_gt {x : ℝ} (hx : 5 < x) (p : ℝ) :
    tentLaplaceR10 x p =
      -(1 / 8 : ℝ) *
        ((4 * x * Real.sqrt p - 40 * Real.sqrt p +
            2 * Real.exp (-2 * (-5 + x) * Real.sqrt p) -
            Real.exp (-2 * x * Real.sqrt p) -
            Real.exp (2 * (-10 + x) * Real.sqrt p)) /
          p ^ (3 / 2 : ℝ)) := by
  dsimp [tentLaplaceR10]
  split_ifs with h
  · exact absurd h (not_le_of_gt hx)
  · rfl

private noncomputable def affineAbsAntideriv (A B x s ξ : ℝ) : ℝ :=
  if ξ ≤ x then
    ((A * ξ + B) / (2 * s) - A / (4 * s ^ 2)) * Real.exp (2 * s * (ξ - x))
  else
    (-(A * ξ + B) / (2 * s) - A / (4 * s ^ 2)) * Real.exp (-2 * s * (ξ - x)) +
      (A * x + B) / s

private lemma affineAbsAntideriv_of_le {A B x s ξ : ℝ} (h : ξ ≤ x) :
    affineAbsAntideriv A B x s ξ =
      ((A * ξ + B) / (2 * s) - A / (4 * s ^ 2)) * Real.exp (2 * s * (ξ - x)) := by
  dsimp [affineAbsAntideriv]
  split_ifs
  rfl

private lemma affineAbsAntideriv_of_ge {A B x s ξ : ℝ} (hs : s ≠ 0) (h : x ≤ ξ) :
    affineAbsAntideriv A B x s ξ =
      (-(A * ξ + B) / (2 * s) - A / (4 * s ^ 2)) * Real.exp (-2 * s * (ξ - x)) +
        (A * x + B) / s := by
  rcases eq_or_lt_of_le h with rfl | hgt
  · dsimp [affineAbsAntideriv]
    split_ifs
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    field_simp [hs]
    ring
  · dsimp [affineAbsAntideriv]
    split_ifs <;> [linarith; rfl]

private lemma hasDerivAt_exp_affine (c d x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.exp (c * z + d)) (c * Real.exp (c * x + d)) x := by
  have hlin : HasDerivAt (fun z : ℝ ↦ c * z + d) c x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul c).add_const d
  simpa only [mul_comm (Real.exp _)] using hlin.exp

private lemma hasDerivAt_affineAbsAntideriv (A B x : ℝ) {s : ℝ} (hs : s ≠ 0) (ξ : ℝ) :
    HasDerivAt (affineAbsAntideriv A B x s)
      ((A * ξ + B) * Real.exp (-2 * s * |ξ - x|)) ξ := by
  let branchL : ℝ → ℝ := fun z ↦
    ((A * z + B) / (2 * s) - A / (4 * s ^ 2)) * Real.exp (2 * s * z + (-2 * s * x))
  let branchR : ℝ → ℝ := fun z ↦
    (-(A * z + B) / (2 * s) - A / (4 * s ^ 2)) * Real.exp (-2 * s * z + (2 * s * x)) +
      (A * x + B) / s
  have hL : ∀ z : ℝ, HasDerivAt branchL
      ((A * z + B) * Real.exp (2 * s * z + (-2 * s * x))) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ (A * w + B) / (2 * s) - A / (4 * s ^ 2))
        (A / (2 * s)) z := by
      simpa only [mul_one] using
        ((((hasDerivAt_id' z).const_mul A).add_const B).div_const (2 * s)).sub_const
          (A / (4 * s ^ 2))
    convert h1.mul (hasDerivAt_exp_affine (2 * s) (-2 * s * x) z) using 1
    field_simp [hs]
    ring
  have hR : ∀ z : ℝ, HasDerivAt branchR
      ((A * z + B) * Real.exp (-2 * s * z + (2 * s * x))) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ -(A * w + B) / (2 * s) - A / (4 * s ^ 2))
        (-A / (2 * s)) z := by
      convert (((((hasDerivAt_id' z).const_mul A).add_const B).neg).div_const (2 * s)).sub_const
        (A / (4 * s ^ 2)) using 1
      ring
    convert (h1.mul (hasDerivAt_exp_affine (-2 * s) (2 * s * x) z)).add_const
      ((A * x + B) / s) using 1
    field_simp [hs]
    ring
  have hG_cont : Continuous (affineAbsAntideriv A B x s) := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun z hz ↦ ?_
    rw [hz]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    field_simp [hs]
    ring
  have hg_cont : Continuous (fun z : ℝ ↦ (A * z + B) * Real.exp (-2 * s * |z - x|)) := by
    fun_prop
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := x) ?_ hG_cont.continuousAt hg_cont.continuousAt ξ
  intro z hz
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have heq : affineAbsAntideriv A B x s =ᶠ[𝓝 z] branchL :=
      (eventually_lt_nhds hlt).mono fun w hw ↦ by
        rw [affineAbsAntideriv_of_le (le_of_lt hw)]
        dsimp [branchL]
        ring_nf
    rw [abs_of_neg (sub_neg.mpr hlt),
      show -2 * s * -(z - x) = 2 * s * z + (-2 * s * x) by ring]
    exact (hL z).congr_of_eventuallyEq heq
  · have heq : affineAbsAntideriv A B x s =ᶠ[𝓝 z] branchR :=
      (eventually_gt_nhds hgt).mono fun w hw ↦ by
        rw [affineAbsAntideriv_of_ge hs (le_of_lt hw)]
        dsimp [branchR]
        ring_nf
    rw [abs_of_pos (sub_pos.mpr hgt),
      show -2 * s * (z - x) = -2 * s * z + (2 * s * x) by ring]
    exact (hR z).congr_of_eventuallyEq heq

private lemma integral_affine_mul_exp_neg_abs (A B x : ℝ) {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    (∫ ξ in a..b, (A * ξ + B) * Real.exp (-2 * s * |ξ - x|)) =
      affineAbsAntideriv A B x s b - affineAbsAntideriv A B x s a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ _ ↦ hasDerivAt_affineAbsAntideriv A B x hs ξ)
    (Continuous.intervalIntegrable (by fun_prop) a b)

/-- Closed-form Laplace remainder `tentLaplaceR10 x p` equals the exact Laplace transform of
`tentRemainder (1 / 2) 10 5 x` for all `x ∈ [0, 10]` and `0 < p`. -/
theorem tentLaplaceR10_eq_realLaplaceTransform_tentRemainder
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 10) {p : ℝ} (hp : 0 < p) :
    tentLaplaceR10 x p =
      LaplaceTransform.realLaplaceTransform (fun t ↦ tentRemainder (1 / 2) 10 5 x t) p := by
  rw [realLaplaceTransform_tentRemainder (by norm_num) (by norm_num) 5 x hp]
  set s : ℝ := Real.sqrt p
  have hs_eq : Real.sqrt p = s := rfl
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hs2 : s ^ 2 = p := Real.sq_sqrt hp.le
  have hphi_eq : ∀ ξ : ℝ, tentPhi 10 5 ξ = tentPhi10 ξ := fun _ ↦ rfl
  simp_rw [hphi_eq]
  have hcont : Continuous (fun ξ : ℝ ↦
      tentPhi10 ξ * ((1 / (2 * (1 / 2 : ℝ) * s)) * Real.exp (-|ξ - x| * s / (1 / 2)))) :=
    continuous_tentPhi10.mul (by fun_prop)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 5 (μ := volume)) (hcont.intervalIntegrable 5 10 (μ := volume))
  have hL : (∫ ξ in (0 : ℝ)..5,
      tentPhi10 ξ * ((1 / (2 * (1 / 2 : ℝ) * s)) * Real.exp (-|ξ - x| * s / (1 / 2)))) =
      (1 / s) * (affineAbsAntideriv (1 / 2) 0 x s 5 -
        affineAbsAntideriv (1 / 2) 0 x s 0) := by
    have hc : (∫ ξ in (0 : ℝ)..5,
        tentPhi10 ξ * ((1 / (2 * (1 / 2 : ℝ) * s)) * Real.exp (-|ξ - x| * s / (1 / 2)))) =
        (1 / s) * ∫ ξ in (0 : ℝ)..5,
          ((1 / 2 : ℝ) * ξ + 0) * Real.exp (-2 * s * |ξ - x|) := by
      rw [← intervalIntegral.integral_const_mul (μ := volume)]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hξ
      rw [tentPhi10_le hξ.2]
      ring_nf
    rw [hc, integral_affine_mul_exp_neg_abs (1 / 2) 0 x hs_ne 0 5]
  have hR : (∫ ξ in (5 : ℝ)..10,
      tentPhi10 ξ * ((1 / (2 * (1 / 2 : ℝ) * s)) * Real.exp (-|ξ - x| * s / (1 / 2)))) =
      (1 / s) * (affineAbsAntideriv (-1 / 2) 5 x s 10 -
        affineAbsAntideriv (-1 / 2) 5 x s 5) := by
    have hc : (∫ ξ in (5 : ℝ)..10,
        tentPhi10 ξ * ((1 / (2 * (1 / 2 : ℝ) * s)) * Real.exp (-|ξ - x| * s / (1 / 2)))) =
        (1 / s) * ∫ ξ in (5 : ℝ)..10,
          ((-1 / 2 : ℝ) * ξ + 5) * Real.exp (-2 * s * |ξ - x|) := by
      rw [← intervalIntegral.integral_const_mul (μ := volume)]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hξ
      rcases eq_or_lt_of_le hξ.1 with rfl | hgt
      · rw [tentPhi10_five]
        ring_nf
      · rw [tentPhi10_gt hgt]
        ring_nf
    rw [hc, integral_affine_mul_exp_neg_abs (-1 / 2) 5 x hs_ne 5 10]
  rw [← hsplit, hL, hR]
  by_cases hx5 : x ≤ 5
  · rw [tentLaplaceR10_le hx5, hs_eq, rpow_three_halves hp, hs_eq,
      affineAbsAntideriv_of_le hx.1, affineAbsAntideriv_of_ge hs_ne hx5,
      affineAbsAntideriv_of_ge hs_ne hx5, affineAbsAntideriv_of_ge hs_ne (hx5.trans (by norm_num)),
      show 2 * s * (0 - x) = -2 * x * s by ring,
      show -2 * s * (5 - x) = 2 * (-5 + x) * s by ring,
      show -2 * s * (10 - x) = 2 * (-10 + x) * s by ring]
    generalize Real.exp (-2 * x * s) = E0
    generalize Real.exp (2 * (-5 + x) * s) = E5
    generalize Real.exp (2 * (-10 + x) * s) = E10
    field_simp [hs_ne, hp.ne']
    rw [← hs2]
    ring
  · have hx5' : 5 ≤ x := (not_le.mp hx5).le
    rw [tentLaplaceR10_gt (not_le.mp hx5), hs_eq, rpow_three_halves hp, hs_eq,
      affineAbsAntideriv_of_le hx.1, affineAbsAntideriv_of_le hx5',
      affineAbsAntideriv_of_le hx5', affineAbsAntideriv_of_ge hs_ne hx.2,
      show 2 * s * (0 - x) = -2 * x * s by ring,
      show 2 * s * (5 - x) = -2 * (-5 + x) * s by ring,
      show -2 * s * (10 - x) = 2 * (-10 + x) * s by ring]
    generalize Real.exp (-2 * x * s) = E0
    generalize Real.exp (-2 * (-5 + x) * s) = E5
    generalize Real.exp (2 * (-10 + x) * s) = E10
    field_simp [hs_ne, hp.ne']
    rw [← hs2]
    ring

/-- Exact Laplace-domain left boundary derivative `U_x(0, p)` in eq. (51) of Example 6.1. -/
def tentLaplaceUx010 (p : ℝ) : ℝ :=
  -(1 / 2 : ℝ) *
    ((-Real.exp (-20 * Real.sqrt p) + 2 * Real.exp (-10 * Real.sqrt p) - 1) /
      ((Real.exp (-20 * Real.sqrt p) + 1) * p))

/-- Unfolding lemma for `tentLaplaceUx010`. -/
theorem tentLaplaceUx010_def (p : ℝ) :
    tentLaplaceUx010 p =
      -(1 / 2 : ℝ) *
        ((-Real.exp (-20 * Real.sqrt p) + 2 * Real.exp (-10 * Real.sqrt p) - 1) /
          ((Real.exp (-20 * Real.sqrt p) + 1) * p)) :=
  rfl

/-- Exact Laplace-domain right boundary derivative `U_x(10, p) = -U_x(0, p)` in eq. (51) of
Example 6.1. -/
def tentLaplaceUx1010 (p : ℝ) : ℝ := -tentLaplaceUx010 p

/-- Unfolding lemma for `tentLaplaceUx1010`. -/
theorem tentLaplaceUx1010_def (p : ℝ) : tentLaplaceUx1010 p = -tentLaplaceUx010 p :=
  rfl

/-- Antisymmetry `tentLaplaceUx010 p = -tentLaplaceUx1010 p` from eq. (51). -/
@[simp]
theorem tentLaplaceUx010_eq_neg_tentLaplaceUx1010 (p : ℝ) :
    tentLaplaceUx010 p = -tentLaplaceUx1010 p := by
  rw [tentLaplaceUx1010_def, neg_neg]

/-- Exact Laplace-domain operational solution `U(x, p)` in eq. (50) of Example 6.1. -/
def tentLaplaceU10 (x p : ℝ) : ℝ :=
  (1 / (4 * Real.sqrt p)) *
    (tentLaplaceUx1010 p * Real.exp (-2 * (10 - x) * Real.sqrt p) -
      tentLaplaceUx010 p * Real.exp (-2 * x * Real.sqrt p)) +
    tentLaplaceR10 x p

/-- Unfolding lemma for `tentLaplaceU10`. -/
theorem tentLaplaceU10_def (x p : ℝ) :
    tentLaplaceU10 x p =
      (1 / (4 * Real.sqrt p)) *
        (tentLaplaceUx1010 p * Real.exp (-2 * (10 - x) * Real.sqrt p) -
          tentLaplaceUx010 p * Real.exp (-2 * x * Real.sqrt p)) +
        tentLaplaceR10 x p :=
  rfl

/-- Identification of `tentLaplaceU10 x p` with `tentLaplaceOperationalRHS (1 / 2) 10`. -/
theorem tentLaplaceU10_eq_operationalRHS (x p : ℝ) :
    tentLaplaceU10 x p =
      tentLaplaceOperationalRHS (1 / 2) 10 x p
        (tentLaplaceUx010 p) (tentLaplaceUx1010 p) (tentLaplaceR10 x p) := by
  rw [tentLaplaceU10_def, tentLaplaceOperationalRHS_ten]

/-- Left Dirichlet boundary condition `tentLaplaceU10 0 p = 0` for all `0 < p`. -/
@[simp]
theorem tentLaplaceU10_zero {p : ℝ} (hp : 0 < p) : tentLaplaceU10 0 p = 0 := by
  set s : ℝ := Real.sqrt p
  have hs_eq : Real.sqrt p = s := rfl
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hden : Real.exp (-20 * s) + 1 ≠ 0 := (add_pos (Real.exp_pos _) one_pos).ne'
  rw [tentLaplaceU10_def, tentLaplaceUx1010_def, tentLaplaceUx010_def,
    tentLaplaceR10_le (by norm_num), hs_eq, rpow_three_halves hp, hs_eq]
  simp only [sub_zero, mul_zero, zero_mul, Real.exp_zero]
  rw [show -2 * 10 * s = -20 * s by ring,
    show 2 * (-5 + (0 : ℝ)) * s = -10 * s by ring,
    show 2 * (-10 + (0 : ℝ)) * s = -20 * s by ring]
  generalize Real.exp (-20 * s) = E2 at hden ⊢
  generalize Real.exp (-10 * s) = E1
  field_simp [hs_ne, hp.ne', hden]
  ring

/-- Right Dirichlet boundary condition `tentLaplaceU10 10 p = 0` for all `0 < p`. -/
@[simp]
theorem tentLaplaceU10_ten {p : ℝ} (hp : 0 < p) : tentLaplaceU10 10 p = 0 := by
  set s : ℝ := Real.sqrt p
  have hs_eq : Real.sqrt p = s := rfl
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hden : Real.exp (-20 * s) + 1 ≠ 0 := (add_pos (Real.exp_pos _) one_pos).ne'
  rw [tentLaplaceU10_def, tentLaplaceUx1010_def, tentLaplaceUx010_def,
    tentLaplaceR10_gt (by norm_num), hs_eq, rpow_three_halves hp, hs_eq]
  rw [show (10 : ℝ) - 10 = 0 by ring, show -2 * 0 * s = 0 by ring,
    show -2 * 10 * s = -20 * s by ring,
    show -2 * (-5 + (10 : ℝ)) * s = -10 * s by ring,
    show 2 * (-10 + (10 : ℝ)) * s = 0 by ring,
    Real.exp_zero]
  generalize Real.exp (-20 * s) = E2 at hden ⊢
  generalize Real.exp (-10 * s) = E1
  field_simp [hs_ne, hp.ne', hden]
  ring

private noncomputable def tentLaplaceBranch (sgn c₀ p x : ℝ) : ℝ :=
  (1 / (4 * Real.sqrt p)) *
    (tentLaplaceUx1010 p * Real.exp (2 * Real.sqrt p * x + -20 * Real.sqrt p) -
      tentLaplaceUx010 p * Real.exp (-2 * Real.sqrt p * x + 0)) -
    (1 / 8 : ℝ) *
      (((-4 * sgn * Real.sqrt p * x + c₀ * Real.sqrt p) +
          2 * Real.exp (2 * sgn * Real.sqrt p * x + -10 * sgn * Real.sqrt p) -
          Real.exp (-2 * Real.sqrt p * x + 0) -
          Real.exp (2 * Real.sqrt p * x + -20 * Real.sqrt p)) /
        p ^ (3 / 2 : ℝ))

private noncomputable def tentLaplaceBranchDeriv (sgn p x : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (tentLaplaceUx1010 p * Real.exp (2 * Real.sqrt p * x + -20 * Real.sqrt p) +
      tentLaplaceUx010 p * Real.exp (-2 * Real.sqrt p * x + 0)) +
    sgn / (2 * p) -
    (sgn / (2 * p)) * Real.exp (2 * sgn * Real.sqrt p * x + -10 * sgn * Real.sqrt p) -
    (1 / (4 * p)) * Real.exp (-2 * Real.sqrt p * x + 0) +
    (1 / (4 * p)) * Real.exp (2 * Real.sqrt p * x + -20 * Real.sqrt p)

private noncomputable def tentLaplaceBranchSecondDeriv (sgn p x : ℝ) : ℝ :=
  Real.sqrt p *
    (tentLaplaceUx1010 p * Real.exp (2 * Real.sqrt p * x + -20 * Real.sqrt p) -
      tentLaplaceUx010 p * Real.exp (-2 * Real.sqrt p * x + 0)) -
    (Real.sqrt p / p) * Real.exp (2 * sgn * Real.sqrt p * x + -10 * sgn * Real.sqrt p) +
    (Real.sqrt p / (2 * p)) * Real.exp (-2 * Real.sqrt p * x + 0) +
    (Real.sqrt p / (2 * p)) * Real.exp (2 * Real.sqrt p * x + -20 * Real.sqrt p)

private lemma hasDerivAt_tentLaplaceBranch (sgn c₀ : ℝ) {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (tentLaplaceBranch sgn c₀ p) (tentLaplaceBranchDeriv sgn p x) x := by
  set s : ℝ := Real.sqrt p
  have hs_eq : Real.sqrt p = s := rfl
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have h1 := (hasDerivAt_exp_affine (2 * s) (-20 * s) x).const_mul (tentLaplaceUx1010 p)
  have h2 := (hasDerivAt_exp_affine (-2 * s) 0 x).const_mul (tentLaplaceUx010 p)
  have h3 := ((hasDerivAt_id' x).const_mul (-4 * sgn * s)).add_const (c₀ * s)
  have h4 := (hasDerivAt_exp_affine (2 * sgn * s) (-10 * sgn * s) x).const_mul 2
  have h5 := hasDerivAt_exp_affine (-2 * s) 0 x
  have h6 := hasDerivAt_exp_affine (2 * s) (-20 * s) x
  have hcomb := (((h1.sub h2).const_mul (1 / (4 * s))).sub
    ((((((h3.add h4).sub h5).sub h6).div_const (p * s))).const_mul (1 / 8 : ℝ)))
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
  · dsimp [tentLaplaceBranch]
    rw [hs_eq, rpow_three_halves hp, hs_eq]
  · dsimp [tentLaplaceBranchDeriv]
    rw [hs_eq]
    generalize Real.exp (2 * s * x + -20 * s) = E1
    generalize Real.exp (-2 * s * x + 0) = E2
    generalize Real.exp (2 * sgn * s * x + -10 * sgn * s) = E3
    field_simp [hs_ne, hp.ne']
    ring

private lemma hasDerivAt_tentLaplaceBranchDeriv {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (tentLaplaceBranchDeriv sgn p) (tentLaplaceBranchSecondDeriv sgn p x) x := by
  set s : ℝ := Real.sqrt p
  have hs_eq : Real.sqrt p = s := rfl
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have h1 := (hasDerivAt_exp_affine (2 * s) (-20 * s) x).const_mul (tentLaplaceUx1010 p)
  have h2 := (hasDerivAt_exp_affine (-2 * s) 0 x).const_mul (tentLaplaceUx010 p)
  have h3 := (hasDerivAt_exp_affine (2 * sgn * s) (-10 * sgn * s) x).const_mul (sgn / (2 * p))
  have h4 := (hasDerivAt_exp_affine (-2 * s) 0 x).const_mul (1 / (4 * p))
  have h5 := (hasDerivAt_exp_affine (2 * s) (-20 * s) x).const_mul (1 / (4 * p))
  have hcomb := (((((h1.add h2).const_mul (1 / 2 : ℝ)).add_const (sgn / (2 * p))).sub h3).sub
    h4).add h5
  refine hcomb.congr_deriv ?_
  dsimp [tentLaplaceBranchSecondDeriv]
  rw [hs_eq]
  generalize Real.exp (2 * s * x + -20 * s) = E1
  generalize Real.exp (-2 * s * x + 0) = E2
  generalize Real.exp (2 * sgn * s * x + -10 * sgn * s) = E3
  field_simp [hs_ne, hp.ne']
  rw [hsgn]
  ring

private lemma tentLaplaceU10_eq_branch (x p : ℝ) :
    tentLaplaceU10 x p =
      if x ≤ 5 then tentLaplaceBranch 1 0 p x else tentLaplaceBranch (-1) (-40) p x := by
  rw [tentLaplaceU10_def, tentLaplaceR10_def]
  have hexp1 : -2 * (10 - x) * Real.sqrt p = 2 * Real.sqrt p * x + -20 * Real.sqrt p := by ring
  have hexp2 : -2 * x * Real.sqrt p = -2 * Real.sqrt p * x + 0 := by ring
  have hexp3 : 2 * (-10 + x) * Real.sqrt p = 2 * Real.sqrt p * x + -20 * Real.sqrt p := by ring
  have hexpL : 2 * (-5 + x) * Real.sqrt p =
      2 * 1 * Real.sqrt p * x + -10 * 1 * Real.sqrt p := by ring
  have hexpR : -2 * (-5 + x) * Real.sqrt p =
      2 * (-1) * Real.sqrt p * x + -10 * (-1) * Real.sqrt p := by ring
  split_ifs with h <;> dsimp [tentLaplaceBranch]
  · rw [hexp1, hexp2, hexp3, hexpL]
    ring
  · rw [hexp1, hexp2, hexp3, hexpR]
    ring

private lemma tentLaplaceBranch_five (p : ℝ) :
    tentLaplaceBranch 1 0 p 5 = tentLaplaceBranch (-1) (-40) p 5 := by
  dsimp [tentLaplaceBranch]
  have h1 : 2 * (1 : ℝ) * Real.sqrt p * 5 + -10 * 1 * Real.sqrt p = 0 := by ring
  have h2 : 2 * (-1 : ℝ) * Real.sqrt p * 5 + -10 * (-1) * Real.sqrt p = 0 := by ring
  rw [h1, h2, Real.exp_zero]
  ring_nf

private lemma tentLaplaceBranchDeriv_five (p : ℝ) :
    tentLaplaceBranchDeriv 1 p 5 = tentLaplaceBranchDeriv (-1) p 5 := by
  dsimp [tentLaplaceBranchDeriv]
  have h1 : 2 * (1 : ℝ) * Real.sqrt p * 5 + -10 * 1 * Real.sqrt p = 0 := by ring
  have h2 : 2 * (-1 : ℝ) * Real.sqrt p * 5 + -10 * (-1) * Real.sqrt p = 0 := by ring
  rw [h1, h2, Real.exp_zero]
  ring_nf

private lemma tentLaplaceBranchSecondDeriv_five (p : ℝ) :
    tentLaplaceBranchSecondDeriv 1 p 5 = tentLaplaceBranchSecondDeriv (-1) p 5 := by
  dsimp [tentLaplaceBranchSecondDeriv]
  have h1 : 2 * (1 : ℝ) * Real.sqrt p * 5 + -10 * 1 * Real.sqrt p = 0 := by ring
  have h2 : 2 * (-1 : ℝ) * Real.sqrt p * 5 + -10 * (-1) * Real.sqrt p = 0 := by ring
  rw [h1, h2, Real.exp_zero]

private lemma continuous_tentLaplaceBranch (sgn c₀ p : ℝ) :
    Continuous (tentLaplaceBranch sgn c₀ p) := by
  unfold tentLaplaceBranch
  fun_prop

private lemma continuous_tentLaplaceBranchDeriv (sgn p : ℝ) :
    Continuous (tentLaplaceBranchDeriv sgn p) := by
  unfold tentLaplaceBranchDeriv
  fun_prop

private lemma continuous_tentLaplaceBranchSecondDeriv (sgn p : ℝ) :
    Continuous (tentLaplaceBranchSecondDeriv sgn p) := by
  unfold tentLaplaceBranchSecondDeriv
  fun_prop

private lemma hasDerivAt_tentLaplaceU10 {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (fun z ↦ tentLaplaceU10 z p)
      (if x ≤ 5 then tentLaplaceBranchDeriv 1 p x else tentLaplaceBranchDeriv (-1) p x) x := by
  let U' : ℝ → ℝ := fun z ↦
    if z ≤ 5 then tentLaplaceBranchDeriv 1 p z else tentLaplaceBranchDeriv (-1) p z
  have hU_cont : Continuous (fun z ↦ tentLaplaceU10 z p) := by
    simp_rw [tentLaplaceU10_eq_branch]
    exact Continuous.if_le (continuous_tentLaplaceBranch 1 0 p)
      (continuous_tentLaplaceBranch (-1) (-40) p) continuous_id continuous_const
      fun z hz ↦ hz ▸ tentLaplaceBranch_five p
  have hU'_cont : Continuous U' :=
    Continuous.if_le (continuous_tentLaplaceBranchDeriv 1 p)
      (continuous_tentLaplaceBranchDeriv (-1) p) continuous_id continuous_const
      fun z hz ↦ hz ▸ tentLaplaceBranchDeriv_five p
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 5) ?_ hU_cont.continuousAt hU'_cont.continuousAt x
  intro z hz
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have heq : (fun w ↦ tentLaplaceU10 w p) =ᶠ[𝓝 z] tentLaplaceBranch 1 0 p :=
      (eventually_lt_nhds hlt).mono fun w hw ↦ by
        dsimp
        rw [tentLaplaceU10_eq_branch]
        split_ifs <;> [rfl; linarith]
    dsimp [U']
    split_ifs <;> [exact (hasDerivAt_tentLaplaceBranch 1 0 hp z).congr_of_eventuallyEq heq;
      linarith]
  · have heq : (fun w ↦ tentLaplaceU10 w p) =ᶠ[𝓝 z] tentLaplaceBranch (-1) (-40) p :=
      (eventually_gt_nhds hgt).mono fun w hw ↦ by
        dsimp
        rw [tentLaplaceU10_eq_branch]
        split_ifs <;> [linarith; rfl]
    dsimp [U']
    split_ifs <;> [linarith;
      exact (hasDerivAt_tentLaplaceBranch (-1) (-40) hp z).congr_of_eventuallyEq heq]

private lemma hasDerivAt_deriv_tentLaplaceU10 {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (fun z ↦ deriv (fun w ↦ tentLaplaceU10 w p) z)
      (if x ≤ 5 then tentLaplaceBranchSecondDeriv 1 p x
        else tentLaplaceBranchSecondDeriv (-1) p x) x := by
  let U'' : ℝ → ℝ := fun z ↦
    if z ≤ 5 then tentLaplaceBranchSecondDeriv 1 p z else tentLaplaceBranchSecondDeriv (-1) p z
  have hd_eq : (fun z ↦ deriv (fun w ↦ tentLaplaceU10 w p) z) =
      fun z ↦ if z ≤ 5 then tentLaplaceBranchDeriv 1 p z else tentLaplaceBranchDeriv (-1) p z :=
    funext fun z ↦ (hasDerivAt_tentLaplaceU10 hp z).deriv
  rw [hd_eq]
  have hd_cont : Continuous (fun z ↦
      if z ≤ 5 then tentLaplaceBranchDeriv 1 p z else tentLaplaceBranchDeriv (-1) p z) :=
    Continuous.if_le (continuous_tentLaplaceBranchDeriv 1 p)
      (continuous_tentLaplaceBranchDeriv (-1) p) continuous_id continuous_const
      fun z hz ↦ hz ▸ tentLaplaceBranchDeriv_five p
  have hU''_cont : Continuous U'' :=
    Continuous.if_le (continuous_tentLaplaceBranchSecondDeriv 1 p)
      (continuous_tentLaplaceBranchSecondDeriv (-1) p) continuous_id continuous_const
      fun z hz ↦ hz ▸ tentLaplaceBranchSecondDeriv_five p
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 5) ?_ hd_cont.continuousAt hU''_cont.continuousAt x
  intro z hz
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have heq : (fun w ↦
        if w ≤ 5 then tentLaplaceBranchDeriv 1 p w else tentLaplaceBranchDeriv (-1) p w) =ᶠ[𝓝 z]
        tentLaplaceBranchDeriv 1 p :=
      (eventually_lt_nhds hlt).mono fun w hw ↦ by dsimp; split_ifs <;> [rfl; linarith]
    dsimp [U'']
    split_ifs <;>
      [exact (hasDerivAt_tentLaplaceBranchDeriv (one_pow 2) hp z).congr_of_eventuallyEq heq;
        linarith]
  · have heq : (fun w ↦
        if w ≤ 5 then tentLaplaceBranchDeriv 1 p w else tentLaplaceBranchDeriv (-1) p w) =ᶠ[𝓝 z]
        tentLaplaceBranchDeriv (-1) p :=
      (eventually_gt_nhds hgt).mono fun w hw ↦ by dsimp; split_ifs <;> [linarith; rfl]
    dsimp [U'']
    split_ifs <;> [linarith;
      exact (hasDerivAt_tentLaplaceBranchDeriv (by norm_num) hp z).congr_of_eventuallyEq heq]

/-- Global `C¹` regularity of `x ↦ tentLaplaceU10 x p` on `ℝ` for `0 < p`. -/
theorem contDiff_tentLaplaceU10 {p : ℝ} (hp : 0 < p) :
    ContDiff ℝ 1 (fun x ↦ tentLaplaceU10 x p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_tentLaplaceU10 hp x).differentiableAt, ?_⟩
  change Continuous (fun z ↦ deriv (fun w ↦ tentLaplaceU10 w p) z)
  have hd_eq : (fun z ↦ deriv (fun w ↦ tentLaplaceU10 w p) z) =
      fun z ↦ if z ≤ 5 then tentLaplaceBranchDeriv 1 p z else tentLaplaceBranchDeriv (-1) p z :=
    funext fun z ↦ (hasDerivAt_tentLaplaceU10 hp z).deriv
  rw [hd_eq]
  exact Continuous.if_le (continuous_tentLaplaceBranchDeriv 1 p)
    (continuous_tentLaplaceBranchDeriv (-1) p) continuous_id continuous_const
    fun z hz ↦ hz ▸ tentLaplaceBranchDeriv_five p

/-- Exact left boundary spatial derivative identity `deriv (fun x ↦ tentLaplaceU10 x p) 0 =
tentLaplaceUx010 p` for `0 < p`. -/
theorem deriv_tentLaplaceU10_zero {p : ℝ} (hp : 0 < p) :
    deriv (fun x ↦ tentLaplaceU10 x p) 0 = tentLaplaceUx010 p := by
  rw [(hasDerivAt_tentLaplaceU10 hp 0).deriv, ite_eq_left_iff.mpr (by norm_num)]
  set s : ℝ := Real.sqrt p
  have hs_eq : Real.sqrt p = s := rfl
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hden : Real.exp (-20 * s) + 1 ≠ 0 := (add_pos (Real.exp_pos _) one_pos).ne'
  dsimp [tentLaplaceBranchDeriv, tentLaplaceUx1010, tentLaplaceUx010]
  rw [hs_eq]
  simp only [mul_zero, add_zero, zero_add, Real.exp_zero]
  rw [show (-10 : ℝ) * 1 * s = -10 * s by ring]
  generalize Real.exp (-20 * s) = E2 at hden ⊢
  generalize Real.exp (-10 * s) = E1
  field_simp [hs_ne, hp.ne', hden]
  ring

/-- Exact right boundary spatial derivative identity `deriv (fun x ↦ tentLaplaceU10 x p) 10 =
tentLaplaceUx1010 p` for `0 < p`. -/
theorem deriv_tentLaplaceU10_ten {p : ℝ} (hp : 0 < p) :
    deriv (fun x ↦ tentLaplaceU10 x p) 10 = tentLaplaceUx1010 p := by
  rw [(hasDerivAt_tentLaplaceU10 hp 10).deriv, ite_eq_right_iff.mpr (by norm_num)]
  set s : ℝ := Real.sqrt p
  have hs_eq : Real.sqrt p = s := rfl
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hden : Real.exp (-20 * s) + 1 ≠ 0 := (add_pos (Real.exp_pos _) one_pos).ne'
  dsimp [tentLaplaceBranchDeriv, tentLaplaceUx1010, tentLaplaceUx010]
  rw [hs_eq]
  simp only [add_zero]
  rw [show 2 * s * 10 + -20 * s = 0 by ring,
    show -2 * s * 10 = -20 * s by ring,
    show 2 * (-1 : ℝ) * s * 10 + -10 * (-1) * s = -10 * s by ring,
    Real.exp_zero]
  generalize Real.exp (-20 * s) = E2 at hden ⊢
  generalize Real.exp (-10 * s) = E1
  field_simp [hs_ne, hp.ne', hden]
  ring

private lemma tentLaplaceU10_ODE_everywhere {p : ℝ} (hp : 0 < p) (x : ℝ) :
    -(1 / 2 : ℝ) ^ 2 * deriv (fun ξ ↦ deriv (fun w ↦ tentLaplaceU10 w p) ξ) x +
      p * tentLaplaceU10 x p = tentPhi10 x := by
  set s : ℝ := Real.sqrt p
  have hs_eq : Real.sqrt p = s := rfl
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hs2 : s ^ 2 = p := Real.sq_sqrt hp.le
  rw [(hasDerivAt_deriv_tentLaplaceU10 hp x).deriv, tentLaplaceU10_eq_branch]
  have hbranch : ∀ sgn c₀ : ℝ,
      -(1 / 2 : ℝ) ^ 2 * tentLaplaceBranchSecondDeriv sgn p x +
        p * tentLaplaceBranch sgn c₀ p x = (sgn * x / 2 - c₀ / 8) := fun sgn c₀ ↦ by
    dsimp [tentLaplaceBranchSecondDeriv, tentLaplaceBranch]
    rw [hs_eq, rpow_three_halves hp, hs_eq]
    generalize Real.exp (2 * s * x + -20 * s) = E1
    generalize Real.exp (-2 * s * x + 0) = E2
    generalize Real.exp (2 * sgn * s * x + -10 * sgn * s) = E3
    field_simp [hs_ne, hp.ne']
    rw [← hs2]
    ring
  split_ifs with hx5
  · rw [tentPhi10_le hx5, hbranch 1 0]
    ring
  · rw [tentPhi10_gt (not_le.mp hx5), hbranch (-1) (-40)]
    ring

/-- `tentLaplaceU10 · p` solves the Laplace-transformed Dirichlet boundary value problem
`-(1/4) U''(x) + p U(x) = tentPhi10 x` on `(0, 10)` with `U(0) = U(10) = 0` for all `0 < p`. -/
theorem isLaplaceReactionDiffusionBVP_tentLaplaceU10 {p : ℝ} (hp : 0 < p) :
    IsLaplaceReactionDiffusionBVP (ReactionDiffusionParams.dirichlet (1 / 2) 0 0 10)
      p (fun _ ↦ 0) tentPhi10 0 0 (fun x ↦ tentLaplaceU10 x p) := by
  rw [isLaplaceReactionDiffusionBVP_dirichlet_iff, isLaplaceReactionDiffusionODE_def]
  refine ⟨fun x _ ↦ ?_, tentLaplaceU10_zero hp, tentLaplaceU10_ten hp⟩
  simpa only [zero_add] using tentLaplaceU10_ODE_everywhere hp x

/-! ### Section 3: Operational Matching with the Fourier Series Solution -/

private noncomputable def tentLaplaceSeries10 (x p : ℝ) : ℝ :=
  (20 / Real.pi ^ 2) * ∑' k : ℕ,
    ((-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) ^ 2 *
      (p + (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 400))) *
      Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / 10)

private lemma realLaplaceTransform_tentSeries10_eq (x : ℝ) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ tentSeries10 x t) p =
      tentLaplaceSeries10 x p := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  let lam : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 400
  let c : ℕ → ℝ := fun k ↦
    ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
      Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / 10)
  let F : ℕ → ℝ → ℝ := fun k t ↦ c k * Real.exp (-(p + lam k) * t)
  have hF_eq : (fun t : ℝ ↦ Real.exp (-p * t) * tentSeries10 x t) =
      fun t : ℝ ↦ (20 / Real.pi ^ 2) * ∑' k : ℕ, F k t := by
    ext t
    rw [tentSeries10_eq, ← mul_assoc, mul_comm (Real.exp (-p * t)) (20 / Real.pi ^ 2), mul_assoc,
      ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    dsimp [F, c, lam]
    rw [show Real.exp (-p * t) *
        (((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 400) * t) *
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / 10)) =
        (((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / 10)) *
          (Real.exp (-p * t) *
            Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 400) * t)) by ring,
      ← Real.exp_add]
    congr 2
    ring
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (Ioi (0 : ℝ))) :=
    fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable
  have hF_lint : ∀ k : ℕ, (∫⁻ t in Ioi (0 : ℝ), ‖F k t‖ₑ) ≤
      ENNReal.ofReal (p⁻¹ * (1 / (2 * (k : ℝ) + 1) ^ 2)) := by
    intro k
    have hlam_nn : 0 ≤ lam k := by dsimp [lam]; positivity
    have hle : ∀ t ∈ Ioi (0 : ℝ), ‖F k t‖ₑ ≤ ENNReal.ofReal (Real.exp (-p * t) *
        (1 / (2 * (k : ℝ) + 1) ^ 2)) := fun t ht ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)]
      dsimp [F, c]
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 2),
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(p + lam k) * t) ≤ Real.exp (-p * t) :=
        Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp ht])
      have hsin : |Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / 10)| ≤ 1 := Real.abs_sin_le_one _
      calc (1 / (2 * (k : ℝ) + 1) ^ 2) * |Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / 10)| *
            Real.exp (-(p + lam k) * t)
          ≤ (1 / (2 * (k : ℝ) + 1) ^ 2) * 1 * Real.exp (-p * t) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsin (by positivity)) hexp
              (Real.exp_pos _).le (by positivity)
        _ = Real.exp (-p * t) * (1 / (2 * (k : ℝ) + 1) ^ 2) := by ring
    refine (lintegral_mono_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hle))).trans ?_
    have hint_k : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (1 / (2 * (k : ℝ) + 1) ^ 2))
        (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 hp).mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by positivity),
      integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hp) 0]
    simp
  have hsum_ne_top : (∑' k : ℕ, ∫⁻ t in Ioi (0 : ℝ), ‖F k t‖ₑ) ≠ ⊤ := by
    have hsum_le := tsum_le_tsum hF_lint
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      (summable_inv_two_mul_add_one_sq.mul_left p⁻¹)] at hsum_le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
  rw [hF_eq, integral_const_mul, integral_tsum hF_meas hsum_ne_top]
  dsimp [tentLaplaceSeries10]
  congr 1
  refine tsum_congr fun k ↦ ?_
  dsimp [F, c, lam]
  have hplam : 0 < p + (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 400 := by positivity
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hplam) 0]
  simp only [mul_zero, Real.exp_zero]
  rw [neg_div_neg_eq]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma hasDerivAt_tentLaplaceSeries10 {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (fun z ↦ tentLaplaceSeries10 z p)
      ((20 / Real.pi ^ 2) * ∑' k : ℕ,
        ((-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) ^ 2 *
          (p + (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 400))) *
          (((2 * (k : ℝ) + 1) * Real.pi / 10) *
            Real.cos ((2 * (k : ℝ) + 1) * Real.pi * x / 10))) x := by
  let lam : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 400
  let mu : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * Real.pi / 10
  let g : ℕ → ℝ → ℝ := fun k z ↦
    ((-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) ^ 2 * (p + lam k))) * Real.sin (mu k * z)
  let g' : ℕ → ℝ → ℝ := fun k z ↦
    ((-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) ^ 2 * (p + lam k))) * (mu k * Real.cos (mu k * z))
  have h_deriv : ∀ (k : ℕ) (z : ℝ), HasDerivAt (g k) (g' k z) z := fun k z ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ mu k * w) (mu k) z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul (mu k)
    have hsin : HasDerivAt (fun w : ℝ ↦ Real.sin (mu k * w)) (mu k * Real.cos (mu k * z)) z := by
      simpa only [mul_comm (Real.cos _)] using hlin.sin
    exact hsin.const_mul _
  have h_bound : ∀ (k : ℕ) (z : ℝ),
      ‖g' k z‖ ≤ (40 / Real.pi) * (1 / (2 * (k : ℝ) + 1) ^ 2) := fun k z ↦ by
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hlam_pos : 0 < lam k := by dsimp [lam]; positivity
    have hden_pos : 0 < (2 * (k : ℝ) + 1) ^ 2 * (p + lam k) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos hden_pos, abs_of_pos (by dsimp [mu]; positivity : 0 < mu k)]
    have hcos1 : (1 / ((2 * (k : ℝ) + 1) ^ 2 * (p + lam k))) *
        (mu k * |Real.cos (mu k * z)|) ≤
        (1 / ((2 * (k : ℝ) + 1) ^ 2 * lam k)) * mu k :=
      mul_le_mul
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) (by positivity)))
        ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by dsimp [mu]; positivity)).trans_eq
          (mul_one _))
        (by positivity) (by positivity)
    have heq : (1 / ((2 * (k : ℝ) + 1) ^ 2 * lam k)) * mu k =
        (40 / Real.pi) * (1 / (2 * (k : ℝ) + 1) ^ 3) := by
      dsimp [mu, lam]
      field_simp [hk, Real.pi_ne_zero]
      ring
    refine (hcos1.trans_eq heq).trans ?_
    have hk1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith
    have hpow : (2 * (k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 3 :=
      calc (2 * (k : ℝ) + 1) ^ 2 = (2 * (k : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (2 * (k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hk1 (sq_nonneg _)
        _ = (2 * (k : ℝ) + 1) ^ 3 := by ring
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hpow)
      (by positivity)
  have h0 : Summable (fun k : ℕ ↦ g k 0) := by
    simp only [g, mul_zero, Real.sin_zero, mul_zero]
    exact summable_zero
  have htsum := (hasDerivAt_tsum
    (summable_inv_two_mul_add_one_sq.mul_left (40 / Real.pi)) h_deriv h_bound h0 x).const_mul
    (20 / Real.pi ^ 2)
  have hfn : (fun y : ℝ ↦ (20 / Real.pi ^ 2) * ∑' k : ℕ, g k y) =
      fun z ↦ tentLaplaceSeries10 z p := by
    ext z
    dsimp [tentLaplaceSeries10, g, lam, mu]
    congr 1
    exact tsum_congr fun k ↦ by congr 2; exact div_mul_eq_mul_div _ _ _
  rw [hfn] at htsum
  refine htsum.congr_deriv ?_
  congr 1
  exact tsum_congr fun k ↦ by dsimp [g', lam, mu]; congr 3; exact div_mul_eq_mul_div _ _ _

private lemma hasDerivAt_deriv_tentLaplaceSeries10 {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (fun z ↦ deriv (fun w ↦ tentLaplaceSeries10 w p) z)
      ((20 / Real.pi ^ 2) * ∑' k : ℕ,
        ((-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) ^ 2 *
          (p + (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 400))) *
          (-(((2 * (k : ℝ) + 1) * Real.pi / 10) ^ 2) *
            Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / 10))) x := by
  let lam : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 400
  let mu : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * Real.pi / 10
  let g : ℕ → ℝ → ℝ := fun k z ↦
    ((-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) ^ 2 * (p + lam k))) * (mu k * Real.cos (mu k * z))
  let g' : ℕ → ℝ → ℝ := fun k z ↦
    ((-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) ^ 2 * (p + lam k))) *
      (-(mu k ^ 2) * Real.sin (mu k * z))
  have h_deriv : ∀ (k : ℕ) (z : ℝ), HasDerivAt (g k) (g' k z) z := fun k z ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ mu k * w) (mu k) z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul (mu k)
    have hmul : HasDerivAt (fun w : ℝ ↦ mu k * Real.cos (mu k * w))
        (-(mu k ^ 2) * Real.sin (mu k * z)) z := by
      convert hlin.cos.const_mul (mu k) using 1
      ring
    exact hmul.const_mul _
  have h_bound : ∀ (k : ℕ) (z : ℝ),
      ‖g' k z‖ ≤ 4 * (1 / (2 * (k : ℝ) + 1) ^ 2) := fun k z ↦ by
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hlam_pos : 0 < lam k := by dsimp [lam]; positivity
    have hden_pos : 0 < (2 * (k : ℝ) + 1) ^ 2 * (p + lam k) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos hden_pos, abs_neg, abs_pow, abs_of_pos (by dsimp [mu]; positivity : 0 < mu k)]
    have hsin1 : (1 / ((2 * (k : ℝ) + 1) ^ 2 * (p + lam k))) *
        (mu k ^ 2 * |Real.sin (mu k * z)|) ≤
        (1 / ((2 * (k : ℝ) + 1) ^ 2 * lam k)) * mu k ^ 2 :=
      mul_le_mul
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) (by positivity)))
        ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (sq_nonneg _)).trans_eq (mul_one _))
        (by positivity) (by positivity)
    refine hsin1.trans_eq ?_
    calc (1 / ((2 * (k : ℝ) + 1) ^ 2 * lam k)) * mu k ^ 2
        = (4 * (1 / (2 * (k : ℝ) + 1) ^ 2)) *
            (((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1)⁻¹) *
              ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1)⁻¹) *
              (Real.pi * Real.pi⁻¹) * (Real.pi * Real.pi⁻¹)) := by
          dsimp [mu, lam]
          simp only [div_eq_mul_inv, mul_inv, sq]
          ring
      _ = 4 * (1 / (2 * (k : ℝ) + 1) ^ 2) := by
          simp only [mul_inv_cancel₀ hk, mul_inv_cancel₀ hpi, mul_one]
  have h0 : Summable (fun k : ℕ ↦ g k 0) := by
    refine Summable.of_norm_bounded
      (summable_inv_two_mul_add_one_sq.mul_left (40 / Real.pi)) fun k ↦ ?_
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hlam_pos : 0 < lam k := by dsimp [lam]; positivity
    have hden_pos : 0 < (2 * (k : ℝ) + 1) ^ 2 * (p + lam k) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos hden_pos, mul_zero, Real.cos_zero, abs_one, mul_one,
      abs_of_pos (by dsimp [mu]; positivity : 0 < mu k)]
    have hle : (1 / ((2 * (k : ℝ) + 1) ^ 2 * (p + lam k))) * mu k ≤
        (1 / ((2 * (k : ℝ) + 1) ^ 2 * lam k)) * mu k :=
      mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) (by positivity)))
        (by dsimp [mu]; positivity)
    have heq : (1 / ((2 * (k : ℝ) + 1) ^ 2 * lam k)) * mu k =
        (40 / Real.pi) * (1 / (2 * (k : ℝ) + 1) ^ 3) := by
      dsimp [mu, lam]
      field_simp [hk, Real.pi_ne_zero]
      ring
    refine (hle.trans_eq heq).trans ?_
    have hk1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith
    have hpow : (2 * (k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 3 :=
      calc (2 * (k : ℝ) + 1) ^ 2 = (2 * (k : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (2 * (k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hk1 (sq_nonneg _)
        _ = (2 * (k : ℝ) + 1) ^ 3 := by ring
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hpow)
      (by positivity)
  have hres := (hasDerivAt_tsum
    (summable_inv_two_mul_add_one_sq.mul_left 4) h_deriv h_bound h0 x).const_mul (20 / Real.pi ^ 2)
  have hfn : (fun z : ℝ ↦ (20 / Real.pi ^ 2) * ∑' k : ℕ, g k z) =
      fun z ↦ deriv (fun w ↦ tentLaplaceSeries10 w p) z := by
    ext z
    rw [(hasDerivAt_tentLaplaceSeries10 hp z).deriv]
    dsimp [g, lam, mu]
    congr 1
    exact tsum_congr fun k ↦ by congr 3; exact div_mul_eq_mul_div _ _ _
  rw [hfn] at hres
  refine hres.congr_deriv ?_
  congr 1
  exact tsum_congr fun k ↦ by dsimp [g', lam, mu]; congr 3; exact div_mul_eq_mul_div _ _ _

private lemma tentLaplaceSeries10_ODE {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 10)
    {p : ℝ} (hp : 0 < p) :
    -(1 / 2 : ℝ) ^ 2 * deriv (fun ξ ↦ deriv (fun w ↦ tentLaplaceSeries10 w p) ξ) x +
      p * tentLaplaceSeries10 x p = tentPhi10 x := by
  rw [(hasDerivAt_deriv_tentLaplaceSeries10 hp x).deriv]
  let lam : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 400
  let s : ℕ → ℝ := fun k ↦
    ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2) *
      Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / 10)
  have hs_sum : Summable s :=
    (summable_tentSeries (1 / 2) 10 x le_rfl).congr fun k ↦ by
      simp only [mul_zero, Real.exp_zero, mul_one, s]
  have hs_div_sum : Summable (fun k : ℕ ↦ s k / (p + lam k)) := by
    refine Summable.of_norm_bounded (hs_sum.norm.mul_left p⁻¹) fun k ↦ ?_
    have hlam_nn : 0 ≤ lam k := by dsimp [lam]; positivity
    have hplam : 0 < p + lam k := add_pos_of_pos_of_nonneg hp hlam_nn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hplam, div_eq_mul_inv, mul_comm _ (p + lam k)⁻¹]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hp (le_add_of_nonneg_right hlam_nn)) (abs_nonneg _)
  have h1 : -(1 / 2 : ℝ) ^ 2 * ((20 / Real.pi ^ 2) * ∑' k : ℕ,
      ((-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) ^ 2 * (p + lam k))) *
        (-(((2 * (k : ℝ) + 1) * Real.pi / 10) ^ 2) *
          Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x / 10))) =
      (20 / Real.pi ^ 2) * ∑' k : ℕ, (lam k / (p + lam k)) * s k := by
    rw [mul_left_comm, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    have hlam_eq : ((2 * (k : ℝ) + 1) * Real.pi / 10) ^ 2 = 4 * lam k := by dsimp [lam]; ring
    rw [hlam_eq]
    dsimp [s]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have h2 : p * tentLaplaceSeries10 x p =
      (20 / Real.pi ^ 2) * ∑' k : ℕ, (p / (p + lam k)) * s k := by
    dsimp [tentLaplaceSeries10]
    rw [mul_left_comm, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    dsimp [s]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hsum1 : Summable (fun k : ℕ ↦ (lam k / (p + lam k)) * s k) := by
    refine hs_sum.norm.of_norm_bounded fun k ↦ ?_
    have hlam_nn : 0 ≤ lam k := by dsimp [lam]; positivity
    have hplam : 0 < p + lam k := add_pos_of_pos_of_nonneg hp hlam_nn
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hlam_nn, abs_of_pos hplam]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hplam).mpr (le_add_of_nonneg_left hp.le))
      (abs_nonneg _)).trans_eq (one_mul _)
  have hsum2 : Summable (fun k : ℕ ↦ (p / (p + lam k)) * s k) :=
    (hs_div_sum.mul_left p).congr fun k ↦ by ring
  rw [h1, h2, ← mul_add, ← hsum1.tsum_add hsum2]
  have hterm : (∑' k : ℕ, ((lam k / (p + lam k)) * s k + (p / (p + lam k)) * s k)) =
      ∑' k : ℕ, s k := by
    refine tsum_congr fun k ↦ ?_
    have hplam : p + lam k ≠ 0 := (by dsimp [lam]; positivity : 0 < p + lam k).ne'
    rw [← add_mul, ← add_div, add_comm (lam k) p, div_self hplam, one_mul]
  rw [hterm]
  have hinit := tentSeries_initial_eq (1 / 2) (by norm_num : (0 : ℝ) < 10) 5 x hx
  rw [tentSeries_def] at hinit
  simp only [mul_zero, Real.exp_zero, mul_one] at hinit
  simpa only [show (4 : ℝ) * 5 = 20 by norm_num, tentPhi10_def] using hinit

private lemma eq_zero_of_laplaceHomogODE {w : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hw_diff : ∀ x : ℝ, DifferentiableAt ℝ w x)
    (hw'_diff : ∀ x : ℝ, DifferentiableAt ℝ (deriv w) x)
    (hw0 : w 0 = 0) (hw10 : w 10 = 0)
    (hode : ∀ x ∈ Set.Icc (0 : ℝ) 10, -(1 / 2 : ℝ) ^ 2 * deriv (deriv w) x + p * w x = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 10, w x = 0 := by
  let E : ℝ → ℝ := fun x ↦ deriv w x ^ 2 + 4 * p * w x ^ 2
  have hE_nonneg : ∀ x : ℝ, 0 ≤ E x := fun x ↦ by dsimp [E]; positivity
  have hE_cont : Continuous E := by
    have hd_cont : Continuous (deriv w) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hw'_diff x).continuousAt
    have hw_cont : Continuous w :=
      continuous_iff_continuousAt.mpr fun x ↦ (hw_diff x).continuousAt
    dsimp [E]
    fun_prop
  have hderiv_prod : ∀ x ∈ uIcc (0 : ℝ) 10,
      HasDerivAt (fun z : ℝ ↦ w z * deriv w z) (E x) x := fun x hx ↦ by
    rw [uIcc_of_le (by norm_num)] at hx
    have hprod := (hw_diff x).hasDerivAt.mul (hw'_diff x).hasDerivAt
    have hdd : deriv (deriv w) x = 4 * p * w x := by linarith [hode x hx]
    refine hprod.congr_deriv ?_
    dsimp [E]
    rw [hdd]
    ring
  have hint_zero : (∫ x in (0 : ℝ)..10, E x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod
      (hE_cont.intervalIntegrable 0 10), hw10, hw0]
    ring
  intro x hx
  by_contra hwx
  have hEx_pos : 0 < E x := by
    have hwx2 : 0 < w x ^ 2 := sq_pos_iff.mpr hwx
    dsimp [E]
    nlinarith [sq_nonneg (deriv w x)]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hE_cont.continuousAt (E x / 2) (half_pos hEx_pos)
  let a' : ℝ := max 0 (x - δ / 2)
  let b' : ℝ := min 10 (x + δ / 2)
  have ha'0 : 0 ≤ a' := le_max_left 0 _
  have hb'10 : b' ≤ 10 := min_le_left 10 _
  have ha'b' : a' < b' := by
    dsimp [a', b']
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hle_on : ∀ z ∈ Set.Icc a' b', E x / 2 ≤ E z := fun z hz ↦ by
    have hdist : dist z x < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hz.2, min_le_right 10 (x + δ / 2)],
        by linarith [hz.1, le_max_right 0 (x - δ / 2)]⟩
    have hball := hδ hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at hball
    linarith
  have hi1 : (0 : ℝ) ≤ ∫ z in (0 : ℝ)..a', E z :=
    intervalIntegral.integral_nonneg ha'0 fun z _ ↦ hE_nonneg z
  have hi2 : (E x / 2) * (b' - a') ≤ ∫ z in a'..b', E z := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ha'b'.le
      (continuous_const.intervalIntegrable a' b') (hE_cont.intervalIntegrable a' b') hle_on
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
  have hi3 : (0 : ℝ) ≤ ∫ z in b'..10, E z :=
    intervalIntegral.integral_nonneg hb'10 fun z _ ↦ hE_nonneg z
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (hE_cont.intervalIntegrable 0 a' (μ := volume))
    (hE_cont.intervalIntegrable a' b' (μ := volume))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (hE_cont.intervalIntegrable 0 b' (μ := volume))
    (hE_cont.intervalIntegrable b' 10 (μ := volume))
  have hpos_int : 0 < (E x / 2) * (b' - a') :=
    mul_pos (half_pos hEx_pos) (sub_pos.mpr ha'b')
  linarith [hadj1, hadj2, hint_zero]

/-- Operational matching theorem: for every `x ∈ [0, 10]` and `0 < p`, the unilateral Laplace
transform of `t ↦ tentSeries10 x t` coincides with the closed-form Laplace-domain operational
solution `tentLaplaceU10 x p`. -/
theorem realLaplaceTransform_tentSeries10
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 10) {p : ℝ} (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ tentSeries10 x t) p = tentLaplaceU10 x p := by
  rw [realLaplaceTransform_tentSeries10_eq x hp]
  let w : ℝ → ℝ := fun z ↦ tentLaplaceSeries10 z p - tentLaplaceU10 z p
  have hw_diff : ∀ z : ℝ, DifferentiableAt ℝ w z := fun z ↦
    (hasDerivAt_tentLaplaceSeries10 hp z).differentiableAt.sub
      (hasDerivAt_tentLaplaceU10 hp z).differentiableAt
  have hw'_diff : ∀ z : ℝ, DifferentiableAt ℝ (deriv w) z := by
    have hd_eq : deriv w = fun z ↦
        deriv (fun ξ ↦ tentLaplaceSeries10 ξ p) z - deriv (fun ξ ↦ tentLaplaceU10 ξ p) z :=
      funext fun z ↦ deriv_sub (hasDerivAt_tentLaplaceSeries10 hp z).differentiableAt
        (hasDerivAt_tentLaplaceU10 hp z).differentiableAt
    rw [hd_eq]
    intro z
    exact (hasDerivAt_deriv_tentLaplaceSeries10 hp z).differentiableAt.sub
      (hasDerivAt_deriv_tentLaplaceU10 hp z).differentiableAt
  have hw0 : w 0 = 0 := by
    dsimp [w, tentLaplaceSeries10]
    simp [tentLaplaceU10_zero hp]
  have hw10 : w 10 = 0 := by
    have hsin10 : ∀ k : ℕ, Real.sin ((2 * (k : ℝ) + 1) * Real.pi * 10 / 10) = 0 := fun k ↦ by
      have harg : (2 * (k : ℝ) + 1) * Real.pi * 10 / 10 = ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg, Real.sin_nat_mul_pi]
    dsimp [w, tentLaplaceSeries10]
    simp_rw [hsin10, mul_zero, tsum_zero, mul_zero, tentLaplaceU10_ten hp, sub_self]
  have hode : ∀ z ∈ Set.Icc (0 : ℝ) 10, -(1 / 2 : ℝ) ^ 2 * deriv (deriv w) z + p * w z = 0 := by
    intro z hz
    have hdd : deriv (deriv w) z =
        deriv (fun ξ ↦ deriv (fun ξ₁ ↦ tentLaplaceSeries10 ξ₁ p) ξ) z -
          deriv (fun ξ ↦ deriv (fun ξ₁ ↦ tentLaplaceU10 ξ₁ p) ξ) z := by
      have hd_eq : deriv w = fun ξ ↦
          deriv (fun ξ₁ ↦ tentLaplaceSeries10 ξ₁ p) ξ - deriv (fun ξ₁ ↦ tentLaplaceU10 ξ₁ p) ξ :=
        funext fun ξ ↦ deriv_sub (hasDerivAt_tentLaplaceSeries10 hp ξ).differentiableAt
          (hasDerivAt_tentLaplaceU10 hp ξ).differentiableAt
      rw [hd_eq]
      exact deriv_sub (hasDerivAt_deriv_tentLaplaceSeries10 hp z).differentiableAt
        (hasDerivAt_deriv_tentLaplaceU10 hp z).differentiableAt
    have h1 := tentLaplaceSeries10_ODE hz hp
    have h2 := tentLaplaceU10_ODE_everywhere hp z
    dsimp [w]
    rw [hdd]
    linarith
  exact sub_eq_zero.mp (eq_zero_of_laplaceHomogODE hp hw_diff hw'_diff hw0 hw10 hode x hx)

end Papers.arxiv_2305_12911
