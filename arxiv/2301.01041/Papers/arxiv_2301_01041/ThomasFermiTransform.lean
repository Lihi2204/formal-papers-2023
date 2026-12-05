module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Werner M. Seiler, Matthias Seiss, "On the
   Numerical Integration of Singular Initial and Boundary Value Problems for Generalised
   Lane-Emden and Thomas-Fermi Equations", arXiv:2301.01041, https://arxiv.org/abs/2301.01041.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_01041.MajoranaPhasePortrait

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.ODE.LocalFlow

/-!
# Majorana Transformation, Esposito Back-Transformation, and Local Thomas–Fermi IVP Existence

This module formalizes under standard Lean axioms the Majorana forward transformation and
Sommerfeld singular solution, Esposito's back-transformation and augmented free boundary value
problem, and local solution existence for arbitrary initial slopes via the augmented
phase-portrait flow developed in Sections 4.1–4.2 of Seiler and Seiss (`arXiv:2301.01041v1`).

## Main declarations

- **Forward Majorana transformation and Sommerfeld singular solution**:
  `Papers.arxiv_2301_01041.majoranaT`,
  `Papers.arxiv_2301_01041.majoranaV`,
  `Papers.arxiv_2301_01041.thomasFermiInitialSlope`,
  `Papers.arxiv_2301_01041.sommerfeldSol`,
  `Papers.arxiv_2301_01041.majorana_transform_reduces_thomasFermi`,
  `Papers.arxiv_2301_01041.sommerfeldSol_is_thomasFermi_sol`,
  `Papers.arxiv_2301_01041.majorana_transform_not_injOn`.
- **Esposito back-transformation and augmented free-BVP formulation**:
  `Papers.arxiv_2301_01041.espositoW`,
  `Papers.arxiv_2301_01041.espositoIntegral`,
  `Papers.arxiv_2301_01041.tfParamX`,
  `Papers.arxiv_2301_01041.tfParamU`,
  `Papers.arxiv_2301_01041.tfParamSlope`,
  `Papers.arxiv_2301_01041.IsTFExtendedFreeBVP`,
  `Papers.arxiv_2301_01041.esposito_backTransform_deriv_identities`,
  `Papers.arxiv_2301_01041.exists_thomasFermi_sol_of_majorana_graph`,
  `Papers.arxiv_2301_01041.espositoIntegral_comp_eq_neg_integral`.
- **Phase-portrait augmented IVP and general local existence**:
  `Papers.arxiv_2301_01041.tfPhasePortraitField`,
  `Papers.arxiv_2301_01041.tfPhasePortrait_param_derivs`,
  `Papers.arxiv_2301_01041.exists_local_thomasFermi_ivp`.

## Source correspondence

- `main.tex` (`arXiv:2301.01041v1`), Section 4.1–4.2
  (lines 846–888, 1001–1021, 1131–1175, 1231–1238, 1264–1289):
  - Majorana transformation `(eq:majtrafo)`, slope correspondence `(eq:tfslope)`, ODE reduction
    `(eq:tfmaj)`, and Sommerfeld singular solution (Footnote 2): Section 1.
  - Esposito ansatz `(eq:ansuw)`, `(eq:xt)`, `(eq:defI)`, `(eq:Is)`, free BVP `(eq:tfexsys)`,
    parametric solution `(eq:tfparasol)`–`(eq:ftparader)`, and back-transformation: Section 2.
  - Augmented IVP `(eq:tfppsys)` and local existence for every initial slope: Section 3.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff Nat NNReal

namespace Papers.arxiv_2301_01041

/-! ### 1. Forward Majorana Transformation and Sommerfeld Singular Solution -/

/-- Forward Majorana independent variable $t(x, u) = 144^{-1/6} x^{1/2} u^{1/6}$. -/
noncomputable def majoranaT (x u : ℝ) : ℝ :=
  (144 : ℝ) ^ (-(1 / 6 : ℝ)) * Real.sqrt x * u ^ (1 / 6 : ℝ)

/-- Definitional unfolding of `majoranaT`. -/
theorem majoranaT_def (x u : ℝ) :
    majoranaT x u = (144 : ℝ) ^ (-(1 / 6 : ℝ)) * Real.sqrt x * u ^ (1 / 6 : ℝ) := rfl

/-- Forward Majorana dependent variable $v(u, u') = -(16/3)^{1/3} u^{-4/3} u'$. -/
noncomputable def majoranaV (u u₁ : ℝ) : ℝ :=
  -((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) * u ^ (-(4 / 3 : ℝ)) * u₁

/-- Definitional unfolding of `majoranaV`. -/
theorem majoranaV_def (u u₁ : ℝ) :
    majoranaV u u₁ = -((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) * u ^ (-(4 / 3 : ℝ)) * u₁ := rfl

/-- Initial Thomas–Fermi slope $u'(0) = -(3/16)^{1/3} v_0$ corresponding to $v(0) = v_0$
when $u(0) = 1$. -/
noncomputable def thomasFermiInitialSlope (v₀ : ℝ) : ℝ :=
  -((3 / 16 : ℝ) ^ (1 / 3 : ℝ)) * v₀

/-- Definitional unfolding of `thomasFermiInitialSlope`. -/
theorem thomasFermiInitialSlope_def (v₀ : ℝ) :
    thomasFermiInitialSlope v₀ = -((3 / 16 : ℝ) ^ (1 / 3 : ℝ)) * v₀ := rfl

private lemma rpow_16_3_mul_3_16 :
    (16 / 3 : ℝ) ^ (1 / 3 : ℝ) * (3 / 16 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
  rw [← Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

/-- Round-trip slope identity: `thomasFermiInitialSlope (majoranaV 1 u₁) = u₁`. -/
@[simp, grind =]
theorem thomasFermiInitialSlope_majoranaV_one (u₁ : ℝ) :
    thomasFermiInitialSlope (majoranaV 1 u₁) = u₁ := by
  simp only [thomasFermiInitialSlope, majoranaV, Real.one_rpow, mul_one]
  calc -((3 / 16 : ℝ) ^ (1 / 3 : ℝ)) * (-((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) * u₁)
      = ((16 / 3 : ℝ) ^ (1 / 3 : ℝ) * (3 / 16 : ℝ) ^ (1 / 3 : ℝ)) * u₁ := by ring
    _ = u₁ := by rw [rpow_16_3_mul_3_16, one_mul]

/-- Round-trip slope identity: `majoranaV 1 (thomasFermiInitialSlope v₀) = v₀`. -/
@[simp, grind =]
theorem majoranaV_one_thomasFermiInitialSlope (v₀ : ℝ) :
    majoranaV 1 (thomasFermiInitialSlope v₀) = v₀ := by
  simp only [majoranaV, thomasFermiInitialSlope, Real.one_rpow, mul_one]
  calc -((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) * (-((3 / 16 : ℝ) ^ (1 / 3 : ℝ)) * v₀)
      = ((16 / 3 : ℝ) ^ (1 / 3 : ℝ) * (3 / 16 : ℝ) ^ (1 / 3 : ℝ)) * v₀ := by ring
    _ = v₀ := by rw [rpow_16_3_mul_3_16, one_mul]

private lemma const144_mul_3_16 :
    (144 : ℝ) ^ (1 / 3 : ℝ) * (3 / 16 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
  rw [← Real.mul_rpow (by norm_num) (by norm_num)]
  have h27 : (144 : ℝ) * (3 / 16 : ℝ) = 3 ^ 3 := by norm_num
  rw [h27, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma const144_div_16_3 :
    (144 : ℝ) ^ (1 / 3 : ℝ) = 3 * (16 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
  calc (144 : ℝ) ^ (1 / 3 : ℝ)
      = (144 : ℝ) ^ (1 / 3 : ℝ) * (((3 / 16 : ℝ) * (16 / 3 : ℝ)) ^ (1 / 3 : ℝ)) := by norm_num
    _ = ((144 : ℝ) ^ (1 / 3 : ℝ) * (3 / 16 : ℝ) ^ (1 / 3 : ℝ)) * (16 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by norm_num), mul_assoc]
    _ = 3 * (16 / 3 : ℝ) ^ (1 / 3 : ℝ) := by rw [const144_mul_3_16]

private lemma const_16_3_rpow_three :
    ((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 16 / 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma const144_neg_sixth_sq :
    ((144 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2 = (144 : ℝ) ^ (-(1 / 3 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma const144_rpow_half :
    (144 : ℝ) ^ (1 / 2 : ℝ) = 12 := by
  rw [← Real.sqrt_eq_rpow]
  have h144 : (144 : ℝ) = 12 ^ 2 := by norm_num
  rw [h144, Real.sqrt_sq (by norm_num)]

private lemma const144_neg_sixth_eq :
    (144 : ℝ) ^ (-(1 / 6 : ℝ)) = (16 / 3 : ℝ) ^ (1 / 3 : ℝ) / 4 := by
  have h1 : ((144 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 3 = 1 / 12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (-(1 / 6 : ℝ)) * ((3 : ℕ) : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), const144_rpow_half, one_div]
  have hpow : ((144 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 3 = ((16 / 3 : ℝ) ^ (1 / 3 : ℝ) / 4) ^ 3 := by
    rw [div_pow, h1, const_16_3_rpow_three]
    norm_num
  have hfac : ((144 : ℝ) ^ (-(1 / 6 : ℝ)) - (16 / 3 : ℝ) ^ (1 / 3 : ℝ) / 4) *
      (((144 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2 +
        (144 : ℝ) ^ (-(1 / 6 : ℝ)) * ((16 / 3 : ℝ) ^ (1 / 3 : ℝ) / 4) +
        ((16 / 3 : ℝ) ^ (1 / 3 : ℝ) / 4) ^ 2) = 0 := by
    linear_combination hpow
  rcases mul_eq_zero.mp hfac with h0 | hpos
  · linarith
  · have h1p : (0 : ℝ) < ((144 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2 := by positivity
    have h2p : (0 : ℝ) ≤ (144 : ℝ) ^ (-(1 / 6 : ℝ)) * ((16 / 3 : ℝ) ^ (1 / 3 : ℝ) / 4) := by
      positivity
    have h3p : (0 : ℝ) ≤ ((16 / 3 : ℝ) ^ (1 / 3 : ℝ) / 4) ^ 2 := by positivity
    linarith

private lemma const_c1_c2_sq :
    (144 : ℝ) ^ (-(1 / 6 : ℝ)) * ((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = 4 / 3 := by
  rw [const144_neg_sixth_eq]
  calc ((16 / 3 : ℝ) ^ (1 / 3 : ℝ) / 4) * ((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 2
      = ((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 / 4 := by ring
    _ = 4 / 3 := by rw [const_16_3_rpow_three]; norm_num

private lemma const144_pos_third_mul_neg_third :
    (144 : ℝ) ^ (1 / 3 : ℝ) * (144 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 := by
  rw [← Real.rpow_add (by norm_num)]
  norm_num

/-- **Forward Majorana ODE reduction**: along any classical solution $u$ of
$u''(x) = \sqrt{u(x)^3 / x}$ at $x > 0$ with $u(x) > 0$, the Majorana coordinates
$T(z) = t(z, u(z))$ and $V(z) = v(u(z), u'(z))$ satisfy explicit derivative identities
$T'(x) = \frac{1}{2} 144^{-1/6} x^{-1/2} u(x)^{1/6} G(T(x), V(x))$,
$V'(x) = (16/3)^{1/3} x^{-1/2} u(x)^{1/6} \frac{F(T(x), V(x))}{8}$,
and consequently the reduced Majorana differential equation
$(1 - T(x)^2 V(x)) V'(x) = 8 (T(x) V(x)^2 - 1) T'(x)$. -/
theorem majorana_transform_reduces_thomasFermi {u : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hu_pos : 0 < u x) (hu0 : DifferentiableAt ℝ u x) (hu1 : DifferentiableAt ℝ (deriv u) x)
    (hode : deriv (deriv u) x = Real.sqrt (u x ^ 3 / x)) :
    let T : ℝ → ℝ := fun z ↦ majoranaT z (u z)
    let V : ℝ → ℝ := fun z ↦ majoranaV (u z) (deriv u z)
    HasDerivAt T
        ((144 : ℝ) ^ (-(1 / 6 : ℝ)) / 2 * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
          majoranaG (T x, V x)) x ∧
      HasDerivAt V
        ((16 / 3 : ℝ) ^ (1 / 3 : ℝ) * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
          (majoranaF (T x, V x) / 8)) x ∧
      majoranaG (T x, V x) * deriv V x = majoranaF (T x, V x) * deriv T x := by
  intro T V
  let c₁ : ℝ := (144 : ℝ) ^ (-(1 / 6 : ℝ))
  let c₂ : ℝ := (16 / 3 : ℝ) ^ (1 / 3 : ℝ)
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos (by norm_num) _
  have hc_rel : c₁ ^ 2 * c₂ = (1 / 3 : ℝ) := by
    dsimp [c₁, c₂]
    have h144_neg : (144 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / (144 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), inv_eq_one_div]
    calc ((144 : ℝ) ^ (-(1 / 6 : ℝ))) ^ 2 * (16 / 3 : ℝ) ^ (1 / 3 : ℝ)
        = (144 : ℝ) ^ (-(1 / 3 : ℝ)) * (16 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [const144_neg_sixth_sq]
      _ = (1 / (144 : ℝ) ^ (1 / 3 : ℝ)) * (16 / 3 : ℝ) ^ (1 / 3 : ℝ) := by rw [h144_neg]
      _ = (1 / (3 * (16 / 3 : ℝ) ^ (1 / 3 : ℝ))) * (16 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
          rw [const144_div_16_3]
      _ = 1 / 3 := by field_simp [hc₂_pos.ne']
  have hc_prod : c₁ * c₂ ^ 2 = 4 / 3 := const_c1_c2_sq
  have hc₁_c₂ : c₁ / 2 = c₂ / 8 := by linarith [const144_neg_sixth_eq]
  have hx_pow_half : x ^ (1 / 2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  have hu_pow_sub : u x ^ (1 / 6 : ℝ) = u x ^ (-(5 / 6 : ℝ)) * u x := by
    have hr := Real.rpow_add hu_pos (-(5 / 6 : ℝ)) 1
    rw [Real.rpow_one, show -(5 / 6 : ℝ) + 1 = 1 / 6 by norm_num] at hr
    exact hr
  have hu_32_sqrt : u x ^ (3 / 2 : ℝ) = Real.sqrt (u x ^ 3) := by
    rw [show (3 / 2 : ℝ) = (3 : ℝ) * (1 / 2 : ℝ) by norm_num, Real.rpow_mul hu_pos.le,
      Real.sqrt_eq_rpow]
    norm_cast
  have hsqrt_prod : Real.sqrt (u x ^ 3 / x) = x ^ (-(1 / 2 : ℝ)) * u x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_div (pow_nonneg hu_pos.le 3), ← hu_32_sqrt, ← hx_pow_half,
      Real.rpow_neg hx.le, div_eq_inv_mul]
  have hT_pow : T x ^ 2 * V x =
      -((c₁ ^ 2 * c₂) * x * u x ^ (-(1 : ℝ)) * deriv u x) := by
    dsimp [T, V, majoranaT, majoranaV]
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have hu_sum : (u x ^ (1 / 6 : ℝ)) ^ 2 * u x ^ (-(4 / 3 : ℝ)) = u x ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos]
      congr 1; norm_num
    calc ((144 : ℝ) ^ (-(1 / 6 : ℝ)) * Real.sqrt x * u x ^ (1 / 6 : ℝ)) ^ 2 *
          (-((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) * u x ^ (-(4 / 3 : ℝ)) * deriv u x)
        = -(c₁ ^ 2 * c₂) * Real.sqrt x ^ 2 *
            ((u x ^ (1 / 6 : ℝ)) ^ 2 * u x ^ (-(4 / 3 : ℝ))) * deriv u x := by
            dsimp [c₁, c₂]; ring
      _ = -((c₁ ^ 2 * c₂) * x * u x ^ (-(1 : ℝ)) * deriv u x) := by
            rw [hsq, hu_sum]; ring
  have hT_prod : T x * V x ^ 2 =
      c₁ * c₂ ^ 2 * Real.sqrt x * u x ^ (-(5 / 2 : ℝ)) * deriv u x ^ 2 := by
    dsimp [T, V, majoranaT, majoranaV]
    have hu_sum : u x ^ (1 / 6 : ℝ) * (u x ^ (-(4 / 3 : ℝ))) ^ 2 = u x ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos]
      congr 1; norm_num
    calc (144 : ℝ) ^ (-(1 / 6 : ℝ)) * Real.sqrt x * u x ^ (1 / 6 : ℝ) *
          (-((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) * u x ^ (-(4 / 3 : ℝ)) * deriv u x) ^ 2
        = c₁ * c₂ ^ 2 * Real.sqrt x * (u x ^ (1 / 6 : ℝ) * (u x ^ (-(4 / 3 : ℝ))) ^ 2) *
            deriv u x ^ 2 := by dsimp [c₁, c₂]; ring
      _ = c₁ * c₂ ^ 2 * Real.sqrt x * u x ^ (-(5 / 2 : ℝ)) * deriv u x ^ 2 := by
            rw [hu_sum]
  have hT_deriv : HasDerivAt T
      ((144 : ℝ) ^ (-(1 / 6 : ℝ)) / 2 * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
        majoranaG (T x, V x)) x := by
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.ne'
    have hup : HasDerivAt (fun z ↦ u z ^ (1 / 6 : ℝ))
        (deriv u x * (1 / 6 : ℝ) * u x ^ (1 / 6 - 1 : ℝ)) x :=
      hu0.hasDerivAt.rpow_const (Or.inl hu_pos.ne')
    have hmul := (hsq.const_mul c₁).mul hup
    have hcongr : (fun z ↦ c₁ * Real.sqrt z) * (fun z ↦ u z ^ (1 / 6 : ℝ)) = T := by
      ext z; simp [T, majoranaT, c₁, mul_assoc]
    rw [hcongr] at hmul
    refine hmul.congr_deriv ?_
    have h1 : (1 / 6 : ℝ) - 1 = -(5 / 6 : ℝ) := by norm_num
    have h2 : majoranaG (T x, V x) = 1 + (1 / 3 : ℝ) * x * (u x)⁻¹ * deriv u x := by
      rw [majoranaG_apply, hT_pow, hc_rel, Real.rpow_neg_one]; ring
    have h3 : 1 / (2 * Real.sqrt x) = (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
      rw [← hx_pow_half, Real.rpow_neg hx.le]; ring
    have h4 : Real.sqrt x = x ^ (-(1 / 2 : ℝ)) * x := by
      have hr := Real.rpow_add hx (-(1 / 2 : ℝ)) 1
      rw [Real.rpow_one, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, hx_pow_half] at hr
      exact hr
    have hu_cancel : u x * (u x)⁻¹ = 1 := mul_inv_cancel₀ hu_pos.ne'
    rw [h1, h2, h3]
    calc c₁ * ((1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * u x ^ (1 / 6 : ℝ) +
          c₁ * Real.sqrt x * (deriv u x * (1 / 6 : ℝ) * u x ^ (-(5 / 6 : ℝ)))
        = (c₁ / 2 * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ)) +
            c₁ * (x ^ (-(1 / 2 : ℝ)) * x) *
              ((1 / 6 : ℝ) * (u x ^ (-(5 / 6 : ℝ)) * u x * (u x)⁻¹) * deriv u x) := by
            rw [h4, mul_assoc _ (u x) (u x)⁻¹, hu_cancel, mul_one]; ring
      _ = c₁ / 2 * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
            (1 + (1 / 3 : ℝ) * x * (u x)⁻¹ * deriv u x) := by
            rw [← hu_pow_sub]; ring
  have hV_deriv : HasDerivAt V
      ((16 / 3 : ℝ) ^ (1 / 3 : ℝ) * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
        (majoranaF (T x, V x) / 8)) x := by
    have hup : HasDerivAt (fun z ↦ u z ^ (-(4 / 3 : ℝ)))
        (deriv u x * (-(4 / 3 : ℝ)) * u x ^ (-(4 / 3 : ℝ) - 1)) x :=
      hu0.hasDerivAt.rpow_const (Or.inl hu_pos.ne')
    have hmul := (hup.const_mul (-c₂)).mul hu1.hasDerivAt
    have hcongr : (fun z ↦ -c₂ * u z ^ (-(4 / 3 : ℝ))) * deriv u = V := by
      ext z; simp [V, majoranaV, c₂]
    rw [hcongr] at hmul
    refine hmul.congr_deriv ?_
    have h1 : -(4 / 3 : ℝ) - 1 = -(7 / 3 : ℝ) := by norm_num
    rw [h1, hode, hsqrt_prod, majoranaF_apply, hT_prod, hc_prod]
    have hux_exp1 : u x ^ (1 / 6 : ℝ) * u x ^ (-(5 / 2 : ℝ)) = u x ^ (-(7 / 3 : ℝ)) := by
      rw [← Real.rpow_add hu_pos]
      congr 1; norm_num
    have hux_exp3 : u x ^ (-(4 / 3 : ℝ)) * u x ^ (3 / 2 : ℝ) = u x ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hu_pos]
      congr 1; norm_num
    have hx_cancel : x ^ (-(1 / 2 : ℝ)) * Real.sqrt x = 1 := by
      rw [← hx_pow_half, ← Real.rpow_add hx]
      norm_num
    have hsplit : x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
        (4 / 3 * Real.sqrt x * u x ^ (-(5 / 2 : ℝ)) * deriv u x ^ 2) =
        4 / 3 * (x ^ (-(1 / 2 : ℝ)) * Real.sqrt x) *
          (u x ^ (1 / 6 : ℝ) * u x ^ (-(5 / 2 : ℝ))) * deriv u x ^ 2 := by ring
    have hterm2 : c₂ * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
        (4 / 3 * Real.sqrt x * u x ^ (-(5 / 2 : ℝ)) * deriv u x ^ 2 - 1) =
        4 / 3 * c₂ * u x ^ (-(7 / 3 : ℝ)) * deriv u x ^ 2 -
          c₂ * u x ^ (-(4 / 3 : ℝ)) * (x ^ (-(1 / 2 : ℝ)) * u x ^ (3 / 2 : ℝ)) := by
      calc c₂ * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
            (4 / 3 * Real.sqrt x * u x ^ (-(5 / 2 : ℝ)) * deriv u x ^ 2 - 1)
          = c₂ * (x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
              (4 / 3 * Real.sqrt x * u x ^ (-(5 / 2 : ℝ)) * deriv u x ^ 2)) -
              c₂ * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) := by ring
        _ = c₂ * (4 / 3 * (x ^ (-(1 / 2 : ℝ)) * Real.sqrt x) *
              (u x ^ (1 / 6 : ℝ) * u x ^ (-(5 / 2 : ℝ))) * deriv u x ^ 2) -
              c₂ * x ^ (-(1 / 2 : ℝ)) * (u x ^ (-(4 / 3 : ℝ)) * u x ^ (3 / 2 : ℝ)) := by
            rw [hsplit, hux_exp3]
        _ = 4 / 3 * c₂ * u x ^ (-(7 / 3 : ℝ)) * deriv u x ^ 2 -
              c₂ * u x ^ (-(4 / 3 : ℝ)) * (x ^ (-(1 / 2 : ℝ)) * u x ^ (3 / 2 : ℝ)) := by
            rw [hx_cancel, mul_one, hux_exp1]; ring
    calc -c₂ * (deriv u x * -(4 / 3 : ℝ) * u x ^ (-(7 / 3 : ℝ))) * deriv u x +
          -c₂ * u x ^ (-(4 / 3 : ℝ)) * (x ^ (-(1 / 2 : ℝ)) * u x ^ (3 / 2 : ℝ))
        = 4 / 3 * c₂ * u x ^ (-(7 / 3 : ℝ)) * deriv u x ^ 2 -
            c₂ * u x ^ (-(4 / 3 : ℝ)) * (x ^ (-(1 / 2 : ℝ)) * u x ^ (3 / 2 : ℝ)) := by ring
      _ = c₂ * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
            (8 * (4 / 3 * Real.sqrt x * u x ^ (-(5 / 2 : ℝ)) * deriv u x ^ 2 - 1) / 8) := by
          rw [show 8 * (4 / 3 * Real.sqrt x * u x ^ (-(5 / 2 : ℝ)) * deriv u x ^ 2 - 1) / 8 =
            4 / 3 * Real.sqrt x * u x ^ (-(5 / 2 : ℝ)) * deriv u x ^ 2 - 1 by ring]
          exact hterm2.symm
  refine ⟨hT_deriv, hV_deriv, ?_⟩
  rw [hT_deriv.deriv, hV_deriv.deriv]
  calc majoranaG (T x, V x) * (c₂ * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
        (majoranaF (T x, V x) / 8))
      = (c₂ / 8) * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
          majoranaG (T x, V x) * majoranaF (T x, V x) := by ring
    _ = (c₁ / 2) * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) *
          majoranaG (T x, V x) * majoranaF (T x, V x) := by rw [hc₁_c₂]
    _ = majoranaF (T x, V x) *
          (c₁ / 2 * x ^ (-(1 / 2 : ℝ)) * u x ^ (1 / 6 : ℝ) * majoranaG (T x, V x)) := by ring

/-- Exact Sommerfeld singular power-law solution $u_s(x) = 144 x^{-3}$ of the Thomas–Fermi
equation (Footnote 2 of Seiler and Seiss). -/
noncomputable def sommerfeldSol (x : ℝ) : ℝ :=
  144 / x ^ 3

/-- Definitional unfolding of `sommerfeldSol`. -/
theorem sommerfeldSol_def (x : ℝ) : sommerfeldSol x = 144 / x ^ 3 := rfl

/-- The Sommerfeld singular solution $u_s(x) = 144 x^{-3}$ satisfies positivity, the
Thomas–Fermi ODE $u_s''(x) = \sqrt{u_s(x)^3 / x}$ for all $x > 0$, the asymptotic condition
$\lim_{x \to \infty} u_s(x) = 0$, and maps under the forward Majorana transformation identically
to the saddle equilibrium $(1, 1)$ for all $x > 0$. -/
theorem sommerfeldSol_is_thomasFermi_sol :
    (∀ x : ℝ, 0 < x →
      0 < sommerfeldSol x ∧
        DifferentiableAt ℝ sommerfeldSol x ∧
        DifferentiableAt ℝ (deriv sommerfeldSol) x ∧
        deriv (deriv sommerfeldSol) x = Real.sqrt (sommerfeldSol x ^ 3 / x) ∧
        (majoranaT x (sommerfeldSol x), majoranaV (sommerfeldSol x) (deriv sommerfeldSol x)) =
          (1, 1)) ∧
      Tendsto sommerfeldSol atTop (𝓝 0) := by
  have hd1_fn : ∀ x ≠ (0 : ℝ),
      HasDerivAt sommerfeldSol (-432 / x ^ 4) x := fun x hx ↦ by
    have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have hinv : HasDerivAt (fun z : ℝ ↦ (z ^ 3)⁻¹) (-(3 * x ^ 2) / (x ^ 3) ^ 2) x :=
      hpow.inv (pow_ne_zero 3 hx)
    have hmul := hinv.const_mul (144 : ℝ)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      simp [sommerfeldSol, div_eq_mul_inv])).congr_deriv ?_
    field_simp [hx]
    ring
  have hd1_eq : ∀ x ≠ (0 : ℝ), deriv sommerfeldSol =ᶠ[𝓝 x] fun z ↦ -432 / z ^ 4 := fun x hx ↦ by
    filter_upwards [eventually_ne_nhds hx] with z hz
    exact (hd1_fn z hz).deriv
  have hd2_fn : ∀ x ≠ (0 : ℝ),
      HasDerivAt (fun z ↦ -432 / z ^ 4) (1728 / x ^ 5) x := fun x hx ↦ by
    have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have hinv : HasDerivAt (fun z : ℝ ↦ (z ^ 4)⁻¹) (-(4 * x ^ 3) / (x ^ 4) ^ 2) x :=
      hpow.inv (pow_ne_zero 4 hx)
    have hmul := hinv.const_mul (-432 : ℝ)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      simp [div_eq_mul_inv])).congr_deriv ?_
    field_simp [hx]
    ring
  constructor
  · intro x hx
    have hus : 0 < sommerfeldSol x := div_pos (by norm_num) (pow_pos hx 3)
    have hd1_at : DifferentiableAt ℝ sommerfeldSol x := (hd1_fn x hx.ne').differentiableAt
    have hd2_at : DifferentiableAt ℝ (deriv sommerfeldSol) x :=
      (hd2_fn x hx.ne').differentiableAt.congr_of_eventuallyEq (hd1_eq x hx.ne')
    have hdd : deriv (deriv sommerfeldSol) x = 1728 / x ^ 5 := by
      rw [(hd1_eq x hx.ne').deriv_eq, (hd2_fn x hx.ne').deriv]
    have hode : deriv (deriv sommerfeldSol) x = Real.sqrt (sommerfeldSol x ^ 3 / x) := by
      rw [hdd, sommerfeldSol_def]
      have hsq : 1728 / x ^ 5 = Real.sqrt ((1728 / x ^ 5) ^ 2) :=
        (Real.sqrt_sq (div_nonneg (by norm_num) (pow_nonneg hx.le 5))).symm
      rw [hsq]
      congr 1
      field_simp [hx.ne']
      ring
    have hT : majoranaT x (sommerfeldSol x) = 1 := by
      rw [majoranaT_def, sommerfeldSol_def, Real.div_rpow (by norm_num) (pow_pos hx 3).le,
        ← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le,
        show ((3 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      have h144 : (144 : ℝ) ^ (-(1 / 6 : ℝ)) * (144 : ℝ) ^ (1 / 6 : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num)]
        norm_num
      have hx_pos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
      calc (144 : ℝ) ^ (-(1 / 6 : ℝ)) * x ^ (1 / 2 : ℝ) *
            ((144 : ℝ) ^ (1 / 6 : ℝ) / x ^ (1 / 2 : ℝ))
          = ((144 : ℝ) ^ (-(1 / 6 : ℝ)) * (144 : ℝ) ^ (1 / 6 : ℝ)) *
              (x ^ (1 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) := by ring
        _ = 1 * 1 := by rw [h144, div_self hx_pos.ne']
        _ = 1 := one_mul 1
    have hV : majoranaV (sommerfeldSol x) (deriv sommerfeldSol x) = 1 := by
      rw [majoranaV_def, (hd1_fn x hx.ne').deriv, sommerfeldSol_def,
        Real.div_rpow (by norm_num) (pow_pos hx 3).le,
        ← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le,
        show ((3 : ℕ) : ℝ) * (-(4 / 3 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, div_inv_eq_mul]
      have h144_43 : (144 : ℝ) ^ (-(4 / 3 : ℝ)) = (144 : ℝ) ^ (-(1 / 3 : ℝ)) / 144 := by
        rw [show -(4 / 3 : ℝ) = -(1 / 3 : ℝ) + (-1 : ℝ) by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_neg_one]
        ring
      have hconst : (16 / 3 : ℝ) ^ (1 / 3 : ℝ) * (144 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 3 := by
        rw [← const144_neg_sixth_sq, mul_comm, const144_neg_sixth_eq]
        calc (((16 / 3 : ℝ) ^ (1 / 3 : ℝ) / 4) ^ 2) * (16 / 3 : ℝ) ^ (1 / 3 : ℝ)
            = ((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 / 16 := by ring
          _ = 1 / 3 := by rw [const_16_3_rpow_three]; norm_num
      rw [h144_43]
      calc -((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) * ((144 : ℝ) ^ (-(1 / 3 : ℝ)) / 144 * x ^ 4) *
            (-432 / x ^ 4)
          = 3 * ((16 / 3 : ℝ) ^ (1 / 3 : ℝ) * (144 : ℝ) ^ (-(1 / 3 : ℝ))) *
              (x ^ 4 / x ^ 4) := by ring
        _ = 3 * (1 / 3) * 1 := by rw [hconst, div_self (pow_ne_zero 4 hx.ne')]
        _ = 1 := by ring
    exact ⟨hus, hd1_at, hd2_at, hode, Prod.ext hT hV⟩
  · have hp : Tendsto (fun x : ℝ ↦ x ^ 3) atTop atTop :=
      tendsto_pow_atTop (by decide : 3 ≠ 0)
    have hinv : Tendsto (fun x : ℝ ↦ (x ^ 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hp
    have hmul : Tendsto (fun x : ℝ ↦ (144 : ℝ) * (x ^ 3)⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (144 : ℝ)
    exact hmul.congr fun x ↦ by simp [sommerfeldSol, div_eq_mul_inv]

/-- Non-injectivity of the Majorana transformation on `{x > 0, u > 0}`: distinct points
`(1, 144, -432)` and `(2, 18, -27)` on the Sommerfeld trajectory both map to `(1, 1)`. -/
theorem majorana_transform_not_injOn :
    ¬ Set.InjOn (fun ρ : ℝ × ℝ × ℝ ↦ (majoranaT ρ.1 ρ.2.1, majoranaV ρ.2.1 ρ.2.2))
      {ρ | 0 < ρ.1 ∧ 0 < ρ.2.1} := by
  intro hinj
  have h1 := (sommerfeldSol_is_thomasFermi_sol.1 1 one_pos)
  have h2 := (sommerfeldSol_is_thomasFermi_sol.1 2 two_pos)
  have heq : (majoranaT 1 (sommerfeldSol 1), majoranaV (sommerfeldSol 1) (deriv sommerfeldSol 1)) =
      (majoranaT 2 (sommerfeldSol 2), majoranaV (sommerfeldSol 2) (deriv sommerfeldSol 2)) := by
    rw [h1.2.2.2.2, h2.2.2.2.2]
  have hmem1 : (1, sommerfeldSol 1, deriv sommerfeldSol 1) ∈
      {ρ : ℝ × ℝ × ℝ | 0 < ρ.1 ∧ 0 < ρ.2.1} :=
    ⟨one_pos, h1.1⟩
  have hmem2 : (2, sommerfeldSol 2, deriv sommerfeldSol 2) ∈
      {ρ : ℝ × ℝ × ℝ | 0 < ρ.1 ∧ 0 < ρ.2.1} :=
    ⟨two_pos, h2.1⟩
  have hpt := hinj hmem1 hmem2 heq
  linarith [congrArg Prod.fst hpt]

/-! ### 3. Esposito Back-Transformation and Augmented Free-BVP System -/

/-- Esposito weight function $w(t, v) = \frac{6 t v}{t^2 v - 1}$. -/
noncomputable def espositoW (t v : ℝ) : ℝ :=
  6 * t * v / (t ^ 2 * v - 1)

/-- Definitional unfolding of `espositoW`. -/
theorem espositoW_def (t v : ℝ) : espositoW t v = 6 * t * v / (t ^ 2 * v - 1) := rfl

/-- Esposito auxiliary integral $\mathcal{I}(t) = \int_0^t \frac{\tau v(\tau)}{1 - \tau^2
v(\tau)}\,d\tau$. -/
noncomputable def espositoIntegral (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, τ * v τ / (1 - τ ^ 2 * v τ)

/-- Definitional unfolding of `espositoIntegral`. -/
theorem espositoIntegral_def (v : ℝ → ℝ) (t : ℝ) :
    espositoIntegral v t = ∫ τ in (0 : ℝ)..t, τ * v τ / (1 - τ ^ 2 * v τ) := rfl

/-- Parametric coordinate $x(t, I) = 144^{1/3} t^2 e^{2 I}$ in Esposito's back-transformation. -/
noncomputable def tfParamX (t I : ℝ) : ℝ :=
  (144 : ℝ) ^ (1 / 3 : ℝ) * t ^ 2 * Real.exp (2 * I)

/-- Definitional unfolding of `tfParamX`. -/
theorem tfParamX_def (t I : ℝ) :
    tfParamX t I = (144 : ℝ) ^ (1 / 3 : ℝ) * t ^ 2 * Real.exp (2 * I) := rfl

/-- Parametric coordinate $u(I) = e^{-6 I}$ in Esposito's back-transformation. -/
noncomputable def tfParamU (I : ℝ) : ℝ :=
  Real.exp (-6 * I)

/-- Definitional unfolding of `tfParamU`. -/
theorem tfParamU_def (I : ℝ) : tfParamU I = Real.exp (-6 * I) := rfl

/-- Parametric derivative $u'(v, I) = -3 \cdot 144^{-1/3} v e^{-8 I}$ along the prolonged
Majorana curve. -/
noncomputable def tfParamSlope (v I : ℝ) : ℝ :=
  -3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * v * Real.exp (-8 * I)

/-- Definitional unfolding of `tfParamSlope`. -/
theorem tfParamSlope_def (v I : ℝ) :
    tfParamSlope v I = -3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * v * Real.exp (-8 * I) := rfl

/-- At $I = 0$, the parametric slope `tfParamSlope v₀ 0` reduces to
`thomasFermiInitialSlope v₀ = -(3/16)^{1/3} v₀`. -/
@[simp, grind =]
theorem tfParamSlope_zero (v₀ : ℝ) : tfParamSlope v₀ 0 = thomasFermiInitialSlope v₀ := by
  simp only [tfParamSlope, thomasFermiInitialSlope, mul_zero, Real.exp_zero, mul_one]
  have hconst : -3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) = -((3 / 16 : ℝ) ^ (1 / 3 : ℝ)) := by
    have hmul : (144 : ℝ) ^ (1 / 3 : ℝ) * (3 / 16 : ℝ) ^ (1 / 3 : ℝ) = 3 := const144_mul_3_16
    calc -3 * (144 : ℝ) ^ (-(1 / 3 : ℝ))
        = -((144 : ℝ) ^ (1 / 3 : ℝ) * (3 / 16 : ℝ) ^ (1 / 3 : ℝ)) *
            (144 : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hmul]
      _ = -((144 : ℝ) ^ (1 / 3 : ℝ) * (144 : ℝ) ^ (-(1 / 3 : ℝ))) *
            (3 / 16 : ℝ) ^ (1 / 3 : ℝ) := by ring
      _ = -((3 / 16 : ℝ) ^ (1 / 3 : ℝ)) := by
            rw [const144_pos_third_mul_neg_third]; ring
  rw [show -3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * v₀ = (-3 * (144 : ℝ) ^ (-(1 / 3 : ℝ))) * v₀ by ring,
    hconst]

/-- Equivalence between Esposito's integral formulas `\eqref{eq:ansuw}`–`\eqref{eq:xt}` in
terms of $w(\tau, v(\tau)) = \frac{6\tau v(\tau)}{\tau^2 v(\tau) - 1}$ and the parametric
formulas `tfParamU (espositoIntegral v t)`, `tfParamX t (espositoIntegral v t)`. -/
theorem esposito_ansatz_eq_tfParam {v : ℝ → ℝ} {t : ℝ} :
    Real.exp (∫ τ in (0 : ℝ)..t, espositoW τ (v τ)) = tfParamU (espositoIntegral v t) ∧
      (144 : ℝ) ^ (1 / 3 : ℝ) * t ^ 2 *
          Real.exp (-(1 / 3 : ℝ) * ∫ τ in (0 : ℝ)..t, espositoW τ (v τ)) =
        tfParamX t (espositoIntegral v t) := by
  have hint : ∫ τ in (0 : ℝ)..t, espositoW τ (v τ) = -6 * espositoIntegral v t := by
    have hfun : (fun τ ↦ espositoW τ (v τ)) =
        fun τ ↦ (-6 : ℝ) * (τ * v τ / (1 - τ ^ 2 * v τ)) := by
      ext τ
      simp only [espositoW]
      by_cases h : τ ^ 2 * v τ - 1 = 0
      · have h' : 1 - τ ^ 2 * v τ = 0 := by linarith
        simp [h, h']
      · have h' : 1 - τ ^ 2 * v τ ≠ 0 := fun h0 ↦ h (by linarith)
        field_simp [h, h']
        ring
    rw [hfun, intervalIntegral.integral_const_mul, espositoIntegral_def]
  rw [hint, tfParamU_def, tfParamX_def]
  refine ⟨rfl, ?_⟩
  congr 2
  ring

private lemma majorana_transform_inv_identities (t v I : ℝ) (ht : 0 < t) :
    majoranaT (tfParamX t I) (tfParamU I) = t ∧
      majoranaV (tfParamU I) (tfParamSlope v I) = v := by
  refine ⟨?_, ?_⟩
  · dsimp [majoranaT, tfParamX, tfParamU]
    have hsqrt_x : Real.sqrt ((144 : ℝ) ^ (1 / 3 : ℝ) * t ^ 2 * Real.exp (2 * I)) =
        (144 : ℝ) ^ (1 / 6 : ℝ) * t * Real.exp I := by
      have hsq : (144 : ℝ) ^ (1 / 3 : ℝ) * t ^ 2 * Real.exp (2 * I) =
          ((144 : ℝ) ^ (1 / 6 : ℝ) * t * Real.exp I) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((144 : ℝ) ^ (1 / 6 : ℝ)) 2,
          ← Real.rpow_mul (by norm_num), ← Real.exp_nat_mul]
        congr 2
        norm_num
      rw [hsq, Real.sqrt_sq]
      exact mul_nonneg (mul_nonneg (by positivity) ht.le) (Real.exp_pos _).le
    have hu_p : (Real.exp (-6 * I)) ^ (1 / 6 : ℝ) = Real.exp (-I) := by
      rw [← Real.exp_mul]; congr 1; ring
    have h144 : (144 : ℝ) ^ (-(1 / 6 : ℝ)) * (144 : ℝ) ^ (1 / 6 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hexp : Real.exp I * Real.exp (-I) = 1 := by rw [← Real.exp_add]; simp
    rw [hsqrt_x, hu_p]
    calc (144 : ℝ) ^ (-(1 / 6 : ℝ)) * ((144 : ℝ) ^ (1 / 6 : ℝ) * t * Real.exp I) * Real.exp (-I)
        = ((144 : ℝ) ^ (-(1 / 6 : ℝ)) * (144 : ℝ) ^ (1 / 6 : ℝ)) * t *
            (Real.exp I * Real.exp (-I)) := by ring
      _ = t := by rw [h144, hexp]; ring
  · dsimp [majoranaV, tfParamU, tfParamSlope]
    have hu_p : (Real.exp (-6 * I)) ^ (-(4 / 3 : ℝ)) = Real.exp (8 * I) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hexp : Real.exp (8 * I) * Real.exp (-8 * I) = 1 := by rw [← Real.exp_add]; simp
    have hconst : (16 / 3 : ℝ) ^ (1 / 3 : ℝ) * (3 * (144 : ℝ) ^ (-(1 / 3 : ℝ))) = 1 := by
      have hc : (3 : ℝ) * (144 : ℝ) ^ (-(1 / 3 : ℝ)) = ((16 / 3 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
        have hpos : (0 : ℝ) < (16 / 3 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
        rw [Real.rpow_neg (by norm_num), const144_div_16_3]
        field_simp [hpos.ne']
      rw [hc, mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne']
    rw [hu_p]
    calc -((16 / 3 : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (8 * I) *
          (-3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * v * Real.exp (-8 * I))
        = ((16 / 3 : ℝ) ^ (1 / 3 : ℝ) * (3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)))) *
            (Real.exp (8 * I) * Real.exp (-8 * I)) * v := by ring
      _ = v := by rw [hconst, hexp]; ring

private lemma tfParam_sqrt_ux_eq (t I : ℝ) (ht : 0 < t) :
    Real.sqrt (tfParamU I ^ 3 / tfParamX t I) =
      (144 : ℝ) ^ (-(1 / 6 : ℝ)) / t * Real.exp (-10 * I) := by
  dsimp [tfParamU, tfParamX]
  have hU3 : Real.exp (-6 * I) ^ 3 = Real.exp (-18 * I) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h144_pos : (0 : ℝ) < (144 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hdiv : Real.exp (-6 * I) ^ 3 / ((144 : ℝ) ^ (1 / 3 : ℝ) * t ^ 2 * Real.exp (2 * I)) =
      ((144 : ℝ) ^ (-(1 / 6 : ℝ)) / t * Real.exp (-10 * I)) ^ 2 := by
    rw [hU3, mul_pow, div_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-10 * I) = -20 * I by ring,
      const144_neg_sixth_sq, Real.rpow_neg (by norm_num)]
    field_simp [h144_pos.ne', ht.ne', (Real.exp_pos _).ne']
    rw [← Real.exp_add]; congr 1; ring
  rw [hdiv, Real.sqrt_sq]
  exact mul_nonneg (div_nonneg (by positivity) ht.le) (Real.exp_pos _).le

/-- **Graph back-transformation derivative identities**: for any $C^1$ solution $v$ of the
reduced Majorana ODE $(1 - t^2 v) v'(t) = 8(t v^2 - 1)$ on $[0, T)$ satisfying
$t^2 v(t) < 1$ on $[0, T)$, the Esposito parametrization
$(X(t), U(t), S(t)) = (\mathrm{tfParamX}\,t\,\mathcal{I}(t), \mathrm{tfParamU}\,\mathcal{I}(t),
\mathrm{tfParamSlope}\,v(t)\,\mathcal{I}(t))$ satisfies $X(0) = 0$, $U(0) = 1$,
$S(0) = -(3/16)^{1/3} v(0)$, $X'(t) > 0$, $U'(t) = S(t) X'(t)$,
$S'(t) = \sqrt{U(t)^3 / X(t)} X'(t)$, and inverts the forward Majorana map on $(0, T)$. -/
theorem esposito_backTransform_deriv_identities {T : ℝ} (hT : 0 < T) {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Ico 0 T))
    (hv_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ v t)
    (hv_dom : ∀ t ∈ Ico 0 T, t ^ 2 * v t < 1)
    (hv_ode : ∀ t ∈ Ioo 0 T, majoranaG (t, v t) * deriv v t = majoranaF (t, v t)) :
    let I : ℝ → ℝ := fun t ↦ espositoIntegral v t
    let X : ℝ → ℝ := fun t ↦ tfParamX t (I t)
    let U : ℝ → ℝ := fun t ↦ tfParamU (I t)
    let S : ℝ → ℝ := fun t ↦ tfParamSlope (v t) (I t)
    X 0 = 0 ∧ U 0 = 1 ∧ S 0 = thomasFermiInitialSlope (v 0) ∧
      StrictMonoOn X (Ico 0 T) ∧ ContinuousOn X (Ico 0 T) ∧ ContinuousOn U (Ico 0 T) ∧
      (∀ t ∈ Ioo 0 T, 0 < X t ∧ 0 < U t ∧
        HasDerivAt X (2 * (144 : ℝ) ^ (1 / 3 : ℝ) * t * Real.exp (2 * I t) /
          (1 - t ^ 2 * v t)) t ∧
        HasDerivAt U (S t * deriv X t) t ∧
        HasDerivAt S (Real.sqrt (U t ^ 3 / X t) * deriv X t) t ∧
        majoranaT (X t) (U t) = t ∧ majoranaV (U t) (S t) = v t) := by
  intro I X U S
  have hg_pos : ∀ t ∈ Ico 0 T, 0 < 1 - t ^ 2 * v t := fun t ht ↦ sub_pos.mpr (hv_dom t ht)
  have hf_cont : ContinuousOn (fun τ ↦ τ * v τ / (1 - τ ^ 2 * v τ)) (Ico 0 T) := by
    refine (continuousOn_id.mul hv_cont).div ?_ fun t ht ↦ (hg_pos t ht).ne'
    exact continuousOn_const.sub ((continuousOn_id.pow 2).mul hv_cont)
  have hI0 : I 0 = 0 := by simp [I, espositoIntegral]
  have hX0 : X 0 = 0 := by simp [X, tfParamX]
  have hU0 : U 0 = 1 := by simp [U, tfParamU, hI0]
  have hS0 : S 0 = thomasFermiInitialSlope (v 0) := by simp [S, hI0]
  have hI_cont : ContinuousOn I (Ico 0 T) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hT2 : 0 < T / 2 := half_pos hT
      have hint : MeasureTheory.IntegrableOn (fun τ ↦ τ * v τ / (1 - τ ^ 2 * v τ))
          (uIcc 0 (T / 2)) := by
        rw [uIcc_of_le hT2.le]
        exact (hf_cont.mono (Icc_subset_Ico_right (half_lt_self hT))).integrableOn_Icc
      have hcont_Icc : ContinuousOn I (Icc 0 (T / 2)) :=
        (intervalIntegral.continuousOn_primitive_interval hint).mono (by rw [uIcc_of_le hT2.le])
      have hnh : Icc 0 (T / 2) ∈ 𝓝[Ico 0 T] (0 : ℝ) := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Iio (T / 2), Iio_mem_nhds hT2, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩
      exact (hcont_Icc 0 ⟨le_rfl, hT2.le⟩).mono_of_mem_nhdsWithin hnh
    · let b := (t + T) / 2
      have htT : t < T := ht.2
      have htb : t < b := by dsimp [b]; linarith
      have hbT : b < T := by dsimp [b]; linarith
      have hb_pos : 0 ≤ b := by linarith [ht_pos, htb]
      have hint : MeasureTheory.IntegrableOn (fun τ ↦ τ * v τ / (1 - τ ^ 2 * v τ))
          (uIcc 0 b) := by
        rw [uIcc_of_le hb_pos]
        exact (hf_cont.mono (Icc_subset_Ico_right hbT)).integrableOn_Icc
      have hc := (intervalIntegral.continuousOn_primitive_interval hint) t
        (by rw [uIcc_of_le hb_pos]; exact ⟨ht_pos.le, htb.le⟩)
      have hnh : uIcc 0 b ∈ 𝓝 t := by
        rw [uIcc_of_le hb_pos]; exact Icc_mem_nhds ht_pos htb
      exact (hc.continuousAt hnh).continuousWithinAt
  have hX_cont : ContinuousOn X (Ico 0 T) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul
      (ContinuousOn.rexp (continuousOn_const.mul hI_cont))
  have hU_cont : ContinuousOn U (Ico 0 T) :=
    ContinuousOn.rexp (continuousOn_const.mul hI_cont)
  have hI_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt I (t * v t / (1 - t ^ 2 * v t)) t := by
    intro t ht
    have hint : IntervalIntegrable (fun τ ↦ τ * v τ / (1 - τ ^ 2 * v τ))
        MeasureTheory.volume 0 t :=
      (hf_cont.mono (Icc_subset_Ico_right ht.2)).intervalIntegrable_of_Icc ht.1.le
    have hsm : StronglyMeasurableAtFilter (fun τ ↦ τ * v τ / (1 - τ ^ 2 * v τ)) (𝓝 t) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hf_cont.mono Ioo_subset_Ico_self) t ht
    exact intervalIntegral.integral_hasDerivAt_right hint hsm
      ((hf_cont t (Ioo_subset_Ico_self ht)).continuousAt (Ico_mem_nhds ht.1 ht.2))
  have hX_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt X
      (2 * (144 : ℝ) ^ (1 / 3 : ℝ) * t * Real.exp (2 * I t) / (1 - t ^ 2 * v t)) t := by
    intro t ht
    have hJ := hI_deriv t ht
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hexp : HasDerivAt (fun τ ↦ Real.exp (2 * I τ))
        (Real.exp (2 * I t) * (2 * (t * v t / (1 - t ^ 2 * v t)))) t :=
      (hJ.const_mul 2).exp
    have hmul := (hsq.const_mul ((144 : ℝ) ^ (1 / 3 : ℝ))).mul hexp
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
      simp [X, tfParamX_def])).congr_deriv ?_
    have hg0 : 1 - t ^ 2 * v t ≠ 0 := (hg_pos t (Ioo_subset_Ico_self ht)).ne'
    field_simp [hg0]; ring
  have hX_pos_deriv : ∀ t ∈ Ioo 0 T,
      0 < 2 * (144 : ℝ) ^ (1 / 3 : ℝ) * t * Real.exp (2 * I t) / (1 - t ^ 2 * v t) := by
    intro t ht
    have h144 : (0 : ℝ) < (144 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) h144) ht.1) (Real.exp_pos _))
      (hg_pos t (Ioo_subset_Ico_self ht))
  have hX_mono : StrictMonoOn X (Ico 0 T) := by
    intro a ha b hb hab
    have hcont_Icc : ContinuousOn X (Icc a b) :=
      hX_cont.mono fun y hy ↦ ⟨ha.1.trans hy.1, hy.2.trans_lt hb.2⟩
    have hpos_Ioo : ∀ t ∈ Ioo a b, 0 < deriv X t := fun t ht ↦ by
      have ht_Ioo : t ∈ Ioo 0 T := ⟨lt_of_le_of_lt ha.1 ht.1, ht.2.trans hb.2⟩
      rw [(hX_deriv t ht_Ioo).deriv]
      exact hX_pos_deriv t ht_Ioo
    exact strictMonoOn_of_deriv_pos (convex_Icc a b) hcont_Icc (fun t ht ↦ by
      rw [interior_Icc] at ht; exact hpos_Ioo t ht) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  refine ⟨hX0, hU0, hS0, hX_mono, hX_cont, hU_cont, ?_⟩
  intro t ht
  have hg_ne : 1 - t ^ 2 * v t ≠ 0 := (hg_pos t (Ioo_subset_Ico_self ht)).ne'
  have h144_pos : (0 : ℝ) < (144 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hX_pos : 0 < X t := mul_pos (mul_pos h144_pos (pow_pos ht.1 2)) (Real.exp_pos _)
  have hU_pos : 0 < U t := Real.exp_pos _
  have hXd := hX_deriv t ht
  have hX'_eq : deriv X t =
      2 * (144 : ℝ) ^ (1 / 3 : ℝ) * t * Real.exp (2 * I t) / (1 - t ^ 2 * v t) := hXd.deriv
  have hId := hI_deriv t ht
  have hUd : HasDerivAt U (S t * deriv X t) t := by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-6 * I τ))
        (Real.exp (-6 * I t) * (-6 * (t * v t / (1 - t ^ 2 * v t)))) t :=
      (hId.const_mul (-6 : ℝ)).exp
    refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ rfl)).congr_deriv ?_
    rw [hX'_eq]
    dsimp [S, tfParamSlope]
    have hconst : (144 : ℝ) ^ (-(1 / 3 : ℝ)) * (144 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
      rw [mul_comm, const144_pos_third_mul_neg_third]
    have hexp_eq : Real.exp (-8 * I t) * Real.exp (2 * I t) = Real.exp (-6 * I t) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq1 : -3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * v t * Real.exp (-8 * I t) *
        (2 * (144 : ℝ) ^ (1 / 3 : ℝ) * t * Real.exp (2 * I t) / (1 - t ^ 2 * v t)) =
        -6 * ((144 : ℝ) ^ (-(1 / 3 : ℝ)) * (144 : ℝ) ^ (1 / 3 : ℝ)) * t * v t *
          (Real.exp (-8 * I t) * Real.exp (2 * I t)) / (1 - t ^ 2 * v t) := by ring
    rw [heq1, hconst, hexp_eq]
    ring
  have hSd : HasDerivAt S (Real.sqrt (U t ^ 3 / X t) * deriv X t) t := by
    have hv_d := (hv_diff t ht).hasDerivAt
    have hode_t : (1 - t ^ 2 * v t) * deriv v t = 8 * (t * v t ^ 2 - 1) := by
      simpa [majoranaG_apply, majoranaF_apply] using hv_ode t ht
    have hv'_eq : deriv v t = 8 * (t * v t ^ 2 - 1) / (1 - t ^ 2 * v t) :=
      eq_div_of_mul_eq hg_ne (by linarith)
    have hmul := (hv_d.const_mul (-3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)))).mul
      ((hId.const_mul (-8 : ℝ)).exp)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
      simp [S, tfParamSlope_def])).congr_deriv ?_
    rw [hv'_eq, hX'_eq, tfParam_sqrt_ux_eq t (I t) ht.1]
    have h144_sim : (144 : ℝ) ^ (1 / 6 : ℝ) = 12 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [show (1 / 6 : ℝ) = (1 / 2 : ℝ) + (-(1 / 3 : ℝ)) by norm_num,
        Real.rpow_add (by norm_num), const144_rpow_half]
    have hexp_comb : Real.exp (-10 * I t) * Real.exp (2 * I t) = Real.exp (-8 * I t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h144_p :
        (144 : ℝ) ^ (-(1 / 6 : ℝ)) * (144 : ℝ) ^ (1 / 3 : ℝ) = (144 : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; norm_num
    calc -3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * (8 * (t * v t ^ 2 - 1) / (1 - t ^ 2 * v t)) *
          Real.exp (-8 * I t) +
          -3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * v t *
            (Real.exp (-8 * I t) * (-8 * (t * v t / (1 - t ^ 2 * v t))))
        = 24 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-8 * I t) / (1 - t ^ 2 * v t) := by
            field_simp [hg_ne]; ring
      _ = 2 * ((144 : ℝ) ^ (-(1 / 6 : ℝ)) * (144 : ℝ) ^ (1 / 3 : ℝ)) *
            (Real.exp (-10 * I t) * Real.exp (2 * I t)) / (1 - t ^ 2 * v t) := by
            rw [h144_p, h144_sim, hexp_comb]; ring
      _ = (144 : ℝ) ^ (-(1 / 6 : ℝ)) / t * Real.exp (-10 * I t) *
            (2 * (144 : ℝ) ^ (1 / 3 : ℝ) * t * Real.exp (2 * I t) / (1 - t ^ 2 * v t)) := by
            field_simp [ht.1.ne', hg_ne]
  have hinv := majorana_transform_inv_identities t (v t) (I t) ht.1
  exact ⟨hX_pos, hU_pos, hXd, hUd, hSd, hinv.1, hinv.2⟩

private lemma exists_inv_on_strictMono_Icc {b : ℝ} (hb : 0 < b) {X : ℝ → ℝ}
    (hX0 : X 0 = 0) (hX_mono : StrictMonoOn X (Icc 0 b)) (hX_cont : ContinuousOn X (Icc 0 b)) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ ContinuousOn τ (Icc 0 (X b)) ∧
      (∀ x ∈ Icc 0 (X b), τ x ∈ Icc 0 b ∧ X (τ x) = x) ∧
      (∀ t ∈ Icc 0 b, τ (X t) = t) := by
  have him : Icc 0 (X b) ⊆ X '' Icc 0 b := by
    have hsub := intermediate_value_Icc hb.le hX_cont
    rwa [hX0] at hsub
  classical
  let τ : ℝ → ℝ := fun x ↦ if hx : x ∈ Icc 0 (X b) then (him hx).choose else 0
  have hτ_mem : ∀ x ∈ Icc 0 (X b), τ x ∈ Icc 0 b ∧ X (τ x) = x := fun x hx ↦ by
    have hspec := (him hx).choose_spec
    simpa only [τ, hx, ↓reduceDIte] using hspec
  have hτ_left : ∀ t ∈ Icc 0 b, τ (X t) = t := fun t ht ↦ by
    have hXt_mem : X t ∈ Icc 0 (X b) :=
      ⟨hX0 ▸ hX_mono.monotoneOn ⟨le_rfl, hb.le⟩ ht ht.1,
       hX_mono.monotoneOn ht ⟨hb.le, le_rfl⟩ ht.2⟩
    have hsp := hτ_mem (X t) hXt_mem
    exact hX_mono.injOn hsp.1 ht hsp.2
  have hτ0 : τ 0 = 0 := by
    have h0 := hτ_left 0 ⟨le_rfl, hb.le⟩
    rwa [hX0] at h0
  have hτ_mono : StrictMonoOn τ (Icc 0 (X b)) := by
    intro x₁ hx₁ x₂ hx₂ hxlt
    rcases lt_trichotomy (τ x₁) (τ x₂) with hlt | heq | hgt
    · exact hlt
    · have h1 := (hτ_mem x₁ hx₁).2
      have h2 := (hτ_mem x₂ hx₂).2
      rw [heq] at h1; linarith [h1, h2]
    · have hle := hX_mono.monotoneOn (hτ_mem x₂ hx₂).1 (hτ_mem x₁ hx₁).1 hgt.le
      rw [(hτ_mem x₁ hx₁).2, (hτ_mem x₂ hx₂).2] at hle; linarith
  have hτ_cont : ContinuousOn τ (Icc 0 (X b)) := by
    intro x hx
    have hx_img : τ x ∈ Icc 0 b := (hτ_mem x hx).1
    have hX0b : 0 < X b := hX0 ▸ hX_mono ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb
    have hmk : ∀ t' ∈ Icc 0 b, X t' ∈ Icc 0 (X b) := fun t' ht' ↦
      ⟨hX0 ▸ hX_mono.monotoneOn ⟨le_rfl, hb.le⟩ ht' ht'.1,
       hX_mono.monotoneOn ht' ⟨hb.le, le_rfl⟩ ht'.2⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · refine (hτ_mono.continuousWithinAt_right_of_exists_between (Icc_mem_nhdsGE hX0b)
        fun t ht ↦ ?_).mono Icc_subset_Ici_self
      have ht0 : 0 < t := by rwa [hτ0] at ht
      let t' := min t b
      have ht'_Icc : t' ∈ Icc 0 b := ⟨(lt_min ht0 hb).le, min_le_right _ _⟩
      exact ⟨X t', hmk t' ht'_Icc, by rw [hτ0, hτ_left t' ht'_Icc]; exact lt_min ht0 hb,
        by rw [hτ_left t' ht'_Icc]; exact min_le_left _ _⟩
    · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · refine (hτ_mono.continuousWithinAt_left_of_exists_between (Icc_mem_nhdsLE hX0b)
          fun t ht ↦ ?_).mono Icc_subset_Iic_self
        have htb : t < b := by rwa [hτ_left b ⟨hb.le, le_rfl⟩] at ht
        let t' := max t 0
        have ht'_Icc : t' ∈ Icc 0 b := ⟨le_max_right _ _, (max_lt htb hb).le⟩
        exact ⟨X t', hmk t' ht'_Icc, by rw [hτ_left t' ht'_Icc]; exact le_max_left _ _,
          by rw [hτ_left b ⟨hb.le, le_rfl⟩, hτ_left t' ht'_Icc]; exact max_lt htb hb⟩
      · refine (hτ_mono.continuousAt_of_exists_between (Icc_mem_nhds hx_pos hx_lt)
          (fun t ht ↦ ?_) (fun t ht ↦ ?_)).continuousWithinAt
        · have h0_lt : 0 < τ x := hτ0 ▸ hτ_mono ⟨le_rfl, hX0b.le⟩ hx hx_pos
          let t' := max t 0
          have ht' : t' < τ x := max_lt ht h0_lt
          have ht'_Icc : t' ∈ Icc 0 b := ⟨le_max_right _ _, ht'.le.trans hx_img.2⟩
          exact ⟨X t', hmk t' ht'_Icc, by rw [hτ_left t' ht'_Icc]; exact le_max_left _ _,
            by rw [hτ_left t' ht'_Icc]; exact ht'⟩
        · have hlt_b : τ x < b := by
            have h := hτ_mono hx ⟨hX0b.le, le_rfl⟩ hx_lt
            rwa [hτ_left b ⟨hb.le, le_rfl⟩] at h
          let t' := min t b
          have ht' : τ x < t' := lt_min ht hlt_b
          have ht'_Icc : t' ∈ Icc 0 b := ⟨hx_img.1.trans ht'.le, min_le_right _ _⟩
          exact ⟨X t', hmk t' ht'_Icc, by rw [hτ_left t' ht'_Icc]; exact ht',
            by rw [hτ_left t' ht'_Icc]; exact min_le_left _ _⟩
  exact ⟨τ, hτ0, hτ_cont, hτ_mem, hτ_left⟩

/-- **Graph back-transformation theorem**: every $C^1$ solution $v$ of the reduced Majorana ODE
$(1 - t^2 v) v'(t) = 8(t v^2 - 1)$ on $[0, T)$ satisfying $t^2 v(t) < 1$ induces a genuine
solution $u(x) = U(\tau(x))$ of the Thomas–Fermi ODE $u''(x) = \sqrt{u(x)^3 / x}$ on $(0, x_{\max})$
with $u(0) = 1$ and $\lim_{x \to 0^+} u'(x) = -(3/16)^{1/3} v(0)$, where $\tau = X^{-1}$. -/
theorem exists_thomasFermi_sol_of_majorana_graph {T : ℝ} (hT : 0 < T) {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Ico 0 T))
    (hv_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ v t)
    (hv_dom : ∀ t ∈ Ico 0 T, t ^ 2 * v t < 1)
    (hv_ode : ∀ t ∈ Ioo 0 T, majoranaG (t, v t) * deriv v t = majoranaF (t, v t)) :
    ∃ xMax : ℝ, 0 < xMax ∧ ∃ u : ℝ → ℝ,
      u 0 = 1 ∧ ContinuousWithinAt u (Ici 0) 0 ∧
      Tendsto (deriv u) (𝓝[>] 0) (𝓝 (thomasFermiInitialSlope (v 0))) ∧
      ∀ x ∈ Ioo 0 xMax,
        0 < u x ∧ DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
          deriv (deriv u) x = Real.sqrt (u x ^ 3 / x) ∧
          (majoranaT x (u x), majoranaV (u x) (deriv u x)) ∈
            {p : ℝ × ℝ | ∃ t ∈ Ioo 0 T, p = (t, v t)} := by
  let I : ℝ → ℝ := fun t ↦ espositoIntegral v t
  let X : ℝ → ℝ := fun t ↦ tfParamX t (I t)
  let U : ℝ → ℝ := fun t ↦ tfParamU (I t)
  let S : ℝ → ℝ := fun t ↦ tfParamSlope (v t) (I t)
  obtain ⟨hX0, hU0, hS0, hX_mono, hX_cont, hU_cont, hderivs⟩ :=
    esposito_backTransform_deriv_identities hT hv_cont hv_diff hv_dom hv_ode
  let b : ℝ := T / 2
  have hb : 0 < b := half_pos hT
  have hbT : b < T := half_lt_self hT
  have hX_Icc : ContinuousOn X (Icc 0 b) := hX_cont.mono (Icc_subset_Ico_right hbT)
  have hX_mono_Icc : StrictMonoOn X (Icc 0 b) := hX_mono.mono (Icc_subset_Ico_right hbT)
  let xMax : ℝ := X b
  have hxMax : 0 < xMax := by rw [← hX0]; exact hX_mono ⟨le_rfl, hT⟩ ⟨hb.le, hbT⟩ hb
  obtain ⟨τ, hτ0, hτ_cont, hτ_mem, _⟩ :=
    exists_inv_on_strictMono_Icc hb hX0 hX_mono_Icc hX_Icc
  let u : ℝ → ℝ := fun x ↦ U (τ x)
  have hτ_Ioo : ∀ x ∈ Ioo 0 xMax, τ x ∈ Ioo 0 b := fun x hx ↦ by
    have hm := (hτ_mem x (Ioo_subset_Icc_self hx)).1
    have hXτ := (hτ_mem x (Ioo_subset_Icc_self hx)).2
    have hne0 : τ x ≠ 0 := fun h0 ↦ by
      have hX0' : X (τ x) = 0 := by rw [h0]; exact hX0
      linarith [hx.1, hXτ, hX0']
    have hneb : τ x ≠ b := fun hbm ↦ by
      have hXb' : X (τ x) = xMax := by rw [hbm]
      linarith [hx.2, hXτ, hXb']
    exact ⟨lt_of_le_of_ne hm.1 hne0.symm, lt_of_le_of_ne hm.2 hneb⟩
  have hX'_pos : ∀ x ∈ Ioo 0 xMax, 0 < deriv X (τ x) := fun x hx ↦ by
    have ht := hτ_Ioo x hx
    have ht_T : τ x ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hbT⟩
    rw [(hderivs (τ x) ht_T).2.2.1.deriv]
    have hg : 0 < 1 - (τ x) ^ 2 * v (τ x) := sub_pos.mpr (hv_dom (τ x) (Ioo_subset_Ico_self ht_T))
    have h144 : (0 : ℝ) < (144 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) h144) ht.1) (Real.exp_pos _)) hg
  have hτ_diff : ∀ x ∈ Ioo 0 xMax, HasDerivAt τ (deriv X (τ x))⁻¹ x := fun x hx ↦ by
    have ht := hτ_Ioo x hx
    have hXd := (hderivs (τ x) ⟨ht.1, ht.2.trans hbT⟩).2.2.1
    have hXd' : HasDerivAt X (deriv X (τ x)) (τ x) := by rw [hXd.deriv]; exact hXd
    have hc_at : ContinuousAt τ x :=
      (hτ_cont x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hinv_ev : ∀ᶠ y in 𝓝 x, X (τ y) = y :=
      Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        (hτ_mem y (Ioo_subset_Icc_self hy)).2
    exact hXd'.of_local_left_inverse hc_at (hX'_pos x hx).ne' hinv_ev
  have hdu_eq : ∀ x ∈ Ioo 0 xMax, HasDerivAt u (S (τ x)) x := fun x hx ↦ by
    have ht := hτ_Ioo x hx
    have hUd := (hderivs (τ x) ⟨ht.1, ht.2.trans hbT⟩).2.2.2.1
    refine (hUd.comp x (hτ_diff x hx)).congr_deriv ?_
    rw [mul_assoc, mul_inv_cancel₀ (hX'_pos x hx).ne', mul_one]
  have hd2u : ∀ x ∈ Ioo 0 xMax,
      HasDerivAt (deriv u) (Real.sqrt (u x ^ 3 / x)) x := fun x hx ↦ by
    have ht := hτ_Ioo x hx
    have hSd := (hderivs (τ x) ⟨ht.1, ht.2.trans hbT⟩).2.2.2.2.1
    have hcomp := hSd.comp x (hτ_diff x hx)
    have heq : deriv u =ᶠ[𝓝 x] S ∘ τ :=
      Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ (hdu_eq y hy).deriv
    refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [mul_assoc, mul_inv_cancel₀ (hX'_pos x hx).ne', mul_one]
    have hXτ := (hτ_mem x (Ioo_subset_Icc_self hx)).2
    change Real.sqrt (U (τ x) ^ 3 / X (τ x)) = Real.sqrt (u x ^ 3 / x)
    rw [hXτ]
  refine ⟨xMax, hxMax, u, ?_, ?_, ?_, ?_⟩
  · change U (τ 0) = 1; rw [hτ0]; exact hU0
  · have hnh : Icc 0 xMax ∈ 𝓝[Ici 0] (0 : ℝ) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio xMax, Iio_mem_nhds hxMax, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
    have hu_Icc : ContinuousOn u (Icc 0 xMax) :=
      (hU_cont.mono (Icc_subset_Ico_right hbT)).comp hτ_cont fun x hx ↦ (hτ_mem x hx).1
    exact (hu_Icc 0 ⟨le_rfl, hxMax.le⟩).mono_of_mem_nhdsWithin hnh
  · have hI_cont : ContinuousWithinAt I (Ico 0 T) 0 := by
      have hg_pos : ∀ t ∈ Ico 0 T, 0 < 1 - t ^ 2 * v t := fun t ht ↦ sub_pos.mpr (hv_dom t ht)
      have hf_cont : ContinuousOn (fun τ ↦ τ * v τ / (1 - τ ^ 2 * v τ)) (Ico 0 T) := by
        refine (continuousOn_id.mul hv_cont).div ?_ fun t ht ↦ (hg_pos t ht).ne'
        exact continuousOn_const.sub ((continuousOn_id.pow 2).mul hv_cont)
      have hint : MeasureTheory.IntegrableOn (fun τ ↦ τ * v τ / (1 - τ ^ 2 * v τ))
          (uIcc 0 b) := by
        rw [uIcc_of_le hb.le]
        exact (hf_cont.mono (Icc_subset_Ico_right hbT)).integrableOn_Icc
      have hc := intervalIntegral.continuousOn_primitive_interval hint
      have hnh : Icc 0 b ∈ 𝓝[Ico 0 T] (0 : ℝ) := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Iio b, Iio_mem_nhds hb, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩
      exact ((hc 0 (by rw [uIcc_of_le hb.le]; exact ⟨le_rfl, hb.le⟩)).mono
        (by rw [uIcc_of_le hb.le])).mono_of_mem_nhdsWithin hnh
    have hS_cont : ContinuousWithinAt S (Ico 0 T) 0 := by
      have hv0 : ContinuousWithinAt v (Ico 0 T) 0 := hv_cont 0 ⟨le_rfl, hT⟩
      have hexp : ContinuousWithinAt (fun t : ℝ ↦ Real.exp (-8 * I t)) (Ico 0 T) 0 :=
        ContinuousWithinAt.rexp (continuousWithinAt_const.mul hI_cont)
      exact (continuousWithinAt_const.mul hv0).mul hexp
    have hτ_tend : Tendsto τ (𝓝[>] 0) (𝓝[Ico 0 T] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto τ (𝓝[Icc 0 xMax] 0) (𝓝 0) := by
          have hc0 := hτ_cont 0 ⟨le_rfl, hxMax.le⟩
          rwa [ContinuousWithinAt, hτ0] at hc0
        have hsub : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[Icc 0 xMax] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
            Filter.Eventually.mono (Ioo_mem_nhdsGT hxMax) fun y hy ↦ ⟨hy.1.le, hy.2.le⟩⟩
        exact h0.comp hsub
      · filter_upwards [Ioo_mem_nhdsGT hxMax] with x hx
        exact ⟨(hτ_Ioo x hx).1.le, (hτ_Ioo x hx).2.trans hbT⟩
    have hS_lim : Tendsto (fun x ↦ S (τ x)) (𝓝[>] 0) (𝓝 (S 0)) :=
      hS_cont.tendsto.comp hτ_tend
    change Tendsto (deriv u) (𝓝[>] 0) (𝓝 (thomasFermiInitialSlope (v 0)))
    rw [← hS0]
    exact hS_lim.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT hxMax) fun x hx ↦
      (hdu_eq x hx).deriv.symm)
  · intro x hx
    have ht := hτ_Ioo x hx
    have ht_T : τ x ∈ Ioo 0 T := ⟨ht.1, ht.2.trans hbT⟩
    have hd := hderivs (τ x) ht_T
    have hXτ := (hτ_mem x (Ioo_subset_Icc_self hx)).2
    have hdu_at : deriv u x = S (τ x) := (hdu_eq x hx).deriv
    have hT_eq : majoranaT x (u x) = τ x := by
      have h1 := hd.2.2.2.2.2.1
      change majoranaT (X (τ x)) (U (τ x)) = τ x at h1
      rwa [hXτ] at h1
    have hV_eq : majoranaV (u x) (deriv u x) = v (τ x) := by
      rw [hdu_at]; exact hd.2.2.2.2.2.2
    exact ⟨hd.2.1, (hdu_eq x hx).differentiableAt, (hd2u x hx).differentiableAt,
      (hd2u x hx).deriv, ⟨τ x, ht_T, Prod.ext hT_eq hV_eq⟩⟩

/-- Augmented free boundary value problem predicate for the extended Thomas–Fermi system
`\eqref{eq:tfexsys}` on a compact interval $[0, t^*]$:
$v'(t) = \frac{8(t v^2 - 1)}{1 - t^2 v}$ and $I'(t) = \frac{t v}{1 - t^2 v}$ with initial
condition $I(0) = 0$ and terminal boundary conditions $x(t^*, I(t^*)) = a$, $u(I(t^*)) = b$. -/
def IsTFExtendedFreeBVP (tStar a b : ℝ) (v I : ℝ → ℝ) : Prop :=
  0 < tStar ∧ I 0 = 0 ∧
    (∀ t ∈ Icc 0 tStar, t ^ 2 * v t < 1) ∧
    (∀ t ∈ Ioo 0 tStar, DifferentiableAt ℝ v t ∧ DifferentiableAt ℝ I t ∧
      deriv v t = 8 * (t * v t ^ 2 - 1) / (1 - t ^ 2 * v t) ∧
      deriv I t = t * v t / (1 - t ^ 2 * v t)) ∧
    ContinuousOn v (Icc 0 tStar) ∧ ContinuousOn I (Icc 0 tStar) ∧
    tfParamX tStar (I tStar) = a ∧ tfParamU (I tStar) = b

/-- Definitional unfolding of `IsTFExtendedFreeBVP`. -/
theorem isTFExtendedFreeBVP_def (tStar a b : ℝ) (v I : ℝ → ℝ) :
    IsTFExtendedFreeBVP tStar a b v I =
      (0 < tStar ∧ I 0 = 0 ∧
        (∀ t ∈ Icc 0 tStar, t ^ 2 * v t < 1) ∧
        (∀ t ∈ Ioo 0 tStar, DifferentiableAt ℝ v t ∧ DifferentiableAt ℝ I t ∧
          deriv v t = 8 * (t * v t ^ 2 - 1) / (1 - t ^ 2 * v t) ∧
          deriv I t = t * v t / (1 - t ^ 2 * v t)) ∧
        ContinuousOn v (Icc 0 tStar) ∧ ContinuousOn I (Icc 0 tStar) ∧
        tfParamX tStar (I tStar) = a ∧ tfParamU (I tStar) = b) := rfl

/-- Along any solution of `IsTFExtendedFreeBVP`, $I(t)$ equals `espositoIntegral v t` for every
$t \in [0, t^*]$. -/
theorem isTFExtendedFreeBVP_integral_eq {tStar a b : ℝ} {v I : ℝ → ℝ}
    (h : IsTFExtendedFreeBVP tStar a b v I) {t : ℝ} (ht : t ∈ Icc 0 tStar) :
    I t = espositoIntegral v t := by
  rcases h with ⟨_, hI0, hdom, hode, hv_cont, hI_cont, _⟩
  let g : ℝ → ℝ := fun τ ↦ τ * v τ / (1 - τ ^ 2 * v τ)
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    refine ((continuousOn_id.mul hv_cont).div ?_ fun τ hτ ↦
      (sub_pos.mpr (hdom τ hτ)).ne').mono (Icc_subset_Icc_right ht.2)
    exact continuousOn_const.sub ((continuousOn_id.pow 2).mul hv_cont)
  have hint : IntervalIntegrable g MeasureTheory.volume 0 t :=
    hg_cont.intervalIntegrable_of_Icc ht.1
  have hI_Icc : ContinuousOn I (Icc 0 t) := hI_cont.mono (Icc_subset_Icc_right ht.2)
  have hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt I (g τ) τ := fun τ hτ ↦ by
    have hτ_mem : τ ∈ Ioo 0 tStar := ⟨hτ.1, hτ.2.trans_le ht.2⟩
    have h := hode τ hτ_mem
    change HasDerivAt I (τ * v τ / (1 - τ ^ 2 * v τ)) τ
    rw [← h.2.2.2]
    exact h.2.1.hasDerivAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hI_Icc hderiv hint
  rw [espositoIntegral_def]
  change I t = ∫ τ in (0 : ℝ)..t, g τ
  linarith [hftc, hI0]

/-- Change-of-variables identity `\eqref{eq:Is}`: for any $C^1$ curve $(T(s), V(s))$ on $[0, s_1]$
with $T(0) = 0$, $T'(s) = 1 - T(s)^2 V(s)$, and continuous $v$ satisfying $v(T(\sigma)) = V(\sigma)$
and $\tau^2 v(\tau) \neq 1$ on the image of $[0, s_1]$, the Esposito auxiliary integral satisfies
$\mathcal{I}(T(s_1)) = \int_0^{s_1} T(\sigma) V(\sigma)\,d\sigma =
-\int_{s_1}^0 T(\sigma) V(\sigma)\,d\sigma$. -/
theorem espositoIntegral_comp_eq_neg_integral {s₁ : ℝ} (hs₁ : 0 ≤ s₁) {T V v : ℝ → ℝ}
    (hT0 : T 0 = 0)
    (hT_diff : ∀ σ ∈ Icc 0 s₁, HasDerivAt T (1 - T σ ^ 2 * V σ) σ)
    (hV_cont : ContinuousOn V (Icc 0 s₁))
    (hv_comp : ∀ σ ∈ Icc 0 s₁, v (T σ) = V σ)
    (hv_cont : ContinuousOn v (T '' Icc 0 s₁))
    (hdom : ∀ τ ∈ T '' Icc 0 s₁, τ ^ 2 * v τ ≠ 1) :
    espositoIntegral v (T s₁) = -∫ σ in s₁..(0 : ℝ), T σ * V σ := by
  let g : ℝ → ℝ := fun τ ↦ τ * v τ / (1 - τ ^ 2 * v τ)
  have hg_cont : ContinuousOn g (T '' Icc 0 s₁) := by
    refine (continuousOn_id.mul hv_cont).div ?_ fun τ hτ ↦ sub_ne_zero.mpr (hdom τ hτ).symm
    exact continuousOn_const.sub ((continuousOn_id.pow 2).mul hv_cont)
  have hT'_cont : ContinuousOn (fun σ ↦ 1 - T σ ^ 2 * V σ) (Icc 0 s₁) := by
    have hT_cont : ContinuousOn T (Icc 0 s₁) := fun σ hσ ↦
      (hT_diff σ hσ).continuousAt.continuousWithinAt
    exact continuousOn_const.sub ((hT_cont.pow 2).mul hV_cont)
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := s₁)
    (f := T) (f' := fun σ ↦ 1 - T σ ^ 2 * V σ) (g := g)
    (fun σ hσ ↦ hT_diff σ (by rwa [uIcc_of_le hs₁] at hσ))
    (by rwa [uIcc_of_le hs₁])
    (by rwa [uIcc_of_le hs₁])
  rw [hT0] at hsub
  rw [espositoIntegral_def, intervalIntegral.integral_symm 0 s₁, neg_neg]
  change ∫ τ in (0 : ℝ)..T s₁, g τ = _
  rw [← hsub]
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [uIcc_of_le hs₁] at hσ
  have hg0 : 1 - T σ ^ 2 * V σ ≠ 0 := by
    have hmem : T σ ∈ T '' Icc 0 s₁ := ⟨σ, hσ, rfl⟩
    have hne := hdom (T σ) hmem
    rw [hv_comp σ hσ] at hne
    exact sub_ne_zero.mpr hne.symm
  simp only [Function.comp_apply, g, hv_comp σ hσ]
  field_simp [hg0]

/-! ### 4. Phase-Portrait Augmented System and General Local Existence -/

/-- Autonomous phase-portrait vector field $F_{\mathrm{pp}}(t, v, I) =
(1 - t^2 v,\ 8(t v^2 - 1),\ t v)$ of system `\eqref{eq:tfppsys}` on $\mathbb{R}^3$. -/
def tfPhasePortraitField (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - p.1 ^ 2 * p.2.1, 8 * (p.1 * p.2.1 ^ 2 - 1), p.1 * p.2.1)

/-- Definitional unfolding of `tfPhasePortraitField`. -/
theorem tfPhasePortraitField_def (p : ℝ × ℝ × ℝ) :
    tfPhasePortraitField p = (1 - p.1 ^ 2 * p.2.1, 8 * (p.1 * p.2.1 ^ 2 - 1), p.1 * p.2.1) := rfl

/-- Evaluation of `tfPhasePortraitField` on `(t, v, I)`. -/
@[simp, grind =]
theorem tfPhasePortraitField_mk (t v I : ℝ) :
    tfPhasePortraitField (t, v, I) = (1 - t ^ 2 * v, 8 * (t * v ^ 2 - 1), t * v) := rfl

/-- The autonomous phase-portrait vector field `tfPhasePortraitField` is $C^\infty$ globally on
$\mathbb{R}^3$. -/
theorem contDiff_tfPhasePortraitField : ContDiff ℝ ∞ tfPhasePortraitField := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦
    (1 - p.1 ^ 2 * p.2.1, 8 * (p.1 * p.2.1 ^ 2 - 1), p.1 * p.2.1))
  exact (contDiff_const.sub ((contDiff_fst.pow 2).mul contDiff_snd.fst)).prodMk
    ((contDiff_const.mul ((contDiff_fst.mul (contDiff_snd.fst.pow 2)).sub contDiff_const)).prodMk
      (contDiff_fst.mul contDiff_snd.fst))

/-- Along any integral curve $s \mapsto (T(s), V(s), J(s))$ of `tfPhasePortraitField`, the
parametrized Thomas–Fermi coordinates $X(s) = \mathrm{tfParamX}\,T(s)\,J(s)$,
$U(s) = \mathrm{tfParamU}\,J(s)$, $S(s) = \mathrm{tfParamSlope}\,V(s)\,J(s)$ satisfy
$X'(s) = 2 \cdot 144^{1/3} T(s) e^{2 J(s)}$, $U'(s) = S(s) X'(s)$, and
$S'(s) = \sqrt{U(s)^3 / X(s)} X'(s)$ whenever $T(s) > 0$. -/
theorem tfPhasePortrait_param_derivs {T V J : ℝ → ℝ} {s : ℝ}
    (hflow : HasDerivAt (fun σ ↦ (T σ, V σ, J σ)) (tfPhasePortraitField (T s, V s, J s)) s)
    (hT_pos : 0 < T s) :
    let X : ℝ → ℝ := fun σ ↦ tfParamX (T σ) (J σ)
    let U : ℝ → ℝ := fun σ ↦ tfParamU (J σ)
    let S : ℝ → ℝ := fun σ ↦ tfParamSlope (V σ) (J σ)
    HasDerivAt X (2 * (144 : ℝ) ^ (1 / 3 : ℝ) * T s * Real.exp (2 * J s)) s ∧
      HasDerivAt U (S s * deriv X s) s ∧
      HasDerivAt S (Real.sqrt (U s ^ 3 / X s) * deriv X s) s := by
  intro X U S
  have hT : HasDerivAt T (1 - T s ^ 2 * V s) s := by
    have hcomp : HasDerivAt (fun σ ↦ (T σ, V σ, J σ).1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) (tfPhasePortraitField (T s, V s, J s))) s :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hflow
    simpa [tfPhasePortraitField] using hcomp
  have hV : HasDerivAt V (8 * (T s * V s ^ 2 - 1)) s := by
    let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hcomp : HasDerivAt (fun σ ↦ (T σ, V σ, J σ).2.1)
        (L (tfPhasePortraitField (T s, V s, J s))) s :=
      L.hasFDerivAt.comp_hasDerivAt s hflow
    simpa [L, tfPhasePortraitField] using hcomp
  have hJ : HasDerivAt J (T s * V s) s := by
    let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hcomp : HasDerivAt (fun σ ↦ (T σ, V σ, J σ).2.2)
        (L (tfPhasePortraitField (T s, V s, J s))) s :=
      L.hasFDerivAt.comp_hasDerivAt s hflow
    simpa [L, tfPhasePortraitField] using hcomp
  have hXd : HasDerivAt X (2 * (144 : ℝ) ^ (1 / 3 : ℝ) * T s * Real.exp (2 * J s)) s := by
    have hsq : HasDerivAt (fun σ ↦ T σ ^ 2) (2 * T s * (1 - T s ^ 2 * V s)) s := by
      have hp := hT.pow 2
      exact hp.congr_deriv (by ring)
    have hexp : HasDerivAt (fun σ ↦ Real.exp (2 * J σ))
        (Real.exp (2 * J s) * (2 * (T s * V s))) s :=
      (hJ.const_mul 2).exp
    have hmul := (hsq.const_mul ((144 : ℝ) ^ (1 / 3 : ℝ))).mul hexp
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ ↦ by
      simp [X, tfParamX_def])).congr_deriv ?_
    ring
  have hUd : HasDerivAt U (S s * deriv X s) s := by
    have hexp : HasDerivAt (fun σ ↦ Real.exp (-6 * J σ))
        (Real.exp (-6 * J s) * (-6 * (T s * V s))) s :=
      (hJ.const_mul (-6 : ℝ)).exp
    refine (hexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ ↦ rfl)).congr_deriv ?_
    rw [hXd.deriv]
    dsimp [S, tfParamSlope]
    have hconst : (144 : ℝ) ^ (-(1 / 3 : ℝ)) * (144 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
      rw [mul_comm, const144_pos_third_mul_neg_third]
    have hexp_eq : Real.exp (-8 * J s) * Real.exp (2 * J s) = Real.exp (-6 * J s) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq1 : -3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * V s * Real.exp (-8 * J s) *
        (2 * (144 : ℝ) ^ (1 / 3 : ℝ) * T s * Real.exp (2 * J s)) =
        -6 * ((144 : ℝ) ^ (-(1 / 3 : ℝ)) * (144 : ℝ) ^ (1 / 3 : ℝ)) * T s * V s *
          (Real.exp (-8 * J s) * Real.exp (2 * J s)) := by ring
    rw [heq1, hconst, hexp_eq]; ring
  have hSd : HasDerivAt S (Real.sqrt (U s ^ 3 / X s) * deriv X s) s := by
    have hmul := (hV.const_mul (-3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)))).mul
      ((hJ.const_mul (-8 : ℝ)).exp)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ ↦ by
      simp [S, tfParamSlope_def])).congr_deriv ?_
    rw [hXd.deriv, tfParam_sqrt_ux_eq (T s) (J s) hT_pos]
    have h144_sim : (144 : ℝ) ^ (1 / 6 : ℝ) = 12 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [show (1 / 6 : ℝ) = (1 / 2 : ℝ) + (-(1 / 3 : ℝ)) by norm_num,
        Real.rpow_add (by norm_num), const144_rpow_half]
    have hexp_comb : Real.exp (-10 * J s) * Real.exp (2 * J s) = Real.exp (-8 * J s) := by
      rw [← Real.exp_add]; congr 1; ring
    have h144_p :
        (144 : ℝ) ^ (-(1 / 6 : ℝ)) * (144 : ℝ) ^ (1 / 3 : ℝ) = (144 : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; norm_num
    calc -3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * (8 * (T s * V s ^ 2 - 1)) * Real.exp (-8 * J s) +
          -3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * V s * (Real.exp (-8 * J s) * (-8 * (T s * V s)))
        = 24 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.exp (-8 * J s) := by ring
      _ = 2 * ((144 : ℝ) ^ (-(1 / 6 : ℝ)) * (144 : ℝ) ^ (1 / 3 : ℝ)) *
            (Real.exp (-10 * J s) * Real.exp (2 * J s)) := by
            rw [h144_p, h144_sim, hexp_comb]; ring
      _ = (144 : ℝ) ^ (-(1 / 6 : ℝ)) / T s * Real.exp (-10 * J s) *
            (2 * (144 : ℝ) ^ (1 / 3 : ℝ) * T s * Real.exp (2 * J s)) := by
            field_simp [hT_pos.ne']
  exact ⟨hXd, hUd, hSd⟩

/-- **General local existence for the Thomas–Fermi initial value problem**: for *every* real
initial slope $u_1 \in \mathbb{R}$, there exist $x_{\max} > 0$ and a solution $u : \mathbb{R}
\to \mathbb{R}$ of the Thomas–Fermi ODE $u''(x) = \sqrt{u(x)^3 / x}$ on $(0, x_{\max})$
satisfying $u(0) = 1$, right continuity at $0$, and $\lim_{x \to 0^+} u'(x) = u_1$. -/
theorem exists_local_thomasFermi_ivp (u₁ : ℝ) :
    ∃ xMax : ℝ, 0 < xMax ∧ ∃ u : ℝ → ℝ,
      u 0 = 1 ∧ ContinuousWithinAt u (Ici 0) 0 ∧
      Tendsto (deriv u) (𝓝[>] 0) (𝓝 u₁) ∧
      ∀ x ∈ Ioo 0 xMax,
        0 < u x ∧ DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
          deriv (deriv u) x = Real.sqrt (u x ^ 3 / x) := by
  let v₀ : ℝ := majoranaV 1 u₁
  let p₀ : ℝ × ℝ × ℝ := (0, v₀, 0)
  obtain ⟨Φ, hΦ_cd, hΦ_zero, _, hΦ_sol⟩ :=
    ODE.exists_contDiffAt_localFlow (n := 1) tfPhasePortraitField (a := p₀) (s := Set.univ)
      (contDiff_tfPhasePortraitField.of_le (by simp)).contDiffOn Filter.univ_mem
  have hΦ_cont : ContinuousAt (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ Φ q.1 q.2) (p₀, 0) :=
    hΦ_cd.continuousAt
  have hT_init : Φ p₀ 0 = p₀ := hΦ_zero p₀
  have hsol_0 : ∀ᶠ σ in 𝓝 (0 : ℝ),
      HasDerivAt (Φ p₀) (tfPhasePortraitField (Φ p₀ σ)) σ := by
    have ht : Tendsto (fun σ : ℝ ↦ (p₀, σ)) (𝓝 (0 : ℝ)) (𝓝 (p₀, (0 : ℝ))) :=
      Tendsto.prodMk_nhds tendsto_const_nhds tendsto_id
    exact ht.eventually hΦ_sol
  let T : ℝ → ℝ := fun σ ↦ (Φ p₀ σ).1
  let V : ℝ → ℝ := fun σ ↦ (Φ p₀ σ).2.1
  let J : ℝ → ℝ := fun σ ↦ (Φ p₀ σ).2.2
  have hT0 : T 0 = 0 := congrArg Prod.fst hT_init
  have hV0 : V 0 = v₀ := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) hT_init
  have hJ0 : J 0 = 0 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hT_init
  have hT'_0 : HasDerivAt T 1 0 := by
    have hcomp : HasDerivAt (fun σ ↦ (Φ p₀ σ).1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) (tfPhasePortraitField (Φ p₀ 0))) 0 :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        hsol_0.self_of_nhds
    have h0 : 1 - (Φ p₀ 0).1 ^ 2 * (Φ p₀ 0).2.1 = 1 := by rw [hT_init]; norm_num
    simpa [T, h0, tfPhasePortraitField] using hcomp
  have hT_pos_ev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 < T σ := by
    have hlt : ∀ᶠ σ in 𝓝[>] (0 : ℝ), (0 : ℝ) < (T σ - T 0) / σ := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hT'_0).mono_left
        (nhdsWithin_mono (0 : ℝ) (fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)))
      have hgt := hsl.eventually (Ioi_mem_nhds zero_lt_one)
      simpa [slope_def_field, vsub_eq_sub] using hgt
    filter_upwards [hlt, self_mem_nhdsWithin] with σ hσ hσ0
    have hmul : 0 < ((T σ - T 0) / σ) * σ := mul_pos hσ hσ0
    rw [div_mul_cancel₀ _ (ne_of_gt hσ0), hT0, sub_zero] at hmul
    exact hmul
  have hdom_ev : ∀ᶠ σ in 𝓝 (0 : ℝ), T σ ^ 2 * V σ < 1 := by
    have hΦ0 : ContinuousAt (Φ p₀) 0 :=
      ContinuousAt.comp (g := fun q : (ℝ × ℝ × ℝ) × ℝ ↦ Φ q.1 q.2) (f := fun σ : ℝ ↦ (p₀, σ))
        hΦ_cont (continuousAt_const.prodMk continuousAt_id)
    have hcont_fn : ContinuousAt (fun σ ↦ T σ ^ 2 * V σ) 0 :=
      ((continuous_fst.continuousAt.comp hΦ0).pow 2).mul
        (continuous_snd.fst.continuousAt.comp hΦ0)
    have hlt0 : T 0 ^ 2 * V 0 < 1 := by rw [hT0]; norm_num
    exact hcont_fn.eventually (gt_mem_nhds hlt0)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhds_iff.mp (hsol_0.and hdom_ev)
  obtain ⟨b₀, hb₀, hb₀_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hT_pos_ev
  let b : ℝ := min (b₀ / 2) (δ / 2)
  have hb_pos : 0 < b := lt_min (half_pos hb₀) (half_pos hδ)
  have hb_lt_δ : b < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hb_lt_b₀ : b < b₀ := (min_le_left _ _).trans_lt (half_lt_self hb₀)
  have hIcc_δ : ∀ σ ∈ Icc 0 b,
      HasDerivAt (Φ p₀) (tfPhasePortraitField (Φ p₀ σ)) σ ∧ T σ ^ 2 * V σ < 1 := fun σ hσ ↦
    hδ_prop (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
      exact hσ.2.trans_lt hb_lt_δ)
  have hT_pos_Ioc : ∀ σ ∈ Ioc 0 b, 0 < T σ := fun σ hσ ↦
    hb₀_sub ⟨hσ.1, hσ.2.trans_lt hb_lt_b₀⟩
  let X : ℝ → ℝ := fun σ ↦ tfParamX (T σ) (J σ)
  let U : ℝ → ℝ := fun σ ↦ tfParamU (J σ)
  let S : ℝ → ℝ := fun σ ↦ tfParamSlope (V σ) (J σ)
  have hX0 : X 0 = 0 := by simp [X, tfParamX, hT0]
  have hU0 : U 0 = 1 := by simp [U, tfParamU, hJ0]
  have hS0 : S 0 = u₁ := by simp [S, hV0, hJ0, v₀]
  have hΦ_Icc : ContinuousOn (Φ p₀) (Icc 0 b) := fun σ hσ ↦
    (hIcc_δ σ hσ).1.continuousAt.continuousWithinAt
  have hT_c : ContinuousOn T (Icc 0 b) := continuous_fst.continuousOn.comp hΦ_Icc (mapsTo_univ _ _)
  have hV_c : ContinuousOn V (Icc 0 b) :=
    continuous_snd.fst.continuousOn.comp hΦ_Icc (mapsTo_univ _ _)
  have hJ_c : ContinuousOn J (Icc 0 b) :=
    continuous_snd.snd.continuousOn.comp hΦ_Icc (mapsTo_univ _ _)
  have hX_cont : ContinuousOn X (Icc 0 b) :=
    (continuousOn_const.mul (hT_c.pow 2)).mul (ContinuousOn.rexp (continuousOn_const.mul hJ_c))
  have hU_cont : ContinuousOn U (Icc 0 b) := ContinuousOn.rexp (continuousOn_const.mul hJ_c)
  have hS_cont : ContinuousOn S (Icc 0 b) :=
    (continuousOn_const.mul hV_c).mul (ContinuousOn.rexp (continuousOn_const.mul hJ_c))
  have hparam : ∀ σ ∈ Ioo 0 b,
      HasDerivAt X (2 * (144 : ℝ) ^ (1 / 3 : ℝ) * T σ * Real.exp (2 * J σ)) σ ∧
        HasDerivAt U (S σ * deriv X σ) σ ∧
        HasDerivAt S (Real.sqrt (U σ ^ 3 / X σ) * deriv X σ) σ := fun σ hσ ↦
    tfPhasePortrait_param_derivs (hIcc_δ σ (Ioo_subset_Icc_self hσ)).1
      (hT_pos_Ioc σ ⟨hσ.1, hσ.2.le⟩)
  have hX_pos_deriv : ∀ σ ∈ Ioo 0 b, 0 < deriv X σ := fun σ hσ ↦ by
    rw [(hparam σ hσ).1.deriv]
    have h144 : (0 : ℝ) < (144 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    exact mul_pos (mul_pos (mul_pos (by norm_num) h144) (hT_pos_Ioc σ ⟨hσ.1, hσ.2.le⟩))
      (Real.exp_pos _)
  have hX_mono : StrictMonoOn X (Icc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 b) hX_cont fun σ hσ ↦ ?_
    rw [interior_Icc] at hσ; exact hX_pos_deriv σ hσ
  let xMax : ℝ := X b
  have hxMax : 0 < xMax := by
    rw [← hX0]; exact hX_mono ⟨le_rfl, hb_pos.le⟩ ⟨hb_pos.le, le_rfl⟩ hb_pos
  obtain ⟨τ, hτ0, hτ_cont, hτ_mem, _⟩ :=
    exists_inv_on_strictMono_Icc hb_pos hX0 hX_mono hX_cont
  let u : ℝ → ℝ := fun x ↦ U (τ x)
  have hτ_Ioo : ∀ x ∈ Ioo 0 xMax, τ x ∈ Ioo 0 b := fun x hx ↦ by
    have hm := (hτ_mem x (Ioo_subset_Icc_self hx)).1
    have hXτ := (hτ_mem x (Ioo_subset_Icc_self hx)).2
    have hne0 : τ x ≠ 0 := fun h0 ↦ by
      have hX0' : X (τ x) = 0 := by rw [h0]; exact hX0
      linarith [hx.1, hXτ, hX0']
    have hneb : τ x ≠ b := fun hbm ↦ by
      have hXb' : X (τ x) = xMax := by rw [hbm]
      linarith [hx.2, hXτ, hXb']
    exact ⟨lt_of_le_of_ne hm.1 hne0.symm, lt_of_le_of_ne hm.2 hneb⟩
  have hτ_diff : ∀ x ∈ Ioo 0 xMax, HasDerivAt τ (deriv X (τ x))⁻¹ x := fun x hx ↦ by
    have hσ := hτ_Ioo x hx
    have hXd := (hparam (τ x) hσ).1
    have hXd' : HasDerivAt X (deriv X (τ x)) (τ x) := by rw [hXd.deriv]; exact hXd
    have hc_at : ContinuousAt τ x :=
      (hτ_cont x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hinv_ev : ∀ᶠ y in 𝓝 x, X (τ y) = y :=
      Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        (hτ_mem y (Ioo_subset_Icc_self hy)).2
    exact hXd'.of_local_left_inverse hc_at (hX_pos_deriv (τ x) hσ).ne' hinv_ev
  have hdu_eq : ∀ x ∈ Ioo 0 xMax, HasDerivAt u (S (τ x)) x := fun x hx ↦ by
    have hσ := hτ_Ioo x hx
    refine ((hparam (τ x) hσ).2.1.comp x (hτ_diff x hx)).congr_deriv ?_
    rw [mul_assoc, mul_inv_cancel₀ (hX_pos_deriv (τ x) hσ).ne', mul_one]
  have hd2u : ∀ x ∈ Ioo 0 xMax,
      HasDerivAt (deriv u) (Real.sqrt (u x ^ 3 / x)) x := fun x hx ↦ by
    have hσ := hτ_Ioo x hx
    have hcomp := (hparam (τ x) hσ).2.2.comp x (hτ_diff x hx)
    have heq : deriv u =ᶠ[𝓝 x] S ∘ τ :=
      Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ (hdu_eq y hy).deriv
    refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [mul_assoc, mul_inv_cancel₀ (hX_pos_deriv (τ x) hσ).ne', mul_one]
    have hXτ := (hτ_mem x (Ioo_subset_Icc_self hx)).2
    change Real.sqrt (U (τ x) ^ 3 / X (τ x)) = Real.sqrt (u x ^ 3 / x)
    rw [hXτ]
  refine ⟨xMax, hxMax, u, ?_, ?_, ?_, ?_⟩
  · change U (τ 0) = 1; rw [hτ0]; exact hU0
  · have hnh : Icc 0 xMax ∈ 𝓝[Ici 0] (0 : ℝ) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio xMax, Iio_mem_nhds hxMax, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
    have hu_Icc : ContinuousOn u (Icc 0 xMax) :=
      hU_cont.comp hτ_cont fun x hx ↦ (hτ_mem x hx).1
    exact (hu_Icc 0 ⟨le_rfl, hxMax.le⟩).mono_of_mem_nhdsWithin hnh
  · have hS_0 : ContinuousWithinAt S (Icc 0 b) 0 := hS_cont 0 ⟨le_rfl, hb_pos.le⟩
    have hτ_tend : Tendsto τ (𝓝[>] 0) (𝓝[Icc 0 b] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto τ (𝓝[Icc 0 xMax] 0) (𝓝 0) := by
          have hc0 := hτ_cont 0 ⟨le_rfl, hxMax.le⟩
          rwa [ContinuousWithinAt, hτ0] at hc0
        have hsub : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[Icc 0 xMax] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
            Filter.Eventually.mono (Ioo_mem_nhdsGT hxMax) fun y hy ↦ ⟨hy.1.le, hy.2.le⟩⟩
        exact h0.comp hsub
      · filter_upwards [Ioo_mem_nhdsGT hxMax] with x hx
        exact Ioo_subset_Icc_self (hτ_Ioo x hx)
    have hS_lim : Tendsto (fun x ↦ S (τ x)) (𝓝[>] 0) (𝓝 (S 0)) :=
      hS_0.tendsto.comp hτ_tend
    change Tendsto (deriv u) (𝓝[>] 0) (𝓝 u₁)
    rw [← hS0]
    exact hS_lim.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT hxMax) fun x hx ↦
      (hdu_eq x hx).deriv.symm)
  · intro x hx
    exact ⟨Real.exp_pos _, (hdu_eq x hx).differentiableAt, (hd2u x hx).differentiableAt,
      (hd2u x hx).deriv⟩

end Papers.arxiv_2301_01041

