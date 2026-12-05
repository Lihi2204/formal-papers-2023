module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, "A stabilizing effect of
   advection on planar interfaces in singularly perturbed reaction-diffusion equations",
   arXiv:2310.13846, https://arxiv.org/abs/2310.13846v1, DOI: https://doi.org/10.1137/23m1610872.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BistableTravelingWave.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2310_13846.LinearStability
public import Papers.arxiv_2310_13846.Setup
public import Papers.arxiv_2310_13846.SteadyStateStability
public import Papers.arxiv_2310_13846.StrongAdvection
public import Papers.arxiv_2310_13846.WeakIntermediateRegimes

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Application to the Modified Klausmeier Dryland Ecosystem Model

Formalization of Section 5 of Paul Carter, *A stabilizing effect
of advection on planar interfaces in singularly perturbed reaction-diffusion equations*
(`arXiv:2310.13846`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

* Modified Klausmeier nonlinearities, smoothness, and partial derivatives:
  `mkF`, `mkG`, `contDiff_mkF`, `contDiff_mkG`, `partialU_mkF`, `partialV_mkF`,
  `partialU_mkG`, `partialV_mkG`.
* Nullcline factorization and hyperbolic branches $\mathcal{S}^-$, $\mathcal{S}^+$:
  `mkUBranchPlus`, `mkUBranchMinus`, `mkF_eq_zero_iff_lt`, `mkF_eq_zero_iff`,
  `mkUBranch_bounds`, `isNullclineBranch_mkZero`, `isNullclineBranch_mkUBranchPlus`,
  `partialU_mkF_mkUBranchMinus_pos`.
* Homogeneous steady-state classification, bistability threshold `μ₃ / μ₁ > 4 μ₂ + 1 / μ₂`,
  and strong-advection slow orbit on $\mathcal{M}_0^-$:
  `mkUEquilPlus`, `mkUEquilMinus`, `mkVEquil`, `mkDesert_isBistableSteadyState`,
  `mk_positive_equilibria_threshold_iff`, `mk_steadyStates_classification`,
  `mk_bistability_and_nullclines`, `mkStrongSlowOrbit`, `mk_isStrongAdvectionExistence`,
  `mkStrongSlowOrbit_solves`, `mkStrongSlowOrbit_intermediate_integral_pos`.
* Explicit cubic fast heteroclinic orbit via `ODE.huxleyWave`, integrability, signs of
  `F_* > 0` and `G_* < 0`, stability criteria across all three regimes, and numerical
  parameter verification:
  `mkFastWave`, `mkFastWaveSpeed`, `mkFastWave_isFastHeteroclinicOrbit`,
  `mkFastWave_integrable`, `mk_fastIntegralFStar_pos`, `mk_fastJumpGStar_neg`,
  `mk_weak_intermediate_strong_criteria`, `mk_strongSlow_criteria`, `mk_benchmark_parameters`,
  `errata_mk_fv_factor_counterexample`.

## Source correspondence

* `main.tex`:
  * §5 (`\label{eq:modifiedKlausmeier}`, lines 727–748): `mkF`, `mkG`,
    `contDiff_mkF`, `contDiff_mkG`.
  * §5 (`\label{eq:mk_steadystate_stable}`, lines 757–781): `mkUBranchPlus`, `mkUBranchMinus`,
    `mkF_eq_zero_iff`, `isNullclineBranch_mkZero`, `isNullclineBranch_mkUBranchPlus`,
    `mkUEquilPlus`, `mkUEquilMinus`, `mkVEquil`, `mkDesert_isBistableSteadyState`,
    `mk_bistability_and_nullclines`.
  * §5 (`\label{eq:modifiedKlausmeier_layer}`, lines 782–815): `mk_isStrongAdvectionExistence`,
    `mkStrongSlowOrbit_solves`, `mkStrongSlowOrbit_intermediate_integral_pos`, `mkFastWave`,
    `mkFastWaveSpeed`, `mkFastWave_isFastHeteroclinicOrbit`, `mk_fastIntegralFStar_pos`,
    `mk_fastJumpGStar_neg`, `mk_weak_intermediate_strong_criteria`, `mk_strongSlow_criteria`,
    `mk_benchmark_parameters`.

## Formalization Notes

* Line 811 displays `F_v(u_*(\xi), v_*) e^{c_* \xi} = u_*(\xi)^2 (1 - u_*(\xi) / \mu_2) > 0`,
  dropping the exponential factor `e^{c_* \xi}` on the right-hand side and writing `u_* / \mu_2`
  for `\mu_2 u_*`; the counterexample `errata_mk_fv_factor_counterexample` exhibits the sign
  difference on `\boldsymbol{\mu} = (0.1, 0.1, 2.0)` while `mk_fastIntegralFStar_pos` confirms
  `F_* > 0` for all `v_* > 4 \mu_1 \mu_2`.
-/

@[expose] public section

namespace Papers.arxiv_2310_13846

open Asymptotics Filter MeasureTheory Set Topology
open scoped ContDiff Matrix

/-! ### 1. Modified Klausmeier nonlinearities, partial derivatives, and nullcline branches -/

/-- Vegetation reaction nonlinearity `F(U, V; μ) = -μ₁ U + U² V (1 - μ₂ U)`. -/
def mkF (μ₁ μ₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -μ₁ * p.1 + p.1 ^ 2 * p.2 * (1 - μ₂ * p.1)

/-- Unapplied defining equation for `mkF`. -/
theorem mkF_def (μ₁ μ₂ : ℝ) :
    mkF μ₁ μ₂ = fun p : ℝ × ℝ ↦ -μ₁ * p.1 + p.1 ^ 2 * p.2 * (1 - μ₂ * p.1) := rfl

/-- Evaluation formula for `mkF`. -/
@[simp, grind =]
theorem mkF_apply (μ₁ μ₂ : ℝ) (p : ℝ × ℝ) :
    mkF μ₁ μ₂ p = -μ₁ * p.1 + p.1 ^ 2 * p.2 * (1 - μ₂ * p.1) := rfl

/-- Water resource nonlinearity `G(U, V; μ) = μ₃ - V - U² V`. -/
def mkG (μ₃ : ℝ) (p : ℝ × ℝ) : ℝ :=
  μ₃ - p.2 - p.1 ^ 2 * p.2

/-- Unapplied defining equation for `mkG`. -/
theorem mkG_def (μ₃ : ℝ) :
    mkG μ₃ = fun p : ℝ × ℝ ↦ μ₃ - p.2 - p.1 ^ 2 * p.2 := rfl

/-- Evaluation formula for `mkG`. -/
@[simp, grind =]
theorem mkG_apply (μ₃ : ℝ) (p : ℝ × ℝ) :
    mkG μ₃ p = μ₃ - p.2 - p.1 ^ 2 * p.2 := rfl

/-- Smoothness (`C^∞`) of the modified Klausmeier vegetation nonlinearity `mkF`. -/
theorem contDiff_mkF (μ₁ μ₂ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (mkF μ₁ μ₂) := by
  rw [mkF_def]
  exact (contDiff_const.mul contDiff_fst).add
    (((contDiff_fst.pow 2).mul contDiff_snd).mul
      (contDiff_const.sub (contDiff_const.mul contDiff_fst)))

/-- Smoothness (`C^∞`) of the modified Klausmeier water nonlinearity `mkG`. -/
theorem contDiff_mkG (μ₃ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (mkG μ₃) := by
  rw [mkG_def]
  exact (contDiff_const.sub contDiff_snd).sub ((contDiff_fst.pow 2).mul contDiff_snd)

/-- Explicit formula for `partialU (mkF μ₁ μ₂) u v`. -/
theorem partialU_mkF (μ₁ μ₂ u v : ℝ) :
    partialU (mkF μ₁ μ₂) u v = -μ₁ + 2 * u * v - 3 * μ₂ * u ^ 2 * v := by
  rw [partialU_def, show (fun s ↦ mkF μ₁ μ₂ (s, v)) =
      fun s ↦ (-μ₁) * s + v * s ^ 2 + (-(μ₂ * v)) * s ^ 3 from
    funext fun s ↦ by simp only [mkF_apply]; ring]
  have h1 := (hasDerivAt_id' u).const_mul (-μ₁)
  have h2 := (hasDerivAt_pow 2 u).const_mul v
  have h3 := (hasDerivAt_pow 3 u).const_mul (-(μ₂ * v))
  rw [((h1.fun_add h2).fun_add h3).deriv]
  ring

/-- Explicit formula for `partialV (mkF μ₁ μ₂) u v`. -/
theorem partialV_mkF (μ₁ μ₂ u v : ℝ) :
    partialV (mkF μ₁ μ₂) u v = u ^ 2 * (1 - μ₂ * u) := by
  rw [partialV_def, show (fun s ↦ mkF μ₁ μ₂ (u, s)) =
      fun s ↦ (-μ₁ * u) + (u ^ 2 * (1 - μ₂ * u)) * s from
    funext fun s ↦ by simp only [mkF_apply]; ring]
  rw [((hasDerivAt_id' v).const_mul (u ^ 2 * (1 - μ₂ * u)) |>.const_add (-μ₁ * u)).deriv]
  ring

/-- Explicit formula for `partialU (mkG μ₃) u v`. -/
theorem partialU_mkG (μ₃ u v : ℝ) :
    partialU (mkG μ₃) u v = -2 * u * v := by
  rw [partialU_def, show (fun s ↦ mkG μ₃ (s, v)) =
      fun s ↦ (μ₃ - v) + (-v) * s ^ 2 from
    funext fun s ↦ by simp only [mkG_apply]; ring]
  rw [(((hasDerivAt_pow 2 u).const_mul (-v)).const_add (μ₃ - v)).deriv]
  ring

/-- Explicit formula for `partialV (mkG μ₃) u v`. -/
theorem partialV_mkG (μ₃ u v : ℝ) :
    partialV (mkG μ₃) u v = -(1 + u ^ 2) := by
  rw [partialV_def, show (fun s ↦ mkG μ₃ (u, s)) =
      fun s ↦ μ₃ + (-(1 + u ^ 2)) * s from
    funext fun s ↦ by simp only [mkG_apply]; ring]
  rw [((hasDerivAt_id' v).const_mul (-(1 + u ^ 2)) |>.const_add μ₃).deriv]
  ring

/-- Upper positive branch `U_F^+(V) = (1 + √(1 - 4 μ₁ μ₂ / V)) / (2 μ₂)` of `{F = 0}`. -/
noncomputable def mkUBranchPlus (μ₁ μ₂ V : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 4 * μ₁ * μ₂ / V)) / (2 * μ₂)

/-- Unapplied defining equation for `mkUBranchPlus`. -/
theorem mkUBranchPlus_def (μ₁ μ₂ : ℝ) :
    mkUBranchPlus μ₁ μ₂ = fun V ↦ (1 + Real.sqrt (1 - 4 * μ₁ * μ₂ / V)) / (2 * μ₂) := rfl

/-- Evaluation formula for `mkUBranchPlus`. -/
@[simp, grind =]
theorem mkUBranchPlus_apply (μ₁ μ₂ V : ℝ) :
    mkUBranchPlus μ₁ μ₂ V = (1 + Real.sqrt (1 - 4 * μ₁ * μ₂ / V)) / (2 * μ₂) := rfl

/-- Middle positive branch `U_F^-(V) = (1 - √(1 - 4 μ₁ μ₂ / V)) / (2 μ₂)` of `{F = 0}`. -/
noncomputable def mkUBranchMinus (μ₁ μ₂ V : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * μ₁ * μ₂ / V)) / (2 * μ₂)

/-- Unapplied defining equation for `mkUBranchMinus`. -/
theorem mkUBranchMinus_def (μ₁ μ₂ : ℝ) :
    mkUBranchMinus μ₁ μ₂ = fun V ↦ (1 - Real.sqrt (1 - 4 * μ₁ * μ₂ / V)) / (2 * μ₂) := rfl

/-- Evaluation formula for `mkUBranchMinus`. -/
@[simp, grind =]
theorem mkUBranchMinus_apply (μ₁ μ₂ V : ℝ) :
    mkUBranchMinus μ₁ μ₂ V = (1 - Real.sqrt (1 - 4 * μ₁ * μ₂ / V)) / (2 * μ₂) := rfl

private lemma mk_quad_eval {μ₁ μ₂ V u : ℝ} (hμ₂ : μ₂ ≠ 0) (hV : 0 < V)
    (hdisc : 0 ≤ 1 - 4 * μ₁ * μ₂ / V) :
    let d := Real.sqrt (1 - 4 * μ₁ * μ₂ / V)
    μ₂ * V * u ^ 2 - V * u + μ₁ =
      μ₂ * V * (u - (1 + d) / (2 * μ₂)) * (u - (1 - d) / (2 * μ₂)) := by
  intro d
  have hVd : V * d ^ 2 = V - 4 * μ₁ * μ₂ := by
    rw [show d ^ 2 = 1 - 4 * μ₁ * μ₂ / V from Real.sq_sqrt hdisc]
    field_simp [hV.ne']
  field_simp [hμ₂]
  linear_combination hVd

/-- Below the fold `0 < V < 4 μ₁ μ₂`, the unique root of `mkF μ₁ μ₂ (U, V) = 0` is `U = 0`. -/
theorem mkF_eq_zero_iff_lt {μ₁ μ₂ U V : ℝ} (hV0 : 0 < V) (hV : V < 4 * μ₁ * μ₂) :
    mkF μ₁ μ₂ (U, V) = 0 ↔ U = 0 := by
  constructor
  · intro hF
    rw [mkF_apply] at hF
    by_contra hU
    have hq : μ₂ * V * U ^ 2 - V * U + μ₁ = 0 := by
      have hfac : -μ₁ * U + U ^ 2 * V * (1 - μ₂ * U) = -U * (μ₂ * V * U ^ 2 - V * U + μ₁) := by
        ring
      rw [hfac] at hF
      exact (mul_eq_zero.mp hF).resolve_left (neg_ne_zero.mpr hU)
    have h4 : 4 * μ₂ * V * (μ₂ * V * U ^ 2 - V * U + μ₁) =
        (2 * μ₂ * V * U - V) ^ 2 + V * (4 * μ₁ * μ₂ - V) := by ring
    have hpos : 0 < (2 * μ₂ * V * U - V) ^ 2 + V * (4 * μ₁ * μ₂ - V) :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hV0 (sub_pos.mpr hV))
    linarith [show (2 * μ₂ * V * U - V) ^ 2 + V * (4 * μ₁ * μ₂ - V) = 0 by rw [← h4, hq]; ring]
  · intro hU
    subst hU
    simp

/-- For `V ≥ 4 μ₁ μ₂` with `μ₁, μ₂ > 0`, `{F(U, V) = 0}` factors exactly into the three branches
`U = 0`, `U = mkUBranchPlus μ₁ μ₂ V`, and `U = mkUBranchMinus μ₁ μ₂ V`. -/
theorem mkF_eq_zero_iff {μ₁ μ₂ U V : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hV : 4 * μ₁ * μ₂ ≤ V) :
    mkF μ₁ μ₂ (U, V) = 0 ↔
      U = 0 ∨ U = mkUBranchPlus μ₁ μ₂ V ∨ U = mkUBranchMinus μ₁ μ₂ V := by
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hdisc : 0 ≤ 1 - 4 * μ₁ * μ₂ / V :=
    sub_nonneg.mpr ((div_le_one hVpos).mpr hV)
  have hfac : mkF μ₁ μ₂ (U, V) =
      -(μ₂ * V) * U * (U - mkUBranchPlus μ₁ μ₂ V) * (U - mkUBranchMinus μ₁ μ₂ V) := by
    have hq := mk_quad_eval (μ₁ := μ₁) (u := U) hμ₂.ne' hVpos hdisc
    rw [mkF_apply, mkUBranchPlus_apply, mkUBranchMinus_apply]
    dsimp only at hq
    linear_combination -U * hq
  rw [hfac]
  have hne : -(μ₂ * V) ≠ 0 := neg_ne_zero.mpr (mul_pos hμ₂ hVpos).ne'
  simp only [mul_eq_zero, sub_eq_zero, hne, false_or, or_assoc]

/-- Ordering, Vieta sum/product identities, and carrying-capacity bounds for `mkUBranchMinus` and
`mkUBranchPlus` whenever `4 μ₁ μ₂ < V`. -/
theorem mkUBranch_bounds {μ₁ μ₂ V : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hV : 4 * μ₁ * μ₂ < V) :
    0 < mkUBranchMinus μ₁ μ₂ V ∧ mkUBranchMinus μ₁ μ₂ V < 1 / (2 * μ₂) ∧
      1 / (2 * μ₂) < mkUBranchPlus μ₁ μ₂ V ∧ mkUBranchPlus μ₁ μ₂ V < 1 / μ₂ ∧
      mkUBranchMinus μ₁ μ₂ V + mkUBranchPlus μ₁ μ₂ V = 1 / μ₂ ∧
      mkUBranchMinus μ₁ μ₂ V * mkUBranchPlus μ₁ μ₂ V = μ₁ / (μ₂ * V) ∧
      mkF μ₁ μ₂ (mkUBranchMinus μ₁ μ₂ V, V) = 0 ∧
      mkF μ₁ μ₂ (mkUBranchPlus μ₁ μ₂ V, V) = 0 := by
  have hVpos : 0 < V := lt_trans (by positivity) hV
  have hratio_pos : 0 < 4 * μ₁ * μ₂ / V := by positivity
  have hratio_lt : 4 * μ₁ * μ₂ / V < 1 := (div_lt_one hVpos).mpr hV
  have hrad_pos : 0 < 1 - 4 * μ₁ * μ₂ / V := sub_pos.mpr hratio_lt
  have hd_pos : 0 < Real.sqrt (1 - 4 * μ₁ * μ₂ / V) := Real.sqrt_pos.mpr hrad_pos
  have hd_lt : Real.sqrt (1 - 4 * μ₁ * μ₂ / V) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hsq : Real.sqrt (1 - 4 * μ₁ * μ₂ / V) ^ 2 = 1 - 4 * μ₁ * μ₂ / V :=
    Real.sq_sqrt hrad_pos.le
  rw [mkUBranchMinus_apply, mkUBranchPlus_apply]
  refine ⟨div_pos (sub_pos.mpr hd_lt) (by positivity), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · rw [show (1 : ℝ) / μ₂ = 2 / (2 * μ₂) by field_simp]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · field_simp; ring
  · have hμ₂0 : μ₂ ≠ 0 := hμ₂.ne'
    have hV0 : V ≠ 0 := hVpos.ne'
    calc (1 - Real.sqrt (1 - 4 * μ₁ * μ₂ / V)) / (2 * μ₂) *
          ((1 + Real.sqrt (1 - 4 * μ₁ * μ₂ / V)) / (2 * μ₂))
        = (1 - Real.sqrt (1 - 4 * μ₁ * μ₂ / V) ^ 2) / (4 * μ₂ ^ 2) := by ring
      _ = (4 * μ₁ * μ₂ / V) / (4 * μ₂ ^ 2) := by rw [hsq]; ring_nf
      _ = μ₁ / (μ₂ * V) := by field_simp
  · exact (mkF_eq_zero_iff hμ₁ hμ₂ hV.le).mpr (Or.inr (Or.inr rfl))
  · exact (mkF_eq_zero_iff hμ₁ hμ₂ hV.le).mpr (Or.inr (Or.inl rfl))

/-- For `μ₁ > 0`, the desert branch `f^-(V) = 0` is a global `C^1` nullcline branch on `ℝ`. -/
theorem isNullclineBranch_mkZero (μ₁ μ₂ : ℝ) (hμ₁ : 0 < μ₁) :
    IsNullclineBranch (mkF μ₁ μ₂) (fun _ ↦ 0) univ := by
  refine ⟨contDiffOn_const, fun v _ ↦ ⟨by simp, ?_⟩⟩
  rw [partialU_mkF]
  linarith

/-- For `μ₁, μ₂ > 0`, `f^+(V) = mkUBranchPlus μ₁ μ₂ V` is a `C^∞` nullcline branch on
`(4 μ₁ μ₂, ∞)` with `F_u(f^+(V), V) < 0`. -/
theorem isNullclineBranch_mkUBranchPlus {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    IsNullclineBranch (mkF μ₁ μ₂) (mkUBranchPlus μ₁ μ₂) (Ioi (4 * μ₁ * μ₂)) := by
  have hcont : ContDiffOn ℝ 1 (mkUBranchPlus μ₁ μ₂) (Ioi (4 * μ₁ * μ₂)) := by
    rw [mkUBranchPlus_def]
    have harg : ContDiffOn ℝ 1 (fun V : ℝ ↦ 1 - 4 * μ₁ * μ₂ / V) (Ioi (4 * μ₁ * μ₂)) := by
      refine contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id fun V hV ↦ ?_)
      exact (lt_trans (by positivity) (mem_Ioi.mp hV)).ne'
    have hsqrt : ContDiffOn ℝ 1 (fun V ↦ Real.sqrt (1 - 4 * μ₁ * μ₂ / V)) (Ioi (4 * μ₁ * μ₂)) :=
      ContDiffOn.sqrt harg fun V hV ↦ by
        have hVpos : 0 < V := lt_trans (by positivity) (mem_Ioi.mp hV)
        exact (sub_pos.mpr ((div_lt_one hVpos).mpr (mem_Ioi.mp hV))).ne'
    exact (contDiffOn_const.add hsqrt).div_const (2 * μ₂)
  refine ⟨hcont, fun V hV ↦ ?_⟩
  have hVb := mem_Ioi.mp hV
  have hVpos : 0 < V := lt_trans (by positivity) hVb
  have hbounds := mkUBranch_bounds hμ₁ hμ₂ hVb
  refine ⟨hbounds.2.2.2.2.2.2.2, ?_⟩
  set u := mkUBranchPlus μ₁ μ₂ V
  have hF0 : mkF μ₁ μ₂ (u, V) = 0 := hbounds.2.2.2.2.2.2.2
  rw [mkF_apply] at hF0
  have hu_pos : 0 < u := lt_trans (by positivity) hbounds.2.2.1
  have hμ₁_eq : μ₁ = u * V * (1 - μ₂ * u) := by
    nlinarith [show u * (-μ₁ + u * V * (1 - μ₂ * u)) = -μ₁ * u + u ^ 2 * V * (1 - μ₂ * u) by
      ring]
  rw [partialU_mkF]
  have hFu_eq : -μ₁ + 2 * u * V - 3 * μ₂ * u ^ 2 * V = u * V * (1 - 2 * μ₂ * u) := by
    rw [hμ₁_eq]; ring
  have hlt : 1 - 2 * μ₂ * u < 0 := by
    have h2 : 1 < 2 * μ₂ * u := by
      calc (1 : ℝ) = 2 * μ₂ * (1 / (2 * μ₂)) := by field_simp
        _ < 2 * μ₂ * u := mul_lt_mul_of_pos_left hbounds.2.2.1 (by positivity)
    linarith
  rw [hFu_eq]
  exact mul_neg_of_pos_of_neg (mul_pos hu_pos hVpos) hlt

/-- On the middle branch `mkUBranchMinus`, `F_u > 0` throughout `V ∈ (4 μ₁ μ₂, ∞)`. -/
theorem partialU_mkF_mkUBranchMinus_pos {μ₁ μ₂ V : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hV : 4 * μ₁ * μ₂ < V) :
    0 < partialU (mkF μ₁ μ₂) (mkUBranchMinus μ₁ μ₂ V) V := by
  have hVpos : 0 < V := lt_trans (by positivity) hV
  have hbounds := mkUBranch_bounds hμ₁ hμ₂ hV
  set u := mkUBranchMinus μ₁ μ₂ V
  have hF0 := hbounds.2.2.2.2.2.2.1
  rw [mkF_apply] at hF0
  have hu_pos : 0 < u := hbounds.1
  have hμ₁_eq : μ₁ = u * V * (1 - μ₂ * u) := by
    nlinarith [show u * (-μ₁ + u * V * (1 - μ₂ * u)) = -μ₁ * u + u ^ 2 * V * (1 - μ₂ * u) by
      ring]
  rw [partialU_mkF]
  have hFu_eq : -μ₁ + 2 * u * V - 3 * μ₂ * u ^ 2 * V = u * V * (1 - 2 * μ₂ * u) := by
    rw [hμ₁_eq]; ring
  have h2 : 2 * μ₂ * u < 1 := by
    calc 2 * μ₂ * u < 2 * μ₂ * (1 / (2 * μ₂)) := mul_lt_mul_of_pos_left hbounds.2.1 (by positivity)
      _ = 1 := by field_simp
  rw [hFu_eq]
  exact mul_pos (mul_pos hu_pos hVpos) (sub_pos.mpr h2)

/-! ### 2. Homogeneous steady states, bistability threshold, and strong-advection slow flow -/

/-- Upper positive vegetated equilibrium biomass component (`U^+ = U_2`). -/
noncomputable def mkUEquilPlus (μ₁ μ₂ μ₃ : ℝ) : ℝ :=
  (μ₃ + Real.sqrt (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃))) / (2 * (μ₁ + μ₂ * μ₃))

/-- Unapplied defining equation for `mkUEquilPlus`. -/
theorem mkUEquilPlus_def (μ₁ μ₂ μ₃ : ℝ) :
    mkUEquilPlus μ₁ μ₂ μ₃ =
      (μ₃ + Real.sqrt (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃))) / (2 * (μ₁ + μ₂ * μ₃)) := rfl

/-- Evaluation formula for `mkUEquilPlus`. -/
@[simp, grind =]
theorem mkUEquilPlus_apply (μ₁ μ₂ μ₃ : ℝ) :
    mkUEquilPlus μ₁ μ₂ μ₃ =
      (μ₃ + Real.sqrt (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃))) / (2 * (μ₁ + μ₂ * μ₃)) := rfl

/-- Lower positive vegetated equilibrium biomass component (`U_1`, unstable). -/
noncomputable def mkUEquilMinus (μ₁ μ₂ μ₃ : ℝ) : ℝ :=
  (μ₃ - Real.sqrt (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃))) / (2 * (μ₁ + μ₂ * μ₃))

/-- Unapplied defining equation for `mkUEquilMinus`. -/
theorem mkUEquilMinus_def (μ₁ μ₂ μ₃ : ℝ) :
    mkUEquilMinus μ₁ μ₂ μ₃ =
      (μ₃ - Real.sqrt (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃))) / (2 * (μ₁ + μ₂ * μ₃)) := rfl

/-- Evaluation formula for `mkUEquilMinus`. -/
@[simp, grind =]
theorem mkUEquilMinus_apply (μ₁ μ₂ μ₃ : ℝ) :
    mkUEquilMinus μ₁ μ₂ μ₃ =
      (μ₃ - Real.sqrt (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃))) / (2 * (μ₁ + μ₂ * μ₃)) := rfl

/-- Equilibrium water availability `V = μ₃ / (1 + U^2)` solving `mkG μ₃ (U, V) = 0`. -/
noncomputable def mkVEquil (μ₃ U : ℝ) : ℝ := μ₃ / (1 + U ^ 2)

/-- Unapplied defining equation for `mkVEquil`. -/
theorem mkVEquil_def (μ₃ : ℝ) :
    mkVEquil μ₃ = fun U ↦ μ₃ / (1 + U ^ 2) := rfl

/-- Evaluation formula for `mkVEquil`. -/
@[simp, grind =]
theorem mkVEquil_apply (μ₃ U : ℝ) :
    mkVEquil μ₃ U = μ₃ / (1 + U ^ 2) := rfl

/-- The bare-soil desert steady state `(U^-, V^-) = (0, μ₃)` is always a bistable steady state
for `μ₁ > 0`. -/
theorem mkDesert_isBistableSteadyState {μ₁ : ℝ} (μ₂ μ₃ : ℝ) (hμ₁ : 0 < μ₁) :
    IsBistableSteadyState (mkF μ₁ μ₂) (mkG μ₃) 0 μ₃ := by
  rw [isBistableSteadyState_iff, isHomogeneousSteadyState_iff, partialU_mkF, partialV_mkF,
    partialU_mkG, partialV_mkG]
  refine ⟨⟨by simp, by simp⟩, by linarith, by norm_num, by norm_num; exact hμ₁⟩

/-- Algebraic equivalence between the positive-equilibria threshold
`μ₃ / μ₁ > 2 (μ₂ + √(1 + μ₂²))` and strict positivity of the quadratic discriminant
`μ₃² - 4 μ₁ (μ₁ + μ₂ μ₃)`. -/
theorem mk_positive_equilibria_threshold_iff {μ₁ μ₂ μ₃ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃) :
    2 * (μ₂ + Real.sqrt (1 + μ₂ ^ 2)) < μ₃ / μ₁ ↔ 4 * μ₁ * (μ₁ + μ₂ * μ₃) < μ₃ ^ 2 := by
  set x := μ₃ / μ₁
  have hx : 0 < x := div_pos hμ₃ hμ₁
  have hsq : Real.sqrt (1 + μ₂ ^ 2) ^ 2 = 1 + μ₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hquad : x ^ 2 - 4 * μ₂ * x - 4 =
      (x - 2 * (μ₂ + Real.sqrt (1 + μ₂ ^ 2))) * (x - 2 * (μ₂ - Real.sqrt (1 + μ₂ ^ 2))) := by
    nlinarith [hsq]
  have hneg : 2 * (μ₂ - Real.sqrt (1 + μ₂ ^ 2)) < 0 := by
    have hlt : μ₂ < Real.sqrt (1 + μ₂ ^ 2) := by
      rw [Real.lt_sqrt (by positivity)]; linarith
    linarith
  have hfac2 : 0 < x - 2 * (μ₂ - Real.sqrt (1 + μ₂ ^ 2)) := by linarith
  have hdiv : 4 * μ₁ * (μ₁ + μ₂ * μ₃) < μ₃ ^ 2 ↔ 0 < x ^ 2 - 4 * μ₂ * x - 4 := by
    have heq : (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃)) / μ₁ ^ 2 = x ^ 2 - 4 * μ₂ * x - 4 := by
      dsimp [x]; field_simp; ring
    rw [← sub_pos, ← div_pos_iff_of_pos_right (sq_pos_of_pos hμ₁), heq]
  rw [hdiv, hquad, mul_pos_iff_of_pos_right hfac2, sub_pos]

private lemma mk_steady_quad_eval {μ₁ μ₂ μ₃ U : ℝ}
    (hpos : 0 < μ₁ + μ₂ * μ₃) (hdisc : 0 ≤ μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃)) :
    (μ₁ + μ₂ * μ₃) * U ^ 2 - μ₃ * U + μ₁ =
      (μ₁ + μ₂ * μ₃) * (U - mkUEquilPlus μ₁ μ₂ μ₃) * (U - mkUEquilMinus μ₁ μ₂ μ₃) := by
  set d := Real.sqrt (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃))
  have hsq : d ^ 2 = μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃) := Real.sq_sqrt hdisc
  have hne : μ₁ + μ₂ * μ₃ ≠ 0 := hpos.ne'
  rw [mkUEquilPlus_apply, mkUEquilMinus_apply]
  change _ = (μ₁ + μ₂ * μ₃) * (U - (μ₃ + d) / (2 * (μ₁ + μ₂ * μ₃))) *
    (U - (μ₃ - d) / (2 * (μ₁ + μ₂ * μ₃)))
  field_simp [hne]
  linear_combination hsq

/-- Complete homogeneous steady-state classification above the bifurcation threshold
`μ₃ / μ₁ > 2 (μ₂ + √(1 + μ₂²))`: the equilibria are exactly `(0, μ₃)` and the two positive states
`(U_{1,2}, V_{1,2})`, with `0 < U_1 < U_2`,
`V_{1,2} = μ₃ / (1 + U_{1,2}²) = μ₃ - μ₁ U / (1 - μ₂ U)`, and `0 < V_{1,2} < μ₃`. -/
theorem mk_steadyStates_classification {μ₁ μ₂ μ₃ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hth : 2 * (μ₂ + Real.sqrt (1 + μ₂ ^ 2)) < μ₃ / μ₁) :
    (∀ U V : ℝ, IsHomogeneousSteadyState (mkF μ₁ μ₂) (mkG μ₃) U V ↔
        (U = 0 ∧ V = μ₃) ∨
          (U = mkUEquilPlus μ₁ μ₂ μ₃ ∧ V = mkVEquil μ₃ (mkUEquilPlus μ₁ μ₂ μ₃)) ∨
          (U = mkUEquilMinus μ₁ μ₂ μ₃ ∧ V = mkVEquil μ₃ (mkUEquilMinus μ₁ μ₂ μ₃))) ∧
      0 < mkUEquilMinus μ₁ μ₂ μ₃ ∧ mkUEquilMinus μ₁ μ₂ μ₃ < mkUEquilPlus μ₁ μ₂ μ₃ ∧
      (let U1 := mkUEquilMinus μ₁ μ₂ μ₃
       let U2 := mkUEquilPlus μ₁ μ₂ μ₃
       0 < mkVEquil μ₃ U1 ∧ mkVEquil μ₃ U1 < μ₃ ∧
         mkVEquil μ₃ U1 = μ₃ - μ₁ * U1 / (1 - μ₂ * U1) ∧
       0 < mkVEquil μ₃ U2 ∧ mkVEquil μ₃ U2 < μ₃ ∧
         mkVEquil μ₃ U2 = μ₃ - μ₁ * U2 / (1 - μ₂ * U2)) := by
  have hdisc_pos : 4 * μ₁ * (μ₁ + μ₂ * μ₃) < μ₃ ^ 2 :=
    (mk_positive_equilibria_threshold_iff hμ₁ hμ₂ hμ₃).mp hth
  have hΔ : 0 < μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃) := sub_pos.mpr hdisc_pos
  have ha : 0 < μ₁ + μ₂ * μ₃ := by positivity
  have hd_pos : 0 < Real.sqrt (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃)) := Real.sqrt_pos.mpr hΔ
  have hd_lt : Real.sqrt (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃)) < μ₃ := by
    rw [Real.sqrt_lt' hμ₃]; nlinarith [mul_pos hμ₁ ha]
  set U1 := mkUEquilMinus μ₁ μ₂ μ₃
  set U2 := mkUEquilPlus μ₁ μ₂ μ₃
  have hU1_pos : 0 < U1 := div_pos (sub_pos.mpr hd_lt) (by positivity)
  have hU1_lt_U2 : U1 < U2 :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  have hqU : ∀ U : ℝ, mkF μ₁ μ₂ (U, mkVEquil μ₃ U) = 0 ↔ U = 0 ∨ U = U2 ∨ U = U1 := by
    intro U
    have hden : 1 + U ^ 2 ≠ 0 := (by positivity : 0 < 1 + U ^ 2).ne'
    have hfac : mkF μ₁ μ₂ (U, mkVEquil μ₃ U) =
        -(U / (1 + U ^ 2)) * ((μ₁ + μ₂ * μ₃) * U ^ 2 - μ₃ * U + μ₁) := by
      rw [mkF_apply, mkVEquil_apply]
      field_simp; ring
    rw [hfac, mk_steady_quad_eval ha hΔ.le]
    dsimp [U1, U2]
    simp only [mul_eq_zero, neg_eq_zero, div_eq_zero_iff, hden, or_false, sub_eq_zero,
      ha.ne', false_or]
  have hss : ∀ U V : ℝ, IsHomogeneousSteadyState (mkF μ₁ μ₂) (mkG μ₃) U V ↔
      (U = 0 ∧ V = μ₃) ∨ (U = U2 ∧ V = mkVEquil μ₃ U2) ∨ (U = U1 ∧ V = mkVEquil μ₃ U1) := by
    intro U V
    rw [isHomogeneousSteadyState_iff]
    have hG_iff : mkG μ₃ (U, V) = 0 ↔ V = mkVEquil μ₃ U := by
      have h1 : 1 + U ^ 2 ≠ 0 := (by positivity : 0 < 1 + U ^ 2).ne'
      rw [mkG_apply, mkVEquil_apply, eq_div_iff h1]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    constructor
    · rintro ⟨hF, hG⟩
      have hV := hG_iff.mp hG
      subst hV
      rcases (hqU U).mp hF with rfl | rfl | rfl
      · left; exact ⟨rfl, by simp⟩
      · right; left; exact ⟨rfl, rfl⟩
      · right; right; exact ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by simp, by simp⟩
      · exact ⟨(hqU U2).mpr (Or.inr (Or.inl rfl)), hG_iff.mpr rfl⟩
      · exact ⟨(hqU U1).mpr (Or.inr (Or.inr rfl)), hG_iff.mpr rfl⟩
  have hV_props : ∀ U : ℝ, 0 < U → (μ₁ + μ₂ * μ₃) * U ^ 2 - μ₃ * U + μ₁ = 0 →
      0 < mkVEquil μ₃ U ∧ mkVEquil μ₃ U < μ₃ ∧
        mkVEquil μ₃ U = μ₃ - μ₁ * U / (1 - μ₂ * U) := by
    intro U hUp hq
    have hbal : μ₁ * (1 + U ^ 2) = μ₃ * U * (1 - μ₂ * U) := by linarith
    have h1mu : 0 < 1 - μ₂ * U := by
      have hprod : 0 < μ₃ * U * (1 - μ₂ * U) := hbal ▸ mul_pos hμ₁ (by positivity)
      exact pos_of_mul_pos_right hprod (mul_pos hμ₃ hUp).le
    have hVlt : mkVEquil μ₃ U < μ₃ := by
      rw [mkVEquil_apply, div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos hUp]
    refine ⟨div_pos hμ₃ (by positivity), hVlt, ?_⟩
    rw [mkVEquil_apply]
    have hden1 : 1 + U ^ 2 ≠ 0 := (by positivity : 0 < 1 + U ^ 2).ne'
    have hden2 : 1 - μ₂ * U ≠ 0 := h1mu.ne'
    rw [eq_sub_iff_add_eq, div_add_div _ _ hden1 hden2, div_eq_iff (mul_ne_zero hden1 hden2)]
    linear_combination U * hbal
  have hq1 : (μ₁ + μ₂ * μ₃) * U1 ^ 2 - μ₃ * U1 + μ₁ = 0 := by
    rw [mk_steady_quad_eval ha hΔ.le]; ring
  have hq2 : (μ₁ + μ₂ * μ₃) * U2 ^ 2 - μ₃ * U2 + μ₁ = 0 := by
    rw [mk_steady_quad_eval ha hΔ.le]; ring
  obtain ⟨hv1a, hv1b, hv1c⟩ := hV_props U1 hU1_pos hq1
  obtain ⟨hv2a, hv2b, hv2c⟩ := hV_props U2 (lt_trans hU1_pos hU1_lt_U2) hq2
  exact ⟨hss, hU1_pos, hU1_lt_U2, hv1a, hv1b, hv1c, hv2a, hv2b, hv2c⟩

private lemma mk_equil_r0_signs {μ₁ μ₂ μ₃ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hth : 2 * (μ₂ + Real.sqrt (1 + μ₂ ^ 2)) < μ₃ / μ₁) :
    let UPlus := mkUEquilPlus μ₁ μ₂ μ₃
    let U1 := mkUEquilMinus μ₁ μ₂ μ₃
    0 < UPlus ^ 2 + 2 * μ₂ * UPlus - 1 ∧ U1 ^ 2 + 2 * μ₂ * U1 - 1 < 0 := by
  have hdisc_pos : 4 * μ₁ * (μ₁ + μ₂ * μ₃) < μ₃ ^ 2 :=
    (mk_positive_equilibria_threshold_iff hμ₁ hμ₂ hμ₃).mp hth
  have ha : 0 < μ₁ + μ₂ * μ₃ := by positivity
  have hΔ : 0 < μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃) := sub_pos.mpr hdisc_pos
  have hcls := mk_steadyStates_classification hμ₁ hμ₂ hμ₃ hth
  have hU1_pos : 0 < mkUEquilMinus μ₁ μ₂ μ₃ := hcls.2.1
  have hU1_lt : mkUEquilMinus μ₁ μ₂ μ₃ < mkUEquilPlus μ₁ μ₂ μ₃ := hcls.2.2.1
  let r₀ : ℝ := Real.sqrt (1 + μ₂ ^ 2) - μ₂
  have hr₀_sq : r₀ ^ 2 = 1 - 2 * μ₂ * r₀ := by
    have : Real.sqrt (1 + μ₂ ^ 2) ^ 2 = 1 + μ₂ ^ 2 := Real.sq_sqrt (by positivity)
    dsimp [r₀]; linear_combination this
  have hr₀_pos : 0 < r₀ := by
    have hlt : μ₂ < Real.sqrt (1 + μ₂ ^ 2) := by
      rw [Real.lt_sqrt (by positivity)]; linarith only [sq_nonneg μ₂]
    exact sub_pos.mpr hlt
  have hr₀_lt_inv : μ₂ * r₀ < 1 := by
    have hsq_pos : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀_pos
    linarith only [hr₀_sq, hsq_pos]
  have hpoly_r0 : (μ₁ + μ₂ * μ₃) * r₀ ^ 2 - μ₃ * r₀ + μ₁ < 0 := by
    have hsub1 : (μ₁ + μ₂ * μ₃) * r₀ ^ 2 - μ₃ * r₀ + μ₁ =
        (2 * μ₁ - μ₃ * r₀) * (1 - μ₂ * r₀) := by
      linear_combination μ₁ * hr₀_sq
    have h2_eq : 2 = 2 * (μ₂ + Real.sqrt (1 + μ₂ ^ 2)) * r₀ := by
      have hsq1 : Real.sqrt (1 + μ₂ ^ 2) ^ 2 = 1 + μ₂ ^ 2 := Real.sq_sqrt (by positivity)
      dsimp [r₀]; linear_combination -2 * hsq1
    have hmul := mul_lt_mul_of_pos_right hth (mul_pos hμ₁ hr₀_pos)
    have hl : 2 * (μ₂ + Real.sqrt (1 + μ₂ ^ 2)) * (μ₁ * r₀) = 2 * μ₁ := by
      calc 2 * (μ₂ + Real.sqrt (1 + μ₂ ^ 2)) * (μ₁ * r₀)
          = μ₁ * (2 * (μ₂ + Real.sqrt (1 + μ₂ ^ 2)) * r₀) := by ring
        _ = μ₁ * 2 := by rw [← h2_eq]
        _ = 2 * μ₁ := by ring
    have hr : μ₃ / μ₁ * (μ₁ * r₀) = μ₃ * r₀ := by
      rw [← mul_assoc, div_mul_cancel₀ _ hμ₁.ne']
    rw [hl, hr] at hmul
    rw [hsub1]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hmul) (sub_pos.mpr hr₀_lt_inv)
  have hr0_sep : mkUEquilMinus μ₁ μ₂ μ₃ < r₀ ∧ r₀ < mkUEquilPlus μ₁ μ₂ μ₃ := by
    have hfac := mk_steady_quad_eval (U := r₀) ha hΔ.le
    rw [hfac, mul_assoc] at hpoly_r0
    have hneg_prod : (r₀ - mkUEquilPlus μ₁ μ₂ μ₃) * (r₀ - mkUEquilMinus μ₁ μ₂ μ₃) < 0 :=
      (mul_neg_iff.mp hpoly_r0).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 ha.not_gt)
    rcases mul_neg_iff.mp hneg_prod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (lt_trans (sub_pos.mp h1) (sub_neg.mp h2)) (lt_asymm hU1_lt)
    · exact ⟨sub_pos.mp h2, sub_neg.mp h1⟩
  have hdiff : ∀ u : ℝ, u ^ 2 + 2 * μ₂ * u - 1 = (u - r₀) * (u + r₀ + 2 * μ₂) :=
    fun u ↦ by linear_combination hr₀_sq
  have hUPlus_pos : 0 < mkUEquilPlus μ₁ μ₂ μ₃ := lt_trans hU1_pos hU1_lt
  refine ⟨?_, ?_⟩
  · rw [hdiff (mkUEquilPlus μ₁ μ₂ μ₃)]
    exact mul_pos (sub_pos.mpr hr0_sep.2) (by positivity)
  · rw [hdiff (mkUEquilMinus μ₁ μ₂ μ₃)]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hr0_sep.1) (by positivity)

private lemma mk_unstable_dispersion_root {Fu Fv Gu Gv : ℝ}
    (hD : Fu * Gv - Fv * Gu < 0) (δ ν : ℝ) :
    ∃ lam : ℂ, 0 < lam.re ∧ ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
      steadyStateDispersionMatrix Fu Fv Gu Gv δ ν 0 0 *ᵥ w = lam • w := by
  set D : ℝ := Fu * Gv - Fv * Gu
  set t₀ : ℝ := ((Fu + Gv) + Real.sqrt ((Fu + Gv) ^ 2 - 4 * D)) / 2
  have hD_neg : D < 0 := hD
  have ht₀_disc : 0 < (Fu + Gv) ^ 2 - 4 * D := by linarith only [sq_nonneg (Fu + Gv), hD_neg]
  have ht₀_gt : |Fu + Gv| < Real.sqrt ((Fu + Gv) ^ 2 - 4 * D) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith only [hD_neg])
  have ht₀_pos : 0 < t₀ := by
    have h := abs_lt.mp ht₀_gt
    dsimp [t₀]; linarith only [h.1]
  have ht₀_sq : t₀ ^ 2 - (Fu + Gv) * t₀ + D = 0 := by
    have hsqd : Real.sqrt ((Fu + Gv) ^ 2 - 4 * D) ^ 2 = (Fu + Gv) ^ 2 - 4 * D :=
      Real.sq_sqrt ht₀_disc.le
    dsimp [t₀]; linear_combination hsqd / 4
  refine ⟨(t₀ : ℂ), Complex.ofReal_re t₀ ▸ ht₀_pos,
    (steadyStateDispersion_eigenvalue_iff Fu Fv Gu Gv δ ν 0 0 (t₀ : ℂ)).mpr ?_⟩
  simp only [dispersionP1_apply, dispersionQ1_apply, dispersionP2_apply, dispersionQ2_apply,
    mul_zero, zero_mul, neg_zero, sq, zero_pow two_ne_zero, add_zero, sub_zero,
    Complex.ofReal_zero]
  norm_cast
  dsimp [D] at ht₀_sq
  linear_combination ht₀_sq

/-- Above the stability threshold `μ₃ / μ₁ > 4 μ₂ + 1 / μ₂`, the upper state
`(U^+, V^+) = (mkUEquilPlus μ₁ μ₂ μ₃, mkVEquil μ₃ U^+)` satisfies `IsBistableSteadyState`, lies
on the branch `mkUBranchPlus` (`4 μ₁ μ₂ < V^+ < μ₃`), yields `IsBistableNullclineBranches` with
the desert state `(0, μ₃)`, and the remaining positive equilibrium `(U_1, V_1)` has a strictly
positive real dispersion eigenvalue at `k = l = 0` for every `δ` and `ν`. -/
theorem mk_bistability_and_nullclines {μ₁ μ₂ μ₃ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hstab : 4 * μ₂ + 1 / μ₂ < μ₃ / μ₁) :
    let UPlus := mkUEquilPlus μ₁ μ₂ μ₃
    let VPlus := mkVEquil μ₃ UPlus
    let U1 := mkUEquilMinus μ₁ μ₂ μ₃
    let V1 := mkVEquil μ₃ U1
    2 * (μ₂ + Real.sqrt (1 + μ₂ ^ 2)) < μ₃ / μ₁ ∧
      4 * μ₁ * μ₂ < VPlus ∧ VPlus < μ₃ ∧ UPlus = mkUBranchPlus μ₁ μ₂ VPlus ∧
      IsBistableSteadyState (mkF μ₁ μ₂) (mkG μ₃) UPlus VPlus ∧
      IsBistableNullclineBranches (mkF μ₁ μ₂) (mkG μ₃) 0 μ₃ UPlus VPlus
        (fun _ ↦ 0) (mkUBranchPlus μ₁ μ₂) univ (Ioi (4 * μ₁ * μ₂)) ∧
      ¬ IsBistableSteadyState (mkF μ₁ μ₂) (mkG μ₃) U1 V1 ∧
      ∀ δ ν : ℝ, ∃ lam : ℂ, 0 < lam.re ∧ ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
        steadyStateDispersionMatrix
          (partialU (mkF μ₁ μ₂) U1 V1) (partialV (mkF μ₁ μ₂) U1 V1)
          (partialU (mkG μ₃) U1 V1) (partialV (mkG μ₃) U1 V1) δ ν 0 0 *ᵥ w = lam • w := by
  have hsqrt_cmp : 2 * (μ₂ + Real.sqrt (1 + μ₂ ^ 2)) < 4 * μ₂ + 1 / μ₂ := by
    have hlt : 2 * Real.sqrt (1 + μ₂ ^ 2) < 2 * μ₂ + 1 / μ₂ := by
      have hpos : 0 < 2 * μ₂ + 1 / μ₂ := by positivity
      calc 2 * Real.sqrt (1 + μ₂ ^ 2)
          = Real.sqrt (4 * (1 + μ₂ ^ 2)) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
                Real.sqrt_sq two_pos.le]
        _ < Real.sqrt ((2 * μ₂ + 1 / μ₂) ^ 2) := by
              refine Real.sqrt_lt_sqrt (by positivity) ?_
              have hsq : (2 * μ₂ + 1 / μ₂) ^ 2 - 4 * (1 + μ₂ ^ 2) = 1 / μ₂ ^ 2 := by
                field_simp; ring
              exact sub_pos.mp (hsq ▸ by positivity)
        _ = 2 * μ₂ + 1 / μ₂ := Real.sqrt_sq hpos.le
    linarith only [hlt]
  have hth : 2 * (μ₂ + Real.sqrt (1 + μ₂ ^ 2)) < μ₃ / μ₁ := lt_trans hsqrt_cmp hstab
  have ha : 0 < μ₁ + μ₂ * μ₃ := by positivity
  obtain ⟨hss, hU1_pos, hU1_lt, hV1_pos, _, _, hV2_pos, hV2_lt, _⟩ :=
    mk_steadyStates_classification hμ₁ hμ₂ hμ₃ hth
  obtain ⟨hdetP_fac, hdet1_fac⟩ := mk_equil_r0_signs hμ₁ hμ₂ hμ₃ hth
  set UPlus := mkUEquilPlus μ₁ μ₂ μ₃
  set VPlus := mkVEquil μ₃ UPlus
  set U1 := mkUEquilMinus μ₁ μ₂ μ₃
  set V1 := mkVEquil μ₃ U1
  have hUPlus_pos : 0 < UPlus := lt_trans hU1_pos hU1_lt
  have h2U : 1 < 2 * μ₂ * UPlus := by
    have hdiff : μ₁ ^ 2 < μ₂ ^ 2 * (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃)) := by
      have hfac : μ₂ ^ 2 * (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃)) - μ₁ ^ 2 =
          (μ₂ * μ₃ - (4 * μ₂ ^ 2 + 1) * μ₁) * (μ₂ * μ₃ + μ₁) := by ring
      have h1 : (4 * μ₂ ^ 2 + 1) * μ₁ < μ₂ * μ₃ := by
        calc (4 * μ₂ ^ 2 + 1) * μ₁ = μ₂ * ((4 * μ₂ + 1 / μ₂) * μ₁) := by field_simp
          _ < μ₂ * μ₃ := mul_lt_mul_of_pos_left ((lt_div_iff₀ hμ₁).mp hstab) hμ₂
      exact sub_pos.mp (hfac ▸ mul_pos (sub_pos.mpr h1) (by positivity))
    have hlt_sq : μ₁ < μ₂ * Real.sqrt (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃)) := by
      calc μ₁ = Real.sqrt (μ₁ ^ 2) := (Real.sqrt_sq hμ₁.le).symm
        _ < Real.sqrt (μ₂ ^ 2 * (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃))) :=
            Real.sqrt_lt_sqrt (sq_nonneg μ₁) hdiff
        _ = μ₂ * Real.sqrt (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃)) := by
            rw [Real.sqrt_mul (sq_nonneg μ₂), Real.sqrt_sq hμ₂.le]
    have heq : 2 * μ₂ * UPlus - 1 =
        (μ₂ * Real.sqrt (μ₃ ^ 2 - 4 * μ₁ * (μ₁ + μ₂ * μ₃)) - μ₁) / (μ₁ + μ₂ * μ₃) := by
      rw [show UPlus = mkUEquilPlus μ₁ μ₂ μ₃ from rfl, mkUEquilPlus_apply]
      field_simp [ha.ne']; ring
    exact sub_pos.mp (heq ▸ div_pos (sub_pos.mpr hlt_sq) ha)
  have hF_ss2 : mkF μ₁ μ₂ (UPlus, VPlus) = 0 :=
    ((hss UPlus VPlus).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))).1
  have hF_ss1 : mkF μ₁ μ₂ (U1, V1) = 0 := ((hss U1 V1).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))).1
  have hpart_eval : ∀ U V : ℝ, 0 < U → mkF μ₁ μ₂ (U, V) = 0 →
      partialU (mkF μ₁ μ₂) U V = U * V * (1 - 2 * μ₂ * U) ∧
      partialV (mkG μ₃) U V = -(1 + U ^ 2) ∧
      partialU (mkF μ₁ μ₂) U V * partialV (mkG μ₃) U V -
        partialV (mkF μ₁ μ₂) U V * partialU (mkG μ₃) U V =
        U * V * (U ^ 2 + 2 * μ₂ * U - 1) := by
    intro U V hUp hF0
    rw [mkF_apply] at hF0
    have hmul0 : U * (U * V * (1 - μ₂ * U) - μ₁) = 0 := by linear_combination hF0
    have hμ₁_eq : μ₁ = U * V * (1 - μ₂ * U) :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hUp.ne')).symm
    rw [partialU_mkF, partialV_mkF, partialU_mkG, partialV_mkG, hμ₁_eq]
    exact ⟨by ring, rfl, by ring⟩
  obtain ⟨hFu2, hGv2, hdet2⟩ := hpart_eval UPlus VPlus hUPlus_pos hF_ss2
  obtain ⟨_, _, hdet1⟩ := hpart_eval U1 V1 hU1_pos hF_ss1
  have hdet_pos : 0 < partialU (mkF μ₁ μ₂) UPlus VPlus * partialV (mkG μ₃) UPlus VPlus -
      partialV (mkF μ₁ μ₂) UPlus VPlus * partialU (mkG μ₃) UPlus VPlus :=
    hdet2 ▸ mul_pos (mul_pos hUPlus_pos hV2_pos) hdetP_fac
  have hdet_neg : partialU (mkF μ₁ μ₂) U1 V1 * partialV (mkG μ₃) U1 V1 -
      partialV (mkF μ₁ μ₂) U1 V1 * partialU (mkG μ₃) U1 V1 < 0 :=
    hdet1 ▸ mul_neg_of_pos_of_neg (mul_pos hU1_pos hV1_pos) hdet1_fac
  have hVPlus_fold : 4 * μ₁ * μ₂ < VPlus := by
    have hq_null : μ₂ * VPlus * UPlus ^ 2 - VPlus * UPlus + μ₁ = 0 := by
      have hmul0 : UPlus * (μ₂ * VPlus * UPlus ^ 2 - VPlus * UPlus + μ₁) = 0 := by
        rw [mkF_apply] at hF_ss2; linear_combination -hF_ss2
      exact (mul_eq_zero.mp hmul0).resolve_left hUPlus_pos.ne'
    have h4 : VPlus * (VPlus - 4 * μ₁ * μ₂) = VPlus ^ 2 * (2 * μ₂ * UPlus - 1) ^ 2 := by
      linear_combination -4 * μ₂ * VPlus * hq_null
    have hsq_pos : 0 < VPlus * (VPlus - 4 * μ₁ * μ₂) :=
      h4 ▸ mul_pos (sq_pos_of_pos hV2_pos) (sq_pos_of_pos (sub_pos.mpr h2U))
    exact sub_pos.mp (pos_of_mul_pos_right hsq_pos hV2_pos.le)
  have hUPlus_br : UPlus = mkUBranchPlus μ₁ μ₂ VPlus := by
    rcases (mkF_eq_zero_iff hμ₁ hμ₂ hVPlus_fold.le).mp hF_ss2 with h0 | hP | hM
    · exact absurd h0 hUPlus_pos.ne'
    · exact hP
    · have hm := (mkUBranch_bounds hμ₁ hμ₂ hVPlus_fold).2.1
      have h2m : 2 * μ₂ * UPlus < 1 := by
        rw [hM]; calc 2 * μ₂ * mkUBranchMinus μ₁ μ₂ VPlus < 2 * μ₂ * (1 / (2 * μ₂)) :=
          mul_lt_mul_of_pos_left hm (by positivity)
          _ = 1 := by field_simp
      exact absurd h2U h2m.not_gt
  have hbs2 : IsBistableSteadyState (mkF μ₁ μ₂) (mkG μ₃) UPlus VPlus :=
    ⟨(hss UPlus VPlus).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hFu2 ▸ mul_neg_of_pos_of_neg (mul_pos hUPlus_pos hV2_pos) (sub_neg.mpr h2U),
      hGv2 ▸ neg_neg_of_pos (by positivity), hdet_pos⟩
  have hnb : IsBistableNullclineBranches (mkF μ₁ μ₂) (mkG μ₃) 0 μ₃ UPlus VPlus
      (fun _ ↦ 0) (mkUBranchPlus μ₁ μ₂) univ (Ioi (4 * μ₁ * μ₂)) :=
    ⟨mkDesert_isBistableSteadyState μ₂ μ₃ hμ₁, hbs2,
      isNullclineBranch_mkZero μ₁ μ₂ hμ₁, isNullclineBranch_mkUBranchPlus hμ₁ hμ₂,
      trivial, mem_Ioi.mpr hVPlus_fold, rfl, hUPlus_br.symm,
      ⟨VPlus, ⟨trivial, mem_Ioi.mpr hVPlus_fold⟩, (hUPlus_br ▸ hUPlus_pos).ne⟩⟩
  refine ⟨hth, hVPlus_fold, hV2_lt, hUPlus_br, hbs2, hnb, fun h ↦ hdet_neg.not_gt h.2.2.2, ?_⟩
  exact mk_unstable_dispersion_root hdet_neg


/-- Explicit strong-advection slow trajectory `v^-(η) = μ₃ - (μ₃ - V^+) exp(η)` along `M_0^-`. -/
noncomputable def mkStrongSlowOrbit (μ₃ VPlus η : ℝ) : ℝ :=
  μ₃ - (μ₃ - VPlus) * Real.exp η

/-- Unapplied defining equation for `mkStrongSlowOrbit`. -/
theorem mkStrongSlowOrbit_def (μ₃ VPlus : ℝ) :
    mkStrongSlowOrbit μ₃ VPlus = fun η ↦ μ₃ - (μ₃ - VPlus) * Real.exp η := rfl

/-- Evaluation formula for `mkStrongSlowOrbit`. -/
@[simp, grind =]
theorem mkStrongSlowOrbit_apply (μ₃ VPlus η : ℝ) :
    mkStrongSlowOrbit μ₃ VPlus η = μ₃ - (μ₃ - VPlus) * Real.exp η := rfl

/-- In the strong-advection threshold regime, `IsStrongAdvectionExistence` holds with
`G(0, v) = μ₃ - v > 0` on `[V^+, μ₃)`. -/
theorem mk_isStrongAdvectionExistence {μ₁ μ₂ μ₃ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hstab : 4 * μ₂ + 1 / μ₂ < μ₃ / μ₁) :
    IsStrongAdvectionExistence (mkG μ₃) μ₃
      (mkVEquil μ₃ (mkUEquilPlus μ₁ μ₂ μ₃)) (fun _ ↦ 0) univ := by
  have hb := mk_bistability_and_nullclines hμ₁ hμ₂ hμ₃ hstab
  refine ⟨hb.2.2.1, subset_univ _, fun v hv ↦ ?_⟩
  simp only [mkG_apply, zero_pow two_ne_zero, zero_mul, sub_zero]
  linarith [hv.2]

/-- The explicit profile `mkStrongSlowOrbit μ₃ V^+` is `C^∞`, solves `v_η = -G(0, v)` everywhere,
hits `V^+` at `η = 0`, approaches `(0, μ₃)` as `η → -∞`, and strictly decreases on `(-∞, 0]`. -/
theorem mkStrongSlowOrbit_solves {μ₁ μ₂ μ₃ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hstab : 4 * μ₂ + 1 / μ₂ < μ₃ / μ₁) :
    let VPlus := mkVEquil μ₃ (mkUEquilPlus μ₁ μ₂ μ₃)
    let vMin := mkStrongSlowOrbit μ₃ VPlus
    ContDiff ℝ ∞ vMin ∧
      (∀ η : ℝ, HasDerivAt vMin (-mkG μ₃ (0, vMin η)) η) ∧
      (∀ η : ℝ, deriv vMin η = -mkG μ₃ (0, vMin η)) ∧
      vMin 0 = VPlus ∧
      Tendsto vMin atBot (𝓝 μ₃) ∧
      (∀ η ≤ 0, vMin η ∈ Ico VPlus μ₃) ∧
      StrictAntiOn vMin (Iic 0) := by
  have hb := mk_bistability_and_nullclines hμ₁ hμ₂ hμ₃ hstab
  have hex := mk_isStrongAdvectionExistence hμ₁ hμ₂ hμ₃ hstab
  set VPlus := mkVEquil μ₃ (mkUEquilPlus μ₁ μ₂ μ₃)
  set vMin := mkStrongSlowOrbit μ₃ VPlus
  have hcd : ContDiff ℝ ∞ vMin := by
    dsimp only [vMin]
    rw [mkStrongSlowOrbit_def]
    exact contDiff_const.sub (contDiff_const.mul Real.contDiff_exp)
  have hd : ∀ η : ℝ, HasDerivAt vMin (-mkG μ₃ (0, vMin η)) η := fun η ↦ by
    have h0 : HasDerivAt (fun s ↦ μ₃ - (μ₃ - VPlus) * Real.exp s)
        (-((μ₃ - VPlus) * Real.exp η)) η := by
      simpa using (hasDerivAt_const η μ₃).fun_sub ((Real.hasDerivAt_exp η).const_mul (μ₃ - VPlus))
    refine h0.congr_deriv ?_
    simp [vMin, mkG_apply, mkStrongSlowOrbit_apply]
  have hmem : ∀ η ≤ 0, vMin η ∈ Ico VPlus μ₃ := fun η hη ↦ by
    have he1 : Real.exp η ≤ 1 := Real.exp_le_one_iff.mpr hη
    have he0 : 0 < Real.exp η := Real.exp_pos η
    have hVlt : 0 < μ₃ - VPlus := sub_pos.mpr hb.2.2.1
    dsimp only [vMin]
    rw [mkStrongSlowOrbit_apply]
    exact ⟨by nlinarith, by nlinarith⟩
  have hanti := (deriv_neg_of_isStrongAdvectionExistence hex (fun η _ ↦ hd η) hmem).2
  have hlim : Tendsto vMin atBot (𝓝 μ₃) := by
    have h0 : Tendsto (fun η : ℝ ↦ μ₃ - (μ₃ - VPlus) * Real.exp η) atBot
        (𝓝 (μ₃ - (μ₃ - VPlus) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul Real.tendsto_exp_atBot)
    simpa [vMin, mkStrongSlowOrbit_def] using h0
  exact ⟨hcd, hd, fun η ↦ (hd η).deriv, by simp, hlim, hmem, hanti⟩

/-! ### 3. Explicit fast heteroclinic orbit, `F_* > 0`, `G_* < 0`, and three-regime criteria -/

/-- Explicit fast heteroclinic profile `u_*(ξ) = U_F^+(v_*) * huxleyWave (√(μ₂ v_*) U_F^+(v_*) ξ)`
connecting `0` to `U_F^+(v_*)`. -/
noncomputable def mkFastWave (μ₁ μ₂ vStar ξ : ℝ) : ℝ :=
  mkUBranchPlus μ₁ μ₂ vStar *
    ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * mkUBranchPlus μ₁ μ₂ vStar * ξ)

/-- Unapplied defining equation for `mkFastWave`. -/
theorem mkFastWave_def (μ₁ μ₂ vStar : ℝ) :
    mkFastWave μ₁ μ₂ vStar = fun ξ ↦
      mkUBranchPlus μ₁ μ₂ vStar *
        ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * mkUBranchPlus μ₁ μ₂ vStar * ξ) := rfl

/-- Closed-form exponential formula for `mkFastWave`. -/
theorem mkFastWave_apply {μ₁ μ₂ vStar : ℝ} (hμ₂ : 0 ≤ μ₂) (hv : 0 ≤ vStar) (ξ : ℝ) :
    mkFastWave μ₁ μ₂ vStar ξ = mkUBranchPlus μ₁ μ₂ vStar *
      (1 + Real.exp (-Real.sqrt (μ₂ * vStar / 2) * mkUBranchPlus μ₁ μ₂ vStar * ξ))⁻¹ := by
  rw [mkFastWave_def]
  dsimp only
  rw [ODE.huxleyWave_apply]
  have hsq : Real.sqrt (μ₂ * vStar / 2) = Real.sqrt (μ₂ * vStar) / Real.sqrt 2 :=
    Real.sqrt_div (mul_nonneg hμ₂ hv) 2
  rw [hsq]
  ring_nf

/-- Explicit fast heteroclinic wave speed `c_*` associated to `mkFastWave`. -/
noncomputable def mkFastWaveSpeed (μ₁ μ₂ vStar : ℝ) : ℝ :=
  Real.sqrt (μ₂ * vStar / 2) * (2 * mkUBranchMinus μ₁ μ₂ vStar - mkUBranchPlus μ₁ μ₂ vStar)

/-- Unapplied defining equation for `mkFastWaveSpeed`. -/
theorem mkFastWaveSpeed_def (μ₁ μ₂ vStar : ℝ) :
    mkFastWaveSpeed μ₁ μ₂ vStar =
      Real.sqrt (μ₂ * vStar / 2) *
        (2 * mkUBranchMinus μ₁ μ₂ vStar - mkUBranchPlus μ₁ μ₂ vStar) := rfl

/-- Evaluation formula for `mkFastWaveSpeed`. -/
@[simp, grind =]
theorem mkFastWaveSpeed_apply (μ₁ μ₂ vStar : ℝ) :
    mkFastWaveSpeed μ₁ μ₂ vStar =
      Real.sqrt (μ₂ * vStar / 2) *
        (2 * mkUBranchMinus μ₁ μ₂ vStar - mkUBranchPlus μ₁ μ₂ vStar) := rfl

/-- Verification that `mkFastWave` is `C^∞`, strictly increasing inside `(0, U_F^+(v_*))`,
less than `1 / μ₂`, and satisfies `IsFastHeteroclinicOrbit` for every `v_* > 4 μ₁ μ₂`. -/
theorem mkFastWave_isFastHeteroclinicOrbit {μ₁ μ₂ vStar : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hv : 4 * μ₁ * μ₂ < vStar) :
    let uPlus := mkUBranchPlus μ₁ μ₂ vStar
    let uStar := mkFastWave μ₁ μ₂ vStar
    let cStar := mkFastWaveSpeed μ₁ μ₂ vStar
    ContDiff ℝ ∞ uStar ∧
      IsFastHeteroclinicOrbit (mkF μ₁ μ₂) vStar cStar 0 uPlus uStar ∧
      (∀ ξ : ℝ, 0 < uStar ξ ∧ uStar ξ < uPlus ∧ uStar ξ < 1 / μ₂ ∧ 0 < deriv uStar ξ) := by
  have hb := mkUBranch_bounds hμ₁ hμ₂ hv
  set uMin := mkUBranchMinus μ₁ μ₂ vStar
  set uPlus := mkUBranchPlus μ₁ μ₂ vStar
  set α : ℝ := Real.sqrt (μ₂ * vStar) * uPlus
  set η : ℝ := uMin / uPlus
  set uStar := mkFastWave μ₁ μ₂ vStar
  set cStar := mkFastWaveSpeed μ₁ μ₂ vStar
  have hv_pos : 0 < vStar := lt_trans (by positivity) hv
  have huPlus_pos : 0 < uPlus := lt_trans (by positivity) hb.2.2.1
  have hα_pos : 0 < α := mul_pos (Real.sqrt_pos.mpr (mul_pos hμ₂ hv_pos)) huPlus_pos
  have hα_sq : α ^ 2 = μ₂ * vStar * uPlus ^ 2 := by
    dsimp [α]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hμ₂.le hv_pos.le)]
  have hc_eq : Real.sqrt 2 * (η - 1 / 2) * α = cStar := by
    have hsq2 : Real.sqrt (μ₂ * vStar / 2) = Real.sqrt (μ₂ * vStar) / Real.sqrt 2 :=
      Real.sqrt_div (mul_nonneg hμ₂.le hv_pos.le) 2
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    dsimp only [cStar, α, η]
    rw [mkFastWaveSpeed_apply, hsq2]
    calc Real.sqrt 2 * (uMin / uPlus - 1 / 2) * (Real.sqrt (μ₂ * vStar) * uPlus)
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt (μ₂ * vStar) / Real.sqrt 2) *
            ((uMin / uPlus - 1 / 2) * uPlus) := by
            have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
            field_simp
      _ = Real.sqrt (μ₂ * vStar) / Real.sqrt 2 * (2 * uMin - uPlus) := by
            rw [h2]; field_simp [huPlus_pos.ne']
  have hcd_hux : ContDiff ℝ ∞ ODE.huxleyWave := by
    rw [ODE.huxleyWave_def]
    exact (contDiff_const.add (Real.contDiff_exp.comp (contDiff_id.neg.div_const _))).inv
      fun _ ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne'
  have hcd_uStar : ContDiff ℝ ∞ uStar := by
    dsimp [uStar]; rw [mkFastWave_def]
    exact contDiff_const.mul (hcd_hux.comp (contDiff_const.mul contDiff_id))
  have hd1 : ∀ ξ : ℝ, deriv uStar ξ = uPlus * α * deriv ODE.huxleyWave (α * ξ) := fun ξ ↦ by
    have hux := (hcd_hux.differentiable (by norm_num)).differentiableAt (x := α * ξ)
    have harg : HasDerivAt (fun s ↦ α * s) α ξ := by simpa using hasDerivAt_const_mul α (x := ξ)
    have hcomp := (hux.hasDerivAt.comp ξ harg).const_mul uPlus
    dsimp [uStar, uPlus, α] at hcomp ⊢
    rw [mkFastWave_def]
    simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using hcomp.deriv
  have hd2 : ∀ ξ : ℝ, iteratedDeriv 2 uStar ξ =
      uPlus * α ^ 2 * deriv (deriv ODE.huxleyWave) (α * ξ) := fun ξ ↦ by
    have hux_d : ContDiff ℝ 2 (deriv ODE.huxleyWave) :=
      (hcd_hux.of_le (by norm_num : (3 : ℕ∞ω) ≤ ∞)).deriv' (n := 2)
    have hdux := (hux_d.differentiable (by norm_num)).differentiableAt (x := α * ξ)
    have harg : HasDerivAt (fun s ↦ α * s) α ξ := by simpa using hasDerivAt_const_mul α (x := ξ)
    have hcomp := (hdux.hasDerivAt.comp ξ harg).const_mul (uPlus * α)
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv uStar = fun s ↦ uPlus * α * deriv ODE.huxleyWave (α * s) from funext hd1]
    simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm, sq] using hcomp.deriv
  have hF_rel : ∀ u : ℝ, mkF μ₁ μ₂ (u, vStar) =
      μ₂ * vStar * uPlus ^ 3 * ODE.alleeCubic η (u / uPlus) := fun u ↦ by
    have hμ₁_eq : μ₁ = μ₂ * vStar * uMin * uPlus := by
      have hm := hb.2.2.2.2.2.1
      have hμ₂0 : μ₂ ≠ 0 := hμ₂.ne'
      have hv0 : vStar ≠ 0 := hv_pos.ne'
      field_simp at hm ⊢; linarith
    have hsum_eq : 1 = μ₂ * (uMin + uPlus) := by
      have hs := hb.2.2.2.2.1
      have hμ₂0 : μ₂ ≠ 0 := hμ₂.ne'
      field_simp at hs ⊢; linarith
    rw [mkF_apply, ODE.alleeCubic_apply]
    dsimp [η]
    field_simp [huPlus_pos.ne']
    rw [hμ₁_eq]
    linear_combination u ^ 2 * vStar * hsum_eq
  have hode : ∀ ξ : ℝ,
      iteratedDeriv 2 uStar ξ + cStar * deriv uStar ξ + mkF μ₁ μ₂ (uStar ξ, vStar) = 0 := by
    intro ξ
    have hs : deriv (deriv ODE.huxleyWave) (α * ξ) +
        Real.sqrt 2 * (η - 1 / 2) * deriv ODE.huxleyWave (α * ξ) +
        ODE.alleeCubic η (ODE.huxleyWave (α * ξ)) = 0 := by
      rw [(ODE.hasDerivAt_deriv_huxleyWave (α * ξ)).deriv, ODE.deriv_huxleyWave (α * ξ),
        ODE.alleeCubic_apply]
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp
      ring
    have hux_val : uStar ξ / uPlus = ODE.huxleyWave (α * ξ) := by
      dsimp only [uStar, uPlus, α]
      rw [mkFastWave_def]
      dsimp only
      rw [mul_div_cancel_left₀ _ huPlus_pos.ne']
    have hs' : uPlus * α ^ 2 * deriv (deriv ODE.huxleyWave) (α * ξ) +
        (Real.sqrt 2 * (η - 1 / 2) * α) * (uPlus * α * deriv ODE.huxleyWave (α * ξ)) +
        α ^ 2 * uPlus * ODE.alleeCubic η (ODE.huxleyWave (α * ξ)) = 0 := by
      linear_combination uPlus * α ^ 2 * hs
    rw [hd2 ξ, hd1 ξ, hF_rel (uStar ξ), hux_val, ← hc_eq]
    rw [← hs', hα_sq]
    ring
  have hlin : Tendsto (fun ξ : ℝ ↦ α * ξ) atTop atTop :=
    tendsto_id.const_mul_atTop hα_pos
  have hlin_bot : Tendsto (fun ξ : ℝ ↦ α * ξ) atBot atBot :=
    tendsto_id.const_mul_atBot hα_pos
  have hbot : Tendsto uStar atBot (𝓝 0) := by
    have h := (ODE.tendsto_huxleyWave_atBot.comp hlin_bot).const_mul uPlus
    rw [mul_zero] at h
    dsimp only [uStar, uPlus, α] at h ⊢
    rw [mkFastWave_def]
    exact h
  have htop : Tendsto uStar atTop (𝓝 uPlus) := by
    have h := (ODE.tendsto_huxleyWave_atTop.comp hlin).const_mul uPlus
    rw [mul_one] at h
    dsimp only [uStar, uPlus, α] at h ⊢
    rw [mkFastWave_def]
    exact h
  have hdbot : Tendsto (deriv uStar) atBot (𝓝 0) := by
    have hd_hux : Tendsto (deriv ODE.huxleyWave) atBot (𝓝 0) := by
      simpa using ((ODE.tendsto_huxleyWave_atBot.mul
        (tendsto_const_nhds.sub ODE.tendsto_huxleyWave_atBot)).div_const (Real.sqrt 2)).congr
        fun s ↦ (ODE.deriv_huxleyWave s).symm
    have h := (hd_hux.comp hlin_bot).const_mul (uPlus * α)
    simpa [Function.comp_def, show deriv uStar = fun ξ ↦ uPlus * α * deriv ODE.huxleyWave (α * ξ)
      from funext hd1] using h
  have hdtop : Tendsto (deriv uStar) atTop (𝓝 0) := by
    have hd_hux : Tendsto (deriv ODE.huxleyWave) atTop (𝓝 0) := by
      simpa using ((ODE.tendsto_huxleyWave_atTop.mul
        (tendsto_const_nhds.sub ODE.tendsto_huxleyWave_atTop)).div_const (Real.sqrt 2)).congr
        fun s ↦ (ODE.deriv_huxleyWave s).symm
    have h := (hd_hux.comp hlin).const_mul (uPlus * α)
    simpa [Function.comp_def, show deriv uStar = fun ξ ↦ uPlus * α * deriv ODE.huxleyWave (α * ξ)
      from funext hd1] using h
  refine ⟨hcd_uStar, ⟨hcd_uStar.of_le (by norm_num), hode, hbot, htop, hdbot, hdtop⟩,
    fun ξ ↦ ?_⟩
  obtain ⟨h0, h1⟩ := ODE.huxleyWave_mem_Ioo (α * ξ)
  have hu_pos : 0 < uStar ξ := mul_pos huPlus_pos h0
  have hu_lt : uStar ξ < uPlus := by
    calc uStar ξ = uPlus * ODE.huxleyWave (α * ξ) := rfl
      _ < uPlus * 1 := mul_lt_mul_of_pos_left h1 huPlus_pos
      _ = uPlus := mul_one uPlus
  exact ⟨hu_pos, hu_lt, lt_trans hu_lt hb.2.2.2.1,
    by rw [hd1 ξ]; exact mul_pos (mul_pos huPlus_pos hα_pos) (ODE.deriv_huxleyWave_pos (α * ξ))⟩

/-- Integrability of `exp(c_* ξ) u_*'(ξ)`, `exp(c_* ξ) u_*'(ξ)²` (`fastNormIntegral`), and
`F_v(u_*(\xi), v_*) exp(c_* ξ) u_*'(ξ)` (`fastIntegralFStar`) for every `v_* > 4 μ₁ μ₂`. -/
theorem mkFastWave_integrable {μ₁ μ₂ vStar : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hv : 4 * μ₁ * μ₂ < vStar) :
    let uStar := mkFastWave μ₁ μ₂ vStar
    let cStar := mkFastWaveSpeed μ₁ μ₂ vStar
    Integrable (fun ξ ↦ Real.exp (cStar * ξ) * deriv uStar ξ) ∧
      Integrable (fun ξ ↦ Real.exp (cStar * ξ) * (deriv uStar ξ) ^ 2) ∧
      Integrable (fun ξ ↦ partialV (mkF μ₁ μ₂) (uStar ξ) vStar * Real.exp (cStar * ξ) *
        deriv uStar ξ) := by
  have hb := mkUBranch_bounds hμ₁ hμ₂ hv
  have hf := mkFastWave_isFastHeteroclinicOrbit hμ₁ hμ₂ hv
  set uMin := mkUBranchMinus μ₁ μ₂ vStar
  set uPlus := mkUBranchPlus μ₁ μ₂ vStar
  set uStar := mkFastWave μ₁ μ₂ vStar
  set cStar := mkFastWaveSpeed μ₁ μ₂ vStar
  have hv_pos : 0 < vStar := lt_trans (by positivity) hv
  have huPlus_pos : 0 < uPlus := lt_trans (by positivity) hb.2.2.1
  have hr_pos : 0 < Real.sqrt (μ₂ * vStar / 2) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos hμ₂ hv_pos) two_pos)
  set A : ℝ := Real.sqrt (μ₂ * vStar / 2) * uPlus
  set C : ℝ := Real.sqrt (μ₂ * vStar / 2) * uPlus ^ 2
  have hA_pos : 0 < A := mul_pos hr_pos huPlus_pos
  have hC_pos : 0 < C := mul_pos hr_pos (sq_pos_of_pos huPlus_pos)
  have hd_eq : ∀ ξ : ℝ, deriv uStar ξ =
      C * ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ) *
        (1 - ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ)) := by
    intro ξ
    have harg : HasDerivAt (fun s ↦ Real.sqrt (μ₂ * vStar) * uPlus * s)
        (Real.sqrt (μ₂ * vStar) * uPlus) ξ := by
      simpa using hasDerivAt_const_mul (Real.sqrt (μ₂ * vStar) * uPlus) (x := ξ)
    have hux := ODE.hasDerivAt_huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ)
    have hcomp := (hux.comp ξ harg).const_mul uPlus
    have hsq : Real.sqrt (μ₂ * vStar) / Real.sqrt 2 = Real.sqrt (μ₂ * vStar / 2) :=
      (Real.sqrt_div (mul_nonneg hμ₂.le hv_pos.le) 2).symm
    dsimp [uStar, uPlus]
    rw [mkFastWave_def]
    calc deriv (fun x ↦ uPlus * ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * x)) ξ
        = uPlus * (ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ) *
            (1 - ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ)) / Real.sqrt 2 *
            (Real.sqrt (μ₂ * vStar) * uPlus)) := hcomp.deriv
      _ = C * ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ) *
            (1 - ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ)) := by
          dsimp [C]; rw [← hsq]; ring
  have hdu_le_C : ∀ ξ : ℝ, ‖deriv uStar ξ‖ ≤ C := fun ξ ↦ by
    have hmem := ODE.huxleyWave_mem_Ioo (Real.sqrt (μ₂ * vStar) * uPlus * ξ)
    have hpos := (hf.2.2 ξ).2.2.2
    rw [Real.norm_eq_abs, abs_of_pos hpos, hd_eq ξ]
    have h_le : ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ) *
        (1 - ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ)) ≤ 1 := by
      nlinarith [hmem.1, hmem.2]
    calc C * ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ) *
          (1 - ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ))
        = C * (ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ) *
            (1 - ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ))) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left h_le hC_pos.le
      _ = C := mul_one C
  have hdu_bot : ∀ ξ : ℝ, deriv uStar ξ ≤ C * Real.exp (A * ξ) := fun ξ ↦ by
    have hmem := ODE.huxleyWave_mem_Ioo (Real.sqrt (μ₂ * vStar) * uPlus * ξ)
    have hux_le : ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ) ≤ Real.exp (A * ξ) := by
      rw [ODE.huxleyWave_apply]
      have harg_eq : -(Real.sqrt (μ₂ * vStar) * uPlus * ξ) / Real.sqrt 2 = -(A * ξ) := by
        dsimp [A]; rw [Real.sqrt_div (mul_nonneg hμ₂.le hv_pos.le) 2]; ring
      rw [harg_eq]
      calc (1 + Real.exp (-(A * ξ)))⁻¹ ≤ (Real.exp (-(A * ξ)))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) (by linarith)
        _ = Real.exp (A * ξ) := by rw [← Real.exp_neg, neg_neg]
    rw [hd_eq ξ]
    calc C * ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ) *
          (1 - ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ))
        ≤ C * Real.exp (A * ξ) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hux_le hC_pos.le)
            (by linarith [hmem.1]) (by linarith [hmem.2]) (by positivity)
      _ = C * Real.exp (A * ξ) := mul_one _
  have hdu_top : ∀ ξ : ℝ, deriv uStar ξ ≤ C * Real.exp (-A * ξ) := fun ξ ↦ by
    have hmem := ODE.huxleyWave_mem_Ioo (Real.sqrt (μ₂ * vStar) * uPlus * ξ)
    have h1_le : 1 - ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ) ≤ Real.exp (-A * ξ) := by
      rw [ODE.huxleyWave_apply]
      have harg_eq : -(Real.sqrt (μ₂ * vStar) * uPlus * ξ) / Real.sqrt 2 = -A * ξ := by
        dsimp [A]; rw [Real.sqrt_div (mul_nonneg hμ₂.le hv_pos.le) 2]; ring
      rw [harg_eq]
      have he : 0 < Real.exp (-A * ξ) := Real.exp_pos _
      calc 1 - (1 + Real.exp (-A * ξ))⁻¹ = Real.exp (-A * ξ) / (1 + Real.exp (-A * ξ)) := by
            field_simp; ring
        _ ≤ Real.exp (-A * ξ) / 1 := div_le_div_of_nonneg_left he.le one_pos (by linarith)
        _ = Real.exp (-A * ξ) := div_one _
    rw [hd_eq ξ]
    calc C * ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ) *
          (1 - ODE.huxleyWave (Real.sqrt (μ₂ * vStar) * uPlus * ξ))
        ≤ C * 1 * Real.exp (-A * ξ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmem.2.le hC_pos.le)
            h1_le (by linarith [hmem.2]) (by positivity)
      _ = C * Real.exp (-A * ξ) := by ring
  have hcA_pos : 0 < cStar + A := by
    have : cStar + A = 2 * Real.sqrt (μ₂ * vStar / 2) * uMin := by
      dsimp [cStar, A, uMin, uPlus]; ring
    rw [this]; exact mul_pos (mul_pos two_pos hr_pos) hb.1
  have hcA_neg : cStar - A < 0 := by
    have : cStar - A = 2 * Real.sqrt (μ₂ * vStar / 2) * (uMin - uPlus) := by
      dsimp [cStar, A, uMin, uPlus]; ring
    rw [this]; exact mul_neg_of_pos_of_neg (mul_pos two_pos hr_pos) (by linarith [hb.2.1, hb.2.2.1])
  have hf_cont : Continuous (fun ξ ↦ Real.exp (cStar * ξ) * deriv uStar ξ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hf.1.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).continuous_deriv_one
  have hint_bot : IntegrableOn (fun ξ ↦ Real.exp (cStar * ξ) * deriv uStar ξ) (Iic 0) := by
    refine ((integrableOn_exp_mul_Iic hcA_pos 0).const_mul C).mono' hf_cont.aestronglyMeasurable ?_
    filter_upwards with ξ
    have hpos : 0 < Real.exp (cStar * ξ) * deriv uStar ξ :=
      mul_pos (Real.exp_pos _) (hf.2.2 ξ).2.2.2
    rw [Real.norm_eq_abs, abs_of_pos hpos, mul_comm C, show (cStar + A) * ξ = cStar * ξ + A * ξ by
      ring, Real.exp_add]
    calc Real.exp (cStar * ξ) * deriv uStar ξ ≤ Real.exp (cStar * ξ) * (C * Real.exp (A * ξ)) :=
          mul_le_mul_of_nonneg_left (hdu_bot ξ) (Real.exp_pos _).le
      _ = Real.exp (cStar * ξ) * Real.exp (A * ξ) * C := by ring
  have hint_top : IntegrableOn (fun ξ ↦ Real.exp (cStar * ξ) * deriv uStar ξ) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi hcA_neg 0).const_mul C).mono' hf_cont.aestronglyMeasurable ?_
    filter_upwards with ξ
    have hpos : 0 < Real.exp (cStar * ξ) * deriv uStar ξ :=
      mul_pos (Real.exp_pos _) (hf.2.2 ξ).2.2.2
    rw [Real.norm_eq_abs, abs_of_pos hpos, mul_comm C,
      show (cStar - A) * ξ = cStar * ξ + -A * ξ by ring, Real.exp_add]
    calc Real.exp (cStar * ξ) * deriv uStar ξ
        ≤ Real.exp (cStar * ξ) * (C * Real.exp (-A * ξ)) :=
          mul_le_mul_of_nonneg_left (hdu_top ξ) (Real.exp_pos _).le
      _ = Real.exp (cStar * ξ) * Real.exp (-A * ξ) * C := by ring
  have hint1 : Integrable (fun ξ ↦ Real.exp (cStar * ξ) * deriv uStar ξ) :=
    integrableOn_univ.mp (Iic_union_Ioi (a := (0 : ℝ)) ▸ hint_bot.union hint_top)
  have hint2 : Integrable (fun ξ ↦ Real.exp (cStar * ξ) * (deriv uStar ξ) ^ 2) := by
    refine (hint1.const_mul C).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((hf.1.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).continuous_deriv_one.pow 2)
        ).aestronglyMeasurable
    · filter_upwards with ξ
      have hpos : 0 < Real.exp (cStar * ξ) * (deriv uStar ξ) ^ 2 :=
        mul_pos (Real.exp_pos _) (sq_pos_of_pos (hf.2.2 ξ).2.2.2)
      rw [Real.norm_eq_abs, abs_of_pos hpos, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs, abs_of_pos (hf.2.2 ξ).2.2.2] using hdu_le_C ξ)
        (mul_pos (Real.exp_pos _) (hf.2.2 ξ).2.2.2).le |>.trans_eq (by ring)
  have hint3 : Integrable (fun ξ ↦ partialV (mkF μ₁ μ₂) (uStar ξ) vStar *
      Real.exp (cStar * ξ) * deriv uStar ξ) := by
    have hcont3 : Continuous (fun ξ ↦ partialV (mkF μ₁ μ₂) (uStar ξ) vStar *
        Real.exp (cStar * ξ) * deriv uStar ξ) := by
      rw [show (fun ξ ↦ partialV (mkF μ₁ μ₂) (uStar ξ) vStar *
          Real.exp (cStar * ξ) * deriv uStar ξ) =
          fun ξ ↦ (uStar ξ ^ 2 * (1 - μ₂ * uStar ξ)) *
            (Real.exp (cStar * ξ) * deriv uStar ξ) from funext fun ξ ↦ by
        rw [partialV_mkF]; ring]
      exact (((hf.1.continuous.pow 2).mul (continuous_const.sub (continuous_const.mul
        hf.1.continuous))).mul hf_cont)
    refine (hint1.const_mul (uPlus ^ 2)).mono' hcont3.aestronglyMeasurable ?_
    filter_upwards with ξ
    obtain ⟨hu0, huP, hu_inv, hd_pos⟩ := hf.2.2 ξ
    have hpv : partialV (mkF μ₁ μ₂) (uStar ξ) vStar = uStar ξ ^ 2 * (1 - μ₂ * uStar ξ) :=
      partialV_mkF μ₁ μ₂ (uStar ξ) vStar
    have hle : uStar ξ ^ 2 * (1 - μ₂ * uStar ξ) ≤ uPlus ^ 2 := by
      have h1_lt : 1 - μ₂ * uStar ξ < 1 := by nlinarith
      have h1_pos : 0 < 1 - μ₂ * uStar ξ := by
        have : μ₂ * uStar ξ < 1 := by
          calc μ₂ * uStar ξ < μ₂ * (1 / μ₂) := mul_lt_mul_of_pos_left hu_inv hμ₂
            _ = 1 := by field_simp
        linarith
      nlinarith [sq_pos_of_pos hu0, show uStar ξ ^ 2 ≤ uPlus ^ 2 by nlinarith]
    have hpos3 : 0 < partialV (mkF μ₁ μ₂) (uStar ξ) vStar * Real.exp (cStar * ξ) *
        deriv uStar ξ := by
      rw [hpv]
      have h1_pos : 0 < 1 - μ₂ * uStar ξ := by
        have : μ₂ * uStar ξ < 1 := (lt_div_iff₀' hμ₂).mp hu_inv
        linarith
      exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos hu0) h1_pos) (Real.exp_pos _)) hd_pos
    rw [Real.norm_eq_abs, abs_of_pos hpos3, hpv, mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (mul_pos (Real.exp_pos _) hd_pos).le
  exact ⟨hint1, hint2, hint3⟩

/-- Strict positivity `F_* > 0` along the Klausmeier fast heteroclinic `mkFastWave` for every
`v_* > 4 μ₁ μ₂`. -/
theorem mk_fastIntegralFStar_pos {μ₁ μ₂ vStar : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hv : 4 * μ₁ * μ₂ < vStar) :
    0 < fastIntegralFStar (mkF μ₁ μ₂) vStar (mkFastWaveSpeed μ₁ μ₂ vStar)
      (mkFastWave μ₁ μ₂ vStar) := by
  have hf := mkFastWave_isFastHeteroclinicOrbit hμ₁ hμ₂ hv
  have hi := mkFastWave_integrable hμ₁ hμ₂ hv
  set uStar := mkFastWave μ₁ μ₂ vStar
  set cStar := mkFastWaveSpeed μ₁ μ₂ vStar
  have hcont : Continuous (fun ξ ↦ partialV (mkF μ₁ μ₂) (uStar ξ) vStar *
      Real.exp (cStar * ξ) * deriv uStar ξ) := by
    rw [show (fun ξ ↦ partialV (mkF μ₁ μ₂) (uStar ξ) vStar *
        Real.exp (cStar * ξ) * deriv uStar ξ) =
        fun ξ ↦ (uStar ξ ^ 2 * (1 - μ₂ * uStar ξ)) *
          Real.exp (cStar * ξ) * deriv uStar ξ from funext fun ξ ↦ by rw [partialV_mkF]]
    exact (((hf.1.continuous.pow 2).mul (continuous_const.sub (continuous_const.mul
      hf.1.continuous))).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      (hf.1.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).continuous_deriv_one
  have hpos : ∀ ξ : ℝ, 0 < partialV (mkF μ₁ μ₂) (uStar ξ) vStar *
      Real.exp (cStar * ξ) * deriv uStar ξ := fun ξ ↦ by
    obtain ⟨hu0, _, hu_inv, hd_pos⟩ := hf.2.2 ξ
    rw [partialV_mkF]
    have h1_pos : 0 < 1 - μ₂ * uStar ξ := by
      have : μ₂ * uStar ξ < 1 := (lt_div_iff₀' hμ₂).mp hu_inv
      linarith
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos hu0) h1_pos) (Real.exp_pos _)) hd_pos
  rw [fastIntegralFStar_def]
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hi.2.2
    (fun ξ ↦ (hpos ξ).le) (hpos 0).ne'

/-- Exact formula `G_* = -v_* (U_F^+(v_*))^2 < 0` and nondegeneracy across the fast jump
for every `v_* > 4 μ₁ μ₂`. -/
theorem mk_fastJumpGStar_neg {μ₁ μ₂ μ₃ vStar : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hv : 4 * μ₁ * μ₂ < vStar) :
    fastJumpGStar (mkG μ₃) vStar 0 (mkUBranchPlus μ₁ μ₂ vStar) =
        -vStar * (mkUBranchPlus μ₁ μ₂ vStar) ^ 2 ∧
      fastJumpGStar (mkG μ₃) vStar 0 (mkUBranchPlus μ₁ μ₂ vStar) < 0 ∧
      IsNondegenerateJump (mkG μ₃) vStar 0 (mkUBranchPlus μ₁ μ₂ vStar) := by
  have hb := mkUBranch_bounds hμ₁ hμ₂ hv
  have hv_pos : 0 < vStar := lt_trans (by positivity) hv
  have hu_pos : 0 < mkUBranchPlus μ₁ μ₂ vStar := lt_trans (by positivity) hb.2.2.1
  have heq : fastJumpGStar (mkG μ₃) vStar 0 (mkUBranchPlus μ₁ μ₂ vStar) =
      -vStar * (mkUBranchPlus μ₁ μ₂ vStar) ^ 2 := by
    simp only [fastJumpGStar_def, mkG_apply]; ring
  have hneg : fastJumpGStar (mkG μ₃) vStar 0 (mkUBranchPlus μ₁ μ₂ vStar) < 0 := by
    rw [heq]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hv_pos) (sq_pos_of_pos hu_pos)
  exact ⟨heq, hneg, (isNondegenerateJump_iff ..).mpr hneg.ne⟩

/-- Complete three-regime long-wavelength stability summary for the modified Klausmeier model:
whenever `4 μ₁ μ₂ < v_*`, the weak-advection leading coefficient is strictly positive (unstable),
the intermediate-regime constant `M > 0` produces a sign change from instability to stability at
`ν_crit(δ) = M^{1/3} δ^{-4/3}` (log-log slope `-4/3`), and strong advection yields universal
stability `λ_{c,2} = -1 + O(ε / r)`. -/
theorem mk_weak_intermediate_strong_criteria {μ₁ μ₂ μ₃ vStar rBar : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hv : 4 * μ₁ * μ₂ < vStar) (vMin vPlus : ℝ → ℝ)
    (hS : 0 < slowWeightedEnergy rBar vMin vPlus)
    (hI : 0 < ∫ τ in Iic 0, Real.exp τ * (mkG μ₃ (0, vMin τ)) ^ 2) :
    let uPlus := mkUBranchPlus μ₁ μ₂ vStar
    let uStar := mkFastWave μ₁ μ₂ vStar
    let cStar := mkFastWaveSpeed μ₁ μ₂ vStar
    let W := weakLeadingCoeff (mkF μ₁ μ₂) (mkG μ₃) vStar cStar 0 uPlus rBar uStar vMin vPlus
    let M := intermediateConstM (mkF μ₁ μ₂) (mkG μ₃) vStar cStar 0 uPlus (fun _ ↦ 0) uStar vMin
    0 < fastNormIntegral cStar uStar ∧
      0 < W ∧ Real.sign W = 1 ∧
      0 < M ∧ Real.sign M = 1 ∧
      (∀ {δ ν : ℝ}, 0 < δ → 0 < ν → 0 < criticalAdvectionScaling M δ ∧
        (0 < intermediateLeadingLambdaC2 M δ ν ↔ ν < criticalAdvectionScaling M δ) ∧
        (intermediateLeadingLambdaC2 M δ ν = 0 ↔ ν = criticalAdvectionScaling M δ) ∧
        (intermediateLeadingLambdaC2 M δ ν < 0 ↔ criticalAdvectionScaling M δ < ν) ∧
        (∀ s : ℝ, deriv (fun t ↦ Real.log (criticalAdvectionScaling M (Real.exp t))) s =
          -(4 : ℝ) / 3)) ∧
      (∀ (δ αStar : ℝ) (v_h : ℝ → ℝ), αStar ≠ 0 →
        lambdaC2 δ uStar v_h (fun ξ ↦ αStar * fastAdjointKernel cStar uStar ξ) (fun _ ↦ 0) =
          -1 ∧
        Real.sign (lambdaC2 δ uStar v_h
          (fun ξ ↦ αStar * fastAdjointKernel cStar uStar ξ) (fun _ ↦ 0)) = -1) := by
  have hf := mkFastWave_isFastHeteroclinicOrbit hμ₁ hμ₂ hv
  have hi := mkFastWave_integrable hμ₁ hμ₂ hv
  have hF_pos := mk_fastIntegralFStar_pos hμ₁ hμ₂ hv
  obtain ⟨_, hG_neg, hG_nd⟩ := mk_fastJumpGStar_neg (μ₃ := μ₃) hμ₁ hμ₂ hv
  set uPlus := mkUBranchPlus μ₁ μ₂ vStar
  set uStar := mkFastWave μ₁ μ₂ vStar
  set cStar := mkFastWaveSpeed μ₁ μ₂ vStar
  have hN : 0 < fastNormIntegral cStar uStar :=
    fastNormIntegral_pos (hf.1.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).continuous_deriv_one
      ⟨0, (hf.2.2 0).2.2.2.ne'⟩ hi.2.1
  have hW_sign : Real.sign (weakLeadingCoeff (mkF μ₁ μ₂) (mkG μ₃) vStar cStar 0 uPlus
      rBar uStar vMin vPlus) = 1 := by
    rw [sign_weakLeadingCoeff (F := mkF μ₁ μ₂) (G := mkG μ₃) (vStar := vStar) (cStar := cStar)
      (uMin := 0) (uPlus := uPlus) (rBar := rBar) (uStar := uStar) (vMin := vMin)
      (vPlus := vPlus) hN hS hG_nd, Real.sign_of_pos hF_pos, Real.sign_of_neg hG_neg]
    norm_num
  have hW_pos : 0 < weakLeadingCoeff (mkF μ₁ μ₂) (mkG μ₃) vStar cStar 0 uPlus
      rBar uStar vMin vPlus := by
    rw [weakLeadingCoeff_def]
    exact mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg hF_pos hG_neg)) (div_pos hS hN)
  have hM_sign : Real.sign (intermediateConstM (mkF μ₁ μ₂) (mkG μ₃) vStar cStar 0 uPlus
      (fun _ ↦ 0) uStar vMin) = 1 := by
    rw [sign_intermediateConstM (F := mkF μ₁ μ₂) (G := mkG μ₃) (vStar := vStar) (cStar := cStar)
      (uMin := 0) (uPlus := uPlus) (fMin := fun _ ↦ 0) (uStar := uStar) (vMin := vMin)
      hN hI hG_nd, Real.sign_of_pos hF_pos, Real.sign_of_neg hG_neg]
    norm_num
  have hM_pos : 0 < intermediateConstM (mkF μ₁ μ₂) (mkG μ₃) vStar cStar 0 uPlus
      (fun _ ↦ 0) uStar vMin := by
    rw [intermediateConstM_def]
    exact mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg hF_pos hG_neg)) (div_pos hI hN)
  refine ⟨hN, hW_pos, hW_sign, hM_pos, hM_sign,
    fun {δ ν} hδ hν ↦ intermediateLeadingLambdaC2_sign_change hM_pos hδ hν,
    fun δ αStar v_h hα ↦ lambdaC2_strong_leading_eq_neg_one δ v_h hα hN⟩

/-- Exact evaluation of the intermediate-regime slow integral along `mkStrongSlowOrbit`:
`∫ τ in (-∞, 0], exp(τ) * G(0, v^-(τ))² dτ = (μ₃ - V^+)² / 3 > 0` whenever `V^+ < μ₃`. -/
theorem mkStrongSlowOrbit_intermediate_integral_pos {μ₃ VPlus : ℝ} (hV : VPlus < μ₃) :
    (∫ τ in Iic (0 : ℝ), Real.exp τ * (mkG μ₃ (0, mkStrongSlowOrbit μ₃ VPlus τ)) ^ 2) =
        (μ₃ - VPlus) ^ 2 / 3 ∧
      0 < ∫ τ in Iic (0 : ℝ), Real.exp τ * (mkG μ₃ (0, mkStrongSlowOrbit μ₃ VPlus τ)) ^ 2 := by
  have heq : (∫ τ in Iic (0 : ℝ),
        Real.exp τ * (mkG μ₃ (0, mkStrongSlowOrbit μ₃ VPlus τ)) ^ 2) = (μ₃ - VPlus) ^ 2 / 3 := by
    rw [setIntegral_congr_fun measurableSet_Iic fun τ _ ↦ show
        Real.exp τ * (mkG μ₃ (0, mkStrongSlowOrbit μ₃ VPlus τ)) ^ 2 =
          (μ₃ - VPlus) ^ 2 * Real.exp (3 * τ) by
        simp only [mkG_apply, mkStrongSlowOrbit_apply]
        rw [show (3 : ℝ) * τ = τ + τ + τ by ring, Real.exp_add, Real.exp_add]; ring,
      integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 3) 0]
    simp [div_eq_mul_inv]
  have hpos : 0 < (μ₃ - VPlus) ^ 2 / 3 := by
    have hsub : 0 < μ₃ - VPlus := sub_pos.mpr hV
    positivity
  exact ⟨heq, heq ▸ hpos⟩

/-- Concrete intermediate- and strong-advection stability criteria for the modified Klausmeier
model evaluated on the explicit slow orbit `mkStrongSlowOrbit μ₃ V^+` (with no abstract integral
positivity hypothesis): `M > 0`, `Real.sign M = 1`, `-4/3` sign change across
`criticalAdvectionScaling M δ`, and universal strong-advection stability `λ_{c,2} = -1`. -/
theorem mk_strongSlow_criteria {μ₁ μ₂ μ₃ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hstab : 4 * μ₂ + 1 / μ₂ < μ₃ / μ₁) :
    let VPlus := mkVEquil μ₃ (mkUEquilPlus μ₁ μ₂ μ₃)
    let uPlus := mkUBranchPlus μ₁ μ₂ VPlus
    let uStar := mkFastWave μ₁ μ₂ VPlus
    let cStar := mkFastWaveSpeed μ₁ μ₂ VPlus
    let vMin := mkStrongSlowOrbit μ₃ VPlus
    let M := intermediateConstM (mkF μ₁ μ₂) (mkG μ₃) VPlus cStar 0 uPlus (fun _ ↦ 0) uStar vMin
    0 < fastNormIntegral cStar uStar ∧
      0 < M ∧ Real.sign M = 1 ∧
      (∀ {δ ν : ℝ}, 0 < δ → 0 < ν → 0 < criticalAdvectionScaling M δ ∧
        (0 < intermediateLeadingLambdaC2 M δ ν ↔ ν < criticalAdvectionScaling M δ) ∧
        (intermediateLeadingLambdaC2 M δ ν = 0 ↔ ν = criticalAdvectionScaling M δ) ∧
        (intermediateLeadingLambdaC2 M δ ν < 0 ↔ criticalAdvectionScaling M δ < ν) ∧
        (∀ s : ℝ, deriv (fun t ↦ Real.log (criticalAdvectionScaling M (Real.exp t))) s =
          -(4 : ℝ) / 3)) ∧
      (∀ (δ αStar : ℝ) (v_h : ℝ → ℝ), αStar ≠ 0 →
        lambdaC2 δ uStar v_h (fun ξ ↦ αStar * fastAdjointKernel cStar uStar ξ) (fun _ ↦ 0) =
          -1 ∧
        Real.sign (lambdaC2 δ uStar v_h
          (fun ξ ↦ αStar * fastAdjointKernel cStar uStar ξ) (fun _ ↦ 0)) = -1) := by
  have hb := mk_bistability_and_nullclines hμ₁ hμ₂ hμ₃ hstab
  set VPlus := mkVEquil μ₃ (mkUEquilPlus μ₁ μ₂ μ₃)
  have hI := (mkStrongSlowOrbit_intermediate_integral_pos hb.2.2.1).2
  have hf := mkFastWave_isFastHeteroclinicOrbit hμ₁ hμ₂ hb.2.1
  have hi := mkFastWave_integrable hμ₁ hμ₂ hb.2.1
  have hF_pos := mk_fastIntegralFStar_pos hμ₁ hμ₂ hb.2.1
  obtain ⟨_, hG_neg, hG_nd⟩ := mk_fastJumpGStar_neg (μ₃ := μ₃) hμ₁ hμ₂ hb.2.1
  set uPlus := mkUBranchPlus μ₁ μ₂ VPlus
  set uStar := mkFastWave μ₁ μ₂ VPlus
  set cStar := mkFastWaveSpeed μ₁ μ₂ VPlus
  set vMin := mkStrongSlowOrbit μ₃ VPlus
  have hN : 0 < fastNormIntegral cStar uStar :=
    fastNormIntegral_pos (hf.1.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).continuous_deriv_one
      ⟨0, (hf.2.2 0).2.2.2.ne'⟩ hi.2.1
  have hM_sign : Real.sign (intermediateConstM (mkF μ₁ μ₂) (mkG μ₃) VPlus cStar 0 uPlus
      (fun _ ↦ 0) uStar vMin) = 1 := by
    rw [sign_intermediateConstM (F := mkF μ₁ μ₂) (G := mkG μ₃) (vStar := VPlus) (cStar := cStar)
      (uMin := 0) (uPlus := uPlus) (fMin := fun _ ↦ 0) (uStar := uStar) (vMin := vMin)
      hN hI hG_nd, Real.sign_of_pos hF_pos, Real.sign_of_neg hG_neg]
    norm_num
  have hM_pos : 0 < intermediateConstM (mkF μ₁ μ₂) (mkG μ₃) VPlus cStar 0 uPlus
      (fun _ ↦ 0) uStar vMin := by
    rw [intermediateConstM_def]
    exact mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg hF_pos hG_neg)) (div_pos hI hN)
  exact ⟨hN, hM_pos, hM_sign,
    fun {δ ν} hδ hν ↦ intermediateLeadingLambdaC2_sign_change hM_pos hδ hν,
    fun δ αStar v_h hα ↦ lambdaC2_strong_leading_eq_neg_one δ v_h hα hN⟩

/-- Verification that the two numerical continuation parameter sets in Section 5 and Section 6,
`μ = (0.1, 0.1, 2.0)` and `μ = (1.2, 1.0, 6.2)`, both satisfy the bistability threshold
`μ₃ / μ₁ > 4 μ₂ + 1 / μ₂`, strong-advection slow existence, fast heteroclinic jump at `v_* = V^+`,
`F_* > 0`, `G_* < 0`, and `M > 0` on the explicit slow orbit `mkStrongSlowOrbit μ₃ V^+`. -/
theorem mk_benchmark_parameters :
    (let μ₁ := (1 / 10 : ℝ); let μ₂ := (1 / 10 : ℝ); let μ₃ := (2 : ℝ)
     let VPlus := mkVEquil μ₃ (mkUEquilPlus μ₁ μ₂ μ₃)
     4 * μ₂ + 1 / μ₂ < μ₃ / μ₁ ∧
       IsBistableNullclineBranches (mkF μ₁ μ₂) (mkG μ₃) 0 μ₃
         (mkUEquilPlus μ₁ μ₂ μ₃) VPlus (fun _ ↦ 0) (mkUBranchPlus μ₁ μ₂) univ
         (Ioi (4 * μ₁ * μ₂)) ∧
       IsStrongAdvectionExistence (mkG μ₃) μ₃ VPlus (fun _ ↦ 0) univ ∧
       0 < fastIntegralFStar (mkF μ₁ μ₂) VPlus (mkFastWaveSpeed μ₁ μ₂ VPlus)
         (mkFastWave μ₁ μ₂ VPlus) ∧
       fastJumpGStar (mkG μ₃) VPlus 0 (mkUBranchPlus μ₁ μ₂ VPlus) < 0 ∧
       0 < intermediateConstM (mkF μ₁ μ₂) (mkG μ₃) VPlus (mkFastWaveSpeed μ₁ μ₂ VPlus) 0
         (mkUBranchPlus μ₁ μ₂ VPlus) (fun _ ↦ 0) (mkFastWave μ₁ μ₂ VPlus)
         (mkStrongSlowOrbit μ₃ VPlus)) ∧
    (let μ₁ := (6 / 5 : ℝ); let μ₂ := (1 : ℝ); let μ₃ := (31 / 5 : ℝ)
     let VPlus := mkVEquil μ₃ (mkUEquilPlus μ₁ μ₂ μ₃)
     4 * μ₂ + 1 / μ₂ < μ₃ / μ₁ ∧
       IsBistableNullclineBranches (mkF μ₁ μ₂) (mkG μ₃) 0 μ₃
         (mkUEquilPlus μ₁ μ₂ μ₃) VPlus (fun _ ↦ 0) (mkUBranchPlus μ₁ μ₂) univ
         (Ioi (4 * μ₁ * μ₂)) ∧
       IsStrongAdvectionExistence (mkG μ₃) μ₃ VPlus (fun _ ↦ 0) univ ∧
       0 < fastIntegralFStar (mkF μ₁ μ₂) VPlus (mkFastWaveSpeed μ₁ μ₂ VPlus)
         (mkFastWave μ₁ μ₂ VPlus) ∧
       fastJumpGStar (mkG μ₃) VPlus 0 (mkUBranchPlus μ₁ μ₂ VPlus) < 0 ∧
       0 < intermediateConstM (mkF μ₁ μ₂) (mkG μ₃) VPlus (mkFastWaveSpeed μ₁ μ₂ VPlus) 0
         (mkUBranchPlus μ₁ μ₂ VPlus) (fun _ ↦ 0) (mkFastWave μ₁ μ₂ VPlus)
         (mkStrongSlowOrbit μ₃ VPlus)) := by
  have check_param : ∀ {μ₁ μ₂ μ₃ : ℝ}, 0 < μ₁ → 0 < μ₂ → 0 < μ₃ →
      4 * μ₂ + 1 / μ₂ < μ₃ / μ₁ →
      let VPlus := mkVEquil μ₃ (mkUEquilPlus μ₁ μ₂ μ₃)
      4 * μ₂ + 1 / μ₂ < μ₃ / μ₁ ∧
        IsBistableNullclineBranches (mkF μ₁ μ₂) (mkG μ₃) 0 μ₃
          (mkUEquilPlus μ₁ μ₂ μ₃) VPlus (fun _ ↦ 0)
          (mkUBranchPlus μ₁ μ₂) univ (Ioi (4 * μ₁ * μ₂)) ∧
        IsStrongAdvectionExistence (mkG μ₃) μ₃ VPlus (fun _ ↦ 0) univ ∧
        0 < fastIntegralFStar (mkF μ₁ μ₂) VPlus
          (mkFastWaveSpeed μ₁ μ₂ VPlus) (mkFastWave μ₁ μ₂ VPlus) ∧
        fastJumpGStar (mkG μ₃) VPlus 0 (mkUBranchPlus μ₁ μ₂ VPlus) < 0 ∧
        0 < intermediateConstM (mkF μ₁ μ₂) (mkG μ₃) VPlus (mkFastWaveSpeed μ₁ μ₂ VPlus) 0
          (mkUBranchPlus μ₁ μ₂ VPlus) (fun _ ↦ 0) (mkFastWave μ₁ μ₂ VPlus)
          (mkStrongSlowOrbit μ₃ VPlus) := by
    intro μ₁ μ₂ μ₃ h1 h2 h3 hst
    have hb := mk_bistability_and_nullclines h1 h2 h3 hst
    have hc := mk_strongSlow_criteria h1 h2 h3 hst
    exact ⟨hst, hb.2.2.2.2.2.1, mk_isStrongAdvectionExistence h1 h2 h3 hst,
      mk_fastIntegralFStar_pos h1 h2 hb.2.1, (mk_fastJumpGStar_neg h1 h2 hb.2.1).2.1, hc.2.1⟩
  exact ⟨check_param (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    check_param (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Counterexample for the typographical expression `u_*(ξ)^2 (1 - u_*(ξ) / μ₂)` in
`main.tex:811`: for `μ = (0.1, 0.1, 2.0)` and `v_* = 1 > 4 μ₁ μ₂ = 0.04`, at `ξ = 0` one has
`u_*(0) > 2.5 > μ₂ = 0.1`, so `u_*(0)^2 (1 - u_*(0) / μ₂) < 0`, whereas the true integrand
`F_v(u_*(ξ), v_*) exp(c_* ξ) = u_*(ξ)^2 (1 - μ₂ u_*(ξ)) exp(c_* ξ)` is strictly positive for all
`ξ : ℝ`. -/
theorem errata_mk_fv_factor_counterexample :
    let μ₁ := (1 / 10 : ℝ); let μ₂ := (1 / 10 : ℝ); let vStar := (1 : ℝ)
    let uStar := mkFastWave μ₁ μ₂ vStar
    let cStar := mkFastWaveSpeed μ₁ μ₂ vStar
    4 * μ₁ * μ₂ < vStar ∧
      uStar 0 ^ 2 * (1 - uStar 0 / μ₂) < 0 ∧
      ∀ ξ : ℝ, 0 < partialV (mkF μ₁ μ₂) (uStar ξ) vStar * Real.exp (cStar * ξ) := by
  have h4 : 4 * (1 / 10 : ℝ) * (1 / 10 : ℝ) < (1 : ℝ) := by norm_num
  have hb := mkUBranch_bounds (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) h4
  have hf := mkFastWave_isFastHeteroclinicOrbit (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) h4
  have hu0 : (5 / 2 : ℝ) < mkFastWave (1 / 10) (1 / 10) 1 0 := by
    rw [mkFastWave_def]; dsimp only; rw [mul_zero, ODE.huxleyWave_zero]
    have hgt5 : (5 : ℝ) < mkUBranchPlus (1 / 10) (1 / 10) 1 := by
      linarith [hb.2.2.1]
    linarith
  have hneg : mkFastWave (1 / 10) (1 / 10) 1 0 ^ 2 *
      (1 - mkFastWave (1 / 10) (1 / 10) 1 0 / (1 / 10)) < 0 := by
    have hsub : 1 - mkFastWave (1 / 10) (1 / 10) 1 0 / (1 / 10) < 0 := by linarith
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith)) hsub
  refine ⟨h4, hneg, fun ξ ↦ ?_⟩
  obtain ⟨hu_pos, _, hu_inv, _⟩ := hf.2.2 ξ
  rw [partialV_mkF]
  have h1_pos : 0 < 1 - (1 / 10 : ℝ) * mkFastWave (1 / 10) (1 / 10) 1 ξ := by
    have : (1 / 10 : ℝ) * mkFastWave (1 / 10) (1 / 10) 1 ξ < 1 :=
      (lt_div_iff₀' (by norm_num : (0 : ℝ) < 1 / 10)).mp hu_inv
    linarith
  exact mul_pos (mul_pos (sq_pos_of_pos hu_pos) h1_pos) (Real.exp_pos _)

end Papers.arxiv_2310_13846
