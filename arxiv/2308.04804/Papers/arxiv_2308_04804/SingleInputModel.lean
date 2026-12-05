

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from Yevgeniia Yevgenieva et al. (https://arxiv.org/abs/2308.04804v1); copyright (c)
   2023 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2308_04804/README.md.
-/

public import Papers.arxiv_2308_04804.Kernels
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2308_04804.QuantileSlicing
import Papers.arxiv_2308_04804.WeakCharacteristic
/-!
# Constant-Velocity Single-Input Plug Flow Reactor Optimal Control
Formalizes the constant-velocity isothermal plug flow reactor (PFR) optimal control problem of
Section `\ref{PFR}` of `arXiv:2308.04804` (`main.tex`).
## Main declarations
* `PlugFlowReactor.pfrSol1_zero_eq`, `PlugFlowReactor.pfrSol1_classical_pde`: boundary and
  classical `C¹` PDE verification (`\eqref{eq1}`–`\eqref{bound1}`).
* `PlugFlowReactor.IsAdmissibleCtrl` (`_def`, `_iff`, `isAdmissibleCtrl_const`): admissible
  periodic controls `\mathcal{U}_\tau` (`\eqref{isoperim1}`).
* `PlugFlowReactor.pfrSol1_weak_eq_zero`, `PlugFlowReactor.erratum_ii1_printed_sign_disproof`,
  `PlugFlowReactor.extinct_sol1_sublinear_disproof`: sign-repaired weak identity (`\eqref{ii1}`),
  printed-sign counterexample, and sublinear extinction sharpness.
* `PlugFlowReactor.cost1` (`_def`, `_apply`), `PlugFlowReactor.cost1_one_eq`,
  `PlugFlowReactor.cost1_ne_one_eq_phiFn`, `PlugFlowReactor.cost1_ne_one_eq_phiFn_Ico`:
  outlet cost functional (`\eqref{cost1}`, `\eqref{cost1*}`).
* `PlugFlowReactor.InClassAC` (`_def`, `_iff`), `PlugFlowReactor.bangCtrl` (`_def`, `_apply`),
  `PlugFlowReactor.IsBangBangCtrl` (`_def`, `_iff`), `PlugFlowReactor.isAdmissibleCtrl_bangCtrl`,
  `PlugFlowReactor.cost1_bangCtrl_eq`, `PlugFlowReactor.sinusoidalCtrl` (`_def`, `_apply`),
  `PlugFlowReactor.sinusoidalCtrl_mem_isAdmissibleCtrl`,
  `PlugFlowReactor.sinusoidalCtrl_mem_inClassAC`: Definition `\ref{def3}`, bang-bang controls
  `\eqref{bang1}`, and sinusoidal example.
* `PlugFlowReactor.lem1_bang_le_inClassAC`, `PlugFlowReactor.lem2_admissible_mem_inClassAC`,
  `PlugFlowReactor.th1_part1`, `PlugFlowReactor.erratum_th1_one_proof_tau_disproof`,
  `PlugFlowReactor.th1_part2`, `PlugFlowReactor.th1_part2_strict`,
  `PlugFlowReactor.erratum_th1_part2_jensen_steady_disproof`,
  `PlugFlowReactor.th1_part3`, `PlugFlowReactor.th1_part3_lt_steady`,
  `PlugFlowReactor.oneSwitchCtrl` (`_def`, `_apply`, `_mem_isBangBangCtrl`),
  `PlugFlowReactor.th1_non_unique_optimal_one_switch`,
  `PlugFlowReactor.exists_th1_part2_witness`, `PlugFlowReactor.exists_th1_part3_witness`:
  Lemmas `\ref{lem1}`–`\ref{lem2}`, Theorem `\ref{th1}`, Remark `\ref{freq1}`, and non-vacuity.
## Source correspondence

Formalizes Section `\ref{PFR}` of `main.tex`
(`arXiv:2308.04804`, lines 95–323):
- `\eqref{eq1}`, `\eqref{bound1}`, `\eqref{solution1}`–`\eqref{solution11}`:
  `pfrSol1_zero_eq`, `pfrSol1_classical_pde`.
- Definition of `\mathcal{U}_\tau` (`\eqref{isoperim1}`, L121–128):
  `IsAdmissibleCtrl`, `isAdmissibleCtrl_const`.
- `\eqref{ii1}` (L130–134, sign-corrected) & non-extinction:
  `pfrSol1_weak_eq_zero`, `erratum_ii1_printed_sign_disproof`, `extinct_sol1_sublinear_disproof`.
- Problem `\ref{prob1}` (`\eqref{cost1}`, `\eqref{cost1*}`):
  `cost1`, `cost1_one_eq`, `cost1_ne_one_eq_phiFn`, `cost1_ne_one_eq_phiFn_Ico`.
- Definition `\ref{def3}` and sinusoidal example (L191–212):
  `InClassAC`, `bangCtrl`, `IsBangBangCtrl`, `isAdmissibleCtrl_bangCtrl`, `cost1_bangCtrl_eq`,
  `sinusoidalCtrl`, `sinusoidalCtrl_mem_isAdmissibleCtrl`, `sinusoidalCtrl_mem_inClassAC`.
- Lemma `\ref{lem1}`: `lem1_bang_le_inClassAC`.
- Lemma `\ref{lem2}`: `lem2_admissible_mem_inClassAC`.
- Theorem `\ref{th1}` (Parts 1–3): `th1_part1`, `th1_part2`, `th1_part2_strict`,
  `erratum_th1_part2_jensen_steady_disproof`, `th1_part3`, `th1_part3_lt_steady`,
  `erratum_th1_one_proof_tau_disproof`, `exists_th1_part2_witness`, `exists_th1_part3_witness`.
- Remark `\ref{freq1}`: `oneSwitchCtrl`, `oneSwitchCtrl_mem_isBangBangCtrl`,
  `th1_non_unique_optimal_one_switch`.

-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff ENNReal

namespace Papers.arxiv_2308_04804.PlugFlowReactor

/-! ### 1. Classical `C¹` PDE Verification -/

section ClassicalPDE

private lemma pfrSol1_base_pos {L v k n cMin : ℝ} {c₀ : ℝ → ℝ}
    (hv : 0 < v) (hk : 0 ≤ k) (hcMin : 0 < cMin) (hc₀ : ∀ t, cMin ≤ c₀ t)
    (hnne : n ≠ 1) (hne : NonExtinct L v k n cMin) {x : ℝ} (hx : x ∈ Icc 0 L) (t : ℝ) :
    0 < c₀ (t - x / v) ^ (-(n - 1)) + k * (n - 1) / v * x := by
  have hcx : 0 < c₀ (t - x / v) := hcMin.trans_le (hc₀ _)
  rcases hnne.lt_or_gt with hn_lt | hn_gt
  · have h1n : 0 < 1 - n := sub_pos.2 hn_lt
    rw [nonExtinct_iff, or_iff_right (not_lt.2 hn_lt.le)] at hne
    have hrpow := Real.rpow_le_rpow hcMin.le (hc₀ (t - x / v)) h1n.le
    have hkx : k * (1 - n) / v * x ≤ k * L * (1 - n) / v := by
      have hdiv := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hk h1n.le)) hv.le
      linarith [show k * (1 - n) / v * x = k * (1 - n) * x / v by ring,
        show k * (1 - n) * L / v = k * L * (1 - n) / v by ring]
    rw [show -(n - 1) = 1 - n by ring,
      show k * (n - 1) / v * x = -(k * (1 - n) / v * x) by ring]
    linarith
  · have h1 : 0 < c₀ (t - x / v) ^ (-(n - 1)) := Real.rpow_pos_of_pos hcx _
    have h2 : 0 ≤ k * (n - 1) / v * x :=
      mul_nonneg (div_nonneg (mul_nonneg hk (sub_pos.2 hn_gt).le) hv.le) hx.1
    linarith

/-- Boundary verification `C_A(0, t) = C_{A₀}(t)` for `pfrSol1`
(assuming `0 < c₀ t` when `n ≠ 1`). -/
theorem pfrSol1_zero_eq (v k n : ℝ) (c₀ : ℝ → ℝ) (t : ℝ) (hc₀ : n ≠ 1 → 0 < c₀ t) :
    pfrSol1 v k n c₀ 0 t = c₀ t := by
  by_cases hn : n = 1
  · subst hn; simp
  · rw [pfrSol1_ne_one v k hn, zero_div, sub_zero, mul_zero, add_zero,
      ← Real.rpow_mul (hc₀ hn).le]
    rw [show -(n - 1) * -((n - 1)⁻¹) = 1 by field_simp [sub_ne_zero.2 hn], Real.rpow_one]

/-- Classical `C¹` PDE verification: when `c₀` is `C¹` and bounded below by `cMin > 0`,
`v > 0`, `k ≥ 0`, and either `n = 1` or `NonExtinct L v k n cMin`, `pfrSol1 v k n c₀` is
differentiable in `t` and `x` on `[0, L] × ℝ` and solves `∂_t C + v ∂_x C = -k C^n`. -/
theorem pfrSol1_classical_pde {L v k n cMin : ℝ} {c₀ : ℝ → ℝ}
    (hv : 0 < v) (hk : 0 ≤ k) (hcMin : 0 < cMin) (hc₀_ge : ∀ t, cMin ≤ c₀ t)
    (hc₀_cd : ContDiff ℝ 1 c₀) (hn : n = 1 ∨ NonExtinct L v k n cMin)
    {x : ℝ} (hx : x ∈ Icc 0 L) (t : ℝ) :
    HasDerivAt (fun s ↦ pfrSol1 v k n c₀ x s) (deriv (fun s ↦ pfrSol1 v k n c₀ x s) t) t ∧
    HasDerivAt (fun y ↦ pfrSol1 v k n c₀ y t) (deriv (fun y ↦ pfrSol1 v k n c₀ y t) x) x ∧
    deriv (fun s ↦ pfrSol1 v k n c₀ x s) t + v * deriv (fun y ↦ pfrSol1 v k n c₀ y t) x =
      -k * pfrSol1 v k n c₀ x t ^ n := by
  let s : ℝ := t - x / v
  have hs_deriv : HasDerivAt c₀ (deriv c₀ s) s :=
    (hc₀_cd.differentiable one_ne_zero s).hasDerivAt
  have hc_t : HasDerivAt (fun τ ↦ c₀ (τ - x / v)) (deriv c₀ s) t :=
    (hs_deriv.comp t ((hasDerivAt_id t).sub_const (x / v))).congr_deriv (mul_one _)
  have hc_x : HasDerivAt (fun y ↦ c₀ (t - y / v)) (deriv c₀ s * (-v⁻¹)) x := by
    have hdiv : HasDerivAt (fun y ↦ t - y / v) (-v⁻¹) x := by
      simpa [one_div] using ((hasDerivAt_id x).div_const v).const_sub t
    exact hs_deriv.comp x hdiv
  by_cases hn1 : n = 1
  · subst hn1
    have hdt : HasDerivAt (fun τ ↦ pfrSol1 v k 1 c₀ x τ)
        (deriv c₀ s * Real.exp (-(k / v) * x)) t := by
      rw [show (fun τ ↦ pfrSol1 v k 1 c₀ x τ) = _ from funext fun τ ↦ pfrSol1_one v k c₀ x τ]
      exact hc_t.mul_const _
    have hexp_x : HasDerivAt (fun y ↦ Real.exp (-(k / v) * y))
        (Real.exp (-(k / v) * x) * (-(k / v))) x :=
      (Real.hasDerivAt_exp _).comp x
        (((hasDerivAt_id x).const_mul (-(k / v))).congr_deriv (mul_one _))
    have hdx : HasDerivAt (fun y ↦ pfrSol1 v k 1 c₀ y t)
        (deriv c₀ s * (-v⁻¹) * Real.exp (-(k / v) * x) +
          c₀ s * (Real.exp (-(k / v) * x) * (-(k / v)))) x := by
      rw [show (fun y ↦ pfrSol1 v k 1 c₀ y t) = _ from funext fun y ↦ pfrSol1_one v k c₀ y t]
      exact hc_x.mul hexp_x
    refine ⟨by rw [hdt.deriv]; exact hdt, by rw [hdx.deriv]; exact hdx, ?_⟩
    rw [hdt.deriv, hdx.deriv, pfrSol1_one, Real.rpow_one]
    change deriv c₀ s * Real.exp (-(k / v) * x) + v * (deriv c₀ s * (-v⁻¹) *
        Real.exp (-(k / v) * x) + c₀ s * (Real.exp (-(k / v) * x) * (-(k / v)))) =
      -k * (c₀ s * Real.exp (-(k / v) * x))
    field_simp [hv.ne']; ring
  · have hb_pos := pfrSol1_base_pos hv hk hcMin hc₀_ge hn1 (hn.resolve_left hn1) hx t
    let p : ℝ := -(n - 1)
    let q : ℝ := -((n - 1)⁻¹)
    have hpow_c : HasDerivAt (fun z ↦ z ^ p) (p * c₀ s ^ (p - 1)) (c₀ s) :=
      Real.hasDerivAt_rpow_const (Or.inl (hcMin.trans_le (hc₀_ge s)).ne')
    have hbt : HasDerivAt (fun τ ↦ c₀ (τ - x / v) ^ p + k * (n - 1) / v * x)
        (p * c₀ s ^ (p - 1) * deriv c₀ s) t :=
      ((hpow_c.comp t hc_t).add_const _).congr_deriv (by ring)
    have hbx : HasDerivAt (fun y ↦ c₀ (t - y / v) ^ p + k * (n - 1) / v * y)
        (p * c₀ s ^ (p - 1) * (deriv c₀ s * (-v⁻¹)) + k * (n - 1) / v) x :=
      (hpow_c.comp x hc_x).add
        (((hasDerivAt_id x).const_mul (k * (n - 1) / v)).congr_deriv (mul_one _))
    have hpow_b : HasDerivAt (fun z ↦ z ^ q)
        (q * (c₀ s ^ p + k * (n - 1) / v * x) ^ (q - 1)) (c₀ s ^ p + k * (n - 1) / v * x) :=
      Real.hasDerivAt_rpow_const (Or.inl hb_pos.ne')
    have hdt : HasDerivAt (fun τ ↦ pfrSol1 v k n c₀ x τ)
        (q * (c₀ s ^ p + k * (n - 1) / v * x) ^ (q - 1) * (p * c₀ s ^ (p - 1) * deriv c₀ s)) t := by
      rw [show (fun τ ↦ pfrSol1 v k n c₀ x τ) = _ from
        funext fun τ ↦ pfrSol1_ne_one v k hn1 c₀ x τ]
      exact hpow_b.comp t hbt
    have hdx : HasDerivAt (fun y ↦ pfrSol1 v k n c₀ y t)
        (q * (c₀ s ^ p + k * (n - 1) / v * x) ^ (q - 1) *
          (p * c₀ s ^ (p - 1) * (deriv c₀ s * (-v⁻¹)) + k * (n - 1) / v)) x := by
      rw [show (fun y ↦ pfrSol1 v k n c₀ y t) = _ from
        funext fun y ↦ pfrSol1_ne_one v k hn1 c₀ y t]
      exact hpow_b.comp x hbx
    refine ⟨by rw [hdt.deriv]; exact hdt, by rw [hdx.deriv]; exact hdx, ?_⟩
    rw [hdt.deriv, hdx.deriv, pfrSol1_ne_one v k hn1]
    have hn1_ne : n - 1 ≠ 0 := sub_ne_zero.2 hn1
    have hq_exp : q - 1 = q * n := by dsimp only [q]; field_simp [hn1_ne]; ring
    have hrpow : (c₀ s ^ p + k * (n - 1) / v * x) ^ (q - 1) =
        ((c₀ s ^ p + k * (n - 1) / v * x) ^ q) ^ n := by rw [hq_exp, Real.rpow_mul hb_pos.le]
    have hqp : q * p = 1 := by dsimp only [q, p]; field_simp [hn1_ne]
    have hqk : q * (k * (n - 1) / v) = -(k / v) := by
      dsimp only [q]; field_simp [hn1_ne, hv.ne']
    change q * (c₀ s ^ p + k * (n - 1) / v * x) ^ (q - 1) * (p * c₀ s ^ (p - 1) * deriv c₀ s) +
        v * (q * (c₀ s ^ p + k * (n - 1) / v * x) ^ (q - 1) *
          (p * c₀ s ^ (p - 1) * (deriv c₀ s * (-v⁻¹)) + k * (n - 1) / v)) =
      -k * ((c₀ s ^ p + k * (n - 1) / v * x) ^ q) ^ n
    rw [← hrpow]
    set B : ℝ := (c₀ s ^ p + k * (n - 1) / v * x) ^ (q - 1)
    calc q * B * (p * c₀ s ^ (p - 1) * deriv c₀ s) +
          v * (q * B * (p * c₀ s ^ (p - 1) * (deriv c₀ s * (-v⁻¹)) + k * (n - 1) / v))
        = (q * p) * B * c₀ s ^ (p - 1) * deriv c₀ s * (1 - v * v⁻¹) +
            v * (q * (k * (n - 1) / v)) * B := by ring
      _ = -k * B := by
            have hvk : v * (-(k / v)) = -k := by field_simp [hv.ne']
            rw [hqp, hqk, mul_inv_cancel₀ hv.ne', hvk]
            ring

end ClassicalPDE

/-! ### 2. Admissible Control Class `\mathcal{U}_\tau` -/

section AdmissibleControl

/-- Admissible periodic control class `\mathcal{U}_\tau`: `τ`-periodic, Lebesgue measurable
functions taking values in `[cMin, cMax]` with period average `cBar` over `[0, τ]`. -/
def IsAdmissibleCtrl (τ cMin cMax cBar : ℝ) (c₀ : ℝ → ℝ) : Prop :=
  Function.Periodic c₀ τ ∧ AEStronglyMeasurable c₀ volume ∧
    (∀ t, c₀ t ∈ Icc cMin cMax) ∧ (1 / τ) * ∫ t in (0 : ℝ)..τ, c₀ t = cBar

lemma isAdmissibleCtrl_def (τ cMin cMax cBar : ℝ) (c₀ : ℝ → ℝ) :
    IsAdmissibleCtrl τ cMin cMax cBar c₀ ↔
      Function.Periodic c₀ τ ∧ AEStronglyMeasurable c₀ volume ∧
        (∀ t, c₀ t ∈ Icc cMin cMax) ∧ (1 / τ) * ∫ t in (0 : ℝ)..τ, c₀ t = cBar :=
  Iff.rfl

@[simp, grind =]
lemma isAdmissibleCtrl_iff (τ cMin cMax cBar : ℝ) (c₀ : ℝ → ℝ) :
    IsAdmissibleCtrl τ cMin cMax cBar c₀ ↔
      Function.Periodic c₀ τ ∧ AEStronglyMeasurable c₀ volume ∧
        (∀ t, c₀ t ∈ Icc cMin cMax) ∧ (1 / τ) * ∫ t in (0 : ℝ)..τ, c₀ t = cBar :=
  Iff.rfl

lemma IsAdmissibleCtrl.periodic {τ cMin cMax cBar : ℝ} {c₀ : ℝ → ℝ}
    (hc : IsAdmissibleCtrl τ cMin cMax cBar c₀) : Function.Periodic c₀ τ := hc.1

lemma IsAdmissibleCtrl.aestronglyMeasurable {τ cMin cMax cBar : ℝ} {c₀ : ℝ → ℝ}
    (hc : IsAdmissibleCtrl τ cMin cMax cBar c₀) : AEStronglyMeasurable c₀ volume := hc.2.1

lemma IsAdmissibleCtrl.bounds {τ cMin cMax cBar : ℝ} {c₀ : ℝ → ℝ}
    (hc : IsAdmissibleCtrl τ cMin cMax cBar c₀) : ∀ t, c₀ t ∈ Icc cMin cMax := hc.2.2.1

lemma IsAdmissibleCtrl.mean_eq {τ cMin cMax cBar : ℝ} {c₀ : ℝ → ℝ}
    (hc : IsAdmissibleCtrl τ cMin cMax cBar c₀) :
    (1 / τ) * ∫ t in (0 : ℝ)..τ, c₀ t = cBar := hc.2.2.2

lemma IsAdmissibleCtrl.mean_Ico_eq {τ cMin cMax cBar : ℝ} {c₀ : ℝ → ℝ}
    (hτ : 0 ≤ τ) (hc : IsAdmissibleCtrl τ cMin cMax cBar c₀) :
    (1 / τ) * ∫ t in Ico 0 τ, c₀ t = cBar := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ]; exact hc.mean_eq

lemma IsAdmissibleCtrl.integral_Ico_eq {τ cMin cMax cBar : ℝ} {c₀ : ℝ → ℝ}
    (hτ : 0 < τ) (hc : IsAdmissibleCtrl τ cMin cMax cBar c₀) :
    ∫ t in Ico 0 τ, c₀ t = cBar * τ := by
  calc ∫ t in Ico 0 τ, c₀ t = ((1 / τ) * ∫ t in Ico 0 τ, c₀ t) * τ := by field_simp [hτ.ne']
    _ = cBar * τ := by rw [hc.mean_Ico_eq hτ.le]

lemma IsAdmissibleCtrl.integrableOn_Ico {τ cMin cMax cBar : ℝ} {c₀ : ℝ → ℝ}
    (hc : IsAdmissibleCtrl τ cMin cMax cBar c₀) :
    IntegrableOn c₀ (Ico 0 τ) volume := by
  refine IntegrableOn.of_bound measure_Ico_lt_top hc.aestronglyMeasurable.restrict
    (max |cMin| |cMax|) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left |cMin| |cMax|)).trans ((neg_abs_le cMin).trans (hc.bounds t).1),
    (hc.bounds t).2.trans ((le_abs_self cMax).trans (le_max_right |cMin| |cMax|))⟩

lemma IsAdmissibleCtrl.cBar_mem_Icc {τ cMin cMax cBar : ℝ} {c₀ : ℝ → ℝ}
    (hτ : 0 < τ) (hc : IsAdmissibleCtrl τ cMin cMax cBar c₀) : cBar ∈ Icc cMin cMax := by
  have hIco_int : ∀ a : ℝ, IntegrableOn (fun _ ↦ a) (Ico 0 τ) volume := fun a ↦
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  have hIco_val : ∀ a : ℝ, ∫ _ in Ico 0 τ, a = a * τ := fun a ↦ by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal hτ.le, mul_comm]
  have hlo := setIntegral_mono_on (hIco_int cMin) hc.integrableOn_Ico measurableSet_Ico
    fun t _ ↦ (hc.bounds t).1
  have hhi := setIntegral_mono_on hc.integrableOn_Ico (hIco_int cMax) measurableSet_Ico
    fun t _ ↦ (hc.bounds t).2
  rw [hIco_val cMin, hc.integral_Ico_eq hτ] at hlo
  rw [hc.integral_Ico_eq hτ, hIco_val cMax] at hhi
  exact ⟨le_of_mul_le_mul_right hlo hτ, le_of_mul_le_mul_right hhi hτ⟩

/-- Constant steady-state control `c₀ ≡ cBar` is admissible whenever `τ ≠ 0` and
`cBar ∈ [cMin, cMax]`. -/
theorem isAdmissibleCtrl_const {τ cMin cMax cBar : ℝ} (hτ : τ ≠ 0) (hcBar : cBar ∈ Icc cMin cMax) :
    IsAdmissibleCtrl τ cMin cMax cBar (fun _ ↦ cBar) := by
  refine ⟨fun _ ↦ rfl, aestronglyMeasurable_const, fun _ ↦ hcBar, ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hτ]

end AdmissibleControl

/-! ### 3. Weak PDE Identity, Printed-Sign Counterexample, and Sublinear Extinction -/

section WeakIdentityAndErrata

/-- Weak PDE identity for the constant-velocity characteristic solution `pfrSol1 v k n c₀` on
`[0, L] × ℝ` with reaction term `-k C^n φ`: for every compactly supported `C¹` test function
`φ` vanishing at `x = 0` and `x = L`,
`∫_{(x, t) ∈ [0, L] × ℝ} (C ∂_t φ + v C ∂_x φ - k C^n φ) dx dt = 0`. -/
theorem pfrSol1_weak_eq_zero {L v k n cMin cMax : ℝ} {c₀ : ℝ → ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 ≤ k) (hcMin : 0 < cMin) (hcMinMax : cMin ≤ cMax)
    (hn : n = 1 ∨ NonExtinct L v k n cMin)
    (hc₀_meas : AEStronglyMeasurable c₀ volume) (hc₀_bounds : ∀ᵐ t, c₀ t ∈ Icc cMin cMax)
    {φ : ℝ × ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ0 : ∀ t, φ (0, t) = 0) (hφL : ∀ t, φ (L, t) = 0) :
    ∫ p in Icc 0 L ×ˢ (univ : Set ℝ),
      (pfrSol1 v k n c₀ p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
       v * pfrSol1 v k n c₀ p.1 p.2 * deriv (fun y ↦ φ (y, p.2)) p.1 -
       k * pfrSol1 v k n c₀ p.1 p.2 ^ n * φ p) = 0 := by
  let V : ℝ ≃o ℝ :=
    { toFun := fun t ↦ v * t
      invFun := fun u ↦ u / v
      left_inv := fun t ↦ mul_div_cancel_left₀ t hv.ne'
      right_inv := fun u ↦ mul_div_cancel₀ u hv.ne'
      map_rel_iff' := fun {a b} ↦ mul_le_mul_iff_right₀ hv }
  have hT : ∀ x ∈ Icc 0 L, ∀ t : ℝ, t - V.symm (V t - x) ≤ L / v := by
    intro x hx t; change t - (v * t - x) / v ≤ L / v
    rw [show t - (v * t - x) / v = x / v by field_simp [hv.ne']; ring]
    exact div_le_div_of_nonneg_right hx.2 hv.le
  have hn' : n = 1 ∨ NonExtinct (L / v) 1 k n cMin := by
    rcases hn with rfl | hne
    · exact Or.inl rfl
    · refine Or.inr ?_; rw [nonExtinct_iff] at hne ⊢
      simpa [show k * (L / v) * (1 - n) / 1 = k * L * (1 - n) / v by ring] using hne
  have hV_sub : ∀ s t : ℝ, s ≤ t → v * (t - s) ≤ V t - V s ∧ V t - V s ≤ v * (t - s) := by
    intro s t _; change v * (t - s) ≤ v * t - v * s ∧ v * t - v * s ≤ v * (t - s)
    constructor <;> linarith
  have hw := integral_charShear_weak_eq_zero (c₀ := c₀) (v := fun _ ↦ v) V hL hk hcMin hcMinMax
    hv le_rfl hT hn' hV_sub (Filter.Eventually.of_forall fun t ↦ by
      simpa [V] using (hasDerivAt_id t).const_mul v)
    aestronglyMeasurable_const (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩)
    hc₀_meas hc₀_bounds hφ_cd hφ_supp hφ0 hφL
  refine Eq.trans ?_ hw
  refine setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ) fun p _ ↦ ?_
  have hcs : pfrSol1 v k n c₀ p.1 p.2 = charShearSol V V.symm k n c₀ p.1 p.2 := by
    change pfrSol1 v k n c₀ p.1 p.2 = charShearSol (fun s ↦ v * s) (fun u ↦ u / v) k n c₀ p.1 p.2
    exact (charShearSol_const_flow hv.ne' c₀ p.1 p.2).symm
  rw [hcs]

private lemma bump_prod_props {x₀ t₀ : ℝ} (bx : ContDiffBump x₀) (bt : ContDiffBump t₀) :
    let φ : ℝ × ℝ → ℝ := fun p ↦ bx p.1 * bt p.2
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Metric.closedBall x₀ bx.rOut ×ˢ Metric.closedBall t₀ bt.rOut ∧
      (∀ x t, deriv (fun s ↦ φ (x, s)) t = bx x * deriv bt t) ∧
      (∀ x t, deriv (fun y ↦ φ (y, t)) x = deriv bx x * bt t) := by
  let φ : ℝ × ℝ → ℝ := fun p ↦ bx p.1 * bt p.2
  have hcd : ContDiff ℝ ∞ φ :=
    ((bx.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst).mul
      ((bt.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd)
  have hsupp_sub : Function.support φ ⊆
      Metric.closedBall x₀ bx.rOut ×ˢ Metric.closedBall t₀ bt.rOut := by
    intro ⟨x, t⟩ hp; rw [Function.mem_support] at hp
    exact ⟨Metric.ball_subset_closedBall (bx.support_eq ▸ left_ne_zero_of_mul hp),
      Metric.ball_subset_closedBall (bt.support_eq ▸ right_ne_zero_of_mul hp)⟩
  refine ⟨hcd, HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall x₀ bx.rOut).prod (isCompact_closedBall t₀ bt.rOut)) hsupp_sub,
    closure_minimal hsupp_sub (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall), ?_, ?_⟩
  · exact fun x t ↦
      ((((bt.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt).const_mul
        (bx x)).deriv
  · exact fun x t ↦
      ((((bx.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt).mul_const
        (bt t)).deriv

private lemma indicator_Icc_prod_univ_eq_box {A B : ℝ} {f : ℝ × ℝ → ℝ}
    (hf_zero : ∀ x t, t ∉ Icc A B → f (x, t) = 0) :
    (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator f = (Icc (0 : ℝ) 1 ×ˢ Icc A B).indicator f := by
  ext ⟨x, t⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · by_cases ht : t ∈ Icc A B
    · have h1 : (x, t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hx, mem_univ _⟩
      have h2 : (x, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc A B := ⟨hx, ht⟩
      rw [indicator_of_mem h1, indicator_of_mem h2]
    · have h1 : (x, t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hx, mem_univ _⟩
      have h2 : (x, t) ∉ Icc (0 : ℝ) 1 ×ˢ Icc A B := fun h ↦ ht h.2
      rw [indicator_of_mem h1, indicator_of_notMem h2, hf_zero x t ht]
  · have h1 : (x, t) ∉ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun h ↦ hx h.1
    have h2 : (x, t) ∉ Icc (0 : ℝ) 1 ×ˢ Icc A B := fun h ↦ hx h.1
    rw [indicator_of_notMem h1, indicator_of_notMem h2]

private lemma bt_zero_of_notMem_Icc2 (bt : ContDiffBump (0 : ℝ)) (hr : bt.rOut = 1)
    {t : ℝ} (ht : t ∉ Icc (-2 : ℝ) 2) : bt t = 0 ∧ deriv bt t = 0 := by
  have hgt1 : 1 < |t| := by
    rcases not_and_or.1 ht with h | h
    · linarith [abs_neg t, le_abs_self (-t), not_le.1 h]
    · linarith [le_abs_self t, not_le.1 h]
  have hnhds : bt =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Ioi).mem_nhds hgt1] with s hs
    exact bt.zero_of_le_dist (by rw [hr, Real.dist_eq, sub_zero]; exact hs.le)
  exact ⟨bt.zero_of_le_dist (by rw [hr, Real.dist_eq, sub_zero]; exact hgt1.le),
    by rw [hnhds.deriv_eq, deriv_const']⟩

private lemma bump_mul_integral_pos {x₀ A B c : ℝ} (b : ContDiffBump x₀) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hA : A ≤ x₀ - b.rIn) (hB : x₀ + b.rIn ≤ B)
    (hf_nonneg : ∀ x ∈ Icc A B, 0 ≤ f x) (hc_pos : 0 < c)
    (hf_low : ∀ x ∈ Icc (x₀ - b.rIn) (x₀ + b.rIn), c ≤ f x) :
    0 < ∫ x in A..B, f x * b x := by
  have hg_cont : Continuous (fun x ↦ f x * b x) := hf_cont.mul b.continuous
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) A (x₀ - b.rIn))
    (hg_cont.intervalIntegrable (μ := volume) (x₀ - b.rIn) B)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (x₀ - b.rIn) (x₀ + b.rIn))
    (hg_cont.intervalIntegrable (μ := volume) (x₀ + b.rIn) B)
  have hle_mid : x₀ - b.rIn ≤ x₀ + b.rIn := by linarith [b.rIn_pos]
  have h_left : 0 ≤ ∫ x in A..(x₀ - b.rIn), f x * b x :=
    intervalIntegral.integral_nonneg hA fun x hx ↦
      mul_nonneg (hf_nonneg x ⟨hx.1, hx.2.trans (hle_mid.trans hB)⟩) b.nonneg
  have h_right : 0 ≤ ∫ x in (x₀ + b.rIn)..B, f x * b x :=
    intervalIntegral.integral_nonneg hB fun x hx ↦
      mul_nonneg (hf_nonneg x ⟨(hA.trans hle_mid).trans hx.1, hx.2⟩) b.nonneg
  have h_mid : c * (2 * b.rIn) ≤ ∫ x in (x₀ - b.rIn)..(x₀ + b.rIn), f x * b x := by
    have hle : ∫ _ in (x₀ - b.rIn)..(x₀ + b.rIn), c ≤
        ∫ x in (x₀ - b.rIn)..(x₀ + b.rIn), f x * b x := by
      refine intervalIntegral.integral_mono_on hle_mid
        ((continuous_const : Continuous (fun _ : ℝ ↦ c)).intervalIntegrable _ _)
        (hg_cont.intervalIntegrable _ _) fun x hx ↦ ?_
      have hb1 : b x = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      rw [hb1, mul_one]; exact hf_low x hx
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show x₀ + b.rIn - (x₀ - b.rIn) = 2 * b.rIn by ring, mul_comm] at hle
    exact hle
  linarith [mul_pos hc_pos (mul_pos zero_lt_two b.rIn_pos)]

/-- Disproof of the positive-reaction weak identity with `+ k * C^n * φ`: for
`L = v = k = n = τ = 1`, `cMin = 1/2`, `cMax = 2`, `cBar = 1`, and constant admissible control
`c₀ ≡ 1`, a smooth compactly supported product bump test function `φ` supported in `(0, 1) × ℝ`
makes the integral with `+ k * C^n * φ` strictly positive, hence nonzero. -/
theorem erratum_ii1_printed_sign_disproof :
    IsAdmissibleCtrl 1 (1 / 2) 2 1 (fun _ ↦ 1) ∧
      ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        (∀ t, φ (0, t) = 0) ∧ (∀ t, φ (1, t) = 0) ∧
        0 < ∫ p in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          (pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
            1 * pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 * deriv (fun y ↦ φ (y, p.2)) p.1 +
            1 * pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 ^ (1 : ℝ) * φ p) ∧
        ∫ p in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          (pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
            1 * pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 * deriv (fun y ↦ φ (y, p.2)) p.1 +
            1 * pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 ^ (1 : ℝ) * φ p) ≠ 0 := by
  have hc₀_adm : IsAdmissibleCtrl 1 (1 / 2) 2 1 (fun _ ↦ 1) :=
    isAdmissibleCtrl_const one_ne_zero ⟨by norm_num, by norm_num⟩
  let bx : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 3, by norm_num, by norm_num⟩
  let bt : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : ℝ × ℝ → ℝ := fun p ↦ bx p.1 * bt p.2
  obtain ⟨hφ_cd, hφ_supp, _, hdt, hdx⟩ := bump_prod_props bx bt
  have hbx0 : bx 0 = 0 :=
    bx.zero_of_le_dist (by rw [Real.dist_eq]; change (1 / 3 : ℝ) ≤ _; norm_num)
  have hbx1 : bx 1 = 0 :=
    bx.zero_of_le_dist (by rw [Real.dist_eq]; change (1 / 3 : ℝ) ≤ _; norm_num)
  have hφ0 : ∀ t, φ (0, t) = 0 := fun t ↦ by simp [φ, hbx0]
  have hφ1 : ∀ t, φ (1, t) = 0 := fun t ↦ by simp [φ, hbx1]
  have hC_eq : ∀ x t, pfrSol1 1 1 1 (fun _ ↦ 1) x t = Real.exp (-x) := fun x t ↦ by
    rw [pfrSol1_one]; simp
  have hweak0 := pfrSol1_weak_eq_zero zero_lt_one zero_lt_one zero_le_one (by norm_num)
    (by norm_num) (Or.inl rfl) hc₀_adm.aestronglyMeasurable
    (Filter.Eventually.of_forall hc₀_adm.bounds) (hφ_cd.of_le (mod_cast le_top)) hφ_supp
    hφ0 hφ1 (L := 1) (v := 1) (k := 1) (n := 1)
  let Htrue : ℝ × ℝ → ℝ := fun p ↦
    pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
      1 * pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 * deriv (fun y ↦ φ (y, p.2)) p.1 -
      1 * pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 ^ (1 : ℝ) * φ p
  let Q : ℝ × ℝ → ℝ := fun p ↦ 2 * (1 * pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 ^ (1 : ℝ) * φ p)
  have h1_cont : Continuous (fun p : ℝ × ℝ ↦ pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2) := by
    simp_rw [hC_eq]; exact Real.continuous_exp.comp continuous_fst.neg
  have hH_cont : Continuous Htrue := by
    have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) := by
      rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) = fun p ↦ bx p.1 * deriv bt p.2
        from funext fun p ↦ hdt p.1 p.2]
      exact (bx.continuous.comp continuous_fst).mul
        (((bt.contDiff (n := 1)).continuous_deriv le_rfl).comp continuous_snd)
    have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (y, p.2)) p.1) := by
      rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (y, p.2)) p.1) = fun p ↦ deriv bx p.1 * bt p.2
        from funext fun p ↦ hdx p.1 p.2]
      exact (((bx.contDiff (n := 1)).continuous_deriv le_rfl).comp continuous_fst).mul
        (bt.continuous.comp continuous_snd)
    exact ((h1_cont.mul hdt_c).add ((continuous_const.mul h1_cont).mul hdx_c)).sub
      ((continuous_const.mul (h1_cont.congr fun p ↦ by simp [Real.rpow_one])).mul
        hφ_cd.continuous)
  have hQ_cont : Continuous Q := continuous_const.mul
    ((continuous_const.mul (h1_cont.congr fun p ↦ by simp [Real.rpow_one])).mul hφ_cd.continuous)
  have hH_zero : ∀ x t, t ∉ Icc (-2 : ℝ) 2 → Htrue (x, t) = 0 := fun x t ht ↦ by
    obtain ⟨hb0, hbd0⟩ := bt_zero_of_notMem_Icc2 bt rfl ht
    dsimp only [Htrue]; rw [hdt x t, hdx x t]; simp [φ, hb0, hbd0]
  have hQ_zero : ∀ x t, t ∉ Icc (-2 : ℝ) 2 → Q (x, t) = 0 := fun x t ht ↦ by
    obtain ⟨hb0, _⟩ := bt_zero_of_notMem_Icc2 bt rfl ht; dsimp only [Q]; simp [φ, hb0]
  have hint_fn : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → (∀ x t, t ∉ Icc (-2 : ℝ) 2 → f (x, t) = 0) →
      IntegrableOn f (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) volume := fun hf_c hf_z ↦ by
    rw [← integrable_indicator_iff (measurableSet_Icc.prod MeasurableSet.univ),
      indicator_Icc_prod_univ_eq_box hf_z,
      integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
    exact hf_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hQ_pos : 0 < ∫ p in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Q p := by
    rw [← integral_indicator (measurableSet_Icc.prod MeasurableSet.univ),
      indicator_Icc_prod_univ_eq_box hQ_zero,
      integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    have hQ_prod : (fun p : ℝ × ℝ ↦ Q p) = fun p ↦ (2 * Real.exp (-p.1) * bx p.1) * bt p.2 := by
      ext ⟨x, t⟩; change 2 * (1 * pfrSol1 1 1 1 (fun _ ↦ 1) x t ^ (1 : ℝ) * (bx x * bt t)) = _
      rw [hC_eq, Real.rpow_one]; ring
    rw [hQ_prod, Measure.volume_eq_prod,
      setIntegral_prod_mul (f := fun x ↦ 2 * Real.exp (-x) * bx x) (g := fun t ↦ bt t),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    refine mul_pos ?_ ?_
    · refine bump_mul_integral_pos (c := 2 * Real.exp (-1)) bx
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
        (by norm_num) (by norm_num) (fun _ _ ↦ by positivity) (by positivity) fun x hx ↦ ?_
      change 1 / 2 - 1 / 4 ≤ x ∧ x ≤ 1 / 2 + 1 / 4 at hx
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hx.2])) zero_le_two
    · simpa using bump_mul_integral_pos (c := 1) bt continuous_const (by norm_num) (by norm_num)
        (fun _ _ ↦ zero_le_one) zero_lt_one (fun _ _ ↦ le_rfl)
  have hadd_eq : (fun p : ℝ × ℝ ↦
      pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
        1 * pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 * deriv (fun y ↦ φ (y, p.2)) p.1 +
        1 * pfrSol1 1 1 1 (fun _ ↦ 1) p.1 p.2 ^ (1 : ℝ) * φ p) =
      fun p ↦ Htrue p + Q p := funext fun p ↦ by dsimp only [Htrue, Q]; ring
  have hsum_pos : 0 < ∫ p in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (Htrue p + Q p) := by
    rw [integral_add (hint_fn hH_cont hH_zero) (hint_fn hQ_cont hQ_zero)]
    change (0 : ℝ) < (∫ p in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Htrue p) +
      ∫ p in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Q p
    rw [hweak0, zero_add]; exact hQ_pos
  refine ⟨hc₀_adm, φ, hφ_cd, hφ_supp, hφ0, hφ1, ?_, ?_⟩
  · simpa only [hadd_eq] using hsum_pos
  · exact ne_of_gt (by simpa only [hadd_eq] using hsum_pos)

/-- Sharpness of `NonExtinct` for `0 < n < 1`: with `n = 1/2, k = 4, v = 1, L = 1, c₀ ≡ 1`,
`NonExtinct` fails, the characteristic base `1 - 2x` turns strictly negative on `(1/2, 1]`,
and `pfrSol1` fails the weak PDE identity against a smooth compactly supported bump supported
in `(1/2, 1) × ℝ`. -/
theorem extinct_sol1_sublinear_disproof :
    IsAdmissibleCtrl 1 1 2 1 (fun _ ↦ 1) ∧
    ¬ NonExtinct 1 1 4 (1 / 2) 1 ∧
    (∀ x ∈ Ioc (1 / 2 : ℝ) 1, ∀ t : ℝ,
      (fun _ : ℝ ↦ (1 : ℝ)) (t - x / 1) ^ (-((1 / 2 : ℝ) - 1)) +
        4 * ((1 / 2 : ℝ) - 1) / 1 * x < 0) ∧
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Ioo (1 / 2 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
      (∀ t, φ (0, t) = 0) ∧ (∀ t, φ (1, t) = 0) ∧
      ∫ p in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        (pfrSol1 1 4 (1 / 2) (fun _ ↦ 1) p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
         1 * pfrSol1 1 4 (1 / 2) (fun _ ↦ 1) p.1 p.2 * deriv (fun y ↦ φ (y, p.2)) p.1 -
         4 * pfrSol1 1 4 (1 / 2) (fun _ ↦ 1) p.1 p.2 ^ (1 / 2 : ℝ) * φ p) < 0 := by
  have hc₀_adm : IsAdmissibleCtrl 1 1 2 1 (fun _ ↦ 1) :=
    isAdmissibleCtrl_const one_ne_zero ⟨le_rfl, by norm_num⟩
  have hnot_ne : ¬ NonExtinct 1 1 4 (1 / 2) 1 := by rw [nonExtinct_iff]; norm_num
  have hbase_neg : ∀ x ∈ Ioc (1 / 2 : ℝ) 1, ∀ t : ℝ,
      (fun _ : ℝ ↦ (1 : ℝ)) (t - x / 1) ^ (-((1 / 2 : ℝ) - 1)) +
        4 * ((1 / 2 : ℝ) - 1) / 1 * x < 0 := fun x hx _ ↦ by norm_num; linarith [hx.1]
  let bx : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 8, 3 / 16, by norm_num, by norm_num⟩
  let bt : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : ℝ × ℝ → ℝ := fun p ↦ bx p.1 * bt p.2
  obtain ⟨hφ_cd, hφ_supp, hφ_tsupp, hdt, hdx⟩ := bump_prod_props bx bt
  have htsupp_sub : tsupport φ ⊆ Ioo (1 / 2 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    hφ_tsupp.trans fun ⟨x, t⟩ ⟨hx, _⟩ ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
      change -(3 / 16 : ℝ) ≤ x - 3 / 4 ∧ x - 3 / 4 ≤ 3 / 16 at hx
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, mem_univ _⟩
  have hbx0 : bx 0 = 0 :=
    bx.zero_of_le_dist (by rw [Real.dist_eq]; change (3 / 16 : ℝ) ≤ _; norm_num)
  have hbx1 : bx 1 = 0 :=
    bx.zero_of_le_dist (by rw [Real.dist_eq]; change (3 / 16 : ℝ) ≤ _; norm_num)
  have hφ0 : ∀ t, φ (0, t) = 0 := fun t ↦ by simp [φ, hbx0]
  have hφ1 : ∀ t, φ (1, t) = 0 := fun t ↦ by simp [φ, hbx1]
  have hC_eq : ∀ x t, pfrSol1 1 4 (1 / 2) (fun _ ↦ 1) x t = (1 - 2 * x) ^ 2 := fun x t ↦ by
    rw [pfrSol1_ne_one 1 4 (by norm_num), Real.one_rpow,
      show (4 : ℝ) * (1 / 2 - 1) / 1 * x = -(2 * x) by ring,
      show -(((1 / 2 : ℝ) - 1)⁻¹) = (2 : ℝ) by norm_num,
      ← sub_eq_add_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hbx_zero : ∀ x, x ≤ 1 / 2 → bx x = 0 := fun x hx ↦ bx.zero_of_le_dist (by
    rw [Real.dist_eq]; change (3 / 16 : ℝ) ≤ |x - 3 / 4|; linarith [neg_le_abs (x - 3 / 4)])
  let F : ℝ × ℝ → ℝ := fun p ↦
    pfrSol1 1 4 (1 / 2) (fun _ ↦ 1) p.1 p.2 * deriv (fun s ↦ φ (p.1, s)) p.2 +
      1 * pfrSol1 1 4 (1 / 2) (fun _ ↦ 1) p.1 p.2 * deriv (fun y ↦ φ (y, p.2)) p.1 -
      4 * pfrSol1 1 4 (1 / 2) (fun _ ↦ 1) p.1 p.2 ^ (1 / 2 : ℝ) * φ p
  have hF_zero : ∀ x t, t ∉ Icc (-2 : ℝ) 2 → F (x, t) = 0 := fun x t ht ↦ by
    obtain ⟨hb0, hbd0⟩ := bt_zero_of_notMem_Icc2 bt rfl ht
    dsimp only [F]; rw [hdt x t, hdx x t]; simp [φ, hb0, hbd0]
  have hF_eq : ∀ p : ℝ × ℝ, F p =
      (1 - 2 * p.1) ^ 2 * bx p.1 * deriv bt p.2 +
        ((1 - 2 * p.1) ^ 2 * deriv bx p.1 * bt p.2 - 4 * |1 - 2 * p.1| * bx p.1 * bt p.2) := by
    intro ⟨x, t⟩
    change pfrSol1 1 4 (1 / 2) (fun _ ↦ 1) x t * deriv (fun s ↦ φ (x, s)) t +
        1 * pfrSol1 1 4 (1 / 2) (fun _ ↦ 1) x t * deriv (fun y ↦ φ (y, t)) x -
        4 * pfrSol1 1 4 (1 / 2) (fun _ ↦ 1) x t ^ (1 / 2 : ℝ) * φ (x, t) = _
    have hsq : ((1 - 2 * x) ^ 2) ^ (1 / 2 : ℝ) = |1 - 2 * x| := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rw [hC_eq, hdt x t, hdx x t, hsq]
    dsimp only [φ]; ring
  have hbox_int : ∀ (f g : ℝ → ℝ),
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, f p.1 * g p.2 =
        (∫ x in (0 : ℝ)..1, f x) * ∫ t in (-2 : ℝ)..2, g t := fun f g ↦ by
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (f := f) (g := g),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hf1_c : Continuous (fun x : ℝ ↦ (1 - 2 * x) ^ 2 * bx x) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).mul bx.continuous
  have hf2_c : Continuous (fun x : ℝ ↦ (1 - 2 * x) ^ 2 * deriv bx x) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).mul
      ((bx.contDiff (n := 1)).continuous_deriv le_rfl)
  have hf3_c : Continuous (fun x : ℝ ↦ 4 * |1 - 2 * x| * bx x) :=
    (continuous_const.mul
      ((continuous_const.sub (continuous_const.mul continuous_id)).abs)).mul bx.continuous
  have hbt_d_c : Continuous (deriv bt) := (bt.contDiff (n := 1)).continuous_deriv le_rfl
  have hint1 : IntegrableOn (fun p : ℝ × ℝ ↦ (1 - 2 * p.1) ^ 2 * bx p.1 * deriv bt p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2) volume :=
    ((hf1_c.comp continuous_fst).mul
      (hbt_d_c.comp continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hint2 : IntegrableOn (fun p : ℝ × ℝ ↦ (1 - 2 * p.1) ^ 2 * deriv bx p.1 * bt p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2) volume :=
    ((hf2_c.comp continuous_fst).mul
      (bt.continuous.comp continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hint3 : IntegrableOn (fun p : ℝ × ℝ ↦ 4 * |1 - 2 * p.1| * bx p.1 * bt p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2) volume :=
    ((hf3_c.comp continuous_fst).mul
      (bt.continuous.comp continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hterm1 : ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2,
      (1 - 2 * p.1) ^ 2 * bx p.1 * deriv bt p.2 = 0 := by
    rw [hbox_int (fun x ↦ (1 - 2 * x) ^ 2 * bx x) (deriv bt)]
    have hbt_int : ∫ t in (-2 : ℝ)..2, deriv bt t = 0 := by
      have hd : ∀ t ∈ uIcc (-2 : ℝ) 2, HasDerivAt bt (deriv bt t) t := fun t _ ↦
        ((bt.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
      have hbt2 : bt 2 = 0 :=
        bt.zero_of_le_dist (by rw [Real.dist_eq]; change (1 : ℝ) ≤ _; norm_num)
      have hbtm2 : bt (-2) = 0 :=
        bt.zero_of_le_dist (by rw [Real.dist_eq]; change (1 : ℝ) ≤ _; norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hbt_d_c.intervalIntegrable _ _),
        hbt2, hbtm2, sub_zero]
    rw [hbt_int, mul_zero]
  have hibp_x : ∫ x in (0 : ℝ)..1, (1 - 2 * x) ^ 2 * deriv bx x =
      -∫ x in (0 : ℝ)..1, 4 * |1 - 2 * x| * bx x := by
    have hu : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ (1 - 2 * y) ^ 2)
        (-4 * (1 - 2 * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x :=
        (((hasDerivAt_id x).const_mul 2).const_sub 1).congr_deriv (by ring)
      have h2 := (hasDerivAt_pow 2 (1 - 2 * x)).comp x h1
      exact h2.congr_deriv (by ring)
    have hv' : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt bx (deriv bx x) x := fun x _ ↦
      ((bx.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv'
      ((continuous_const.mul (continuous_const.sub
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
      (((bx.contDiff (n := 1)).continuous_deriv le_rfl).intervalIntegrable 0 1)
    rw [hbx1, hbx0, mul_zero, mul_zero, sub_zero] at hibp
    have heq : ∫ x in (0 : ℝ)..1, (-4 * (1 - 2 * x)) * bx x =
        ∫ x in (0 : ℝ)..1, 4 * |1 - 2 * x| * bx x :=
      intervalIntegral.integral_congr fun x _ ↦ by
        by_cases hx : x ≤ 1 / 2
        · rw [hbx_zero x hx, mul_zero, mul_zero]
        · rw [abs_of_neg (by linarith [not_le.1 hx])]; ring
    linarith
  have hbt_pos : 0 < ∫ t in (-2 : ℝ)..2, bt t := by
    simpa using bump_mul_integral_pos (c := 1) bt continuous_const (by norm_num) (by norm_num)
      (fun _ _ ↦ zero_le_one) zero_lt_one (fun _ _ ↦ le_rfl)
  have hbx_pos : 0 < ∫ x in (0 : ℝ)..1, 4 * |1 - 2 * x| * bx x :=
    bump_mul_integral_pos (c := 1) bx
      (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)).abs)
      (by norm_num) (by norm_num) (fun _ _ ↦ by positivity) zero_lt_one fun x hx ↦ by
      change 3 / 4 - 1 / 8 ≤ x ∧ x ≤ 3 / 4 + 1 / 8 at hx
      rw [abs_of_neg (by linarith [hx.1])]; linarith [hx.1]
  have hF_neg : ∫ p in Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), F p < 0 := by
    rw [← integral_indicator (measurableSet_Icc.prod MeasurableSet.univ),
      indicator_Icc_prod_univ_eq_box hF_zero,
      integral_indicator (measurableSet_Icc.prod measurableSet_Icc),
      setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ hF_eq p,
      integral_add hint1 (show IntegrableOn (fun p : ℝ × ℝ ↦
        (1 - 2 * p.1) ^ 2 * deriv bx p.1 * bt p.2 - 4 * |1 - 2 * p.1| * bx p.1 * bt p.2) _ _ from
        hint2.sub hint3),
      hterm1, zero_add,
      integral_sub (f := fun p : ℝ × ℝ ↦ (1 - 2 * p.1) ^ 2 * deriv bx p.1 * bt p.2)
        (g := fun p : ℝ × ℝ ↦ 4 * |1 - 2 * p.1| * bx p.1 * bt p.2) hint2 hint3,
      hbox_int (fun x ↦ (1 - 2 * x) ^ 2 * deriv bx x) bt,
      hbox_int (fun x ↦ 4 * |1 - 2 * x| * bx x) bt, hibp_x]
    nlinarith [mul_pos hbt_pos hbx_pos]
  exact ⟨hc₀_adm, hnot_ne, hbase_neg, φ, hφ_cd, hφ_supp, htsupp_sub, hφ0, hφ1, hF_neg⟩

end WeakIdentityAndErrata

/-! ### 4. Outlet Cost Functional -/

section CostFunctional

/-- Mean outlet molar flux cost functional `J[c₀] = (1 / τ) ∫_0^τ C_A(L, t) v dt`. -/
noncomputable def cost1 (L v k n τ : ℝ) (c₀ : ℝ → ℝ) : ℝ :=
  (1 / τ) * ∫ t in (0 : ℝ)..τ, pfrSol1 v k n c₀ L t * v

lemma cost1_def (L v k n τ : ℝ) (c₀ : ℝ → ℝ) :
    cost1 L v k n τ c₀ = (1 / τ) * ∫ t in (0 : ℝ)..τ, pfrSol1 v k n c₀ L t * v := rfl

@[simp, grind =]
lemma cost1_apply (L v k n τ : ℝ) (c₀ : ℝ → ℝ) :
    cost1 L v k n τ c₀ = (1 / τ) * ∫ t in (0 : ℝ)..τ, pfrSol1 v k n c₀ L t * v := rfl

/-- Exact outlet cost for first-order reaction (`n = 1`): every admissible control achieves the
same cost `v * exp (-(k / v) * L) * cBar`. -/
theorem cost1_one_eq (L v k : ℝ) {τ cMin cMax cBar : ℝ} {c₀ : ℝ → ℝ}
    (hc₀ : IsAdmissibleCtrl τ cMin cMax cBar c₀) :
    cost1 L v k 1 τ c₀ = v * Real.exp (-(k / v) * L) * cBar := by
  rw [cost1_apply, show (fun t ↦ pfrSol1 v k 1 c₀ L t * v) =
      fun t ↦ c₀ (t - L / v) * (Real.exp (-(k / v) * L) * v) from funext fun t ↦ by
    rw [pfrSol1_one, mul_assoc], intervalIntegral.integral_mul_const]
  have hper := intervalIntegral_periodic_sub hc₀.periodic 0 (L / v)
  rw [zero_add] at hper
  rw [hper, show (1 / τ) * ((∫ t in (0 : ℝ)..τ, c₀ t) * (Real.exp (-(k / v) * L) * v)) =
      v * Real.exp (-(k / v) * L) * ((1 / τ) * ∫ t in (0 : ℝ)..τ, c₀ t) by ring, hc₀.mean_eq]

/-- Kernel reformulation for `n ≠ 1` and `τ`-periodic `c₀`:
`cost1 L v k n τ c₀ = (v / τ) * ∫ t in 0..τ, phiFn L v k n (c₀ t)`. -/
theorem cost1_ne_one_eq_phiFn {L v k n τ : ℝ} {c₀ : ℝ → ℝ}
    (hn : n ≠ 1) (hper : Function.Periodic c₀ τ) :
    cost1 L v k n τ c₀ = (v / τ) * ∫ t in (0 : ℝ)..τ, phiFn L v k n (c₀ t) := by
  rw [cost1_apply, show (fun t ↦ pfrSol1 v k n c₀ L t * v) =
      fun t ↦ phiFn L v k n (c₀ (t - L / v)) * v from funext fun t ↦ by
    rw [pfrSol1_ne_one v k hn, phiFn_apply]; congr 2; ring,
    intervalIntegral.integral_mul_const]
  have hphi_per : Function.Periodic (fun t ↦ phiFn L v k n (c₀ t)) τ := fun t ↦
    congrArg (phiFn L v k n) (hper t)
  have hshift := intervalIntegral_periodic_sub hphi_per 0 (L / v)
  rw [zero_add] at hshift
  rw [hshift]; ring

/-- Set-integral kernel reformulation on `[0, τ)` (`τ ≥ 0`) for `n ≠ 1`. -/
theorem cost1_ne_one_eq_phiFn_Ico {L v k n τ : ℝ} {c₀ : ℝ → ℝ}
    (hτ : 0 ≤ τ) (hn : n ≠ 1) (hper : Function.Periodic c₀ τ) :
    cost1 L v k n τ c₀ = (v / τ) * ∫ t in Ico 0 τ, phiFn L v k n (c₀ t) := by
  rw [cost1_ne_one_eq_phiFn hn hper, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hτ]

/-- Integrability of `t ↦ phiFn L v k n (c₀ t)` on `[0, τ)` for bounded measurable controls
under non-extinction. -/
lemma integrableOn_phiFn_comp {L v k n τ cMin cMax : ℝ} {c₀ : ℝ → ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hcMin : 0 < cMin) (hcMinMax : cMin ≤ cMax)
    (hnne : n ≠ 1) (hne : NonExtinct L v k n cMin)
    (hc₀_meas : AEStronglyMeasurable c₀ volume) (hc₀_bounds : ∀ t, c₀ t ∈ Icc cMin cMax) :
    IntegrableOn (fun t ↦ phiFn L v k n (c₀ t)) (Ico 0 τ) volume := by
  let g : ℝ → ℝ := fun x ↦ phiFn L v k n (max cMin x)
  have hg_cont : Continuous g := (continuousOn_phiFn hL hv hk hcMin hnne hne).comp_continuous
    (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hg_eq : (fun t ↦ phiFn L v k n (c₀ t)) = fun t ↦ g (c₀ t) :=
    funext fun t ↦ by simp only [g, max_eq_right (hc₀_bounds t).1]
  rw [hg_eq]
  refine IntegrableOn.of_bound measure_Ico_lt_top
    (hg_cont.comp_aestronglyMeasurable hc₀_meas).restrict (phiFn L v k n cMax)
    (ae_of_all _ fun t ↦ ?_)
  have hgt_pos : 0 < g (c₀ t) := by
    simpa [g, max_eq_right (hc₀_bounds t).1] using
      phiFn_pos hL hv hk hcMin (hc₀_bounds t).1 hnne hne
  have hle_max : g (c₀ t) ≤ phiFn L v k n cMax := by
    simpa [g, max_eq_right (hc₀_bounds t).1] using
      (strictMonoOn_phiFn hL hv hk hcMin hnne hne).monotoneOn
        (hc₀_bounds t).1 hcMinMax (hc₀_bounds t).2
  rwa [Real.norm_eq_abs, abs_of_pos hgt_pos]

end CostFunctional

/-! ### 5. Class `\mathcal{A}_{\widetilde{C}}`, Bang-Bang Controls, and Sinusoidal Example -/

section ClassACAndBangBang

/-- Threshold partition class `\mathcal{A}_{\widetilde{C}}` (level-set partition into
`APlus` and `AMinus` on `[0, τ)` separated a.e. by `cTilde`). -/
def InClassAC (τ cMin cMax cBar cTilde : ℝ) (c : ℝ → ℝ) : Prop :=
  cTilde ∈ Icc cMin cMax ∧ IsAdmissibleCtrl τ cMin cMax cBar c ∧
    ∃ APlus AMinus : Set ℝ,
      NullMeasurableSet APlus volume ∧ NullMeasurableSet AMinus volume ∧
      APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧
      volume (APlus ∩ AMinus) = 0 ∧
      volume (APlus ∪ AMinus) = ENNReal.ofReal τ ∧
      volume AMinus = ENNReal.ofReal ((cMax - cBar) / (cMax - cMin) * τ) ∧
      (∀ᵐ t ∂volume.restrict APlus, cTilde ≤ c t) ∧
      (∀ᵐ t ∂volume.restrict AMinus, c t ≤ cTilde)

lemma inClassAC_def (τ cMin cMax cBar cTilde : ℝ) (c : ℝ → ℝ) :
    InClassAC τ cMin cMax cBar cTilde c ↔
      cTilde ∈ Icc cMin cMax ∧ IsAdmissibleCtrl τ cMin cMax cBar c ∧
        ∃ APlus AMinus : Set ℝ,
          NullMeasurableSet APlus volume ∧ NullMeasurableSet AMinus volume ∧
          APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧
          volume (APlus ∩ AMinus) = 0 ∧ volume (APlus ∪ AMinus) = ENNReal.ofReal τ ∧
          volume AMinus = ENNReal.ofReal ((cMax - cBar) / (cMax - cMin) * τ) ∧
          (∀ᵐ t ∂volume.restrict APlus, cTilde ≤ c t) ∧
          (∀ᵐ t ∂volume.restrict AMinus, c t ≤ cTilde) := Iff.rfl

@[simp, grind =]
lemma inClassAC_iff (τ cMin cMax cBar cTilde : ℝ) (c : ℝ → ℝ) :
    InClassAC τ cMin cMax cBar cTilde c ↔
      cTilde ∈ Icc cMin cMax ∧ IsAdmissibleCtrl τ cMin cMax cBar c ∧
        ∃ APlus AMinus : Set ℝ,
          NullMeasurableSet APlus volume ∧ NullMeasurableSet AMinus volume ∧
          APlus ⊆ Ico 0 τ ∧ AMinus ⊆ Ico 0 τ ∧
          volume (APlus ∩ AMinus) = 0 ∧ volume (APlus ∪ AMinus) = ENNReal.ofReal τ ∧
          volume AMinus = ENNReal.ofReal ((cMax - cBar) / (cMax - cMin) * τ) ∧
          (∀ᵐ t ∂volume.restrict APlus, cTilde ≤ c t) ∧
          (∀ᵐ t ∂volume.restrict AMinus, c t ≤ cTilde) := Iff.rfl

/-- `τ`-periodic bang-bang control taking value `cMin` on `AMinus` and `cMax` on `AMinusᶜ`
within `[0, τ)`, extended `τ`-periodically to `ℝ`. -/
noncomputable def bangCtrl (τ cMin cMax : ℝ) (AMinus : Set ℝ) : ℝ → ℝ :=
  PeriodicExtension.periodicExtend 0 τ
    (fun t ↦ AMinus.indicator (fun _ ↦ cMin) t + AMinusᶜ.indicator (fun _ ↦ cMax) t)

lemma bangCtrl_def (τ cMin cMax : ℝ) (AMinus : Set ℝ) :
    bangCtrl τ cMin cMax AMinus =
      PeriodicExtension.periodicExtend 0 τ
        (fun t ↦ AMinus.indicator (fun _ ↦ cMin) t + AMinusᶜ.indicator (fun _ ↦ cMax) t) := rfl

@[simp, grind =]
lemma bangCtrl_apply (τ cMin cMax : ℝ) (AMinus : Set ℝ) (t : ℝ) :
    bangCtrl τ cMin cMax AMinus t =
      PeriodicExtension.periodicExtend 0 τ
        (fun s ↦ AMinus.indicator (fun _ ↦ cMin) s + AMinusᶜ.indicator (fun _ ↦ cMax) s) t := rfl

lemma bangCtrl_eq_of_mem_Ico {τ cMin cMax : ℝ} {AMinus : Set ℝ} (hτ : 0 < τ)
    {t : ℝ} (ht0 : t ∈ Ico 0 τ) (ht : t ∈ AMinus) :
    bangCtrl τ cMin cMax AMinus t = cMin := by
  rw [bangCtrl_apply, PeriodicExtension.eqOn_periodicExtend_Ico hτ _ (by simpa using ht0)]
  simp [ht]

lemma bangCtrl_eq_of_notMem_Ico {τ cMin cMax : ℝ} {AMinus : Set ℝ} (hτ : 0 < τ)
    {t : ℝ} (ht0 : t ∈ Ico 0 τ) (ht : t ∉ AMinus) :
    bangCtrl τ cMin cMax AMinus t = cMax := by
  rw [bangCtrl_apply, PeriodicExtension.eqOn_periodicExtend_Ico hτ _ (by simpa using ht0)]
  simp [ht]

/-- Predicate identifying `τ`-periodic bang-bang controls switching between `cMin` and `cMax`
with low-phase Lebesgue measure `((cMax - cBar) / (cMax - cMin)) * τ`. -/
def IsBangBangCtrl (τ cMin cMax cBar : ℝ) (c : ℝ → ℝ) : Prop :=
  ∃ AMinus : Set ℝ, NullMeasurableSet AMinus volume ∧ AMinus ⊆ Ico 0 τ ∧
    volume AMinus = ENNReal.ofReal ((cMax - cBar) / (cMax - cMin) * τ) ∧
    c = bangCtrl τ cMin cMax AMinus

lemma isBangBangCtrl_def (τ cMin cMax cBar : ℝ) (c : ℝ → ℝ) :
    IsBangBangCtrl τ cMin cMax cBar c ↔
      ∃ AMinus : Set ℝ, NullMeasurableSet AMinus volume ∧ AMinus ⊆ Ico 0 τ ∧
        volume AMinus = ENNReal.ofReal ((cMax - cBar) / (cMax - cMin) * τ) ∧
        c = bangCtrl τ cMin cMax AMinus := Iff.rfl

@[simp, grind =]
lemma isBangBangCtrl_iff (τ cMin cMax cBar : ℝ) (c : ℝ → ℝ) :
    IsBangBangCtrl τ cMin cMax cBar c ↔
      ∃ AMinus : Set ℝ, NullMeasurableSet AMinus volume ∧ AMinus ⊆ Ico 0 τ ∧
        volume AMinus = ENNReal.ofReal ((cMax - cBar) / (cMax - cMin) * τ) ∧
        c = bangCtrl τ cMin cMax AMinus := Iff.rfl

private lemma integral_Ico_bang_twoVal {τ cMin cMax cBar : ℝ} {AMinus : Set ℝ}
    (hτ : 0 < τ) (hcMinMax : cMin < cMax) (hcBar : cBar ∈ Icc cMin cMax)
    (hAm_null : NullMeasurableSet AMinus volume) (hAm_sub : AMinus ⊆ Ico 0 τ)
    (hAm_vol : volume AMinus = ENNReal.ofReal ((cMax - cBar) / (cMax - cMin) * τ))
    (f : ℝ → ℝ) (c₁ c₂ : ℝ) (hf_eq : ∀ t ∈ Ico 0 τ,
      f t = AMinus.indicator (fun _ ↦ c₁) t + AMinusᶜ.indicator (fun _ ↦ c₂) t) :
    ∫ t in Ico 0 τ, f t =
      ((cMax - cBar) / (cMax - cMin) * τ) * c₁ + ((cBar - cMin) / (cMax - cMin) * τ) * c₂ := by
  obtain ⟨B, hB_sub, hB_meas, hB_ae⟩ := hAm_null.exists_measurable_subset_ae_eq
  have hf_ae : ∀ᵐ t ∂volume.restrict (Ico 0 τ),
      f t = B.indicator (fun _ ↦ c₁) t + Bᶜ.indicator (fun _ ↦ c₂) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae hB_ae] with t ht htmem
    rw [hf_eq t ht]
    by_cases htB : t ∈ B
    · have htA : t ∈ AMinus := by rwa [← htmem]
      simp [htB, htA]
    · have htA : t ∉ AMinus := by rwa [← htmem]
      simp [htB, htA]
  have hint1 : IntegrableOn (B.indicator fun _ ↦ c₁) (Ico 0 τ) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).indicator hB_meas
  have hint2 : IntegrableOn (Bᶜ.indicator fun _ ↦ c₂) (Ico 0 τ) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).indicator hB_meas.compl
  rw [integral_congr_ae hf_ae, integral_add hint1 hint2,
    setIntegral_indicator hB_meas, setIntegral_indicator hB_meas.compl,
    inter_eq_right.2 (hB_sub.trans hAm_sub), ← Set.sdiff_eq, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul]
  have hba : 0 < cMax - cMin := sub_pos.2 hcMinMax
  have hw1 : 0 ≤ (cMax - cBar) / (cMax - cMin) * τ :=
    mul_nonneg (div_nonneg (sub_nonneg.2 hcBar.2) hba.le) hτ.le
  have hw2 : 0 ≤ (cBar - cMin) / (cMax - cMin) * τ :=
    mul_nonneg (div_nonneg (sub_nonneg.2 hcBar.1) hba.le) hτ.le
  have hB_vol : volume B = ENNReal.ofReal ((cMax - cBar) / (cMax - cMin) * τ) :=
    (measure_congr hB_ae).trans hAm_vol
  have hBc_vol : volume (Ico 0 τ \ B) = ENNReal.ofReal ((cBar - cMin) / (cMax - cMin) * τ) := by
    rw [measure_sdiff (hB_sub.trans hAm_sub) hB_meas.nullMeasurableSet
        ((measure_mono (hB_sub.trans hAm_sub)).trans_lt measure_Ico_lt_top).ne,
      Real.volume_Ico, sub_zero, hB_vol, ← ENNReal.ofReal_sub _ hw1]
    congr 1; field_simp [hba.ne']; ring
  rw [Measure.real, hB_vol, ENNReal.toReal_ofReal hw1, Measure.real, hBc_vol,
    ENNReal.toReal_ofReal hw2]

/-- Every bang-bang control `bangCtrl τ cMin cMax AMinus` with target low-phase measure
`((cMax - cBar) / (cMax - cMin)) * τ` belongs to `\mathcal{U}_\tau`. -/
theorem isAdmissibleCtrl_bangCtrl {τ cMin cMax cBar : ℝ} {AMinus : Set ℝ}
    (hτ : 0 < τ) (hcMinMax : cMin < cMax) (hcBar : cBar ∈ Icc cMin cMax)
    (hAm_null : NullMeasurableSet AMinus volume) (hAm_sub : AMinus ⊆ Ico 0 τ)
    (hAm_vol : volume AMinus = ENNReal.ofReal ((cMax - cBar) / (cMax - cMin) * τ)) :
    IsAdmissibleCtrl τ cMin cMax cBar (bangCtrl τ cMin cMax AMinus) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bangCtrl_def]; exact PeriodicExtension.periodic_periodicExtend hτ.ne' _
  · obtain ⟨B, _, hB_meas, hB_ae⟩ := hAm_null.exists_measurable_subset_ae_eq
    have hm : AEStronglyMeasurable
        (fun t ↦ AMinus.indicator (fun _ ↦ cMin) t + AMinusᶜ.indicator (fun _ ↦ cMax) t)
        (volume.restrict (Ico 0 τ)) := by
      have h1 : AEStronglyMeasurable (B.indicator fun _ ↦ cMin) volume :=
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ cMin) volume).indicator
          hB_meas
      have h2 : AEStronglyMeasurable (Bᶜ.indicator fun _ ↦ cMax) volume :=
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ cMax) volume).indicator
          hB_meas.compl
      refine (h1.add h2).restrict.congr (ae_restrict_of_ae ?_)
      filter_upwards [hB_ae] with t ht
      by_cases htB : t ∈ B
      · have htA : t ∈ AMinus := by rwa [← ht]
        simp [htB, htA]
      · have htA : t ∉ AMinus := by rwa [← ht]
        simp [htB, htA]
    rw [bangCtrl_def]; exact aestronglyMeasurable_periodicExtend_Ico hτ hm
  · intro t
    rw [bangCtrl_apply, PeriodicExtension.periodicExtend_apply]
    set w := PeriodicExtension.periodicWrap 0 τ t
    by_cases ht : w ∈ AMinus
    · rw [Set.indicator_of_mem ht, Set.indicator_of_notMem (by simp [ht]), add_zero]
      exact ⟨le_rfl, hcMinMax.le⟩
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_mem (by simp [ht]), zero_add]
      exact ⟨hcMinMax.le, le_rfl⟩
  · rw [intervalIntegral.integral_of_le hτ.le, ← integral_Ico_eq_integral_Ioc]
    have hf_eq : ∀ t ∈ Ico 0 τ, bangCtrl τ cMin cMax AMinus t =
        AMinus.indicator (fun _ ↦ cMin) t + AMinusᶜ.indicator (fun _ ↦ cMax) t := fun t ht ↦ by
      rw [bangCtrl_apply, PeriodicExtension.eqOn_periodicExtend_Ico hτ _ (by simpa using ht)]
    rw [integral_Ico_bang_twoVal hτ hcMinMax hcBar hAm_null hAm_sub hAm_vol _ cMin cMax hf_eq]
    field_simp [hτ.ne', sub_ne_zero.2 hcMinMax.ne']; ring

/-- Exact closed-form cost of any bang-bang control `bangCtrl τ cMin cMax AMinus` for `n ≠ 1`. -/
theorem cost1_bangCtrl_eq {L v k n τ cMin cMax cBar : ℝ} {AMinus : Set ℝ}
    (hτ : 0 < τ) (hcMinMax : cMin < cMax) (hcBar : cBar ∈ Icc cMin cMax) (hn : n ≠ 1)
    (hAm_null : NullMeasurableSet AMinus volume) (hAm_sub : AMinus ⊆ Ico 0 τ)
    (hAm_vol : volume AMinus = ENNReal.ofReal ((cMax - cBar) / (cMax - cMin) * τ)) :
    cost1 L v k n τ (bangCtrl τ cMin cMax AMinus) =
      v * ((cMax - cBar) / (cMax - cMin) * phiFn L v k n cMin +
        (cBar - cMin) / (cMax - cMin) * phiFn L v k n cMax) := by
  have hadm := isAdmissibleCtrl_bangCtrl hτ hcMinMax hcBar hAm_null hAm_sub hAm_vol
  have hf_eq : ∀ t ∈ Ico 0 τ, phiFn L v k n (bangCtrl τ cMin cMax AMinus t) =
      AMinus.indicator (fun _ ↦ phiFn L v k n cMin) t +
        AMinusᶜ.indicator (fun _ ↦ phiFn L v k n cMax) t := fun t ht ↦ by
    by_cases hmem : t ∈ AMinus
    · rw [bangCtrl_eq_of_mem_Ico hτ ht hmem]; simp [hmem]
    · rw [bangCtrl_eq_of_notMem_Ico hτ ht hmem]; simp [hmem]
  rw [cost1_ne_one_eq_phiFn_Ico hτ.le hn hadm.periodic,
    integral_Ico_bang_twoVal hτ hcMinMax hcBar hAm_null hAm_sub hAm_vol _
      (phiFn L v k n cMin) (phiFn L v k n cMax) hf_eq]
  field_simp [hτ.ne']

/-- Sinusoidal periodic control `t ↦ (cMin + cMax)/2 + (cMax - cMin)/2 * sin (2π t / τ)`
of mean `(cMin + cMax) / 2`. -/
noncomputable def sinusoidalCtrl (τ cMin cMax t : ℝ) : ℝ :=
  (cMin + cMax) / 2 + (cMax - cMin) / 2 * Real.sin (2 * Real.pi / τ * t)

lemma sinusoidalCtrl_def (τ cMin cMax t : ℝ) :
    sinusoidalCtrl τ cMin cMax t =
      (cMin + cMax) / 2 + (cMax - cMin) / 2 * Real.sin (2 * Real.pi / τ * t) := rfl

@[simp, grind =]
lemma sinusoidalCtrl_apply (τ cMin cMax t : ℝ) :
    sinusoidalCtrl τ cMin cMax t =
      (cMin + cMax) / 2 + (cMax - cMin) / 2 * Real.sin (2 * Real.pi / τ * t) := rfl

/-- The sinusoidal control `sinusoidalCtrl τ cMin cMax` is admissible with mean
`(cMin + cMax) / 2` whenever `τ > 0` and `cMin ≤ cMax`. -/
theorem sinusoidalCtrl_mem_isAdmissibleCtrl {τ cMin cMax : ℝ}
    (hτ : 0 < τ) (hcMinMax : cMin ≤ cMax) :
    IsAdmissibleCtrl τ cMin cMax ((cMin + cMax) / 2) (sinusoidalCtrl τ cMin cMax) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t; simp only [sinusoidalCtrl_apply]
    rw [show 2 * Real.pi / τ * (t + τ) = 2 * Real.pi / τ * t + 2 * Real.pi by field_simp [hτ.ne'],
      Real.sin_add_two_pi]
  · exact (continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · intro t; simp only [sinusoidalCtrl_apply]
    have hsin := Real.sin_mem_Icc (2 * Real.pi / τ * t)
    constructor <;> nlinarith [hsin.1, hsin.2]
  · have hsin_int : ∫ t in (0 : ℝ)..τ, Real.sin (2 * Real.pi / τ * t) = 0 := by
      have ha : 2 * Real.pi / τ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hτ.ne'
      have hcomp := intervalIntegral.integral_comp_mul_left Real.sin ha (a := 0) (b := τ)
      rw [mul_zero, div_mul_cancel₀ _ hτ.ne', integral_sin, Real.cos_zero, Real.cos_two_pi,
        sub_self, smul_zero] at hcomp
      exact hcomp
    have hadd := intervalIntegral.integral_add
      (f := fun _ : ℝ ↦ (cMin + cMax) / 2)
      (g := fun t : ℝ ↦ (cMax - cMin) / 2 * Real.sin (2 * Real.pi / τ * t))
      ((continuous_const : Continuous (fun _ : ℝ ↦ (cMin + cMax) / 2)).intervalIntegrable
        (μ := volume) 0 τ)
      ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).intervalIntegrable (μ := volume) 0 τ)
    simp only [sinusoidalCtrl_apply]
    rw [hadd, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
      smul_eq_mul, hsin_int, mul_zero, add_zero]
    field_simp [hτ.ne']

/-- When `cBar = (cMin + cMax) / 2`, the sinusoidal control belongs to `\mathcal{A}_{cBar}`
with half-period partition `APlus = [0, τ/2)` and `AMinus = [τ/2, τ)`. -/
theorem sinusoidalCtrl_mem_inClassAC {τ cMin cMax : ℝ} (hτ : 0 < τ) (hcMinMax : cMin < cMax) :
    InClassAC τ cMin cMax ((cMin + cMax) / 2) ((cMin + cMax) / 2)
      (sinusoidalCtrl τ cMin cMax) := by
  have hpi_half : 2 * Real.pi / τ * (τ / 2) = Real.pi := by field_simp [hτ.ne']
  have hpi_two : 2 * Real.pi / τ * τ = 2 * Real.pi := by field_simp [hτ.ne']
  refine ⟨⟨by linarith, by linarith⟩, sinusoidalCtrl_mem_isAdmissibleCtrl hτ hcMinMax.le,
    Ico 0 (τ / 2), Ico (τ / 2) τ, measurableSet_Ico.nullMeasurableSet,
    measurableSet_Ico.nullMeasurableSet, Ico_subset_Ico_right (by linarith),
    Ico_subset_Ico_left (by linarith), ?_, ?_, ?_, ?_, ?_⟩
  · have hinter : Ico (0 : ℝ) (τ / 2) ∩ Ico (τ / 2) τ = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Ico, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    rw [hinter, measure_empty]
  · rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith), Real.volume_Ico, sub_zero]
  · rw [Real.volume_Ico, show (cMax - (cMin + cMax) / 2) / (cMax - cMin) * τ = τ - τ / 2 by
      field_simp [sub_ne_zero.2 hcMinMax.ne']; ring]
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [sinusoidalCtrl_apply]
    have hle : 2 * Real.pi / τ * t ≤ Real.pi := by
      have h1 := mul_le_mul_of_nonneg_left ht.2.le (by positivity : 0 ≤ 2 * Real.pi / τ)
      linarith [hpi_half]
    linarith [mul_nonneg (show (0 : ℝ) ≤ (cMax - cMin) / 2 by linarith)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity [ht.1]) hle)]
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [sinusoidalCtrl_apply]
    have hge : Real.pi ≤ 2 * Real.pi / τ * t := by
      have h1 := mul_le_mul_of_nonneg_left ht.1 (by positivity : 0 ≤ 2 * Real.pi / τ)
      linarith [hpi_half]
    have hle : 2 * Real.pi / τ * t ≤ 2 * Real.pi := by
      have h1 := mul_le_mul_of_nonneg_left ht.2.le (by positivity : 0 ≤ 2 * Real.pi / τ)
      linarith [hpi_two]
    have hsin : Real.sin (2 * Real.pi / τ * t) ≤ 0 := by
      have hsp := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith :
        2 * Real.pi / τ * t - Real.pi ≤ Real.pi)
      rw [Real.sin_sub_pi] at hsp; linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (show (0 : ℝ) ≤ (cMax - cMin) / 2 by linarith) hsin]

end ClassACAndBangBang

/-! ### 6. Optimality Lemmas, Main Theorem, Switching Non-Uniqueness, and Non-Vacuity -/

section OptimalityAndTheorem1

/-- Bang-bang comparison on `\mathcal{A}_{\widetilde{C}}` for `n > 1`: every control `cA`
in `InClassAC τ cMin cMax cBar cTilde` is dominated in cost by a bang-bang control `cB`
switching between `cMin` and `cMax`. -/
theorem lem1_bang_le_inClassAC {L v k n τ cMin cMax cBar cTilde : ℝ} {cA : ℝ → ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hτ : 0 < τ) (hcMin : 0 < cMin)
    (hcMinMax : cMin < cMax) (hn : 1 < n) (hcA : InClassAC τ cMin cMax cBar cTilde cA) :
    ∃ cB : ℝ → ℝ, IsBangBangCtrl τ cMin cMax cBar cB ∧
      cost1 L v k n τ cB ≤ cost1 L v k n τ cA := by
  rcases (inClassAC_iff _ _ _ _ _ _).1 hcA with
    ⟨hcTilde_Icc, hcA_adm, APlus, AMinus, hAp_null, hAm_null, hAp_sub, hAm_sub,
      hinter0, hunion_vol, hAm_vol, hae_p, hae_m⟩
  let cB : ℝ → ℝ := bangCtrl τ cMin cMax AMinus
  have hcBar_mem := hcA_adm.cBar_mem_Icc hτ
  have hcB_adm := isAdmissibleCtrl_bangCtrl hτ hcMinMax hcBar_mem hAm_null hAm_sub hAm_vol
  refine ⟨cB, ⟨AMinus, hAm_null, hAm_sub, hAm_vol, rfl⟩, ?_⟩
  rw [cost1_ne_one_eq_phiFn_Ico hτ.le hn.ne' hcB_adm.periodic,
    cost1_ne_one_eq_phiFn_Ico hτ.le hn.ne' hcA_adm.periodic]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos hv hτ).le
  have hconc := (strictConcaveOn_phiFn hL hv hk hn).concaveOn
  have hanti := antitoneOn_deriv_phiFn hL hv hk hn
  let dΦ : ℝ := deriv (phiFn L v k n) cTilde
  have hae_union : ∀ᵐ t ∂volume.restrict (Ico 0 τ), t ∈ APlus ∪ AMinus := by
    rw [ae_restrict_iff' measurableSet_Ico, ae_iff]
    have h0 : volume (Ico 0 τ \ (APlus ∪ AMinus)) = 0 := by
      rw [measure_sdiff (union_subset hAp_sub hAm_sub) (hAp_null.union hAm_null)
        ((measure_mono (union_subset hAp_sub hAm_sub)).trans_lt measure_Ico_lt_top).ne,
        Real.volume_Ico, sub_zero, hunion_vol, tsub_self]
    exact measure_mono_null (fun t ht ↦ by simp only [mem_ofPred_eq, not_imp] at ht; exact ht) h0
  have hae_disj : ∀ᵐ t ∂volume.restrict (Ico 0 τ), t ∉ APlus ∩ AMinus := by
    rw [ae_iff]
    exact measure_mono_null (fun t ht ↦ by simpa using ht)
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hinter0) bot_le)
  have hae_restrict_imp : ∀ {S : Set ℝ} {P : ℝ → Prop}, NullMeasurableSet S volume →
      (∀ᵐ t ∂volume.restrict S, P t) → ∀ᵐ t ∂volume.restrict (Ico 0 τ), t ∈ S → P t := by
    intro S P hS hP
    obtain ⟨B, _, hB_meas, hB_ae⟩ := hS.exists_measurable_subset_ae_eq
    have hPB : ∀ᵐ t ∂volume.restrict B, P t := Measure.restrict_congr_set hB_ae ▸ hP
    rw [ae_restrict_iff' hB_meas] at hPB
    filter_upwards [ae_restrict_of_ae hPB, ae_restrict_of_ae hB_ae] with t htB ht_eq htS
    exact htB (by rwa [ht_eq])
  have hpt_ae : ∀ᵐ t ∂volume.restrict (Ico 0 τ),
      phiFn L v k n (cB t) - phiFn L v k n (cA t) ≤ dΦ * (cB t - cA t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, hae_union, hae_disj,
      hae_restrict_imp hAp_null hae_p, hae_restrict_imp hAm_null hae_m] with
      t ht h_union h_disj h_p h_m
    have hdiff_cA := (hasDerivAt_phiFn hL hv hk hcMin (hcA_adm.bounds t).1 hn.ne'
      (nonExtinct_of_one_lt hn)).differentiableAt
    refine (sub_le_deriv_mul_sub_of_concaveOn hconc
      (hcMin.trans_le (hcB_adm.bounds t).1) (hcMin.trans_le (hcA_adm.bounds t).1)
      hdiff_cA).trans ?_
    rcases h_union with htAp | htAm
    · have hcB_max : cB t = cMax := bangCtrl_eq_of_notMem_Ico hτ ht fun h ↦ h_disj ⟨htAp, h⟩
      have hsub : 0 ≤ cB t - cA t := by rw [hcB_max]; linarith [(hcA_adm.bounds t).2]
      exact mul_le_mul_of_nonneg_right
        (hanti (hcMin.trans_le hcTilde_Icc.1) (hcMin.trans_le (hcA_adm.bounds t).1) (h_p htAp))
        hsub
    · have hcB_min : cB t = cMin := bangCtrl_eq_of_mem_Ico hτ ht htAm
      have hsub : cB t - cA t ≤ 0 := by rw [hcB_min]; linarith [(hcA_adm.bounds t).1]
      exact mul_le_mul_of_nonpos_right
        (hanti (hcMin.trans_le (hcA_adm.bounds t).1) (hcMin.trans_le hcTilde_Icc.1) (h_m htAm))
        hsub
  have hint_phiB := integrableOn_phiFn_comp (τ := τ) hL hv hk hcMin hcMinMax.le hn.ne'
    (nonExtinct_of_one_lt hn) hcB_adm.aestronglyMeasurable hcB_adm.bounds
  have hint_phiA := integrableOn_phiFn_comp (τ := τ) hL hv hk hcMin hcMinMax.le hn.ne'
    (nonExtinct_of_one_lt hn) hcA_adm.aestronglyMeasurable hcA_adm.bounds
  have hint_le := integral_mono_ae (hint_phiB.sub hint_phiA)
    (((hcB_adm.integrableOn_Ico).sub hcA_adm.integrableOn_Ico).const_mul dΦ) hpt_ae
  have hlin_zero : ∫ t in Ico 0 τ, dΦ * (cB t - cA t) = 0 := by
    rw [integral_const_mul, integral_sub hcB_adm.integrableOn_Ico hcA_adm.integrableOn_Ico,
      hcB_adm.integral_Ico_eq hτ, hcA_adm.integral_Ico_eq hτ, sub_self, mul_zero]
  change (∫ t in Ico 0 τ, (phiFn L v k n (cB t) - phiFn L v k n (cA t))) ≤
    ∫ t in Ico 0 τ, dΦ * (cB t - cA t) at hint_le
  rw [integral_sub hint_phiB hint_phiA, hlin_zero, sub_nonpos] at hint_le
  exact hint_le

/-- Every admissible control `u ∈ \mathcal{U}_\tau` (`cMin < cMax`) belongs to
`\mathcal{A}_{\widetilde{C}}` for some interior threshold `cTilde ∈ (cMin, cMax)`. -/
theorem lem2_admissible_mem_inClassAC {τ cMin cMax cBar : ℝ} {u : ℝ → ℝ}
    (hτ : 0 < τ) (hcMinMax : cMin < cMax) (hu : IsAdmissibleCtrl τ cMin cMax cBar u) :
    ∃ cTilde ∈ Ioo cMin cMax, InClassAC τ cMin cMax cBar cTilde u := by
  obtain ⟨cTilde, APlus, AMinus, hcT_mem, hAp_m, hAm_m, hAp_s, hAm_s, hdisj, hunion,
      hae_p, hae_m, hAm_vol⟩ :=
    exists_quantile_partition_Ico hτ hcMinMax hu.aestronglyMeasurable.restrict
      (ae_of_all _ hu.bounds) (hu.mean_Ico_eq hτ.le)
  refine ⟨cTilde, hcT_mem, ⟨hcT_mem.1.le, hcT_mem.2.le⟩, hu, APlus, AMinus,
    hAp_m.nullMeasurableSet, hAm_m.nullMeasurableSet, hAp_s, hAm_s, ?_, ?_, hAm_vol, hae_p, hae_m⟩
  · rw [hdisj.inter_eq, measure_empty]
  · rw [hunion, Real.volume_Ico, sub_zero]

/-- All admissible controls in `\mathcal{U}_\tau` give the same outlet cost when `n = 1`. -/
theorem th1_part1 (L v k : ℝ) {τ cMin cMax cBar : ℝ} {c₀ c₁ : ℝ → ℝ}
    (hc₀ : IsAdmissibleCtrl τ cMin cMax cBar c₀)
    (hc₁ : IsAdmissibleCtrl τ cMin cMax cBar c₁) :
    cost1 L v k 1 τ c₀ = cost1 L v k 1 τ c₁ := by
  rw [cost1_one_eq L v k hc₀, cost1_one_eq L v k hc₁]

/-- Disproof of the extra `1 / τ` factor in the `n = 1` outlet cost formula: for
`L = v = k = n = 1`, `τ = 2`, `cMin = 1/2`, `cMax = 2`, `cBar = 1`, and constant admissible
control `c₀ ≡ 1`, `cost1 1 1 1 1 2 (fun _ ↦ 1) = exp (-1)` strictly exceeds `(1 / 2) * exp (-1)`. -/
theorem erratum_th1_one_proof_tau_disproof :
    IsAdmissibleCtrl 2 (1 / 2) 2 1 (fun _ ↦ 1) ∧
    cost1 1 1 1 1 2 (fun _ ↦ 1) = 1 * Real.exp (-1) * 1 ∧
    (1 : ℝ) / 2 * Real.exp (-(1 * 1 / 1)) * 1 < cost1 1 1 1 1 2 (fun _ ↦ 1) ∧
    cost1 1 1 1 1 2 (fun _ ↦ 1) ≠ (1 : ℝ) / 2 * Real.exp (-(1 * 1 / 1)) * 1 := by
  have hc₀_adm : IsAdmissibleCtrl 2 (1 / 2) 2 1 (fun _ ↦ 1) :=
    isAdmissibleCtrl_const (by norm_num) ⟨by norm_num, by norm_num⟩
  have hcost : cost1 1 1 1 1 2 (fun _ ↦ 1) = 1 * Real.exp (-1) * 1 := by
    rw [cost1_one_eq 1 1 1 hc₀_adm, show -((1 : ℝ) / 1) * 1 = -1 by norm_num]
  have hlt : (1 : ℝ) / 2 * Real.exp (-(1 * 1 / 1)) * 1 < cost1 1 1 1 1 2 (fun _ ↦ 1) := by
    rw [hcost, show -(1 * 1 / 1 : ℝ) = -1 by norm_num]
    linarith [Real.exp_pos (-1)]
  exact ⟨hc₀_adm, hcost, hlt, hlt.ne'⟩

/-- For `0 < n < 1` under non-extinction, the constant steady-state control `cBar` is
admissible and minimizes `cost1` among all admissible controls. -/
theorem th1_part2 {L v k n τ cMin cMax cBar : ℝ} {c₀ : ℝ → ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hτ : 0 < τ) (hcMin : 0 < cMin)
    (hn0 : 0 < n) (hn1 : n < 1)
    (hdom : (v / (k * L * (1 - n))) ^ (-((1 - n)⁻¹)) < cMin)
    (hc₀ : IsAdmissibleCtrl τ cMin cMax cBar c₀) :
    IsAdmissibleCtrl τ cMin cMax cBar (fun _ ↦ cBar) ∧
      cost1 L v k n τ (fun _ ↦ cBar) ≤ cost1 L v k n τ c₀ := by
  have hcBar_mem := hc₀.cBar_mem_Icc hτ
  have hconst_adm := isAdmissibleCtrl_const hτ.ne' hcBar_mem
  have hne := (nonExtinct_lt_one_iff_rpow_lt hL hv hk hn1 hcMin).2 hdom
  have hconv := (strictConvexOn_phiFn hL hv hk hn0 hn1 hcMin hne).convexOn
  have hdiff_cBar := (hasDerivAt_phiFn hL hv hk hcMin hcBar_mem.1 hn1.ne hne).differentiableAt
  refine ⟨hconst_adm, ?_⟩
  rw [cost1_ne_one_eq_phiFn_Ico hτ.le hn1.ne hconst_adm.periodic,
    cost1_ne_one_eq_phiFn_Ico hτ.le hn1.ne hc₀.periodic]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos hv hτ).le
  let dΦ : ℝ := deriv (phiFn L v k n) cBar
  have hint_phi := integrableOn_phiFn_comp (τ := τ) hL hv hk hcMin
    (hcBar_mem.1.trans hcBar_mem.2) hn1.ne hne hc₀.aestronglyMeasurable hc₀.bounds
  have hint_mono := setIntegral_mono_on
    (((hc₀.integrableOn_Ico).sub (integrableOn_const (hs := measure_Ico_lt_top.ne))).const_mul dΦ)
    (hint_phi.sub (integrableOn_const (hs := measure_Ico_lt_top.ne))) measurableSet_Ico
    fun t _ ↦ deriv_mul_sub_le_sub_of_convexOn hconv (hc₀.bounds t).1 hcBar_mem.1 hdiff_cBar
  have hlin_zero : ∫ t in Ico 0 τ, dΦ * (c₀ t - cBar) = 0 := by
    rw [integral_const_mul, integral_sub hc₀.integrableOn_Ico
      (integrableOn_const (hs := measure_Ico_lt_top.ne)), setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hτ.le, hc₀.integral_Ico_eq hτ]
    ring
  change (∫ t in Ico 0 τ, dΦ * (c₀ t - cBar)) ≤
    ∫ t in Ico 0 τ, (phiFn L v k n (c₀ t) - phiFn L v k n cBar) at hint_mono
  rw [hlin_zero, integral_sub hint_phi (integrableOn_const (hs := measure_Ico_lt_top.ne)),
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal hτ.le] at hint_mono
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal hτ.le]
  linarith

/-- Strict optimality of the steady-state control for `0 < n < 1` under non-extinction whenever
`c₀` is not a.e. equal to `cBar` on `[0, τ)`. -/
theorem th1_part2_strict {L v k n τ cMin cMax cBar : ℝ} {c₀ : ℝ → ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hτ : 0 < τ) (hcMin : 0 < cMin)
    (hn0 : 0 < n) (hn1 : n < 1)
    (hdom : (v / (k * L * (1 - n))) ^ (-((1 - n)⁻¹)) < cMin)
    (hc₀ : IsAdmissibleCtrl τ cMin cMax cBar c₀)
    (hne_ae : ¬ (c₀ =ᵐ[volume.restrict (Ico 0 τ)] fun _ ↦ cBar)) :
    cost1 L v k n τ (fun _ ↦ cBar) < cost1 L v k n τ c₀ := by
  refine lt_of_le_of_ne (th1_part2 hL hv hk hτ hcMin hn0 hn1 hdom hc₀).2 ?_
  intro heq
  have hcBar_mem := hc₀.cBar_mem_Icc hτ
  have hconst_adm := isAdmissibleCtrl_const hτ.ne' hcBar_mem
  have hne := (nonExtinct_lt_one_iff_rpow_lt hL hv hk hn1 hcMin).2 hdom
  have hsconv := strictConvexOn_phiFn hL hv hk hn0 hn1 hcMin hne
  have hdiff_cBar := (hasDerivAt_phiFn hL hv hk hcMin hcBar_mem.1 hn1.ne hne).differentiableAt
  rw [cost1_ne_one_eq_phiFn_Ico hτ.le hn1.ne hconst_adm.periodic,
    cost1_ne_one_eq_phiFn_Ico hτ.le hn1.ne hc₀.periodic] at heq
  have hint_eq := mul_left_cancel₀ (div_pos hv hτ).ne' heq
  let dΦ : ℝ := deriv (phiFn L v k n) cBar
  let g : ℝ → ℝ := fun t ↦ phiFn L v k n (c₀ t) - phiFn L v k n cBar - dΦ * (c₀ t - cBar)
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦ by
    have h := deriv_mul_sub_le_sub_of_convexOn hsconv.convexOn (hc₀.bounds t).1 hcBar_mem.1
      hdiff_cBar
    dsimp only [g, dΦ]; linarith
  have hint_phi := integrableOn_phiFn_comp (τ := τ) hL hv hk hcMin
    (hcBar_mem.1.trans hcBar_mem.2) hn1.ne hne hc₀.aestronglyMeasurable hc₀.bounds
  have hint_const : IntegrableOn (fun _ ↦ phiFn L v k n cBar) (Ico 0 τ) volume :=
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  have hint_lin : IntegrableOn (fun t ↦ dΦ * (c₀ t - cBar)) (Ico 0 τ) volume :=
    ((hc₀.integrableOn_Ico).sub (integrableOn_const (hs := measure_Ico_lt_top.ne))).const_mul dΦ
  have hint_diff : IntegrableOn (fun t ↦ phiFn L v k n (c₀ t) - phiFn L v k n cBar)
      (Ico 0 τ) volume := hint_phi.sub hint_const
  have hg_zero : ∫ t in Ico 0 τ, g t = 0 := by
    have hlin_zero : ∫ t in Ico 0 τ, dΦ * (c₀ t - cBar) = 0 := by
      rw [integral_const_mul, integral_sub hc₀.integrableOn_Ico
        (integrableOn_const (hs := measure_Ico_lt_top.ne)), setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hτ.le,
        hc₀.integral_Ico_eq hτ]
      ring
    change ∫ t in Ico 0 τ,
      ((phiFn L v k n (c₀ t) - phiFn L v k n cBar) - dΦ * (c₀ t - cBar)) = 0
    rw [integral_sub hint_diff hint_lin, integral_sub hint_phi hint_const,
      hlin_zero, ← hint_eq, sub_self, sub_zero]
  have hae_g := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nonneg)
    (hint_diff.sub hint_lin)).1 hg_zero
  apply hne_ae
  filter_upwards [hae_g] with t hgt
  by_contra hne_t
  have hstrict := deriv_mul_sub_lt_sub_of_strictConvexOn hsconv (hc₀.bounds t).1 hcBar_mem.1
    hne_t hdiff_cBar
  have hgt_zero : g t = 0 := hgt
  dsimp only [g, dΦ] at hgt_zero; linarith

/-- Disproof of the strict Jensen inequality at the steady-state control in the sublinear
regime (`0 < n < 1`): for `L = 1, v = 1, k = 1, n = 1/2, τ = 1, cMin = 1, cMax = 3, cBar = 2`,
the constant control `c₀ ≡ 2` is admissible and satisfies non-extinction, yet yields equality
`(1 / τ) ∫₀^τ phiFn(c₀(t)) dt = phiFn(cBar)` rather than strict inequality. -/
theorem erratum_th1_part2_jensen_steady_disproof :
    ((1 : ℝ) / (1 * 1 * (1 - 1 / 2))) ^ (-((1 - (1 / 2 : ℝ))⁻¹)) < 1 ∧
    IsAdmissibleCtrl 1 1 3 2 (fun _ ↦ 2) ∧
    (1 / (1 : ℝ)) * ∫ t in (0 : ℝ)..1, phiFn 1 1 1 (1 / 2) ((fun _ ↦ (2 : ℝ)) t) =
      phiFn 1 1 1 (1 / 2) 2 ∧
    ¬ (phiFn 1 1 1 (1 / 2) 2 <
        (1 / (1 : ℝ)) * ∫ t in (0 : ℝ)..1, phiFn 1 1 1 (1 / 2) ((fun _ ↦ (2 : ℝ)) t)) := by
  have hdom : ((1 : ℝ) / (1 * 1 * (1 - 1 / 2))) ^ (-((1 - (1 / 2 : ℝ))⁻¹)) < 1 := by
    rw [show (1 : ℝ) / (1 * 1 * (1 - 1 / 2)) = 2 by norm_num,
      show -((1 - (1 / 2 : ℝ))⁻¹) = (-2 : ℝ) by norm_num,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hc₀_adm : IsAdmissibleCtrl 1 1 3 2 (fun _ ↦ 2) :=
    isAdmissibleCtrl_const one_ne_zero ⟨by norm_num, by norm_num⟩
  have heq : (1 / (1 : ℝ)) * ∫ t in (0 : ℝ)..1, phiFn 1 1 1 (1 / 2) ((fun _ ↦ (2 : ℝ)) t) =
      phiFn 1 1 1 (1 / 2) 2 := by
    rw [one_div_one, one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  exact ⟨hdom, hc₀_adm, heq, by rw [heq]; exact lt_irrefl _⟩

/-- For `n > 1`, every bang-bang control in `IsBangBangCtrl` is admissible and achieves cost
at most `cost1 L v k n τ c₀` for every admissible `c₀`. -/
theorem th1_part3 {L v k n τ cMin cMax cBar : ℝ} {c₀ cB : ℝ → ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hτ : 0 < τ) (hcMin : 0 < cMin)
    (hcMinMax : cMin < cMax) (hn : 1 < n)
    (hc₀ : IsAdmissibleCtrl τ cMin cMax cBar c₀)
    (hcB : IsBangBangCtrl τ cMin cMax cBar cB) :
    IsAdmissibleCtrl τ cMin cMax cBar cB ∧ cost1 L v k n τ cB ≤ cost1 L v k n τ c₀ := by
  have hcBar_mem := hc₀.cBar_mem_Icc hτ
  rcases (isBangBangCtrl_iff _ _ _ _ _).1 hcB with ⟨AMinus, hAm_null, hAm_sub, hAm_vol, rfl⟩
  refine ⟨isAdmissibleCtrl_bangCtrl hτ hcMinMax hcBar_mem hAm_null hAm_sub hAm_vol, ?_⟩
  obtain ⟨_, _, hc₀_AC⟩ := lem2_admissible_mem_inClassAC hτ hcMinMax hc₀
  obtain ⟨cB', hcB'_bang, hcB'_le⟩ := lem1_bang_le_inClassAC hL hv hk hτ hcMin hcMinMax hn hc₀_AC
  rcases (isBangBangCtrl_iff _ _ _ _ _).1 hcB'_bang with
    ⟨AMinus', hAm'_null, hAm'_sub, hAm'_vol, rfl⟩
  rw [cost1_bangCtrl_eq hτ hcMinMax hcBar_mem hn.ne' hAm_null hAm_sub hAm_vol,
    ← cost1_bangCtrl_eq hτ hcMinMax hcBar_mem hn.ne' hAm'_null hAm'_sub hAm'_vol]
  exact hcB'_le

/-- Strict improvement of any bang-bang control over the steady-state control `cBar` when
`n > 1` and `cBar ∈ (cMin, cMax)`. -/
theorem th1_part3_lt_steady {L v k n τ cMin cMax cBar : ℝ} {cB : ℝ → ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hτ : 0 < τ) (hcMin : 0 < cMin)
    (hcMinMax : cMin < cMax) (hcBar : cBar ∈ Ioo cMin cMax) (hn : 1 < n)
    (hcB : IsBangBangCtrl τ cMin cMax cBar cB) :
    cost1 L v k n τ cB < cost1 L v k n τ (fun _ ↦ cBar) := by
  rcases (isBangBangCtrl_iff _ _ _ _ _).1 hcB with ⟨AMinus, hAm_null, hAm_sub, hAm_vol, rfl⟩
  have hcBar_Icc : cBar ∈ Icc cMin cMax := ⟨hcBar.1.le, hcBar.2.le⟩
  have hconst_eq : (v / τ) * (τ * phiFn L v k n cBar) = v * phiFn L v k n cBar := by
    field_simp [hτ.ne']
  rw [cost1_bangCtrl_eq hτ hcMinMax hcBar_Icc hn.ne' hAm_null hAm_sub hAm_vol,
    cost1_ne_one_eq_phiFn_Ico hτ.le hn.ne' (isAdmissibleCtrl_const hτ.ne' hcBar_Icc).periodic,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal hτ.le, hconst_eq]
  have hsec := secantLine_lt_of_strictConcaveOn (strictConcaveOn_phiFn hL hv hk hn)
    hcMin (hcMin.trans hcMinMax) hcMinMax hcBar.1 hcBar.2
  rw [← show secantLine (phiFn L v k n) cMin cMax cBar =
      (cMax - cBar) / (cMax - cMin) * phiFn L v k n cMin +
        (cBar - cMin) / (cMax - cMin) * phiFn L v k n cMax by
      rw [secantLine_apply]; field_simp [sub_ne_zero.2 hcMinMax.ne']; ring]
  exact mul_lt_mul_of_pos_left hsec hv

/-- Single-switching bang-bang representative (`\tau^* = ((cMax - cBar) / (cMax - cMin)) \tau`):
equals `cMin` on `[0, \tau^*)` and `cMax` on `[\tau^*, \tau)`, extended `\tau`-periodically. -/
noncomputable def oneSwitchCtrl (τ cMin cMax cBar : ℝ) : ℝ → ℝ :=
  bangCtrl τ cMin cMax (Ico 0 ((cMax - cBar) / (cMax - cMin) * τ))

lemma oneSwitchCtrl_def (τ cMin cMax cBar : ℝ) :
    oneSwitchCtrl τ cMin cMax cBar =
      bangCtrl τ cMin cMax (Ico 0 ((cMax - cBar) / (cMax - cMin) * τ)) := rfl

@[simp, grind =]
lemma oneSwitchCtrl_apply (τ cMin cMax cBar t : ℝ) :
    oneSwitchCtrl τ cMin cMax cBar t =
      bangCtrl τ cMin cMax (Ico 0 ((cMax - cBar) / (cMax - cMin) * τ)) t := rfl

/-- The single-switching representative `oneSwitchCtrl τ cMin cMax cBar` satisfies `IsBangBangCtrl`
whenever `τ > 0`, `cMin < cMax`, and `cBar ∈ [cMin, cMax]`. -/
theorem oneSwitchCtrl_mem_isBangBangCtrl {τ cMin cMax cBar : ℝ}
    (hτ : 0 < τ) (hcMinMax : cMin < cMax) (hcBar : cBar ∈ Icc cMin cMax) :
    IsBangBangCtrl τ cMin cMax cBar (oneSwitchCtrl τ cMin cMax cBar) := by
  have hfrac_le : (cMax - cBar) / (cMax - cMin) ≤ 1 := by
    rw [div_le_one (sub_pos.2 hcMinMax)]; linarith [hcBar.1]
  refine ⟨Ico 0 ((cMax - cBar) / (cMax - cMin) * τ), measurableSet_Ico.nullMeasurableSet,
    Ico_subset_Ico_right (mul_le_of_le_one_left hτ.le hfrac_le), ?_, rfl⟩
  rw [Real.volume_Ico, sub_zero]

/-- Non-uniqueness of optimal bang-bang controls when `cBar ∈ (cMin, cMax)` and `n > 1`:
shifting the switching interval to `[τ - τ*, τ)` yields a control in `IsBangBangCtrl` that is
not a.e. equal to `oneSwitchCtrl` on `[0, τ)` (nor on `ℝ`) while achieving the exact same
optimal cost. -/
theorem th1_non_unique_optimal_one_switch {L v k n τ cMin cMax cBar : ℝ}
    (hL : 0 < L) (hv : 0 < v) (hk : 0 < k) (hτ : 0 < τ) (hcMin : 0 < cMin)
    (hcMinMax : cMin < cMax) (hcBar : cBar ∈ Ioo cMin cMax) (hn : 1 < n) :
    ∃ c₂ : ℝ → ℝ,
      IsBangBangCtrl τ cMin cMax cBar c₂ ∧
      IsAdmissibleCtrl τ cMin cMax cBar c₂ ∧
      ¬ (oneSwitchCtrl τ cMin cMax cBar =ᵐ[volume.restrict (Ico 0 τ)] c₂) ∧
      ¬ (oneSwitchCtrl τ cMin cMax cBar =ᵐ[volume] c₂) ∧
      cost1 L v k n τ c₂ = cost1 L v k n τ (oneSwitchCtrl τ cMin cMax cBar) ∧
      ∀ c₀, IsAdmissibleCtrl τ cMin cMax cBar c₀ → cost1 L v k n τ c₂ ≤ cost1 L v k n τ c₀ := by
  let τStar : ℝ := (cMax - cBar) / (cMax - cMin) * τ
  have hba : 0 < cMax - cMin := sub_pos.2 hcMinMax
  have hτStar_pos : 0 < τStar := mul_pos (div_pos (sub_pos.2 hcBar.2) hba) hτ
  have hτStar_lt : τStar < τ :=
    mul_lt_of_lt_one_left hτ (by rw [div_lt_one hba]; linarith [hcBar.1])
  let A₂ : Set ℝ := Ico (τ - τStar) τ
  let c₂ : ℝ → ℝ := bangCtrl τ cMin cMax A₂
  have hcBar_Icc : cBar ∈ Icc cMin cMax := ⟨hcBar.1.le, hcBar.2.le⟩
  have hA₂_sub : A₂ ⊆ Ico 0 τ := Ico_subset_Ico_left (by linarith)
  have hA₂_vol : volume A₂ = ENNReal.ofReal τStar := by
    dsimp only [A₂]; rw [Real.volume_Ico, show τ - (τ - τStar) = τStar by ring]
  have hc₂_bang : IsBangBangCtrl τ cMin cMax cBar c₂ :=
    ⟨A₂, measurableSet_Ico.nullMeasurableSet, hA₂_sub, hA₂_vol, rfl⟩
  have hnot_ae_Ico : ¬ (oneSwitchCtrl τ cMin cMax cBar =ᵐ[volume.restrict (Ico 0 τ)] c₂) := by
    intro hae
    let a : ℝ := min τStar (τ - τStar)
    have ha_sub : Ico 0 a ⊆ Ico 0 τ :=
      Ico_subset_Ico_right ((min_le_left _ _).trans hτStar_lt.le)
    have hvol_pos : 0 < (volume.restrict (Ico 0 τ)) (Ico 0 a) := by
      rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 ha_sub, Real.volume_Ico,
        sub_zero]
      exact ENNReal.ofReal_pos.2 (lt_min hτStar_pos (sub_pos.2 hτStar_lt))
    have hnonempty : (Ico 0 a ∩ {t | oneSwitchCtrl τ cMin cMax cBar t = c₂ t}).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hsub : Ico 0 a ⊆ {t | oneSwitchCtrl τ cMin cMax cBar t ≠ c₂ t} := fun t ht heq ↦
        Set.eq_empty_iff_forall_notMem.1 hempty t ⟨ht, heq⟩
      exact hvol_pos.ne' (measure_mono_null hsub (ae_iff.1 hae))
    obtain ⟨t, ht_a, ht_eq⟩ := hnonempty
    change oneSwitchCtrl τ cMin cMax cBar t = c₂ t at ht_eq
    have hval1 : oneSwitchCtrl τ cMin cMax cBar t = cMin := by
      rw [oneSwitchCtrl_apply]
      exact bangCtrl_eq_of_mem_Ico hτ (ha_sub ht_a) ⟨ht_a.1, ht_a.2.trans_le (min_le_left _ _)⟩
    have hval2 : c₂ t = cMax := bangCtrl_eq_of_notMem_Ico hτ (ha_sub ht_a) fun hmem ↦
      (ht_a.2.trans_le (min_le_right _ _)).not_ge hmem.1
    rw [hval1, hval2] at ht_eq; exact hcMinMax.ne ht_eq
  have hcost_eq : cost1 L v k n τ c₂ = cost1 L v k n τ (oneSwitchCtrl τ cMin cMax cBar) := by
    rw [cost1_bangCtrl_eq hτ hcMinMax hcBar_Icc hn.ne' measurableSet_Ico.nullMeasurableSet
        hA₂_sub hA₂_vol,
      oneSwitchCtrl_def,
      cost1_bangCtrl_eq hτ hcMinMax hcBar_Icc hn.ne' measurableSet_Ico.nullMeasurableSet
        (Ico_subset_Ico_right hτStar_lt.le) (by rw [Real.volume_Ico, sub_zero])]
  exact ⟨c₂, hc₂_bang, isAdmissibleCtrl_bangCtrl hτ hcMinMax hcBar_Icc
    measurableSet_Ico.nullMeasurableSet hA₂_sub hA₂_vol,
    hnot_ae_Ico, fun h ↦ hnot_ae_Ico (ae_restrict_of_ae h), hcost_eq,
    fun c₀ hc₀ ↦ (th1_part3 hL hv hk hτ hcMin hcMinMax hn hc₀ hc₂_bang).2⟩

/-- Concrete intended-domain non-vacuity witness for the sublinear regime `0 < n < 1`:
`L = 1, v = 1, k = 1, n = 1/2, τ = 1, cMin = 1, cMax = 3, cBar = 2` with the non-constant
sinusoidal control `sinusoidalCtrl 1 1 3`, achieving strictly larger cost than steady state. -/
theorem exists_th1_part2_witness :
    ∃ (L v k n τ cMin cMax cBar : ℝ) (c₀ : ℝ → ℝ),
      0 < L ∧ 0 < v ∧ 0 < k ∧ 0 < τ ∧ 0 < cMin ∧ cMin < cMax ∧
      cBar ∈ Ioo cMin cMax ∧ 0 < n ∧ n < 1 ∧
      (v / (k * L * (1 - n))) ^ (-((1 - n)⁻¹)) < cMin ∧
      IsAdmissibleCtrl τ cMin cMax cBar c₀ ∧
      IsAdmissibleCtrl τ cMin cMax cBar (fun _ ↦ cBar) ∧
      cost1 L v k n τ (fun _ ↦ cBar) < cost1 L v k n τ c₀ := by
  let c₀ : ℝ → ℝ := sinusoidalCtrl 1 1 3
  have hc₀_adm : IsAdmissibleCtrl 1 1 3 2 c₀ := by
    simpa [c₀, show ((1 : ℝ) + 3) / 2 = 2 by norm_num] using
      sinusoidalCtrl_mem_isAdmissibleCtrl (τ := 1) (cMin := 1) (cMax := 3) zero_lt_one
        (by norm_num)
  have hdom : ((1 : ℝ) / (1 * 1 * (1 - 1 / 2))) ^ (-((1 - (1 / 2 : ℝ))⁻¹)) < 1 := by
    rw [show (1 : ℝ) / (1 * 1 * (1 - 1 / 2)) = 2 by norm_num,
      show -((1 - (1 / 2 : ℝ))⁻¹) = (-2 : ℝ) by norm_num,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hne_ae : ¬ (c₀ =ᵐ[volume.restrict (Ico 0 1)] fun _ ↦ (2 : ℝ)) := by
    intro hae
    have hcont : Continuous c₀ := continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hval : c₀ (1 / 4) = 3 := by
      simp only [c₀, sinusoidalCtrl_apply]
      rw [show 2 * Real.pi / 1 * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
    have hopen : IsOpen {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ c₀ t ≠ 2} :=
      isOpen_Ioo.inter (isOpen_ne_fun hcont continuous_const)
    have hmem : (1 / 4 : ℝ) ∈ {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ c₀ t ≠ 2} :=
      ⟨⟨by norm_num, by norm_num⟩, by rw [hval]; norm_num⟩
    have hne_set : ({t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ c₀ t ≠ 2} : Set ℝ).Nonempty := ⟨1 / 4, hmem⟩
    have hpos : 0 < volume {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ c₀ t ≠ 2} :=
      hopen.measure_pos volume hne_set
    have hzero : volume (Ico (0 : ℝ) 1 ∩ {t | c₀ t ≠ 2}) = 0 := by
      have h := ae_iff.1 hae; rwa [Measure.restrict_apply' measurableSet_Ico, inter_comm] at h
    have hsub : {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ c₀ t ≠ 2} ⊆ Ico (0 : ℝ) 1 ∩ {t | c₀ t ≠ 2} :=
      fun _ ht ↦ ⟨Ioo_subset_Ico_self ht.1, ht.2⟩
    exact hpos.ne' (measure_mono_null hsub hzero)
  have hpart2 := th1_part2 (L := 1) (v := 1) (k := 1) (n := 1 / 2) (τ := 1)
    (cMin := 1) (cMax := 3) (cBar := 2) zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one (by norm_num) (by norm_num) hdom hc₀_adm
  have hstrict := th1_part2_strict (L := 1) (v := 1) (k := 1) (n := 1 / 2) (τ := 1)
    (cMin := 1) (cMax := 3) (cBar := 2) zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one (by norm_num) (by norm_num) hdom hc₀_adm hne_ae
  exact ⟨1, 1, 1, 1 / 2, 1, 1, 3, 2, c₀, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, hdom,
    hc₀_adm, hpart2.1, hstrict⟩

/-- Concrete intended-domain non-vacuity witness for the superlinear regime `n > 1`:
`L = 1, v = 1, k = 1, n = 2, τ = 1, cMin = 1, cMax = 3, cBar = 2`, comparing the
single-switching bang-bang control `oneSwitchCtrl 1 1 3 2` against `sinusoidalCtrl 1 1 3` and the
steady-state control `2`. -/
theorem exists_th1_part3_witness :
    ∃ (L v k n τ cMin cMax cBar : ℝ) (c₀ cB : ℝ → ℝ),
      0 < L ∧ 0 < v ∧ 0 < k ∧ 0 < τ ∧ 0 < cMin ∧ cMin < cMax ∧
      cBar ∈ Ioo cMin cMax ∧ 1 < n ∧
      IsAdmissibleCtrl τ cMin cMax cBar c₀ ∧
      IsBangBangCtrl τ cMin cMax cBar cB ∧
      IsAdmissibleCtrl τ cMin cMax cBar cB ∧
      cost1 L v k n τ cB < cost1 L v k n τ (fun _ ↦ cBar) ∧
      cost1 L v k n τ cB ≤ cost1 L v k n τ c₀ := by
  let c₀ : ℝ → ℝ := sinusoidalCtrl 1 1 3
  let cB : ℝ → ℝ := oneSwitchCtrl 1 1 3 2
  have hc₀_adm : IsAdmissibleCtrl 1 1 3 2 c₀ := by
    simpa [c₀, show ((1 : ℝ) + 3) / 2 = 2 by norm_num] using
      sinusoidalCtrl_mem_isAdmissibleCtrl (τ := 1) (cMin := 1) (cMax := 3) zero_lt_one
        (by norm_num)
  have hcB_bang : IsBangBangCtrl 1 1 3 2 cB :=
    oneSwitchCtrl_mem_isBangBangCtrl zero_lt_one (by norm_num) ⟨by norm_num, by norm_num⟩
  have hpart3 := th1_part3 (L := 1) (v := 1) (k := 1) (n := 2) (τ := 1)
    (cMin := 1) (cMax := 3) (cBar := 2) zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one (by norm_num) (by norm_num) hc₀_adm hcB_bang
  have hlt_steady := th1_part3_lt_steady (L := 1) (v := 1) (k := 1) (n := 2) (τ := 1)
    (cMin := 1) (cMax := 3) (cBar := 2) zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) hcB_bang
  exact ⟨1, 1, 1, 2, 1, 1, 3, 2, c₀, cB, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    hc₀_adm, hcB_bang, hpart3.1, hlt_steady, hpart3.2⟩

end OptimalityAndTheorem1

end Papers.arxiv_2308_04804.PlugFlowReactor
