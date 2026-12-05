module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "Rigorous estimates for the
quasi-steady state approximation of the Michaelis--Menten reaction mechanism at low enzyme
concentrations", arXiv:2305.12602 (staged 2023-05-21), https://arxiv.org/abs/2305.12602.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2305_12602.SlowErrorAndEarlyQSS

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# Remaining Section 3 Bounds and Section 4 Applications (`e₀ → 0⁺`)

Formalization of the remaining Section 3 remarks and benchmark example, plus Section 4 (`e₀ → 0⁺`
asymptotics and trajectory error limits) of Eilertsen, Schnell, and Walcher (2023) under standard
Lean axioms:
1. Initial derivatives of global exponential bounds (`Remark~\ref{badsestrem}`), linear upper
   barrier `lowerLinLStar`, onset time `tOns` (`Remark~\ref{lcuberem}`), transient depletion
   bounds (`Remark~\ref{nossltime}`, `Remark~\ref{badsellrem}`), and benchmark example
   (`C^* ≤ 250`, `q = 0.97`).
2. Canonical solution selectors (`mmSolS`, `mmSolC`, `tCrossVal`, `sCrossVal`), Section 4 scales,
   `e₀ → 0⁺` asymptotic limits, depletion sandwiches, early-QSSA
   `ε_{opt}` limit (`Remark~\ref{estimate}`(a)), and §§4.3–4.4 trajectory error bounds.

## Main declarations

- Section 3 remarks and benchmark example: `Papers.arxiv_2305_12602.Kinetics.lowerLinLStar`,
  `Kinetics.tOns`, `Kinetics.s_ge_s0_exp_deriv_zero`, `Kinetics.s_le_upperExp_deriv_zero`,
  `Kinetics.IsMMSolution.initLoss_tOns_lower_bound`,
  `Kinetics.IsMMSolution.initLoss_lower_bound_sharp`, `Kinetics.cStar_le_of_s0_km1_le`,
  `Kinetics.example_uppertime_criteria`.
- Section 4 scales and `e₀ → 0⁺` asymptotics: `Kinetics.scaleEnzyme`, `Kinetics.mmSolS`,
  `Kinetics.mmSolC`, `Kinetics.tCrossVal`, `Kinetics.sCrossVal`, `Kinetics.tCrossApprox`,
  `Kinetics.deltaStarApprox`, `Kinetics.deltaDoubleStar`, `Kinetics.epsDaggerL`,
  `Kinetics.epsDaggerM`, `Kinetics.epsDoubleDagger`, `Kinetics.epsSectionL`,
  `Kinetics.epsSectionM`, `Kinetics.withEnzymeFn`,
  `Kinetics.tendsto_tCross_div_tCrossApprox_nhdsGT`,
  `Kinetics.eventually_initLoss_sandwich_nhdsGT`, `Kinetics.tendsto_initLoss_zero_nhdsGT`,
  `Kinetics.tendsto_epsW_div_epsSSl_nhdsGT`,
  `Kinetics.tendsto_epsDaggerL_div_epsDoubleDagger_nhdsGT`,
  `Kinetics.tendsto_epsDaggerM_div_epsDoubleDagger_nhdsGT`,
  `Kinetics.tendsto_epsOpt_add_epsW_div_epsSectionM_nhdsGT`,
  `Kinetics.tendsto_earlyQSS_exp_nhdsGT`, `Kinetics.eventually_earlyQSS_le_mul_epsOpt`,
  `Kinetics.eventually_slowError_nhdsGT`, `Kinetics.eventually_earlyQSS_global_nhdsGT`.

## Source correspondence

- `sm_6_-_preprint.tex` (staged `2023-05-21`):
  - §3: `Remark~\ref{badsestrem}` (`s_ge_s0_exp_deriv_zero`, `s_le_upperExp_deriv_zero`,
    `upperExp_deriv_zero_gt_mmDriftS_zero`), `Remark~\ref{lcuberem}` (`lowerLinLStar`, `tOns`),
    `Remark~\ref{nossltime}` (`initLoss_tOns_lower_bound`), `Remark~\ref{badsellrem}`
    (`initLoss_lower_bound_sharp`), Example (`cStar_le_of_s0_km1_le`,
    `example_q_cond_of_cStar_le`, `example_uppertime_criteria`).
  - §3.3.3: `Remark~\ref{estimate}`(a) (`\eqref{estimate}`, `tendsto_earlyQSS_exp_one_nhdsGT`,
    `eventually_earlyQSS_le_mul_epsOpt_of_q`, `eventually_earlyQSS_le_mul_epsOpt`).
  - §4 (`\label{sec:applications}`, `e₀ → 0⁺`): `\eqref{tcrosssimple}` (`tCrossApprox`),
    `\eqref{scrossimple}` (`deltaDoubleStar`), `\eqref{estsimple}` (`epsDoubleDagger`),
    §§4.1–4.4 asymptotic limits (`tendsto_*`, `eventually_initLoss_sandwich_nhdsGT`), and
    §§4.3–4.4 trajectory error bounds (`eventually_slowError_nhdsGT`,
    `eventually_earlyQSS_global_nhdsGT`).

## Formalization Notes

- Depletion lower bounds (`initLoss_lower_bound_sharp`, `eventually_initLoss_sandwich_nhdsGT`)
  retain the standing `ε_{SSl} ≤ 1` condition (see `CrossingTime.lean` and `Errata.lean`).
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2305_12602

namespace Kinetics

/-! ### 1. Remaining Section 3 Remarks and Benchmark Example -/

section Section3Remarks

/-- At `t = 0`, the derivative of the global exponential lower bound `s₀ exp(-k₁ e₀ t)` equals
`-k₁ e₀ s₀`, matching `\dot s(0) = mmDriftS s₀ 0` (`Remark~\ref{badsestrem}`). -/
theorem s_ge_s0_exp_deriv_zero (p : Kinetics) :
    HasDerivAt (fun t ↦ p.s0 * Real.exp (-p.k1 * p.e0 * t)) (-p.k1 * p.e0 * p.s0) 0 := by
  refine ((((hasDerivAt_id' (0 : ℝ)).const_mul (-p.k1 * p.e0)).congr_deriv
    (mul_one _)).exp.const_mul p.s0).congr_deriv ?_
  rw [mul_zero, Real.exp_zero]; ring

/-- At `t = 0`, the derivative of the global exponential upper bound `\eqref{notsosimplesest}`
equals `-(k₂ / (k₁ (K_M + s₀))) · (k₁ e₀ s₀)` (`Remark~\ref{badsestrem}`). -/
theorem s_le_upperExp_deriv_zero (p : Kinetics) :
    HasDerivAt
      (fun t ↦ p.s0 * (p.km1 / (p.km1 + p.k2) +
        (p.k2 / (p.km1 + p.k2)) * Real.exp (-(p.k1 * p.e0 * p.km / (p.km + p.s0)) * t)))
      (-(p.k2 / (p.k1 * (p.km + p.s0))) * (p.k1 * p.e0 * p.s0)) 0 := by
  let a : ℝ := p.k1 * p.e0 * p.km / (p.km + p.s0)
  refine ((((((hasDerivAt_id' (0 : ℝ)).const_mul (-a)).congr_deriv (mul_one _)).exp.const_mul
    (p.k2 / (p.km1 + p.k2))).const_add (p.km1 / (p.km1 + p.k2))).const_mul p.s0).congr_deriv ?_
  rw [mul_zero, Real.exp_zero]; dsimp only [a]; rw [← p.k1_mul_km]
  field_simp [p.hk1.ne', p.km_pos.ne', (add_pos p.km_pos p.hs0).ne']

/-- The upper bound derivative at `t = 0` is strictly larger (less negative) than `\dot s(0)`
since `k₂ / (k₁ (K_M + s₀)) < 1` (`Remark~\ref{badsestrem}`). -/
theorem upperExp_deriv_zero_gt_mmDriftS_zero (p : Kinetics) :
    p.mmDriftS p.s0 0 < -(p.k2 / (p.k1 * (p.km + p.s0))) * (p.k1 * p.e0 * p.s0) := by
  rw [p.mmDriftS_def, mul_zero, add_zero]
  have hnum : p.k2 < p.k1 * (p.km + p.s0) := by
    rw [mul_add, p.k1_mul_km]; linarith [p.hkm1, mul_pos p.hk1 p.hs0]
  nlinarith [(div_lt_one (mul_pos p.hk1 (add_pos p.km_pos p.hs0))).mpr hnum,
    mul_pos (mul_pos p.hk1 p.he0) p.hs0]

/-- Explicit linear upper barrier `L^*(t)` from `\eqref{lowerestlin}` in Section 3.2. -/
def lowerLinLStar (p : Kinetics) (t : ℝ) : ℝ :=
  p.s0 * p.epsSSl *
    (-(1 + p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl) *
      Real.exp (-(1 + p.epsSSl) * (p.k1 * (p.km + p.s0)) * t) +
      p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl)

/-- Unfolded defining equation for `lowerLinLStar`. -/
theorem lowerLinLStar_def (p : Kinetics) (t : ℝ) :
    p.lowerLinLStar t = p.s0 * p.epsSSl *
      (-(1 + p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl) *
        Real.exp (-(1 + p.epsSSl) * (p.k1 * (p.km + p.s0)) * t) +
        p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl) := by rfl

/-- At `t = 0`, the linear upper barrier equals `-qssManifold s₀`. -/
@[simp] theorem lowerLinLStar_zero (p : Kinetics) :
    p.lowerLinLStar 0 = -p.qssManifold p.s0 := by
  rw [lowerLinLStar_def, mul_zero, Real.exp_zero, mul_one, p.qssManifold_s0,
    p.cTilde_eq_epsSSl_mul]; ring

/-- The linear upper barrier `lowerLinLStar` vanishes at `t_ℓ`. -/
theorem lowerLinLStar_tEll (p : Kinetics) : p.lowerLinLStar p.tEll = 0 := by
  set a : ℝ := p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl
  have h1eps : 0 < 1 + p.epsSSl := by positivity [p.epsSSl_pos]
  have ha_pos : 0 < a := by dsimp only [a]; positivity [p.hk2, p.hk1, p.km_pos, p.epsSSl_pos]
  have harg : 1 + (p.km1 + p.k2) / p.k2 * (1 + p.epsSSl) / p.epsSSl = (1 + a) / a := by
    rw [← p.k1_mul_km]; dsimp only [a]
    field_simp [p.hk1.ne', p.km_pos.ne', h1eps.ne', p.hk2.ne', p.epsSSl_pos.ne']; ring
  rw [lowerLinLStar_def, p.tEll_def, harg, show -(1 + p.epsSSl) * (p.k1 * (p.km + p.s0)) *
      ((p.k1 * (p.km + p.s0) * (1 + p.epsSSl))⁻¹ * Real.log ((1 + a) / a)) =
      -Real.log ((1 + a) / a) by field_simp [p.hk1.ne', (add_pos p.km_pos p.hs0).ne', h1eps.ne'],
    Real.exp_neg, Real.exp_log (div_pos (by linarith) ha_pos), inv_div]
  change p.s0 * p.epsSSl * (-(1 + a) * (a / (1 + a)) + a) = 0
  rw [neg_mul, mul_div_cancel₀ _ (by linarith : 1 + a ≠ 0), neg_add_cancel, mul_zero]

/-- Scaled value `L^*(t_{SSl}) / s₀` of the linear upper barrier at `t_{SSl}`. -/
theorem lowerLinLStar_tSSl_eq (p : Kinetics) :
    p.lowerLinLStar p.tSSl / p.s0 =
      p.epsSSl * (-(1 + p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl) *
        Real.exp (-(1 + p.epsSSl)) +
        (p.k2 / (p.k1 * p.km * (1 + p.epsSSl))) * p.epsSSl) := by
  rw [lowerLinLStar_def, p.tSSl_def, show -(1 + p.epsSSl) * (p.k1 * (p.km + p.s0)) *
      (p.k1 * (p.km + p.s0))⁻¹ = -(1 + p.epsSSl) by
    field_simp [p.hk1.ne', (add_pos p.km_pos p.hs0).ne'],
    mul_assoc, mul_div_cancel_left₀ _ p.hs0.ne']

/-- Alternative onset time `t_ons` defined by `L^*(t_ons) / s₀ = -M ε_{SSl}²`
(`Remark~\ref{lcuberem}`(ii)). -/
def tOns (p : Kinetics) (M : ℝ) : ℝ :=
  p.tSSl * (1 + p.epsSSl)⁻¹ *
    Real.log ((1 + (p.k2 / (p.k1 * p.km * (1 + p.epsSSl))) * p.epsSSl) /
      (M * p.epsSSl + (p.k2 / (p.k1 * p.km * (1 + p.epsSSl))) * p.epsSSl))

/-- Unfolded defining equation for `tOns`. -/
theorem tOns_def (p : Kinetics) (M : ℝ) :
    p.tOns M = p.tSSl * (1 + p.epsSSl)⁻¹ *
      Real.log ((1 + (p.k2 / (p.k1 * p.km * (1 + p.epsSSl))) * p.epsSSl) /
        (M * p.epsSSl + (p.k2 / (p.k1 * p.km * (1 + p.epsSSl))) * p.epsSSl)) := by rfl

/-- Nonnegativity of `t_ons(M)` when `0 ≤ M` and `M ε_{SSl} ≤ 1`. -/
theorem tOns_nonneg (p : Kinetics) {M : ℝ} (hM : 0 ≤ M) (hMeps : M * p.epsSSl ≤ 1) :
    0 ≤ p.tOns M := by
  rw [tOns_def]
  exact mul_nonneg (mul_nonneg p.tSSl_pos.le (by positivity [p.epsSSl_pos])) (Real.log_nonneg
    ((one_le_div (by positivity [hM, p.epsSSl_pos, p.hk2, p.hk1, p.km_pos])).mpr (by linarith)))

/-- Defining relation `L^*(t_ons(M)) / s₀ = -M ε_{SSl}²` for `M > 0`. -/
theorem lowerLinLStar_tOns (p : Kinetics) {M : ℝ} (hM : 0 < M) :
    p.lowerLinLStar (p.tOns M) / p.s0 = -M * p.epsSSl ^ 2 := by
  rw [lowerLinLStar_def, tOns_def, p.tSSl_def]
  set c : ℝ := (p.k2 / (p.k1 * p.km * (1 + p.epsSSl))) * p.epsSSl
  have hc_pos : 0 < c := by dsimp only [c]; positivity [p.hk2, p.hk1, p.km_pos, p.epsSSl_pos]
  rw [← mul_assoc, show -(1 + p.epsSSl) * (p.k1 * (p.km + p.s0)) *
      ((p.k1 * (p.km + p.s0))⁻¹ * (1 + p.epsSSl)⁻¹) = -1 by
    field_simp [p.hk1.ne', (add_pos p.km_pos p.hs0).ne',
      (by positivity [p.epsSSl_pos] : 1 + p.epsSSl ≠ 0)], neg_one_mul,
    ← Real.log_inv ((1 + c) / (M * p.epsSSl + c)), inv_div,
    Real.exp_log (div_pos (by linarith [mul_pos hM p.epsSSl_pos]) (by linarith))]
  field_simp [p.hs0.ne', (by linarith : 1 + c ≠ 0)]; ring

/-- Monotonicity lower bound `L^*(t) / s₀ ≥ -M ε_{SSl}²` for all `t ≥ t_ons(M)`. -/
theorem lowerLinLStar_ge_of_tOns_le (p : Kinetics) {M t : ℝ} (hM : 0 < M)
    (ht : p.tOns M ≤ t) : -M * p.epsSSl ^ 2 ≤ p.lowerLinLStar t / p.s0 := by
  rw [← p.lowerLinLStar_tOns hM]; refine div_le_div_of_nonneg_right ?_ p.hs0.le
  rw [lowerLinLStar_def, lowerLinLStar_def]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.hs0.le p.epsSSl_pos.le)
  have hnonpos : -(1 + p.epsSSl) * (p.k1 * (p.km + p.s0)) ≤ 0 := by
    nlinarith [show 0 ≤ (1 + p.epsSSl) * (p.k1 * (p.km + p.s0)) by
      positivity [p.epsSSl_pos, p.hk1, p.km_pos, p.hs0]]
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht hnonpos)
  nlinarith [show 0 ≤ 1 + p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl by
    positivity [p.hk2, p.hk1, p.km_pos, p.epsSSl_pos]]

private lemma exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hd : ∀ u : ℝ, HasDerivAt f (-1 + u + Real.exp (-u)) u := fun u ↦
    ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).add
      ((hasDerivAt_pow 2 u).div_const 2)).sub (hasDerivAt_id' u).neg.exp).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have hle := (monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop : Continuous f).continuousOn
    (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt) (fun u _ ↦ by
      rw [(hd u).deriv]; linarith [Real.add_one_le_exp (-u)]))
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simp only [f, neg_zero, Real.exp_zero] at hle; norm_num at hle; linarith

private lemma depletion_ge_of_upperExp (p : Kinetics) {sv alpha q : ℝ}
    (hst : sv / p.s0 ≤ p.km1 / (p.km1 + p.k2) + (p.k2 / (p.km1 + p.k2)) * Real.exp (-alpha))
    (hexp : Real.exp (-alpha) ≤ 1 - q * alpha) :
    (p.k2 / (p.km1 + p.k2)) * (q * alpha) ≤ (p.s0 - sv) / p.s0 := by
  have hsum : p.km1 / (p.km1 + p.k2) + p.k2 / (p.km1 + p.k2) = 1 := by
    field_simp [(add_pos p.hkm1 p.hk2).ne']
  rw [sub_div, div_self p.hs0.ne']; nlinarith [div_pos p.hk2 (add_pos p.hkm1 p.hk2)]

/-- Transient substrate depletion lower bound at `t_ons` (`Remark~\ref{nossltime}`). -/
theorem IsMMSolution.initLoss_tOns_lower_bound {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {M : ℝ} (hM : 0 < M) (hMeps : M * p.epsSSl ≤ 1)
    (hcond : (p.epsSSl * p.km / (p.km + p.s0)) * (1 + p.epsSSl)⁻¹ *
      Real.log ((1 + p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl) /
        (M * p.epsSSl + p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl)) < 1) :
    (p.k2 / (2 * p.k1 * (p.km + p.s0))) * p.epsSSl * (1 + p.epsSSl)⁻¹ *
      Real.log ((1 + p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl) /
        (M * p.epsSSl + p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl)) ≤
      (p.s0 - s (p.tOns M)) / p.s0 := by
  have hup := h.s_le_upperExp (p.tOns_nonneg hM.le hMeps)
  set L : ℝ := Real.log ((1 + p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl) /
    (M * p.epsSSl + p.k2 / (p.k1 * p.km * (1 + p.epsSSl)) * p.epsSSl))
  set alpha : ℝ := (p.epsSSl * p.km / (p.km + p.s0)) * (1 + p.epsSSl)⁻¹ * L
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div
    (by positivity [hM, p.epsSSl_pos, p.hk2, p.hk1, p.km_pos])).mpr (by linarith))
  have halpha_nn : 0 ≤ alpha := by dsimp only [alpha]; positivity [p.epsSSl_pos, p.km_pos, p.hs0]
  have h1eps : 1 + p.epsSSl ≠ 0 := by positivity [p.epsSSl_pos]
  rw [show -(p.k1 * p.e0 * p.km / (p.km + p.s0)) * p.tOns M = -alpha by
    dsimp only [alpha, L]; rw [p.tOns_def, p.tSSl_def, p.epsSSl_def]
    field_simp [p.hk1.ne', (add_pos p.km_pos p.hs0).ne', h1eps]] at hup
  have hexp_le : Real.exp (-alpha) ≤ 1 - (1 / 2 : ℝ) * alpha := by
    nlinarith [exp_neg_le_one_sub_add_half_sq halpha_nn, show alpha ^ 2 ≤ alpha by nlinarith]
  have hid : (p.k2 / (p.km1 + p.k2)) * ((1 / 2 : ℝ) * alpha) =
      (p.k2 / (2 * p.k1 * (p.km + p.s0))) * p.epsSSl * (1 + p.epsSSl)⁻¹ * L := by
    dsimp only [alpha]; rw [← p.k1_mul_km]
    field_simp [p.hk1.ne', p.km_pos.ne', (add_pos p.km_pos p.hs0).ne', h1eps]
  exact hid ▸ p.depletion_ge_of_upperExp ((div_le_iff₀ p.hs0).mpr (by linarith)) hexp_le

/-- Sharp lower bound on transient relative substrate depletion (`Remark~\ref{badsellrem}`):
replacing the threshold `1` in `initLoss_lower_bound` with `r` improves the factor `1/2` to
`1 - r/2` (strictly generalizing `Remark~\ref{badsellrem}` without requiring `r ≤ 1`, as `0 < r`
follows from `heps` and `hcond`). -/
theorem IsMMSolution.initLoss_lower_bound_sharp {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) (heps : p.epsSSl ≤ 1) {r : ℝ}
    (hcond : p.epsSSl * Real.log (p.k1 * p.km / (p.k2 * p.epsSSl)) < r) :
    (1 - r / 2) * (p.k2 / (p.k1 * (p.km + p.s0))) * p.epsSSl * (1 - p.epsSSl) *
        Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) ≤
      (p.s0 - h.sCross) / p.s0 := by
  have hlog_nn : 0 ≤ Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) := Real.log_nonneg
    ((one_le_div (mul_pos p.epsSSl_pos p.hk2)).mpr (by
      rw [p.k1_mul_km]; linarith [mul_le_mul_of_nonneg_right heps p.hk2.le, p.hkm1]))
  have htd : 0 ≤ p.tEllDagger := by
    rw [p.tEllDagger_def, ← Real.log_mul (one_div_ne_zero p.epsSSl_pos.ne')
      (div_pos (add_pos p.hkm1 p.hk2) p.hk2).ne', ← p.k1_mul_km,
      show (1 / p.epsSSl) * (p.k1 * p.km / p.k2) = p.k1 * p.km / (p.epsSSl * p.k2) by ring]
    exact mul_nonneg (mul_nonneg p.tSSl_pos.le (sub_nonneg.mpr heps)) hlog_nn
  have hcross_ge : (p.s0 - s p.tEllDagger) / p.s0 ≤ (p.s0 - h.sCross) / p.s0 :=
    div_le_div_of_nonneg_right (sub_le_sub_left (h.strictAntiOn_s.antitoneOn (mem_Ici.mpr htd)
      (mem_Ici.mpr h.tCross_pos.le) ((p.tEllDagger_le_tEll heps).trans h.tEll_le_tCross)) p.s0)
      p.hs0.le
  set alpha : ℝ := (p.epsSSl * p.km / (p.km + p.s0)) * (1 - p.epsSSl) *
    Real.log (p.k1 * p.km / (p.epsSSl * p.k2))
  have h1me : 0 ≤ 1 - p.epsSSl := sub_nonneg.mpr heps
  have halpha_nn : 0 ≤ alpha := by
    dsimp only [alpha]; positivity [p.epsSSl_pos, p.km_pos, p.hs0, h1me, hlog_nn]
  have halpha_le_r : alpha ≤ r := by
    have h1 : p.epsSSl * (p.km / (p.km + p.s0)) ≤ p.epsSSl :=
      mul_le_of_le_one_right p.epsSSl_pos.le
        ((div_le_one (add_pos p.km_pos p.hs0)).mpr (le_add_of_nonneg_right p.hs0.le))
    have hprod_le : (p.epsSSl * p.km / (p.km + p.s0)) * (1 - p.epsSSl) ≤ p.epsSSl := by
      rw [mul_div_assoc]; nlinarith [h1, p.epsSSl_pos, h1me]
    rw [mul_comm p.k2 p.epsSSl] at hcond
    exact (mul_le_mul_of_nonneg_right hprod_le hlog_nn).trans hcond.le
  have hexp_le : Real.exp (-alpha) ≤ 1 - (1 - r / 2) * alpha := by
    nlinarith [exp_neg_le_one_sub_add_half_sq halpha_nn, show alpha ^ 2 ≤ r * alpha by nlinarith]
  have hst := h.s_tEllDagger_le heps
  rw [show -(p.epsSSl * p.km / (p.km + p.s0)) * (1 - p.epsSSl) *
    Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) = -alpha by dsimp only [alpha]; ring] at hst
  have hid : (p.k2 / (p.km1 + p.k2)) * ((1 - r / 2) * alpha) =
      (1 - r / 2) * (p.k2 / (p.k1 * (p.km + p.s0))) * p.epsSSl * (1 - p.epsSSl) *
        Real.log (p.k1 * p.km / (p.epsSSl * p.k2)) := by
    dsimp only [alpha]; rw [← p.k1_mul_km]
    field_simp [p.hk1.ne', p.km_pos.ne', (add_pos p.km_pos p.hs0).ne']
  exact (hid ▸ p.depletion_ge_of_upperExp hst hexp_le).trans hcross_ge

/-- Sufficient parameter bound for `C^* ≤ 216 ≤ 250` (Section 3 Example). -/
theorem cStar_le_of_s0_km1_le (p : Kinetics) (hs : p.s0 ≤ 5 * p.km) (hk : p.km1 ≤ 5 * p.k2) :
    p.cStar ≤ 216 ∧ p.cStar ≤ 250 := by
  have hc_eq : p.cStar = ((p.km1 + p.k2) / p.k2) * ((p.km + p.s0) / p.km) ^ 2 := by
    rw [p.cStar_def, ← p.k1_mul_km]; field_simp [p.hk1.ne', p.hk2.ne', p.km_pos.ne']
  have h1 : (p.km1 + p.k2) / p.k2 ≤ 6 := (div_le_iff₀ p.hk2).mpr (by linarith)
  have h2 : (p.km + p.s0) / p.km ≤ 6 := (div_le_iff₀ p.km_pos).mpr (by linarith)
  have hsq : ((p.km + p.s0) / p.km) ^ 2 ≤ 36 := by
    nlinarith [div_nonneg (add_pos p.km_pos p.hs0).le p.km_pos.le]
  have h216 : p.cStar ≤ 216 :=
    hc_eq ▸ by nlinarith [div_nonneg (add_pos p.hkm1 p.hk2).le p.hk2.le]
  exact ⟨h216, by linarith⟩

/-- For `C^* ≤ 250` and `0.97 ≤ q < 1`, the parameter condition `4 q log(1/q) log(4 C^*) < 1`
in `uppertime_criteria` is satisfied (Section 3 Example). -/
theorem example_q_cond_of_cStar_le (p : Kinetics) (hc : p.cStar ≤ 250)
    {q : ℝ} (hq0 : 97 / 100 ≤ q) (hq1 : q < 1) :
    4 * q * Real.log (1 / q) * Real.log (4 * p.cStar) < 1 := by
  have hq_pos : 0 < q := by linarith
  have hlog_q_le : q * Real.log (1 / q) ≤ 3 / 100 := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hq_pos))
      hq_pos.le
    rw [show q * (1 / q - 1) = 1 - q by field_simp [hq_pos.ne']] at this; linarith
  have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum; linarith
  have hexp7 : 4 * p.cStar < Real.exp 7 := by
    have hpow := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num : 7 ≠ 0)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    linarith [show (1000 : ℝ) < (27 / 10 : ℝ) ^ 7 by norm_num]
  have hlog_c_lt : Real.log (4 * p.cStar) < 7 :=
    (Real.log_lt_log (by linarith [p.cStar_pos]) hexp7).trans_eq (Real.log_exp 7)
  nlinarith [mul_pos hq_pos (Real.log_pos ((one_lt_div hq_pos).mpr hq1)),
    Real.log_pos (by linarith [p.one_lt_cStar] : 1 < 4 * p.cStar),
    show 4 * q * Real.log (1 / q) * Real.log (4 * p.cStar) =
      4 * (q * Real.log (1 / q)) * Real.log (4 * p.cStar) by ring]

private lemma two_mul_le_log_one_add_div_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x ≤ Real.log ((1 + x) / (1 - x)) := by
  let f : ℝ → ℝ := fun u ↦ Real.log ((1 + u) / (1 - u)) - 2 * u
  have hd : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt f (1 / (1 + u) + 1 / (1 - u) - 2) u := fun u hu ↦ by
    have hev : (fun v ↦ Real.log (1 + v) - Real.log (1 - v) - 2 * v) =ᶠ[𝓝 u] f :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith [hu.1] : (-1 : ℝ) < u) hu.2)
        fun v hv ↦ by dsimp only [f]; rw [Real.log_div (by linarith [hv.1]) (by linarith [hv.2])]
    exact (((((hasDerivAt_id' u).const_add 1).log (by linarith [hu.1])).sub
      (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).log (by dsimp; linarith [hu.2]))).sub
      ((hasDerivAt_id' u).const_mul 2)).congr_of_eventuallyEq hev.symm |>.congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have hle := (monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd u ⟨(interior_subset hu).1, (interior_subset hu).2⟩).differentiableAt
      |>.differentiableWithinAt)
    (fun u hu ↦ by
      have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨(interior_subset hu).1, (interior_subset hu).2⟩
      rw [(hd u hu').deriv, show 1 / (1 + u) + 1 / (1 - u) - 2 =
        2 * u ^ 2 / ((1 + u) * (1 - u)) by field_simp [(by linarith [hu'.1] : 1 + u ≠ 0),
          (by linarith [hu'.2] : 1 - u ≠ 0)]; ring]
      positivity [hu'.1, (by linarith [hu'.1] : 0 < 1 + u), (by linarith [hu'.2] : 0 < 1 - u)]))
    (mem_Ico.mpr ⟨le_rfl, zero_lt_one⟩) (mem_Ico.mpr ⟨hx0, hx1⟩) hx0
  simp only [f, add_zero, sub_zero, div_one, Real.log_one, mul_zero, sub_self] at hle; linarith

/-- Benchmark Example: for `C^* ≤ 250` and `ε_{SSl} ≤ 4.9 × 10⁻⁴`, choosing `q = 0.97` satisfies
all hypotheses of `uppertime_criteria` and yields `0.97 s₀ ≤ s(t_u^\dagger(0.97))` and
`t_cross ≤ t_u(0.97) ≤ t_u^\dagger(0.97)` (Section 3 Example). -/
theorem example_uppertime_criteria {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c)
    (hc : p.cStar ≤ 250) (heps : p.epsSSl ≤ 49 / 100000) :
    4 * (97 / 100 : ℝ) * Real.log (1 / (97 / 100 : ℝ)) * Real.log (4 * p.cStar) < 1 ∧
    p.epsSSl < Real.exp (-1) ∧
    p.epsSSl ≤ (9 / 16 : ℝ) * ((97 / 100 : ℝ) * Real.log (1 / (97 / 100 : ℝ))) ^ 2 ∧
    (97 / 100 : ℝ) * p.s0 ≤ s (p.tUDagger (97 / 100)) ∧
    h.tCross ≤ p.tU (97 / 100) ∧
    p.tU (97 / 100) ≤ p.tUDagger (97 / 100) := by
  have hq_cond := p.example_q_cond_of_cStar_le hc le_rfl (by norm_num)
  have hexp_neg1 : p.epsSSl < Real.exp (-1) := by
    have hhalf : Real.exp (1 / 2 : ℝ) < 2 := by
      have := Real.exp_bound_div_one_sub_of_interval'
        (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      linarith [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num]
    have h1 : Real.exp 1 < 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [Real.exp_neg, ← one_div]; linarith [one_div_lt_one_div_of_lt (Real.exp_pos 1) h1]
  have heps2 :
      p.epsSSl ≤ (9 / 16 : ℝ) * ((97 / 100 : ℝ) * Real.log (1 / (97 / 100 : ℝ))) ^ 2 := by
    have hlog_ge : (6 / 197 : ℝ) ≤ Real.log (1 / (97 / 100 : ℝ)) := by
      have := two_mul_le_log_one_add_div_one_sub (x := (3 / 197 : ℝ)) (by norm_num) (by norm_num)
      linarith [show (1 + (3 / 197 : ℝ)) / (1 - 3 / 197) = 1 / (97 / 100 : ℝ) by norm_num]
    nlinarith [show (49 / 100000 : ℝ) ≤ (9 / 16 : ℝ) * ((97 / 100 : ℝ) * (6 / 197 : ℝ)) ^ 2 by
      norm_num, show ((97 / 100 : ℝ) * (6 / 197 : ℝ)) ^ 2 ≤
      ((97 / 100 : ℝ) * Real.log (1 / (97 / 100 : ℝ))) ^ 2 by nlinarith]
  exact ⟨hq_cond, hexp_neg1, heps2,
    h.uppertime_criteria (q := 97 / 100) (by norm_num) (by norm_num) hq_cond hexp_neg1 heps2⟩

end Section3Remarks

/-! ### 2. Section 4 Asymptotics (`e₀ → 0⁺`) -/

section Applications

/-- Replace the initial enzyme concentration `e₀` while keeping `(s₀, k₁, k_{-1}, k₂)` fixed. -/
def scaleEnzyme (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) : Kinetics :=
  { p with e0 := e0, he0 := he0 }

/-- Unfolded defining equation for `scaleEnzyme`. -/
theorem scaleEnzyme_def (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    p.scaleEnzyme e0 he0 = { p with e0 := e0, he0 := he0 } := by rfl

/-- Initial substrate `s₀` is preserved by `scaleEnzyme`. -/
@[simp] theorem scaleEnzyme_s0 (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    (p.scaleEnzyme e0 he0).s0 = p.s0 := by rfl
/-- Initial enzyme concentration of `scaleEnzyme p e0 he0` is `e0`. -/
@[simp] theorem scaleEnzyme_e0 (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    (p.scaleEnzyme e0 he0).e0 = e0 := by rfl
/-- Binding rate `k₁` is preserved by `scaleEnzyme`. -/
@[simp] theorem scaleEnzyme_k1 (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    (p.scaleEnzyme e0 he0).k1 = p.k1 := by rfl
/-- Dissociation rate `k_{-1}` is preserved by `scaleEnzyme`. -/
@[simp] theorem scaleEnzyme_km1 (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    (p.scaleEnzyme e0 he0).km1 = p.km1 := by rfl
/-- Catalytic turnover rate `k₂` is preserved by `scaleEnzyme`. -/
@[simp] theorem scaleEnzyme_k2 (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    (p.scaleEnzyme e0 he0).k2 = p.k2 := by rfl
/-- Michaelis constant `K_M` is preserved by `scaleEnzyme`. -/
@[simp] theorem scaleEnzyme_km (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    (p.scaleEnzyme e0 he0).km = p.km := by rfl
/-- Dissociation constant `K_S` is preserved by `scaleEnzyme`. -/
@[simp] theorem scaleEnzyme_ks (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    (p.scaleEnzyme e0 he0).ks = p.ks := by rfl
/-- Van Slyke--Cullen constant `K` is preserved by `scaleEnzyme`. -/
@[simp] theorem scaleEnzyme_vanSlyke (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    (p.scaleEnzyme e0 he0).vanSlyke = p.vanSlyke := by rfl
/-- Auxiliary constant `C^*` is preserved by `scaleEnzyme`. -/
@[simp] theorem scaleEnzyme_cStar (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    (p.scaleEnzyme e0 he0).cStar = p.cStar := by rfl
/-- Segel--Slemrod fast timescale `t_{SSl}` is preserved by `scaleEnzyme`. -/
@[simp] theorem scaleEnzyme_tSSl (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    (p.scaleEnzyme e0 he0).tSSl = p.tSSl := by rfl

/-- Canonical substrate component `s` of the unique Michaelis--Menten solution for `p`. -/
def mmSolS (p : Kinetics) : ℝ → ℝ := Classical.choose p.existsUnique_mmSolution

/-- Canonical complex component `c` of the unique Michaelis--Menten solution for `p`. -/
def mmSolC (p : Kinetics) : ℝ → ℝ :=
  Classical.choose (Classical.choose_spec p.existsUnique_mmSolution)

/-- The canonical pair `(mmSolS p, mmSolC p)` satisfies `p.IsMMSolution`. -/
theorem isMMSolution_mmSol (p : Kinetics) : p.IsMMSolution p.mmSolS p.mmSolC :=
  (Classical.choose_spec (Classical.choose_spec p.existsUnique_mmSolution)).1

/-- Distinguished crossing time `t_cross(p)` of the unique Michaelis--Menten solution. -/
def tCrossVal (p : Kinetics) : ℝ := p.isMMSolution_mmSol.tCross
/-- Unfolded defining equation for `tCrossVal`. -/
theorem tCrossVal_def (p : Kinetics) : p.tCrossVal = p.isMMSolution_mmSol.tCross := by rfl

/-- Distinguished crossing substrate concentration `s_cross(p) = s(t_cross(p))`. -/
def sCrossVal (p : Kinetics) : ℝ := p.isMMSolution_mmSol.sCross
/-- Unfolded defining equation for `sCrossVal`. -/
theorem sCrossVal_def (p : Kinetics) : p.sCrossVal = p.isMMSolution_mmSol.sCross := by rfl

/-- Every Michaelis--Menten solution for `p` has crossing time equal to `p.tCrossVal`. -/
theorem IsMMSolution.tCross_eq_tCrossVal {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c) :
    h.tCross = p.tCrossVal := by
  have huniq := h.eqOn_of_isMMSolution p.isMMSolution_mmSol
  rw [tCrossVal_def]; exact p.isMMSolution_mmSol.tCross_eq_of_eq h.tCross_pos
    (by rw [← huniq.2 h.tCross_pos.le, ← huniq.1 h.tCross_pos.le]; exact h.c_tCross)

/-- Every Michaelis--Menten solution for `p` has crossing substrate equal to `p.sCrossVal`. -/
theorem IsMMSolution.sCross_eq_sCrossVal {p : Kinetics} {s c : ℝ → ℝ} (h : p.IsMMSolution s c) :
    h.sCross = p.sCrossVal := by
  rw [sCrossVal_def]; change s h.tCross = p.mmSolS p.isMMSolution_mmSol.tCross
  rw [← p.tCrossVal_def, ← h.tCross_eq_tCrossVal]
  exact (h.eqOn_of_isMMSolution p.isMMSolution_mmSol).1 h.tCross_pos.le

/-- Leading-order crossing-time approximation `t^* = t_{SSl} log(1 / ε_{SSl})`
(`\eqref{tcrosssimple}`). -/
def tCrossApprox (p : Kinetics) : ℝ := p.tSSl * Real.log (1 / p.epsSSl)
/-- Unfolded defining equation for `tCrossApprox`. -/
theorem tCrossApprox_def (p : Kinetics) :
    p.tCrossApprox = p.tSSl * Real.log (1 / p.epsSSl) := by rfl

/-- Two-term substrate-depletion approximation `Δ^* = ε_{SSl} (log(1 / ε_{SSl}) + log C^*)`. -/
def deltaStarApprox (p : Kinetics) : ℝ := p.epsSSl * (Real.log (1 / p.epsSSl) + Real.log p.cStar)
/-- Unfolded defining equation for `deltaStarApprox`. -/
theorem deltaStarApprox_def (p : Kinetics) :
    p.deltaStarApprox = p.epsSSl * (Real.log (1 / p.epsSSl) + Real.log p.cStar) := by rfl

/-- Leading-order substrate-depletion approximation `Δ^{**} = ε_{SSl} log(1 / ε_{SSl})`
(`\eqref{scrossimple}`). -/
def deltaDoubleStar (p : Kinetics) : ℝ := p.epsSSl * Real.log (1 / p.epsSSl)
/-- Unfolded defining equation for `deltaDoubleStar`. -/
theorem deltaDoubleStar_def (p : Kinetics) :
    p.deltaDoubleStar = p.epsSSl * Real.log (1 / p.epsSSl) := by rfl

/-- Section 4.3 composite linear slow-error scale `ε^\dagger_L`. -/
def epsDaggerL (p : Kinetics) : ℝ :=
  p.epsSSl * (Real.log (p.cStar / p.epsSSl) + (p.km + p.s0) ^ 2 * (p.ks + p.s0) / p.km ^ 3)
/-- Unfolded defining equation for `epsDaggerL`. -/
theorem epsDaggerL_def (p : Kinetics) :
    p.epsDaggerL = p.epsSSl *
      (Real.log (p.cStar / p.epsSSl) + (p.km + p.s0) ^ 2 * (p.ks + p.s0) / p.km ^ 3) := by rfl

/-- Section 4.3 composite Lambert `W` slow-error scale `ε^\dagger_M`. -/
def epsDaggerM (p : Kinetics) : ℝ :=
  p.epsSSl * (Real.log (p.cStar / p.epsSSl) +
    Real.exp (p.s0 / p.km - 1) * ((p.km + p.s0) / p.km))
/-- Unfolded defining equation for `epsDaggerM`. -/
theorem epsDaggerM_def (p : Kinetics) :
    p.epsDaggerM = p.epsSSl * (Real.log (p.cStar / p.epsSSl) +
      Real.exp (p.s0 / p.km - 1) * ((p.km + p.s0) / p.km)) := by rfl

/-- Leading-order Section 4.3 slow-error scale `ε^\ddagger = ε_{SSl} log(1 / ε_{SSl})`
(`\eqref{estsimple}`). -/
def epsDoubleDagger (p : Kinetics) : ℝ := p.epsSSl * Real.log (1 / p.epsSSl)
/-- Unfolded defining equation for `epsDoubleDagger`. -/
theorem epsDoubleDagger_def (p : Kinetics) :
    p.epsDoubleDagger = p.epsSSl * Real.log (1 / p.epsSSl) := by rfl

/-- Section 4.4 linear global error scale `ε^\S_L` starting from `t = 0`. -/
def epsSectionL (p : Kinetics) : ℝ :=
  p.epsSSl * ((p.ks + p.s0) / (p.km + p.s0) + (p.km + p.s0) ^ 2 * (p.ks + p.s0) / p.km ^ 3)
/-- Unfolded defining equation for `epsSectionL`. -/
theorem epsSectionL_def (p : Kinetics) :
    p.epsSectionL = p.epsSSl *
      ((p.ks + p.s0) / (p.km + p.s0) + (p.km + p.s0) ^ 2 * (p.ks + p.s0) / p.km ^ 3) := by rfl

@[simp] theorem epsSectionL_pos (p : Kinetics) : 0 < p.epsSectionL := by
  rw [epsSectionL_def]; positivity [p.epsSSl_pos, p.ks_pos, p.hs0, p.km_pos]

/-- Section 4.4 Lambert `W` global error scale `ε^\S_M` starting from `t = 0`. -/
def epsSectionM (p : Kinetics) : ℝ :=
  p.epsSSl * ((p.ks + p.s0) / (p.km + p.s0) +
    Real.exp (p.s0 / p.km - 1) * ((p.km + p.s0) / p.km))
/-- Unfolded defining equation for `epsSectionM`. -/
theorem epsSectionM_def (p : Kinetics) :
    p.epsSectionM = p.epsSSl * ((p.ks + p.s0) / (p.km + p.s0) +
      Real.exp (p.s0 / p.km - 1) * ((p.km + p.s0) / p.km)) := by rfl

@[simp] theorem epsSectionM_pos (p : Kinetics) : 0 < p.epsSectionM := by
  rw [epsSectionM_def]
  positivity [p.epsSSl_pos, p.ks_pos, p.hs0, p.km_pos, Real.exp_pos (p.s0 / p.km - 1)]

/-- Factorization `ε_L = ε_{SSl} (K_M + s₀)² (K_S + s₀) / K_M³`. -/
theorem epsL_eq_epsSSl_mul (p : Kinetics) :
    p.epsL = p.epsSSl * ((p.km + p.s0) ^ 2 * (p.ks + p.s0) / p.km ^ 3) := by
  rw [p.epsL_def, p.epsRS_def, p.epsSSl_def]
  field_simp [p.km_pos.ne', (add_pos p.km_pos p.hs0).ne']

/-- Decomposition `ε^\dagger_L = ε_{SSl} log(C^* / ε_{SSl}) + ε_L`. -/
theorem epsDaggerL_eq (p : Kinetics) :
    p.epsDaggerL = p.epsSSl * Real.log (p.cStar / p.epsSSl) + p.epsL := by
  rw [epsDaggerL_def, p.epsL_def, p.epsRS_def, p.epsSSl_def]
  field_simp [p.km_pos.ne', (add_pos p.km_pos p.hs0).ne']

/-- Decomposition `ε^\S_L = ε_{opt} + ε_L`. -/
theorem epsSectionL_eq (p : Kinetics) : p.epsSectionL = p.epsOpt + p.epsL := by
  rw [epsSectionL_def, p.epsOpt_def, p.epsL_def, p.epsRS_def, p.epsSSl_def]
  field_simp [p.km_pos.ne', (add_pos p.km_pos p.hs0).ne']

/-- Strict comparison `ε^\ddagger < ε^\dagger_L` (since `C^* > 1` and `ε_L > 0`). -/
theorem epsDoubleDagger_lt_epsDaggerL (p : Kinetics) : p.epsDoubleDagger < p.epsDaggerL := by
  rw [epsDoubleDagger_def, epsDaggerL_eq]
  have hlog : Real.log (1 / p.epsSSl) < Real.log (p.cStar / p.epsSSl) :=
    Real.log_lt_log (one_div_pos.mpr p.epsSSl_pos)
      (div_lt_div_of_pos_right p.one_lt_cStar p.epsSSl_pos)
  nlinarith [p.epsSSl_pos, p.epsL_pos]

/-- Strict comparison `ε^\ddagger < ε^\dagger_M` (since `C^* > 1`). -/
theorem epsDoubleDagger_lt_epsDaggerM (p : Kinetics) : p.epsDoubleDagger < p.epsDaggerM := by
  rw [epsDoubleDagger_def, epsDaggerM_def]
  have hlog : Real.log (1 / p.epsSSl) < Real.log (p.cStar / p.epsSSl) :=
    Real.log_lt_log (one_div_pos.mpr p.epsSSl_pos)
      (div_lt_div_of_pos_right p.one_lt_cStar p.epsSSl_pos)
  have htail : 0 < Real.exp (p.s0 / p.km - 1) * ((p.km + p.s0) / p.km) := by
    positivity [Real.exp_pos (p.s0 / p.km - 1), p.km_pos, p.hs0]
  nlinarith [p.epsSSl_pos]

/-- Evaluate a kinetic functional `f : Kinetics → ℝ` as a total function of `e₀ > 0` (and `0`
for `e₀ ≤ 0`). -/
def withEnzymeFn (p : Kinetics) (f : Kinetics → ℝ) (e0 : ℝ) : ℝ :=
  if he0 : 0 < e0 then f (p.scaleEnzyme e0 he0) else 0

/-- Unfolded defining equation for `withEnzymeFn`. -/
theorem withEnzymeFn_def (p : Kinetics) (f : Kinetics → ℝ) (e0 : ℝ) :
    p.withEnzymeFn f e0 = if he0 : 0 < e0 then f (p.scaleEnzyme e0 he0) else 0 := by rfl

/-- Evaluation of `withEnzymeFn p f e0` at positive `e0`. -/
theorem withEnzymeFn_of_pos {p : Kinetics} (f : Kinetics → ℝ) {e0 : ℝ} (he0 : 0 < e0) :
    p.withEnzymeFn f e0 = f (p.scaleEnzyme e0 he0) := by simp [withEnzymeFn_def, he0]

private lemma tendsto_nhdsGT_zero_of_continuousAt {f : ℝ → ℝ} {y : ℝ}
    (hc : ContinuousAt f 0) (hy : f 0 = y) : Tendsto f (𝓝[>] 0) (𝓝 y) :=
  hy ▸ hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_withEnzymeFn_of {p : Kinetics} {f : Kinetics → ℝ} (g : ℝ → ℝ)
    {l : Filter ℝ} (hfg : ∀ (e0 : ℝ) (he0 : 0 < e0), f (p.scaleEnzyme e0 he0) = g e0)
    (hg : Tendsto g (𝓝[>] 0) l) : Tendsto (p.withEnzymeFn f) (𝓝[>] 0) l :=
  hg.congr' (eventually_mem_nhdsWithin.mono fun e0 (he0 : 0 < e0) ↦
    by rw [withEnzymeFn_of_pos f he0, hfg e0 he0])

private lemma mul_log_one_div_le_sqrt {x : ℝ} (hx : 0 < x) :
    x * Real.log (1 / x) ≤ Real.sqrt x := by
  let u : ℝ := 1 / Real.sqrt (Real.sqrt x)
  have hlog_eq : Real.log (1 / x) = 4 * Real.log u := by
    rw [show 1 / x = u ^ 4 by dsimp only [u]; rw [div_pow, one_pow,
      show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x),
      Real.sq_sqrt hx.le], Real.log_pow]; norm_num
  have h4log_le : 4 * Real.log u ≤ u ^ 2 := by
    have := Real.log_le_sub_one_of_pos
      (one_div_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)))
    nlinarith [sq_nonneg (u - 2)]
  have hu2 : u ^ 2 = 1 / Real.sqrt x := by
    dsimp only [u]; rw [div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]
  calc x * Real.log (1 / x) ≤ x * u ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hx.le
    _ = Real.sqrt x := by
      rw [hu2, mul_one_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hx), Real.mul_self_sqrt hx.le]

private lemma tendsto_mul_log_one_div_zero_nhdsGT :
    Tendsto (fun x : ℝ ↦ x * Real.log (1 / x)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsGT_zero_of_continuousAt Real.continuous_sqrt.continuousAt Real.sqrt_zero) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact mul_nonneg hx.1.le (Real.log_nonneg ((one_le_div hx.1).mpr hx.2.le))
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact mul_log_one_div_le_sqrt hx.1

private lemma tendsto_mul_log_const_div_zero_nhdsGT {C : ℝ} (hC : 0 < C) :
    Tendsto (fun x : ℝ ↦ x * Real.log (C / x)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x * Real.log C + x * Real.log (1 / x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, add_zero] using ((tendsto_nhdsGT_zero_of_continuousAt
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ x) 0) rfl).mul tendsto_const_nhds).add
      tendsto_mul_log_one_div_zero_nhdsGT
  refine h1.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
  dsimp only; rw [show C / x = C * (1 / x) by ring, Real.log_mul hC.ne' (one_div_ne_zero hx.ne')]
  ring

private lemma tendsto_mul_log_one_add_const_div_nhdsGT {C : ℝ} (hC : 0 < C) :
    Tendsto (fun x : ℝ ↦ x * Real.log (1 + C / x)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x * Real.log (x + C) + x * Real.log (1 / x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, add_zero] using ((tendsto_nhdsGT_zero_of_continuousAt
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ x) 0) rfl).mul
      (tendsto_nhdsGT_zero_of_continuousAt
        ((by fun_prop : ContinuousAt (fun x : ℝ ↦ x + C) 0).log (by simp [hC.ne'])) rfl)).add
      tendsto_mul_log_one_div_zero_nhdsGT
  refine h1.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
  dsimp only
  rw [show 1 + C / x = (x + C) * (1 / x) by field_simp [hx.ne'],
    Real.log_mul (by linarith) (one_div_ne_zero hx.ne')]
  ring

private lemma tendsto_log_one_div_atTop_nhdsGT :
    Tendsto (fun x : ℝ ↦ Real.log (1 / x)) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp ((tendsto_inv_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop).congr fun x ↦ (one_div x).symm)

private lemma tendsto_one_add_const_div_log_nhdsGT (C : ℝ) :
    Tendsto (fun x : ℝ ↦ 1 + C / Real.log (1 / x)) (𝓝[>] 0) (𝓝 1) := by
  simpa only [add_zero] using
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_log_one_div_atTop_nhdsGT)

private lemma select_q_for_uppertime (C_bound η : ℝ) (hη : 0 < η) :
    ∃ q : ℝ, 1 / 2 ≤ q ∧ q < 1 ∧ 1 / q < 1 + η ∧
      4 * q * Real.log (1 / q) * Real.log (4 * C_bound) < 1 := by
  have h1 : ∀ᶠ q in 𝓝[<] (1 : ℝ), 1 / 2 ≤ q ∧ q < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with _ hq
    exact ⟨hq.1.le, hq.2⟩
  have h2 : Tendsto (fun q : ℝ ↦ 1 / q) (𝓝[<] 1) (𝓝 1) := by
    simpa only [div_one] using (show ContinuousAt (fun q : ℝ ↦ 1 / q) 1 by
      fun_prop (disch := norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  have hc : ContinuousAt (fun q : ℝ ↦ 4 * q * Real.log (1 / q) * Real.log (4 * C_bound)) 1 :=
    ((by fun_prop : ContinuousAt (fun q : ℝ ↦ 4 * q) 1).mul
      ((by fun_prop (disch := norm_num) : ContinuousAt (fun q : ℝ ↦ 1 / q) 1).log
        (by norm_num))).mul continuousAt_const
  have h3 : Tendsto (fun q : ℝ ↦ 4 * q * Real.log (1 / q) * Real.log (4 * C_bound))
      (𝓝[<] 1) (𝓝 0) := by
    simpa only [div_one, Real.log_one, mul_zero, zero_mul] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨q, hq1, hq2, hq3⟩ :=
    (h1.and ((h2.eventually (gt_mem_nhds (by linarith : 1 < 1 + η))).and
      (h3.eventually (gt_mem_nhds zero_lt_one)))).exists
  exact ⟨q, hq1.1, hq1.2, hq2, hq3⟩

private lemma scaleEnzyme_epsSSl (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    (p.scaleEnzyme e0 he0).epsSSl = e0 / (p.km + p.s0) := by rw [epsSSl_def]; simp

private lemma scaleEnzyme_epsRS (p : Kinetics) (e0 : ℝ) (he0 : 0 < e0) :
    (p.scaleEnzyme e0 he0).epsRS = e0 / p.km := by rw [epsRS_def]; simp

private lemma tendsto_epsSSl_nhdsGT_zero (p : Kinetics) :
    Tendsto (fun e0 : ℝ ↦ e0 / (p.km + p.s0)) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsGT_zero_of_continuousAt (by fun_prop) (zero_div _),
    eventually_mem_nhdsWithin.mono fun _ he0 ↦ div_pos he0 (add_pos p.km_pos p.hs0)⟩

private lemma tendsto_withEnzyme_comp_epsSSl_nhdsGT {p : Kinetics} {f : Kinetics → ℝ}
    {h : ℝ → ℝ} {y : ℝ} (hlim : Tendsto h (𝓝[>] 0) (𝓝 y))
    (heq : ∀ (e0 : ℝ) (he0 : 0 < e0), e0 / (p.km + p.s0) < 1 →
      h (p.scaleEnzyme e0 he0).epsSSl = f (p.scaleEnzyme e0 he0)) :
    Tendsto (p.withEnzymeFn f) (𝓝[>] 0) (𝓝 y) := by
  refine (hlim.comp p.tendsto_epsSSl_nhdsGT_zero).congr' ?_
  filter_upwards [p.tendsto_epsSSl_nhdsGT_zero.eventually
      (nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)),
    eventually_mem_nhdsWithin] with e0 hlt1 (he0 : 0 < e0)
  rw [Function.comp_apply, ← p.scaleEnzyme_epsSSl e0 he0, withEnzymeFn_of_pos _ he0]
  exact heq e0 he0 hlt1

private lemma log_inv_epsSSl_pos {r : Kinetics} (hlt : r.epsSSl < 1) :
    0 < Real.log (1 / r.epsSSl) :=
  Real.log_pos ((one_lt_div r.epsSSl_pos).mpr hlt)

private lemma tendsto_withEnzymeFn_of_div_mul {p : Kinetics} {f g : Kinetics → ℝ} {y z : ℝ}
    (hg_ne : ∀ (e0 : ℝ) (he0 : 0 < e0), g (p.scaleEnzyme e0 he0) ≠ 0)
    (hdiv : Tendsto (p.withEnzymeFn fun r ↦ f r / g r) (𝓝[>] 0) (𝓝 y))
    (hg : Tendsto (p.withEnzymeFn g) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (p.withEnzymeFn f) (𝓝[>] 0) (𝓝 (y * z)) :=
  (hdiv.mul hg).congr' (eventually_mem_nhdsWithin.mono fun e0 (he0 : 0 < e0) ↦ by
    simp only [withEnzymeFn_of_pos _ he0]; exact div_mul_cancel₀ _ (hg_ne e0 he0))

private lemma eventually_epsSSl_uppertime {fn : ℝ → ℝ} (ht : Tendsto fn (𝓝[>] 0) (𝓝 0))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ),
      fn x < Real.exp (-1) ∧ fn x ≤ (9 / 16 : ℝ) * (q * Real.log (1 / q)) ^ 2 := by
  have hpos : 0 < (9 / 16 : ℝ) * (q * Real.log (1 / q)) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (mul_pos hq0 (Real.log_pos ((one_lt_div hq0).mpr hq1))))
  filter_upwards [ht.eventually (gt_mem_nhds (Real.exp_pos (-1))),
    ht.eventually (gt_mem_nhds hpos)] with _ h1 h2
  exact ⟨h1, h2.le⟩

/-- Segel--Slemrod parameter `ε_{SSl}` tends to `0` as `e₀ → 0⁺`. -/
theorem tendsto_epsSSl_zero_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn Kinetics.epsSSl) (𝓝[>] 0) (𝓝 0) :=
  tendsto_withEnzymeFn_of (fun e0 ↦ e0 / (p.km + p.s0)) p.scaleEnzyme_epsSSl
    (tendsto_nhdsGT_zero_of_continuousAt (by fun_prop) (zero_div _))

/-- Reich--Selkov parameter `ε_{RS}` tends to `0` as `e₀ → 0⁺`. -/
theorem tendsto_epsRS_zero_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn Kinetics.epsRS) (𝓝[>] 0) (𝓝 0) :=
  tendsto_withEnzymeFn_of (fun e0 ↦ e0 / p.km) p.scaleEnzyme_epsRS
    (tendsto_nhdsGT_zero_of_continuousAt (by fun_prop) (zero_div _))

/-- Parameter `ε_{MM}` tends to `0` as `e₀ → 0⁺`. -/
theorem tendsto_epsMM_zero_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn Kinetics.epsMM) (𝓝[>] 0) (𝓝 0) :=
  tendsto_withEnzymeFn_of (fun e0 ↦ p.k1 * p.k2 * e0 / (p.km1 + p.k2) ^ 2)
    (fun _ _ ↦ by rw [epsMM_def]; simp) (tendsto_nhdsGT_zero_of_continuousAt (by fun_prop)
    (by simp))

/-- Linear slow-phase error parameter `ε_L` tends to `0` as `e₀ → 0⁺`. -/
theorem tendsto_epsL_zero_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn Kinetics.epsL) (𝓝[>] 0) (𝓝 0) :=
  tendsto_withEnzymeFn_of (fun e0 ↦ e0 / p.km * ((p.km + p.s0) * (p.ks + p.s0) / p.km ^ 2))
    (fun _ _ ↦ by rw [epsL_def, epsRS_def]; simp)
    (tendsto_nhdsGT_zero_of_continuousAt (by fun_prop) (by simp))

/-- Asymptotic ratio `δ^* / ε_{RS} → 1` as `e₀ → 0⁺`. -/
theorem tendsto_deltaStar_div_epsRS_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦ r.deltaStar / r.epsRS) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_withEnzymeFn_of (fun e0 ↦ 2 * p.km / ((p.km + e0) *
      (1 + Real.sqrt (1 - 4 * p.k2 * e0 / (p.k1 * (p.km + e0) ^ 2))))) (fun e0 he0 ↦ ?_) ?_
  · set r := p.scaleEnzyme e0 he0
    set x := 4 * p.k2 * e0 / (p.k1 * (p.km + e0) ^ 2)
    have hsq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt (le_of_lt (by
      simpa only [r, x, scaleEnzyme_k2, scaleEnzyme_e0, scaleEnzyme_k1, scaleEnzyme_km] using
        r.deltaStar_radicand_pos))
    have hrat : 1 - Real.sqrt (1 - x) = x / (1 + Real.sqrt (1 - x)) := by
      field_simp [(by positivity : 1 + Real.sqrt (1 - x) ≠ 0)]; linarith
    rw [deltaStar_def, scaleEnzyme_epsRS]
    simp only [r, scaleEnzyme_k1, scaleEnzyme_k2, scaleEnzyme_km, scaleEnzyme_e0]
    change p.k1 / (2 * p.k2) * (p.km + e0) * (1 - Real.sqrt (1 - x)) / (e0 / p.km) = _
    rw [hrat]; dsimp only [x]
    field_simp [p.hk1.ne', p.hk2.ne', p.km_pos.ne', he0.ne', (add_pos p.km_pos he0).ne',
      (by positivity : 1 + Real.sqrt (1 - x) ≠ 0)]; norm_num
  · have hden : ContinuousAt (fun e0 : ℝ ↦ (p.km + e0) *
        (1 + Real.sqrt (1 - 4 * p.k2 * e0 / (p.k1 * (p.km + e0) ^ 2)))) 0 := by
      fun_prop (disch := simp only [add_zero]; positivity [p.hk1, p.km_pos])
    exact tendsto_nhdsGT_zero_of_continuousAt (continuousAt_const.div hden (by
      simp only [add_zero, mul_zero, zero_div, sub_zero, Real.sqrt_one]; positivity [p.km_pos]))
      (by simp only [add_zero, mul_zero, zero_div, sub_zero, Real.sqrt_one]
          field_simp [p.km_pos.ne']; ring)

/-- Limit `ε_W / ε_{SSl} → exp(s₀ / K_M - 1) (K_M + s₀) / K_M` as `e₀ → 0⁺`. -/
theorem tendsto_epsW_div_epsSSl_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦ r.epsW / r.epsSSl) (𝓝[>] 0)
      (𝓝 (Real.exp (p.s0 / p.km - 1) * ((p.km + p.s0) / p.km))) := by
  have hev_delta : Tendsto (p.withEnzymeFn Kinetics.deltaStar) (𝓝[>] 0) (𝓝 0) := by
    simpa only [one_mul] using tendsto_withEnzymeFn_of_div_mul
      (fun e0 he0 ↦ (p.scaleEnzyme e0 he0).epsRS_pos.ne')
      p.tendsto_deltaStar_div_epsRS_nhdsGT p.tendsto_epsRS_zero_nhdsGT
  have h1 : Tendsto (p.withEnzymeFn fun r ↦ r.epsW / r.epsSSl) (𝓝[>] 0)
      (𝓝 (Real.exp (p.s0 / p.km - 1) * (1 / (1 - 0) * ((p.km + p.s0) / p.km)))) :=
    ((tendsto_const_nhds (x := Real.exp (p.s0 / p.km - 1))).mul
      ((p.tendsto_deltaStar_div_epsRS_nhdsGT.div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hev_delta) (by norm_num)).mul
        (tendsto_const_nhds (x := (p.km + p.s0) / p.km)))).congr'
      (eventually_mem_nhdsWithin.mono fun e0 (he0 : 0 < e0) ↦ by
        set r := p.scaleEnzyme e0 he0; simp only [Pi.div_apply, withEnzymeFn_of_pos _ he0]
        rw [r.epsW_def, r.epsRS_def, r.epsSSl_def]
        simp only [r, scaleEnzyme_s0, scaleEnzyme_km, scaleEnzyme_e0]
        field_simp [(sub_pos.mpr r.deltaStar_lt_one).ne', (add_pos p.km_pos p.hs0).ne',
          p.km_pos.ne', he0.ne'])
  simpa only [sub_zero, div_one, one_mul, mul_assoc] using h1

/-- Lambert `W` slow-phase error parameter `ε_W` tends to `0` as `e₀ → 0⁺`. -/
theorem tendsto_epsW_zero_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn Kinetics.epsW) (𝓝[>] 0) (𝓝 0) := by
  simpa only [mul_zero] using tendsto_withEnzymeFn_of_div_mul
    (fun e0 he0 ↦ (p.scaleEnzyme e0 he0).epsSSl_pos.ne')
    p.tendsto_epsW_div_epsSSl_nhdsGT p.tendsto_epsSSl_zero_nhdsGT

/-- Asymptotic ratio `t_ℓ^\dagger / t^* → 1` as `e₀ → 0⁺`. -/
theorem tendsto_tEllDagger_div_tCrossApprox_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦ r.tEllDagger / r.tCrossApprox) (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ (1 - x) * (1 + Real.log ((p.km1 + p.k2) / p.k2) /
      Real.log (1 / x))) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero, one_mul] using
      (tendsto_nhdsGT_zero_of_continuousAt (by fun_prop) (sub_zero 1)).mul
        (tendsto_one_add_const_div_log_nhdsGT _)
  refine tendsto_withEnzyme_comp_epsSSl_nhdsGT hlim fun e0 he0 hlt1 ↦ ?_
  set r := p.scaleEnzyme e0 he0
  have hlog := log_inv_epsSSl_pos (p.scaleEnzyme_epsSSl e0 he0 ▸ hlt1)
  rw [r.tEllDagger_def, r.tCrossApprox_def, scaleEnzyme_tSSl, scaleEnzyme_km1, scaleEnzyme_k2]
  set L := Real.log (1 / r.epsSSl); field_simp [p.tSSl_pos.ne', hlog.ne']

/-- Asymptotic ratio `t_u^\dagger(q) / t^* → 1 / q` as `e₀ → 0⁺` for `q > 0`. -/
theorem tendsto_tUDagger_div_tCrossApprox_nhdsGT (p : Kinetics) {q : ℝ} (hq : 0 < q) :
    Tendsto (p.withEnzymeFn fun r ↦ r.tUDagger q / r.tCrossApprox) (𝓝[>] 0) (𝓝 (1 / q)) := by
  have hlog_num : Tendsto (fun x : ℝ ↦ Real.log (x + p.cStar / q)) (𝓝[>] 0)
      (𝓝 (Real.log (p.cStar / q))) := tendsto_nhdsGT_zero_of_continuousAt ((by fun_prop :
    ContinuousAt (fun x : ℝ ↦ x + p.cStar / q) 0).log (by simp [(div_pos p.cStar_pos hq).ne']))
    (by simp)
  have hlim : Tendsto (fun x : ℝ ↦ (1 / q) * (1 + Real.log (x + p.cStar / q) /
      Real.log (1 / x))) (𝓝[>] 0) (𝓝 (1 / q)) := by
    simpa only [add_zero, mul_one] using (tendsto_const_nhds (x := 1 / q)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (hlog_num.div_atTop tendsto_log_one_div_atTop_nhdsGT))
  refine tendsto_withEnzyme_comp_epsSSl_nhdsGT hlim fun e0 he0 hlt1 ↦ ?_
  set r := p.scaleEnzyme e0 he0
  have hlog := log_inv_epsSSl_pos (p.scaleEnzyme_epsSSl e0 he0 ▸ hlt1)
  rw [r.tUDagger_def, r.tCrossApprox_def, scaleEnzyme_tSSl,
    show 1 + 1 / r.epsSSl * (r.cStar / q) = (1 / r.epsSSl) * (r.epsSSl + p.cStar / q) by
      rw [scaleEnzyme_cStar]; field_simp [r.epsSSl_pos.ne', hq.ne'],
    Real.log_mul (one_div_ne_zero r.epsSSl_pos.ne')
      (by positivity [r.epsSSl_pos, p.cStar_pos, hq])]
  set L := Real.log (1 / r.epsSSl); field_simp [p.tSSl_pos.ne', hlog.ne', hq.ne']

/-- Asymptotic ratio `t_u^\dagger(1) / t^* → 1` as `e₀ → 0⁺`. -/
theorem tendsto_tUDagger_one_div_tCrossApprox_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦ r.tUDagger 1 / r.tCrossApprox) (𝓝[>] 0) (𝓝 1) := by
  simpa only [div_one] using p.tendsto_tUDagger_div_tCrossApprox_nhdsGT zero_lt_one

private lemma eventually_tCrossVal_le_tUDagger_enzyme (p : Kinetics) {q : ℝ} (hq_half : 1 / 2 ≤ q)
    (hq1 : q < 1) (hq_cond : 4 * q * Real.log (1 / q) * Real.log (4 * p.cStar) < 1) :
    ∀ᶠ e0 in 𝓝[>] (0 : ℝ),
      ∀ he0 : 0 < e0, (p.scaleEnzyme e0 he0).tCrossVal ≤ (p.scaleEnzyme e0 he0).tUDagger q := by
  filter_upwards [eventually_epsSSl_uppertime p.tendsto_epsSSl_zero_nhdsGT (by linarith) hq1]
    with e0 ⟨h1, h2⟩ he0
  set r := p.scaleEnzyme e0 he0; rw [withEnzymeFn_of_pos _ he0] at h1 h2
  have hcrit := r.isMMSolution_mmSol.uppertime_criteria hq_half hq1
    (by simpa only [r, scaleEnzyme_cStar] using hq_cond) h1 h2
  rw [r.tCrossVal_def]; exact hcrit.2.1.trans hcrit.2.2

/-- Exact crossing-time asymptotic `t_cross / (t_{SSl} log(1 / ε_{SSl})) → 1` as `e₀ → 0⁺`. -/
theorem tendsto_tCross_div_tCrossApprox_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦ r.tCrossVal / r.tCrossApprox) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨q, hq_half, hq1, _, hq_cond⟩ := select_q_for_uppertime p.cStar (ε / 2) (half_pos hε)
  have hq0 : 0 < q := by linarith
  filter_upwards [eventually_mem_nhdsWithin,
    p.eventually_tCrossVal_le_tUDagger_enzyme hq_half hq1 hq_cond,
    p.tendsto_epsSSl_zero_nhdsGT.eventually (gt_mem_nhds zero_lt_one),
    p.tendsto_tEllDagger_div_tCrossApprox_nhdsGT.eventually
      (lt_mem_nhds (by linarith : 1 - ε < 1)),
    (p.tendsto_tUDagger_div_tCrossApprox_nhdsGT hq0).eventually
      (gt_mem_nhds (by linarith : 1 / q < 1 / q + ε / 2))]
    with e0 (he0 : 0 < e0) hle_q hlt1 hlo hui
  set r := p.scaleEnzyme e0 he0; rw [withEnzymeFn_of_pos _ he0] at hlt1 hlo hui ⊢
  have htca_pos : 0 < r.tCrossApprox :=
    r.tCrossApprox_def ▸ mul_pos r.tSSl_pos (log_inv_epsSSl_pos hlt1)
  have hsand_lo := lt_of_lt_of_le hlo (div_le_div_of_nonneg_right
    (r.tCrossVal_def ▸ (r.tEllDagger_le_tEll hlt1.le).trans r.isMMSolution_mmSol.tEll_le_tCross)
    htca_pos.le)
  have hsand_hi := lt_of_le_of_lt (div_le_div_of_nonneg_right (hle_q he0) htca_pos.le)
    (by linarith : r.tUDagger q / r.tCrossApprox < 1 + ε)
  rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Asymptotic ratio `t_ons(M) / t^* → 1` as `e₀ → 0⁺` for `M > 0`. -/
theorem tendsto_tOns_div_tCrossApprox_nhdsGT (p : Kinetics) {M : ℝ} (hM : 0 < M) :
    Tendsto (p.withEnzymeFn fun r ↦ r.tOns M / r.tCrossApprox) (𝓝[>] 0) (𝓝 1) := by
  let c0 : ℝ := p.k2 / (p.k1 * p.km)
  have hc0_pos : 0 < c0 := div_pos p.hk2 (mul_pos p.hk1 p.km_pos)
  let cfn (x : ℝ) : ℝ := (1 + c0 / (1 + x) * x) / (M + c0 / (1 + x))
  have harg_tend : Tendsto (fun x : ℝ ↦ Real.log (cfn x)) (𝓝[>] 0)
      (𝓝 (Real.log (1 / (M + c0)))) := tendsto_nhdsGT_zero_of_continuousAt
    ((by fun_prop (disch := simp only [add_zero, div_one]; positivity [hM, hc0_pos]) :
      ContinuousAt cfn 0).log (by simp [cfn, (add_pos hM hc0_pos).ne'])) (by simp [cfn])
  have hlim : Tendsto (fun x : ℝ ↦ (1 + x)⁻¹ * (1 + Real.log (cfn x) / Real.log (1 / x)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero, inv_one, mul_one] using
      (tendsto_nhdsGT_zero_of_continuousAt (by fun_prop (disch := norm_num) :
        ContinuousAt (fun x : ℝ ↦ (1 + x)⁻¹) 0) (by simp)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          (harg_tend.div_atTop tendsto_log_one_div_atTop_nhdsGT))
  refine tendsto_withEnzyme_comp_epsSSl_nhdsGT hlim fun e0 he0 hlt1 ↦ ?_
  set r := p.scaleEnzyme e0 he0; have hx0 : 0 < r.epsSSl := r.epsSSl_pos
  have hlog := log_inv_epsSSl_pos (p.scaleEnzyme_epsSSl e0 he0 ▸ hlt1)
  have h1x : 0 < 1 + r.epsSSl := by linarith
  have hcfn : 0 < cfn r.epsSSl := by dsimp only [cfn]; positivity [hc0_pos, h1x, hx0, hM]
  have hden : 0 < M + c0 / (1 + r.epsSSl) := by positivity [hM, hc0_pos, h1x]
  have hsplit : (1 + p.k2 / (p.k1 * p.km * (1 + r.epsSSl)) * r.epsSSl) /
      (M * r.epsSSl + p.k2 / (p.k1 * p.km * (1 + r.epsSSl)) * r.epsSSl) =
      (1 / r.epsSSl) * cfn r.epsSSl := by
    dsimp only [cfn, c0] at hden ⊢
    field_simp [p.hk1.ne', p.km_pos.ne', h1x.ne', hx0.ne', hden.ne']
  rw [r.tOns_def, r.tCrossApprox_def, scaleEnzyme_tSSl, scaleEnzyme_k2, scaleEnzyme_k1,
    scaleEnzyme_km, hsplit, Real.log_mul (one_div_ne_zero hx0.ne') hcfn.ne']
  set L := Real.log (1 / r.epsSSl); field_simp [p.tSSl_pos.ne', hlog.ne', h1x.ne']

/-- Scaled barrier limit `L^*(t_{SSl}) / (s₀ ε_{SSl}) → -exp(-1)` as `e₀ → 0⁺`. -/
theorem tendsto_lowerLinLStar_tSSl_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦ r.lowerLinLStar r.tSSl / (r.s0 * r.epsSSl))
      (𝓝[>] 0) (𝓝 (-Real.exp (-1))) := by
  let c0 : ℝ := p.k2 / (p.k1 * p.km)
  refine tendsto_withEnzyme_comp_epsSSl_nhdsGT (tendsto_nhdsGT_zero_of_continuousAt
    (by fun_prop (disch := norm_num) : ContinuousAt (fun x : ℝ ↦
      -(1 + c0 / (1 + x) * x) * Real.exp (-(1 + x)) + c0 / (1 + x) * x) 0)
    (by simp)) fun e0 he0 _ ↦ ?_
  set r := p.scaleEnzyme e0 he0
  rw [← div_div, r.lowerLinLStar_tSSl_eq, mul_div_cancel_left₀ _ r.epsSSl_pos.ne']
  simp only [r, scaleEnzyme_k2, scaleEnzyme_k1, scaleEnzyme_km]
  dsimp only [c0]; field_simp [p.hk1.ne', p.km_pos.ne',
    (by positivity [(p.scaleEnzyme e0 he0).epsSSl_pos] : 1 + (p.scaleEnzyme e0 he0).epsSSl ≠ 0)]

/-- Asymptotic sandwich for transient substrate depletion relative to `Δ^{**}` as `e₀ → 0⁺`. -/
theorem eventually_initLoss_sandwich_nhdsGT (p : Kinetics) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e0 in 𝓝[>] (0 : ℝ),
      p.k2 / (p.k1 * (p.km + p.s0)) - δ ≤
        p.withEnzymeFn (fun r ↦ ((r.s0 - r.sCrossVal) / r.s0) / r.deltaDoubleStar) e0 ∧
      p.withEnzymeFn (fun r ↦ ((r.s0 - r.sCrossVal) / r.s0) / r.deltaDoubleStar) e0 ≤ 1 + δ := by
  let K0 : ℝ := p.k2 / (p.k1 * (p.km + p.s0)); let ρ : ℝ := min 1 δ
  have hρ_pos : 0 < ρ := lt_min zero_lt_one hδ
  have hK0_ρ_lt : K0 - δ < (1 - ρ / 2) * K0 := by
    have hK0_lt1 : K0 < 1 := by
      rw [div_lt_one (mul_pos p.hk1 (add_pos p.km_pos p.hs0)), mul_add, p.k1_mul_km]
      linarith [p.hkm1, mul_pos p.hk1 p.hs0]
    nlinarith [min_le_right 1 δ, show 0 < K0 by
      dsimp only [K0]; positivity [p.hk2, p.hk1, p.km_pos, p.hs0]]
  have hmullog : Tendsto (fun x : ℝ ↦ x * Real.log (p.k1 * p.km / (p.k2 * x))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_mul_log_const_div_zero_nhdsGT (by positivity [p.hk1, p.km_pos, p.hk2] :
      0 < p.k1 * p.km / p.k2)).congr fun x ↦ by
      rw [show p.k1 * p.km / p.k2 / x = p.k1 * p.km / (p.k2 * x) by ring]
  have hlow_lim : Tendsto (fun x : ℝ ↦ (1 - ρ / 2) * K0 * (1 - x) *
      (1 + Real.log (p.k1 * p.km / p.k2) / Real.log (1 / x)))
      (𝓝[>] 0) (𝓝 ((1 - ρ / 2) * K0)) := by
    simpa only [mul_one] using (tendsto_nhdsGT_zero_of_continuousAt (by fun_prop) (by simp) :
      Tendsto (fun x : ℝ ↦ (1 - ρ / 2) * K0 * (1 - x))
        (𝓝[>] 0) (𝓝 ((1 - ρ / 2) * K0))).mul (tendsto_one_add_const_div_log_nhdsGT _)
  obtain ⟨q, hq_half, hq1, _, hq_cond⟩ := select_q_for_uppertime p.cStar (δ / 2) (half_pos hδ)
  have hq0 : 0 < q := by linarith
  filter_upwards [eventually_mem_nhdsWithin,
    (hmullog.comp p.tendsto_epsSSl_nhdsGT_zero).eventually (gt_mem_nhds hρ_pos),
    (hlow_lim.comp p.tendsto_epsSSl_nhdsGT_zero).eventually (lt_mem_nhds hK0_ρ_lt),
    p.eventually_tCrossVal_le_tUDagger_enzyme hq_half hq1 hq_cond,
    p.tendsto_epsSSl_zero_nhdsGT.eventually (gt_mem_nhds zero_lt_one),
    (p.tendsto_tUDagger_div_tCrossApprox_nhdsGT hq0).eventually
      (gt_mem_nhds (by linarith : 1 / q < 1 + δ))]
    with e0 (he0 : 0 < e0) hcond hlo hle_q hlt1 hui
  set r := p.scaleEnzyme e0 he0; rw [withEnzymeFn_of_pos _ he0] at hlt1 hui ⊢
  simp only [Function.comp_apply, ← p.scaleEnzyme_epsSSl e0 he0] at hcond hlo
  have hlog_pos := log_inv_epsSSl_pos hlt1
  have hdd_pos : 0 < r.deltaDoubleStar := r.deltaDoubleStar_def ▸ mul_pos r.epsSSl_pos hlog_pos
  have hsharp := r.isMMSolution_mmSol.initLoss_lower_bound_sharp hlt1.le
    (by simpa only [r, scaleEnzyme_k1, scaleEnzyme_km, scaleEnzyme_k2] using hcond)
  rw [r.isMMSolution_mmSol.sCross_eq_sCrossVal] at hsharp
  have hlo_eq : (1 - ρ / 2) * (r.k2 / (r.k1 * (r.km + r.s0))) * r.epsSSl * (1 - r.epsSSl) *
      Real.log (r.k1 * r.km / (r.epsSSl * r.k2)) / r.deltaDoubleStar = (1 - ρ / 2) * K0 *
      (1 - r.epsSSl) * (1 + Real.log (p.k1 * p.km / p.k2) / Real.log (1 / r.epsSSl)) := by
    rw [r.deltaDoubleStar_def, show r.k1 * r.km / (r.epsSSl * r.k2) =
        (p.k1 * p.km / p.k2) * (1 / r.epsSSl) by
          simp only [r, scaleEnzyme_k1, scaleEnzyme_km, scaleEnzyme_k2]; ring,
      Real.log_mul (by positivity [p.hk1, p.km_pos, p.hk2]) (one_div_ne_zero r.epsSSl_pos.ne')]
    simp only [r, scaleEnzyme_k2, scaleEnzyme_k1, scaleEnzyme_km, scaleEnzyme_s0]
    rw [show p.k2 / (p.k1 * (p.km + p.s0)) = K0 from rfl]
    set x := (p.scaleEnzyme e0 he0).epsSSl; have hx_ne : x ≠ 0 := r.epsSSl_pos.ne'
    set L := Real.log (1 / x); field_simp [hx_ne, hlog_pos.ne']; ring
  have hup := r.isMMSolution_mmSol.initLoss_upper_bound hq0 (hle_q he0)
  have hup_bd := r.isMMSolution_mmSol.sCross_eq_sCrossVal ▸ hup.1.trans hup.2
  have hup_eq : ((1 / q) * r.epsSSl * Real.log (1 + (r.cStar / q) * (1 / r.epsSSl))) /
      r.deltaDoubleStar = r.tUDagger q / r.tCrossApprox := by
    rw [r.deltaDoubleStar_def, r.tUDagger_def, r.tCrossApprox_def,
      show 1 / r.epsSSl * (r.cStar / q) = r.cStar / q * (1 / r.epsSSl) by ring]
    field_simp [r.epsSSl_pos.ne', r.tSSl_pos.ne']
  exact ⟨hlo.le.trans (by rw [← hlo_eq]; exact div_le_div_of_nonneg_right hsharp hdd_pos.le),
    (div_le_div_of_nonneg_right hup_bd hdd_pos.le).trans (by rw [hup_eq]; exact hui.le)⟩

/-- Transient relative substrate depletion `(s₀ - s_cross) / s₀` tends to `0` as `e₀ → 0⁺`. -/
theorem tendsto_initLoss_zero_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦ (r.s0 - r.sCrossVal) / r.s0) (𝓝[>] 0) (𝓝 0) := by
  have h2dd : Tendsto (fun e0 ↦ 2 * p.withEnzymeFn Kinetics.deltaDoubleStar e0) (𝓝[>] 0) (𝓝 0) :=
    by simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_withEnzymeFn_of
      (fun e0 ↦ (e0 / (p.km + p.s0)) * Real.log (1 / (e0 / (p.km + p.s0))))
      (fun e0 he0 ↦ by rw [deltaDoubleStar_def, p.scaleEnzyme_epsSSl e0 he0])
      (tendsto_mul_log_one_div_zero_nhdsGT.comp p.tendsto_epsSSl_nhdsGT_zero))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2dd ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with e0 (he0 : 0 < e0)
    set r := p.scaleEnzyme e0 he0; rw [withEnzymeFn_of_pos _ he0]
    rw [← r.isMMSolution_mmSol.sCross_eq_sCrossVal]
    exact div_nonneg (sub_nonneg.mpr r.isMMSolution_mmSol.sCross_lt_s0.le) r.hs0.le
  · filter_upwards [eventually_mem_nhdsWithin, p.eventually_initLoss_sandwich_nhdsGT zero_lt_one,
      p.tendsto_epsSSl_zero_nhdsGT.eventually (gt_mem_nhds zero_lt_one)]
      with e0 (he0 : 0 < e0) hs hlt1
    set r := p.scaleEnzyme e0 he0; simp only [withEnzymeFn_of_pos _ he0] at hs hlt1 ⊢
    have hdd_pos : 0 < r.deltaDoubleStar :=
      r.deltaDoubleStar_def ▸ mul_pos r.epsSSl_pos (log_inv_epsSSl_pos hlt1)
    linarith [(div_le_iff₀ hdd_pos).mp hs.2]

private lemma tendsto_epsSSl_log_add_const_div_nhdsGT (p : Kinetics) (C_tail : ℝ) :
    Tendsto (p.withEnzymeFn fun r ↦
      (r.epsSSl * (Real.log (r.cStar / r.epsSSl) + C_tail)) / r.epsDoubleDagger)
      (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_withEnzyme_comp_epsSSl_nhdsGT
    (tendsto_one_add_const_div_log_nhdsGT (Real.log p.cStar + C_tail)) fun e0 he0 hlt1 ↦ ?_
  set r := p.scaleEnzyme e0 he0
  have hlog := log_inv_epsSSl_pos (p.scaleEnzyme_epsSSl e0 he0 ▸ hlt1)
  rw [r.epsDoubleDagger_def, scaleEnzyme_cStar]
  set x := r.epsSSl; have hx_ne : x ≠ 0 := r.epsSSl_pos.ne'
  rw [show p.cStar / x = p.cStar * (1 / x) by ring,
    Real.log_mul p.cStar_pos.ne' (one_div_ne_zero hx_ne)]
  set L := Real.log (1 / x); field_simp [hx_ne, hlog.ne']; ring

/-- Asymptotic ratio `ε^\dagger_L / ε^\ddagger → 1` as `e₀ → 0⁺`. -/
theorem tendsto_epsDaggerL_div_epsDoubleDagger_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦ r.epsDaggerL / r.epsDoubleDagger) (𝓝[>] 0) (𝓝 1) :=
  (p.tendsto_epsSSl_log_add_const_div_nhdsGT
    ((p.km + p.s0) ^ 2 * (p.ks + p.s0) / p.km ^ 3)).congr'
    (eventually_mem_nhdsWithin.mono fun e0 (he0 : 0 < e0) ↦ by
      simp only [withEnzymeFn_of_pos _ he0, epsDaggerL_def, scaleEnzyme_km, scaleEnzyme_s0,
        scaleEnzyme_ks])

/-- Asymptotic ratio `ε^\dagger_M / ε^\ddagger → 1` as `e₀ → 0⁺`. -/
theorem tendsto_epsDaggerM_div_epsDoubleDagger_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦ r.epsDaggerM / r.epsDoubleDagger) (𝓝[>] 0) (𝓝 1) :=
  (p.tendsto_epsSSl_log_add_const_div_nhdsGT
    (Real.exp (p.s0 / p.km - 1) * ((p.km + p.s0) / p.km))).congr'
    (eventually_mem_nhdsWithin.mono fun e0 (he0 : 0 < e0) ↦ by
      simp only [withEnzymeFn_of_pos _ he0, epsDaggerM_def, scaleEnzyme_km, scaleEnzyme_s0])

/-- Asymptotic ratio `(ε_{opt} + ε_W) / ε^\S_M → 1` as `e₀ → 0⁺`. -/
theorem tendsto_epsOpt_add_epsW_div_epsSectionM_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦ (r.epsOpt + r.epsW) / r.epsSectionM) (𝓝[>] 0) (𝓝 1) := by
  let a : ℝ := (p.ks + p.s0) / (p.km + p.s0)
  let b : ℝ := Real.exp (p.s0 / p.km - 1) * ((p.km + p.s0) / p.km)
  have hden_pos : 0 < a + b := by dsimp only [a, b]; positivity [p.ks_pos, p.hs0, p.km_pos]
  have hlim :=
    ((tendsto_const_nhds (x := a)).add p.tendsto_epsW_div_epsSSl_nhdsGT).div_const (a + b)
  rw [show (a + Real.exp (p.s0 / p.km - 1) * ((p.km + p.s0) / p.km)) / (a + b) = 1 from
    div_self hden_pos.ne'] at hlim
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun e0 (he0 : 0 < e0) ↦ ?_)
  set r := p.scaleEnzyme e0 he0; simp only [withEnzymeFn_of_pos _ he0]
  rw [r.epsOpt_def, r.epsSectionM_def, scaleEnzyme_ks, scaleEnzyme_s0, scaleEnzyme_km]
  change (a + r.epsW / r.epsSSl) / (a + b) = (a * r.epsSSl + r.epsW) / (r.epsSSl * (a + b))
  field_simp [r.epsSSl_pos.ne', hden_pos.ne']

/-- For fixed `q > 0`, the exponential amplification factor in `Proposition~\ref{epsorderprop}`(b)
tends to `1` as `e₀ → 0⁺` (`Remark~\ref{estimate}`(a)). -/
theorem tendsto_earlyQSS_exp_nhdsGT (p : Kinetics) {q : ℝ} (hq : 0 < q) :
    Tendsto (p.withEnzymeFn fun r ↦
      Real.exp ((1 / q) * r.k1 * r.s0 * r.tSSl * r.epsSSl *
        Real.log (1 + (1 / r.epsSSl) * (r.cStar / q)))) (𝓝[>] 0) (𝓝 1) := by
  have hexp_zero : Tendsto (fun x : ℝ ↦ Real.exp ((1 / q) * p.k1 * p.s0 * p.tSSl *
      (x * Real.log (1 + (p.cStar / q) / x)))) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1 / q) * p.k1 * p.s0 * p.tSSl)).mul
          (tendsto_mul_log_one_add_const_div_nhdsGT (div_pos p.cStar_pos hq)))
  refine tendsto_withEnzyme_comp_epsSSl_nhdsGT hexp_zero fun e0 he0 _ ↦ ?_
  set r := p.scaleEnzyme e0 he0
  simp only [r, scaleEnzyme_k1, scaleEnzyme_s0, scaleEnzyme_tSSl, scaleEnzyme_cStar]
  congr 1
  rw [show (p.cStar / q) / (p.scaleEnzyme e0 he0).epsSSl =
    (1 / (p.scaleEnzyme e0 he0).epsSSl) * (p.cStar / q) by ring]
  ring

/-- For `q = 1`, the exponential factor in `Proposition~\ref{epsorderprop}`(b) tends to `1`
as `e₀ → 0⁺` (`Remark~\ref{estimate}`(a)). -/
theorem tendsto_earlyQSS_exp_one_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦
      Real.exp (r.k1 * r.s0 * r.tSSl * r.epsSSl *
        Real.log (1 + (1 / r.epsSSl) * r.cStar))) (𝓝[>] 0) (𝓝 1) := by
  simpa only [div_one, one_mul] using p.tendsto_earlyQSS_exp_nhdsGT zero_lt_one

/-- Leading-order early-QSSA bound on `[0, t_cross]` (`Remark~\ref{estimate}`(a),
`\eqref{estimate}`): for fixed `q ∈ [1/2, 1)` with `4 q log(1/q) log(4 C^*) < 1` and `δ > 0`,
eventually as `e₀ → 0⁺`, any reduced solution `z` from `(0, s₀)` satisfies `0 ≤ z(t) - s(t)` and
`(z(t) - s(t)) / s₀ ≤ ((1 + δ) / q) ε_{opt}` on `[0, t_cross]`. -/
theorem eventually_earlyQSS_le_mul_epsOpt_of_q (p : Kinetics) {q δ : ℝ}
    (hq_half : 1 / 2 ≤ q) (hq1 : q < 1)
    (hq_cond : 4 * q * Real.log (1 / q) * Real.log (4 * p.cStar) < 1) (hδ : 0 < δ) :
    ∀ᶠ e0 in 𝓝[>] (0 : ℝ), ∀ he0 : 0 < e0,
      let r := p.scaleEnzyme e0 he0
      ∀ z : ℝ → ℝ, r.IsReducedMMSolFrom 0 r.s0 z → ∀ t ∈ Icc 0 r.tCrossVal,
        0 ≤ z t - r.mmSolS t ∧ (z t - r.mmSolS t) / r.s0 ≤ ((1 + δ) / q) * r.epsOpt := by
  have hq0 : 0 < q := by linarith
  filter_upwards [eventually_epsSSl_uppertime p.tendsto_epsSSl_zero_nhdsGT hq0 hq1,
    (p.tendsto_earlyQSS_exp_nhdsGT hq0).eventually (gt_mem_nhds (by linarith : 1 < 1 + δ))]
    with e0 ⟨h1, h2⟩ hexp he0
  dsimp only; intro z hz t ht
  set r := p.scaleEnzyme e0 he0; rw [withEnzymeFn_of_pos _ he0] at h1 h2 hexp
  have htc : t ≤ r.isMMSolution_mmSol.tCross := r.tCrossVal_def ▸ ht.2
  have ha := (r.isMMSolution_mmSol.epsorderprop_a hz ht.1 htc).1
  have hcrit := r.isMMSolution_mmSol.uppertime_criteria hq_half hq1
    (by simpa only [r, scaleEnzyme_cStar] using hq_cond) h1 h2
  have htc_le : r.isMMSolution_mmSol.tCross ≤ r.tUDagger q := hcrit.2.1.trans hcrit.2.2
  have hb := r.isMMSolution_mmSol.epsorderprop_b_of_tCross_le hq0 hq1 htc_le
    (hcrit.1.trans (r.isMMSolution_mmSol.strictAntiOn_s.antitoneOn
      (mem_Ici.mpr r.isMMSolution_mmSol.tCross_pos.le)
      (mem_Ici.mpr (r.tUDagger_pos hq0).le) htc_le))
    hz ht.1 htc
  have hpre : r.epsSSl * (1 / q) * ((r.s0 + r.ks) / (r.s0 + r.km)) = (1 / q) * r.epsOpt := by
    rw [r.epsOpt_def, add_comm r.s0 r.ks, add_comm r.s0 r.km]; ring
  rw [hpre] at hb
  refine ⟨sub_nonneg.mpr ha, hb.trans ?_⟩
  rw [show ((1 + δ) / q) * r.epsOpt = (1 / q) * r.epsOpt * (1 + δ) by ring]
  exact mul_le_mul_of_nonneg_left hexp.le (mul_nonneg (one_div_nonneg.mpr hq0.le) r.epsOpt_pos.le)

/-- Leading-order early-QSSA bound on `[0, t_cross]` with `q → 1⁻` (`Remark~\ref{estimate}`(a)):
for every `δ > 0`, eventually as `e₀ → 0⁺`, any reduced solution `z` from `(0, s₀)` satisfies
`0 ≤ z(t) - s(t)` and `(z(t) - s(t)) / s₀ ≤ (1 + δ) ε_{opt}` on `[0, t_cross]`. -/
theorem eventually_earlyQSS_le_mul_epsOpt (p : Kinetics) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e0 in 𝓝[>] (0 : ℝ), ∀ he0 : 0 < e0,
      let r := p.scaleEnzyme e0 he0
      ∀ z : ℝ → ℝ, r.IsReducedMMSolFrom 0 r.s0 z → ∀ t ∈ Icc 0 r.tCrossVal,
        0 ≤ z t - r.mmSolS t ∧ (z t - r.mmSolS t) / r.s0 ≤ (1 + δ) * r.epsOpt := by
  obtain ⟨q, hq_half, hq1, hq_inv, hq_cond⟩ := select_q_for_uppertime p.cStar (δ / 2) (half_pos hδ)
  have hq0 : 0 < q := by linarith
  have h1q : 1 < (1 + δ) * q := (div_lt_iff₀ hq0).mp (by linarith)
  have hδ1 : 0 < q * (1 + δ) - 1 := by linarith
  filter_upwards [p.eventually_earlyQSS_le_mul_epsOpt_of_q hq_half hq1 hq_cond hδ1]
    with e0 hmain he0
  dsimp only; intro z hz t ht
  have h1 := hmain he0 z hz t ht
  refine ⟨h1.1, h1.2.trans_eq ?_⟩
  field_simp [hq0.ne']; ring

private lemma tendsto_epsL_div_epsDoubleDagger_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦ r.epsL / r.epsDoubleDagger) (𝓝[>] 0) (𝓝 0) := by
  let CL : ℝ := (p.km + p.s0) ^ 2 * (p.ks + p.s0) / p.km ^ 3
  refine tendsto_withEnzyme_comp_epsSSl_nhdsGT
    ((tendsto_const_nhds (x := CL)).div_atTop tendsto_log_one_div_atTop_nhdsGT) fun e0 he0 hlt1 ↦ ?_
  set r := p.scaleEnzyme e0 he0
  have hlog := log_inv_epsSSl_pos (p.scaleEnzyme_epsSSl e0 he0 ▸ hlt1)
  rw [r.epsDoubleDagger_def, r.epsL_eq_epsSSl_mul, scaleEnzyme_km, scaleEnzyme_s0, scaleEnzyme_ks]
  change CL / Real.log (1 / r.epsSSl) =
    r.epsSSl * CL / (r.epsSSl * Real.log (1 / r.epsSSl))
  field_simp [r.epsSSl_pos.ne', hlog.ne']

private lemma tendsto_epsW_div_epsDoubleDagger_nhdsGT (p : Kinetics) :
    Tendsto (p.withEnzymeFn fun r ↦ r.epsW / r.epsDoubleDagger) (𝓝[>] 0) (𝓝 0) := by
  have hlim := p.tendsto_epsW_div_epsSSl_nhdsGT.div_atTop
    (tendsto_log_one_div_atTop_nhdsGT.comp p.tendsto_epsSSl_nhdsGT_zero)
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun e0 (he0 : 0 < e0) ↦ ?_)
  set r := p.scaleEnzyme e0 he0
  simp only [Function.comp_apply, withEnzymeFn_of_pos _ he0]
  rw [← p.scaleEnzyme_epsSSl e0 he0, div_div, ← r.epsDoubleDagger_def]

private lemma tendsto_fullerrcor_log_div_epsDoubleDagger_nhdsGT (p : Kinetics) {q : ℝ}
    (hq : 0 < q) :
    Tendsto (p.withEnzymeFn fun r ↦
      (r.epsSSl * (1 / q) *
        Real.log (1 + (1 / q) * (r.k1 * (r.km + r.s0) ^ 2 / (r.k2 * r.km)) * (1 / r.epsSSl))) /
      r.epsDoubleDagger) (𝓝[>] 0) (𝓝 (1 / q)) := by
  have hlog_num : Tendsto (fun x : ℝ ↦ Real.log (x + p.cStar / q)) (𝓝[>] 0)
      (𝓝 (Real.log (p.cStar / q))) := tendsto_nhdsGT_zero_of_continuousAt ((by fun_prop :
    ContinuousAt (fun x : ℝ ↦ x + p.cStar / q) 0).log (by simp [(div_pos p.cStar_pos hq).ne']))
    (by simp)
  have hlim : Tendsto (fun x : ℝ ↦ (1 / q) * (1 + Real.log (x + p.cStar / q) /
      Real.log (1 / x))) (𝓝[>] 0) (𝓝 (1 / q)) := by
    simpa only [add_zero, mul_one] using (tendsto_const_nhds (x := 1 / q)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (hlog_num.div_atTop tendsto_log_one_div_atTop_nhdsGT))
  refine tendsto_withEnzyme_comp_epsSSl_nhdsGT hlim fun e0 he0 hlt1 ↦ ?_
  set r := p.scaleEnzyme e0 he0
  have hlog := log_inv_epsSSl_pos (p.scaleEnzyme_epsSSl e0 he0 ▸ hlt1)
  rw [r.epsDoubleDagger_def, ← r.cStar_def, scaleEnzyme_cStar,
    show 1 + (1 / q) * p.cStar * (1 / r.epsSSl) = (1 / r.epsSSl) * (r.epsSSl + p.cStar / q) by
      field_simp [r.epsSSl_pos.ne', hq.ne'],
    Real.log_mul (one_div_ne_zero r.epsSSl_pos.ne')
      (by positivity [r.epsSSl_pos, p.cStar_pos, hq])]
  set L := Real.log (1 / r.epsSSl); field_simp [r.epsSSl_pos.ne', hlog.ne', hq.ne']

/-- Fixed-`q` Section 4.3 slow-phase trajectory error asymptotics (`e₀ → 0⁺`): for fixed
`q ∈ [1/2, 1)` satisfying `4 q log(1/q) log(4 C^*) < 1` and `δ > 0`, eventually as `e₀ → 0⁺`,
`t_cross ≤ t_u^\dagger(q)` and every reduced solution `ξ` starting at `ξ(t_u^\dagger(q)) = s₀`
satisfies `|ξ(t) - s(t)| / s₀ ≤ ((1 + δ) / q) {ε^\dagger_L, ε^\dagger_M, ε^\ddagger}`
uniformly for `t ≥ t_u^\dagger(q)`. -/
theorem eventually_slowError_of_q (p : Kinetics) {q δ : ℝ} (hq_half : 1 / 2 ≤ q) (hq1 : q < 1)
    (hq_cond : 4 * q * Real.log (1 / q) * Real.log (4 * p.cStar) < 1) (hδ : 0 < δ) :
    ∀ᶠ e0 in 𝓝[>] (0 : ℝ), ∀ he0 : 0 < e0,
      let r := p.scaleEnzyme e0 he0
      r.tCrossVal ≤ r.tUDagger q ∧
      ∀ xi : ℝ → ℝ, r.IsReducedMMSolFrom (r.tUDagger q) r.s0 xi → ∀ t : ℝ, r.tUDagger q ≤ t →
        |xi t - r.mmSolS t| / r.s0 ≤ ((1 + δ) / q) * r.epsDaggerL ∧
        |xi t - r.mmSolS t| / r.s0 ≤ ((1 + δ) / q) * r.epsDaggerM ∧
        |xi t - r.mmSolS t| / r.s0 ≤ ((1 + δ) / q) * r.epsDoubleDagger := by
  have hq0 : 0 < q := by linarith
  have hlimL : Tendsto (p.withEnzymeFn fun r ↦
      (r.epsSSl * (1 / q) *
        Real.log (1 + (1 / q) * (r.k1 * (r.km + r.s0) ^ 2 / (r.k2 * r.km)) * (1 / r.epsSSl)) +
        r.epsL) / r.epsDoubleDagger) (𝓝[>] 0) (𝓝 (1 / q)) := by
    simpa only [add_zero] using ((p.tendsto_fullerrcor_log_div_epsDoubleDagger_nhdsGT hq0).add
      p.tendsto_epsL_div_epsDoubleDagger_nhdsGT).congr' (eventually_mem_nhdsWithin.mono
        fun e0 (he0 : 0 < e0) ↦ by simp only [withEnzymeFn_of_pos _ he0, add_div])
  have hlimW : Tendsto (p.withEnzymeFn fun r ↦
      (r.epsSSl * (1 / q) *
        Real.log (1 + (1 / q) * (r.k1 * (r.km + r.s0) ^ 2 / (r.k2 * r.km)) * (1 / r.epsSSl)) +
        r.epsW) / r.epsDoubleDagger) (𝓝[>] 0) (𝓝 (1 / q)) := by
    simpa only [add_zero] using ((p.tendsto_fullerrcor_log_div_epsDoubleDagger_nhdsGT hq0).add
      p.tendsto_epsW_div_epsDoubleDagger_nhdsGT).congr' (eventually_mem_nhdsWithin.mono
        fun e0 (he0 : 0 < e0) ↦ by simp only [withEnzymeFn_of_pos _ he0, add_div])
  have hgoal_lt : 1 / q < (1 + δ) / q := div_lt_div_of_pos_right (by linarith) hq0
  filter_upwards [p.tendsto_epsSSl_zero_nhdsGT.eventually (gt_mem_nhds zero_lt_one),
    eventually_epsSSl_uppertime p.tendsto_epsSSl_zero_nhdsGT hq0 hq1,
    hlimL.eventually (gt_mem_nhds hgoal_lt), hlimW.eventually (gt_mem_nhds hgoal_lt)]
    with e0 hlt1 ⟨h1, h2⟩ hbL hbW he0
  dsimp only; set r := p.scaleEnzyme e0 he0
  simp only [withEnzymeFn_of_pos _ he0] at hlt1 h1 h2 hbL hbW
  have hcrit := r.isMMSolution_mmSol.uppertime_criteria hq_half hq1
    (by simpa only [r, scaleEnzyme_cStar] using hq_cond) h1 h2
  refine ⟨r.tCrossVal_def ▸ hcrit.2.1.trans hcrit.2.2, fun xi hxi t ht ↦ ?_⟩
  have hfull := r.isMMSolution_mmSol.fullerrcor hq_half hq1
    (by simpa only [r, scaleEnzyme_cStar] using hq_cond) h1 h2 hxi ht
  have hdd_pos : 0 < r.epsDoubleDagger :=
    r.epsDoubleDagger_def ▸ mul_pos r.epsSSl_pos (log_inv_epsSSl_pos hlt1)
  have hbdL : |xi t - r.mmSolS t| / r.s0 ≤ ((1 + δ) / q) * r.epsDoubleDagger :=
    hfull.1.trans ((div_le_iff₀ hdd_pos).mp hbL.le)
  have hpre_nn : 0 ≤ (1 + δ) / q := by positivity [hδ, hq0]
  exact ⟨hbdL.trans (mul_le_mul_of_nonneg_left r.epsDoubleDagger_lt_epsDaggerL.le hpre_nn),
    (hfull.2.trans ((div_le_iff₀ hdd_pos).mp hbW.le)).trans
      (mul_le_mul_of_nonneg_left r.epsDoubleDagger_lt_epsDaggerM.le hpre_nn), hbdL⟩

/-- Section 4.3 slow-phase trajectory error asymptotics (`e₀ → 0⁺`): for every `δ > 0`, there
exists `q ∈ [1/2, 1)` such that eventually as `e₀ → 0⁺`, `t_cross ≤ t_u^\dagger(q)` and every
reduced solution `ξ` starting at `ξ(t_u^\dagger(q)) = s₀` satisfies
`|ξ(t) - s(t)| / s₀ ≤ (1 + δ) ε^\dagger_L`, `(1 + δ) ε^\dagger_M`, and `(1 + δ) ε^\ddagger`
uniformly for all `t ≥ t_u^\dagger(q)`. -/
theorem eventually_slowError_nhdsGT (p : Kinetics) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q ∈ Ico (1 / 2 : ℝ) 1, ∀ᶠ e0 in 𝓝[>] (0 : ℝ), ∀ he0 : 0 < e0,
      let r := p.scaleEnzyme e0 he0
      r.tCrossVal ≤ r.tUDagger q ∧
      ∀ xi : ℝ → ℝ, r.IsReducedMMSolFrom (r.tUDagger q) r.s0 xi → ∀ t : ℝ, r.tUDagger q ≤ t →
        |xi t - r.mmSolS t| / r.s0 ≤ (1 + δ) * r.epsDaggerL ∧
        |xi t - r.mmSolS t| / r.s0 ≤ (1 + δ) * r.epsDaggerM ∧
        |xi t - r.mmSolS t| / r.s0 ≤ (1 + δ) * r.epsDoubleDagger := by
  obtain ⟨q, hq_half, hq1, hq_inv, hq_cond⟩ := select_q_for_uppertime p.cStar (δ / 2) (half_pos hδ)
  have hq0 : 0 < q := by linarith
  have h1q : 1 < (1 + δ) * q := (div_lt_iff₀ hq0).mp (by linarith)
  have hδ1 : 0 < q * (1 + δ) - 1 := by linarith
  refine ⟨q, ⟨hq_half, hq1⟩, ?_⟩
  filter_upwards [p.eventually_slowError_of_q hq_half hq1 hq_cond hδ1] with e0 hmain he0
  dsimp only
  obtain ⟨htc, herr⟩ := hmain he0
  refine ⟨htc, fun xi hxi t ht ↦ ?_⟩
  obtain ⟨hL, hM, hDD⟩ := herr xi hxi t ht
  have heq : (1 + (q * (1 + δ) - 1)) / q = 1 + δ := by field_simp [hq0.ne']; ring
  rw [heq] at hL hM hDD
  exact ⟨hL, hM, hDD⟩

/-- Section 4.4 global `[0, ∞)` trajectory error asymptotics (`e₀ → 0⁺`): for every `δ > 0`,
eventually as `e₀ → 0⁺`, any reduced solution `z` starting at `z(0) = s₀` satisfies
`|z(t) - s(t)| / s₀ ≤ (1 + δ) ε^\S_L` and `≤ (1 + δ) ε^\S_M` uniformly for all `t ≥ 0`. -/
theorem eventually_earlyQSS_global_nhdsGT (p : Kinetics) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e0 in 𝓝[>] (0 : ℝ), ∀ he0 : 0 < e0,
      let r := p.scaleEnzyme e0 he0
      ∀ z : ℝ → ℝ, r.IsReducedMMSolFrom 0 r.s0 z → ∀ t : ℝ, 0 ≤ t →
        |z t - r.mmSolS t| / r.s0 ≤ (1 + δ) * r.epsSectionL ∧
        |z t - r.mmSolS t| / r.s0 ≤ (1 + δ) * r.epsSectionM := by
  obtain ⟨q, hq_half, hq1, hq_inv, hq_cond⟩ := select_q_for_uppertime p.cStar (δ / 2) (half_pos hδ)
  have hq0 : 0 < q := by linarith
  let bM : ℝ := Real.exp (p.s0 / p.km - 1) * ((p.km + p.s0) / p.km)
  have hbM_pos : 0 < bM := by
    dsimp only [bM]; positivity [Real.exp_pos (p.s0 / p.km - 1), p.km_pos, p.hs0]
  have hinv_exp_raw : Tendsto (fun e0 : ℝ ↦ (1 / q) * p.withEnzymeFn (fun r ↦
      Real.exp ((1 / q) * r.k1 * r.s0 * r.tSSl * r.epsSSl *
        Real.log (1 + (1 / r.epsSSl) * (r.cStar / q)))) e0) (𝓝[>] 0) (𝓝 (1 / q)) := by
    simpa only [mul_one] using
      (tendsto_const_nhds (x := 1 / q)).mul (p.tendsto_earlyQSS_exp_nhdsGT hq0)
  have hinv_exp : Tendsto (p.withEnzymeFn fun r ↦ (1 / q) * Real.exp ((1 / q) * r.k1 * r.s0 *
      r.tSSl * r.epsSSl * Real.log (1 + (1 / r.epsSSl) * (r.cStar / q))))
      (𝓝[>] 0) (𝓝 (1 / q)) :=
    hinv_exp_raw.congr' (eventually_mem_nhdsWithin.mono fun e0 (he0 : 0 < e0) ↦ by
      simp only [withEnzymeFn_of_pos _ he0])
  filter_upwards [eventually_epsSSl_uppertime p.tendsto_epsSSl_zero_nhdsGT hq0 hq1,
    hinv_exp.eventually (gt_mem_nhds (by linarith : 1 / q < 1 + δ)),
    p.tendsto_epsW_div_epsSSl_nhdsGT.eventually
      (gt_mem_nhds (by nlinarith : bM < (1 + δ) * bM))]
    with e0 ⟨h1, h2⟩ hexp hw he0
  dsimp only; intro z hz t ht
  set r := p.scaleEnzyme e0 he0; simp only [withEnzymeFn_of_pos _ he0] at h1 h2 hexp hw
  have hcrit := r.isMMSolution_mmSol.global_earlyQSS_error_criteria hz hq_half hq1
    (by simpa only [r, scaleEnzyme_cStar] using hq_cond) h1 h2 ht
  have hpre : r.epsSSl * (1 / q) * ((r.s0 + r.ks) / (r.s0 + r.km)) = (1 / q) * r.epsOpt := by
    rw [r.epsOpt_def, add_comm r.s0 r.ks, add_comm r.s0 r.km]; ring
  rw [hpre] at hcrit
  have hopt_bd : (1 / q) * r.epsOpt * Real.exp ((1 / q) * r.k1 * r.s0 * r.tSSl * r.epsSSl *
      Real.log (1 + (1 / r.epsSSl) * (r.cStar / q))) ≤ (1 + δ) * r.epsOpt := by
    rw [show (1 / q) * r.epsOpt * Real.exp ((1 / q) * r.k1 * r.s0 * r.tSSl * r.epsSSl *
        Real.log (1 + (1 / r.epsSSl) * (r.cStar / q))) =
        ((1 / q) * Real.exp ((1 / q) * r.k1 * r.s0 * r.tSSl * r.epsSSl *
          Real.log (1 + (1 / r.epsSSl) * (r.cStar / q)))) * r.epsOpt by ring]
    exact mul_le_mul_of_nonneg_right hexp.le r.epsOpt_pos.le
  have hw_bd : r.epsW ≤ (1 + δ) * (r.epsSSl * bM) := by
    have hmul := mul_le_mul_of_nonneg_left hw.le r.epsSSl_pos.le
    rwa [mul_div_cancel₀ _ r.epsSSl_pos.ne', mul_left_comm] at hmul
  have hsecL_eq : (1 + δ) * r.epsOpt + (1 + δ) * r.epsL = (1 + δ) * r.epsSectionL := by
    rw [r.epsSectionL_eq]; ring
  have hsecM_eq : (1 + δ) * r.epsOpt + (1 + δ) * (r.epsSSl * bM) = (1 + δ) * r.epsSectionM := by
    rw [r.epsSectionM_def, r.epsOpt_def]
    simp only [r, bM, scaleEnzyme_ks, scaleEnzyme_s0, scaleEnzyme_km]
    ring
  have hL_le : r.epsL ≤ (1 + δ) * r.epsL := by nlinarith [r.epsL_pos]
  exact ⟨by linarith [hcrit.1, hopt_bd, hL_le, hsecL_eq],
    by linarith [hcrit.2, hopt_bd, hw_bd, hsecM_eq]⟩

end Applications

end Kinetics

end Papers.arxiv_2305_12602
