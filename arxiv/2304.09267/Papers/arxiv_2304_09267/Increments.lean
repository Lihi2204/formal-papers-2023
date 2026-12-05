/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders, existence of
   almost linear increments of the Hardy-Littlewood integral and new types of multiplicative
   laws", arXiv:2304.09267, https://arxiv.org/abs/2304.09267. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.CriticalLineMoments.Defs
public import PaperLib.NumberTheory.CriticalLineMoments.JacobsLadder
public import PaperLib.NumberTheory.CriticalLineMoments.Moments
public import PaperLib.NumberTheory.CriticalLineMoments.ReverseIteration

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.NumberTheory.CriticalLineMoments.Balasubramanian
import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums

/-!
# Almost Linear Increments of the Hardy–Littlewood Integral via Jacob's Ladders

This module formalizes Sections 1.1, 2, 3, 4, and 7.1–7.4 of Jan Moser's paper
*"Jacob's ladders, existence of almost linear increments of the Hardy-Littlewood integral and
new types of multiplicative laws"* (`arXiv:2304.09267`). All general and Ingham ($a = 1/2$) results
use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via the unconditional
theorems in `PaperLib.NumberTheory.CriticalLineMoments.Moments`
(`RiemannZeta.hardyLittlewood_ingham_secondMoment` and
`RiemannZeta.kober_atkinson_laplaceSecondMoment`), together with the allowlisted megatheorem
`RiemannZeta.riemannZeta_balasubramanian_secondMoment`
(`PaperLib.NumberTheory.CriticalLineMoments.Balasubramanian`) for the $a = 1/3$
Balasubramanian specializations (`(2.4)`, `(2.7)`, `(3.6)`, `(4.2)`, and the corresponding
specializations of Corollaries 1, 3, and 4).

## Main declarations

- `Papers.«arxiv-2304.09267».hardyLittlewood_asymptotic_2_1`: Hardy–Littlewood's 1918 second-moment
  asymptotic $\int_0^T \lvert \zeta(1/2 + it) \rvert^2\,dt \sim T \log T$ (eq. `(2.1)`).
- `Papers.«arxiv-2304.09267».hliRemainder`,
  `Papers.«arxiv-2304.09267».hliRemainder_isBigO_littlewood`,
  `Papers.«arxiv-2304.09267».not_printed_eq_2_2`,
  `Papers.«arxiv-2304.09267».not_printed_eq_2_2_eighth`,
  `Papers.«arxiv-2304.09267».ingham_asymptotic_2_3`,
  `Papers.«arxiv-2304.09267».hliRemainder_isBigO_ingham`,
  `Papers.«arxiv-2304.09267».hliRemainder_isBigO_balasubramanian`: the remainder term $R(T)$ in the
  Hardy–Littlewood–Ingham second-moment formula (eq. `(2.5)`), the repaired Littlewood bound
  ($a = 3/4$, with $+2\gamma T$ restored) and refutation of literal printed eq. `(2.2)`, and the
  Ingham ($a = 1/2$, eq. `(2.3)`) and Balasubramanian ($a = 1/3$) bounds (eqs. `(2.2)`–`(2.4)` and
  Remark 9 eq. `(2.7)`).
- `Papers.«arxiv-2304.09267».complementaryEulerConst`: the complementary Euler constant
  $\bar{c} = 1 - \gamma$ (eq. `(4.6)`).
- `Papers.«arxiv-2304.09267».jacobsLadderIncrement`: the Hardy–Littlewood integral increment
  $\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt$
  (eqs. `(1.3)`–`(1.4)`).
- `Papers.«arxiv-2304.09267».formula_2`,
  `Papers.«arxiv-2304.09267».formula_3_eq_7_2`,
  `Papers.«arxiv-2304.09267».jacobsLadder_add_primeCounting_isEquivalent`:
  Formula 2 (eq. `(7.1)`), Formula 3 (eq. `(7.2)` and Remark 21 eq. `(7.4)`), and the
  complementary prime-counting asymptotic
  $\varphi_1(T) + (1 - \gamma)\pi(\lfloor T \rfloor) \sim T$ (Formula 3 eq. `(7.3)`).
- `Papers.«arxiv-2304.09267».theorem_1`, `Papers.«arxiv-2304.09267».theorem_1_of_mem_Icc`,
  `Papers.«arxiv-2304.09267».theorem_1_ingham`,
  `Papers.«arxiv-2304.09267».theorem_1_balasubramanian`:
  existence of almost linear increments (Theorem 1 eq. `(3.4)`, Remark 9 eq. `(2.7)`, and Remark 12
  eq. `(3.6)`).
- `Papers.«arxiv-2304.09267».corollary_1`, `Papers.«arxiv-2304.09267».corollary_1_ingham`,
  `Papers.«arxiv-2304.09267».corollary_1_balasubramanian`,
  `Papers.«arxiv-2304.09267».corollary_2_tendsto`, `Papers.«arxiv-2304.09267».corollary_2`,
  `Papers.«arxiv-2304.09267».remark_1`,
  `Papers.«arxiv-2304.09267».corollary_3`, `Papers.«arxiv-2304.09267».corollary_3_ingham`,
  `Papers.«arxiv-2304.09267».corollary_3_balasubramanian`,
  `Papers.«arxiv-2304.09267».rpow_add_lt_rpow_third_add`,
  `Papers.«arxiv-2304.09267».corollary_4`, `Papers.«arxiv-2304.09267».corollary_4_ingham`,
  `Papers.«arxiv-2304.09267».corollary_4_balasubramanian`,
  `Papers.«arxiv-2304.09267».remark_11_expanding_points`:
  Remark 1 (eqs. `(1.5)`–`(1.6)`), Remark 11, and Corollaries 1–4 (eqs. `(4.1)`–`(4.11)`).
- `Papers.«arxiv-2304.09267».not_printed_eq_7_6`,
  `Papers.«arxiv-2304.09267».zetaMeanSq_jacobsLadderRevIter_eq`:
  refutation of the sign discrepancy in eq. `(7.6)` and proof of the corrected identity.

## Source correspondence

- `main.tex` (`arXiv:2304.09267`, Sections 1.1, 2, 3, 4, 7.1–7.4).

## Printed-Formula Notes

- In `main.tex:372-375` (`arXiv:2304.09267v1`), eq. `(2.2)` prints
  $T \ln T - (1 + \ln 2\pi) T + \mathcal{O}(T^{3/4 + \delta})$ for $0 < \delta$ sufficiently small,
  omitting the $+2cT$ term (while Remark 7 at `main.tex:382-384` also writes `-2cT` when referring
  to the missing term). See `Papers.«arxiv-2304.09267».not_printed_eq_2_2`,
  `Papers.«arxiv-2304.09267».not_printed_eq_2_2_eighth`, and the repaired bound
  `Papers.«arxiv-2304.09267».hliRemainder_isBigO_littlewood`.
- In `main.tex:828-830` (`arXiv:2304.09267v1`), eq. `(7.6)`
  prints `-(c - \ln 2\pi)\overset{r-1}{T}` in place of `+(c - \ln 2\pi)\overset{r-1}{T}` from
  `(7.1)` (while eq. `(3.4)` itself is unaffected). See
  `Papers.«arxiv-2304.09267».not_printed_eq_7_6` and
  `Papers.«arxiv-2304.09267».zetaMeanSq_jacobsLadderRevIter_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2304_09267

open Asymptotics Complex Filter MeasureTheory Real Set Topology
open RiemannZeta

/-! ### 1. Core Definitions and Basic Properties -/

/-- The error term $R(T)$ in the Hardy–Littlewood–Ingham formula (eq. `(2.5)`):
$R(T) = \int_0^T \lvert \zeta(1/2 + it) \rvert^2\,dt - (T \log T - (1 + \log(2\pi) - 2\gamma) T)$.
-/
noncomputable def hliRemainder (T : ℝ) : ℝ :=
  zetaMeanSq T - hardyLittlewoodMain T

/-- Definitional expansion of `hliRemainder`. -/
theorem hliRemainder_def (T : ℝ) :
    hliRemainder T = zetaMeanSq T - hardyLittlewoodMain T :=
  rfl

/-- Exact Hardy–Littlewood–Ingham decomposition (eq. `(2.5)`):
$\int_0^T \lvert \zeta(1/2 + it) \rvert^2\,dt =
T \log T - (1 + \log(2\pi) - 2\gamma) T + R(T)$. -/
theorem zetaMeanSq_eq_hardyLittlewoodMain_add_hliRemainder (T : ℝ) :
    zetaMeanSq T =
      T * Real.log T - (1 + Real.log (2 * Real.pi) - 2 * Real.eulerMascheroniConstant) * T +
        hliRemainder T := by
  rw [hliRemainder_def, hardyLittlewoodMain_def]
  ring

/-- Hardy–Littlewood's 1918 second-moment asymptotic (`main.tex:370`,
eq. `(2.1)`): $\int_0^T \lvert \zeta(1/2 + it) \rvert^2\,dt \sim T \log T$ as $T \to \infty$. -/
theorem hardyLittlewood_asymptotic_2_1 :
    zetaMeanSq ~[atTop] fun T : ℝ ↦ T * Real.log T :=
  zetaMeanSq_isEquivalent

/-- Ingham's 1926 second-moment asymptotic (`main.tex:377-379`,
eq. `(2.3)`): $\int_0^T \lvert \zeta(1/2 + it) \rvert^2\,dt =
T \ln T - (1 + \ln(2\pi) - 2\gamma) T + O(T^{1/2} \ln T)$. -/
theorem ingham_asymptotic_2_3 :
    hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T :=
  hardyLittlewood_ingham_secondMoment

/-- Ingham's remainder bound $R(T) = O(T^{1/2 + \delta})$ for every $\delta > 0$. -/
theorem hliRemainder_isBigO_ingham {δ : ℝ} (hδ : 0 < δ) :
    hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 + δ : ℝ) := by
  have h_log : (fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 + δ : ℝ) := by
    have hlo := (isLittleO_log_rpow_atTop hδ).isBigO
    have hm := (isBigO_refl (fun T : ℝ ↦ T ^ (1 / 2 : ℝ)) atTop).mul hlo
    refine hm.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (Real.rpow_add hT (1 / 2) δ).symm
  exact ingham_asymptotic_2_3.trans h_log

/-- Repaired Littlewood remainder bound $R(T) = O(T^{3/4 + \delta})$ for every $\delta > 0$
with the $+2\gamma T$ term restored (`main.tex:374`, eq. `(2.2)`).
The literal printed eq. `(2.2)` omitting $+2\gamma T$ is refuted in `not_printed_eq_2_2` and
`not_printed_eq_2_2_eighth`. -/
theorem hliRemainder_isBigO_littlewood {δ : ℝ} (hδ : 0 < δ) :
    hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (3 / 4 + δ : ℝ) := by
  have hcomp :
      (fun T : ℝ ↦ T ^ (1 / 2 + δ : ℝ)) =O[atTop] fun T : ℝ ↦ T ^ (3 / 4 + δ : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT0 : 0 ≤ T := zero_le_one.trans hT
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hT0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hT0 _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  exact (hliRemainder_isBigO_ingham hδ).trans hcomp

/-- Counterexample refuting literal printed eq. `(2.2)`
(`main.tex:372-375`, `arXiv:2304.09267v1`), which omits the
$+2cT$ term and writes $\int_0^T \lvert \zeta(1/2 + it) \rvert^2\,dt =
T\ln T - (1 + \ln 2\pi) T + \mathcal{O}(T^{3/4 + \delta})$ (as noted in Remark 7 at
`main.tex:382-384`). By Ingham's second-moment bound (`hliRemainder_isBigO_ingham`), the
difference from $2\gamma T$ is $O(T^{5/8})$, so since $2\gamma > 0$ and $3/4 + \delta < 1$,
the printed remainder cannot be $O(T^{3/4 + \delta})$ for any $\delta < 1/4$. -/
theorem not_printed_eq_2_2 {δ : ℝ} (hδ : δ < 1 / 4) :
    ¬ ((fun T : ℝ ↦
        zetaMeanSq T - (T * Real.log T - (1 + Real.log (2 * Real.pi)) * T)) =O[atTop]
      fun T : ℝ ↦ T ^ (3 / 4 + δ : ℝ)) := by
  intro hBad
  have hIngham := hliRemainder_isBigO_ingham (by norm_num : (0 : ℝ) < 1 / 8)
  have h58 : (fun T : ℝ ↦ T ^ (1 / 2 + (1 / 8 : ℝ))) =o[atTop] fun T : ℝ ↦ T := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT hT0
      exact absurd hT0 hT.ne'
    · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [show -(3 / 8 : ℝ) = (1 / 2 + 1 / 8 : ℝ) - 1 by norm_num, Real.rpow_sub hT, Real.rpow_one]
  have hBad_lo : (fun T : ℝ ↦ T ^ (3 / 4 + δ : ℝ)) =o[atTop] fun T : ℝ ↦ T := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT hT0
      exact absurd hT0 hT.ne'
    · refine (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - (3 / 4 + δ) by linarith)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [show -(1 - (3 / 4 + δ)) = (3 / 4 + δ) - 1 by ring, Real.rpow_sub hT, Real.rpow_one]
  have hR_lo : hliRemainder =o[atTop] fun T : ℝ ↦ T := hIngham.trans_isLittleO h58
  have hB_lo : (fun T : ℝ ↦
      zetaMeanSq T - (T * Real.log T - (1 + Real.log (2 * Real.pi)) * T)) =o[atTop]
      fun T : ℝ ↦ T := hBad.trans_isLittleO hBad_lo
  have hlin : (fun T : ℝ ↦ (2 * Real.eulerMascheroniConstant) * T) =o[atTop]
      fun T : ℝ ↦ T := by
    refine (hB_lo.sub hR_lo).congr_left fun T ↦ ?_
    rw [hliRemainder_def, hardyLittlewoodMain_def]
    ring
  have hγ_pos : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  obtain ⟨T, hT_bd, hT_pos⟩ :=
    ((hlin.bound hγ_pos).and (eventually_gt_atTop (0 : ℝ))).exists
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hT_pos.le),
    Real.norm_of_nonneg hT_pos.le] at hT_bd
  nlinarith

/-- Concrete witness refuting literal printed eq. `(2.2)` at $\delta = 1/8$
($0 < 1/8$, matching "$0 < \delta$ being sufficiently small"). -/
theorem not_printed_eq_2_2_eighth :
    ¬ ((fun T : ℝ ↦
        zetaMeanSq T - (T * Real.log T - (1 + Real.log (2 * Real.pi)) * T)) =O[atTop]
      fun T : ℝ ↦ T ^ (3 / 4 + (1 / 8 : ℝ))) :=
  not_printed_eq_2_2 (by norm_num)

/-- Balasubramanian's remainder bound $R(T) = O(T^{1/3 + \delta})$ for every $\delta > 0$
(`arXiv:2304.09267`, Remark 8 eq. `(2.4)` and Remark 9 eq. `(2.7)`). -/
theorem hliRemainder_isBigO_balasubramanian {δ : ℝ} (hδ : 0 < δ) :
    hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (1 / 3 + δ : ℝ) :=
  riemannZeta_balasubramanian_secondMoment hδ

/-- The complementary Euler constant $\bar{c} = 1 - \gamma$ (eq. `(4.6)`). -/
noncomputable def complementaryEulerConst : ℝ :=
  1 - Real.eulerMascheroniConstant

/-- Definitional expansion of `complementaryEulerConst`. -/
theorem complementaryEulerConst_def :
    complementaryEulerConst = 1 - Real.eulerMascheroniConstant :=
  rfl

/-- Strict positivity of the complementary Euler constant $1 - \gamma > 0$. -/
theorem complementaryEulerConst_pos : 0 < complementaryEulerConst := by
  rw [complementaryEulerConst_def]
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]

/-- Non-vanishing of the complementary Euler constant $1 - \gamma \ne 0$. -/
theorem complementaryEulerConst_ne_zero : complementaryEulerConst ≠ 0 :=
  complementaryEulerConst_pos.ne'

/-- Recovery identity $1 - \bar{c} = \gamma$. -/
@[simp]
theorem one_sub_complementaryEulerConst :
    1 - complementaryEulerConst = Real.eulerMascheroniConstant := by
  rw [complementaryEulerConst_def]
  ring

/-- The $r$-th reverse-iterated Hardy–Littlewood integral increment (eqs. `(1.3)`–`(1.4)`):
$\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt$. -/
noncomputable def jacobsLadderIncrement (μ : ℝ → ℝ) (r : ℕ) (T : ℝ) : ℝ :=
  ∫ t in (jacobsLadderRevIter μ (r - 1) T)..(jacobsLadderRevIter μ r T),
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2

/-- Definitional expansion of `jacobsLadderIncrement`. -/
theorem jacobsLadderIncrement_def (μ : ℝ → ℝ) (r : ℕ) (T : ℝ) :
    jacobsLadderIncrement μ r T =
      ∫ t in (jacobsLadderRevIter μ (r - 1) T)..(jacobsLadderRevIter μ r T),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 :=
  rfl

/-- First increment $\int_T^{\overset{1}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt$. -/
theorem jacobsLadderIncrement_one (μ : ℝ → ℝ) (T : ℝ) :
    jacobsLadderIncrement μ 1 T =
      ∫ t in T..(jacobsLadderRevStep μ T),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  simp [jacobsLadderIncrement_def]

/-- Successor form of `jacobsLadderIncrement` avoiding truncated subtraction. -/
theorem jacobsLadderIncrement_succ (μ : ℝ → ℝ) (r : ℕ) (T : ℝ) :
    jacobsLadderIncrement μ (r + 1) T =
      ∫ t in (jacobsLadderRevIter μ r T)..(jacobsLadderRevIter μ (r + 1) T),
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  simp [jacobsLadderIncrement_def]

private lemma continuous_norm_zeta_sq :
    Continuous fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  have hc : Continuous fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
  exact hc.norm.pow 2

/-- Increment identity as a difference of Hardy–Littlewood integrals (eq. `(1.4)`):
$\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt =
J(\overset{r}{T}) - J(\overset{r-1}{T})$. -/
theorem jacobsLadderIncrement_eq_sub_zetaMeanSq (μ : ℝ → ℝ) (r : ℕ) (T : ℝ) :
    jacobsLadderIncrement μ r T =
      zetaMeanSq (jacobsLadderRevIter μ r T) - zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) := by
  rw [jacobsLadderIncrement_def, zetaMeanSq_def, zetaMeanSq_def]
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
      volume 0 (jacobsLadderRevIter μ (r - 1) T) :=
    continuous_norm_zeta_sq.intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
      volume (jacobsLadderRevIter μ (r - 1) T) (jacobsLadderRevIter μ r T) :=
    continuous_norm_zeta_sq.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  ring

/-! ### 2. Properties of Reverse Iterations and HLI Substitutions (eqs. `(1.2)`, `(3.1)`–`(3.3)`) -/

/-- Strict ordering and forward-inverse property of reverse iterations (eqs. `(1.2)`, `(3.2)`,
and `(3.3)`): for fixed $k \ge 1$ and sufficiently large $T$,
$T < \overset{1}{T}(T) < \dots < \overset{k}{T}(T)$ and $\varphi_1(\overset{r}{T}(T)) =
\overset{r-1}{T}(T)$ for all $1 \le r \le k$. -/
theorem jacobsLadderRevIter_strictChain {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      (∀ r : ℕ, 1 ≤ r → r ≤ k →
        jacobsLadder μ (jacobsLadderRevIter μ r T) = jacobsLadderRevIter μ (r - 1) T ∧
          jacobsLadderRevIter μ (r - 1) T < jacobsLadderRevIter μ r T) ∧
      (∀ r s : ℕ, r ≤ k → s ≤ k → r < s →
        jacobsLadderRevIter μ r T < jacobsLadderRevIter μ s T) := by
  filter_upwards [eventually_jacobsLadderRevIter_spec hμ k] with T ⟨_, hstep, _⟩
  refine ⟨?_, ?_⟩
  · intro r hr1 hrk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr1).symm⟩
    simpa using hstep m (Nat.lt_of_succ_le hrk)
  · intro r s hr hs hrs
    have hinc : ∀ m : ℕ, r < m → m ≤ k →
        jacobsLadderRevIter μ r T < jacobsLadderRevIter μ m T := by
      intro m hrm hmk
      induction m with
      | zero => omega
      | succ m ih =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hrm with hlt | rfl
          · exact (ih hlt (Nat.le_of_succ_le hmk)).trans (hstep m hmk).2
          · exact (hstep r hmk).2
    exact hinc s hrs hs

/-- Prime-counting and logarithmic asymptotics at the $r$-th reverse iterate (eq. `(3.3)`):
$\overset{r}{T} \sim T$,
$\pi(\lfloor \overset{r}{T} \rfloor) \sim \overset{r}{T} / \log \overset{r}{T}$,
and $\overset{r}{T} - \overset{r-1}{T} \sim (1 - \gamma) \pi(\lfloor \overset{r}{T} \rfloor)$
for every $r \ge 1$. -/
theorem jacobsLadderRevIter_gap_isEquivalent_primeCounting_at {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) (r : ℕ) (hr : 1 ≤ r) :
    jacobsLadderRevIter μ r ~[atTop] id ∧
      (fun T : ℝ ↦ (Nat.primeCounting ⌊jacobsLadderRevIter μ r T⌋₊ : ℝ)) ~[atTop]
        (fun T : ℝ ↦ jacobsLadderRevIter μ r T / Real.log (jacobsLadderRevIter μ r T)) ∧
      (fun T : ℝ ↦ jacobsLadderRevIter μ r T - jacobsLadderRevIter μ (r - 1) T) ~[atTop]
        fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) *
          (Nat.primeCounting ⌊jacobsLadderRevIter μ r T⌋₊ : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  simp only [Nat.add_sub_cancel]
  have htend_r : Tendsto (jacobsLadderRevIter μ (m + 1)) atTop atTop :=
    tendsto_jacobsLadderRevIter_atTop hμ (m + 1)
  have hpi_r : (fun T : ℝ ↦ (Nat.primeCounting ⌊jacobsLadderRevIter μ (m + 1) T⌋₊ : ℝ)) ~[atTop]
      fun T : ℝ ↦ jacobsLadderRevIter μ (m + 1) T / Real.log (jacobsLadderRevIter μ (m + 1) T) :=
    ArithmeticFunction.primeCounting_floor_isEquivalent_div_log.comp_tendsto htend_r
  have hgap_T := jacobsLadderRevIter_succ_sub_isEquivalent_primeCounting hμ m
  have hpi_T : (fun T : ℝ ↦ (Nat.primeCounting ⌊T⌋₊ : ℝ)) ~[atTop]
      fun T : ℝ ↦ (Nat.primeCounting ⌊jacobsLadderRevIter μ (m + 1) T⌋₊ : ℝ) := by
    have h1 := ArithmeticFunction.primeCounting_floor_isEquivalent_div_log
    have h2 : (fun T : ℝ ↦ T / Real.log T) ~[atTop]
        fun T : ℝ ↦
          jacobsLadderRevIter μ (m + 1) T / Real.log (jacobsLadderRevIter μ (m + 1) T) := by
      have hlog_eq :
          (fun T : ℝ ↦ Real.log (jacobsLadderRevIter μ (m + 1) T)) ~[atTop] Real.log := by
        rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
        intro ε hε
        have hbd := (jacobsLadderRevIter_isEquivalent_id hμ (m + 1)).isLittleO.bound
          (by norm_num : (0 : ℝ) < 1 / 2)
        filter_upwards [hbd, Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2 / ε),
          eventually_ge_atTop (2 : ℝ)] with T hT hlogT hT2
        have hT0 : 0 < T := by linarith
        rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hT0.le] at hT
        dsimp only [Pi.sub_apply, id_eq] at hT
        have hv_lo : (1 / 2 : ℝ) * T ≤ jacobsLadderRevIter μ (m + 1) T := by
          linarith [(abs_le.mp hT).1]
        have hv_hi : jacobsLadderRevIter μ (m + 1) T ≤ (3 / 2 : ℝ) * T := by
          linarith [(abs_le.mp hT).2]
        have hv0 : 0 < jacobsLadderRevIter μ (m + 1) T := by linarith
        have h1_l : Real.log T - Real.log 2 ≤ Real.log (jacobsLadderRevIter μ (m + 1) T) := by
          have h := Real.log_le_log (by positivity) hv_lo
          rw [Real.log_mul (by norm_num) hT0.ne', one_div, Real.log_inv] at h
          linarith
        have h2_l : Real.log (jacobsLadderRevIter μ (m + 1) T) ≤ Real.log T + Real.log 2 := by
          have h := Real.log_le_log hv0 (by linarith : jacobsLadderRevIter μ (m + 1) T ≤ 2 * T)
          rw [Real.log_mul (by norm_num) hT0.ne'] at h
          linarith
        have hlog0 : 0 < Real.log T := Real.log_pos (by linarith)
        rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog0.le]
        dsimp only [Pi.sub_apply]
        rw [abs_le]
        have hlog2 : Real.log 2 ≤ ε * Real.log T := by
          have := mul_le_mul_of_nonneg_left hlogT hε.le
          have hne : ε ≠ 0 := hε.ne'
          field_simp [hne] at this
          exact this
        constructor <;> linarith
      exact (jacobsLadderRevIter_isEquivalent_id hμ (m + 1)).symm.div hlog_eq.symm
    exact (h1.trans h2).trans hpi_r.symm
  have hconst : (fun _ : ℝ ↦ 1 - Real.eulerMascheroniConstant) ~[atTop]
      fun _ : ℝ ↦ 1 - Real.eulerMascheroniConstant := IsEquivalent.refl
  exact ⟨jacobsLadderRevIter_isEquivalent_id hμ (m + 1), hpi_r, hgap_T.trans (hconst.mul hpi_T)⟩

/-- **Formula 2** (`arXiv:2304.09267v1`, eq. `(7.1)`,
`main.tex:770-779`):
$\int_0^T \lvert \zeta(1/2 + it) \rvert^2\,dt = \varphi_1(T)\log\varphi_1(T) +
(\gamma - \log(2\pi))\varphi_1(T) + c_0 + O(\log T / T)$ as $T \to \infty$. -/
theorem formula_2 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦
      zetaMeanSq T -
        (jacobsLadder μ T * Real.log (jacobsLadder μ T) +
          (Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) * jacobsLadder μ T +
          koberAtkinsonConst)) =O[atTop]
      fun T : ℝ ↦ Real.log T / T := by
  simpa only [atkinsonMain_def] using zetaMeanSq_sub_atkinsonMain_jacobsLadder_isBigO hμ

/-- **Formula 3** and **Remark 21** (`arXiv:2304.09267v1`, eqs. `(7.2)` and `(7.4)`,
`main.tex:785-800`):
$T - \varphi_1(T) \sim (1 - \gamma)\pi(\lfloor T \rfloor)$ and
$\pi(\lfloor T \rfloor) \sim T / \log T$ as $T \to \infty$. -/
theorem formula_3_eq_7_2 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) :
    ((fun T : ℝ ↦ T - jacobsLadder μ T) ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ)) ∧
    ((fun T : ℝ ↦ (Nat.primeCounting ⌊T⌋₊ : ℝ)) ~[atTop] fun T : ℝ ↦ T / Real.log T) :=
  ⟨id_sub_jacobsLadder_isEquivalent_primeCounting hμ,
    ArithmeticFunction.primeCounting_floor_isEquivalent_div_log⟩

/-- Complementary prime-counting asymptotic for the Jacob's ladder (`arXiv:2304.09267`,
Formula 3 eq. `(7.3)`):
$\varphi_1(T) + (1 - \gamma) \pi(\lfloor T \rfloor) \sim T$ as $T \to \infty$. -/
theorem jacobsLadder_add_primeCounting_isEquivalent {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) :
    (fun T : ℝ ↦
      jacobsLadder μ T +
        (1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ)) ~[atTop] id := by
  have h1 := id_sub_jacobsLadder_isEquivalent_primeCounting hμ
  have hsub_O : (fun T : ℝ ↦ T - jacobsLadder μ T) =O[atTop] id :=
    (isBigO_refl id atTop).sub (jacobsLadder_isEquivalent_id hμ).isBigO
  have hg_O : (fun T : ℝ ↦
      (1 - Real.eulerMascheroniConstant) * (Nat.primeCounting ⌊T⌋₊ : ℝ)) =O[atTop] id :=
    h1.symm.isBigO.trans hsub_O
  refine (h1.isLittleO.neg_left.trans_isBigO hg_O).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with T
  dsimp only [Pi.neg_apply, Pi.sub_apply, id_eq]
  ring

/-- Substitution $T \to \overset{r-1}{T}$ into the Hardy–Littlewood–Ingham formula (eq. `(7.5)`):
for any exponent $a \ge 0$ satisfying $R(T) = O(T^{a + \delta})$ for all $\delta > 0$,
$\int_0^{\overset{r-1}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt -
(\overset{r-1}{T} \log \overset{r-1}{T} - (1 + \log(2\pi) - 2\gamma)\overset{r-1}{T}) =
O(T^{a + \delta})$. -/
theorem zetaMeanSq_jacobsLadderRevIter_pred {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ (r - 1) T) -
        (jacobsLadderRevIter μ (r - 1) T * Real.log (jacobsLadderRevIter μ (r - 1) T) -
          (1 + Real.log (2 * Real.pi) - 2 * Real.eulerMascheroniConstant) *
            jacobsLadderRevIter μ (r - 1) T)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) := by
  let u : ℝ → ℝ := fun T ↦ jacobsLadderRevIter μ (r - 1) T
  have hcomp := (ha δ hδ).comp_tendsto (tendsto_jacobsLadderRevIter_atTop hμ (r - 1))
  have h_pow : (fun T : ℝ ↦ (u T) ^ (a + δ)) =O[atTop] fun T : ℝ ↦ T ^ (a + δ) := by
    have hbd := (jacobsLadderRevIter_isEquivalent_id hμ (r - 1)).isLittleO.bound one_pos
    rw [Asymptotics.isBigO_iff]
    refine ⟨(2 : ℝ) ^ (a + δ), ?_⟩
    filter_upwards [hbd, eventually_ge_atTop (0 : ℝ)] with T hT hT0
    rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hT0] at hT
    dsimp only [Pi.sub_apply, id_eq] at hT
    have hu_nn : 0 ≤ u T := by dsimp only [u]; linarith [(abs_le.mp hT).1]
    have hu_le : u T ≤ 2 * T := by dsimp only [u]; linarith [(abs_le.mp hT).2]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hu_nn _),
      Real.norm_of_nonneg (Real.rpow_nonneg hT0 _)]
    calc
      (u T) ^ (a + δ) ≤ (2 * T) ^ (a + δ) :=
          Real.rpow_le_rpow hu_nn hu_le (by linarith)
      _ = (2 : ℝ) ^ (a + δ) * T ^ (a + δ) :=
          Real.mul_rpow (by norm_num) hT0
  refine (hcomp.trans h_pow).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with T
  dsimp only [Function.comp_apply, u]
  rw [hliRemainder_def, hardyLittlewoodMain_def]
  ring

/-- Corrected substitution $T \to \overset{r}{T}$ into Formula 2 (`(7.1)`) using
$\varphi_1(\overset{r}{T}) = \overset{r-1}{T}$ (repaired eq. `(7.6)` with
`+(\gamma - \log(2\pi))\overset{r-1}{T}`):
$\int_0^{\overset{r}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt -
(\overset{r-1}{T} \log \overset{r-1}{T} + (\gamma - \log(2\pi))\overset{r-1}{T} + c_0) =
O(\log T / T)$ for every $1 \le r \le k$. -/
theorem zetaMeanSq_jacobsLadderRevIter_eq {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    (fun T : ℝ ↦
      zetaMeanSq (jacobsLadderRevIter μ r T) -
        (jacobsLadderRevIter μ (r - 1) T * Real.log (jacobsLadderRevIter μ (r - 1) T) +
          (Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) *
            jacobsLadderRevIter μ (r - 1) T +
          koberAtkinsonConst)) =O[atTop]
      fun T : ℝ ↦ Real.log T / T := by
  let v : ℝ → ℝ := fun T ↦ jacobsLadderRevIter μ r T
  let u : ℝ → ℝ := fun T ↦ jacobsLadderRevIter μ (r - 1) T
  have hcomp := (zetaMeanSq_sub_atkinsonMain_jacobsLadder_isBigO hμ).comp_tendsto
    (tendsto_jacobsLadderRevIter_atTop hμ r)
  have h_scale : (fun T : ℝ ↦ Real.log (v T) / v T) =O[atTop] fun T : ℝ ↦ Real.log T / T := by
    have hbd := (jacobsLadderRevIter_isEquivalent_id hμ r).isLittleO.bound
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Asymptotics.isBigO_iff]
    refine ⟨4, ?_⟩
    filter_upwards [hbd, eventually_ge_atTop (Real.exp 2)] with T hT hTexp
    have hT3 : (3 : ℝ) ≤ T :=
      (by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2).trans hTexp
    have hT0 : 0 < T := by linarith
    rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hT0.le] at hT
    dsimp only [Pi.sub_apply, id_eq] at hT
    have hv_lo : (1 / 2 : ℝ) * T ≤ v T := by dsimp only [v]; linarith [(abs_le.mp hT).1]
    have hv_hi : v T ≤ (3 / 2 : ℝ) * T := by dsimp only [v]; linarith [(abs_le.mp hT).2]
    have hv1 : 1 ≤ v T := by linarith
    have hv0 : 0 < v T := by linarith
    have hlog_T1 : 1 ≤ Real.log T := by
      have hle : Real.exp 1 ≤ T := (Real.exp_le_exp.mpr (by norm_num)).trans hTexp
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hle
    have hlog_T0 : 0 < Real.log T := by linarith
    have hlog_v_nn : 0 ≤ Real.log (v T) := Real.log_nonneg hv1
    have hlog_v_le : Real.log (v T) ≤ 2 * Real.log T := by
      have h1 : Real.log (v T) ≤ Real.log (2 * T) := Real.log_le_log hv0 (by linarith)
      have h2 : Real.log (2 * T) = Real.log 2 + Real.log T := Real.log_mul (by norm_num) hT0.ne'
      have h3 : Real.log 2 ≤ Real.log T := by
        have h := Real.log_le_sub_one_of_pos two_pos
        linarith
      linarith
    rw [Real.norm_of_nonneg (div_nonneg hlog_v_nn hv0.le),
      Real.norm_of_nonneg (div_nonneg hlog_T0.le hT0.le)]
    calc
      Real.log (v T) / v T
          ≤ (2 * Real.log T) / ((1 / 2 : ℝ) * T) :=
            div_le_div₀ (by positivity) hlog_v_le (by positivity) hv_lo
      _ = 4 * (Real.log T / T) := by ring
  refine (hcomp.trans h_scale).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [jacobsLadderRevIter_strictChain hμ k] with T ⟨hchain, _⟩
  have hφ : jacobsLadder μ (v T) = u T := (hchain r hr1 hrk).1
  dsimp only [Function.comp_apply, v, u]
  rw [hφ, atkinsonMain_def]

/-- Counterexample refuting the printed sign `-(c - \log(2\pi))\overset{r-1}{T}` in eq. `(7.6)`
(`main.tex:829, arXiv:2304.09267v1`): for any admissible
cutoff `μ` and any `r ≥ 1`, the printed formula with `-(c - \log(2\pi))` differs from
$\int_0^{\overset{r}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt$ by
$2(\gamma - \log(2\pi))\overset{r-1}{T} + O(\log T / T)$ and hence cannot have remainder
$O(\log T / T)$. -/
theorem not_printed_eq_7_6 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {r : ℕ} (hr : 1 ≤ r) :
    ¬ ((fun T : ℝ ↦
        zetaMeanSq (jacobsLadderRevIter μ r T) -
          (jacobsLadderRevIter μ (r - 1) T * Real.log (jacobsLadderRevIter μ (r - 1) T) -
            (Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) *
              jacobsLadderRevIter μ (r - 1) T +
            koberAtkinsonConst)) =O[atTop]
      fun T : ℝ ↦ Real.log T / T) := by
  intro hBad
  let u : ℝ → ℝ := fun T ↦ jacobsLadderRevIter μ (r - 1) T
  have hGood := zetaMeanSq_jacobsLadderRevIter_eq hμ hr le_rfl
  have hDiff : (fun T : ℝ ↦
      2 * (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant) * u T) =O[atTop]
      fun T : ℝ ↦ Real.log T / T := by
    refine (hGood.sub hBad).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with T
    dsimp only [Pi.sub_apply, u]
    ring
  let c₂ : ℝ := 2 * (Real.log (2 * Real.pi) - Real.eulerMascheroniConstant)
  have hc_pos : 0 < c₂ := by
    have h2pi : Real.exp 1 < 2 * Real.pi := by
      have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      linarith
    have hlog_gt1 : 1 < Real.log (2 * Real.pi) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) h2pi
    dsimp only [c₂]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  obtain ⟨C, hC⟩ := hDiff.bound
  have hu_bd := (jacobsLadderRevIter_isEquivalent_id hμ (r - 1)).isLittleO.bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨T, hT_bnd, hTu, hT_gt, hT_exp⟩ :=
    (hC.and (hu_bd.and ((eventually_gt_atTop ((2 * max C 1 + 2) / c₂)).and
      (eventually_ge_atTop (Real.exp 1))))).exists
  have hT1 : 1 ≤ T :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hT_exp
  have hT0 : 0 < T := by linarith
  have hlog_ge1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hT_exp
  have hlog0 : 0 < Real.log T := by linarith
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hT0.le] at hTu
  dsimp only [Pi.sub_apply, id_eq] at hTu
  have hu_lo : (1 / 2 : ℝ) * T ≤ u T := by dsimp only [u]; linarith [(abs_le.mp hTu).1]
  have hu0 : 0 < u T := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg hc_pos.le hu0.le),
    Real.norm_of_nonneg (div_nonneg hlog0.le hT0.le)] at hT_bnd
  have hlog_le_T : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
  have hdiv_le_1 : Real.log T / T ≤ 1 := (div_le_one hT0).mpr hlog_le_T
  have h_lhs_gt : max C 1 + 1 < c₂ * u T := by
    have h1 : 2 * max C 1 + 2 < c₂ * T := by linarith [(div_lt_iff₀ hc_pos).mp hT_gt]
    have h2 : c₂ * ((1 / 2 : ℝ) * T) ≤ c₂ * u T := mul_le_mul_of_nonneg_left hu_lo hc_pos.le
    linarith
  have h_rhs_le : C * (Real.log T / T) ≤ max C 1 := by
    have h1 : C * (Real.log T / T) ≤ max C 1 * (Real.log T / T) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hlog0.le hT0.le)
    have h2 : max C 1 * (Real.log T / T) ≤ max C 1 * 1 :=
      mul_le_mul_of_nonneg_left hdiv_le_1 (by positivity)
    linarith
  dsimp only [c₂] at h_lhs_gt
  linarith

/-- Concrete witness refuting eq. `(7.6)` on the canonical admissible cutoff
`standardLadderCutoff` ($8 y \log y$) at $r = 1$. -/
theorem not_printed_eq_7_6_standard :
    ¬ ((fun T : ℝ ↦
        zetaMeanSq (jacobsLadderRevIter standardLadderCutoff 1 T) -
          (jacobsLadderRevIter standardLadderCutoff 0 T *
              Real.log (jacobsLadderRevIter standardLadderCutoff 0 T) -
            (Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) *
              jacobsLadderRevIter standardLadderCutoff 0 T +
            koberAtkinsonConst)) =O[atTop]
      fun T : ℝ ↦ Real.log T / T) :=
  not_printed_eq_7_6 isAdmissibleLadderCutoff_standard le_rfl

/-! ### 3. Main Theorem: Almost Linear Increments of the Hardy–Littlewood Integral (Theorem 1) -/

private lemma const_isBigO_rpow (c : ℝ) {s : ℝ} (hs : 0 < s) :
    (fun _ : ℝ ↦ c) =O[atTop] fun T : ℝ ↦ T ^ s := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|c|, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hT0 _)]
  exact le_mul_of_one_le_right (abs_nonneg c) (Real.one_le_rpow hT hs.le)

/-- **Theorem 1** (`arXiv:2304.09267`, eq. `(3.4)` and Remark 11): for any error exponent $a \ge 0$
such that the Hardy–Littlewood–Ingham remainder satisfies $R(T) = O(T^{a + \delta})$ for all
$\delta > 0$, any admissible Jacob's ladder cutoff $\mu$, any $k \in \mathbb{N}$,
any $1 \le r \le k$, and any $\delta > 0$,
$$
  \int_{\overset{r-1}{T}}^{\overset{r}{T}} \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right)
  \right\rvert^2 dt = (1 - \gamma)\overset{r-1}{T} + O(T^{a + \delta}) \qquad (T \to \infty).
$$ -/
theorem theorem_1 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      jacobsLadderIncrement μ r T -
        (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) := by
  let u : ℝ → ℝ := fun T ↦ jacobsLadderRevIter μ (r - 1) T
  let v : ℝ → ℝ := fun T ↦ jacobsLadderRevIter μ r T
  have h75 := zetaMeanSq_jacobsLadderRevIter_pred hμ ha0 ha r hδ
  have h76 := zetaMeanSq_jacobsLadderRevIter_eq hμ hr1 hrk
  have had_pos : 0 < a + δ := by linarith
  have h_log_O : (fun T : ℝ ↦ Real.log T / T) =O[atTop] fun T : ℝ ↦ T ^ (a + δ) := by
    have h1 : (fun T : ℝ ↦ Real.log T / T) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hT0 : 0 < T := by linarith
      have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg hT
      have hlog_le : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
      rw [Real.norm_of_nonneg (div_nonneg hlog_nn hT0.le), norm_one, one_mul]
      exact (div_le_one hT0).mpr hlog_le
    exact h1.trans (const_isBigO_rpow 1 had_pos)
  have hsum := ((h76.trans h_log_O).sub h75).add (const_isBigO_rpow koberAtkinsonConst had_pos)
  refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with T
  rw [jacobsLadderIncrement_eq_sub_zetaMeanSq]
  ring

private lemma secondMoment_remainder_isBigO_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ δ : ℝ, 0 < δ → f =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {δ : ℝ} (hδ : 0 < δ) :
    f =O[atTop] fun T : ℝ ↦ T ^ (b + δ) := by
  have hcomp : (fun T : ℝ ↦ T ^ (a + δ)) =O[atTop] fun T : ℝ ↦ T ^ (b + δ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT0 : 0 ≤ T := zero_le_one.trans hT
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hT0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hT0 _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  exact (hf δ hδ).trans hcomp

/-- Theorem 1 on the exact interval $1/4 \le a \le 1/3$ of Remark 9 (eqs. `(2.7)` and `(4.10)`),
yielding both the $O(T^{a + \delta})$ remainder and the upper-endpoint $O(T^{1/3 + \delta})$
bound. -/
theorem theorem_1_of_mem_Icc {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ}
    (ha_lo : 1 / 4 ≤ a) (ha_hi : a ≤ 1 / 3)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ((fun T : ℝ ↦
      jacobsLadderIncrement μ r T -
        (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ)) ∧
    ((fun T : ℝ ↦
      jacobsLadderIncrement μ r T -
        (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 3 + δ : ℝ)) := by
  have ha0 : 0 ≤ a := by linarith
  refine ⟨theorem_1 hμ ha0 ha hr1 hrk hδ, ?_⟩
  exact theorem_1 hμ (by norm_num)
    (fun _ hδ' ↦ secondMoment_remainder_isBigO_of_le ha_hi ha hδ') hr1 hrk hδ

/-- Specialization of Theorem 1 to Ingham's exponent $a = 1/2$:
$\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt =
(1 - \gamma)\overset{r-1}{T} + O(T^{1/2 + \delta})$ for all $\delta > 0$. -/
theorem theorem_1_ingham {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      jacobsLadderIncrement μ r T -
        (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 + δ : ℝ) :=
  theorem_1 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ') hr1 hrk hδ

/-- Specialization of Theorem 1 to Balasubramanian's exponent $a = 1/3$
(`arXiv:2304.09267`, Remark 12 eq. `(3.6)`):
$\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt =
(1 - \gamma)\overset{r-1}{T} + O(T^{1/3 + \delta})$ for all $\delta > 0$. -/
theorem theorem_1_balasubramanian {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      jacobsLadderIncrement μ r T -
        (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 3 + δ : ℝ) :=
  theorem_1 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_balasubramanian hδ') hr1 hrk hδ

/-- Asymptotic equivalence of the $r$-th increment (eq. `(1.3)`):
$\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt \sim
(1 - \gamma)\overset{r-1}{T}$ as $T \to \infty$ for every $1 \le r \le k$. -/
theorem jacobsLadderIncrement_isEquivalent {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    jacobsLadderIncrement μ r ~[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T := by
  have h1 := theorem_1_ingham hμ hr1 hrk (by norm_num : (0 : ℝ) < 1 / 4)
  have h_eq : (fun T : ℝ ↦ T ^ (1 / 2 + (1 / 4 : ℝ))) = fun T : ℝ ↦ T ^ (3 / 4 : ℝ) := by
    ext T
    norm_num
  rw [h_eq] at h1
  have h_lo : (fun T : ℝ ↦ T ^ (3 / 4 : ℝ)) =o[atTop]
      fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T := by
    have hrpow : (fun T : ℝ ↦ T ^ (3 / 4 : ℝ)) =o[atTop] fun T : ℝ ↦ T := by
      refine isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT hTeq
        exact absurd hTeq hT.ne'
      · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        rw [show (-(1 / 4 : ℝ)) = 3 / 4 - 1 by norm_num, Real.rpow_sub hT, Real.rpow_one]
    have hscale : (fun T : ℝ ↦ T) =O[atTop]
        fun T : ℝ ↦ (1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T := by
      have h1γ : 0 < 1 - Real.eulerMascheroniConstant := complementaryEulerConst_pos
      have hbd := (jacobsLadderRevIter_isEquivalent_id hμ (r - 1)).isLittleO.bound
        (by norm_num : (0 : ℝ) < 1 / 2)
      rw [Asymptotics.isBigO_iff]
      refine ⟨2 / (1 - Real.eulerMascheroniConstant), ?_⟩
      filter_upwards [hbd, eventually_ge_atTop (0 : ℝ)] with T hT hT0
      rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hT0] at hT
      dsimp only [Pi.sub_apply, id_eq] at hT
      have hu_lo : (1 / 2 : ℝ) * T ≤ jacobsLadderRevIter μ (r - 1) T := by
        linarith [(abs_le.mp hT).1]
      have hu_nn : 0 ≤ jacobsLadderRevIter μ (r - 1) T := by linarith
      rw [Real.norm_of_nonneg hT0, Real.norm_of_nonneg (mul_nonneg h1γ.le hu_nn)]
      calc
        T = (2 / (1 - Real.eulerMascheroniConstant)) *
              ((1 - Real.eulerMascheroniConstant) * ((1 / 2 : ℝ) * T)) := by
            have hne : 1 - Real.eulerMascheroniConstant ≠ 0 := h1γ.ne'
            field_simp [hne]
        _ ≤ (2 / (1 - Real.eulerMascheroniConstant)) *
              ((1 - Real.eulerMascheroniConstant) * jacobsLadderRevIter μ (r - 1) T) := by
            gcongr
    exact hrpow.trans_isBigO hscale
  exact h1.trans_isLittleO h_lo

/-! ### 4. First Class of Consequences: Corollaries 1–4 (Section 4) -/

/-- **Corollary 1** (`arXiv:2304.09267`, eq. `(4.1)`):
$\frac{1}{\overset{r-1}{T}} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
\lvert \zeta(1/2 + it) \rvert^2\,dt = 1 - \gamma + O(T^{-1 + a + \delta})$ as $T \to \infty$. -/
theorem corollary_1 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (jacobsLadderRevIter μ (r - 1) T)⁻¹ * jacobsLadderIncrement μ r T -
        (1 - Real.eulerMascheroniConstant)) =O[atTop]
      fun T : ℝ ↦ T ^ (-1 + a + δ) := by
  let u : ℝ → ℝ := fun T ↦ jacobsLadderRevIter μ (r - 1) T
  have h1 := theorem_1 hμ ha0 ha hr1 hrk hδ
  have h_inv : (fun T : ℝ ↦ (u T)⁻¹) =O[atTop] fun T : ℝ ↦ T ^ (-1 : ℝ) := by
    have hbd := (jacobsLadderRevIter_isEquivalent_id hμ (r - 1)).isLittleO.bound
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with T hT hT0
    rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hT0.le] at hT
    dsimp only [Pi.sub_apply, id_eq] at hT
    have hu_lo : (1 / 2 : ℝ) * T ≤ u T := by dsimp only [u]; linarith [(abs_le.mp hT).1]
    have hu0 : 0 < u T := by linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hu0.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hT0.le _), Real.rpow_neg_one]
    calc
      (u T)⁻¹ ≤ ((1 / 2 : ℝ) * T)⁻¹ := inv_anti₀ (by positivity) hu_lo
      _ = 2 * T⁻¹ := by ring
  have h_prod := h_inv.mul h1
  refine h_prod.congr' ?_ ?_
  · filter_upwards [(tendsto_jacobsLadderRevIter_atTop hμ (r - 1)).eventually_gt_atTop 0] with T hu0
    dsimp only [Pi.mul_apply, u]
    field_simp [hu0.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT0
    rw [← Real.rpow_add hT0, show (-1 : ℝ) + (a + δ) = -1 + a + δ by ring]

/-- Specialization of Corollary 1 to Ingham's exponent $a = 1/2$:
remainder $O(T^{-1/2 + \delta})$. -/
theorem corollary_1_ingham {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (jacobsLadderRevIter μ (r - 1) T)⁻¹ * jacobsLadderIncrement μ r T -
        (1 - Real.eulerMascheroniConstant)) =O[atTop]
      fun T : ℝ ↦ T ^ (-(1 / 2 : ℝ) + δ) := by
  have h := corollary_1 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ')
    hr1 hrk hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  ring_nf

/-- Specialization of Corollary 1 to Balasubramanian's exponent $a = 1/3$
(`arXiv:2304.09267`, eq. `(4.2)`): remainder $O(T^{-2/3 + \delta})$. -/
theorem corollary_1_balasubramanian {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (jacobsLadderRevIter μ (r - 1) T)⁻¹ * jacobsLadderIncrement μ r T -
        (1 - Real.eulerMascheroniConstant)) =O[atTop]
      fun T : ℝ ↦ T ^ (-(2 / 3 : ℝ) + δ) := by
  have h := corollary_1 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_balasubramanian hδ')
    hr1 hrk hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  rw [show (-1 : ℝ) + 1 / 3 + δ = -(2 / 3 : ℝ) + δ by ring]

/-- Limit form of **Corollary 2** (`arXiv:2304.09267`, Remark 1 eq. `(1.6)` and
eqs. `(4.5)`–`(4.6)`):
$\lim_{T \to \infty} \frac{1}{\overset{r-1}{T}} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
\lvert \zeta(1/2 + it) \rvert^2\,dt = 1 - \gamma$. -/
theorem corollary_2_tendsto {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    Tendsto
      (fun T : ℝ ↦ (jacobsLadderRevIter μ (r - 1) T)⁻¹ * jacobsLadderIncrement μ r T)
      atTop (𝓝 (1 - Real.eulerMascheroniConstant)) := by
  have hO := corollary_1 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ')
    hr1 hrk (by norm_num : (0 : ℝ) < 1 / 4)
  have h_eq : (fun T : ℝ ↦ T ^ (-(1 : ℝ) + 1 / 2 + 1 / 4)) =
      fun T : ℝ ↦ T ^ (-(1 / 4 : ℝ)) := by
    ext T
    ring_nf
  rw [h_eq] at hO
  have htend_zero : Tendsto (fun T : ℝ ↦ T ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hsub_zero : Tendsto (fun T : ℝ ↦
      (jacobsLadderRevIter μ (r - 1) T)⁻¹ * jacobsLadderIncrement μ r T -
        (1 - Real.eulerMascheroniConstant)) atTop (𝓝 0) :=
    hO.trans_tendsto htend_zero
  simpa using hsub_zero.add_const (1 - Real.eulerMascheroniConstant)

/-- **Corollary 2** (`arXiv:2304.09267`, eqs. `(4.5)` and `(4.6)`): expression for Euler's
constant $\gamma$ and the complementary Euler constant $\bar{c} = 1 - \gamma$ generated by
$\zeta(1/2 + it)$ and the reverse iterations of Jacob's ladder. -/
theorem corollary_2 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    Real.eulerMascheroniConstant =
      1 - limUnder atTop
        (fun T : ℝ ↦ (jacobsLadderRevIter μ (r - 1) T)⁻¹ * jacobsLadderIncrement μ r T) ∧
      complementaryEulerConst =
        limUnder atTop
          (fun T : ℝ ↦ (jacobsLadderRevIter μ (r - 1) T)⁻¹ * jacobsLadderIncrement μ r T) := by
  have hlim : limUnder atTop
      (fun T : ℝ ↦ (jacobsLadderRevIter μ (r - 1) T)⁻¹ * jacobsLadderIncrement μ r T) =
      1 - Real.eulerMascheroniConstant :=
    (corollary_2_tendsto hμ hr1 hrk).limUnder_eq
  rw [hlim, complementaryEulerConst_def]
  exact ⟨by ring, rfl⟩

/-- **Remark 1** (`arXiv:2304.09267`, eqs. `(1.5)`–`(1.6)`): for any admissible cutoff $\mu$ and
any $k \in \mathbb{N}$, there exists $T_0 > 0$ such that for all $T \in (T_0, \infty)$ the
reverse-iteration chain $T < \overset{1}{T}(T) < \dots < \overset{k}{T}(T)$ and forward-inverse
relations $\varphi_1(\overset{r}{T}) = \overset{r-1}{T}$ hold, and for every $1 \le r \le k$,
$$
  \lim_{T \to \infty} \frac{1}{\overset{r-1}{T}} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
  \left\lvert \zeta\!\left(\tfrac{1}{2} + it\right) \right\rvert^2 dt = 1 - \gamma.
$$ -/
theorem remark_1 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k : ℕ) :
    (∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ T ∈ Set.Ioi T₀,
        (∀ r : ℕ, 1 ≤ r → r ≤ k →
          jacobsLadder μ (jacobsLadderRevIter μ r T) = jacobsLadderRevIter μ (r - 1) T ∧
            jacobsLadderRevIter μ (r - 1) T < jacobsLadderRevIter μ r T) ∧
        (∀ r s : ℕ, r ≤ k → s ≤ k → r < s →
          jacobsLadderRevIter μ r T < jacobsLadderRevIter μ s T)) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ k →
      Tendsto
        (fun T : ℝ ↦ (jacobsLadderRevIter μ (r - 1) T)⁻¹ * jacobsLadderIncrement μ r T)
        atTop (𝓝 (1 - Real.eulerMascheroniConstant))) := by
  refine ⟨?_, fun r hr1 hrk ↦ corollary_2_tendsto hμ hr1 hrk⟩
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (jacobsLadderRevIter_strictChain hμ k)
  refine ⟨max T₁ 1, by positivity, fun T hT ↦ hT₁ T ((le_max_left T₁ 1).trans (le_of_lt hT))⟩

/-- Reciprocal gap bound (eq. `(3.7)` in Section 4.3):
$(\overset{r}{T} - \overset{r-1}{T})^{-1} = O(\log T / T)$ as $T \to \infty$ for $r \ge 1$. -/
theorem inv_jacobsLadderRevIter_sub_isBigO {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {r : ℕ} (hr1 : 1 ≤ r) :
    (fun T : ℝ ↦ (jacobsLadderRevIter μ r T - jacobsLadderRevIter μ (r - 1) T)⁻¹) =O[atTop]
      fun T : ℝ ↦ Real.log T / T := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr1).symm⟩
  simp only [Nat.add_sub_cancel]
  have heq := jacobsLadderRevIter_succ_sub_isEquivalent_div_log hμ m
  have h1γ : 0 < 1 - Real.eulerMascheroniConstant := complementaryEulerConst_pos
  have hbd := heq.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / (1 - Real.eulerMascheroniConstant), ?_⟩
  filter_upwards [hbd, eventually_ge_atTop (Real.exp 1)] with T hT hTexp
  have hT1 : 1 ≤ T :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hTexp
  have hT0 : 0 < T := by linarith
  have hlog0 : 0 < Real.log T := by
    have : 1 ≤ Real.log T := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hTexp
    linarith
  have hrhs_nn : 0 ≤ (1 - Real.eulerMascheroniConstant) * (T / Real.log T) :=
    mul_nonneg h1γ.le (div_nonneg hT0.le hlog0.le)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn] at hT
  dsimp only [Pi.sub_apply] at hT
  have h_lo : (1 / 2 : ℝ) * ((1 - Real.eulerMascheroniConstant) * (T / Real.log T)) ≤
      jacobsLadderRevIter μ (m + 1) T - jacobsLadderRevIter μ m T := by
    linarith [(abs_le.mp hT).1]
  have h_pos : 0 < jacobsLadderRevIter μ (m + 1) T - jacobsLadderRevIter μ m T :=
    lt_of_lt_of_le (by positivity) h_lo
  rw [Real.norm_of_nonneg (inv_nonneg.mpr h_pos.le),
    Real.norm_of_nonneg (div_nonneg hlog0.le hT0.le)]
  calc
    (jacobsLadderRevIter μ (m + 1) T - jacobsLadderRevIter μ m T)⁻¹
        ≤ ((1 / 2 : ℝ) * ((1 - Real.eulerMascheroniConstant) * (T / Real.log T)))⁻¹ :=
          inv_anti₀ (by positivity) h_lo
    _ = (2 / (1 - Real.eulerMascheroniConstant)) * (Real.log T / T) := by
          have hne : 1 - Real.eulerMascheroniConstant ≠ 0 := h1γ.ne'
          field_simp [hne, hT0.ne', hlog0.ne']

/-- **Corollary 3** (`arXiv:2304.09267`, eq. `(4.8)`):
$\frac{1}{\overset{r}{T} - \overset{r-1}{T}} \int_{\overset{r-1}{T}}^{\overset{r}{T}}
\lvert \zeta(1/2 + it) \rvert^2\,dt =
(1 - \gamma)\frac{\overset{r-1}{T}}{\overset{r}{T} - \overset{r-1}{T}} +
O(T^{-1 + a + \delta} \log T)$ as $T \to \infty$. -/
theorem corollary_3 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (jacobsLadderRevIter μ r T - jacobsLadderRevIter μ (r - 1) T)⁻¹ *
          jacobsLadderIncrement μ r T -
        (1 - Real.eulerMascheroniConstant) *
          (jacobsLadderRevIter μ (r - 1) T /
            (jacobsLadderRevIter μ r T - jacobsLadderRevIter μ (r - 1) T))) =O[atTop]
      fun T : ℝ ↦ T ^ (-1 + a + δ) * Real.log T := by
  have h1 := theorem_1 hμ ha0 ha hr1 hrk hδ
  have h_inv := inv_jacobsLadderRevIter_sub_isBigO hμ hr1
  have h_prod := h_inv.mul h1
  refine h_prod.congr' (Eventually.of_forall fun T ↦ ?_) ?_
  · dsimp only [Pi.mul_apply]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT0
    have hpow : T ^ (-1 + a + δ) = T⁻¹ * T ^ (a + δ) := by
      rw [← Real.rpow_neg_one T, ← Real.rpow_add hT0, show (-1 : ℝ) + (a + δ) = -1 + a + δ by ring]
    rw [hpow]
    ring

/-- Specialization of Corollary 3 to Ingham's exponent $a = 1/2$:
remainder $O(T^{-1/2 + \delta} \log T)$. -/
theorem corollary_3_ingham {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (jacobsLadderRevIter μ r T - jacobsLadderRevIter μ (r - 1) T)⁻¹ *
          jacobsLadderIncrement μ r T -
        (1 - Real.eulerMascheroniConstant) *
          (jacobsLadderRevIter μ (r - 1) T /
            (jacobsLadderRevIter μ r T - jacobsLadderRevIter μ (r - 1) T))) =O[atTop]
      fun T : ℝ ↦ T ^ (-(1 / 2 : ℝ) + δ) * Real.log T := by
  have h := corollary_3 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ')
    hr1 hrk hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  ring_nf

/-- Specialization of Corollary 3 to Balasubramanian's exponent $a = 1/3$
(`arXiv:2304.09267`, eq. `(4.8)` with Remark 9): remainder $O(T^{-2/3 + \delta} \log T)$. -/
theorem corollary_3_balasubramanian {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (jacobsLadderRevIter μ r T - jacobsLadderRevIter μ (r - 1) T)⁻¹ *
          jacobsLadderIncrement μ r T -
        (1 - Real.eulerMascheroniConstant) *
          (jacobsLadderRevIter μ (r - 1) T /
            (jacobsLadderRevIter μ r T - jacobsLadderRevIter μ (r - 1) T))) =O[atTop]
      fun T : ℝ ↦ T ^ (-(2 / 3 : ℝ) + δ) * Real.log T := by
  have h := corollary_3 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_balasubramanian hδ')
    hr1 hrk hδ
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun T ↦ ?_)
  rw [show (-1 : ℝ) + 1 / 3 + δ = -(2 / 3 : ℝ) + δ by ring]

/-- Asymptotic lower bound on adjacent reverse-iterate gaps (eq. `(4.9)`):
for every $\varepsilon > 0$, eventually
$\overset{r}{T} - \overset{r-1}{T} \ge (1 - \varepsilon)(1 - \gamma)\frac{T}{\log T}$. -/
theorem jacobsLadderRevIter_sub_eventually_ge {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {r : ℕ} (hr1 : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      (1 - ε) * (1 - Real.eulerMascheroniConstant) * (T / Real.log T) ≤
        jacobsLadderRevIter μ r T - jacobsLadderRevIter μ (r - 1) T := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr1).symm⟩
  simp only [Nat.add_sub_cancel]
  have heq := jacobsLadderRevIter_succ_sub_isEquivalent_div_log hμ m
  have h1γ : 0 < 1 - Real.eulerMascheroniConstant := complementaryEulerConst_pos
  have hbd := heq.isLittleO.bound hε
  filter_upwards [hbd, eventually_gt_atTop (1 : ℝ)] with T hT hT1
  have hT0 : 0 < T := by linarith
  have hlog0 : 0 < Real.log T := Real.log_pos hT1
  have hrhs_nn : 0 ≤ (1 - Real.eulerMascheroniConstant) * (T / Real.log T) :=
    mul_nonneg h1γ.le (div_nonneg hT0.le hlog0.le)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn] at hT
  dsimp only [Pi.sub_apply] at hT
  linarith [(abs_le.mp hT).1]

/-- Exponent monotonicity inequality (eq. `(4.10)`): $T^{a + \delta} < T^{1/3 + \delta}$
for $a < 1/3$ and $T > 1$. -/
theorem rpow_add_lt_rpow_third_add {a δ T : ℝ} (ha : a < 1 / 3) (hT : 1 < T) :
    T ^ (a + δ) < T ^ (1 / 3 + δ : ℝ) :=
  Real.rpow_lt_rpow_of_exponent_lt hT (by linarith)

/-- **Corollary 4** (`arXiv:2304.09267`, eq. `(4.11)`): second-difference formula for consecutive
increments:
$\int_{\overset{r}{T}}^{\overset{r+1}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt -
\int_{\overset{r-1}{T}}^{\overset{r}{T}} \lvert \zeta(1/2 + it) \rvert^2\,dt =
(1 - \gamma)(\overset{r}{T} - \overset{r-1}{T}) + O(T^{a + \delta})$ as $T \to \infty$. -/
theorem corollary_4 {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : ∀ δ : ℝ, 0 < δ → hliRemainder =O[atTop] fun T : ℝ ↦ T ^ (a + δ))
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (jacobsLadderIncrement μ (r + 1) T - jacobsLadderIncrement μ r T) -
        (1 - Real.eulerMascheroniConstant) *
          (jacobsLadderRevIter μ r T - jacobsLadderRevIter μ (r - 1) T)) =O[atTop]
      fun T : ℝ ↦ T ^ (a + δ) := by
  have h_next := theorem_1 hμ ha0 ha (k := k + 1) (r := r + 1)
    (Nat.le_add_left 1 r) (Nat.add_le_add_right hrk 1) hδ
  have h_curr := theorem_1 hμ ha0 ha hr1 hrk hδ
  refine (h_next.sub h_curr).congr' (Eventually.of_forall fun T ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Pi.sub_apply]
  rw [Nat.add_sub_cancel]
  ring

/-- Specialization of Corollary 4 to Ingham's exponent $a = 1/2$:
remainder $O(T^{1/2 + \delta})$. -/
theorem corollary_4_ingham {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (jacobsLadderIncrement μ (r + 1) T - jacobsLadderIncrement μ r T) -
        (1 - Real.eulerMascheroniConstant) *
          (jacobsLadderRevIter μ r T - jacobsLadderRevIter μ (r - 1) T)) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 + δ : ℝ) :=
  corollary_4 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_ingham hδ') hr1 hrk hδ

/-- Specialization of Corollary 4 to Balasubramanian's exponent $a = 1/3$
(`arXiv:2304.09267`, eq. `(4.11)` with Remark 9): remainder $O(T^{1/3 + \delta})$. -/
theorem corollary_4_balasubramanian {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    (fun T : ℝ ↦
      (jacobsLadderIncrement μ (r + 1) T - jacobsLadderIncrement μ r T) -
        (1 - Real.eulerMascheroniConstant) *
          (jacobsLadderRevIter μ r T - jacobsLadderRevIter μ (r - 1) T)) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 3 + δ : ℝ) :=
  corollary_4 hμ (by norm_num) (fun _ hδ' ↦ hliRemainder_isBigO_balasubramanian hδ') hr1 hrk hδ

/-- **Remark 11** (`arXiv:2304.09267v1`, `main.tex:459-465`):
for every fixed $k \in \mathbb{N}$, all points $\overset{r}{T}$ ($0 \le r \le k$) recede to
$+\infty$ and all pairwise gaps $\overset{s}{T} - \overset{r}{T}$ ($0 \le r < s \le k$) recede
to $+\infty$ as $T \to \infty$. -/
theorem remark_11_expanding_points {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) (k : ℕ) :
    (∀ r ≤ k, Tendsto (jacobsLadderRevIter μ r) atTop atTop) ∧
    (∀ r s : ℕ, r < s → s ≤ k →
      Tendsto (fun T : ℝ ↦ jacobsLadderRevIter μ s T - jacobsLadderRevIter μ r T)
        atTop atTop) := by
  refine ⟨fun r _ ↦ tendsto_jacobsLadderRevIter_atTop hμ r, fun r s hrs hsk ↦ ?_⟩
  let c : ℝ := (1 / 2 : ℝ) * (1 - Real.eulerMascheroniConstant)
  have hc : 0 < c := by
    have h1γ : 0 < 1 - Real.eulerMascheroniConstant := complementaryEulerConst_pos
    positivity
  have hrpow : Tendsto (fun T : ℝ ↦ c * T ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop hc
  refine Filter.tendsto_atTop_mono' atTop ?_ hrpow
  have hchain := jacobsLadderRevIter_strictChain hμ k
  have hgap := jacobsLadderRevIter_sub_eventually_ge hμ (r := r + 1) (Nat.le_add_left 1 r)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos
  filter_upwards [hchain, hgap, hlog, eventually_gt_atTop (1 : ℝ)] with
    T hT_ch hT_gap hT_log hT1
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hlog0 : 0 < Real.log T := Real.log_pos hT1
  have hrpow0 : 0 < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT0 _
  rw [one_mul, Real.norm_of_nonneg hlog0.le, Real.norm_of_nonneg hrpow0.le] at hT_log
  have hdiv_le : T ^ (1 / 2 : ℝ) ≤ T / Real.log T := by
    have hmul : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add hT0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    calc
      T ^ (1 / 2 : ℝ) = T / T ^ (1 / 2 : ℝ) := by rw [eq_div_iff hrpow0.ne', hmul]
      _ ≤ T / Real.log T := div_le_div_of_nonneg_left hT0.le hlog0 hT_log
  have hc_le : c * T ^ (1 / 2 : ℝ) ≤
      jacobsLadderRevIter μ (r + 1) T - jacobsLadderRevIter μ r T := by
    rw [Nat.add_sub_cancel] at hT_gap
    have hc_eq : c = (1 - (1 / 2 : ℝ)) * (1 - Real.eulerMascheroniConstant) := by
      dsimp only [c]
      ring
    calc
      c * T ^ (1 / 2 : ℝ) ≤ c * (T / Real.log T) :=
        mul_le_mul_of_nonneg_left hdiv_le hc.le
      _ = (1 - (1 / 2 : ℝ)) * (1 - Real.eulerMascheroniConstant) * (T / Real.log T) := by
        rw [hc_eq]
      _ ≤ jacobsLadderRevIter μ (r + 1) T - jacobsLadderRevIter μ r T := hT_gap
  have hs_ge : jacobsLadderRevIter μ (r + 1) T ≤ jacobsLadderRevIter μ s T := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hrs) with rfl | hrs_lt
    · exact le_rfl
    · exact (hT_ch.2 (r + 1) s (Nat.le_trans (Nat.succ_le_of_lt hrs) hsk) hsk hrs_lt).le
  linarith

end Papers.arxiv_2304_09267
