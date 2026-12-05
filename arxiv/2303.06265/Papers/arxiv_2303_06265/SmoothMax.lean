module

/-
Source paper attribution (adapted work):
Title: A geometric approach to second-order differentiability of convex functions
Authors: Daniel Azagra, Anthony Cappello, Piotr Hajłasz
Source: arXiv:2303.06265v1 (https://arxiv.org/abs/2303.06265), DOI: 10.1090/bproc/190
Copyright © 2023 Daniel Azagra, Anthony Cappello, Piotr Hajłasz (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see Section 5
of the CC BY 4.0 legal code for the disclaimer of warranties).
Modifications: This Lean 4 module is an AI-generated formalization adapted from the source paper.
No endorsement by the authors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Absolute Value and Smooth Maximum (`arXiv:2303.06265v1`)

This file constructs the infinitely differentiable smooth absolute value
$\theta \in C^\infty(\mathbb{R})$ and smooth maximum
$\mathcal{M} : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ used in Section 6 of
Azagra–Cappello–Hajłasz (`arXiv:2303.06265v1`) to glue convex functions while preserving convexity
and regularity ($C^k$ and $C^{1,1}_{\mathrm{loc}}$).

Specifically, using the smooth compactly supported bump kernel
$\rho(s) = \mathrm{expNegInvGlue}(1 - s^2)$ supported on $(-1, 1)$ with normalizing constant
$c = \int_{-1}^{1} \rho(s)\,ds > 0$, we define
$$
  \theta'(t) = -1 + \frac{2}{c}\int_{-1}^{t} \rho(s)\,ds, \qquad
  \theta(t) = 1 + \int_{1}^{t} \theta'(s)\,ds,
$$
and the smooth maximum
$$
  \mathcal{M}(x, y) = \frac{x + y + \theta(x - y)}{2}.
$$

## Main declarations

* `Papers.arxiv_2303_06265.smoothAbsInfDeriv`: the smooth monotone odd transition function
  $\theta' \in C^\infty(\mathbb{R})$ with $\theta'(t) = -1$ for $t \le -1$, $\theta'(t) = 1$ for
  $t \ge 1$, and $|\theta'(t)| < 1$ iff $|t| < 1$.
* `Papers.arxiv_2303_06265.smoothAbsInf`: the smooth convex even 1-Lipschitz absolute value
  $\theta \in C^\infty(\mathbb{R})$ satisfying $\theta(t) > 0$, $|t| \le \theta(t)$,
  $\theta(t) = |t| \iff 1 \le |t|$, and $|\theta'(t)| < 1 \iff |t| < 1$.
* `Papers.arxiv_2303_06265.smoothMaxInf`: the smooth convex coordinatewise non-decreasing
  maximum $\mathcal{M}(x, y) = (x + y + \theta(x - y)) / 2$ satisfying
  $\mathcal{M}(x, y) = \max(x, y)$ whenever $|x - y| \ge 1$.
* `Papers.arxiv_2303_06265.convexOn_smoothMaxInf_comp`: composition of
  `Papers.arxiv_2303_06265.smoothMaxInf` with two convex functions on a convex set is convex.
* `Papers.arxiv_2303_06265.contDiffOn_smoothMaxInf_comp`: composition of
  `Papers.arxiv_2303_06265.smoothMaxInf` preserves $C^k$ regularity for all
  $k \in \mathbb{N}\cup\{\infty\}$.
* `Papers.arxiv_2303_06265.hasFDerivAt_smoothMaxInf_comp`,
  `Papers.arxiv_2303_06265.fderiv_smoothMaxInf_comp`,
  `Papers.arxiv_2303_06265.lipschitzOnWith_fderiv_smoothMaxInf_comp_ball`, and
  `Papers.arxiv_2303_06265.exists_lipschitzOnWith_fderiv_smoothMaxInf_comp`: explicit Fréchet
  derivative formula and preservation of local Lipschitz continuity of the Fréchet derivative
  ($C^{1,1}_{\mathrm{loc}}$).

## Source correspondence

Formalized from `main.tex` (`arXiv:2303.06265v1`), Section 6:

* Smooth absolute value $\theta \in C^\infty(\mathbb{R})$ (Section 6, lines 748–750):
  `Papers.arxiv_2303_06265.smoothAbsInf`, `Papers.arxiv_2303_06265.contDiff_smoothAbsInf`,
  `Papers.arxiv_2303_06265.hasDerivAt_smoothAbsInf`,
  `Papers.arxiv_2303_06265.smoothAbsInf_neg`, `Papers.arxiv_2303_06265.convexOn_smoothAbsInf`,
  `Papers.arxiv_2303_06265.lipschitzWith_one_smoothAbsInf`,
  `Papers.arxiv_2303_06265.smoothAbsInf_eq_abs_iff`, `Papers.arxiv_2303_06265.smoothAbsInf_pos`,
  `Papers.arxiv_2303_06265.abs_deriv_smoothAbsInf_lt_one_iff`,
  `Papers.arxiv_2303_06265.abs_le_smoothAbsInf`.
* Smooth maximum $\mathcal{M}$ and equation `\label{eq20}` (Section 6, lines 751–763):
  `Papers.arxiv_2303_06265.smoothMaxInf`, `Papers.arxiv_2303_06265.contDiff_smoothMaxInf`,
  `Papers.arxiv_2303_06265.smoothMaxInf_comm`, `Papers.arxiv_2303_06265.convexOn_smoothMaxInf`,
  `Papers.arxiv_2303_06265.smoothMaxInf_eq_max_of_le_abs`,
  `Papers.arxiv_2303_06265.smoothMaxInf_eq_left_of_le`,
  `Papers.arxiv_2303_06265.smoothMaxInf_eq_right_of_le`,
  `Papers.arxiv_2303_06265.max_le_smoothMaxInf`,
  `Papers.arxiv_2303_06265.smoothMaxInf_le_smoothMaxInf`.
* Lemma `\label{T16}` (Section 6, lines 764–767):
  `Papers.arxiv_2303_06265.convexOn_smoothMaxInf_comp`.
* Preservation of $C^k$ and $C^{1,1}_{\mathrm{loc}}$ regularity (Section 6, line 768):
  `Papers.arxiv_2303_06265.contDiffOn_smoothMaxInf_comp`,
  `Papers.arxiv_2303_06265.hasFDerivAt_smoothMaxInf_comp`,
  `Papers.arxiv_2303_06265.fderiv_smoothMaxInf_comp`,
  `Papers.arxiv_2303_06265.exists_lipschitzOnWith_fderiv_smoothMaxInf_comp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06265

open scoped NNReal

/-! ### Private bump kernel helpers -/

private noncomputable def smoothAbsKernel (s : ℝ) : ℝ :=
  expNegInvGlue (1 - s ^ 2)

private lemma smoothAbsKernel_neg (s : ℝ) : smoothAbsKernel (-s) = smoothAbsKernel s := by
  simp [smoothAbsKernel]

private lemma smoothAbsKernel_nonneg (s : ℝ) : 0 ≤ smoothAbsKernel s :=
  expNegInvGlue.nonneg _

private lemma smoothAbsKernel_le_one (s : ℝ) : smoothAbsKernel s ≤ 1 := by
  have h1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  calc smoothAbsKernel s
      ≤ expNegInvGlue 1 := expNegInvGlue.monotone h1
    _ = Real.exp (-1) := by
        simp [expNegInvGlue]
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)

private lemma smoothAbsKernel_eq_zero_iff {s : ℝ} : smoothAbsKernel s = 0 ↔ 1 ≤ |s| := by
  rw [smoothAbsKernel, expNegInvGlue.zero_iff_nonpos, sub_nonpos, ← sq_abs]
  constructor
  · intro h
    nlinarith [abs_nonneg s]
  · intro h
    nlinarith [abs_nonneg s]

private lemma smoothAbsKernel_pos_iff {s : ℝ} : 0 < smoothAbsKernel s ↔ |s| < 1 := by
  constructor
  · intro h
    by_contra hge
    push Not at hge
    exact h.ne' (smoothAbsKernel_eq_zero_iff.mpr hge)
  · intro h
    apply expNegInvGlue.pos_of_pos
    have hsq : |s| ^ 2 < 1 := by nlinarith [abs_nonneg s]
    rw [sq_abs] at hsq
    linarith

private lemma contDiff_smoothAbsKernel : ContDiff ℝ (⊤ : ℕ∞) smoothAbsKernel := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ expNegInvGlue (1 - s ^ 2))
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private lemma continuous_smoothAbsKernel : Continuous smoothAbsKernel :=
  contDiff_smoothAbsKernel.continuous

private noncomputable def smoothAbsNorm : ℝ :=
  ∫ s in (-1 : ℝ)..1, smoothAbsKernel s

private lemma smoothAbsNorm_pos : 0 < smoothAbsNorm := by
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    continuous_smoothAbsKernel.continuousOn
    (fun s _ ↦ smoothAbsKernel_nonneg s)
    ⟨0, by norm_num, smoothAbsKernel_pos_iff.mpr (by norm_num)⟩

/-! ### Smooth absolute value derivative `smoothAbsInfDeriv` -/

section SmoothAbsInfDeriv

/-- Smooth monotone odd transition function $\theta' \in C^\infty(\mathbb{R})$ with
$\theta'(t) = -1$ for $t \le -1$, $\theta'(t) = 1$ for $t \ge 1$, and $|\theta'(t)| < 1$
if and only if $|t| < 1$. -/
noncomputable def smoothAbsInfDeriv (t : ℝ) : ℝ :=
  -1 + (2 / ∫ s in (-1 : ℝ)..1, expNegInvGlue (1 - s ^ 2)) *
    ∫ s in (-1 : ℝ)..t, expNegInvGlue (1 - s ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2303_06265.smoothAbsInfDeriv`. -/
theorem smoothAbsInfDeriv_def (t : ℝ) :
    smoothAbsInfDeriv t =
      -1 + (2 / ∫ s in (-1 : ℝ)..1, expNegInvGlue (1 - s ^ 2)) *
        ∫ s in (-1 : ℝ)..t, expNegInvGlue (1 - s ^ 2) := by
  rw [smoothAbsInfDeriv]

private lemma smoothAbsInfDeriv_eq (t : ℝ) :
    smoothAbsInfDeriv t = -1 + (2 / smoothAbsNorm) * ∫ s in (-1 : ℝ)..t, smoothAbsKernel s :=
  rfl

/-- `Papers.arxiv_2303_06265.smoothAbsInfDeriv` has derivative `(2 / c) * ρ t` at every
`t : ℝ`. -/
private lemma hasDerivAt_smoothAbsInfDeriv (t : ℝ) :
    HasDerivAt smoothAbsInfDeriv ((2 / smoothAbsNorm) * smoothAbsKernel t) t := by
  have hint : HasDerivAt (fun u ↦ ∫ s in (-1 : ℝ)..u, smoothAbsKernel s)
      (smoothAbsKernel t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_smoothAbsKernel.intervalIntegrable _ _)
      (continuous_smoothAbsKernel.stronglyMeasurableAtFilter _ _)
      continuous_smoothAbsKernel.continuousAt
  exact (hint.const_mul (2 / smoothAbsNorm)).const_add (-1 : ℝ)

/-- `Papers.arxiv_2303_06265.smoothAbsInfDeriv` is infinitely differentiable on $\mathbb{R}$. -/
theorem contDiff_smoothAbsInfDeriv : ContDiff ℝ (⊤ : ℕ∞) smoothAbsInfDeriv := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothAbsInfDeriv t).differentiableAt, ?_⟩
  have hderiv : deriv smoothAbsInfDeriv = fun t ↦ (2 / smoothAbsNorm) * smoothAbsKernel t := by
    ext t
    exact (hasDerivAt_smoothAbsInfDeriv t).deriv
  rw [hderiv]
  exact contDiff_const.mul contDiff_smoothAbsKernel

/-- `Papers.arxiv_2303_06265.smoothAbsInfDeriv` is odd: $\theta'(-t) = -\theta'(t)$ for all
$t \in \mathbb{R}$. -/
@[simp]
theorem smoothAbsInfDeriv_neg (t : ℝ) : smoothAbsInfDeriv (-t) = -smoothAbsInfDeriv t := by
  have hneg : ∫ s in (-1 : ℝ)..(-t), smoothAbsKernel s = ∫ s in t..1, smoothAbsKernel s := by
    have hcongr : ∫ s in (-1 : ℝ)..(-t), smoothAbsKernel s =
        ∫ s in (-1 : ℝ)..(-t), smoothAbsKernel (-s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ (smoothAbsKernel_neg s).symm
    rw [hcongr, intervalIntegral.integral_comp_neg (f := smoothAbsKernel)]
    simp
  have hsum : (∫ s in (-1 : ℝ)..t, smoothAbsKernel s) +
      (∫ s in (-1 : ℝ)..(-t), smoothAbsKernel s) = smoothAbsNorm := by
    rw [hneg]
    exact intervalIntegral.integral_add_adjacent_intervals
      (continuous_smoothAbsKernel.intervalIntegrable _ _)
      (continuous_smoothAbsKernel.intervalIntegrable _ _)
  have hc : smoothAbsNorm ≠ 0 := smoothAbsNorm_pos.ne'
  rw [smoothAbsInfDeriv_eq, smoothAbsInfDeriv_eq]
  have hcomb : (2 / smoothAbsNorm) * (∫ s in (-1 : ℝ)..t, smoothAbsKernel s) +
      (2 / smoothAbsNorm) * (∫ s in (-1 : ℝ)..(-t), smoothAbsKernel s) = 2 := by
    rw [← mul_add, hsum]
    field_simp [hc]
  linarith

/-- `Papers.arxiv_2303_06265.smoothAbsInfDeriv` vanishes at $0$. -/
@[simp]
theorem smoothAbsInfDeriv_zero : smoothAbsInfDeriv 0 = 0 := by
  have h := smoothAbsInfDeriv_neg 0
  simp only [neg_zero] at h
  linarith

/-- `Papers.arxiv_2303_06265.smoothAbsInfDeriv` is monotone on $\mathbb{R}$. -/
theorem monotone_smoothAbsInfDeriv : Monotone smoothAbsInfDeriv := by
  refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_smoothAbsInfDeriv t).differentiableAt) ?_
  intro t
  rw [(hasDerivAt_smoothAbsInfDeriv t).deriv]
  exact mul_nonneg (div_nonneg (by norm_num) smoothAbsNorm_pos.le) (smoothAbsKernel_nonneg t)

/-- `Papers.arxiv_2303_06265.smoothAbsInfDeriv` equals $-1$ on $(-\infty, -1]$. -/
theorem smoothAbsInfDeriv_eq_neg_one_of_le {t : ℝ} (ht : t ≤ -1) :
    smoothAbsInfDeriv t = -1 := by
  have hzero : ∫ s in (-1 : ℝ)..t, smoothAbsKernel s = 0 := by
    have hcongr : ∫ s in (-1 : ℝ)..t, smoothAbsKernel s = ∫ s in (-1 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_ge ht] at hs
      refine smoothAbsKernel_eq_zero_iff.mpr ?_
      rw [abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.2]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [smoothAbsInfDeriv_eq, hzero, mul_zero, add_zero]

/-- `Papers.arxiv_2303_06265.smoothAbsInfDeriv` equals $1$ on $[1, \infty)$. -/
theorem smoothAbsInfDeriv_eq_one_of_le {t : ℝ} (ht : 1 ≤ t) :
    smoothAbsInfDeriv t = 1 := by
  have h := smoothAbsInfDeriv_eq_neg_one_of_le (t := -t) (by linarith)
  rw [smoothAbsInfDeriv_neg] at h
  linarith

/-- `Papers.arxiv_2303_06265.smoothAbsInfDeriv` is bounded in absolute value by $1$. -/
theorem abs_smoothAbsInfDeriv_le_one (t : ℝ) : |smoothAbsInfDeriv t| ≤ 1 := by
  rw [abs_le]
  constructor
  · calc (-1 : ℝ) = smoothAbsInfDeriv (min t (-1)) :=
          (smoothAbsInfDeriv_eq_neg_one_of_le (min_le_right t (-1))).symm
      _ ≤ smoothAbsInfDeriv t := monotone_smoothAbsInfDeriv (min_le_left t (-1))
  · calc smoothAbsInfDeriv t ≤ smoothAbsInfDeriv (max t 1) :=
          monotone_smoothAbsInfDeriv (le_max_left t 1)
      _ = 1 := smoothAbsInfDeriv_eq_one_of_le (le_max_right t 1)

private lemma neg_one_lt_smoothAbsInfDeriv_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    -1 < smoothAbsInfDeriv t := by
  rw [abs_lt] at ht
  have hpos : 0 < ∫ s in (-1 : ℝ)..t, smoothAbsKernel s := by
    refine intervalIntegral.integral_pos (by linarith : (-1 : ℝ) < t)
      continuous_smoothAbsKernel.continuousOn
      (fun s _ ↦ smoothAbsKernel_nonneg s)
      ⟨(-1 + t) / 2, ⟨by linarith, by linarith⟩,
        smoothAbsKernel_pos_iff.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  rw [smoothAbsInfDeriv_eq]
  have hfac : 0 < (2 / smoothAbsNorm) * ∫ s in (-1 : ℝ)..t, smoothAbsKernel s :=
    mul_pos (div_pos (by norm_num) smoothAbsNorm_pos) hpos
  linarith

/-- `|Papers.arxiv_2303_06265.smoothAbsInfDeriv t| < 1` if and only if `|t| < 1`. -/
theorem abs_smoothAbsInfDeriv_lt_one_iff {t : ℝ} :
    |smoothAbsInfDeriv t| < 1 ↔ |t| < 1 := by
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hge
      rw [smoothAbsInfDeriv_eq_one_of_le hge, abs_one] at hlt
      exact lt_irrefl 1 hlt
    · rw [abs_of_neg ht0] at hge
      rw [smoothAbsInfDeriv_eq_neg_one_of_le (by linarith), abs_neg, abs_one] at hlt
      exact lt_irrefl 1 hlt
  · intro ht
    rw [abs_lt]
    refine ⟨neg_one_lt_smoothAbsInfDeriv_of_abs_lt_one ht, ?_⟩
    have hneg := neg_one_lt_smoothAbsInfDeriv_of_abs_lt_one (t := -t) (by simpa using ht)
    rw [smoothAbsInfDeriv_neg] at hneg
    linarith

/-- `Papers.arxiv_2303_06265.smoothAbsInfDeriv` is globally Lipschitz on $\mathbb{R}$. -/
theorem exists_lipschitzWith_smoothAbsInfDeriv :
    ∃ K : ℝ≥0, LipschitzWith K smoothAbsInfDeriv := by
  refine ⟨⟨2 / smoothAbsNorm, div_nonneg (by norm_num) smoothAbsNorm_pos.le⟩, ?_⟩
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (hasDerivAt_smoothAbsInfDeriv t).differentiableAt) fun t ↦ ?_
  change ‖deriv smoothAbsInfDeriv t‖ ≤ 2 / smoothAbsNorm
  rw [(hasDerivAt_smoothAbsInfDeriv t).deriv, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) smoothAbsNorm_pos.le)
      (smoothAbsKernel_nonneg t))]
  exact mul_le_of_le_one_right (div_nonneg (by norm_num) smoothAbsNorm_pos.le)
    (smoothAbsKernel_le_one t)

end SmoothAbsInfDeriv

/-! ### Smooth absolute value `smoothAbsInf` -/

section SmoothAbsInf

/-- Infinitely differentiable convex even 1-Lipschitz smooth absolute value
$\theta \in C^\infty(\mathbb{R})$ satisfying $\theta(t) = |t| \iff |t| \ge 1$. -/
noncomputable def smoothAbsInf (t : ℝ) : ℝ :=
  1 + ∫ s in (1 : ℝ)..t, smoothAbsInfDeriv s

/-- Definitional unfolding of `Papers.arxiv_2303_06265.smoothAbsInf`. -/
theorem smoothAbsInf_def (t : ℝ) :
    smoothAbsInf t = 1 + ∫ s in (1 : ℝ)..t, smoothAbsInfDeriv s := by
  rw [smoothAbsInf]

/-- `Papers.arxiv_2303_06265.smoothAbsInf` has derivative
`Papers.arxiv_2303_06265.smoothAbsInfDeriv t` at every `t : ℝ`. -/
theorem hasDerivAt_smoothAbsInf (t : ℝ) :
    HasDerivAt smoothAbsInf (smoothAbsInfDeriv t) t := by
  have hcont : Continuous smoothAbsInfDeriv := contDiff_smoothAbsInfDeriv.continuous
  have hint : HasDerivAt (fun u ↦ ∫ s in (1 : ℝ)..u, smoothAbsInfDeriv s)
      (smoothAbsInfDeriv t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _)
      hcont.continuousAt
  exact hint.const_add (1 : ℝ)

/-- The derivative of `Papers.arxiv_2303_06265.smoothAbsInf` is
`Papers.arxiv_2303_06265.smoothAbsInfDeriv`. -/
@[simp]
theorem deriv_smoothAbsInf (t : ℝ) : deriv smoothAbsInf t = smoothAbsInfDeriv t :=
  (hasDerivAt_smoothAbsInf t).deriv

/-- `Papers.arxiv_2303_06265.smoothAbsInf` is infinitely differentiable on $\mathbb{R}$. -/
theorem contDiff_smoothAbsInf : ContDiff ℝ (⊤ : ℕ∞) smoothAbsInf := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothAbsInf t).differentiableAt, ?_⟩
  have hderiv : deriv smoothAbsInf = smoothAbsInfDeriv := funext deriv_smoothAbsInf
  rw [hderiv]
  exact contDiff_smoothAbsInfDeriv

/-- `Papers.arxiv_2303_06265.smoothAbsInf` is even: $\theta(-t) = \theta(t)$ for all
$t \in \mathbb{R}$. -/
@[simp]
theorem smoothAbsInf_neg (t : ℝ) : smoothAbsInf (-t) = smoothAbsInf t := by
  have hcont : Continuous smoothAbsInfDeriv := contDiff_smoothAbsInfDeriv.continuous
  have hsymm : ∫ s in (-1 : ℝ)..1, smoothAbsInfDeriv s = 0 := by
    have h1 : ∫ s in (-1 : ℝ)..1, smoothAbsInfDeriv s =
        ∫ s in (-1 : ℝ)..1, -smoothAbsInfDeriv (-s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [smoothAbsInfDeriv_neg, neg_neg]
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_neg (f := smoothAbsInfDeriv)] at h1
    simp only [neg_neg] at h1
    linarith
  have hcomp : ∫ s in (1 : ℝ)..(-t), smoothAbsInfDeriv s =
      ∫ s in (-1 : ℝ)..t, smoothAbsInfDeriv s := by
    rw [intervalIntegral.integral_symm (-t) 1]
    have hsub : ∫ s in (-t)..(1 : ℝ), smoothAbsInfDeriv s =
        ∫ s in (-1 : ℝ)..t, smoothAbsInfDeriv (-s) := by
      simpa using (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := t)
        (f := smoothAbsInfDeriv)).symm
    rw [hsub]
    have hneg : ∫ s in (-1 : ℝ)..t, smoothAbsInfDeriv (-s) =
        ∫ s in (-1 : ℝ)..t, -smoothAbsInfDeriv s :=
      intervalIntegral.integral_congr fun s _ ↦ smoothAbsInfDeriv_neg s
    rw [hneg, intervalIntegral.integral_neg, neg_neg]
  rw [smoothAbsInf_def, smoothAbsInf_def, hcomp,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 1) (hcont.intervalIntegrable 1 t),
    hsymm, zero_add]

/-- `Papers.arxiv_2303_06265.smoothAbsInf` is convex on $\mathbb{R}$. -/
theorem convexOn_smoothAbsInf : ConvexOn ℝ Set.univ smoothAbsInf := by
  refine Monotone.convexOn_univ_of_deriv
    (fun t ↦ (hasDerivAt_smoothAbsInf t).differentiableAt) ?_
  have hderiv : deriv smoothAbsInf = smoothAbsInfDeriv := funext deriv_smoothAbsInf
  rw [hderiv]
  exact monotone_smoothAbsInfDeriv

/-- `Papers.arxiv_2303_06265.smoothAbsInf` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_one_smoothAbsInf : LipschitzWith 1 smoothAbsInf := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (hasDerivAt_smoothAbsInf t).differentiableAt) fun t ↦ ?_
  change ‖deriv smoothAbsInf t‖ ≤ 1
  rw [deriv_smoothAbsInf, Real.norm_eq_abs]
  exact abs_smoothAbsInfDeriv_le_one t

private lemma smoothAbsInf_eq_self_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    smoothAbsInf t = t := by
  have hcongr : ∫ s in (1 : ℝ)..t, smoothAbsInfDeriv s = ∫ s in (1 : ℝ)..t, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    exact smoothAbsInfDeriv_eq_one_of_le hs.1
  rw [smoothAbsInf_def, hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

private lemma abs_lt_smoothAbsInf_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    |t| < smoothAbsInf t := by
  have hcont : Continuous smoothAbsInfDeriv := contDiff_smoothAbsInfDeriv.continuous
  have habs_eq : smoothAbsInf |t| = smoothAbsInf t := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, smoothAbsInf_neg]
  rw [← habs_eq]
  set u : ℝ := |t|
  have hu0 : 0 ≤ u := abs_nonneg t
  have hu1 : u < 1 := ht
  have hdiff : smoothAbsInf u - u = ∫ s in u..1, (1 - smoothAbsInfDeriv s) := by
    rw [smoothAbsInf_def, intervalIntegral.integral_symm u 1,
      intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable u 1),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hpos : 0 < ∫ s in u..1, (1 - smoothAbsInfDeriv s) := by
    refine intervalIntegral.integral_pos hu1
      (continuous_const.sub hcont).continuousOn
      (fun s _ ↦ sub_nonneg.mpr (abs_le.mp (abs_smoothAbsInfDeriv_le_one s)).2)
      ⟨(u + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hm : |(u + 1) / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hlt := (abs_lt.mp (abs_smoothAbsInfDeriv_lt_one_iff.mpr hm)).2
    linarith
  linarith

/-- `Papers.arxiv_2303_06265.smoothAbsInf t = |t|` if and only if `1 ≤ |t|`. -/
theorem smoothAbsInf_eq_abs_iff {t : ℝ} : smoothAbsInf t = |t| ↔ 1 ≤ |t| := by
  constructor
  · intro heq
    by_contra hlt
    push Not at hlt
    exact (abs_lt_smoothAbsInf_of_abs_lt_one hlt).ne' heq
  · intro hge
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at hge ⊢
      exact smoothAbsInf_eq_self_of_one_le hge
    · rw [abs_of_neg ht] at hge ⊢
      rw [← smoothAbsInf_neg]
      exact smoothAbsInf_eq_self_of_one_le hge

/-- `|t| ≤ Papers.arxiv_2303_06265.smoothAbsInf t` for all $t \in \mathbb{R}$. -/
theorem abs_le_smoothAbsInf (t : ℝ) : |t| ≤ smoothAbsInf t := by
  rcases le_or_gt 1 |t| with h | h
  · exact (smoothAbsInf_eq_abs_iff.mpr h).ge
  · exact (abs_lt_smoothAbsInf_of_abs_lt_one h).le

/-- `Papers.arxiv_2303_06265.smoothAbsInf t` is strictly positive for all $t \in \mathbb{R}$. -/
theorem smoothAbsInf_pos (t : ℝ) : 0 < smoothAbsInf t := by
  rcases le_or_gt 1 |t| with h | h
  · rw [smoothAbsInf_eq_abs_iff.mpr h]
    linarith
  · exact (abs_nonneg t).trans_lt (abs_lt_smoothAbsInf_of_abs_lt_one h)

/-- `|deriv Papers.arxiv_2303_06265.smoothAbsInf t| < 1` if and only if `|t| < 1`. -/
theorem abs_deriv_smoothAbsInf_lt_one_iff {t : ℝ} :
    |deriv smoothAbsInf t| < 1 ↔ |t| < 1 := by
  rw [deriv_smoothAbsInf]
  exact abs_smoothAbsInfDeriv_lt_one_iff

end SmoothAbsInf

/-! ### Smooth maximum `smoothMaxInf` -/

section SmoothMaxInf

/-- Infinitely differentiable convex smooth maximum
$\mathcal{M}(x, y) = \frac{x + y + \theta(x - y)}{2}$. -/
noncomputable def smoothMaxInf (x y : ℝ) : ℝ :=
  (x + y + smoothAbsInf (x - y)) / 2

/-- Definitional unfolding of `Papers.arxiv_2303_06265.smoothMaxInf`. -/
theorem smoothMaxInf_def (x y : ℝ) :
    smoothMaxInf x y = (x + y + smoothAbsInf (x - y)) / 2 := by
  rw [smoothMaxInf]

/-- `Papers.arxiv_2303_06265.smoothMaxInf` is infinitely differentiable on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_smoothMaxInf :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ smoothMaxInf p.1 p.2) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ p.1 + p.2) :=
    contDiff_fst.add contDiff_snd
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ smoothAbsInf (p.1 - p.2)) :=
    contDiff_smoothAbsInf.comp (contDiff_fst.sub contDiff_snd)
  exact (h1.add h2).div_const 2

/-- `Papers.arxiv_2303_06265.smoothMaxInf` is symmetric in its two arguments. -/
theorem smoothMaxInf_comm (x y : ℝ) : smoothMaxInf x y = smoothMaxInf y x := by
  rw [smoothMaxInf_def, smoothMaxInf_def, ← smoothAbsInf_neg (x - y), neg_sub, add_comm x y]

/-- `Papers.arxiv_2303_06265.smoothMaxInf` is jointly convex on $\mathbb{R} \times \mathbb{R}$. -/
theorem convexOn_smoothMaxInf :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ smoothMaxInf p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hconv := convexOn_smoothAbsInf.2 (Set.mem_univ (p.1 - p.2)) (Set.mem_univ (q.1 - q.2))
    ha hb hab
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    smoothMaxInf_def] at hconv ⊢
  rw [show a * p.1 + b * q.1 - (a * p.2 + b * q.2) = a * (p.1 - p.2) + b * (q.1 - q.2) by ring]
  linarith

/-- `Papers.arxiv_2303_06265.smoothMaxInf x y = max x y` whenever `1 ≤ |x - y|`. -/
theorem smoothMaxInf_eq_max_of_le_abs {x y : ℝ} (h : 1 ≤ |x - y|) :
    smoothMaxInf x y = max x y := by
  rw [smoothMaxInf_def, smoothAbsInf_eq_abs_iff.mpr h, max_def]
  split_ifs with hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hxy))]; ring

/-- `Papers.arxiv_2303_06265.smoothMaxInf x y = x` whenever `y + 1 ≤ x`. -/
theorem smoothMaxInf_eq_left_of_le {x y : ℝ} (h : y + 1 ≤ x) :
    smoothMaxInf x y = x := by
  have habs : 1 ≤ |x - y| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [smoothMaxInf_eq_max_of_le_abs habs, max_eq_left (by linarith)]

/-- `Papers.arxiv_2303_06265.smoothMaxInf x y = y` whenever `x + 1 ≤ y`. -/
theorem smoothMaxInf_eq_right_of_le {x y : ℝ} (h : x + 1 ≤ y) :
    smoothMaxInf x y = y := by
  rw [smoothMaxInf_comm, smoothMaxInf_eq_left_of_le h]

/-- `max x y ≤ Papers.arxiv_2303_06265.smoothMaxInf x y` for all $x, y \in \mathbb{R}$. -/
theorem max_le_smoothMaxInf (x y : ℝ) : max x y ≤ smoothMaxInf x y := by
  have h := abs_le_smoothAbsInf (x - y)
  rw [smoothMaxInf_def, max_le_iff]
  constructor
  · linarith [le_abs_self (x - y)]
  · linarith [neg_le_abs (x - y)]

/-- Partial derivative of `Papers.arxiv_2303_06265.smoothMaxInf` with respect to its first
argument. -/
theorem hasDerivAt_smoothMaxInf_left (x y : ℝ) :
    HasDerivAt (fun t ↦ smoothMaxInf t y) ((1 + smoothAbsInfDeriv (x - y)) / 2) x := by
  have h1 : HasDerivAt (fun t ↦ t + y) 1 x := (hasDerivAt_id x).add_const y
  have hsub : HasDerivAt (fun t ↦ t - y) 1 x := (hasDerivAt_id x).sub_const y
  have h2 : HasDerivAt (fun t ↦ smoothAbsInf (t - y)) (smoothAbsInfDeriv (x - y)) x := by
    simpa [Function.comp_def, mul_one] using (hasDerivAt_smoothAbsInf (x - y)).comp x hsub
  exact (h1.fun_add h2).div_const 2

/-- Partial derivative of `Papers.arxiv_2303_06265.smoothMaxInf` with respect to its second
argument. -/
theorem hasDerivAt_smoothMaxInf_right (x y : ℝ) :
    HasDerivAt (fun t ↦ smoothMaxInf x t) ((1 - smoothAbsInfDeriv (x - y)) / 2) y := by
  have h1 : HasDerivAt (fun t ↦ x + t) 1 y := (hasDerivAt_id y).const_add x
  have hsub : HasDerivAt (fun t ↦ x - t) (-1) y := (hasDerivAt_id y).const_sub x
  have h2 : HasDerivAt (fun t ↦ smoothAbsInf (x - t)) (-smoothAbsInfDeriv (x - y)) y := by
    simpa [Function.comp_def, mul_neg, mul_one] using
      (hasDerivAt_smoothAbsInf (x - y)).comp y hsub
  have h3 := (h1.fun_add h2).div_const 2
  rwa [← sub_eq_add_neg] at h3

/-- `Papers.arxiv_2303_06265.smoothMaxInf` is coordinatewise non-decreasing. -/
theorem smoothMaxInf_le_smoothMaxInf {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    smoothMaxInf x₁ y₁ ≤ smoothMaxInf x₂ y₂ := by
  have hmonoL : Monotone (fun x ↦ smoothMaxInf x y₁) :=
    monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_smoothMaxInf_left x y₁).differentiableAt)
      fun x ↦ by
        rw [(hasDerivAt_smoothMaxInf_left x y₁).deriv]
        linarith [(abs_le.mp (abs_smoothAbsInfDeriv_le_one (x - y₁))).1]
  have hmonoR : Monotone (fun y ↦ smoothMaxInf x₂ y) :=
    monotone_of_deriv_nonneg (fun y ↦ (hasDerivAt_smoothMaxInf_right x₂ y).differentiableAt)
      fun y ↦ by
        rw [(hasDerivAt_smoothMaxInf_right x₂ y).deriv]
        linarith [(abs_le.mp (abs_smoothAbsInfDeriv_le_one (x₂ - y))).2]
  exact (hmonoL hx).trans (hmonoR hy)

/-- Fréchet derivative of `Papers.arxiv_2303_06265.smoothMaxInf` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem hasFDerivAt_smoothMaxInf (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ smoothMaxInf q.1 q.2)
      (((1 + smoothAbsInfDeriv (p.1 - p.2)) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 - smoothAbsInfDeriv (p.1 - p.2)) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have habs : HasFDerivAt (fun q : ℝ × ℝ ↦ smoothAbsInf (q.1 - q.2))
      (smoothAbsInfDeriv (p.1 - p.2) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have hcomp := (hasDerivAt_smoothAbsInf (p.1 - p.2)).hasFDerivAt.comp p (hfst.fun_sub hsnd)
    have hlin :
        (ContinuousLinearMap.toSpanSingleton ℝ (smoothAbsInfDeriv (p.1 - p.2))).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) =
        smoothAbsInfDeriv (p.1 - p.2) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      refine ContinuousLinearMap.ext fun q ↦ ?_
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_sub,
        Pi.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply]
      ring
    simpa [Function.comp_def, hlin] using hcomp
  have hsum := ((hfst.fun_add hsnd).fun_add habs).fun_const_smul (1 / 2 : ℝ)
  have hlin2 :
      (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ +
        smoothAbsInfDeriv (p.1 - p.2) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) =
      ((1 + smoothAbsInfDeriv (p.1 - p.2)) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 - smoothAbsInfDeriv (p.1 - p.2)) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    refine ContinuousLinearMap.ext fun q ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  have hfun : (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) • (q.1 + q.2 + smoothAbsInf (q.1 - q.2))) =
      fun q : ℝ × ℝ ↦ smoothMaxInf q.1 q.2 := by
    ext q
    simp [smoothMaxInf_def, div_eq_inv_mul]
  rwa [hfun, hlin2] at hsum

end SmoothMaxInf

/-! ### Composition with convex and regular functions -/

section SmoothMaxInfComp

/-- Composition of `Papers.arxiv_2303_06265.smoothMaxInf` with two convex functions on a convex
set is convex. -/
theorem convexOn_smoothMaxInf_comp {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {U : Set E} {u v : E → ℝ} (hu : ConvexOn ℝ U u) (hv : ConvexOn ℝ U v) :
    ConvexOn ℝ U (fun x ↦ smoothMaxInf (u x) (v x)) := by
  refine ⟨hu.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle : smoothMaxInf (u (a • x + b • y)) (v (a • x + b • y)) ≤
      smoothMaxInf (a * u x + b * u y) (a * v x + b * v y) :=
    smoothMaxInf_le_smoothMaxInf (hu.2 hx hy ha hb hab) (hv.2 hx hy ha hb hab)
  have hconv := convexOn_smoothMaxInf.2 (Set.mem_univ (u x, v x)) (Set.mem_univ (u y, v y))
    ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv
  exact hle.trans hconv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Composition of `Papers.arxiv_2303_06265.smoothMaxInf` preserves $C^k$ regularity on a set
$U$ for all $k \in \mathbb{N} \cup \{\infty\}$. -/
theorem contDiffOn_smoothMaxInf_comp {k : ℕ∞} {U : Set E} {u v : E → ℝ}
    (hu : ContDiffOn ℝ k u U) (hv : ContDiffOn ℝ k v U) :
    ContDiffOn ℝ k (fun x ↦ smoothMaxInf (u x) (v x)) U := by
  have hM : ContDiff ℝ k (fun p : ℝ × ℝ ↦ smoothMaxInf p.1 p.2) :=
    contDiff_smoothMaxInf.of_le (WithTop.coe_le_coe.mpr le_top)
  exact hM.comp_contDiffOn (hu.prodMk hv)

/-- Chain rule for `z ↦ Papers.arxiv_2303_06265.smoothMaxInf (u z) (v z)` on a real normed
space. -/
theorem hasFDerivAt_smoothMaxInf_comp {u v : E → ℝ} {du dv : E →L[ℝ] ℝ} {x : E}
    (hu : HasFDerivAt u du x) (hv : HasFDerivAt v dv x) :
    HasFDerivAt (fun z ↦ smoothMaxInf (u z) (v z))
      (((1 + smoothAbsInfDeriv (u x - v x)) / 2) • du +
        ((1 - smoothAbsInfDeriv (u x - v x)) / 2) • dv) x := by
  have hcomp := (hasFDerivAt_smoothMaxInf (u x, v x)).comp x (hu.prodMk hv)
  have hlin :
      (((1 + smoothAbsInfDeriv (u x - v x)) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((1 - smoothAbsInfDeriv (u x - v x)) / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (du.prod dv) =
      ((1 + smoothAbsInfDeriv (u x - v x)) / 2) • du +
        ((1 - smoothAbsInfDeriv (u x - v x)) / 2) • dv := by
    ext w
    simp
  simpa [Function.comp_def, hlin] using hcomp

/-- Explicit Fréchet derivative formula for
`z ↦ Papers.arxiv_2303_06265.smoothMaxInf (u z) (v z)` at a point where both `u` and `v` are
differentiable. -/
theorem fderiv_smoothMaxInf_comp {u v : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (fun z ↦ smoothMaxInf (u z) (v z)) x =
      ((1 + smoothAbsInfDeriv (u x - v x)) / 2) • fderiv ℝ u x +
        ((1 - smoothAbsInfDeriv (u x - v x)) / 2) • fderiv ℝ v x :=
  (hasFDerivAt_smoothMaxInf_comp hu.hasFDerivAt hv.hasFDerivAt).fderiv

/-- On an open ball `Metric.ball x r ⊆ U` in a real normed space, if $u, v \in C^1(U)$ have
Lipschitz Fréchet derivatives on `Metric.ball x r`, then
`z ↦ Papers.arxiv_2303_06265.smoothMaxInf (u z) (v z)` also has a Lipschitz Fréchet derivative
on `Metric.ball x r`. -/
theorem lipschitzOnWith_fderiv_smoothMaxInf_comp_ball
    {U : Set E} {u v : E → ℝ} {x : E} {r : ℝ} {Lu Lv : ℝ≥0}
    (hU : IsOpen U) (hr : 0 < r) (hball : Metric.ball x r ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    (hdu : LipschitzOnWith Lu (fderiv ℝ u) (Metric.ball x r))
    (hdv : LipschitzOnWith Lv (fderiv ℝ v) (Metric.ball x r)) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fderiv ℝ (fun z ↦ smoothMaxInf (u z) (v z))) (Metric.ball x r) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_smoothAbsInfDeriv
  have hdiffU_u : ∀ z ∈ U, DifferentiableAt ℝ u z := fun z hz ↦
    (hu.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have hdiffU_v : ∀ z ∈ U, DifferentiableAt ℝ v z := fun z hz ↦
    (hv.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  set G : ℝ := ‖fderiv ℝ u x‖ + ‖fderiv ℝ v x‖ + ((Lu : ℝ) + (Lv : ℝ)) * r
  have hG_nn : 0 ≤ G := by positivity
  have hG_bound : ∀ z ∈ Metric.ball x r, ‖fderiv ℝ u z - fderiv ℝ v z‖ ≤ G := by
    intro z hz
    have hzx : ‖z - x‖ ≤ r := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hz).le
    have hdu_zx : ‖fderiv ℝ u z - fderiv ℝ u x‖ ≤ (Lu : ℝ) * r :=
      (lipschitzOnWith_iff_norm_sub_le.mp hdu hz hx_mem).trans
        (mul_le_mul_of_nonneg_left hzx Lu.coe_nonneg)
    have hdv_zx : ‖fderiv ℝ v z - fderiv ℝ v x‖ ≤ (Lv : ℝ) * r :=
      (lipschitzOnWith_iff_norm_sub_le.mp hdv hz hx_mem).trans
        (mul_le_mul_of_nonneg_left hzx Lv.coe_nonneg)
    have hnu : ‖fderiv ℝ u z‖ ≤ ‖fderiv ℝ u x‖ + (Lu : ℝ) * r := by
      have htri : ‖fderiv ℝ u z‖ ≤ ‖fderiv ℝ u z - fderiv ℝ u x‖ + ‖fderiv ℝ u x‖ := by
        simpa using norm_add_le (fderiv ℝ u z - fderiv ℝ u x) (fderiv ℝ u x)
      linarith
    have hnv : ‖fderiv ℝ v z‖ ≤ ‖fderiv ℝ v x‖ + (Lv : ℝ) * r := by
      have htri : ‖fderiv ℝ v z‖ ≤ ‖fderiv ℝ v z - fderiv ℝ v x‖ + ‖fderiv ℝ v x‖ := by
        simpa using norm_add_le (fderiv ℝ v z - fderiv ℝ v x) (fderiv ℝ v x)
      linarith
    calc ‖fderiv ℝ u z - fderiv ℝ v z‖
        ≤ ‖fderiv ℝ u z‖ + ‖fderiv ℝ v z‖ := norm_sub_le _ _
      _ ≤ G := by
          dsimp only [G]
          linarith
  set Lr : ℝ := max (Lu : ℝ) (Lv : ℝ) + ((K : ℝ) / 2) * G ^ 2
  have hLr_nn : 0 ≤ Lr := by positivity
  refine ⟨⟨Lr, hLr_nn⟩, lipschitzOnWith_iff_norm_sub_le.mpr fun y hy z hz ↦ ?_⟩
  rw [fderiv_smoothMaxInf_comp (hdiffU_u y (hball hy)) (hdiffU_v y (hball hy)),
    fderiv_smoothMaxInf_comp (hdiffU_u z (hball hz)) (hdiffU_v z (hball hz))]
  set αy : ℝ := (1 + smoothAbsInfDeriv (u y - v y)) / 2
  set βy : ℝ := (1 - smoothAbsInfDeriv (u y - v y)) / 2
  set αz : ℝ := (1 + smoothAbsInfDeriv (u z - v z)) / 2
  set βz : ℝ := (1 - smoothAbsInfDeriv (u z - v z)) / 2
  have hsum_y : αy + βy = 1 := by dsimp only [αy, βy]; ring
  have hsum_z : αz + βz = 1 := by dsimp only [αz, βz]; ring
  have hαy_nn : 0 ≤ αy := by
    dsimp only [αy]
    linarith [(abs_le.mp (abs_smoothAbsInfDeriv_le_one (u y - v y))).1]
  have hβy_nn : 0 ≤ βy := by
    dsimp only [βy]
    linarith [(abs_le.mp (abs_smoothAbsInfDeriv_le_one (u y - v y))).2]
  have hdecomp : (αy • fderiv ℝ u y + βy • fderiv ℝ v y) -
      (αz • fderiv ℝ u z + βz • fderiv ℝ v z) =
      αy • (fderiv ℝ u y - fderiv ℝ u z) + βy • (fderiv ℝ v y - fderiv ℝ v z) +
        (αy - αz) • (fderiv ℝ u z - fderiv ℝ v z) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination (fderiv ℝ v z w) * (hsum_y - hsum_z)
  have hdiff_lip : |(u y - v y) - (u z - v z)| ≤ G * ‖y - z‖ := by
    have hmv := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w ↦ u w - v w) (f' := fun w ↦ fderiv ℝ u w - fderiv ℝ v w) (C := G)
      (fun w hw ↦ ((hdiffU_u w (hball hw)).hasFDerivAt.sub
        (hdiffU_v w (hball hw)).hasFDerivAt).hasFDerivWithinAt)
      hG_bound hz hy
    simpa [Real.norm_eq_abs] using hmv
  have hα_lip : |αy - αz| ≤ ((K : ℝ) / 2) * G * ‖y - z‖ := by
    have hα_sub : αy - αz =
        (smoothAbsInfDeriv (u y - v y) - smoothAbsInfDeriv (u z - v z)) / 2 := by
      dsimp only [αy, αz]; ring
    have hK_sub : |smoothAbsInfDeriv (u y - v y) - smoothAbsInfDeriv (u z - v z)| ≤
        (K : ℝ) * |(u y - v y) - (u z - v z)| := by
      simpa only [Real.dist_eq] using hK.dist_le_mul (u y - v y) (u z - v z)
    rw [hα_sub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : (K : ℝ) * |(u y - v y) - (u z - v z)| ≤ (K : ℝ) * (G * ‖y - z‖) :=
      mul_le_mul_of_nonneg_left hdiff_lip K.coe_nonneg
    linarith
  have hnorm1 : ‖αy • (fderiv ℝ u y - fderiv ℝ u z)‖ ≤ αy * (max (Lu : ℝ) (Lv : ℝ) * ‖y - z‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hαy_nn]
    exact mul_le_mul_of_nonneg_left
      ((lipschitzOnWith_iff_norm_sub_le.mp hdu hy hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left (Lu : ℝ) (Lv : ℝ)) (norm_nonneg _)))
      hαy_nn
  have hnorm2 : ‖βy • (fderiv ℝ v y - fderiv ℝ v z)‖ ≤ βy * (max (Lu : ℝ) (Lv : ℝ) * ‖y - z‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβy_nn]
    exact mul_le_mul_of_nonneg_left
      ((lipschitzOnWith_iff_norm_sub_le.mp hdv hy hz).trans
        (mul_le_mul_of_nonneg_right (le_max_right (Lu : ℝ) (Lv : ℝ)) (norm_nonneg _)))
      hβy_nn
  have hnorm3 : ‖(αy - αz) • (fderiv ℝ u z - fderiv ℝ v z)‖ ≤
      ((K : ℝ) / 2) * G ^ 2 * ‖y - z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul : |αy - αz| * ‖fderiv ℝ u z - fderiv ℝ v z‖ ≤
        (((K : ℝ) / 2) * G * ‖y - z‖) * G :=
      mul_le_mul hα_lip (hG_bound z hz) (norm_nonneg _) (by positivity)
    linarith [show (((K : ℝ) / 2) * G * ‖y - z‖) * G = ((K : ℝ) / 2) * G ^ 2 * ‖y - z‖ by ring]
  have htri : ‖αy • (fderiv ℝ u y - fderiv ℝ u z) + βy • (fderiv ℝ v y - fderiv ℝ v z) +
        (αy - αz) • (fderiv ℝ u z - fderiv ℝ v z)‖ ≤
      ‖αy • (fderiv ℝ u y - fderiv ℝ u z)‖ + ‖βy • (fderiv ℝ v y - fderiv ℝ v z)‖ +
        ‖(αy - αz) • (fderiv ℝ u z - fderiv ℝ v z)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [hdecomp]
  change ‖_‖ ≤ Lr * ‖y - z‖
  dsimp only [Lr]
  linarith [show αy * (max (Lu : ℝ) (Lv : ℝ) * ‖y - z‖) +
      βy * (max (Lu : ℝ) (Lv : ℝ) * ‖y - z‖) = max (Lu : ℝ) (Lv : ℝ) * ‖y - z‖ by
    linear_combination (max (Lu : ℝ) (Lv : ℝ) * ‖y - z‖) * hsum_y]

/-- Preservation of local Lipschitz continuity of the Fréchet derivative ($C^{1,1}_{\mathrm{loc}}$)
under composition with `Papers.arxiv_2303_06265.smoothMaxInf` on an open subset of a real normed
space. -/
theorem exists_lipschitzOnWith_fderiv_smoothMaxInf_comp
    {U : Set E} {u v : E → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U)
    (hdu : ∀ x ∈ U, ∃ r > 0, Metric.ball x r ⊆ U ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ u) (Metric.ball x r))
    (hdv : ∀ x ∈ U, ∃ r > 0, Metric.ball x r ⊆ U ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ v) (Metric.ball x r)) :
    ∀ x ∈ U, ∃ r > 0, Metric.ball x r ⊆ U ∧
      ∃ L : ℝ≥0, LipschitzOnWith L
        (fderiv ℝ (fun z ↦ smoothMaxInf (u z) (v z))) (Metric.ball x r) := by
  intro x hx
  obtain ⟨r₁, hr₁, hball₁, L₁, hL₁⟩ := hdu x hx
  obtain ⟨r₂, hr₂, hball₂, L₂, hL₂⟩ := hdv x hx
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hsub₁ : Metric.ball x r ⊆ Metric.ball x r₁ := Metric.ball_subset_ball (min_le_left r₁ r₂)
  have hsub₂ : Metric.ball x r ⊆ Metric.ball x r₂ := Metric.ball_subset_ball (min_le_right r₁ r₂)
  obtain ⟨L, hL⟩ := lipschitzOnWith_fderiv_smoothMaxInf_comp_ball hU hr (hsub₁.trans hball₁)
    hu hv (hL₁.mono hsub₁) (hL₂.mono hsub₂)
  exact ⟨r, hr, hsub₁.trans hball₁, L, hL⟩

end SmoothMaxInfComp

end Papers.arxiv_2303_06265
