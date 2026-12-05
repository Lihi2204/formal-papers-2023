module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo,
   Seok-Bae Yun, "Mathematical modeling of trend cycle: Fad, Fashion and Classic",
   arXiv:2304.10225 (v1), https://arxiv.org/abs/2304.10225. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Adoption, Pre-Transition Rejection, and Transition Matching Rates

This module formalizes the sigmoid adoption rate $\alpha$, pre-transition sigmoid rejection rate
$\beta_{\mathrm{pre}}$, and post-transition power-law matching constant $C_*$ from Section 2 of
Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo, and Seok-Bae Yun, *"Mathematical modeling of trend cycle:
Fad, Fashion and Classic"* (`arXiv:2304.10225v1`), together with their positivity, upper bounds,
midpoint evaluations, strict monotonicity, $C^\infty$ smoothness, pointwise derivatives, and
continuity matching identities at the transition peak.

## Main declarations

- `Papers.arxiv_2304_10225.adoptionRate`: sigmoid trend-adoption rate
  $\alpha(x) = m_1 / (1 + \exp(-m_2 (x - \ell_\alpha)))$.
- `Papers.arxiv_2304_10225.preRejectionRate`: pre-transition sigmoid trend-rejection rate
  $\beta_{\mathrm{pre}}(x) = m_3 / (1 + \exp(-m_4 (x - \ell_\beta)))$.
- `Papers.arxiv_2304_10225.transitionConst`: post-transition power-law matching constant
  $C_* = \beta_{\mathrm{pre}}(x_*) x_*^{-p}$.

## Source correspondence

- Source file: `fashion_modelling_mono_-_20230201.tex`
  (`arXiv:2304.10225v1`), Section 2:
  - `\label{sum}` and `\label{a mono}`: `adoptionRate`, `adoptionRate_pos`, `adoptionRate_lt`,
    `adoptionRate_self`, `strictMono_adoptionRate`, `contDiff_adoptionRate`,
    `hasDerivAt_adoptionRate`.
  - `\label{b mono}` (pre-transition branch and matching constant): `preRejectionRate`,
    `transitionConst`, `transitionConst_pos`, `transitionConst_lt_of_le_one`,
    `transitionConst_mul_rpow`, `transitionConst_mul_rpow_add_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_10225

private lemma one_lt_one_add_exp (z : ℝ) : 1 < 1 + Real.exp z := by
  linarith [Real.exp_pos z]

private lemma one_add_exp_pos (z : ℝ) : 0 < 1 + Real.exp z := by
  linarith [Real.exp_pos z]

/-- Sigmoid adoption rate $\alpha(x) = m_1 / (1 + \exp(-m_2 (x - \ell_\alpha)))$ with maximum
intensity $m_1$, transition sharpness $m_2$, and adoption delay $\ell_\alpha$. -/
def adoptionRate (m₁ m₂ ℓα x : ℝ) : ℝ :=
  m₁ / (1 + Real.exp (-m₂ * (x - ℓα)))

theorem adoptionRate_def (m₁ m₂ ℓα : ℝ) :
    adoptionRate m₁ m₂ ℓα = fun x ↦ m₁ / (1 + Real.exp (-m₂ * (x - ℓα))) := rfl

@[grind =] theorem adoptionRate_apply (m₁ m₂ ℓα x : ℝ) :
    adoptionRate m₁ m₂ ℓα x = m₁ / (1 + Real.exp (-m₂ * (x - ℓα))) := rfl

/-- Strict positivity of `adoptionRate` when $0 < m_1$. -/
theorem adoptionRate_pos {m₁ m₂ ℓα x : ℝ} (hm₁ : 0 < m₁) :
    0 < adoptionRate m₁ m₂ ℓα x :=
  div_pos hm₁ (one_add_exp_pos _)

/-- Nonnegativity of `adoptionRate` when $0 \le m_1$. -/
theorem adoptionRate_nonneg {m₁ m₂ ℓα x : ℝ} (hm₁ : 0 ≤ m₁) :
    0 ≤ adoptionRate m₁ m₂ ℓα x :=
  div_nonneg hm₁ (one_add_exp_pos _).le

/-- Strict upper bound `adoptionRate m₁ m₂ ℓα x < m₁` when $0 < m_1$. -/
theorem adoptionRate_lt {m₁ m₂ ℓα x : ℝ} (hm₁ : 0 < m₁) :
    adoptionRate m₁ m₂ ℓα x < m₁ :=
  div_lt_self hm₁ (one_lt_one_add_exp _)

/-- Non-strict upper bound `adoptionRate m₁ m₂ ℓα x ≤ m₁` when $0 \le m_1$. -/
theorem adoptionRate_le {m₁ m₂ ℓα x : ℝ} (hm₁ : 0 ≤ m₁) :
    adoptionRate m₁ m₂ ℓα x ≤ m₁ :=
  div_le_self hm₁ (one_lt_one_add_exp _).le

/-- At the midpoint threshold $x = \ell_\alpha$, `adoptionRate` equals $m_1 / 2$. -/
@[simp, grind =] theorem adoptionRate_self (m₁ m₂ ℓα : ℝ) :
    adoptionRate m₁ m₂ ℓα ℓα = m₁ / 2 := by
  rw [adoptionRate_apply]
  simp only [sub_self, mul_zero, Real.exp_zero]
  ring

/-- Strict monotonicity of `adoptionRate m₁ m₂ ℓα` when $0 < m_1$ and $0 < m_2$. -/
theorem strictMono_adoptionRate {m₁ m₂ ℓα : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    StrictMono (adoptionRate m₁ m₂ ℓα) := by
  intro x y hxy
  rw [adoptionRate_apply, adoptionRate_apply]
  have hexp : Real.exp (-m₂ * (y - ℓα)) < Real.exp (-m₂ * (x - ℓα)) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  exact div_lt_div_of_pos_left hm₁ (one_add_exp_pos _) (by linarith)

/-- Monotonicity of `adoptionRate m₁ m₂ ℓα` when $0 \le m_1$ and $0 \le m_2$. -/
theorem monotone_adoptionRate {m₁ m₂ ℓα : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    Monotone (adoptionRate m₁ m₂ ℓα) := by
  intro x y hxy
  rw [adoptionRate_apply, adoptionRate_apply]
  have hexp : Real.exp (-m₂ * (y - ℓα)) ≤ Real.exp (-m₂ * (x - ℓα)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  exact div_le_div_of_nonneg_left hm₁ (one_add_exp_pos _) (by linarith)

/-- Above the delay threshold $\ell_\alpha$, `adoptionRate` exceeds $m_1 / 2$. -/
theorem half_lt_adoptionRate {m₁ m₂ ℓα x : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hx : ℓα < x) :
    m₁ / 2 < adoptionRate m₁ m₂ ℓα x := by
  rw [← adoptionRate_self m₁ m₂ ℓα]
  exact strictMono_adoptionRate hm₁ hm₂ hx

/-- Below the delay threshold $\ell_\alpha$, `adoptionRate` is strictly less than $m_1 / 2$. -/
theorem lt_half_adoptionRate {m₁ m₂ ℓα x : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hx : x < ℓα) :
    adoptionRate m₁ m₂ ℓα x < m₁ / 2 := by
  rw [← adoptionRate_self m₁ m₂ ℓα]
  exact strictMono_adoptionRate hm₁ hm₂ hx

/-- Smoothness ($C^\infty$) of `adoptionRate m₁ m₂ ℓα` on $\mathbb{R}$. -/
theorem contDiff_adoptionRate (m₁ m₂ ℓα : ℝ) :
    ContDiff ℝ ⊤ (adoptionRate m₁ m₂ ℓα) := by
  rw [adoptionRate_def]
  have hlin : ContDiff ℝ ⊤ (fun x : ℝ ↦ -m₂ * (x - ℓα)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact contDiff_const.div (contDiff_const.add (Real.contDiff_exp.comp hlin))
    fun x ↦ (one_add_exp_pos _).ne'

/-- Continuity of `adoptionRate m₁ m₂ ℓα` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_adoptionRate (m₁ m₂ ℓα : ℝ) :
    Continuous (adoptionRate m₁ m₂ ℓα) :=
  (contDiff_adoptionRate m₁ m₂ ℓα).continuous

/-- Explicit pointwise derivative of `adoptionRate m₁ m₂ ℓα` at $x$. -/
theorem hasDerivAt_adoptionRate (m₁ m₂ ℓα x : ℝ) :
    HasDerivAt (adoptionRate m₁ m₂ ℓα)
      (m₁ * m₂ * Real.exp (-m₂ * (x - ℓα)) / (1 + Real.exp (-m₂ * (x - ℓα))) ^ 2) x := by
  rw [adoptionRate_def]
  have hlin : HasDerivAt (fun y : ℝ ↦ -m₂ * (y - ℓα)) (-m₂) x := by
    simpa using ((hasDerivAt_id x).sub_const ℓα).const_mul (-m₂)
  have hden : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-m₂ * (y - ℓα)))
      (Real.exp (-m₂ * (x - ℓα)) * (-m₂)) x := by
    simpa using (hlin.exp).const_add 1
  have hdiv := (hasDerivAt_const x m₁).div hden (one_add_exp_pos _).ne'
  convert hdiv using 1
  ring

/-- Value of `deriv (adoptionRate m₁ m₂ ℓα)` at $x$. -/
theorem deriv_adoptionRate (m₁ m₂ ℓα x : ℝ) :
    deriv (adoptionRate m₁ m₂ ℓα) x =
      m₁ * m₂ * Real.exp (-m₂ * (x - ℓα)) / (1 + Real.exp (-m₂ * (x - ℓα))) ^ 2 :=
  (hasDerivAt_adoptionRate m₁ m₂ ℓα x).deriv

/-- Strict positivity of `deriv (adoptionRate m₁ m₂ ℓα) x` when $0 < m_1$ and $0 < m_2$. -/
theorem deriv_adoptionRate_pos {m₁ m₂ ℓα x : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < deriv (adoptionRate m₁ m₂ ℓα) x := by
  rw [deriv_adoptionRate]
  positivity

/-- Pre-transition sigmoid rejection rate
$\beta_{\mathrm{pre}}(x) = m_3 / (1 + \exp(-m_4 (x - \ell_\beta)))$ with maximum intensity $m_3$,
transition sharpness $m_4$, and rejection delay $\ell_\beta$. -/
def preRejectionRate (m₃ m₄ ℓβ x : ℝ) : ℝ :=
  m₃ / (1 + Real.exp (-m₄ * (x - ℓβ)))

theorem preRejectionRate_def (m₃ m₄ ℓβ : ℝ) :
    preRejectionRate m₃ m₄ ℓβ = fun x ↦ m₃ / (1 + Real.exp (-m₄ * (x - ℓβ))) := rfl

@[grind =] theorem preRejectionRate_apply (m₃ m₄ ℓβ x : ℝ) :
    preRejectionRate m₃ m₄ ℓβ x = m₃ / (1 + Real.exp (-m₄ * (x - ℓβ))) := rfl

/-- Pointwise agreement of `preRejectionRate` with `adoptionRate` under matching parameters. -/
theorem preRejectionRate_eq_adoptionRate (m₃ m₄ ℓβ x : ℝ) :
    preRejectionRate m₃ m₄ ℓβ x = adoptionRate m₃ m₄ ℓβ x := rfl

private lemma preRejectionRate_eq_adoptionRate_fun (m₃ m₄ ℓβ : ℝ) :
    preRejectionRate m₃ m₄ ℓβ = adoptionRate m₃ m₄ ℓβ := rfl

/-- Strict positivity of `preRejectionRate` when $0 < m_3$. -/
theorem preRejectionRate_pos {m₃ m₄ ℓβ x : ℝ} (hm₃ : 0 < m₃) :
    0 < preRejectionRate m₃ m₄ ℓβ x :=
  adoptionRate_pos hm₃

/-- Nonnegativity of `preRejectionRate` when $0 \le m_3$. -/
theorem preRejectionRate_nonneg {m₃ m₄ ℓβ x : ℝ} (hm₃ : 0 ≤ m₃) :
    0 ≤ preRejectionRate m₃ m₄ ℓβ x :=
  adoptionRate_nonneg hm₃

/-- Strict upper bound `preRejectionRate m₃ m₄ ℓβ x < m₃` when $0 < m_3$. -/
theorem preRejectionRate_lt {m₃ m₄ ℓβ x : ℝ} (hm₃ : 0 < m₃) :
    preRejectionRate m₃ m₄ ℓβ x < m₃ :=
  adoptionRate_lt hm₃

/-- Non-strict upper bound `preRejectionRate m₃ m₄ ℓβ x ≤ m₃` when $0 \le m_3$. -/
theorem preRejectionRate_le {m₃ m₄ ℓβ x : ℝ} (hm₃ : 0 ≤ m₃) :
    preRejectionRate m₃ m₄ ℓβ x ≤ m₃ :=
  adoptionRate_le hm₃

/-- At the midpoint threshold $x = \ell_\beta$, `preRejectionRate` equals $m_3 / 2$. -/
@[simp, grind =] theorem preRejectionRate_self (m₃ m₄ ℓβ : ℝ) :
    preRejectionRate m₃ m₄ ℓβ ℓβ = m₃ / 2 :=
  adoptionRate_self m₃ m₄ ℓβ

/-- Strict monotonicity of `preRejectionRate m₃ m₄ ℓβ` when $0 < m_3$ and $0 < m_4$. -/
theorem strictMono_preRejectionRate {m₃ m₄ ℓβ : ℝ} (hm₃ : 0 < m₃) (hm₄ : 0 < m₄) :
    StrictMono (preRejectionRate m₃ m₄ ℓβ) :=
  strictMono_adoptionRate hm₃ hm₄

/-- Monotonicity of `preRejectionRate m₃ m₄ ℓβ` when $0 \le m_3$ and $0 \le m_4$. -/
theorem monotone_preRejectionRate {m₃ m₄ ℓβ : ℝ} (hm₃ : 0 ≤ m₃) (hm₄ : 0 ≤ m₄) :
    Monotone (preRejectionRate m₃ m₄ ℓβ) :=
  monotone_adoptionRate hm₃ hm₄

/-- Above the delay threshold $\ell_\beta$, `preRejectionRate` exceeds $m_3 / 2$. -/
theorem half_lt_preRejectionRate {m₃ m₄ ℓβ x : ℝ} (hm₃ : 0 < m₃) (hm₄ : 0 < m₄) (hx : ℓβ < x) :
    m₃ / 2 < preRejectionRate m₃ m₄ ℓβ x :=
  half_lt_adoptionRate hm₃ hm₄ hx

/-- Below the delay threshold $\ell_\beta$, `preRejectionRate` is strictly less than $m_3 / 2$. -/
theorem lt_half_preRejectionRate {m₃ m₄ ℓβ x : ℝ} (hm₃ : 0 < m₃) (hm₄ : 0 < m₄) (hx : x < ℓβ) :
    preRejectionRate m₃ m₄ ℓβ x < m₃ / 2 :=
  lt_half_adoptionRate hm₃ hm₄ hx

/-- Smoothness ($C^\infty$) of `preRejectionRate m₃ m₄ ℓβ` on $\mathbb{R}$. -/
theorem contDiff_preRejectionRate (m₃ m₄ ℓβ : ℝ) :
    ContDiff ℝ ⊤ (preRejectionRate m₃ m₄ ℓβ) := by
  rw [preRejectionRate_eq_adoptionRate_fun]
  exact contDiff_adoptionRate m₃ m₄ ℓβ

/-- Continuity of `preRejectionRate m₃ m₄ ℓβ` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_preRejectionRate (m₃ m₄ ℓβ : ℝ) :
    Continuous (preRejectionRate m₃ m₄ ℓβ) := by
  rw [preRejectionRate_eq_adoptionRate_fun]
  exact continuous_adoptionRate m₃ m₄ ℓβ

/-- Explicit pointwise derivative of `preRejectionRate m₃ m₄ ℓβ` at $x$. -/
theorem hasDerivAt_preRejectionRate (m₃ m₄ ℓβ x : ℝ) :
    HasDerivAt (preRejectionRate m₃ m₄ ℓβ)
      (m₃ * m₄ * Real.exp (-m₄ * (x - ℓβ)) / (1 + Real.exp (-m₄ * (x - ℓβ))) ^ 2) x := by
  rw [preRejectionRate_eq_adoptionRate_fun]
  exact hasDerivAt_adoptionRate m₃ m₄ ℓβ x

/-- Value of `deriv (preRejectionRate m₃ m₄ ℓβ)` at $x$. -/
theorem deriv_preRejectionRate (m₃ m₄ ℓβ x : ℝ) :
    deriv (preRejectionRate m₃ m₄ ℓβ) x =
      m₃ * m₄ * Real.exp (-m₄ * (x - ℓβ)) / (1 + Real.exp (-m₄ * (x - ℓβ))) ^ 2 :=
  (hasDerivAt_preRejectionRate m₃ m₄ ℓβ x).deriv

/-- Post-transition power-law matching constant
$C_* = \beta_{\mathrm{pre}}(x_*) \cdot x_*^{-p}$ ensuring continuity of the rejection rate across
the peak transition level $x_* = I(t_*) / N$. -/
def transitionConst (m₃ m₄ ℓβ p xStar : ℝ) : ℝ :=
  preRejectionRate m₃ m₄ ℓβ xStar * xStar ^ (-p)

theorem transitionConst_def (m₃ m₄ ℓβ p : ℝ) :
    transitionConst m₃ m₄ ℓβ p = fun xStar ↦ preRejectionRate m₃ m₄ ℓβ xStar * xStar ^ (-p) := rfl

@[grind =] theorem transitionConst_apply (m₃ m₄ ℓβ p xStar : ℝ) :
    transitionConst m₃ m₄ ℓβ p xStar = preRejectionRate m₃ m₄ ℓβ xStar * xStar ^ (-p) := rfl

/-- Strict positivity of `transitionConst` when $0 < m_3$ and $0 < x_*$. -/
theorem transitionConst_pos {m₃ m₄ ℓβ p xStar : ℝ} (hm₃ : 0 < m₃) (hx : 0 < xStar) :
    0 < transitionConst m₃ m₄ ℓβ p xStar :=
  mul_pos (preRejectionRate_pos hm₃) (Real.rpow_pos_of_pos hx (-p))

/-- Nonnegativity of `transitionConst` when $0 \le m_3$ and $0 \le x_*$. -/
theorem transitionConst_nonneg {m₃ m₄ ℓβ p xStar : ℝ} (hm₃ : 0 ≤ m₃) (hx : 0 ≤ xStar) :
    0 ≤ transitionConst m₃ m₄ ℓβ p xStar :=
  mul_nonneg (preRejectionRate_nonneg hm₃) (Real.rpow_nonneg hx (-p))

/-- When $0 < m_3$, $p \le 0$, and $0 < x_* \le 1$, the transition constant satisfies
$C_* < m_3$. -/
theorem transitionConst_lt_of_le_one {m₃ m₄ ℓβ p xStar : ℝ}
    (hm₃ : 0 < m₃) (hp : p ≤ 0) (hx0 : 0 < xStar) (hx1 : xStar ≤ 1) :
    transitionConst m₃ m₄ ℓβ p xStar < m₃ := by
  rw [transitionConst_apply]
  have hrpow : xStar ^ (-p) ≤ 1 := Real.rpow_le_one hx0.le hx1 (neg_nonneg.mpr hp)
  have hpre_pos : 0 < preRejectionRate m₃ m₄ ℓβ xStar := preRejectionRate_pos hm₃
  have hpre_lt : preRejectionRate m₃ m₄ ℓβ xStar < m₃ := preRejectionRate_lt hm₃
  calc
    preRejectionRate m₃ m₄ ℓβ xStar * xStar ^ (-p)
      ≤ preRejectionRate m₃ m₄ ℓβ xStar * 1 :=
        mul_le_mul_of_nonneg_left hrpow hpre_pos.le
    _ = preRejectionRate m₃ m₄ ℓβ xStar := mul_one _
    _ < m₃ := hpre_lt

/-- Strict bound $C_* < m_3$ for $p < 0$ and $0 < x_* \le 1$. -/
theorem transitionConst_lt_of_p_neg {m₃ m₄ ℓβ p xStar : ℝ}
    (hm₃ : 0 < m₃) (hp : p < 0) (hx0 : 0 < xStar) (hx1 : xStar ≤ 1) :
    transitionConst m₃ m₄ ℓβ p xStar < m₃ :=
  transitionConst_lt_of_le_one hm₃ hp.le hx0 hx1

/-- Non-strict bound $C_* \le m_3$ when $0 \le m_3$, $p \le 0$, and $0 \le x_* \le 1$. -/
theorem transitionConst_le_of_le_one {m₃ m₄ ℓβ p xStar : ℝ}
    (hm₃ : 0 ≤ m₃) (hp : p ≤ 0) (hx0 : 0 ≤ xStar) (hx1 : xStar ≤ 1) :
    transitionConst m₃ m₄ ℓβ p xStar ≤ m₃ := by
  rw [transitionConst_apply]
  have hrpow : xStar ^ (-p) ≤ 1 := Real.rpow_le_one hx0 hx1 (neg_nonneg.mpr hp)
  calc
    preRejectionRate m₃ m₄ ℓβ xStar * xStar ^ (-p)
      ≤ preRejectionRate m₃ m₄ ℓβ xStar * 1 :=
        mul_le_mul_of_nonneg_left hrpow (preRejectionRate_nonneg hm₃)
    _ = preRejectionRate m₃ m₄ ℓβ xStar := mul_one _
    _ ≤ m₃ := preRejectionRate_le hm₃

/-- Matching identity $C_* \cdot x_*^p = \beta_{\mathrm{pre}}(x_*)$ for $0 < x_*$. -/
theorem transitionConst_mul_rpow {m₃ m₄ ℓβ p xStar : ℝ} (hx : 0 < xStar) :
    transitionConst m₃ m₄ ℓβ p xStar * xStar ^ p = preRejectionRate m₃ m₄ ℓβ xStar := by
  rw [transitionConst_apply, mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Flux matching identity $C_* \cdot x_*^{p + 1} = \beta_{\mathrm{pre}}(x_*) \cdot x_*$ for
$0 < x_*$. -/
theorem transitionConst_mul_rpow_add_one {m₃ m₄ ℓβ p xStar : ℝ} (hx : 0 < xStar) :
    transitionConst m₃ m₄ ℓβ p xStar * xStar ^ (p + 1) =
      preRejectionRate m₃ m₄ ℓβ xStar * xStar := by
  rw [Real.rpow_add hx p 1, Real.rpow_one, ← mul_assoc, transitionConst_mul_rpow hx]

/-- For $p = 0$, the transition constant $C_*$ equals `preRejectionRate m₃ m₄ ℓβ xStar`. -/
@[simp, grind =] theorem transitionConst_zero_p (m₃ m₄ ℓβ xStar : ℝ) :
    transitionConst m₃ m₄ ℓβ 0 xStar = preRejectionRate m₃ m₄ ℓβ xStar := by
  rw [transitionConst_apply, neg_zero, Real.rpow_zero, mul_one]

end Papers.arxiv_2304_10225
