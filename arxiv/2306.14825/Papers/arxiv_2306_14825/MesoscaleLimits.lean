module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. M. Schütz, "Mesoscale mode coupling
   theory for the weakly asymmetric simple exclusion process", arXiv:2306.14825 (v1),
   https://arxiv.org/abs/2306.14825v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14825.ScalingVariables
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mesoscale Limit Functions and Proposition 1

This module formalizes the mesoscopic limit functions of the rescaled dynamical structure
function and memory integral together with Proposition 1 in Section 4.2 of Schütz
(`arXiv:2306.14825v1`):

- Limiting functions $\tilde{s}^\ast$, $\check{s}^\ast$, $\tilde{s}^\diamond$, $\tilde{m}_0$,
  $\tilde{m}^\ast$, $\check{m}^\ast$, the literal printed 9-branch formula
  `mTildeDiamondPrinted`, and the repaired 9-branch formula `mTildeDiamond`.
- Branch evaluation lemmas for `sTildeDiamond` and `mTildeDiamond` across all regimes, plus
  agreement lemmas `mTildeDiamond_eq_printed_of_ge` and `mTildeDiamond_eq_printed_of_z_eq`.
- Exact fixed-$\varepsilon$ substitution identity `rpow_mul_sTildeEps_eq` and Proposition 1
  (`prop_1` and its $\varepsilon$-independent specialization `prop_1_const`):
  $\varepsilon^{\mathring{\theta} - \chi} \tilde{s}_\varepsilon(x, y) \to \tilde{s}^\diamond(x, y)$
  as $\varepsilon \to 0^+$.

## Main declarations

- `Papers.arxiv_2306_14825.sTildeStar`, `Papers.arxiv_2306_14825.sCheckStar`,
  `Papers.arxiv_2306_14825.sTildeDiamond`
- `Papers.arxiv_2306_14825.mTildeZero`, `Papers.arxiv_2306_14825.mTildeStar`,
  `Papers.arxiv_2306_14825.mCheckStar`,
  `Papers.arxiv_2306_14825.mTildeDiamondPrinted`,
  `Papers.arxiv_2306_14825.mTildeDiamond`
- `Papers.arxiv_2306_14825.rpow_mul_sTildeEps_eq`,
  `Papers.arxiv_2306_14825.prop_1`, `Papers.arxiv_2306_14825.prop_1_const`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- `\label{tspm}`, `\label{Prop:1}`: `sTildeStar`,
  `sCheckStar`, `sTildeDiamond`, `prop_1`
- `\label{tm0}`, `\label{mbull}`:
  `mTildeZero`, `mTildeStar`, `mCheckStar`, `mTildeDiamondPrinted`, `mTildeDiamond`

## Formalization Notes

- In `\label{mbull}`, for $\chi < \mathring{\chi}$, the literal printed
  branch selection (`mTildeDiamondPrinted`) compares $\chi_1$ vs $\chi_2$ instead of the scaled
  exponents $(\chi_1 - \chi)/z_1$ vs $(\chi_2 - \chi)/z_2$ (`mTildeDiamond`); the convergence and
  disproof are proved in `Papers.arxiv_2306_14825.MesoscaleMemoryLimits`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Limiting auxiliary functions -/

section LimitingDefinitions

/-- Limiting Laplace-rescaled function `\label{tspm}`:
$\tilde{s}^\ast(x, y) = \int_0^\infty e^{-\tau} s((x\tau)^{1/z_1}, (y\tau)^{1/z_2})\,d\tau$. -/
def sTildeStar (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * s ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂))

/-- Definitional expansion of `sTildeStar`. -/
theorem sTildeStar_def (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) :
    sTildeStar z₁ z₂ s x y =
      ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * s ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂)) := by
  rfl

/-- Unweighted time-integral scaling function `\label{cspm}`:
$\check{s}^\ast(x, y) = \int_0^\infty s((x\tau)^{1/z_1}, (y\tau)^{1/z_2})\,d\tau$. -/
def sCheckStar (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), s ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂))

/-- Definitional expansion of `sCheckStar`. -/
theorem sCheckStar_def (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) :
    sCheckStar z₁ z₂ s x y =
      ∫ τ in Set.Ioi (0 : ℝ), s ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂)) := by
  rfl

/-- Mesoscopic limit function $\tilde{s}^\diamond(x, y)$ across the regimes
$\chi < \mathring{\chi}$, $\chi = \mathring{\chi}$, and $\chi > \mathring{\chi}$. -/
def sTildeDiamond (χ χ₁ χ₂ z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if χ < chiRing χ₁ χ₂ then 1
  else if χ = chiRing χ₁ χ₂ then
    if χ₁ < χ₂ then sTildeStar z₁ z₂ s x 0
    else if χ₁ = χ₂ then sTildeStar z₁ z₂ s x y
    else sTildeStar z₁ z₂ s 0 y
  else
    if χ₁ < χ₂ then sCheckStar z₁ z₂ s x 0
    else if χ₁ = χ₂ then sCheckStar z₁ z₂ s x y
    else sCheckStar z₁ z₂ s 0 y

/-- Definitional expansion of `sTildeDiamond`. -/
theorem sTildeDiamond_def (χ χ₁ χ₂ z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) :
    sTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y =
      if χ < chiRing χ₁ χ₂ then 1
      else if χ = chiRing χ₁ χ₂ then
        if χ₁ < χ₂ then sTildeStar z₁ z₂ s x 0
        else if χ₁ = χ₂ then sTildeStar z₁ z₂ s x y
        else sTildeStar z₁ z₂ s 0 y
      else
        if χ₁ < χ₂ then sCheckStar z₁ z₂ s x 0
        else if χ₁ = χ₂ then sCheckStar z₁ z₂ s x y
        else sCheckStar z₁ z₂ s 0 y := by
  rfl

/-- Branch evaluation of `sTildeDiamond` when $\chi < \mathring{\chi}$. -/
theorem sTildeDiamond_lt {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : χ < chiRing χ₁ χ₂) :
    sTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = 1 := by
  rw [sTildeDiamond_def]
  split_ifs
  rfl

/-- Branch evaluation of `sTildeDiamond` when $\chi = \mathring{\chi}$ and $\chi_1 < \chi_2$. -/
theorem sTildeDiamond_eq_lt {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : χ = chiRing χ₁ χ₂) (h12 : χ₁ < χ₂) :
    sTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = sTildeStar z₁ z₂ s x 0 := by
  rw [sTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Branch evaluation of `sTildeDiamond` when $\chi = \mathring{\chi}$ and $\chi_1 = \chi_2$. -/
theorem sTildeDiamond_eq_eq {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : χ = chiRing χ₁ χ₂) (h12 : χ₁ = χ₂) :
    sTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = sTildeStar z₁ z₂ s x y := by
  rw [sTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Branch evaluation of `sTildeDiamond` when $\chi = \mathring{\chi}$ and $\chi_2 < \chi_1$. -/
theorem sTildeDiamond_eq_gt {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : χ = chiRing χ₁ χ₂) (h12 : χ₂ < χ₁) :
    sTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = sTildeStar z₁ z₂ s 0 y := by
  rw [sTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Branch evaluation of `sTildeDiamond` when $\chi > \mathring{\chi}$ and $\chi_1 < \chi_2$. -/
theorem sTildeDiamond_gt_lt {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : chiRing χ₁ χ₂ < χ) (h12 : χ₁ < χ₂) :
    sTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = sCheckStar z₁ z₂ s x 0 := by
  rw [sTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Branch evaluation of `sTildeDiamond` when $\chi > \mathring{\chi}$ and $\chi_1 = \chi_2$. -/
theorem sTildeDiamond_gt_eq {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : chiRing χ₁ χ₂ < χ) (h12 : χ₁ = χ₂) :
    sTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = sCheckStar z₁ z₂ s x y := by
  rw [sTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Branch evaluation of `sTildeDiamond` when $\chi > \mathring{\chi}$ and $\chi_2 < \chi_1$. -/
theorem sTildeDiamond_gt_gt {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : chiRing χ₁ χ₂ < χ) (h12 : χ₂ < χ₁) :
    sTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = sCheckStar z₁ z₂ s 0 y := by
  rw [sTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Subcritical limiting memory integral `\label{tm0}`:
$\tilde{m}_0(x, y) = \frac{1}{2\pi} \int_0^\infty e^{-\tau} \int_{-\infty}^\infty
s(q(x\tau)^{1/z_1}, q(y\tau)^{1/z_2}) s(-q(x\tau)^{1/z_1}, -q(y\tau)^{1/z_2})\,dq\,d\tau$. -/
def mTildeZero (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) *
      ∫ q : ℝ, s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
        s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂))

/-- Definitional expansion of `mTildeZero`. -/
theorem mTildeZero_def (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) :
    mTildeZero z₁ z₂ s x y =
      (1 / (2 * Real.pi)) *
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) *
          ∫ q : ℝ, s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s (-q * (x * τ) ^ (1 / z₁)) (-q * (y * τ) ^ (1 / z₂)) := by
  rfl

/-- Critical limiting memory integral `\label{tmpm}`:
$\tilde{m}^\ast(x, y) = \frac{1}{2\pi} \int_0^\infty e^{-\tau} \int_{-\infty}^\infty
s(q(x\tau)^{1/z_1}, q(y\tau)^{1/z_2}) s((1-q)(x\tau)^{1/z_1}, (1-q)(y\tau)^{1/z_2})\,dq\,d\tau$.
-/
def mTildeStar (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) *
      ∫ q : ℝ, s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
        s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))

/-- Definitional expansion of `mTildeStar`. -/
theorem mTildeStar_def (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) :
    mTildeStar z₁ z₂ s x y =
      (1 / (2 * Real.pi)) *
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) *
          ∫ q : ℝ, s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)) := by
  rfl

/-- Supercritical limiting memory integral `\label{cmpm}`:
$\check{m}^\ast(x, y) = \frac{1}{2\pi} \int_0^\infty \int_{-\infty}^\infty
s(q(x\tau)^{1/z_1}, q(y\tau)^{1/z_2}) s((1-q)(x\tau)^{1/z_1}, (1-q)(y\tau)^{1/z_2})\,dq\,d\tau$.
-/
def mCheckStar (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ τ in Set.Ioi (0 : ℝ),
      ∫ q : ℝ, s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
        s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂))

/-- Definitional expansion of `mCheckStar`. -/
theorem mCheckStar_def (z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) :
    mCheckStar z₁ z₂ s x y =
      (1 / (2 * Real.pi)) *
        ∫ τ in Set.Ioi (0 : ℝ),
          ∫ q : ℝ, s (q * (x * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / z₂)) *
            s ((1 - q) * (x * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / z₂)) := by
  rfl

/-- Literal printed 9-branch formula from `\label{mbull}`, which compares $\chi_1$ vs $\chi_2$
even in the subcritical regime $\chi < \mathring{\chi}$. -/
def mTildeDiamondPrinted (χ χ₁ χ₂ z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if χ < chiRing χ₁ χ₂ then
    if χ₁ < χ₂ then mTildeZero z₁ z₂ s x 0
    else if χ₁ = χ₂ then mTildeZero z₁ z₂ s x y
    else mTildeZero z₁ z₂ s 0 y
  else if χ = chiRing χ₁ χ₂ then
    if χ₁ < χ₂ then mTildeStar z₁ z₂ s x 0
    else if χ₁ = χ₂ then mTildeStar z₁ z₂ s x y
    else mTildeStar z₁ z₂ s 0 y
  else
    if χ₁ < χ₂ then mCheckStar z₁ z₂ s x 0
    else if χ₁ = χ₂ then mCheckStar z₁ z₂ s x y
    else mCheckStar z₁ z₂ s 0 y

/-- Definitional expansion of `mTildeDiamondPrinted`. -/
theorem mTildeDiamondPrinted_def (χ χ₁ χ₂ z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) :
    mTildeDiamondPrinted χ χ₁ χ₂ z₁ z₂ s x y =
      if χ < chiRing χ₁ χ₂ then
        if χ₁ < χ₂ then mTildeZero z₁ z₂ s x 0
        else if χ₁ = χ₂ then mTildeZero z₁ z₂ s x y
        else mTildeZero z₁ z₂ s 0 y
      else if χ = chiRing χ₁ χ₂ then
        if χ₁ < χ₂ then mTildeStar z₁ z₂ s x 0
        else if χ₁ = χ₂ then mTildeStar z₁ z₂ s x y
        else mTildeStar z₁ z₂ s 0 y
      else
        if χ₁ < χ₂ then mCheckStar z₁ z₂ s x 0
        else if χ₁ = χ₂ then mCheckStar z₁ z₂ s x y
        else mCheckStar z₁ z₂ s 0 y := by
  rfl

/-- Repaired 9-branch limiting memory function $\tilde{m}^\diamond(x, y)$: in the subcritical
regime $\chi < \mathring{\chi}$, the surviving coordinates are determined by comparing
$(\chi_1 - \chi) / z_1$ vs $(\chi_2 - \chi) / z_2$. -/
def mTildeDiamond (χ χ₁ χ₂ z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if χ < chiRing χ₁ χ₂ then
    if (χ₁ - χ) / z₁ < (χ₂ - χ) / z₂ then mTildeZero z₁ z₂ s x 0
    else if (χ₁ - χ) / z₁ = (χ₂ - χ) / z₂ then mTildeZero z₁ z₂ s x y
    else mTildeZero z₁ z₂ s 0 y
  else if χ = chiRing χ₁ χ₂ then
    if χ₁ < χ₂ then mTildeStar z₁ z₂ s x 0
    else if χ₁ = χ₂ then mTildeStar z₁ z₂ s x y
    else mTildeStar z₁ z₂ s 0 y
  else
    if χ₁ < χ₂ then mCheckStar z₁ z₂ s x 0
    else if χ₁ = χ₂ then mCheckStar z₁ z₂ s x y
    else mCheckStar z₁ z₂ s 0 y

/-- Definitional expansion of `mTildeDiamond`. -/
theorem mTildeDiamond_def (χ χ₁ χ₂ z₁ z₂ : ℝ) (s : ℝ → ℝ → ℝ) (x y : ℝ) :
    mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y =
      if χ < chiRing χ₁ χ₂ then
        if (χ₁ - χ) / z₁ < (χ₂ - χ) / z₂ then mTildeZero z₁ z₂ s x 0
        else if (χ₁ - χ) / z₁ = (χ₂ - χ) / z₂ then mTildeZero z₁ z₂ s x y
        else mTildeZero z₁ z₂ s 0 y
      else if χ = chiRing χ₁ χ₂ then
        if χ₁ < χ₂ then mTildeStar z₁ z₂ s x 0
        else if χ₁ = χ₂ then mTildeStar z₁ z₂ s x y
        else mTildeStar z₁ z₂ s 0 y
      else
        if χ₁ < χ₂ then mCheckStar z₁ z₂ s x 0
        else if χ₁ = χ₂ then mCheckStar z₁ z₂ s x y
        else mCheckStar z₁ z₂ s 0 y := by
  rfl

/-- Repaired and printed memory limits agree whenever $\chi \ge \mathring{\chi}$. -/
theorem mTildeDiamond_eq_printed_of_ge {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : chiRing χ₁ χ₂ ≤ χ) :
    mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = mTildeDiamondPrinted χ χ₁ χ₂ z₁ z₂ s x y := by
  rw [mTildeDiamond_def, mTildeDiamondPrinted_def]
  split_ifs <;> first | rfl | linarith

/-- Repaired and printed memory limits agree whenever $z_1 = z_2 > 0$. -/
theorem mTildeDiamond_eq_printed_of_z_eq {χ χ₁ χ₂ z : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hz : 0 < z) :
    mTildeDiamond χ χ₁ χ₂ z z s x y = mTildeDiamondPrinted χ χ₁ χ₂ z z s x y := by
  rw [mTildeDiamond_def, mTildeDiamondPrinted_def]
  have hlt : ((χ₁ - χ) / z < (χ₂ - χ) / z) ↔ χ₁ < χ₂ := by
    rw [div_lt_div_iff_of_pos_right hz, sub_lt_sub_iff_right]
  have heq : ((χ₁ - χ) / z = (χ₂ - χ) / z) ↔ χ₁ = χ₂ := by
    constructor
    · intro h; exact sub_left_inj.mp ((div_left_inj₀ (ne_of_gt hz)).mp h)
    · intro h; rw [h]
  simp only [hlt, heq]

/-- Branch evaluation of `mTildeDiamond` when $\chi < \mathring{\chi}$ and
$(\chi_1 - \chi)/z_1 < (\chi_2 - \chi)/z_2$. -/
theorem mTildeDiamond_lt_lt {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : χ < chiRing χ₁ χ₂) (hr : (χ₁ - χ) / z₁ < (χ₂ - χ) / z₂) :
    mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = mTildeZero z₁ z₂ s x 0 := by
  rw [mTildeDiamond_def]
  split_ifs
  rfl

/-- Branch evaluation of `mTildeDiamond` when $\chi < \mathring{\chi}$ and
$(\chi_1 - \chi)/z_1 = (\chi_2 - \chi)/z_2$. -/
theorem mTildeDiamond_lt_eq {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : χ < chiRing χ₁ χ₂) (hr : (χ₁ - χ) / z₁ = (χ₂ - χ) / z₂) :
    mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = mTildeZero z₁ z₂ s x y := by
  rw [mTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Branch evaluation of `mTildeDiamond` when $\chi < \mathring{\chi}$ and
$(\chi_2 - \chi)/z_2 < (\chi_1 - \chi)/z_1$. -/
theorem mTildeDiamond_lt_gt {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : χ < chiRing χ₁ χ₂) (hr : (χ₂ - χ) / z₂ < (χ₁ - χ) / z₁) :
    mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = mTildeZero z₁ z₂ s 0 y := by
  rw [mTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Branch evaluation of `mTildeDiamond` when $\chi = \mathring{\chi}$ and $\chi_1 < \chi_2$. -/
theorem mTildeDiamond_eq_lt {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : χ = chiRing χ₁ χ₂) (h12 : χ₁ < χ₂) :
    mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = mTildeStar z₁ z₂ s x 0 := by
  rw [mTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Branch evaluation of `mTildeDiamond` when $\chi = \mathring{\chi}$ and $\chi_1 = \chi_2$. -/
theorem mTildeDiamond_eq_eq {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : χ = chiRing χ₁ χ₂) (h12 : χ₁ = χ₂) :
    mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = mTildeStar z₁ z₂ s x y := by
  rw [mTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Branch evaluation of `mTildeDiamond` when $\chi = \mathring{\chi}$ and $\chi_2 < \chi_1$. -/
theorem mTildeDiamond_eq_gt {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : χ = chiRing χ₁ χ₂) (h12 : χ₂ < χ₁) :
    mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = mTildeStar z₁ z₂ s 0 y := by
  rw [mTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Branch evaluation of `mTildeDiamond` when $\chi > \mathring{\chi}$ and $\chi_1 < \chi_2$. -/
theorem mTildeDiamond_gt_lt {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : chiRing χ₁ χ₂ < χ) (h12 : χ₁ < χ₂) :
    mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = mCheckStar z₁ z₂ s x 0 := by
  rw [mTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Branch evaluation of `mTildeDiamond` when $\chi > \mathring{\chi}$ and $\chi_1 = \chi_2$. -/
theorem mTildeDiamond_gt_eq {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : chiRing χ₁ χ₂ < χ) (h12 : χ₁ = χ₂) :
    mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = mCheckStar z₁ z₂ s x y := by
  rw [mTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

/-- Branch evaluation of `mTildeDiamond` when $\chi > \mathring{\chi}$ and $\chi_2 < \chi_1$. -/
theorem mTildeDiamond_gt_gt {χ χ₁ χ₂ z₁ z₂ : ℝ} {s : ℝ → ℝ → ℝ} {x y : ℝ}
    (hχ : chiRing χ₁ χ₂ < χ) (h12 : χ₂ < χ₁) :
    mTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y = mCheckStar z₁ z₂ s 0 y := by
  rw [mTildeDiamond_def]
  split_ifs <;> first | rfl | linarith

end LimitingDefinitions

/-! ### Exact substitution identities and Proposition 1 -/

section PropositionOne

/-- Exact substitution identity (proof of `\label{Prop:1}`): for all $\varepsilon > 0$,
$\varepsilon^{\mathring{\theta} - \chi} \tilde{s}_\varepsilon(x, y) = \int_0^\infty
e^{-\varepsilon^{\chi - \mathring{\theta}} \tau}
s_\varepsilon((\varepsilon^{\chi_1 - \mathring{\theta}} x \tau)^{1/z_1},
(\varepsilon^{\chi_2 - \mathring{\theta}} y \tau)^{1/z_2})\,d\tau$. -/
theorem rpow_mul_sTildeEps_eq {ε χ χ₁ χ₂ z₁ z₂ : ℝ} {sε : ℝ → ℝ → ℝ → ℝ} {x y : ℝ}
    (hε : 0 < ε) :
    ε ^ (thetaRing χ χ₁ χ₂ - χ) * sTildeEps ε χ χ₁ χ₂ z₁ z₂ sε x y =
      ∫ τ in Set.Ioi (0 : ℝ),
        Real.exp (-(ε ^ (χ - thetaRing χ χ₁ χ₂) * τ)) *
          sε ε ((ε ^ (χ₁ - thetaRing χ χ₁ χ₂) * x * τ) ^ (1 / z₁))
               ((ε ^ (χ₂ - thetaRing χ χ₁ χ₂) * y * τ) ^ (1 / z₂)) := by
  let a := χ - thetaRing χ χ₁ χ₂
  have ha_pos : 0 < ε ^ a := Real.rpow_pos_of_pos hε a
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi (a := (0 : ℝ)) (b := ε ^ a)
    (fun t ↦ Real.exp (-t) *
      sε ε ((ε ^ (χ₁ - χ) * x * t) ^ (1 / z₁)) ((ε ^ (χ₂ - χ) * y * t) ^ (1 / z₂))) ha_pos
  simp only [mul_zero, smul_eq_mul] at hsub
  have hinv : (ε ^ a)⁻¹ = ε ^ (thetaRing χ χ₁ χ₂ - χ) := by
    rw [← Real.rpow_neg (le_of_lt hε)]
    congr 1
    dsimp [a]
    ring
  rw [sTildeEps_def, ← hinv]
  have harg : (∫ τ in Set.Ioi (0 : ℝ),
        Real.exp (-(ε ^ (χ - thetaRing χ χ₁ χ₂) * τ)) *
          sε ε ((ε ^ (χ₁ - thetaRing χ χ₁ χ₂) * x * τ) ^ (1 / z₁))
               ((ε ^ (χ₂ - thetaRing χ χ₁ χ₂) * y * τ) ^ (1 / z₂))) =
      ∫ τ in Set.Ioi (0 : ℝ),
        Real.exp (-(ε ^ a * τ)) *
          sε ε ((ε ^ (χ₁ - χ) * x * (ε ^ a * τ)) ^ (1 / z₁))
               ((ε ^ (χ₂ - χ) * y * (ε ^ a * τ)) ^ (1 / z₂)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    have hε1 : ε ^ (χ₁ - χ) * ε ^ a = ε ^ (χ₁ - thetaRing χ χ₁ χ₂) := by
      rw [← Real.rpow_add hε]
      congr 1
      dsimp [a]
      ring
    have hε2 : ε ^ (χ₂ - χ) * ε ^ a = ε ^ (χ₂ - thetaRing χ χ₁ χ₂) := by
      rw [← Real.rpow_add hε]
      congr 1
      dsimp [a]
      ring
    have ha_eq : χ - thetaRing χ χ₁ χ₂ = a := rfl
    rw [ha_eq, ← hε1, ← hε2]
    congr 2
    · congr 1; ring
    · congr 1; ring
  rw [harg, hsub]

private lemma integrableOn_exp_neg_const : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ)) (Set.Ioi 0) :=
  integrableOn_exp_neg_Ioi 0

private lemma tendsto_rpow_arg_zero {x τ z : ℝ} :
    Tendsto (fun ε : ℝ ↦ (ε ^ (0 : ℝ) * x * τ) ^ (1 / z)) (𝓝[>] (0 : ℝ))
      (𝓝 ((x * τ) ^ (1 / z))) := by
  simp only [Real.rpow_zero, one_mul]
  exact tendsto_const_nhds

private lemma tendsto_rpow_arg_pos {c x τ z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    Tendsto (fun ε : ℝ ↦ (ε ^ c * x * τ) ^ (1 / z)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmul : Tendsto (fun ε : ℝ ↦ ε ^ c * x * τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hr :=
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).rpow_const_nhds_zero hc
    simpa using (hr.mul_const x).mul_const τ
  exact hmul.rpow_const_nhds_zero (one_div_pos.mpr hz)

/-- **Proposition 1**: mesoscale limit of the rescaled Laplace-transformed DSF
$\lim_{\varepsilon \to 0^+} \varepsilon^{\mathring{\theta} - \chi} \tilde{s}_\varepsilon(x, y) =
\tilde{s}^\diamond(x, y)$. -/
theorem prop_1 {χ χ₁ χ₂ z₁ z₂ x y : ℝ} {s : ℝ → ℝ → ℝ} {sε : ℝ → ℝ → ℝ → ℝ}
    {b₁ b₂ : ℝ → ℝ} {M : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs_init : s 0 0 = 1)
    (hsε_cont : ∀ ε > 0, Continuous (Function.uncurry (sε ε)))
    (hs_lim : ∀ u v, Tendsto (fun p : ℝ × ℝ × ℝ ↦ sε p.1 p.2.1 p.2.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (u, v)) (𝓝 (s u v)))
    (hM : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ M)
    (hb₁_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₁ |u|)
    (hb₂_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₂ |v|)
    (hb₁_int : chiRing χ₁ χ₂ < χ → χ₁ ≤ χ₂ →
      IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / z₁))) (Set.Ioi 0))
    (hb₂_int : chiRing χ₁ χ₂ < χ → χ₂ ≤ χ₁ →
      IntegrableOn (fun τ ↦ b₂ ((y * τ) ^ (1 / z₂))) (Set.Ioi 0)) :
    Tendsto (fun ε ↦ ε ^ (thetaRing χ χ₁ χ₂ - χ) * sTildeEps ε χ χ₁ χ₂ z₁ z₂ sε x y)
      (𝓝[>] (0 : ℝ)) (𝓝 (sTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y)) := by
  let θ := thetaRing χ χ₁ χ₂
  let F : ℝ → ℝ → ℝ := fun ε τ ↦
    Real.exp (-(ε ^ (χ - θ) * τ)) *
      sε ε ((ε ^ (χ₁ - θ) * x * τ) ^ (1 / z₁)) ((ε ^ (χ₂ - θ) * y * τ) ^ (1 / z₂))
  have hθ_ring : θ = min χ (chiRing χ₁ χ₂) := by
    dsimp [θ]
    rw [thetaRing_def, chiRing_def]
  have hF_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ^ (θ - χ) * sTildeEps ε χ χ₁ χ₂ z₁ z₂ sε x y =
        ∫ τ in Set.Ioi (0 : ℝ), F ε τ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact rpow_mul_sTildeEps_eq hε
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hc : Continuous (fun τ : ℝ ↦
        Real.exp (-(ε ^ (χ - θ) * τ)) *
          (Function.uncurry (sε ε))
            ((ε ^ (χ₁ - θ) * x * τ) ^ (1 / z₁), (ε ^ (χ₂ - θ) * y * τ) ^ (1 / z₂))) := by
      refine (Real.continuous_exp.comp (by fun_prop)).mul ((hsε_cont ε hε).comp ?_)
      refine Continuous.prodMk ?_ ?_
      · exact (by fun_prop : Continuous fun τ : ℝ ↦ ε ^ (χ₁ - θ) * x * τ).rpow_const
          (fun _ ↦ Or.inr (one_div_pos.mpr hz₁).le)
      · exact (by fun_prop : Continuous fun τ : ℝ ↦ ε ^ (χ₂ - θ) * y * τ).rpow_const
          (fun _ ↦ Or.inr (one_div_pos.mpr hz₂).le)
    exact hc.aestronglyMeasurable
  have hsub_tendsto : ∀ (g : ℝ → ℝ) (bound : ℝ → ℝ),
      IntegrableOn bound (Set.Ioi 0) →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)), ‖F ε τ‖ ≤ bound τ) →
      (∀ τ ∈ Set.Ioi (0 : ℝ), Tendsto (fun ε ↦ F ε τ) (𝓝[>] (0 : ℝ)) (𝓝 (g τ))) →
      Tendsto (fun ε ↦ ε ^ (θ - χ) * sTildeEps ε χ χ₁ χ₂ z₁ z₂ sε x y)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ τ in Set.Ioi (0 : ℝ), g τ)) := by
    intro g bound hbi hbd hpt
    refine Tendsto.congr' (hF_eq.mono fun ε h ↦ h.symm) ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas hbd hbi ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt)
  rcases lt_trichotomy χ (chiRing χ₁ χ₂) with hlt | heq | hgt
  · have hθ_eq : θ = χ := by rw [hθ_ring]; exact min_eq_left (le_of_lt hlt)
    have h1_pos : 0 < χ₁ - θ := by
      rw [chiRing_def] at hlt
      exact sub_pos.mpr (lt_of_lt_of_le (hθ_eq ▸ hlt) (min_le_left _ _))
    have h2_pos : 0 < χ₂ - θ := by
      rw [chiRing_def] at hlt
      exact sub_pos.mpr (lt_of_lt_of_le (hθ_eq ▸ hlt) (min_le_right _ _))
    have h_int_one : (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * 1) = 1 := by
      simp only [mul_one, integral_exp_neg_Ioi_zero]
    rw [sTildeDiamond_lt hlt, ← h_int_one]
    refine hsub_tendsto (fun τ ↦ Real.exp (-τ) * 1) (fun τ ↦ M * Real.exp (-τ))
      (integrableOn_exp_neg_const.const_mul M) ?_ ?_
    · filter_upwards [hM] with ε hMε
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ _ ↦ ?_)
      simp only [F, hθ_eq, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      rw [mul_comm M _]
      exact mul_le_mul_of_nonneg_left (hMε _ _) (Real.exp_pos _).le
    · intro τ _
      have hu1 := tendsto_rpow_arg_pos (x := x) (τ := τ) h1_pos hz₁
      have hu2 := tendsto_rpow_arg_pos (x := y) (τ := τ) h2_pos hz₂
      have hs0 := (hs_lim 0 0).comp (tendsto_id.prodMk (hu1.prodMk_nhds hu2))
      rw [hs_init] at hs0
      simpa only [F, hθ_eq, sub_self, Real.rpow_zero, one_mul, Function.comp_def, id_eq] using
        tendsto_const_nhds.mul hs0
  · have hθ_eq : θ = χ := by rw [hθ_ring]; exact min_eq_left (le_of_eq heq)
    have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)), ‖F ε τ‖ ≤ M * Real.exp (-τ) := by
      filter_upwards [hM] with ε hMε
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ _ ↦ ?_)
      simp only [F, hθ_eq, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      rw [mul_comm M _]
      exact mul_le_mul_of_nonneg_left (hMε _ _) (Real.exp_pos _).le
    rcases lt_trichotomy χ₁ χ₂ with h12 | h12 | h12
    · have hθ1 : θ = χ₁ := by rw [hθ_eq, heq, chiRing_def, min_eq_left (le_of_lt h12)]
      have h2_pos : 0 < χ₂ - θ := sub_pos.mpr (hθ1 ▸ h12)
      rw [sTildeDiamond_eq_lt heq h12, sTildeStar_def]
      refine hsub_tendsto _ (fun τ ↦ M * Real.exp (-τ))
        (integrableOn_exp_neg_const.const_mul M) hbd fun τ _ ↦ ?_
      have hu1 : Tendsto (fun ε : ℝ ↦ (ε ^ (χ₁ - θ) * x * τ) ^ (1 / z₁)) (𝓝[>] (0 : ℝ))
          (𝓝 ((x * τ) ^ (1 / z₁))) := by
        rw [sub_eq_zero.mpr hθ1.symm]
        exact tendsto_rpow_arg_zero
      have hu2 := tendsto_rpow_arg_pos (x := y) (τ := τ) h2_pos hz₂
      have hs0 := (hs_lim ((x * τ) ^ (1 / z₁)) 0).comp (tendsto_id.prodMk (hu1.prodMk_nhds hu2))
      simpa only [F, hθ_eq, sub_self, Real.rpow_zero, one_mul, Function.comp_def, id_eq, zero_mul,
        Real.zero_rpow (one_div_pos.mpr hz₂).ne'] using tendsto_const_nhds.mul hs0
    · have hθ1 : θ = χ₁ := by rw [hθ_eq, heq, chiRing_def, h12, min_self]
      have hθ2 : θ = χ₂ := hθ1.trans h12
      rw [sTildeDiamond_eq_eq heq h12, sTildeStar_def]
      refine hsub_tendsto _ (fun τ ↦ M * Real.exp (-τ))
        (integrableOn_exp_neg_const.const_mul M) hbd fun τ _ ↦ ?_
      have hu1 : Tendsto (fun ε : ℝ ↦ (ε ^ (χ₁ - θ) * x * τ) ^ (1 / z₁)) (𝓝[>] (0 : ℝ))
          (𝓝 ((x * τ) ^ (1 / z₁))) := by
        rw [sub_eq_zero.mpr hθ1.symm]
        exact tendsto_rpow_arg_zero
      have hu2 : Tendsto (fun ε : ℝ ↦ (ε ^ (χ₂ - θ) * y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ))
          (𝓝 ((y * τ) ^ (1 / z₂))) := by
        rw [sub_eq_zero.mpr hθ2.symm]
        exact tendsto_rpow_arg_zero
      have hs0 := (hs_lim ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂))).comp
        (tendsto_id.prodMk (hu1.prodMk_nhds hu2))
      simpa only [F, hθ_eq, sub_self, Real.rpow_zero, one_mul, Function.comp_def, id_eq] using
        tendsto_const_nhds.mul hs0
    · have hθ2 : θ = χ₂ := by rw [hθ_eq, heq, chiRing_def, min_eq_right (le_of_lt h12)]
      have h1_pos : 0 < χ₁ - θ := sub_pos.mpr (hθ2 ▸ h12)
      rw [sTildeDiamond_eq_gt heq h12, sTildeStar_def]
      refine hsub_tendsto _ (fun τ ↦ M * Real.exp (-τ))
        (integrableOn_exp_neg_const.const_mul M) hbd fun τ _ ↦ ?_
      have hu1 := tendsto_rpow_arg_pos (x := x) (τ := τ) h1_pos hz₁
      have hu2 : Tendsto (fun ε : ℝ ↦ (ε ^ (χ₂ - θ) * y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ))
          (𝓝 ((y * τ) ^ (1 / z₂))) := by
        rw [sub_eq_zero.mpr hθ2.symm]
        exact tendsto_rpow_arg_zero
      have hs0 := (hs_lim 0 ((y * τ) ^ (1 / z₂))).comp (tendsto_id.prodMk (hu1.prodMk_nhds hu2))
      simpa only [F, hθ_eq, sub_self, Real.rpow_zero, one_mul, Function.comp_def, id_eq, zero_mul,
        Real.zero_rpow (one_div_pos.mpr hz₁).ne'] using tendsto_const_nhds.mul hs0
  · have hθ_eq : θ = chiRing χ₁ χ₂ := by rw [hθ_ring]; exact min_eq_right (le_of_lt hgt)
    have ha_pos : 0 < χ - θ := sub_pos.mpr (hθ_eq ▸ hgt)
    have hexp_lim : ∀ τ : ℝ,
        Tendsto (fun ε : ℝ ↦ Real.exp (-(ε ^ (χ - θ) * τ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      intro τ
      have h0 : Tendsto (fun ε : ℝ ↦ -(ε ^ (χ - θ) * τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hr :=
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).rpow_const_nhds_zero
            ha_pos
        simpa using (hr.mul_const τ).neg
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp h0
    rcases lt_trichotomy χ₁ χ₂ with h12 | h12 | h12
    · have hθ1 : θ = χ₁ := by rw [hθ_eq, chiRing_def, min_eq_left (le_of_lt h12)]
      have h2_pos : 0 < χ₂ - θ := sub_pos.mpr (hθ1 ▸ h12)
      rw [sTildeDiamond_gt_lt hgt h12, sCheckStar_def]
      refine hsub_tendsto _ (fun τ ↦ b₁ ((x * τ) ^ (1 / z₁))) (hb₁_int hgt (le_of_lt h12)) ?_
        fun τ _ ↦ ?_
      · filter_upwards [hb₁_bound, self_mem_nhdsWithin] with ε hb1ε hε
        have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        have hnn : 0 ≤ (x * τ) ^ (1 / z₁) := Real.rpow_nonneg (mul_nonneg hx hτpos.le) _
        simp only [F, hθ1, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(ε ^ (χ - χ₁) * τ)) * |sε ε ((x * τ) ^ (1 / z₁)) _|
            ≤ 1 * |sε ε ((x * τ) ^ (1 / z₁)) _| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact Real.exp_le_one_iff.mpr
                (neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg hε_pos.le _) hτpos.le))
          _ ≤ b₁ |(x * τ) ^ (1 / z₁)| := by rw [one_mul]; exact hb1ε _ _
          _ = b₁ ((x * τ) ^ (1 / z₁)) := by rw [abs_of_nonneg hnn]
      · have hu1 : Tendsto (fun ε : ℝ ↦ (ε ^ (χ₁ - θ) * x * τ) ^ (1 / z₁)) (𝓝[>] (0 : ℝ))
            (𝓝 ((x * τ) ^ (1 / z₁))) := by
          rw [sub_eq_zero.mpr hθ1.symm]
          exact tendsto_rpow_arg_zero
        have hu2 := tendsto_rpow_arg_pos (x := y) (τ := τ) h2_pos hz₂
        have hs0 := (hs_lim ((x * τ) ^ (1 / z₁)) 0).comp (tendsto_id.prodMk (hu1.prodMk_nhds hu2))
        simpa only [F, one_mul, Function.comp_def, id_eq, zero_mul,
          Real.zero_rpow (one_div_pos.mpr hz₂).ne'] using (hexp_lim τ).mul hs0
    · have hθ1 : θ = χ₁ := by rw [hθ_eq, chiRing_def, h12, min_self]
      have hθ2 : θ = χ₂ := hθ1.trans h12
      rw [sTildeDiamond_gt_eq hgt h12, sCheckStar_def]
      refine hsub_tendsto _ (fun τ ↦ b₁ ((x * τ) ^ (1 / z₁))) (hb₁_int hgt (le_of_eq h12)) ?_
        fun τ _ ↦ ?_
      · filter_upwards [hb₁_bound, self_mem_nhdsWithin] with ε hb1ε hε
        have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        have hnn : 0 ≤ (x * τ) ^ (1 / z₁) := Real.rpow_nonneg (mul_nonneg hx hτpos.le) _
        simp only [F, hθ1, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(ε ^ (χ - χ₁) * τ)) * |sε ε ((x * τ) ^ (1 / z₁)) _|
            ≤ 1 * |sε ε ((x * τ) ^ (1 / z₁)) _| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact Real.exp_le_one_iff.mpr
                (neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg hε_pos.le _) hτpos.le))
          _ ≤ b₁ |(x * τ) ^ (1 / z₁)| := by rw [one_mul]; exact hb1ε _ _
          _ = b₁ ((x * τ) ^ (1 / z₁)) := by rw [abs_of_nonneg hnn]
      · have hu1 : Tendsto (fun ε : ℝ ↦ (ε ^ (χ₁ - θ) * x * τ) ^ (1 / z₁)) (𝓝[>] (0 : ℝ))
            (𝓝 ((x * τ) ^ (1 / z₁))) := by
          rw [sub_eq_zero.mpr hθ1.symm]
          exact tendsto_rpow_arg_zero
        have hu2 : Tendsto (fun ε : ℝ ↦ (ε ^ (χ₂ - θ) * y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ))
            (𝓝 ((y * τ) ^ (1 / z₂))) := by
          rw [sub_eq_zero.mpr hθ2.symm]
          exact tendsto_rpow_arg_zero
        have hs0 := (hs_lim ((x * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / z₂))).comp
          (tendsto_id.prodMk (hu1.prodMk_nhds hu2))
        simpa only [F, one_mul, Function.comp_def, id_eq] using (hexp_lim τ).mul hs0
    · have hθ2 : θ = χ₂ := by rw [hθ_eq, chiRing_def, min_eq_right (le_of_lt h12)]
      have h1_pos : 0 < χ₁ - θ := sub_pos.mpr (hθ2 ▸ h12)
      rw [sTildeDiamond_gt_gt hgt h12, sCheckStar_def]
      refine hsub_tendsto _ (fun τ ↦ b₂ ((y * τ) ^ (1 / z₂))) (hb₂_int hgt (le_of_lt h12)) ?_
        fun τ _ ↦ ?_
      · filter_upwards [hb₂_bound, self_mem_nhdsWithin] with ε hb2ε hε
        have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun τ hτ ↦ ?_)
        have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
        have hnn : 0 ≤ (y * τ) ^ (1 / z₂) := Real.rpow_nonneg (mul_nonneg hy hτpos.le) _
        simp only [F, hθ2, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(ε ^ (χ - χ₂) * τ)) * |sε ε _ ((y * τ) ^ (1 / z₂))|
            ≤ 1 * |sε ε _ ((y * τ) ^ (1 / z₂))| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact Real.exp_le_one_iff.mpr
                (neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg hε_pos.le _) hτpos.le))
          _ ≤ b₂ |(y * τ) ^ (1 / z₂)| := by rw [one_mul]; exact hb2ε _ _
          _ = b₂ ((y * τ) ^ (1 / z₂)) := by rw [abs_of_nonneg hnn]
      · have hu1 := tendsto_rpow_arg_pos (x := x) (τ := τ) h1_pos hz₁
        have hu2 : Tendsto (fun ε : ℝ ↦ (ε ^ (χ₂ - θ) * y * τ) ^ (1 / z₂)) (𝓝[>] (0 : ℝ))
            (𝓝 ((y * τ) ^ (1 / z₂))) := by
          rw [sub_eq_zero.mpr hθ2.symm]
          exact tendsto_rpow_arg_zero
        have hs0 := (hs_lim 0 ((y * τ) ^ (1 / z₂))).comp (tendsto_id.prodMk (hu1.prodMk_nhds hu2))
        simpa only [F, one_mul, Function.comp_def, id_eq, zero_mul,
          Real.zero_rpow (one_div_pos.mpr hz₁).ne'] using (hexp_lim τ).mul hs0

/-- Specialization of `prop_1` when $s_\varepsilon = s$ is independent of $\varepsilon$. -/
theorem prop_1_const {χ χ₁ χ₂ z₁ z₂ x y : ℝ} {s : ℝ → ℝ → ℝ} {b₁ b₂ : ℝ → ℝ} {M : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs_init : s 0 0 = 1) (hs_cont : Continuous (Function.uncurry s))
    (hM : ∀ u v, |s u v| ≤ M)
    (hb₁_bound : ∀ u v, |s u v| ≤ b₁ |u|) (hb₂_bound : ∀ u v, |s u v| ≤ b₂ |v|)
    (hb₁_int : chiRing χ₁ χ₂ < χ → χ₁ ≤ χ₂ →
      IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / z₁))) (Set.Ioi 0))
    (hb₂_int : chiRing χ₁ χ₂ < χ → χ₂ ≤ χ₁ →
      IntegrableOn (fun τ ↦ b₂ ((y * τ) ^ (1 / z₂))) (Set.Ioi 0)) :
    Tendsto (fun ε ↦ ε ^ (thetaRing χ χ₁ χ₂ - χ) *
        sTildeEps ε χ χ₁ χ₂ z₁ z₂ (fun _ ↦ s) x y)
      (𝓝[>] (0 : ℝ)) (𝓝 (sTildeDiamond χ χ₁ χ₂ z₁ z₂ s x y)) := by
  refine prop_1 hz₁ hz₂ hx hy hs_init (fun _ _ ↦ hs_cont) ?_
    (Eventually.of_forall fun _ ↦ hM) (Eventually.of_forall fun _ ↦ hb₁_bound)
    (Eventually.of_forall fun _ ↦ hb₂_bound) hb₁_int hb₂_int
  intro u v
  exact (hs_cont.continuousAt.tendsto (x := (u, v))).comp tendsto_snd

end PropositionOne

end Papers.arxiv_2306_14825

end

end
