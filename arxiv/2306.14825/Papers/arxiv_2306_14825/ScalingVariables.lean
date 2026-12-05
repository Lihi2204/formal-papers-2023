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

public import Papers.arxiv_2306_14825.MicroscopicASEP
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mesoscale & Macroscale Limits, Change of Variables, and Scaled MCT Equations

This module formalizes the mesoscopic and macroscopic scaling limits and the exact
change-of-variables calculus for the mode coupling equations:

- Mesoscopic and macroscopic dynamical structure functions $S^\ast(p, t)$, $\tilde{S}^\ast(p,
  \omega)$, $S^\bullet(p, t)$, and $\tilde{S}^\bullet(p, \omega)$.
- Exponents $\mathring{\chi} = \min(\chi_1, \chi_2)$,
  $\mathring{\theta} = \min(\chi, \mathring{\chi})$, and
  $\mathring{\varphi} = \min((\chi_1 - \mathring{\theta}) / z_1,
  (\chi_2 - \mathring{\theta}) / z_2)$.
- Space-time scaling variables $\zeta_i(p, t)$, counterexample to the omitted exponents on
  $\zeta_1, \zeta_2$ in the printed inverse transformation, and exact mutual-inverse proofs for the
  repaired space-time transformation and the Fourier-Laplace scaling transformation
  $(p, \omega) \leftrightarrow (\tilde{u}_1, \tilde{u}_2)$.
- Auxiliary functions $\tilde{s}_\varepsilon$, $\tilde{m}_\varepsilon$, integration boundary
  $B(x, y)$, effective coupling $g = -2b\rho(1-\rho)$, and the exact fixed-$\varepsilon$
  reformulation of the discrete mode coupling equation in $(\tilde{u}_1, \tilde{u}_2)$.

## Main declarations

- `Papers.arxiv_2306_14825.mesoscopicDSF`, `Papers.arxiv_2306_14825.mesoscopicDSFLap`,
  `Papers.arxiv_2306_14825.macroscopicDSF`, `Papers.arxiv_2306_14825.macroscopicDSFLap`
- `Papers.arxiv_2306_14825.chiRing`, `Papers.arxiv_2306_14825.thetaRing`,
  `Papers.arxiv_2306_14825.phiRing`
- `Papers.arxiv_2306_14825.zetaVar`, `Papers.arxiv_2306_14825.not_invZetaPrinted_rightInverse`,
  `Papers.arxiv_2306_14825.invZetaP`, `Papers.arxiv_2306_14825.invZetaT`,
  `Papers.arxiv_2306_14825.zetaVar_invZeta`, `Papers.arxiv_2306_14825.invZeta_zetaVar`
- `Papers.arxiv_2306_14825.scalVarU`, `Papers.arxiv_2306_14825.scalVarTildeU`,
  `Papers.arxiv_2306_14825.invFLTP`, `Papers.arxiv_2306_14825.invFLTOmega`,
  `Papers.arxiv_2306_14825.scalVarTildeU_invFLT`,
  `Papers.arxiv_2306_14825.invFLT_scalVarTildeU`,
  `Papers.arxiv_2306_14825.abs_p_rpow_div_omega`
- `Papers.arxiv_2306_14825.sTildeEps`, `Papers.arxiv_2306_14825.mTildeEps`,
  `Papers.arxiv_2306_14825.memBoundB`, `Papers.arxiv_2306_14825.effCoupling`
- `Papers.arxiv_2306_14825.laplace_DSF_eq_sTildeEps`,
  `Papers.arxiv_2306_14825.memoryLFT_eq_mTildeEps`,
  `Papers.arxiv_2306_14825.satisfiesDMCTLFT_iff_scaled`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- `\label{Def:mesomacroscale}`, `\label{Smacrodef}`: `mesoscopicDSF`,
  `mesoscopicDSFLap`, `macroscopicDSF`, `macroscopicDSFLap`
- `\label{zetadef}`, `\label{zetainv}`: `zetaVar`, `invZetaP`, `invZetaT`, `invZetaPrintedT`
- `\label{scalvarFT}`,
  `\label{pzo}`: `scalVarU`, `scalVarTildeU`, `invFLTP`, `invFLTOmega`, `abs_p_rpow_div_omega`
- `\label{tspmeps}`, `\label{dMCTLFT3}`:
  `sTildeEps`, `mTildeEps`, `memBoundB`, `effCoupling`, `laplace_DSF_eq_sTildeEps`,
  `memoryLFT_eq_mTildeEps`, `satisfiesDMCTLFT_iff_scaled`

## Formalization Notes

- In `\label{zetainv}`, the printed inverse formula for $t(\zeta_1, \zeta_2)$ uses
  $\zeta_1$ and $\zeta_2$ inside the power fractions instead of $\zeta_1^{z_1}$ and
  $\zeta_2^{z_2}$ (`not_invZetaPrinted_rightInverse`, repaired by `invZetaT` in
  `zetaVar_invZeta` and `invZeta_zetaVar`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Mesoscopic and macroscopic DSF limits -/

section MesoscaleMacroscaleDefs

/-- Mesoscopic DSF in Fourier-time coordinates:
$S^\ast(p, t) = \lim_{\varepsilon \to 0^+} S_\varepsilon(\varepsilon p, \varepsilon^{-\chi} t)$. -/
def mesoscopicDSF (χ : ℝ) (S : ℝ → ℝ → ℝ → ℝ) (p t : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε ↦ S ε (ε * p) (ε ^ (-χ) * t)

/-- Definitional expansion of `mesoscopicDSF`. -/
theorem mesoscopicDSF_def (χ : ℝ) (S : ℝ → ℝ → ℝ → ℝ) (p t : ℝ) :
    mesoscopicDSF χ S p t = limUnder (𝓝[>] (0 : ℝ)) fun ε ↦ S ε (ε * p) (ε ^ (-χ) * t) := by
  rfl

/-- Mesoscopic DSF in Fourier-Laplace coordinates:
$\tilde{S}^\ast(p, \omega) = \lim_{\varepsilon \to 0^+} \varepsilon^\chi
\tilde{S}_\varepsilon(\varepsilon p, \varepsilon^\chi \omega)$. -/
def mesoscopicDSFLap (χ : ℝ) (S : ℝ → ℝ → ℝ → ℝ) (p ω : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
    ε ^ χ * LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω)

/-- Definitional expansion of `mesoscopicDSFLap`. -/
theorem mesoscopicDSFLap_def (χ : ℝ) (S : ℝ → ℝ → ℝ → ℝ) (p ω : ℝ) :
    mesoscopicDSFLap χ S p ω =
      limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
        ε ^ χ * LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω) := by
  rfl

/-- Macroscopic DSF in Fourier-time coordinates:
$S^\bullet(p, t) = \lim_{\varepsilon \to 0^+} S^\ast(\varepsilon p, \varepsilon^{-a} t)$. -/
def macroscopicDSF (a : ℝ) (SStar : ℝ → ℝ → ℝ) (p t : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε ↦ SStar (ε * p) (ε ^ (-a) * t)

/-- Definitional expansion of `macroscopicDSF`. -/
theorem macroscopicDSF_def (a : ℝ) (SStar : ℝ → ℝ → ℝ) (p t : ℝ) :
    macroscopicDSF a SStar p t =
      limUnder (𝓝[>] (0 : ℝ)) fun ε ↦ SStar (ε * p) (ε ^ (-a) * t) := by
  rfl

/-- Macroscopic DSF in Fourier-Laplace coordinates:
$\tilde{S}^\bullet(p, \omega) = \lim_{\varepsilon \to 0^+} \varepsilon^a
\tilde{S}^\ast(\varepsilon p, \varepsilon^a \omega)$. -/
def macroscopicDSFLap (a : ℝ) (STildeStar : ℝ → ℝ → ℝ) (p ω : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε ↦ ε ^ a * STildeStar (ε * p) (ε ^ a * ω)

/-- Definitional expansion of `macroscopicDSFLap`. -/
theorem macroscopicDSFLap_def (a : ℝ) (STildeStar : ℝ → ℝ → ℝ) (p ω : ℝ) :
    macroscopicDSFLap a STildeStar p ω =
      limUnder (𝓝[>] (0 : ℝ)) fun ε ↦ ε ^ a * STildeStar (ε * p) (ε ^ a * ω) := by
  rfl

end MesoscaleMacroscaleDefs

/-! ### Exponents and space-time scaling transformations -/

section ScalingTransformations

/-- Minimum observation exponent $\mathring{\chi} = \min(\chi_1, \chi_2)$. -/
def chiRing (χ₁ χ₂ : ℝ) : ℝ := min χ₁ χ₂

/-- Definitional expansion of `chiRing`. -/
theorem chiRing_def (χ₁ χ₂ : ℝ) : chiRing χ₁ χ₂ = min χ₁ χ₂ := by rfl

/-- Rescaling exponent $\mathring{\theta} = \min(\chi, \mathring{\chi})$. -/
def thetaRing (χ χ₁ χ₂ : ℝ) : ℝ := min χ (chiRing χ₁ χ₂)

/-- Definitional expansion of `thetaRing`. -/
theorem thetaRing_def (χ χ₁ χ₂ : ℝ) : thetaRing χ χ₁ χ₂ = min χ (min χ₁ χ₂) := by rfl

/-- Memory exponent $\mathring{\varphi} = \min((\chi_1 - \mathring{\theta})/z_1,
(\chi_2 - \mathring{\theta})/z_2)$. -/
def phiRing (χ χ₁ χ₂ z₁ z₂ : ℝ) : ℝ :=
  min ((χ₁ - thetaRing χ χ₁ χ₂) / z₁) ((χ₂ - thetaRing χ χ₁ χ₂) / z₂)

/-- Definitional expansion of `phiRing`. -/
theorem phiRing_def (χ χ₁ χ₂ z₁ z₂ : ℝ) :
    phiRing χ χ₁ χ₂ z₁ z₂ =
      min ((χ₁ - thetaRing χ χ₁ χ₂) / z₁) ((χ₂ - thetaRing χ χ₁ χ₂) / z₂) := by rfl

/-- When $\chi \ge \mathring{\chi}$, the memory exponent $\mathring{\varphi}$ vanishes. -/
theorem phiRing_eq_zero_of_ge {χ χ₁ χ₂ z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hχ : chiRing χ₁ χ₂ ≤ χ) : phiRing χ χ₁ χ₂ z₁ z₂ = 0 := by
  rw [phiRing_def, thetaRing_def, chiRing_def] at *
  have hth : min χ (min χ₁ χ₂) = min χ₁ χ₂ := min_eq_right hχ
  rw [hth]
  by_cases h12 : χ₁ ≤ χ₂
  · rw [min_eq_left h12, sub_self, zero_div]
    exact min_eq_left (div_nonneg (sub_nonneg.mpr h12) (le_of_lt hz₂))
  · have h21 : χ₂ ≤ χ₁ := le_of_not_ge h12
    rw [min_eq_right h21, sub_self, zero_div]
    exact min_eq_right (div_nonneg (sub_nonneg.mpr h21) (le_of_lt hz₁))

/-- Space-time rescaled variable
$\zeta_i(p, t) = \varepsilon^{(\chi_i - \chi)/z_i} |p| (l_i t)^{1 / z_i}$. -/
def zetaVar (ε χ χi zi li p t : ℝ) : ℝ :=
  ε ^ ((χi - χ) / zi) * |p| * (li * t) ^ (1 / zi)

/-- Definitional expansion of `zetaVar`. -/
theorem zetaVar_def (ε χ χi zi li p t : ℝ) :
    zetaVar ε χ χi zi li p t = ε ^ ((χi - χ) / zi) * |p| * (li * t) ^ (1 / zi) := by rfl

/-- Unscaled space-time variable $u_i(p, t) = (l_i |p|^{z_i} t)^{1/z_i}$. -/
def scalVarU (l z p t : ℝ) : ℝ := (l * |p| ^ z * t) ^ (1 / z)

/-- Definitional expansion of `scalVarU`. -/
theorem scalVarU_def (l z p t : ℝ) : scalVarU l z p t = (l * |p| ^ z * t) ^ (1 / z) := by rfl

/-- Relation $\zeta_i(p, t) = \varepsilon^{(\chi_i - \chi)/z_i} u_i(p, t)$ for $l_i, t \ge 0$ and
$z_i \neq 0$. -/
theorem zetaVar_eq_scalVarU {ε χ χi zi li p t : ℝ} (hli : 0 ≤ li) (ht : 0 ≤ t) (hzi : zi ≠ 0) :
    zetaVar ε χ χi zi li p t = ε ^ ((χi - χ) / zi) * scalVarU li zi p t := by
  rw [zetaVar_def, scalVarU_def]
  have hpz : 0 ≤ |p| ^ zi := Real.rpow_nonneg (abs_nonneg p) zi
  have hlt : 0 ≤ li * t := mul_nonneg hli ht
  have hr : (li * |p| ^ zi * t) ^ (1 / zi) = |p| * (li * t) ^ (1 / zi) := by
    rw [show li * |p| ^ zi * t = |p| ^ zi * (li * t) by ring, Real.mul_rpow hpz hlt,
      ← Real.rpow_mul (abs_nonneg p), mul_one_div_cancel hzi, Real.rpow_one]
  rw [hr, mul_assoc]

/-- Printed inverse momentum $p(\zeta_1, \zeta_2)$. -/
def invZetaP (ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ : ℝ) : ℝ :=
  ((ε ^ χ₁ * l₁ * ζ₂ ^ z₂) / (ε ^ χ₂ * l₂ * ζ₁ ^ z₁)) ^ (1 / (z₂ - z₁))

/-- Definitional expansion of `invZetaP`. -/
theorem invZetaP_def (ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ : ℝ) :
    invZetaP ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ =
      ((ε ^ χ₁ * l₁ * ζ₂ ^ z₂) / (ε ^ χ₂ * l₂ * ζ₁ ^ z₁)) ^ (1 / (z₂ - z₁)) := by rfl

/-- Literal printed inverse time $t_{\mathrm{printed}}(\zeta_1, \zeta_2)$ from `\label{zetainv}`,
omitting the exponents $z_1$ and $z_2$ on $\zeta_1$ and $\zeta_2$. -/
def invZetaPrintedT (ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ : ℝ) : ℝ :=
  ε ^ χ * (ζ₁ / (ε ^ χ₁ * l₁)) ^ (z₂ / (z₂ - z₁)) * ((ε ^ χ₂ * l₂) / ζ₂) ^ (z₁ / (z₂ - z₁))

/-- Definitional expansion of `invZetaPrintedT`. -/
theorem invZetaPrintedT_def (ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ : ℝ) :
    invZetaPrintedT ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ =
      ε ^ χ * (ζ₁ / (ε ^ χ₁ * l₁)) ^ (z₂ / (z₂ - z₁)) *
        ((ε ^ χ₂ * l₂) / ζ₂) ^ (z₁ / (z₂ - z₁)) := by rfl

/-- Counterexample showing that `invZetaPrintedT` fails to invert `zetaVar` when $z_1 \neq 1$ or
$z_2 \neq 1$. -/
theorem not_invZetaPrinted_rightInverse :
    let ε := (1 : ℝ)
    let χ := (1 : ℝ)
    let χ₁ := (1 : ℝ)
    let χ₂ := (2 : ℝ)
    let z₁ := (2 : ℝ)
    let z₂ := (3 : ℝ)
    let l₁ := (1 : ℝ)
    let l₂ := (1 : ℝ)
    let ζ₁ := (2 : ℝ)
    let ζ₂ := (2 : ℝ)
    zetaVar ε χ χ₁ z₁ l₁
      (invZetaP ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂)
      (invZetaPrintedT ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂) ≠ ζ₁ := by
  dsimp only
  rw [zetaVar_def, invZetaP_def, invZetaPrintedT_def]
  norm_num
  exact ne_of_gt (Real.one_lt_rpow (by norm_num) (by norm_num))

/-- Repaired inverse time $t(\zeta_1, \zeta_2) = \varepsilon^\chi
(\zeta_1^{z_1} / (\varepsilon^{\chi_1} l_1))^{z_2/(z_2 - z_1)}
((\varepsilon^{\chi_2} l_2) / \zeta_2^{z_2})^{z_1/(z_2 - z_1)}$. -/
def invZetaT (ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ : ℝ) : ℝ :=
  ε ^ χ * (ζ₁ ^ z₁ / (ε ^ χ₁ * l₁)) ^ (z₂ / (z₂ - z₁)) *
    ((ε ^ χ₂ * l₂) / ζ₂ ^ z₂) ^ (z₁ / (z₂ - z₁))

/-- Definitional expansion of `invZetaT`. -/
theorem invZetaT_def (ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ : ℝ) :
    invZetaT ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ =
      ε ^ χ * (ζ₁ ^ z₁ / (ε ^ χ₁ * l₁)) ^ (z₂ / (z₂ - z₁)) *
        ((ε ^ χ₂ * l₂) / ζ₂ ^ z₂) ^ (z₁ / (z₂ - z₁)) := by rfl

private theorem rpow_cancel_pair {ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ : ℝ}
    (hε : 0 < ε) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hζ₁ : 0 < ζ₁) (hζ₂ : 0 < ζ₂)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz12 : z₂ - z₁ ≠ 0) :
    zetaVar ε χ χ₁ z₁ l₁
        (invZetaP ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂)
        (invZetaT ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂) = ζ₁ ∧
      zetaVar ε χ χ₂ z₂ l₂
        (invZetaP ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂)
        (invZetaT ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂) = ζ₂ := by
  have hp_pos : 0 < invZetaP ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ := by rw [invZetaP_def]; positivity
  let d := z₂ - z₁
  have hp_eq : invZetaP ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ =
      ε ^ ((χ₁ - χ₂) / d) * l₁ ^ (1 / d) * l₂ ^ (-(1 / d)) *
        ζ₁ ^ (-(z₁ / d)) * ζ₂ ^ (z₂ / d) := by
    rw [invZetaP_def, div_eq_mul_inv, mul_inv, mul_inv]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_neg_one l₂, ← Real.rpow_neg (le_of_lt hε),
      ← Real.rpow_neg (le_of_lt hζ₁),
      ← Real.rpow_mul (le_of_lt hε), ← Real.rpow_mul (le_of_lt hζ₂),
      ← Real.rpow_mul (le_of_lt hε), ← Real.rpow_mul (le_of_lt hl₂),
      ← Real.rpow_mul (le_of_lt hζ₁)]
    have hεc : ε ^ (χ₁ * (1 / d)) * ε ^ (-χ₂ * (1 / d)) = ε ^ ((χ₁ - χ₂) / d) := by
      rw [← Real.rpow_add hε]; congr 1; ring
    calc
      ε ^ (χ₁ * (1 / d)) * l₁ ^ (1 / d) * ζ₂ ^ (z₂ * (1 / d)) *
          (ε ^ (-χ₂ * (1 / d)) * l₂ ^ (-1 * (1 / d)) * ζ₁ ^ (-z₁ * (1 / d)))
          = (ε ^ (χ₁ * (1 / d)) * ε ^ (-χ₂ * (1 / d))) * l₁ ^ (1 / d) *
              l₂ ^ (-(1 / d)) * ζ₁ ^ (-(z₁ / d)) * ζ₂ ^ (z₂ / d) := by
            simp only [d, div_eq_mul_inv, neg_mul, one_mul]; ring
      _ = ε ^ ((χ₁ - χ₂) / d) * l₁ ^ (1 / d) * l₂ ^ (-(1 / d)) *
            ζ₁ ^ (-(z₁ / d)) * ζ₂ ^ (z₂ / d) := by rw [hεc]
  have ht_eq : invZetaT ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ =
      ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * l₁ ^ (-(z₂ / d)) * l₂ ^ (z₁ / d) *
        ζ₁ ^ (z₁ * z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d)) := by
    rw [invZetaT_def]
    have ht1 : (ζ₁ ^ z₁ / (ε ^ χ₁ * l₁)) ^ (z₂ / d) =
        ζ₁ ^ (z₁ * z₂ / d) * ε ^ (-χ₁ * (z₂ / d)) * l₁ ^ (-(z₂ / d)) := by
      rw [div_eq_mul_inv, mul_inv,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_neg (le_of_lt hε), ← Real.rpow_neg_one l₁,
        ← Real.rpow_mul (le_of_lt hζ₁), ← Real.rpow_mul (le_of_lt hε),
        ← Real.rpow_mul (le_of_lt hl₁),
        show z₁ * (z₂ / d) = z₁ * z₂ / d by ring,
        show (-1 : ℝ) * (z₂ / d) = -(z₂ / d) by ring]
      ring
    have ht2 : (ε ^ χ₂ * l₂ / ζ₂ ^ z₂) ^ (z₁ / d) =
        ε ^ (χ₂ * (z₁ / d)) * l₂ ^ (z₁ / d) * ζ₂ ^ (-(z₁ * z₂ / d)) := by
      rw [div_eq_mul_inv,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_neg (le_of_lt hζ₂),
        ← Real.rpow_mul (le_of_lt hε), ← Real.rpow_mul (le_of_lt hζ₂),
        show (-z₂) * (z₁ / d) = -(z₁ * z₂ / d) by ring]
    rw [ht1, ht2]
    have hεc : ε ^ χ * ε ^ (-χ₁ * (z₂ / d)) * ε ^ (χ₂ * (z₁ / d)) =
        ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) := by
      rw [← Real.rpow_add hε, ← Real.rpow_add hε]
      congr 1; ring
    calc
      ε ^ χ * (ζ₁ ^ (z₁ * z₂ / d) * ε ^ (-χ₁ * (z₂ / d)) * l₁ ^ (-(z₂ / d))) *
          (ε ^ (χ₂ * (z₁ / d)) * l₂ ^ (z₁ / d) * ζ₂ ^ (-(z₁ * z₂ / d)))
          = (ε ^ χ * ε ^ (-χ₁ * (z₂ / d)) * ε ^ (χ₂ * (z₁ / d))) *
              l₁ ^ (-(z₂ / d)) * l₂ ^ (z₁ / d) * ζ₁ ^ (z₁ * z₂ / d) *
              ζ₂ ^ (-(z₁ * z₂ / d)) := by ring
      _ = ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * l₁ ^ (-(z₂ / d)) * l₂ ^ (z₁ / d) *
            ζ₁ ^ (z₁ * z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d)) := by rw [hεc]
  have h1 : zetaVar ε χ χ₁ z₁ l₁
      (invZetaP ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂)
      (invZetaT ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂) = ζ₁ := by
    rw [zetaVar_def, abs_of_pos hp_pos, hp_eq, ht_eq]
    have hl1_pow : l₁ * (ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * l₁ ^ (-(z₂ / d)) *
        l₂ ^ (z₁ / d) * ζ₁ ^ (z₁ * z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d))) =
        ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * l₁ ^ (1 - z₂ / d) *
          l₂ ^ (z₁ / d) * ζ₁ ^ (z₁ * z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d)) := by
      have hl1a : l₁ * l₁ ^ (-(z₂ / d)) = l₁ ^ (1 - z₂ / d) := by
        rw [show (1 - z₂ / d : ℝ) = 1 + -(z₂ / d) by ring, Real.rpow_add hl₁, Real.rpow_one]
      calc
        l₁ * (ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * l₁ ^ (-(z₂ / d)) *
            l₂ ^ (z₁ / d) * ζ₁ ^ (z₁ * z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d)))
            = ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * (l₁ * l₁ ^ (-(z₂ / d))) *
                l₂ ^ (z₁ / d) * ζ₁ ^ (z₁ * z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d)) := by ring
        _ = ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * l₁ ^ (1 - z₂ / d) *
              l₂ ^ (z₁ / d) * ζ₁ ^ (z₁ * z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d)) := by rw [hl1a]
    rw [hl1_pow,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (le_of_lt hε), ← Real.rpow_mul (le_of_lt hl₁),
      ← Real.rpow_mul (le_of_lt hl₂), ← Real.rpow_mul (le_of_lt hζ₁),
      ← Real.rpow_mul (le_of_lt hζ₂)]
    have hεp : ε ^ ((χ₁ - χ) / z₁) * ε ^ ((χ₁ - χ₂) / d) *
        ε ^ ((χ + (χ₂ * z₁ - χ₁ * z₂) / d) * (1 / z₁)) = 1 := by
      rw [← Real.rpow_add hε, ← Real.rpow_add hε]
      have hz : (χ₁ - χ) / z₁ + (χ₁ - χ₂) / d +
          (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * (1 / z₁) = 0 := by
        dsimp only [d]; field_simp [hz₁, hz12]; ring
      rw [hz, Real.rpow_zero]
    have hl1p : l₁ ^ (1 / d) * l₁ ^ ((1 - z₂ / d) * (1 / z₁)) = 1 := by
      rw [← Real.rpow_add hl₁]
      have hz : 1 / d + (1 - z₂ / d) * (1 / z₁) = 0 := by
        dsimp only [d]; field_simp [hz₁, hz12]; ring
      rw [hz, Real.rpow_zero]
    have hl2p : l₂ ^ (-(1 / d)) * l₂ ^ ((z₁ / d) * (1 / z₁)) = 1 := by
      rw [← Real.rpow_add hl₂]
      have hz : -(1 / d) + (z₁ / d) * (1 / z₁) = 0 := by field_simp [hz₁, hz12]; ring
      rw [hz, Real.rpow_zero]
    have hζ2p : ζ₂ ^ (z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d) * (1 / z₁)) = 1 := by
      rw [← Real.rpow_add hζ₂]
      have hz : z₂ / d + -(z₁ * z₂ / d) * (1 / z₁) = 0 := by field_simp [hz₁, hz12]; ring
      rw [hz, Real.rpow_zero]
    have hζ1p : ζ₁ ^ (-(z₁ / d)) * ζ₁ ^ (z₁ * z₂ / d * (1 / z₁)) = ζ₁ := by
      rw [← Real.rpow_add hζ₁]
      have ho : -(z₁ / d) + z₁ * z₂ / d * (1 / z₁) = 1 := by
        dsimp only [d]; field_simp [hz₁, hz12]; ring
      rw [ho, Real.rpow_one]
    calc
      ε ^ ((χ₁ - χ) / z₁) * (ε ^ ((χ₁ - χ₂) / d) * l₁ ^ (1 / d) * l₂ ^ (-(1 / d)) *
          ζ₁ ^ (-(z₁ / d)) * ζ₂ ^ (z₂ / d)) *
          (ε ^ ((χ + (χ₂ * z₁ - χ₁ * z₂) / d) * (1 / z₁)) *
            l₁ ^ ((1 - z₂ / d) * (1 / z₁)) * l₂ ^ ((z₁ / d) * (1 / z₁)) *
            ζ₁ ^ (z₁ * z₂ / d * (1 / z₁)) * ζ₂ ^ (-(z₁ * z₂ / d) * (1 / z₁)))
          = (ε ^ ((χ₁ - χ) / z₁) * ε ^ ((χ₁ - χ₂) / d) *
              ε ^ ((χ + (χ₂ * z₁ - χ₁ * z₂) / d) * (1 / z₁))) *
            (l₁ ^ (1 / d) * l₁ ^ ((1 - z₂ / d) * (1 / z₁))) *
            (l₂ ^ (-(1 / d)) * l₂ ^ ((z₁ / d) * (1 / z₁))) *
            (ζ₂ ^ (z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d) * (1 / z₁))) *
            (ζ₁ ^ (-(z₁ / d)) * ζ₁ ^ (z₁ * z₂ / d * (1 / z₁))) := by ring
      _ = 1 * 1 * 1 * 1 * ζ₁ := by rw [hεp, hl1p, hl2p, hζ2p, hζ1p]
      _ = ζ₁ := by ring
  have h2 : zetaVar ε χ χ₂ z₂ l₂
      (invZetaP ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂)
      (invZetaT ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂) = ζ₂ := by
    rw [zetaVar_def, abs_of_pos hp_pos, hp_eq, ht_eq]
    have hl2_pow : l₂ * (ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * l₁ ^ (-(z₂ / d)) *
        l₂ ^ (z₁ / d) * ζ₁ ^ (z₁ * z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d))) =
        ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * l₁ ^ (-(z₂ / d)) *
          l₂ ^ (1 + z₁ / d) * ζ₁ ^ (z₁ * z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d)) := by
      have hl2a : l₂ * l₂ ^ (z₁ / d) = l₂ ^ (1 + z₁ / d) := by
        rw [Real.rpow_add hl₂, Real.rpow_one]
      calc
        l₂ * (ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * l₁ ^ (-(z₂ / d)) *
            l₂ ^ (z₁ / d) * ζ₁ ^ (z₁ * z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d)))
            = ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * l₁ ^ (-(z₂ / d)) *
                (l₂ * l₂ ^ (z₁ / d)) * ζ₁ ^ (z₁ * z₂ / d) *
                ζ₂ ^ (-(z₁ * z₂ / d)) := by ring
        _ = ε ^ (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * l₁ ^ (-(z₂ / d)) *
              l₂ ^ (1 + z₁ / d) * ζ₁ ^ (z₁ * z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d)) := by rw [hl2a]
    rw [hl2_pow,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (le_of_lt hε), ← Real.rpow_mul (le_of_lt hl₁),
      ← Real.rpow_mul (le_of_lt hl₂), ← Real.rpow_mul (le_of_lt hζ₁),
      ← Real.rpow_mul (le_of_lt hζ₂)]
    have hεp : ε ^ ((χ₂ - χ) / z₂) * ε ^ ((χ₁ - χ₂) / d) *
        ε ^ ((χ + (χ₂ * z₁ - χ₁ * z₂) / d) * (1 / z₂)) = 1 := by
      rw [← Real.rpow_add hε, ← Real.rpow_add hε]
      have hz : (χ₂ - χ) / z₂ + (χ₁ - χ₂) / d +
          (χ + (χ₂ * z₁ - χ₁ * z₂) / d) * (1 / z₂) = 0 := by
        dsimp only [d]; field_simp [hz₂, hz12]; ring
      rw [hz, Real.rpow_zero]
    have hl1p : l₁ ^ (1 / d) * l₁ ^ (-(z₂ / d) * (1 / z₂)) = 1 := by
      rw [← Real.rpow_add hl₁]
      have hz : 1 / d + -(z₂ / d) * (1 / z₂) = 0 := by field_simp [hz₂, hz12]; ring
      rw [hz, Real.rpow_zero]
    have hl2p : l₂ ^ (-(1 / d)) * l₂ ^ ((1 + z₁ / d) * (1 / z₂)) = 1 := by
      rw [← Real.rpow_add hl₂]
      have hz : -(1 / d) + (1 + z₁ / d) * (1 / z₂) = 0 := by
        dsimp only [d]; field_simp [hz₂, hz12]; ring
      rw [hz, Real.rpow_zero]
    have hζ1p : ζ₁ ^ (-(z₁ / d)) * ζ₁ ^ (z₁ * z₂ / d * (1 / z₂)) = 1 := by
      rw [← Real.rpow_add hζ₁]
      have hz : -(z₁ / d) + z₁ * z₂ / d * (1 / z₂) = 0 := by field_simp [hz₂, hz12]; ring
      rw [hz, Real.rpow_zero]
    have hζ2p : ζ₂ ^ (z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d) * (1 / z₂)) = ζ₂ := by
      rw [← Real.rpow_add hζ₂]
      have ho : z₂ / d + -(z₁ * z₂ / d) * (1 / z₂) = 1 := by
        dsimp only [d]; field_simp [hz₂, hz12]; ring
      rw [ho, Real.rpow_one]
    calc
      ε ^ ((χ₂ - χ) / z₂) * (ε ^ ((χ₁ - χ₂) / d) * l₁ ^ (1 / d) * l₂ ^ (-(1 / d)) *
          ζ₁ ^ (-(z₁ / d)) * ζ₂ ^ (z₂ / d)) *
          (ε ^ ((χ + (χ₂ * z₁ - χ₁ * z₂) / d) * (1 / z₂)) *
            l₁ ^ (-(z₂ / d) * (1 / z₂)) * l₂ ^ ((1 + z₁ / d) * (1 / z₂)) *
            ζ₁ ^ (z₁ * z₂ / d * (1 / z₂)) * ζ₂ ^ (-(z₁ * z₂ / d) * (1 / z₂)))
          = (ε ^ ((χ₂ - χ) / z₂) * ε ^ ((χ₁ - χ₂) / d) *
              ε ^ ((χ + (χ₂ * z₁ - χ₁ * z₂) / d) * (1 / z₂))) *
            (l₁ ^ (1 / d) * l₁ ^ (-(z₂ / d) * (1 / z₂))) *
            (l₂ ^ (-(1 / d)) * l₂ ^ ((1 + z₁ / d) * (1 / z₂))) *
            (ζ₁ ^ (-(z₁ / d)) * ζ₁ ^ (z₁ * z₂ / d * (1 / z₂))) *
            (ζ₂ ^ (z₂ / d) * ζ₂ ^ (-(z₁ * z₂ / d) * (1 / z₂))) := by ring
      _ = 1 * 1 * 1 * 1 * ζ₂ := by rw [hεp, hl1p, hl2p, hζ1p, hζ2p]
      _ = ζ₂ := by ring
  exact ⟨h1, h2⟩

/-- Right-inverse identity for the repaired space-time scaling map `(invZetaP, invZetaT)` when
$z_1 \neq z_2$ and all arguments are positive. -/
theorem zetaVar_invZeta {ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ : ℝ}
    (hε : 0 < ε) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hζ₁ : 0 < ζ₁) (hζ₂ : 0 < ζ₂)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz12 : z₂ - z₁ ≠ 0) :
    zetaVar ε χ χ₁ z₁ l₁
        (invZetaP ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂)
        (invZetaT ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂) = ζ₁ ∧
      zetaVar ε χ χ₂ z₂ l₂
        (invZetaP ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂)
        (invZetaT ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂) = ζ₂ :=
  rpow_cancel_pair hε hl₁ hl₂ hζ₁ hζ₂ hz₁ hz₂ hz12

/-- Left-inverse identity showing `(invZetaP, invZetaT)` recovers $(p, t)$ for $p, t > 0$ when
$z_1 \neq z_2$. -/
theorem invZeta_zetaVar {ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ p t : ℝ}
    (hε : 0 < ε) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hp : 0 < p) (ht : 0 < t)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz12 : z₂ - z₁ ≠ 0) :
    invZetaP ε χ₁ χ₂ z₁ z₂ l₁ l₂
        (zetaVar ε χ χ₁ z₁ l₁ p t) (zetaVar ε χ χ₂ z₂ l₂ p t) = p ∧
      invZetaT ε χ χ₁ χ₂ z₁ z₂ l₁ l₂
        (zetaVar ε χ χ₁ z₁ l₁ p t) (zetaVar ε χ χ₂ z₂ l₂ p t) = t := by
  let ζ₁ := zetaVar ε χ χ₁ z₁ l₁ p t
  let ζ₂ := zetaVar ε χ χ₂ z₂ l₂ p t
  have hpow1 : ζ₁ ^ z₁ = ε ^ (χ₁ - χ) * p ^ z₁ * l₁ * t := by
    dsimp [ζ₁]
    rw [zetaVar_def, abs_of_pos hp]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (le_of_lt hε), ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ hz₁, one_div_mul_cancel hz₁, Real.rpow_one]
    ring
  have hpow2 : ζ₂ ^ z₂ = ε ^ (χ₂ - χ) * p ^ z₂ * l₂ * t := by
    dsimp [ζ₂]
    rw [zetaVar_def, abs_of_pos hp]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (le_of_lt hε), ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ hz₂, one_div_mul_cancel hz₂, Real.rpow_one]
    ring
  have hp_rec : invZetaP ε χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ = p := by
    rw [invZetaP_def, hpow1, hpow2]
    have hfrac : (ε ^ χ₁ * l₁ * (ε ^ (χ₂ - χ) * p ^ z₂ * l₂ * t)) /
        (ε ^ χ₂ * l₂ * (ε ^ (χ₁ - χ) * p ^ z₁ * l₁ * t)) = p ^ (z₂ - z₁) := by
      have hε1 : ε ^ χ₁ * ε ^ (χ₂ - χ) = ε ^ χ₂ * ε ^ (χ₁ - χ) := by
        rw [← Real.rpow_add hε, ← Real.rpow_add hε]; congr 1; ring
      have hpsub : p ^ z₂ / p ^ z₁ = p ^ (z₂ - z₁) := (Real.rpow_sub hp z₂ z₁).symm
      calc
        (ε ^ χ₁ * l₁ * (ε ^ (χ₂ - χ) * p ^ z₂ * l₂ * t)) /
            (ε ^ χ₂ * l₂ * (ε ^ (χ₁ - χ) * p ^ z₁ * l₁ * t))
            = ((ε ^ χ₁ * ε ^ (χ₂ - χ)) * l₁ * l₂ * t * p ^ z₂) /
                ((ε ^ χ₂ * ε ^ (χ₁ - χ)) * l₁ * l₂ * t * p ^ z₁) := by ring
        _ = p ^ z₂ / p ^ z₁ := by
              rw [hε1]
              have hne : ε ^ χ₂ * ε ^ (χ₁ - χ) * l₁ * l₂ * t ≠ 0 := by positivity
              field_simp [hne]
        _ = p ^ (z₂ - z₁) := hpsub
    rw [hfrac, ← Real.rpow_mul (le_of_lt hp), mul_one_div_cancel hz12, Real.rpow_one]
  have ht_rec : invZetaT ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ ζ₁ ζ₂ = t := by
    rw [invZetaT_def, hpow1, hpow2]
    have hq1 : (ε ^ (χ₁ - χ) * p ^ z₁ * l₁ * t) / (ε ^ χ₁ * l₁) = ε ^ (-χ) * p ^ z₁ * t := by
      have hε1 : ε ^ (χ₁ - χ) / ε ^ χ₁ = ε ^ (-χ) := by
        rw [← Real.rpow_sub hε]; congr 1; ring
      calc
        (ε ^ (χ₁ - χ) * p ^ z₁ * l₁ * t) / (ε ^ χ₁ * l₁)
            = (ε ^ (χ₁ - χ) / ε ^ χ₁) * (l₁ / l₁) * p ^ z₁ * t := by ring
        _ = ε ^ (-χ) * p ^ z₁ * t := by rw [div_self (ne_of_gt hl₁), mul_one, hε1]
    have hq2 : (ε ^ χ₂ * l₂) / (ε ^ (χ₂ - χ) * p ^ z₂ * l₂ * t) =
        ε ^ χ * p ^ (-z₂) * t ^ (-1 : ℝ) := by
      have hε2 : ε ^ χ₂ / ε ^ (χ₂ - χ) = ε ^ χ := by
        rw [← Real.rpow_sub hε]; congr 1; ring
      calc
        (ε ^ χ₂ * l₂) / (ε ^ (χ₂ - χ) * p ^ z₂ * l₂ * t)
            = (ε ^ χ₂ / ε ^ (χ₂ - χ)) * (l₂ / l₂) * (p ^ z₂)⁻¹ * t⁻¹ := by ring
        _ = ε ^ χ * p ^ (-z₂) * t ^ (-1 : ℝ) := by
              rw [div_self (ne_of_gt hl₂), mul_one, hε2, ← Real.rpow_neg (le_of_lt hp),
                Real.rpow_neg_one]
    rw [hq1, hq2]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul (le_of_lt hε), ← Real.rpow_mul (le_of_lt hp),
      ← Real.rpow_mul (le_of_lt hε), ← Real.rpow_mul (le_of_lt hp),
      ← Real.rpow_mul (le_of_lt ht)]
    have hεc : ε ^ χ * ε ^ (-χ * (z₂ / (z₂ - z₁))) * ε ^ (χ * (z₁ / (z₂ - z₁))) = 1 := by
      have h1 : ε ^ χ = ε ^ χ := rfl
      rw [← Real.rpow_add hε, ← Real.rpow_add hε]
      have hz : χ + -χ * (z₂ / (z₂ - z₁)) + χ * (z₁ / (z₂ - z₁)) = 0 := by
        field_simp [hz12]; ring
      rw [hz, Real.rpow_zero]
    have hpc : p ^ (z₁ * (z₂ / (z₂ - z₁))) * p ^ (-z₂ * (z₁ / (z₂ - z₁))) = 1 := by
      rw [← Real.rpow_add hp]
      have hz : z₁ * (z₂ / (z₂ - z₁)) + -z₂ * (z₁ / (z₂ - z₁)) = 0 := by
        field_simp [hz12]; ring
      rw [hz, Real.rpow_zero]
    have htc : t ^ (z₂ / (z₂ - z₁)) * t ^ (-1 * (z₁ / (z₂ - z₁))) = t := by
      rw [← Real.rpow_add ht]
      have ho : z₂ / (z₂ - z₁) + -1 * (z₁ / (z₂ - z₁)) = 1 := by
        field_simp [hz12]; ring
      rw [ho, Real.rpow_one]
    calc
      ε ^ χ * (ε ^ (-χ * (z₂ / (z₂ - z₁))) * p ^ (z₁ * (z₂ / (z₂ - z₁))) *
          t ^ (z₂ / (z₂ - z₁))) *
          (ε ^ (χ * (z₁ / (z₂ - z₁))) * p ^ (-z₂ * (z₁ / (z₂ - z₁))) *
            t ^ (-1 * (z₁ / (z₂ - z₁))))
          = (ε ^ χ * ε ^ (-χ * (z₂ / (z₂ - z₁))) * ε ^ (χ * (z₁ / (z₂ - z₁)))) *
              (p ^ (z₁ * (z₂ / (z₂ - z₁))) * p ^ (-z₂ * (z₁ / (z₂ - z₁)))) *
              (t ^ (z₂ / (z₂ - z₁)) * t ^ (-1 * (z₁ / (z₂ - z₁)))) := by ring
      _ = 1 * 1 * t := by rw [hεc, hpc, htc]
      _ = t := by ring
  exact ⟨hp_rec, ht_rec⟩

end ScalingTransformations

/-! ### Fourier-Laplace scaling variables and scaled mode coupling equation -/

section FLTScalingVariables

/-- Fourier-Laplace scaling variable $\tilde{u}_i(p, \omega) = l_i |p|^{z_i} / \omega$. -/
def scalVarTildeU (l z p ω : ℝ) : ℝ := l * |p| ^ z / ω

/-- Definitional expansion of `scalVarTildeU`. -/
theorem scalVarTildeU_def (l z p ω : ℝ) : scalVarTildeU l z p ω = l * |p| ^ z / ω := by rfl

/-- Inverse momentum $p(\tilde{u}_1, \tilde{u}_2) = (l_1 \tilde{u}_2 / (l_2 \tilde{u}_1))^
{1 / (z_2 - z_1)}$. -/
def invFLTP (z₁ z₂ l₁ l₂ u₁ u₂ : ℝ) : ℝ :=
  (l₁ * u₂ / (l₂ * u₁)) ^ (1 / (z₂ - z₁))

/-- Definitional expansion of `invFLTP`. -/
theorem invFLTP_def (z₁ z₂ l₁ l₂ u₁ u₂ : ℝ) :
    invFLTP z₁ z₂ l₁ l₂ u₁ u₂ = (l₁ * u₂ / (l₂ * u₁)) ^ (1 / (z₂ - z₁)) := by rfl

/-- Inverse frequency $\omega(\tilde{u}_1, \tilde{u}_2) = (l_1 / \tilde{u}_1)^{z_2 / (z_2 - z_1)}
(\tilde{u}_2 / l_2)^{z_1 / (z_2 - z_1)}$. -/
def invFLTOmega (z₁ z₂ l₁ l₂ u₁ u₂ : ℝ) : ℝ :=
  (l₁ / u₁) ^ (z₂ / (z₂ - z₁)) * (u₂ / l₂) ^ (z₁ / (z₂ - z₁))

/-- Definitional expansion of `invFLTOmega`. -/
theorem invFLTOmega_def (z₁ z₂ l₁ l₂ u₁ u₂ : ℝ) :
    invFLTOmega z₁ z₂ l₁ l₂ u₁ u₂ =
      (l₁ / u₁) ^ (z₂ / (z₂ - z₁)) * (u₂ / l₂) ^ (z₁ / (z₂ - z₁)) := by rfl

/-- Right-inverse identity for the Fourier-Laplace scaling map `(invFLTP, invFLTOmega)`. -/
theorem scalVarTildeU_invFLT {z₁ z₂ l₁ l₂ u₁ u₂ : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hz12 : z₂ - z₁ ≠ 0) :
    scalVarTildeU l₁ z₁ (invFLTP z₁ z₂ l₁ l₂ u₁ u₂) (invFLTOmega z₁ z₂ l₁ l₂ u₁ u₂) = u₁ ∧
      scalVarTildeU l₂ z₂ (invFLTP z₁ z₂ l₁ l₂ u₁ u₂) (invFLTOmega z₁ z₂ l₁ l₂ u₁ u₂) = u₂ := by
  have hp_pos : 0 < invFLTP z₁ z₂ l₁ l₂ u₁ u₂ := by rw [invFLTP_def]; positivity
  let d := z₂ - z₁
  let r := l₁ * u₂ / (l₂ * u₁)
  have hr : 0 < r := by dsimp [r]; positivity
  have h1 : scalVarTildeU l₁ z₁ (invFLTP z₁ z₂ l₁ l₂ u₁ u₂)
      (invFLTOmega z₁ z₂ l₁ l₂ u₁ u₂) = u₁ := by
    rw [scalVarTildeU_def, abs_of_pos hp_pos, invFLTP_def, invFLTOmega_def]
    change l₁ * (r ^ (1 / d)) ^ z₁ / ((l₁ / u₁) ^ (z₂ / d) * (u₂ / l₂) ^ (z₁ / d)) = u₁
    rw [← Real.rpow_mul (le_of_lt hr), one_div_mul_eq_div]
    have hr_split : r ^ (z₁ / d) = (l₁ / u₁) ^ (z₁ / d) * (u₂ / l₂) ^ (z₁ / d) := by
      have hrm : r = (l₁ / u₁) * (u₂ / l₂) := by dsimp [r]; ring
      rw [hrm, Real.mul_rpow (by positivity) (by positivity)]
    rw [hr_split]
    have hdiv : (l₁ / u₁) ^ (z₁ / d) / (l₁ / u₁) ^ (z₂ / d) = (l₁ / u₁) ^ (-1 : ℝ) := by
      rw [← Real.rpow_sub (by positivity)]
      have hexp : z₁ / d - z₂ / d = -1 := by dsimp [d]; field_simp [hz12]; ring
      rw [hexp]
    have hu2_ne : (u₂ / l₂) ^ (z₁ / d) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
    calc
      l₁ * ((l₁ / u₁) ^ (z₁ / d) * (u₂ / l₂) ^ (z₁ / d)) /
          ((l₁ / u₁) ^ (z₂ / d) * (u₂ / l₂) ^ (z₁ / d))
          = l₁ * ((l₁ / u₁) ^ (z₁ / d) / (l₁ / u₁) ^ (z₂ / d)) *
              ((u₂ / l₂) ^ (z₁ / d) / (u₂ / l₂) ^ (z₁ / d)) := by ring
      _ = l₁ * (l₁ / u₁) ^ (-1 : ℝ) * 1 := by rw [hdiv, div_self hu2_ne]
      _ = l₁ * (u₁ / l₁) := by rw [Real.rpow_neg_one, inv_div, mul_one]
      _ = u₁ := by field_simp [ne_of_gt hl₁]
  have h2 : scalVarTildeU l₂ z₂ (invFLTP z₁ z₂ l₁ l₂ u₁ u₂)
      (invFLTOmega z₁ z₂ l₁ l₂ u₁ u₂) = u₂ := by
    rw [scalVarTildeU_def, abs_of_pos hp_pos, invFLTP_def, invFLTOmega_def]
    change l₂ * (r ^ (1 / d)) ^ z₂ / ((l₁ / u₁) ^ (z₂ / d) * (u₂ / l₂) ^ (z₁ / d)) = u₂
    rw [← Real.rpow_mul (le_of_lt hr), one_div_mul_eq_div]
    have hr_split : r ^ (z₂ / d) = (l₁ / u₁) ^ (z₂ / d) * (u₂ / l₂) ^ (z₂ / d) := by
      have hrm : r = (l₁ / u₁) * (u₂ / l₂) := by dsimp [r]; ring
      rw [hrm, Real.mul_rpow (by positivity) (by positivity)]
    rw [hr_split]
    have hdiv : (u₂ / l₂) ^ (z₂ / d) / (u₂ / l₂) ^ (z₁ / d) = (u₂ / l₂) ^ (1 : ℝ) := by
      rw [← Real.rpow_sub (by positivity)]
      have hexp : z₂ / d - z₁ / d = 1 := by dsimp [d]; field_simp [hz12]
      rw [hexp]
    have hl1_ne : (l₁ / u₁) ^ (z₂ / d) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
    calc
      l₂ * ((l₁ / u₁) ^ (z₂ / d) * (u₂ / l₂) ^ (z₂ / d)) /
          ((l₁ / u₁) ^ (z₂ / d) * (u₂ / l₂) ^ (z₁ / d))
          = l₂ * ((u₂ / l₂) ^ (z₂ / d) / (u₂ / l₂) ^ (z₁ / d)) *
              ((l₁ / u₁) ^ (z₂ / d) / (l₁ / u₁) ^ (z₂ / d)) := by ring
      _ = l₂ * (u₂ / l₂) ^ (1 : ℝ) * 1 := by rw [hdiv, div_self hl1_ne]
      _ = l₂ * (u₂ / l₂) := by rw [Real.rpow_one, mul_one]
      _ = u₂ := by field_simp [ne_of_gt hl₂]
  exact ⟨h1, h2⟩

/-- Left-inverse identity showing `(invFLTP, invFLTOmega)` recovers $(p, \omega)$ for
$p, \omega > 0$ when $z_1 \neq z_2$. -/
theorem invFLT_scalVarTildeU {z₁ z₂ l₁ l₂ p ω : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hp : 0 < p) (hω : 0 < ω) (hz12 : z₂ - z₁ ≠ 0) :
    invFLTP z₁ z₂ l₁ l₂ (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) = p ∧
      invFLTOmega z₁ z₂ l₁ l₂ (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) = ω := by
  have hp_rec : invFLTP z₁ z₂ l₁ l₂ (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) = p := by
    rw [invFLTP_def, scalVarTildeU_def, scalVarTildeU_def, abs_of_pos hp]
    have hfrac : (l₁ * (l₂ * p ^ z₂ / ω)) / (l₂ * (l₁ * p ^ z₁ / ω)) = p ^ (z₂ - z₁) := by
      have hne : l₁ * l₂ ≠ 0 := ne_of_gt (mul_pos hl₁ hl₂)
      have hωne : ω ≠ 0 := ne_of_gt hω
      have hdiv :
          (l₁ * (l₂ * p ^ z₂ / ω)) / (l₂ * (l₁ * p ^ z₁ / ω)) = p ^ z₂ / p ^ z₁ := by
        field_simp [hne, hωne]
      rw [hdiv, ← Real.rpow_sub hp]
    rw [hfrac, ← Real.rpow_mul (le_of_lt hp), mul_one_div_cancel hz12, Real.rpow_one]
  have hω_rec :
      invFLTOmega z₁ z₂ l₁ l₂ (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) = ω := by
    rw [invFLTOmega_def, scalVarTildeU_def, scalVarTildeU_def, abs_of_pos hp]
    have hq1 : l₁ / (l₁ * p ^ z₁ / ω) = ω * p ^ (-z₁) := by
      rw [Real.rpow_neg (le_of_lt hp)]
      field_simp [ne_of_gt hl₁, ne_of_gt hω]
    have hq2 : (l₂ * p ^ z₂ / ω) / l₂ = ω ^ (-1 : ℝ) * p ^ z₂ := by
      rw [Real.rpow_neg_one]
      field_simp [ne_of_gt hl₂, ne_of_gt hω]
    rw [hq1, hq2]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (le_of_lt hp), ← Real.rpow_mul (le_of_lt hω),
      ← Real.rpow_mul (le_of_lt hp)]
    have hωc : ω ^ (z₂ / (z₂ - z₁)) * ω ^ (-1 * (z₁ / (z₂ - z₁))) = ω := by
      rw [← Real.rpow_add hω]
      have ho : z₂ / (z₂ - z₁) + -1 * (z₁ / (z₂ - z₁)) = 1 := by field_simp [hz12]; ring
      rw [ho, Real.rpow_one]
    have hpc : p ^ (-z₁ * (z₂ / (z₂ - z₁))) * p ^ (z₂ * (z₁ / (z₂ - z₁))) = 1 := by
      rw [← Real.rpow_add hp]
      have hz : -z₁ * (z₂ / (z₂ - z₁)) + z₂ * (z₁ / (z₂ - z₁)) = 0 := by field_simp [hz12]; ring
      rw [hz, Real.rpow_zero]
    calc
      ω ^ (z₂ / (z₂ - z₁)) * p ^ (-z₁ * (z₂ / (z₂ - z₁))) *
          (ω ^ (-1 * (z₁ / (z₂ - z₁))) * p ^ (z₂ * (z₁ / (z₂ - z₁))))
          = (ω ^ (z₂ / (z₂ - z₁)) * ω ^ (-1 * (z₁ / (z₂ - z₁)))) *
              (p ^ (-z₁ * (z₂ / (z₂ - z₁))) * p ^ (z₂ * (z₁ / (z₂ - z₁)))) := by ring
      _ = ω * 1 := by rw [hωc, hpc]
      _ = ω := mul_one ω
  exact ⟨hp_rec, hω_rec⟩

/-- Power-ratio identity `\label{pzo}`:
$|p|^z / \omega = (\tilde{u}_1 / l_1)^{(z_2 - z)/(z_2 - z_1)}
(\tilde{u}_2 / l_2)^{(z - z_1)/(z_2 - z_1)}$. -/
theorem abs_p_rpow_div_omega {z z₁ z₂ l₁ l₂ p ω : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hp : p ≠ 0) (hω : 0 < ω) (hz12 : z₂ - z₁ ≠ 0) :
    |p| ^ z / ω =
      (scalVarTildeU l₁ z₁ p ω / l₁) ^ ((z₂ - z) / (z₂ - z₁)) *
        (scalVarTildeU l₂ z₂ p ω / l₂) ^ ((z - z₁) / (z₂ - z₁)) := by
  have hpabs : 0 < |p| := abs_pos.mpr hp
  have h1 : scalVarTildeU l₁ z₁ p ω / l₁ = |p| ^ z₁ / ω := by
    rw [scalVarTildeU_def]; field_simp [ne_of_gt hl₁]
  have h2 : scalVarTildeU l₂ z₂ p ω / l₂ = |p| ^ z₂ / ω := by
    rw [scalVarTildeU_def]; field_simp [ne_of_gt hl₂]
  rw [h1, h2]
  have hd1 : |p| ^ z₁ / ω = |p| ^ z₁ * ω ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hd2 : |p| ^ z₂ / ω = |p| ^ z₂ * ω ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [hd1, hd2,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (le_of_lt hpabs), ← Real.rpow_mul (le_of_lt hω),
    ← Real.rpow_mul (le_of_lt hpabs), ← Real.rpow_mul (le_of_lt hω)]
  have hpc : |p| ^ (z₁ * ((z₂ - z) / (z₂ - z₁))) * |p| ^ (z₂ * ((z - z₁) / (z₂ - z₁))) =
      |p| ^ z := by
    rw [← Real.rpow_add hpabs]
    congr 1
    field_simp [hz12]
    ring
  have hωc : ω ^ (-1 * ((z₂ - z) / (z₂ - z₁))) * ω ^ (-1 * ((z - z₁) / (z₂ - z₁))) = ω⁻¹ := by
    rw [← Real.rpow_add hω, ← Real.rpow_neg_one ω]
    congr 1
    field_simp [hz12]
    ring
  symm
  calc
    |p| ^ (z₁ * ((z₂ - z) / (z₂ - z₁))) * ω ^ (-1 * ((z₂ - z) / (z₂ - z₁))) *
        (|p| ^ (z₂ * ((z - z₁) / (z₂ - z₁))) * ω ^ (-1 * ((z - z₁) / (z₂ - z₁))))
        = (|p| ^ (z₁ * ((z₂ - z) / (z₂ - z₁))) * |p| ^ (z₂ * ((z - z₁) / (z₂ - z₁)))) *
            (ω ^ (-1 * ((z₂ - z) / (z₂ - z₁))) * ω ^ (-1 * ((z - z₁) / (z₂ - z₁)))) := by ring
    _ = |p| ^ z * ω⁻¹ := by rw [hpc, hωc]
    _ = |p| ^ z / ω := (div_eq_mul_inv _ _).symm

/-- Memory integration cutoff $B(x, y) = \pi (l_1 y / (l_2 x))^{1 / (z_1 - z_2)}$. -/
def memBoundB (z₁ z₂ l₁ l₂ x y : ℝ) : ℝ :=
  Real.pi * (l₁ * y / (l₂ * x)) ^ (1 / (z₁ - z₂))

/-- Definitional expansion of `memBoundB`. -/
theorem memBoundB_def (z₁ z₂ l₁ l₂ x y : ℝ) :
    memBoundB z₁ z₂ l₁ l₂ x y = Real.pi * (l₁ * y / (l₂ * x)) ^ (1 / (z₁ - z₂)) := by rfl

/-- Positivity of $B(x, y)$ when $x, y, l_1, l_2 > 0$. -/
theorem memBoundB_pos {z₁ z₂ l₁ l₂ x y : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hx : 0 < x) (hy : 0 < y) :
    0 < memBoundB z₁ z₂ l₁ l₂ x y := by
  rw [memBoundB_def]
  exact mul_pos Real.pi_pos (Real.rpow_pos_of_pos (div_pos (mul_pos hl₁ hy) (mul_pos hl₂ hx)) _)

/-- At the scaling variables $(\tilde{u}_1(p, \omega), \tilde{u}_2(p, \omega))$, the cutoff equals
$B(\tilde{u}_1, \tilde{u}_2) = \pi / |p|$ when $z_1 \neq z_2$. -/
theorem memBoundB_eq_pi_div_abs_p {z₁ z₂ l₁ l₂ p ω : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hp : p ≠ 0) (hω : 0 < ω) (hz12 : z₂ - z₁ ≠ 0) :
    memBoundB z₁ z₂ l₁ l₂ (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) =
      Real.pi / |p| := by
  have hpabs : 0 < |p| := abs_pos.mpr hp
  rw [memBoundB_def, scalVarTildeU_def, scalVarTildeU_def]
  have hfrac : l₁ * (l₂ * |p| ^ z₂ / ω) / (l₂ * (l₁ * |p| ^ z₁ / ω)) = |p| ^ (z₂ - z₁) := by
    have hne : l₁ * l₂ ≠ 0 := ne_of_gt (mul_pos hl₁ hl₂)
    have hωne : ω ≠ 0 := ne_of_gt hω
    have hdiv : l₁ * (l₂ * |p| ^ z₂ / ω) / (l₂ * (l₁ * |p| ^ z₁ / ω)) = |p| ^ z₂ / |p| ^ z₁ := by
      field_simp [hne, hωne]
    rw [hdiv, ← Real.rpow_sub hpabs]
  rw [hfrac, ← Real.rpow_mul (le_of_lt hpabs)]
  have hexp : (z₂ - z₁) * (1 / (z₁ - z₂)) = -1 := by
    have h21 : z₁ - z₂ ≠ 0 := fun h ↦ hz12 (by linarith)
    field_simp [h21]
    ring
  rw [hexp, Real.rpow_neg_one, ← div_eq_mul_inv]

/-- Effective coupling constant $g = -2 b \rho (1 - \rho) = \check{G} K \varepsilon^{-\kappa}$. -/
def effCoupling (b ρ : ℝ) : ℝ := -2 * b * compressibility ρ

/-- Definitional expansion of `effCoupling`. -/
theorem effCoupling_def (b ρ : ℝ) : effCoupling b ρ = -2 * b * compressibility ρ := by rfl

/-- Relation $g = \check{G} K \varepsilon^{-\kappa}$ for bias $B = b \varepsilon^\kappa$. -/
theorem effCoupling_eq_couplingStrength {b ρ ε κ : ℝ} (hε : 0 < ε) :
    effCoupling b ρ = couplingStrength (b * ε ^ κ) * compressibility ρ * ε ^ (-κ) := by
  rw [effCoupling_def, couplingStrength_def]
  have hcancel : ε ^ κ * ε ^ (-κ) = 1 := by
    rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
  calc
    -2 * b * compressibility ρ = -2 * b * compressibility ρ * (ε ^ κ * ε ^ (-κ)) := by
      rw [hcancel, mul_one]
    _ = -2 * (b * ε ^ κ) * compressibility ρ * ε ^ (-κ) := by ring

/-- Auxiliary Laplace-rescaled function $\tilde{s}_\varepsilon(x, y)$. -/
def sTildeEps (ε χ χ₁ χ₂ z₁ z₂ : ℝ) (sε : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ),
    Real.exp (-τ) *
      sε ε ((ε ^ (χ₁ - χ) * x * τ) ^ (1 / z₁)) ((ε ^ (χ₂ - χ) * y * τ) ^ (1 / z₂))

/-- Definitional expansion of `sTildeEps`. -/
theorem sTildeEps_def (ε χ χ₁ χ₂ z₁ z₂ : ℝ) (sε : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) :
    sTildeEps ε χ χ₁ χ₂ z₁ z₂ sε x y =
      ∫ τ in Set.Ioi (0 : ℝ),
        Real.exp (-τ) *
          sε ε ((ε ^ (χ₁ - χ) * x * τ) ^ (1 / z₁)) ((ε ^ (χ₂ - χ) * y * τ) ^ (1 / z₂)) := by
  rfl

/-- Auxiliary memory function $\tilde{m}_\varepsilon(x, y)$. -/
def mTildeEps (ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ) (sε : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ),
    Real.exp (-τ) * (1 / (2 * Real.pi)) *
      ∫ q in (-(ε⁻¹ * memBoundB z₁ z₂ l₁ l₂ x y))..(ε⁻¹ * memBoundB z₁ z₂ l₁ l₂ x y),
        sε ε (q * (ε ^ (χ₁ - χ) * x * τ) ^ (1 / z₁))
          (q * (ε ^ (χ₂ - χ) * y * τ) ^ (1 / z₂)) *
        sε ε ((1 - q) * (ε ^ (χ₁ - χ) * x * τ) ^ (1 / z₁))
          ((1 - q) * (ε ^ (χ₂ - χ) * y * τ) ^ (1 / z₂))

/-- Definitional expansion of `mTildeEps`. -/
theorem mTildeEps_def (ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ : ℝ) (sε : ℝ → ℝ → ℝ → ℝ) (x y : ℝ) :
    mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ sε x y =
      ∫ τ in Set.Ioi (0 : ℝ),
        Real.exp (-τ) * (1 / (2 * Real.pi)) *
          ∫ q in (-(ε⁻¹ * memBoundB z₁ z₂ l₁ l₂ x y))..(ε⁻¹ * memBoundB z₁ z₂ l₁ l₂ x y),
            sε ε (q * (ε ^ (χ₁ - χ) * x * τ) ^ (1 / z₁))
              (q * (ε ^ (χ₂ - χ) * y * τ) ^ (1 / z₂)) *
            sε ε ((1 - q) * (ε ^ (χ₁ - χ) * x * τ) ^ (1 / z₁))
              ((1 - q) * (ε ^ (χ₂ - χ) * y * τ) ^ (1 / z₂)) := by
  rfl

/-- Exact scaling identity relating the Laplace-transformed DSF
$\tilde{S}_\varepsilon(\varepsilon p, \varepsilon^\chi \omega)$ to
$\tilde{s}_\varepsilon(\tilde{u}_1, \tilde{u}_2)$. -/
theorem laplace_DSF_eq_sTildeEps {K χ χ₁ χ₂ z₁ z₂ l₁ l₂ ε p ω : ℝ}
    {S sε : ℝ → ℝ → ℝ → ℝ}
    (hε : 0 < ε) (hω : 0 < ω) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (hscale : ∀ t > 0, S ε (ε * p) t =
      (K / Real.sqrt (2 * Real.pi)) *
        sε ε (ε ^ ((χ₁ - χ) / z₁) * scalVarU l₁ z₁ p (ε ^ χ * t))
          (ε ^ ((χ₂ - χ) / z₂) * scalVarU l₂ z₂ p (ε ^ χ * t))) :
    LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω) =
      (K / Real.sqrt (2 * Real.pi)) * ε ^ (-χ) * (1 / ω) *
        sTildeEps ε χ χ₁ χ₂ z₁ z₂ sε (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) := by
  have hεχ : 0 < ε ^ χ := Real.rpow_pos_of_pos hε χ
  have hc : 0 < ε ^ χ * ω := mul_pos hεχ hω
  rw [LaplaceTransform.realLaplaceTransform_def, sTildeEps_def]
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(ε ^ χ * ω) * t) * S ε (ε * p) t) =
      (K / Real.sqrt (2 * Real.pi)) *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-((ε ^ χ * ω) * t)) *
            sε ε ((ε ^ (χ₁ - χ) * scalVarTildeU l₁ z₁ p ω * (ε ^ χ * ω * t)) ^ (1 / z₁))
              ((ε ^ (χ₂ - χ) * scalVarTildeU l₂ z₂ p ω * (ε ^ χ * ω * t)) ^ (1 / z₂)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Set.mem_Ioi] at ht
    rw [hscale t ht]
    have hexp1 : ε ^ ((χ₁ - χ) / z₁) * scalVarU l₁ z₁ p (ε ^ χ * t) =
        (ε ^ (χ₁ - χ) * scalVarTildeU l₁ z₁ p ω * (ε ^ χ * ω * t)) ^ (1 / z₁) := by
      rw [scalVarU_def, scalVarTildeU_def]
      have harg : ε ^ (χ₁ - χ) * (l₁ * |p| ^ z₁ / ω) * (ε ^ χ * ω * t) =
          ε ^ (χ₁ - χ) * (l₁ * |p| ^ z₁ * (ε ^ χ * t)) := by
        field_simp [ne_of_gt hω]
      rw [harg]
      have hlpt : 0 ≤ l₁ * |p| ^ z₁ * (ε ^ χ * t) := by positivity
      rw [div_eq_mul_one_div, Real.rpow_mul (le_of_lt hε), ← Real.mul_rpow (by positivity) hlpt]
    have hexp2 : ε ^ ((χ₂ - χ) / z₂) * scalVarU l₂ z₂ p (ε ^ χ * t) =
        (ε ^ (χ₂ - χ) * scalVarTildeU l₂ z₂ p ω * (ε ^ χ * ω * t)) ^ (1 / z₂) := by
      rw [scalVarU_def, scalVarTildeU_def]
      have harg : ε ^ (χ₂ - χ) * (l₂ * |p| ^ z₂ / ω) * (ε ^ χ * ω * t) =
          ε ^ (χ₂ - χ) * (l₂ * |p| ^ z₂ * (ε ^ χ * t)) := by
        field_simp [ne_of_gt hω]
      rw [harg]
      have hlpt : 0 ≤ l₂ * |p| ^ z₂ * (ε ^ χ * t) := by positivity
      rw [div_eq_mul_one_div, Real.rpow_mul (le_of_lt hε), ← Real.mul_rpow (by positivity) hlpt]
    rw [hexp1, hexp2, neg_mul]
    ring
  rw [hcongr]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi (a := (0 : ℝ)) (b := ε ^ χ * ω)
    (fun τ ↦ Real.exp (-τ) *
      sε ε ((ε ^ (χ₁ - χ) * scalVarTildeU l₁ z₁ p ω * τ) ^ (1 / z₁))
        ((ε ^ (χ₂ - χ) * scalVarTildeU l₂ z₂ p ω * τ) ^ (1 / z₂))) hc
  simp only [mul_zero, smul_eq_mul] at hsub
  have hsub' : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(ε ^ χ * ω * t)) *
      sε ε ((ε ^ (χ₁ - χ) * scalVarTildeU l₁ z₁ p ω * (ε ^ χ * ω * t)) ^ (1 / z₁))
        ((ε ^ (χ₂ - χ) * scalVarTildeU l₂ z₂ p ω * (ε ^ χ * ω * t)) ^ (1 / z₂))) =
      (ε ^ χ * ω)⁻¹ * ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) *
        sε ε ((ε ^ (χ₁ - χ) * scalVarTildeU l₁ z₁ p ω * τ) ^ (1 / z₁))
          ((ε ^ (χ₂ - χ) * scalVarTildeU l₂ z₂ p ω * τ) ^ (1 / z₂)) := hsub
  rw [hsub', Real.rpow_neg (le_of_lt hε)]
  ring

private theorem scalVarU_mul_factor {χ χi zi li ui ε p ω : ℝ}
    (hε : 0 < ε) (hω : 0 < ω) (hli : 0 < li) (hp : 0 < p) (hzi : zi ≠ 0)
    (hui : ui = scalVarTildeU li zi p ω) (r t : ℝ) (ht : 0 < t) :
    ε ^ ((χi - χ) / zi) * scalVarU li zi (p * r) (ε ^ χ * t) =
      |r| * (ε ^ (χi - χ) * ui * (ε ^ χ * ω * t)) ^ (1 / zi) := by
  rw [scalVarU_def, hui, scalVarTildeU_def, abs_mul, abs_of_pos hp]
  have harg : (p * |r|) ^ zi = |r| ^ zi * p ^ zi := by
    rw [mul_comm p |r|, Real.mul_rpow (abs_nonneg r) (le_of_lt hp)]
  rw [harg]
  have hrhs : ε ^ (χi - χ) * (li * p ^ zi / ω) * (ε ^ χ * ω * t) =
      ε ^ (χi - χ) * (li * p ^ zi * (ε ^ χ * t)) := by
    field_simp [ne_of_gt hω]
  rw [hrhs]
  have hlpt : 0 ≤ li * p ^ zi * (ε ^ χ * t) := by positivity
  have hεχt : 0 ≤ ε ^ (χi - χ) := by positivity
  have hrpow_r : (|r| ^ zi) ^ (1 / zi) = |r| := by
    rw [← Real.rpow_mul (abs_nonneg r), mul_one_div_cancel hzi, Real.rpow_one]
  calc
    ε ^ ((χi - χ) / zi) * (li * (|r| ^ zi * p ^ zi) * (ε ^ χ * t)) ^ (1 / zi)
        = ε ^ ((χi - χ) / zi) * (|r| ^ zi * (li * p ^ zi * (ε ^ χ * t))) ^ (1 / zi) := by
          ring_nf
    _ = ε ^ ((χi - χ) / zi) *
          ((|r| ^ zi) ^ (1 / zi) * (li * p ^ zi * (ε ^ χ * t)) ^ (1 / zi)) := by
          rw [Real.mul_rpow (by positivity) hlpt]
    _ = |r| * (ε ^ ((χi - χ) / zi) * (li * p ^ zi * (ε ^ χ * t)) ^ (1 / zi)) := by
          rw [hrpow_r]; ring
    _ = |r| * (ε ^ (χi - χ) * (li * p ^ zi * (ε ^ χ * t))) ^ (1 / zi) := by
          congr 1
          rw [div_eq_mul_one_div, Real.rpow_mul (le_of_lt hε), ← Real.mul_rpow hεχt hlpt]

/-- Exact scaling identity relating the Laplace memory integral
$\tilde{M}_\varepsilon(\varepsilon p, \varepsilon^\chi \omega)$ to
$\tilde{m}_\varepsilon(\tilde{u}_1, \tilde{u}_2)$ under the scaling representation
`\label{DSFepspt}` and evenness $s_\varepsilon(-x, -y) = s_\varepsilon(x, y)$. -/
theorem memoryLFT_eq_mTildeEps {K χ χ₁ χ₂ z₁ z₂ l₁ l₂ ε p ω : ℝ}
    {S sε : ℝ → ℝ → ℝ → ℝ}
    (hε : 0 < ε) (hω : 0 < ω) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hp : 0 < p)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz12 : z₂ - z₁ ≠ 0)
    (hsym : ∀ x y, sε ε (-x) (-y) = sε ε x y)
    (hscale : ∀ q t, 0 < t →
      S ε q t = (K / Real.sqrt (2 * Real.pi)) *
        sε ε (ε ^ ((χ₁ - χ) / z₁) * scalVarU l₁ z₁ (q / ε) (ε ^ χ * t))
          (ε ^ ((χ₂ - χ) / z₂) * scalVarU l₂ z₂ (q / ε) (ε ^ χ * t))) :
    memoryLFT (S ε) (ε * p) (ε ^ χ * ω) =
      K ^ 2 * ε ^ (1 - χ) * (|p| / ω) *
        mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ sε
          (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) := by
  have hεχ : 0 < ε ^ χ := Real.rpow_pos_of_pos hε χ
  have hc : 0 < ε ^ χ * ω := mul_pos hεχ hω
  let u₁ := scalVarTildeU l₁ z₁ p ω
  let u₂ := scalVarTildeU l₂ z₂ p ω
  let B' := ε⁻¹ * memBoundB z₁ z₂ l₁ l₂ u₁ u₂
  have hb_eq : memBoundB z₁ z₂ l₁ l₂ u₁ u₂ = Real.pi / p := by
    have h := memBoundB_eq_pi_div_abs_p hl₁ hl₂ (ne_of_gt hp) hω hz12
    rwa [abs_of_pos hp] at h
  have hlim_neg : (ε * p) * (-B') = -Real.pi := by
    dsimp [B']; rw [hb_eq]; field_simp [ne_of_gt hε, ne_of_gt hp]
  have hlim_pos : (ε * p) * B' = Real.pi := by
    dsimp [B']; rw [hb_eq]; field_simp [ne_of_gt hε, ne_of_gt hp]
  have hsym_abs : ∀ r a b : ℝ, sε ε (|r| * a) (|r| * b) = sε ε (r * a) (r * b) := by
    intro r a b
    by_cases hr : 0 ≤ r
    · rw [abs_of_nonneg hr]
    · have hneg := le_of_lt (lt_of_not_ge hr)
      rw [abs_of_nonpos hneg, neg_mul, neg_mul, hsym]
  have hmem : ∀ t > 0, memoryIntegral (S ε) (ε * p) t =
      (K ^ 2 * (ε * p)) * ((1 / (2 * Real.pi)) *
        ∫ q in (-B')..B',
          sε ε (q * (ε ^ (χ₁ - χ) * u₁ * (ε ^ χ * ω * t)) ^ (1 / z₁))
            (q * (ε ^ (χ₂ - χ) * u₂ * (ε ^ χ * ω * t)) ^ (1 / z₂)) *
          sε ε ((1 - q) * (ε ^ (χ₁ - χ) * u₁ * (ε ^ χ * ω * t)) ^ (1 / z₁))
            ((1 - q) * (ε ^ (χ₂ - χ) * u₂ * (ε ^ χ * ω * t)) ^ (1 / z₂))) := by
    intro t ht
    rw [memoryIntegral_def]
    conv_lhs => rw [← hlim_neg, ← hlim_pos]
    rw [← intervalIntegral.smul_integral_comp_mul_left
        (fun q' ↦ S ε q' t * S ε (ε * p - q') t) (ε * p),
      smul_eq_mul]
    have hcongr : (∫ q in (-B')..B', S ε (ε * p * q) t * S ε (ε * p - ε * p * q) t) =
        (K ^ 2 / (2 * Real.pi)) *
          ∫ q in (-B')..B',
            sε ε (q * (ε ^ (χ₁ - χ) * u₁ * (ε ^ χ * ω * t)) ^ (1 / z₁))
              (q * (ε ^ (χ₂ - χ) * u₂ * (ε ^ χ * ω * t)) ^ (1 / z₂)) *
            sε ε ((1 - q) * (ε ^ (χ₁ - χ) * u₁ * (ε ^ χ * ω * t)) ^ (1 / z₁))
              ((1 - q) * (ε ^ (χ₂ - χ) * u₂ * (ε ^ χ * ω * t)) ^ (1 / z₂)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun q _ ↦ ?_
      rw [hscale (ε * p * q) t ht, hscale (ε * p - ε * p * q) t ht]
      have hq1 : (ε * p * q) / ε = p * q := by field_simp [ne_of_gt hε]
      have hq2 : (ε * p - ε * p * q) / ε = p * (1 - q) := by field_simp [ne_of_gt hε]
      rw [hq1, hq2,
        scalVarU_mul_factor hε hω hl₁ hp hz₁ rfl q t ht,
        scalVarU_mul_factor hε hω hl₂ hp hz₂ rfl q t ht,
        scalVarU_mul_factor hε hω hl₁ hp hz₁ rfl (1 - q) t ht,
        scalVarU_mul_factor hε hω hl₂ hp hz₂ rfl (1 - q) t ht,
        hsym_abs q _ _, hsym_abs (1 - q) _ _]
      have hKsq : (K / Real.sqrt (2 * Real.pi)) * (K / Real.sqrt (2 * Real.pi)) =
          K ^ 2 / (2 * Real.pi) := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), sq]
      rw [mul_mul_mul_comm, hKsq]
    rw [hcongr]
    ring
  rw [memoryLFT_def, LaplaceTransform.realLaplaceTransform_def, mTildeEps_def]
  have houter : (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(ε ^ χ * ω) * t) * memoryIntegral (S ε) (ε * p) t) =
      (K ^ 2 * (ε * p)) *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-((ε ^ χ * ω) * t)) * (1 / (2 * Real.pi)) *
            ∫ q in (-B')..B',
              sε ε (q * (ε ^ (χ₁ - χ) * u₁ * (ε ^ χ * ω * t)) ^ (1 / z₁))
                (q * (ε ^ (χ₂ - χ) * u₂ * (ε ^ χ * ω * t)) ^ (1 / z₂)) *
              sε ε ((1 - q) * (ε ^ (χ₁ - χ) * u₁ * (ε ^ χ * ω * t)) ^ (1 / z₁))
                ((1 - q) * (ε ^ (χ₂ - χ) * u₂ * (ε ^ χ * ω * t)) ^ (1 / z₂)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Set.mem_Ioi] at ht
    rw [hmem t ht, neg_mul]
    ring
  rw [houter]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi (a := (0 : ℝ)) (b := ε ^ χ * ω)
    (fun τ ↦ Real.exp (-τ) * (1 / (2 * Real.pi)) *
      ∫ q in (-B')..B',
        sε ε (q * (ε ^ (χ₁ - χ) * u₁ * τ) ^ (1 / z₁))
          (q * (ε ^ (χ₂ - χ) * u₂ * τ) ^ (1 / z₂)) *
        sε ε ((1 - q) * (ε ^ (χ₁ - χ) * u₁ * τ) ^ (1 / z₁))
          ((1 - q) * (ε ^ (χ₂ - χ) * u₂ * τ) ^ (1 / z₂))) hc
  simp only [mul_zero, smul_eq_mul] at hsub
  have hsub' : (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(ε ^ χ * ω * t)) * (1 / (2 * Real.pi)) *
          ∫ q in (-B')..B',
            sε ε (q * (ε ^ (χ₁ - χ) * u₁ * (ε ^ χ * ω * t)) ^ (1 / z₁))
              (q * (ε ^ (χ₂ - χ) * u₂ * (ε ^ χ * ω * t)) ^ (1 / z₂)) *
            sε ε ((1 - q) * (ε ^ (χ₁ - χ) * u₁ * (ε ^ χ * ω * t)) ^ (1 / z₁))
              ((1 - q) * (ε ^ (χ₂ - χ) * u₂ * (ε ^ χ * ω * t)) ^ (1 / z₂))) =
      (ε ^ χ * ω)⁻¹ *
        ∫ τ in Set.Ioi (0 : ℝ),
          Real.exp (-τ) * (1 / (2 * Real.pi)) *
            ∫ q in (-B')..B',
              sε ε (q * (ε ^ (χ₁ - χ) * u₁ * τ) ^ (1 / z₁))
                (q * (ε ^ (χ₂ - χ) * u₂ * τ) ^ (1 / z₂)) *
              sε ε ((1 - q) * (ε ^ (χ₁ - χ) * u₁ * τ) ^ (1 / z₁))
                ((1 - q) * (ε ^ (χ₂ - χ) * u₂ * τ) ^ (1 / z₂)) := hsub
  have hε1 : ε * ε ^ (-χ) = ε ^ (1 - χ) := by
    rw [Real.rpow_sub hε, Real.rpow_one, Real.rpow_neg (le_of_lt hε), div_eq_mul_inv]
  have hinv : (ε ^ χ * ω)⁻¹ = ε ^ (-χ) * ω⁻¹ := by
    rw [mul_inv_rev, mul_comm, Real.rpow_neg (le_of_lt hε)]
  rw [hsub', abs_of_pos hp, hinv, ← hε1]
  ring

/-- Fixed-$\varepsilon$ equivalence between the discrete mode coupling equation
in Fourier-Laplace space (`SatisfiesDMCTLFT`) and the rescaled algebraic relation
$\tilde{s}_\varepsilon(\tilde{u}_1, \tilde{u}_2) = [1 + \dots]^{-1}$ alongside nonvanishing of the
bracketed denominator (guarding against `0⁻¹ = 0`). -/
theorem satisfiesDMCTLFT_iff_scaled {D b ρ κ χ χ₁ χ₂ z₁ z₂ l₁ l₂ ε p ω : ℝ}
    {S sε : ℝ → ℝ → ℝ → ℝ}
    (hε : 0 < ε) (hω : 0 < ω) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hp : 0 < p)
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz12 : z₂ - z₁ ≠ 0)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hsym : ∀ x y, sε ε (-x) (-y) = sε ε x y)
    (hscale : ∀ q t, 0 < t →
      S ε q t = (compressibility ρ / Real.sqrt (2 * Real.pi)) *
        sε ε (ε ^ ((χ₁ - χ) / z₁) * scalVarU l₁ z₁ (q / ε) (ε ^ χ * t))
          (ε ^ ((χ₂ - χ) / z₂) * scalVarU l₂ z₂ (q / ε) (ε ^ χ * t))) :
    let u₁ := scalVarTildeU l₁ z₁ p ω
    let u₂ := scalVarTildeU l₂ z₂ p ω
    let denom := 1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
      (ε ^ (2 - χ) * (|p| ^ 2 / ω) * D +
        2 * effCoupling b ρ ^ 2 * ε ^ (3 + 2 * κ - 2 * χ) * (|p| ^ 3 / ω ^ 2) *
          mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ sε u₁ u₂)
    SatisfiesDMCTLFT (compressibility ρ) D (couplingStrength (b * ε ^ κ)) (S ε)
        (ε * p) (ε ^ χ * ω) ↔
      denom ≠ 0 ∧ sTildeEps ε χ χ₁ χ₂ z₁ z₂ sε u₁ u₂ = denom⁻¹ := by
  dsimp only
  let K := compressibility ρ
  let Gcheck := couplingStrength (b * ε ^ κ)
  let g := effCoupling b ρ
  let u₁ := scalVarTildeU l₁ z₁ p ω
  let u₂ := scalVarTildeU l₂ z₂ p ω
  let sT := sTildeEps ε χ χ₁ χ₂ z₁ z₂ sε u₁ u₂
  let mT := mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ sε u₁ u₂
  let denom := 1 + (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
    (ε ^ (2 - χ) * (|p| ^ 2 / ω) * D +
      2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * χ) * (|p| ^ 3 / ω ^ 2) * mT)
  have hK_pos : 0 < K := compressibility_pos hρ₀ hρ₁
  have hK_sqrt_ne : K / Real.sqrt (2 * Real.pi) ≠ 0 := by
    exact div_ne_zero (ne_of_gt hK_pos) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hscale_ep : ∀ t > 0, S ε (ε * p) t =
      (K / Real.sqrt (2 * Real.pi)) *
        sε ε (ε ^ ((χ₁ - χ) / z₁) * scalVarU l₁ z₁ p (ε ^ χ * t))
          (ε ^ ((χ₂ - χ) / z₂) * scalVarU l₂ z₂ p (ε ^ χ * t)) := by
    intro t ht
    have h := hscale (ε * p) t ht
    rwa [mul_div_cancel_left₀ p (ne_of_gt hε)] at h
  have hS := laplace_DSF_eq_sTildeEps hε hω (le_of_lt hl₁) (le_of_lt hl₂) hscale_ep
  have hM := memoryLFT_eq_mTildeEps hε hω hl₁ hl₂ hp hz₁ hz₂ hz12 hsym hscale
  have heig : lapEigenval (ε * p) = lapEigenval (ε * |p|) := by
    rw [abs_of_pos hp]
  have hg_rel : Gcheck ^ 2 * K ^ 2 = g ^ 2 * ε ^ (2 * κ) := by
    have heff := effCoupling_eq_couplingStrength (b := b) (ρ := ρ) (κ := κ) hε
    have hG : Gcheck * K = g * ε ^ κ := by
      rw [show g = effCoupling b ρ from rfl, heff]
      calc
        Gcheck * K = (Gcheck * K) * (ε ^ (-κ) * ε ^ κ) := by
          rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, mul_one]
        _ = (Gcheck * K * ε ^ (-κ)) * ε ^ κ := by ring
    calc
      Gcheck ^ 2 * K ^ 2 = (Gcheck * K) ^ 2 := by ring
      _ = (g * ε ^ κ) ^ 2 := by rw [hG]
      _ = g ^ 2 * (ε ^ κ * ε ^ κ) := by ring
      _ = g ^ 2 * ε ^ (2 * κ) := by
            rw [← Real.rpow_add hε, show κ + κ = 2 * κ by ring]
  have hrhs_eq :
      (ε ^ χ * ω + D * lapEigenval (ε * p) +
          2 * Gcheck ^ 2 * lapEigenval (ε * p) * memoryLFT (S ε) (ε * p) (ε ^ χ * ω)) *
        LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω) =
      (K / Real.sqrt (2 * Real.pi)) * (denom * sT) := by
    rw [hS, hM, heig]
    change (ε ^ χ * ω + D * lapEigenval (ε * |p|) +
        2 * Gcheck ^ 2 * lapEigenval (ε * |p|) * (K ^ 2 * ε ^ (1 - χ) * (|p| / ω) * mT)) *
        ((K / Real.sqrt (2 * Real.pi)) * ε ^ (-χ) * (1 / ω) * sT) =
      (K / Real.sqrt (2 * Real.pi)) * (denom * sT)
    have ht1 : (ε ^ χ * ω) * (ε ^ (-χ) * (1 / ω)) = 1 := by
      calc
        (ε ^ χ * ω) * (ε ^ (-χ) * (1 / ω))
            = (ε ^ χ * ε ^ (-χ)) * (ω * (1 / ω)) := by ring
        _ = 1 * 1 := by
              rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero,
                mul_one_div_cancel (ne_of_gt hω)]
        _ = 1 := one_mul 1
    have ht2 : D * lapEigenval (ε * |p|) * (ε ^ (-χ) * (1 / ω)) =
        (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) * (ε ^ (2 - χ) * (|p| ^ 2 / ω) * D) := by
      have hpne : |p| ≠ 0 := ne_of_gt (abs_pos.mpr (ne_of_gt hp))
      have hεne : ε ≠ 0 := ne_of_gt hε
      have hεsub : ε ^ (2 - χ) = ε ^ 2 * ε ^ (-χ) := by
        rw [Real.rpow_sub hε, Real.rpow_two, Real.rpow_neg (le_of_lt hε), div_eq_mul_inv]
      rw [hεsub]
      field_simp [hεne, hpne, ne_of_gt hω]
    have ht3 : 2 * Gcheck ^ 2 * lapEigenval (ε * |p|) *
          (K ^ 2 * ε ^ (1 - χ) * (|p| / ω) * mT) * (ε ^ (-χ) * (1 / ω)) =
        (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
          (2 * g ^ 2 * ε ^ (3 + 2 * κ - 2 * χ) * (|p| ^ 3 / ω ^ 2) * mT) := by
      have hpne : |p| ≠ 0 := ne_of_gt (abs_pos.mpr (ne_of_gt hp))
      have hεne : ε ≠ 0 := ne_of_gt hε
      have hεexp : ε ^ (3 + 2 * κ - 2 * χ) =
          ε ^ 2 * ε ^ (2 * κ) * ε ^ (1 - χ) * ε ^ (-χ) := by
        rw [← Real.rpow_two ε, ← Real.rpow_add hε, ← Real.rpow_add hε, ← Real.rpow_add hε]
        congr 1; ring
      rw [hεexp]
      calc
        2 * Gcheck ^ 2 * lapEigenval (ε * |p|) *
              (K ^ 2 * ε ^ (1 - χ) * (|p| / ω) * mT) * (ε ^ (-χ) * (1 / ω))
            = 2 * (Gcheck ^ 2 * K ^ 2) * lapEigenval (ε * |p|) * ε ^ (1 - χ) * ε ^ (-χ) *
                (|p| / ω * (1 / ω)) * mT := by ring
        _ = 2 * (g ^ 2 * ε ^ (2 * κ)) * lapEigenval (ε * |p|) * ε ^ (1 - χ) * ε ^ (-χ) *
              (|p| / ω * (1 / ω)) * mT := by rw [hg_rel]
        _ = (lapEigenval (ε * |p|) / (ε ^ 2 * |p| ^ 2)) *
              (2 * g ^ 2 * (ε ^ 2 * ε ^ (2 * κ) * ε ^ (1 - χ) * ε ^ (-χ)) *
                (|p| ^ 3 / ω ^ 2) * mT) := by
              field_simp [hεne, hpne, ne_of_gt hω]
    calc
      (ε ^ χ * ω + D * lapEigenval (ε * |p|) +
            2 * Gcheck ^ 2 * lapEigenval (ε * |p|) * (K ^ 2 * ε ^ (1 - χ) * (|p| / ω) * mT)) *
          ((K / Real.sqrt (2 * Real.pi)) * ε ^ (-χ) * (1 / ω) * sT)
          = (K / Real.sqrt (2 * Real.pi)) *
              (((ε ^ χ * ω) * (ε ^ (-χ) * (1 / ω)) +
                D * lapEigenval (ε * |p|) * (ε ^ (-χ) * (1 / ω)) +
                2 * Gcheck ^ 2 * lapEigenval (ε * |p|) *
                  (K ^ 2 * ε ^ (1 - χ) * (|p| / ω) * mT) * (ε ^ (-χ) * (1 / ω))) * sT) := by
            ring
      _ = (K / Real.sqrt (2 * Real.pi)) * (denom * sT) := by
            rw [ht1, ht2, ht3]
            dsimp [denom]
            ring
  rw [satisfiesDMCTLFT_def]
  change K / Real.sqrt (2 * Real.pi) = _ ↔ denom ≠ 0 ∧ sT = denom⁻¹
  rw [hrhs_eq]
  constructor
  · intro h
    have h1 : 1 = denom * sT := by
      have hm := congrArg (fun x ↦ (K / Real.sqrt (2 * Real.pi))⁻¹ * x) h
      rwa [inv_mul_cancel₀ hK_sqrt_ne, ← mul_assoc, inv_mul_cancel₀ hK_sqrt_ne, one_mul] at hm
    have hdn : denom ≠ 0 := by
      intro hd; rw [hd, zero_mul] at h1; exact one_ne_zero h1
    refine ⟨hdn, ?_⟩
    have hm := congrArg (fun x ↦ denom⁻¹ * x) h1
    rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hdn, one_mul] at hm
    exact hm.symm
  · rintro ⟨hdn, hsT⟩
    rw [hsT, mul_inv_cancel₀ hdn, mul_one]

end FLTScalingVariables

end Papers.arxiv_2306_14825

end

end
