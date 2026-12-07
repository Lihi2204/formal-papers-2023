/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v4), https://arxiv.org/abs/2305.12038v4. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2305_12038.Galerkin1D
public import Papers.arxiv_2305_12038.MultiDim

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.Sqrt

/-!
# Augmented SUPG (ASU) Parameters, Weak Form, and Reaction Equivalence

This module formalizes the augmented SUPG (ASU) modified parameters, steady-state limits,
1D ASU weak form, and convection-diffusion-reaction equivalences from Section 2.8 and Section 3
of Esmaily and Jia (`arXiv:2305.12038v4`). The Appendix C
algebraic derivation, factorization, and non-singularity are formalized in
`Papers.arxiv_2305_12038.AugmentedSUPG1DDerivation`, and 1D nodal exactness and uniqueness are
formalized in `Papers.arxiv_2305_12038.AugmentedSUPG1D`.

## Main declarations

* ASU parameters and identities: `asuGamma`, `asuGamma_def`, `asuGamma_sq`, `asuGamma_zero_zero`,
  `cosh_asuGamma_ofReal_zero`, `asuAlphaHat`, `asuAlphaHat_def`, `asuAlphaHat_zero_left`,
  `asuBetaHat`, `asuBetaHat_def`, `I_mul_asuBetaHat`, `asuAlphaHat_steady`, `asuBetaHat_steady`,
  `asuKappaExact`, `asuKappaExact_def`, `asuOmegaExact`, `asuOmegaExact_def`, `asuTauExact`,
  `asuTauExact_def`, `asuTauExactReal`, `asuTauExactReal_def`, `ofReal_asuTauExactReal`,
  `asuTauDiff`, `asuTauDiff_def`, `asuKappaTerm`, `asuKappaTerm_def`, `asuKappaExact_eq_coth_add`,
  `asuBetaHat_div_asuAlphaHat`, `asuOmegaExact_div_omega`, `elemPeclet_asuKappaExact`,
  `elemWomersley_asuOmegaExact_asuKappaExact`, `asuKappaExact_eq_add_tauExact_add_kappaTerm`,
  `asuKappaExact_steady`.
* 1D ASU weak form and reaction-term equivalence: `asu1DWeakForm`, `asu1DWeakForm_def`,
  `asu1DWeakForm_eq_galerkinWeakForm1D`, `galerkinWeakForm1D_reaction_equiv`,
  `galerkinWeakForm1D_steady_reaction_equiv`, `complexStrongResidualMD_reaction_equiv`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v4`):
  * Section 2.8, –: `asuGamma`,
    `asuAlphaHat`, `asuBetaHat`, `asuKappaExact`, `asuOmegaExact`, `asuTauExact`, `asuTauDiff`,
    `asuKappaTerm`, `asu1DWeakForm`, and parameter identities.
  * Section 3 (lines 494–496): `galerkinWeakForm1D_reaction_equiv`,
    `galerkinWeakForm1D_steady_reaction_equiv`, `complexStrongResidualMD_reaction_equiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2305_12038

/-! ### 1. Section 2.8 ASU Parameters, Steady Limit, and Weak Form -/

section ASUParameters

/-- Complex wavenumber parameter $\gamma = \sqrt{\alpha^2 + 6 i \beta}$. -/
def asuGamma (α β : ℂ) : ℂ := Complex.sqrt (α ^ 2 + 6 * Complex.I * β)

/-- Definitional unfolding of `asuGamma`. -/
theorem asuGamma_def (α β : ℂ) :
    asuGamma α β = Complex.sqrt (α ^ 2 + 6 * Complex.I * β) := by rfl

/-- Unconditional square identity `(asuGamma α β)^2 = α^2 + 6 i β`. -/
@[simp, grind =]
theorem asuGamma_sq (α β : ℂ) : asuGamma α β ^ 2 = α ^ 2 + 6 * Complex.I * β := by
  rw [asuGamma_def]
  exact Complex.sq_sqrt _

/-- At zero frequency (`β = 0`), `asuGamma 0 0 = 0`. -/
@[simp]
theorem asuGamma_zero_zero : asuGamma 0 0 = 0 := by
  rw [asuGamma_def]
  simp

/-- Because `Complex.cosh` is even, `cosh (asuGamma (α : ℂ) 0) = cosh (α : ℂ)` for every
real `α : ℝ`. -/
@[simp]
theorem cosh_asuGamma_ofReal_zero (α : ℝ) :
    Complex.cosh (asuGamma (α : ℂ) 0) = Complex.cosh (α : ℂ) := by
  have hsq : asuGamma (α : ℂ) 0 ^ 2 = (α : ℂ) ^ 2 := by simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · rw [h]
  · rw [h, Complex.cosh_neg]

/-- Modified ASU element Péclet number
$\hat\alpha = 3 \sinh \alpha / (\cosh \gamma + 2 \cosh \alpha)$. -/
def asuAlphaHat (α β : ℂ) : ℂ :=
  3 * Complex.sinh α / (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α)

/-- Definitional unfolding of `asuAlphaHat`. -/
theorem asuAlphaHat_def (α β : ℂ) :
    asuAlphaHat α β =
      3 * Complex.sinh α / (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α) := by rfl

/-- At `α = 0`, `asuAlphaHat 0 β = 0`. -/
@[simp]
theorem asuAlphaHat_zero_left (β : ℂ) : asuAlphaHat 0 β = 0 := by
  simp [asuAlphaHat_def]

/-- Modified ASU element Womersley parameter $\hat\beta$ satisfying
$i \hat\beta = (\cosh \gamma - \cosh \alpha) / (\cosh \gamma + 2 \cosh \alpha)$. -/
def asuBetaHat (α β : ℂ) : ℂ :=
  -Complex.I * (Complex.cosh (asuGamma α β) - Complex.cosh α) /
    (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α)

/-- Definitional unfolding of `asuBetaHat`. -/
theorem asuBetaHat_def (α β : ℂ) :
    asuBetaHat α β =
      -Complex.I * (Complex.cosh (asuGamma α β) - Complex.cosh α) /
        (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α) := by rfl

/-- Product formula
$i \hat\beta = (\cosh \gamma - \cosh \alpha) / (\cosh \gamma + 2 \cosh \alpha)$. -/
theorem I_mul_asuBetaHat (α β : ℂ) :
    Complex.I * asuBetaHat α β =
      (Complex.cosh (asuGamma α β) - Complex.cosh α) /
        (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α) := by
  rw [asuBetaHat_def]
  calc
    Complex.I * (-Complex.I * (Complex.cosh (asuGamma α β) - Complex.cosh α) /
        (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α))
      = (-(Complex.I * Complex.I)) * (Complex.cosh (asuGamma α β) - Complex.cosh α) /
          (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α) := by ring
    _ = (Complex.cosh (asuGamma α β) - Complex.cosh α) /
          (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α) := by
        rw [Complex.I_mul_I, neg_neg, one_mul]

/-- Steady-state limit (`β = 0`): `asuAlphaHat (α : ℂ) 0 = (Real.tanh α : ℂ)` for all `α : ℝ`. -/
@[simp]
theorem asuAlphaHat_steady (α : ℝ) : asuAlphaHat (α : ℂ) 0 = (Real.tanh α : ℂ) := by
  rw [asuAlphaHat_def, cosh_asuGamma_ofReal_zero,
    show Complex.cosh (α : ℂ) + 2 * Complex.cosh (α : ℂ) = 3 * Complex.cosh (α : ℂ) by ring,
    mul_div_mul_left _ _ (by norm_num : (3 : ℂ) ≠ 0), Complex.ofReal_tanh,
    Complex.tanh_eq_sinh_div_cosh]

/-- Steady-state limit (`β = 0`): `asuBetaHat (α : ℂ) 0 = 0` for all `α : ℝ`. -/
@[simp]
theorem asuBetaHat_steady (α : ℝ) : asuBetaHat (α : ℂ) 0 = 0 := by
  rw [asuBetaHat_def, cosh_asuGamma_ofReal_zero, sub_self, mul_zero, zero_div]

/-- Exact ASU modified diffusivity $\hat\kappa = \kappa \alpha / \hat\alpha$. -/
def asuKappaExact (κ α β : ℂ) : ℂ := κ * α / asuAlphaHat α β

/-- Definitional unfolding of `asuKappaExact`. -/
theorem asuKappaExact_def (κ α β : ℂ) : asuKappaExact κ α β = κ * α / asuAlphaHat α β := by rfl

/-- Exact ASU modified frequency
$\hat\omega = \frac{\alpha}{i \beta} \frac{\cosh \gamma - \cosh \alpha}{3 \sinh \alpha} \omega$. -/
def asuOmegaExact (ω α β : ℂ) : ℂ :=
  (α / (Complex.I * β)) *
    ((Complex.cosh (asuGamma α β) - Complex.cosh α) / (3 * Complex.sinh α)) * ω

/-- Definitional unfolding of `asuOmegaExact`. -/
theorem asuOmegaExact_def (ω α β : ℂ) :
    asuOmegaExact ω α β =
      (α / (Complex.I * β)) *
        ((Complex.cosh (asuGamma α β) - Complex.cosh α) / (3 * Complex.sinh α)) * ω := by rfl

/-- Exact steady-state 1D SUPG stabilization parameter
$\tau = \frac{h}{2a} (\coth \alpha - \frac{1}{\alpha})$ with $\alpha = a h / (2 \kappa)$. -/
def asuTauExact (a h κ : ℂ) : ℂ :=
  (h / (2 * a)) *
    (Complex.cosh (elemPeclet a h κ) / Complex.sinh (elemPeclet a h κ) - 1 / elemPeclet a h κ)

/-- Definitional unfolding of `asuTauExact`. -/
theorem asuTauExact_def (a h κ : ℂ) :
    asuTauExact a h κ =
      (h / (2 * a)) *
        (Complex.cosh (elemPeclet a h κ) / Complex.sinh (elemPeclet a h κ) -
          1 / elemPeclet a h κ) := by rfl

/-- Real-valued exact steady-state 1D SUPG stabilization parameter
$\tau = \frac{h}{2a} (\coth \alpha - \frac{1}{\alpha})$. -/
def asuTauExactReal (a h κ : ℝ) : ℝ :=
  (h / (2 * a)) *
    (Real.cosh (a * h / (2 * κ)) / Real.sinh (a * h / (2 * κ)) - 1 / (a * h / (2 * κ)))

/-- Definitional unfolding of `asuTauExactReal`. -/
theorem asuTauExactReal_def (a h κ : ℝ) :
    asuTauExactReal a h κ =
      (h / (2 * a)) *
        (Real.cosh (a * h / (2 * κ)) / Real.sinh (a * h / (2 * κ)) -
          1 / (a * h / (2 * κ))) := by rfl

/-- Coercion of `asuTauExactReal` to `ℂ` matches `asuTauExact`. -/
theorem ofReal_asuTauExactReal (a h κ : ℝ) :
    (asuTauExactReal a h κ : ℂ) = asuTauExact (a : ℂ) (h : ℂ) (κ : ℂ) := by
  rw [asuTauExactReal_def, asuTauExact_def, elemPeclet_def]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_cosh, Complex.ofReal_sinh]

/-- Diffusive 1D stabilization time scale $\tau_{\mathrm{diff}} = h^2 / (12 \kappa)$. -/
def asuTauDiff (κ h : ℂ) : ℂ := h ^ 2 / (12 * κ)

/-- Definitional unfolding of `asuTauDiff`. -/
theorem asuTauDiff_def (κ h : ℂ) : asuTauDiff κ h = h ^ 2 / (12 * κ) := by rfl

/-- ASU diffusivity augmentation term
$\kappa_{\mathrm{ASU}} = 2 i \hat\omega \tau_{\mathrm{diff}} \kappa$. -/
def asuKappaTerm (ωHat κ τ_diff : ℂ) : ℂ := 2 * Complex.I * ωHat * τ_diff * κ

/-- Definitional unfolding of `asuKappaTerm`. -/
theorem asuKappaTerm_def (ωHat κ τ_diff : ℂ) :
    asuKappaTerm ωHat κ τ_diff = 2 * Complex.I * ωHat * τ_diff * κ := by rfl

/-- Expansion of $\hat\kappa = \kappa \alpha \coth \alpha +
\kappa \alpha (\cosh \gamma - \cosh \alpha) / (3 \sinh \alpha)$ when `sinh α ≠ 0`. -/
theorem asuKappaExact_eq_coth_add {κ α β : ℂ} (hsinh : Complex.sinh α ≠ 0) :
    asuKappaExact κ α β =
      κ * α * (Complex.cosh α / Complex.sinh α) +
        κ * α * ((Complex.cosh (asuGamma α β) - Complex.cosh α) / (3 * Complex.sinh α)) := by
  rw [asuKappaExact_def, asuAlphaHat_def]
  by_cases hden : Complex.cosh (asuGamma α β) + 2 * Complex.cosh α = 0
  · rw [hden, div_zero, div_zero]
    have hsplit :
        κ * α * (Complex.cosh α / Complex.sinh α) +
            κ * α * ((Complex.cosh (asuGamma α β) - Complex.cosh α) / (3 * Complex.sinh α)) =
          κ * α * (Complex.cosh (asuGamma α β) + 2 * Complex.cosh α) / (3 * Complex.sinh α) := by
      field_simp [hsinh]
      ring
    rw [hsplit, hden, mul_zero, zero_div]
  · field_simp [hsinh, hden]
    ring

/-- Ratio identity $(\cosh \gamma - \cosh \alpha) / (3 \sinh \alpha) = i \hat\beta / \hat\alpha$
when `sinh α ≠ 0` and `cosh γ + 2 cosh α ≠ 0`. -/
theorem asuBetaHat_div_asuAlphaHat {α β : ℂ} (hsinh : Complex.sinh α ≠ 0)
    (hden : Complex.cosh (asuGamma α β) + 2 * Complex.cosh α ≠ 0) :
    (Complex.cosh (asuGamma α β) - Complex.cosh α) / (3 * Complex.sinh α) =
      Complex.I * asuBetaHat α β / asuAlphaHat α β := by
  have _ := hsinh
  rw [I_mul_asuBetaHat, asuAlphaHat_def]
  rw [div_div_div_cancel_right₀ hden]

/-- Modified frequency ratio $\hat\omega / \omega = (\hat\beta \alpha) / (\beta \hat\alpha)$
when `ω ≠ 0`, `β ≠ 0`, `sinh α ≠ 0`, and `cosh γ + 2 cosh α ≠ 0`. -/
theorem asuOmegaExact_div_omega {ω α β : ℂ} (hω : ω ≠ 0) (hβ : β ≠ 0)
    (hsinh : Complex.sinh α ≠ 0)
    (hden : Complex.cosh (asuGamma α β) + 2 * Complex.cosh α ≠ 0) :
    asuOmegaExact ω α β / ω = (asuBetaHat α β * α) / (β * asuAlphaHat α β) := by
  rw [asuOmegaExact_def, mul_div_cancel_right₀ _ hω, asuBetaHat_div_asuAlphaHat hsinh hden]
  have hαHat : asuAlphaHat α β ≠ 0 := by
    rw [asuAlphaHat_def]
    exact div_ne_zero (mul_ne_zero (by norm_num) hsinh) hden
  field_simp [hβ, hαHat]

/-- Modified element Péclet identity $a h / (2 \hat\kappa) = \hat\alpha$ when `a ≠ 0`, `h ≠ 0`,
`κ ≠ 0`, and `asuAlphaHat (elemPeclet a h κ) β ≠ 0`. -/
theorem elemPeclet_asuKappaExact {a h κ β : ℂ} (ha : a ≠ 0) (hh : h ≠ 0) (hκ : κ ≠ 0)
    (hαHat : asuAlphaHat (elemPeclet a h κ) β ≠ 0) :
    elemPeclet a h (asuKappaExact κ (elemPeclet a h κ) β) =
      asuAlphaHat (elemPeclet a h κ) β := by
  rw [elemPeclet_def, asuKappaExact_def, elemPeclet_def]
  have hdiv : κ * (a * h / (2 * κ)) / asuAlphaHat (a * h / (2 * κ)) β ≠ 0 := by
    have hα : a * h / (2 * κ) ≠ 0 :=
      div_ne_zero (mul_ne_zero ha hh) (mul_ne_zero two_ne_zero hκ)
    exact div_ne_zero (mul_ne_zero hκ hα) (by simpa [elemPeclet_def] using hαHat)
  field_simp [ha, hh, hκ, hdiv]

/-- Modified element Womersley identity $\hat\omega h^2 / (6 \hat\kappa) = \hat\beta$ when
`a ≠ 0`, `ω ≠ 0`, `h ≠ 0`, `κ ≠ 0`, `sinh α ≠ 0`, and `cosh γ + 2 cosh α ≠ 0`. -/
theorem elemWomersley_asuOmegaExact_asuKappaExact {a ω h κ : ℂ} (ha : a ≠ 0) (hω : ω ≠ 0)
    (hh : h ≠ 0) (hκ : κ ≠ 0) (hsinh : Complex.sinh (elemPeclet a h κ) ≠ 0)
    (hden : Complex.cosh (asuGamma (elemPeclet a h κ) (elemWomersley ω h κ)) +
      2 * Complex.cosh (elemPeclet a h κ) ≠ 0) :
    elemWomersley (asuOmegaExact ω (elemPeclet a h κ) (elemWomersley ω h κ)) h
        (asuKappaExact κ (elemPeclet a h κ) (elemWomersley ω h κ)) =
      asuBetaHat (elemPeclet a h κ) (elemWomersley ω h κ) := by
  set α := elemPeclet a h κ
  set β := elemWomersley ω h κ
  have hα : α ≠ 0 := by
    dsimp [α]; rw [elemPeclet_def]
    exact div_ne_zero (mul_ne_zero ha hh) (mul_ne_zero two_ne_zero hκ)
  have hβ : β ≠ 0 := by
    dsimp [β]; rw [elemWomersley_def]
    exact div_ne_zero (mul_ne_zero hω (pow_ne_zero 2 hh)) (mul_ne_zero (by norm_num) hκ)
  have hαHat : asuAlphaHat α β ≠ 0 := by
    rw [asuAlphaHat_def]
    exact div_ne_zero (mul_ne_zero (by norm_num) hsinh) hden
  have hω_eq : asuOmegaExact ω α β = ((asuBetaHat α β * α) / (β * asuAlphaHat α β)) * ω := by
    rw [← asuOmegaExact_div_omega hω hβ hsinh hden, div_mul_cancel₀ _ hω]
  rw [elemWomersley_def, hω_eq, asuKappaExact_def]
  have hβ_eq : β = ω * h ^ 2 / (6 * κ) := elemWomersley_def ω h κ
  calc
    (asuBetaHat α β * α / (β * asuAlphaHat α β) * ω) * h ^ 2 / (6 * (κ * α / asuAlphaHat α β))
      = asuBetaHat α β * (ω * h ^ 2 / (6 * κ)) / β := by
          field_simp [hα, hβ, hκ, hαHat]
    _ = asuBetaHat α β := by rw [← hβ_eq, mul_div_cancel_right₀ _ hβ]

/-- Decomposition of the exact ASU modified diffusivity
$\hat\kappa = \kappa + a^2 \tau_{\mathrm{exact}} + 2 i \hat\omega \tau_{\mathrm{diff}} \kappa$
when `a ≠ 0`, `ω ≠ 0`, `h ≠ 0`, `κ ≠ 0`, `sinh α ≠ 0`, and `cosh γ + 2 cosh α ≠ 0`. -/
theorem asuKappaExact_eq_add_tauExact_add_kappaTerm {a ω h κ : ℂ} (ha : a ≠ 0) (hω : ω ≠ 0)
    (hh : h ≠ 0) (hκ : κ ≠ 0) (hsinh : Complex.sinh (elemPeclet a h κ) ≠ 0)
    (hden : Complex.cosh (asuGamma (elemPeclet a h κ) (elemWomersley ω h κ)) +
      2 * Complex.cosh (elemPeclet a h κ) ≠ 0) :
    asuKappaExact κ (elemPeclet a h κ) (elemWomersley ω h κ) =
      κ + a ^ 2 * asuTauExact a h κ +
        asuKappaTerm (asuOmegaExact ω (elemPeclet a h κ) (elemWomersley ω h κ)) κ
          (asuTauDiff κ h) := by
  set α := elemPeclet a h κ
  set β := elemWomersley ω h κ
  have hα : α ≠ 0 := by
    dsimp [α]; rw [elemPeclet_def]
    exact div_ne_zero (mul_ne_zero ha hh) (mul_ne_zero two_ne_zero hκ)
  have hβ : β ≠ 0 := by
    dsimp [β]; rw [elemWomersley_def]
    exact div_ne_zero (mul_ne_zero hω (pow_ne_zero 2 hh)) (mul_ne_zero (by norm_num) hκ)
  have hαHat : asuAlphaHat α β ≠ 0 := by
    rw [asuAlphaHat_def]
    exact div_ne_zero (mul_ne_zero (by norm_num) hsinh) hden
  have h1 : κ * α * (Complex.cosh α / Complex.sinh α) = κ + a ^ 2 * asuTauExact a h κ := by
    rw [asuTauExact_def]
    have hα_eq : α = a * h / (2 * κ) := elemPeclet_def a h κ
    rw [show elemPeclet a h κ = α from rfl, hα_eq]
    field_simp [ha, hh, hκ, hsinh]
    ring
  have h2 :
      κ * α * ((Complex.cosh (asuGamma α β) - Complex.cosh α) / (3 * Complex.sinh α)) =
        asuKappaTerm (asuOmegaExact ω α β) κ (asuTauDiff κ h) := by
    rw [asuKappaTerm_def, asuTauDiff_def, asuBetaHat_div_asuAlphaHat hsinh hden]
    have hω_eq : asuOmegaExact ω α β = ((asuBetaHat α β * α) / (β * asuAlphaHat α β)) * ω := by
      rw [← asuOmegaExact_div_omega hω hβ hsinh hden, div_mul_cancel₀ _ hω]
    rw [hω_eq]
    have hβ_eq : β = ω * h ^ 2 / (6 * κ) := elemWomersley_def ω h κ
    rw [hβ_eq]
    field_simp [hα, hω, hh, hκ, hαHat]
    ring
  rw [asuKappaExact_eq_coth_add hsinh, h1, h2, add_assoc]

/-- Steady-state limit (`β = 0`) of the exact ASU modified diffusivity:
$\hat\kappa = \kappa + a^2 \tau_{\mathrm{exact}}$ for real nonzero `a h κ : ℝ`. -/
theorem asuKappaExact_steady {a h κ : ℝ} (ha : a ≠ 0) (hh : h ≠ 0) (hκ : κ ≠ 0) :
    asuKappaExact (κ : ℂ) (elemPeclet (a : ℂ) (h : ℂ) (κ : ℂ)) 0 =
      (κ : ℂ) + (a : ℂ) ^ 2 * asuTauExact (a : ℂ) (h : ℂ) (κ : ℂ) := by
  set αr : ℝ := a * h / (2 * κ)
  have hαr : αr ≠ 0 := div_ne_zero (mul_ne_zero ha hh) (mul_ne_zero two_ne_zero hκ)
  have hα : elemPeclet (a : ℂ) (h : ℂ) (κ : ℂ) = (αr : ℂ) := by
    dsimp [αr]; rw [elemPeclet_def]; push_cast; rfl
  have hsinh_r : Real.sinh αr ≠ 0 := Real.sinh_ne_zero.mpr hαr
  have hsinh_c : Complex.sinh (αr : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr hsinh_r
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hκ_c : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  rw [hα, asuKappaExact_eq_coth_add hsinh_c, cosh_asuGamma_ofReal_zero, sub_self, zero_div,
    mul_zero, add_zero, asuTauExact_def, hα]
  have hα_def : (αr : ℂ) = (a : ℂ) * (h : ℂ) / (2 * (κ : ℂ)) := by
    dsimp [αr]; push_cast; rfl
  rw [hα_def]
  field_simp [ha_c, hh_c, hκ_c, hsinh_c]
  ring

/-- 1D augmented SUPG (ASU) weak form:
$(w^h, i \hat\omega \phi^h) + (w^h, a \phi^h_{,x}) + (w^h_{,x}, \kappa \phi^h_{,x}) +
(\tau a w^h_{,x}, a \phi^h_{,x}) + (w^h_{,x}, \kappa_{\mathrm{ASU}} \phi^h_{,x})$. -/
def asu1DWeakForm (a : ℝ) (ωHat κASU : ℂ) (κ τ L : ℝ) (N : ℕ)
    (w U : Fin (N + 1) → ℂ) : ℂ :=
  inner1D L (p1Eval L N w) (fun x ↦ Complex.I * ωHat * p1Eval L N U x) +
    inner1D L (p1Eval L N w) (fun x ↦ (a : ℂ) * p1Deriv L N U x) +
    inner1D L (p1Deriv L N w) (fun x ↦ (κ : ℂ) * p1Deriv L N U x) +
    inner1D L (fun x ↦ ((τ * a : ℝ) : ℂ) * p1Deriv L N w x)
      (fun x ↦ (a : ℂ) * p1Deriv L N U x) +
    inner1D L (p1Deriv L N w) (fun x ↦ κASU * p1Deriv L N U x)

/-- Definitional unfolding of `asu1DWeakForm`. -/
theorem asu1DWeakForm_def (a : ℝ) (ωHat κASU : ℂ) (κ τ L : ℝ) (N : ℕ)
    (w U : Fin (N + 1) → ℂ) :
    asu1DWeakForm a ωHat κASU κ τ L N w U =
      inner1D L (p1Eval L N w) (fun x ↦ Complex.I * ωHat * p1Eval L N U x) +
        inner1D L (p1Eval L N w) (fun x ↦ (a : ℂ) * p1Deriv L N U x) +
        inner1D L (p1Deriv L N w) (fun x ↦ (κ : ℂ) * p1Deriv L N U x) +
        inner1D L (fun x ↦ ((τ * a : ℝ) : ℂ) * p1Deriv L N w x)
          (fun x ↦ (a : ℂ) * p1Deriv L N U x) +
        inner1D L (p1Deriv L N w) (fun x ↦ κASU * p1Deriv L N U x) := by rfl

/-- Equivalence of the 1D ASU weak form with the baseline Galerkin weak form at modified
frequency `ωHat` and effective diffusivity `κ + τ a^2 + κ_ASU`. -/
theorem asu1DWeakForm_eq_galerkinWeakForm1D (a : ℝ) (ωHat κASU : ℂ) (κ τ L : ℝ) (N : ℕ)
    (w U : Fin (N + 1) → ℂ) :
    asu1DWeakForm a ωHat κASU κ τ L N w U =
      galerkinWeakForm1D (a : ℂ) ωHat ((κ : ℂ) + ((τ * a ^ 2 : ℝ) : ℂ) + κASU) L N w U := by
  rw [asu1DWeakForm_def, galerkinWeakForm1D_def]
  have hmul : ∀ c : ℂ, inner1D L (p1Deriv L N w) (fun x ↦ c * p1Deriv L N U x) =
      c * ∫ x in (0 : ℝ)..L, p1Deriv L N w x * p1Deriv L N U x := fun c ↦ by
    rw [inner1D_def, ← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  have h4 : inner1D L (fun x ↦ ((τ * a : ℝ) : ℂ) * p1Deriv L N w x)
      (fun x ↦ (a : ℂ) * p1Deriv L N U x) =
      ((τ * a ^ 2 : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, p1Deriv L N w x * p1Deriv L N U x := by
    rw [inner1D_def, ← intervalIntegral.integral_const_mul]; congr 1; ext x; push_cast; ring
  have hadd :
      inner1D L (p1Deriv L N w) (fun x ↦ (κ : ℂ) * p1Deriv L N U x) +
        inner1D L (fun x ↦ ((τ * a : ℝ) : ℂ) * p1Deriv L N w x)
          (fun x ↦ (a : ℂ) * p1Deriv L N U x) +
        inner1D L (p1Deriv L N w) (fun x ↦ κASU * p1Deriv L N U x) =
      inner1D L (p1Deriv L N w)
        (fun x ↦ ((κ : ℂ) + ((τ * a ^ 2 : ℝ) : ℂ) + κASU) * p1Deriv L N U x) := by
    rw [hmul (κ : ℂ), h4, hmul κASU, hmul ((κ : ℂ) + ((τ * a ^ 2 : ℝ) : ℂ) + κASU)]; ring
  linear_combination hadd

/-- Reaction-term equivalence in the 1D Galerkin weak form: replacing `ω` by `ω + i s` replaces
`i ω` by `i ω - s`, adding the linear reaction term `- (w^h, s φ^h)`. -/
theorem galerkinWeakForm1D_reaction_equiv (a ω s κ : ℂ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (w U : Fin (N + 1) → ℂ) :
    galerkinWeakForm1D a (ω + Complex.I * s) κ L N w U =
      galerkinWeakForm1D a ω κ L N w U -
        inner1D L (p1Eval L N w) (fun x ↦ s * p1Eval L N U x) := by
  have hint1 : IntervalIntegrable
      (fun x ↦ p1Eval L N w x * (Complex.I * ω * p1Eval L N U x)) volume 0 L :=
    ((continuous_p1Eval L N w).mul
      (continuous_const.mul (continuous_p1Eval L N U))).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun x ↦ p1Eval L N w x * (s * p1Eval L N U x)) volume 0 L :=
    ((continuous_p1Eval L N w).mul
      (continuous_const.mul (continuous_p1Eval L N U))).intervalIntegrable 0 L
  rw [galerkinWeakForm1D_def, galerkinWeakForm1D_def]
  have hsub :
      inner1D L (p1Eval L N w) (fun x ↦ Complex.I * (ω + Complex.I * s) * p1Eval L N U x) =
        inner1D L (p1Eval L N w) (fun x ↦ Complex.I * ω * p1Eval L N U x) -
          inner1D L (p1Eval L N w) (fun x ↦ s * p1Eval L N U x) := by
    rw [inner1D_def, inner1D_def, inner1D_def, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    calc
      p1Eval L N w x * (Complex.I * (ω + Complex.I * s) * p1Eval L N U x)
        = p1Eval L N w x * (Complex.I * ω * p1Eval L N U x) +
            p1Eval L N w x * ((Complex.I * Complex.I) * s * p1Eval L N U x) := by ring
      _ = p1Eval L N w x * (Complex.I * ω * p1Eval L N U x) -
            p1Eval L N w x * (s * p1Eval L N U x) := by
          rw [Complex.I_mul_I]; ring
  have _ := hL
  have _ := hN
  rw [hsub]
  ring

/-- Steady convection-diffusion-reaction specialization: replacing `ω` by `i s` sets `i ω ↦ -s`
in the 1D Galerkin weak form. -/
theorem galerkinWeakForm1D_steady_reaction_equiv (a s κ : ℂ) (L : ℝ) (N : ℕ)
    (w U : Fin (N + 1) → ℂ) :
    galerkinWeakForm1D a (Complex.I * s) κ L N w U =
      inner1D L (p1Eval L N w) (fun x ↦ (-s) * p1Eval L N U x) +
        inner1D L (p1Eval L N w) (fun x ↦ a * p1Deriv L N U x) +
        inner1D L (p1Deriv L N w) (fun x ↦ κ * p1Deriv L N U x) := by
  rw [galerkinWeakForm1D_def]
  have heq :
      (fun x ↦ p1Eval L N w x * (Complex.I * (Complex.I * s) * p1Eval L N U x)) =
        (fun x ↦ p1Eval L N w x * ((-s) * p1Eval L N U x)) := by
    ext x
    calc
      p1Eval L N w x * (Complex.I * (Complex.I * s) * p1Eval L N U x)
        = p1Eval L N w x * ((Complex.I * Complex.I) * s * p1Eval L N U x) := by ring
      _ = p1Eval L N w x * ((-s) * p1Eval L N U x) := by rw [Complex.I_mul_I]; ring
  rw [inner1D_def, inner1D_def, heq]
  rfl

/-- Multidimensional reaction-term equivalence: subtracting `s φ` from
`complexStrongResidualMD a ω κ q φ` replaces the frequency factor `i ω` by `i ω - s`. -/
theorem complexStrongResidualMD_reaction_equiv {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → ℝ) (q φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (s : ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    complexStrongResidualMD a ω κ q φ x - s * φ x =
      (Complex.I * (ω : ℂ) - s) * φ x +
        ((inner ℝ (a x) (euclidGrad (fun y ↦ (φ y).re) x) : ℂ) +
          Complex.I * (inner ℝ (a x) (euclidGrad (fun y ↦ (φ y).im) x) : ℂ)) -
        ((euclidDiv (fun z ↦ κ z • euclidGrad (fun y ↦ (φ y).re) z) x : ℂ) +
          Complex.I * (euclidDiv (fun z ↦ κ z • euclidGrad (fun y ↦ (φ y).im) z) x : ℂ)) -
        q x := by
  rw [complexStrongResidualMD_def]
  ring

end ASUParameters

end Papers.arxiv_2305_12038

end
