module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Bessel Potential Kernel, Normalization Constants, and Heat-Kernel Subordination

This module formalizes the Bessel and Riesz normalization and composition constants, the
complex-order Macdonald modified Bessel function `macdonaldK`, the Bessel potential kernel
`besselPotentialKernel` on `ℝⁿ`, its order-one specialization, and its Mellin–heat and Bochner
subordination integral representations via `TauCeti.heatKernel`.

## Main declarations

* `Papers.«arxiv-2311.05095».rieszGamma`, `Papers.«arxiv-2311.05095».rieszCompConst`,
  `Papers.«arxiv-2311.05095».besselEta`, `Papers.«arxiv-2311.05095».besselCompConst`, and their
  real-valued counterparts: Riesz and Bessel potential normalization and composition constants,
  including ratio identities `rieszCompConst_eq_div_rieszGamma` and
  `besselCompConst_eq_div_besselEta`.
* `Papers.«arxiv-2311.05095».macdonaldK`: complex-order Macdonald modified Bessel function
  defined by Schläfli's integral, with real-axis bridges, modulus bound, holomorphy in both
  variables, and half-order closed form.
* `Papers.«arxiv-2311.05095».besselPotentialKernel`,
  `Papers.«arxiv-2311.05095».besselPotentialKernel_one_dim_one`,
  `Papers.«arxiv-2311.05095».besselPotentialKernel_one`,
  `Papers.«arxiv-2311.05095».integral_exp_neg_div_sub_mul_cpow`,
  `Papers.«arxiv-2311.05095».besselPotentialKernel_eq_integral_heatKernel`,
  `Papers.«arxiv-2311.05095».besselPotentialKernel_eq_integral_div`, and
  `Papers.«arxiv-2311.05095».besselPotentialKernel_ne_printed_heatKernel_236`: Bessel potential
  kernel on `EuclideanSpace ℝ (Fin n)`, order-one specialization, Mellin–Bessel heat integral,
  Bochner subordination / exponential-Laplace formulas, and `(2.30)` prefactor counterexample.

## Source correspondence

Formalizes material from `main.tex` (`arXiv:2311.05095v1`):

* Equations `(1.2)`–`(1.3)`, `(1.7)`–`(1.8)`, `(4.3)`, and `(4.6)`–`(4.7)`:
  `rieszGamma*`, `rieszCompConst*`, `besselEta*`, `besselCompConst*`.
* Equations `(2.4)`–`(2.5)`: `besselPotentialKernel`, `besselPotentialKernel_one_dim_one`,
  `besselPotentialKernel_one`.
* Equations `(2.29)`–`(2.31)` and Remark 4.5: `integral_exp_neg_div_sub_mul_cpow`,
  `besselPotentialKernel_eq_integral_heatKernel`, `besselPotentialKernel_eq_integral_div`.

## Formalization notes

* Equations `(2.30)`–`(2.31)` (`arXiv:2311.05095v1`, `main.tex`
  lines 682–687): omit the factor `(2π)^{-n/2}` when substituting `(2.5)` into `(2.29)`, printing
  `2^{-n/2}` instead of `(4π)^{-n/2}`; repaired in `besselPotentialKernel_eq_integral_div` and
  `besselPotentialKernel_eq_integral_heatKernel`, and witnessed by the counterexample
  `besselPotentialKernel_ne_printed_heatKernel_236`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Asymptotics
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2311_05095

/-! ### Normalization and composition constants -/

/-- Riesz potential normalization constant
`γ_{α,n} = π^(n / 2) * 2^(2 * α) * Γ(α) / Γ(n / 2 - α)`. -/
def rieszGamma (α : ℂ) (n : ℕ) : ℂ :=
  (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (2 : ℂ) ^ (2 * α) * Complex.Gamma α /
    Complex.Gamma ((n : ℂ) / 2 - α)

/-- Unfolding formula for `rieszGamma`. -/
theorem rieszGamma_def (α : ℂ) (n : ℕ) :
    rieszGamma α n =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (2 : ℂ) ^ (2 * α) * Complex.Gamma α /
        Complex.Gamma ((n : ℂ) / 2 - α) := by rfl

/-- Evaluation formula for `rieszGamma`. -/
@[simp, grind =]
theorem rieszGamma_apply (α : ℂ) (n : ℕ) :
    rieszGamma α n =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2) * (2 : ℂ) ^ (2 * α) * Complex.Gamma α /
        Complex.Gamma ((n : ℂ) / 2 - α) := by rfl

/-- Nonvanishing of `rieszGamma α n` for `0 < α.re < n / 2`. -/
theorem rieszGamma_ne_zero {α : ℂ} {n : ℕ} (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2) :
    rieszGamma α n ≠ 0 := by
  rw [rieszGamma_def]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsub : 0 < ((n : ℂ) / 2 - α).re := by simp; linarith
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)))
      (Complex.Gamma_ne_zero_of_re_pos hα0))
    (Complex.Gamma_ne_zero_of_re_pos hsub)

/-- Real-parameter Riesz potential normalization constant
`γ_{α,n} = π^(n / 2) * 2^(2 * α) * Γ(α) / Γ(n / 2 - α)`. -/
def rieszGammaReal (α : ℝ) (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (2 * α) * Real.Gamma α / Real.Gamma ((n : ℝ) / 2 - α)

/-- Unfolding formula for `rieszGammaReal`. -/
theorem rieszGammaReal_def (α : ℝ) (n : ℕ) :
    rieszGammaReal α n =
      Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (2 * α) * Real.Gamma α /
        Real.Gamma ((n : ℝ) / 2 - α) := by rfl

/-- Positivity of `rieszGammaReal α n` for `0 < α < n / 2`. -/
theorem rieszGammaReal_pos {α : ℝ} {n : ℕ} (hα0 : 0 < α) (hαn : α < (n : ℝ) / 2) :
    0 < rieszGammaReal α n := by
  rw [rieszGammaReal_def]
  exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.rpow_pos_of_pos zero_lt_two _)) (Real.Gamma_pos_of_pos hα0))
    (Real.Gamma_pos_of_pos (sub_pos.mpr hαn))

/-- Real-complex compatibility for `rieszGamma`. -/
theorem rieszGamma_ofReal (α : ℝ) (n : ℕ) : rieszGamma (α : ℂ) n = (rieszGammaReal α n : ℂ) := by
  rw [rieszGamma_def, rieszGammaReal_def]
  have hpi : (Real.pi : ℂ) ^ (((n : ℕ) : ℂ) / 2) = (Real.pi ^ ((n : ℝ) / 2) : ℝ) := by
    rw [Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  have h2 : (2 : ℂ) ^ (2 * (α : ℂ)) = ((2 : ℝ) ^ (2 * α) : ℝ) := by
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
  have hg1 : Complex.Gamma (α : ℂ) = (Real.Gamma α : ℂ) := Complex.Gamma_ofReal α
  have hg2 : Complex.Gamma (((n : ℕ) : ℂ) / 2 - (α : ℂ)) =
      (Real.Gamma ((n : ℝ) / 2 - α) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [hpi, h2, hg1, hg2]; push_cast; rfl

/-- Riesz composition constant
`k_{α,β,n} = π^(n / 2) * Γ(α) * Γ(β) * Γ(n / 2 - α - β) /`
`(Γ(α + β) * Γ(n / 2 - α) * Γ(n / 2 - β))`. -/
def rieszCompConst (α β : ℂ) (n : ℕ) : ℂ :=
  (Real.pi : ℂ) ^ ((n : ℂ) / 2) *
    (Complex.Gamma α * Complex.Gamma β * Complex.Gamma ((n : ℂ) / 2 - α - β)) /
    (Complex.Gamma (α + β) * Complex.Gamma ((n : ℂ) / 2 - α) * Complex.Gamma ((n : ℂ) / 2 - β))

/-- Unfolding formula for `rieszCompConst`. -/
theorem rieszCompConst_def (α β : ℂ) (n : ℕ) :
    rieszCompConst α β n =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2) *
        (Complex.Gamma α * Complex.Gamma β * Complex.Gamma ((n : ℂ) / 2 - α - β)) /
        (Complex.Gamma (α + β) * Complex.Gamma ((n : ℂ) / 2 - α) *
          Complex.Gamma ((n : ℂ) / 2 - β)) := by rfl

/-- Evaluation formula for `rieszCompConst`. -/
@[simp, grind =]
theorem rieszCompConst_apply (α β : ℂ) (n : ℕ) :
    rieszCompConst α β n =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2) *
        (Complex.Gamma α * Complex.Gamma β * Complex.Gamma ((n : ℂ) / 2 - α - β)) /
        (Complex.Gamma (α + β) * Complex.Gamma ((n : ℂ) / 2 - α) *
          Complex.Gamma ((n : ℂ) / 2 - β)) := by rfl

/-- Ratio representation `k_{α,β,n} = γ_{α,n} * γ_{β,n} / γ_{α + β,n}` for
`0 < α.re`, `0 < β.re`, and `(α + β).re < n / 2`. -/
theorem rieszCompConst_eq_div_rieszGamma {α β : ℂ} {n : ℕ}
    (hα0 : 0 < α.re) (hβ0 : 0 < β.re) (hαβn : (α + β).re < (n : ℝ) / 2) :
    rieszCompConst α β n =
      rieszGamma α n * rieszGamma β n / rieszGamma (α + β) n := by
  have hαn : α.re < (n : ℝ) / 2 := by
    have : (α + β).re = α.re + β.re := by simp
    linarith
  have hβn : β.re < (n : ℝ) / 2 := by
    have : (α + β).re = α.re + β.re := by simp
    linarith
  have hGαβ : Complex.Gamma (α + β) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGna : Complex.Gamma ((n : ℂ) / 2 - α) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGnb : Complex.Gamma ((n : ℂ) / 2 - β) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGnab : Complex.Gamma ((n : ℂ) / 2 - α - β) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp at hαβn ⊢; linarith)
  have hpi : (Real.pi : ℂ) ^ ((n : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2a : (2 : ℂ) ^ (2 * α) * (2 : ℂ) ^ (2 * β) = (2 : ℂ) ^ (2 * (α + β)) := by
    rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
  have h2nz : (2 : ℂ) ^ (2 * (α + β)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  rw [rieszCompConst_def, rieszGamma_def, rieszGamma_def, rieszGamma_def,
    show (n : ℂ) / 2 - (α + β) = (n : ℂ) / 2 - α - β by ring]
  field_simp [hGαβ, hGna, hGnb, hGnab, hpi, h2nz]
  rw [← h2a]
  ring

/-- Real-parameter Riesz composition constant. -/
def rieszCompConstReal (α β : ℝ) (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) *
    (Real.Gamma α * Real.Gamma β * Real.Gamma ((n : ℝ) / 2 - α - β)) /
    (Real.Gamma (α + β) * Real.Gamma ((n : ℝ) / 2 - α) * Real.Gamma ((n : ℝ) / 2 - β))

/-- Unfolding formula for `rieszCompConstReal`. -/
theorem rieszCompConstReal_def (α β : ℝ) (n : ℕ) :
    rieszCompConstReal α β n =
      Real.pi ^ ((n : ℝ) / 2) *
        (Real.Gamma α * Real.Gamma β * Real.Gamma ((n : ℝ) / 2 - α - β)) /
        (Real.Gamma (α + β) * Real.Gamma ((n : ℝ) / 2 - α) * Real.Gamma ((n : ℝ) / 2 - β)) := by
  rfl

/-- Positivity of `rieszCompConstReal α β n` for `0 < α`, `0 < β`, `α + β < n / 2`. -/
theorem rieszCompConstReal_pos {α β : ℝ} {n : ℕ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hαβn : α + β < (n : ℝ) / 2) :
    0 < rieszCompConstReal α β n := by
  rw [rieszCompConstReal_def]
  exact div_pos
    (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (mul_pos (mul_pos (Real.Gamma_pos_of_pos hα0) (Real.Gamma_pos_of_pos hβ0))
        (Real.Gamma_pos_of_pos (by linarith))))
    (mul_pos (mul_pos (Real.Gamma_pos_of_pos (add_pos hα0 hβ0))
      (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith)))

/-- Real-complex compatibility for `rieszCompConst`. -/
theorem rieszCompConst_ofReal (α β : ℝ) (n : ℕ) :
    rieszCompConst (α : ℂ) (β : ℂ) n = (rieszCompConstReal α β n : ℂ) := by
  rw [rieszCompConst_def, rieszCompConstReal_def]
  have hpi : (Real.pi : ℂ) ^ (((n : ℕ) : ℂ) / 2) = (Real.pi ^ ((n : ℝ) / 2) : ℝ) := by
    rw [Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  have hg1 : Complex.Gamma (α : ℂ) = (Real.Gamma α : ℂ) := Complex.Gamma_ofReal α
  have hg2 : Complex.Gamma (β : ℂ) = (Real.Gamma β : ℂ) := Complex.Gamma_ofReal β
  have hg3 : Complex.Gamma (((n : ℕ) : ℂ) / 2 - (α : ℂ) - (β : ℂ)) =
      (Real.Gamma ((n : ℝ) / 2 - α - β) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hg4 : Complex.Gamma ((α : ℂ) + (β : ℂ)) = (Real.Gamma (α + β) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hg5 : Complex.Gamma (((n : ℕ) : ℂ) / 2 - (α : ℂ)) =
      (Real.Gamma ((n : ℝ) / 2 - α) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hg6 : Complex.Gamma (((n : ℕ) : ℂ) / 2 - (β : ℂ)) =
      (Real.Gamma ((n : ℝ) / 2 - β) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [hpi, hg1, hg2, hg3, hg4, hg5, hg6]; push_cast; rfl

/-- Bessel potential normalization constant
`η_{α,n} = (2 * π)^(n / 2) * 2^(α - 1) * Γ(α)`. -/
def besselEta (α : ℂ) (n : ℕ) : ℂ :=
  (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) * (2 : ℂ) ^ (α - 1) * Complex.Gamma α

/-- Unfolding formula for `besselEta`. -/
theorem besselEta_def (α : ℂ) (n : ℕ) :
    besselEta α n = (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) * (2 : ℂ) ^ (α - 1) * Complex.Gamma α := by
  rfl

/-- Evaluation formula for `besselEta`. -/
@[simp, grind =]
theorem besselEta_apply (α : ℂ) (n : ℕ) :
    besselEta α n = (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) * (2 : ℂ) ^ (α - 1) * Complex.Gamma α := by
  rfl

/-- Nonvanishing of `besselEta α n` for `0 < α.re`. -/
theorem besselEta_ne_zero {α : ℂ} {n : ℕ} (hα : 0 < α.re) : besselEta α n ≠ 0 := by
  rw [besselEta_def]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact mul_ne_zero
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)))
    (Complex.Gamma_ne_zero_of_re_pos hα)

/-- Real-parameter Bessel potential normalization constant
`η_{α,n} = (2 * π)^(n / 2) * 2^(α - 1) * Γ(α)`. -/
def besselEtaReal (α : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (α - 1) * Real.Gamma α

/-- Unfolding formula for `besselEtaReal`. -/
theorem besselEtaReal_def (α : ℝ) (n : ℕ) :
    besselEtaReal α n = (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (α - 1) * Real.Gamma α := by
  rfl

/-- Positivity of `besselEtaReal α n` for `0 < α`. -/
theorem besselEtaReal_pos {α : ℝ} {n : ℕ} (hα : 0 < α) : 0 < besselEtaReal α n := by
  rw [besselEtaReal_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos zero_lt_two _)) (Real.Gamma_pos_of_pos hα)

/-- Real-complex compatibility for `besselEta`. -/
theorem besselEta_ofReal (α : ℝ) (n : ℕ) : besselEta (α : ℂ) n = (besselEtaReal α n : ℂ) := by
  rw [besselEta_def, besselEtaReal_def]
  have h1 : (2 * (Real.pi : ℂ)) ^ (((n : ℕ) : ℂ) / 2) = ((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) := by
    rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; push_cast; rfl
  have h2 : (2 : ℂ) ^ ((α : ℂ) - 1) = ((2 : ℝ) ^ (α - 1) : ℝ) := by
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
  rw [h1, h2, Complex.Gamma_ofReal]; push_cast; rfl

/-- Bessel composition constant
`κ_{α,β,n} = (2 * π)^(n / 2) * 2^(-1) * Γ(α) * Γ(β) / Γ(α + β)`. -/
def besselCompConst (α β : ℂ) (n : ℕ) : ℂ :=
  (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) * (2 : ℂ) ^ (-1 : ℂ) * Complex.Gamma α * Complex.Gamma β /
    Complex.Gamma (α + β)

/-- Unfolding formula for `besselCompConst`. -/
theorem besselCompConst_def (α β : ℂ) (n : ℕ) :
    besselCompConst α β n =
      (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) * (2 : ℂ) ^ (-1 : ℂ) * Complex.Gamma α * Complex.Gamma β /
        Complex.Gamma (α + β) := by rfl

/-- Evaluation formula for `besselCompConst`. -/
@[simp, grind =]
theorem besselCompConst_apply (α β : ℂ) (n : ℕ) :
    besselCompConst α β n =
      (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) * (2 : ℂ) ^ (-1 : ℂ) * Complex.Gamma α * Complex.Gamma β /
        Complex.Gamma (α + β) := by rfl

/-- Ratio representation `κ_{α,β,n} = η_{α,n} * η_{β,n} / η_{α + β,n}` for
`0 < α.re`, `0 < β.re`. -/
theorem besselCompConst_eq_div_besselEta {α β : ℂ} {n : ℕ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    besselCompConst α β n = besselEta α n * besselEta β n / besselEta (α + β) n := by
  have hGαβ : Complex.Gamma (α + β) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2pi : (2 * Real.pi : ℂ) ^ ((n : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have h2ab : (2 : ℂ) ^ (α + β - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have h2rel : (2 : ℂ) ^ (α - 1) * (2 : ℂ) ^ (β - 1) =
      (2 : ℂ) ^ (-1 : ℂ) * (2 : ℂ) ^ (α + β - 1) := by
    rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero]
    congr 1; ring
  rw [besselCompConst_def, besselEta_def, besselEta_def, besselEta_def]
  field_simp [hGαβ, h2pi, h2ab]
  linear_combination -Complex.Gamma α * Complex.Gamma β * h2rel

/-- Real-parameter Bessel composition constant. -/
def besselCompConstReal (α β : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-1 : ℝ) * Real.Gamma α * Real.Gamma β /
    Real.Gamma (α + β)

/-- Unfolding formula for `besselCompConstReal`. -/
theorem besselCompConstReal_def (α β : ℝ) (n : ℕ) :
    besselCompConstReal α β n =
      (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-1 : ℝ) * Real.Gamma α * Real.Gamma β /
        Real.Gamma (α + β) := by rfl

/-- Positivity of `besselCompConstReal α β n` for `0 < α`, `0 < β`. -/
theorem besselCompConstReal_pos {α β : ℝ} {n : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    0 < besselCompConstReal α β n := by
  rw [besselCompConstReal_def]
  exact div_pos
    (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos zero_lt_two _)) (Real.Gamma_pos_of_pos hα))
      (Real.Gamma_pos_of_pos hβ))
    (Real.Gamma_pos_of_pos (add_pos hα hβ))

/-- Real-complex compatibility for `besselCompConst`. -/
theorem besselCompConst_ofReal (α β : ℝ) (n : ℕ) :
    besselCompConst (α : ℂ) (β : ℂ) n = (besselCompConstReal α β n : ℂ) := by
  rw [besselCompConst_def, besselCompConstReal_def]
  have h1 : (2 * (Real.pi : ℂ)) ^ (((n : ℕ) : ℂ) / 2) = ((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) := by
    rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; push_cast; rfl
  have h2 : (2 : ℂ) ^ (-1 : ℂ) = ((2 : ℝ) ^ (-1 : ℝ) : ℝ) := by
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
  have hg3 : Complex.Gamma ((α : ℂ) + (β : ℂ)) = (Real.Gamma (α + β) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [h1, h2, Complex.Gamma_ofReal, Complex.Gamma_ofReal, hg3]; push_cast; rfl

/-! ### Slit-plane helpers and complex-order Macdonald function `macdonaldK` -/

/-- Characterization of the complement of the nonnegative real ray via `Complex.slitPlane`. -/
theorem neg_mem_slitPlane_iff (z : ℂ) :
    -z ∈ Complex.slitPlane ↔ z ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.neg_re, Complex.neg_im, neg_pos, neg_ne_zero, mem_image, mem_Ici, not_exists,
    not_and]
  constructor
  · rintro (hz | hz) x hx hzx
    · have hre := congrArg Complex.re hzx; simp at hre; linarith
    · have him := congrArg Complex.im hzx; simp at him; exact hz him.symm
  · intro hz
    by_cases him : z.im = 0
    · left
      by_contra! hle
      exact hz z.re hle (Complex.ext rfl him.symm)
    · right; exact him

/-- Positivity of the real part of the principal square root `(-z)^(1/2)` off `[0, ∞)`. -/
theorem re_cpow_half_neg_pos {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    0 < ((-z) ^ (1 / 2 : ℂ)).re := by
  have hslit : -z ∈ Complex.slitPlane := (neg_mem_slitPlane_iff z).mpr hz
  have hne : -z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have harg1 : -(Real.pi / 2) < (-z).arg * (1 / 2) := by
    have hlt := (Complex.arg_mem_Ioc (-z)).1
    have hne_pi : (-z).arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hslit
    linarith
  have harg2 : (-z).arg * (1 / 2) < Real.pi / 2 := by
    have hle := (Complex.arg_mem_Ioc (-z)).2
    have hne_pi : (-z).arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hslit
    linarith [lt_of_le_of_ne hle hne_pi]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.cpow_ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _)
    (Real.cos_pos_of_mem_Ioo ⟨harg1, harg2⟩)

/-- A negative real number `-(λ : ℂ)` with `0 < λ` lies outside `[0, ∞)`. -/
theorem neg_ofReal_notMem_Ici {r : ℝ} (hr : 0 < r) :
    -(r : ℂ) ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
  rw [← neg_mem_slitPlane_iff, neg_neg, Complex.ofReal_mem_slitPlane]
  exact hr

/-- Complex-order Macdonald modified Bessel function defined via Schläfli's integral on `(0, ∞)`. -/
@[pp_nodot]
def macdonaldK (ν ζ : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.cosh (ν * (t : ℂ))

/-- Unfolding formula for `macdonaldK`. -/
theorem macdonaldK_def (ν ζ : ℂ) :
    macdonaldK ν ζ =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.cosh (ν * (t : ℂ)) := by
  rfl

/-- Real-order bridge to `Complex.besselK`. -/
@[simp, grind =]
theorem macdonaldK_ofReal_left (ν : ℝ) (ζ : ℂ) :
    macdonaldK (ν : ℂ) ζ = Complex.besselK ν ζ := by
  simp only [macdonaldK_def, Complex.besselK_def, ← Complex.ofReal_mul, Complex.ofReal_cosh]

/-- Real-argument and real-order bridge to `Real.besselK`. -/
@[grind =]
theorem macdonaldK_ofReal (ν x : ℝ) :
    macdonaldK (ν : ℂ) (x : ℂ) = (Real.besselK ν x : ℂ) := by
  rw [macdonaldK_ofReal_left, Complex.besselK_ofReal]

/-- Order reflection symmetry `macdonaldK (-ν) ζ = macdonaldK ν ζ`. -/
@[simp, grind =]
theorem macdonaldK_neg_left (ν ζ : ℂ) : macdonaldK (-ν) ζ = macdonaldK ν ζ := by
  simp only [macdonaldK_def, neg_mul, Complex.cosh_neg]

private lemma norm_complex_cosh_le (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.cosh w.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div, Complex.norm_two]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  calc ‖Complex.exp w + Complex.exp (-w)‖
      ≤ ‖Complex.exp w‖ + ‖Complex.exp (-w)‖ := norm_add_le _ _
    _ = Real.exp w.re + Real.exp (-w.re) := by simp [Complex.norm_exp]

private lemma abs_cos_le_norm_cosh (ν : ℂ) (t : ℝ) :
    |Real.cos (ν.im * t)| ≤ ‖Complex.cosh (ν * (t : ℂ))‖ := by
  have hsplit : ν * (t : ℂ) = ((ν.re * t : ℝ) : ℂ) + ((ν.im * t : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hcos : Complex.cosh (ν * (t : ℂ)) =
      (Real.cosh (ν.re * t) : ℂ) * (Real.cos (ν.im * t) : ℂ) +
        (Real.sinh (ν.re * t) : ℂ) * (Real.sin (ν.im * t) : ℂ) * Complex.I := by
    rw [hsplit, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hre : (Complex.cosh (ν * (t : ℂ))).re = Real.cosh (ν.re * t) * Real.cos (ν.im * t) := by
    rw [hcos]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  calc |Real.cos (ν.im * t)|
      ≤ Real.cosh (ν.re * t) * |Real.cos (ν.im * t)| :=
        le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_cosh _)
    _ = |(Complex.cosh (ν * (t : ℂ))).re| := by
        rw [hre, abs_mul, abs_of_pos (Real.cosh_pos _)]
    _ ≤ ‖Complex.cosh (ν * (t : ℂ))‖ := Complex.abs_re_le_norm _

private lemma not_integrableOn_abs_cos_Ioi (r : ℝ) :
    ¬ IntegrableOn (fun t : ℝ ↦ |Real.cos (r * t)|) (Ioi 0) := by
  intro hint
  have hsq_int : IntegrableOn (fun t : ℝ ↦ Real.cos (r * t) ^ 2) (Ioi 0) := by
    refine hint.mono' ((by fun_prop : Continuous _).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (Real.cos (r * t)), Real.abs_cos_le_one (r * t),
      sq_abs (Real.cos (r * t))]
  set M := ∫ t in Ioi (0 : ℝ), Real.cos (r * t) ^ 2
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hM : ∀ N : ℝ, 0 ≤ N → ∫ t in (0 : ℝ)..N, Real.cos (r * t) ^ 2 ≤ M := fun N hN ↦ by
    rw [intervalIntegral.integral_of_le hN]
    exact setIntegral_mono_set hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      Ioc_subset_Ioi_self.eventuallySubset
  rcases eq_or_ne r 0 with rfl | hr
  · have hN := hM (M + 1) (by linarith)
    simp at hN
    linarith
  · set N : ℝ := 2 * (|M| + 2) + 1 / |r|
    have hN0 : 0 ≤ N := by positivity
    have hftc : ∫ t in (0 : ℝ)..N, Real.cos (r * t) ^ 2 =
        N / 2 + Real.sin (2 * r * N) / (4 * r) := by
      let F : ℝ → ℝ := fun t ↦ t / 2 + Real.sin (2 * r * t) / (4 * r)
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) N, HasDerivAt F (Real.cos (r * t) ^ 2) t := fun t _ ↦ by
        have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * r * u) / (4 * r))
            (Real.cos (2 * r * t) / 2) t := by
          have hs := (Real.hasDerivAt_sin (2 * r * t)).comp t
            ((hasDerivAt_id t).const_mul (2 * r))
          refine (hs.div_const (4 * r)).congr_deriv ?_
          field_simp [hr]; ring
        refine (((hasDerivAt_id t).div_const 2).add h2).congr_deriv ?_
        rw [Real.cos_sq, show 2 * (r * t) = 2 * r * t by ring]
      have hcont : Continuous (fun t : ℝ ↦ Real.cos (r * t) ^ 2) := by fun_prop
      simpa [F] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 N)
    have hbd : |Real.sin (2 * r * N) / (4 * r)| ≤ 1 / (4 * |r|) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    have hNhalf : N / 2 = |M| + 2 + 1 / (2 * |r|) := by dsimp [N]; ring
    have hlow : N / 2 - 1 / (4 * |r|) ≤ M := by
      have := hM N hN0
      rw [hftc] at this
      linarith [(abs_le.mp hbd).1]
    have h1 : 1 / (4 * |r|) ≤ 1 / (2 * |r|) := by gcongr; norm_num
    linarith [le_abs_self M]

private lemma integrableOn_macdonaldK (ν : ℂ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.cosh (ν * (t : ℂ)))
      (Ioi 0) := by
  refine (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν.re hζ).mono'
    ((by fun_prop : Continuous _).aestronglyMeasurable.restrict) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_exp, show (-ζ * (Real.cosh t : ℂ)).re = -ζ.re * Real.cosh t by simp]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_complex_cosh_le (ν * (t : ℂ)))
    (Real.exp_pos _).le

private lemma not_integrableOn_macdonaldK (ν : ℂ) {ζ : ℂ} (hζ : ζ.re ≤ 0) :
    ¬ IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.cosh (ν * (t : ℂ)))
      (Ioi 0) := by
  intro hint
  apply not_integrableOn_abs_cos_Ioi ν.im
  refine hint.norm.mono'
    ((by fun_prop : Continuous fun t : ℝ ↦ |Real.cos (ν.im * t)|).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (_ : 0 < t)
  rw [Real.norm_of_nonneg (abs_nonneg _), norm_mul, Complex.norm_exp,
    show (-ζ * (Real.cosh t : ℂ)).re = -ζ.re * Real.cosh t by simp]
  have hexp : 1 ≤ Real.exp (-ζ.re * Real.cosh t) :=
    Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hζ) (Real.cosh_pos t).le)
  exact (abs_cos_le_norm_cosh ν t).trans (le_mul_of_one_le_left (norm_nonneg _) hexp)

/-- Unconditional modulus bound `‖macdonaldK ν ζ‖ ≤ Real.besselK ν.re ζ.re`. -/
theorem norm_macdonaldK_le (ν ζ : ℂ) : ‖macdonaldK ν ζ‖ ≤ Real.besselK ν.re ζ.re := by
  rcases le_or_gt ζ.re 0 with hζ | hζ
  · rw [macdonaldK_def, Real.besselK_def,
      integral_undef (not_integrableOn_macdonaldK ν hζ),
      integral_undef (Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos ν.re hζ),
      norm_zero]
  · rw [macdonaldK_def, Real.besselK_def]
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (integrableOn_macdonaldK ν hζ).norm
        (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν.re hζ) measurableSet_Ioi fun t _ ↦ ?_)
    rw [norm_mul, Complex.norm_exp, show (-ζ * (Real.cosh t : ℂ)).re = -ζ.re * Real.cosh t by simp]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_complex_cosh_le (ν * (t : ℂ)))
      (Real.exp_pos _).le

/-- Complex-analyticity of `ν ↦ macdonaldK ν ζ` on all of `ℂ` when `0 < ζ.re`. -/
@[fun_prop]
theorem analyticAt_macdonaldK_left {ζ : ℂ} (hζ : 0 < ζ.re) (ν₀ : ℂ) :
    AnalyticAt ℂ (fun ν ↦ macdonaldK ν ζ) ν₀ := by
  let R : ℝ := ‖ν₀‖ + 1
  let F : ℂ → ℝ → ℂ :=
    fun ν t ↦ Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.cosh (ν * (t : ℂ))
  let F' : ℂ → ℝ → ℂ :=
    fun ν t ↦ Complex.exp (-ζ * (Real.cosh t : ℂ)) * (t : ℂ) * Complex.sinh (ν * (t : ℂ))
  let bound : ℝ → ℝ := fun t ↦ 2 * (Real.exp (-ζ.re * Real.cosh t) * Real.cosh ((R + 1) * t))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (R + 1) hζ).const_mul 2
  have hd : ∀ ν ∈ ball ν₀ 1, HasDerivAt (fun w ↦ macdonaldK w ζ) (∫ t in Ioi (0 : ℝ), F' ν t) ν :=
    fun ν (hν : dist ν ν₀ < 1) ↦ by
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Ioi (0 : ℝ))) (s := ball ν₀ 1) (F := F) (F' := F') (bound := bound)
        (isOpen_ball.mem_nhds hν)
        (Eventually.of_forall fun w ↦ (by fun_prop : Continuous (F w)).aestronglyMeasurable)
        (integrableOn_macdonaldK ν hζ)
        (by fun_prop : Continuous (F' ν)).aestronglyMeasurable ?_ hb_int ?_
      · exact hdom.2
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w
          (hw : dist w ν₀ < 1)
        have hwR : |w.re| ≤ R := by
          calc |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
            _ = ‖(w - ν₀) + ν₀‖ := by ring_nf
            _ ≤ ‖w - ν₀‖ + ‖ν₀‖ := norm_add_le _ _
            _ ≤ R := by linarith [mem_ball_iff_norm.mp hw]
        have hsinh : ‖Complex.sinh (w * (t : ℂ))‖ ≤ Real.cosh (R * t) := by
          rw [Complex.sinh, norm_div, Complex.norm_two, Real.cosh_eq]
          refine div_le_div_of_nonneg_right ?_ zero_le_two
          calc ‖Complex.exp (w * (t : ℂ)) - Complex.exp (-(w * (t : ℂ)))‖
              ≤ ‖Complex.exp (w * (t : ℂ))‖ + ‖Complex.exp (-(w * (t : ℂ)))‖ := norm_sub_le _ _
            _ = Real.exp (w.re * t) + Real.exp (-(w.re * t)) := by simp [Complex.norm_exp]
            _ ≤ Real.exp (R * t) + Real.exp (-(R * t)) := by
                have hc1 : (Real.exp (w.re * t) + Real.exp (-(w.re * t))) / 2 =
                    Real.cosh (w.re * t) := (Real.cosh_eq _).symm
                have hc2 : (Real.exp (R * t) + Real.exp (-(R * t))) / 2 =
                    Real.cosh (R * t) := (Real.cosh_eq _).symm
                have hmon : Real.cosh (|w.re| * t) ≤ Real.cosh (R * t) :=
                  Real.cosh_le_cosh.mpr (by
                    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) ht.le),
                      abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ R) ht.le)]
                    exact mul_le_mul_of_nonneg_right hwR ht.le)
                have habs : Real.cosh (w.re * t) = Real.cosh (|w.re| * t) := by
                  rcases le_or_gt 0 w.re with h | h
                  · rw [abs_of_nonneg h]
                  · rw [abs_of_neg h, neg_mul, Real.cosh_neg]
                linarith
        have ht_exp : t * Real.cosh (R * t) ≤ 2 * Real.cosh ((R + 1) * t) := by
          have ht1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
          have hc1 : Real.cosh (R * t) ≤ Real.exp (R * t) := by
            rw [Real.cosh_eq]
            have : Real.exp (-(R * t)) ≤ Real.exp (R * t) :=
              Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ R by positivity])
            linarith
          have hexp : Real.exp ((R + 1) * t) ≤ 2 * Real.cosh ((R + 1) * t) := by
            rw [Real.cosh_eq]; linarith [Real.exp_pos (-((R + 1) * t))]
          calc t * Real.cosh (R * t) ≤ Real.exp t * Real.exp (R * t) :=
                mul_le_mul ht1 hc1 (Real.cosh_pos _).le (Real.exp_pos t).le
            _ = Real.exp ((R + 1) * t) := by rw [← Real.exp_add]; ring_nf
            _ ≤ 2 * Real.cosh ((R + 1) * t) := hexp
        dsimp only [F', bound]
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht, show (-ζ * (Real.cosh t : ℂ)).re = -ζ.re * Real.cosh t by simp]
        calc Real.exp (-ζ.re * Real.cosh t) * t * ‖Complex.sinh (w * (t : ℂ))‖
            ≤ Real.exp (-ζ.re * Real.cosh t) * t * Real.cosh (R * t) :=
              mul_le_mul_of_nonneg_left hsinh (by positivity)
          _ = Real.exp (-ζ.re * Real.cosh t) * (t * Real.cosh (R * t)) := by ring
          _ ≤ Real.exp (-ζ.re * Real.cosh t) * (2 * Real.cosh ((R + 1) * t)) :=
              mul_le_mul_of_nonneg_left ht_exp (Real.exp_pos _).le
          _ = 2 * (Real.exp (-ζ.re * Real.cosh t) * Real.cosh ((R + 1) * t)) := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
        have h1 : HasDerivAt (fun u : ℂ ↦ u * (t : ℂ)) (t : ℂ) w := by
          simpa using (hasDerivAt_id w).mul_const (t : ℂ)
        exact ((h1.ccosh).const_mul _).congr_deriv (by dsimp only [F']; ring)
  have hdiff : DifferentiableOn ℂ (fun ν ↦ macdonaldK ν ζ) (ball ν₀ 1) :=
    fun ν hν ↦ (hd ν hν).differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))

/-- Complex-analyticity of `ζ ↦ macdonaldK ν ζ` on `{ζ : ℂ | 0 < ζ.re}`. -/
@[fun_prop]
theorem analyticAt_macdonaldK_right (ν : ℂ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    AnalyticAt ℂ (macdonaldK ν) ζ := by
  have hζ2 : 0 < ζ.re / 2 := half_pos hζ
  let F : ℂ → ℝ → ℂ :=
    fun w t ↦ Complex.exp (-w * (Real.cosh t : ℂ)) * Complex.cosh (ν * (t : ℂ))
  let F' : ℂ → ℝ → ℂ :=
    fun w t ↦
      -(Complex.exp (-w * (Real.cosh t : ℂ)) * (Real.cosh t : ℂ) * Complex.cosh (ν * (t : ℂ)))
  let bound : ℝ → ℝ := fun t ↦
    (Real.exp (-(ζ.re / 2) * Real.cosh t) * Real.cosh ((ν.re - 1) * t) +
      Real.exp (-(ζ.re / 2) * Real.cosh t) * Real.cosh ((ν.re + 1) * t)) / 2
  have hb_int : IntegrableOn bound (Ioi 0) :=
    ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh (ν.re - 1) hζ2).add
      (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (ν.re + 1) hζ2)).div_const 2
  have htwo : ∀ t : ℝ, 2 * Real.cosh t * Real.cosh (ν.re * t) =
      Real.cosh ((ν.re - 1) * t) + Real.cosh ((ν.re + 1) * t) := fun t ↦ by
    rw [show (ν.re - 1) * t = ν.re * t - t by ring, show (ν.re + 1) * t = ν.re * t + t by ring,
      Real.cosh_sub, Real.cosh_add]; ring
  have hd : ∀ w ∈ {u : ℂ | ζ.re / 2 < u.re},
      HasDerivAt (macdonaldK ν) (∫ t in Ioi (0 : ℝ), F' w t) w :=
    fun w (hw : ζ.re / 2 < w.re) ↦ by
      have hw0 : 0 < w.re := lt_trans hζ2 hw
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Ioi (0 : ℝ))) (s := {u : ℂ | ζ.re / 2 < u.re})
        (F := F) (F' := F') (bound := bound)
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw)
        (Eventually.of_forall fun u ↦ (by fun_prop : Continuous (F u)).aestronglyMeasurable)
        (integrableOn_macdonaldK ν hw0)
        (by fun_prop : Continuous (F' w)).aestronglyMeasurable ?_ hb_int ?_
      · exact hdom.2
      · refine Eventually.of_forall fun t u (hu : ζ.re / 2 < u.re) ↦ ?_
        dsimp only [F', bound]
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.cosh_pos t),
          show (-u * (Real.cosh t : ℂ)).re = -u.re * Real.cosh t by simp]
        have hexp : Real.exp (-u.re * Real.cosh t) ≤ Real.exp (-(ζ.re / 2) * Real.cosh t) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos t])
        have hprod : Real.exp (-u.re * Real.cosh t) * Real.cosh t * ‖Complex.cosh (ν * (t : ℂ))‖ ≤
            Real.exp (-(ζ.re / 2) * Real.cosh t) * Real.cosh t * Real.cosh (ν.re * t) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hexp (Real.cosh_pos t).le)
            (by simpa using norm_complex_cosh_le (ν * (t : ℂ))) (norm_nonneg _) (by positivity)
        linarith [show Real.exp (-(ζ.re / 2) * Real.cosh t) * Real.cosh t * Real.cosh (ν.re * t) =
            (Real.exp (-(ζ.re / 2) * Real.cosh t) * Real.cosh ((ν.re - 1) * t) +
              Real.exp (-(ζ.re / 2) * Real.cosh t) * Real.cosh ((ν.re + 1) * t)) / 2 by
          linear_combination Real.exp (-(ζ.re / 2) * Real.cosh t) / 2 * htwo t]
      · refine Eventually.of_forall fun t u _ ↦ ?_
        have h1 : HasDerivAt (fun s : ℂ ↦ -s * (Real.cosh t : ℂ)) (-(Real.cosh t : ℂ)) u :=
          ((hasDerivAt_id u).neg.mul_const _).congr_deriv (by ring)
        exact (h1.cexp.mul_const _).congr_deriv (by dsimp only [F']; ring)
  have hdiff : DifferentiableOn ℂ (macdonaldK ν) {u : ℂ | ζ.re / 2 < u.re} :=
    fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt
  exact hdiff.analyticAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hζ))

private lemma eqOn_rightHalfPlane_of_eqOn_pos {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re}) (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (hpos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) : EqOn f g {z : ℂ | 0 < z.re} := by
  have hre : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto 1).comp hre) (Eventually.of_forall fun n heq ↦ by
        have hre := congrArg Complex.re heq
        simp only [Complex.ofReal_re, Complex.one_re] at hre
        have hposn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (by simp) (htend.frequently (Frequently.of_forall fun n ↦ hpos _ (by positivity)))

/-- Half-order closed form `macdonaldK (1 / 2) ζ = (π / 2)^(1/2) * ζ^(-1/2) * exp (-ζ)`
for `0 < ζ.re`. -/
theorem macdonaldK_one_half {ζ : ℂ} (hζ : 0 < ζ.re) :
    macdonaldK (1 / 2 : ℂ) ζ =
      ((Real.pi / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ζ ^ (-(1 / 2 : ℂ)) * Complex.exp (-ζ) := by
  refine eqOn_rightHalfPlane_of_eqOn_pos
    (g := fun w : ℂ ↦
      ((Real.pi / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * w ^ (-(1 / 2 : ℂ)) * Complex.exp (-w))
    (fun _ hw ↦ analyticAt_macdonaldK_right (1 / 2 : ℂ) hw)
    (fun _ hw ↦ ?_) (fun x hx ↦ ?_) hζ
  · have hmem : _ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    fun_prop (disch := exact hmem)
  · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, macdonaldK_ofReal,
      Real.besselK_one_half hx]
    have hsqrt : (Real.sqrt (Real.pi / (2 * x)) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (x : ℂ) ^ (-(1 / 2 : ℂ)) := by
      have h1 :
          Real.sqrt (Real.pi / (2 * x)) = (Real.pi / 2) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, show Real.pi / (2 * x) = (Real.pi / 2) * x⁻¹ by ring,
          Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hx.le,
          ← Real.rpow_neg hx.le]
      rw [h1, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity),
        Complex.ofReal_cpow hx.le]
      push_cast; rfl
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, hsqrt]; push_cast; rfl

/-- Negative half-order closed form `macdonaldK (-1 / 2) ζ = (π / 2)^(1/2) * ζ^(-1/2) * exp (-ζ)`
for `0 < ζ.re`. -/
theorem macdonaldK_neg_one_half {ζ : ℂ} (hζ : 0 < ζ.re) :
    macdonaldK (-(1 / 2 : ℂ)) ζ =
      ((Real.pi / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ζ ^ (-(1 / 2 : ℂ)) * Complex.exp (-ζ) := by
  rw [macdonaldK_neg_left, macdonaldK_one_half hζ]

/-! ### Bessel potential kernel, order-one specialization, and Bochner subordination -/

/-- The Bessel potential kernel `g_{α,n}^∨(z; x)` on `EuclideanSpace ℝ (Fin n)`. -/
def besselPotentialKernel (n : ℕ) (α z : ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (2 : ℂ) ^ (1 - α) * (Complex.Gamma α)⁻¹ *
    (-z) ^ (((n : ℂ) - 2 * α) / 4) * (‖x‖ : ℂ) ^ (α - (n : ℂ) / 2) *
    macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))

/-- Unfolding formula for `besselPotentialKernel`. -/
theorem besselPotentialKernel_def (n : ℕ) (α z : ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    besselPotentialKernel n α z x =
      ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (2 : ℂ) ^ (1 - α) * (Complex.Gamma α)⁻¹ *
        (-z) ^ (((n : ℂ) - 2 * α) / 4) * (‖x‖ : ℂ) ^ (α - (n : ℂ) / 2) *
        macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) := by
  rfl

private lemma mul_cpow_ofReal_pos {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (w * (r : ℂ)) ^ s = w ^ s * (r : ℂ) ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hw hrC), Complex.cpow_def_of_ne_zero hw,
    Complex.cpow_def_of_ne_zero hrC, Complex.log_mul_ofReal r hr w hw, ← Complex.ofReal_log hr.le,
    add_mul, Complex.exp_add, mul_comm]

private lemma cpow_half_cpow {w : ℂ} (hw : w ∈ Complex.slitPlane) (s : ℂ) :
    (w ^ (1 / 2 : ℂ)) ^ s = w ^ ((1 / 2 : ℂ) * s) := by
  have him : |w.arg / 2| < Real.pi / 2 := by
    have h1 := (Complex.arg_mem_Ioc w).1
    have h2 := lt_of_le_of_ne (Complex.arg_mem_Ioc w).2 (Complex.slitPlane_arg_ne_pi hw)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlog : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
    ring
  rw [Complex.cpow_mul s (by rw [hlog]; linarith [(abs_lt.mp him).1, Real.pi_pos])
    (by rw [hlog]; linarith [(abs_lt.mp him).2, Real.pi_pos])]

/-- Order-one Bessel potential kernel in dimension `n = 1` for `z ∉ [0, ∞)` and `x ≠ 0`. -/
theorem besselPotentialKernel_one_dim_one {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    besselPotentialKernel 1 1 z x =
      (2 * (-z) ^ (1 / 2 : ℂ))⁻¹ * Complex.exp (-(-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hslit : -z ∈ Complex.slitPlane := (neg_mem_slitPlane_iff z).mpr hz
  have hne : -z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hwre : 0 < ((-z) ^ (1 / 2 : ℂ)).re := re_cpow_half_neg_pos hz
  have hargre : 0 < ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)).re := by
    simpa using mul_pos hwre hx0
  have hwne : (-z) ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦ by
    simp only [h, Complex.zero_re] at hwre; exact lt_irrefl _ hwre
  rw [besselPotentialKernel_def]
  simp only [Nat.cast_one, sub_self, Complex.cpow_zero, mul_one, Complex.Gamma_one, inv_one]
  rw [show (1 : ℂ) / 2 - 1 = -(1 / 2 : ℂ) by ring, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring,
    macdonaldK_neg_one_half hargre, mul_cpow_ofReal_pos hwne hx0,
    cpow_half_cpow hslit]
  have h2pi :
      (((2 * Real.pi : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
        (2 : ℂ)⁻¹ := by
    have h1 : (2 * Real.pi : ℝ) ^ (-(1 : ℝ) / 2) = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
      congr 1; ring
    have h2 : ((Real.pi / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((Real.pi / 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    rw [h1, h2, ← Complex.ofReal_mul, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    have hprod : (2 * Real.pi)⁻¹ * (Real.pi / 2) = 4⁻¹ := by field_simp [Real.pi_ne_zero]; norm_num
    rw [hprod, show (4⁻¹ : ℝ) = ((2⁻¹ : ℝ) ^ (2 : ℝ)) by norm_num, ← Real.rpow_mul (by positivity)]
    norm_num
  have hpowz : (-z) ^ (((1 : ℂ) - 2) / 4) * (-z) ^ ((1 / 2 : ℂ) * -(1 / 2 : ℂ)) =
      ((-z) ^ (1 / 2 : ℂ))⁻¹ := by
    rw [← Complex.cpow_add _ _ hne, ← Complex.cpow_neg]
    congr 1; ring
  have hpowx : (‖x‖ : ℂ) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'), add_neg_cancel,
      Complex.cpow_zero]
  have hexp : Complex.exp (-((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))) =
      Complex.exp (-(-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) := by congr 1; ring
  have hrearr : ∀ a b c d e f g : ℂ,
      a * b * c * (d * (e * f) * g) = (a * d) * (b * e) * (c * f) * g :=
    fun _ _ _ _ _ _ _ ↦ by ring
  rw [hexp, mul_inv, hrearr, h2pi, hpowz, hpowx, mul_one]

/-- Order-one Bessel potential kernel in terms of `Complex.besselK` (`n : ℕ`, `z : ℂ`,
`x : EuclideanSpace ℝ (Fin n)`). -/
theorem besselPotentialKernel_one (n : ℕ) (z : ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    besselPotentialKernel n 1 z x =
      ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (-z) ^ (((n : ℂ) - 2) / 4) *
        (‖x‖ : ℂ) ^ ((2 - (n : ℂ)) / 2) *
        Complex.besselK (((n : ℝ) - 2) / 2) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) := by
  rw [besselPotentialKernel_def]
  simp only [sub_self, Complex.cpow_zero, mul_one, Complex.Gamma_one, inv_one]
  rw [show (n : ℂ) / 2 - 1 = (((n : ℝ) - 2) / 2 : ℝ) by push_cast; ring,
    macdonaldK_ofReal_left, show (1 : ℂ) - (n : ℂ) / 2 = (2 - (n : ℂ)) / 2 by ring]

private lemma integrable_exp_neg_mul_cosh_mul_cosh_univ (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) := by
  have hIoi := Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν hx
  have hIic :
      IntegrableOn (fun t : ℝ ↦ Real.exp (-x * Real.cosh t) * Real.cosh (ν * t)) (Iic 0) := by
    have hIci := hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
      (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def, Real.cosh_neg] using hIci
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma integrable_cexp_neg_mul_cosh_mul_cexp (ν : ℂ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    Integrable (fun t : ℝ ↦ Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.exp (ν * (t : ℂ))) := by
  refine ((integrable_exp_neg_mul_cosh_mul_cosh_univ ν.re hζ).const_mul 2).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp,
    show (-ζ * (Real.cosh t : ℂ)).re = -ζ.re * Real.cosh t by simp,
    show (ν * (t : ℂ)).re = ν.re * t by simp]
  have hexp : Real.exp (ν.re * t) ≤ 2 * Real.cosh (ν.re * t) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(ν.re * t))]
  calc Real.exp (-ζ.re * Real.cosh t) * Real.exp (ν.re * t)
      ≤ Real.exp (-ζ.re * Real.cosh t) * (2 * Real.cosh (ν.re * t)) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    _ = 2 * (Real.exp (-ζ.re * Real.cosh t) * Real.cosh (ν.re * t)) := by ring

private lemma integral_univ_cexp_neg_mul_cosh_mul_cexp (ν : ℂ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    ∫ t : ℝ, Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.exp (ν * (t : ℂ)) =
      2 * macdonaldK ν ζ := by
  have hf := integrable_cexp_neg_mul_cosh_mul_cexp ν hζ
  have hf_neg := integrable_cexp_neg_mul_cosh_mul_cexp (-ν) hζ
  have hneg :
      (∫ t : ℝ, Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.exp ((-ν) * (t : ℂ))) =
        ∫ t : ℝ, Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.exp (ν * (t : ℂ)) := by
    conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp [Real.cosh_neg]
  have hadd :
      (∫ t : ℝ, Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.exp (ν * (t : ℂ))) +
        (∫ t : ℝ, Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.exp ((-ν) * (t : ℂ))) =
      2 * ∫ t : ℝ, Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.cosh (ν * (t : ℂ)) := by
    rw [← integral_add hf hf_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Complex.cosh]; ring_nf
  have hc_int :
      Integrable
        (fun t : ℝ ↦ Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.cosh (ν * (t : ℂ))) := by
    have heq : (fun t : ℝ ↦ Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.cosh (ν * (t : ℂ))) =
        fun t : ℝ ↦ (Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.exp (ν * (t : ℂ)) +
          Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.exp ((-ν) * (t : ℂ))) / 2 := by
      ext t; rw [Complex.cosh]; ring_nf
    rw [heq]; exact (hf.add hf_neg).div_const 2
  have heven :
      (∫ t : ℝ, Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.cosh (ν * (t : ℂ))) =
        2 * macdonaldK ν ζ := by
    let g : ℝ → ℂ := fun t ↦ Complex.exp (-ζ * (Real.cosh t : ℂ)) * Complex.cosh (ν * (t : ℂ))
    have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hc_int
    have hIic : ∫ t in Iic (0 : ℝ), g t = ∫ t in Ioi (0 : ℝ), g (-t) := by
      simpa [g] using (integral_comp_neg_Ioi 0 g).symm
    have hge : ∫ t in Ioi (0 : ℝ), g (-t) = ∫ t in Ioi (0 : ℝ), g t :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [g]
    rw [compl_Ioi, hIic, hge] at hsplit
    rw [← hsplit, macdonaldK_def]; ring
  linear_combination (hadd - hneg + 2 * heven) / 2

private lemma integrableOn_exp_neg_div_sub_mul_rpow {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (μ : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-b / s - r * s) * s ^ μ) (Ioi 0) := by
  set L : ℝ := Real.sqrt (b / r)
  have hL : 0 < L := Real.sqrt_pos.mpr (div_pos hb hr)
  have himg : (fun t : ℝ ↦ L * Real.exp t) '' (univ : Set ℝ) = Ioi 0 := by
    ext s; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ mul_pos hL (Real.exp_pos t), fun hs ↦
      ⟨Real.log (s / L), by rw [Real.exp_log (div_pos hs hL)]; field_simp [hL.ne']⟩⟩
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ ((Real.hasDerivAt_exp t).const_mul L).hasDerivWithinAt)
    (fun t₁ t₂ _ _ ht ↦ Real.exp_injective (mul_left_cancel₀ hL.ne' ht))]
  have hζ : 0 < ((2 * Real.sqrt (b * r) : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]; positivity
  have hint := ((integrable_cexp_neg_mul_cosh_mul_cexp ((μ + 1 : ℝ) : ℂ) hζ).norm).const_mul
    (L ^ (μ + 1))
  refine (integrableOn_univ.mpr hint).congr_fun (fun t _ ↦ ?_) MeasurableSet.univ
  have hL2 : L ^ 2 = b / r := Real.sq_sqrt (div_pos hb hr).le
  have h1 : b / (L * Real.exp t) = Real.sqrt (b * r) * Real.exp (-t) := by
    have hsq : (b / L) ^ 2 = b * r := by rw [div_pow, hL2]; field_simp [hr.ne']
    rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, ← mul_assoc,
      (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr hsq.symm]
    ring
  have h2 : r * L = Real.sqrt (b * r) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, hL2]
    field_simp [hr.ne']
  have harg : -b / (L * Real.exp t) - r * (L * Real.exp t) =
      -2 * Real.sqrt (b * r) * Real.cosh t := by
    rw [neg_div, h1, ← mul_assoc, h2, Real.cosh_eq]; ring
  dsimp only
  rw [smul_eq_mul, abs_of_pos (mul_pos hL (Real.exp_pos t)), harg,
    Real.mul_rpow hL.le (Real.exp_pos t).le, ← Real.exp_mul, norm_mul, Complex.norm_exp,
    Complex.norm_exp]
  simp only [neg_mul, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  rw [Real.rpow_add hL, Real.rpow_one,
    show (μ + 1) * t = t + t * μ by ring, Real.exp_add]
  ring

private lemma integrableOn_cexp_neg_div_sub_mul_cpow {b : ℝ} (hb : 0 < b) {c : ℂ} (hc : 0 < c.re)
    (ν : ℂ) :
    IntegrableOn
      (fun s : ℝ ↦ Complex.exp (-(b : ℂ) / (s : ℂ) - c * (s : ℂ)) * (s : ℂ) ^ (ν - 1))
      (Ioi 0) := by
  have hcont : ContinuousOn
      (fun s : ℝ ↦ Complex.exp (-(b : ℂ) / (s : ℂ) - c * (s : ℂ)) * (s : ℂ) ^ (ν - 1)) (Ioi 0) :=
    fun s (hs : 0 < s) ↦
      ((Complex.continuous_exp.continuousAt.comp
        ((continuousAt_const.div Complex.continuous_ofReal.continuousAt
          (Complex.ofReal_ne_zero.mpr hs.ne')).sub
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))).mul
        (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
          (Complex.ofReal_mem_slitPlane.mpr hs))).continuousWithinAt
  refine (integrableOn_exp_neg_div_sub_mul_rpow hb hc (ν.re - 1)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hs]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  rw [show (-(b : ℂ) / (s : ℂ)).re = -b / s by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_re]]

/-- Mellin–Bessel heat integral representation for real `b > 0`, `0 < c.re`, and any `ν : ℂ`. -/
theorem integral_exp_neg_div_sub_mul_cpow {b : ℝ} (hb : 0 < b) {c : ℂ} (hc : 0 < c.re) (ν : ℂ) :
    ∫ s in Ioi (0 : ℝ), Complex.exp (-(b : ℂ) / (s : ℂ) - c * (s : ℂ)) * (s : ℂ) ^ (ν - 1) =
      2 * ((b : ℂ) / c) ^ (ν / 2) *
        macdonaldK ν (2 * (b : ℂ) ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ)) := by
  have hL_anal : AnalyticOnNhd ℂ
      (fun w ↦ ∫ s in Ioi (0 : ℝ),
        Complex.exp (-(b : ℂ) / (s : ℂ) - w * (s : ℂ)) * (s : ℂ) ^ (ν - 1))
      {w : ℂ | 0 < w.re} := by
    intro w₀ (hw₀ : 0 < w₀.re)
    have hr : 0 < w₀.re / 2 := half_pos hw₀
    let F : ℂ → ℝ → ℂ :=
      fun w s ↦ Complex.exp (-(b : ℂ) / (s : ℂ) - w * (s : ℂ)) * (s : ℂ) ^ (ν - 1)
    let F' : ℂ → ℝ → ℂ := fun w s ↦ -(s : ℂ) * F w s
    let bound : ℝ → ℝ := fun s ↦ Real.exp (-b / s - (w₀.re / 2) * s) * s ^ ν.re
    have hb_int : IntegrableOn bound (Ioi 0) := integrableOn_exp_neg_div_sub_mul_rpow hb hr ν.re
    have hcontF : ∀ u : ℂ, ContinuousOn (F u) (Ioi 0) := fun u s (hs : 0 < s) ↦
      ((Complex.continuous_exp.continuousAt.comp
        ((continuousAt_const.div Complex.continuous_ofReal.continuousAt
          (Complex.ofReal_ne_zero.mpr hs.ne')).sub
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))).mul
        (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
          (Complex.ofReal_mem_slitPlane.mpr hs))).continuousWithinAt
    have hd : ∀ w ∈ {u : ℂ | w₀.re / 2 < u.re},
        HasDerivAt (fun u ↦ ∫ s in Ioi (0 : ℝ), F u s) (∫ s in Ioi (0 : ℝ), F' w s) w :=
      fun w (hw : w₀.re / 2 < w.re) ↦ by
        have hw0 : 0 < w.re := lt_trans hr hw
        have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := volume.restrict (Ioi (0 : ℝ))) (s := {u : ℂ | w₀.re / 2 < u.re})
          (F := F) (F' := F') (bound := bound)
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw)
          (Eventually.of_forall fun u ↦ (hcontF u).aestronglyMeasurable measurableSet_Ioi)
          (integrableOn_cexp_neg_div_sub_mul_cpow hb hw0 ν)
          ((Complex.continuous_ofReal.continuousOn.neg.mul
            (hcontF w)).aestronglyMeasurable measurableSet_Ioi) ?_ hb_int ?_
        · exact hdom.2
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) u
            (hu : w₀.re / 2 < u.re)
          dsimp only [F', F, bound]
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, norm_mul,
            Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hs]
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          rw [show (-(b : ℂ) / (s : ℂ)).re = -b / s by
            rw [← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_re]]
          have hexp : Real.exp (-b / s - u.re * s) ≤ Real.exp (-b / s - (w₀.re / 2) * s) :=
            Real.exp_le_exp.mpr (by nlinarith)
          calc s * (Real.exp (-b / s - u.re * s) * s ^ (ν.re - 1))
              ≤ s * (Real.exp (-b / s - (w₀.re / 2) * s) * s ^ (ν.re - 1)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hexp (Real.rpow_pos_of_pos hs _).le) hs.le
            _ = Real.exp (-b / s - (w₀.re / 2) * s) * (s * s ^ (ν.re - 1)) := by ring
            _ = Real.exp (-b / s - (w₀.re / 2) * s) * s ^ ν.re := by
                rw [mul_comm s, ← Real.rpow_add_one hs.ne', sub_add_cancel]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _ u _
          have h1 : HasDerivAt (fun v : ℂ ↦ -(b : ℂ) / (s : ℂ) - v * (s : ℂ)) (-(s : ℂ)) u :=
            ((hasDerivAt_const u _).sub ((hasDerivAt_id u).mul_const _)).congr_deriv (by ring)
          exact ((h1.cexp).mul_const _).congr_deriv (by dsimp only [F', F]; ring)
    have hdiff : DifferentiableOn ℂ (fun u ↦ ∫ s in Ioi (0 : ℝ), F u s)
        {u : ℂ | w₀.re / 2 < u.re} :=
      fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt
    exact hdiff.analyticAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hw₀))
  have hR_anal : AnalyticOnNhd ℂ
      (fun w ↦ 2 * ((b : ℂ) / w) ^ (ν / 2) *
        macdonaldK ν (2 * (b : ℂ) ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ)))
      {w : ℂ | 0 < w.re} := by
    intro w hw
    have hw_slit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    have hbw_slit : (b : ℂ) / w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      exact div_pos (mul_pos hb hw) (Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero hw_slit))
    have hre1 : 0 < (w ^ (1 / 2 : ℂ)).re := by
      have harg : |w.arg * (1 / 2)| < Real.pi / 2 := by
        have h1 := (Complex.arg_mem_Ioc w).1
        have h2 := lt_of_le_of_ne (Complex.arg_mem_Ioc w).2 (Complex.slitPlane_arg_ne_pi hw_slit)
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.cpow_ofReal_re]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hw_slit)) _)
        (Real.cos_pos_of_mem_Ioo (abs_lt.mp harg))
    have hb_sqrt : (b : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt b : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hb.le, ← Real.sqrt_eq_rpow]
    have hre2 : 0 < (2 * (b : ℂ) ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ)).re := by
      rw [hb_sqrt, mul_assoc, show (2 : ℂ) * ((Real.sqrt b : ℂ) * w ^ (1 / 2 : ℂ)) =
        ((2 * Real.sqrt b : ℝ) : ℂ) * w ^ (1 / 2 : ℂ) by push_cast; ring]
      simpa using mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hb)) hre1
    have harg : AnalyticAt ℂ
        (fun u : ℂ ↦ 2 * (b : ℂ) ^ (1 / 2 : ℂ) * u ^ (1 / 2 : ℂ)) w :=
      analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hw_slit)
    have hK : AnalyticAt ℂ
        (fun u ↦ macdonaldK ν (2 * (b : ℂ) ^ (1 / 2 : ℂ) * u ^ (1 / 2 : ℂ))) w :=
      (analyticAt_macdonaldK_right ν hre2).comp
        (f := fun u : ℂ ↦ 2 * (b : ℂ) ^ (1 / 2 : ℂ) * u ^ (1 / 2 : ℂ)) harg
    have hpow : AnalyticAt ℂ (fun u ↦ ((b : ℂ) / u) ^ (ν / 2)) w :=
      ((analyticAt_const.div analyticAt_id (Complex.slitPlane_ne_zero hw_slit)).cpow
        analyticAt_const hbw_slit)
    exact (analyticAt_const.mul hpow).mul hK
  refine eqOn_rightHalfPlane_of_eqOn_pos hL_anal hR_anal (fun x hx ↦ ?_) hc
  set L : ℝ := Real.sqrt (b / x)
  have hL : 0 < L := Real.sqrt_pos.mpr (div_pos hb hx)
  have himg : (fun t : ℝ ↦ L * Real.exp t) '' (univ : Set ℝ) = Ioi 0 := by
    ext s; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ mul_pos hL (Real.exp_pos t), fun hs ↦
      ⟨Real.log (s / L), by rw [Real.exp_log (div_pos hs hL)]; field_simp [hL.ne']⟩⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ ((Real.hasDerivAt_exp t).const_mul L).hasDerivWithinAt)
    (fun t₁ t₂ _ _ ht ↦ Real.exp_injective (mul_left_cancel₀ hL.ne' ht)), setIntegral_univ]
  have hcongr :
      ∫ t : ℝ, |L * Real.exp t| •
          (Complex.exp (-(b : ℂ) / ((L * Real.exp t : ℝ) : ℂ) -
            (x : ℂ) * ((L * Real.exp t : ℝ) : ℂ)) * ((L * Real.exp t : ℝ) : ℂ) ^ (ν - 1)) =
        (L : ℂ) ^ ν * ∫ t : ℝ, Complex.exp (-((2 * Real.sqrt (b * x) : ℝ) : ℂ) *
            (Real.cosh t : ℂ)) * Complex.exp (ν * (t : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hL2 : L ^ 2 = b / x := Real.sq_sqrt (div_pos hb hx).le
    have h1 : b / (L * Real.exp t) = Real.sqrt (b * x) * Real.exp (-t) := by
      have hsq : (b / L) ^ 2 = b * x := by rw [div_pow, hL2]; field_simp [hx.ne']
      rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, ← mul_assoc,
        (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr hsq.symm]
      ring
    have h2 : x * L = Real.sqrt (b * x) := by
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, hL2]
      field_simp [hx.ne']
    have harg : -(b : ℂ) / ((L * Real.exp t : ℝ) : ℂ) - (x : ℂ) * ((L * Real.exp t : ℝ) : ℂ) =
        -((2 * Real.sqrt (b * x) : ℝ) : ℂ) * (Real.cosh t : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul]
      congr 1; rw [neg_div, h1, ← mul_assoc, h2, Real.cosh_eq]; ring
    have hpow : ((L * Real.exp t : ℝ) : ℂ) ^ (ν - 1) * ((L * Real.exp t : ℝ) : ℂ) =
        (L : ℂ) ^ ν * Complex.exp (ν * (t : ℂ)) := by
      have hpos : 0 < L * Real.exp t := mul_pos hL (Real.exp_pos t)
      have hc1 : ((L * Real.exp t : ℝ) : ℂ) ^ (ν - 1) * ((L * Real.exp t : ℝ) : ℂ) =
          ((L * Real.exp t : ℝ) : ℂ) ^ ν := by
        conv_rhs => rw [show ν = (ν - 1) + 1 by ring,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne'), Complex.cpow_one]
      have hexp_pow : ((Real.exp t : ℝ) : ℂ) ^ ν = Complex.exp (ν * (t : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
          ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm]
      rw [hc1, Complex.ofReal_mul, mul_cpow_ofReal_pos (Complex.ofReal_ne_zero.mpr hL.ne')
        (Real.exp_pos t), hexp_pow]
    dsimp only
    rw [Complex.real_smul, abs_of_pos (mul_pos hL (Real.exp_pos t)), harg]
    calc ((L * Real.exp t : ℝ) : ℂ) *
          (Complex.exp (-((2 * Real.sqrt (b * x) : ℝ) : ℂ) * (Real.cosh t : ℂ)) *
            ((L * Real.exp t : ℝ) : ℂ) ^ (ν - 1))
        = Complex.exp (-((2 * Real.sqrt (b * x) : ℝ) : ℂ) * (Real.cosh t : ℂ)) *
            (((L * Real.exp t : ℝ) : ℂ) ^ (ν - 1) * ((L * Real.exp t : ℝ) : ℂ)) := by ring
      _ = (L : ℂ) ^ ν *
            (Complex.exp (-((2 * Real.sqrt (b * x) : ℝ) : ℂ) * (Real.cosh t : ℂ)) *
              Complex.exp (ν * (t : ℂ))) := by rw [hpow]; ring
  have hζ : 0 < ((2 * Real.sqrt (b * x) : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]; positivity
  rw [show (∫ t : ℝ, |L * Real.exp t| •
        (Complex.exp (-(b : ℂ) / ((L * Real.exp t : ℝ) : ℂ) -
          (x : ℂ) * ((L * Real.exp t : ℝ) : ℂ)) * ((L * Real.exp t : ℝ) : ℂ) ^ (ν - 1))) =
      (L : ℂ) ^ ν * ∫ t : ℝ, Complex.exp (-((2 * Real.sqrt (b * x) : ℝ) : ℂ) *
          (Real.cosh t : ℂ)) * Complex.exp (ν * (t : ℂ)) from hcongr,
    integral_univ_cexp_neg_mul_cosh_mul_cexp ν hζ]
  have hLpow : (L : ℂ) ^ ν = ((b : ℂ) / (x : ℂ)) ^ (ν / 2) := by
    have hL_eq : (L : ℂ) = ((b : ℂ) / (x : ℂ)) ^ (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_div, ← Complex.ofReal_cpow (div_pos hb hx).le, ← Real.sqrt_eq_rpow]
    rw [hL_eq, cpow_half_cpow
      (by rw [← Complex.ofReal_div]; exact Complex.ofReal_mem_slitPlane.mpr (div_pos hb hx))]
    congr 1; ring
  have hsqrt : (2 * Real.sqrt (b * x) : ℝ) =
      2 * (b : ℂ) ^ (1 / 2 : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hb.le, ← Complex.ofReal_cpow hx.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hb.le]
    push_cast; ring
  rw [hLpow, hsqrt]; ring

private lemma div_cpow_of_pos {b : ℝ} (hb : 0 < b) {w : ℂ} (hw : 0 < w.re) (s : ℂ) :
    ((b : ℂ) / w) ^ s = (b : ℂ) ^ s * w ^ (-s) := by
  have hbw : (b : ℂ) / w ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') (fun h0 ↦ by simp [h0] at hw)
  have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hlog : Complex.log ((b : ℂ) / w) = Complex.log (b : ℂ) - Complex.log w := by
    rw [div_eq_mul_inv, Complex.log_mul (Complex.ofReal_ne_zero.mpr hb.ne') (inv_ne_zero hw0),
      Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hslit)]
    · ring
    · have h1 := (Complex.arg_mem_Ioc w).1
      have h2 := lt_of_le_of_ne (Complex.arg_mem_Ioc w).2 (Complex.slitPlane_arg_ne_pi hslit)
      rw [Complex.arg_ofReal_of_nonneg hb.le, zero_add,
        Complex.arg_inv, ite_eq_right (Complex.slitPlane_arg_ne_pi hslit)]
      exact ⟨by linarith, by linarith⟩
  rw [Complex.cpow_def_of_ne_zero hbw,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
    Complex.cpow_def_of_ne_zero hw0, hlog, sub_mul, Complex.exp_sub, div_eq_mul_inv,
    ← Complex.exp_neg, ← mul_neg]

/-- **Bochner subordination / heat-kernel representation**:
for `z.re < 0` and `x ≠ 0` (holding for all `α : ℂ` thanks to the Gaussian cutoff at `s = 0`),
`g_{α,n}^∨(z; x) = Γ(α)⁻¹ ∫_0^∞ s^(α - 1) e^(z s) W(x, s) ds`. -/
theorem besselPotentialKernel_eq_integral_heatKernel {n : ℕ} (α : ℂ) {z : ℂ}
    (hz : z.re < 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    besselPotentialKernel n α z x =
      (Complex.Gamma α)⁻¹ * ∫ s in Ioi (0 : ℝ),
        (s : ℂ) ^ (α - 1) * Complex.exp (z * (s : ℂ)) * (TauCeti.heatKernel s x : ℂ) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : 0 < ‖x‖ ^ 2 / 4 := by positivity
  have hc : 0 < (-z).re := by simpa using hz
  have hpi4 : 0 < 4 * Real.pi := by positivity
  have hint_eq :
      (∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (α - 1) * Complex.exp (z * (s : ℂ)) *
          (TauCeti.heatKernel s x : ℂ)) =
        ((4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) *
          ∫ s in Ioi (0 : ℝ),
            Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (s : ℂ) - (-z) * (s : ℂ)) *
              (s : ℂ) ^ ((α - (n : ℂ) / 2) - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      show 4 * Real.pi * s = (4 * Real.pi) * s by ring,
      Real.mul_rpow hpi4.le hs.le, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]
    have hspow : ((s ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (s : ℂ) ^ (α - 1) =
        (s : ℂ) ^ ((α - (n : ℂ) / 2) - 1) := by
      rw [Complex.ofReal_cpow hs.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
      congr 1; push_cast; ring
    have hexp : Complex.exp (z * (s : ℂ)) * Complex.exp ((-‖x‖ ^ 2 / (4 * s) : ℝ) : ℂ) =
        Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (s : ℂ) - (-z) * (s : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hs.ne']; ring
    calc (s : ℂ) ^ (α - 1) * Complex.exp (z * (s : ℂ)) *
          ((((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ((s ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp ((-‖x‖ ^ 2 / (4 * s) : ℝ) : ℂ))
        = (((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (z * (s : ℂ)) * Complex.exp ((-‖x‖ ^ 2 / (4 * s) : ℝ) : ℂ) *
              (((s ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (s : ℂ) ^ (α - 1))) := by ring
      _ = (((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (-((‖x‖ ^ 2 / 4 : ℝ) : ℂ) / (s : ℂ) - (-z) * (s : ℂ)) *
              (s : ℂ) ^ ((α - (n : ℂ) / 2) - 1)) := by rw [hexp, hspow]
  rw [hint_eq, integral_exp_neg_div_sub_mul_cpow hb hc (α - (n : ℂ) / 2),
    div_cpow_of_pos hb hc, besselPotentialKernel_def]
  have hK : macdonaldK (α - (n : ℂ) / 2)
      (2 * ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (-z) ^ (1 / 2 : ℂ)) =
      macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) := by
    have hsqrt : ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((‖x‖ / 2 : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hb.le, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq hx0.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [hsqrt, show α - (n : ℂ) / 2 = -((n : ℂ) / 2 - α) by ring, macdonaldK_neg_left]
    congr 1; push_cast; ring
  have h24 : (((4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * 2 *
      ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ ((α - (n : ℂ) / 2) / 2) =
      ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (2 : ℂ) ^ (1 - α) *
        (‖x‖ : ℂ) ^ (α - (n : ℂ) / 2) := by
    have h4pi : (((4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (2 : ℂ) ^ (-(n : ℂ) / 2) := by
      rw [show (4 * Real.pi : ℝ) = (2 * Real.pi) * 2 by ring,
        Real.mul_rpow (by positivity) zero_le_two, Complex.ofReal_mul,
        Complex.ofReal_cpow zero_le_two]
      congr 1; push_cast; rfl
    have hbx : ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ ((α - (n : ℂ) / 2) / 2) =
        (‖x‖ : ℂ) ^ (α - (n : ℂ) / 2) * (2 : ℂ) ^ ((n : ℂ) / 2 - α) := by
      have hhalf_pos : 0 < ‖x‖ / 2 := by positivity
      have hhalf_ne : ((‖x‖ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhalf_pos.ne'
      rw [show ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) = ((‖x‖ / 2 : ℝ) : ℂ) * ((‖x‖ / 2 : ℝ) : ℂ) by
          push_cast; ring,
        mul_cpow_ofReal_pos hhalf_ne hhalf_pos, ← Complex.cpow_add _ _ hhalf_ne,
        show (α - (n : ℂ) / 2) / 2 + (α - (n : ℂ) / 2) / 2 = α - (n : ℂ) / 2 by ring,
        show ((‖x‖ / 2 : ℝ) : ℂ) = (‖x‖ : ℂ) * ((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
        mul_cpow_ofReal_pos (Complex.ofReal_ne_zero.mpr hx0.ne') (by positivity : (0 : ℝ) < 2⁻¹)]
      have h2inv : (((2⁻¹ : ℝ) : ℂ) ^ (α - (n : ℂ) / 2)) = (2 : ℂ) ^ ((n : ℂ) / 2 - α) := by
        rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
          ite_eq_right (Complex.slitPlane_arg_ne_pi (Complex.ofReal_mem_slitPlane.mpr zero_lt_two)),
          ← Complex.cpow_neg]
        congr 1; ring
      rw [h2inv]
    have h2pow : (2 : ℂ) ^ (-(n : ℂ) / 2) * 2 * (2 : ℂ) ^ ((n : ℂ) / 2 - α) =
        (2 : ℂ) ^ (1 - α) := by
      have h21 : (2 : ℂ) = (2 : ℂ) ^ (1 : ℂ) := (Complex.cpow_one 2).symm
      calc (2 : ℂ) ^ (-(n : ℂ) / 2) * 2 * (2 : ℂ) ^ ((n : ℂ) / 2 - α)
          = (2 : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ ((n : ℂ) / 2 - α) := by
              rw [← h21]
        _ = (2 : ℂ) ^ (-(n : ℂ) / 2 + 1 + ((n : ℂ) / 2 - α)) := by
              rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero]
        _ = (2 : ℂ) ^ (1 - α) := by congr 1; ring
    rw [h4pi, hbx]
    linear_combination
      ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (‖x‖ : ℂ) ^ (α - (n : ℂ) / 2) * h2pow
  have hzp : (-z) ^ (-((α - (n : ℂ) / 2) / 2)) = (-z) ^ (((n : ℂ) - 2 * α) / 4) := by
    congr 1; ring
  rw [hK, hzp]
  linear_combination -(Complex.Gamma α)⁻¹ *
    macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) *
    (-z) ^ (((n : ℂ) - 2 * α) / 4) * h24

/-- Exponential-Laplace integral representation of the Bessel potential kernel for `z.re < 0`
and `x ≠ 0` (holding for all `α : ℂ` thanks to the Gaussian cutoff at `s = 0`). -/
theorem besselPotentialKernel_eq_integral_div {n : ℕ} (α : ℂ) {z : ℂ}
    (hz : z.re < 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    besselPotentialKernel n α z x =
      ((4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (Complex.Gamma α)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (z / (t : ℂ)) * (Real.exp (-‖x‖ ^ 2 * t / 4) : ℂ) *
            (t : ℂ) ^ ((n : ℂ) / 2 - α - 1) := by
  rw [besselPotentialKernel_eq_integral_heatKernel α hz hx]
  have himg : (fun t : ℝ ↦ t⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨t, ht, hts⟩ ↦ hts ▸ inv_pos.mpr ht, fun hs ↦ ⟨s⁻¹, inv_pos.mpr hs, inv_inv s⟩⟩
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ u⁻¹) (-(t ^ 2)⁻¹) (Ioi 0) t :=
    fun t (ht : 0 < t) ↦ (hasDerivAt_inv ht.ne').hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ t⁻¹) (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ inv_injective h
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun s : ℝ ↦ (s : ℂ) ^ (α - 1) * Complex.exp (z * (s : ℂ)) * (TauCeti.heatKernel s x : ℂ))
  rw [himg] at hsub
  rw [hsub]
  have hcongr :
      ∫ t in Ioi (0 : ℝ), |-(t ^ 2)⁻¹| •
          (((t⁻¹ : ℝ) : ℂ) ^ (α - 1) * Complex.exp (z * ((t⁻¹ : ℝ) : ℂ)) *
            (TauCeti.heatKernel t⁻¹ x : ℂ)) =
        ((4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) *
          ∫ t in Ioi (0 : ℝ),
            Complex.exp (z / (t : ℂ)) * (Real.exp (-‖x‖ ^ 2 * t / 4) : ℂ) *
              (t : ℂ) ^ ((n : ℂ) / 2 - α - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      show 4 * Real.pi * t⁻¹ = (4 * Real.pi) * t⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_pos.mpr ht).le,
      Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_div, neg_neg, ← neg_div,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.real_smul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht))]
    have htinv : ((t⁻¹ : ℝ) : ℂ) ^ (α - 1) = (t : ℂ) ^ (1 - α) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
        ite_eq_right (Complex.slitPlane_arg_ne_pi (Complex.ofReal_mem_slitPlane.mpr ht)),
        ← Complex.cpow_neg]
      congr 1; ring
    have ht2 : (((t ^ 2)⁻¹ : ℝ) : ℂ) = (t : ℂ) ^ (-2 : ℂ) := by
      rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg,
        zpow_two, Complex.ofReal_inv, Complex.ofReal_pow, sq]
    have hpow : (t : ℂ) ^ (-2 : ℂ) * (t : ℂ) ^ (1 - α) * ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) =
        (t : ℂ) ^ ((n : ℂ) / 2 - α - 1) := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      rw [Complex.ofReal_cpow ht.le, ← Complex.cpow_add _ _ htC, ← Complex.cpow_add _ _ htC]
      congr 1; push_cast; ring
    have hexp1 : Complex.exp (z * ((t⁻¹ : ℝ) : ℂ)) = Complex.exp (z / (t : ℂ)) := by
      congr 1; rw [Complex.ofReal_inv, div_eq_mul_inv]
    have hexp2 : Complex.exp ((-‖x‖ ^ 2 / (4 * t⁻¹) : ℝ) : ℂ) =
        (Real.exp (-‖x‖ ^ 2 * t / 4) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; field_simp [ht.ne']
    rw [htinv, ht2, hexp1, hexp2]
    calc (t : ℂ) ^ (-2 : ℂ) * ((t : ℂ) ^ (1 - α) * Complex.exp (z / (t : ℂ)) *
          ((((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            (Real.exp (-‖x‖ ^ 2 * t / 4) : ℂ)))
        = (((4 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            (Complex.exp (z / (t : ℂ)) * (Real.exp (-‖x‖ ^ 2 * t / 4) : ℂ) *
              ((t : ℂ) ^ (-2 : ℂ) * (t : ℂ) ^ (1 - α) *
                ((t ^ ((n : ℝ) / 2) : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hpow]
  rw [hcongr]
  ring

/-- Counterexample showing that `besselPotentialKernel 1 1 (-1) x` differs from the
exponential-Laplace integral with prefactor `2^(-1/2)` (omitting the `(2π)^(-1/2)` factor
relative to `besselPotentialKernel_eq_integral_div`). -/
theorem besselPotentialKernel_ne_printed_heatKernel_236 :
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    besselPotentialKernel 1 1 (-1 : ℂ) x ≠
      ((2 : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) * (Complex.Gamma (1 : ℂ))⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          Complex.exp ((-1 : ℂ) / (t : ℂ)) * (Real.exp (-‖x‖ ^ 2 * t / 4) : ℂ) *
            (t : ℂ) ^ ((1 : ℂ) / 2 - 1 - 1) := by
  dsimp only
  set x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hx : x ≠ 0 := by
    intro hx0
    have h0 : x 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (fun v ↦ v 0) hx0
    simp [x] at h0
  have hz : (-1 : ℂ).re < 0 := by norm_num
  have heq := besselPotentialKernel_eq_integral_div (1 : ℂ) hz hx
  simp only [Nat.cast_one] at heq
  have hfactor : (((2 : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        (((4 * Real.pi : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [show (4 * Real.pi : ℝ) = (2 * Real.pi) * 2 by ring,
      Real.mul_rpow (by positivity) zero_le_two, ← mul_assoc,
      ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]
    norm_num
  have hne : besselPotentialKernel 1 1 (-1 : ℂ) x ≠ 0 := by
    rw [besselPotentialKernel_one_dim_one (by simpa using neg_ofReal_notMem_Ici one_pos) hx,
      neg_neg, Complex.one_cpow, mul_one]
    exact mul_ne_zero (inv_ne_zero two_ne_zero) (Complex.exp_ne_zero _)
  intro h
  rw [hfactor, mul_assoc, mul_assoc, ← mul_assoc _ (Complex.Gamma 1)⁻¹, ← heq] at h
  have h1 : (((2 * Real.pi : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    apply mul_right_cancel₀ hne
    simpa [one_mul] using h.symm
  have h1R : (2 * Real.pi : ℝ) ^ ((1 : ℝ) / 2) = 1 := Complex.ofReal_injective h1
  have hgt : (1 : ℝ) < (2 * Real.pi) ^ ((1 : ℝ) / 2) :=
    Real.one_lt_rpow (by linarith [Real.two_le_pi]) (by norm_num)
  linarith

end Papers.arxiv_2311_05095
end
