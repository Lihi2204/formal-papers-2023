/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.PeriodicAndSolitary
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# 2-Periodic Solutions of the Benjamin–Ono Equation

This module formalizes the 2-periodic Hirota solutions (Eqs. (12)–(13)) of the Benjamin–Ono
equation (Eq. (1)) from Jinbing Chen and Dmitry E. Pelinovsky, *Bright and dark breathers of the
Benjamin–Ono equation on the traveling periodic background* (`arXiv:2312.10268v1`), in full
sign generality ($k\phi > 0$, $\kappa\psi > 0$, $(c - c_0)^2 > (|k| + |\kappa|)^2$), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_10268.twoPeriodicAlpha`: 2-periodic coupling coefficient
  $\alpha = \sqrt{\frac{(c - c_0)^2 - (\kappa + k)^2}{(c - c_0)^2 - (\kappa - k)^2}}$
  (lines 267–269).
- `Papers.arxiv_2312_10268.twoPeriodicFC`, `Papers.arxiv_2312_10268.twoPeriodicF'C`,
  `Papers.arxiv_2312_10268.twoPeriodicF`, `Papers.arxiv_2312_10268.twoPeriodicF'`,
  `Papers.arxiv_2312_10268.twoPeriodicWave`: complexified and real-axis 2-periodic Hirota
  functions (Eqs. (12a)–(12b)) and wave profile $u = i\partial_x \log(f'/f)$.
- `Papers.arxiv_2312_10268.twoPeriodicF'C_ne_zero_of_im_ge` and
  `Papers.arxiv_2312_10268.twoPeriodicFC_ne_zero_of_im_le`: half-plane zero-freeness under the
  parameter constraint $(c - c_0)^2 > (|k| + |\kappa|)^2$ (Eq. (13)) across all four sign cases.
- `Papers.arxiv_2312_10268.twoPeriodicF'_eq_conj`,
  `Papers.arxiv_2312_10268.twoPeriodic_hirotaWaveC_eq_real`,
  `Papers.arxiv_2312_10268.twoPeriodicWave_bounded`,
  `Papers.arxiv_2312_10268.twoPeriodicF_isHirotaBilinear`,
  `Papers.arxiv_2312_10268.twoPeriodicWave_isBOSolution`: conjugation symmetry, reality,
  global boundedness, exact Hirota bilinear identity, and classical Benjamin–Ono solution proof.

## Source correspondence

- `BObreathersRev.tex`, lines 260–280 (Section 2, Eqs. (12)–(13)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real
open scoped ComplexConjugate

/-! ### 1. Coupling Coefficient `α` and 2-Periodic Hirota Functions -/

/-- Coupling coefficient for the 2-periodic Hirota solution:
`twoPeriodicAlpha c₀ c k κ = √(((c - c₀)^2 - (κ + k)^2) / ((c - c₀)^2 - (κ - k)^2))`. -/
@[expose] noncomputable def twoPeriodicAlpha (c₀ c k κ : ℝ) : ℝ :=
  Real.sqrt (((c - c₀) ^ 2 - (κ + k) ^ 2) / ((c - c₀) ^ 2 - (κ - k) ^ 2))

theorem twoPeriodicAlpha_def (c₀ c k κ : ℝ) :
    twoPeriodicAlpha c₀ c k κ =
      Real.sqrt (((c - c₀) ^ 2 - (κ + k) ^ 2) / ((c - c₀) ^ 2 - (κ - k) ^ 2)) :=
  rfl

private lemma sq_sum_le_sq_abs_add {k κ : ℝ} : (κ + k) ^ 2 ≤ (|k| + |κ|) ^ 2 := by
  have h : |κ + k| ≤ |k| + |κ| := by rw [add_comm]; exact abs_add_le k κ
  have hsq : |κ + k| ^ 2 ≤ (|k| + |κ|) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (κ + k)]) h
  rwa [sq_abs] at hsq

private lemma sq_sub_le_sq_abs_add {k κ : ℝ} : (κ - k) ^ 2 ≤ (|k| + |κ|) ^ 2 := by
  have h : |κ - k| ≤ |k| + |κ| := (abs_sub κ k).trans_eq (add_comm _ _)
  have hsq : |κ - k| ^ 2 ≤ (|k| + |κ|) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (κ - k)]) h
  rwa [sq_abs] at hsq

theorem twoPeriodicAlpha_eq_div_sqrt {c₀ c k κ : ℝ} (h : (|k| + |κ|) ^ 2 < (c - c₀) ^ 2) :
    twoPeriodicAlpha c₀ c k κ =
      Real.sqrt ((c - c₀) ^ 2 - (κ + k) ^ 2) / Real.sqrt ((c - c₀) ^ 2 - (κ - k) ^ 2) := by
  have hnum : 0 ≤ (c - c₀) ^ 2 - (κ + k) ^ 2 := by linarith [@sq_sum_le_sq_abs_add k κ]
  rw [twoPeriodicAlpha_def, Real.sqrt_div hnum]

theorem twoPeriodicAlpha_pos {c₀ c k κ : ℝ} (h : (|k| + |κ|) ^ 2 < (c - c₀) ^ 2) :
    0 < twoPeriodicAlpha c₀ c k κ := by
  rw [twoPeriodicAlpha_def]
  have hnum : 0 < (c - c₀) ^ 2 - (κ + k) ^ 2 := by linarith [@sq_sum_le_sq_abs_add k κ]
  have hden : 0 < (c - c₀) ^ 2 - (κ - k) ^ 2 := by linarith [@sq_sub_le_sq_abs_add k κ]
  exact Real.sqrt_pos_of_pos (div_pos hnum hden)

theorem twoPeriodicAlpha_lt_one {c₀ c k κ : ℝ} (hkκ : 0 < k * κ)
    (h : (|k| + |κ|) ^ 2 < (c - c₀) ^ 2) :
    twoPeriodicAlpha c₀ c k κ < 1 := by
  rw [twoPeriodicAlpha_def]
  have hden : 0 < (c - c₀) ^ 2 - (κ - k) ^ 2 := by linarith [@sq_sub_le_sq_abs_add k κ]
  rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hden]
  nlinarith

theorem twoPeriodicAlpha_gt_one {c₀ c k κ : ℝ} (hkκ : k * κ < 0)
    (h : (|k| + |κ|) ^ 2 < (c - c₀) ^ 2) :
    1 < twoPeriodicAlpha c₀ c k κ := by
  rw [twoPeriodicAlpha_def]
  have hden : 0 < (c - c₀) ^ 2 - (κ - k) ^ 2 := by linarith [@sq_sub_le_sq_abs_add k κ]
  rw [Real.lt_sqrt (by norm_num), one_pow, one_lt_div hden]
  nlinarith

theorem twoPeriodicAlpha_sq_mul {c₀ c k κ : ℝ} (h : (|k| + |κ|) ^ 2 < (c - c₀) ^ 2) :
    twoPeriodicAlpha c₀ c k κ ^ 2 * ((c - c₀) ^ 2 - (κ - k) ^ 2) =
      (c - c₀) ^ 2 - (κ + k) ^ 2 := by
  have hnum : 0 < (c - c₀) ^ 2 - (κ + k) ^ 2 := by linarith [@sq_sum_le_sq_abs_add k κ]
  have hden : 0 < (c - c₀) ^ 2 - (κ - k) ^ 2 := by linarith [@sq_sub_le_sq_abs_add k κ]
  rw [twoPeriodicAlpha_def, Real.sq_sqrt (div_pos hnum hden).le]
  field_simp [hden.ne']

/-- Complexified Hirota `f(z, t)` for the 2-periodic Benjamin–Ono wave. -/
@[expose] noncomputable def twoPeriodicFC (k φ ξ₀ κ ψ η₀ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  let α : ℂ := (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)
  let ξ : ℂ := twCoordC (c0 k φ) ξ₀ z t
  let η : ℂ := twCoordC (c0 κ ψ) η₀ z t
  1 + α * Complex.exp (I * (k : ℂ) * ξ + (φ : ℂ)) +
    α * Complex.exp (I * (κ : ℂ) * η + (ψ : ℂ)) +
    Complex.exp (I * (k : ℂ) * ξ + I * (κ : ℂ) * η + (φ : ℂ) + (ψ : ℂ))

theorem twoPeriodicFC_def (k φ ξ₀ κ ψ η₀ : ℝ) (z : ℂ) (t : ℝ) :
    twoPeriodicFC k φ ξ₀ κ ψ η₀ z t =
      1 + (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
            Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)) +
        (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
            Complex.exp (I * (κ : ℂ) * twCoordC (c0 κ ψ) η₀ z t + (ψ : ℂ)) +
        Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t +
          I * (κ : ℂ) * twCoordC (c0 κ ψ) η₀ z t + (φ : ℂ) + (ψ : ℂ)) :=
  rfl

/-- Real-axis Hirota `f(x, t)` for the 2-periodic Benjamin–Ono wave. -/
@[expose] noncomputable def twoPeriodicF (k φ ξ₀ κ ψ η₀ x t : ℝ) : ℂ :=
  twoPeriodicFC k φ ξ₀ κ ψ η₀ (x : ℂ) t

theorem twoPeriodicF_def (k φ ξ₀ κ ψ η₀ x t : ℝ) :
    twoPeriodicF k φ ξ₀ κ ψ η₀ x t =
      1 + (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
            Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) +
        (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
            Complex.exp (I * (κ : ℂ) * (twCoord (c0 κ ψ) η₀ x t : ℂ) + (ψ : ℂ)) +
        Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) +
          I * (κ : ℂ) * (twCoord (c0 κ ψ) η₀ x t : ℂ) + (φ : ℂ) + (ψ : ℂ)) := by
  rw [twoPeriodicF, twoPeriodicFC_def, twCoordC_ofReal, twCoordC_ofReal]

/-- Complexified Hirota `f'(z, t)` for the 2-periodic Benjamin–Ono wave. -/
@[expose] noncomputable def twoPeriodicF'C (k φ ξ₀ κ ψ η₀ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  let α : ℂ := (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)
  let ξ : ℂ := twCoordC (c0 k φ) ξ₀ z t
  let η : ℂ := twCoordC (c0 κ ψ) η₀ z t
  1 + α * Complex.exp (I * (k : ℂ) * ξ - (φ : ℂ)) +
    α * Complex.exp (I * (κ : ℂ) * η - (ψ : ℂ)) +
    Complex.exp (I * (k : ℂ) * ξ + I * (κ : ℂ) * η - (φ : ℂ) - (ψ : ℂ))

theorem twoPeriodicF'C_def (k φ ξ₀ κ ψ η₀ : ℝ) (z : ℂ) (t : ℝ) :
    twoPeriodicF'C k φ ξ₀ κ ψ η₀ z t =
      1 + (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
            Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) +
        (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
            Complex.exp (I * (κ : ℂ) * twCoordC (c0 κ ψ) η₀ z t - (ψ : ℂ)) +
        Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t +
          I * (κ : ℂ) * twCoordC (c0 κ ψ) η₀ z t - (φ : ℂ) - (ψ : ℂ)) :=
  rfl

/-- Real-axis Hirota `f'(x, t)` for the 2-periodic Benjamin–Ono wave. -/
@[expose] noncomputable def twoPeriodicF' (k φ ξ₀ κ ψ η₀ x t : ℝ) : ℂ :=
  twoPeriodicF'C k φ ξ₀ κ ψ η₀ (x : ℂ) t

theorem twoPeriodicF'_def (k φ ξ₀ κ ψ η₀ x t : ℝ) :
    twoPeriodicF' k φ ξ₀ κ ψ η₀ x t =
      1 + (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
            Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ)) +
        (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
            Complex.exp (I * (κ : ℂ) * (twCoord (c0 κ ψ) η₀ x t : ℂ) - (ψ : ℂ)) +
        Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) +
          I * (κ : ℂ) * (twCoord (c0 κ ψ) η₀ x t : ℂ) - (φ : ℂ) - (ψ : ℂ)) := by
  rw [twoPeriodicF', twoPeriodicF'C_def, twCoordC_ofReal, twCoordC_ofReal]

/-- The 2-periodic Benjamin–Ono wave `u(x, t) = Re(i ∂_x log(f'(x, t) / f(x, t)))`. -/
@[expose] noncomputable def twoPeriodicWave (k φ ξ₀ κ ψ η₀ x t : ℝ) : ℝ :=
  hirotaWave (twoPeriodicF k φ ξ₀ κ ψ η₀) (twoPeriodicF' k φ ξ₀ κ ψ η₀) x t

theorem twoPeriodicWave_def (k φ ξ₀ κ ψ η₀ x t : ℝ) :
    twoPeriodicWave k φ ξ₀ κ ψ η₀ x t =
      hirotaWave (twoPeriodicF k φ ξ₀ κ ψ η₀) (twoPeriodicF' k φ ξ₀ κ ψ η₀) x t :=
  rfl

/-! ### 2. Conjugation Symmetry, Derivatives, and Reality -/

private noncomputable def twoPerGen (k φ ξ₀ κ ψ η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  let α : ℂ := (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)
  let ξ : ℂ := twCoordC (c0 k φ) ξ₀ z t
  let η : ℂ := twCoordC (c0 κ ψ) η₀ z t
  1 + α * Complex.exp (I * (k : ℂ) * ξ + (σ : ℂ) * (φ : ℂ)) +
    α * Complex.exp (I * (κ : ℂ) * η + (σ : ℂ) * (ψ : ℂ)) +
    Complex.exp (I * (k : ℂ) * ξ + I * (κ : ℂ) * η + (σ : ℂ) * (φ : ℂ) + (σ : ℂ) * (ψ : ℂ))

private lemma twoPerGen_one (k φ ξ₀ κ ψ η₀ : ℝ) (z : ℂ) (t : ℝ) :
    twoPerGen k φ ξ₀ κ ψ η₀ 1 z t = twoPeriodicFC k φ ξ₀ κ ψ η₀ z t := by
  simp only [twoPerGen, twoPeriodicFC_def, Complex.ofReal_one, one_mul]

private lemma twoPerGen_neg_one (k φ ξ₀ κ ψ η₀ : ℝ) (z : ℂ) (t : ℝ) :
    twoPerGen k φ ξ₀ κ ψ η₀ (-1) z t = twoPeriodicF'C k φ ξ₀ κ ψ η₀ z t := by
  simp only [twoPerGen, twoPeriodicF'C_def, Complex.ofReal_neg, Complex.ofReal_one]
  ring_nf

private noncomputable def twoPerGenDx (k φ ξ₀ κ ψ η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  let α : ℂ := (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)
  let ξ : ℂ := twCoordC (c0 k φ) ξ₀ z t
  let η : ℂ := twCoordC (c0 κ ψ) η₀ z t
  I * (k : ℂ) * α * Complex.exp (I * (k : ℂ) * ξ + (σ : ℂ) * (φ : ℂ)) +
    I * (κ : ℂ) * α * Complex.exp (I * (κ : ℂ) * η + (σ : ℂ) * (ψ : ℂ)) +
    I * ((k + κ : ℝ) : ℂ) * Complex.exp (I * (k : ℂ) * ξ + I * (κ : ℂ) * η +
      (σ : ℂ) * (φ : ℂ) + (σ : ℂ) * (ψ : ℂ))

private noncomputable def twoPerGenDt (k φ ξ₀ κ ψ η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  let α : ℂ := (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)
  let ξ : ℂ := twCoordC (c0 k φ) ξ₀ z t
  let η : ℂ := twCoordC (c0 κ ψ) η₀ z t
  (-I) * (k : ℂ) * (c0 k φ : ℂ) * α * Complex.exp (I * (k : ℂ) * ξ + (σ : ℂ) * (φ : ℂ)) -
    I * (κ : ℂ) * (c0 κ ψ : ℂ) * α * Complex.exp (I * (κ : ℂ) * η + (σ : ℂ) * (ψ : ℂ)) -
    I * ((k * c0 k φ + κ * c0 κ ψ : ℝ) : ℂ) * Complex.exp (I * (k : ℂ) * ξ + I * (κ : ℂ) * η +
      (σ : ℂ) * (φ : ℂ) + (σ : ℂ) * (ψ : ℂ))

private noncomputable def twoPerGenDxx (k φ ξ₀ κ ψ η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  let α : ℂ := (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)
  let ξ : ℂ := twCoordC (c0 k φ) ξ₀ z t
  let η : ℂ := twCoordC (c0 κ ψ) η₀ z t
  (-((k : ℂ) ^ 2)) * α * Complex.exp (I * (k : ℂ) * ξ + (σ : ℂ) * (φ : ℂ)) -
    ((κ : ℂ) ^ 2) * α * Complex.exp (I * (κ : ℂ) * η + (σ : ℂ) * (ψ : ℂ)) -
    (((k + κ : ℝ) : ℂ) ^ 2) * Complex.exp (I * (k : ℂ) * ξ + I * (κ : ℂ) * η +
      (σ : ℂ) * (φ : ℂ) + (σ : ℂ) * (ψ : ℂ))

private noncomputable def twoPerGenDxt (k φ ξ₀ κ ψ η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  let α : ℂ := (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)
  let ξ : ℂ := twCoordC (c0 k φ) ξ₀ z t
  let η : ℂ := twCoordC (c0 κ ψ) η₀ z t
  (k : ℂ) ^ 2 * (c0 k φ : ℂ) * α * Complex.exp (I * (k : ℂ) * ξ + (σ : ℂ) * (φ : ℂ)) +
    (κ : ℂ) ^ 2 * (c0 κ ψ : ℂ) * α * Complex.exp (I * (κ : ℂ) * η + (σ : ℂ) * (ψ : ℂ)) +
    ((k + κ : ℝ) : ℂ) * ((k * c0 k φ + κ * c0 κ ψ : ℝ) : ℂ) *
      Complex.exp (I * (k : ℂ) * ξ + I * (κ : ℂ) * η + (σ : ℂ) * (φ : ℂ) + (σ : ℂ) * (ψ : ℂ))

private lemma hasDerivAt_twoPerGen_z (k φ ξ₀ κ ψ η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ twoPerGen k φ ξ₀ κ ψ η₀ σ w t)
      (twoPerGenDx k φ ξ₀ κ ψ η₀ σ z t) z := by
  have h1 := (((hasDerivAt_twCoordC_z (c0 k φ) ξ₀ z t).const_mul (I * (k : ℂ))).add_const
    ((σ : ℂ) * (φ : ℂ))).cexp
  have h2 := (((hasDerivAt_twCoordC_z (c0 κ ψ) η₀ z t).const_mul (I * (κ : ℂ))).add_const
    ((σ : ℂ) * (ψ : ℂ))).cexp
  have h12 := ((((hasDerivAt_twCoordC_z (c0 k φ) ξ₀ z t).const_mul (I * (k : ℂ))).add
    ((hasDerivAt_twCoordC_z (c0 κ ψ) η₀ z t).const_mul (I * (κ : ℂ)))).add_const
    ((σ : ℂ) * (φ : ℂ))).add_const ((σ : ℂ) * (ψ : ℂ))
  refine ((((h1.const_mul _).const_add 1).add (h2.const_mul _)).add h12.cexp).congr_deriv ?_
  simp only [twoPerGenDx, Pi.add_apply, Complex.ofReal_add]
  ring

private lemma hasDerivAt_twoPerGen_t (k φ ξ₀ κ ψ η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ twoPerGen k φ ξ₀ κ ψ η₀ σ z τ)
      (twoPerGenDt k φ ξ₀ κ ψ η₀ σ z t) t := by
  have h1 := (((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ z t).const_mul (I * (k : ℂ))).add_const
    ((σ : ℂ) * (φ : ℂ))).cexp
  have h2 := (((hasDerivAt_twCoordC_t (c0 κ ψ) η₀ z t).const_mul (I * (κ : ℂ))).add_const
    ((σ : ℂ) * (ψ : ℂ))).cexp
  have h12 := ((((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ z t).const_mul (I * (k : ℂ))).add
    ((hasDerivAt_twCoordC_t (c0 κ ψ) η₀ z t).const_mul (I * (κ : ℂ)))).add_const
    ((σ : ℂ) * (φ : ℂ))).add_const ((σ : ℂ) * (ψ : ℂ))
  refine ((((h1.const_mul _).const_add 1).add (h2.const_mul _)).add h12.cexp).congr_deriv ?_
  simp only [twoPerGenDt, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_mul]
  ring

private lemma hasDerivAt_twoPerGenDx_x (k φ ξ₀ κ ψ η₀ σ x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ twoPerGenDx k φ ξ₀ κ ψ η₀ σ (y : ℂ) t)
      (twoPerGenDxx k φ ξ₀ κ ψ η₀ σ (x : ℂ) t) x := by
  have h1 := (((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).add_const
    ((σ : ℂ) * (φ : ℂ))).cexp
  have h2 := (((hasDerivAt_twCoordC_x (c0 κ ψ) η₀ x t).const_mul (I * (κ : ℂ))).add_const
    ((σ : ℂ) * (ψ : ℂ))).cexp
  have h12 := (((((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).add
    ((hasDerivAt_twCoordC_x (c0 κ ψ) η₀ x t).const_mul (I * (κ : ℂ)))).add_const
    ((σ : ℂ) * (φ : ℂ))).add_const ((σ : ℂ) * (ψ : ℂ))).cexp
  refine (((h1.const_mul _).add (h2.const_mul _)).add (h12.const_mul _)).congr_deriv ?_
  simp only [twoPerGenDxx, Pi.add_apply, Complex.ofReal_add]
  ring_nf; rw [I_sq]; ring

private lemma hasDerivAt_twoPerGenDx_t (k φ ξ₀ κ ψ η₀ σ x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ twoPerGenDx k φ ξ₀ κ ψ η₀ σ (x : ℂ) τ)
      (twoPerGenDxt k φ ξ₀ κ ψ η₀ σ (x : ℂ) t) t := by
  have h1 := (((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ (x : ℂ) t).const_mul (I * (k : ℂ))).add_const
    ((σ : ℂ) * (φ : ℂ))).cexp
  have h2 := (((hasDerivAt_twCoordC_t (c0 κ ψ) η₀ (x : ℂ) t).const_mul (I * (κ : ℂ))).add_const
    ((σ : ℂ) * (ψ : ℂ))).cexp
  have h12 := (((((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ (x : ℂ) t).const_mul (I * (k : ℂ))).add
    ((hasDerivAt_twCoordC_t (c0 κ ψ) η₀ (x : ℂ) t).const_mul (I * (κ : ℂ)))).add_const
    ((σ : ℂ) * (φ : ℂ))).add_const ((σ : ℂ) * (ψ : ℂ))).cexp
  refine (((h1.const_mul _).add (h2.const_mul _)).add (h12.const_mul _)).congr_deriv ?_
  simp only [twoPerGenDxt, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_mul]
  ring_nf; rw [I_sq]; ring

private lemma hasDerivAt_twoPerGenDt_x (k φ ξ₀ κ ψ η₀ σ x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ twoPerGenDt k φ ξ₀ κ ψ η₀ σ (y : ℂ) t)
      (twoPerGenDxt k φ ξ₀ κ ψ η₀ σ (x : ℂ) t) x := by
  have h1 := (((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).add_const
    ((σ : ℂ) * (φ : ℂ))).cexp
  have h2 := (((hasDerivAt_twCoordC_x (c0 κ ψ) η₀ x t).const_mul (I * (κ : ℂ))).add_const
    ((σ : ℂ) * (ψ : ℂ))).cexp
  have h12 := (((((hasDerivAt_twCoordC_x (c0 k φ) ξ₀ x t).const_mul (I * (k : ℂ))).add
    ((hasDerivAt_twCoordC_x (c0 κ ψ) η₀ x t).const_mul (I * (κ : ℂ)))).add_const
    ((σ : ℂ) * (φ : ℂ))).add_const ((σ : ℂ) * (ψ : ℂ))).cexp
  refine (((h1.const_mul _).sub (h2.const_mul _)).sub (h12.const_mul _)).congr_deriv ?_
  simp only [twoPerGenDxt, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_mul]
  ring_nf; rw [I_sq]; ring

/-- Schwarz reflection symmetry relating `twoPeriodicFC` to `twoPeriodicF'C`. -/
theorem twoPeriodicFC_eq_conj_twoPeriodicF'C (k φ ξ₀ κ ψ η₀ : ℝ) (z : ℂ) (t : ℝ) :
    twoPeriodicFC k φ ξ₀ κ ψ η₀ z t =
      Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t +
        I * (κ : ℂ) * twCoordC (c0 κ ψ) η₀ z t + (φ : ℂ) + (ψ : ℂ)) *
        conj (twoPeriodicF'C k φ ξ₀ κ ψ η₀ (conj z) t) := by
  rw [twoPeriodicFC_def, twoPeriodicF'C_def]
  have htw1 : conj (twCoordC (c0 k φ) ξ₀ (conj z) t) = twCoordC (c0 k φ) ξ₀ z t := by
    rw [twCoordC_def, twCoordC_def]; simp [map_sub, map_mul, Complex.conj_ofReal]
  have htw2 : conj (twCoordC (c0 κ ψ) η₀ (conj z) t) = twCoordC (c0 κ ψ) η₀ z t := by
    rw [twCoordC_def, twCoordC_def]; simp [map_sub, map_mul, Complex.conj_ofReal]
  have hconj_exp : ∀ (a : ℂ), conj (Complex.exp a) = Complex.exp (conj a) :=
    fun a ↦ (Complex.exp_conj a).symm
  simp only [map_add, map_one, map_mul, Complex.conj_ofReal, hconj_exp, map_sub, htw1, htw2,
    Complex.conj_I, neg_mul]
  let ξ : ℂ := twCoordC (c0 k φ) ξ₀ z t
  let η : ℂ := twCoordC (c0 κ ψ) η₀ z t
  let α : ℂ := (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)
  let e₁ := Complex.exp (I * ↑k * ξ + ↑φ)
  let e₂ := Complex.exp (I * ↑κ * η + ↑ψ)
  let e₁' := Complex.exp (-(I * ↑k * ξ) - ↑φ)
  let e₂' := Complex.exp (-(I * ↑κ * η) - ↑ψ)
  have he1 : e₁ * e₁' = 1 := by
    dsimp only [e₁, e₁']; rw [← Complex.exp_add]
    simp [show I * ↑k * ξ + ↑φ + (-(I * ↑k * ξ) - ↑φ) = 0 by ring]
  have he2 : e₂ * e₂' = 1 := by
    dsimp only [e₂, e₂']; rw [← Complex.exp_add]
    simp [show I * ↑κ * η + ↑ψ + (-(I * ↑κ * η) - ↑ψ) = 0 by ring]
  have h12 : Complex.exp (I * ↑k * ξ + I * ↑κ * η + ↑φ + ↑ψ) = e₁ * e₂ := by
    dsimp only [e₁, e₂]; rw [← Complex.exp_add]; congr 1; ring
  have h12' : Complex.exp (-(I * ↑k * ξ) + -(I * ↑κ * η) - ↑φ - ↑ψ) = e₁' * e₂' := by
    dsimp only [e₁', e₂']; rw [← Complex.exp_add]; congr 1; ring
  change 1 + α * e₁ + α * e₂ + Complex.exp (I * ↑k * ξ + I * ↑κ * η + ↑φ + ↑ψ) =
    Complex.exp (I * ↑k * ξ + I * ↑κ * η + ↑φ + ↑ψ) *
      (1 + α * e₁' + α * e₂' + Complex.exp (-(I * ↑k * ξ) + -(I * ↑κ * η) - ↑φ - ↑ψ))
  rw [h12, h12']
  linear_combination -(α * e₂ + 1) * he1 - α * e₁ * he2 - e₁ * e₁' * he2

/-- Conjugation symmetry `f' = exp(i k ξ + i κ η - φ - ψ) * conj f` on `ℝ × ℝ`. -/
theorem twoPeriodicF'_eq_conj (k φ ξ₀ κ ψ η₀ x t : ℝ) :
    twoPeriodicF' k φ ξ₀ κ ψ η₀ x t =
      Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) +
        I * (κ : ℂ) * (twCoord (c0 κ ψ) η₀ x t : ℂ) - (φ : ℂ) - (ψ : ℂ)) *
        conj (twoPeriodicF k φ ξ₀ κ ψ η₀ x t) := by
  have h1 := congrArg conj (twoPeriodicFC_eq_conj_twoPeriodicF'C k φ ξ₀ κ ψ η₀ (x : ℂ) t)
  simp only [Complex.conj_ofReal, map_mul, starRingEnd_self_apply] at h1
  rw [twoPeriodicF, twoPeriodicF', h1, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
  have h0 : I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) +
      I * (κ : ℂ) * (twCoord (c0 κ ψ) η₀ x t : ℂ) - (φ : ℂ) - (ψ : ℂ) +
      conj (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (x : ℂ) t +
        I * (κ : ℂ) * twCoordC (c0 κ ψ) η₀ (x : ℂ) t + (φ : ℂ) + (ψ : ℂ)) = 0 := by
    simp [twCoordC_ofReal, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [h0, Complex.exp_zero, one_mul]

/-- Real-valuedness and logarithmic-derivative formula for `hirotaWaveC` applied to
`(twoPeriodicF, twoPeriodicF')`. -/
theorem twoPeriodic_hirotaWaveC_eq_real {k φ ξ₀ κ ψ η₀ x t : ℝ}
    (hf0 : twoPeriodicF k φ ξ₀ κ ψ η₀ x t ≠ 0) :
    hirotaWaveC (twoPeriodicF k φ ξ₀ κ ψ η₀) (twoPeriodicF' k φ ξ₀ κ ψ η₀) x t =
      (-(k + κ) +
        2 * (deriv (fun y ↦ twoPeriodicF k φ ξ₀ κ ψ η₀ y t) x /
          twoPeriodicF k φ ξ₀ κ ψ η₀ x t).im : ℝ) := by
  let cfac : ℝ → ℂ := fun τ ↦
    Complex.exp (-I * (k : ℂ) * ((c0 k φ * τ + ξ₀ : ℝ) : ℂ) -
      I * (κ : ℂ) * ((c0 κ ψ * τ + η₀ : ℝ) : ℂ) - (φ : ℂ) - (ψ : ℂ))
  have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ twoPeriodicF k φ ξ₀ κ ψ η₀ y t) x := by
    have hfun : (fun y : ℝ ↦ twoPeriodicF k φ ξ₀ κ ψ η₀ y t) =
        fun y : ℝ ↦ twoPerGen k φ ξ₀ κ ψ η₀ 1 (y : ℂ) t := by
      ext y; rw [twoPeriodicF, twoPerGen_one]
    rw [hfun]
    exact ((hasDerivAt_twoPerGen_z k φ ξ₀ κ ψ η₀ 1 (x : ℂ) t).comp_ofReal).differentiableAt
  refine hirotaWaveC_eq_of_conj_factor (c := cfac) (k := k + κ) hdiff hf0
    (Complex.exp_ne_zero _) ?_
  intro y
  rw [twoPeriodicF'_eq_conj]
  congr 1; dsimp only [cfac]; rw [← Complex.exp_add]; congr 1
  rw [twCoord_def, twCoord_def]; push_cast; ring

theorem twoPeriodic_hirotaWaveC_im_eq_zero {k φ ξ₀ κ ψ η₀ x t : ℝ}
    (hf0 : twoPeriodicF k φ ξ₀ κ ψ η₀ x t ≠ 0) :
    (hirotaWaveC (twoPeriodicF k φ ξ₀ κ ψ η₀) (twoPeriodicF' k φ ξ₀ κ ψ η₀) x t).im = 0 := by
  rw [twoPeriodic_hirotaWaveC_eq_real hf0, ofReal_im]

/-! ### 3. Blaschke Lower Bound, Half-Plane Zero-Freeness, and Boundedness -/

private lemma blaschke_twoPeriodic_norm_ge {α r₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr₁ : r₁ < 1) {u₁ u₂ : ℂ} (hu₁ : ‖u₁‖ ≤ r₁) (hu₂ : ‖u₂‖ ≤ 1) :
    (1 - α ^ 2) * (1 - r₁ ^ 2) / 4 ≤ ‖1 + (α : ℂ) * u₁ + (α : ℂ) * u₂ + u₁ * u₂‖ := by
  let A : ℂ := 1 + (α : ℂ) * u₁
  let B : ℂ := u₂ * ((α : ℂ) + u₁)
  have hnorm1 : u₁.re ^ 2 + u₁.im ^ 2 = ‖u₁‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsqA : ‖A‖ ^ 2 = 1 + 2 * α * u₁.re + α ^ 2 * ‖u₁‖ ^ 2 := by
    dsimp only [A]; rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, one_re, one_im, mul_re, mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, zero_add]
    linear_combination α ^ 2 * hnorm1
  have hsqC : ‖(α : ℂ) + u₁‖ ^ 2 = α ^ 2 + 2 * α * u₁.re + ‖u₁‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
    linear_combination hnorm1
  have hdiff : ‖A‖ ^ 2 - ‖B‖ ^ 2 =
      (1 - α ^ 2) * (1 - ‖u₁‖ ^ 2) + (1 - ‖u₂‖ ^ 2) * ‖(α : ℂ) + u₁‖ ^ 2 := by
    dsimp only [B]; rw [norm_mul, mul_pow, hsqA, hsqC]; ring
  have h1mα : 0 < 1 - α ^ 2 := by nlinarith
  have hr₁0 : 0 ≤ r₁ := (norm_nonneg u₁).trans hu₁
  have h1mu1 : 1 - r₁ ^ 2 ≤ 1 - ‖u₁‖ ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu₁ 2]
  have h1mu2 : 0 ≤ 1 - ‖u₂‖ ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu₂ 2]
  have hlow : (1 - α ^ 2) * (1 - r₁ ^ 2) ≤ ‖A‖ ^ 2 - ‖B‖ ^ 2 := by
    rw [hdiff]; nlinarith [mul_nonneg h1mu2 (sq_nonneg ‖(α : ℂ) + u₁‖)]
  have hA_le : ‖A‖ ≤ 2 := by
    dsimp only [A]
    have h := (norm_add_le (1 : ℂ) ((α : ℂ) * u₁)).trans (add_le_add_right le_rfl _)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le] at h
    nlinarith [norm_nonneg u₁]
  have hB_le : ‖B‖ ≤ 2 := by
    dsimp only [B]
    have hC : ‖(α : ℂ) + u₁‖ ≤ 2 := by
      have h := (norm_add_le (α : ℂ) u₁).trans_eq (by rw [Complex.norm_real,
        Real.norm_of_nonneg hα0.le])
      linarith
    rw [norm_mul]; exact (mul_le_mul hu₂ hC (norm_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hsub_ge : (1 - α ^ 2) * (1 - r₁ ^ 2) / 4 ≤ ‖A‖ - ‖B‖ := by
    have hpos_prod : 0 < (1 - α ^ 2) * (1 - r₁ ^ 2) := mul_pos h1mα (by nlinarith)
    have hA_sq_pos : 0 < ‖A‖ ^ 2 := by linarith [sq_nonneg ‖B‖]
    have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) fun h ↦ by simp [← h] at hA_sq_pos
    have hsum_pos : 0 < ‖A‖ + ‖B‖ := by linarith [norm_nonneg B]
    have hsub_pos : 0 ≤ ‖A‖ - ‖B‖ := by nlinarith
    rw [div_le_iff₀ (by norm_num)]
    calc (1 - α ^ 2) * (1 - r₁ ^ 2) ≤ (‖A‖ - ‖B‖) * (‖A‖ + ‖B‖) := by
          linarith [show ‖A‖ ^ 2 - ‖B‖ ^ 2 = (‖A‖ - ‖B‖) * (‖A‖ + ‖B‖) by ring]
      _ ≤ (‖A‖ - ‖B‖) * 4 := by nlinarith
  have htri : ‖A‖ - ‖B‖ ≤ ‖A + B‖ := by
    simpa [norm_neg, sub_neg_eq_add] using norm_sub_norm_le A (-B)
  rw [show 1 + (α : ℂ) * u₁ + (α : ℂ) * u₂ + u₁ * u₂ = A + B by dsimp only [A, B]; ring]
  linarith

private structure TwoPerBranch (k φ ξ₀ κ ψ η₀ : ℝ) where
  a₁ : ℝ
  a₂ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  α₀ : ℝ
  c_pref : ℝ
  c₁ : ℝ → ℂ
  c₂ : ℝ → ℂ
  pref : ℝ → ℂ → ℂ
  ha₁ : 0 < a₁
  ha₂ : 0 < a₂
  hb₁ : 0 < b₁
  hb₂ : 0 < b₂
  hα₀ : 0 < α₀
  hα₁ : α₀ < 1
  hc₁ : ∀ t, (c₁ t).re = -b₁
  hc₂ : ∀ t, (c₂ t).re = -b₂
  hpref_ne : ∀ t z, pref t z ≠ 0
  hpref_deriv : ∀ t z, HasDerivAt (pref t) (I * (c_pref : ℂ) * pref t z) z
  hf'_eq : ∀ t z,
    twoPeriodicF'C k φ ξ₀ κ ψ η₀ z t =
      pref t z * (1 + (α₀ : ℂ) * Complex.exp (I * (a₁ : ℂ) * z + c₁ t) +
        (α₀ : ℂ) * Complex.exp (I * (a₂ : ℂ) * z + c₂ t) +
        Complex.exp (I * (a₁ : ℂ) * z + c₁ t) * Complex.exp (I * (a₂ : ℂ) * z + c₂ t))

private lemma exp_tw_hasDerivAt_z (c₀ ξ₀ k φ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ w t - (φ : ℂ)))
      (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t - (φ : ℂ))) z := by
  refine (((hasDerivAt_twCoordC_z c₀ ξ₀ z t).const_mul
    (I * (k : ℂ))).sub_const (φ : ℂ)).cexp.congr_deriv ?_
  ring

private lemma tw_exp_sign (c₀ ξ₀ k φ : ℝ) (z : ℂ) (t : ℝ) :
    Complex.exp (I * ((-k : ℝ) : ℂ) * z +
        (I * (k : ℂ) * ((c₀ * t + ξ₀ : ℝ) : ℂ) + (φ : ℂ))) =
      (Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t - (φ : ℂ)))⁻¹ ∧
    Complex.exp (I * (k : ℂ) * z +
        (-I * (k : ℂ) * ((c₀ * t + ξ₀ : ℝ) : ℂ) - (φ : ℂ))) =
      Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t - (φ : ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [← Complex.exp_neg]; congr 1; rw [twCoordC_def]; push_cast; ring
  · congr 1; rw [twCoordC_def]; push_cast; ring

private lemma twoPeriodic_branch_exists {k φ ξ₀ κ ψ η₀ : ℝ}
    (hkφ : 0 < k * φ) (hκψ : 0 < κ * ψ)
    (hreg : (|k| + |κ|) ^ 2 < (c0 κ ψ - c0 k φ) ^ 2) :
    Nonempty (TwoPerBranch k φ ξ₀ κ ψ η₀) := by
  have hα_pos : 0 < twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ := twoPeriodicAlpha_pos hreg
  have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hkφ
  have hκ_ne : κ ≠ 0 := fun h ↦ by simp [h] at hκψ
  let c₀ : ℝ := c0 k φ
  let c : ℝ := c0 κ ψ
  let α : ℝ := twoPeriodicAlpha c₀ c k κ
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos <;>
    rcases lt_or_gt_of_ne hκ_ne with hκ_neg | hκ_pos
  · refine ⟨⟨-k, -κ, -φ, -ψ, α, k + κ,
      fun t ↦ I * (k : ℂ) * ((c₀ * t + ξ₀ : ℝ) : ℂ) + (φ : ℂ),
      fun t ↦ I * (κ : ℂ) * ((c * t + η₀ : ℝ) : ℂ) + (ψ : ℂ),
      fun t z ↦ Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t - (φ : ℂ)) *
        Complex.exp (I * (κ : ℂ) * twCoordC c η₀ z t - (ψ : ℂ)),
      neg_pos.mpr hk_neg, neg_pos.mpr hκ_neg, neg_pos.mpr (by nlinarith),
      neg_pos.mpr (by nlinarith),
      hα_pos, twoPeriodicAlpha_lt_one (mul_pos_of_neg_of_neg hk_neg hκ_neg) hreg,
      fun _ ↦ by simp [mul_re], fun _ ↦ by simp [mul_re],
      fun _ _ ↦ mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _),
      fun t z ↦ ((exp_tw_hasDerivAt_z c₀ ξ₀ k φ z t).mul
        (exp_tw_hasDerivAt_z c η₀ κ ψ z t)).congr_deriv (by push_cast; ring), fun t z ↦ ?_⟩⟩
    rw [twoPeriodicF'C_def, (tw_exp_sign c₀ ξ₀ k φ z t).1, (tw_exp_sign c η₀ κ ψ z t).1]
    set w₁ := Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t - (φ : ℂ))
    set w₂ := Complex.exp (I * (κ : ℂ) * twCoordC c η₀ z t - (ψ : ℂ))
    have h12 : Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t +
        I * (κ : ℂ) * twCoordC c η₀ z t - (φ : ℂ) - (ψ : ℂ)) = w₁ * w₂ := by
      dsimp only [w₁, w₂]; rw [← Complex.exp_add]; congr 1; ring
    rw [h12]; dsimp only [α, c₀, c]
    have hw₁ : w₁ * w₁⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    have hw₂ : w₂ * w₂⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    linear_combination -(↑(twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ) * w₂ + 1) * hw₁ -
      ↑(twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ) * w₁ * hw₂ - (w₁ * w₁⁻¹ * hw₂)
  · refine ⟨⟨-k, κ, -φ, ψ, α⁻¹, k,
      fun t ↦ I * (k : ℂ) * ((c₀ * t + ξ₀ : ℝ) : ℂ) + (φ : ℂ),
      fun t ↦ -I * (κ : ℂ) * ((c * t + η₀ : ℝ) : ℂ) - (ψ : ℂ),
      fun t z ↦ (α : ℂ) * Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t - (φ : ℂ)),
      neg_pos.mpr hk_neg, hκ_pos, neg_pos.mpr (by nlinarith), by nlinarith,
      inv_pos.mpr hα_pos, inv_lt_one_of_one_lt₀
        (twoPeriodicAlpha_gt_one (mul_neg_of_neg_of_pos hk_neg hκ_pos) hreg),
      fun _ ↦ by simp [mul_re], fun _ ↦ by simp [mul_re, sub_re],
      fun _ _ ↦ mul_ne_zero hα_ne (Complex.exp_ne_zero _),
      fun t z ↦ ((exp_tw_hasDerivAt_z c₀ ξ₀ k φ z t).const_mul (α : ℂ)).congr_deriv (by ring),
      fun t z ↦ ?_⟩⟩
    rw [twoPeriodicF'C_def, (tw_exp_sign c₀ ξ₀ k φ z t).1, (tw_exp_sign c η₀ κ ψ z t).2]
    set w₁ := Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t - (φ : ℂ))
    set w₂ := Complex.exp (I * (κ : ℂ) * twCoordC c η₀ z t - (ψ : ℂ))
    have h12 : Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t +
        I * (κ : ℂ) * twCoordC c η₀ z t - (φ : ℂ) - (ψ : ℂ)) = w₁ * w₂ := by
      dsimp only [w₁, w₂]; rw [← Complex.exp_add]; congr 1; ring
    rw [h12]; push_cast; dsimp only [α, c₀, c]
    have ha : (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
        (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hα_ne
    have hw₁ : w₁ * w₁⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    have haw₁ : (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) * w₁ *
        ((twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)⁻¹ * w₁⁻¹) = 1 := by
      rw [mul_mul_mul_comm, ha, hw₁, one_mul]
    linear_combination -w₁ * w₂ * ha -
      (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) * w₂ * hw₁ - haw₁
  · refine ⟨⟨k, -κ, φ, -ψ, α⁻¹, κ,
      fun t ↦ -I * (k : ℂ) * ((c₀ * t + ξ₀ : ℝ) : ℂ) - (φ : ℂ),
      fun t ↦ I * (κ : ℂ) * ((c * t + η₀ : ℝ) : ℂ) + (ψ : ℂ),
      fun t z ↦ (α : ℂ) * Complex.exp (I * (κ : ℂ) * twCoordC c η₀ z t - (ψ : ℂ)),
      hk_pos, neg_pos.mpr hκ_neg, by nlinarith, neg_pos.mpr (by nlinarith),
      inv_pos.mpr hα_pos, inv_lt_one_of_one_lt₀
        (twoPeriodicAlpha_gt_one (mul_neg_of_pos_of_neg hk_pos hκ_neg) hreg),
      fun _ ↦ by simp [mul_re, sub_re], fun _ ↦ by simp [mul_re],
      fun _ _ ↦ mul_ne_zero hα_ne (Complex.exp_ne_zero _),
      fun t z ↦ ((exp_tw_hasDerivAt_z c η₀ κ ψ z t).const_mul (α : ℂ)).congr_deriv (by ring),
      fun t z ↦ ?_⟩⟩
    rw [twoPeriodicF'C_def, (tw_exp_sign c₀ ξ₀ k φ z t).2, (tw_exp_sign c η₀ κ ψ z t).1]
    set w₁ := Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t - (φ : ℂ))
    set w₂ := Complex.exp (I * (κ : ℂ) * twCoordC c η₀ z t - (ψ : ℂ))
    have h12 : Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t +
        I * (κ : ℂ) * twCoordC c η₀ z t - (φ : ℂ) - (ψ : ℂ)) = w₁ * w₂ := by
      dsimp only [w₁, w₂]; rw [← Complex.exp_add]; congr 1; ring
    rw [h12]; push_cast; dsimp only [α, c₀, c]
    have ha : (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) *
        (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hα_ne
    have hw₂ : w₂ * w₂⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
    have haw₂ : (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) * w₂ *
        ((twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)⁻¹ * w₂⁻¹) = 1 := by
      rw [mul_mul_mul_comm, ha, hw₂, one_mul]
    linear_combination -w₁ * w₂ * ha -
      (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ) * w₁ * hw₂ - haw₂
  · refine ⟨⟨k, κ, φ, ψ, α, 0,
      fun t ↦ -I * (k : ℂ) * ((c₀ * t + ξ₀ : ℝ) : ℂ) - (φ : ℂ),
      fun t ↦ -I * (κ : ℂ) * ((c * t + η₀ : ℝ) : ℂ) - (ψ : ℂ),
      fun _ _ ↦ 1, hk_pos, hκ_pos, by nlinarith, by nlinarith,
      hα_pos, twoPeriodicAlpha_lt_one (mul_pos hk_pos hκ_pos) hreg,
      fun _ ↦ by simp [mul_re, sub_re], fun _ ↦ by simp [mul_re, sub_re],
      fun _ _ ↦ one_ne_zero, fun _ z ↦ by simpa using hasDerivAt_const z (1 : ℂ), fun t z ↦ ?_⟩⟩
    rw [twoPeriodicF'C_def, (tw_exp_sign c₀ ξ₀ k φ z t).2, (tw_exp_sign c η₀ κ ψ z t).2,
      one_mul]
    have h12 : Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t +
        I * (κ : ℂ) * twCoordC c η₀ z t - (φ : ℂ) - (ψ : ℂ)) =
        Complex.exp (I * (k : ℂ) * twCoordC c₀ ξ₀ z t - (φ : ℂ)) *
          Complex.exp (I * (κ : ℂ) * twCoordC c η₀ z t - (ψ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h12]

private noncomputable def twoPerU1 {k φ ξ₀ κ ψ η₀ : ℝ}
    (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (I * (Br.a₁ : ℂ) * z + Br.c₁ t)

private noncomputable def twoPerU2 {k φ ξ₀ κ ψ η₀ : ℝ}
    (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (I * (Br.a₂ : ℂ) * z + Br.c₂ t)

private noncomputable def twoPerP {k φ ξ₀ κ ψ η₀ : ℝ}
    (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) (t : ℝ) (z : ℂ) : ℂ :=
  1 + (Br.α₀ : ℂ) * twoPerU1 Br t z + (Br.α₀ : ℂ) * twoPerU2 Br t z +
    twoPerU1 Br t z * twoPerU2 Br t z

private noncomputable def twoPerP1 {k φ ξ₀ κ ψ η₀ : ℝ}
    (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) (t : ℝ) (z : ℂ) : ℂ :=
  I * (Br.a₁ : ℂ) * (Br.α₀ : ℂ) * twoPerU1 Br t z +
    I * (Br.a₂ : ℂ) * (Br.α₀ : ℂ) * twoPerU2 Br t z +
    I * ((Br.a₁ + Br.a₂ : ℝ) : ℂ) * (twoPerU1 Br t z * twoPerU2 Br t z)

private noncomputable def twoPerP2 {k φ ξ₀ κ ψ η₀ : ℝ}
    (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) (t : ℝ) (z : ℂ) : ℂ :=
  -((Br.a₁ : ℂ) ^ 2) * (Br.α₀ : ℂ) * twoPerU1 Br t z -
    ((Br.a₂ : ℂ) ^ 2) * (Br.α₀ : ℂ) * twoPerU2 Br t z -
    (((Br.a₁ + Br.a₂ : ℝ) : ℂ) ^ 2) * (twoPerU1 Br t z * twoPerU2 Br t z)

private noncomputable def twoPerP3 {k φ ξ₀ κ ψ η₀ : ℝ}
    (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) (t : ℝ) (z : ℂ) : ℂ :=
  -I * (Br.a₁ : ℂ) ^ 3 * (Br.α₀ : ℂ) * twoPerU1 Br t z -
    I * (Br.a₂ : ℂ) ^ 3 * (Br.α₀ : ℂ) * twoPerU2 Br t z -
    I * (((Br.a₁ + Br.a₂ : ℝ) : ℂ) ^ 3) * (twoPerU1 Br t z * twoPerU2 Br t z)

private noncomputable def twoPerDelta {k φ ξ₀ κ ψ η₀ : ℝ}
    (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) : ℝ :=
  (1 - Br.α₀ ^ 2) * (1 - Real.exp (-Br.b₁) ^ 2) / 4

private lemma twoPerDelta_pos {k φ ξ₀ κ ψ η₀ : ℝ} (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) :
    0 < twoPerDelta Br := by
  have hr₁ : Real.exp (-Br.b₁) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Br.hb₁)
  have h1 : 0 < 1 - Br.α₀ ^ 2 := by nlinarith [Br.hα₀, Br.hα₁]
  have h2 : 0 < 1 - Real.exp (-Br.b₁) ^ 2 := by nlinarith [Real.exp_pos (-Br.b₁), hr₁]
  dsimp only [twoPerDelta]; positivity

private lemma twoPerP_norm_ge {k φ ξ₀ κ ψ η₀ : ℝ} (Br : TwoPerBranch k φ ξ₀ κ ψ η₀)
    {t : ℝ} {z : ℂ} (hz : 0 ≤ z.im) :
    twoPerDelta Br ≤ ‖twoPerP Br t z‖ := by
  have hr₁ : Real.exp (-Br.b₁) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Br.hb₁)
  have hu₁ : ‖twoPerU1 Br t z‖ ≤ Real.exp (-Br.b₁) := by
    dsimp only [twoPerU1]; rw [Complex.norm_exp, add_re, Br.hc₁ t]
    have hre : (I * (Br.a₁ : ℂ) * z).re = -Br.a₁ * z.im := by simp [mul_re]
    rw [hre, Real.exp_le_exp]; nlinarith [Br.ha₁]
  have hu₂ : ‖twoPerU2 Br t z‖ ≤ 1 := by
    dsimp only [twoPerU2]; rw [Complex.norm_exp, add_re, Br.hc₂ t]
    have hre : (I * (Br.a₂ : ℂ) * z).re = -Br.a₂ * z.im := by simp [mul_re]
    rw [hre, ← Real.exp_zero, Real.exp_le_exp]; nlinarith [Br.ha₂, Br.hb₂]
  exact blaschke_twoPeriodic_norm_ge Br.hα₀ Br.hα₁ hr₁ hu₁ hu₂

/-- `twoPeriodicF'C` has no zeros in the closed upper half-plane `0 ≤ Im z` across all four sign
combinations with `0 < k * φ`, `0 < κ * ψ`, and `(|k| + |κ|)^2 < (c0 κ ψ - c0 k φ)^2`. -/
theorem twoPeriodicF'C_ne_zero_of_im_ge {k φ ξ₀ κ ψ η₀ : ℝ}
    (hkφ : 0 < k * φ) (hκψ : 0 < κ * ψ)
    (hreg : (|k| + |κ|) ^ 2 < (c0 κ ψ - c0 k φ) ^ 2)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    twoPeriodicF'C k φ ξ₀ κ ψ η₀ z t ≠ 0 := by
  obtain ⟨Br⟩ := twoPeriodic_branch_exists (ξ₀ := ξ₀) (η₀ := η₀) hkφ hκψ hreg
  rw [Br.hf'_eq t z]
  exact mul_ne_zero (Br.hpref_ne t z)
    (norm_pos_iff.mp ((twoPerDelta_pos Br).trans_le (twoPerP_norm_ge Br hz)))

/-- `twoPeriodicFC` has no zeros in the closed lower half-plane `Im z ≤ 0`. -/
theorem twoPeriodicFC_ne_zero_of_im_le {k φ ξ₀ κ ψ η₀ : ℝ}
    (hkφ : 0 < k * φ) (hκψ : 0 < κ * ψ)
    (hreg : (|k| + |κ|) ^ 2 < (c0 κ ψ - c0 k φ) ^ 2)
    {z : ℂ} (hz : z.im ≤ 0) (t : ℝ) :
    twoPeriodicFC k φ ξ₀ κ ψ η₀ z t ≠ 0 := by
  rw [twoPeriodicFC_eq_conj_twoPeriodicF'C]
  exact mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.mpr
    (twoPeriodicF'C_ne_zero_of_im_ge hkφ hκψ hreg (by rw [Complex.conj_im]; linarith) t))

theorem twoPeriodicF_ne_zero {k φ ξ₀ κ ψ η₀ : ℝ} (hkφ : 0 < k * φ) (hκψ : 0 < κ * ψ)
    (hreg : (|k| + |κ|) ^ 2 < (c0 κ ψ - c0 k φ) ^ 2) (x t : ℝ) :
    twoPeriodicF k φ ξ₀ κ ψ η₀ x t ≠ 0 :=
  twoPeriodicFC_ne_zero_of_im_le hkφ hκψ hreg (by simp) t

theorem twoPeriodicF'_ne_zero {k φ ξ₀ κ ψ η₀ : ℝ} (hkφ : 0 < k * φ) (hκψ : 0 < κ * ψ)
    (hreg : (|k| + |κ|) ^ 2 < (c0 κ ψ - c0 k φ) ^ 2) (x t : ℝ) :
    twoPeriodicF' k φ ξ₀ κ ψ η₀ x t ≠ 0 :=
  twoPeriodicF'C_ne_zero_of_im_ge hkφ hκψ hreg (by simp) t

private lemma hasDerivAt_twoPerU1 {k φ ξ₀ κ ψ η₀ : ℝ}
    (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) (t : ℝ) (z : ℂ) :
    HasDerivAt (twoPerU1 Br t) (I * (Br.a₁ : ℂ) * twoPerU1 Br t z) z := by
  refine (((hasDerivAt_id z).const_mul (I * (Br.a₁ : ℂ))).add_const
    (Br.c₁ t)).cexp.congr_deriv ?_
  simp [twoPerU1]; ring

private lemma hasDerivAt_twoPerU2 {k φ ξ₀ κ ψ η₀ : ℝ}
    (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) (t : ℝ) (z : ℂ) :
    HasDerivAt (twoPerU2 Br t) (I * (Br.a₂ : ℂ) * twoPerU2 Br t z) z := by
  refine (((hasDerivAt_id z).const_mul (I * (Br.a₂ : ℂ))).add_const
    (Br.c₂ t)).cexp.congr_deriv ?_
  simp [twoPerU2]; ring

private lemma hasDerivAt_twoPerP {k φ ξ₀ κ ψ η₀ : ℝ}
    (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) (t : ℝ) (z : ℂ) :
    HasDerivAt (twoPerP Br t) (twoPerP1 Br t z) z := by
  have h1 := ((((hasDerivAt_twoPerU1 Br t z).const_mul (Br.α₀ : ℂ)).const_add 1).add
    ((hasDerivAt_twoPerU2 Br t z).const_mul (Br.α₀ : ℂ))).add
    ((hasDerivAt_twoPerU1 Br t z).mul (hasDerivAt_twoPerU2 Br t z))
  refine h1.congr_deriv ?_; dsimp only [twoPerP1]; push_cast; ring

private lemma hasDerivAt_twoPerP1 {k φ ξ₀ κ ψ η₀ : ℝ}
    (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) (t : ℝ) (z : ℂ) :
    HasDerivAt (twoPerP1 Br t) (twoPerP2 Br t z) z := by
  have h1 := (((hasDerivAt_twoPerU1 Br t z).const_mul (I * (Br.a₁ : ℂ) * (Br.α₀ : ℂ))).add
    ((hasDerivAt_twoPerU2 Br t z).const_mul (I * (Br.a₂ : ℂ) * (Br.α₀ : ℂ)))).add
    (((hasDerivAt_twoPerU1 Br t z).mul (hasDerivAt_twoPerU2 Br t z)).const_mul
      (I * ((Br.a₁ + Br.a₂ : ℝ) : ℂ)))
  refine h1.congr_deriv ?_
  dsimp only [twoPerP2]; push_cast
  ring_nf; rw [I_sq]; ring

private lemma hasDerivAt_twoPerP2 {k φ ξ₀ κ ψ η₀ : ℝ}
    (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) (t : ℝ) (z : ℂ) :
    HasDerivAt (twoPerP2 Br t) (twoPerP3 Br t z) z := by
  have h1 := (((hasDerivAt_twoPerU1 Br t z).const_mul (-((Br.a₁ : ℂ) ^ 2) * (Br.α₀ : ℂ))).sub
    ((hasDerivAt_twoPerU2 Br t z).const_mul (((Br.a₂ : ℂ) ^ 2) * (Br.α₀ : ℂ)))).sub
    (((hasDerivAt_twoPerU1 Br t z).mul (hasDerivAt_twoPerU2 Br t z)).const_mul
      (((Br.a₁ + Br.a₂ : ℝ) : ℂ) ^ 2))
  refine h1.congr_deriv ?_; dsimp only [twoPerP3]; push_cast; ring

private lemma twoPerPk_bound {k φ ξ₀ κ ψ η₀ : ℝ} (Br : TwoPerBranch k φ ξ₀ κ ψ η₀)
    (m : ℕ) {t u y : ℝ} (hy : 0 ≤ y) :
    let z : ℂ := (u : ℂ) + (y : ℂ) * I
    let e : ℝ := Real.exp (-min Br.a₁ Br.a₂ * y)
    ‖(Br.a₁ : ℂ) ^ m * (Br.α₀ : ℂ) * twoPerU1 Br t z‖ ≤ Br.a₁ ^ m * e ∧
    ‖(Br.a₂ : ℂ) ^ m * (Br.α₀ : ℂ) * twoPerU2 Br t z‖ ≤ Br.a₂ ^ m * e ∧
    ‖((Br.a₁ + Br.a₂ : ℝ) : ℂ) ^ m * (twoPerU1 Br t z * twoPerU2 Br t z)‖ ≤
      (Br.a₁ + Br.a₂) ^ m * e := by
  intro z e
  have ha1 : 0 ≤ Br.a₁ := Br.ha₁.le
  have ha2 : 0 ≤ Br.a₂ := Br.ha₂.le
  have ha12 : 0 ≤ Br.a₁ + Br.a₂ := add_nonneg ha1 ha2
  have hexp_le1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [lt_min Br.ha₁ Br.ha₂])
  have hu1 : ‖twoPerU1 Br t z‖ ≤ e := by
    dsimp only [twoPerU1, z, e]; rw [Complex.norm_exp, add_re, Br.hc₁ t]
    simp only [mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, add_im,
      mul_im, zero_mul, zero_add, mul_one, Real.exp_le_exp]
    nlinarith [Br.hb₁, min_le_left Br.a₁ Br.a₂]
  have hu2 : ‖twoPerU2 Br t z‖ ≤ e := by
    dsimp only [twoPerU2, z, e]; rw [Complex.norm_exp, add_re, Br.hc₂ t]
    simp only [mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, add_im,
      mul_im, zero_mul, zero_add, mul_one, Real.exp_le_exp]
    nlinarith [Br.hb₂, min_le_right Br.a₁ Br.a₂]
  have hαu1 : Br.α₀ * ‖twoPerU1 Br t z‖ ≤ e :=
    (mul_le_mul Br.hα₁.le hu1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hαu2 : Br.α₀ * ‖twoPerU2 Br t z‖ ≤ e :=
    (mul_le_mul Br.hα₁.le hu2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hu12 : ‖twoPerU1 Br t z * twoPerU2 Br t z‖ ≤ e := by
    rw [norm_mul]
    exact (mul_le_mul (hu1.trans hexp_le1) hu2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha1,
      Complex.norm_real, Real.norm_of_nonneg Br.hα₀.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left hαu1 (pow_nonneg ha1 m)
  · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha2,
      Complex.norm_real, Real.norm_of_nonneg Br.hα₀.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left hαu2 (pow_nonneg ha2 m)
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha12]
    exact mul_le_mul_of_nonneg_left hu12 (pow_nonneg ha12 m)

private lemma twoPerP1_norm_le {k φ ξ₀ κ ψ η₀ : ℝ} (Br : TwoPerBranch k φ ξ₀ κ ψ η₀)
    {t u y : ℝ} (hy : 0 ≤ y) :
    ‖twoPerP1 Br t ((u : ℂ) + (y : ℂ) * I)‖ ≤
      (Br.a₁ + Br.a₂ + (Br.a₁ + Br.a₂)) * Real.exp (-min Br.a₁ Br.a₂ * y) := by
  obtain ⟨h1, h2, h3⟩ := twoPerPk_bound Br 1 (t := t) (u := u) hy
  rw [pow_one] at h1 h2 h3
  let z : ℂ := (u : ℂ) + (y : ℂ) * I
  have hn1 : ‖I * (Br.a₁ : ℂ) * (Br.α₀ : ℂ) * twoPerU1 Br t z‖ =
      ‖(Br.a₁ : ℂ) * (Br.α₀ : ℂ) * twoPerU1 Br t z‖ := by
    simp only [mul_assoc, norm_mul, Complex.norm_I, one_mul]
  have hn2 : ‖I * (Br.a₂ : ℂ) * (Br.α₀ : ℂ) * twoPerU2 Br t z‖ =
      ‖(Br.a₂ : ℂ) * (Br.α₀ : ℂ) * twoPerU2 Br t z‖ := by
    simp only [mul_assoc, norm_mul, Complex.norm_I, one_mul]
  have hn3 : ‖I * ((Br.a₁ + Br.a₂ : ℝ) : ℂ) * (twoPerU1 Br t z * twoPerU2 Br t z)‖ =
      ‖((Br.a₁ + Br.a₂ : ℝ) : ℂ) * (twoPerU1 Br t z * twoPerU2 Br t z)‖ := by
    rw [mul_assoc, norm_mul, Complex.norm_I, one_mul]
  have htri : ‖I * (Br.a₁ : ℂ) * (Br.α₀ : ℂ) * twoPerU1 Br t z +
      I * (Br.a₂ : ℂ) * (Br.α₀ : ℂ) * twoPerU2 Br t z +
      I * ((Br.a₁ + Br.a₂ : ℝ) : ℂ) * (twoPerU1 Br t z * twoPerU2 Br t z)‖ ≤
      ‖I * (Br.a₁ : ℂ) * (Br.α₀ : ℂ) * twoPerU1 Br t z‖ +
        ‖I * (Br.a₂ : ℂ) * (Br.α₀ : ℂ) * twoPerU2 Br t z‖ +
        ‖I * ((Br.a₁ + Br.a₂ : ℝ) : ℂ) * (twoPerU1 Br t z * twoPerU2 Br t z)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  dsimp only [twoPerP1]; rw [hn1, hn2, hn3] at htri; dsimp only [z] at *; linarith

private lemma twoPeriodicF_logDeriv_rel {k φ ξ₀ κ ψ η₀ : ℝ}
    (hkφ : 0 < k * φ) (hκψ : 0 < κ * ψ)
    (hreg : (|k| + |κ|) ^ 2 < (c0 κ ψ - c0 k φ) ^ 2) (x t : ℝ) :
    deriv (fun y ↦ twoPeriodicF k φ ξ₀ κ ψ η₀ y t) x / twoPeriodicF k φ ξ₀ κ ψ η₀ x t =
      I * ((k + κ : ℝ) : ℂ) +
        conj (deriv (fun y ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ y t) x /
          twoPeriodicF' k φ ξ₀ κ ψ η₀ x t) := by
  have hf'0 := twoPeriodicF'_ne_zero (ξ₀ := ξ₀) (η₀ := η₀) hkφ hκψ hreg x t
  have hf'_diff : DifferentiableAt ℝ (fun y ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ y t) x := by
    have hfun : (fun y ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ y t) =
        fun y : ℝ ↦ twoPerGen k φ ξ₀ κ ψ η₀ (-1) (y : ℂ) t := by
      ext y; rw [twoPeriodicF', twoPerGen_neg_one]
    rw [hfun]
    exact ((hasDerivAt_twoPerGen_z k φ ξ₀ κ ψ η₀ (-1) (x : ℂ) t).comp_ofReal).differentiableAt
  let d : ℂ := Complex.exp ((φ : ℂ) + (ψ : ℂ) -
    I * (k : ℂ) * ((c0 k φ * t + ξ₀ : ℝ) : ℂ) -
    I * (κ : ℂ) * ((c0 κ ψ * t + η₀ : ℝ) : ℂ))
  have hf_conj : ∀ y : ℝ, twoPeriodicF k φ ξ₀ κ ψ η₀ y t =
      d * Complex.exp (I * ((k + κ : ℝ) : ℂ) * (y : ℂ)) *
        conj (twoPeriodicF' k φ ξ₀ κ ψ η₀ y t) := fun y ↦ by
    rw [twoPeriodicF, twoPeriodicF', twoPeriodicFC_eq_conj_twoPeriodicF'C, Complex.conj_ofReal]
    congr 1; dsimp only [d]; rw [← Complex.exp_add]; congr 1
    rw [twCoordC_def, twCoordC_def]; push_cast; ring
  have hexp_d : HasDerivAt (fun y : ℝ ↦ Complex.exp (I * ((k + κ : ℝ) : ℂ) * (y : ℂ)))
      (I * ((k + κ : ℝ) : ℂ) * Complex.exp (I * ((k + κ : ℝ) : ℂ) * (x : ℂ))) x := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_id x)).const_mul (I * ((k + κ : ℝ) : ℂ))
    simpa [mul_comm] using h1.cexp
  have hconj_d := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    hf'_diff.hasDerivAt
  have hf_d : HasDerivAt (fun y : ℝ ↦ twoPeriodicF k φ ξ₀ κ ψ η₀ y t)
      (d * (I * ((k + κ : ℝ) : ℂ) * Complex.exp (I * ((k + κ : ℝ) : ℂ) * (x : ℂ)) *
          conj (twoPeriodicF' k φ ξ₀ κ ψ η₀ x t) +
        Complex.exp (I * ((k + κ : ℝ) : ℂ) * (x : ℂ)) *
          conj (deriv (fun y ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ y t) x))) x := by
    rw [funext hf_conj]; simpa [mul_assoc, mul_add] using (hexp_d.mul hconj_d).const_mul d
  rw [hf_d.deriv, hf_conj x, map_div₀]
  have hd_ne : d ≠ 0 := Complex.exp_ne_zero _
  have hexp_ne : Complex.exp (I * ((k + κ : ℝ) : ℂ) * (x : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hconj_ne : conj (twoPeriodicF' k φ ξ₀ κ ψ η₀ x t) ≠ 0 := star_ne_zero.mpr hf'0
  field_simp [hd_ne, hexp_ne, hconj_ne]

/-- Global boundedness of `twoPeriodicWave` on `ℝ × ℝ`. -/
theorem twoPeriodicWave_bounded {k φ ξ₀ κ ψ η₀ : ℝ}
    (hkφ : 0 < k * φ) (hκψ : 0 < κ * ψ)
    (hreg : (|k| + |κ|) ^ 2 < (c0 κ ψ - c0 k φ) ^ 2) :
    ∃ B : ℝ, ∀ x t : ℝ, |twoPeriodicWave k φ ξ₀ κ ψ η₀ x t| ≤ B := by
  obtain ⟨Br⟩ := twoPeriodic_branch_exists (ξ₀ := ξ₀) (η₀ := η₀) hkφ hκψ hreg
  have hδ : 0 < twoPerDelta Br := twoPerDelta_pos Br
  let K₁ : ℝ := (Br.a₁ + Br.a₂ + (Br.a₁ + Br.a₂)) / twoPerDelta Br
  refine ⟨|k + κ| + 2 * (|Br.c_pref| + K₁), fun x t ↦ ?_⟩
  have hP_d : HasDerivAt (fun y : ℝ ↦ twoPerP Br t (y : ℂ)) (twoPerP1 Br t (x : ℂ)) x :=
    (hasDerivAt_twoPerP Br t (x : ℂ)).comp_ofReal
  have hf'_d : HasDerivAt (fun y : ℝ ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ y t)
      ((I * (Br.c_pref : ℂ) * Br.pref t (x : ℂ)) * twoPerP Br t (x : ℂ) +
        Br.pref t (x : ℂ) * twoPerP1 Br t (x : ℂ)) x := by
    have hfun : (fun y : ℝ ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ y t) =
        fun y : ℝ ↦ Br.pref t (y : ℂ) * twoPerP Br t (y : ℂ) := by
      ext y; exact Br.hf'_eq t (y : ℂ)
    rw [hfun]; exact ((Br.hpref_deriv t (x : ℂ)).comp_ofReal).mul hP_d
  have hP_ge : twoPerDelta Br ≤ ‖twoPerP Br t (x : ℂ)‖ := twoPerP_norm_ge Br (by simp)
  have hP₁_le : ‖twoPerP1 Br t (x : ℂ)‖ ≤ Br.a₁ + Br.a₂ + (Br.a₁ + Br.a₂) := by
    have h := twoPerP1_norm_le Br (t := t) (u := x) le_rfl
    simpa using h
  have hP_ne : twoPerP Br t (x : ℂ) ≠ 0 := norm_pos_iff.mp (hδ.trans_le hP_ge)
  have hquot_eq : deriv (fun y ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ y t) x /
      twoPeriodicF' k φ ξ₀ κ ψ η₀ x t =
      I * (Br.c_pref : ℂ) + twoPerP1 Br t (x : ℂ) / twoPerP Br t (x : ℂ) := by
    rw [hf'_d.deriv, twoPeriodicF', Br.hf'_eq t (x : ℂ)]
    change (I * (Br.c_pref : ℂ) * Br.pref t (x : ℂ) * twoPerP Br t (x : ℂ) +
        Br.pref t (x : ℂ) * twoPerP1 Br t (x : ℂ)) /
      (Br.pref t (x : ℂ) * twoPerP Br t (x : ℂ)) =
      I * (Br.c_pref : ℂ) + twoPerP1 Br t (x : ℂ) / twoPerP Br t (x : ℂ)
    field_simp [Br.hpref_ne t (x : ℂ), hP_ne]
  let g : ℂ := I * (Br.c_pref : ℂ) + twoPerP1 Br t (x : ℂ) / twoPerP Br t (x : ℂ)
  have hwave_val : twoPeriodicWave k φ ξ₀ κ ψ η₀ x t = (k + κ) - 2 * g.im := by
    rw [twoPeriodicWave_def, hirotaWave_def, hirotaWaveC_def,
      twoPeriodicF_logDeriv_rel hkφ hκψ hreg x t, hquot_eq]
    change (I * (g - (I * ((k + κ : ℝ) : ℂ) + conj g))).re = (k + κ) - 2 * g.im
    simp [mul_re, sub_re, add_re, Complex.conj_im]; ring
  have hg_norm : ‖g‖ ≤ |Br.c_pref| + K₁ := by
    dsimp only [g, K₁]
    have ha12 : 0 ≤ Br.a₁ + Br.a₂ + (Br.a₁ + Br.a₂) := by linarith [Br.ha₁, Br.ha₂]
    calc ‖I * (Br.c_pref : ℂ) + twoPerP1 Br t (x : ℂ) / twoPerP Br t (x : ℂ)‖
        ≤ ‖I * (Br.c_pref : ℂ)‖ + ‖twoPerP1 Br t (x : ℂ) / twoPerP Br t (x : ℂ)‖ :=
            norm_add_le _ _
      _ = |Br.c_pref| + ‖twoPerP1 Br t (x : ℂ)‖ / ‖twoPerP Br t (x : ℂ)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_div]
      _ ≤ |Br.c_pref| + (Br.a₁ + Br.a₂ + (Br.a₁ + Br.a₂)) / twoPerDelta Br := by
          linarith [div_le_div₀ ha12 hP₁_le hδ hP_ge]
  have hg_im : |g.im| ≤ |Br.c_pref| + K₁ := (Complex.abs_im_le_norm g).trans hg_norm
  rw [hwave_val]
  calc |(k + κ) - 2 * g.im| ≤ |k + κ| + |2 * g.im| := abs_sub _ _
    _ = |k + κ| + 2 * |g.im| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ |k + κ| + 2 * (|Br.c_pref| + K₁) := by linarith

/-! ### 4. Hirota Bilinear Identity and Classical Benjamin–Ono Solution -/

private lemma c0_complex_eq {k φ : ℝ} (hφ : φ ≠ 0) :
    let p : ℂ := Complex.exp (φ : ℂ)
    p ≠ 0 ∧ p ^ 2 - 1 ≠ 0 ∧ (c0 k φ : ℂ) = (k : ℂ) * (p ^ 2 + 1) / (p ^ 2 - 1) := by
  intro p
  have hp_ne : p ≠ 0 := Complex.exp_ne_zero _
  have hsh_pos : Real.sinh φ ≠ 0 := Real.sinh_ne_zero.mpr hφ
  have hsh : (p - p⁻¹) / 2 = (Real.sinh φ : ℂ) := by
    dsimp only [p]; rw [← Complex.exp_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp, Real.sinh_eq]; push_cast; ring
  have hp2_ne : p ^ 2 - 1 ≠ 0 := by
    have hEq : p ^ 2 - 1 = 2 * p * (Real.sinh φ : ℂ) := by
      linear_combination 2 * p * hsh + mul_inv_cancel₀ hp_ne
    rw [hEq]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hp_ne) (Complex.ofReal_ne_zero.mpr hsh_pos)
  refine ⟨hp_ne, hp2_ne, ?_⟩
  have hr : c0 k φ * Real.sinh φ = k * Real.cosh φ := by
    rw [c0_def]; field_simp [hsh_pos]
  rw [Real.sinh_eq, Real.cosh_eq] at hr
  have hc : (c0 k φ : ℂ) * ((p - p⁻¹) / 2) = (k : ℂ) * ((p + p⁻¹) / 2) := by
    dsimp only [p]; rw [← Complex.exp_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp]; exact_mod_cast hr
  rw [eq_div_iff hp2_ne]
  linear_combination 2 * p * hc + ((k : ℂ) + (c0 k φ : ℂ)) * mul_inv_cancel₀ hp_ne

/-- Exact Hirota bilinear identity `IsHirotaBilinear` for `(twoPeriodicF, twoPeriodicF')`. -/
theorem twoPeriodicF_isHirotaBilinear {k φ ξ₀ κ ψ η₀ : ℝ}
    (hkφ : 0 < k * φ) (hκψ : 0 < κ * ψ)
    (hreg : (|k| + |κ|) ^ 2 < (c0 κ ψ - c0 k φ) ^ 2) :
    IsHirotaBilinear (twoPeriodicF k φ ξ₀ κ ψ η₀) (twoPeriodicF' k φ ξ₀ κ ψ η₀) := by
  have hφ_ne : φ ≠ 0 := fun h ↦ by simp [h] at hkφ
  have hψ_ne : ψ ≠ 0 := fun h ↦ by simp [h] at hκψ
  have hdt : ∀ σ x t, HasDerivAt (fun τ ↦ twoPerGen k φ ξ₀ κ ψ η₀ σ (x : ℂ) τ)
      (twoPerGenDt k φ ξ₀ κ ψ η₀ σ (x : ℂ) t) t :=
    fun σ x t ↦ hasDerivAt_twoPerGen_t k φ ξ₀ κ ψ η₀ σ (x : ℂ) t
  have hdx : ∀ σ (x t : ℝ), HasDerivAt (fun y : ℝ ↦ twoPerGen k φ ξ₀ κ ψ η₀ σ (y : ℂ) t)
      (twoPerGenDx k φ ξ₀ κ ψ η₀ σ (x : ℂ) t) x :=
    fun σ x t ↦ (hasDerivAt_twoPerGen_z k φ ξ₀ κ ψ η₀ σ (x : ℂ) t).comp_ofReal
  have hdxx : ∀ σ (x t : ℝ),
      HasDerivAt (deriv (fun y : ℝ ↦ twoPerGen k φ ξ₀ κ ψ η₀ σ (y : ℂ) t))
        (twoPerGenDxx k φ ξ₀ κ ψ η₀ σ (x : ℂ) t) x := by
    intro σ x t
    have hfun : deriv (fun y : ℝ ↦ twoPerGen k φ ξ₀ κ ψ η₀ σ (y : ℂ) t) =
        fun y : ℝ ↦ twoPerGenDx k φ ξ₀ κ ψ η₀ σ (y : ℂ) t :=
      funext fun y ↦ (hdx σ y t).deriv
    rw [hfun]; exact hasDerivAt_twoPerGenDx_x k φ ξ₀ κ ψ η₀ σ x t
  have hf_eq : ∀ x t, twoPeriodicF k φ ξ₀ κ ψ η₀ x t = twoPerGen k φ ξ₀ κ ψ η₀ 1 (x : ℂ) t :=
    fun x t ↦ (twoPerGen_one _ _ _ _ _ _ _ _).symm
  have hf'_eq : ∀ x t, twoPeriodicF' k φ ξ₀ κ ψ η₀ x t =
      twoPerGen k φ ξ₀ κ ψ η₀ (-1) (x : ℂ) t :=
    fun x t ↦ (twoPerGen_neg_one _ _ _ _ _ _ _ _).symm
  rw [isHirotaBilinear_def]
  refine ⟨fun x t ↦ by simp_rw [hf_eq]; exact (hdt 1 x t).differentiableAt,
    fun x t ↦ by simp_rw [hf'_eq]; exact (hdt (-1) x t).differentiableAt,
    fun x t ↦ by simp_rw [hf_eq]; exact (hdx 1 x t).differentiableAt,
    fun x t ↦ by simp_rw [hf'_eq]; exact (hdx (-1) x t).differentiableAt,
    fun x t ↦ by simp_rw [hf_eq]; exact (hdxx 1 x t).differentiableAt,
    fun x t ↦ by simp_rw [hf'_eq]; exact (hdxx (-1) x t).differentiableAt, ?_⟩
  intro x t
  simp_rw [hf_eq, hf'_eq, (hdt _ x t).deriv, (hdx _ x t).deriv, (hdxx _ x t).deriv]
  simp only [twoPerGen, twoPerGenDt, twoPerGenDx, twoPerGenDxx, twCoordC_ofReal,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul]
  let w₁ : ℂ := Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ))
  let w₂ : ℂ := Complex.exp (I * (κ : ℂ) * (twCoord (c0 κ ψ) η₀ x t : ℂ) - (ψ : ℂ))
  let p : ℂ := Complex.exp (φ : ℂ); let q : ℂ := Complex.exp (ψ : ℂ)
  let c₀ : ℂ := (c0 k φ : ℂ); let c : ℂ := (c0 κ ψ : ℂ)
  let α : ℂ := (twoPeriodicAlpha (c0 k φ) (c0 κ ψ) k κ : ℂ)
  obtain ⟨_, hp2_ne, hc₀_eq⟩ := c0_complex_eq (k := k) hφ_ne
  obtain ⟨_, hq2_ne, hc_eq⟩ := c0_complex_eq (k := κ) hψ_ne
  have hα_sq : α ^ 2 * ((c - c₀) ^ 2 - ((κ : ℂ) - (k : ℂ)) ^ 2) =
      (c - c₀) ^ 2 - ((κ : ℂ) + (k : ℂ)) ^ 2 := by
    have hr := twoPeriodicAlpha_sq_mul hreg; dsimp only [α, c, c₀]; exact_mod_cast hr
  have he1 : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) =
      w₁ * p ^ 2 := by
    dsimp only [w₁, p]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (I * (κ : ℂ) * (twCoord (c0 κ ψ) η₀ x t : ℂ) + (ψ : ℂ)) =
      w₂ * q ^ 2 := by
    dsimp only [w₂, q]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
  have he12 : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) +
      I * (κ : ℂ) * (twCoord (c0 κ ψ) η₀ x t : ℂ) + (φ : ℂ) + (ψ : ℂ)) =
      w₁ * w₂ * p ^ 2 * q ^ 2 := by
    dsimp only [w₁, w₂, p, q]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; ring
  have he12' : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) +
      I * (κ : ℂ) * (twCoord (c0 κ ψ) η₀ x t : ℂ) + -(φ : ℂ) + -(ψ : ℂ)) = w₁ * w₂ := by
    dsimp only [w₁, w₂]; rw [← Complex.exp_add]; congr 1; ring
  have he1' : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + -(φ : ℂ)) = w₁ := rfl
  have he2' : Complex.exp (I * (κ : ℂ) * (twCoord (c0 κ ψ) η₀ x t : ℂ) + -(ψ : ℂ)) = w₂ := rfl
  rw [he1, he1', he2, he2', he12, he12']
  push_cast
  have h_lin1 : (k : ℂ) * c₀ * (1 - p ^ 2) + (k : ℂ) ^ 2 * (1 + p ^ 2) = 0 := by
    dsimp only [c₀]; rw [hc₀_eq]; field_simp [hp2_ne]; ring
  have h_lin2 : (κ : ℂ) * c * (1 - q ^ 2) + (κ : ℂ) ^ 2 * (1 + q ^ 2) = 0 := by
    dsimp only [c]; rw [hc_eq]; field_simp [hq2_ne]; ring
  have h_cross1 : (k : ℂ) * c₀ * (q ^ 2 - p ^ 2) + (κ : ℂ) * c * (p ^ 2 - q ^ 2) +
      ((k : ℂ) - κ) ^ 2 * (p ^ 2 + q ^ 2) =
      ((c - c₀) ^ 2 - ((κ : ℂ) - k) ^ 2) * (p ^ 2 - 1) * (q ^ 2 - 1) / 2 := by
    dsimp only [c₀, c]; rw [hc₀_eq, hc_eq]; field_simp [hp2_ne, hq2_ne]; ring
  have h_cross2 : ((k : ℂ) * c₀ + κ * c) * (1 - p ^ 2 * q ^ 2) +
      ((k : ℂ) + κ) ^ 2 * (1 + p ^ 2 * q ^ 2) =
      -((c - c₀) ^ 2 - ((κ : ℂ) + k) ^ 2) * (p ^ 2 - 1) * (q ^ 2 - 1) / 2 := by
    dsimp only [c₀, c]; rw [hc₀_eq, hc_eq]; field_simp [hp2_ne, hq2_ne]; ring
  have h_cross : α ^ 2 * ((k : ℂ) * c₀ * (q ^ 2 - p ^ 2) + (κ : ℂ) * c * (p ^ 2 - q ^ 2) +
        ((k : ℂ) - κ) ^ 2 * (p ^ 2 + q ^ 2)) +
      (((k : ℂ) * c₀ + κ * c) * (1 - p ^ 2 * q ^ 2) +
        ((k : ℂ) + κ) ^ 2 * (1 + p ^ 2 * q ^ 2)) = 0 := by
    rw [h_cross1, h_cross2]; linear_combination ((p ^ 2 - 1) * (q ^ 2 - 1) / 2) * hα_sq
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  let S : ℂ := 1 + α * (w₁ * p ^ 2) + α * (w₂ * q ^ 2) + w₁ * w₂ * p ^ 2 * q ^ 2
  let D : ℂ := 1 + α * w₁ + α * w₂ + w₁ * w₂
  let R : ℂ := -I * ↑k * c₀ * α * (w₁ * p ^ 2) - I * ↑κ * c * α * (w₂ * q ^ 2) -
    I * (↑k * c₀ + ↑κ * c) * (w₁ * w₂ * p ^ 2 * q ^ 2)
  let R₂ : ℂ := -↑k ^ 2 * α * (w₁ * p ^ 2) - ↑κ ^ 2 * α * (w₂ * q ^ 2) -
    (↑k + ↑κ) ^ 2 * (w₁ * w₂ * p ^ 2 * q ^ 2)
  let L₁ : ℂ := I * ↑k * α * (w₁ * p ^ 2) + I * ↑κ * α * (w₂ * q ^ 2) +
    I * (↑k + ↑κ) * (w₁ * w₂ * p ^ 2 * q ^ 2)
  have h1 : I * ((-I * ↑k * c₀ * α * w₁ - I * ↑κ * c * α * w₂ -
      I * (↑k * c₀ + ↑κ * c) * (w₁ * w₂)) * S) =
      (↑k * c₀ * α * w₁ + ↑κ * c * α * w₂ + (↑k * c₀ + ↑κ * c) * (w₁ * w₂)) * S := by
    dsimp only [S]
    linear_combination -(↑k * c₀ * α * w₁ + ↑κ * c * α * w₂ +
      (↑k * c₀ + ↑κ * c) * (w₁ * w₂)) * S * hI2
  have h2 : I * (D * R) = D * (↑k * c₀ * α * (w₁ * p ^ 2) + ↑κ * c * α * (w₂ * q ^ 2) +
      (↑k * c₀ + ↑κ * c) * (w₁ * w₂ * p ^ 2 * q ^ 2)) := by
    dsimp only [D, R]
    linear_combination -D * (↑k * c₀ * α * (w₁ * p ^ 2) + ↑κ * c * α * (w₂ * q ^ 2) +
      (↑k * c₀ + ↑κ * c) * (w₁ * w₂ * p ^ 2 * q ^ 2)) * hI2
  have h3 : 2 * (I * ↑k * α * w₁ + I * ↑κ * α * w₂ + I * (↑k + ↑κ) * (w₁ * w₂)) * L₁ =
      -2 * (↑k * α * w₁ + ↑κ * α * w₂ + (↑k + ↑κ) * (w₁ * w₂)) *
        (↑k * α * (w₁ * p ^ 2) + ↑κ * α * (w₂ * q ^ 2) +
          (↑k + ↑κ) * (w₁ * w₂ * p ^ 2 * q ^ 2)) := by
    dsimp only [L₁]
    linear_combination 2 * (↑k * α * w₁ + ↑κ * α * w₂ + (↑k + ↑κ) * (w₁ * w₂)) *
      (↑k * α * (w₁ * p ^ 2) + ↑κ * α * (w₂ * q ^ 2) +
        (↑k + ↑κ) * (w₁ * w₂ * p ^ 2 * q ^ 2)) * hI2
  change I * ((-I * ↑k * c₀ * α * w₁ - I * ↑κ * c * α * w₂ -
        I * (↑k * c₀ + ↑κ * c) * (w₁ * w₂)) * S - D * R) =
    (-↑k ^ 2 * α * w₁ - ↑κ ^ 2 * α * w₂ - (↑k + ↑κ) ^ 2 * (w₁ * w₂)) * S -
      2 * (I * ↑k * α * w₁ + I * ↑κ * α * w₂ + I * (↑k + ↑κ) * (w₁ * w₂)) * L₁ + D * R₂
  rw [← sub_eq_zero, mul_sub, h1, h2, h3]
  dsimp only [S, D, R, R₂, L₁]
  linear_combination α * w₁ * h_lin1 + α * w₂ * h_lin2 +
    α * w₁ * w₂ ^ 2 * q ^ 2 * h_lin1 + α * w₁ ^ 2 * w₂ * p ^ 2 * h_lin2 + w₁ * w₂ * h_cross

private lemma twoPer_G2_decay {k φ ξ₀ κ ψ η₀ : ℝ} (Br : TwoPerBranch k φ ξ₀ κ ψ η₀) :
    let δ : ℝ := twoPerDelta Br
    let A₁ : ℝ := (Br.a₁ + Br.a₂ + (Br.a₁ + Br.a₂)) / δ
    let A₂ : ℝ := (Br.a₁ ^ 2 + Br.a₂ ^ 2 + (Br.a₁ + Br.a₂) ^ 2) / δ
    let A₃ : ℝ := (Br.a₁ ^ 3 + Br.a₂ ^ 3 + (Br.a₁ + Br.a₂) ^ 3) / δ
    let Ma : ℝ := max 1 (min Br.a₁ Br.a₂)⁻¹
    let C : ℝ := (A₃ + 3 * A₂ * A₁ + 2 * A₁ ^ 3) * Ma
    0 ≤ C ∧ ∀ t u y : ℝ, 0 ≤ y →
      ‖twoPerP3 Br t ((u : ℂ) + (y : ℂ) * I) / twoPerP Br t ((u : ℂ) + (y : ℂ) * I) -
        3 * (twoPerP2 Br t ((u : ℂ) + (y : ℂ) * I) / twoPerP Br t ((u : ℂ) + (y : ℂ) * I)) *
          (twoPerP1 Br t ((u : ℂ) + (y : ℂ) * I) / twoPerP Br t ((u : ℂ) + (y : ℂ) * I)) +
        2 * (twoPerP1 Br t ((u : ℂ) + (y : ℂ) * I) / twoPerP Br t ((u : ℂ) + (y : ℂ) * I)) ^ 3‖ ≤
          C / (1 + y) := by
  intro δ A₁ A₂ A₃ Ma C
  have ha1 : 0 ≤ Br.a₁ := Br.ha₁.le
  have ha2 : 0 ≤ Br.a₂ := Br.ha₂.le
  have hδ : 0 < δ := twoPerDelta_pos Br
  have ha_pos : 0 < min Br.a₁ Br.a₂ := lt_min Br.ha₁ Br.ha₂
  have hMa_pos : 0 < Ma := lt_max_of_lt_left zero_lt_one
  have hA₁_nonneg : 0 ≤ A₁ := div_nonneg (by linarith) hδ.le
  have hA₂_nonneg : 0 ≤ A₂ := div_nonneg (by positivity) hδ.le
  have hA₃_nonneg : 0 ≤ A₃ := div_nonneg (by positivity) hδ.le
  refine ⟨mul_nonneg (by positivity) hMa_pos.le, fun t u y hy ↦ ?_⟩
  let z : ℂ := (u : ℂ) + (y : ℂ) * I
  let a : ℝ := min Br.a₁ Br.a₂
  have hP_ge : δ ≤ ‖twoPerP Br t z‖ := twoPerP_norm_ge Br (by simp [z, hy])
  have hexp_pos : 0 ≤ Real.exp (-a * y) := (Real.exp_pos _).le
  have hexp_le1 : Real.exp (-a * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hP1_le : ‖twoPerP1 Br t z‖ ≤ (Br.a₁ + Br.a₂ + (Br.a₁ + Br.a₂)) * Real.exp (-a * y) :=
    twoPerP1_norm_le Br hy
  have hP2_le : ‖twoPerP2 Br t z‖ ≤
      (Br.a₁ ^ 2 + Br.a₂ ^ 2 + (Br.a₁ + Br.a₂) ^ 2) * Real.exp (-a * y) := by
    obtain ⟨h1, h2, h3⟩ := twoPerPk_bound Br 2 (t := t) (u := u) hy
    have htri : ‖-((Br.a₁ : ℂ) ^ 2) * (Br.α₀ : ℂ) * twoPerU1 Br t z -
        ((Br.a₂ : ℂ) ^ 2) * (Br.α₀ : ℂ) * twoPerU2 Br t z -
        ((Br.a₁ + Br.a₂ : ℝ) : ℂ) ^ 2 * (twoPerU1 Br t z * twoPerU2 Br t z)‖ ≤
        ‖-((Br.a₁ : ℂ) ^ 2) * (Br.α₀ : ℂ) * twoPerU1 Br t z‖ +
          ‖((Br.a₂ : ℂ) ^ 2) * (Br.α₀ : ℂ) * twoPerU2 Br t z‖ +
          ‖((Br.a₁ + Br.a₂ : ℝ) : ℂ) ^ 2 * (twoPerU1 Br t z * twoPerU2 Br t z)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hn : ‖-((Br.a₁ : ℂ) ^ 2) * (Br.α₀ : ℂ) * twoPerU1 Br t z‖ =
        ‖(Br.a₁ : ℂ) ^ 2 * (Br.α₀ : ℂ) * twoPerU1 Br t z‖ := by
      rw [neg_mul, neg_mul, norm_neg]
    dsimp only [twoPerP2]; rw [hn] at htri; dsimp only [z, a] at *; linarith
  have hP3_le : ‖twoPerP3 Br t z‖ ≤
      (Br.a₁ ^ 3 + Br.a₂ ^ 3 + (Br.a₁ + Br.a₂) ^ 3) * Real.exp (-a * y) := by
    obtain ⟨h1, h2, h3⟩ := twoPerPk_bound Br 3 (t := t) (u := u) hy
    have htri : ‖-I * (Br.a₁ : ℂ) ^ 3 * (Br.α₀ : ℂ) * twoPerU1 Br t z -
        I * (Br.a₂ : ℂ) ^ 3 * (Br.α₀ : ℂ) * twoPerU2 Br t z -
        I * ((Br.a₁ + Br.a₂ : ℝ) : ℂ) ^ 3 * (twoPerU1 Br t z * twoPerU2 Br t z)‖ ≤
        ‖-I * (Br.a₁ : ℂ) ^ 3 * (Br.α₀ : ℂ) * twoPerU1 Br t z‖ +
          ‖I * (Br.a₂ : ℂ) ^ 3 * (Br.α₀ : ℂ) * twoPerU2 Br t z‖ +
          ‖I * ((Br.a₁ + Br.a₂ : ℝ) : ℂ) ^ 3 * (twoPerU1 Br t z * twoPerU2 Br t z)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hn1 : ‖-I * (Br.a₁ : ℂ) ^ 3 * (Br.α₀ : ℂ) * twoPerU1 Br t z‖ =
        ‖(Br.a₁ : ℂ) ^ 3 * (Br.α₀ : ℂ) * twoPerU1 Br t z‖ := by
      simp only [neg_mul, norm_neg, mul_assoc, norm_mul, Complex.norm_I, one_mul]
    have hn2 : ‖I * (Br.a₂ : ℂ) ^ 3 * (Br.α₀ : ℂ) * twoPerU2 Br t z‖ =
        ‖(Br.a₂ : ℂ) ^ 3 * (Br.α₀ : ℂ) * twoPerU2 Br t z‖ := by
      simp only [mul_assoc, norm_mul, Complex.norm_I, one_mul]
    have hn3 : ‖I * ((Br.a₁ + Br.a₂ : ℝ) : ℂ) ^ 3 * (twoPerU1 Br t z * twoPerU2 Br t z)‖ =
        ‖((Br.a₁ + Br.a₂ : ℝ) : ℂ) ^ 3 * (twoPerU1 Br t z * twoPerU2 Br t z)‖ := by
      rw [mul_assoc, norm_mul, Complex.norm_I, one_mul]
    dsimp only [twoPerP3]; rw [hn1, hn2, hn3] at htri; dsimp only [z, a] at *; linarith
  have hgP_le_exp : ‖twoPerP1 Br t z / twoPerP Br t z‖ ≤ A₁ * Real.exp (-a * y) := by
    rw [norm_div]
    exact (div_le_div₀ (mul_nonneg (by linarith) hexp_pos)
      hP1_le hδ hP_ge).trans_eq (by dsimp only [A₁]; ring)
  have hgP_le_const : ‖twoPerP1 Br t z / twoPerP Br t z‖ ≤ A₁ :=
    hgP_le_exp.trans ((mul_le_mul_of_nonneg_left hexp_le1 hA₁_nonneg).trans_eq (mul_one _))
  have hP2P_le : ‖twoPerP2 Br t z / twoPerP Br t z‖ ≤ A₂ * Real.exp (-a * y) := by
    rw [norm_div]
    exact (div_le_div₀ (mul_nonneg (by positivity) hexp_pos) hP2_le hδ hP_ge).trans_eq
      (by dsimp only [A₂]; ring)
  have hP3P_le : ‖twoPerP3 Br t z / twoPerP Br t z‖ ≤ A₃ * Real.exp (-a * y) := by
    rw [norm_div]
    exact (div_le_div₀ (mul_nonneg (by positivity) hexp_pos) hP3_le hδ hP_ge).trans_eq
      (by dsimp only [A₃]; ring)
  have h_exp_bound : Real.exp (-a * y) ≤ Ma / (1 + y) := by
    have h_inv : Real.exp (-a * y) ≤ (1 + a * y)⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (a * y)])
    have h1 : 1 ≤ Ma := le_max_left 1 a⁻¹
    have h2 : 1 ≤ Ma * a :=
      (inv_mul_cancel₀ ha_pos.ne').symm.le.trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 a⁻¹) ha_pos.le)
    refine h_inv.trans ?_; rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let q₁ := twoPerP1 Br t z / twoPerP Br t z
  let q₂ := twoPerP2 Br t z / twoPerP Br t z
  let q₃ := twoPerP3 Br t z / twoPerP Br t z
  have hG2_tri : ‖q₃ - 3 * q₂ * q₁ + 2 * q₁ ^ 3‖ ≤ ‖q₃‖ + 3 * ‖q₂‖ * ‖q₁‖ + 2 * ‖q₁‖ ^ 3 := by
    calc ‖q₃ - 3 * q₂ * q₁ + 2 * q₁ ^ 3‖
        ≤ ‖q₃ - 3 * q₂ * q₁‖ + ‖2 * q₁ ^ 3‖ := norm_add_le _ _
      _ ≤ ‖q₃‖ + ‖3 * q₂ * q₁‖ + ‖2 * q₁ ^ 3‖ := add_le_add_left (norm_sub_le _ _) _
      _ = ‖q₃‖ + 3 * ‖q₂‖ * ‖q₁‖ + 2 * ‖q₁‖ ^ 3 := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat, norm_pow]
  have ht2 : 3 * ‖q₂‖ * ‖q₁‖ ≤ 3 * A₂ * A₁ * Real.exp (-a * y) := by
    calc 3 * ‖q₂‖ * ‖q₁‖ ≤ 3 * (A₂ * Real.exp (-a * y)) * A₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP2P_le (by positivity))
            hgP_le_const (norm_nonneg _) (by positivity)
      _ = 3 * A₂ * A₁ * Real.exp (-a * y) := by ring
  have ht3 : 2 * ‖q₁‖ ^ 3 ≤ 2 * A₁ ^ 3 * Real.exp (-a * y) := by
    have hsq : ‖q₁‖ ^ 2 ≤ A₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgP_le_const 2
    calc 2 * ‖q₁‖ ^ 3 = 2 * ‖q₁‖ ^ 2 * ‖q₁‖ := by ring
      _ ≤ 2 * A₁ ^ 2 * (A₁ * Real.exp (-a * y)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity))
            hgP_le_exp (norm_nonneg _) (by positivity)
      _ = 2 * A₁ ^ 3 * Real.exp (-a * y) := by ring
  calc ‖q₃ - 3 * q₂ * q₁ + 2 * q₁ ^ 3‖
      ≤ (A₃ + 3 * A₂ * A₁ + 2 * A₁ ^ 3) * Real.exp (-a * y) := by linarith
    _ ≤ (A₃ + 3 * A₂ * A₁ + 2 * A₁ ^ 3) * (Ma / (1 + y)) :=
        mul_le_mul_of_nonneg_left h_exp_bound (by positivity)
    _ = C / (1 + y) := by dsimp only [C]; ring

/-- Every 2-periodic wave `twoPeriodicWave k φ ξ₀ κ ψ η₀` with `0 < k * φ`, `0 < κ * ψ`, and
`(|k| + |κ|)^2 < (c0 κ ψ - c0 k φ)^2` is a classical real solution of the Benjamin–Ono equation. -/
theorem twoPeriodicWave_isBOSolution {k φ ξ₀ κ ψ η₀ : ℝ}
    (hkφ : 0 < k * φ) (hκψ : 0 < κ * ψ)
    (hreg : (|k| + |κ|) ^ 2 < (c0 κ ψ - c0 k φ) ^ 2) :
    IsBOSolution (twoPeriodicWave k φ ξ₀ κ ψ η₀) := by
  have hFun : twoPeriodicWave k φ ξ₀ κ ψ η₀ =
      hirotaWave (twoPeriodicF k φ ξ₀ κ ψ η₀) (twoPeriodicF' k φ ξ₀ κ ψ η₀) := rfl
  rw [hFun]
  obtain ⟨Br⟩ := twoPeriodic_branch_exists (ξ₀ := ξ₀) (η₀ := η₀) hkφ hκψ hreg
  let gP : ℝ → ℂ → ℂ := fun t z ↦ twoPerP1 Br t z / twoPerP Br t z
  let gC : ℝ → ℂ → ℂ := fun t z ↦ I * (Br.c_pref : ℂ) + gP t z
  let G₁ : ℝ → ℂ → ℂ := fun t z ↦ twoPerP2 Br t z / twoPerP Br t z - gP t z ^ 2
  let G₂ : ℝ → ℂ → ℂ := fun t z ↦ twoPerP3 Br t z / twoPerP Br t z -
    3 * (twoPerP2 Br t z / twoPerP Br t z) * gP t z + 2 * gP t z ^ 3
  let hC : ℝ → ℂ → ℂ := fun t z ↦ I * ((k + κ : ℝ) : ℂ) + conj (gC t (conj z))
  let H₁ : ℝ → ℂ → ℂ := fun t z ↦ conj (G₁ t (conj z))
  let H₂ : ℝ → ℂ → ℂ := fun t z ↦ conj (G₂ t (conj z))
  have hδ : 0 < twoPerDelta Br := twoPerDelta_pos Br
  have hP_ne : ∀ t z, 0 ≤ z.im → twoPerP Br t z ≠ 0 :=
    fun t z hz ↦ norm_pos_iff.mp (hδ.trans_le (twoPerP_norm_ge Br hz))
  have hgP_holo : ∀ t z, 0 ≤ z.im → HasDerivAt (gP t) (G₁ t z) z := fun t z hz ↦ by
    have hne := hP_ne t z hz
    convert (hasDerivAt_twoPerP1 Br t z).div (hasDerivAt_twoPerP Br t z) hne using 1
    dsimp only [G₁, gP]; field_simp [hne]
  have hgC_holo : ∀ t z, 0 ≤ z.im → HasDerivAt (gC t) (G₁ t z) z :=
    fun t z hz ↦ by simpa [gC] using (hgP_holo t z hz).const_add (I * (Br.c_pref : ℂ))
  have hG₁_holo : ∀ t z, 0 ≤ z.im → HasDerivAt (G₁ t) (G₂ t z) z := fun t z hz ↦ by
    have hne := hP_ne t z hz
    convert ((hasDerivAt_twoPerP2 Br t z).div (hasDerivAt_twoPerP Br t z) hne).sub
      ((hgP_holo t z hz).pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    dsimp only [G₂, G₁, gP]; field_simp [hne]; ring
  have hG₂_holo : ∀ t z, 0 ≤ z.im → DifferentiableAt ℂ (G₂ t) z := fun t z hz ↦ by
    have hne := hP_ne t z hz
    have h1 := (hasDerivAt_twoPerU1 Br t z).differentiableAt
    have h2 := (hasDerivAt_twoPerU2 Br t z).differentiableAt
    have hP3_diff : DifferentiableAt ℂ (twoPerP3 Br t) z :=
      ((h1.const_mul _).sub (h2.const_mul _)).sub ((h1.mul h2).const_mul _)
    exact ((hP3_diff.div (hasDerivAt_twoPerP Br t z).differentiableAt hne).sub
      ((((hasDerivAt_twoPerP2 Br t z).differentiableAt).div
        (hasDerivAt_twoPerP Br t z).differentiableAt hne |>.const_mul 3).mul
        (hgP_holo t z hz).differentiableAt)).add
      (((hgP_holo t z hz).differentiableAt.pow 3).const_mul 2)
  have hhC_holo : ∀ t z, z.im ≤ 0 → HasDerivAt (hC t) (H₁ t z) z := fun t z hz ↦ by
    have hz' : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    simpa [hC, H₁, Function.comp_def] using
      (hgC_holo t (conj z) hz').conj_conj.const_add (I * ((k + κ : ℝ) : ℂ))
  have hH₁_holo : ∀ t z, z.im ≤ 0 → HasDerivAt (H₁ t) (H₂ t z) z := fun t z hz ↦ by
    have hz' : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    simpa [Function.comp_def] using (hG₁_holo t (conj z) hz').conj_conj
  have hH₂_holo : ∀ t z, z.im ≤ 0 → DifferentiableAt ℂ (H₂ t) z := fun t z hz ↦ by
    have hz' : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    simpa [H₂, Function.comp_def] using
      (hG₂_holo t (conj z) hz').hasDerivAt.conj_conj.differentiableAt
  have hg_fun : ∀ t : ℝ,
      (fun y : ℝ ↦ deriv (fun z ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ z t) y /
        twoPeriodicF' k φ ξ₀ κ ψ η₀ y t) = fun y : ℝ ↦ gC t (y : ℂ) := fun t ↦ by
    ext y
    have hfun : (fun z : ℝ ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ z t) =
        (fun z : ℝ ↦ Br.pref t (z : ℂ)) * (fun z : ℝ ↦ twoPerP Br t (z : ℂ)) :=
      funext fun z ↦ Br.hf'_eq t (z : ℂ)
    have hf'd : HasDerivAt
        ((fun z : ℝ ↦ Br.pref t (z : ℂ)) * (fun z : ℝ ↦ twoPerP Br t (z : ℂ)))
        ((I * (Br.c_pref : ℂ) * Br.pref t (y : ℂ)) * twoPerP Br t (y : ℂ) +
          Br.pref t (y : ℂ) * twoPerP1 Br t (y : ℂ)) y :=
      ((Br.hpref_deriv t (y : ℂ)).comp_ofReal).mul
        ((hasDerivAt_twoPerP Br t (y : ℂ)).comp_ofReal)
    rw [hfun, hf'd.deriv, twoPeriodicF', Br.hf'_eq t (y : ℂ)]; dsimp only [gC, gP]
    have hpr : (I * (Br.c_pref : ℂ) * Br.pref t (y : ℂ) * twoPerP Br t (y : ℂ) +
        Br.pref t (y : ℂ) * twoPerP1 Br t (y : ℂ)) /
        (Br.pref t (y : ℂ) * twoPerP Br t (y : ℂ)) =
        I * (Br.c_pref : ℂ) + twoPerP1 Br t (y : ℂ) / twoPerP Br t (y : ℂ) := by
      have hp := Br.hpref_ne t (y : ℂ); have hP := hP_ne t (y : ℂ) (by simp)
      dsimp only [twoPerP] at hP ⊢; field_simp [hp, hP]
    exact hpr
  have hh_fun : ∀ t : ℝ,
      (fun y : ℝ ↦ deriv (fun z ↦ twoPeriodicF k φ ξ₀ κ ψ η₀ z t) y /
        twoPeriodicF k φ ξ₀ κ ψ η₀ y t) = fun y : ℝ ↦ hC t (y : ℂ) := fun t ↦ by
    ext y; rw [twoPeriodicF_logDeriv_rel hkφ hκψ hreg y t, congrFun (hg_fun t) y]
    dsimp only [hC]; rw [Complex.conj_ofReal]
  have hg1_deriv : ∀ x t : ℝ, HasDerivAt (fun y : ℝ ↦ gC t (y : ℂ)) (G₁ t (x : ℂ)) x :=
    fun x t ↦ (hgC_holo t (x : ℂ) (by simp)).comp_ofReal
  have hh1_deriv : ∀ x t : ℝ, HasDerivAt (fun y : ℝ ↦ hC t (y : ℂ)) (H₁ t (x : ℂ)) x :=
    fun x t ↦ (hhC_holo t (x : ℂ) (by simp)).comp_ofReal
  have hg2_deriv : ∀ x t : ℝ, HasDerivAt (deriv (fun y : ℝ ↦ gC t (y : ℂ))) (G₂ t (x : ℂ)) x :=
    fun x t ↦ by
      rw [show deriv (fun y : ℝ ↦ gC t (y : ℂ)) = fun y : ℝ ↦ G₁ t (y : ℂ) from
        funext fun y ↦ (hg1_deriv y t).deriv]
      exact (hG₁_holo t (x : ℂ) (by simp)).comp_ofReal
  have hh2_deriv : ∀ x t : ℝ, HasDerivAt (deriv (fun y : ℝ ↦ hC t (y : ℂ))) (H₂ t (x : ℂ)) x :=
    fun x t ↦ by
      rw [show deriv (fun y : ℝ ↦ hC t (y : ℂ)) = fun y : ℝ ↦ H₁ t (y : ℂ) from
        funext fun y ↦ (hh1_deriv y t).deriv]
      exact (hH₁_holo t (x : ℂ) (by simp)).comp_ofReal
  have hu_dt : ∀ x t : ℝ, HasDerivAt
      (fun τ ↦ hirotaWaveC (twoPeriodicF k φ ξ₀ κ ψ η₀) (twoPeriodicF' k φ ξ₀ κ ψ η₀) x τ)
      (I * deriv (fun y ↦ deriv (fun τ ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ y τ) t /
          twoPeriodicF' k φ ξ₀ κ ψ η₀ y t -
        deriv (fun τ ↦ twoPeriodicF k φ ξ₀ κ ψ η₀ y τ) t /
          twoPeriodicF k φ ξ₀ κ ψ η₀ y t) x) t := fun x t ↦ by
    have hf0 := twoPeriodicF_ne_zero (ξ₀ := ξ₀) (η₀ := η₀) hkφ hκψ hreg x t
    have hf'0 := twoPeriodicF'_ne_zero (ξ₀ := ξ₀) (η₀ := η₀) hkφ hκψ hreg x t
    have hf_dx : ∀ y τ : ℝ, HasDerivAt (fun w : ℝ ↦ twoPeriodicF k φ ξ₀ κ ψ η₀ w τ)
        (twoPerGenDx k φ ξ₀ κ ψ η₀ 1 (y : ℂ) τ) y := fun y τ ↦ by
      simpa only [twoPeriodicF, twoPerGen_one] using
        (hasDerivAt_twoPerGen_z k φ ξ₀ κ ψ η₀ 1 (y : ℂ) τ).comp_ofReal
    have hf'_dx : ∀ y τ : ℝ, HasDerivAt (fun w : ℝ ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ w τ)
        (twoPerGenDx k φ ξ₀ κ ψ η₀ (-1) (y : ℂ) τ) y := fun y τ ↦ by
      simpa only [twoPeriodicF', twoPerGen_neg_one] using
        (hasDerivAt_twoPerGen_z k φ ξ₀ κ ψ η₀ (-1) (y : ℂ) τ).comp_ofReal
    have hf_dt : ∀ y τ : ℝ, HasDerivAt (fun s : ℝ ↦ twoPeriodicF k φ ξ₀ κ ψ η₀ y s)
        (twoPerGenDt k φ ξ₀ κ ψ η₀ 1 (y : ℂ) τ) τ := fun y τ ↦ by
      simpa only [twoPeriodicF, twoPerGen_one] using
        hasDerivAt_twoPerGen_t k φ ξ₀ κ ψ η₀ 1 (y : ℂ) τ
    have hf'_dt : ∀ y τ : ℝ, HasDerivAt (fun s : ℝ ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ y s)
        (twoPerGenDt k φ ξ₀ κ ψ η₀ (-1) (y : ℂ) τ) τ := fun y τ ↦ by
      simpa only [twoPeriodicF', twoPerGen_neg_one] using
        hasDerivAt_twoPerGen_t k φ ξ₀ κ ψ η₀ (-1) (y : ℂ) τ
    have hu_fun : (fun τ : ℝ ↦ hirotaWaveC (twoPeriodicF k φ ξ₀ κ ψ η₀)
          (twoPeriodicF' k φ ξ₀ κ ψ η₀) x τ) =
        fun τ : ℝ ↦ I * (twoPerGenDx k φ ξ₀ κ ψ η₀ (-1) (x : ℂ) τ /
          twoPeriodicF' k φ ξ₀ κ ψ η₀ x τ -
          twoPerGenDx k φ ξ₀ κ ψ η₀ 1 (x : ℂ) τ / twoPeriodicF k φ ξ₀ κ ψ η₀ x τ) :=
      funext fun τ ↦ by rw [hirotaWaveC_def, (hf'_dx x τ).deriv, (hf_dx x τ).deriv]
    have hqt_fun : (fun y : ℝ ↦ deriv (fun τ ↦ twoPeriodicF' k φ ξ₀ κ ψ η₀ y τ) t /
          twoPeriodicF' k φ ξ₀ κ ψ η₀ y t -
        deriv (fun τ ↦ twoPeriodicF k φ ξ₀ κ ψ η₀ y τ) t /
          twoPeriodicF k φ ξ₀ κ ψ η₀ y t) =
        fun y : ℝ ↦ twoPerGenDt k φ ξ₀ κ ψ η₀ (-1) (y : ℂ) t / twoPeriodicF' k φ ξ₀ κ ψ η₀ y t -
          twoPerGenDt k φ ξ₀ κ ψ η₀ 1 (y : ℂ) t / twoPeriodicF k φ ξ₀ κ ψ η₀ y t :=
      funext fun y ↦ by rw [(hf'_dt y t).deriv, (hf_dt y t).deriv]
    have hqt_dx : HasDerivAt
        (fun y : ℝ ↦ twoPerGenDt k φ ξ₀ κ ψ η₀ (-1) (y : ℂ) t / twoPeriodicF' k φ ξ₀ κ ψ η₀ y t -
          twoPerGenDt k φ ξ₀ κ ψ η₀ 1 (y : ℂ) t / twoPeriodicF k φ ξ₀ κ ψ η₀ y t) _ x :=
      ((hasDerivAt_twoPerGenDt_x k φ ξ₀ κ ψ η₀ (-1) x t).div (hf'_dx x t) hf'0).sub
        ((hasDerivAt_twoPerGenDt_x k φ ξ₀ κ ψ η₀ 1 x t).div (hf_dx x t) hf0)
    rw [hqt_fun, hqt_dx.deriv, hu_fun]
    refine ((((hasDerivAt_twoPerGenDx_t k φ ξ₀ κ ψ η₀ (-1) x t).div (hf'_dt x t) hf'0).sub
      ((hasDerivAt_twoPerGenDx_t k φ ξ₀ κ ψ η₀ 1 x t).div (hf_dt x t) hf0)).const_mul
        I).congr_deriv (by ring)
  obtain ⟨hC_nonneg, hG₂_decay⟩ := twoPer_G2_decay Br
  refine isBOSolution_of_hirotaBilinear
    (twoPeriodicF_isHirotaBilinear hkφ hκψ hreg)
    (twoPeriodicF_ne_zero hkφ hκψ hreg) (twoPeriodicF'_ne_zero hkφ hκψ hreg)
    (fun x t ↦ by rw [hg_fun t]; exact (hg1_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hh_fun t]; exact (hh1_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hg_fun t]; exact (hg2_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hh_fun t]; exact (hh2_deriv x t).differentiableAt)
    (fun x t ↦ ?_) (fun x t ↦ ?_) hu_dt G₂ H₂ (fun _ ↦ _)
    (fun x t ↦ ?_) (fun x t ↦ ?_)
    hG₂_holo hH₂_holo (fun _ ↦ hC_nonneg) hG₂_decay ?_
    (fun x t ↦ twoPeriodic_hirotaWaveC_im_eq_zero (twoPeriodicF_ne_zero hkφ hκψ hreg x t))
  · rw [hg_fun t, show deriv (deriv (fun y : ℝ ↦ gC t (y : ℂ))) = fun y : ℝ ↦ G₂ t (y : ℂ) from
      funext fun y ↦ (hg2_deriv y t).deriv]
    exact (hG₂_holo t (x : ℂ) (by simp)).hasDerivAt.comp_ofReal.differentiableAt
  · rw [hh_fun t, show deriv (deriv (fun y : ℝ ↦ hC t (y : ℂ))) = fun y : ℝ ↦ H₂ t (y : ℂ) from
      funext fun y ↦ (hh2_deriv y t).deriv]
    exact (hH₂_holo t (x : ℂ) (by simp)).hasDerivAt.comp_ofReal.differentiableAt
  · rw [hg_fun t, (hg2_deriv x t).deriv]
  · rw [hh_fun t, (hh2_deriv x t).deriv]
  · intro t u y hy; dsimp only [H₂]
    have hcz : conj ((u : ℂ) - (y : ℂ) * I) = (u : ℂ) + (y : ℂ) * I := by
      simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hcz, Complex.norm_conj]; exact hG₂_decay t u y hy

end Papers.arxiv_2312_10268

end
