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

public import Papers.arxiv_2312_10268.SingleBreather
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hirota Bilinear Identity and Benjamin–Ono PDE Proof for Single Breathers

This module proves that the single bright and dark breather solutions `singleBreather` (Eq. (4))
satisfy the Hirota bilinear equation `IsHirotaBilinear` (Eq. (10)) and are classical real
solutions `IsBOSolution` of the Benjamin–Ono equation (Eq. (1)), from Jinbing Chen and Dmitry E.
Pelinovsky, *Bright and dark breathers of the Benjamin–Ono equation on the traveling periodic
background* (`arXiv:2312.10268v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_10268.singleBreatherDen_eq_normSq_singleBreatherF`: exact norm-square
  identity relating `singleBreatherDen` to `Complex.normSq (singleBreatherF ...)`.
- `Papers.arxiv_2312_10268.singleBreather_eq_hirotaWave` and
  `Papers.arxiv_2312_10268.singleBreather_eq_hirotaWave_real`: exact equivalence between
  Eq. (4) and Eq. (9) applied to `(singleBreatherF, singleBreatherF')`.
- `Papers.arxiv_2312_10268.singleBreatherF_isHirotaBilinear`: exact Hirota bilinear identity
  for `(singleBreatherF, singleBreatherF')`.
- `Papers.arxiv_2312_10268.singleBreather_isBOSolution`,
  `Papers.arxiv_2312_10268.IsBrightBreatherSpeed.isBOSolution`, and
  `Papers.arxiv_2312_10268.IsDarkBreatherSpeed.isBOSolution`: classical Benjamin–Ono PDE
  verification for all admissible single bright and dark breathers.

## Source correspondence

- `BObreathersRev.tex`, lines 123–142 (Eqs. (4)–(6)), lines
  239–249 (Eqs. (9)–(10)), and lines 287–296 (Eqs. (14a)–(14b)).

## Formalization Notes

None in this module (the zero-locus formula on line 306 is treated in `SingleBreatherZeros.lean`).
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real
open scoped ComplexConjugate

private noncomputable def sbW (k φ ξ₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (σ : ℂ) * (φ : ℂ))

private noncomputable def sbA (k φ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (breatherBeta (c0 k φ) c k : ℂ) + (σ : ℂ) + I * (c : ℂ) * twCoordC c η₀ z t

private noncomputable def sbGen (k φ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (breatherBeta (c0 k φ) c k : ℂ) * (1 - sbW k φ ξ₀ σ z t) -
    ((σ : ℂ) + I * (c : ℂ) * twCoordC c η₀ z t) * (1 + sbW k φ ξ₀ σ z t)

private noncomputable def sbGenDz (k φ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  -I * (c : ℂ) - I * ((c : ℂ) + (k : ℂ) * sbA k φ c η₀ σ z t) * sbW k φ ξ₀ σ z t

private noncomputable def sbGenDt (k φ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  I * (c : ℂ) ^ 2 +
    I * ((c : ℂ) ^ 2 + (k : ℂ) * (c0 k φ : ℂ) * sbA k φ c η₀ σ z t) * sbW k φ ξ₀ σ z t

private noncomputable def sbGenDzz (k φ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (k : ℂ) * (2 * (c : ℂ) + (k : ℂ) * sbA k φ c η₀ σ z t) * sbW k φ ξ₀ σ z t

private noncomputable def sbGenDzzz (k φ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  I * (k : ℂ) ^ 2 * (3 * (c : ℂ) + (k : ℂ) * sbA k φ c η₀ σ z t) * sbW k φ ξ₀ σ z t

private noncomputable def sbGenDzt (k φ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  -(k : ℂ) * ((c : ℂ) ^ 2 + (c : ℂ) * (c0 k φ : ℂ) +
    (k : ℂ) * (c0 k φ : ℂ) * sbA k φ c η₀ σ z t) * sbW k φ ξ₀ σ z t

private lemma sbGen_one (k φ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    sbGen k φ ξ₀ c η₀ 1 z t = singleBreatherFC k φ ξ₀ c η₀ z t := by
  simp only [sbGen, sbW, singleBreatherFC_def, Complex.ofReal_one, one_mul]

private lemma sbGen_neg_one (k φ ξ₀ c η₀ : ℝ) (z : ℂ) (t : ℝ) :
    sbGen k φ ξ₀ c η₀ (-1) z t = singleBreatherF'C k φ ξ₀ c η₀ z t := by
  simp only [sbGen, sbW, singleBreatherF'C_def, Complex.ofReal_neg, Complex.ofReal_one]
  ring_nf

private lemma hasDerivAt_sbW_z (k φ ξ₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ sbW k φ ξ₀ σ w t) (I * (k : ℂ) * sbW k φ ξ₀ σ z t) z := by
  have h1 := ((hasDerivAt_twCoordC_z (c0 k φ) ξ₀ z t).const_mul (I * (k : ℂ))).add_const
    ((σ : ℂ) * (φ : ℂ))
  simpa [sbW, mul_one, mul_comm] using h1.cexp

private lemma hasDerivAt_sbW_t (k φ ξ₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ sbW k φ ξ₀ σ z τ)
      (-I * (k : ℂ) * (c0 k φ : ℂ) * sbW k φ ξ₀ σ z t) t := by
  have h1 := ((hasDerivAt_twCoordC_t (c0 k φ) ξ₀ z t).const_mul (I * (k : ℂ))).add_const
    ((σ : ℂ) * (φ : ℂ))
  refine h1.cexp.congr_deriv ?_
  dsimp only [sbW]; ring

private lemma hasDerivAt_sbA_z (k φ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ sbA k φ c η₀ σ w t) (I * (c : ℂ)) z := by
  rw [funext fun w ↦ show sbA k φ c η₀ σ w t =
    (breatherBeta (c0 k φ) c k : ℂ) + (σ : ℂ) + I * (c : ℂ) * twCoordC c η₀ w t from rfl]
  have h1 := ((hasDerivAt_twCoordC_z c η₀ z t).const_mul (I * (c : ℂ))).const_add
    ((breatherBeta (c0 k φ) c k : ℂ) + (σ : ℂ))
  refine h1.congr_deriv ?_; ring

private lemma hasDerivAt_sbA_t (k φ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ sbA k φ c η₀ σ z τ) (-I * (c : ℂ) ^ 2) t := by
  rw [funext fun τ ↦ show sbA k φ c η₀ σ z τ =
    (breatherBeta (c0 k φ) c k : ℂ) + (σ : ℂ) + I * (c : ℂ) * twCoordC c η₀ z τ from rfl]
  have h1 := ((hasDerivAt_twCoordC_t c η₀ z t).const_mul (I * (c : ℂ))).const_add
    ((breatherBeta (c0 k φ) c k : ℂ) + (σ : ℂ))
  refine h1.congr_deriv ?_; ring

private lemma hasDerivAt_sbGen_z (k φ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ sbGen k φ ξ₀ c η₀ σ w t) (sbGenDz k φ ξ₀ c η₀ σ z t) z := by
  have hlin := ((hasDerivAt_twCoordC_z c η₀ z t).const_mul (I * (c : ℂ))).const_add (σ : ℂ)
  have hw := hasDerivAt_sbW_z k φ ξ₀ σ z t
  have h1 := ((hw.const_sub 1).const_mul (breatherBeta (c0 k φ) c k : ℂ)).sub
    (hlin.mul (hw.const_add 1))
  refine h1.congr_deriv ?_
  simp only [sbGenDz, sbA]; ring

private lemma hasDerivAt_sbGen_t (k φ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ sbGen k φ ξ₀ c η₀ σ z τ) (sbGenDt k φ ξ₀ c η₀ σ z t) t := by
  have hlin := ((hasDerivAt_twCoordC_t c η₀ z t).const_mul (I * (c : ℂ))).const_add (σ : ℂ)
  have hw := hasDerivAt_sbW_t k φ ξ₀ σ z t
  have h1 := ((hw.const_sub 1).const_mul (breatherBeta (c0 k φ) c k : ℂ)).sub
    (hlin.mul (hw.const_add 1))
  refine h1.congr_deriv ?_
  simp only [sbGenDt, sbA]; ring

private lemma hasDerivAt_sbGenDz_z (k φ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ sbGenDz k φ ξ₀ c η₀ σ w t) (sbGenDzz k φ ξ₀ c η₀ σ z t) z := by
  have hlin := (((hasDerivAt_sbA_z k φ c η₀ σ z t).const_mul (k : ℂ)).const_add
    (c : ℂ)).const_mul I
  have h1 := (hlin.mul (hasDerivAt_sbW_z k φ ξ₀ σ z t)).const_sub (-I * (c : ℂ))
  refine h1.congr_deriv ?_
  dsimp only [sbGenDzz]
  have hI : (I : ℂ) ^ 2 = -1 := I_sq
  linear_combination -(k : ℂ) * (2 * (c : ℂ) + (k : ℂ) * sbA k φ c η₀ σ z t) *
    sbW k φ ξ₀ σ z t * hI

private lemma hasDerivAt_sbGenDzz_z (k φ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ sbGenDzz k φ ξ₀ c η₀ σ w t) (sbGenDzzz k φ ξ₀ c η₀ σ z t) z := by
  have hlin := (((hasDerivAt_sbA_z k φ c η₀ σ z t).const_mul (k : ℂ)).const_add
    (2 * (c : ℂ))).const_mul (k : ℂ)
  refine (hlin.mul (hasDerivAt_sbW_z k φ ξ₀ σ z t)).congr_deriv ?_
  dsimp only [sbGenDzzz]; ring

private lemma hasDerivAt_sbGenDz_t (k φ ξ₀ c η₀ σ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ sbGenDz k φ ξ₀ c η₀ σ z τ) (sbGenDzt k φ ξ₀ c η₀ σ z t) t := by
  have hlin := (((hasDerivAt_sbA_t k φ c η₀ σ z t).const_mul (k : ℂ)).const_add
    (c : ℂ)).const_mul I
  have h1 := (hlin.mul (hasDerivAt_sbW_t k φ ξ₀ σ z t)).const_sub (-I * (c : ℂ))
  refine h1.congr_deriv ?_
  dsimp only [sbGenDzt]
  have hI : (I : ℂ) ^ 2 = -1 := I_sq
  linear_combination (k : ℂ) * ((c : ℂ) ^ 2 + (c : ℂ) * (c0 k φ : ℂ) +
    (k : ℂ) * (c0 k φ : ℂ) * sbA k φ c η₀ σ z t) * sbW k φ ξ₀ σ z t * hI

private lemma hasDerivAt_sbGenDt_x (k φ ξ₀ c η₀ σ x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ sbGenDt k φ ξ₀ c η₀ σ (y : ℂ) t)
      (sbGenDzt k φ ξ₀ c η₀ σ (x : ℂ) t) x := by
  have hlin := (((hasDerivAt_sbA_z k φ c η₀ σ (x : ℂ) t).comp_ofReal.const_mul
    ((k : ℂ) * (c0 k φ : ℂ))).const_add ((c : ℂ) ^ 2)).const_mul I
  have h1 := (hlin.mul (hasDerivAt_sbW_z k φ ξ₀ σ (x : ℂ) t).comp_ofReal).const_add
    (I * (c : ℂ) ^ 2)
  refine h1.congr_deriv ?_
  dsimp only [sbGenDzt]
  have hI : (I : ℂ) ^ 2 = -1 := I_sq
  linear_combination (k : ℂ) * ((c : ℂ) ^ 2 + (c : ℂ) * (c0 k φ : ℂ) +
    (k : ℂ) * (c0 k φ : ℂ) * sbA k φ c η₀ σ (x : ℂ) t) * sbW k φ ξ₀ σ (x : ℂ) t * hI

private theorem cexp_ik_add_real (θ φ : ℝ) :
    Complex.exp (I * (θ : ℂ) + (φ : ℂ)) =
      (Real.exp φ : ℂ) * ((Real.cos θ : ℂ) + I * (Real.sin θ : ℂ)) := by
  have h1 : I * (θ : ℂ) + (φ : ℂ) = (φ : ℂ) + (θ : ℂ) * I := by ring
  rw [h1, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- Exact norm-square identity `singleBreatherDen = exp(-φ) * normSq(singleBreatherF) / 2`. -/
theorem singleBreatherDen_eq_normSq_singleBreatherF (k φ ξ₀ c η₀ x t : ℝ) :
    singleBreatherDen k φ ξ₀ c η₀ x t =
      Real.exp (-φ) * Complex.normSq (singleBreatherF k φ ξ₀ c η₀ x t) / 2 := by
  rw [singleBreatherDen_def, singleBreatherF_def, singleBreatherFC_def, twCoordC_ofReal,
    twCoordC_ofReal]
  let θ : ℝ := k * twCoord (c0 k φ) ξ₀ x t
  let η : ℝ := twCoord c η₀ x t
  let β : ℝ := breatherBeta (c0 k φ) c k
  have hexp : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) =
      (Real.exp φ : ℂ) * ((Real.cos θ : ℂ) + I * (Real.sin θ : ℂ)) := by
    rw [show I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) = I * (θ : ℂ) by
      dsimp only [θ]; push_cast; ring]
    exact cexp_ik_add_real θ φ
  rw [hexp, Complex.normSq_apply]
  simp only [mul_re, mul_im, add_re, add_im, sub_re, sub_im, one_re, one_im,
    Complex.ofReal_re, Complex.ofReal_im, I_re, I_im]
  have hch : Real.cosh φ = (Real.exp φ + (Real.exp φ)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  have hsh : Real.sinh φ = (Real.exp φ - (Real.exp φ)⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hep_ne : Real.exp φ ≠ 0 := (Real.exp_pos φ).ne'
  rw [hch, hsh, Real.exp_neg]
  field_simp [hep_ne]
  dsimp only [θ, η, β] at hsc ⊢
  linear_combination
    -((β + 1) ^ 2 + c ^ 2 * (twCoord c η₀ x t) ^ 2) * Real.exp φ ^ 2 * hsc

/-- Hirota representation of `singleBreather`: `hirotaWaveC singleBreatherF singleBreatherF'`
equals `(singleBreather : ℂ)` everywhere on `ℝ × ℝ`. -/
theorem singleBreather_eq_hirotaWave {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) (x t : ℝ) :
    hirotaWaveC (singleBreatherF k φ ξ₀ c η₀) (singleBreatherF' k φ ξ₀ c η₀) x t =
      (singleBreather k φ ξ₀ c η₀ x t : ℂ) := by
  let cfac : ℝ → ℂ := fun τ ↦
    -Complex.exp (-(φ : ℂ) - I * (k : ℂ) * ((c0 k φ * τ + ξ₀ : ℝ) : ℂ))
  have hf0 := singleBreatherF_ne_zero (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg x t
  have hfx : HasDerivAt (fun y ↦ singleBreatherF k φ ξ₀ c η₀ y t)
      (sbGenDz k φ ξ₀ c η₀ 1 (x : ℂ) t) x := by
    have hfun : (fun y ↦ singleBreatherF k φ ξ₀ c η₀ y t) =
        fun y : ℝ ↦ sbGen k φ ξ₀ c η₀ 1 (y : ℂ) t := by
      ext y; rw [singleBreatherF_def, sbGen_one]
    rw [hfun]; exact (hasDerivAt_sbGen_z k φ ξ₀ c η₀ 1 (x : ℂ) t).comp_ofReal
  have hconj := hirotaWaveC_eq_of_conj_factor (c := cfac) (k := k)
    hfx.differentiableAt hf0 (neg_ne_zero.mpr (Complex.exp_ne_zero _))
    (fun y ↦ singleBreatherF'_eq_conj k φ ξ₀ c η₀ y t)
  rw [hconj, singleBreather_def]
  congr 1
  rw [hfx.deriv]
  let fval := singleBreatherF k φ ξ₀ c η₀ x t
  let fx := sbGenDz k φ ξ₀ c η₀ 1 (x : ℂ) t
  have hnsq_pos : 0 < Complex.normSq fval := Complex.normSq_pos.mpr hf0
  have hdiv_im : (fx / fval).im = (fx * conj fval).im / Complex.normSq fval := by
    have hmc : fval * conj fval = (Complex.normSq fval : ℂ) := Complex.mul_conj fval
    have hconj_ne : conj fval ≠ 0 := star_ne_zero.mpr hf0
    have hmul : fx / fval = (fx * conj fval) * ((Complex.normSq fval)⁻¹ : ℝ) := by
      calc fx / fval = (fx * conj fval) / (fval * conj fval) := by
            field_simp [hf0, hconj_ne]
        _ = (fx * conj fval) * (Complex.normSq fval : ℂ)⁻¹ := by rw [hmc, div_eq_mul_inv]
        _ = (fx * conj fval) * ((Complex.normSq fval)⁻¹ : ℝ) := by rw [Complex.ofReal_inv]
    rw [hmul, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]; ring
  change -k + 2 * (fx / fval).im =
    singleBreatherNum k φ ξ₀ c η₀ x t / singleBreatherDen k φ ξ₀ c η₀ x t
  rw [hdiv_im, singleBreatherDen_eq_normSq_singleBreatherF]
  have hnum_eq :
      Real.exp (-φ) * (-k * Complex.normSq fval + 2 * (fx * conj fval).im) / 2 =
        singleBreatherNum k φ ξ₀ c η₀ x t := by
    dsimp only [fval, fx]
    rw [singleBreatherNum_def, singleBreatherF_def, singleBreatherFC_def, sbGenDz, sbA, sbW,
      twCoordC_ofReal, twCoordC_ofReal]
    let θ : ℝ := k * twCoord (c0 k φ) ξ₀ x t
    let η : ℝ := twCoord c η₀ x t
    let β : ℝ := breatherBeta (c0 k φ) c k
    have hexp : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) +
        ((1 : ℝ) : ℂ) * (φ : ℂ)) =
        (Real.exp φ : ℂ) * ((Real.cos θ : ℂ) + I * (Real.sin θ : ℂ)) := by
      rw [Complex.ofReal_one, one_mul, show I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) =
        I * (θ : ℂ) by dsimp only [θ]; push_cast; ring]
      exact cexp_ik_add_real θ φ
    have hexp' : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) =
        (Real.exp φ : ℂ) * ((Real.cos θ : ℂ) + I * (Real.sin θ : ℂ)) := by
      simpa using hexp
    rw [hexp, hexp', Complex.normSq_apply]
    simp only [Complex.ofReal_one, map_sub, map_add, map_mul, map_one, Complex.conj_ofReal,
      Complex.conj_I, mul_re, mul_im, add_re, add_im, sub_re, sub_im, neg_re, neg_im,
      one_re, one_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im]
    have hch : Real.cosh φ = (Real.exp φ + (Real.exp φ)⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
    have hsh : Real.sinh φ = (Real.exp φ - (Real.exp φ)⁻¹) / 2 := by
      rw [Real.sinh_eq, Real.exp_neg]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hep_ne : Real.exp φ ≠ 0 := (Real.exp_pos φ).ne'
    rw [hch, hsh, Real.exp_neg]
    field_simp [hep_ne]
    dsimp only [θ, η, β] at hsc ⊢
    linear_combination
      (k * ((β + 1) ^ 2 + c ^ 2 * (twCoord c η₀ x t) ^ 2) + 2 * c * (β + 1)) *
        Real.exp φ ^ 2 * hsc
  rw [← hnum_eq]
  have hexp_ne : Real.exp (-φ) ≠ 0 := (Real.exp_pos (-φ)).ne'
  have hnsq_ne : Complex.normSq fval ≠ 0 := hnsq_pos.ne'
  dsimp only [fval] at hnsq_ne ⊢
  field_simp [hexp_ne, hnsq_ne]

theorem singleBreather_eq_hirotaWave_real {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) (x t : ℝ) :
    hirotaWave (singleBreatherF k φ ξ₀ c η₀) (singleBreatherF' k φ ξ₀ c η₀) x t =
      singleBreather k φ ξ₀ c η₀ x t := by
  rw [hirotaWave_def, singleBreather_eq_hirotaWave hk hφ hc hreg x t, ofReal_re]

/-- The single breather Hirota pair `(singleBreatherF, singleBreatherF')` satisfies the exact
Hirota bilinear equation `IsHirotaBilinear`. -/
theorem singleBreatherF_isHirotaBilinear {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hreg : k < |c - c0 k φ|) :
    IsHirotaBilinear (singleBreatherF k φ ξ₀ c η₀) (singleBreatherF' k φ ξ₀ c η₀) := by
  have hdt : ∀ σ x t, HasDerivAt (fun τ ↦ sbGen k φ ξ₀ c η₀ σ (x : ℂ) τ)
      (sbGenDt k φ ξ₀ c η₀ σ (x : ℂ) t) t :=
    fun σ x t ↦ hasDerivAt_sbGen_t k φ ξ₀ c η₀ σ (x : ℂ) t
  have hdx : ∀ σ (x t : ℝ), HasDerivAt (fun y : ℝ ↦ sbGen k φ ξ₀ c η₀ σ (y : ℂ) t)
      (sbGenDz k φ ξ₀ c η₀ σ (x : ℂ) t) x :=
    fun σ x t ↦ (hasDerivAt_sbGen_z k φ ξ₀ c η₀ σ (x : ℂ) t).comp_ofReal
  have hdxx : ∀ σ (x t : ℝ), HasDerivAt (deriv (fun y : ℝ ↦ sbGen k φ ξ₀ c η₀ σ (y : ℂ) t))
      (sbGenDzz k φ ξ₀ c η₀ σ (x : ℂ) t) x := by
    intro σ x t
    have hfun : deriv (fun y : ℝ ↦ sbGen k φ ξ₀ c η₀ σ (y : ℂ) t) =
        fun y : ℝ ↦ sbGenDz k φ ξ₀ c η₀ σ (y : ℂ) t :=
      funext fun y ↦ (hdx σ y t).deriv
    rw [hfun]; exact (hasDerivAt_sbGenDz_z k φ ξ₀ c η₀ σ (x : ℂ) t).comp_ofReal
  have hf_eq : ∀ x t, singleBreatherF k φ ξ₀ c η₀ x t = sbGen k φ ξ₀ c η₀ 1 (x : ℂ) t :=
    fun x t ↦ (sbGen_one k φ ξ₀ c η₀ (x : ℂ) t).symm
  have hf'_eq : ∀ x t, singleBreatherF' k φ ξ₀ c η₀ x t = sbGen k φ ξ₀ c η₀ (-1) (x : ℂ) t :=
    fun x t ↦ (sbGen_neg_one k φ ξ₀ c η₀ (x : ℂ) t).symm
  rw [isHirotaBilinear_def]
  refine ⟨fun x t ↦ by simp_rw [hf_eq]; exact (hdt 1 x t).differentiableAt,
    fun x t ↦ by simp_rw [hf'_eq]; exact (hdt (-1) x t).differentiableAt,
    fun x t ↦ by simp_rw [hf_eq]; exact (hdx 1 x t).differentiableAt,
    fun x t ↦ by simp_rw [hf'_eq]; exact (hdx (-1) x t).differentiableAt,
    fun x t ↦ by simp_rw [hf_eq]; exact (hdxx 1 x t).differentiableAt,
    fun x t ↦ by simp_rw [hf'_eq]; exact (hdxx (-1) x t).differentiableAt, ?_⟩
  intro x t
  simp_rw [hf_eq, hf'_eq, (hdt _ x t).deriv, (hdx _ x t).deriv, (hdxx _ x t).deriv]
  simp only [sbGen, sbGenDt, sbGenDz, sbGenDzz, sbA, sbW, twCoordC_ofReal,
    Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul]
  let Em : ℂ := Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ))
  let p : ℂ := Complex.exp (φ : ℂ)
  have hp_ne : p ≠ 0 := Complex.exp_ne_zero _
  have h1 : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + (φ : ℂ)) =
      Em * p ^ 2 := by
    dsimp only [Em, p]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) + -(φ : ℂ)) = Em := by
    rfl
  rw [h1, h2]
  have hD_pos : 0 < (c - c0 k φ) ^ 2 - k ^ 2 := by
    have hsq : k ^ 2 < |c - c0 k φ| ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hk, abs_abs])
    rw [sq_abs] at hsq; linarith
  have hcoth : (c0 k φ : ℂ) * (p ^ 2 - 1) - (k : ℂ) * (p ^ 2 + 1) = 0 := by
    have hc0_real := c0_mul_sinh (k := k) hφ
    rw [Real.sinh_eq, Real.cosh_eq] at hc0_real
    have hc0_c : (c0 k φ : ℂ) * ((p - p⁻¹) / 2) = (k : ℂ) * ((p + p⁻¹) / 2) := by
      dsimp only [p]
      rw [← Complex.exp_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
      exact_mod_cast hc0_real
    linear_combination 2 * p * hc0_c + ((k : ℂ) + (c0 k φ : ℂ)) * mul_inv_cancel₀ hp_ne
  have hβ_rel : (breatherBeta (c0 k φ) c k : ℂ) *
      (((c : ℂ) - (c0 k φ : ℂ)) ^ 2 - (k : ℂ) ^ 2) - 2 * (c : ℂ) * (k : ℂ) = 0 := by
    have hbr : breatherBeta (c0 k φ) c k * ((c - c0 k φ) ^ 2 - k ^ 2) - 2 * c * k = 0 := by
      rw [breatherBeta_def]; field_simp [hD_pos.ne']; ring
    exact_mod_cast hbr
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, hI2]; ring
  have hI4 : (I : ℂ) ^ 4 = 1 := by
    calc (I : ℂ) ^ 4 = ((I : ℂ) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI2]; ring
  let η : ℂ := (twCoord c η₀ x t : ℂ)
  let β : ℂ := (breatherBeta (c0 k φ) c k : ℂ)
  let L_lin : ℂ := (c0 k φ : ℂ) * (p ^ 2 - 1) - (k : ℂ) * (p ^ 2 + 1)
  let L_β : ℂ := β * (((c : ℂ) - (c0 k φ : ℂ)) ^ 2 - (k : ℂ) ^ 2) - 2 * (c : ℂ) * (k : ℂ)
  have h_id :
      I * ((I * ↑c ^ 2 + I * (↑c ^ 2 + ↑k * ↑(c0 k φ) * (β + -1 + I * ↑c * η)) * Em) *
            (β * (1 - Em * p ^ 2) - (1 + I * ↑c * η) * (1 + Em * p ^ 2)) -
          (β * (1 - Em) - (-1 + I * ↑c * η) * (1 + Em)) *
            (I * ↑c ^ 2 + I * (↑c ^ 2 + ↑k * ↑(c0 k φ) * (β + 1 + I * ↑c * η)) * (Em * p ^ 2))) -
        (↑k * (2 * ↑c + ↑k * (β + -1 + I * ↑c * η)) * Em *
            (β * (1 - Em * p ^ 2) - (1 + I * ↑c * η) * (1 + Em * p ^ 2)) -
          2 * (-I * ↑c - I * (↑c + ↑k * (β + -1 + I * ↑c * η)) * Em) *
            (-I * ↑c - I * (↑c + ↑k * (β + 1 + I * ↑c * η)) * (Em * p ^ 2)) +
          (β * (1 - Em) - (-1 + I * ↑c * η) * (1 + Em)) *
            (↑k * (2 * ↑c + ↑k * (β + 1 + I * ↑c * η)) * (Em * p ^ 2))) =
      Em * ((↑k * (β ^ 2 + ↑c ^ 2 * η ^ 2 + 1) + 2 * β * (2 * ↑c - ↑(c0 k φ))) * L_lin +
        2 * (p ^ 2 - 1) * L_β) := by
    dsimp only [L_lin, L_β]
    ring_nf
    simp only [hI2, hI3, hI4]
    ring
  change I * ((I * ↑c ^ 2 + I * (↑c ^ 2 + ↑k * ↑(c0 k φ) * (β + -1 + I * ↑c * η)) * Em) *
        (β * (1 - Em * p ^ 2) - (1 + I * ↑c * η) * (1 + Em * p ^ 2)) -
      (β * (1 - Em) - (-1 + I * ↑c * η) * (1 + Em)) *
        (I * ↑c ^ 2 + I * (↑c ^ 2 + ↑k * ↑(c0 k φ) * (β + 1 + I * ↑c * η)) * (Em * p ^ 2))) =
    ↑k * (2 * ↑c + ↑k * (β + -1 + I * ↑c * η)) * Em *
        (β * (1 - Em * p ^ 2) - (1 + I * ↑c * η) * (1 + Em * p ^ 2)) -
      2 * (-I * ↑c - I * (↑c + ↑k * (β + -1 + I * ↑c * η)) * Em) *
        (-I * ↑c - I * (↑c + ↑k * (β + 1 + I * ↑c * η)) * (Em * p ^ 2)) +
      (β * (1 - Em) - (-1 + I * ↑c * η) * (1 + Em)) *
        (↑k * (2 * ↑c + ↑k * (β + 1 + I * ↑c * η)) * (Em * p ^ 2))
  rw [← sub_eq_zero, h_id]
  dsimp only [L_lin, L_β, β]
  rw [hcoth, hβ_rel]
  ring

/-- Every single bright or dark breather `singleBreather k φ ξ₀ c η₀` with `k > 0`, `φ > 0`,
`c > 0`, and `|c - c₀| > k` is a classical real solution of the Benjamin–Ono equation. -/
theorem singleBreather_isBOSolution {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|) :
    IsBOSolution (singleBreather k φ ξ₀ c η₀) := by
  have hFun : singleBreather k φ ξ₀ c η₀ =
      hirotaWave (singleBreatherF k φ ξ₀ c η₀) (singleBreatherF' k φ ξ₀ c η₀) := by
    ext x t
    exact (singleBreather_eq_hirotaWave_real hk hφ hc hreg x t).symm
  rw [hFun]
  let β : ℝ := breatherBeta (c0 k φ) c k
  let F : ℝ → ℂ → ℂ := fun t z ↦ sbGen k φ ξ₀ c η₀ (-1) z t
  let F₁ : ℝ → ℂ → ℂ := fun t z ↦ sbGenDz k φ ξ₀ c η₀ (-1) z t
  let F₂ : ℝ → ℂ → ℂ := fun t z ↦ sbGenDzz k φ ξ₀ c η₀ (-1) z t
  let F₃ : ℝ → ℂ → ℂ := fun t z ↦ sbGenDzzz k φ ξ₀ c η₀ (-1) z t
  let gC : ℝ → ℂ → ℂ := fun t z ↦ F₁ t z / F t z
  let G₁ : ℝ → ℂ → ℂ := fun t z ↦ F₂ t z / F t z - gC t z ^ 2
  let G₂ : ℝ → ℂ → ℂ := fun t z ↦ F₃ t z / F t z - 3 * (F₂ t z / F t z) * gC t z + 2 * gC t z ^ 3
  let hC : ℝ → ℂ → ℂ := fun t z ↦ I * (k : ℂ) + conj (gC t (conj z))
  let H₁ : ℝ → ℂ → ℂ := fun t z ↦ conj (G₁ t (conj z))
  let H₂ : ℝ → ℂ → ℂ := fun t z ↦ conj (G₂ t (conj z))
  have hF_ne : ∀ t z, 0 ≤ z.im → F t z ≠ 0 := fun t z hz ↦ by
    simpa only [F, sbGen_neg_one] using singleBreatherF'C_ne_zero_of_im_ge hk hφ hc hreg hz t
  have hF_z : ∀ t z, HasDerivAt (F t) (F₁ t z) z :=
    fun t z ↦ hasDerivAt_sbGen_z k φ ξ₀ c η₀ (-1) z t
  have hF₁_z : ∀ t z, HasDerivAt (F₁ t) (F₂ t z) z :=
    fun t z ↦ hasDerivAt_sbGenDz_z k φ ξ₀ c η₀ (-1) z t
  have hF₂_z : ∀ t z, HasDerivAt (F₂ t) (F₃ t z) z :=
    fun t z ↦ hasDerivAt_sbGenDzz_z k φ ξ₀ c η₀ (-1) z t
  have hF₃_diff : ∀ t z, DifferentiableAt ℂ (F₃ t) z := fun t z ↦ by
    dsimp only [F₃, sbGenDzzz]
    exact (((((hasDerivAt_sbA_z k φ c η₀ (-1) z t).differentiableAt.const_mul _).const_add
      _).const_mul _).mul (hasDerivAt_sbW_z k φ ξ₀ (-1) z t).differentiableAt)
  have hgC_holo : ∀ t z, 0 ≤ z.im → HasDerivAt (gC t) (G₁ t z) z := fun t z hz ↦ by
    have hne := hF_ne t z hz
    convert (hF₁_z t z).div (hF_z t z) hne using 1
    dsimp only [G₁, gC]; field_simp [hne]
  have hG₁_holo : ∀ t z, 0 ≤ z.im → HasDerivAt (G₁ t) (G₂ t z) z := fun t z hz ↦ by
    have hne := hF_ne t z hz
    convert ((hF₂_z t z).div (hF_z t z) hne).sub ((hgC_holo t z hz).pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    dsimp only [G₂, G₁, gC]; field_simp [hne]; ring
  have hG₂_holo : ∀ t z, 0 ≤ z.im → DifferentiableAt ℂ (G₂ t) z := fun t z hz ↦ by
    have hne := hF_ne t z hz
    have hg_d := (hgC_holo t z hz).differentiableAt
    have hF2_d := (hF₂_z t z).differentiableAt.div (hF_z t z).differentiableAt hne
    have hF3_d := (hF₃_diff t z).div (hF_z t z).differentiableAt hne
    exact (hF3_d.sub ((hF2_d.const_mul 3).mul hg_d)).add ((hg_d.pow 3).const_mul 2)
  have hhC_holo : ∀ t z, z.im ≤ 0 → HasDerivAt (hC t) (H₁ t z) z := fun t z hz ↦ by
    have hz' : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    simpa [hC, H₁, Function.comp_def] using
      (hgC_holo t (conj z) hz').conj_conj.const_add (I * (k : ℂ))
  have hH₁_holo : ∀ t z, z.im ≤ 0 → HasDerivAt (H₁ t) (H₂ t z) z := fun t z hz ↦ by
    have hz' : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    simpa [Function.comp_def] using (hG₁_holo t (conj z) hz').conj_conj
  have hH₂_holo : ∀ t z, z.im ≤ 0 → DifferentiableAt ℂ (H₂ t) z := fun t z hz ↦ by
    have hz' : 0 ≤ (conj z).im := by rw [Complex.conj_im]; linarith
    simpa [H₂, Function.comp_def] using
      (hG₂_holo t (conj z) hz').hasDerivAt.conj_conj.differentiableAt
  have hf'_dx : ∀ y t : ℝ, HasDerivAt (fun u : ℝ ↦ singleBreatherF' k φ ξ₀ c η₀ u t)
      (F₁ t (y : ℂ)) y := fun y t ↦ by
    have hfun : (fun u : ℝ ↦ singleBreatherF' k φ ξ₀ c η₀ u t) = fun u : ℝ ↦ F t (u : ℂ) :=
      funext fun u ↦ (sbGen_neg_one k φ ξ₀ c η₀ (u : ℂ) t).symm
    rw [hfun]; exact (hF_z t (y : ℂ)).comp_ofReal
  have hg_fun : ∀ t : ℝ,
      (fun y : ℝ ↦ deriv (fun z ↦ singleBreatherF' k φ ξ₀ c η₀ z t) y /
        singleBreatherF' k φ ξ₀ c η₀ y t) = fun y : ℝ ↦ gC t (y : ℂ) := fun t ↦ by
    ext y
    rw [(hf'_dx y t).deriv]
    simp only [gC, F₁, F, singleBreatherF'_def, sbGen_neg_one]
  have hh_fun : ∀ t : ℝ,
      (fun y : ℝ ↦ deriv (fun z ↦ singleBreatherF k φ ξ₀ c η₀ z t) y /
        singleBreatherF k φ ξ₀ c η₀ y t) = fun y : ℝ ↦ hC t (y : ℂ) := fun t ↦ by
    ext y
    let d : ℂ := -Complex.exp ((φ : ℂ) - I * (k : ℂ) * ((c0 k φ * t + ξ₀ : ℝ) : ℂ))
    have hrel : ∀ u : ℝ, singleBreatherF k φ ξ₀ c η₀ u t =
        d * Complex.exp (I * (k : ℂ) * (u : ℂ)) *
          conj (singleBreatherF' k φ ξ₀ c η₀ u t) := fun u ↦ by
      rw [singleBreatherF_def, singleBreatherF'_def,
        singleBreatherFC_eq_conj_singleBreatherF'C, Complex.conj_ofReal]
      congr 1; dsimp only [d]; rw [neg_mul, neg_inj, ← Complex.exp_add]
      congr 1; rw [twCoordC_ofReal, twCoord_def]; push_cast; ring
    have hd_ne : d ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
    have hexp_ne : Complex.exp (I * (k : ℂ) * (y : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hf'_ne := singleBreatherF'_ne_zero (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg y t
    have hconj_ne : conj (singleBreatherF' k φ ξ₀ c η₀ y t) ≠ 0 := star_ne_zero.mpr hf'_ne
    have h_exp_d : HasDerivAt (fun u : ℝ ↦ Complex.exp (I * (k : ℂ) * (u : ℂ)))
        (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (y : ℂ))) y := by
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul
        (I * (k : ℂ))
      simpa [mul_comm] using h1.cexp
    have h_conj_d := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
      (hf'_dx y t).differentiableAt.hasDerivAt
    have hf_d : HasDerivAt (fun u : ℝ ↦ singleBreatherF k φ ξ₀ c η₀ u t)
        (d * (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (y : ℂ)) *
            conj (singleBreatherF' k φ ξ₀ c η₀ y t) +
          Complex.exp (I * (k : ℂ) * (y : ℂ)) *
            conj (deriv (fun u ↦ singleBreatherF' k φ ξ₀ c η₀ u t) y))) y := by
      rw [funext hrel]; simpa [d, mul_assoc, mul_add] using (h_exp_d.mul h_conj_d).const_mul d
    rw [hf_d.deriv, hrel y]
    have hg_at : gC t (y : ℂ) = deriv (fun u ↦ singleBreatherF' k φ ξ₀ c η₀ u t) y /
        singleBreatherF' k φ ξ₀ c η₀ y t := (congrFun (hg_fun t) y).symm
    dsimp only [hC]; rw [Complex.conj_ofReal, hg_at, map_div₀]
    field_simp [hd_ne, hexp_ne, hconj_ne]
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
  let δ : ℝ := 1 - Real.exp (-φ)
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hφ))
  let Mc : ℝ := max 1 c⁻¹; let Mk : ℝ := max 1 k⁻¹
  let K₁ : ℝ := (c * Mc + (c + k) * Mk) / δ
  let K₂ : ℝ := k * (2 * c + k) * Mk / δ
  let K₃ : ℝ := k ^ 2 * (3 * c + k) * Mk / δ
  let C : ℝ := K₃ + 3 * K₂ * K₁ + 2 * K₁ ^ 3
  have hMc_pos : 0 < Mc := lt_max_of_lt_left zero_lt_one
  have hMk_pos : 0 < Mk := lt_max_of_lt_left zero_lt_one
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hK₃_nn : 0 ≤ K₃ := by positivity
  have hC_nn : 0 ≤ C := by positivity
  have h_cy_bound : ∀ y : ℝ, 0 ≤ y → (1 + c * y)⁻¹ ≤ Mc / (1 + y) := fun y hy ↦ by
    have h1 : 1 ≤ Mc := le_max_left 1 c⁻¹
    have h2 : 1 ≤ Mc * c :=
      (inv_mul_cancel₀ hc.ne').symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 c⁻¹) hc.le)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h_exp_bound : ∀ y : ℝ, 0 ≤ y → Real.exp (-k * y) ≤ Mk / (1 + y) := fun y hy ↦ by
    have h_inv : Real.exp (-k * y) ≤ (1 + k * y)⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (k * y)])
    have h1 : 1 ≤ Mk := le_max_left 1 k⁻¹
    have h2 : 1 ≤ Mk * k :=
      (inv_mul_cancel₀ hk.ne').symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right 1 k⁻¹) hk.le)
    refine h_inv.trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hG₂_decay : ∀ t u y : ℝ, 0 ≤ y → ‖G₂ t ((u : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + y) := by
    intro t u y hy
    let z : ℂ := (u : ℂ) + (y : ℂ) * I
    have hz_ge : 0 ≤ z.im := by simp [z, hy]
    obtain ⟨hB_ge, hA_le, hF_ge⟩ :=
      singleBreatherF'C_norm_ge (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg hz_ge t
    simp only [show z.im = y by simp [z]] at hB_ge
    let B'z : ℂ := (β : ℂ) + (1 - I * (c : ℂ) * twCoordC c η₀ z t)
    let A'z : ℂ := sbA k φ c η₀ (-1) z t
    have hA_eq : A'z = (β : ℂ) - (1 - I * (c : ℂ) * twCoordC c η₀ z t) := by
      dsimp only [A'z, sbA, β]; push_cast; ring
    have hA'_le : ‖A'z‖ ≤ ‖B'z‖ := by rwa [hA_eq]
    have hB_pos : 0 < ‖B'z‖ := by linarith [mul_nonneg hc.le hy]
    have hF_le : δ * ‖B'z‖ ≤ ‖F t z‖ := by simpa only [F, sbGen_neg_one, δ] using hF_ge
    have hw_norm : ‖sbW k φ ξ₀ (-1) z t‖ ≤ Real.exp (-k * y) := by
      dsimp only [sbW]; rw [Complex.norm_exp]
      have hre : (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + ((-1 : ℝ) : ℂ) * (φ : ℂ)).re =
          -(φ + k * y) := by
        simp [z, twCoordC_def, mul_re]
      rw [hre, Real.exp_le_exp]; linarith
    have hB_ge1 : 1 ≤ ‖B'z‖ := by linarith [mul_nonneg hc.le hy]
    have hlin_bound : ∀ m : ℝ, 0 ≤ m →
        ‖(m : ℂ) * (c : ℂ) + (k : ℂ) * A'z‖ ≤ (m * c + k) * ‖B'z‖ := fun m hm ↦ by
      calc ‖(m : ℂ) * (c : ℂ) + (k : ℂ) * A'z‖
          ≤ ‖(m : ℂ) * (c : ℂ)‖ + ‖(k : ℂ) * A'z‖ := norm_add_le _ _
        _ = m * c + k * ‖A'z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm, Complex.norm_real,
              Real.norm_of_nonneg hc.le, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
        _ ≤ (m * c) * ‖B'z‖ + k * ‖B'z‖ :=
            add_le_add (le_mul_of_one_le_right (by positivity) hB_ge1)
              (mul_le_mul_of_nonneg_left hA'_le hk.le)
        _ = (m * c + k) * ‖B'z‖ := by ring
    have hF1_le : ‖F₁ t z‖ ≤ c + (c + k) * ‖B'z‖ * Real.exp (-k * y) := by
      dsimp only [F₁, sbGenDz]
      have htri := norm_sub_le (-I * (c : ℂ))
        (I * ((c : ℂ) + (k : ℂ) * A'z) * sbW k φ ξ₀ (-1) z t)
      have h1 : ‖-I * (c : ℂ)‖ = c := by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hc.le]
      have h2 : ‖I * ((c : ℂ) + (k : ℂ) * A'z) * sbW k φ ξ₀ (-1) z t‖ ≤
          (c + k) * ‖B'z‖ * Real.exp (-k * y) := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        have h3 := hlin_bound 1 zero_le_one; simp only [Complex.ofReal_one, one_mul] at h3
        exact mul_le_mul h3 hw_norm (norm_nonneg _) (by positivity)
      linarith
    have hF2_le : ‖F₂ t z‖ ≤ k * (2 * c + k) * ‖B'z‖ * Real.exp (-k * y) := by
      dsimp only [F₂, sbGenDzz]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
      have h3 := hlin_bound 2 zero_le_two; simp only [Complex.ofReal_ofNat] at h3
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h3 hk.le) hw_norm (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hF3_le : ‖F₃ t z‖ ≤ k ^ 2 * (3 * c + k) * ‖B'z‖ * Real.exp (-k * y) := by
      dsimp only [F₃, sbGenDzzz]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hk.le]
      have h3 := hlin_bound 3 (by norm_num); simp only [Complex.ofReal_ofNat] at h3
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) hw_norm (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hgC_le : ‖gC t z‖ ≤ K₁ / (1 + y) := by
      dsimp only [gC]; rw [norm_div]
      calc ‖F₁ t z‖ / ‖F t z‖
          ≤ (c + (c + k) * ‖B'z‖ * Real.exp (-k * y)) / (δ * ‖B'z‖) :=
            div_le_div₀ (by positivity) hF1_le (mul_pos hδ_pos hB_pos) hF_le
        _ = (c / ‖B'z‖ + (c + k) * Real.exp (-k * y)) / δ := by field_simp [hδ_pos.ne', hB_pos.ne']
        _ ≤ (c * (1 + c * y)⁻¹ + (c + k) * Real.exp (-k * y)) / δ := by
            refine div_le_div_of_nonneg_right ?_ hδ_pos.le
            rw [div_eq_mul_inv]
            linarith [mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hB_ge) hc.le]
        _ ≤ (c * (Mc / (1 + y)) + (c + k) * (Mk / (1 + y))) / δ := by
            refine div_le_div_of_nonneg_right ?_ hδ_pos.le
            exact add_le_add (mul_le_mul_of_nonneg_left (h_cy_bound y hy) hc.le)
              (mul_le_mul_of_nonneg_left (h_exp_bound y hy) (by positivity))
        _ = K₁ / (1 + y) := by dsimp only [K₁]; field_simp [hδ_pos.ne']
    have hgC_const : ‖gC t z‖ ≤ K₁ := hgC_le.trans (div_le_self hK₁_nn (by linarith))
    have hF2F_le : ‖F₂ t z / F t z‖ ≤ K₂ / (1 + y) := by
      rw [norm_div]
      calc ‖F₂ t z‖ / ‖F t z‖
          ≤ (k * (2 * c + k) * ‖B'z‖ * Real.exp (-k * y)) / (δ * ‖B'z‖) :=
            div_le_div₀ (by positivity) hF2_le (mul_pos hδ_pos hB_pos) hF_le
        _ = k * (2 * c + k) * Real.exp (-k * y) / δ := by field_simp [hδ_pos.ne', hB_pos.ne']
        _ ≤ k * (2 * c + k) * (Mk / (1 + y)) / δ :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (h_exp_bound y hy) (by positivity)) hδ_pos.le
        _ = K₂ / (1 + y) := by dsimp only [K₂]; ring
    have hF3F_le : ‖F₃ t z / F t z‖ ≤ K₃ / (1 + y) := by
      rw [norm_div]
      calc ‖F₃ t z‖ / ‖F t z‖
          ≤ (k ^ 2 * (3 * c + k) * ‖B'z‖ * Real.exp (-k * y)) / (δ * ‖B'z‖) :=
            div_le_div₀ (by positivity) hF3_le (mul_pos hδ_pos hB_pos) hF_le
        _ = k ^ 2 * (3 * c + k) * Real.exp (-k * y) / δ := by field_simp [hδ_pos.ne', hB_pos.ne']
        _ ≤ k ^ 2 * (3 * c + k) * (Mk / (1 + y)) / δ :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (h_exp_bound y hy) (by positivity)) hδ_pos.le
        _ = K₃ / (1 + y) := by dsimp only [K₃]; ring
    dsimp only [G₂, C]
    have htri1 : ‖F₃ t z / F t z - 3 * (F₂ t z / F t z) * gC t z + 2 * gC t z ^ 3‖ ≤
        ‖F₃ t z / F t z‖ + 3 * ‖F₂ t z / F t z‖ * ‖gC t z‖ + 2 * ‖gC t z‖ ^ 3 := by
      calc ‖F₃ t z / F t z - 3 * (F₂ t z / F t z) * gC t z + 2 * gC t z ^ 3‖
          ≤ ‖F₃ t z / F t z - 3 * (F₂ t z / F t z) * gC t z‖ + ‖2 * gC t z ^ 3‖ := norm_add_le _ _
        _ ≤ ‖F₃ t z / F t z‖ + ‖3 * (F₂ t z / F t z) * gC t z‖ + ‖2 * gC t z ^ 3‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖F₃ t z / F t z‖ + 3 * ‖F₂ t z / F t z‖ * ‖gC t z‖ + 2 * ‖gC t z‖ ^ 3 := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat, norm_pow]
    have ht2 : 3 * ‖F₂ t z / F t z‖ * ‖gC t z‖ ≤ 3 * K₂ * K₁ / (1 + y) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hF2F_le (by positivity)) hgC_const (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have ht3 : 2 * ‖gC t z‖ ^ 3 ≤ 2 * K₁ ^ 3 / (1 + y) := by
      have hsq : ‖gC t z‖ ^ 2 ≤ K₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgC_const 2
      calc 2 * ‖gC t z‖ ^ 3 = 2 * ‖gC t z‖ ^ 2 * ‖gC t z‖ := by ring
        _ ≤ 2 * K₁ ^ 2 * (K₁ / (1 + y)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hgC_le (norm_nonneg _)
              (by positivity)
        _ = 2 * K₁ ^ 3 / (1 + y) := by ring
    calc ‖F₃ t z / F t z - 3 * (F₂ t z / F t z) * gC t z + 2 * gC t z ^ 3‖
        ≤ K₃ / (1 + y) + 3 * K₂ * K₁ / (1 + y) + 2 * K₁ ^ 3 / (1 + y) := by linarith
      _ = (K₃ + 3 * K₂ * K₁ + 2 * K₁ ^ 3) / (1 + y) := by ring
  have hH₂_decay : ∀ t u y : ℝ, 0 ≤ y → ‖H₂ t ((u : ℂ) - (y : ℂ) * I)‖ ≤ C / (1 + y) :=
    fun t u y hy ↦ by
      dsimp only [H₂]
      have hcz : conj ((u : ℂ) - (y : ℂ) * I) = (u : ℂ) + (y : ℂ) * I := by
        simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [hcz, Complex.norm_conj]; exact hG₂_decay t u y hy
  have hu_dt : ∀ x t : ℝ, HasDerivAt
      (fun τ ↦ hirotaWaveC (singleBreatherF k φ ξ₀ c η₀) (singleBreatherF' k φ ξ₀ c η₀) x τ)
      (I * deriv (fun y ↦ deriv (fun τ ↦ singleBreatherF' k φ ξ₀ c η₀ y τ) t /
          singleBreatherF' k φ ξ₀ c η₀ y t -
        deriv (fun τ ↦ singleBreatherF k φ ξ₀ c η₀ y τ) t /
          singleBreatherF k φ ξ₀ c η₀ y t) x) t := fun x t ↦ by
    have hf0 := singleBreatherF_ne_zero (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg x t
    have hf'0 := singleBreatherF'_ne_zero (ξ₀ := ξ₀) (η₀ := η₀) hk hφ hc hreg x t
    have hf_dx : ∀ y τ : ℝ, HasDerivAt (fun u : ℝ ↦ singleBreatherF k φ ξ₀ c η₀ u τ)
        (sbGenDz k φ ξ₀ c η₀ 1 (y : ℂ) τ) y := fun y τ ↦ by
      have hfun : (fun u : ℝ ↦ singleBreatherF k φ ξ₀ c η₀ u τ) =
          fun u : ℝ ↦ sbGen k φ ξ₀ c η₀ 1 (u : ℂ) τ :=
        funext fun u ↦ (sbGen_one k φ ξ₀ c η₀ (u : ℂ) τ).symm
      rw [hfun]; exact (hasDerivAt_sbGen_z k φ ξ₀ c η₀ 1 (y : ℂ) τ).comp_ofReal
    have hf_dt : ∀ y τ : ℝ, HasDerivAt (fun s : ℝ ↦ singleBreatherF k φ ξ₀ c η₀ y s)
        (sbGenDt k φ ξ₀ c η₀ 1 (y : ℂ) τ) τ := fun y τ ↦ by
      have hfun : (fun s : ℝ ↦ singleBreatherF k φ ξ₀ c η₀ y s) =
          fun s : ℝ ↦ sbGen k φ ξ₀ c η₀ 1 (y : ℂ) s :=
        funext fun s ↦ (sbGen_one k φ ξ₀ c η₀ (y : ℂ) s).symm
      rw [hfun]; exact hasDerivAt_sbGen_t k φ ξ₀ c η₀ 1 (y : ℂ) τ
    have hf'_dt : ∀ y τ : ℝ, HasDerivAt (fun s : ℝ ↦ singleBreatherF' k φ ξ₀ c η₀ y s)
        (sbGenDt k φ ξ₀ c η₀ (-1) (y : ℂ) τ) τ := fun y τ ↦ by
      have hfun : (fun s : ℝ ↦ singleBreatherF' k φ ξ₀ c η₀ y s) =
          fun s : ℝ ↦ sbGen k φ ξ₀ c η₀ (-1) (y : ℂ) s :=
        funext fun s ↦ (sbGen_neg_one k φ ξ₀ c η₀ (y : ℂ) s).symm
      rw [hfun]; exact hasDerivAt_sbGen_t k φ ξ₀ c η₀ (-1) (y : ℂ) τ
    have hu_fun : (fun τ ↦ hirotaWaveC (singleBreatherF k φ ξ₀ c η₀)
          (singleBreatherF' k φ ξ₀ c η₀) x τ) =
        fun τ ↦ I * (sbGenDz k φ ξ₀ c η₀ (-1) (x : ℂ) τ / singleBreatherF' k φ ξ₀ c η₀ x τ -
          sbGenDz k φ ξ₀ c η₀ 1 (x : ℂ) τ / singleBreatherF k φ ξ₀ c η₀ x τ) :=
      funext fun τ ↦ by rw [hirotaWaveC_def, (hf'_dx x τ).deriv, (hf_dx x τ).deriv]
    have hqt_fun : (fun y : ℝ ↦ deriv (fun τ ↦ singleBreatherF' k φ ξ₀ c η₀ y τ) t /
          singleBreatherF' k φ ξ₀ c η₀ y t -
        deriv (fun τ ↦ singleBreatherF k φ ξ₀ c η₀ y τ) t /
          singleBreatherF k φ ξ₀ c η₀ y t) =
        fun y : ℝ ↦ sbGenDt k φ ξ₀ c η₀ (-1) (y : ℂ) t / singleBreatherF' k φ ξ₀ c η₀ y t -
          sbGenDt k φ ξ₀ c η₀ 1 (y : ℂ) t / singleBreatherF k φ ξ₀ c η₀ y t :=
      funext fun y ↦ by rw [(hf'_dt y t).deriv, (hf_dt y t).deriv]
    have hqt_dx : HasDerivAt
        (fun y : ℝ ↦ sbGenDt k φ ξ₀ c η₀ (-1) (y : ℂ) t / singleBreatherF' k φ ξ₀ c η₀ y t -
          sbGenDt k φ ξ₀ c η₀ 1 (y : ℂ) t / singleBreatherF k φ ξ₀ c η₀ y t)
        (((sbGenDzt k φ ξ₀ c η₀ (-1) (x : ℂ) t * singleBreatherF' k φ ξ₀ c η₀ x t -
          sbGenDt k φ ξ₀ c η₀ (-1) (x : ℂ) t * F₁ t (x : ℂ)) /
            singleBreatherF' k φ ξ₀ c η₀ x t ^ 2) -
          ((sbGenDzt k φ ξ₀ c η₀ 1 (x : ℂ) t * singleBreatherF k φ ξ₀ c η₀ x t -
          sbGenDt k φ ξ₀ c η₀ 1 (x : ℂ) t * sbGenDz k φ ξ₀ c η₀ 1 (x : ℂ) t) /
            singleBreatherF k φ ξ₀ c η₀ x t ^ 2)) x :=
      ((hasDerivAt_sbGenDt_x k φ ξ₀ c η₀ (-1) x t).div (hf'_dx x t) hf'0).sub
        ((hasDerivAt_sbGenDt_x k φ ξ₀ c η₀ 1 x t).div (hf_dx x t) hf0)
    rw [hqt_fun, hqt_dx.deriv, hu_fun]
    refine ((((hasDerivAt_sbGenDz_t k φ ξ₀ c η₀ (-1) (x : ℂ) t).div (hf'_dt x t) hf'0).sub
      ((hasDerivAt_sbGenDz_t k φ ξ₀ c η₀ 1 (x : ℂ) t).div (hf_dt x t) hf0)).const_mul
        I).congr_deriv ?_
    dsimp only [F₁]; ring
  refine isBOSolution_of_hirotaBilinear (singleBreatherF_isHirotaBilinear hk hφ hreg)
    (singleBreatherF_ne_zero hk hφ hc hreg) (singleBreatherF'_ne_zero hk hφ hc hreg)
    (fun x t ↦ by rw [hg_fun t]; exact (hg1_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hh_fun t]; exact (hh1_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hg_fun t]; exact (hg2_deriv x t).differentiableAt)
    (fun x t ↦ by rw [hh_fun t]; exact (hh2_deriv x t).differentiableAt)
    (fun x t ↦ ?_) (fun x t ↦ ?_) hu_dt G₂ H₂ (fun _ ↦ C) (fun x t ↦ ?_) (fun x t ↦ ?_)
    hG₂_holo hH₂_holo (fun _ ↦ hC_nn) hG₂_decay hH₂_decay
    (fun x t ↦ by rw [singleBreather_eq_hirotaWave hk hφ hc hreg x t, ofReal_im])
  · rw [hg_fun t, show deriv (deriv (fun y : ℝ ↦ gC t (y : ℂ))) = fun y : ℝ ↦ G₂ t (y : ℂ) from
      funext fun y ↦ (hg2_deriv y t).deriv]
    exact (hG₂_holo t (x : ℂ) (by simp)).hasDerivAt.comp_ofReal.differentiableAt
  · rw [hh_fun t, show deriv (deriv (fun y : ℝ ↦ hC t (y : ℂ))) = fun y : ℝ ↦ H₂ t (y : ℂ) from
      funext fun y ↦ (hh2_deriv y t).deriv]
    exact (hH₂_holo t (x : ℂ) (by simp)).hasDerivAt.comp_ofReal.differentiableAt
  · rw [hg_fun t, (hg2_deriv x t).deriv]
  · rw [hh_fun t, (hh2_deriv x t).deriv]

theorem IsBrightBreatherSpeed.isBOSolution {k φ c : ℝ}
    (h : IsBrightBreatherSpeed k φ c) (ξ₀ η₀ : ℝ) :
    IsBOSolution (singleBreather k φ ξ₀ c η₀) := by
  rcases (isBrightBreatherSpeed_iff k φ c).mp h with ⟨hk, hφ, _⟩
  exact singleBreather_isBOSolution hk hφ h.c_pos h.abs_sub_c0_gt

theorem IsDarkBreatherSpeed.isBOSolution {k φ c : ℝ}
    (h : IsDarkBreatherSpeed k φ c) (ξ₀ η₀ : ℝ) :
    IsBOSolution (singleBreather k φ ξ₀ c η₀) := by
  rcases (isDarkBreatherSpeed_iff k φ c).mp h with ⟨hk, hφ, hc, _⟩
  exact singleBreather_isBOSolution hk hφ hc h.abs_sub_c0_gt

end Papers.arxiv_2312_10268

end
