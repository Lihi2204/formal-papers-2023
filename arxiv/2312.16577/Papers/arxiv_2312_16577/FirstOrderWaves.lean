module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. N. Koutsokostas, S. Sypsas, O. Evnin, T.
   P. Horikis, D. J. Frantzeskakis, "Nonlinear instability and solitons in a self-gravitating
   fluid", arXiv:2312.16577 (v1), https://arxiv.org/abs/2312.16577v1, DOI:
   https://doi.org/10.1002/mma.9912. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2312_16577.MultiscaleCoords

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# First-Order Carrier Waves, Second-Order Forcing, and Group Velocity

Formalization of the $O(\epsilon)$ carrier wave, harmonic algebra, $O(\epsilon^2)$ forcing terms,
and group velocity solvability condition (`8a`–`8c`, `9a`–`9c`, `vg`) from Section 3 of G. N.
Koutsokostas, S. Sypsas, O. Evnin, T. P. Horikis, and D. J. Frantzeskakis, *Nonlinear instability
and solitons in a self-gravitating fluid*, `arXiv:2312.16577v1` (compiled source `fluid14.tex`,
Section 3, lines 653–716), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16577.carrierPhase`, `Papers.arxiv_2312_16577.jeansFreq`,
  `Papers.arxiv_2312_16577.reHarmonic`: fast carrier phase $\theta = kr - \omega t$, right-going
  Jeans frequency $\omega(k) = \sqrt{k^2 - 1}$, and real harmonic pairs
  $Z e^{i\theta} + \mathrm{c.c.}$.
- `Papers.arxiv_2312_16577.firstOrderRho`, `Papers.arxiv_2312_16577.firstOrderU`,
  `Papers.arxiv_2312_16577.firstOrderPhi`,
  `Papers.arxiv_2312_16577.firstOrder_solves_homogeneous_hierarchy`: linear $O(\epsilon)$ wave
  (`8a`–`8c`) solving the homogeneous $j = 1$ system (`7a`–`7c`).
- `Papers.arxiv_2312_16577.secondOrderForcingF`,
  `Papers.arxiv_2312_16577.secondOrderForcingG`,
  `Papers.arxiv_2312_16577.secondOrderForcingH`,
  `Papers.arxiv_2312_16577.secondOrder_forcing_matches_multiscale`: second-order forcing (`9a`–
  `9c`) verified from the multiscale expansions.
- `Papers.arxiv_2312_16577.groupVelocity`, `Papers.arxiv_2312_16577.hasDerivAt_jeansFreq`,
  `Papers.arxiv_2312_16577.secondOrderSecularCoeff`,
  `Papers.arxiv_2312_16577.secondOrder_secular_eq`,
  `Papers.arxiv_2312_16577.secondOrder_secular_vanishes_iff`: group velocity
  $V = k/\omega = \omega'(k)$ (`vg`) selected by removing the $O(\epsilon^2)$ secular term.

## Source correspondence

Formalizes `fluid14.tex` (Section 3, lines 653–716): equations
`\label{8a}`–`\label{8c}`, `\label{9a}`–`\label{9c}`, and `\label{vg}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16577

/-! ### Section 3.3: $O(\epsilon)$ carrier wave (`8a`–`8c`) -/

/-- Carrier wave phase $\theta(k, \omega, r, t) = k r - \omega t$ (line 659). -/
@[expose]
def carrierPhase (k ω r t : ℝ) : ℝ := k * r - ω * t

theorem carrierPhase_def : carrierPhase = fun (k ω r t : ℝ) ↦ k * r - ω * t := rfl

@[simp]
theorem carrierPhase_apply (k ω r t : ℝ) : carrierPhase k ω r t = k * r - ω * t := rfl

/-- Right-going Jeans dispersion frequency $\omega(k) = \sqrt{k^2 - 1}$ (`ldrj`, line 665). -/
@[expose]
noncomputable def jeansFreq (k : ℝ) : ℝ := Real.sqrt (k ^ 2 - 1)

theorem jeansFreq_def : jeansFreq = fun (k : ℝ) ↦ Real.sqrt (k ^ 2 - 1) := rfl

@[simp]
theorem jeansFreq_apply (k : ℝ) : jeansFreq k = Real.sqrt (k ^ 2 - 1) := rfl

/-- For $|k| \ge 1$, $\omega(k)^2 = k^2 - 1$. -/
theorem jeansFreq_sq {k : ℝ} (hk : 1 ≤ |k|) : jeansFreq k ^ 2 = k ^ 2 - 1 := by
  have hk2 : 1 ≤ k ^ 2 := by
    have : 1 ^ 2 ≤ |k| ^ 2 := pow_le_pow_left₀ zero_le_one hk 2
    simpa [sq_abs] using this
  exact Real.sq_sqrt (by linarith)

/-- For $k > 1$, $\omega(k) > 0$. -/
theorem jeansFreq_pos {k : ℝ} (hk : 1 < k) : 0 < jeansFreq k := by
  have hk2 : 1 < k ^ 2 := by nlinarith
  exact Real.sqrt_pos.mpr (by linarith)

/-- Real harmonic pair $z + \overline{z} = 2\,\mathrm{Re}(z)$ representing
$Z e^{i\theta} + \mathrm{c.c.}$. -/
@[expose]
def reHarmonic (z : ℂ) : ℝ := (z + star z).re

theorem reHarmonic_def : reHarmonic = fun (z : ℂ) ↦ (z + star z).re := rfl

theorem reHarmonic_apply (z : ℂ) : reHarmonic z = (z + star z).re := rfl

theorem reHarmonic_eq_two_mul_re (z : ℂ) : reHarmonic z = 2 * z.re := by
  simp only [reHarmonic_apply, Complex.star_def, Complex.add_re, Complex.conj_re]
  ring

theorem reHarmonic_add (z w : ℂ) : reHarmonic (z + w) = reHarmonic z + reHarmonic w := by
  simp only [reHarmonic_eq_two_mul_re, Complex.add_re]
  ring

theorem reHarmonic_sub (z w : ℂ) : reHarmonic (z - w) = reHarmonic z - reHarmonic w := by
  simp only [reHarmonic_eq_two_mul_re, Complex.sub_re]
  ring

theorem reHarmonic_neg (z : ℂ) : reHarmonic (-z) = -reHarmonic z := by
  simp only [reHarmonic_eq_two_mul_re, Complex.neg_re]
  ring

theorem reHarmonic_smul_real (c : ℝ) (z : ℂ) :
    reHarmonic ((c : ℂ) * z) = c * reHarmonic z := by
  simp only [reHarmonic_eq_two_mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem reHarmonic_conj (z : ℂ) : reHarmonic (star z) = reHarmonic z := by
  simp only [reHarmonic_eq_two_mul_re, Complex.star_def, Complex.conj_re]

theorem reHarmonic_mode_neg (m : ℤ) (Z : ℂ) (θ : ℝ) :
    reHarmonic (Z * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))) =
      reHarmonic (star Z * Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) := by
  rw [← reHarmonic_conj]
  congr 1
  simp only [Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal, map_neg, map_intCast]
  congr 2
  ring

private lemma reHarmonic_mode_int_expand (m : ℤ) (Z : ℂ) (θ : ℝ) :
    reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) =
      (Z * Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) +
        star Z * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))).re := by
  have hconj :
      star (Z * Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) =
        star Z * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ)) := by
    simp only [Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_I,
      Complex.conj_ofReal, map_intCast]
    congr 2
    ring
  rw [reHarmonic_apply, hconj]

theorem reHarmonic_mul_reHarmonic_int (m n : ℤ) (X Y : ℂ) (θ : ℝ) :
    reHarmonic (X * Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) *
        reHarmonic (Y * Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ))) =
      reHarmonic (X * Y * Complex.exp (((m + n : ℤ) : ℂ) * Complex.I * (θ : ℂ))) +
        reHarmonic (X * star Y * Complex.exp (((m - n : ℤ) : ℂ) * Complex.I * (θ : ℂ))) := by
  have he_add :
      Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) *
          Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ)) =
        Complex.exp (((m + n : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he_neg_add :
      Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ)) *
          Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) =
        Complex.exp (-((m + n : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he_sub :
      Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) *
          Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) =
        Complex.exp (((m - n : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he_neg_sub :
      Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ)) *
          Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ)) =
        Complex.exp (-((m - n : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have him1 :
      (X * Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) +
        star X * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))).im = 0 := by
    have hconj :
        star (X * Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) =
          star X * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ)) := by
      simp only [Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_I,
        Complex.conj_ofReal, map_intCast]
      congr 2
      ring
    rw [← hconj, Complex.star_def, Complex.add_im, Complex.conj_im, add_neg_cancel]
  rw [reHarmonic_mode_int_expand m X θ, reHarmonic_mode_int_expand n Y θ]
  have hmul_re :
      (X * Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) +
          star X * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))).re *
        (Y * Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ)) +
          star Y * Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ))).re =
      ((X * Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) +
          star X * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))) *
        (Y * Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ)) +
          star Y * Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)))).re := by
    rw [Complex.mul_re, him1, zero_mul, sub_zero]
  rw [hmul_re]
  have hexpand :
      (X * Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) +
          star X * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))) *
        (Y * Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ)) +
          star Y * Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ))) =
      (X * Y * Complex.exp (((m + n : ℤ) : ℂ) * Complex.I * (θ : ℂ)) +
        star (X * Y) * Complex.exp (-((m + n : ℤ) : ℂ) * Complex.I * (θ : ℂ))) +
        (X * star Y * Complex.exp (((m - n : ℤ) : ℂ) * Complex.I * (θ : ℂ)) +
          star (X * star Y) * Complex.exp (-((m - n : ℤ) : ℂ) * Complex.I * (θ : ℂ))) := by
    calc
      (X * Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) +
          star X * Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ))) *
        (Y * Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ)) +
          star Y * Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)))
        = X * Y * (Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) *
              Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ))) +
            star X * star Y * (Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ)) *
              Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ))) +
            (X * star Y * (Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) *
                Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ))) +
              star X * Y * (Complex.exp (-(m : ℂ) * Complex.I * (θ : ℂ)) *
                Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ)))) := by
          ring
      _ = _ := by
          rw [he_add, he_neg_add, he_sub, he_neg_sub]
          simp only [Complex.star_def, map_mul, starRingEnd_self_apply]
  rw [hexpand, Complex.add_re, reHarmonic_mode_int_expand (m + n) (X * Y) θ,
    reHarmonic_mode_int_expand (m - n) (X * star Y) θ]

theorem reHarmonic_mul_reHarmonic (X Y : ℂ) (θ : ℝ) :
    reHarmonic (X * Complex.exp (Complex.I * (θ : ℂ))) *
        reHarmonic (Y * Complex.exp (Complex.I * (θ : ℂ))) =
      reHarmonic (X * Y * Complex.exp (2 * Complex.I * (θ : ℂ))) +
        reHarmonic (X * star Y) := by
  have h := reHarmonic_mul_reHarmonic_int 1 1 X Y θ
  simpa using h

theorem partialR_reHarmonic_mode (m : ℕ) (Z : ℂ) (k ω r t : ℝ) :
    partialR (fun r' t' ↦
        reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r' t'))) r t =
      reHarmonic ((m : ℂ) * Complex.I * (k : ℂ) * Z *
        Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r t)) := by
  have h1 : HasDerivAt (fun r' : ℝ ↦ (m : ℂ) * Complex.I * carrierPhase k ω r' t)
      ((m : ℂ) * Complex.I * (k : ℂ)) r := by
    have hph : HasDerivAt (fun r' : ℝ ↦ ((carrierPhase k ω r' t : ℝ) : ℂ)) (k : ℂ) r := by
      have hr : HasDerivAt (fun r' : ℝ ↦ k * r' - ω * t) k r := by
        simpa using ((hasDerivAt_id r).const_mul k).sub_const (ω * t)
      simpa [carrierPhase_apply] using hr.ofReal_comp
    simpa [mul_assoc] using hph.const_mul ((m : ℂ) * Complex.I)
  have h2 :
      HasDerivAt
        (fun r' : ℝ ↦ Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r' t))
        (Z * (Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r t) *
          ((m : ℂ) * Complex.I * (k : ℂ)))) r :=
    (h1.cexp).const_mul Z
  have h3 :
      HasDerivAt
        (fun r' : ℝ ↦
          reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r' t)))
        (2 * (Z * (Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r t) *
          ((m : ℂ) * Complex.I * (k : ℂ)))).re) r := by
    have hre :
        (fun r' : ℝ ↦
          reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r' t))) =
        fun r' : ℝ ↦
          2 * (Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r' t)).re := by
      ext r'; exact reHarmonic_eq_two_mul_re _
    rw [hre]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h2).const_mul 2
  rw [partialR_apply, h3.deriv, reHarmonic_eq_two_mul_re]
  congr 2
  ring

theorem partialT_reHarmonic_mode (m : ℕ) (Z : ℂ) (k ω r t : ℝ) :
    partialT (fun r' t' ↦
        reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r' t'))) r t =
      reHarmonic (-(m : ℂ) * Complex.I * (ω : ℂ) * Z *
        Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r t)) := by
  have h1 : HasDerivAt (fun t' : ℝ ↦ (m : ℂ) * Complex.I * carrierPhase k ω r t')
      ((m : ℂ) * Complex.I * (-(ω : ℂ))) t := by
    have hph : HasDerivAt (fun t' : ℝ ↦ ((carrierPhase k ω r t' : ℝ) : ℂ)) (-(ω : ℂ)) t := by
      have ht : HasDerivAt (fun t' : ℝ ↦ k * r - ω * t') (-ω) t :=
        ((hasDerivAt_const t (k * r)).sub ((hasDerivAt_id t).const_mul ω)).congr_deriv (by ring)
      simpa [carrierPhase_apply] using ht.ofReal_comp
    simpa [mul_assoc] using hph.const_mul ((m : ℂ) * Complex.I)
  have h2 :
      HasDerivAt
        (fun t' : ℝ ↦ Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r t'))
        (Z * (Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r t) *
          ((m : ℂ) * Complex.I * (-(ω : ℂ))))) t :=
    (h1.cexp).const_mul Z
  have h3 :
      HasDerivAt
        (fun t' : ℝ ↦
          reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r t')))
        (2 * (Z * (Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r t) *
          ((m : ℂ) * Complex.I * (-(ω : ℂ))))).re) t := by
    have hre :
        (fun t' : ℝ ↦
          reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r t'))) =
        fun t' : ℝ ↦
          2 * (Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r t')).re := by
      ext t'; exact reHarmonic_eq_two_mul_re _
    rw [hre]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2).const_mul 2
  rw [partialT_apply, h3.deriv, reHarmonic_eq_two_mul_re]
  congr 2
  ring

theorem partialR_reHarmonic_mode1 (Z : ℂ) (k ω r t : ℝ) :
    partialR (fun r' t' ↦ reHarmonic (Z * Complex.exp (Complex.I * carrierPhase k ω r' t'))) r t =
      reHarmonic (Complex.I * (k : ℂ) * Z * Complex.exp (Complex.I * carrierPhase k ω r t)) := by
  simpa using partialR_reHarmonic_mode 1 Z k ω r t

theorem partialT_reHarmonic_mode1 (Z : ℂ) (k ω r t : ℝ) :
    partialT (fun r' t' ↦ reHarmonic (Z * Complex.exp (Complex.I * carrierPhase k ω r' t'))) r t =
      reHarmonic (-Complex.I * (ω : ℂ) * Z * Complex.exp (Complex.I * carrierPhase k ω r t)) := by
  simpa using partialT_reHarmonic_mode 1 Z k ω r t

theorem partialR_reHarmonic_mode2 (Z : ℂ) (k ω r t : ℝ) :
    partialR (fun r' t' ↦
        reHarmonic (Z * Complex.exp (2 * Complex.I * carrierPhase k ω r' t'))) r t =
      reHarmonic (2 * Complex.I * (k : ℂ) * Z *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
  simpa using partialR_reHarmonic_mode 2 Z k ω r t

theorem partialT_reHarmonic_mode2 (Z : ℂ) (k ω r t : ℝ) :
    partialT (fun r' t' ↦
        reHarmonic (Z * Complex.exp (2 * Complex.I * carrierPhase k ω r' t'))) r t =
      reHarmonic (-2 * Complex.I * (ω : ℂ) * Z *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
  simpa using partialT_reHarmonic_mode 2 Z k ω r t

theorem partialR_reHarmonic_mode3 (Z : ℂ) (k ω r t : ℝ) :
    partialR (fun r' t' ↦
        reHarmonic (Z * Complex.exp (3 * Complex.I * carrierPhase k ω r' t'))) r t =
      reHarmonic (3 * Complex.I * (k : ℂ) * Z *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by
  simpa using partialR_reHarmonic_mode 3 Z k ω r t

theorem partialT_reHarmonic_mode3 (Z : ℂ) (k ω r t : ℝ) :
    partialT (fun r' t' ↦
        reHarmonic (Z * Complex.exp (3 * Complex.I * carrierPhase k ω r' t'))) r t =
      reHarmonic (-3 * Complex.I * (ω : ℂ) * Z *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by
  simpa using partialT_reHarmonic_mode 3 Z k ω r t

private lemma partialR_const (c : ℝ) (r t : ℝ) :
    partialR (fun _ _ ↦ c) r t = 0 := by
  simp [partialR_apply]

/-- First-order density perturbation $\rho_1 = -k^2 A e^{i\theta} + \mathrm{c.c.}$ (`8a`). -/
@[expose]
noncomputable def firstOrderRho (A : ℂ) (k ω r t : ℝ) : ℝ :=
  reHarmonic (-((k : ℂ) ^ 2) * A * Complex.exp (Complex.I * carrierPhase k ω r t))

theorem firstOrderRho_def :
    firstOrderRho = fun (A : ℂ) (k ω r t : ℝ) ↦
      reHarmonic (-((k : ℂ) ^ 2) * A * Complex.exp (Complex.I * carrierPhase k ω r t)) :=
  rfl

theorem firstOrderRho_apply (A : ℂ) (k ω r t : ℝ) :
    firstOrderRho A k ω r t =
      reHarmonic (-((k : ℂ) ^ 2) * A * Complex.exp (Complex.I * carrierPhase k ω r t)) :=
  rfl

/-- First-order velocity perturbation $u_1 = -k\omega A e^{i\theta} + \mathrm{c.c.}$ (`8b`). -/
@[expose]
noncomputable def firstOrderU (A : ℂ) (k ω r t : ℝ) : ℝ :=
  reHarmonic (-((k : ℂ) * (ω : ℂ)) * A * Complex.exp (Complex.I * carrierPhase k ω r t))

theorem firstOrderU_def :
    firstOrderU = fun (A : ℂ) (k ω r t : ℝ) ↦
      reHarmonic (-((k : ℂ) * (ω : ℂ)) * A * Complex.exp (Complex.I * carrierPhase k ω r t)) :=
  rfl

theorem firstOrderU_apply (A : ℂ) (k ω r t : ℝ) :
    firstOrderU A k ω r t =
      reHarmonic (-((k : ℂ) * (ω : ℂ)) * A * Complex.exp (Complex.I * carrierPhase k ω r t)) :=
  rfl

/-- First-order gravitational potential perturbation
$\Phi_1 = A e^{i\theta} + \mathrm{c.c.}$ (`8c`). -/
@[expose]
noncomputable def firstOrderPhi (A : ℂ) (k ω r t : ℝ) : ℝ :=
  reHarmonic (A * Complex.exp (Complex.I * carrierPhase k ω r t))

theorem firstOrderPhi_def :
    firstOrderPhi = fun (A : ℂ) (k ω r t : ℝ) ↦
      reHarmonic (A * Complex.exp (Complex.I * carrierPhase k ω r t)) :=
  rfl

theorem firstOrderPhi_apply (A : ℂ) (k ω r t : ℝ) :
    firstOrderPhi A k ω r t =
      reHarmonic (A * Complex.exp (Complex.I * carrierPhase k ω r t)) :=
  rfl

/-- Under the Jeans dispersion relation $\omega^2 = k^2 - 1$, $(\rho_1, u_1, \Phi_1)$ solves the
homogeneous $j = 1$ perturbation system (`7a`–`7c` with $f_1 = g_1 = h_1 = 0$). -/
theorem firstOrder_solves_homogeneous_hierarchy {k ω : ℝ} (hdisp : ω ^ 2 = k ^ 2 - 1) (A : ℂ) :
    PerturbationOrderEqs (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (firstOrderRho A k ω) (firstOrderU A k ω) (firstOrderPhi A k ω) := by
  have hdispC : (ω : ℂ) ^ 2 = (k : ℂ) ^ 2 - 1 := by exact_mod_cast hdisp
  refine ⟨?_, ?_, ?_⟩
  · intro r t
    rw [firstOrderRho_def, firstOrderU_def, partialT_reHarmonic_mode1, partialR_reHarmonic_mode1,
      ← reHarmonic_add, ← add_mul]
    have hc :
        -Complex.I * (ω : ℂ) * (-((k : ℂ) ^ 2) * A) +
          Complex.I * (k : ℂ) * (-((k : ℂ) * (ω : ℂ)) * A) = 0 := by ring
    rw [hc, zero_mul, reHarmonic_eq_two_mul_re]
    simp
  · intro r t
    rw [firstOrderU_def, firstOrderRho_def, firstOrderPhi_def, partialT_reHarmonic_mode1,
      partialR_reHarmonic_mode1, partialR_reHarmonic_mode1, ← reHarmonic_add, ← reHarmonic_add,
      ← add_mul, ← add_mul]
    have hc :
        -Complex.I * (ω : ℂ) * (-((k : ℂ) * (ω : ℂ)) * A) +
          Complex.I * (k : ℂ) * (-((k : ℂ) ^ 2) * A) +
          Complex.I * (k : ℂ) * A = 0 := by
      calc
        -Complex.I * (ω : ℂ) * (-((k : ℂ) * (ω : ℂ)) * A) +
            Complex.I * (k : ℂ) * (-((k : ℂ) ^ 2) * A) +
            Complex.I * (k : ℂ) * A
          = Complex.I * (k : ℂ) * A * ((ω : ℂ) ^ 2 - ((k : ℂ) ^ 2 - 1)) := by ring
        _ = 0 := by rw [hdispC, sub_self, mul_zero]
    rw [hc, zero_mul, reHarmonic_eq_two_mul_re]
    simp
  · intro r t
    have hΦ1 :
        partialR (firstOrderPhi A k ω) = fun r' t' ↦
          reHarmonic (Complex.I * (k : ℂ) * A *
            Complex.exp (Complex.I * carrierPhase k ω r' t')) := by
      ext r' t'
      rw [firstOrderPhi_def]
      exact partialR_reHarmonic_mode1 A k ω r' t'
    rw [hΦ1, partialR_reHarmonic_mode1, firstOrderRho_apply, ← reHarmonic_sub, ← sub_mul]
    have hc :
        Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * A) - -((k : ℂ) ^ 2) * A = 0 := by
      calc
        Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * A) - -((k : ℂ) ^ 2) * A
          = (Complex.I * Complex.I + 1) * (k : ℂ) ^ 2 * A := by ring
        _ = 0 := by rw [Complex.I_mul_I]; ring
    rw [hc, zero_mul, reHarmonic_eq_two_mul_re]
    simp

/-! ### Section 3.4a: $O(\epsilon^2)$ forcing (`9a`–`9c`) and group velocity (`vg`) -/

/-- Second-order continuity forcing $f_2$ (`9a`, line 688). -/
@[expose]
noncomputable def secondOrderForcingF (A A_R : ℂ) (k ω V r t : ℝ) : ℝ :=
  reHarmonic (-((k : ℂ) ^ 2 * (V : ℂ) - (k : ℂ) * (ω : ℂ)) * A_R *
    Complex.exp (Complex.I * carrierPhase k ω r t)) +
    reHarmonic (-2 * Complex.I * (k : ℂ) ^ 4 * (ω : ℂ) * A ^ 2 *
      Complex.exp (2 * Complex.I * carrierPhase k ω r t))

theorem secondOrderForcingF_def :
    secondOrderForcingF = fun (A A_R : ℂ) (k ω V r t : ℝ) ↦
      reHarmonic (-((k : ℂ) ^ 2 * (V : ℂ) - (k : ℂ) * (ω : ℂ)) * A_R *
        Complex.exp (Complex.I * carrierPhase k ω r t)) +
        reHarmonic (-2 * Complex.I * (k : ℂ) ^ 4 * (ω : ℂ) * A ^ 2 *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) :=
  rfl

theorem secondOrderForcingF_apply (A A_R : ℂ) (k ω V r t : ℝ) :
    secondOrderForcingF A A_R k ω V r t =
      reHarmonic (-((k : ℂ) ^ 2 * (V : ℂ) - (k : ℂ) * (ω : ℂ)) * A_R *
        Complex.exp (Complex.I * carrierPhase k ω r t)) +
        reHarmonic (-2 * Complex.I * (k : ℂ) ^ 4 * (ω : ℂ) * A ^ 2 *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) :=
  rfl

/-- Second-order momentum forcing $g_2$ (`9b`, line 692). -/
@[expose]
noncomputable def secondOrderForcingG (A A_R : ℂ) (k ω V r t : ℝ) : ℝ :=
  reHarmonic ((-((k : ℂ) * (ω : ℂ) * (V : ℂ)) + (k : ℂ) ^ 2 - 1) * A_R *
    Complex.exp (Complex.I * carrierPhase k ω r t)) +
    reHarmonic (Complex.I * (k : ℂ) ^ 3 * A ^ 2 *
      Complex.exp (2 * Complex.I * carrierPhase k ω r t))

theorem secondOrderForcingG_def :
    secondOrderForcingG = fun (A A_R : ℂ) (k ω V r t : ℝ) ↦
      reHarmonic ((-((k : ℂ) * (ω : ℂ) * (V : ℂ)) + (k : ℂ) ^ 2 - 1) * A_R *
        Complex.exp (Complex.I * carrierPhase k ω r t)) +
        reHarmonic (Complex.I * (k : ℂ) ^ 3 * A ^ 2 *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) :=
  rfl

theorem secondOrderForcingG_apply (A A_R : ℂ) (k ω V r t : ℝ) :
    secondOrderForcingG A A_R k ω V r t =
      reHarmonic ((-((k : ℂ) * (ω : ℂ) * (V : ℂ)) + (k : ℂ) ^ 2 - 1) * A_R *
        Complex.exp (Complex.I * carrierPhase k ω r t)) +
        reHarmonic (Complex.I * (k : ℂ) ^ 3 * A ^ 2 *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) :=
  rfl

/-- Second-order Poisson forcing $h_2 = -2 \partial_r \partial_{R_1} \Phi_1$ (`9c`, line 697). -/
@[expose]
noncomputable def secondOrderForcingH (A_R : ℂ) (k ω r t : ℝ) : ℝ :=
  reHarmonic (-2 * Complex.I * (k : ℂ) * A_R *
    Complex.exp (Complex.I * carrierPhase k ω r t))

theorem secondOrderForcingH_def :
    secondOrderForcingH = fun (A_R : ℂ) (k ω r t : ℝ) ↦
      reHarmonic (-2 * Complex.I * (k : ℂ) * A_R *
        Complex.exp (Complex.I * carrierPhase k ω r t)) :=
  rfl

theorem secondOrderForcingH_apply (A_R : ℂ) (k ω r t : ℝ) :
    secondOrderForcingH A_R k ω r t =
      reHarmonic (-2 * Complex.I * (k : ℂ) * A_R *
        Complex.exp (Complex.I * carrierPhase k ω r t)) :=
  rfl

/-- Verification that the multiscale formulas (`9a`–`9c`) with $\partial_{R_1} A = A_R$ and
$\partial_{T_1} A = -V A_R$ evaluate to `secondOrderForcingF`, `secondOrderForcingG`, and
`secondOrderForcingH`. -/
theorem secondOrder_forcing_matches_multiscale (A A_R : ℂ) (k ω V r t : ℝ) :
    let dT1_ρ1 := firstOrderRho (-((V : ℂ)) * A_R) k ω r t
    let dR1_u1 := firstOrderU A_R k ω r t
    let dT1_u1 := firstOrderU (-((V : ℂ)) * A_R) k ω r t
    let dR1_ρ1 := firstOrderRho A_R k ω r t
    let dR1_Φ1 := firstOrderPhi A_R k ω r t
    (-dT1_ρ1 - dR1_u1 -
        partialR (fun r' t' ↦ firstOrderRho A k ω r' t' * firstOrderU A k ω r' t') r t =
      secondOrderForcingF A A_R k ω V r t ∧
    -dT1_u1 - dR1_ρ1 - dR1_Φ1 -
        firstOrderRho A k ω r t * partialT (firstOrderU A k ω) r t -
        firstOrderU A k ω r t * partialR (firstOrderU A k ω) r t -
        firstOrderRho A k ω r t * partialR (firstOrderPhi A k ω) r t =
      secondOrderForcingG A A_R k ω V r t ∧
    -2 * partialR (firstOrderPhi A_R k ω) r t =
      secondOrderForcingH A_R k ω r t) := by
  dsimp only
  have hρ1u1 :
      (fun r' t' ↦ firstOrderRho A k ω r' t' * firstOrderU A k ω r' t') =
        fun r' t' ↦
          reHarmonic ((k : ℂ) ^ 3 * (ω : ℂ) * A ^ 2 *
            Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
            reHarmonic ((k : ℂ) ^ 3 * (ω : ℂ) * (A * star A)) := by
    ext r' t'
    rw [firstOrderRho_apply, firstOrderU_apply, reHarmonic_mul_reHarmonic]
    congr 1
    · congr 1
      ring
    · congr 1
      simp only [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
      ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hρ1u1]
    have hd :
        partialR (fun r' t' ↦
            reHarmonic ((k : ℂ) ^ 3 * (ω : ℂ) * A ^ 2 *
              Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
              reHarmonic ((k : ℂ) ^ 3 * (ω : ℂ) * (A * star A))) r t =
          reHarmonic (2 * Complex.I * (k : ℂ) ^ 4 * (ω : ℂ) * A ^ 2 *
            Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
      simp only [partialR_apply]
      rw [deriv_fun_add]
      · have h1 := partialR_reHarmonic_mode2 ((k : ℂ) ^ 3 * (ω : ℂ) * A ^ 2) k ω r t
        have h2 := partialR_const (reHarmonic ((k : ℂ) ^ 3 * (ω : ℂ) * (A * star A))) r t
        simp only [partialR_apply] at h1 h2
        rw [h1, h2, add_zero]
        congr 2
        ring
      · have hre :
            (fun r' : ℝ ↦
              reHarmonic ((k : ℂ) ^ 3 * (ω : ℂ) * A ^ 2 *
                Complex.exp (2 * Complex.I * carrierPhase k ω r' t))) =
            fun r' : ℝ ↦
              2 * ((k : ℂ) ^ 3 * (ω : ℂ) * A ^ 2 *
                Complex.exp (2 * Complex.I * carrierPhase k ω r' t)).re := by
          ext r'; exact reHarmonic_eq_two_mul_re _
        rw [hre]
        refine DifferentiableAt.const_mul (Complex.reCLM.differentiableAt.comp _ ?_) 2
        refine DifferentiableAt.const_mul
          (Complex.differentiable_exp.differentiableAt.comp _ ?_) _
        refine DifferentiableAt.const_mul (Complex.ofRealCLM.differentiableAt.comp _ ?_) _
        exact ((differentiableAt_id.const_mul k).sub_const (ω * t))
      · exact differentiableAt_const _
    rw [hd, firstOrderRho_apply, firstOrderU_apply, secondOrderForcingF_apply,
      ← reHarmonic_neg, ← reHarmonic_sub, sub_eq_add_neg, ← reHarmonic_neg]
    congr 1
    · congr 1
      ring
    · congr 1
      ring
  · have htu1 :
        partialT (firstOrderU A k ω) r t =
          reHarmonic (Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * A *
            Complex.exp (Complex.I * carrierPhase k ω r t)) := by
      rw [firstOrderU_def, partialT_reHarmonic_mode1]
      congr 2; ring
    have hru1 :
        partialR (firstOrderU A k ω) r t =
          reHarmonic (-Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * A *
            Complex.exp (Complex.I * carrierPhase k ω r t)) := by
      rw [firstOrderU_def, partialR_reHarmonic_mode1]
      congr 2; ring
    have hrΦ1 :
        partialR (firstOrderPhi A k ω) r t =
          reHarmonic (Complex.I * (k : ℂ) * A *
            Complex.exp (Complex.I * carrierPhase k ω r t)) := by
      rw [firstOrderPhi_def, partialR_reHarmonic_mode1]
    simp only [htu1, hru1, hrΦ1, firstOrderRho_apply, firstOrderU_apply, firstOrderPhi_apply,
      reHarmonic_mul_reHarmonic, secondOrderForcingG_apply]
    have hc1 :
        reHarmonic (-((k : ℂ) ^ 2) * A * star (Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * A)) +
          reHarmonic
            (-((k : ℂ) * (ω : ℂ)) * A * star (-Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * A)) +
          reHarmonic (-((k : ℂ) ^ 2) * A * star (Complex.I * (k : ℂ) * A)) = 0 := by
      simp only [reHarmonic_eq_two_mul_re, Complex.star_def, map_mul, map_neg, map_pow,
        Complex.conj_I, Complex.conj_ofReal]
      have halg :
          (-((k : ℂ) ^ 2) * A * (-Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * starRingEnd ℂ A) +
            -((k : ℂ) * (ω : ℂ)) * A *
              (-(-Complex.I) * (k : ℂ) ^ 2 * (ω : ℂ) * starRingEnd ℂ A) +
            -((k : ℂ) ^ 2) * A * (-Complex.I * (k : ℂ) * starRingEnd ℂ A)) =
          Complex.I * (((k : ℂ) ^ 3 * (A * starRingEnd ℂ A))) := by ring
      have hre0 :
          (Complex.I * (((k : ℂ) ^ 3 * (A * starRingEnd ℂ A)))).re = 0 := by
        have hmul : A * starRingEnd ℂ A = ((Complex.normSq A : ℝ) : ℂ) := Complex.mul_conj A
        rw [hmul]
        have hreal : (k : ℂ) ^ 3 * ((Complex.normSq A : ℝ) : ℂ) =
            (((k ^ 3 * Complex.normSq A : ℝ)) : ℂ) := by push_cast; ring
        rw [hreal, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
        ring
      have hsum :
          2 * (-((k : ℂ) ^ 2) * A * (-Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * starRingEnd ℂ A)).re +
            2 * (-((k : ℂ) * (ω : ℂ)) * A *
              (-(-Complex.I) * (k : ℂ) ^ 2 * (ω : ℂ) * starRingEnd ℂ A)).re +
            2 * (-((k : ℂ) ^ 2) * A * (-Complex.I * (k : ℂ) * starRingEnd ℂ A)).re =
          2 * (-((k : ℂ) ^ 2) * A * (-Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * starRingEnd ℂ A) +
            -((k : ℂ) * (ω : ℂ)) * A *
              (-(-Complex.I) * (k : ℂ) ^ 2 * (ω : ℂ) * starRingEnd ℂ A) +
            -((k : ℂ) ^ 2) * A * (-Complex.I * (k : ℂ) * starRingEnd ℂ A)).re := by
        simp only [Complex.add_re]; ring
      rw [hsum, halg, hre0, mul_zero]
    have hlin :
        -reHarmonic (-((k : ℂ) * (ω : ℂ)) * (-((V : ℂ)) * A_R) *
            Complex.exp (Complex.I * carrierPhase k ω r t)) -
          reHarmonic (-((k : ℂ) ^ 2) * A_R * Complex.exp (Complex.I * carrierPhase k ω r t)) -
          reHarmonic (A_R * Complex.exp (Complex.I * carrierPhase k ω r t)) =
        reHarmonic ((-((k : ℂ) * (ω : ℂ) * (V : ℂ)) + (k : ℂ) ^ 2 - 1) * A_R *
          Complex.exp (Complex.I * carrierPhase k ω r t)) := by
      rw [← reHarmonic_neg, ← reHarmonic_sub, ← reHarmonic_sub]
      congr 2; ring
    have hquad :
        -reHarmonic (-((k : ℂ) ^ 2) * A * (Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * A) *
            Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
          reHarmonic (-((k : ℂ) * (ω : ℂ)) * A * (-Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * A) *
            Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
          reHarmonic (-((k : ℂ) ^ 2) * A * (Complex.I * (k : ℂ) * A) *
            Complex.exp (2 * Complex.I * carrierPhase k ω r t)) =
        reHarmonic (Complex.I * (k : ℂ) ^ 3 * A ^ 2 *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
      rw [← reHarmonic_neg, ← reHarmonic_sub, ← reHarmonic_sub]
      congr 2; ring
    linarith
  · rw [firstOrderPhi_def, partialR_reHarmonic_mode1, secondOrderForcingH_apply,
      ← reHarmonic_smul_real]
    congr 1
    push_cast
    ring

/-- Group velocity $V = \omega'(k) = k / \omega(k)$ (`vg`, line 710). -/
@[expose]
noncomputable def groupVelocity (k : ℝ) : ℝ := k / jeansFreq k

theorem groupVelocity_def : groupVelocity = fun (k : ℝ) ↦ k / jeansFreq k := rfl

theorem groupVelocity_apply (k : ℝ) : groupVelocity k = k / jeansFreq k := rfl

/-- Derivative of the Jeans dispersion frequency: $\omega'(k) = k/\omega(k) = V$ for $|k| > 1$
(`vg`). -/
theorem hasDerivAt_jeansFreq {k : ℝ} (hk : 1 < |k|) :
    HasDerivAt jeansFreq (groupVelocity k) k := by
  have hk2 : 1 < k ^ 2 := by
    have : 1 ^ 2 < |k| ^ 2 := pow_lt_pow_left₀ hk zero_le_one two_ne_zero
    simpa [sq_abs] using this
  have hpos : 0 < k ^ 2 - 1 := by linarith
  have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * k) k :=
    ((hasDerivAt_pow 2 k).sub_const (1 : ℝ)).congr_deriv (by norm_num)
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp k hinner
  refine hsqrt.congr_deriv ?_
  simp only [groupVelocity_apply, jeansFreq_apply]
  field_simp [Real.sqrt_ne_zero'.mpr hpos]

/-- Secular $e^{i\theta}$ coefficient of $\partial_t f_2 - \partial_r g_2 + h_2$ (line 706):
$2 i k^2 \omega (V - k/\omega) A_R$. -/
@[expose]
noncomputable def secondOrderSecularCoeff (k ω V : ℝ) (A_R : ℂ) : ℂ :=
  2 * Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * ((V : ℂ) - (k : ℂ) / (ω : ℂ)) * A_R

theorem secondOrderSecularCoeff_def :
    secondOrderSecularCoeff = fun (k ω V : ℝ) (A_R : ℂ) ↦
      2 * Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * ((V : ℂ) - (k : ℂ) / (ω : ℂ)) * A_R :=
  rfl

theorem secondOrderSecularCoeff_apply (k ω V : ℝ) (A_R : ℂ) :
    secondOrderSecularCoeff k ω V A_R =
      2 * Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * ((V : ℂ) - (k : ℂ) / (ω : ℂ)) * A_R :=
  rfl

/-- Under $\omega^2 = k^2 - 1$ ($\omega \ne 0$), the $e^{i\theta}$ secular term in
$\partial_t f_2 - \partial_r g_2 + h_2$ has complex amplitude
`secondOrderSecularCoeff k ω V A_R`. -/
theorem secondOrder_secular_eq {k ω : ℝ} (hdisp : ω ^ 2 = k ^ 2 - 1) (hω : ω ≠ 0)
    (V : ℝ) (A_R : ℂ) :
    -Complex.I * (ω : ℂ) * (-((k : ℂ) ^ 2 * (V : ℂ) - (k : ℂ) * (ω : ℂ)) * A_R) -
        Complex.I * (k : ℂ) * ((-((k : ℂ) * (ω : ℂ) * (V : ℂ)) + (k : ℂ) ^ 2 - 1) * A_R) +
        (-2 * Complex.I * (k : ℂ) * A_R) =
      secondOrderSecularCoeff k ω V A_R := by
  have hdispC : (ω : ℂ) ^ 2 = (k : ℂ) ^ 2 - 1 := by exact_mod_cast hdisp
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  rw [secondOrderSecularCoeff_apply]
  field_simp [hωC]
  linear_combination -(k : ℂ) * A_R * hdispC

/-- Removal of the $O(\epsilon^2)$ secular term selects the group velocity $V = k/\omega$ (`vg`). -/
theorem secondOrder_secular_vanishes_iff {k ω V : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0)
    {A_R : ℂ} (hAR : A_R ≠ 0) :
    secondOrderSecularCoeff k ω V A_R = 0 ↔ V = k / ω := by
  rw [secondOrderSecularCoeff_apply]
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, Complex.I_ne_zero, ne_eq, not_false_eq_true,
    pow_eq_zero_iff, hkC, hωC, hAR, or_self, false_or, or_false, sub_eq_zero]
  norm_cast

end Papers.arxiv_2312_16577
