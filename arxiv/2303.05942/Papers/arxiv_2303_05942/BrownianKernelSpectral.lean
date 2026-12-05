module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Transition Kernels and Spectral Representations for Reflected and Killed Brownian Motion

Section 3 of Salminen and Vignat (`arXiv:2303.05942v1`, `main.tex:327-422`), defining the
reflection-principle transition kernels $p_X(t; x, y)$ and $p_Y(t; x, y)$ on $[-1, 1]$ with
respect to $2\,dy$ and proving Theorem `t1` (`RBM` and `KBM`) via Gaussian Poisson summation.

## Main declarations

* `Papers.«arxiv-2303.05942».pX`, `Papers.«arxiv-2303.05942».pY`: reflection-principle transition
  densities $p_X(t; x, y)$ and $p_Y(t; x, y)$ with respect to $2\,dy$.
* `Papers.«arxiv-2303.05942».summable_pX_term`, `Papers.«arxiv-2303.05942».summable_pY_term`,
  `Papers.«arxiv-2303.05942».summable_spectral_RBM_term`,
  `Papers.«arxiv-2303.05942».summable_spectral_KBM_term`: absolute summability of the image-charge
  and spectral series.
* `Papers.«arxiv-2303.05942».pX_nonneg`, `Papers.«arxiv-2303.05942».pX_symm`,
  `Papers.«arxiv-2303.05942».pY_symm`, `Papers.«arxiv-2303.05942».pX_periodic_right`,
  `Papers.«arxiv-2303.05942».pY_periodic_right`, `Papers.«arxiv-2303.05942».pY_neg_one_right`,
  `Papers.«arxiv-2303.05942».pY_one_right`: basic structural properties of the kernels.
* `Papers.«arxiv-2303.05942».spectral_rep_RBM`, `Papers.«arxiv-2303.05942».spectral_rep_KBM`:
  Theorem `t1` (`RBM` and `KBM`), equating the image-charge Gaussian series $p_X$ and $p_Y$ with
  their trigonometric spectral series for all $x, y \in \mathbb{R}$ and $t > 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 3,
lines 327–384: equations `(ee1)` at line 339, `(ee11)` at line 356, and Theorem `t1` with
`(RBM)` at line 371 and `(KBM)` at line 378).
-/

public section

noncomputable section

open Filter

namespace Papers.arxiv_2303_05942

/-! ### 1. Transition Kernels `pX` and `pY` (`(ee1)`, `(ee11)`) -/

/-- Transition density $p_X(t; x, y)$ of Brownian motion on $[-1, 1]$ reflected at $\pm 1$
with respect to $2\,dy$. Defaults to `0` when `t ≤ 0`. -/
def pX (t x y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
    ∑' n : ℤ, (Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t)) +
      Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t)))

/-- Definitional unfolding of `pX`. -/
theorem pX_def (t x y : ℝ) :
    pX t x y = (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
      ∑' n : ℤ, (Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t)) +
        Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) := by rfl

/-- Pointwise evaluation of `pX`. -/
@[simp]
theorem pX_apply (t x y : ℝ) :
    pX t x y = (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
      ∑' n : ℤ, (Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t)) +
        Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) := by rfl

/-- Sub-probability transition density $p_Y(t; x, y)$ of Brownian motion on $(-1, 1)$ killed
upon exiting $(-1, +1)$, with respect to $2\,dy$. -/
def pY (t x y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
    ∑' n : ℤ, (Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t)) -
      Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t)))

/-- Definitional unfolding of `pY`. -/
theorem pY_def (t x y : ℝ) :
    pY t x y = (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
      ∑' n : ℤ, (Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t)) -
        Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) := by rfl

/-- Pointwise evaluation of `pY`. -/
@[simp]
theorem pY_apply (t x y : ℝ) :
    pY t x y = (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
      ∑' n : ℤ, (Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t)) -
        Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) := by rfl

private lemma sqrt_two_pi_mul_eq_zero {t : ℝ} (ht : ¬ 0 < t) :
    Real.sqrt (2 * Real.pi * t) = 0 :=
  Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp ht))

/-- Summability of the shifted 4-periodic Gaussian series `exp (-(c + 4n)^2 / (2t))`. -/
theorem summable_exp_four_shift (c : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ ↦ Real.exp (-(c + 4 * (n : ℝ)) ^ 2 / (2 * t)) := by
  refine (Real.summable_pow_mul_exp_neg_sub_sq 0 (-c / 4)
    (s := Real.sqrt t / 4) (by positivity)).congr fun n ↦ ?_
  simp only [pow_zero, one_mul]; congr 1
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  field_simp; rw [hsq]; ring

/-- Summability of the difference-image Gaussian series for `t > 0`. -/
theorem summable_exp_sub_image (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ ↦ Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t)) :=
  summable_exp_four_shift (x - y) ht

/-- Summability of the reflected sum-image Gaussian series for `t > 0`. -/
theorem summable_exp_add_image (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ ↦ Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t)) :=
  (summable_exp_four_shift (x + y + 2) ht).congr fun n ↦ by congr 2; ring

/-- Absolute summability of the image-charge series defining `pX t x y` for `t > 0`. -/
theorem summable_pX_term (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ ↦ Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t)) +
      Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t)) :=
  (summable_exp_sub_image x y ht).add (summable_exp_add_image x y ht)

/-- Absolute summability of the signed image-charge series defining `pY t x y` for `t > 0`. -/
theorem summable_pY_term (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ ↦ Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t)) -
      Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t)) :=
  (summable_exp_sub_image x y ht).sub (summable_exp_add_image x y ht)

/-- Nonnegativity `0 ≤ pX t x y` for all `t, x, y : ℝ`. -/
theorem pX_nonneg (t x y : ℝ) : 0 ≤ pX t x y :=
  mul_nonneg (one_div_nonneg.mpr (by positivity)) (tsum_nonneg fun _ ↦ by positivity)

private lemma tsum_image_symm (t x y : ℝ) :
    (∑' n : ℤ, Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t)) =
      ∑' n : ℤ, Real.exp (-(y - x + 4 * (n : ℝ)) ^ 2 / (2 * t))) ∧
    (∑' n : ℤ, Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t)) =
      ∑' n : ℤ, Real.exp (-(y + x + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) := by
  refine ⟨?_, tsum_congr fun n ↦ by congr 2; ring⟩
  rw [← (Equiv.neg ℤ).tsum_eq
    (f := fun n : ℤ ↦ Real.exp (-(y - x + 4 * (n : ℝ)) ^ 2 / (2 * t)))]
  exact tsum_congr fun n ↦ by simp only [Equiv.neg_apply, Int.cast_neg]; congr 2; ring

private lemma tsum_image_periodic_right (t x y : ℝ) :
    (∑' n : ℤ, Real.exp (-(x - (y + 4) + 4 * (n : ℝ)) ^ 2 / (2 * t)) =
      ∑' n : ℤ, Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t))) ∧
    (∑' n : ℤ, Real.exp (-(x + (y + 4) + 4 * (n : ℝ) + 2) ^ 2 / (2 * t)) =
      ∑' n : ℤ, Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) := by
  refine ⟨?_, ?_⟩
  · rw [← (Equiv.subRight (1 : ℤ)).tsum_eq
      (f := fun n : ℤ ↦ Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t)))]
    exact tsum_congr fun n ↦ by
      change Real.exp (-(x - (y + 4) + 4 * (n : ℝ)) ^ 2 / (2 * t)) =
        Real.exp (-(x - y + 4 * ((n - 1 : ℤ) : ℝ)) ^ 2 / (2 * t))
      push_cast; congr 2; ring
  · rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
      (f := fun n : ℤ ↦ Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t)))]
    exact tsum_congr fun n ↦ by
      change Real.exp (-(x + (y + 4) + 4 * (n : ℝ) + 2) ^ 2 / (2 * t)) =
        Real.exp (-(x + y + 4 * ((n + 1 : ℤ) : ℝ) + 2) ^ 2 / (2 * t))
      push_cast; congr 2; ring

/-- Spatial symmetry `pX t x y = pX t y x`. -/
theorem pX_symm (t x y : ℝ) : pX t x y = pX t y x := by
  rw [pX_apply, pX_apply]; by_cases ht : 0 < t
  · rw [(summable_exp_sub_image x y ht).tsum_add (summable_exp_add_image x y ht),
      (summable_exp_sub_image y x ht).tsum_add (summable_exp_add_image y x ht),
      (tsum_image_symm t x y).1, (tsum_image_symm t x y).2]
  · simp [sqrt_two_pi_mul_eq_zero ht]

/-- Spatial symmetry `pY t x y = pY t y x`. -/
theorem pY_symm (t x y : ℝ) : pY t x y = pY t y x := by
  rw [pY_apply, pY_apply]; by_cases ht : 0 < t
  · rw [(summable_exp_sub_image x y ht).tsum_sub (summable_exp_add_image x y ht),
      (summable_exp_sub_image y x ht).tsum_sub (summable_exp_add_image y x ht),
      (tsum_image_symm t x y).1, (tsum_image_symm t x y).2]
  · simp [sqrt_two_pi_mul_eq_zero ht]

/-- `4`-periodicity of `pX` in the second spatial argument. -/
theorem pX_periodic_right (t x y : ℝ) : pX t x (y + 4) = pX t x y := by
  rw [pX_apply, pX_apply]; by_cases ht : 0 < t
  · rw [(summable_exp_sub_image x (y + 4) ht).tsum_add (summable_exp_add_image x (y + 4) ht),
      (summable_exp_sub_image x y ht).tsum_add (summable_exp_add_image x y ht),
      (tsum_image_periodic_right t x y).1, (tsum_image_periodic_right t x y).2]
  · simp [sqrt_two_pi_mul_eq_zero ht]

/-- `4`-periodicity of `pY` in the second spatial argument. -/
theorem pY_periodic_right (t x y : ℝ) : pY t x (y + 4) = pY t x y := by
  rw [pY_apply, pY_apply]; by_cases ht : 0 < t
  · rw [(summable_exp_sub_image x (y + 4) ht).tsum_sub (summable_exp_add_image x (y + 4) ht),
      (summable_exp_sub_image x y ht).tsum_sub (summable_exp_add_image x y ht),
      (tsum_image_periodic_right t x y).1, (tsum_image_periodic_right t x y).2]
  · simp [sqrt_two_pi_mul_eq_zero ht]

/-- Dirichlet boundary vanishing `pY t x (-1) = 0`. -/
theorem pY_neg_one_right (t x : ℝ) : pY t x (-1) = 0 := by
  rw [pY_apply]
  have heq : (fun n : ℤ ↦ Real.exp (-(x - (-1) + 4 * (n : ℝ)) ^ 2 / (2 * t)) -
      Real.exp (-(x + (-1) + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) = fun _ ↦ 0 := by
    ext n; rw [show (x - (-1) + 4 * (n : ℝ)) ^ 2 = (x + (-1) + 4 * (n : ℝ) + 2) ^ 2 by ring,
      sub_self]
  rw [heq, tsum_zero, mul_zero]

/-- Dirichlet boundary vanishing `pY t x 1 = 0`. -/
theorem pY_one_right (t x : ℝ) : pY t x 1 = 0 := by
  rw [pY_apply]; by_cases ht : 0 < t
  · suffices h : ∑' n : ℤ, (Real.exp (-(x - 1 + 4 * (n : ℝ)) ^ 2 / (2 * t)) -
        Real.exp (-(x + 1 + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) = 0 by rw [h, mul_zero]
    rw [(summable_exp_sub_image x 1 ht).tsum_sub (summable_exp_add_image x 1 ht),
      sub_eq_zero, ← (Equiv.subRight (1 : ℤ)).tsum_eq
        (f := fun n : ℤ ↦ Real.exp (-(x + 1 + 4 * (n : ℝ) + 2) ^ 2 / (2 * t)))]
    exact tsum_congr fun n ↦ by
      change Real.exp (-(x - 1 + 4 * (n : ℝ)) ^ 2 / (2 * t)) =
        Real.exp (-(x + 1 + 4 * ((n - 1 : ℤ) : ℝ) + 2) ^ 2 / (2 * t))
      push_cast; congr 2; ring
  · simp [sqrt_two_pi_mul_eq_zero ht]

/-! ### 2. Poisson Summation Spectral Expansions (`(RBM)` and `(KBM)`) -/

/-- Summability of the decaying eigenvalue exponentials `exp (-((n+1)^2 * π^2 / 8) * t)`. -/
theorem summable_exp_neg_lambda_mul {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) := by
  refine ((Real.summable_gaussianLatticeFourier 0
    (by positivity : Real.sqrt t / 4 ≠ 0)).comp_injective
    (fun a b h ↦ Nat.succ.inj (Int.ofNat.inj h))).congr fun n ↦ ?_
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  simp only [Function.comp_apply, mul_zero, Real.cos_zero, mul_one, Int.ofNat_eq_natCast,
    Nat.cast_succ]
  congr 1; field_simp; rw [hsq]; push_cast; ring

/-- Uniform norm bound on spectral summands `exp (-λ_{n+1} t) * a * b` when `|a|, |b| ≤ 1`. -/
theorem norm_exp_neg_lambda_mul_trig_le (t : ℝ) (n : ℕ) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) * a * b‖ ≤
      Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) * |a| * |b|
      ≤ Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) * 1 * 1 := by gcongr
    _ = Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) := by ring

/-- Summability of the cosine spectral series in Theorem `t1` (`(RBM)`) for `t > 0`. -/
theorem summable_spectral_RBM_term (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦
      Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.cos ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) :=
  (summable_exp_neg_lambda_mul ht).of_norm_bounded fun n ↦
    norm_exp_neg_lambda_mul_trig_le t n (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)

/-- Summability of the sine spectral series in Theorem `t1` (`(KBM)`) for `t > 0`. -/
theorem summable_spectral_KBM_term (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦
      Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) :=
  (summable_exp_neg_lambda_mul ht).of_norm_bounded fun n ↦
    norm_exp_neg_lambda_mul_trig_le t n (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)

private lemma tsum_exp_four_shift_eq_latticeSum (c : ℝ) {t : ℝ} (ht : 0 < t) :
    (∑' n : ℤ, Real.exp (-(c + 4 * (n : ℝ)) ^ 2 / (2 * t))) =
      Real.gaussianLatticeSum (-c / 4) (Real.sqrt t / 4) := by
  rw [Real.gaussianLatticeSum_def]; refine tsum_congr fun n ↦ ?_; congr 1
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  field_simp; rw [hsq]; ring

private lemma summable_latticeFourier_nat (c : ℝ) {s : ℝ} (hs : s ≠ 0) :
    Summable fun n : ℕ ↦
      Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * (n + 1 : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (n + 1 : ℝ) * c) := by
  refine ((Real.summable_gaussianLatticeFourier c hs).comp_injective
    (fun a b h ↦ Nat.succ.inj (Int.ofNat.inj h))).congr fun n ↦ ?_
  simp [Nat.cast_succ]

private lemma poisson_image_combination (x y : ℝ) {t : ℝ} (ht : 0 < t) (sgn : ℝ) :
    (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
      ((∑' n : ℤ, Real.exp (-(x - y + 4 * (n : ℝ)) ^ 2 / (2 * t))) +
        sgn * ∑' n : ℤ, Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) =
    (1 / 8) * ((1 + sgn) + 2 * ∑' n : ℕ,
      Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        (Real.cos (2 * Real.pi * (n + 1 : ℝ) * (-(x - y) / 4)) +
          sgn * Real.cos (2 * Real.pi * (n + 1 : ℝ) * (-(x + y + 2) / 4)))) := by
  have hs : 0 < Real.sqrt t / 4 := by positivity
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have ht' : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hnorm : (1 / (2 * Real.sqrt (2 * Real.pi * t))) *
      (Real.sqrt (2 * Real.pi) * (Real.sqrt t / 4)) = 1 / 8 := by
    rw [Real.sqrt_mul (by positivity)]; field_simp [hpi.ne', ht'.ne']; norm_num
  rw [show (∑' n : ℤ, Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))) =
      ∑' n : ℤ, Real.exp (-((x + y + 2) + 4 * (n : ℝ)) ^ 2 / (2 * t)) from
        tsum_congr fun n ↦ by congr 2; ring,
    tsum_exp_four_shift_eq_latticeSum (x - y) ht,
    tsum_exp_four_shift_eq_latticeSum (x + y + 2) ht,
    Real.gaussianLatticeSum_eq_cosineSeries (-(x - y) / 4) (Real.sqrt t / 4),
    Real.gaussianLatticeSum_eq_cosineSeries (-(x + y + 2) / 4) (Real.sqrt t / 4),
    abs_of_pos hs]
  have hs1 := summable_latticeFourier_nat (-(x - y) / 4) hs.ne'
  have hs2 := (summable_latticeFourier_nat (-(x + y + 2) / 4) hs.ne').mul_left sgn
  set p := 1 / (2 * Real.sqrt (2 * Real.pi * t))
  set q := Real.sqrt (2 * Real.pi) * (Real.sqrt t / 4)
  set f₁ := fun n : ℕ ↦ Real.exp (-2 * Real.pi ^ 2 * (Real.sqrt t / 4) ^ 2 * (n + 1 : ℝ) ^ 2) *
    Real.cos (2 * Real.pi * (n + 1 : ℝ) * (-(x - y) / 4))
  set f₂ := fun n : ℕ ↦ Real.exp (-2 * Real.pi ^ 2 * (Real.sqrt t / 4) ^ 2 * (n + 1 : ℝ) ^ 2) *
    Real.cos (2 * Real.pi * (n + 1 : ℝ) * (-(x + y + 2) / 4))
  have htsum : (∑' n, (f₁ n + sgn * f₂ n)) = ∑' n : ℕ,
      Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        (Real.cos (2 * Real.pi * (n + 1 : ℝ) * (-(x - y) / 4)) +
          sgn * Real.cos (2 * Real.pi * (n + 1 : ℝ) * (-(x + y + 2) / 4))) :=
    tsum_congr fun n ↦ by
      dsimp only [f₁, f₂]
      rw [show -2 * Real.pi ^ 2 * (Real.sqrt t / 4) ^ 2 * (n + 1 : ℝ) ^ 2 =
          -((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t by field_simp; rw [hsq]; ring]; ring
  rw [show p * (q * (1 + 2 * ∑' n, f₁ n) + sgn * (q * (1 + 2 * ∑' n, f₂ n))) =
      (p * q) * ((1 + sgn) + 2 * ((∑' n, f₁ n) + (∑' n, sgn * f₂ n))) by rw [tsum_mul_left]; ring,
    hnorm, ← Summable.tsum_add hs1 hs2, htsum]

/-- Cosine spectral representation of the reflected Brownian motion transition kernel
$p_X(t; x, y)$ for all $x, y \in \mathbb{R}$ and $t > 0$. -/
theorem spectral_rep_RBM (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    pX t x y = (1 / 2) * (1 / 2 + ∑' n : ℕ,
      Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.cos ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)) := by
  rw [pX_apply, (summable_exp_sub_image x y ht).tsum_add (summable_exp_add_image x y ht),
    ← one_mul (∑' n : ℤ, Real.exp (-(x + y + 4 * (n : ℝ) + 2) ^ 2 / (2 * t))),
    poisson_image_combination x y ht 1]
  have htsum : (∑' n : ℕ, Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
      (Real.cos (2 * Real.pi * (n + 1 : ℝ) * (-(x - y) / 4)) +
        1 * Real.cos (2 * Real.pi * (n + 1 : ℝ) * (-(x + y + 2) / 4)))) =
      2 * ∑' n : ℕ, Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.cos ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    set A : ℝ := (n + 1 : ℝ) * Real.pi * (x + 1) / 2
    set B : ℝ := (n + 1 : ℝ) * Real.pi * (y + 1) / 2
    rw [show 2 * Real.pi * (n + 1 : ℝ) * (-(x - y) / 4) = B - A by simp only [A, B]; ring,
      show 2 * Real.pi * (n + 1 : ℝ) * (-(x + y + 2) / 4) = -(A + B) by simp only [A, B]; ring,
      Real.cos_neg, Real.cos_sub, Real.cos_add]; ring
  rw [htsum]; ring

/-- Sine spectral representation of the killed Brownian motion sub-probability transition kernel
$p_Y(t; x, y)$ for all $x, y \in \mathbb{R}$ and $t > 0$. -/
theorem spectral_rep_KBM (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    pY t x y = (1 / 2) * ∑' n : ℕ,
      Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) := by
  rw [pY_apply, (summable_exp_sub_image x y ht).tsum_sub (summable_exp_add_image x y ht),
    sub_eq_add_neg, ← neg_one_mul, poisson_image_combination x y ht (-1)]
  have htsum : (∑' n : ℕ, Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
      (Real.cos (2 * Real.pi * (n + 1 : ℝ) * (-(x - y) / 4)) +
        (-1) * Real.cos (2 * Real.pi * (n + 1 : ℝ) * (-(x + y + 2) / 4)))) =
      2 * ∑' n : ℕ, Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    set A : ℝ := (n + 1 : ℝ) * Real.pi * (x + 1) / 2
    set B : ℝ := (n + 1 : ℝ) * Real.pi * (y + 1) / 2
    rw [show 2 * Real.pi * (n + 1 : ℝ) * (-(x - y) / 4) = B - A by simp only [A, B]; ring,
      show 2 * Real.pi * (n + 1 : ℝ) * (-(x + y + 2) / 4) = -(A + B) by simp only [A, B]; ring,
      Real.cos_neg, Real.cos_sub, Real.cos_add]; ring
  rw [htsum]; ring

end Papers.arxiv_2303_05942

end
end
