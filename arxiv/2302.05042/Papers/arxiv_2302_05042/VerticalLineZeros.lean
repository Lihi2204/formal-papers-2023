module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Senping Luo, Juncheng Wei, "On lattice
   hexagonal crystallization for non-monotone potentials", arXiv:2302.05042,
   https://arxiv.org/abs/2302.05042, DOI: https://doi.org/10.1063/5.0200485. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05042.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Vertical-Line Zero Identities and Theta-Series Expansions

This module formalizes the zero identities of
$\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ along the two critical lines
$\alpha = 1$ and $y = \frac{\sqrt{3}}{2}$, the theta-function and double-sum expansions of
$\partial_y \mathcal{W}_{1/(2\pi)}$ with restored prefactor $\pi^{-1} \alpha^{-5/2}$, and
the $n \ge 2$ tail dominance estimate on $\alpha \in [1, 7]$, $y \ge \frac{\sqrt{3}}{2}$ under
standard Lean axioms.

## Source correspondence

- `Lattice-Hex-2023-02-09.tex` (`arXiv:2302.05042`):
  - Section 4: `\label{Lemma41}` (`lemma41_zero_alpha_one`, `lemma41_zero_hexagonal_im`),
    `\label{Lemma46}` (`lemma46_repaired`), `\label{Lemma45}` (`lemma45_repaired`),
    and `\label{Lemma47}` (`lemma47`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05042

open Filter Set Topology
open scoped Real UpperHalfPlane

/-! ### 1. Zero Properties of $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ -/

/-- Vanishing of $\partial_y \mathcal{W}_{1/(2\pi)}(1; \frac{1}{2} + i y) = 0$ for all $y > 0$,
directly from the identical vanishing $\mathcal{W}_{1/(2\pi)}(1; z) = 0$. -/
theorem lemma41_zero_alpha_one {y : ℝ} (hy : 0 < y) :
    deriv (fun t : ℝ ↦
      W (1 / (2 * Real.pi)) 1 (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
      y = 0 := by
  have hev : (fun t : ℝ ↦
      W (1 / (2 * Real.pi)) 1 (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
      =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    have him : 0 < (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).im := by simpa using ht
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    exact W_one_div_two_pi_one ⟨(1 / 2 : ℝ) + (t : ℂ) * Complex.I, him⟩
  rw [hev.deriv_eq]
  simp

/-- Vanishing of $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i \frac{\sqrt{3}}{2})
= 0$ for all $\alpha > 0$. -/
theorem lemma41_zero_hexagonal_im {α : ℝ} (hα : 0 < α) :
    deriv (fun t : ℝ ↦
      W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
      (Real.sqrt 3 / 2) = 0 :=
  deriv_W_im_hexagonalPoint hα (1 / (2 * Real.pi))

/-! ### 2. Theta-Function Expansion of $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; x + i y)$ -/

private lemma summable_nat_pow_mul_exp_neg_pi {k : ℕ} {X : ℝ} (hX : 0 < X) :
    Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X) := by
  simpa using Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat k hX 0

private lemma abs_tsum_pow_cos_le_of_le (k : ℕ) {X₀ X : ℝ} (hX₀ : 0 < X₀) (hX : X₀ ≤ X) (Y : ℝ) :
    |∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * Y)| ≤
      ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X₀) := by
  have hs := Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat k (lt_of_lt_of_le hX₀ hX) Y
  refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum (fun m ↦ ?_) (summable_nat_pow_mul_exp_neg_pi (k := k) hX₀))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X) ≤
      Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X₀) :=
    Real.exp_le_exp.mpr (by
      have hp : 0 ≤ Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
      nlinarith only [hp, hX])
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans
    (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp (by positivity))

private lemma abs_jacobiTheta₂Cos_le_of_le {X₀ X : ℝ} (hX₀ : 0 < X₀) (hX : X₀ ≤ X) (Y : ℝ) :
    |Real.jacobiTheta₂Cos X Y| ≤
      1 + 2 * ∑' m : ℕ, Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X₀) := by
  rw [Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum (lt_of_lt_of_le hX₀ hX) Y]
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, abs_mul, abs_of_pos two_pos]
  gcongr; simpa using abs_tsum_pow_cos_le_of_le 0 hX₀ hX Y

private lemma abs_deriv_fst_jacobiTheta₂Cos_le_of_le {X₀ X : ℝ} (hX₀ : 0 < X₀) (hX : X₀ ≤ X)
    (Y : ℝ) :
    |deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t Y) X| ≤
      2 * Real.pi *
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X₀) := by
  rw [Real.deriv_jacobiTheta₂Cos_left (lt_of_lt_of_le hX₀ hX) Y, abs_mul, abs_mul,
    abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (abs_tsum_pow_cos_le_of_le 2 hX₀ hX Y) (by positivity)

private lemma abs_deriv2_fst_jacobiTheta₂Cos_le_of_le {X₀ X : ℝ} (hX₀ : 0 < X₀) (hX : X₀ ≤ X)
    (Y : ℝ) :
    |deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u Y) t) X| ≤
      2 * Real.pi ^ 2 *
        ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X₀) := by
  rw [Real.deriv_left_deriv_jacobiTheta₂Cos_left_eq_tsum_nat (lt_of_lt_of_le hX₀ hX) Y, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi ^ 2)]
  exact mul_le_mul_of_nonneg_left (abs_tsum_pow_cos_le_of_le 4 hX₀ hX Y) (by positivity)

private lemma summable_int_pow_exp_mul_bounded {k : ℕ} {α y C : ℝ} (hα : 0 < α) (hy : 0 < y)
    {φ : ℤ → ℝ} (hφ : ∀ n : ℤ, |φ n| ≤ C) :
    Summable fun n : ℤ ↦ (n : ℝ) ^ k * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * φ n := by
  have hdom : Summable fun n : ℤ ↦
      |(n : ℝ)| ^ k * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * C :=
    ((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int k (mul_pos hα hy)).mul_right C).congr
      fun n ↦ by
        rw [show -Real.pi * (n : ℝ) ^ 2 * (α * y) = -α * Real.pi * y * (n : ℝ) ^ 2 by ring]
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hφ n) (by positivity)

private lemma W_one_div_two_pi_jacobiTheta₂Cos {α y : ℝ} (hα : 0 < α) (hy : 0 < y) (x : ℝ) :
    W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) * y ^ (3 / 2 : ℝ) *
        (Real.pi * α ^ 2 *
            ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
              Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * x) +
          ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
            deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * x)) (y / α)) := by
  let z : ℍ := UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I)
  have him : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
  have hz_eq : z = ⟨(x : ℂ) + (y : ℂ) * Complex.I, him⟩ :=
    UpperHalfPlane.ofComplex_apply_of_im_pos him
  have hz_re : z.re = x := by rw [hz_eq]; simp
  have hz_im : z.im = y := by rw [hz_eq]; simp
  have hX₀ : 0 < y / (2 * α) := by positivity
  let C₀ := 1 + 2 * ∑' m : ℕ, Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (y / (2 * α)))
  let C₁ := 2 * Real.pi *
    ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (y / (2 * α)))
  let g : ℤ → ℝ → ℝ := fun n t ↦
    Real.exp (-t * Real.pi * y * (n : ℝ) ^ 2) * Real.jacobiTheta₂Cos (y / t) ((n : ℝ) * x)
  let g' : ℤ → ℝ → ℝ := fun n t ↦
    -Real.pi * y * (n : ℝ) ^ 2 * Real.exp (-t * Real.pi * y * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / t) ((n : ℝ) * x) -
      (y / t ^ 2) * Real.exp (-t * Real.pi * y * (n : ℝ) ^ 2) *
        deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * x)) (y / t)
  let u : ℤ → ℝ := fun n ↦
    Real.pi * y * |(n : ℝ)| ^ 2 * Real.exp (-(α / 2) * Real.pi * y * (n : ℝ) ^ 2) * C₀ +
      (y / (α / 2) ^ 2) * Real.exp (-(α / 2) * Real.pi * y * (n : ℝ) ^ 2) * C₁
  have hu : Summable u := by
    have h1 := ((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int 2
      (by positivity : 0 < α / 2 * y)).mul_left (Real.pi * y)).mul_right C₀
    have h2 := ((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int 0
      (by positivity : 0 < α / 2 * y)).mul_left (y / (α / 2) ^ 2)).mul_right C₁
    exact (h1.add h2).congr fun n ↦ by
      simp only [u, pow_zero, one_mul,
        show -Real.pi * (n : ℝ) ^ 2 * (α / 2 * y) = -(α / 2) * Real.pi * y * (n : ℝ) ^ 2 by ring]
      ring
  have hS_deriv : HasDerivAt (fun t : ℝ ↦ ∑' n : ℤ, g n t) (∑' n : ℤ, g' n α) α := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (α / 2) (2 * α)) (y₀ := α) hu isOpen_Ioo
      isPreconnected_Ioo ?_ ?_ ⟨by linarith only [hα], by linarith only [hα]⟩
      ((Real.summable_exp_neg_pi_mul_sq_mul_jacobiTheta₂Cos hα z).congr fun n ↦ by
        simp [g, hz_re, hz_im]) ⟨by linarith only [hα], by linarith only [hα]⟩
    · intro n t ht
      have ht_pos : 0 < t := lt_trans (by positivity) ht.1
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * Real.pi * y * (n : ℝ) ^ 2))
          (Real.exp (-t * Real.pi * y * (n : ℝ) ^ 2) * (-Real.pi * y * (n : ℝ) ^ 2)) t :=
        ((((hasDerivAt_id t).mul_const (-Real.pi * y * (n : ℝ) ^ 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by ring)).exp
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.jacobiTheta₂Cos (y / s) ((n : ℝ) * x))
          (deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * x)) (y / t) * (-y / t ^ 2)) t := by
        have ho := Real.hasDerivAt_jacobiTheta₂Cos_left (div_pos hy ht_pos) ((n : ℝ) * x)
        rw [← ho.deriv] at ho
        exact ho.comp t ((((hasDerivAt_inv ht_pos.ne').const_mul y).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ (div_eq_mul_inv y s).symm)).congr_deriv (by ring))
      exact (h1.mul h2).congr_deriv (by dsimp [g']; ring)
    · intro n t ht
      have ht_pos : 0 < t := lt_trans (by positivity) ht.1
      have hyt : y / (2 * α) ≤ y / t := div_le_div_of_nonneg_left hy.le ht_pos ht.2.le
      have hexp : Real.exp (-t * Real.pi * y * (n : ℝ) ^ 2) ≤
          Real.exp (-(α / 2) * Real.pi * y * (n : ℝ) ^ 2) :=
        Real.exp_le_exp.mpr (by
          have hp : 0 ≤ Real.pi * y * (n : ℝ) ^ 2 := by positivity
          nlinarith only [hp, ht.1])
      have hsq : y / t ^ 2 ≤ y / (α / 2) ^ 2 :=
        div_le_div_of_nonneg_left hy.le (by positivity) (by nlinarith only [ht.1, ht_pos, hα])
      rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
          abs_of_pos hy, abs_pow, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
          (abs_jacobiTheta₂Cos_le_of_le hX₀ hyt _) (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_mul, abs_of_pos (div_pos hy (sq_pos_of_pos ht_pos)),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity))
          (abs_deriv_fst_jacobiTheta₂Cos_le_of_le hX₀ hyt _) (abs_nonneg _) (by positivity)
  have hsqrt_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (y / t))
      (-(1 / (2 * α)) * Real.sqrt (y / α)) α := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ y / t) (-y / α ^ 2) α :=
      (((hasDerivAt_inv hα.ne').const_mul y).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (div_eq_mul_inv y s).symm)).congr_deriv (by ring)
    refine (((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
      (Or.inl (div_pos hy hα).ne')).comp α hdiv).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ Real.sqrt_eq_rpow (y / t))).congr_deriv ?_
    have hpos : 0 < Real.sqrt (y / α) := Real.sqrt_pos.mpr (div_pos hy hα)
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (div_pos hy hα).le,
      ← Real.sqrt_eq_rpow]
    have hsq_eq : Real.sqrt (y / α) ^ 2 = y / α := Real.sq_sqrt (div_pos hy hα).le
    field_simp [hα.ne', hpos.ne']; rw [hsq_eq]; field_simp [hα.ne']
  have hθ_eq : (fun t : ℝ ↦ Real.sqrt (y / t) * ∑' n : ℤ, g n t) =ᶠ[𝓝 α]
      fun t : ℝ ↦ Real.latticeTheta t z := by
    filter_upwards [isOpen_Ioi.mem_nhds hα] with t ht
    rw [Real.latticeTheta_eq_tsum_jacobiTheta₂Cos ht z, hz_re, hz_im]
  have hs_a : Summable fun n : ℤ ↦ -Real.pi * y * (n : ℝ) ^ 2 *
      Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * x) :=
    ((summable_int_pow_exp_mul_bounded (k := 2) hα hy fun n ↦
      abs_jacobiTheta₂Cos_le_of_le (div_pos hy hα) le_rfl ((n : ℝ) * x)).mul_left
      (-Real.pi * y)).congr fun n ↦ by ring
  have hs_b : Summable fun n : ℤ ↦ (y / α ^ 2) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
      deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * x)) (y / α) :=
    ((summable_int_pow_exp_mul_bounded (k := 0) hα hy fun n ↦
      abs_deriv_fst_jacobiTheta₂Cos_le_of_le (div_pos hy hα) le_rfl ((n : ℝ) * x)).mul_left
      (y / α ^ 2)).congr fun n ↦ by simp [mul_assoc]
  have hg'_tsum : (∑' n : ℤ, g' n α) =
      -Real.pi * y * (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * x)) -
        (y / α ^ 2) * (∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
          deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * x)) (y / α)) := by
    refine (tsum_congr fun n ↦ by dsimp only [g']).trans ((hs_a.tsum_sub hs_b).trans ?_)
    congr 1 <;> (rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring)
  rw [show UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * Complex.I) = z from rfl,
    W_eq_neg_one_div_pi_mul_deriv_sub hα (1 / (2 * Real.pi)) z,
    ((hsqrt_deriv.mul hS_deriv).congr_of_eventuallyEq hθ_eq.symm).deriv,
    show Real.latticeTheta α z = Real.sqrt (y / α) * ∑' n : ℤ, g n α by
      rw [Real.latticeTheta_eq_tsum_jacobiTheta₂Cos hα z, hz_re, hz_im],
    hg'_tsum, show y ^ (3 / 2 : ℝ) = y * Real.sqrt y by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one,
        Real.sqrt_eq_rpow],
    show α ^ (-(5 / 2 : ℝ)) = (α ^ 2 * Real.sqrt α)⁻¹ by
      rw [Real.rpow_neg hα.le, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hα,
        Real.rpow_two, Real.sqrt_eq_rpow], Real.sqrt_div hy.le]
  have hsqα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  generalize (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
    Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * x)) = S1
  generalize (∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
    deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * x)) (y / α)) = S2
  field_simp [Real.pi_ne_zero, hα.ne', hsqα]; ring

private lemma hasDerivAt_tsum_exp_mul_phi {k : ℕ} {α y C₀ C₁ : ℝ} (hα : 0 < α) (hy : 0 < y)
    {φ φ' : ℤ → ℝ → ℝ} (hφ : ∀ n t, 0 < t → HasDerivAt (φ n) (φ' n t) t)
    (hC₀ : ∀ n t, (y / 2) / α ≤ t → |φ n t| ≤ C₀)
    (hC₁ : ∀ n t, (y / 2) / α ≤ t → |φ' n t| ≤ C₁) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' n : ℤ, (n : ℝ) ^ k * Real.exp (-α * Real.pi * t * (n : ℝ) ^ 2) *
        φ n (t / α))
      (-α * Real.pi * (∑' n : ℤ, (n : ℝ) ^ (k + 2) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
          φ n (y / α)) +
        (1 / α) * (∑' n : ℤ, (n : ℝ) ^ k * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
          φ' n (y / α))) y := by
  let g : ℤ → ℝ → ℝ := fun n t ↦
    (n : ℝ) ^ k * Real.exp (-α * Real.pi * t * (n : ℝ) ^ 2) * φ n (t / α)
  let g' : ℤ → ℝ → ℝ := fun n t ↦
    -α * Real.pi * (n : ℝ) ^ (k + 2) * Real.exp (-α * Real.pi * t * (n : ℝ) ^ 2) * φ n (t / α) +
      (1 / α) * (n : ℝ) ^ k * Real.exp (-α * Real.pi * t * (n : ℝ) ^ 2) * φ' n (t / α)
  let u : ℤ → ℝ := fun n ↦
    α * Real.pi * |(n : ℝ)| ^ (k + 2) * Real.exp (-α * Real.pi * (y / 2) * (n : ℝ) ^ 2) * C₀ +
      (1 / α) * |(n : ℝ)| ^ k * Real.exp (-α * Real.pi * (y / 2) * (n : ℝ) ^ 2) * C₁
  have hu : Summable u := by
    have h1 := ((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int (k + 2)
      (by positivity : 0 < α * (y / 2))).mul_left (α * Real.pi)).mul_right C₀
    have h2 := ((Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int k
      (by positivity : 0 < α * (y / 2))).mul_left (1 / α)).mul_right C₁
    exact (h1.add h2).congr fun n ↦ by
      simp only [u, show -Real.pi * (n : ℝ) ^ 2 * (α * (y / 2)) =
        -α * Real.pi * (y / 2) * (n : ℝ) ^ 2 by ring]; ring
  have hg_sum : Summable fun n : ℤ ↦ g n y :=
    summable_int_pow_exp_mul_bounded hα hy fun n ↦
      hC₀ n (y / α) (div_le_div_of_nonneg_right (by linarith) hα.le)
  have hderiv : HasDerivAt (fun t : ℝ ↦ ∑' n : ℤ, g n t) (∑' n : ℤ, g' n y) y := by
    refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (y / 2) (2 * y)) (y₀ := y) hu isOpen_Ioo
      isPreconnected_Ioo ?_ ?_ ⟨by linarith only [hy], by linarith only [hy]⟩ hg_sum
      ⟨by linarith only [hy], by linarith only [hy]⟩
    · intro n t ht
      have ht_pos : 0 < t := lt_trans (by positivity) ht.1
      have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) ^ k * Real.exp (-α * Real.pi * s * (n : ℝ) ^ 2))
          ((n : ℝ) ^ k * (Real.exp (-α * Real.pi * t * (n : ℝ) ^ 2) *
            (-α * Real.pi * (n : ℝ) ^ 2))) t :=
        ((((hasDerivAt_id t).const_mul (-α * Real.pi)).mul_const ((n : ℝ) ^ 2)).congr_deriv
          (by ring)).exp.const_mul ((n : ℝ) ^ k)
      have h2 := ((hφ n (t / α) (div_pos ht_pos hα)).comp t
        ((hasDerivAt_id t).div_const α)).congr_deriv (by ring : _ = φ' n (t / α) * (1 / α))
      exact (h1.mul h2).congr_deriv (by dsimp [g']; rw [pow_add]; ring)
    · intro n t ht
      have hta : (y / 2) / α ≤ t / α := div_le_div_of_nonneg_right ht.1.le hα.le
      have hexp : Real.exp (-α * Real.pi * t * (n : ℝ) ^ 2) ≤
          Real.exp (-α * Real.pi * (y / 2) * (n : ℝ) ^ 2) :=
        Real.exp_le_exp.mpr (by
          have hp : 0 ≤ α * Real.pi * (n : ℝ) ^ 2 := by positivity
          nlinarith only [hp, ht.1])
      rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hα,
          abs_of_pos Real.pi_pos, abs_pow, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
          (hC₀ n (t / α) hta) (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hα), abs_pow,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
          (hC₁ n (t / α) hta) (abs_nonneg _) (by positivity)
  have hsa : Summable fun n : ℤ ↦ -α * Real.pi * (n : ℝ) ^ (k + 2) *
      Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * φ n (y / α) :=
    ((summable_int_pow_exp_mul_bounded (k := k + 2) hα hy fun n ↦
        hC₀ n (y / α) (div_le_div_of_nonneg_right (by linarith) hα.le)).mul_left
      (-α * Real.pi)).congr fun n ↦ by ring
  have hsb : Summable fun n : ℤ ↦ (1 / α) * (n : ℝ) ^ k *
      Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * φ' n (y / α) :=
    ((summable_int_pow_exp_mul_bounded (k := k) hα hy fun n ↦
        hC₁ n (y / α) (div_le_div_of_nonneg_right (by linarith) hα.le)).mul_left
      (1 / α)).congr fun n ↦ by ring
  refine hderiv.congr_deriv
    ((tsum_congr fun n ↦ by dsimp only [g']).trans ((hsa.tsum_add hsb).trans ?_))
  congr 1 <;> (rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring)

/-- Theta-function expansion of $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; x + i y)$ for
$\alpha > 0$, $y > 0$, and $x \in \mathbb{R}$, with the positive prefactor
$\pi^{-1} \alpha^{-5/2}$ restored. -/
theorem lemma46_repaired {α y : ℝ} (hα : 0 < α) (hy : 0 < y) (x : ℝ) :
    deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((x : ℂ) + (t : ℂ) * Complex.I))) y =
      (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) *
        ((3 / 2) * Real.sqrt y *
            (Real.pi * α ^ 2 *
                ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
                  Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * x) +
              ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
                deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * x)) (y / α)) +
          y ^ (3 / 2 : ℝ) *
            (-Real.pi ^ 2 * α ^ 3 *
                ∑' n : ℤ, (n : ℝ) ^ 4 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
                  Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * x) +
              (1 / α) *
                ∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
                  deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * x)) t)
                    (y / α))) := by
  have hX₀ : 0 < (y / 2) / α := by positivity
  have hf₀ := hasDerivAt_tsum_exp_mul_phi (k := 2) hα hy
    (φ := fun n t ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * x))
    (φ' := fun n t ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * x)) t)
    (fun n t ht ↦ by
      have ho := Real.hasDerivAt_jacobiTheta₂Cos_left ht ((n : ℝ) * x); rwa [← ho.deriv] at ho)
    (fun n t ht ↦ abs_jacobiTheta₂Cos_le_of_le hX₀ ht _)
    (fun n t ht ↦ abs_deriv_fst_jacobiTheta₂Cos_le_of_le hX₀ ht _)
  have hf₁ := hasDerivAt_tsum_exp_mul_phi (k := 0) hα hy
    (φ := fun n t ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * x)) t)
    (φ' := fun n t ↦ deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦
      Real.jacobiTheta₂Cos u ((n : ℝ) * x)) s) t)
    (fun n t ht ↦ by
      have ho := Real.hasDerivAt_deriv_jacobiTheta₂Cos_left_left ht ((n : ℝ) * x)
      rwa [← ho.deriv] at ho)
    (fun n t ht ↦ abs_deriv_fst_jacobiTheta₂Cos_le_of_le hX₀ ht _)
    (fun n t ht ↦ abs_deriv2_fst_jacobiTheta₂Cos_le_of_le hX₀ ht _)
  simp only [pow_zero, one_mul, zero_add] at hf₁
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) ((3 / 2) * Real.sqrt y) y :=
    (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hy.ne')).congr_deriv (by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow])
  have hev : (fun t : ℝ ↦ (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) *
      (t ^ (3 / 2 : ℝ) * (Real.pi * α ^ 2 *
          (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * t * (n : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (t / α) ((n : ℝ) * x)) +
        ∑' n : ℤ, Real.exp (-α * Real.pi * t * (n : ℝ) ^ 2) *
          deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * x)) (t / α)))) =ᶠ[𝓝 y]
      fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((x : ℂ) + (t : ℂ) * Complex.I)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    rw [W_one_div_two_pi_jacobiTheta₂Cos hα ht x]; ring
  rw [(((hrpow.mul ((hf₀.const_mul (Real.pi * α ^ 2)).add hf₁)).const_mul
    ((1 / Real.pi) * α ^ (-(5 / 2 : ℝ)))).congr_of_eventuallyEq hev.symm).deriv]
  simp only [Pi.add_apply]; congr 1
  have hc : Real.pi * α ^ 2 * (1 / α) + (-α * Real.pi) = 0 := by field_simp [hα.ne']; ring
  linear_combination y ^ (3 / 2 : ℝ) *
    (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
      deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * x)) (y / α)) * hc

/-! ### 3. Double-Sum Expansion Along $\mathrm{Re}\, z = \frac{1}{2}$ -/

private lemma tsum_int_even_eq_zero_add_two_tsum_nat {f : ℤ → ℝ} (hf : Summable f)
    (heven : ∀ n : ℤ, f (-n) = f n) :
    (∑' n : ℤ, f n) = f 0 + 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hf,
    tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ f (k : ℤ))]
  simp only [two_smul, two_mul]

private lemma cos_two_pi_mul_half (m n : ℕ) :
    Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 / 2))) =
      (-1 : ℝ) ^ ((m + 1) * (n + 1)) := by
  have harg : 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (1 / 2)) =
      (((m + 1) * (n + 1) : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [harg, Real.cos_nat_mul_pi]

private lemma summable_double_nat_pow_exp (k : ℕ) {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℕ × ℕ ↦ ((p.1 + 1 : ℕ) : ℝ) ^ k *
      Real.exp (-Real.pi * y * (((p.1 + 1 : ℕ) : ℝ) ^ 2 * α + ((p.2 + 1 : ℕ) : ℝ) ^ 2 / α)) := by
  have h1 : Summable fun n : ℕ ↦
      ‖((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (α * y))‖ :=
    (summable_nat_pow_mul_exp_neg_pi (k := k) (mul_pos hα hy)).congr fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2_raw : Summable fun m : ℕ ↦ Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (y / α)) := by
    simpa using summable_nat_pow_mul_exp_neg_pi (k := 0) (div_pos hy hα)
  have h2 : Summable fun m : ℕ ↦ ‖Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (y / α))‖ :=
    h2_raw.congr fun m ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (summable_mul_of_summable_norm h1 h2).congr fun p ↦ by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma summable_double_nat_sign_pow_exp (k : ℕ) {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℕ × ℕ ↦ (-1 : ℝ) ^ ((p.2 + 1) * (p.1 + 1)) * ((p.1 + 1 : ℕ) : ℝ) ^ k *
      Real.exp (-Real.pi * y * (((p.1 + 1 : ℕ) : ℝ) ^ 2 * α + ((p.2 + 1 : ℕ) : ℝ) ^ 2 / α)) := by
  refine Summable.of_norm_bounded (summable_double_nat_pow_exp k hα hy) fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]

private lemma summable_double_nat_sign_pow_exp_swap (k : ℕ) {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    Summable fun p : ℕ × ℕ ↦ (-1 : ℝ) ^ ((p.2 + 1) * (p.1 + 1)) * ((p.1 + 1 : ℕ) : ℝ) ^ k *
      Real.exp (-Real.pi * y * (((p.2 + 1 : ℕ) : ℝ) ^ 2 * α + ((p.1 + 1 : ℕ) : ℝ) ^ 2 / α)) :=
  (summable_double_nat_sign_pow_exp k (inv_pos.mpr hα) hy).congr fun p ↦ by
    congr 2; field_simp [hα.ne']; ring

private lemma summable_outer_tsum_of_prod {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    Summable fun n : ℕ ↦ ∑' m : ℕ, f (n, m) := by
  have hg : Summable (fun x : (Σ _ : ℕ, ℕ) ↦ f (x.1, x.2)) :=
    hf.comp_injective (fun a b h ↦ by cases a; cases b; simp_all)
  exact (hg.hasSum.sigma (fun n ↦ (hf.prod_factor n).hasSum)).summable

/-- Double-sum expansion of $\partial_y \mathcal{W}_{1/(2\pi)}(\alpha; \frac{1}{2} + i y)$ for
$\alpha > 0$ and $y > 0$, with the positive prefactor $\pi^{-1} \alpha^{-5/2}$ restored. -/
theorem lemma45_repaired {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    deriv (fun t : ℝ ↦
        W (1 / (2 * Real.pi)) α (UpperHalfPlane.ofComplex ((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))
        y =
      (1 / Real.pi) * α ^ (-(5 / 2 : ℝ)) *
        ((3 / 2) * Real.sqrt y *
            (-2 * Real.pi *
                ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
                  (Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α) -
                    α ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α)) +
              4 * Real.pi *
                ∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
                  (α ^ 2 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                      ((m + 1 : ℕ) : ℝ) ^ 2 / α)) -
                    Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                      ((n + 1 : ℕ) : ℝ) ^ 2 / α)))) +
          y ^ (3 / 2 : ℝ) *
            ((2 * Real.pi ^ 2 / α) *
                ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 *
                  (Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α) -
                    α ^ 4 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α)) +
              (4 * Real.pi ^ 2 / α) *
                ∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
                  (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                      ((n + 1 : ℕ) : ℝ) ^ 2 / α)) -
                    α ^ 4 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                      ((m + 1 : ℕ) : ℝ) ^ 2 / α))))) := by
  have hyα : 0 < y / α := div_pos hy hα
  rw [lemma46_repaired hα hy (1 / 2)]; congr 1
  have hS_th : ∀ k : ℕ, k ≠ 0 →
      (∑' n : ℤ, (n : ℝ) ^ (2 * k) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * (1 / 2))) =
        2 * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (2 * k) *
              Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α)) +
          4 * (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) *
              ((n + 1 : ℕ) : ℝ) ^ (2 * k) *
              Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                ((m + 1 : ℕ) : ℝ) ^ 2 / α))) := fun k hk ↦ by
    have hev : ∀ n : ℤ,
        ((-n : ℤ) : ℝ) ^ (2 * k) * Real.exp (-α * Real.pi * y * ((-n : ℤ) : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (y / α) (((-n : ℤ) : ℝ) * (1 / 2)) =
        (n : ℝ) ^ (2 * k) * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
          Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * (1 / 2)) := fun n ↦ by
      push_cast; rw [show -(n : ℝ) * (1 / 2) = -((n : ℝ) * (1 / 2)) by ring,
        Real.jacobiTheta₂Cos_neg_right, neg_sq, pow_mul, neg_sq, ← pow_mul]
    rw [tsum_int_even_eq_zero_add_two_tsum_nat (summable_int_pow_exp_mul_bounded (k := 2 * k) hα hy
      fun n ↦ abs_jacobiTheta₂Cos_le_of_le (div_pos hy hα) le_rfl ((n : ℝ) * (1 / 2))) hev]
    rw [Int.cast_zero, zero_pow (by positivity : 2 * k ≠ 0), zero_mul, zero_mul, zero_add]
    have hterm : ∀ n : ℕ,
        (((n + 1 : ℕ) : ℤ) : ℝ) ^ (2 * k) *
            Real.exp (-α * Real.pi * y * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) *
            Real.jacobiTheta₂Cos (y / α) ((((n + 1 : ℕ) : ℤ) : ℝ) * (1 / 2)) =
          ((n + 1 : ℕ) : ℝ) ^ (2 * k) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α) +
            2 * ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ (2 * k) *
              Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                ((m + 1 : ℕ) : ℝ) ^ 2 / α)) := fun n ↦ by
      simp only [Int.cast_natCast]; rw [Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hyα, mul_add,
        mul_one, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc (2 : ℝ), ← tsum_mul_left]
      congr 1
      · congr 2; ring
      · congr 1; refine tsum_congr fun m ↦ ?_
        rw [cos_two_pi_mul_half m n, mul_comm (Real.exp _), mul_mul_mul_comm, ← Real.exp_add]
        congr 1 <;> [ring; (congr 1; ring)]
    simp_rw [hterm]
    have hs1 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (2 * k) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α) :=
      (summable_nat_pow_mul_exp_neg_pi (k := 2 * k) (mul_pos hα hy)).congr fun n ↦ by
        congr 2; ring
    have hs2 := (summable_outer_tsum_of_prod
      (summable_double_nat_sign_pow_exp (2 * k) hα hy)).mul_left 2
    rw [hs1.tsum_add hs2, tsum_mul_left]; ring
  have hS_deriv : ∀ (k : ℕ) (c : ℝ) (f : ℝ → ℝ → ℝ),
      (∀ X > 0, ∀ Y, f X (-Y) = f X Y) →
      (∀ X > 0, ∀ Y, f X Y = c * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ k *
        Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * Y)) →
      Summable (fun n : ℤ ↦
        Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * f (y / α) ((n : ℝ) * (1 / 2))) →
      (∑' n : ℤ, Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * f (y / α) ((n : ℝ) * (1 / 2))) =
        c * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k *
            Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α)) +
          2 * c * (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) *
            ((n + 1 : ℕ) : ℝ) ^ k *
            Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
              ((n + 1 : ℕ) : ℝ) ^ 2 / α))) := fun k c f heven_f hseries hsum ↦ by
    have hev : ∀ n : ℤ,
        Real.exp (-α * Real.pi * y * ((-n : ℤ) : ℝ) ^ 2) *
          f (y / α) (((-n : ℤ) : ℝ) * (1 / 2)) =
        Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) * f (y / α) ((n : ℝ) * (1 / 2)) := fun n ↦ by
      push_cast
      rw [neg_sq, show -(n : ℝ) * (1 / 2) = -((n : ℝ) * (1 / 2)) by ring, heven_f (y / α) hyα]
    rw [tsum_int_even_eq_zero_add_two_tsum_nat hsum hev]
    have h0 : Real.exp (-α * Real.pi * y * ((0 : ℤ) : ℝ) ^ 2) *
        f (y / α) (((0 : ℤ) : ℝ) * (1 / 2)) =
        c * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ k *
          Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * y / α) := by
      simp only [Int.cast_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_mul, zero_mul,
        hseries (y / α) hyα 0, Real.cos_zero, mul_one]
      congr 1; exact tsum_congr fun m ↦ by congr 2; ring
    have hterm : ∀ n : ℕ,
        Real.exp (-α * Real.pi * y * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2) *
          f (y / α) ((((n + 1 : ℕ) : ℤ) : ℝ) * (1 / 2)) =
        c * ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((m + 1 : ℕ) : ℝ) ^ k *
          Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
            ((m + 1 : ℕ) : ℝ) ^ 2 / α)) := fun n ↦ by
      simp only [Int.cast_natCast]
      rw [hseries (y / α) hyα, ← mul_assoc, mul_comm _ c, mul_assoc c, ← tsum_mul_left]
      congr 1; refine tsum_congr fun m ↦ ?_
      rw [cos_two_pi_mul_half m n]
      calc Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
            (((m + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (y / α)) *
              (-1 : ℝ) ^ ((m + 1) * (n + 1)))
          = (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((m + 1 : ℕ) : ℝ) ^ k *
              (Real.exp (-α * Real.pi * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
                Real.exp (-Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * (y / α))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    rw [h0]; simp_rw [hterm]; rw [tsum_mul_left]
    let F : ℕ → ℕ → ℝ := fun n m ↦ (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((m + 1 : ℕ) : ℝ) ^ k *
      Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α + ((m + 1 : ℕ) : ℝ) ^ 2 / α))
    have hF : Summable (Function.uncurry F) :=
      ((summable_double_nat_sign_pow_exp_swap k hα hy).prod_symm).congr fun p ↦ by
        dsimp only [Function.uncurry, F, Prod.swap]; rw [mul_comm (p.1 + 1) (p.2 + 1)]
    have hcomm : (∑' n : ℕ, ∑' m : ℕ, F n m) =
        ∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ k *
          Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
            ((n + 1 : ℕ) : ℝ) ^ 2 / α)) :=
      hF.tsum_comm.symm.trans (tsum_congr fun n ↦ tsum_congr fun m ↦ by
        dsimp only [F]; rw [mul_comm (n + 1) (m + 1)])
    rw [show (∑' n : ℕ, ∑' m : ℕ, F n m) = _ from hcomm]; ring
  have hs_d1 : Summable fun n : ℤ ↦
      Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t ((n : ℝ) * (1 / 2))) (y / α) := by
    simpa only [pow_zero, one_mul] using summable_int_pow_exp_mul_bounded (k := 0) hα hy
      (hφ := fun n ↦ abs_deriv_fst_jacobiTheta₂Cos_le_of_le hyα le_rfl ((n : ℝ) * (1 / 2)))
  have hS_d1 := hS_deriv 2 (-2 * Real.pi)
    (fun X Y ↦ deriv (fun t : ℝ ↦ Real.jacobiTheta₂Cos t Y) X)
    (fun X _ Y ↦ congrArg (fun g : ℝ → ℝ ↦ deriv g X)
      (funext fun t ↦ Real.jacobiTheta₂Cos_neg_right t Y))
    (fun X hX Y ↦ Real.deriv_jacobiTheta₂Cos_left hX Y) hs_d1
  have hs_d2 : Summable fun n : ℤ ↦
      Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u ((n : ℝ) * (1 / 2))) t)
          (y / α) := by
    simpa only [pow_zero, one_mul] using summable_int_pow_exp_mul_bounded (k := 0) hα hy
      (hφ := fun n ↦ abs_deriv2_fst_jacobiTheta₂Cos_le_of_le hyα le_rfl ((n : ℝ) * (1 / 2)))
  have hS_d2 := hS_deriv 4 (2 * Real.pi ^ 2)
    (fun X Y ↦ deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ Real.jacobiTheta₂Cos u Y) t) X)
    (fun X _ Y ↦ congrArg (fun g : ℝ → ℝ ↦ deriv g X) (funext fun t ↦
      congrArg (fun g : ℝ → ℝ ↦ deriv g t) (funext fun u ↦ Real.jacobiTheta₂Cos_neg_right u Y)))
    (fun X hX Y ↦ Real.deriv_left_deriv_jacobiTheta₂Cos_left_eq_tsum_nat hX Y) hs_d2
  rw [show (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * (1 / 2))) = _ from hS_th 1 one_ne_zero,
    show (∑' n : ℤ, (n : ℝ) ^ 4 * Real.exp (-α * Real.pi * y * (n : ℝ) ^ 2) *
        Real.jacobiTheta₂Cos (y / α) ((n : ℝ) * (1 / 2))) = _ from hS_th 2 two_ne_zero,
    hS_d1, hS_d2]
  have hsing : ∀ (k : ℕ) (c : ℝ),
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k *
          (Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α) -
            c * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α))) =
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α)) -
          c * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k *
            Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α)) := fun k c ↦ by
    have h1 := (summable_nat_pow_mul_exp_neg_pi (k := k) hyα).congr fun n ↦ by rw [← mul_div_assoc]
    have h2 := ((summable_nat_pow_mul_exp_neg_pi (k := k) (mul_pos hα hy)).congr fun n ↦
      show ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (α * y)) =
        ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α) by
        congr 2; ring).mul_left c
    rw [← tsum_mul_left]; exact (tsum_congr fun n ↦ by ring).trans (h1.tsum_sub h2)
  have hdbl : ∀ (k : ℕ) (c₁ c₂ : ℝ),
      (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ k *
          (c₁ * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
              ((m + 1 : ℕ) : ℝ) ^ 2 / α)) -
            c₂ * Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
              ((n + 1 : ℕ) : ℝ) ^ 2 / α)))) =
        c₁ * (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ k *
            Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α + ((m + 1 : ℕ) : ℝ) ^ 2 / α))) -
          c₂ * (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ k *
            Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α + ((n + 1 : ℕ) : ℝ) ^ 2 / α))) :=
    fun k c₁ c₂ ↦ by
      have ha := summable_double_nat_sign_pow_exp k hα hy
      have hb := summable_double_nat_sign_pow_exp_swap k hα hy
      have hrow : ∀ n : ℕ,
          (∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ k *
              (c₁ * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                  ((m + 1 : ℕ) : ℝ) ^ 2 / α)) -
                c₂ * Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                  ((n + 1 : ℕ) : ℝ) ^ 2 / α)))) =
            c₁ * (∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ k *
                Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                  ((m + 1 : ℕ) : ℝ) ^ 2 / α))) -
              c₂ * (∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ k *
                Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                  ((n + 1 : ℕ) : ℝ) ^ 2 / α))) := fun n ↦ by
        rw [← tsum_mul_left, ← tsum_mul_left,
          ← ((ha.prod_factor n).mul_left c₁).tsum_sub ((hb.prod_factor n).mul_left c₂)]
        exact tsum_congr fun m ↦ by ring
      simp_rw [hrow]
      rw [((summable_outer_tsum_of_prod ha).mul_left c₁).tsum_sub
          ((summable_outer_tsum_of_prod hb).mul_left c₂), tsum_mul_left, tsum_mul_left]
  have hdbl2 := hdbl 2 (α ^ 2) 1
  have hdbl4 :
      (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
          (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α + ((n + 1 : ℕ) : ℝ) ^ 2 / α)) -
            α ^ 4 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
              ((m + 1 : ℕ) : ℝ) ^ 2 / α)))) =
        (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
            Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α + ((n + 1 : ℕ) : ℝ) ^ 2 / α))) -
          α ^ 4 * (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
            Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α + ((m + 1 : ℕ) : ℝ) ^ 2 / α))) := by
    have h := hdbl 4 (α ^ 4) 1
    have hneg : ∀ n : ℕ,
        (∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
            (Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α + ((n + 1 : ℕ) : ℝ) ^ 2 / α)) -
              α ^ 4 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                ((m + 1 : ℕ) : ℝ) ^ 2 / α)))) =
          -(∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
            (α ^ 4 * Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α +
                ((m + 1 : ℕ) : ℝ) ^ 2 / α)) -
              1 * Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α +
                ((n + 1 : ℕ) : ℝ) ^ 2 / α)))) := fun n ↦ by
      rw [← tsum_neg]; exact tsum_congr fun m ↦ by ring
    simp_rw [hneg]; rw [tsum_neg, h, one_mul]; ring
  simp only [one_mul] at hdbl2
  rw [hsing 2 (α ^ 2), hsing 4 (α ^ 4), hdbl2, hdbl4]
  simp only [show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl]
  generalize (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α)) = A2
  generalize (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α)) = B2
  generalize (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y * α)) = A4
  generalize (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * y / α)) = B4
  generalize (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
    Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α + ((m + 1 : ℕ) : ℝ) ^ 2 / α))) = C2
  generalize (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 2 *
    Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α + ((n + 1 : ℕ) : ℝ) ^ 2 / α))) = D2
  generalize (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
    Real.exp (-Real.pi * y * (((n + 1 : ℕ) : ℝ) ^ 2 * α + ((m + 1 : ℕ) : ℝ) ^ 2 / α))) = C4
  generalize (∑' n : ℕ, ∑' m : ℕ, (-1 : ℝ) ^ ((m + 1) * (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ 4 *
    Real.exp (-Real.pi * y * (((m + 1 : ℕ) : ℝ) ^ 2 * α + ((n + 1 : ℕ) : ℝ) ^ 2 / α))) = D4
  field_simp [hα.ne']; ring

/-! ### 4. Tail Dominance for $n \ge 2$ on $\alpha \in [1, 7]$, $y \ge \frac{\sqrt{3}}{2}$ -/

private lemma sqrt_three_gt : (1.732 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.732)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma lemma47_bracket_nonneg {α w : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 7) (hw : 10.88 ≤ w) :
    0 ≤ (w / α - 3 / 2) * Real.exp (-w / α) -
      α ^ 2 * (w * α - 3 / 2) * Real.exp (-w * α) := by
  have hα_pos : 0 < α := by linarith
  have hw_pos : 0 < w := by linarith
  rcases le_total α 2 with hα_le2 | hα_ge2
  · let g : ℝ → ℝ := fun t ↦ (w * t ^ 3 - 3 / 2 * t ^ 2) * Real.exp (-w * t)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g
        (t * (-(w * t - 4) * (w * t - 1 / 2) - 1) * Real.exp (-w * t)) t := fun t ↦ by
      have hp1 := ((hasDerivAt_pow 3 t).const_mul w).sub ((hasDerivAt_pow 2 t).const_mul (3 / 2))
      have hp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-w * s)) (Real.exp (-w * t) * (-w)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-w)).exp
      exact (hp1.mul hp2).congr_deriv (by dsimp; ring)
    have hg_anti : AntitoneOn g (Ici (1 / 2 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Ici, mem_Ioi] at ht; rw [(hg_deriv t).deriv]
      have hwt : 5.44 ≤ w * t := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)) (Real.exp_pos _).le
    have hinv_ge : (1 / 2 : ℝ) ≤ 1 / α := by rw [div_le_div_iff₀ two_pos hα_pos]; linarith
    have hinv_le : 1 / α ≤ α := by rw [div_le_iff₀ hα_pos]; nlinarith
    have hg_cmp : g α ≤ g (1 / α) := hg_anti hinv_ge (hinv_ge.trans hinv_le) hinv_le
    have hg1 : g (1 / α) ≤ (w / α - 3 / 2) * Real.exp (-w / α) := by
      rw [show g (1 / α) = (1 / α ^ 2) * ((w / α - 3 / 2) * Real.exp (-w / α)) by
        dsimp only [g]; rw [show -w * (1 / α) = -w / α by ring]; field_simp [hα_pos.ne']]
      have h1 : 1 / α ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have h2 : 0 ≤ (w / α - 3 / 2) * Real.exp (-w / α) := mul_nonneg
        (by rw [le_sub_iff_add_le, zero_add, le_div_iff₀ hα_pos]; linarith) (Real.exp_pos _).le
      nlinarith
    have hgα : g α = α ^ 2 * (w * α - 3 / 2) * Real.exp (-w * α) := by dsimp only [g]; ring
    linarith
  · suffices h : α ^ 2 * (w * α - 3 / 2) * Real.exp (-w * (α - 1 / α)) ≤ w / α - 3 / 2 by
      rw [show Real.exp (-w * α) = Real.exp (-w * (α - 1 / α)) * Real.exp (-w / α) by
        rw [← Real.exp_add]; congr 1; ring]
      nlinarith [Real.exp_pos (-w / α)]
    have hlhs : 1 / 20 ≤ w / α - 3 / 2 := by
      linarith [div_le_div_of_nonneg_left hw_pos.le hα_pos hα₂]
    have hd : 3 / 2 ≤ α - 1 / α := by
      have hinv : 1 / α ≤ 1 / 2 := by rw [div_le_div_iff₀ hα_pos two_pos]; linarith
      linarith
    have hexp_le : Real.exp (-w * (α - 1 / α)) ≤ Real.exp (-(3 / 2 * w)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpol_le : α ^ 2 * (w * α - 3 / 2) ≤ 343 * w := by
      have hα3 : α ^ 3 ≤ 343 := (pow_le_pow_left₀ hα_pos.le hα₂ 3).trans (by norm_num)
      have h1 : α ^ 2 * (w * α - 3 / 2) ≤ α ^ 3 * w := by
        have : 0 ≤ α ^ 2 := by positivity
        linarith [show α ^ 2 * (w * α - 3 / 2) = α ^ 3 * w - 3 / 2 * α ^ 2 by ring]
      exact h1.trans (mul_le_mul_of_nonneg_right hα3 hw_pos.le)
    have hfac := Real.pow_div_factorial_le_exp (3 / 2 * w) (by positivity) 8
    have hpow7 : (268435456 : ℝ) ≤ (3 / 2 * w) ^ 7 :=
      (by norm_num : (268435456 : ℝ) = 16 ^ 7) ▸ pow_le_pow_left₀ (by norm_num) (by linarith) 7
    rw [show ((8 : ℕ).factorial : ℝ) = 40320 from
      by exact_mod_cast (by decide : Nat.factorial 8 = 40320)] at hfac
    have h8 : 268435456 * (3 / 2 * w) ≤ (3 / 2 * w) ^ 8 := by
      rw [show (3 / 2 * w) ^ 8 = (3 / 2 * w) ^ 7 * (3 / 2 * w) by ring]
      exact mul_le_mul_of_nonneg_right hpow7 (by positivity)
    have hrhs : 343 * w * Real.exp (-(3 / 2 * w)) ≤ 1 / 20 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
    exact (mul_le_mul hpol_le hexp_le (Real.exp_pos _).le (by positivity)).trans (hrhs.trans hlhs)

/-- Dominance of the $n \ge 2$ fourth-moment tail over the second-moment tail for
$\alpha \in [1, 7]$ and $y \ge \frac{\sqrt{3}}{2}$. -/
theorem lemma47 {α y : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 7) (hy : Real.sqrt 3 / 2 ≤ y) :
    3 * Real.pi * Real.sqrt y *
        (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 *
          (Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y / α) -
            α ^ 2 * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y * α))) ≤
      2 * y ^ (3 / 2 : ℝ) * (Real.pi ^ 2 / α) *
        (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 4 *
          (Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y / α) -
            α ^ 4 * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y * α))) := by
  have hα_pos : 0 < α := by linarith
  have hy_gt : 0.866 < y := by linarith [sqrt_three_gt]
  have hy_pos : 0 < y := by linarith
  have hy_rpow : y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hy_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hy_rpow, ← tsum_mul_left, ← tsum_mul_left]
  have hsum_shift : ∀ (m : ℕ) (c : ℝ),
      Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ m *
        (Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y / α) -
          c * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y * α)) := fun m c ↦ by
    have h1 := ((summable_nat_pow_mul_exp_neg_pi (k := m) (div_pos hy_pos hα_pos)).comp_injective
      (add_left_injective 1)).congr fun k ↦ show ((k + 1 + 1 : ℕ) : ℝ) ^ m *
        Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * (y / α)) =
        ((k + 2 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y / α) by
        simp only [Nat.add_assoc]; congr 2; push_cast; ring
    have h2 := (((summable_nat_pow_mul_exp_neg_pi (k := m) (mul_pos hy_pos hα_pos)).comp_injective
      (add_left_injective 1)).congr fun k ↦ show ((k + 1 + 1 : ℕ) : ℝ) ^ m *
        Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * (y * α)) =
        ((k + 2 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y * α) by
        simp only [Nat.add_assoc]; congr 2; push_cast; ring).mul_left c
    exact (h1.sub h2).congr fun k ↦ show ((k + 2 : ℕ) : ℝ) ^ m *
        Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y / α) -
        c * (((k + 2 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y * α)) =
        ((k + 2 : ℕ) : ℝ) ^ m * (Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y / α) -
          c * Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y * α)) by ring
  refine ((hsum_shift 2 (α ^ 2)).mul_left _).tsum_le_tsum (fun k ↦ ?_)
    ((hsum_shift 4 (α ^ 4)).mul_left _)
  let n : ℝ := ((k + 2 : ℕ) : ℝ)
  have hn : 2 ≤ n := by dsimp only [n]; exact_mod_cast Nat.le_add_left 2 k
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  let w : ℝ := Real.pi * n ^ 2 * y
  have hw : 10.88 ≤ w := by
    have hpi : 3.1415 < Real.pi := Real.pi_gt_d4
    have hyn : 3.464 ≤ n ^ 2 * y := by nlinarith
    dsimp only [w]; nlinarith
  have hnn : 0 ≤ 2 * Real.pi * Real.sqrt y * n ^ 2 *
      ((w / α - 3 / 2) * Real.exp (-w / α) - α ^ 2 * (w * α - 3 / 2) * Real.exp (-w * α)) :=
    mul_nonneg (by positivity) (lemma47_bracket_nonneg hα₁ hα₂ hw)
  have heq : 2 * (y * Real.sqrt y) * (Real.pi ^ 2 / α) *
        (n ^ 4 * (Real.exp (-w / α) - α ^ 4 * Real.exp (-w * α))) -
      3 * Real.pi * Real.sqrt y * (n ^ 2 * (Real.exp (-w / α) - α ^ 2 * Real.exp (-w * α))) =
      2 * Real.pi * Real.sqrt y * n ^ 2 *
        ((w / α - 3 / 2) * Real.exp (-w / α) - α ^ 2 * (w * α - 3 / 2) * Real.exp (-w * α)) := by
    dsimp only [w]; field_simp [hα_pos.ne']; ring
  rw [show -Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * y = -w by dsimp only [w, n]; ring]
  change 3 * Real.pi * Real.sqrt y * (n ^ 2 * (Real.exp (-w / α) - α ^ 2 * Real.exp (-w * α))) ≤
    2 * (y * Real.sqrt y) * (Real.pi ^ 2 / α) *
      (n ^ 4 * (Real.exp (-w / α) - α ^ 4 * Real.exp (-w * α)))
  linarith


end Papers.arxiv_2302_05042

end
