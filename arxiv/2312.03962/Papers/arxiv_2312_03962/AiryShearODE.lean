module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Airy–Shear Top Lyapunov Constant and Projective Operator

Defines the Ariaratnam–Xie top Lyapunov constant `airyGamma0` for the canonical nilpotent shear
diffusion, proves its cubic-exponential integral ratio and Gaussian-moment vanishing identities,
and defines the projective Furstenberg–Khasminskii integrand `shearPhi` and fast projective
diffusion operator `shearM0`.

## Main declarations
- `Papers.«arxiv-2312.03962».airyGamma0`, `Papers.«arxiv-2312.03962».airyGamma0_pos`,
  `Papers.«arxiv-2312.03962».airyGamma0_eq_integral_ratio`,
  `Papers.«arxiv-2312.03962».integral_airyGamma0_gaussian_moment`.
- `Papers.«arxiv-2312.03962».shearPhi`, `Papers.«arxiv-2312.03962».abs_shearPhi_le_one`,
  `Papers.«arxiv-2312.03962».shearM0`.

## Source correspondence
- `StocHopf_Bax.tex`, Sections 3.2 and 6.2–6.3 (`\eqref{gamma0}`,
  `\eqref{Phi}`, `\eqref{M0}`).

-/
public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

noncomputable section

namespace Papers.arxiv_2312_03962
/-- The top Lyapunov exponent $\gamma_0 = \frac{\pi}{2^{1/3} 3^{1/6} [\Gamma(1/3)]^2}$ of the
canonical two-dimensional nilpotent linear Itô SDE. -/
def airyGamma0 : ℝ := Real.pi / (2 ^ ((1 : ℝ) / 3) * 3 ^ ((1 : ℝ) / 6) * (Real.Gamma (1 / 3)) ^ 2)
lemma airyGamma0_def : airyGamma0 =
      Real.pi / (2 ^ ((1 : ℝ) / 3) * 3 ^ ((1 : ℝ) / 6) * (Real.Gamma (1 / 3)) ^ 2) := by
  rfl
/-- The Ariaratnam–Xie constant `airyGamma0` is strictly positive. -/
theorem airyGamma0_pos : 0 < airyGamma0 := by
  rw [airyGamma0_def]; have hG : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  positivity
/-- Evaluates $\int_0^\infty u^{3a - 1} \exp(-r u^3)\,du = \frac{1}{3} r^{-a} \Gamma(a)$ for $a >
0$ and $r > 0$. -/
lemma integral_rpow_mul_exp_neg_mul_cube_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ u in Ioi (0 : ℝ), u ^ (3 * a - 1) * Real.exp (-r * u ^ 3)) =
      (1 / 3) * (1 / r) ^ a * Real.Gamma a := by
  let g : ℝ → ℝ := fun y ↦ (1 / 3) * (y ^ (a - 1) * Real.exp (-(r * y)))
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) (p := 3) (by norm_num)
  have hcongr : (∫ u in Ioi (0 : ℝ), (3 * u ^ ((3 : ℝ) - 1)) • g (u ^ (3 : ℝ))) =
      ∫ u in Ioi (0 : ℝ), u ^ (3 * a - 1) * Real.exp (-r * u ^ 3) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := hu; simp only [g, smul_eq_mul]
    rw [← Real.rpow_mul hu0.le, show (3 : ℝ) * (a - 1) = 3 * a - 3 by ring]
    have hpow : u ^ ((3 : ℝ) - 1) * u ^ (3 * a - 3) = u ^ (3 * a - 1) := by
      rw [← Real.rpow_add hu0]; congr 1; ring
    have hcube : u ^ (3 : ℝ) = u ^ (3 : ℕ) := Real.rpow_natCast u 3
    rw [hcube, show -(r * u ^ 3) = -r * u ^ 3 by ring]
    linear_combination Real.exp (-r * u ^ 3) * hpow
  rw [← hcongr, hsub]
  simp only [g, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, mul_assoc]
/-- Integrability of $u^p \exp(-r u^3)$ on $(0, \infty)$ for $p > -1$ and $r > 0$. -/
lemma integrableOn_rpow_mul_exp_neg_mul_cube_Ioi {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ u ^ p * Real.exp (-r * u ^ 3)) (Ioi 0) := by
  have ha : 0 < (p + 1) / 3 := by linarith
  have heq : (∫ u in Ioi (0 : ℝ), u ^ p * Real.exp (-r * u ^ 3)) =
      (1 / 3) * (1 / r) ^ ((p + 1) / 3) * Real.Gamma ((p + 1) / 3) := by
    have h := integral_rpow_mul_exp_neg_mul_cube_Ioi ha hr
    rwa [show 3 * ((p + 1) / 3) - 1 = p by ring] at h
  have hG : 0 < Real.Gamma ((p + 1) / 3) := Real.Gamma_pos_of_pos ha
  have hpos : 0 < (1 / 3) * (1 / r) ^ ((p + 1) / 3) * Real.Gamma ((p + 1) / 3) := by positivity
  by_contra hnot; linarith [integral_undef hnot]
private lemma gamma_one_sixth_eq : Real.Gamma (1 / 6) =
      2 ^ (-(1 : ℝ) / 3) * 3 ^ ((1 : ℝ) / 2) / Real.sqrt Real.pi * (Real.Gamma (1 / 3)) ^ 2 := by
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6 : ℝ)
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ); norm_num at hdup href
  rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three,
    Real.sqrt_eq_rpow 3] at href
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2pow : (2 : ℝ) ^ (-((1 : ℝ) / 3)) * 2 = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : (2 : ℝ) ^ (-(1 : ℝ) / 3) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    rw [Real.rpow_one, show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring] at h1; exact h1
  have h3_ne : (3 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
  have hprod : Real.Gamma (1 / 6) * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) =
      Real.Gamma (1 / 3) ^ 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi := by
    linear_combination Real.Gamma (1 / 3) * hdup
  rw [href] at hprod; have hfac_pos : 0 < Real.pi / ((3 : ℝ) ^ ((1 : ℝ) / 2) / 2) := by positivity
  apply mul_right_cancel₀ hfac_pos.ne'
  rw [hprod]; field_simp [hsqrt_pi, h3_ne]; rw [Real.sq_sqrt Real.pi_pos.le, ← h2pow]; ring
/-- Strict positivity of $\int_0^\infty u^{-1/2} \exp(-u^3 / 6)\,du$. -/
theorem integral_rpow_neg_half_exp_neg_cube_div_six_pos :
    0 < ∫ u in Ioi (0 : ℝ), u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6) := by
  have heq : (∫ u in Ioi (0 : ℝ), u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6)) =
      (1 / 3) * 6 ^ ((1 : ℝ) / 6) * Real.Gamma (1 / 6) := by
    convert integral_rpow_mul_exp_neg_mul_cube_Ioi (a := 1 / 6) (r := 1 / 6)
      (by norm_num) (by norm_num) using 2
    · ext u; congr 2 <;> ring
    · norm_num
  rw [heq]; have hG : 0 < Real.Gamma (1 / 6) := Real.Gamma_pos_of_pos (by norm_num); positivity
/-- Exact Airy/cubic-exponential integral ratio formula for `airyGamma0`. -/
theorem airyGamma0_eq_integral_ratio : airyGamma0 =
      (1 / 2) * (∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6)) /
        (∫ u in Ioi (0 : ℝ), u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6)) := by
  have hnum : (∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6)) =
      (1 / 3) * 6 ^ ((1 : ℝ) / 2) * Real.sqrt Real.pi := by
    have h := integral_rpow_mul_exp_neg_mul_cube_Ioi (a := 1 / 2) (r := 1 / 6)
      (by norm_num) (by norm_num)
    rw [Real.Gamma_one_half_eq] at h
    convert h using 2
    · ext u; congr 2 <;> ring
    · norm_num
  have hden : (∫ u in Ioi (0 : ℝ), u ^ (-(1 : ℝ) / 2) * Real.exp (-u ^ 3 / 6)) =
      (1 / 3) * 6 ^ ((1 : ℝ) / 6) * Real.Gamma (1 / 6) := by
    convert integral_rpow_mul_exp_neg_mul_cube_Ioi (a := 1 / 6) (r := 1 / 6)
      (by norm_num) (by norm_num) using 2
    · ext u; congr 2 <;> ring
    · norm_num
  rw [hnum, hden, gamma_one_sixth_eq, airyGamma0_def,
    show (6 : ℝ) ^ ((1 : ℝ) / 2) = 2 ^ ((1 : ℝ) / 2) * 3 ^ ((1 : ℝ) / 2) by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)],
    show (6 : ℝ) ^ ((1 : ℝ) / 6) = 2 ^ ((1 : ℝ) / 6) * 3 ^ ((1 : ℝ) / 6) by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]]
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG : (Real.Gamma (1 / 3)) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2_eq : (2 : ℝ) * 2 ^ ((1 : ℝ) / 6) * 2 ^ (-((1 : ℝ) / 3)) =
      2 ^ ((1 : ℝ) / 3) * 2 ^ ((1 : ℝ) / 2) := by
    have hl : (2 : ℝ) ^ (1 : ℝ) * 2 ^ ((1 : ℝ) / 6) * 2 ^ (-((1 : ℝ) / 3)) = 2 ^ ((5 : ℝ) / 6) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
    have hr : (2 : ℝ) ^ ((1 : ℝ) / 3) * 2 ^ ((1 : ℝ) / 2) = 2 ^ ((5 : ℝ) / 6) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    rw [Real.rpow_one] at hl; exact hl.trans hr.symm
  field_simp [hsqrt_pi, hG]; rw [Real.sq_sqrt Real.pi_pos.le]; linear_combination Real.pi * h2_eq
/-- Gaussian-moment vanishing identity for `airyGamma0`. -/
lemma integral_airyGamma0_gaussian_moment : (∫ t in Ioi (0 : ℝ),
        (-t / 2 + airyGamma0) * t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 3 / 6)) = 0 := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_cube_Ioi (p := 1 / 2) (r := 1 / 6)
    (by norm_num) (by norm_num)
  have h2 := integrableOn_rpow_mul_exp_neg_mul_cube_Ioi (p := -(1 : ℝ) / 2) (r := 1 / 6)
    (by norm_num) (by norm_num)
  simp only [show ∀ t : ℝ, -(1 / 6 : ℝ) * t ^ 3 = -t ^ 3 / 6 from fun _ ↦ by ring] at h1 h2
  have hcongr : (∫ t in Ioi (0 : ℝ),
        (-t / 2 + airyGamma0) * t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 3 / 6)) =
      ∫ t in Ioi (0 : ℝ), (-(1 / 2) * (t ^ ((1 : ℝ) / 2) * Real.exp (-t ^ 3 / 6)) +
        airyGamma0 * (t ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 3 / 6))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have hpow : t * t ^ (-(1 : ℝ) / 2) = t ^ ((1 : ℝ) / 2) := by
      have hp : t ^ (1 : ℝ) * t ^ (-(1 : ℝ) / 2) = t ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add ht0]; norm_num
      simpa [Real.rpow_one] using hp
    linear_combination (-(1 / 2) * Real.exp (-t ^ 3 / 6)) * hpow
  rw [hcongr, MeasureTheory.integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul, airyGamma0_eq_integral_ratio,
    div_mul_cancel₀ _ integral_rpow_neg_half_exp_neg_cube_div_six_pos.ne']
  ring
/-- Projective Furstenberg–Khasminskii integrand $\Phi(w) = \frac{w}{1 + w^2} - \frac{w^2 (1 -
w^2)}{2 (1 + w^2)^2}$. -/
def shearPhi (w : ℝ) : ℝ := w / (1 + w ^ 2) - w ^ 2 * (1 - w ^ 2) / (2 * (1 + w ^ 2) ^ 2)
lemma shearPhi_def (w : ℝ) :
    shearPhi w = w / (1 + w ^ 2) - w ^ 2 * (1 - w ^ 2) / (2 * (1 + w ^ 2) ^ 2) := by
  rfl
@[simp, grind =]
lemma shearPhi_apply (w : ℝ) :
    shearPhi w = w / (1 + w ^ 2) - w ^ 2 * (1 - w ^ 2) / (2 * (1 + w ^ 2) ^ 2) := by
  rfl
lemma shearPhi_zero : shearPhi 0 = 0 := by simp [shearPhi_apply]
/-- Uniform bound $|\Phi(w)| \le 1$ on $\mathbb{R}$. -/
theorem abs_shearPhi_le_one (w : ℝ) : |shearPhi w| ≤ 1 := by
  rw [shearPhi_apply]; have hpos : 0 < 1 + w ^ 2 := by positivity
  have hpos2 : 0 < 2 * (1 + w ^ 2) ^ 2 := by positivity
  have h1 : |w / (1 + w ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos (by norm_num)]
    nlinarith [sq_nonneg (|w| - 1), sq_abs w]
  have h2 : |w ^ 2 * (1 - w ^ 2) / (2 * (1 + w ^ 2) ^ 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg w), abs_of_pos hpos2,
      div_le_div_iff₀ hpos2 (by norm_num)]
    have hle : |1 - w ^ 2| ≤ 1 + w ^ 2 :=
      (abs_sub _ _).trans (by simp [abs_of_nonneg (sq_nonneg w)])
    have m1 := mul_le_mul_of_nonneg_left hle (sq_nonneg w); nlinarith
  linarith [abs_sub (w / (1 + w ^ 2)) (w ^ 2 * (1 - w ^ 2) / (2 * (1 + w ^ 2) ^ 2))]
/-- Fast projective diffusion generator $\mathcal{M}_0 G(w) = (1 + w^3) G'(w) + \frac{w^4}{2}
G''(w)$. -/
def shearM0 (G : ℝ → ℝ) (w : ℝ) : ℝ := (1 + w ^ 3) * deriv G w + (w ^ 4 / 2) * deriv (deriv G) w
lemma shearM0_def (G : ℝ → ℝ) (w : ℝ) :
    shearM0 G w = (1 + w ^ 3) * deriv G w + (w ^ 4 / 2) * deriv (deriv G) w := by
  rfl
@[simp, grind =]
lemma shearM0_apply (G : ℝ → ℝ) (w : ℝ) :
    shearM0 G w = (1 + w ^ 3) * deriv G w + (w ^ 4 / 2) * deriv (deriv G) w := by
  rfl

end Papers.arxiv_2312_03962

end
