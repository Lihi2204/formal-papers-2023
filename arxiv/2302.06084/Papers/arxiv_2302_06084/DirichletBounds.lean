module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lvzhou Li, Jingquan Luo, "Concise and
   Efficient Quantum Algorithms for Distribution Closeness Testing", arXiv:2302.06084,
   https://arxiv.org/abs/2302.06084. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dirichlet Kernel and Trigonometric Bounds for Amplitude Estimation

This module proves the elementary analytic inequalities underlying the Brassard–Høyer–Mosca–Tapp
(2002) Quantum Amplitude Estimation theorem (, `main.tex:196-204`),
used by `Papers.arxiv_2302_06084.AmplitudeEstimation`:

- `Papers.arxiv_2302_06084.dirichletKernel`: the squared normalized phase-estimation kernel
  `|(1 / M) ∑_{j=0}^{M-1} exp(2πi j δ)|²`.
- `Papers.arxiv_2302_06084.eight_div_pi_sq_le_dirichletKernel_pair`: the lower bound
  `8 / π² ≤ dirichletKernel M (x / M) + dirichletKernel M ((1 - x) / M)` for `x ∈ (0, 1)`,
  proved via the elementary quartic bound `(1 - t²)(1 - t²/4) ≤ cos(π t / 2)` on `[0, 1]`.
- `Papers.arxiv_2302_06084.sin_sq_error_bound`: the trigonometric estimate error bound
  `|sin² θ' - sin² θ| ≤ 2π √(p(1 - p)) / t + π² / t²` when `|θ' - θ| ≤ π / t`.
-/

public section

namespace Papers.arxiv_2302_06084

open Finset

private theorem one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have hderiv :
          HasDerivAt (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2)) (-Real.sin t + t) t := by
        have hpoly : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2 / 2) (-t) t := by
          convert (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2) using 1
          ring
        convert (Real.hasDerivAt_cos t).fun_sub hpoly using 1
        ring
      rw [hderiv.deriv]
      linarith [Real.sin_le (le_of_lt (show (0 : ℝ) < t from by simpa using ht))]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, sub_self] at h0
  linarith

private theorem sub_cube_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact le_of_lt (Real.sin_gt_sub_cube hpos)

private theorem cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t : ℝ ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have hderiv : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
          (-t + t ^ 3 / 6 + Real.sin t) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2 / 2 + s ^ 4 / 24)
            (-t + t ^ 3 / 6) t := by
          convert ((hasDerivAt_const t (1 : ℝ)).fun_sub
            ((hasDerivAt_pow 2 t).div_const 2)).fun_add
            ((hasDerivAt_pow 4 t).div_const 24) using 1
          ring
        convert h1.fun_sub (Real.hasDerivAt_cos t) using 1
        ring
      rw [hderiv.deriv]
      linarith [sub_cube_le_sin (le_of_lt (show (0 : ℝ) < t from by simpa using ht))]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at h0
  linarith

private theorem sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hmono : MonotoneOn (fun t : ℝ ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have hderiv : HasDerivAt (fun s : ℝ ↦ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
          ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120)
            (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
          convert ((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
            ((hasDerivAt_pow 5 t).div_const 120) using 1
          simp only [Nat.cast_ofNat]
          norm_num
          ring
        exact h1.fun_sub (Real.hasDerivAt_sin t)
      rw [hderiv.deriv]
      linarith [cos_le_taylor4 (le_of_lt (show (0 : ℝ) < t from by simpa using ht))]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, Real.sin_zero, sub_self] at h0
  linarith

private theorem taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have hderiv : HasDerivAt
          (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
          (-Real.sin t + (t - t ^ 3 / 6 + t ^ 5 / 120)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
            (-(t - t ^ 3 / 6 + t ^ 5 / 120)) t := by
          convert (((hasDerivAt_const t (1 : ℝ)).fun_sub
            ((hasDerivAt_pow 2 t).div_const 2)).fun_add
            ((hasDerivAt_pow 4 t).div_const 24)).fun_sub
            ((hasDerivAt_pow 6 t).div_const 720) using 1
          ring
        convert (Real.hasDerivAt_cos t).fun_sub h1 using 1
        ring
      rw [hderiv.deriv]
      linarith [sin_le_taylor5 (le_of_lt (show (0 : ℝ) < t from by simpa using ht))]
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, add_zero, sub_self] at h0
  linarith

private theorem quartic_le_cos_pi_div_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t ^ 2) * (1 - t ^ 2 / 4) ≤ Real.cos (Real.pi / 2 * t) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  by_cases hhalf : t ≤ 1 / 2
  · have hx0 : 0 ≤ Real.pi / 2 * t := by positivity
    have hcos := taylor6_le_cos hx0
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith
    have ht4_le : t ^ 4 ≤ 1 / 16 := by
      have hsq : (t ^ 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ ht2 ht2_le 2
      linarith
    have hpi2_hi : Real.pi ^ 2 < 9.87 := by nlinarith
    have hpi4_lo : (97.3 : ℝ) < Real.pi ^ 4 := by
      have h2 : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
      nlinarith
    have hpi6_hi : Real.pi ^ 6 < 965 := by
      have h4 : Real.pi ^ 4 < 97.5 := by nlinarith
      nlinarith
    have hcoeff0 : (0.016 : ℝ) ≤ 5 / 4 - Real.pi ^ 2 / 8 := by linarith
    have hcoeff1 : (0 : ℝ) ≤ Real.pi ^ 4 / 384 - 1 / 4 := by linarith
    have hcoeff2 : Real.pi ^ 6 / 46080 * t ^ 4 ≤ 0.002 := by
      have hstep : Real.pi ^ 6 / 46080 * t ^ 4 ≤ 965 / 46080 * (1 / 16) := by
        gcongr
      linarith
    have hpoly : (1 - t ^ 2) * (1 - t ^ 2 / 4) ≤
        1 - (Real.pi / 2 * t) ^ 2 / 2 + (Real.pi / 2 * t) ^ 4 / 24 -
          (Real.pi / 2 * t) ^ 6 / 720 := by
      have hdiff :
          (1 - (Real.pi / 2 * t) ^ 2 / 2 + (Real.pi / 2 * t) ^ 4 / 24 -
              (Real.pi / 2 * t) ^ 6 / 720) - (1 - t ^ 2) * (1 - t ^ 2 / 4) =
            t ^ 2 * ((5 / 4 - Real.pi ^ 2 / 8) + (Real.pi ^ 4 / 384 - 1 / 4) * t ^ 2 -
              Real.pi ^ 6 / 46080 * t ^ 4) := by
        ring
      have hinner : 0 ≤ (5 / 4 - Real.pi ^ 2 / 8) + (Real.pi ^ 4 / 384 - 1 / 4) * t ^ 2 -
          Real.pi ^ 6 / 46080 * t ^ 4 := by
        nlinarith
      nlinarith
    linarith
  · push Not at hhalf
    set s : ℝ := 1 - t with hs_def
    have hs0 : 0 ≤ s := by linarith
    have hs_le : s ≤ 1 / 2 := by linarith
    have hcos_eq : Real.cos (Real.pi / 2 * t) = Real.sin (Real.pi / 2 * s) := by
      rw [show Real.pi / 2 * t = Real.pi / 2 - Real.pi / 2 * s by rw [hs_def]; ring,
        Real.cos_pi_div_two_sub]
    rw [hcos_eq]
    have hsin := sub_cube_le_sin (show 0 ≤ Real.pi / 2 * s by positivity)
    have hfact : (1 - t ^ 2) * (1 - t ^ 2 / 4) =
        s * (3 / 2 + s / 4 - s ^ 2 + s ^ 3 / 4) := by
      rw [hs_def]; ring
    have hsin_fact : Real.pi / 2 * s - (Real.pi / 2 * s) ^ 3 / 6 =
        s * (Real.pi / 2 - Real.pi ^ 3 / 48 * s ^ 2) := by
      ring
    have hpi3_hi : Real.pi ^ 3 < 31.01 := by
      have h2 : Real.pi ^ 2 < 9.87 := by nlinarith
      nlinarith
    have hquad : 3 / 2 + s / 4 - s ^ 2 + s ^ 3 / 4 ≤ Real.pi / 2 - Real.pi ^ 3 / 48 * s ^ 2 := by
      have hs3 : s ^ 3 / 4 ≤ s ^ 2 / 8 := by nlinarith [sq_nonneg s]
      have hA : (0.228 : ℝ) ≤ 7 / 8 - Real.pi ^ 3 / 48 := by linarith
      have hC : (0.0707 : ℝ) ≤ Real.pi / 2 - 3 / 2 := by linarith
      have hsq : 0 ≤ (0.456 * s - 0.25) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg s]
    have hmul : s * (3 / 2 + s / 4 - s ^ 2 + s ^ 3 / 4) ≤
        s * (Real.pi / 2 - Real.pi ^ 3 / 48 * s ^ 2) :=
      mul_le_mul_of_nonneg_left hquad hs0
    linarith

private theorem eight_div_pi_sq_le_sinc_pair {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    8 / Real.pi ^ 2 ≤
      Real.sin (Real.pi * x) ^ 2 / (Real.pi * x) ^ 2 +
        Real.sin (Real.pi * (1 - x)) ^ 2 / (Real.pi * (1 - x)) ^ 2 := by
  set t : ℝ := |1 - 2 * x| with ht_def
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t < 1 := by
    rw [ht_def, abs_lt]
    constructor <;> linarith
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hsin_eq : Real.sin (Real.pi * x) = Real.cos (Real.pi / 2 * t) := by
    rw [show Real.pi * x = Real.pi / 2 - Real.pi / 2 * (1 - 2 * x) by ring,
      Real.sin_pi_div_two_sub]
    rcases le_or_gt 0 (1 - 2 * x) with h | h
    · rw [ht_def, abs_of_nonneg h]
    · rw [ht_def, abs_of_neg h, mul_neg, Real.cos_neg]
  have hsin_symm : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
    rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
  have hcos_ge : (1 - t ^ 2) * (1 - t ^ 2 / 4) ≤ Real.cos (Real.pi / 2 * t) :=
    quartic_le_cos_pi_div_two_mul ht0 ht1.le
  have hP_nonneg : 0 ≤ (1 - t ^ 2) * (1 - t ^ 2 / 4) := by nlinarith
  have hcos_sq : ((1 - t ^ 2) * (1 - t ^ 2 / 4)) ^ 2 ≤ Real.cos (Real.pi / 2 * t) ^ 2 :=
    pow_le_pow_left₀ hP_nonneg hcos_ge 2
  have halg : (1 - t ^ 2) ^ 2 ≤ ((1 - t ^ 2) * (1 - t ^ 2 / 4)) ^ 2 * (1 + t ^ 2) := by
    have hfactor :
        ((1 - t ^ 2) * (1 - t ^ 2 / 4)) ^ 2 * (1 + t ^ 2) - (1 - t ^ 2) ^ 2 =
          (1 - t ^ 2) ^ 2 * t ^ 2 * (8 - 7 * t ^ 2 + t ^ 4) / 16 := by
      ring
    have h8 : 0 ≤ 8 - 7 * t ^ 2 + t ^ 4 := by
      have ht4 : 0 ≤ t ^ 4 := by positivity
      nlinarith
    have hnonneg : 0 ≤ (1 - t ^ 2) ^ 2 * t ^ 2 * (8 - 7 * t ^ 2 + t ^ 4) / 16 := by
      positivity
    linarith
  have hmain : (1 - t ^ 2) ^ 2 ≤ Real.cos (Real.pi / 2 * t) ^ 2 * (1 + t ^ 2) :=
    le_trans halg (mul_le_mul_of_nonneg_right hcos_sq (by positivity))
  have ht2_eq : t ^ 2 = (1 - 2 * x) ^ 2 := by rw [ht_def, sq_abs]
  have hinv_sum :
      1 / x ^ 2 + 1 / (1 - x) ^ 2 = 8 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2 := by
    have h1mx : (1 - x) ≠ 0 := by linarith
    have hxne : x ≠ 0 := hx0.ne'
    have h1mt2_ne : 1 - t ^ 2 ≠ 0 := h1mt2_pos.ne'
    field_simp
    rw [ht2_eq]
    ring
  rw [hsin_symm, hsin_eq]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hrhs :
      Real.cos (Real.pi / 2 * t) ^ 2 / (Real.pi * x) ^ 2 +
        Real.cos (Real.pi / 2 * t) ^ 2 / (Real.pi * (1 - x)) ^ 2 =
      Real.cos (Real.pi / 2 * t) ^ 2 / Real.pi ^ 2 * (1 / x ^ 2 + 1 / (1 - x) ^ 2) := by
    have hxne : x ≠ 0 := hx0.ne'
    have h1mx : (1 - x) ≠ 0 := by linarith
    field_simp
  rw [hrhs, hinv_sum]
  rw [show Real.cos (Real.pi / 2 * t) ^ 2 / Real.pi ^ 2 * (8 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2) =
      8 / Real.pi ^ 2 * (Real.cos (Real.pi / 2 * t) ^ 2 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2) by ring]
  have hratio : 1 ≤ Real.cos (Real.pi / 2 * t) ^ 2 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2 :=
    (one_le_div (sq_pos_of_pos h1mt2_pos)).mpr hmain
  nlinarith [div_nonneg (show (0 : ℝ) ≤ 8 by norm_num) (sq_nonneg Real.pi)]

/-- The normalized Dirichlet/Fejér kernel squared modulus
`|(1 / M) ∑_{j=0}^{M-1} exp(2πi j δ)|²`. -/
noncomputable def dirichletKernel (M : ℕ) (δ : ℝ) : ℝ :=
  ‖((M : ℂ)⁻¹) * ∑ j : Fin M, Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * δ)‖ ^ 2

/-- The Dirichlet kernel is nonnegative. -/
theorem dirichletKernel_nonneg (M : ℕ) (δ : ℝ) : 0 ≤ dirichletKernel M δ :=
  sq_nonneg _

/-- The Dirichlet kernel expressed as a sum over `ZMod M`. -/
theorem dirichletKernel_eq_zmod (M : ℕ) [NeZero M] (δ : ℝ) :
    dirichletKernel M δ =
      ‖((M : ℂ)⁻¹) * ∑ j : ZMod M,
        Complex.exp (2 * Real.pi * Complex.I * j.val * δ)‖ ^ 2 := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [dirichletKernel]
    refine congrArg (fun s : ℂ ↦ ‖(((m + 1 : ℕ) : ℂ)⁻¹) * s‖ ^ 2) ?_
    refine Fintype.sum_equiv (ZMod.finEquiv (m + 1)).toEquiv _ _ fun j ↦ ?_
    rfl

/-- The Dirichlet kernel is periodic with period `1`. -/
theorem dirichletKernel_add_int (M : ℕ) (δ : ℝ) (k : ℤ) :
    dirichletKernel M (δ + k) = dirichletKernel M δ := by
  simp only [dirichletKernel]
  refine congrArg (fun s : ℂ ↦ ‖((M : ℂ)⁻¹) * s‖ ^ 2) (sum_congr rfl fun j _ ↦ ?_)
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (j : ℕ) * ((δ + k : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (j : ℕ) * (δ : ℂ) +
          ((j : ℕ) * k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The Dirichlet kernel is an even function of `δ`. -/
theorem dirichletKernel_neg (M : ℕ) (δ : ℝ) :
    dirichletKernel M (-δ) = dirichletKernel M δ := by
  simp only [dirichletKernel, Complex.ofReal_neg]
  have hconj :
      star (((M : ℂ)⁻¹) * ∑ j : Fin M, Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * δ)) =
        ((M : ℂ)⁻¹) *
          ∑ j : Fin M, Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (-(δ : ℂ))) := by
    rw [star_mul', star_sum]
    congr 1
    · simp
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]
      ring
  rw [← hconj, norm_star]

/-- The Dirichlet kernel evaluates to `1` at `0` for `M > 0`. -/
theorem dirichletKernel_zero {M : ℕ} (hM : 0 < M) : dirichletKernel M 0 = 1 := by
  simp only [dirichletKernel, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), norm_one, one_pow]

private theorem norm_exp_two_mul_I_sub_one (α : ℝ) :
    ‖Complex.exp (2 * Complex.I * α) - 1‖ = 2 * |Real.sin α| := by
  have hfac :
      Complex.exp (2 * Complex.I * α) - 1 =
        Complex.exp (Complex.I * α) * (2 * Complex.I * Real.sin α) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hmul :
        2 * Complex.I * ((Complex.exp (-(α : ℂ) * Complex.I) -
            Complex.exp ((α : ℂ) * Complex.I)) * Complex.I / 2) =
          Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-(α : ℂ) * Complex.I) := by
      have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (Complex.exp (-(α : ℂ) * Complex.I) -
        Complex.exp ((α : ℂ) * Complex.I)) * hi2
    rw [hmul, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; ring
    · rw [show Complex.I * (α : ℂ) + -(α : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
  rw [hfac, norm_mul, norm_mul, norm_mul]
  have hnorm_exp : ‖Complex.exp (Complex.I * α)‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm_exp, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

private theorem dirichletKernel_eq_sin_sq_div {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hsin : Real.sin (Real.pi * δ) ≠ 0) :
    dirichletKernel M δ =
      Real.sin (Real.pi * M * δ) ^ 2 / ((M : ℝ) ^ 2 * Real.sin (Real.pi * δ) ^ 2) := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * δ)
  have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * δ) = z ^ j := fun j ↦ by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hsum_eq : ∑ j : Fin M, Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * δ) =
      ∑ j ∈ range M, z ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * j * δ))]
    exact sum_congr rfl fun j _ ↦ hpow j
  have hz_ne : z ≠ 1 := by
    intro hz
    have hnorm : ‖z - 1‖ = 0 := by simp [hz]
    have h2 : ‖z - 1‖ = 2 * |Real.sin (Real.pi * δ)| := by
      convert norm_exp_two_mul_I_sub_one (Real.pi * δ) using 2
      simp only [z, Complex.ofReal_mul]
      ring_nf
    rw [h2] at hnorm
    have habs : |Real.sin (Real.pi * δ)| = 0 := by linarith
    exact hsin (abs_eq_zero.mp habs)
  have hgeom : ∑ j ∈ range M, z ^ j = (z ^ M - 1) / (z - 1) := by
    rw [geom_sum_eq hz_ne]
  have hzM : z ^ M = Complex.exp (2 * Complex.I * (Real.pi * M * δ : ℝ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have hz1 : z = Complex.exp (2 * Complex.I * (Real.pi * δ : ℝ)) := by
    dsimp only [z]
    congr 1
    push_cast; ring
  rw [dirichletKernel, hsum_eq, hgeom, norm_mul, norm_inv, Complex.norm_natCast, norm_div,
    hzM, hz1, norm_exp_two_mul_I_sub_one, norm_exp_two_mul_I_sub_one]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM_ne, hsin]
  rw [sq_abs, sq_abs]
  ring

/-- The key `8 / π²` lower bound on the sum of the two nearest phase-estimation outcomes:
for all `M > 0` and `x ∈ (0, 1)`,
`8 / π² ≤ dirichletKernel M (x / M) + dirichletKernel M ((1 - x) / M)`. -/
theorem eight_div_pi_sq_le_dirichletKernel_pair {M : ℕ} (hM : 0 < M) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    8 / Real.pi ^ 2 ≤ dirichletKernel M (x / M) + dirichletKernel M ((1 - x) / M) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : 0 < Real.pi * (x / M) := by positivity
  have h1' : Real.pi * (x / M) < Real.pi := by
    have : x / M < 1 := (div_lt_one hM_pos).mpr (lt_of_lt_of_le hx1 (by exact_mod_cast hM))
    nlinarith [Real.pi_pos]
  have hsin1 : 0 < Real.sin (Real.pi * (x / M)) := Real.sin_pos_of_pos_of_lt_pi h1 h1'
  have h2 : 0 < Real.pi * ((1 - x) / M) := by
    have : 0 < 1 - x := by linarith
    positivity
  have h2' : Real.pi * ((1 - x) / M) < Real.pi := by
    have : (1 - x) / M < 1 := (div_lt_one hM_pos).mpr (by
      have h1x : 1 - x < 1 := by linarith
      exact lt_of_lt_of_le h1x (by exact_mod_cast hM))
    nlinarith [Real.pi_pos]
  have hsin2 : 0 < Real.sin (Real.pi * ((1 - x) / M)) := Real.sin_pos_of_pos_of_lt_pi h2 h2'
  rw [dirichletKernel_eq_sin_sq_div hM hsin1.ne', dirichletKernel_eq_sin_sq_div hM hsin2.ne']
  have hcancel1 : Real.pi * M * (x / M) = Real.pi * x := by field_simp [hM_pos.ne']
  have hcancel2 : Real.pi * M * ((1 - x) / M) = Real.pi * (1 - x) := by field_simp [hM_pos.ne']
  rw [hcancel1, hcancel2]
  have hbd1 : Real.sin (Real.pi * x) ^ 2 / (Real.pi * x) ^ 2 ≤
      Real.sin (Real.pi * x) ^ 2 / ((M : ℝ) ^ 2 * Real.sin (Real.pi * (x / M)) ^ 2) := by
    gcongr
    have hle : Real.sin (Real.pi * (x / M)) ≤ Real.pi * (x / M) := Real.sin_le h1.le
    have hsq : Real.sin (Real.pi * (x / M)) ^ 2 ≤ (Real.pi * (x / M)) ^ 2 :=
      pow_le_pow_left₀ hsin1.le hle 2
    calc
      (M : ℝ) ^ 2 * Real.sin (Real.pi * (x / M)) ^ 2
          ≤ (M : ℝ) ^ 2 * (Real.pi * (x / M)) ^ 2 := by gcongr
      _ = (Real.pi * x) ^ 2 := by field_simp [hM_pos.ne']
  have hbd2 : Real.sin (Real.pi * (1 - x)) ^ 2 / (Real.pi * (1 - x)) ^ 2 ≤
      Real.sin (Real.pi * (1 - x)) ^ 2 /
        ((M : ℝ) ^ 2 * Real.sin (Real.pi * ((1 - x) / M)) ^ 2) := by
    gcongr
    have hle : Real.sin (Real.pi * ((1 - x) / M)) ≤ Real.pi * ((1 - x) / M) := Real.sin_le h2.le
    have hsq : Real.sin (Real.pi * ((1 - x) / M)) ^ 2 ≤ (Real.pi * ((1 - x) / M)) ^ 2 :=
      pow_le_pow_left₀ hsin2.le hle 2
    calc
      (M : ℝ) ^ 2 * Real.sin (Real.pi * ((1 - x) / M)) ^ 2
          ≤ (M : ℝ) ^ 2 * (Real.pi * ((1 - x) / M)) ^ 2 := by gcongr
      _ = (Real.pi * (1 - x)) ^ 2 := by field_simp [hM_pos.ne']
  linarith [eight_div_pi_sq_le_sinc_pair hx0 hx1]

/-- Trigonometric error bound (Brassard–Høyer–Mosca–Tapp, Lemma 7): if `θ ∈ [0, π/2]` has
`sin² θ = p` and `|θ' - θ| ≤ π / t` for a positive integer `t`, then
`|sin² θ' - p| ≤ 2π √(p(1 - p)) / t + π² / t²`. -/
theorem sin_sq_error_bound {θ θ' : ℝ} {t : ℕ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2)
    (ht : 0 < t) (hdiff : |θ' - θ| ≤ Real.pi / t) :
    |Real.sin θ' ^ 2 - Real.sin θ ^ 2| ≤
      2 * Real.pi * Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) / t +
        Real.pi ^ 2 / (t : ℝ) ^ 2 := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hprod : Real.sin θ' ^ 2 - Real.sin θ ^ 2 = Real.sin (θ' - θ) * Real.sin (θ' + θ) := by
    rw [Real.sin_sub, Real.sin_add]
    have hc1 := Real.sin_sq_add_cos_sq θ'
    have hc2 := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hsum_sin : Real.sin (θ' + θ) =
      Real.sin (2 * θ) * Real.cos (θ' - θ) + Real.cos (2 * θ) * Real.sin (θ' - θ) := by
    rw [show θ' + θ = 2 * θ + (θ' - θ) by ring, Real.sin_add]
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ1⟩
  have hsqrt : Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) =
      Real.sin θ * Real.cos θ := by
    have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, ← mul_pow, Real.sqrt_sq (mul_nonneg hsin_nonneg hcos_nonneg)]
  have hsin2 : |Real.sin (2 * θ)| = 2 * (Real.sin θ * Real.cos θ) := by
    rw [Real.sin_two_mul, abs_of_nonneg (by positivity)]
    ring
  have hbound_sum : |Real.sin (θ' + θ)| ≤
      2 * (Real.sin θ * Real.cos θ) + |Real.sin (θ' - θ)| := by
    rw [hsum_sin]
    calc
      |Real.sin (2 * θ) * Real.cos (θ' - θ) + Real.cos (2 * θ) * Real.sin (θ' - θ)|
          ≤ |Real.sin (2 * θ) * Real.cos (θ' - θ)| + |Real.cos (2 * θ) * Real.sin (θ' - θ)| :=
            abs_add_le _ _
      _ = |Real.sin (2 * θ)| * |Real.cos (θ' - θ)| + |Real.cos (2 * θ)| * |Real.sin (θ' - θ)| := by
            rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (2 * θ)| * 1 + 1 * |Real.sin (θ' - θ)| := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_cos_le_one _
      _ = 2 * (Real.sin θ * Real.cos θ) + |Real.sin (θ' - θ)| := by rw [hsin2]; ring
  have hsin_eta : |Real.sin (θ' - θ)| ≤ Real.pi / t :=
    le_trans (Real.abs_sin_le_abs) hdiff
  rw [hprod, abs_mul, hsqrt]
  calc
    |Real.sin (θ' - θ)| * |Real.sin (θ' + θ)|
        ≤ (Real.pi / t) * (2 * (Real.sin θ * Real.cos θ) + Real.pi / t) := by
          gcongr
          linarith
    _ = 2 * Real.pi * (Real.sin θ * Real.cos θ) / t + Real.pi ^ 2 / (t : ℝ) ^ 2 := by ring

end Papers.arxiv_2302_06084
