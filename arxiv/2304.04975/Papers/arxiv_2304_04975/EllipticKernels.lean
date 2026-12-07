module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Noah
   Palmer, "Inverse problem for the nonlinear long wave runup on a plane sloping beach",
   arXiv:2304.04975 (v2), https://arxiv.org/abs/2304.04975v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CompleteElliptic.Basic
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Elliptic Integral Kernels $K_0(x, s)$ and $K_2(x, s)$

This module formalizes the elliptic integral kernels $K_0(x, s)$ and $K_2(x, s)$ from Section 3 of
Rybkin, Pelinovsky, and Palmer (`arXiv:2304.04975v2`), proved under standard Lean axioms:

1. $K_n(x, s) = \int_s^x \frac{t^n\,dt}{\sqrt{(t^2 - s^2)(x^2 - t^2)}}$ ($n = 0, 2$) are expressed
   in terms of the complete elliptic integrals of the first and second kinds:
   $K_0(x, s) = x^{-1} K(\sqrt{x^2 - s^2}/x)$ and $K_2(x, s) = x E(\sqrt{x^2 - s^2}/x)$, both for
   `TauCeti.Real.legendreK`/`legendreEc` and for `Real.completeEllipticK`/`completeEllipticE`.
2. Differentiation with respect to $s$ yields
   $\partial_s K_2(x, s) = \frac{s(x^2 K_0(x, s) - K_2(x, s))}{x^2 - s^2}$ on $(0, x)$, with
   uniform bounds $0 \le s K_0(x, s) \le \pi/2$ and $0 \le \partial_s K_2(x, s) \le 2\pi$ on
   $(0, x)$, boundary values $K_2^{\mathrm{reg}}(x, 0) = x$ and
   $K_2^{\mathrm{reg}}(x, x) = \frac{\pi}{2} x$, and continuity on $(0, \sigma)$ and $[0, \sigma]$.

## Main declarations

* `ellipticKernel`, `ellipticKernel2Reg`: the kernels $K_n(x, s)$ and continuous extension of
  $K_2(x, s)$ to $[0, x]$.
* `ellipticKernel_zero_eq_legendreK`, `ellipticKernel_two_eq_legendreEc`: evaluation via complete
  Legendre elliptic integrals (`TauCeti.Real`).
* `ellipticKernel_zero_eq_completeEllipticK`, `ellipticKernel_two_eq_completeEllipticE`: bridge
  identities to `Real.completeEllipticK` and `Real.completeEllipticE`.
* `hasDerivAt_ellipticKernel2Reg`, `hasDerivAt_ellipticKernel_two`: $s$-derivative of $K_2(x, s)$.
* `ellipticKernel_zero_mul_nonneg`, `ellipticKernel_zero_mul_le`,
  `deriv_ellipticKernel2Reg_nonneg`, `deriv_ellipticKernel2Reg_le`: uniform bounds on $(0, x)$.
* `continuousOn_ellipticKernel_zero`, `continuousOn_deriv_ellipticKernel2Reg`,
  `continuousOn_ellipticKernel2Reg`: continuity lemmas for integration.

## Source correspondence

* `RybkinetalAML2023.tex` (`arXiv:2304.04975v2`, Section 3):
  * Unnumbered display (lines 299–302): `ellipticKernel`, `ellipticKernel_zero_eq_legendreK`,
    `ellipticKernel_two_eq_legendreEc`, `ellipticKernel_zero_eq_completeEllipticK`,
    `ellipticKernel_two_eq_completeEllipticE`.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2304_04975

/-! ### Elliptic Integral Kernels $K_0(x, s)$ and $K_2(x, s)$ -/

section EllipticKernels

/-- The elliptic integral kernel
$K_n(x, s) = \int_s^x \frac{t^n\,dt}{\sqrt{(t^2 - s^2)(x^2 - t^2)}}$ for $n \in \mathbb{N}$
and $0 < s < x$. -/
@[expose] noncomputable def ellipticKernel (n : ℕ) (x s : ℝ) : ℝ :=
  ∫ t in s..x, t ^ n / Real.sqrt ((t ^ 2 - s ^ 2) * (x ^ 2 - t ^ 2))

/-- Definitional unfolding of `ellipticKernel`. -/
theorem ellipticKernel_def (n : ℕ) (x s : ℝ) :
    ellipticKernel n x s = ∫ t in s..x, t ^ n / Real.sqrt ((t ^ 2 - s ^ 2) * (x ^ 2 - t ^ 2)) :=
  rfl

/-- Regularized second elliptic kernel $K_2^{\mathrm{reg}}(x, s) =
x \mathrm{legendreEc}(\sqrt{x^2 - s^2}/x)$, which agrees with $K_2(x, s)$ on $(0, x)$
and extends continuously to $s \in [0, x]$. -/
@[expose] noncomputable def ellipticKernel2Reg (x s : ℝ) : ℝ :=
  x * TauCeti.Real.legendreEc (Real.sqrt (x ^ 2 - s ^ 2) / x)

/-- Definitional unfolding of `ellipticKernel2Reg`. -/
theorem ellipticKernel2Reg_def (x s : ℝ) :
    ellipticKernel2Reg x s = x * TauCeti.Real.legendreEc (Real.sqrt (x ^ 2 - s ^ 2) / x) :=
  rfl

/-- At $s = 0$ ($x > 0$), $K_2^{\mathrm{reg}}(x, 0) = x \mathrm{legendreEc}(1) = x$. -/
@[simp]
theorem ellipticKernel2Reg_zero {x : ℝ} (hx : 0 < x) : ellipticKernel2Reg x 0 = x := by
  rw [ellipticKernel2Reg_def, sq 0, mul_zero, sub_zero, Real.sqrt_sq hx.le,
    div_self hx.ne', TauCeti.Real.legendreEc_one, mul_one]

/-- At $s = x$, $K_2^{\mathrm{reg}}(x, x) = x \mathrm{legendreEc}(0) = \frac{\pi}{2} x$. -/
@[simp]
theorem ellipticKernel2Reg_self (x : ℝ) : ellipticKernel2Reg x x = (Real.pi / 2) * x := by
  rw [ellipticKernel2Reg_def, sub_self, Real.sqrt_zero, zero_div,
    TauCeti.Real.legendreEc_zero, mul_comm]

private lemma sin_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin θ :=
  Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩

private lemma sin_lt_one_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : Real.sin θ < 1 := by
  calc Real.sin θ < Real.sin (Real.pi / 2) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos]) le_rfl hθ.2
    _ = 1 := Real.sin_pi_div_two

private lemma cos_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

private lemma modulus_props {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    let k := Real.sqrt (x ^ 2 - s ^ 2) / x
    0 < x ∧ 0 < k ∧ k < 1 ∧ k ^ 2 < 1 ∧ x ^ 2 * k ^ 2 = x ^ 2 - s ^ 2 ∧
      1 - k ^ 2 = (s / x) ^ 2 ∧ Real.sqrt (1 - k ^ 2) = s / x := by
  intro k
  have hx : 0 < x := hs.trans hsx
  have hxs : 0 < x ^ 2 - s ^ 2 := by nlinarith
  have hk_pos : 0 < k := div_pos (Real.sqrt_pos.mpr hxs) hx
  have hk_sq : k ^ 2 = (x ^ 2 - s ^ 2) / x ^ 2 := by
    dsimp [k]; rw [div_pow, Real.sq_sqrt hxs.le]
  have hx_ne : x ≠ 0 := hx.ne'
  have hx2_k2 : x ^ 2 * k ^ 2 = x ^ 2 - s ^ 2 := by
    rw [hk_sq]; field_simp [hx_ne]
  have h1_sub : 1 - k ^ 2 = (s / x) ^ 2 := by
    rw [hk_sq]; field_simp [hx_ne]; ring
  have hsqrt_1 : Real.sqrt (1 - k ^ 2) = s / x := by
    rw [h1_sub, Real.sqrt_sq (div_nonneg hs.le hx.le)]
  have hk2_lt : k ^ 2 < 1 := by
    have hpos : 0 < (s / x) ^ 2 := sq_pos_of_pos (div_pos hs hx)
    linarith [h1_sub, hpos]
  have hk_lt : k < 1 := by nlinarith
  exact ⟨hx, hk_pos, hk_lt, hk2_lt, hx2_k2, h1_sub, hsqrt_1⟩

private lemma ellipticKernel_eq_integral_sin (n : ℕ) {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    ellipticKernel n x s =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        x ^ n * (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2) ^ ((n : ℝ) / 2) /
          (x * Real.sqrt (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2)) := by
  obtain ⟨hx, hk_pos, _, hk2_lt, hx2_k2, _, hsqrt_1⟩ := modulus_props hs hsx
  set k : ℝ := Real.sqrt (x ^ 2 - s ^ 2) / x
  let g : ℝ → ℝ := fun θ ↦ x * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)
  let g' : ℝ → ℝ := fun θ ↦
    -(x * k ^ 2 * Real.sin θ * Real.cos θ / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))
  have hrad_pos : ∀ θ : ℝ, 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by
    intro θ
    have hsin2 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have hk2_nonneg : 0 ≤ k ^ 2 := sq_nonneg k
    nlinarith
  have hg_deriv : ∀ θ ∈ Ioo 0 (Real.pi / 2),
      HasDerivWithinAt g (g' θ) (Ioo 0 (Real.pi / 2)) θ := by
    intro θ _
    have hd_sin2 : HasDerivAt (fun u ↦ 1 - k ^ 2 * Real.sin u ^ 2)
        (-(2 * k ^ 2 * Real.sin θ * Real.cos θ)) θ := by
      have h1 := ((Real.hasDerivAt_sin θ).pow 2).const_mul (k ^ 2)
      exact ((hasDerivAt_const θ (1 : ℝ)).sub h1).congr_deriv (by ring)
    have hd_sqrt := (hd_sin2.sqrt (hrad_pos θ).ne').const_mul x
    refine hd_sqrt.hasDerivWithinAt.congr_deriv ?_
    dsimp [g']; field_simp [(Real.sqrt_pos.mpr (hrad_pos θ)).ne']
  have hg_anti : StrictAntiOn g (Ioo 0 (Real.pi / 2)) := by
    intro a ha b hb hab
    have hsin_lt : Real.sin a < Real.sin b :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1, Real.pi_pos]) hb.2.le hab
    have hsin_pos : 0 < Real.sin a := sin_pos_Ioo ha
    have hsin2_lt : Real.sin a ^ 2 < Real.sin b ^ 2 := by nlinarith
    have hk2_pos : 0 < k ^ 2 := sq_pos_of_pos hk_pos
    have hrad_lt : 1 - k ^ 2 * Real.sin b ^ 2 < 1 - k ^ 2 * Real.sin a ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (hrad_pos b).le hrad_lt) hx
  have hg_img : g '' (Ioo 0 (Real.pi / 2)) = Ioo s x := by
    ext t
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hsin_pos : 0 < Real.sin θ := sin_pos_Ioo hθ
      have hsin_lt : Real.sin θ < 1 := sin_lt_one_Ioo hθ
      have hsin2_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hsin_pos
      have hsin2_lt : Real.sin θ ^ 2 < 1 := by nlinarith
      have hk2_pos : 0 < k ^ 2 := sq_pos_of_pos hk_pos
      have h1 : 1 - k ^ 2 < 1 - k ^ 2 * Real.sin θ ^ 2 := by nlinarith
      have h2 : 1 - k ^ 2 * Real.sin θ ^ 2 < 1 := by nlinarith
      refine ⟨?_, ?_⟩
      · have hsq : s / x < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
          rw [← hsqrt_1]; exact Real.sqrt_lt_sqrt (by positivity) h1
        dsimp [g]; rw [mul_comm]; exact (div_lt_iff₀ hx).mp hsq
      · have hsq : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) < 1 := by
          have hsr2 : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) < Real.sqrt 1 :=
            Real.sqrt_lt_sqrt (hrad_pos θ).le h2
          rwa [Real.sqrt_one] at hsr2
        dsimp [g]; nlinarith
    · rintro ⟨hst, htx⟩
      have hg_cont : ContinuousOn g (Icc 0 (Real.pi / 2)) :=
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))))).continuousOn
      have hg0 : g 0 = x := by dsimp [g]; simp
      have hgpi : g (Real.pi / 2) = s := by
        dsimp [g]; rw [Real.sin_pi_div_two, one_pow, mul_one, hsqrt_1, mul_div_cancel₀ _ hx.ne']
      have hivt := intermediate_value_Ioo' (a := (0 : ℝ)) (b := Real.pi / 2) (by positivity) hg_cont
      rw [hg0, hgpi] at hivt
      obtain ⟨θ, hθ, rfl⟩ := hivt ⟨hst, htx⟩
      exact ⟨θ, hθ, rfl⟩
  rw [ellipticKernel_def, intervalIntegral.integral_of_le hsx.le,
    integral_Ioc_eq_integral_Ioo, ← hg_img,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hg_deriv
      hg_anti.injOn,
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin_pos : 0 < Real.sin θ := sin_pos_Ioo hθ
  have hcos_pos : 0 < Real.cos θ := cos_pos_Ioo hθ
  have hrad := hrad_pos θ
  have hsqrt_rad_pos : 0 < Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hrad
  have hnum_nonneg : 0 ≤ x * k ^ 2 * Real.sin θ * Real.cos θ /
      Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by positivity
  have habs_g' : |g' θ| =
      x * k ^ 2 * Real.sin θ * Real.cos θ / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := by
    dsimp [g']; rw [abs_neg, abs_of_nonneg hnum_nonneg]
  have hg_sq : g θ ^ 2 = x ^ 2 * (1 - k ^ 2 * Real.sin θ ^ 2) := by
    dsimp [g]; rw [mul_pow, Real.sq_sqrt hrad.le]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hprod_eq : (g θ ^ 2 - s ^ 2) * (x ^ 2 - g θ ^ 2) =
      (x ^ 2 * k ^ 2 * Real.sin θ * Real.cos θ) ^ 2 := by
    rw [hg_sq]
    have hdiff1 : x ^ 2 * (1 - k ^ 2 * Real.sin θ ^ 2) - s ^ 2 =
        x ^ 2 * k ^ 2 * Real.cos θ ^ 2 := by
      calc x ^ 2 * (1 - k ^ 2 * Real.sin θ ^ 2) - s ^ 2
          = (x ^ 2 - s ^ 2) - x ^ 2 * k ^ 2 * Real.sin θ ^ 2 := by ring
        _ = x ^ 2 * k ^ 2 * (1 - Real.sin θ ^ 2) := by rw [hx2_k2]; ring
        _ = x ^ 2 * k ^ 2 * Real.cos θ ^ 2 := by
            rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 from (eq_sub_of_add_eq' hsc).symm]
    have hdiff2 : x ^ 2 - x ^ 2 * (1 - k ^ 2 * Real.sin θ ^ 2) =
        x ^ 2 * k ^ 2 * Real.sin θ ^ 2 := by ring
    rw [hdiff1, hdiff2]; ring
  have hsqrt_prod : Real.sqrt ((g θ ^ 2 - s ^ 2) * (x ^ 2 - g θ ^ 2)) =
      x ^ 2 * k ^ 2 * Real.sin θ * Real.cos θ := by
    rw [hprod_eq, Real.sqrt_sq (by positivity)]
  have hg_rpow : (g θ) ^ n = x ^ n * (1 - k ^ 2 * Real.sin θ ^ 2) ^ ((n : ℝ) / 2) := by
    dsimp [g]
    rw [mul_pow, ← Real.rpow_natCast (Real.sqrt _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hrad.le, one_div_mul_eq_div]
  rw [smul_eq_mul, habs_g', hg_rpow, hsqrt_prod]
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hx_ne : x ≠ 0 := hx.ne'
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have hcos_ne : Real.cos θ ≠ 0 := hcos_pos.ne'
  have hsr_ne : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≠ 0 := hsqrt_rad_pos.ne'
  field_simp [hx_ne, hk_ne, hsin_ne, hcos_ne, hsr_ne]

/-- Evaluation of $K_0(x, s)$ via the complete elliptic integral of the first kind:
$K_0(x, s) = \frac{1}{x}\mathrm{legendreK}\!\left(\frac{\sqrt{x^2 - s^2}}{x}\right)$
for $0 < s < x$. -/
theorem ellipticKernel_zero_eq_legendreK {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    ellipticKernel 0 x s = TauCeti.Real.legendreK (Real.sqrt (x ^ 2 - s ^ 2) / x) / x := by
  rw [ellipticKernel_eq_integral_sin 0 hs hsx, TauCeti.Real.legendreK_def,
    TauCeti.Real.legendreF_def, ← intervalIntegral.integral_div]
  congr 1 with θ
  rw [Nat.cast_zero, zero_div, Real.rpow_zero, pow_zero, one_mul,
    TauCeti.Real.legendreF_integrand_eq_inv_sqrt]
  ring

/-- Evaluation of $K_2(x, s)$ via the complete elliptic integral of the second kind:
$K_2(x, s) = x\,\mathrm{legendreEc}\!\left(\frac{\sqrt{x^2 - s^2}}{x}\right)$
for $0 < s < x$. -/
theorem ellipticKernel_two_eq_legendreEc {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    ellipticKernel 2 x s = x * TauCeti.Real.legendreEc (Real.sqrt (x ^ 2 - s ^ 2) / x) := by
  have hx : 0 < x := hs.trans hsx
  rw [ellipticKernel_eq_integral_sin 2 hs hsx, TauCeti.Real.legendreEc_def,
    TauCeti.Real.legendreE_def, ← intervalIntegral.integral_const_mul]
  congr 1 with θ
  have hrad : 0 < 1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2 := by
    obtain ⟨_, _, _, hk2_lt, _, _, _⟩ := modulus_props hs hsx
    have hsin2 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    nlinarith [sq_nonneg (Real.sqrt (x ^ 2 - s ^ 2) / x)]
  rw [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have hsr_ne : Real.sqrt (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad).ne'
  have hx_ne : x ≠ 0 := hx.ne'
  have hsr_pow : Real.sqrt (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2) =
      (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) :=
    Real.sqrt_eq_rpow _
  rw [div_eq_iff (mul_ne_zero hx_ne hsr_ne), hsr_pow]
  calc x ^ 2 * (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2)
      = x * ((1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) *
          (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ)) * x := by
        rw [← Real.rpow_add hrad, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]; ring
    _ = x * (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) *
          (x * (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2) ^ (1 / 2 : ℝ)) := by ring

/-- Evaluation of $K_0(x, s)$ via `Real.completeEllipticK`:
$K_0(x, s) = \frac{1}{x} K\!\left(\frac{\sqrt{x^2 - s^2}}{x}\right)$ for $0 < s < x$. -/
theorem ellipticKernel_zero_eq_completeEllipticK {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    ellipticKernel 0 x s = Real.completeEllipticK (Real.sqrt (x ^ 2 - s ^ 2) / x) / x := by
  rw [ellipticKernel_eq_integral_sin 0 hs hsx, Real.completeEllipticK_def,
    ← intervalIntegral.integral_div]
  congr 1 with θ
  rw [Nat.cast_zero, zero_div, Real.rpow_zero, pow_zero, one_mul]
  ring

/-- Evaluation of $K_2(x, s)$ via `Real.completeEllipticE`:
$K_2(x, s) = x\, E\!\left(\frac{\sqrt{x^2 - s^2}}{x}\right)$ for $0 < s < x$. -/
theorem ellipticKernel_two_eq_completeEllipticE {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    ellipticKernel 2 x s = x * Real.completeEllipticE (Real.sqrt (x ^ 2 - s ^ 2) / x) := by
  have hx : 0 < x := hs.trans hsx
  rw [ellipticKernel_eq_integral_sin 2 hs hsx, Real.completeEllipticE_def,
    ← intervalIntegral.integral_const_mul]
  congr 1 with θ
  have hrad : 0 < 1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2 := by
    obtain ⟨_, _, _, hk2_lt, _, _, _⟩ := modulus_props hs hsx
    have hsin2 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    nlinarith [sq_nonneg (Real.sqrt (x ^ 2 - s ^ 2) / x)]
  rw [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have hsr_ne : Real.sqrt (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad).ne'
  rw [div_eq_iff (mul_ne_zero hx.ne' hsr_ne)]
  calc x ^ 2 * (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2)
      = x ^ 2 * (Real.sqrt (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt hrad.le]
    _ = x * Real.sqrt (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2) *
          (x * Real.sqrt (1 - (Real.sqrt (x ^ 2 - s ^ 2) / x) ^ 2 * Real.sin θ ^ 2)) := by ring

/-- Agreement of $K_2(x, s)$ with its continuous regularization $K_2^{\mathrm{reg}}(x, s)$
on $(0, x)$. -/
theorem ellipticKernel_two_eq_reg {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    ellipticKernel 2 x s = ellipticKernel2Reg x s :=
  ellipticKernel_two_eq_legendreEc hs hsx

/-! ### Derivative, Continuity, and Uniform Kernel Bounds -/

/-- Exact $s$-derivative of $K_2^{\mathrm{reg}}(x, s)$ for $0 < s < x$:
$$\partial_s K_2^{\mathrm{reg}}(x, s) =
\frac{s \bigl(x^2 K_0(x, s) - K_2(x, s)\bigr)}{x^2 - s^2}.$$ -/
theorem hasDerivAt_ellipticKernel2Reg {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    HasDerivAt (ellipticKernel2Reg x)
      (s * (x ^ 2 * ellipticKernel 0 x s - ellipticKernel 2 x s) / (x ^ 2 - s ^ 2)) s := by
  obtain ⟨hx, hk_pos, _, hk2_lt, hx2_k2, _, _⟩ := modulus_props hs hsx
  set k : ℝ := Real.sqrt (x ^ 2 - s ^ 2) / x
  have hxs : 0 < x ^ 2 - s ^ 2 := by nlinarith
  have hd_sub : HasDerivAt (fun u ↦ x ^ 2 - u ^ 2) (-(2 * s)) s := by
    exact ((hasDerivAt_const s (x ^ 2)).sub (hasDerivAt_pow 2 s)).congr_deriv (by simp)
  have hd_k : HasDerivAt (fun u ↦ Real.sqrt (x ^ 2 - u ^ 2) / x)
      (-s / (x * Real.sqrt (x ^ 2 - s ^ 2))) s := by
    refine ((hd_sub.sqrt hxs.ne').div_const x).congr_deriv ?_
    field_simp [(Real.sqrt_pos.mpr hxs).ne']
  have hd_ec := ((TauCeti.Real.hasDerivAt_legendreEc hk2_lt).comp s hd_k).const_mul x
  refine hd_ec.congr_deriv ?_
  rw [ellipticKernel_zero_eq_legendreK hs hsx, ellipticKernel_two_eq_legendreEc hs hsx]
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hx_ne : x ≠ 0 := hx.ne'
  have hxs_ne : x ^ 2 - s ^ 2 ≠ 0 := hxs.ne'
  have hk_def : Real.sqrt (x ^ 2 - s ^ 2) = x * k := by dsimp [k]; field_simp [hx_ne]
  calc x * ((TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k) / k *
          (-s / (x * Real.sqrt (x ^ 2 - s ^ 2))))
      = x * ((TauCeti.Real.legendreEc k - TauCeti.Real.legendreK k) / k *
          (-s / (x * (x * k)))) := by rw [hk_def]
    _ = s * (x * TauCeti.Real.legendreK k - x * TauCeti.Real.legendreEc k) /
          (x ^ 2 * k ^ 2) := by field_simp [hx_ne, hk_ne]; ring
    _ = s * (x ^ 2 * (TauCeti.Real.legendreK k / x) - x * TauCeti.Real.legendreEc k) /
          (x ^ 2 - s ^ 2) := by rw [hx2_k2]; field_simp [hx_ne, hxs_ne]

/-- Exact $s$-derivative of $K_2(x, s)$ for $0 < s < x$. -/
theorem hasDerivAt_ellipticKernel_two {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    HasDerivAt (ellipticKernel 2 x)
      (s * (x ^ 2 * ellipticKernel 0 x s - ellipticKernel 2 x s) / (x ^ 2 - s ^ 2)) s := by
  refine (hasDerivAt_ellipticKernel2Reg hs hsx).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs hsx] with u hu
  exact ellipticKernel_two_eq_reg hu.1 hu.2

/-- Nonnegativity of $s K_0(x, s)$ for $0 < s < x$. -/
theorem ellipticKernel_zero_mul_nonneg {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    0 ≤ s * ellipticKernel 0 x s := by
  obtain ⟨hx, _, _, hk2_lt, _, _, _⟩ := modulus_props hs hsx
  rw [ellipticKernel_zero_eq_legendreK hs hsx]
  exact mul_nonneg hs.le
    (div_nonneg (TauCeti.Real.legendreK_pos hk2_lt).le hx.le)

/-- Uniform upper bound $s K_0(x, s) \le \pi / 2$ for all $0 < s < x$. -/
theorem ellipticKernel_zero_mul_le {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    s * ellipticKernel 0 x s ≤ Real.pi / 2 := by
  obtain ⟨hx, _, _, hk2_lt, _, _, hsqrt_1⟩ := modulus_props hs hsx
  rw [ellipticKernel_zero_eq_legendreK hs hsx]
  have hle := TauCeti.Real.legendreK_le_pi_div_two_div_sqrt hk2_lt
  rw [hsqrt_1] at hle
  have hsimp : Real.pi / 2 / (s / x) = (Real.pi / 2) * x / s := by
    field_simp [hx.ne', hs.ne']
  rw [hsimp] at hle
  have hdiv : TauCeti.Real.legendreK (Real.sqrt (x ^ 2 - s ^ 2) / x) / x ≤ (Real.pi / 2) / s := by
    rw [div_le_div_iff₀ hx hs]
    calc TauCeti.Real.legendreK (Real.sqrt (x ^ 2 - s ^ 2) / x) * s
        ≤ ((Real.pi / 2) * x / s) * s := mul_le_mul_of_nonneg_right hle hs.le
      _ = (Real.pi / 2) * x := div_mul_cancel₀ _ hs.ne'
  calc s * (TauCeti.Real.legendreK (Real.sqrt (x ^ 2 - s ^ 2) / x) / x)
      ≤ s * ((Real.pi / 2) / s) := mul_le_mul_of_nonneg_left hdiv hs.le
    _ = Real.pi / 2 := mul_div_cancel₀ _ hs.ne'

private lemma legendreEc_le_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    TauCeti.Real.legendreEc k ≤ TauCeti.Real.legendreK k := by
  rw [TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def,
    TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def]
  refine intervalIntegral.integral_mono_on (by positivity)
    (TauCeti.Real.intervalIntegrable_legendreE_integrand k 0 (Real.pi / 2))
    (TauCeti.Real.intervalIntegrable_legendreF_integrand hk 0 (Real.pi / 2))
    fun θ _ ↦ ?_
  exact (TauCeti.Real.legendreE_integrand_le_one k θ).trans
    (TauCeti.Real.one_le_legendreF_integrand hk θ)

/-- Nonnegativity of $\partial_s K_2^{\mathrm{reg}}(x, s)$ for $0 < s < x$. -/
theorem deriv_ellipticKernel2Reg_nonneg {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    0 ≤ deriv (ellipticKernel2Reg x) s := by
  obtain ⟨hx, _, _, hk2_lt, _, _, _⟩ := modulus_props hs hsx
  rw [(hasDerivAt_ellipticKernel2Reg hs hsx).deriv,
    ellipticKernel_zero_eq_legendreK hs hsx, ellipticKernel_two_eq_legendreEc hs hsx]
  have hxs : 0 < x ^ 2 - s ^ 2 := by nlinarith
  have hdiff : 0 ≤ x ^ 2 * (TauCeti.Real.legendreK (Real.sqrt (x ^ 2 - s ^ 2) / x) / x) -
      x * TauCeti.Real.legendreEc (Real.sqrt (x ^ 2 - s ^ 2) / x) := by
    have hmul : x ^ 2 * (TauCeti.Real.legendreK (Real.sqrt (x ^ 2 - s ^ 2) / x) / x) =
        x * TauCeti.Real.legendreK (Real.sqrt (x ^ 2 - s ^ 2) / x) := by
      field_simp [hx.ne']
    rw [hmul, ← mul_sub]
    exact mul_nonneg hx.le (sub_nonneg.mpr (legendreEc_le_legendreK hk2_lt))
  exact div_nonneg (mul_nonneg hs.le hdiff) hxs.le

/-- Uniform upper bound $\partial_s K_2^{\mathrm{reg}}(x, s) \le 2\pi$ for all $0 < s < x$. -/
theorem deriv_ellipticKernel2Reg_le {x s : ℝ} (hs : 0 < s) (hsx : s < x) :
    deriv (ellipticKernel2Reg x) s ≤ 2 * Real.pi := by
  obtain ⟨hx, _, _, hk2_lt, hx2_k2, _, _⟩ := modulus_props hs hsx
  set k : ℝ := Real.sqrt (x ^ 2 - s ^ 2) / x
  have hxs : 0 < x ^ 2 - s ^ 2 := by nlinarith
  rw [(hasDerivAt_ellipticKernel2Reg hs hsx).deriv]
  by_cases hhalf : s ≤ x / 2
  · have hk0_le : s * ellipticKernel 0 x s ≤ Real.pi / 2 := ellipticKernel_zero_mul_le hs hsx
    have hk2_nonneg : 0 ≤ ellipticKernel 2 x s := by
      rw [ellipticKernel_two_eq_legendreEc hs hsx]
      exact mul_nonneg hx.le (TauCeti.Real.legendreEc_pos k).le
    have hnum : s * (x ^ 2 * ellipticKernel 0 x s - ellipticKernel 2 x s) ≤
        (Real.pi / 2) * x ^ 2 := by
      calc s * (x ^ 2 * ellipticKernel 0 x s - ellipticKernel 2 x s)
          = x ^ 2 * (s * ellipticKernel 0 x s) - s * ellipticKernel 2 x s := by ring
        _ ≤ x ^ 2 * (Real.pi / 2) - 0 :=
            sub_le_sub (mul_le_mul_of_nonneg_left hk0_le (sq_nonneg x))
              (mul_nonneg hs.le hk2_nonneg)
        _ = (Real.pi / 2) * x ^ 2 := by ring
    have hden : (3 / 4 : ℝ) * x ^ 2 ≤ x ^ 2 - s ^ 2 := by nlinarith
    calc s * (x ^ 2 * ellipticKernel 0 x s - ellipticKernel 2 x s) / (x ^ 2 - s ^ 2)
        ≤ ((Real.pi / 2) * x ^ 2) / ((3 / 4 : ℝ) * x ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (2 / 3 : ℝ) * Real.pi := by field_simp [hx.ne']; ring
      _ ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  · push Not at hhalf
    rw [ellipticKernel_zero_eq_legendreK hs hsx, ellipticKernel_two_eq_legendreEc hs hsx]
    have hdiff_eq : TauCeti.Real.legendreK k - TauCeti.Real.legendreEc k =
        k ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 := by
      have hk_sin : k ^ 2 * Real.sin (Real.pi / 2) ^ 2 < 1 := by
        rw [Real.sin_pi_div_two, one_pow, mul_one]; exact hk2_lt
      rw [TauCeti.Real.legendreEc_def, TauCeti.Real.legendreK_def,
        TauCeti.Real.legendreE_eq_legendreF_sub (by positivity) le_rfl hk_sin]
      ring
    have hx_ne : x ≠ 0 := hx.ne'
    have hxs_ne : x ^ 2 - s ^ 2 ≠ 0 := hxs.ne'
    have hrewrite :
        s * (x ^ 2 * (TauCeti.Real.legendreK k / x) - x * TauCeti.Real.legendreEc k) /
          (x ^ 2 - s ^ 2) =
        (s / x) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 := by
      have h1 : x ^ 2 * (TauCeti.Real.legendreK k / x) - x * TauCeti.Real.legendreEc k =
          x * (TauCeti.Real.legendreK k - TauCeti.Real.legendreEc k) := by field_simp [hx_ne]
      rw [h1, hdiff_eq]
      calc s * (x * (k ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
              (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2)) / (x ^ 2 - s ^ 2)
          = (s * (x ^ 2 * k ^ 2) / (x * (x ^ 2 - s ^ 2))) *
              ∫ θ in (0 : ℝ)..(Real.pi / 2),
                (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 := by
            field_simp [hx_ne, hxs_ne]
        _ = (s / x) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
              (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 := by
            rw [hx2_k2]; field_simp [hx_ne, hxs_ne]
    rw [hrewrite]
    have h_int_le :
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2 ≤
        (1 - k ^ 2) ^ (-1 / 2 : ℝ) * (Real.pi / 2) := by
      calc ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2
          ≤ ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 - k ^ 2) ^ (-1 / 2 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by positivity)
              ((TauCeti.Real.intervalIntegrable_legendreF_integrand hk2_lt 0
                (Real.pi / 2)).mul_continuousOn (Real.continuous_sin.pow 2).continuousOn)
              intervalIntegrable_const
              fun θ _ ↦ ?_
            have hle1 := TauCeti.Real.legendreF_integrand_le hk2_lt θ
            have hnonneg : 0 ≤ (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
              (TauCeti.Real.one_le_legendreF_integrand hk2_lt θ).trans' zero_le_one
            nlinarith [Real.sin_sq_le_one θ]
        _ = (1 - k ^ 2) ^ (-1 / 2 : ℝ) * (Real.pi / 2) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    have h1k : (1 - k ^ 2) ^ (-1 / 2 : ℝ) = x / s := by
      have hpos1 : 0 < 1 - k ^ 2 := by rw [(modulus_props hs hsx).2.2.2.2.2.1]; positivity
      rw [show (-1 / 2 : ℝ) = -((1 / 2 : ℝ)) by norm_num, Real.rpow_neg hpos1.le,
        ← Real.sqrt_eq_rpow, (modulus_props hs hsx).2.2.2.2.2.2, inv_div]
    rw [h1k] at h_int_le
    calc (s / x) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (1 - k ^ 2 * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) * Real.sin θ ^ 2
        ≤ (s / x) * ((x / s) * (Real.pi / 2)) :=
          mul_le_mul_of_nonneg_left h_int_le (div_nonneg hs.le hx.le)
      _ = Real.pi / 2 := by field_simp [hx.ne', hs.ne']
      _ ≤ 2 * Real.pi := by linarith [Real.pi_pos]

/-- Continuity of $s \mapsto K_0(\sigma, s)$ on $(0, \sigma)$. -/
theorem continuousOn_ellipticKernel_zero {σ : ℝ} :
    ContinuousOn (ellipticKernel 0 σ) (Ioo 0 σ) := by
  have hk_c : ContinuousOn (fun u ↦ Real.sqrt (σ ^ 2 - u ^ 2) / σ) (Ioo 0 σ) :=
    ((Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_id.pow 2))).div_const σ).continuousOn
  have hk_maps : MapsTo (fun u ↦ Real.sqrt (σ ^ 2 - u ^ 2) / σ) (Ioo 0 σ)
      {k | k ^ 2 < 1} := fun u hu ↦ (modulus_props hu.1 hu.2).2.2.2.1
  exact ((TauCeti.Real.continuousOn_legendreK.comp hk_c hk_maps).div_const σ).congr
    fun u hu ↦ ellipticKernel_zero_eq_legendreK hu.1 hu.2

/-- Continuity of $s \mapsto \partial_s K_2^{\mathrm{reg}}(\sigma, s)$ on $(0, \sigma)$. -/
theorem continuousOn_deriv_ellipticKernel2Reg {σ : ℝ} :
    ContinuousOn (deriv (ellipticKernel2Reg σ)) (Ioo 0 σ) := by
  have heq : EqOn (deriv (ellipticKernel2Reg σ))
      (fun u ↦ u * (σ ^ 2 * ellipticKernel 0 σ u - ellipticKernel 2 σ u) / (σ ^ 2 - u ^ 2))
      (Ioo 0 σ) := fun u hu ↦ (hasDerivAt_ellipticKernel2Reg hu.1 hu.2).deriv
  have hk_c : ContinuousOn (fun u ↦ Real.sqrt (σ ^ 2 - u ^ 2) / σ) (Ioo 0 σ) :=
    ((Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_id.pow 2))).div_const σ).continuousOn
  have hk_maps : MapsTo (fun u ↦ Real.sqrt (σ ^ 2 - u ^ 2) / σ) (Ioo 0 σ)
      {k | k ^ 2 < 1} := fun u hu ↦ (modulus_props hu.1 hu.2).2.2.2.1
  have h_num_c : ContinuousOn
      (fun u ↦ u * (σ ^ 2 * (TauCeti.Real.legendreK (Real.sqrt (σ ^ 2 - u ^ 2) / σ) / σ) -
        σ * TauCeti.Real.legendreEc (Real.sqrt (σ ^ 2 - u ^ 2) / σ))) (Ioo 0 σ) :=
    continuousOn_id.mul ((continuousOn_const.mul
      ((TauCeti.Real.continuousOn_legendreK.comp hk_c hk_maps).div_const σ)).sub
      (continuousOn_const.mul (TauCeti.Real.continuous_legendreEc.comp_continuousOn hk_c)))
  have hcongr2 : EqOn
      (fun u ↦ u * (σ ^ 2 * ellipticKernel 0 σ u - ellipticKernel 2 σ u) / (σ ^ 2 - u ^ 2))
      (fun u ↦ (u * (σ ^ 2 * (TauCeti.Real.legendreK (Real.sqrt (σ ^ 2 - u ^ 2) / σ) / σ) -
        σ * TauCeti.Real.legendreEc (Real.sqrt (σ ^ 2 - u ^ 2) / σ))) / (σ ^ 2 - u ^ 2))
      (Ioo 0 σ) := fun u hu ↦ by
    dsimp only
    rw [ellipticKernel_zero_eq_legendreK hu.1 hu.2, ellipticKernel_two_eq_legendreEc hu.1 hu.2]
  exact (ContinuousOn.congr (h_num_c.div
    (continuous_const.sub (continuous_id.pow 2)).continuousOn
    fun u hu ↦ sub_ne_zero.mpr (by nlinarith [hu.1, hu.2] : σ ^ 2 ≠ u ^ 2)) hcongr2).congr heq

/-- Continuity of $s \mapsto K_2^{\mathrm{reg}}(\sigma, s)$ on $[0, \sigma]$. -/
theorem continuousOn_ellipticKernel2Reg {σ : ℝ} :
    ContinuousOn (ellipticKernel2Reg σ) (Icc 0 σ) := by
  have hk_c : Continuous (fun u ↦ Real.sqrt (σ ^ 2 - u ^ 2) / σ) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).div_const σ
  exact (continuous_const.mul (TauCeti.Real.continuous_legendreEc.comp hk_c)).continuousOn

end EllipticKernels

end Papers.arxiv_2304_04975
