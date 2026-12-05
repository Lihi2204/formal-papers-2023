module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11646.PointwiseSeries

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Weierstrass Functions and Mixed Cosine–Sine Divergence

Formalization of complex positive-frequency Weierstrass series, convergence of the mixed
cosine-sine Stieltjes integral sum, and divergence of the mixed cosine-sine iterated integral
difference from Section 1 (lines 68–70) and Section 3.1 (lines 521–557) of
`arXiv:2304.11646` (`main.tex`).

## Main declarations

- **Complex and one-indexed real Weierstrass series**:
  `complexWeierstrassPosTrunc`, `complexWeierstrassPos`, `weierstrassCosPosTrunc`,
  `weierstrassCosPos`, `weierstrassSinPosTrunc`, `weierstrassSinPos`,
  `complexWeierstrassPosTrunc_eq_add_mul_I`, `complexWeierstrassPos_eq_add_mul_I`,
  `exists_tendsto_integral_complexWeierstrassPosTrunc_mul_deriv`,
  `exists_tendsto_integral_weierstrassCosSinPosTrunc_add`.
- **Mixed cosine-sine divergence and concrete parameter witnesses**:
  `integral_weierstrassCosSinPosTrunc_sub_neg_one_one`,
  `integral_weierstrassCosSinPosTrunc_sub_zero_one`,
  `tendsto_integral_weierstrassCosSinPosTrunc_sub_neg_one_one_atTop`,
  `not_exists_tendsto_integral_weierstrassCosSinPosTrunc_sub_neg_one_one`,
  `tendsto_integral_weierstrassCosSinPosTrunc_sub_zero_one_atTop`,
  `not_exists_tendsto_integral_weierstrassCosSinPosTrunc_sub_zero_one`,
  `tendsto_integral_weierstrassCosPosTrunc_mul_deriv_sin_neg_one_one_atTop`,
  `tendsto_integral_weierstrassCosPosTrunc_mul_deriv_sin_zero_one_atTop`,
  `integral_centeredMixedWeierstrass_neg_one_one`,
  `tendsto_integral_centeredMixedWeierstrass_atTop`,
  `not_exists_tendsto_integral_centeredMixedWeierstrass`,
  `imkeller_weierstrass_example_divergence`,
  `imkeller_weierstrass_fig1_witness`,
  `weierstrassCosSinPosTrunc_two_three_roughPath_witness`.

## Source correspondence

- Sec. 3.1 complex Weierstrass & mixed cosine-sine sum convergence (lines 521–544):
  `complexWeierstrassPosTrunc`, `complexWeierstrassPos`, `weierstrassCosPosTrunc`,
  `weierstrassCosPos`, `weierstrassSinPosTrunc`, `weierstrassSinPos`,
  `complexWeierstrassPosTrunc_eq_add_mul_I`, `complexWeierstrassPos_eq_add_mul_I`,
  `exists_tendsto_integral_complexWeierstrassPosTrunc_mul_deriv`,
  `exists_tendsto_integral_weierstrassCosSinPosTrunc_add`.
- Sec. 1 (lines 68–70) & Sec. 3.1 (lines 545–557) Imkeller–Prömel mixed cosine-sine
  divergence: `integral_weierstrassCosSinPosTrunc_sub_neg_one_one`,
  `integral_weierstrassCosSinPosTrunc_sub_zero_one`,
  `tendsto_integral_weierstrassCosSinPosTrunc_sub_neg_one_one_atTop`,
  `tendsto_integral_weierstrassCosSinPosTrunc_sub_zero_one_atTop`,
  `tendsto_integral_weierstrassCosPosTrunc_mul_deriv_sin_neg_one_one_atTop`,
  `tendsto_integral_weierstrassCosPosTrunc_mul_deriv_sin_zero_one_atTop`,
  `integral_centeredMixedWeierstrass_neg_one_one`,
  `tendsto_integral_centeredMixedWeierstrass_atTop`,
  `imkeller_weierstrass_example_divergence`, `imkeller_weierstrass_fig1_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2304_11646

/-! ### 1. Complex Weierstrass functions and mixed cosine-sine sum convergence -/

/-- Truncated complex Weierstrass series
$f_N(t) = \sum_{n=1}^N b^{-\alpha n} e^{i b^n \pi t}$. -/
noncomputable def complexWeierstrassPosTrunc (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    (((b : ℝ) ^ (-α * (n : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((b : ℝ) ^ n * Real.pi * t : ℝ) : ℂ))

theorem complexWeierstrassPosTrunc_def (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) :
    complexWeierstrassPosTrunc b α N t = ∑ n ∈ Finset.Icc 1 N,
      (((b : ℝ) ^ (-α * (n : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((b : ℝ) ^ n * Real.pi * t : ℝ) : ℂ)) := rfl

@[simp, grind =] theorem complexWeierstrassPosTrunc_apply (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) :
    complexWeierstrassPosTrunc b α N t = ∑ n ∈ Finset.Icc 1 N,
      (((b : ℝ) ^ (-α * (n : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((b : ℝ) ^ n * Real.pi * t : ℝ) : ℂ)) := rfl

/-- Infinite complex Weierstrass series $f(t) = \sum_{n=1}^\infty b^{-\alpha n} e^{i b^n \pi t}$. -/
noncomputable def complexWeierstrassPos (b : ℕ) (α : ℝ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, (((b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((b : ℝ) ^ (n + 1) * Real.pi * t : ℝ) : ℂ))

theorem complexWeierstrassPos_def (b : ℕ) (α : ℝ) (t : ℝ) :
    complexWeierstrassPos b α t = ∑' n : ℕ, (((b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((b : ℝ) ^ (n + 1) * Real.pi * t : ℝ) : ℂ)) := rfl

@[simp, grind =] theorem complexWeierstrassPos_apply (b : ℕ) (α : ℝ) (t : ℝ) :
    complexWeierstrassPos b α t = ∑' n : ℕ, (((b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((b : ℝ) ^ (n + 1) * Real.pi * t : ℝ) : ℂ)) := rfl

/-- Truncated one-indexed cosine Weierstrass series
$F_{1,N}(t) = \sum_{n=1}^N b^{-\alpha n} \cos(b^n \pi t)$. -/
noncomputable def weierstrassCosPosTrunc (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ (-α * (n : ℝ)) * Real.cos ((b : ℝ) ^ n * Real.pi * t)

theorem weierstrassCosPosTrunc_def (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) :
    weierstrassCosPosTrunc b α N t =
      ∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ (-α * (n : ℝ)) * Real.cos ((b : ℝ) ^ n * Real.pi * t) := rfl

@[simp, grind =] theorem weierstrassCosPosTrunc_apply (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) :
    weierstrassCosPosTrunc b α N t =
      ∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ (-α * (n : ℝ)) * Real.cos ((b : ℝ) ^ n * Real.pi * t) := rfl

/-- Infinite one-indexed cosine Weierstrass series
$F_1(t) = \sum_{n=1}^\infty b^{-\alpha n} \cos(b^n \pi t)$. -/
noncomputable def weierstrassCosPos (b : ℕ) (α : ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) * Real.cos ((b : ℝ) ^ (n + 1) * Real.pi * t)

theorem weierstrassCosPos_def (b : ℕ) (α : ℝ) (t : ℝ) :
    weierstrassCosPos b α t = ∑' n : ℕ,
      (b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) * Real.cos ((b : ℝ) ^ (n + 1) * Real.pi * t) := rfl

@[simp, grind =] theorem weierstrassCosPos_apply (b : ℕ) (α : ℝ) (t : ℝ) :
    weierstrassCosPos b α t = ∑' n : ℕ,
      (b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) * Real.cos ((b : ℝ) ^ (n + 1) * Real.pi * t) := rfl

/-- Truncated one-indexed sine Weierstrass series
$F_{2,N}(t) = \sum_{n=1}^N b^{-\alpha n} \sin(b^n \pi t)$. -/
noncomputable def weierstrassSinPosTrunc (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ (-α * (n : ℝ)) * Real.sin ((b : ℝ) ^ n * Real.pi * t)

theorem weierstrassSinPosTrunc_def (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) :
    weierstrassSinPosTrunc b α N t =
      ∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ (-α * (n : ℝ)) * Real.sin ((b : ℝ) ^ n * Real.pi * t) := rfl

@[simp, grind =] theorem weierstrassSinPosTrunc_apply (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) :
    weierstrassSinPosTrunc b α N t =
      ∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ (-α * (n : ℝ)) * Real.sin ((b : ℝ) ^ n * Real.pi * t) := rfl

/-- Infinite one-indexed sine Weierstrass series
$F_2(t) = \sum_{n=1}^\infty b^{-\alpha n} \sin(b^n \pi t)$. -/
noncomputable def weierstrassSinPos (b : ℕ) (α : ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) * Real.sin ((b : ℝ) ^ (n + 1) * Real.pi * t)

theorem weierstrassSinPos_def (b : ℕ) (α : ℝ) (t : ℝ) :
    weierstrassSinPos b α t = ∑' n : ℕ,
      (b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) * Real.sin ((b : ℝ) ^ (n + 1) * Real.pi * t) := rfl

@[simp, grind =] theorem weierstrassSinPos_apply (b : ℕ) (α : ℝ) (t : ℝ) :
    weierstrassSinPos b α t = ∑' n : ℕ,
      (b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) * Real.sin ((b : ℝ) ^ (n + 1) * Real.pi * t) := rfl

private lemma complexWeierstrassPosTrunc_eq_posFreqSeriesTrunc (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) :
    complexWeierstrassPosTrunc b α N t =
      posFreqSeriesTrunc (fun n ↦ (((b : ℝ) ^ (-α * (n : ℝ)) : ℝ) : ℂ))
        (fun n ↦ (b : ℝ) ^ n * Real.pi) N t := by
  rw [complexWeierstrassPosTrunc_def, posFreqSeriesTrunc_def]
  exact Finset.sum_congr rfl fun n _ ↦ by congr 2; push_cast; ring

private lemma summable_norm_weierstrass_coeff {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ ↦ ‖(((b : ℝ) ^ (-α * (n : ℝ)) : ℝ) : ℂ)‖) := by
  have hb_gt : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  refine (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hb_gt (neg_lt_zero.mpr hα))).congr fun n ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]

private lemma cexp_I_mul_freq_eq (b n : ℕ) (t : ℝ) :
    Complex.exp (Complex.I * (((b : ℝ) ^ n * Real.pi * t : ℝ) : ℂ)) =
      (Real.cos ((b : ℝ) ^ n * Real.pi * t) : ℂ) +
        (Real.sin ((b : ℝ) ^ n * Real.pi * t) : ℂ) * Complex.I := by
  rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]

/-- Euler-formula decomposition $f_N = F_{1,N} + i F_{2,N}$ for `complexWeierstrassPosTrunc`. -/
theorem complexWeierstrassPosTrunc_eq_add_mul_I (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) :
    complexWeierstrassPosTrunc b α N t =
      (weierstrassCosPosTrunc b α N t : ℂ) + (weierstrassSinPosTrunc b α N t : ℂ) * Complex.I := by
  rw [complexWeierstrassPosTrunc_def, weierstrassCosPosTrunc_def, weierstrassSinPosTrunc_def,
    Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [cexp_I_mul_freq_eq, Complex.ofReal_mul, Complex.ofReal_mul]; ring

/-- Euler-formula decomposition $f = F_1 + i F_2$ for `complexWeierstrassPos`
when $b \ge 2$ and $\alpha > 0$. -/
theorem complexWeierstrassPos_eq_add_mul_I {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    complexWeierstrassPos b α t =
      (weierstrassCosPos b α t : ℂ) + (weierstrassSinPos b α t : ℂ) * Complex.I := by
  have hs_complex : Summable (fun n : ℕ ↦ (((b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((b : ℝ) ^ (n + 1) * Real.pi * t : ℝ) : ℂ))) :=
    (summable_posFreqSeries_term (summable_norm_weierstrass_coeff hb hα)
      (fun n ↦ (b : ℝ) ^ n * Real.pi) t).congr fun n ↦ by congr 2; push_cast; ring
  have hs_cos : Summable (fun n : ℕ ↦
      (b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) * Real.cos ((b : ℝ) ^ (n + 1) * Real.pi * t)) :=
    (Complex.reCLM.summable hs_complex).congr fun n ↦ by
      change (((((b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((b : ℝ) ^ (n + 1) * Real.pi * t : ℝ) : ℂ)))).re = _
      rw [cexp_I_mul_freq_eq, mul_add, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hs_sin : Summable (fun n : ℕ ↦
      (b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) * Real.sin ((b : ℝ) ^ (n + 1) * Real.pi * t)) :=
    (Complex.imCLM.summable hs_complex).congr fun n ↦ by
      change (((((b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((b : ℝ) ^ (n + 1) * Real.pi * t : ℝ) : ℂ)))).im = _
      rw [cexp_I_mul_freq_eq, mul_add, Complex.add_im, ← Complex.ofReal_mul, Complex.ofReal_im,
        ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  have hs_cosC : Summable (fun n : ℕ ↦ (((b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) *
      Real.cos ((b : ℝ) ^ (n + 1) * Real.pi * t) : ℝ) : ℂ)) := Complex.ofRealCLM.summable hs_cos
  have hs_sinR : Summable (fun n : ℕ ↦ (((b : ℝ) ^ (-α * ((n + 1 : ℕ) : ℝ)) *
      Real.sin ((b : ℝ) ^ (n + 1) * Real.pi * t) : ℝ) : ℂ)) := Complex.ofRealCLM.summable hs_sin
  rw [complexWeierstrassPos_def, weierstrassCosPos_def, weierstrassSinPos_def,
    ← Complex.ofRealCLM_apply, Complex.ofRealCLM.map_tsum hs_cos,
    ← Complex.ofRealCLM_apply, Complex.ofRealCLM.map_tsum hs_sin]
  simp only [Complex.ofRealCLM_apply]
  rw [← hs_sinR.tsum_mul_right Complex.I, ← hs_cosC.tsum_add (hs_sinR.mul_right Complex.I)]
  exact tsum_congr fun n ↦ by rw [cexp_I_mul_freq_eq, Complex.ofReal_mul, Complex.ofReal_mul]; ring

/-- Pointwise convergence of $\int_s^t f_N(r) g_N'(r)\,\mathrm{d}r$ for
$b_1, b_2 \ge 2$, $\alpha_1, \alpha_2 > 0$, $s, t \in \mathbb{R}$. -/
theorem exists_tendsto_integral_complexWeierstrassPosTrunc_mul_deriv {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (s t : ℝ) :
    ∃ L : ℂ, Filter.Tendsto (fun N ↦ ∫ r in s..t,
      complexWeierstrassPosTrunc b₁ α₁ N r * deriv (complexWeierstrassPosTrunc b₂ α₂ N) r)
      Filter.atTop (𝓝 L) := by
  rw [show (fun N ↦ ∫ r in s..t, complexWeierstrassPosTrunc b₁ α₁ N r *
        deriv (complexWeierstrassPosTrunc b₂ α₂ N) r) =
      (fun N ↦ ∫ r in s..t,
        posFreqSeriesTrunc (fun n ↦ (((b₁ : ℝ) ^ (-α₁ * (n : ℝ)) : ℝ) : ℂ))
          (fun n ↦ (b₁ : ℝ) ^ n * Real.pi) N r *
        deriv (posFreqSeriesTrunc (fun n ↦ (((b₂ : ℝ) ^ (-α₂ * (n : ℝ)) : ℝ) : ℂ))
          (fun n ↦ (b₂ : ℝ) ^ n * Real.pi) N) r) from funext fun N ↦ by
    rw [show complexWeierstrassPosTrunc b₁ α₁ N =
          posFreqSeriesTrunc (fun n ↦ (((b₁ : ℝ) ^ (-α₁ * (n : ℝ)) : ℝ) : ℂ))
            (fun n ↦ (b₁ : ℝ) ^ n * Real.pi) N from
        funext (complexWeierstrassPosTrunc_eq_posFreqSeriesTrunc b₁ α₁ N),
      show complexWeierstrassPosTrunc b₂ α₂ N =
          posFreqSeriesTrunc (fun n ↦ (((b₂ : ℝ) ^ (-α₂ * (n : ℝ)) : ℝ) : ℂ))
            (fun n ↦ (b₂ : ℝ) ^ n * Real.pi) N from
        funext (complexWeierstrassPosTrunc_eq_posFreqSeriesTrunc b₂ α₂ N)]]
  exact exists_tendsto_integral_posFreqSeriesTrunc_mul_deriv
    (fun n _ ↦ mul_pos (pow_pos (by positivity) n) Real.pi_pos)
    (fun n _ ↦ mul_pos (pow_pos (by positivity) n) Real.pi_pos)
    (summable_norm_weierstrass_coeff hb₁ hα₁) (summable_norm_weierstrass_coeff hb₂ hα₂) s t

private lemma contDiff_weierstrassCosPosTrunc (b : ℕ) (α : ℝ) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (weierstrassCosPosTrunc b α N) :=
  ContDiff.sum fun _ _ ↦ contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma contDiff_weierstrassSinPosTrunc (b : ℕ) (α : ℝ) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (weierstrassSinPosTrunc b α N) :=
  ContDiff.sum fun _ _ ↦ contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_mul_const_real (c r : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t) c r := by
  simpa only [mul_comm] using hasDerivAt_mul_const c

private lemma hasDerivAt_weierstrassCosPosTrunc (b : ℕ) (α : ℝ) (N : ℕ) (r : ℝ) :
    HasDerivAt (weierstrassCosPosTrunc b α N) (∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ (-α * (n : ℝ)) *
      (-Real.sin ((b : ℝ) ^ n * Real.pi * r) * ((b : ℝ) ^ n * Real.pi))) r :=
  HasDerivAt.fun_sum fun n _ ↦ (HasDerivAt.comp r (Real.hasDerivAt_cos ((b : ℝ) ^ n * Real.pi * r))
    (hasDerivAt_mul_const_real ((b : ℝ) ^ n * Real.pi) r)).const_mul ((b : ℝ) ^ (-α * (n : ℝ)))

private lemma hasDerivAt_weierstrassSinPosTrunc (b : ℕ) (α : ℝ) (N : ℕ) (r : ℝ) :
    HasDerivAt (weierstrassSinPosTrunc b α N) (∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ (-α * (n : ℝ)) *
      (Real.cos ((b : ℝ) ^ n * Real.pi * r) * ((b : ℝ) ^ n * Real.pi))) r :=
  HasDerivAt.fun_sum fun n _ ↦ (HasDerivAt.comp r (Real.hasDerivAt_sin ((b : ℝ) ^ n * Real.pi * r))
    (hasDerivAt_mul_const_real ((b : ℝ) ^ n * Real.pi) r)).const_mul ((b : ℝ) ^ (-α * (n : ℝ)))

private lemma deriv_complexWeierstrassPosTrunc_eq (b : ℕ) (α : ℝ) (N : ℕ) (r : ℝ) :
    deriv (complexWeierstrassPosTrunc b α N) r =
      ((deriv (weierstrassCosPosTrunc b α N) r : ℝ) : ℂ) +
        ((deriv (weierstrassSinPosTrunc b α N) r : ℝ) : ℂ) * Complex.I := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (weierstrassCosPosTrunc b α N t : ℂ))
      ((deriv (weierstrassCosPosTrunc b α N) r : ℝ) : ℂ) r :=
    (hasDerivAt_weierstrassCosPosTrunc b α N r).deriv ▸
      (hasDerivAt_weierstrassCosPosTrunc b α N r).ofReal_comp
  have hsin' : HasDerivAt (fun t : ℝ ↦ (weierstrassSinPosTrunc b α N t : ℂ))
      ((deriv (weierstrassSinPosTrunc b α N) r : ℝ) : ℂ) r :=
    (hasDerivAt_weierstrassSinPosTrunc b α N r).deriv ▸
      (hasDerivAt_weierstrassSinPosTrunc b α N r).ofReal_comp
  rw [show complexWeierstrassPosTrunc b α N = fun t : ℝ ↦
      (weierstrassCosPosTrunc b α N t : ℂ) + (weierstrassSinPosTrunc b α N t : ℂ) * Complex.I from
    funext (complexWeierstrassPosTrunc_eq_add_mul_I b α N)]
  exact (h1.add (hsin'.mul_const Complex.I)).deriv

private lemma im_integral_complexWeierstrassPosTrunc_mul_deriv (b₁ b₂ : ℕ) (α₁ α₂ : ℝ)
    (N : ℕ) (s t : ℝ) :
    (∫ r in s..t, complexWeierstrassPosTrunc b₁ α₁ N r *
        deriv (complexWeierstrassPosTrunc b₂ α₂ N) r).im =
      (∫ r in s..t,
        weierstrassCosPosTrunc b₁ α₁ N r * deriv (weierstrassSinPosTrunc b₂ α₂ N) r) +
      (∫ r in s..t,
        weierstrassSinPosTrunc b₁ α₁ N r * deriv (weierstrassCosPosTrunc b₂ α₂ N) r) := by
  have hc1 := (contDiff_weierstrassCosPosTrunc b₁ α₁ N).continuous
  have hs1 := (contDiff_weierstrassSinPosTrunc b₁ α₁ N).continuous
  have hc2' := (contDiff_weierstrassCosPosTrunc b₂ α₂ N).continuous_deriv (by simp)
  have hs2' := (contDiff_weierstrassSinPosTrunc b₂ α₂ N).continuous_deriv (by simp)
  have hintC : IntervalIntegrable (fun r ↦ complexWeierstrassPosTrunc b₁ α₁ N r *
      deriv (complexWeierstrassPosTrunc b₂ α₂ N) r) MeasureTheory.volume s t := by
    rw [show (fun r ↦ complexWeierstrassPosTrunc b₁ α₁ N r *
          deriv (complexWeierstrassPosTrunc b₂ α₂ N) r) =
        (fun r ↦ ((weierstrassCosPosTrunc b₁ α₁ N r : ℂ) +
            (weierstrassSinPosTrunc b₁ α₁ N r : ℂ) * Complex.I) *
          (((deriv (weierstrassCosPosTrunc b₂ α₂ N) r : ℝ) : ℂ) +
            ((deriv (weierstrassSinPosTrunc b₂ α₂ N) r : ℝ) : ℂ) * Complex.I)) from funext
      fun r ↦ by
        rw [complexWeierstrassPosTrunc_eq_add_mul_I, deriv_complexWeierstrassPosTrunc_eq]]
    exact (((Complex.continuous_ofReal.comp hc1).add
        ((Complex.continuous_ofReal.comp hs1).mul continuous_const)).mul
      ((Complex.continuous_ofReal.comp hc2').add
        ((Complex.continuous_ofReal.comp hs2').mul continuous_const))).intervalIntegrable s t
  have him : (fun r ↦ (complexWeierstrassPosTrunc b₁ α₁ N r *
        deriv (complexWeierstrassPosTrunc b₂ α₂ N) r).im) =
      (fun r ↦ weierstrassCosPosTrunc b₁ α₁ N r * deriv (weierstrassSinPosTrunc b₂ α₂ N) r +
        weierstrassSinPosTrunc b₁ α₁ N r * deriv (weierstrassCosPosTrunc b₂ α₂ N) r) := funext
    fun r ↦ by
      rw [complexWeierstrassPosTrunc_eq_add_mul_I, deriv_complexWeierstrassPosTrunc_eq]
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_I_re, Complex.I_im, mul_one, neg_zero, add_zero, zero_add]
      ring
  have hint1 : IntervalIntegrable (fun r ↦ weierstrassCosPosTrunc b₁ α₁ N r *
      deriv (weierstrassSinPosTrunc b₂ α₂ N) r) MeasureTheory.volume s t :=
    (hc1.mul hs2').intervalIntegrable s t
  have hint2 : IntervalIntegrable (fun r ↦ weierstrassSinPosTrunc b₁ α₁ N r *
      deriv (weierstrassCosPosTrunc b₂ α₂ N) r) MeasureTheory.volume s t :=
    (hs1.mul hc2').intervalIntegrable s t
  have him_int := intervalIntegral.intervalIntegral_im hintC
  change (∫ r in s..t, (complexWeierstrassPosTrunc b₁ α₁ N r *
      deriv (complexWeierstrassPosTrunc b₂ α₂ N) r).im) =
    (∫ r in s..t, complexWeierstrassPosTrunc b₁ α₁ N r *
      deriv (complexWeierstrassPosTrunc b₂ α₂ N) r).im at him_int
  rw [← him_int, him, intervalIntegral.integral_add hint1 hint2]

/-- Pointwise convergence of the mixed cosine-sine Stieltjes integral sum
$\int_s^t F_{1,N}(r) G_{2,N}'(r)\,\mathrm{d}r + \int_s^t F_{2,N}(r) G_{1,N}'(r)\,\mathrm{d}r$
for all integers $b_1, b_2 \ge 2$, exponents $\alpha_1, \alpha_2 > 0$, and $s, t \in \mathbb{R}$. -/
theorem exists_tendsto_integral_weierstrassCosSinPosTrunc_add {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (s t : ℝ) :
    ∃ L : ℝ, Filter.Tendsto (fun N ↦
      (∫ r in s..t, weierstrassCosPosTrunc b₁ α₁ N r * deriv (weierstrassSinPosTrunc b₂ α₂ N) r) +
      (∫ r in s..t, weierstrassSinPosTrunc b₁ α₁ N r * deriv (weierstrassCosPosTrunc b₂ α₂ N) r))
      Filter.atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_tendsto_integral_complexWeierstrassPosTrunc_mul_deriv
    hb₁ hb₂ hα₁ hα₂ s t
  have hlim : Filter.Tendsto (fun N ↦ (∫ r in s..t, complexWeierstrassPosTrunc b₁ α₁ N r *
      deriv (complexWeierstrassPosTrunc b₂ α₂ N) r).im) Filter.atTop (𝓝 L.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hL
  exact ⟨L.im, by simpa only [im_integral_complexWeierstrassPosTrunc_mul_deriv] using hlim⟩

private lemma integral_cos_freq_neg_one_one (ω : ℝ) :
    ∫ r in (-1 : ℝ)..1, Real.cos (ω * Real.pi * r) =
      if ω = 0 then 2 else 2 * Real.sin (ω * Real.pi) / (ω * Real.pi) := by
  split_ifs with hω
  · subst hω; simp [Real.cos_zero]; norm_num
  · have hωπ : ω * Real.pi ≠ 0 := mul_ne_zero hω Real.pi_ne_zero
    have hderiv : ∀ r ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
        (fun u : ℝ ↦ Real.sin (ω * Real.pi * u) / (ω * Real.pi)) (Real.cos (ω * Real.pi * r)) r :=
      fun r _ ↦ by
        simpa only [Function.comp_def, mul_div_cancel_right₀ _ hωπ] using
          (HasDerivAt.comp r (Real.hasDerivAt_sin (ω * Real.pi * r))
            (hasDerivAt_mul_const_real (ω * Real.pi) r)).div_const (ω * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
      mul_one, mul_neg, mul_one, Real.sin_neg, neg_div, sub_neg_eq_add, ← two_mul, mul_div_assoc]

private lemma integral_cos_or_sin_mul_orthog (isSin : Bool) (k m : ℕ) (_hk : 1 ≤ k) (_hm : 1 ≤ m) :
    ∫ r in (-1 : ℝ)..1,
        (if isSin then Real.sin (k * Real.pi * r) * Real.sin (m * Real.pi * r)
          else Real.cos (k * Real.pi * r) * Real.cos (m * Real.pi * r)) =
      if k = m then 1 else 0 := by
  have hsin_add : Real.sin (((k : ℝ) + m) * Real.pi) = 0 := by
    simpa [Int.cast_add] using Real.sin_int_mul_pi (k + m : ℤ)
  have hsin_sub : Real.sin (((k : ℝ) - m) * Real.pi) = 0 := by
    simpa [Int.cast_sub] using Real.sin_int_mul_pi (k - m : ℤ)
  have heq : (fun r : ℝ ↦
      if isSin then Real.sin (k * Real.pi * r) * Real.sin (m * Real.pi * r)
        else Real.cos (k * Real.pi * r) * Real.cos (m * Real.pi * r)) = fun r : ℝ ↦
      if isSin then (Real.cos (((k : ℝ) - m) * Real.pi * r) -
          Real.cos (((k : ℝ) + m) * Real.pi * r)) / 2
        else (Real.cos (((k : ℝ) + m) * Real.pi * r) +
          Real.cos (((k : ℝ) - m) * Real.pi * r)) / 2 := by
    ext r; have h1 := Real.cos_add ((k : ℝ) * Real.pi * r) ((m : ℝ) * Real.pi * r)
    have h2 := Real.cos_sub ((k : ℝ) * Real.pi * r) ((m : ℝ) * Real.pi * r)
    rw [show ((k : ℝ) + m) * Real.pi * r = (k : ℝ) * Real.pi * r + (m : ℝ) * Real.pi * r by ring,
      show ((k : ℝ) - m) * Real.pi * r = (k : ℝ) * Real.pi * r - (m : ℝ) * Real.pi * r by ring]
    cases isSin <;> simp <;> linarith
  have hint1 : IntervalIntegrable (fun r : ℝ ↦ Real.cos (((k : ℝ) + m) * Real.pi * r))
      MeasureTheory.volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable (fun r : ℝ ↦ Real.cos (((k : ℝ) - m) * Real.pi * r))
      MeasureTheory.volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (-1) 1
  have hplus_ne : (k : ℝ) + m ≠ 0 := by positivity
  rw [heq]; cases isSin
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2,
      integral_cos_freq_neg_one_one ((k : ℝ) + m), integral_cos_freq_neg_one_one ((k : ℝ) - m),
      ite_eq_right (fun h ↦ absurd h hplus_ne), hsin_add, mul_zero, zero_div, zero_add]
    by_cases hkm : k = m
    · subst hkm; simp
    · rw [ite_eq_right (fun h ↦ absurd h (fun h0 ↦ hkm (by exact_mod_cast sub_eq_zero.mp h0))),
        ite_eq_right (fun h ↦ absurd h hkm), hsin_sub, mul_zero, zero_div, zero_div]
  · simp only [↓reduceIte]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hint2 hint1,
      integral_cos_freq_neg_one_one ((k : ℝ) - m), integral_cos_freq_neg_one_one ((k : ℝ) + m),
      ite_eq_right (fun h ↦ absurd h hplus_ne), hsin_add, mul_zero, zero_div, sub_zero]
    by_cases hkm : k = m
    · subst hkm; simp
    · rw [ite_eq_right (fun h ↦ absurd h (fun h0 ↦ hkm (by exact_mod_cast sub_eq_zero.mp h0))),
        ite_eq_right (fun h ↦ absurd h hkm), hsin_sub, mul_zero, zero_div, zero_div]

private lemma integral_even_zero_one {f : ℝ → ℝ} (hf : ∀ r, f (-r) = f r)
    (hint : IntervalIntegrable f MeasureTheory.volume (-1) 1) :
    ∫ r in (0 : ℝ)..1, f r = (∫ r in (-1 : ℝ)..1, f r) / 2 := by
  have hint01 : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    hint.mono_set (Set.uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
  have hintn10 : IntervalIntegrable f MeasureTheory.volume (-1) 0 :=
    hint.mono_set (Set.uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
  have hneg : ∫ r in (-1 : ℝ)..0, f r = ∫ r in (0 : ℝ)..1, f r := by
    have h := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero] at h; simpa only [hf] using h.symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hintn10 hint01
  linarith

private lemma integral_cos_or_sin_mul_zero_one (isSin : Bool) (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∫ r in (0 : ℝ)..1,
        (if isSin then Real.sin (k * Real.pi * r) * Real.sin (m * Real.pi * r)
          else Real.cos (k * Real.pi * r) * Real.cos (m * Real.pi * r)) =
      if k = m then 1 / 2 else 0 := by
  cases isSin
  · have hint : IntervalIntegrable (fun r : ℝ ↦ Real.cos (k * Real.pi * r) *
        Real.cos (m * Real.pi * r)) MeasureTheory.volume (-1) 1 :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable (-1) 1
    have h := integral_cos_or_sin_mul_orthog false k m hk hm
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [integral_even_zero_one (fun r ↦ by simp only [mul_neg, Real.cos_neg]) hint, h]
    split_ifs <;> norm_num
  · have hint : IntervalIntegrable (fun r : ℝ ↦ Real.sin (k * Real.pi * r) *
        Real.sin (m * Real.pi * r)) MeasureTheory.volume (-1) 1 :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable (-1) 1
    have h := integral_cos_or_sin_mul_orthog true k m hk hm
    simp only [↓reduceIte] at h ⊢
    rw [integral_even_zero_one (fun r ↦ by simp only [mul_neg, Real.sin_neg]; ring) hint, h]
    split_ifs <;> norm_num

private lemma integral_trig_sum_bilinear (c₁ c₂ : ℕ → ℝ) (k : ℕ → ℕ) (S : Finset ℕ) (a b : ℝ)
    (T₁ T₂ : ℝ → ℝ) (hT₁ : Continuous T₁) (hT₂ : Continuous T₂)
    (horth : ∀ n m : ℕ, ∫ r in a..b, T₁ ((k n : ℝ) * Real.pi * r) *
        T₂ ((k m : ℝ) * Real.pi * r) = if n = m then (b - a) / 2 else 0) :
    ∫ r in a..b, (∑ n ∈ S, c₁ n * T₁ ((k n : ℝ) * Real.pi * r)) *
        (∑ m ∈ S, c₂ m * ((k m : ℝ) * Real.pi) * T₂ ((k m : ℝ) * Real.pi * r)) =
      ((b - a) / 2) * Real.pi * ∑ n ∈ S, c₁ n * c₂ n * (k n : ℝ) := by
  have hint_t : ∀ n m : ℕ, IntervalIntegrable
      (fun r : ℝ ↦ (c₁ n * c₂ m * ((k m : ℝ) * Real.pi)) *
        (T₁ ((k n : ℝ) * Real.pi * r) * T₂ ((k m : ℝ) * Real.pi * r)))
      MeasureTheory.volume a b := fun n m ↦
    (continuous_const.mul ((hT₁.comp (continuous_const.mul continuous_id)).mul
      (hT₂.comp (continuous_const.mul continuous_id)))).intervalIntegrable a b
  have hint_outer : ∀ n ∈ S, IntervalIntegrable
      (fun r : ℝ ↦ ∑ m ∈ S, (c₁ n * c₂ m * ((k m : ℝ) * Real.pi)) *
        (T₁ ((k n : ℝ) * Real.pi * r) * T₂ ((k m : ℝ) * Real.pi * r)))
      MeasureTheory.volume a b := fun n _ ↦ by
    rw [show (fun r : ℝ ↦ ∑ m ∈ S, (c₁ n * c₂ m * ((k m : ℝ) * Real.pi)) *
        (T₁ ((k n : ℝ) * Real.pi * r) * T₂ ((k m : ℝ) * Real.pi * r))) =
        ∑ m ∈ S, fun r : ℝ ↦ (c₁ n * c₂ m * ((k m : ℝ) * Real.pi)) *
          (T₁ ((k n : ℝ) * Real.pi * r) * T₂ ((k m : ℝ) * Real.pi * r)) from
      by ext r; simp only [Finset.sum_apply]]
    exact IntervalIntegrable.sum S fun m _ ↦ hint_t n m
  simp_rw [show ∀ r : ℝ, (∑ n ∈ S, c₁ n * T₁ ((k n : ℝ) * Real.pi * r)) *
      (∑ m ∈ S, c₂ m * ((k m : ℝ) * Real.pi) * T₂ ((k m : ℝ) * Real.pi * r)) =
      ∑ n ∈ S, ∑ m ∈ S, (c₁ n * c₂ m * ((k m : ℝ) * Real.pi)) *
        (T₁ ((k n : ℝ) * Real.pi * r) * T₂ ((k m : ℝ) * Real.pi * r)) from fun r ↦ by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring]
  rw [intervalIntegral.integral_finsetSum hint_outer]
  calc ∑ n ∈ S, ∫ r in a..b, ∑ m ∈ S, (c₁ n * c₂ m * ((k m : ℝ) * Real.pi)) *
          (T₁ ((k n : ℝ) * Real.pi * r) * T₂ ((k m : ℝ) * Real.pi * r))
      = ∑ n ∈ S, ∑ m ∈ S, (c₁ n * c₂ m * ((k m : ℝ) * Real.pi)) *
          (if n = m then (b - a) / 2 else 0) := Finset.sum_congr rfl fun n _ ↦ by
          rw [intervalIntegral.integral_finsetSum fun m _ ↦ hint_t n m]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [intervalIntegral.integral_const_mul, horth n m]
    _ = ∑ n ∈ S, (c₁ n * c₂ n * ((k n : ℝ) * Real.pi)) * ((b - a) / 2) :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [Finset.sum_eq_single n (fun m _ hne ↦ by simp [Ne.symm hne]) (fun hm ↦ absurd hn hm)]
          simp
    _ = ((b - a) / 2) * Real.pi * ∑ n ∈ S, c₁ n * c₂ n * (k n : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma deriv_sum_cos_or_sin_freq (isCos : Bool) (c : ℕ → ℝ) (k : ℕ → ℕ)
    (S : Finset ℕ) (r : ℝ) :
    deriv (fun u ↦ ∑ m ∈ S, c m * (if isCos then Real.cos ((k m : ℝ) * Real.pi * u)
        else Real.sin ((k m : ℝ) * Real.pi * u))) r =
      ∑ m ∈ S, (if isCos then -c m else c m) * ((k m : ℝ) * Real.pi) *
        (if isCos then Real.sin ((k m : ℝ) * Real.pi * r)
          else Real.cos ((k m : ℝ) * Real.pi * r)) := by
  cases isCos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hd : HasDerivAt (fun u ↦ ∑ m ∈ S, c m * Real.sin ((k m : ℝ) * Real.pi * u))
        (∑ m ∈ S, c m * (Real.cos ((k m : ℝ) * Real.pi * r) * ((k m : ℝ) * Real.pi))) r :=
      HasDerivAt.fun_sum fun m _ ↦ (HasDerivAt.comp r
        (Real.hasDerivAt_sin ((k m : ℝ) * Real.pi * r))
        (hasDerivAt_mul_const_real ((k m : ℝ) * Real.pi) r)).const_mul (c m)
    rw [hd.deriv]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  · simp only [↓reduceIte]
    have hd : HasDerivAt (fun u ↦ ∑ m ∈ S, c m * Real.cos ((k m : ℝ) * Real.pi * u))
        (∑ m ∈ S, c m * (-Real.sin ((k m : ℝ) * Real.pi * r) * ((k m : ℝ) * Real.pi))) r :=
      HasDerivAt.fun_sum fun m _ ↦ (HasDerivAt.comp r
        (Real.hasDerivAt_cos ((k m : ℝ) * Real.pi * r))
        (hasDerivAt_mul_const_real ((k m : ℝ) * Real.pi) r)).const_mul (c m)
    rw [hd.deriv]; exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma integral_weierstrassCosSinPosTrunc_sub_of_orthog {b : ℕ} (_hb : 2 ≤ b)
    (α₁ α₂ : ℝ) (N : ℕ) (s t : ℝ)
    (hcos : ∀ n m : ℕ, ∫ r in s..t, Real.cos (((b ^ n : ℕ) : ℝ) * Real.pi * r) *
        Real.cos (((b ^ m : ℕ) : ℝ) * Real.pi * r) = if n = m then (t - s) / 2 else 0)
    (hsin : ∀ n m : ℕ, ∫ r in s..t, Real.sin (((b ^ n : ℕ) : ℝ) * Real.pi * r) *
        Real.sin (((b ^ m : ℕ) : ℝ) * Real.pi * r) = if n = m then (t - s) / 2 else 0) :
    (∫ r in s..t, weierstrassCosPosTrunc b α₁ N r * deriv (weierstrassSinPosTrunc b α₂ N) r) -
      (∫ r in s..t, weierstrassSinPosTrunc b α₁ N r * deriv (weierstrassCosPosTrunc b α₂ N) r) =
      (t - s) * Real.pi * ∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ ((1 - α₁ - α₂) * (n : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  let c₁ : ℕ → ℝ := fun n ↦ (b : ℝ) ^ (-α₁ * (n : ℝ))
  let c₂ : ℕ → ℝ := fun n ↦ (b : ℝ) ^ (-α₂ * (n : ℝ))
  let k : ℕ → ℕ := fun n ↦ b ^ n
  rw [show weierstrassCosPosTrunc b α₁ N = fun r ↦ ∑ n ∈ Finset.Icc 1 N,
        c₁ n * Real.cos ((k n : ℝ) * Real.pi * r) from by
      ext r; simp only [c₁, k, weierstrassCosPosTrunc_def, Nat.cast_pow],
    show weierstrassSinPosTrunc b α₁ N = fun r ↦ ∑ n ∈ Finset.Icc 1 N,
        c₁ n * Real.sin ((k n : ℝ) * Real.pi * r) from by
      ext r; simp only [c₁, k, weierstrassSinPosTrunc_def, Nat.cast_pow],
    show weierstrassCosPosTrunc b α₂ N = fun u ↦ ∑ m ∈ Finset.Icc 1 N,
        c₂ m * Real.cos ((k m : ℝ) * Real.pi * u) from by
      ext u; simp only [c₂, k, weierstrassCosPosTrunc_def, Nat.cast_pow],
    show weierstrassSinPosTrunc b α₂ N = fun u ↦ ∑ m ∈ Finset.Icc 1 N,
        c₂ m * Real.sin ((k m : ℝ) * Real.pi * u) from by
      ext u; simp only [c₂, k, weierstrassSinPosTrunc_def, Nat.cast_pow]]
  simp_rw [show ∀ r, deriv (fun u ↦ ∑ m ∈ Finset.Icc 1 N, c₂ m *
        Real.sin ((k m : ℝ) * Real.pi * u)) r = ∑ m ∈ Finset.Icc 1 N,
        c₂ m * ((k m : ℝ) * Real.pi) * Real.cos ((k m : ℝ) * Real.pi * r) from
      fun r ↦ by simpa using deriv_sum_cos_or_sin_freq false c₂ k (Finset.Icc 1 N) r,
    show ∀ r, deriv (fun u ↦ ∑ m ∈ Finset.Icc 1 N, c₂ m *
        Real.cos ((k m : ℝ) * Real.pi * u)) r = ∑ m ∈ Finset.Icc 1 N,
        (-c₂ m) * ((k m : ℝ) * Real.pi) * Real.sin ((k m : ℝ) * Real.pi * r) from
      fun r ↦ by simpa using deriv_sum_cos_or_sin_freq true c₂ k (Finset.Icc 1 N) r]
  rw [integral_trig_sum_bilinear c₁ c₂ k (Finset.Icc 1 N) s t Real.cos Real.cos
      Real.continuous_cos Real.continuous_cos hcos,
    integral_trig_sum_bilinear c₁ (fun m ↦ -c₂ m) k (Finset.Icc 1 N) s t Real.sin Real.sin
      Real.continuous_sin Real.continuous_sin hsin]
  have hneg : ∑ n ∈ Finset.Icc 1 N, c₁ n * (-c₂ n) * (k n : ℝ) =
      -∑ n ∈ Finset.Icc 1 N, c₁ n * c₂ n * (k n : ℝ) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hneg, show ((t - s) / 2 * Real.pi * ∑ n ∈ Finset.Icc 1 N, c₁ n * c₂ n * (k n : ℝ)) -
      ((t - s) / 2 * Real.pi * -∑ n ∈ Finset.Icc 1 N, c₁ n * c₂ n * (k n : ℝ)) =
      (t - s) * Real.pi * ∑ n ∈ Finset.Icc 1 N, c₁ n * c₂ n * (k n : ℝ) by ring]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp [c₁, c₂, k]
  rw [Nat.cast_pow, ← Real.rpow_natCast (b : ℝ) n, ← Real.rpow_add hb_pos, ← Real.rpow_add hb_pos]
  congr 1; ring

private lemma integral_weierstrassCosSinPosTrunc_sub_interval {b : ℕ} (hb : 2 ≤ b)
    (α₁ α₂ : ℝ) (N : ℕ) (isZeroOne : Bool) :
    (∫ r in (if isZeroOne then (0 : ℝ) else -1)..1,
        weierstrassCosPosTrunc b α₁ N r * deriv (weierstrassSinPosTrunc b α₂ N) r) -
      (∫ r in (if isZeroOne then (0 : ℝ) else -1)..1,
        weierstrassSinPosTrunc b α₁ N r * deriv (weierstrassCosPosTrunc b α₂ N) r) =
      (if isZeroOne then 1 else 2) * Real.pi *
        ∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ ((1 - α₁ - α₂) * (n : ℝ)) := by
  have hk_inj : Function.Injective (fun n : ℕ ↦ b ^ n) :=
    fun n m hnm ↦ Nat.pow_right_injective hb hnm
  cases isZeroOne
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simpa only [show ((1 : ℝ) - (-1 : ℝ)) * Real.pi = 2 * Real.pi by ring] using
      integral_weierstrassCosSinPosTrunc_sub_of_orthog hb α₁ α₂ N (-1) 1
        (fun n m ↦ by
          have h := integral_cos_or_sin_mul_orthog false (b ^ n) (b ^ m)
            (Nat.one_le_pow n b (by omega)) (Nat.one_le_pow m b (by omega))
          simp only [Bool.false_eq_true, ↓reduceIte, hk_inj.eq_iff] at h
          simpa only [show ((1 : ℝ) - (-1 : ℝ)) / 2 = 1 by norm_num] using h)
        (fun n m ↦ by
          have h := integral_cos_or_sin_mul_orthog true (b ^ n) (b ^ m)
            (Nat.one_le_pow n b (by omega)) (Nat.one_le_pow m b (by omega))
          simp only [↓reduceIte, hk_inj.eq_iff] at h
          simpa only [show ((1 : ℝ) - (-1 : ℝ)) / 2 = 1 by norm_num] using h)
  · simp only [↓reduceIte, one_mul]
    simpa only [show ((1 : ℝ) - (0 : ℝ)) * Real.pi = Real.pi by ring] using
      integral_weierstrassCosSinPosTrunc_sub_of_orthog hb α₁ α₂ N 0 1
        (fun n m ↦ by
          have h := integral_cos_or_sin_mul_zero_one false (b ^ n) (b ^ m)
            (Nat.one_le_pow n b (by omega)) (Nat.one_le_pow m b (by omega))
          simp only [Bool.false_eq_true, ↓reduceIte, hk_inj.eq_iff] at h
          simpa only [show ((1 : ℝ) - (0 : ℝ)) / 2 = 1 / 2 by norm_num] using h)
        (fun n m ↦ by
          have h := integral_cos_or_sin_mul_zero_one true (b ^ n) (b ^ m)
            (Nat.one_le_pow n b (by omega)) (Nat.one_le_pow m b (by omega))
          simp only [↓reduceIte, hk_inj.eq_iff] at h
          simpa only [show ((1 : ℝ) - (0 : ℝ)) / 2 = 1 / 2 by norm_num] using h)

/-! ### 2. Mixed cosine-sine divergence theorems and intended-domain witnesses -/

/-- Exact evaluation on $[-1, 1]$ of the mixed cosine-sine difference: for $b \ge 2$ and
$\alpha_1, \alpha_2 \in \mathbb{R}$,
$\int_{-1}^1 F_{1,N} G_{2,N}' - \int_{-1}^1 F_{2,N} G_{1,N}' =
2 \pi \sum_{n=1}^N b^{(1 - \alpha_1 - \alpha_2) n}$. -/
theorem integral_weierstrassCosSinPosTrunc_sub_neg_one_one {b : ℕ} (hb : 2 ≤ b)
    (α₁ α₂ : ℝ) (N : ℕ) :
    (∫ r in (-1 : ℝ)..1,
        weierstrassCosPosTrunc b α₁ N r * deriv (weierstrassSinPosTrunc b α₂ N) r) -
      (∫ r in (-1 : ℝ)..1,
        weierstrassSinPosTrunc b α₁ N r * deriv (weierstrassCosPosTrunc b α₂ N) r) =
      2 * Real.pi * ∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ ((1 - α₁ - α₂) * (n : ℝ)) := by
  simpa using integral_weierstrassCosSinPosTrunc_sub_interval hb α₁ α₂ N false

/-- Exact evaluation on $[0, 1]$ of the mixed cosine-sine difference: for $b \ge 2$ and
$\alpha_1, \alpha_2 \in \mathbb{R}$,
$\int_0^1 F_{1,N} G_{2,N}' - \int_0^1 F_{2,N} G_{1,N}' =
\pi \sum_{n=1}^N b^{(1 - \alpha_1 - \alpha_2) n}$. -/
theorem integral_weierstrassCosSinPosTrunc_sub_zero_one {b : ℕ} (hb : 2 ≤ b)
    (α₁ α₂ : ℝ) (N : ℕ) :
    (∫ r in (0 : ℝ)..1,
        weierstrassCosPosTrunc b α₁ N r * deriv (weierstrassSinPosTrunc b α₂ N) r) -
      (∫ r in (0 : ℝ)..1,
        weierstrassSinPosTrunc b α₁ N r * deriv (weierstrassCosPosTrunc b α₂ N) r) =
      Real.pi * ∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ ((1 - α₁ - α₂) * (n : ℝ)) := by
  simpa using integral_weierstrassCosSinPosTrunc_sub_interval hb α₁ α₂ N true

private lemma tendsto_sum_Icc_rpow_atTop {b : ℕ} (hb : 2 ≤ b) {s : ℝ} (hs : 0 ≤ s) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ (s * (n : ℝ)))
      Filter.atTop Filter.atTop := by
  have hb_gt : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  refine Filter.tendsto_atTop_mono (fun N : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
  calc (N : ℝ) = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (b : ℝ) ^ (s * (n : ℝ)) :=
        Finset.sum_le_sum fun n _ ↦ Real.one_le_rpow hb_gt (mul_nonneg hs (Nat.cast_nonneg n))

/-- Mixed cosine-sine Weierstrass divergence on $[-1, 1]$: for every integer $b \ge 2$ and exponents
$\alpha_1, \alpha_2 \in \mathbb{R}$ with $\alpha_1 + \alpha_2 \le 1$ (covering the entire
rough-path regime $\alpha_1, \alpha_2 \in (1/3, 1/2]$), the mixed cosine-sine integral
difference $\int_{-1}^1 F_{1,N} G_{2,N}' - \int_{-1}^1 F_{2,N} G_{1,N}'$ diverges to
$+\infty$. -/
theorem tendsto_integral_weierstrassCosSinPosTrunc_sub_neg_one_one_atTop {b : ℕ} (hb : 2 ≤ b)
    {α₁ α₂ : ℝ} (hα : α₁ + α₂ ≤ 1) :
    Filter.Tendsto (fun N : ℕ ↦
      (∫ r in (-1 : ℝ)..1,
        weierstrassCosPosTrunc b α₁ N r * deriv (weierstrassSinPosTrunc b α₂ N) r) -
      (∫ r in (-1 : ℝ)..1,
        weierstrassSinPosTrunc b α₁ N r * deriv (weierstrassCosPosTrunc b α₂ N) r))
      Filter.atTop Filter.atTop := by
  simp_rw [integral_weierstrassCosSinPosTrunc_sub_neg_one_one hb α₁ α₂]
  exact (tendsto_sum_Icc_rpow_atTop hb (by linarith : 0 ≤ 1 - α₁ - α₂)).const_mul_atTop
    (by positivity)

/-- Non-convergence of the mixed cosine-sine integral difference on $[-1, 1]$ for $b \ge 2$ and
$\alpha_1 + \alpha_2 \le 1$. -/
theorem not_exists_tendsto_integral_weierstrassCosSinPosTrunc_sub_neg_one_one {b : ℕ} (hb : 2 ≤ b)
    {α₁ α₂ : ℝ} (hα : α₁ + α₂ ≤ 1) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun N : ℕ ↦
      (∫ r in (-1 : ℝ)..1,
        weierstrassCosPosTrunc b α₁ N r * deriv (weierstrassSinPosTrunc b α₂ N) r) -
      (∫ r in (-1 : ℝ)..1,
        weierstrassSinPosTrunc b α₁ N r * deriv (weierstrassCosPosTrunc b α₂ N) r))
      Filter.atTop (𝓝 L) := fun ⟨_, hL⟩ ↦
  not_tendsto_atTop_of_tendsto_nhds hL
    (tendsto_integral_weierstrassCosSinPosTrunc_sub_neg_one_one_atTop hb hα)

/-- Mixed cosine-sine Weierstrass divergence on $[0, 1]$: for every integer $b \ge 2$ and exponents
$\alpha_1, \alpha_2 \in \mathbb{R}$ with $\alpha_1 + \alpha_2 \le 1$, the mixed cosine-sine
integral difference $\int_0^1 F_{1,N} G_{2,N}' - \int_0^1 F_{2,N} G_{1,N}'$ diverges to
$+\infty$. -/
theorem tendsto_integral_weierstrassCosSinPosTrunc_sub_zero_one_atTop {b : ℕ} (hb : 2 ≤ b)
    {α₁ α₂ : ℝ} (hα : α₁ + α₂ ≤ 1) :
    Filter.Tendsto (fun N : ℕ ↦
      (∫ r in (0 : ℝ)..1,
        weierstrassCosPosTrunc b α₁ N r * deriv (weierstrassSinPosTrunc b α₂ N) r) -
      (∫ r in (0 : ℝ)..1,
        weierstrassSinPosTrunc b α₁ N r * deriv (weierstrassCosPosTrunc b α₂ N) r))
      Filter.atTop Filter.atTop := by
  simp_rw [integral_weierstrassCosSinPosTrunc_sub_zero_one hb α₁ α₂]
  exact (tendsto_sum_Icc_rpow_atTop hb (by linarith : 0 ≤ 1 - α₁ - α₂)).const_mul_atTop
    Real.pi_pos

/-- Non-convergence of the mixed cosine-sine integral difference on $[0, 1]$ for $b \ge 2$ and
$\alpha_1 + \alpha_2 \le 1$. -/
theorem not_exists_tendsto_integral_weierstrassCosSinPosTrunc_sub_zero_one {b : ℕ} (hb : 2 ≤ b)
    {α₁ α₂ : ℝ} (hα : α₁ + α₂ ≤ 1) :
    ¬ ∃ L : ℝ, Filter.Tendsto (fun N : ℕ ↦
      (∫ r in (0 : ℝ)..1,
        weierstrassCosPosTrunc b α₁ N r * deriv (weierstrassSinPosTrunc b α₂ N) r) -
      (∫ r in (0 : ℝ)..1,
        weierstrassSinPosTrunc b α₁ N r * deriv (weierstrassCosPosTrunc b α₂ N) r))
      Filter.atTop (𝓝 L) := fun ⟨_, hL⟩ ↦
  not_tendsto_atTop_of_tendsto_nhds hL
    (tendsto_integral_weierstrassCosSinPosTrunc_sub_zero_one_atTop hb hα)

private lemma tendsto_half_sum_atTop {f g : ℕ → ℝ} {L : ℝ}
    (hf : Filter.Tendsto (fun N ↦ f N + g N) Filter.atTop (𝓝 L))
    (hg : Filter.Tendsto (fun N ↦ f N - g N) Filter.atTop Filter.atTop) :
    Filter.Tendsto f Filter.atTop Filter.atTop := by
  have hsum := hg.atTop_add hf
  rw [show f = fun N ↦ ((f N - g N) + (f N + g N)) * (1 / 2) from funext fun N ↦ by ring]
  exact hsum.atTop_mul_const (by norm_num)

/-- Divergence of the individual mixed cosine-sine integral $\int_{-1}^1 F_{1,N} G_{2,N}'$
to $+\infty$ when $b \ge 2$, $0 < \alpha_1$, $0 < \alpha_2$, and $\alpha_1 + \alpha_2 \le 1$
(combining convergence of the sum with divergence of the difference). -/
theorem tendsto_integral_weierstrassCosPosTrunc_mul_deriv_sin_neg_one_one_atTop {b : ℕ}
    (hb : 2 ≤ b) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα : α₁ + α₂ ≤ 1) :
    Filter.Tendsto (fun N : ℕ ↦ ∫ r in (-1 : ℝ)..1,
      weierstrassCosPosTrunc b α₁ N r * deriv (weierstrassSinPosTrunc b α₂ N) r)
      Filter.atTop Filter.atTop :=
  tendsto_half_sum_atTop
    (exists_tendsto_integral_weierstrassCosSinPosTrunc_add hb hb hα₁ hα₂ (-1) 1).choose_spec
    (tendsto_integral_weierstrassCosSinPosTrunc_sub_neg_one_one_atTop hb hα)

/-- Divergence of the individual mixed cosine-sine integral $\int_0^1 F_{1,N} G_{2,N}'$
to $+\infty$ when $b \ge 2$, $0 < \alpha_1$, $0 < \alpha_2$, and $\alpha_1 + \alpha_2 \le 1$. -/
theorem tendsto_integral_weierstrassCosPosTrunc_mul_deriv_sin_zero_one_atTop {b : ℕ}
    (hb : 2 ≤ b) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα : α₁ + α₂ ≤ 1) :
    Filter.Tendsto (fun N : ℕ ↦ ∫ r in (0 : ℝ)..1,
      weierstrassCosPosTrunc b α₁ N r * deriv (weierstrassSinPosTrunc b α₂ N) r)
      Filter.atTop Filter.atTop :=
  tendsto_half_sum_atTop
    (exists_tendsto_integral_weierstrassCosSinPosTrunc_add hb hb hα₁ hα₂ 0 1).choose_spec
    (tendsto_integral_weierstrassCosSinPosTrunc_sub_zero_one_atTop hb hα)

/-- Exact evaluation on $[-1, 1]$ of the centered iterated integral for the two-dimensional
mixed Weierstrass path
$W_N(t) = \bigl(\sum_{k=0}^N a^k \cos(2^k \pi t), \sum_{k=0}^N a^k \sin(2^k \pi t)\bigr)$:
because $\cos(2^k \pi r)$ is orthogonal to $\cos(2^m \pi r)$ for $k \ne m$ and
$\sin(2^k \pi \cdot (-1)) = \sin(2^k \pi \cdot 1) = 0$ for all $k \ge 0$, the centered integral
equals $\pi \sum_{k=0}^N (2 a^2)^k$. -/
theorem integral_centeredMixedWeierstrass_neg_one_one (a : ℝ) (N : ℕ) :
    (∫ r in (-1 : ℝ)..1,
      ((∑ k ∈ Finset.range (N + 1), a ^ k * Real.cos ((2 : ℝ) ^ k * Real.pi * r)) -
        (∑ k ∈ Finset.range (N + 1), a ^ k * Real.cos ((2 : ℝ) ^ k * Real.pi * (-1)))) *
      deriv (fun u ↦ ∑ k ∈ Finset.range (N + 1), a ^ k * Real.sin ((2 : ℝ) ^ k * Real.pi * u))
        r) =
      Real.pi * ∑ k ∈ Finset.range (N + 1), (2 * a ^ 2) ^ k := by
  let f : ℝ → ℝ := fun r ↦ ∑ k ∈ Finset.range (N + 1), a ^ k * Real.cos ((2 : ℝ) ^ k * Real.pi * r)
  let g : ℝ → ℝ := fun u ↦ ∑ k ∈ Finset.range (N + 1), a ^ k * Real.sin ((2 : ℝ) ^ k * Real.pi * u)
  have hg_hasDeriv : ∀ r : ℝ, HasDerivAt g (∑ k ∈ Finset.range (N + 1),
      a ^ k * (Real.cos ((2 : ℝ) ^ k * Real.pi * r) * ((2 : ℝ) ^ k * Real.pi))) r := fun r ↦
    HasDerivAt.fun_sum fun k _ ↦ (HasDerivAt.comp r
      (Real.hasDerivAt_sin ((2 : ℝ) ^ k * Real.pi * r))
      (hasDerivAt_mul_const_real ((2 : ℝ) ^ k * Real.pi) r)).const_mul (a ^ k)
  have hg_deriv : ∀ r : ℝ, deriv g r = ∑ k ∈ Finset.range (N + 1),
      a ^ k * ((2 : ℝ) ^ k * Real.pi) * Real.cos ((2 : ℝ) ^ k * Real.pi * r) := fun r ↦ by
    rw [(hg_hasDeriv r).deriv]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hg_cont : Continuous (deriv g) := by
    rw [show deriv g = fun r ↦ ∑ k ∈ Finset.range (N + 1),
        a ^ k * ((2 : ℝ) ^ k * Real.pi) * Real.cos ((2 : ℝ) ^ k * Real.pi * r) from
      funext hg_deriv]
    exact continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hf_cont : Continuous f := continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsplit : (∫ r in (-1 : ℝ)..1, (f r - f (-1)) * deriv g r) =
      (∫ r in (-1 : ℝ)..1, f r * deriv g r) - f (-1) * (g 1 - g (-1)) := by
    have hsub : (fun r ↦ (f r - f (-1)) * deriv g r) =
        fun r ↦ f r * deriv g r - f (-1) * deriv g r := by ext r; ring
    have hderiv_g : ∀ r ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt g (deriv g r) r := fun r _ ↦
      (hg_hasDeriv r).deriv ▸ hg_hasDeriv r
    have hint_fg' : IntervalIntegrable (fun r ↦ f r * deriv g r) MeasureTheory.volume (-1) 1 :=
      (hf_cont.mul hg_cont).intervalIntegrable (-1) 1
    have hint_cg' : IntervalIntegrable (fun r ↦ f (-1) * deriv g r) MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul hg_cont).intervalIntegrable (-1) 1
    rw [hsub, intervalIntegral.integral_sub hint_fg' hint_cg', intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_g (hg_cont.intervalIntegrable (-1) 1)]
  have hg_ends : g 1 - g (-1) = 0 := by
    have hsin0 : ∀ k : ℕ, Real.sin ((2 : ℝ) ^ k * Real.pi * 1) = 0 ∧
        Real.sin ((2 : ℝ) ^ k * Real.pi * (-1)) = 0 := fun k ↦ by
      have hpos : Real.sin ((2 : ℝ) ^ k * Real.pi * 1) = 0 := by
        rw [show (2 : ℝ) ^ k * Real.pi * 1 = ((2 ^ k : ℤ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_int_mul_pi]
      exact ⟨hpos, by
        rw [mul_neg, mul_one, Real.sin_neg, ← mul_one ((2 : ℝ) ^ k * Real.pi), hpos, neg_zero]⟩
    dsimp [g]
    rw [Finset.sum_eq_zero (fun k _ ↦ by rw [(hsin0 k).1, mul_zero]),
      Finset.sum_eq_zero (fun k _ ↦ by rw [(hsin0 k).2, mul_zero]), sub_self]
  have hk_inj : Function.Injective (fun k : ℕ ↦ (2 : ℕ) ^ k) :=
    fun k m hkm ↦ Nat.pow_right_injective (by norm_num) hkm
  have hmain : ∫ r in (-1 : ℝ)..1, f r * deriv g r =
      Real.pi * ∑ k ∈ Finset.range (N + 1), (2 * a ^ 2) ^ k := by
    rw [show f = fun r ↦ ∑ k ∈ Finset.range (N + 1),
          (a ^ k) * Real.cos (((2 ^ k : ℕ) : ℝ) * Real.pi * r) from by
        ext r; dsimp [f]; simp only [Nat.cast_pow, Nat.cast_ofNat],
      show deriv g = fun r ↦ ∑ m ∈ Finset.range (N + 1),
          (a ^ m) * (((2 ^ m : ℕ) : ℝ) * Real.pi) * Real.cos (((2 ^ m : ℕ) : ℝ) * Real.pi * r)
        from by ext r; rw [hg_deriv]; simp only [Nat.cast_pow, Nat.cast_ofNat],
      integral_trig_sum_bilinear (fun k ↦ a ^ k) (fun m ↦ a ^ m) (fun k ↦ 2 ^ k)
        (Finset.range (N + 1)) (-1) 1 Real.cos Real.cos Real.continuous_cos Real.continuous_cos
        fun k m ↦ by
          have h := integral_cos_or_sin_mul_orthog false (2 ^ k) (2 ^ m)
            (Nat.one_le_pow k 2 (by norm_num)) (Nat.one_le_pow m 2 (by norm_num))
          simp only [Bool.false_eq_true, ↓reduceIte, hk_inj.eq_iff] at h
          simpa only [show ((1 : ℝ) - (-1 : ℝ)) / 2 = 1 by norm_num] using h]
    rw [show ((1 : ℝ) - (-1 : ℝ)) / 2 * Real.pi = Real.pi by ring, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Nat.cast_pow, mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]; ring
  change (∫ r in (-1 : ℝ)..1, (f r - f (-1)) * deriv g r) = _
  rw [hsplit, hg_ends, mul_zero, sub_zero, hmain]

/-- Mixed cosine-sine Weierstrass divergence to $+\infty$ on $[-1, 1]$: for $0 < a < 1$ with
$1 \le 2 a^2$ (i.e. $\alpha = -\log_2 a \in (0, 1/2]$), the centered iterated integral over
$(-1, 1)$ of the 2D mixed Weierstrass approximation diverges to $+\infty$ as $N \to \infty$. -/
theorem tendsto_integral_centeredMixedWeierstrass_atTop {a : ℝ} (ha : 1 ≤ 2 * a ^ 2) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∫ r in (-1 : ℝ)..1,
        ((∑ k ∈ Finset.range (N + 1), a ^ k * Real.cos ((2 : ℝ) ^ k * Real.pi * r)) -
          (∑ k ∈ Finset.range (N + 1), a ^ k * Real.cos ((2 : ℝ) ^ k * Real.pi * (-1)))) *
        deriv (fun u ↦ ∑ k ∈ Finset.range (N + 1), a ^ k * Real.sin ((2 : ℝ) ^ k * Real.pi * u))
          r)
      Filter.atTop Filter.atTop := by
  simp_rw [integral_centeredMixedWeierstrass_neg_one_one]
  refine (Filter.tendsto_atTop_mono (fun N : ℕ ↦ ?_) tendsto_natCast_atTop_atTop).const_mul_atTop
    Real.pi_pos
  calc (N : ℝ) ≤ (N + 1 : ℝ) := by linarith
    _ = ∑ _k ∈ Finset.range (N + 1), (1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ k ∈ Finset.range (N + 1), (2 * a ^ 2) ^ k :=
        Finset.sum_le_sum fun k _ ↦ one_le_pow₀ ha

/-- Nonexistence of any finite limit for the centered mixed Weierstrass iterated integral over
$(-1, 1)$ when $1 \le 2 a^2$. -/
theorem not_exists_tendsto_integral_centeredMixedWeierstrass {a : ℝ} (ha : 1 ≤ 2 * a ^ 2) :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∫ r in (-1 : ℝ)..1,
        ((∑ k ∈ Finset.range (N + 1), a ^ k * Real.cos ((2 : ℝ) ^ k * Real.pi * r)) -
          (∑ k ∈ Finset.range (N + 1), a ^ k * Real.cos ((2 : ℝ) ^ k * Real.pi * (-1)))) *
        deriv (fun u ↦ ∑ k ∈ Finset.range (N + 1), a ^ k * Real.sin ((2 : ℝ) ^ k * Real.pi * u))
          r)
      Filter.atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_atTop_of_tendsto_nhds hL (tendsto_integral_centeredMixedWeierstrass_atTop ha)

/-- Concrete mixed cosine-sine Weierstrass divergence witness at $a = 1 / \sqrt{2}$
(Brownian scaling $\alpha = 1/2$, $2 a^2 = 1$). -/
theorem imkeller_weierstrass_example_divergence :
    let a : ℝ := 1 / Real.sqrt 2
    0 < a ∧ a < 1 ∧ 1 ≤ 2 * a ^ 2 ∧
      ¬ ∃ L : ℝ, Filter.Tendsto (fun N : ℕ ↦ ∫ r in (-1 : ℝ)..1,
        ((∑ k ∈ Finset.range (N + 1), a ^ k * Real.cos ((2 : ℝ) ^ k * Real.pi * r)) -
          (∑ k ∈ Finset.range (N + 1), a ^ k * Real.cos ((2 : ℝ) ^ k * Real.pi * (-1)))) *
        deriv (fun u ↦ ∑ k ∈ Finset.range (N + 1), a ^ k * Real.sin ((2 : ℝ) ^ k * Real.pi * u))
          r) Filter.atTop (𝓝 L) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2a2 : 1 ≤ 2 * (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨div_pos one_pos hs2_pos,
    (div_lt_one hs2_pos).mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num)),
    h2a2, not_exists_tendsto_integral_centeredMixedWeierstrass h2a2⟩

/-- Concrete mixed cosine-sine Weierstrass divergence witness at $a_1 = 18/25$, $b_1 = 2$
($2 a_1^2 = 648/625 > 1$). -/
theorem imkeller_weierstrass_fig1_witness :
    let a₁ : ℝ := 18 / 25
    0 < a₁ ∧ a₁ < 1 ∧ 1 < 2 * a₁ ^ 2 ∧
      ¬ ∃ L : ℝ, Filter.Tendsto (fun N : ℕ ↦ ∫ r in (-1 : ℝ)..1,
        ((∑ k ∈ Finset.range (N + 1), a₁ ^ k * Real.cos ((2 : ℝ) ^ k * Real.pi * r)) -
          (∑ k ∈ Finset.range (N + 1), a₁ ^ k * Real.cos ((2 : ℝ) ^ k * Real.pi * (-1)))) *
        deriv (fun u ↦ ∑ k ∈ Finset.range (N + 1), a₁ ^ k * Real.sin ((2 : ℝ) ^ k * Real.pi * u))
          r) Filter.atTop (𝓝 L) :=
  ⟨by norm_num, by norm_num, by norm_num,
    not_exists_tendsto_integral_centeredMixedWeierstrass (by norm_num)⟩

/-- Intended-domain witness in the rough-path regime ($b = 3$, $\alpha_1 = \alpha_2 = 2/5$). -/
theorem weierstrassCosSinPosTrunc_two_three_roughPath_witness :
    (∃ L : ℝ, Filter.Tendsto (fun N ↦
      (∫ r in (0 : ℝ)..1,
        weierstrassCosPosTrunc 3 (2 / 5) N r * deriv (weierstrassSinPosTrunc 3 (2 / 5) N) r) +
      (∫ r in (0 : ℝ)..1,
        weierstrassSinPosTrunc 3 (2 / 5) N r * deriv (weierstrassCosPosTrunc 3 (2 / 5) N) r))
      Filter.atTop (𝓝 L)) ∧
    Filter.Tendsto (fun N ↦
      (∫ r in (0 : ℝ)..1,
        weierstrassCosPosTrunc 3 (2 / 5) N r * deriv (weierstrassSinPosTrunc 3 (2 / 5) N) r) -
      (∫ r in (0 : ℝ)..1,
        weierstrassSinPosTrunc 3 (2 / 5) N r * deriv (weierstrassCosPosTrunc 3 (2 / 5) N) r))
      Filter.atTop Filter.atTop :=
  ⟨exists_tendsto_integral_weierstrassCosSinPosTrunc_add (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 0 1,
    tendsto_integral_weierstrassCosSinPosTrunc_sub_zero_one_atTop (by norm_num) (by norm_num)⟩

end Papers.arxiv_2304_11646
