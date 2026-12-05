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

public import Papers.arxiv_2304_11646.DoubleSumEstimates
public import Papers.arxiv_2304_11646.WeierstrassDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Truncated and Limiting Weierstrass Iterated Integrals

Formalization of scalar truncated and limiting cosine and sine Weierstrass iterated integrals
$I^N_{(b_1, \alpha_1), (b_2, \alpha_2)}(s, t)$ and $I_{(b_1, \alpha_1), (b_2, \alpha_2)}(s, t)$
(and their $(a, b)$-parameterized counterparts), exact double-sum mode expansions, uniform
$(\alpha_1 + \alpha_2 - 2\varepsilon)$-Hölder estimates, pointwise convergence, uncentered
cosine-cosine and sine-sine integral limits, uniform double-series tail supremum bounds, and a
formal counterexample to the literal product tail bound `\label{eq:sup-second}` from Section 3
(lines 222–384, 415–427, and 549–556) of `arXiv:2304.11646`
(`main.tex`).

## Main declarations

- **Scalar iterated integrals and double-sum expansions**:
  `weierstrassIteratedIntegralTrunc`, `weierstrassIteratedIntegralABTrunc`,
  `weierstrassSinIteratedIntegralTrunc`, `weierstrassIteratedIntegral`,
  `weierstrassIteratedIntegralAB`, `weierstrassSinIteratedIntegral`,
  `weierstrassIteratedIntegralABTrunc_eq_double_sum`,
  `weierstrassIteratedIntegralTrunc_eq_double_sum`,
  `weierstrassSinIteratedIntegralTrunc_eq_double_sum`,
  `weierstrassIteratedIntegralABTrunc_neg_log_div_log`,
  `weierstrassIteratedIntegralAB_neg_log_div_log`,
  `weierstrassIteratedIntegralTrunc_diag`, `weierstrassIteratedIntegral_diag`.
- **Uniform two-parameter Hölder bounds**:
  `exists_abs_weierstrassIteratedIntegralTrunc_le`,
  `exists_abs_weierstrassIteratedIntegralTrunc_le_ordered`,
  `exists_abs_weierstrassSinIteratedIntegralTrunc_le`,
  `exists_abs_weierstrassSinIteratedIntegralTrunc_le_ordered`.
- **Pointwise convergence and uncentered integral limits**:
  `tendsto_weierstrassIteratedIntegralTrunc`,
  `tendsto_weierstrassIteratedIntegralABTrunc`,
  `tendsto_weierstrassSinIteratedIntegralTrunc`,
  `tendsto_uncentered_weierstrassCosTrunc_integral`,
  `tendsto_uncentered_weierstrassSinTrunc_integral`.
- **Double-series supremum tail estimates and `\label{eq:sup-second}` counterexample**:
  `exists_abs_weierstrassIteratedIntegral_sub_trunc_le`,
  `exists_abs_weierstrassSinIteratedIntegral_sub_trunc_le`,
  `not_eq_sup_second_product_bound`.

## Source correspondence

- Thm. 1.1(a) (`\label{theorem:main}`, line 77): `weierstrassIteratedIntegralABTrunc`,
  `weierstrassIteratedIntegralAB`, `tendsto_weierstrassIteratedIntegralABTrunc`.
- Prop. 3.2 (`\label{prop:uniform-bound-Levy-area}`, lines 222–232 & 239–247):
  `weierstrassIteratedIntegralTrunc`, `weierstrassIteratedIntegralTrunc_eq_double_sum`,
  `exists_abs_weierstrassIteratedIntegralTrunc_le_ordered`,
  `exists_abs_weierstrassIteratedIntegralTrunc_le`.
- Cor. 3.4 (`\label{corollary:existence-of-I}`, lines 370–384):
  `weierstrassIteratedIntegral`, `tendsto_weierstrassIteratedIntegralTrunc`.
- Sec. 3 second-level supremum tail bound (`\label{eq:sup-second}`, lines 415–423):
  `exists_abs_weierstrassIteratedIntegral_sub_trunc_le`,
  `weierstrassIteratedIntegralTrunc_diag`, `weierstrassIteratedIntegral_diag`,
  `not_eq_sup_second_product_bound`.
- Rem. 3.6 (`\label{remark:sin-cos}`, lines 425–427) & Sec. 3.1 lines 549–556:
  `weierstrassSinIteratedIntegralTrunc`, `weierstrassSinIteratedIntegral`,
  `exists_abs_weierstrassSinIteratedIntegralTrunc_le`,
  `tendsto_weierstrassSinIteratedIntegralTrunc`,
  `exists_abs_weierstrassSinIteratedIntegral_sub_trunc_le`,
  `tendsto_uncentered_weierstrassCosTrunc_integral`,
  `tendsto_uncentered_weierstrassSinTrunc_integral`.

## Formalization Notes

- **Equation (`\label{eq:sup-second}`, lines 420–423)**: The tail of the square partial sum
  $[0, N]^2 \subset \mathbb{N}^2$ is bounded by the sum
  $b_i^{(-\alpha_i + \varepsilon') N} + b_j^{(-\alpha_j + \varepsilon') N}$ of the two border
  strips (`exists_abs_weierstrassIteratedIntegral_sub_trunc_le`), whereas the literal product bound
  $b_i^{(-\alpha_i + \varepsilon') N} b_j^{(-\alpha_j + \varepsilon') N}$ in `\label{eq:sup-second}`
  is false even on the diagonal $b_1 = b_2 = 3$, $\alpha_1 = \alpha_2 = 1/2$, $\varepsilon' = 1/8$,
  $(s, t) = (0, 1)$ (`not_eq_sup_second_product_bound`).
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2304_11646

/-! ### 1. Scalar truncated and limiting Weierstrass iterated integrals -/

/-- Truncated cosine Weierstrass iterated integral
$I^N_{(b_1, \alpha_1), (b_2, \alpha_2)}(s, t) = \int_s^t (W_{b_1, \alpha_1, N}(r) -
W_{b_1, \alpha_1, N}(s)) W'_{b_2, \alpha_2, N}(r) \, \mathrm{d}r$. -/
noncomputable def weierstrassIteratedIntegralTrunc (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ)
    (N : ℕ) (s t : ℝ) : ℝ :=
  ∫ r in s..t,
    (weierstrassCosTrunc b₁ α₁ N r - weierstrassCosTrunc b₁ α₁ N s) *
      deriv (weierstrassCosTrunc b₂ α₂ N) r

theorem weierstrassIteratedIntegralTrunc_def (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ) (N : ℕ)
    (s t : ℝ) :
    weierstrassIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t =
      ∫ r in s..t,
        (weierstrassCosTrunc b₁ α₁ N r - weierstrassCosTrunc b₁ α₁ N s) *
          deriv (weierstrassCosTrunc b₂ α₂ N) r := rfl

/-- Truncated $(a, b)$-parameterized cosine Weierstrass iterated integral
$\int_s^t (W_{a_1, b_1, N}(r) - W_{a_1, b_1, N}(s)) W'_{a_2, b_2, N}(r) \, \mathrm{d}r$. -/
noncomputable def weierstrassIteratedIntegralABTrunc (a₁ : ℝ) (b₁ : ℕ) (a₂ : ℝ) (b₂ : ℕ)
    (N : ℕ) (s t : ℝ) : ℝ :=
  ∫ r in s..t,
    (weierstrassCosABTrunc a₁ b₁ N r - weierstrassCosABTrunc a₁ b₁ N s) *
      deriv (weierstrassCosABTrunc a₂ b₂ N) r

theorem weierstrassIteratedIntegralABTrunc_def (a₁ : ℝ) (b₁ : ℕ) (a₂ : ℝ) (b₂ : ℕ) (N : ℕ)
    (s t : ℝ) :
    weierstrassIteratedIntegralABTrunc a₁ b₁ a₂ b₂ N s t =
      ∫ r in s..t,
        (weierstrassCosABTrunc a₁ b₁ N r - weierstrassCosABTrunc a₁ b₁ N s) *
          deriv (weierstrassCosABTrunc a₂ b₂ N) r := rfl

/-- Truncated sine Weierstrass iterated integral
$\int_s^t (W^{\sin}_{b_1, \alpha_1, N}(r) - W^{\sin}_{b_1, \alpha_1, N}(s))
(W^{\sin}_{b_2, \alpha_2, N})'(r) \, \mathrm{d}r$. -/
noncomputable def weierstrassSinIteratedIntegralTrunc (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ)
    (N : ℕ) (s t : ℝ) : ℝ :=
  ∫ r in s..t,
    (weierstrassSinTrunc b₁ α₁ N r - weierstrassSinTrunc b₁ α₁ N s) *
      deriv (weierstrassSinTrunc b₂ α₂ N) r

theorem weierstrassSinIteratedIntegralTrunc_def (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ) (N : ℕ)
    (s t : ℝ) :
    weierstrassSinIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t =
      ∫ r in s..t,
        (weierstrassSinTrunc b₁ α₁ N r - weierstrassSinTrunc b₁ α₁ N s) *
          deriv (weierstrassSinTrunc b₂ α₂ N) r := rfl

/-- Limiting cosine Weierstrass iterated integral $I_{(b_1, \alpha_1), (b_2, \alpha_2)}(s, t)$
defined as the weighted double series of single-mode cosine iterated integrals. -/
noncomputable def weierstrassIteratedIntegral (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ)
    (s t : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ,
    (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) *
      weierstrassModeIntegral b₁ b₂ p.1 p.2 s t

theorem weierstrassIteratedIntegral_def (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ) (s t : ℝ) :
    weierstrassIteratedIntegral b₁ α₁ b₂ α₂ s t =
      ∑' p : ℕ × ℕ,
        (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) *
          weierstrassModeIntegral b₁ b₂ p.1 p.2 s t := rfl

/-- Limiting $(a, b)$-parameterized cosine Weierstrass iterated integral defined as the weighted
double series $\sum_{(n, \ell)} a_1^n a_2^\ell J^{n, \ell}(s, t)$. -/
noncomputable def weierstrassIteratedIntegralAB (a₁ : ℝ) (b₁ : ℕ) (a₂ : ℝ) (b₂ : ℕ)
    (s t : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, a₁ ^ p.1 * a₂ ^ p.2 * weierstrassModeIntegral b₁ b₂ p.1 p.2 s t

theorem weierstrassIteratedIntegralAB_def (a₁ : ℝ) (b₁ : ℕ) (a₂ : ℝ) (b₂ : ℕ) (s t : ℝ) :
    weierstrassIteratedIntegralAB a₁ b₁ a₂ b₂ s t =
      ∑' p : ℕ × ℕ, a₁ ^ p.1 * a₂ ^ p.2 * weierstrassModeIntegral b₁ b₂ p.1 p.2 s t := rfl

/-- Limiting sine Weierstrass iterated integral defined as the weighted double series of
single-mode sine iterated integrals. -/
noncomputable def weierstrassSinIteratedIntegral (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ)
    (s t : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ,
    (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) *
      weierstrassSinModeIntegral b₁ b₂ p.1 p.2 s t

theorem weierstrassSinIteratedIntegral_def (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ) (s t : ℝ) :
    weierstrassSinIteratedIntegral b₁ α₁ b₂ α₂ s t =
      ∑' p : ℕ × ℕ,
        (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) *
          weierstrassSinModeIntegral b₁ b₂ p.1 p.2 s t := rfl

@[simp, grind =]
theorem weierstrassIteratedIntegralTrunc_self (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ) (N : ℕ)
    (t : ℝ) : weierstrassIteratedIntegralTrunc b₁ α₁ b₂ α₂ N t t = 0 :=
  intervalIntegral.integral_same

@[simp, grind =]
theorem weierstrassIteratedIntegralABTrunc_self (a₁ : ℝ) (b₁ : ℕ) (a₂ : ℝ) (b₂ : ℕ) (N : ℕ)
    (t : ℝ) : weierstrassIteratedIntegralABTrunc a₁ b₁ a₂ b₂ N t t = 0 :=
  intervalIntegral.integral_same

@[simp, grind =]
theorem weierstrassSinIteratedIntegralTrunc_self (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ) (N : ℕ)
    (t : ℝ) : weierstrassSinIteratedIntegralTrunc b₁ α₁ b₂ α₂ N t t = 0 :=
  intervalIntegral.integral_same

@[simp, grind =]
theorem weierstrassIteratedIntegral_self (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ) (t : ℝ) :
    weierstrassIteratedIntegral b₁ α₁ b₂ α₂ t t = 0 := by
  simp [weierstrassIteratedIntegral_def]

@[simp, grind =]
theorem weierstrassIteratedIntegralAB_self (a₁ : ℝ) (b₁ : ℕ) (a₂ : ℝ) (b₂ : ℕ) (t : ℝ) :
    weierstrassIteratedIntegralAB a₁ b₁ a₂ b₂ t t = 0 := by
  simp [weierstrassIteratedIntegralAB_def]

@[simp, grind =]
theorem weierstrassSinIteratedIntegral_self (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ) (t : ℝ) :
    weierstrassSinIteratedIntegral b₁ α₁ b₂ α₂ t t = 0 := by
  simp [weierstrassSinIteratedIntegral_def]

private lemma rpow_neg_neg_log_div_log_mul {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (b : ℝ) ^ (-(n : ℝ) * (-Real.log a / Real.log (b : ℝ))) = a ^ n := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb0 : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb1
  rw [show -(n : ℝ) * (-Real.log a / Real.log (b : ℝ)) =
      (Real.log a / Real.log (b : ℝ)) * (n : ℝ) by ring,
    Real.rpow_mul hb0.le, Real.rpow_natCast, Real.rpow_def_of_pos hb0,
    mul_div_cancel₀ _ (Real.log_pos hb1).ne', Real.exp_log ha]

private lemma double_sum_expand_integral {N : ℕ} {s t : ℝ} {φ ψ' : ℕ → ℝ → ℝ}
    (hψ'_cont : ∀ ℓ, Continuous (ψ' ℓ)) (hφ_cont : ∀ n, Continuous (φ n)) :
    (∫ r in s..t,
        ((∑ n ∈ Finset.range (N + 1), φ n r) - (∑ n ∈ Finset.range (N + 1), φ n s)) *
          (∑ ℓ ∈ Finset.range (N + 1), ψ' ℓ r)) =
      ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        ∫ r in s..t, (φ n r - φ n s) * ψ' ℓ r := by
  have hint : ∀ n ℓ, IntervalIntegrable (fun r ↦ (φ n r - φ n s) * ψ' ℓ r)
      MeasureTheory.volume s t := fun n ℓ ↦
    (((hφ_cont n).sub continuous_const).mul (hψ'_cont ℓ)).intervalIntegrable s t
  have hcongr : (fun r ↦
      ((∑ n ∈ Finset.range (N + 1), φ n r) - (∑ n ∈ Finset.range (N + 1), φ n s)) *
        (∑ ℓ ∈ Finset.range (N + 1), ψ' ℓ r)) =
      fun r ↦ ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        (φ n r - φ n s) * ψ' ℓ r := by
    ext r
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
  have hsum1 : (∫ r in s..t, ∑ n ∈ Finset.range (N + 1),
      (∑ ℓ ∈ Finset.range (N + 1), (φ n r - φ n s) * ψ' ℓ r)) =
      ∑ n ∈ Finset.range (N + 1), ∫ r in s..t,
        ∑ ℓ ∈ Finset.range (N + 1), (φ n r - φ n s) * ψ' ℓ r :=
    intervalIntegral.integral_finsetSum (f := fun n r ↦
      ∑ ℓ ∈ Finset.range (N + 1), (φ n r - φ n s) * ψ' ℓ r)
      fun n _ ↦ by
        convert IntervalIntegrable.sum (Finset.range (N + 1)) fun ℓ _ ↦ hint n ℓ using 1
        ext r; simp only [Finset.sum_apply]
  rw [hcongr, hsum1]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact intervalIntegral.integral_finsetSum (f := fun ℓ r ↦ (φ n r - φ n s) * ψ' ℓ r)
    fun ℓ _ ↦ hint n ℓ

private lemma intervalIntegral_const_mul_mode_cos (c₁ c₂ : ℝ) (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    (∫ r in s..t,
        (c₁ * Real.cos ((b₁ : ℝ) ^ n * Real.pi * r) -
          c₁ * Real.cos ((b₁ : ℝ) ^ n * Real.pi * s)) *
          (c₂ * (-(b₂ : ℝ) ^ ℓ * Real.pi * Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * r)))) =
      c₁ * c₂ * weierstrassModeIntegral b₁ b₂ n ℓ s t := by
  rw [weierstrassModeIntegral_eq_integral, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma intervalIntegral_const_mul_mode_sin (c₁ c₂ : ℝ) (b₁ b₂ n ℓ : ℕ) (s t : ℝ) :
    (∫ r in s..t,
        (c₁ * Real.sin ((b₁ : ℝ) ^ n * Real.pi * r) -
          c₁ * Real.sin ((b₁ : ℝ) ^ n * Real.pi * s)) *
          (c₂ * ((b₂ : ℝ) ^ ℓ * Real.pi * Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * r)))) =
      c₁ * c₂ * weierstrassSinModeIntegral b₁ b₂ n ℓ s t := by
  rw [weierstrassSinModeIntegral_eq_integral, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Exact double-sum mode expansion of `weierstrassIteratedIntegralABTrunc`. -/
theorem weierstrassIteratedIntegralABTrunc_eq_double_sum (a₁ : ℝ) (b₁ : ℕ) (a₂ : ℝ) (b₂ : ℕ)
    (N : ℕ) (s t : ℝ) :
    weierstrassIteratedIntegralABTrunc a₁ b₁ a₂ b₂ N s t =
      ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        a₁ ^ n * a₂ ^ ℓ * weierstrassModeIntegral b₁ b₂ n ℓ s t := by
  rw [weierstrassIteratedIntegralABTrunc_def]
  have hcongr :
      (∫ r in s..t,
          (weierstrassCosABTrunc a₁ b₁ N r - weierstrassCosABTrunc a₁ b₁ N s) *
            deriv (weierstrassCosABTrunc a₂ b₂ N) r) =
        ∫ r in s..t,
          ((∑ n ∈ Finset.range (N + 1), a₁ ^ n * Real.cos ((b₁ : ℝ) ^ n * Real.pi * r)) -
            (∑ n ∈ Finset.range (N + 1), a₁ ^ n * Real.cos ((b₁ : ℝ) ^ n * Real.pi * s))) *
            (∑ ℓ ∈ Finset.range (N + 1),
              a₂ ^ ℓ * (-(b₂ : ℝ) ^ ℓ * Real.pi * Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * r))) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [weierstrassCosABTrunc_def, weierstrassCosABTrunc_def, deriv_weierstrassCosABTrunc]
  rw [hcongr, double_sum_expand_integral (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  exact intervalIntegral_const_mul_mode_cos (a₁ ^ n) (a₂ ^ ℓ) b₁ b₂ n ℓ s t

/-- Exact double-sum mode expansion of `weierstrassIteratedIntegralTrunc`. -/
theorem weierstrassIteratedIntegralTrunc_eq_double_sum (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ)
    (N : ℕ) (s t : ℝ) :
    weierstrassIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t =
      ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
          weierstrassModeIntegral b₁ b₂ n ℓ s t := by
  rw [weierstrassIteratedIntegralTrunc_def]
  have hcongr :
      (∫ r in s..t,
          (weierstrassCosTrunc b₁ α₁ N r - weierstrassCosTrunc b₁ α₁ N s) *
            deriv (weierstrassCosTrunc b₂ α₂ N) r) =
        ∫ r in s..t,
          ((∑ n ∈ Finset.range (N + 1),
              (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * Real.cos ((b₁ : ℝ) ^ n * Real.pi * r)) -
            (∑ n ∈ Finset.range (N + 1),
              (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * Real.cos ((b₁ : ℝ) ^ n * Real.pi * s))) *
            (∑ ℓ ∈ Finset.range (N + 1), (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
              (-(b₂ : ℝ) ^ ℓ * Real.pi * Real.sin ((b₂ : ℝ) ^ ℓ * Real.pi * r))) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [weierstrassCosTrunc_def, weierstrassCosTrunc_def, deriv_weierstrassCosTrunc]
  rw [hcongr, double_sum_expand_integral (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  exact intervalIntegral_const_mul_mode_cos
    ((b₁ : ℝ) ^ (-(n : ℝ) * α₁)) ((b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂)) b₁ b₂ n ℓ s t

/-- Exact double-sum mode expansion of `weierstrassSinIteratedIntegralTrunc`. -/
theorem weierstrassSinIteratedIntegralTrunc_eq_double_sum (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ)
    (N : ℕ) (s t : ℝ) :
    weierstrassSinIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t =
      ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
          weierstrassSinModeIntegral b₁ b₂ n ℓ s t := by
  rw [weierstrassSinIteratedIntegralTrunc_def]
  have hcongr :
      (∫ r in s..t,
          (weierstrassSinTrunc b₁ α₁ N r - weierstrassSinTrunc b₁ α₁ N s) *
            deriv (weierstrassSinTrunc b₂ α₂ N) r) =
        ∫ r in s..t,
          ((∑ n ∈ Finset.range (N + 1),
              (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * Real.sin ((b₁ : ℝ) ^ n * Real.pi * r)) -
            (∑ n ∈ Finset.range (N + 1),
              (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * Real.sin ((b₁ : ℝ) ^ n * Real.pi * s))) *
            (∑ ℓ ∈ Finset.range (N + 1), (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
              ((b₂ : ℝ) ^ ℓ * Real.pi * Real.cos ((b₂ : ℝ) ^ ℓ * Real.pi * r))) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [weierstrassSinTrunc_def, weierstrassSinTrunc_def, deriv_weierstrassSinTrunc]
  rw [hcongr, double_sum_expand_integral (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  exact intervalIntegral_const_mul_mode_sin
    ((b₁ : ℝ) ^ (-(n : ℝ) * α₁)) ((b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂)) b₁ b₂ n ℓ s t

/-- Parameter equivalence between `weierstrassIteratedIntegralTrunc` with
$\alpha_i = -\log a_i / \log b_i$ and `weierstrassIteratedIntegralABTrunc`. -/
theorem weierstrassIteratedIntegralABTrunc_neg_log_div_log {a₁ : ℝ} (ha₁ : 0 < a₁) {b₁ : ℕ}
    (hb₁ : 2 ≤ b₁) {a₂ : ℝ} (ha₂ : 0 < a₂) {b₂ : ℕ} (hb₂ : 2 ≤ b₂) (N : ℕ) (s t : ℝ) :
    weierstrassIteratedIntegralTrunc b₁ (-Real.log a₁ / Real.log (b₁ : ℝ))
        b₂ (-Real.log a₂ / Real.log (b₂ : ℝ)) N s t =
      weierstrassIteratedIntegralABTrunc a₁ b₁ a₂ b₂ N s t := by
  rw [weierstrassIteratedIntegralTrunc_eq_double_sum,
    weierstrassIteratedIntegralABTrunc_eq_double_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [rpow_neg_neg_log_div_log_mul ha₁ hb₁ n, rpow_neg_neg_log_div_log_mul ha₂ hb₂ ℓ]

/-- Parameter equivalence between `weierstrassIteratedIntegral` with
$\alpha_i = -\log a_i / \log b_i$ and `weierstrassIteratedIntegralAB`. -/
theorem weierstrassIteratedIntegralAB_neg_log_div_log {a₁ : ℝ} (ha₁ : 0 < a₁) {b₁ : ℕ}
    (hb₁ : 2 ≤ b₁) {a₂ : ℝ} (ha₂ : 0 < a₂) {b₂ : ℕ} (hb₂ : 2 ≤ b₂) (s t : ℝ) :
    weierstrassIteratedIntegral b₁ (-Real.log a₁ / Real.log (b₁ : ℝ))
        b₂ (-Real.log a₂ / Real.log (b₂ : ℝ)) s t =
      weierstrassIteratedIntegralAB a₁ b₁ a₂ b₂ s t := by
  simp only [weierstrassIteratedIntegral_def, weierstrassIteratedIntegralAB_def]
  congr 1; ext p
  rw [rpow_neg_neg_log_div_log_mul ha₁ hb₁ p.1, rpow_neg_neg_log_div_log_mul ha₂ hb₂ p.2]

/-! ### 2. Uniform two-parameter Hölder bounds -/

private lemma abs_double_sum_le_abs_terms (b₁ : ℕ) (α₁ : ℝ) (b₂ : ℕ) (α₂ : ℝ) (N : ℕ)
    (J : ℕ → ℕ → ℝ) :
    |∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) * J n ℓ| ≤
      ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) * |J n ℓ| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg b₁) _)
    (Real.rpow_nonneg (Nat.cast_nonneg b₂) _))]

/-- Uniform two-parameter $(\alpha_1 + \alpha_2 - 2\varepsilon)$-Hölder bound on truncated cosine
Weierstrass iterated integrals: for $b_1, b_2 \ge 2$, $\alpha_1, \alpha_2 \in (0, 1)$, and
$0 < \varepsilon < \min(\alpha_1, \alpha_2)$, there exists $C > 0$ depending only on
$(b_1, \alpha_1, b_2, \alpha_2, \varepsilon)$ such that
$|I^N_{(b_1, \alpha_1), (b_2, \alpha_2)}(s, t)| \le C |t - s|^{\alpha_1 + \alpha_2 - 2\varepsilon}$
for all $N \in \mathbb{N}$ and all $s, t \in \mathbb{R}$ with $|t - s| \le 1$. -/
theorem exists_abs_weierstrassIteratedIntegralTrunc_le {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) {α₁ α₂ ε : ℝ} (hα₁₀ : 0 < α₁) (hα₁₁ : α₁ < 1) (hα₂₀ : 0 < α₂)
    (hα₂₁ : α₂ < 1) (hε₀ : 0 < ε) (hε : ε < min α₁ α₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {s t : ℝ}, |t - s| ≤ 1 →
      |weierstrassIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t| ≤
        C * |t - s| ^ (α₁ + α₂ - 2 * ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_double_sum_abs_weierstrassModeIntegral_le hb₁ hb₂ hα₁₀ hα₁₁
    hα₂₀ hα₂₁ hε₀ hε
  refine ⟨C, hC, fun N {s t} hts ↦ ?_⟩
  rw [weierstrassIteratedIntegralTrunc_eq_double_sum]
  exact (abs_double_sum_le_abs_terms b₁ α₁ b₂ α₂ N
    (fun n ℓ ↦ weierstrassModeIntegral b₁ b₂ n ℓ s t)).trans (hbound N hts)

/-- Uniform ordered $(\alpha_1 + \alpha_2 - 2\varepsilon)$-Hölder bound on $[0, 1]$: for all
$N \in \mathbb{N}$ and $0 \le s \le t \le 1$,
$|I^N_{(b_1, \alpha_1), (b_2, \alpha_2)}(s, t)| \le
C |t - s|^{\alpha_1 + \alpha_2 - 2\varepsilon}$. -/
theorem exists_abs_weierstrassIteratedIntegralTrunc_le_ordered {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) {α₁ α₂ ε : ℝ} (hα₁₀ : 0 < α₁) (hα₁₁ : α₁ < 1) (hα₂₀ : 0 < α₂)
    (hα₂₁ : α₂ < 1) (hε₀ : 0 < ε) (hε : ε < min α₁ α₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ 1 →
      |weierstrassIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t| ≤
        C * |t - s| ^ (α₁ + α₂ - 2 * ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_weierstrassIteratedIntegralTrunc_le hb₁ hb₂ hα₁₀ hα₁₁
    hα₂₀ hα₂₁ hε₀ hε
  exact ⟨C, hC, fun N {s t} hs hst ht ↦
    hbound N (abs_le.mpr ⟨by linarith, by linarith⟩)⟩

/-- Uniform two-parameter $(\alpha_1 + \alpha_2 - 2\varepsilon)$-Hölder bound on truncated sine
Weierstrass iterated integrals for $|t - s| \le 1$. -/
theorem exists_abs_weierstrassSinIteratedIntegralTrunc_le {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) {α₁ α₂ ε : ℝ} (hα₁₀ : 0 < α₁) (hα₁₁ : α₁ < 1) (hα₂₀ : 0 < α₂)
    (hα₂₁ : α₂ < 1) (hε₀ : 0 < ε) (hε : ε < min α₁ α₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {s t : ℝ}, |t - s| ≤ 1 →
      |weierstrassSinIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t| ≤
        C * |t - s| ^ (α₁ + α₂ - 2 * ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_double_sum_abs_weierstrassSinModeIntegral_le hb₁ hb₂ hα₁₀ hα₁₁
    hα₂₀ hα₂₁ hε₀ hε
  refine ⟨C, hC, fun N {s t} hts ↦ ?_⟩
  rw [weierstrassSinIteratedIntegralTrunc_eq_double_sum]
  exact (abs_double_sum_le_abs_terms b₁ α₁ b₂ α₂ N
    (fun n ℓ ↦ weierstrassSinModeIntegral b₁ b₂ n ℓ s t)).trans (hbound N hts)

/-- Uniform ordered $(\alpha_1 + \alpha_2 - 2\varepsilon)$-Hölder bound on truncated sine
Weierstrass iterated integrals for $0 \le s \le t \le 1$. -/
theorem exists_abs_weierstrassSinIteratedIntegralTrunc_le_ordered {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) {α₁ α₂ ε : ℝ} (hα₁₀ : 0 < α₁) (hα₁₁ : α₁ < 1) (hα₂₀ : 0 < α₂)
    (hα₂₁ : α₂ < 1) (hε₀ : 0 < ε) (hε : ε < min α₁ α₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ 1 →
      |weierstrassSinIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t| ≤
        C * |t - s| ^ (α₁ + α₂ - 2 * ε) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_weierstrassSinIteratedIntegralTrunc_le hb₁ hb₂ hα₁₀ hα₁₁
    hα₂₀ hα₂₁ hε₀ hε
  exact ⟨C, hC, fun N {s t} hs hst ht ↦
    hbound N (abs_le.mpr ⟨by linarith, by linarith⟩)⟩

/-! ### 3. Pointwise convergence and uncentered integral limits -/

/-- Pointwise convergence of truncated cosine Weierstrass iterated integrals: for all
$b_1, b_2 \ge 2$, $\alpha_1, \alpha_2 > 0$, and $s, t \in \mathbb{R}$, the partial sums converge as
$N \to \infty$ to `weierstrassIteratedIntegral b₁ α₁ b₂ α₂ s t`. -/
theorem tendsto_weierstrassIteratedIntegralTrunc {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (s t : ℝ) :
    Filter.Tendsto (fun N ↦ weierstrassIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t) Filter.atTop
      (𝓝 (weierstrassIteratedIntegral b₁ α₁ b₂ α₂ s t)) := by
  simpa only [weierstrassIteratedIntegralTrunc_eq_double_sum, weierstrassIteratedIntegral_def]
    using tendsto_double_sum_weierstrassModeIntegral hb₁ hb₂ hα₁ hα₂ s t

/-- Pointwise convergence of $(a, b)$-parameterized truncated cosine Weierstrass iterated integrals:
for $0 < a_i < 1$, $b_i \ge 2$, and all $s, t \in \mathbb{R}$, the truncated integrals converge to
`weierstrassIteratedIntegralAB a₁ b₁ a₂ b₂ s t`. -/
theorem tendsto_weierstrassIteratedIntegralABTrunc {a₁ : ℝ} (ha₁₀ : 0 < a₁) (ha₁₁ : a₁ < 1)
    {b₁ : ℕ} (hb₁ : 2 ≤ b₁) {a₂ : ℝ} (ha₂₀ : 0 < a₂) (ha₂₁ : a₂ < 1) {b₂ : ℕ} (hb₂ : 2 ≤ b₂)
    (s t : ℝ) :
    Filter.Tendsto (fun N ↦ weierstrassIteratedIntegralABTrunc a₁ b₁ a₂ b₂ N s t) Filter.atTop
      (𝓝 (weierstrassIteratedIntegralAB a₁ b₁ a₂ b₂ s t)) := by
  have hα₁ : 0 < -Real.log a₁ / Real.log (b₁ : ℝ) :=
    div_pos (neg_pos.mpr (Real.log_neg ha₁₀ ha₁₁))
      (Real.log_pos (by exact_mod_cast (show 1 < b₁ by omega)))
  have hα₂ : 0 < -Real.log a₂ / Real.log (b₂ : ℝ) :=
    div_pos (neg_pos.mpr (Real.log_neg ha₂₀ ha₂₁))
      (Real.log_pos (by exact_mod_cast (show 1 < b₂ by omega)))
  simpa only [weierstrassIteratedIntegralABTrunc_neg_log_div_log ha₁₀ hb₁ ha₂₀ hb₂,
    weierstrassIteratedIntegralAB_neg_log_div_log ha₁₀ hb₁ ha₂₀ hb₂] using
    tendsto_weierstrassIteratedIntegralTrunc hb₁ hb₂ hα₁ hα₂ s t

/-- Pointwise convergence of truncated sine Weierstrass iterated integrals for all
$s, t \in \mathbb{R}$. -/
theorem tendsto_weierstrassSinIteratedIntegralTrunc {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (s t : ℝ) :
    Filter.Tendsto (fun N ↦ weierstrassSinIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t) Filter.atTop
      (𝓝 (weierstrassSinIteratedIntegral b₁ α₁ b₂ α₂ s t)) := by
  simpa only [weierstrassSinIteratedIntegralTrunc_eq_double_sum,
    weierstrassSinIteratedIntegral_def]
    using tendsto_double_sum_weierstrassSinModeIntegral hb₁ hb₂ hα₁ hα₂ s t

private lemma uncentered_integral_eq_add_basepoint {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (s t : ℝ) :
    (∫ r in s..t, f r * deriv g r) =
      (∫ r in s..t, (f r - f s) * deriv g r) + f s * (g t - g s) := by
  have hg'_cont : Continuous (deriv g) := hg.continuous_deriv_one
  have hint1 : IntervalIntegrable (fun r ↦ (f r - f s) * deriv g r) MeasureTheory.volume s t :=
    ((hf.continuous.sub continuous_const).mul hg'_cont).intervalIntegrable s t
  have hint2 : IntervalIntegrable (fun r ↦ f s * deriv g r) MeasureTheory.volume s t :=
    (continuous_const.mul hg'_cont).intervalIntegrable s t
  have hconst : (∫ r in s..t, f s * deriv g r) = f s * (g t - g s) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ (hg.differentiable one_ne_zero r).hasDerivAt) (hg'_cont.intervalIntegrable s t)]
  rw [← hconst, ← intervalIntegral.integral_add hint1 hint2]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Convergence of the uncentered cosine-cosine approximating integrals
$\int_s^t W_{b_1, \alpha_1, N}(r) W'_{b_2, \alpha_2, N}(r)\,\mathrm{d}r$ for all
$s, t \in \mathbb{R}$. -/
theorem tendsto_uncentered_weierstrassCosTrunc_integral {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (s t : ℝ) :
    Filter.Tendsto
      (fun N ↦ ∫ r in s..t, weierstrassCosTrunc b₁ α₁ N r * deriv (weierstrassCosTrunc b₂ α₂ N) r)
      Filter.atTop
      (𝓝 (weierstrassIteratedIntegral b₁ α₁ b₂ α₂ s t +
        weierstrassCos b₁ α₁ s * (weierstrassCos b₂ α₂ t - weierstrassCos b₂ α₂ s))) := by
  have heq : (fun N ↦
      ∫ r in s..t, weierstrassCosTrunc b₁ α₁ N r * deriv (weierstrassCosTrunc b₂ α₂ N) r) =
      fun N ↦ weierstrassIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t +
        weierstrassCosTrunc b₁ α₁ N s *
          (weierstrassCosTrunc b₂ α₂ N t - weierstrassCosTrunc b₂ α₂ N s) := funext fun N ↦
    uncentered_integral_eq_add_basepoint ((contDiff_weierstrassCosTrunc b₁ α₁ N).of_le (by simp))
      ((contDiff_weierstrassCosTrunc b₂ α₂ N).of_le (by simp)) s t
  rw [heq]
  exact (tendsto_weierstrassIteratedIntegralTrunc hb₁ hb₂ hα₁ hα₂ s t).add
    ((tendsto_weierstrassCosTrunc hb₁ hα₁ s).mul
      ((tendsto_weierstrassCosTrunc hb₂ hα₂ t).sub (tendsto_weierstrassCosTrunc hb₂ hα₂ s)))

/-- Convergence of the uncentered sine-sine approximating integrals
$\int_s^t W^{\sin}_{b_1, \alpha_1, N}(r) (W^{\sin}_{b_2, \alpha_2, N})'(r)\,\mathrm{d}r$ for all
$s, t \in \mathbb{R}$. -/
theorem tendsto_uncentered_weierstrassSinTrunc_integral {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (s t : ℝ) :
    Filter.Tendsto
      (fun N ↦ ∫ r in s..t, weierstrassSinTrunc b₁ α₁ N r * deriv (weierstrassSinTrunc b₂ α₂ N) r)
      Filter.atTop
      (𝓝 (weierstrassSinIteratedIntegral b₁ α₁ b₂ α₂ s t +
        weierstrassSin b₁ α₁ s * (weierstrassSin b₂ α₂ t - weierstrassSin b₂ α₂ s))) := by
  have heq : (fun N ↦
      ∫ r in s..t, weierstrassSinTrunc b₁ α₁ N r * deriv (weierstrassSinTrunc b₂ α₂ N) r) =
      fun N ↦ weierstrassSinIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t +
        weierstrassSinTrunc b₁ α₁ N s *
          (weierstrassSinTrunc b₂ α₂ N t - weierstrassSinTrunc b₂ α₂ N s) := funext fun N ↦
    uncentered_integral_eq_add_basepoint ((contDiff_weierstrassSinTrunc b₁ α₁ N).of_le (by simp))
      ((contDiff_weierstrassSinTrunc b₂ α₂ N).of_le (by simp)) s t
  rw [heq]
  exact (tendsto_weierstrassSinIteratedIntegralTrunc hb₁ hb₂ hα₁ hα₂ s t).add
    ((tendsto_weierstrassSinTrunc hb₁ hα₁ s).mul
      ((tendsto_weierstrassSinTrunc hb₂ hα₂ t).sub (tendsto_weierstrassSinTrunc hb₂ hα₂ s)))

/-! ### 4. Uniform double-series supremum tail estimates -/

/-- Uniform-in-$(s, t)$ tail supremum bound for `weierstrassIteratedIntegral` and
`weierstrassIteratedIntegralTrunc`: for $b_1, b_2 \ge 2$, $\alpha_1, \alpha_2 > 0$, and
$0 < \varepsilon' < \min(\alpha_1, \alpha_2)$, there exists $C > 0$ depending only on
$(b_1, \alpha_1, b_2, \alpha_2, \varepsilon')$ such that for all $N \in \mathbb{N}$ and all
$s, t \in \mathbb{R}$, $|I(s, t) - I^N(s, t)| \le C (b_1^{(-\alpha_1 + \varepsilon') N} +
b_2^{(-\alpha_2 + \varepsilon') N})$. -/
theorem exists_abs_weierstrassIteratedIntegral_sub_trunc_le {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) {α₁ α₂ ε' : ℝ} (hε'₀ : 0 < ε') (hε' : ε' < min α₁ α₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (s t : ℝ),
      |weierstrassIteratedIntegral b₁ α₁ b₂ α₂ s t -
          weierstrassIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t| ≤
        C * ((b₁ : ℝ) ^ ((-α₁ + ε') * (N : ℝ)) + (b₂ : ℝ) ^ ((-α₂ + ε') * (N : ℝ))) := by
  obtain ⟨C, hC, htail⟩ :=
    exists_tsum_sub_double_sum_weierstrassModeIntegral_le hb₁ hb₂ hε'₀ hε'
  refine ⟨C, hC, fun N s t ↦ ?_⟩
  rw [weierstrassIteratedIntegral_def, weierstrassIteratedIntegralTrunc_eq_double_sum]
  exact htail N s t

/-- Uniform-in-$(s, t)$ tail supremum bound for `weierstrassSinIteratedIntegral` and
`weierstrassSinIteratedIntegralTrunc`. -/
theorem exists_abs_weierstrassSinIteratedIntegral_sub_trunc_le {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) {α₁ α₂ ε' : ℝ} (hε'₀ : 0 < ε') (hε' : ε' < min α₁ α₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (s t : ℝ),
      |weierstrassSinIteratedIntegral b₁ α₁ b₂ α₂ s t -
          weierstrassSinIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t| ≤
        C * ((b₁ : ℝ) ^ ((-α₁ + ε') * (N : ℝ)) + (b₂ : ℝ) ^ ((-α₂ + ε') * (N : ℝ))) := by
  obtain ⟨C, hC, htail⟩ :=
    exists_tsum_sub_double_sum_weierstrassSinModeIntegral_le hb₁ hb₂ hε'₀ hε'
  refine ⟨C, hC, fun N s t ↦ ?_⟩
  rw [weierstrassSinIteratedIntegral_def, weierstrassSinIteratedIntegralTrunc_eq_double_sum]
  exact htail N s t

/-! ### 5. Diagonal identities and `\label{eq:sup-second}` product-bound counterexample -/

/-- Exact diagonal identity $I^N_{(b, \alpha), (b, \alpha)}(s, t) =
\frac{1}{2}(W_{b, \alpha, N}(t) - W_{b, \alpha, N}(s))^2$ for truncated cosine Weierstrass
iterated integrals. -/
theorem weierstrassIteratedIntegralTrunc_diag (b : ℕ) (α : ℝ) (N : ℕ) (s t : ℝ) :
    weierstrassIteratedIntegralTrunc b α b α N s t =
      (1 / 2 : ℝ) * (weierstrassCosTrunc b α N t - weierstrassCosTrunc b α N s) ^ 2 := by
  let f : ℝ → ℝ := weierstrassCosTrunc b α N
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_weierstrassCosTrunc b α N
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hderiv : ∀ r : ℝ, HasDerivAt (fun x ↦ (1 / 2 : ℝ) * (f x - f s) ^ 2)
      ((f r - f s) * deriv f r) r := fun r ↦ by
    have hdf : HasDerivAt f (deriv f r) r := (hf1.differentiable one_ne_zero r).hasDerivAt
    have hsub : HasDerivAt (fun x ↦ f x - f s) (deriv f r) r := hdf.sub_const (f s)
    exact (HasDerivAt.const_mul (1 / 2 : ℝ) (HasDerivAt.pow hsub 2)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun r ↦ (f r - f s) * deriv f r) MeasureTheory.volume s t :=
    ((hf1.continuous.sub continuous_const).mul hf1.continuous_deriv_one).intervalIntegrable s t
  rw [weierstrassIteratedIntegralTrunc_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r) hint]
  simp [f]

/-- Exact diagonal identity $I_{(b, \alpha), (b, \alpha)}(s, t) =
\frac{1}{2}(W_{b, \alpha}(t) - W_{b, \alpha}(s))^2$ for limiting cosine Weierstrass
iterated integrals when $b \ge 2$ and $\alpha > 0$. -/
theorem weierstrassIteratedIntegral_diag {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α)
    (s t : ℝ) :
    weierstrassIteratedIntegral b α b α s t =
      (1 / 2 : ℝ) * (weierstrassCos b α t - weierstrassCos b α s) ^ 2 := by
  have h1 := tendsto_weierstrassIteratedIntegralTrunc hb hb hα hα s t
  have h2 : Filter.Tendsto
      (fun N ↦ (1 / 2 : ℝ) * (weierstrassCosTrunc b α N t - weierstrassCosTrunc b α N s) ^ 2)
      Filter.atTop (𝓝 ((1 / 2 : ℝ) * (weierstrassCos b α t - weierstrassCos b α s) ^ 2)) :=
    tendsto_const_nhds.mul
      (((tendsto_weierstrassCosTrunc hb hα t).sub (tendsto_weierstrassCosTrunc hb hα s)).pow 2)
  simp_rw [← weierstrassIteratedIntegralTrunc_diag b α _ s t] at h2
  exact tendsto_nhds_unique h1 h2

private lemma cos_three_pow_pi (n : ℕ) : Real.cos ((3 : ℝ) ^ n * Real.pi * 1) = -1 := by
  obtain ⟨k, hk⟩ := (by decide : Odd 3).pow (n := n)
  have harg : (3 : ℝ) ^ n * Real.pi * 1 = Real.pi + (k : ℤ) * (2 * Real.pi) := by
    rw [show (3 : ℝ) ^ n = ((3 ^ n : ℕ) : ℝ) by push_cast; rfl, hk]; push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]

private lemma rpow_neg_half_mul_nat (k : ℕ) :
    (3 : ℝ) ^ (-(k : ℝ) * (1 / 2 : ℝ)) = ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ k := by
  rw [show -(k : ℝ) * (1 / 2 : ℝ) = (-1 / 2 : ℝ) * (k : ℝ) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- Explicit $\Omega(3^{-N/2})$ diagonal lower bound for $|I - I^N|$ at $(b, \alpha) = (3, 1/2)$
and $(s, t) = (0, 1)$. -/
theorem abs_weierstrassIteratedIntegral_sub_trunc_three_half_ge (N : ℕ) :
    2 * ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ N ≤
      |weierstrassIteratedIntegral 3 (1 / 2) 3 (1 / 2) 0 1 -
        weierstrassIteratedIntegralTrunc 3 (1 / 2) 3 (1 / 2) N 0 1| := by
  set A : ℝ := weierstrassCos 3 (1 / 2) 1 - weierstrassCos 3 (1 / 2) 0
  set B : ℕ → ℝ := fun M ↦ weierstrassCosTrunc 3 (1 / 2) M 1 - weierstrassCosTrunc 3 (1 / 2) M 0
  have hr0 : (0 : ℝ) < (3 : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (3 : ℝ) ^ (-1 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hhalf_lt : (1 / 2 : ℝ) < (3 : ℝ) ^ (-1 / 2 : ℝ) := by
    have hsq : ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = 1 / 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg]
    nlinarith
  have hB_le : ∀ M : ℕ, B M ≤ -2 := fun M ↦ by
    have hsum_eq : B M = ∑ n ∈ Finset.range (M + 1), ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ n * (-2) := by
      simp only [B, weierstrassCosTrunc_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Nat.cast_ofNat, cos_three_pow_pi n, mul_zero, Real.cos_zero, rpow_neg_half_mul_nat]; ring
    have h0mem : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
    have hnonpos : ∑ n ∈ (Finset.range (M + 1)).erase 0,
        ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ n * (-2) ≤ 0 :=
      Finset.sum_nonpos fun n _ ↦ mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr0.le n) (by norm_num)
    rw [hsum_eq, ← Finset.add_sum_erase _ _ h0mem, pow_zero, one_mul]
    linarith
  have hA_le : A ≤ -2 :=
    le_of_tendsto ((tendsto_weierstrassCosTrunc (by norm_num) (by norm_num) 1).sub
      (tendsto_weierstrassCosTrunc (by norm_num) (by norm_num) 0))
      (Filter.Eventually.of_forall hB_le)
  have hdiff_le : -(A - B N) ≥ 2 * ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ (N + 1) := by
    have hs_geom : Summable fun k : ℕ ↦ 2 * ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ (N + 1 + k) := by
      simpa only [pow_add, mul_assoc] using
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left
          (((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ (N + 1))).mul_left 2
    have h1 := weierstrassCos_sub_weierstrassCosTrunc (b := 3) (by norm_num) (α := 1 / 2)
      (by norm_num) N 1
    have h0 := weierstrassCos_sub_weierstrassCosTrunc (b := 3) (by norm_num) (α := 1 / 2)
      (by norm_num) N 0
    simp only [Nat.cast_ofNat] at h1 h0
    have hs1 : Summable fun k : ℕ ↦
        (3 : ℝ) ^ (-((N + 1 + k : ℕ) : ℝ) * (1 / 2 : ℝ)) *
          Real.cos ((3 : ℝ) ^ (N + 1 + k) * Real.pi * 1) := by
      convert hs_geom.mul_left (-1 / 2 : ℝ) using 1
      ext k; rw [cos_three_pow_pi (N + 1 + k), rpow_neg_half_mul_nat]; ring
    have hs0 : Summable fun k : ℕ ↦
        (3 : ℝ) ^ (-((N + 1 + k : ℕ) : ℝ) * (1 / 2 : ℝ)) *
          Real.cos ((3 : ℝ) ^ (N + 1 + k) * Real.pi * 0) := by
      convert hs_geom.mul_left (1 / 2 : ℝ) using 1
      ext k; rw [mul_zero, Real.cos_zero, rpow_neg_half_mul_nat]; ring
    have hneg_eq : -(A - B N) = ∑' k : ℕ, 2 * ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ (N + 1 + k) := by
      have hsub : A - B N = (weierstrassCos 3 (1 / 2) 1 - weierstrassCosTrunc 3 (1 / 2) N 1) -
          (weierstrassCos 3 (1 / 2) 0 - weierstrassCosTrunc 3 (1 / 2) N 0) := by
        dsimp only [A, B]; ring
      rw [hsub, h1, h0, ← hs1.tsum_sub hs0, ← tsum_neg]
      congr 1; ext k
      rw [cos_three_pow_pi (N + 1 + k), mul_zero, Real.cos_zero, rpow_neg_half_mul_nat]
      ring
    rw [hneg_eq]
    simpa only [add_zero] using
      hs_geom.le_tsum 0 fun k _ ↦ mul_nonneg zero_le_two (pow_nonneg hr0.le _)
  have hI_ge : 2 * ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ N ≤
      weierstrassIteratedIntegral 3 (1 / 2) 3 (1 / 2) 0 1 -
        weierstrassIteratedIntegralTrunc 3 (1 / 2) 3 (1 / 2) N 0 1 := by
    rw [weierstrassIteratedIntegral_diag (by norm_num) (by norm_num),
      weierstrassIteratedIntegralTrunc_diag]
    have hfact : (1 / 2 : ℝ) * A ^ 2 - (1 / 2 : ℝ) * (B N) ^ 2 =
        (1 / 2 : ℝ) * (-(A + B N)) * (-(A - B N)) := by ring
    change (1 / 2 : ℝ) * A ^ 2 - (1 / 2 : ℝ) * (B N) ^ 2 ≥ _
    rw [hfact]
    have hsum_ge : 4 ≤ -(A + B N) := by linarith [hB_le N]
    have hpow_ge : 2 * ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ N ≤ 4 * ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ (N + 1) := by
      rw [pow_succ']
      nlinarith [pow_nonneg hr0.le N]
    have hprod_ge : 4 * ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ (N + 1) ≤
        (1 / 2 : ℝ) * (-(A + B N)) * (-(A - B N)) := by
      nlinarith [pow_nonneg hr0.le (N + 1)]
    linarith
  exact hI_ge.trans (le_abs_self _)

/-- Formal disproof of the literal product tail bound `\label{eq:sup-second}` in
`arXiv:2304.11646` (lines 420–423): under the standing hypotheses of Theorem 3.5
($b_1, b_2 \ge 2$, $\alpha_1, \alpha_2 \in (1/3, 1)$,
$0 < \varepsilon' < \min(\alpha_1, \alpha_2)$), there exist parameters ($b_1 = b_2 = 3$,
$\alpha_1 = \alpha_2 = 1/2$, $\varepsilon' = 1/8$) for which no constant $C \in \mathbb{R}$
makes $|I(s, t) - I^N(s, t)| \le
C \, b_1^{(-\alpha_1 + \varepsilon') N} b_2^{(-\alpha_2 + \varepsilon') N}$ hold across all
$N \in \mathbb{N}$ and $0 \le s \le t \le 1$. -/
theorem not_eq_sup_second_product_bound :
    ∃ (b₁ b₂ : ℕ) (α₁ α₂ ε' : ℝ),
      2 ≤ b₁ ∧ 2 ≤ b₂ ∧ 1 / 3 < α₁ ∧ α₁ < 1 ∧ 1 / 3 < α₂ ∧ α₂ < 1 ∧
        0 < ε' ∧ ε' < min α₁ α₂ ∧
        ¬ ∃ C : ℝ, ∀ (N : ℕ) (s t : Set.Icc (0 : ℝ) 1), (s : ℝ) ≤ t →
          |weierstrassIteratedIntegral b₁ α₁ b₂ α₂ s t -
              weierstrassIteratedIntegralTrunc b₁ α₁ b₂ α₂ N s t| ≤
            C * ((b₁ : ℝ) ^ ((-α₁ + ε') * (N : ℝ)) * (b₂ : ℝ) ^ ((-α₂ + ε') * (N : ℝ))) := by
  refine ⟨3, 3, 1 / 2, 1 / 2, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, fun ⟨C, hC⟩ ↦ ?_⟩
  let s₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hmul_eq : ∀ N : ℕ,
      (3 : ℝ) ^ ((-(1 / 2 : ℝ) + 1 / 8) * (N : ℝ)) *
          (3 : ℝ) ^ ((-(1 / 2 : ℝ) + 1 / 8) * (N : ℝ)) * ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ N =
        ((3 : ℝ) ^ (-1 / 4 : ℝ)) ^ N := fun N ↦ by
    have hpow : (3 : ℝ) ^ ((-(1 / 2 : ℝ) + 1 / 8) * (N : ℝ)) = ((3 : ℝ) ^ (-3 / 8 : ℝ)) ^ N := by
      rw [show (-(1 / 2 : ℝ) + 1 / 8 : ℝ) * (N : ℝ) = (-3 / 8 : ℝ) * (N : ℝ) by ring,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hpow, ← mul_pow, ← mul_pow]
    congr 1
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  have htwo_le : ∀ N : ℕ, 2 ≤ C * ((3 : ℝ) ^ (-1 / 4 : ℝ)) ^ N := fun N ↦ by
    have hbound := (abs_weierstrassIteratedIntegral_sub_trunc_three_half_ge N).trans
      (hC N s₀ t₀ zero_le_one)
    have hpos : 0 < ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ N := pow_pos (Real.rpow_pos_of_pos (by norm_num) _) N
    have hcancel : ((3 : ℝ) ^ (-1 / 2 : ℝ)) ^ N * ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ N = 1 := by
      rw [← mul_pow, ← Real.rpow_add (by norm_num)]
      norm_num
    have hleft := mul_le_mul_of_nonneg_right hbound hpos.le
    rw [mul_assoc, hcancel, mul_one, Nat.cast_ofNat] at hleft
    rwa [mul_assoc, hmul_eq N] at hleft
  have hq0 : 0 ≤ (3 : ℝ) ^ (-1 / 4 : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq1 : (3 : ℝ) ^ (-1 / 4 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have htend0 :
      Filter.Tendsto (fun N : ℕ ↦ C * ((3 : ℝ) ^ (-1 / 4 : ℝ)) ^ N) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds htend0
    (Filter.Eventually.of_forall htwo_le)]

end Papers.arxiv_2304_11646

