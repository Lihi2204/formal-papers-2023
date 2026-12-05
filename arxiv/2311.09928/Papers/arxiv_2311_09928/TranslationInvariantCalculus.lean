module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09928.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Translation-Invariant Kernel Calculus and Single-Spike Approximant Properties

Translation-invariant kernel derivative identities and curvature properties of the auxiliary
kernels `K_0, K_1, K_2` and the single-spike approximant `G_i`.

## Main declarations

- `deriv_even_zero`, `iteratedDeriv_three_even_zero`: vanishing of odd derivatives at `0` for even
  kernels.
- `norm_of_isTranslationInvariantKernel`, `inner_deriv_right_of_isTranslationInvariantKernel`,
  `inner_deriv_left_of_isTranslationInvariantKernel`,
  `inner_deriv_deriv_of_isTranslationInvariantKernel`,
  `norm_deriv_of_isTranslationInvariantKernel`: inner-product and norm formulas for `φ` and `φ'`.
- `kernelK0_zero`, `kernelK1_zero`, `kernelK2_zero`, `deriv_kernelK0_zero`, `deriv_kernelK2_zero`,
  `iteratedDeriv_two_kernelK0_zero`, `iteratedDeriv_two_kernelK1_zero`,
  `iteratedDeriv_two_kernelK2_zero`: values and derivatives at `0` for `K_0, K_1, K_2`.
- `approxCertFn_eq_linear_comb`, `approxCertFn_zero`, `deriv_approxCertFn_zero`,
  `iteratedDeriv_two_approxCertFn_zero`, `iteratedDeriv_two_approxCertFn_zero_neg`,
  `iteratedDeriv_two_approxCertFn_zero_nonpos`: linear decomposition and Lemma `lem:property_G`.

## Source correspondence

- `arXiv:2311.09928`, Section 5 (`sections/trans-inv-kernels.tex`: Remark 4, `eq:K`,
  Lemma `lem:property_G`).

## Formalization notes

- `sections/trans-inv-kernels.tex:41` prints `κ̃_2(0) = 1`, whereas `normKernel_two_zero` proves
  `κ̃_2(0) = -1` (since `κ''(0) < 0` gives `κ''(0) / |κ''(0)| = -1`).
- Remark 4 (`sections/trans-inv-kernels.tex:108`) prints `K_1''(0) < 0` in place of `K_0''(0) < 0`.
- Lemma `lem:property_G` (iii) (`sections/trans-inv-kernels.tex:194-198`) states strict negativity
  `G_i''(0) < 0` on the closed interval `[κ''(0)² / κ''''(0), 1]`, whereas `G_i''(0) = 0` at both
  endpoints (`τ² = 1` with `s_{b,i} = 0`, and `τ² = κ''(0)² / κ''''(0)` with `s_{a,i} = 0`);
  strict negativity holds on `(κ''(0)² / κ''''(0), 1)` (assuming `κ''(0)² < κ''''(0)`) and
  nonpositivity holds on the closed interval. See
  `Papers/arxiv-2311.09928/README.md#formalization-notes`.
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace

public section

section EvenKernelCalculus

/-- For an even differentiable real function `κ`, `κ'(0) = 0`. -/
theorem deriv_even_zero {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) :
    deriv κ 0 = 0 := by
  have h := congrFun (congrArg (iteratedDeriv 1) (funext heven)) 0
  rw [iteratedDeriv_comp_neg, iteratedDeriv_one, neg_zero] at h
  simp only [pow_one, neg_smul, one_smul] at h
  linarith

/-- For an even real function `κ`, `κ'''(0) = 0`. -/
theorem iteratedDeriv_three_even_zero {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) :
    iteratedDeriv 3 κ 0 = 0 := by
  have h := congrFun (congrArg (iteratedDeriv 3) (funext heven)) 0
  rw [iteratedDeriv_comp_neg, neg_zero] at h
  norm_num at h
  linarith

/-- For an even real function `κ`, `κ^{(j)}(-x) = (-1)^j κ^{(j)}(x)`. -/
theorem iteratedDeriv_even_neg {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) (j : ℕ) (x : ℝ) :
    iteratedDeriv j κ (-x) = (-1 : ℝ) ^ j * iteratedDeriv j κ x := by
  have h := congrFun (congrArg (iteratedDeriv j) (funext heven)) x
  rw [iteratedDeriv_comp_neg] at h
  have hpow : ((-1 : ℝ) ^ j) * ((-1 : ℝ) ^ j) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    iteratedDeriv j κ (-x) = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * iteratedDeriv j κ (-x) := by
      rw [hpow, one_mul]
    _ = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j • iteratedDeriv j κ (-x)) := by
      simp [smul_eq_mul, mul_assoc]
    _ = (-1 : ℝ) ^ j * iteratedDeriv j κ x := by rw [h]

/-- For an even kernel `κ`, `normKernel κ j (-x) = (-1)^j * normKernel κ j x`. -/
theorem normKernel_even_neg {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) (j : ℕ) (x : ℝ) :
    normKernel κ j (-x) = (-1 : ℝ) ^ j * normKernel κ j x := by
  rw [normKernel_def, normKernel_def, iteratedDeriv_even_neg heven j x, mul_assoc]

/-- The first normalized kernel derivative vanishes at `0` for an even kernel `κ`. -/
theorem normKernel_one_zero {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) :
    normKernel κ 1 0 = 0 := by
  rw [normKernel_def, iteratedDeriv_one, deriv_even_zero heven, zero_mul]

/-- The second normalized kernel derivative equals `-1` at `0` whenever `κ''(0) < 0`. -/
theorem normKernel_two_zero {κ : ℝ → ℝ} (hκ2 : iteratedDeriv 2 κ 0 < 0) :
    normKernel κ 2 0 = -1 := by
  have hpos : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2)
  have habs : |iteratedDeriv 2 κ 0| = -iteratedDeriv 2 κ 0 := abs_of_neg hκ2
  rw [normKernel_def]
  have hexp : (-(2 : ℝ) / 2 : ℝ) = -1 := by norm_num
  rw [Nat.cast_ofNat, hexp, Real.rpow_neg_one, habs]
  have hne : iteratedDeriv 2 κ 0 ≠ 0 := ne_of_lt hκ2
  field_simp [hne]

/-- The third normalized kernel derivative vanishes at `0` for an even kernel `κ`. -/
theorem normKernel_three_zero {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) :
    normKernel κ 3 0 = 0 := by
  rw [normKernel_def, iteratedDeriv_three_even_zero heven, zero_mul]

private lemma rpow_neg_div_two_step {c : ℝ} (hc : 0 < c) (j : ℕ) :
    c ^ (-(j : ℝ) / 2) = c ^ ((1 : ℝ) / 2) * c ^ (-((j + 1 : ℕ) : ℝ) / 2) := by
  rw [← Real.rpow_add hc]
  congr 1
  push_cast
  ring

private lemma iteratedDeriv_add_nat (k j : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv j f) = iteratedDeriv (j + k) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply, add_comm]

lemma deriv_normKernel {κ : ℝ → ℝ} (hκ2 : iteratedDeriv 2 κ 0 < 0)
    (j : ℕ) (x : ℝ) :
    deriv (normKernel κ j) x =
      Real.sqrt |iteratedDeriv 2 κ 0| * normKernel κ (j + 1) x := by
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2)
  have hfun : normKernel κ j = fun y ↦ |iteratedDeriv 2 κ 0| ^ (-(j : ℝ) / 2) *
      iteratedDeriv j κ y := by
    ext y
    rw [normKernel_def, mul_comm]
  rw [hfun, deriv_const_mul_field, ← iteratedDeriv_succ, normKernel_def, Real.sqrt_eq_rpow]
  rw [rpow_neg_div_two_step hc j]
  ring

lemma contDiff_normKernel {κ : ℝ → ℝ} {m j : ℕ}
    (hκ : ContDiff ℝ (m + j : ℕ) κ) :
    ContDiff ℝ m (normKernel κ j) := by
  have hfun : normKernel κ j = fun y ↦ iteratedDeriv j κ y *
      |iteratedDeriv 2 κ 0| ^ (-(j : ℝ) / 2) := by
    ext y
    exact normKernel_def κ j y
  rw [hfun]
  have hiter : ContDiff ℝ m (iteratedDeriv j κ) := by
    rw [iteratedDeriv_eq_iterate]
    exact hκ.iterate_deriv' m j
  exact hiter.mul contDiff_const

lemma contDiff_normKernel_le {κ : ℝ → ℝ} {m j : ℕ}
    (hκ : ContDiff ℝ m κ) (hj : j ≤ m) :
    ContDiff ℝ (m - j : ℕ) (normKernel κ j) := by
  refine contDiff_normKernel ?_
  have hsplit : (m - j + j : ℕ) = m := Nat.sub_add_cancel hj
  rw [hsplit]
  exact hκ

lemma iteratedDeriv_normKernel {κ : ℝ → ℝ} (hκ2 : iteratedDeriv 2 κ 0 < 0)
    (k j : ℕ) (x : ℝ) :
    iteratedDeriv k (normKernel κ j) x =
      |iteratedDeriv 2 κ 0| ^ ((k : ℝ) / 2) * normKernel κ (j + k) x := by
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2)
  have hfun : normKernel κ j = fun y ↦ |iteratedDeriv 2 κ 0| ^ (-(j : ℝ) / 2) *
      iteratedDeriv j κ y := by
    ext y
    rw [normKernel_def, mul_comm]
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_add_nat, normKernel_def]
  have hexp : |iteratedDeriv 2 κ 0| ^ (-(j : ℝ) / 2) =
      |iteratedDeriv 2 κ 0| ^ ((k : ℝ) / 2) *
        |iteratedDeriv 2 κ 0| ^ (-((j + k : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add hc]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

end EvenKernelCalculus

section TranslationInvariantPhi

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A normalized translation-invariant feature map satisfies `‖φ(x)‖ = 1` for all `x`. -/
theorem norm_of_isTranslationInvariantKernel {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hκ0 : κ 0 = 1) (x : ℝ) :
    ‖φ x‖ = 1 := by
  have hφ' := (isTranslationInvariantKernel_iff φ κ).mp hφ
  have hsq : ‖φ x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hφ' x x, sub_self, hκ0]
  nlinarith [norm_nonneg (φ x)]

/-- Every translation-invariant kernel with `κ(0) = 1` satisfies `|κ(y)| ≤ 1`. -/
theorem abs_kernel_le_one {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hκ0 : κ 0 = 1) (y : ℝ) :
    |κ y| ≤ 1 := by
  have hφ' := (isTranslationInvariantKernel_iff φ κ).mp hφ
  have h : κ y = ⟪φ y, φ 0⟫ := by
    rw [hφ' y 0, sub_zero]
  rw [h]
  calc
    |⟪φ y, φ 0⟫| ≤ ‖φ y‖ * ‖φ 0‖ := abs_real_inner_le_norm (φ y) (φ 0)
    _ = 1 * 1 := by
      rw [norm_of_isTranslationInvariantKernel hφ hκ0 y,
        norm_of_isTranslationInvariantKernel hφ hκ0 0]
    _ = 1 := one_mul 1

/-- Differentiating `⟪φ(x), φ(x')⟫ = κ(x - x')` in `x'` gives `⟪φ(x), φ'(x')⟫ = -κ'(x - x')`. -/
theorem inner_deriv_right_of_isTranslationInvariantKernel {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφd : Differentiable ℝ φ)
    (hκd : Differentiable ℝ κ) (x x' : ℝ) :
    ⟪φ x, deriv φ x'⟫ = -deriv κ (x - x') := by
  have hφ' := (isTranslationInvariantKernel_iff φ κ).mp hφ
  have h1 : HasDerivAt (fun t ↦ ⟪φ x, φ t⟫) ⟪φ x, deriv φ x'⟫ x' := by
    have h := (hasDerivAt_const x' (φ x)).inner ℝ (hφd x').hasDerivAt
    simpa [inner_zero_left] using h
  have h2 : HasDerivAt (fun t ↦ κ (x - t)) (-deriv κ (x - x')) x' := by
    have hsub : HasDerivAt (fun t : ℝ ↦ x - t) (-1 : ℝ) x' :=
      (hasDerivAt_id x').const_sub x
    have hcomp : HasDerivAt (fun t : ℝ ↦ κ (x - t)) (deriv κ (x - x') * (-1 : ℝ)) x' :=
      (hκd (x - x')).hasDerivAt.comp x' hsub
    simpa [mul_neg, mul_one] using hcomp
  have heq : (fun t ↦ ⟪φ x, φ t⟫) = (fun t ↦ κ (x - t)) := by
    ext t
    exact hφ' x t
  rw [heq] at h1
  exact h1.unique h2

/-- Differentiating `⟪φ(x), φ(x')⟫ = κ(x - x')` in `x` gives `⟪φ'(x), φ(x')⟫ = κ'(x - x')`. -/
theorem inner_deriv_left_of_isTranslationInvariantKernel {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφd : Differentiable ℝ φ)
    (hκd : Differentiable ℝ κ) (x x' : ℝ) :
    ⟪deriv φ x, φ x'⟫ = deriv κ (x - x') := by
  have hφ' := (isTranslationInvariantKernel_iff φ κ).mp hφ
  have h1 : HasDerivAt (fun t ↦ ⟪φ t, φ x'⟫) ⟪deriv φ x, φ x'⟫ x := by
    have h := (hφd x).hasDerivAt.inner ℝ (hasDerivAt_const x (φ x'))
    simpa [inner_zero_right] using h
  have h2 : HasDerivAt (fun t ↦ κ (t - x')) (deriv κ (x - x')) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - x') (1 : ℝ) x :=
      (hasDerivAt_id x).sub_const x'
    have hcomp : HasDerivAt (fun t : ℝ ↦ κ (t - x')) (deriv κ (x - x') * (1 : ℝ)) x :=
      (hκd (x - x')).hasDerivAt.comp x hsub
    simpa [mul_one] using hcomp
  have heq : (fun t ↦ ⟪φ t, φ x'⟫) = (fun t ↦ κ (t - x')) := by
    ext t
    exact hφ' t x'
  rw [heq] at h1
  exact h1.unique h2

/-- Differentiating twice gives `⟪φ'(x), φ'(x')⟫ = -κ''(x - x')`. -/
theorem inner_deriv_deriv_of_isTranslationInvariantKernel {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ2 : ContDiff ℝ 2 κ) (x x' : ℝ) :
    ⟪deriv φ x, deriv φ x'⟫ = -iteratedDeriv 2 κ (x - x') := by
  have hφd : Differentiable ℝ φ := hφ2.differentiable (by decide)
  have hκd : Differentiable ℝ κ := hκ2.differentiable (by decide)
  have hκ'd : Differentiable ℝ (deriv κ) := by
    have h := hκ2.differentiable_iteratedDeriv' 1
    rwa [iteratedDeriv_one] at h
  have h1 : HasDerivAt (fun t ↦ ⟪φ t, deriv φ x'⟫) ⟪deriv φ x, deriv φ x'⟫ x := by
    have h := (hφd x).hasDerivAt.inner ℝ (hasDerivAt_const x (deriv φ x'))
    simpa [inner_zero_right] using h
  have h2 : HasDerivAt (fun t ↦ -deriv κ (t - x')) (-iteratedDeriv 2 κ (x - x')) x := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - x') (1 : ℝ) x :=
      (hasDerivAt_id x).sub_const x'
    have hcomp := (hκ'd (x - x')).hasDerivAt.comp x hsub
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcomp' : HasDerivAt (fun t ↦ deriv κ (t - x')) (deriv (deriv κ) (x - x')) x := by
      simpa [Function.comp_def] using hcomp
    exact hcomp'.fun_neg
  have heq : (fun t ↦ ⟪φ t, deriv φ x'⟫) = (fun t ↦ -deriv κ (t - x')) := by
    ext t
    exact inner_deriv_right_of_isTranslationInvariantKernel hφ hφd hκd t x'
  rw [heq] at h1
  exact h1.unique h2

/-- Norm of the derivative atom: `‖φ'(x)‖ = √|κ''(0)|` whenever `κ''(0) < 0`. -/
theorem norm_deriv_of_isTranslationInvariantKernel {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ2 : ContDiff ℝ 2 κ) (hκ2neg : iteratedDeriv 2 κ 0 < 0) (x : ℝ) :
    ‖deriv φ x‖ = Real.sqrt |iteratedDeriv 2 κ 0| := by
  have hsq : ‖deriv φ x‖ ^ 2 = |iteratedDeriv 2 κ 0| := by
    rw [← real_inner_self_eq_norm_sq,
      inner_deriv_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 x x, sub_self,
      abs_of_neg hκ2neg]
  rw [← Real.sqrt_sq (norm_nonneg (deriv φ x)), hsq]

/-- Inner product `⟪φ(x), ψ(x')⟫ = -κ̃_1(x - x')`. -/
theorem inner_normalizedDeriv_right {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ2 : ContDiff ℝ 2 κ) (hκ2neg : iteratedDeriv 2 κ 0 < 0) (x x' : ℝ) :
    ⟪φ x, normalizedDeriv φ x'⟫ = -normKernel κ 1 (x - x') := by
  have hφd : Differentiable ℝ φ := hφ2.differentiable (by decide)
  have hκd : Differentiable ℝ κ := hκ2.differentiable (by decide)
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2neg)
  rw [normalizedDeriv_def, inner_smul_right,
    inner_deriv_right_of_isTranslationInvariantKernel hφ hφd hκd x x',
    norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 hκ2neg x',
    normKernel_def, iteratedDeriv_one, Real.sqrt_eq_rpow]
  rw [← Real.rpow_neg (le_of_lt hc)]
  have hexp : -((1 : ℝ) / 2) = -(1 : ℝ) / 2 := by ring
  rw [Nat.cast_one, hexp]
  ring

/-- Inner product `⟪ψ(x), φ(x')⟫ = κ̃_1(x - x')`. -/
theorem inner_normalizedDeriv_left {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ2 : ContDiff ℝ 2 κ) (hκ2neg : iteratedDeriv 2 κ 0 < 0) (x x' : ℝ) :
    ⟪normalizedDeriv φ x, φ x'⟫ = normKernel κ 1 (x - x') := by
  have hφd : Differentiable ℝ φ := hφ2.differentiable (by decide)
  have hκd : Differentiable ℝ κ := hκ2.differentiable (by decide)
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2neg)
  rw [normalizedDeriv_def, inner_smul_left, conj_trivial,
    inner_deriv_left_of_isTranslationInvariantKernel hφ hφd hκd x x',
    norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 hκ2neg x,
    normKernel_def, iteratedDeriv_one, Real.sqrt_eq_rpow]
  rw [← Real.rpow_neg (le_of_lt hc)]
  have hexp : -((1 : ℝ) / 2) = -(1 : ℝ) / 2 := by ring
  rw [Nat.cast_one, hexp]
  ring

/-- Inner product `⟪ψ(x), ψ(x')⟫ = -κ̃_2(x - x')`. -/
theorem inner_normalizedDeriv_normalizedDeriv {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ2 : ContDiff ℝ 2 κ) (hκ2neg : iteratedDeriv 2 κ 0 < 0) (x x' : ℝ) :
    ⟪normalizedDeriv φ x, normalizedDeriv φ x'⟫ = -normKernel κ 2 (x - x') := by
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2neg)
  rw [normalizedDeriv_def, normalizedDeriv_def, inner_smul_left, inner_smul_right, conj_trivial,
    inner_deriv_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 x x',
    norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 hκ2neg x,
    norm_deriv_of_isTranslationInvariantKernel hφ hφ2 hκ2 hκ2neg x',
    normKernel_def]
  have hinv : (Real.sqrt |iteratedDeriv 2 κ 0|)⁻¹ * (Real.sqrt |iteratedDeriv 2 κ 0|)⁻¹ =
      |iteratedDeriv 2 κ 0| ^ (-(2 : ℝ) / 2) := by
    have hexp : (-(2 : ℝ) / 2 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, ← mul_inv, Real.mul_self_sqrt (le_of_lt hc)]
  rw [Nat.cast_ofNat]
  calc
    (Real.sqrt |iteratedDeriv 2 κ 0|)⁻¹ *
        ((Real.sqrt |iteratedDeriv 2 κ 0|)⁻¹ * -iteratedDeriv 2 κ (x - x'))
        = -((Real.sqrt |iteratedDeriv 2 κ 0|)⁻¹ * (Real.sqrt |iteratedDeriv 2 κ 0|)⁻¹ *
            iteratedDeriv 2 κ (x - x')) := by ring
    _ = -(iteratedDeriv 2 κ (x - x') * |iteratedDeriv 2 κ 0| ^ (-(2 : ℝ) / 2)) := by
      rw [hinv, mul_comm]

end TranslationInvariantPhi

section KernelFunctionsAndPropertyG

/-- Value `K_0(0) = 1` for an even normalized kernel `κ`. -/
theorem kernelK0_zero {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1) (τ : ℝ) :
    kernelK0 κ τ 0 = 1 := by
  rw [kernelK0_def, hκ0, normKernel_one_zero heven]
  ring

/-- Value `K_1(0) = 0` for an even kernel `κ`. -/
theorem kernelK1_zero {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) (τ : ℝ) :
    kernelK1 κ τ 0 = 0 := by
  rw [kernelK1_def, normKernel_one_zero heven, zero_mul]

/-- Value `K_2(0) = 1` for an even kernel `κ` with `κ''(0) < 0` and `τ ≠ 0`. -/
theorem kernelK2_zero {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x)
    (hκ2 : iteratedDeriv 2 κ 0 < 0) {τ : ℝ} (hτ : τ ≠ 0) :
    kernelK2 κ τ 0 = 1 := by
  rw [kernelK2_def, normKernel_one_zero heven, normKernel_two_zero hκ2]
  field_simp [hτ]
  ring

/-- `K_0` is even whenever `κ` is even. -/
theorem kernelK0_even {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) (τ x : ℝ) :
    kernelK0 κ τ (-x) = kernelK0 κ τ x := by
  rw [kernelK0_def, kernelK0_def, heven x, normKernel_even_neg heven 1 x]
  ring

/-- `K_1` is odd whenever `κ` is even. -/
theorem kernelK1_odd {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) (τ x : ℝ) :
    kernelK1 κ τ (-x) = -kernelK1 κ τ x := by
  rw [kernelK1_def, kernelK1_def, heven x, normKernel_even_neg heven 1 x,
    normKernel_even_neg heven 2 x]
  ring

/-- `K_2` is even whenever `κ` is even. -/
theorem kernelK2_even {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) (τ x : ℝ) :
    kernelK2 κ τ (-x) = kernelK2 κ τ x := by
  rw [kernelK2_def, kernelK2_def, normKernel_even_neg heven 1 x,
    normKernel_even_neg heven 2 x]
  ring

/-- Derivative `K_0'(0) = 0` for an even kernel `κ`. -/
theorem deriv_kernelK0_zero {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) (τ : ℝ) :
    deriv (kernelK0 κ τ) 0 = 0 :=
  deriv_even_zero (kernelK0_even heven τ)

/-- Derivative `K_2'(0) = 0` for an even kernel `κ`. -/
theorem deriv_kernelK2_zero {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) (τ : ℝ) :
    deriv (kernelK2 κ τ) 0 = 0 :=
  deriv_even_zero (kernelK2_even heven τ)

/-- Second derivative `K_1''(0) = 0` because `K_1` is odd. -/
theorem iteratedDeriv_two_kernelK1_zero {κ : ℝ → ℝ} (heven : ∀ x, κ (-x) = κ x) (τ : ℝ) :
    iteratedDeriv 2 (kernelK1 κ τ) 0 = 0 := by
  have hodd : (fun x ↦ kernelK1 κ τ (-x)) = fun x ↦ -kernelK1 κ τ x :=
    funext (kernelK1_odd heven τ)
  have h := congrFun (congrArg (iteratedDeriv 2) hodd) 0
  rw [iteratedDeriv_comp_neg, iteratedDeriv_fun_neg, neg_zero] at h
  norm_num at h
  linarith

lemma deriv_sq_eq {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun y ↦ f y ^ 2) x = 2 * f x * deriv f x := by
  have h : HasDerivAt (fun y ↦ f y ^ 2) (2 * f x ^ (2 - 1) * deriv f x) x :=
    hf.hasDerivAt.pow 2
  simpa using h.deriv

lemma iteratedDeriv_two_sq {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiff ℝ 2 f) :
    iteratedDeriv 2 (fun y ↦ f y ^ 2) x = 2 * (deriv f x ^ 2 + f x * iteratedDeriv 2 f x) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by decide)
  have hf'd : Differentiable ℝ (deriv f) := by
    have h := hf.differentiable_iteratedDeriv' 1
    rwa [iteratedDeriv_one] at h
  have h1 : deriv (fun y ↦ f y ^ 2) = fun y ↦ 2 * (f y * deriv f y) := by
    ext y
    rw [deriv_sq_eq (hfd y)]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const_mul_field]
  have hprod : deriv (fun y ↦ f y * deriv f y) x =
      deriv f x * deriv f x + f x * deriv (deriv f) x :=
    deriv_mul (hfd x) (hf'd x)
  rw [hprod, ← iteratedDeriv_one (f := f), ← iteratedDeriv_succ]
  ring

/-- Second derivative `K_0''(0) = 2 κ''(0) (1 - τ²)`. -/
theorem iteratedDeriv_two_kernelK0_zero {κ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ)
    (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1) (hκ2 : iteratedDeriv 2 κ 0 < 0) (τ : ℝ) :
    iteratedDeriv 2 (kernelK0 κ τ) 0 = 2 * iteratedDeriv 2 κ 0 * (1 - τ ^ 2) := by
  have hκ2c : ContDiff ℝ 2 κ := hκ.of_le (by decide)
  have hnk1c : ContDiff ℝ 2 (normKernel κ 1) :=
    (contDiff_normKernel_le hκ (by decide)).of_le (by decide)
  have hfun : kernelK0 κ τ = fun x ↦ κ x ^ 2 + τ ^ 2 * normKernel κ 1 x ^ 2 :=
    funext (kernelK0_def κ τ)
  have h1 : ContDiffAt ℝ 2 (fun x ↦ κ x ^ 2) 0 := (hκ2c.pow 2).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun x ↦ τ ^ 2 * normKernel κ 1 x ^ 2) 0 :=
    (contDiff_const.mul (hnk1c.pow 2)).contDiffAt
  rw [hfun, iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field,
    iteratedDeriv_two_sq hκ2c, iteratedDeriv_two_sq hnk1c]
  rw [hκ0, deriv_even_zero heven, normKernel_one_zero heven,
    deriv_normKernel hκ2 1 0, normKernel_two_zero hκ2]
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2)
  have hsq : Real.sqrt |iteratedDeriv 2 κ 0| ^ 2 = -iteratedDeriv 2 κ 0 := by
    rw [Real.sq_sqrt (le_of_lt hc), abs_of_neg hκ2]
  have hsq' : (Real.sqrt |iteratedDeriv 2 κ 0| * (-1)) ^ 2 = -iteratedDeriv 2 κ 0 := by
    rw [mul_neg_one, neg_sq, hsq]
  rw [hsq']
  ring

/-- Second derivative `K_2''(0) = 2 κ''(0) (κ''''(0) / κ''(0)² - τ⁻²)`. -/
theorem iteratedDeriv_two_kernelK2_zero {κ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ)
    (heven : ∀ x, κ (-x) = κ x) (hκ2 : iteratedDeriv 2 κ 0 < 0) {τ : ℝ} (hτ : τ ≠ 0) :
    iteratedDeriv 2 (kernelK2 κ τ) 0 =
      2 * iteratedDeriv 2 κ 0 * (iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2) := by
  have hnk1c : ContDiff ℝ 2 (normKernel κ 1) :=
    (contDiff_normKernel_le (m := 4) (j := 1) hκ (by decide)).of_le (by decide)
  have hnk2c : ContDiff ℝ 2 (normKernel κ 2) :=
    contDiff_normKernel_le (m := 4) (j := 2) hκ (by decide)
  have hfun : kernelK2 κ τ =
      fun x ↦ τ⁻¹ ^ 2 * (normKernel κ 1 x ^ 2 + τ ^ 2 * normKernel κ 2 x ^ 2) :=
    funext (kernelK2_def κ τ)
  have h1 : ContDiffAt ℝ 2 (fun x ↦ normKernel κ 1 x ^ 2) 0 := (hnk1c.pow 2).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun x ↦ τ ^ 2 * normKernel κ 2 x ^ 2) 0 :=
    (contDiff_const.mul (hnk2c.pow 2)).contDiffAt
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_fun_add h1 h2,
    iteratedDeriv_const_mul_field, iteratedDeriv_two_sq hnk1c, iteratedDeriv_two_sq hnk2c]
  rw [normKernel_one_zero heven, normKernel_two_zero hκ2,
    deriv_normKernel hκ2 1 0, normKernel_two_zero hκ2,
    deriv_normKernel hκ2 2 0, normKernel_three_zero heven,
    iteratedDeriv_normKernel hκ2 2 2 0]
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2)
  have hne : iteratedDeriv 2 κ 0 ≠ 0 := ne_of_lt hκ2
  have hsq : (Real.sqrt |iteratedDeriv 2 κ 0| * (-1)) ^ 2 = -iteratedDeriv 2 κ 0 := by
    rw [mul_neg_one, neg_sq, Real.sq_sqrt (le_of_lt hc), abs_of_neg hκ2]
  have hnk4 : |iteratedDeriv 2 κ 0| ^ ((2 : ℝ) / 2) * normKernel κ 4 0 =
      iteratedDeriv 4 κ 0 / (-iteratedDeriv 2 κ 0) := by
    rw [normKernel_def]
    have h1r : ((2 : ℝ) / 2 : ℝ) = 1 := by norm_num
    have h2r : (-(4 : ℝ) / 2 : ℝ) = -2 := by norm_num
    rw [Nat.cast_ofNat, h1r, h2r, Real.rpow_one, Real.rpow_neg (le_of_lt hc)]
    have hsq2 : |iteratedDeriv 2 κ 0| ^ (2 : ℝ) = iteratedDeriv 2 κ 0 ^ 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hsq2, abs_of_neg hκ2]
    field_simp [hne]
  rw [hsq, show (2 : ℕ) + 2 = 4 from rfl, Nat.cast_ofNat]
  have hnk4' : |iteratedDeriv 2 κ 0| ^ ((2 : ℝ) / 2) * normKernel κ 4 0 =
      |iteratedDeriv 2 κ 0| * normKernel κ 4 0 := by
    norm_num
  rw [hnk4'] at hnk4
  have hnk4'' : |iteratedDeriv 2 κ 0| ^ ((2 : ℝ) / 2) = |iteratedDeriv 2 κ 0| := by norm_num
  rw [hnk4'', hnk4]
  field_simp [hne, hτ]
  ring

/-- First derivative formula for `g(x) = s_a κ(x) - s_b τ⁻¹ κ̃_1(x)`. -/
theorem deriv_approxAtomFn {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ)
    (hκ2 : iteratedDeriv 2 κ 0 < 0) (τ sa sb x : ℝ) :
    deriv (approxAtomFn κ τ sa sb) x =
      Real.sqrt |iteratedDeriv 2 κ 0| *
        (sa * normKernel κ 1 x - sb * τ⁻¹ * normKernel κ 2 x) := by
  have hκd : Differentiable ℝ κ := hκ.differentiable (by decide)
  have hnk1d : Differentiable ℝ (normKernel κ 1) :=
    (contDiff_normKernel_le (m := 2) (j := 1) hκ (by decide)).differentiable (by decide)
  have hfun : approxAtomFn κ τ sa sb = fun y ↦ sa * κ y - sb * τ⁻¹ * normKernel κ 1 y :=
    funext (approxAtomFn_def κ τ sa sb)
  rw [hfun, deriv_fun_sub ((hκd x).const_mul sa) ((hnk1d x).const_mul (sb * τ⁻¹)),
    deriv_const_mul_field, deriv_const_mul_field, deriv_normKernel hκ2 1 x]
  have hκ' : deriv κ x = Real.sqrt |iteratedDeriv 2 κ 0| * normKernel κ 1 x := by
    have h0 := deriv_normKernel hκ2 0 x
    have hnk0 : normKernel κ 0 = κ := funext (normKernel_zero κ)
    rwa [hnk0, zero_add] at h0
  rw [hκ']
  ring

/-- Higher-order derivative formula for `g(x) = s_a κ(x) - s_b τ⁻¹ κ̃_1(x)`. -/
theorem iteratedDeriv_approxAtomFn {κ : ℝ → ℝ} {k : ℕ} (hκ : ContDiff ℝ (k + 1) κ)
    (hκ2 : iteratedDeriv 2 κ 0 < 0) (τ sa sb x : ℝ) :
    iteratedDeriv k (approxAtomFn κ τ sa sb) x =
      |iteratedDeriv 2 κ 0| ^ ((k : ℝ) / 2) *
        (sa * normKernel κ k x - sb * τ⁻¹ * normKernel κ (k + 1) x) := by
  have hκk : ContDiffAt ℝ k κ x := (hκ.of_le (by exact_mod_cast Nat.le_succ k)).contDiffAt
  have hnk1k : ContDiffAt ℝ k (normKernel κ 1) x :=
    (contDiff_normKernel (m := k) (j := 1) hκ).contDiffAt
  have hfun : approxAtomFn κ τ sa sb = fun y ↦ sa * κ y - sb * τ⁻¹ * normKernel κ 1 y :=
    funext (approxAtomFn_def κ τ sa sb)
  rw [hfun, iteratedDeriv_fun_sub (contDiffAt_const.mul hκk) (contDiffAt_const.mul hnk1k),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_normKernel hκ2 k 1 x]
  have h0 := iteratedDeriv_normKernel hκ2 k 0 x
  have hnk0 : normKernel κ 0 = κ := funext (normKernel_zero κ)
  rw [hnk0, zero_add] at h0
  rw [h0, add_comm 1 k]
  ring

/-- Decomposition `eq:K`:
`G(x) = s_a² K_0(x) + s_b² K_2(x) - 2 s_a s_b τ⁻¹ K_1(x)` for `τ ≠ 0`. -/
theorem approxCertFn_eq_linear_comb {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ)
    (hκ2 : iteratedDeriv 2 κ 0 < 0) {τ : ℝ} (hτ : τ ≠ 0) (sa sb x : ℝ) :
    approxCertFn κ τ sa sb x =
      sa ^ 2 * kernelK0 κ τ x + sb ^ 2 * kernelK2 κ τ x -
        2 * sa * sb * τ⁻¹ * kernelK1 κ τ x := by
  have hc : 0 < |iteratedDeriv 2 κ 0| := abs_pos.mpr (ne_of_lt hκ2)
  rw [approxCertFn_def, approxAtomFn_def, deriv_approxAtomFn hκ hκ2 τ sa sb x,
    kernelK0_def, kernelK1_def, kernelK2_def]
  have hmul : |iteratedDeriv 2 κ 0|⁻¹ * Real.sqrt |iteratedDeriv 2 κ 0| ^ 2 = 1 := by
    rw [Real.sq_sqrt (le_of_lt hc), inv_mul_cancel₀ (ne_of_gt hc)]
  have hsq : τ ^ 2 * |iteratedDeriv 2 κ 0|⁻¹ *
      (Real.sqrt |iteratedDeriv 2 κ 0| *
        (sa * normKernel κ 1 x - sb * τ⁻¹ * normKernel κ 2 x)) ^ 2 =
      τ ^ 2 * (sa * normKernel κ 1 x - sb * τ⁻¹ * normKernel κ 2 x) ^ 2 := by
    calc
      τ ^ 2 * |iteratedDeriv 2 κ 0|⁻¹ *
          (Real.sqrt |iteratedDeriv 2 κ 0| *
            (sa * normKernel κ 1 x - sb * τ⁻¹ * normKernel κ 2 x)) ^ 2
          = τ ^ 2 * (|iteratedDeriv 2 κ 0|⁻¹ * Real.sqrt |iteratedDeriv 2 κ 0| ^ 2) *
              (sa * normKernel κ 1 x - sb * τ⁻¹ * normKernel κ 2 x) ^ 2 := by ring
      _ = τ ^ 2 * (sa * normKernel κ 1 x - sb * τ⁻¹ * normKernel κ 2 x) ^ 2 := by
        rw [hmul, mul_one]
  rw [hsq]
  field_simp [hτ]
  ring

/-- Lemma `lem:property_G` (i): `G_i(0) = 1` when `s_a² + s_b² = 1` and `τ ≠ 0`. -/
theorem approxCertFn_zero {κ : ℝ → ℝ} (hκ : ContDiff ℝ 2 κ)
    (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1) (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ sa sb : ℝ} (hτ : τ ≠ 0) (hs : sa ^ 2 + sb ^ 2 = 1) :
    approxCertFn κ τ sa sb 0 = 1 := by
  rw [approxCertFn_eq_linear_comb hκ hκ2 hτ sa sb 0,
    kernelK0_zero heven hκ0 τ, kernelK1_zero heven τ, kernelK2_zero heven hκ2 hτ]
  linarith

/-- Lemma `lem:property_G` (ii): `G_i'(0) = 2 τ⁻¹ s_a s_b √|κ''(0)| (1 - τ²)`. -/
theorem deriv_approxCertFn_zero {κ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ)
    (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1) (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ : ℝ} (hτ : τ ≠ 0) (sa sb : ℝ) :
    deriv (approxCertFn κ τ sa sb) 0 =
      2 * τ⁻¹ * sa * sb * Real.sqrt |iteratedDeriv 2 κ 0| * (1 - τ ^ 2) := by
  have hκ2c : ContDiff ℝ 2 κ := hκ.of_le (by decide)
  have hnk1c : ContDiff ℝ 2 (normKernel κ 1) :=
    (contDiff_normKernel_le (m := 4) (j := 1) hκ (by decide)).of_le (by decide)
  have hnk2c : ContDiff ℝ 2 (normKernel κ 2) :=
    contDiff_normKernel_le (m := 4) (j := 2) hκ (by decide)
  have hK0d : DifferentiableAt ℝ (kernelK0 κ τ) 0 := by
    have hf : kernelK0 κ τ = fun x ↦ κ x ^ 2 + τ ^ 2 * normKernel κ 1 x ^ 2 :=
      funext (kernelK0_def κ τ)
    rw [hf]
    exact (((hκ2c.pow 2).add (contDiff_const.mul (hnk1c.pow 2))).differentiable (by decide)) 0
  have hK1d : DifferentiableAt ℝ (kernelK1 κ τ) 0 := by
    have hf : kernelK1 κ τ = fun x ↦ normKernel κ 1 x * (κ x + τ ^ 2 * normKernel κ 2 x) :=
      funext (kernelK1_def κ τ)
    rw [hf]
    exact ((hnk1c.mul (hκ2c.add (contDiff_const.mul hnk2c))).differentiable (by decide)) 0
  have hK2d : DifferentiableAt ℝ (kernelK2 κ τ) 0 := by
    have hf : kernelK2 κ τ =
        fun x ↦ τ⁻¹ ^ 2 * (normKernel κ 1 x ^ 2 + τ ^ 2 * normKernel κ 2 x ^ 2) :=
      funext (kernelK2_def κ τ)
    rw [hf]
    have hcd : ContDiff ℝ 2
        (fun x ↦ τ⁻¹ ^ 2 * (normKernel κ 1 x ^ 2 + τ ^ 2 * normKernel κ 2 x ^ 2)) :=
      contDiff_const.mul ((hnk1c.pow 2).add (contDiff_const.mul (hnk2c.pow 2)))
    exact (hcd.differentiable (by decide)) 0
  have hfun : approxCertFn κ τ sa sb =
      fun x ↦ sa ^ 2 * kernelK0 κ τ x + sb ^ 2 * kernelK2 κ τ x -
        2 * sa * sb * τ⁻¹ * kernelK1 κ τ x :=
    funext (approxCertFn_eq_linear_comb hκ2c hκ2 hτ sa sb)
  have hd : HasDerivAt (approxCertFn κ τ sa sb)
      ((sa ^ 2 * deriv (kernelK0 κ τ) 0 + sb ^ 2 * deriv (kernelK2 κ τ) 0) -
        2 * sa * sb * τ⁻¹ * deriv (kernelK1 κ τ) 0) 0 := by
    rw [hfun]
    exact (((hK0d.hasDerivAt.const_mul (sa ^ 2)).add
      (hK2d.hasDerivAt.const_mul (sb ^ 2))).sub
      (hK1d.hasDerivAt.const_mul (2 * sa * sb * τ⁻¹)))
  rw [hd.deriv, deriv_kernelK0_zero heven τ, deriv_kernelK2_zero heven τ]
  have hK1' : deriv (kernelK1 κ τ) 0 = -Real.sqrt |iteratedDeriv 2 κ 0| * (1 - τ ^ 2) := by
    have hnk1d : DifferentiableAt ℝ (normKernel κ 1) 0 :=
      (hnk1c.differentiable (by decide)) 0
    have hnk2d : DifferentiableAt ℝ (normKernel κ 2) 0 :=
      (hnk2c.differentiable (by decide)) 0
    have hκd : DifferentiableAt ℝ κ 0 := (hκ.differentiable (by decide)) 0
    have hf : kernelK1 κ τ = fun x ↦ normKernel κ 1 x * (κ x + τ ^ 2 * normKernel κ 2 x) :=
      funext (kernelK1_def κ τ)
    have hK1d' : HasDerivAt (kernelK1 κ τ)
        (deriv (normKernel κ 1) 0 * (κ 0 + τ ^ 2 * normKernel κ 2 0) +
          normKernel κ 1 0 * (deriv κ 0 + τ ^ 2 * deriv (normKernel κ 2) 0)) 0 := by
      rw [hf]
      exact hnk1d.hasDerivAt.mul (hκd.hasDerivAt.add (hnk2d.hasDerivAt.const_mul (τ ^ 2)))
    rw [hK1d'.deriv, normKernel_one_zero heven, deriv_normKernel hκ2 1 0,
      normKernel_two_zero hκ2, hκ0]
    ring
  rw [hK1']
  ring

/-- Lemma `lem:property_G` (iii), exact value:
`G_i''(0) = 2 κ''(0) (s_a² (1 - τ²) + s_b² (κ''''(0) / κ''(0)² - τ⁻²))`. -/
theorem iteratedDeriv_two_approxCertFn_zero {κ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ)
    (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1) (hκ2 : iteratedDeriv 2 κ 0 < 0)
    {τ : ℝ} (hτ : τ ≠ 0) (sa sb : ℝ) :
    iteratedDeriv 2 (approxCertFn κ τ sa sb) 0 =
      2 * iteratedDeriv 2 κ 0 *
        (sa ^ 2 * (1 - τ ^ 2) +
          sb ^ 2 * (iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2)) := by
  have hκ2c : ContDiff ℝ 2 κ := hκ.of_le (by decide)
  have hnk1c : ContDiff ℝ 2 (normKernel κ 1) :=
    (contDiff_normKernel_le (m := 4) (j := 1) hκ (by decide)).of_le (by decide)
  have hnk2c : ContDiff ℝ 2 (normKernel κ 2) :=
    contDiff_normKernel_le (m := 4) (j := 2) hκ (by decide)
  have hK0c : ContDiffAt ℝ 2 (kernelK0 κ τ) 0 := by
    have hf : kernelK0 κ τ = fun x ↦ κ x ^ 2 + τ ^ 2 * normKernel κ 1 x ^ 2 :=
      funext (kernelK0_def κ τ)
    rw [hf]
    exact ((hκ2c.pow 2).add (contDiff_const.mul (hnk1c.pow 2))).contDiffAt
  have hK1c : ContDiffAt ℝ 2 (kernelK1 κ τ) 0 := by
    have hf : kernelK1 κ τ = fun x ↦ normKernel κ 1 x * (κ x + τ ^ 2 * normKernel κ 2 x) :=
      funext (kernelK1_def κ τ)
    rw [hf]
    exact (hnk1c.mul (hκ2c.add (contDiff_const.mul hnk2c))).contDiffAt
  have hK2c : ContDiffAt ℝ 2 (kernelK2 κ τ) 0 := by
    have hf : kernelK2 κ τ =
        fun x ↦ τ⁻¹ ^ 2 * (normKernel κ 1 x ^ 2 + τ ^ 2 * normKernel κ 2 x ^ 2) :=
      funext (kernelK2_def κ τ)
    rw [hf]
    exact (contDiff_const.mul ((hnk1c.pow 2).add (contDiff_const.mul (hnk2c.pow 2)))).contDiffAt
  have hfun : approxCertFn κ τ sa sb =
      fun x ↦ sa ^ 2 * kernelK0 κ τ x + sb ^ 2 * kernelK2 κ τ x -
        2 * sa * sb * τ⁻¹ * kernelK1 κ τ x :=
    funext (approxCertFn_eq_linear_comb hκ2c hκ2 hτ sa sb)
  rw [hfun, iteratedDeriv_fun_sub
      ((contDiffAt_const.mul hK0c).add (contDiffAt_const.mul hK2c))
      (contDiffAt_const.mul hK1c),
    iteratedDeriv_fun_add (contDiffAt_const.mul hK0c) (contDiffAt_const.mul hK2c),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_two_kernelK0_zero hκ heven hκ0 hκ2 τ,
    iteratedDeriv_two_kernelK1_zero heven τ,
    iteratedDeriv_two_kernelK2_zero hκ heven hκ2 hτ]
  ring

/-- Lemma `lem:property_G` (iii), nonpositivity on `[κ''(0)² / κ''''(0), 1]`. -/
theorem iteratedDeriv_two_approxCertFn_zero_nonpos {κ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ)
    (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1) (hκ2 : iteratedDeriv 2 κ 0 < 0)
    (hκ4 : 0 < iteratedDeriv 4 κ 0) {τ sa sb : ℝ} (hτ : 0 < τ)
    (hlo : iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0 ≤ τ ^ 2) (hhi : τ ^ 2 ≤ 1) :
    iteratedDeriv 2 (approxCertFn κ τ sa sb) 0 ≤ 0 := by
  rw [iteratedDeriv_two_approxCertFn_zero hκ heven hκ0 hκ2 (ne_of_gt hτ) sa sb]
  have h1 : 0 ≤ 1 - τ ^ 2 := sub_nonneg.mpr hhi
  have h2 : 0 ≤ iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2 := by
    have hk2sq : 0 < iteratedDeriv 2 κ 0 ^ 2 := sq_pos_of_neg hκ2
    have hτsq : 0 < τ ^ 2 := sq_pos_of_pos hτ
    have hmul : iteratedDeriv 2 κ 0 ^ 2 ≤ τ ^ 2 * iteratedDeriv 4 κ 0 :=
      (div_le_iff₀ hκ4).mp hlo
    rw [sub_nonneg, inv_pow, inv_le_iff_one_le_mul₀ hτsq, div_mul_eq_mul_div, le_div_iff₀ hk2sq]
    linarith
  have hsum : 0 ≤ sa ^ 2 * (1 - τ ^ 2) +
      sb ^ 2 * (iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2) :=
    add_nonneg (mul_nonneg (sq_nonneg sa) h1) (mul_nonneg (sq_nonneg sb) h2)
  nlinarith

/-- Lemma `lem:property_G` (iii), strict negativity on `(κ''(0)² / κ''''(0), 1)` when
`κ''(0)² < κ''''(0)` and `s_a² + s_b² = 1`. -/
theorem iteratedDeriv_two_approxCertFn_zero_neg {κ : ℝ → ℝ} (hκ : ContDiff ℝ 4 κ)
    (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1) (hκ2 : iteratedDeriv 2 κ 0 < 0)
    (hκ4 : 0 < iteratedDeriv 4 κ 0) {τ sa sb : ℝ} (hτ : 0 < τ)
    (hlo : iteratedDeriv 2 κ 0 ^ 2 / iteratedDeriv 4 κ 0 < τ ^ 2) (hhi : τ ^ 2 < 1)
    (hs : sa ^ 2 + sb ^ 2 = 1) :
    iteratedDeriv 2 (approxCertFn κ τ sa sb) 0 < 0 := by
  rw [iteratedDeriv_two_approxCertFn_zero hκ heven hκ0 hκ2 (ne_of_gt hτ) sa sb]
  have h1 : 0 < 1 - τ ^ 2 := sub_pos.mpr hhi
  have h2 : 0 < iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2 := by
    have hk2sq : 0 < iteratedDeriv 2 κ 0 ^ 2 := sq_pos_of_neg hκ2
    have hτsq : 0 < τ ^ 2 := sq_pos_of_pos hτ
    have hmul : iteratedDeriv 2 κ 0 ^ 2 < τ ^ 2 * iteratedDeriv 4 κ 0 :=
      (div_lt_iff₀ hκ4).mp hlo
    rw [sub_pos, inv_pow, inv_lt_iff_one_lt_mul₀ hτsq, div_mul_eq_mul_div, lt_div_iff₀ hk2sq]
    linarith
  have hmin : min (1 - τ ^ 2) (iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2) ≤
      sa ^ 2 * (1 - τ ^ 2) +
        sb ^ 2 * (iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2) := by
    have hm1 := min_le_left (1 - τ ^ 2)
      (iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2)
    have hm2 := min_le_right (1 - τ ^ 2)
      (iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2)
    nlinarith [sq_nonneg sa, sq_nonneg sb]
  have hpos : 0 < sa ^ 2 * (1 - τ ^ 2) +
      sb ^ 2 * (iteratedDeriv 4 κ 0 / iteratedDeriv 2 κ 0 ^ 2 - τ⁻¹ ^ 2) :=
    lt_of_lt_of_le (lt_min h1 h2) hmin
  nlinarith

end KernelFunctionsAndPropertyG

end

end Papers.arxiv_2311_09928
