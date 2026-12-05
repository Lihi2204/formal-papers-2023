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

public import Papers.arxiv_2311_09928.GroupLassoWoodbury
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Discretized Dual Certificate Calculus, Perturbation Bounds, and Stability

Derivative formulas for the continuous dual certificate `f(x) = ‖γ̄(x) p‖²`, perturbation bounds
in terms of the kernel conditioning constants `B_0, B_1, B_2`, the dual-variable Lipschitz bound
for solutions of the restricted group-Lasso KKT equations, quantitative off-support strict
certificate preservation, and uniqueness of the resulting group-Lasso minimizer under `(N)`.

## Main declarations

- `discretizedBlockDerivOp`: derivative block operators `γ^{(j)}(x)` whose adjoints realize
  `γ̄^{(j)}(x) : H →L[ℝ] ℝ^q`.
- `contDiff_two_dualCertificateFn`, `hasDerivAt_dualCertificateFn`, `deriv_dualCertificateFn`,
  `hasDerivAt_deriv_dualCertificateFn`, `iteratedDeriv_two_dualCertificateFn`: `C²` regularity
  and exact first and second derivatives of `dualCertificateFn γ p`.
- `abs_dualCertificateFn_sub_le`, `abs_deriv_dualCertificateFn_sub_le`,
  `abs_iteratedDeriv_two_dualCertificateFn_sub_le` (and `*_of_norm_le_one` variants): quantitative
  certificate perturbation bounds under `B_0, B_1, B_2`.
- `norm_groupSignOn_sub_le`, `groupOpRestrict_comp_moorePenrose_gramRestrict`,
  `groupOpRestrict_adjoint_dual_of_kktMap_eq_zero`, `norm_dual_sub_preCertificate_le`,
  `norm_dual_sub_preCertificate_le_of_lip`: dual-variable Lipschitz estimate around `p_0`.
- `eq_of_isGroupLassoMinimizer_of_strict_dual`, `dualCertificateFn_lt_one_off_support`,
  `isGroupLassoMinimizer_of_kktMap_eq_zero_of_cert_lt_one`, `discretized_certificate_stability`,
  `discretized_certificate_stability_of_lip`: off-support certificate preservation, global
  optimality, support recovery, and uniqueness under `(N)`.

## Source correspondence

- `arXiv:2311.09928`, Section 4 (`sections/sparsitency-discretized.tex`): Lemma `lem:lipschitz_p`
  and the certificate perturbation core of Proposition `thm:stability1` (with the corrected
  derivative factor `2`, the corrected `B_2` cross-term `‖γ̄(x)^* γ̄^{(2)}(x)‖ + ‖γ̄^{(1)}(x)‖²`,
  and `min` in place of `max` in the perturbation radius; see
  `Papers/arxiv-2311.09928/README.md#formalization-notes`).
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace

public section

/-! ### Derivative Block Operators `γ^{(j)}(x)` -/

section DiscretizedBlockDeriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Derivative block operator `γ^{(j)}(x) : ℝ^q →L[ℝ] H` sending
`v ↦ ∑ k, v_k • iteratedDeriv j (γ k) x`. Its adjoint realizes `γ̄^{(j)}(x) : H →L[ℝ] ℝ^q`. -/
noncomputable def discretizedBlockDerivOp {q : ℕ} (γ : Fin q → ℝ → H) (j : ℕ) (x : ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] H :=
  discretizedBlockOp (fun k ↦ iteratedDeriv j (γ k)) x

lemma discretizedBlockDerivOp_def {q : ℕ} (γ : Fin q → ℝ → H) (j : ℕ) (x : ℝ) :
    discretizedBlockDerivOp γ j x = discretizedBlockOp (fun k ↦ iteratedDeriv j (γ k)) x := by
  rfl

@[simp]
lemma discretizedBlockDerivOp_apply {q : ℕ} (γ : Fin q → ℝ → H) (j : ℕ) (x : ℝ)
    (v : EuclideanSpace ℝ (Fin q)) :
    discretizedBlockDerivOp γ j x v = ∑ k : Fin q, v k • iteratedDeriv j (γ k) x :=
  discretizedBlockOp_apply (fun k ↦ iteratedDeriv j (γ k)) x v

@[simp]
lemma discretizedBlockDerivOp_zero {q : ℕ} (γ : Fin q → ℝ → H) (x : ℝ) :
    discretizedBlockDerivOp γ 0 x = discretizedBlockOp γ x := by
  apply ContinuousLinearMap.ext; intro v
  simp only [discretizedBlockDerivOp_apply, discretizedBlockOp_apply, iteratedDeriv_zero]

/-- Adjoint of `discretizedBlockDerivOp γ j x` evaluates
`p ↦ (⟪iteratedDeriv j (γ k) x, p⟫)_{k=1}^q`. -/
@[simp]
theorem discretizedBlockDerivOp_adjoint_apply [CompleteSpace H] {q : ℕ} (γ : Fin q → ℝ → H)
    (j : ℕ) (x : ℝ) (p : H) (k : Fin q) :
    (discretizedBlockDerivOp γ j x).adjoint p k = ⟪iteratedDeriv j (γ k) x, p⟫ :=
  discretizedBlockOp_adjoint_apply (fun k ↦ iteratedDeriv j (γ k)) x p k

end DiscretizedBlockDeriv

/-! ### Exact First and Second Derivatives of `dualCertificateFn` -/

section DualCertificateCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma hasDerivAt_inner_atom {f : ℝ → H} (hf : Differentiable ℝ f) (p : H) (x : ℝ) :
    HasDerivAt (fun t ↦ ⟪f t, p⟫) ⟪deriv f x, p⟫ x := by
  have h1 : HasDerivAt (fun t ↦ (innerSL ℝ p) (f t)) ((innerSL ℝ p) (deriv f x)) x :=
    (innerSL ℝ p).hasFDerivAt.comp_hasDerivAt x (hf x).hasDerivAt
  have hfun : (fun t ↦ (innerSL ℝ p) (f t)) = fun t ↦ ⟪f t, p⟫ := by
    funext t; rw [innerSL_apply_apply, real_inner_comm]
  rw [hfun, innerSL_apply_apply, real_inner_comm] at h1
  exact h1

/-- If each atom `γ_k : ℝ → H` is `C²`, then `dualCertificateFn γ p` is `C²`. -/
theorem contDiff_two_dualCertificateFn {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) (p : H) :
    ContDiff ℝ 2 (dualCertificateFn γ p) := by
  have hEq : dualCertificateFn γ p = fun x ↦ ∑ k : Fin q, (innerSL ℝ p (γ k x)) ^ 2 := by
    funext x; rw [dualCertificateFn_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [innerSL_apply_apply, real_inner_comm]
  rw [hEq]
  exact ContDiff.sum fun k _ ↦ ((innerSL ℝ p).contDiff.comp (hγ k)).pow 2

/-- Exact first derivative (as `HasDerivAt`) of `dualCertificateFn γ p`. -/
theorem hasDerivAt_dualCertificateFn {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) (p : H) (x : ℝ) :
    HasDerivAt (dualCertificateFn γ p)
      (2 * ⟪(discretizedBlockOp γ x).adjoint p,
        (discretizedBlockDerivOp γ 1 x).adjoint p⟫) x := by
  have hEq : dualCertificateFn γ p = fun t ↦ ∑ k : Fin q, ⟪γ k t, p⟫ ^ 2 :=
    funext fun t ↦ dualCertificateFn_eq_sum γ p t
  rw [hEq]
  have hterm : ∀ k : Fin q, HasDerivAt (fun t ↦ ⟪γ k t, p⟫ ^ 2)
      (2 * ⟪γ k x, p⟫ * ⟪iteratedDeriv 1 (γ k) x, p⟫) x := fun k ↦ by
    have h1 := (hasDerivAt_inner_atom ((hγ k).differentiable (by norm_num)) p x).pow 2
    convert h1 using 1; rw [iteratedDeriv_one]; ring
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ hterm k) using 1
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [discretizedBlockOp_adjoint_apply, discretizedBlockDerivOp_adjoint_apply,
    RCLike.inner_apply, conj_trivial]; ring

/-- Exact first derivative formula: `f'(x) = 2 ⟪γ̄(x) p, γ̄^{(1)}(x) p⟫`. -/
theorem deriv_dualCertificateFn {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) (p : H) (x : ℝ) :
    deriv (dualCertificateFn γ p) x =
      2 * ⟪(discretizedBlockOp γ x).adjoint p, (discretizedBlockDerivOp γ 1 x).adjoint p⟫ :=
  (hasDerivAt_dualCertificateFn hγ p x).deriv

/-- Exact second derivative (as `HasDerivAt` of `deriv`) of `dualCertificateFn γ p`. -/
theorem hasDerivAt_deriv_dualCertificateFn {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) (p : H) (x : ℝ) :
    HasDerivAt (deriv (dualCertificateFn γ p))
      (2 * (⟪(discretizedBlockOp γ x).adjoint p, (discretizedBlockDerivOp γ 2 x).adjoint p⟫ +
        ‖(discretizedBlockDerivOp γ 1 x).adjoint p‖ ^ 2)) x := by
  have hEq : deriv (dualCertificateFn γ p) =
      fun t ↦ ∑ k : Fin q, 2 * (⟪γ k t, p⟫ * ⟪deriv (γ k) t, p⟫) := by
    funext t; rw [deriv_dualCertificateFn hγ p t, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [discretizedBlockOp_adjoint_apply, discretizedBlockDerivOp_adjoint_apply,
      iteratedDeriv_one, RCLike.inner_apply, conj_trivial]; ring
  rw [hEq]
  have hterm : ∀ k : Fin q,
      HasDerivAt (fun t ↦ 2 * (⟪γ k t, p⟫ * ⟪deriv (γ k) t, p⟫))
        (2 * (⟪γ k x, p⟫ * ⟪iteratedDeriv 2 (γ k) x, p⟫ +
          ⟪iteratedDeriv 1 (γ k) x, p⟫ ^ 2)) x := fun k ↦ by
    have hdiff0 : Differentiable ℝ (γ k) := (hγ k).differentiable (by norm_num)
    have hcd1 : ContDiff ℝ 1 (deriv (γ k)) := (contDiff_succ_iff_deriv.mp (hγ k)).2.2
    have hdiff1 : Differentiable ℝ (deriv (γ k)) := hcd1.differentiable (by norm_num)
    have hmul := ((hasDerivAt_inner_atom hdiff0 p x).mul
      (hasDerivAt_inner_atom hdiff1 p x)).const_mul (2 : ℝ)
    convert hmul using 1
    rw [iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]; ring
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ hterm k) using 1
  have hnorm_sq : ‖(discretizedBlockDerivOp γ 1 x).adjoint p‖ ^ 2 =
      ∑ k : Fin q, ⟪iteratedDeriv 1 (γ k) x, p⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [discretizedBlockDerivOp_adjoint_apply, RCLike.inner_apply, conj_trivial, sq]
  rw [hnorm_sq, PiLp.inner_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [discretizedBlockOp_adjoint_apply, discretizedBlockDerivOp_adjoint_apply,
    RCLike.inner_apply, conj_trivial]; ring

/-- Exact second derivative formula:
`f''(x) = 2 (⟪γ̄(x) p, γ̄^{(2)}(x) p⟫ + ‖γ̄^{(1)}(x) p‖²)`. -/
theorem iteratedDeriv_two_dualCertificateFn {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) (p : H) (x : ℝ) :
    iteratedDeriv 2 (dualCertificateFn γ p) x =
      2 * (⟪(discretizedBlockOp γ x).adjoint p, (discretizedBlockDerivOp γ 2 x).adjoint p⟫ +
        ‖(discretizedBlockDerivOp γ 1 x).adjoint p‖ ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_dualCertificateFn hγ p x).deriv

end DualCertificateCalculus

/-! ### Kernel Conditioning and Certificate Perturbation Bounds -/

section CertificatePerturbationBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma abs_inner_clm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A B : H →L[ℝ] E) (p p₀ : H) :
    |⟪A p, B p⟫ - ⟪A p₀, B p₀⟫| ≤
      ‖A.adjoint.comp B‖ * (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ := by
  set d : H := p - p₀
  have hp : p = p₀ + d := by simp [d]
  have hexpand : ⟪A p, B p⟫ - ⟪A p₀, B p₀⟫ = ⟪A d, B d⟫ + ⟪A d, B p₀⟫ + ⟪A p₀, B d⟫ := by
    conv_lhs => rw [hp]
    rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right]; ring
  have hbilin : ∀ u v : H, |⟪A u, B v⟫| ≤ ‖A.adjoint.comp B‖ * ‖u‖ * ‖v‖ := fun u v ↦ by
    rw [show ⟪A u, B v⟫ = ⟪u, (A.adjoint.comp B) v⟫ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]]
    calc
      |⟪u, (A.adjoint.comp B) v⟫| ≤ ‖u‖ * ‖(A.adjoint.comp B) v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖A.adjoint.comp B‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((A.adjoint.comp B).le_opNorm v) (norm_nonneg u)
      _ = ‖A.adjoint.comp B‖ * ‖u‖ * ‖v‖ := by ring
  rw [hexpand]
  calc
    |⟪A d, B d⟫ + ⟪A d, B p₀⟫ + ⟪A p₀, B d⟫|
        ≤ |⟪A d, B d⟫ + ⟪A d, B p₀⟫| + |⟪A p₀, B d⟫| := abs_add_le _ _
    _ ≤ |⟪A d, B d⟫| + |⟪A d, B p₀⟫| + |⟪A p₀, B d⟫| := by
      linarith [abs_add_le ⟪A d, B d⟫ ⟪A d, B p₀⟫]
    _ ≤ ‖A.adjoint.comp B‖ * ‖d‖ * ‖d‖ + ‖A.adjoint.comp B‖ * ‖d‖ * ‖p₀‖ +
          ‖A.adjoint.comp B‖ * ‖p₀‖ * ‖d‖ := by linarith [hbilin d d, hbilin d p₀, hbilin p₀ d]
    _ = ‖A.adjoint.comp B‖ * (2 * ‖p₀‖ + ‖d‖) * ‖d‖ := by ring

private lemma abs_norm_sq_clm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : H →L[ℝ] E) (p p₀ : H) :
    |‖A p‖ ^ 2 - ‖A p₀‖ ^ 2| ≤ ‖A‖ ^ 2 * (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ := by
  have h1 := abs_inner_clm_sub_le A A p p₀
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have hnorm : ‖A.adjoint.comp A‖ ≤ ‖A‖ ^ 2 := by
    calc
      ‖A.adjoint.comp A‖ ≤ ‖A.adjoint‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖A‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, sq]
  have hnonneg : 0 ≤ (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ := by positivity
  calc
    |‖A p‖ ^ 2 - ‖A p₀‖ ^ 2| ≤ ‖A.adjoint.comp A‖ * ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖) := by
      linarith
    _ ≤ ‖A‖ ^ 2 * ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖) := mul_le_mul_of_nonneg_right hnorm hnonneg
    _ = ‖A‖ ^ 2 * (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ := by ring

/-- Pointwise `0`-th order certificate perturbation bound:
`|f_p(x) - f_{p₀}(x)| ≤ B₀ (2‖p₀‖ + ‖p - p₀‖) ‖p - p₀‖`. -/
theorem abs_dualCertificateFn_sub_le {q : ℕ} {γ : Fin q → ℝ → H} {x B₀ : ℝ}
    (hB₀ : ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ B₀) (p p₀ : H) :
    |dualCertificateFn γ p x - dualCertificateFn γ p₀ x| ≤
      B₀ * (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ := by
  rw [dualCertificateFn_def, dualCertificateFn_def]
  have h1 := abs_norm_sq_clm_sub_le (discretizedBlockOp γ x).adjoint p p₀
  have hnonneg : 0 ≤ (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ := by positivity
  calc
    |‖(discretizedBlockOp γ x).adjoint p‖ ^ 2 - ‖(discretizedBlockOp γ x).adjoint p₀‖ ^ 2|
        ≤ ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 * ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖) := by
      linarith
    _ ≤ B₀ * ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖) := mul_le_mul_of_nonneg_right hB₀ hnonneg
    _ = B₀ * (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ := by ring

/-- Pointwise `0`-th order certificate perturbation bound for `‖p - p₀‖ ≤ 1`. -/
theorem abs_dualCertificateFn_sub_le_of_norm_le_one {q : ℕ} {γ : Fin q → ℝ → H} {x B₀ : ℝ}
    (hB₀ : ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ B₀) {p p₀ : H} (hp : ‖p - p₀‖ ≤ 1) :
    |dualCertificateFn γ p x - dualCertificateFn γ p₀ x| ≤
      B₀ * (1 + 2 * ‖p₀‖) * ‖p - p₀‖ := by
  have hB₀_nonneg : 0 ≤ B₀ := le_trans (sq_nonneg _) hB₀
  calc
    |dualCertificateFn γ p x - dualCertificateFn γ p₀ x|
        ≤ B₀ * (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ := abs_dualCertificateFn_sub_le hB₀ p p₀
    _ ≤ B₀ * (1 + 2 * ‖p₀‖) * ‖p - p₀‖ := by
      have h1 : 2 * ‖p₀‖ + ‖p - p₀‖ ≤ 1 + 2 * ‖p₀‖ := by linarith
      gcongr

/-- Pointwise `1`-st order certificate perturbation bound:
`|f_p'(x) - f_{p₀}'(x)| ≤ 2 B₁ (2‖p₀‖ + ‖p - p₀‖) ‖p - p₀‖`. -/
theorem abs_deriv_dualCertificateFn_sub_le {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) {x B₁ : ℝ}
    (hB₁ : ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 1 x).adjoint‖ ≤ B₁)
    (p p₀ : H) :
    |deriv (dualCertificateFn γ p) x - deriv (dualCertificateFn γ p₀) x| ≤
      2 * B₁ * (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ := by
  rw [deriv_dualCertificateFn hγ p x, deriv_dualCertificateFn hγ p₀ x, ← mul_sub, abs_mul,
    abs_of_pos two_pos]
  have h1 := abs_inner_clm_sub_le (discretizedBlockOp γ x).adjoint
    (discretizedBlockDerivOp γ 1 x).adjoint p p₀
  rw [ContinuousLinearMap.adjoint_adjoint] at h1
  have hnonneg : 0 ≤ (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ := by positivity
  have h2 : |⟪(discretizedBlockOp γ x).adjoint p, (discretizedBlockDerivOp γ 1 x).adjoint p⟫ -
        ⟪(discretizedBlockOp γ x).adjoint p₀, (discretizedBlockDerivOp γ 1 x).adjoint p₀⟫| ≤
      B₁ * ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖) :=
    le_trans (by linarith) (mul_le_mul_of_nonneg_right hB₁ hnonneg)
  linarith

/-- Pointwise `1`-st order certificate perturbation bound for `‖p - p₀‖ ≤ 1`. -/
theorem abs_deriv_dualCertificateFn_sub_le_of_norm_le_one {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) {x B₁ : ℝ}
    (hB₁ : ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 1 x).adjoint‖ ≤ B₁)
    {p p₀ : H} (hp : ‖p - p₀‖ ≤ 1) :
    |deriv (dualCertificateFn γ p) x - deriv (dualCertificateFn γ p₀) x| ≤
      2 * B₁ * (1 + 2 * ‖p₀‖) * ‖p - p₀‖ := by
  have hB₁_nonneg : 0 ≤ B₁ := le_trans (norm_nonneg _) hB₁
  calc
    |deriv (dualCertificateFn γ p) x - deriv (dualCertificateFn γ p₀) x|
        ≤ 2 * B₁ * (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ :=
      abs_deriv_dualCertificateFn_sub_le hγ hB₁ p p₀
    _ ≤ 2 * B₁ * (1 + 2 * ‖p₀‖) * ‖p - p₀‖ := by
      have h1 : 2 * ‖p₀‖ + ‖p - p₀‖ ≤ 1 + 2 * ‖p₀‖ := by linarith
      gcongr

/-- Pointwise `2`-nd order certificate perturbation bound:
`|f_p''(x) - f_{p₀}''(x)| ≤ 2 B₂ (2‖p₀‖ + ‖p - p₀‖) ‖p - p₀‖`. -/
theorem abs_iteratedDeriv_two_dualCertificateFn_sub_le {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) {x B₂ : ℝ}
    (hB₂ : ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 2 x).adjoint‖ +
      ‖(discretizedBlockDerivOp γ 1 x).adjoint‖ ^ 2 ≤ B₂)
    (p p₀ : H) :
    |iteratedDeriv 2 (dualCertificateFn γ p) x -
        iteratedDeriv 2 (dualCertificateFn γ p₀) x| ≤
      2 * B₂ * (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ := by
  rw [iteratedDeriv_two_dualCertificateFn hγ p x, iteratedDeriv_two_dualCertificateFn hγ p₀ x,
    ← mul_sub, abs_mul, abs_of_pos two_pos]
  have h1 := abs_inner_clm_sub_le (discretizedBlockOp γ x).adjoint
    (discretizedBlockDerivOp γ 2 x).adjoint p p₀
  rw [ContinuousLinearMap.adjoint_adjoint] at h1
  have h2 := abs_norm_sq_clm_sub_le (discretizedBlockDerivOp γ 1 x).adjoint p p₀
  have hnonneg : 0 ≤ (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ := by positivity
  have hsplit :
      (⟪(discretizedBlockOp γ x).adjoint p, (discretizedBlockDerivOp γ 2 x).adjoint p⟫ +
        ‖(discretizedBlockDerivOp γ 1 x).adjoint p‖ ^ 2) -
      (⟪(discretizedBlockOp γ x).adjoint p₀, (discretizedBlockDerivOp γ 2 x).adjoint p₀⟫ +
        ‖(discretizedBlockDerivOp γ 1 x).adjoint p₀‖ ^ 2) =
      (⟪(discretizedBlockOp γ x).adjoint p, (discretizedBlockDerivOp γ 2 x).adjoint p⟫ -
        ⟪(discretizedBlockOp γ x).adjoint p₀, (discretizedBlockDerivOp γ 2 x).adjoint p₀⟫) +
      (‖(discretizedBlockDerivOp γ 1 x).adjoint p‖ ^ 2 -
        ‖(discretizedBlockDerivOp γ 1 x).adjoint p₀‖ ^ 2) := by ring
  rw [hsplit]
  have hsum :
      |(⟪(discretizedBlockOp γ x).adjoint p, (discretizedBlockDerivOp γ 2 x).adjoint p⟫ -
          ⟪(discretizedBlockOp γ x).adjoint p₀, (discretizedBlockDerivOp γ 2 x).adjoint p₀⟫) +
        (‖(discretizedBlockDerivOp γ 1 x).adjoint p‖ ^ 2 -
          ‖(discretizedBlockDerivOp γ 1 x).adjoint p₀‖ ^ 2)| ≤
      B₂ * ((2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖) :=
    le_trans (abs_add_le _ _)
      (le_trans (by linarith) (mul_le_mul_of_nonneg_right hB₂ hnonneg))
  linarith

/-- Pointwise `2`-nd order certificate perturbation bound for `‖p - p₀‖ ≤ 1`. -/
theorem abs_iteratedDeriv_two_dualCertificateFn_sub_le_of_norm_le_one {q : ℕ}
    {γ : Fin q → ℝ → H} (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) {x B₂ : ℝ}
    (hB₂ : ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 2 x).adjoint‖ +
      ‖(discretizedBlockDerivOp γ 1 x).adjoint‖ ^ 2 ≤ B₂)
    {p p₀ : H} (hp : ‖p - p₀‖ ≤ 1) :
    |iteratedDeriv 2 (dualCertificateFn γ p) x -
        iteratedDeriv 2 (dualCertificateFn γ p₀) x| ≤
      2 * B₂ * (1 + 2 * ‖p₀‖) * ‖p - p₀‖ := by
  have hB₂_nonneg : 0 ≤ B₂ := le_trans (add_nonneg (norm_nonneg _) (sq_nonneg _)) hB₂
  calc
    |iteratedDeriv 2 (dualCertificateFn γ p) x -
        iteratedDeriv 2 (dualCertificateFn γ p₀) x|
        ≤ 2 * B₂ * (2 * ‖p₀‖ + ‖p - p₀‖) * ‖p - p₀‖ :=
      abs_iteratedDeriv_two_dualCertificateFn_sub_le hγ hB₂ p p₀
    _ ≤ 2 * B₂ * (1 + 2 * ‖p₀‖) * ‖p - p₀‖ := by
      have h1 : 2 * ‖p₀‖ + ‖p - p₀‖ ≤ 1 + 2 * ‖p₀‖ := by linarith
      gcongr

end CertificatePerturbationBounds

/-! ### Dual-Variable Lipschitz Estimate Around `p_0` -/

section DualLipschitz

variable {ι : Type*} {n : ι → ℕ}

/-- Blockwise Lipschitz bound for `groupSignOn`: if `z i ≠ 0` and `m ≤ ‖z' i‖` for every `i ∈ I`
with `m > 0`, then `‖groupSignOn z - groupSignOn z'‖ ≤ (2 / m) * ‖z - z'‖`. -/
theorem norm_groupSignOn_sub_le {I : Finset ι} {z z' : GroupSubspace n I} {m : ℝ}
    (hm : 0 < m) (hz : ∀ i : I, z i ≠ 0) (hz' : ∀ i : I, m ≤ ‖z' i‖) :
    ‖groupSignOn z - groupSignOn z'‖ ≤ (2 / m) * ‖z - z'‖ := by
  have hblock : ∀ i : I, ‖groupSignOn z i - groupSignOn z' i‖ ≤ (2 / m) * ‖z i - z' i‖ := by
    intro i
    have ha_pos : 0 < ‖z i‖ := norm_pos_iff.mpr (hz i)
    have hb_pos : 0 < ‖z' i‖ := lt_of_lt_of_le hm (hz' i)
    have hdecomp : groupSignOn z i - groupSignOn z' i =
        (‖z' i‖)⁻¹ • (z i - z' i) + ((‖z i‖)⁻¹ - (‖z' i‖)⁻¹) • z i := by
      simp only [groupSignOn_apply, smul_sub, sub_smul]; abel
    rw [hdecomp]
    have hstep1 : ‖(‖z' i‖)⁻¹ • (z i - z' i) + ((‖z i‖)⁻¹ - (‖z' i‖)⁻¹) • z i‖ ≤
        (2 / ‖z' i‖) * ‖z i - z' i‖ := by
      calc
        _ ≤ ‖(‖z' i‖)⁻¹ • (z i - z' i)‖ + ‖((‖z i‖)⁻¹ - (‖z' i‖)⁻¹) • z i‖ := norm_add_le _ _
        _ = (‖z' i‖)⁻¹ * ‖z i - z' i‖ + |(‖z i‖)⁻¹ - (‖z' i‖)⁻¹| * ‖z i‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            Real.norm_eq_abs]
        _ ≤ (‖z' i‖)⁻¹ * ‖z i - z' i‖ + (‖z' i‖)⁻¹ * ‖z i - z' i‖ := by
          have habs : |(‖z i‖)⁻¹ - (‖z' i‖)⁻¹| * ‖z i‖ = |‖z' i‖ - ‖z i‖| * (‖z' i‖)⁻¹ := by
            have hfrac : (‖z i‖)⁻¹ - (‖z' i‖)⁻¹ = (‖z' i‖ - ‖z i‖) / (‖z i‖ * ‖z' i‖) := by
              field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
            rw [hfrac, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
            field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
          rw [habs]
          have hrev : |‖z' i‖ - ‖z i‖| ≤ ‖z i - z' i‖ := by
            rw [norm_sub_rev]; exact abs_norm_sub_norm_le (z' i) (z i)
          nlinarith [inv_pos.mpr hb_pos]
        _ = (2 / ‖z' i‖) * ‖z i - z' i‖ := by ring
    exact le_trans hstep1 (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hm (hz' i)) (norm_nonneg _))
  have hsq : ‖groupSignOn z - groupSignOn z'‖ ^ 2 ≤ ((2 / m) * ‖z - z'‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    calc
      ∑ i : I, ⟪(groupSignOn z - groupSignOn z') i, (groupSignOn z - groupSignOn z') i⟫
          = ∑ i : I, ‖groupSignOn z i - groupSignOn z' i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, real_inner_self_eq_norm_sq]
      _ ≤ ∑ i : I, ((2 / m) * ‖z i - z' i‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hblock i) 2
      _ = (2 / m) ^ 2 * ∑ i : I, ‖z i - z' i‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((2 / m) * ‖z - z'‖) ^ 2 := by
        have hnorm : ∑ i : I, ‖z i - z' i‖ ^ 2 = ‖z - z'‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, real_inner_self_eq_norm_sq]
        rw [hnorm]; ring
  exact le_of_sq_le_sq hsq (by positivity)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Moore–Penrose identity `Γ_I (Γ_I^* Γ_I)^† = (Γ_I^†)^*`. -/
theorem groupOpRestrict_comp_moorePenrose_gramRestrict
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι) :
    (groupOpRestrict Γ I).comp
        ((gramRestrict Γ I).moorePenrose (gramRestrict_isClosed_range Γ I)) =
      ((groupOpRestrict Γ I).moorePenrose (groupOpRestrict_isClosed_range Γ I)).adjoint := by
  set A := groupOpRestrict Γ I
  set U := gramRestrict Γ I
  have hA : IsClosed (A.range : Set H) := groupOpRestrict_isClosed_range Γ I
  have hU : IsClosed (U.range : Set (GroupSubspace n I)) := gramRestrict_isClosed_range Γ I
  have hU_adj : U.adjoint = U := by
    rw [show U = A.adjoint.comp A from gramRestrict_def Γ I, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  apply ContinuousLinearMap.ext; intro v; apply ext_inner_right ℝ; intro y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have horthA : y - A (A.moorePenrose hA y) ∈ A.rangeᗮ := by
    rw [A.apply_moorePenrose_eq_starProjection hA y]
    exact Submodule.sub_starProjection_mem_orthogonal y
  have hstep1 :
      ⟪A (U.moorePenrose hU v), y⟫ = ⟪A (U.moorePenrose hU v), A (A.moorePenrose hA y)⟫ := by
    have h0 : ⟪A (U.moorePenrose hU v), y - A (A.moorePenrose hA y)⟫ = 0 :=
      horthA (A (U.moorePenrose hU v)) ⟨U.moorePenrose hU v, rfl⟩
    rw [inner_sub_right] at h0; linarith
  have hstep2 : ⟪A (U.moorePenrose hU v), A (A.moorePenrose hA y)⟫ =
      ⟪U (U.moorePenrose hU v), A.moorePenrose hA y⟫ := by
    calc
      ⟪A (U.moorePenrose hU v), A (A.moorePenrose hA y)⟫
          = ⟪U.moorePenrose hU v, A.adjoint (A (A.moorePenrose hA y))⟫ :=
        (ContinuousLinearMap.adjoint_inner_right A _ _).symm
      _ = ⟪U.moorePenrose hU v, U (A.moorePenrose hA y)⟫ := by rw [gramRestrict_apply]
      _ = ⟪U.adjoint (U.moorePenrose hU v), A.moorePenrose hA y⟫ :=
        (ContinuousLinearMap.adjoint_inner_left U _ _).symm
      _ = ⟪U (U.moorePenrose hU v), A.moorePenrose hA y⟫ := by rw [hU_adj]
  have horthU : v - U (U.moorePenrose hU v) ∈ U.rangeᗮ := by
    rw [U.apply_moorePenrose_eq_starProjection hU v]
    exact Submodule.sub_starProjection_mem_orthogonal v
  have hkerA : v - U (U.moorePenrose hU v) ∈ A.ker := by
    have hinner0 : ⟪v - U (U.moorePenrose hU v), U (v - U (U.moorePenrose hU v))⟫ = 0 := by
      rw [real_inner_comm]
      exact horthU (U (v - U (U.moorePenrose hU v))) ⟨v - U (U.moorePenrose hU v), rfl⟩
    have hnorm0 : ‖A (v - U (U.moorePenrose hU v))‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
        ← gramRestrict_apply]
      exact hinner0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hstep3 : ⟪U (U.moorePenrose hU v), A.moorePenrose hA y⟫ = ⟪v, A.moorePenrose hA y⟫ := by
    have h0 : ⟪v - U (U.moorePenrose hU v), A.moorePenrose hA y⟫ = 0 :=
      (A.moorePenrose_apply_mem_ker_orthogonal hA y) (v - U (U.moorePenrose hU v)) hkerA
    rw [inner_sub_left] at h0; linarith
  rw [hstep1, hstep2, hstep3]

/-- Orthogonal projection identity `Γ_I (Γ_I^* Γ_I)^† Γ_I^* p = P_{range(Γ_I)} p`. -/
theorem groupOpRestrict_moorePenrose_gramRestrict_adjoint_apply
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) (I : Finset ι) (p : H) :
    groupOpRestrict Γ I
        ((gramRestrict Γ I).moorePenrose (gramRestrict_isClosed_range Γ I)
          ((groupOpRestrict Γ I).adjoint p)) =
      (groupOpRestrict Γ I).range.starProjection p := by
  set A := groupOpRestrict Γ I
  have hA : IsClosed (A.range : Set H) := groupOpRestrict_isClosed_range Γ I
  have hcomp := congrArg (fun T : GroupSubspace n I →L[ℝ] H ↦ T (A.adjoint p))
    (groupOpRestrict_comp_moorePenrose_gramRestrict Γ I)
  simp only [ContinuousLinearMap.comp_apply] at hcomp
  rw [hcomp]
  apply ext_inner_right ℝ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    A.apply_moorePenrose_eq_starProjection hA y]
  have h1 : ⟪p - A.range.starProjection p, A.range.starProjection y⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.sub_starProjection_mem_orthogonal p _
      (Submodule.starProjection_apply_mem A.range y)
  have h2 : ⟪A.range.starProjection p, y - A.range.starProjection y⟫ = 0 :=
    Submodule.sub_starProjection_mem_orthogonal y _
      (Submodule.starProjection_apply_mem A.range p)
  rw [inner_sub_left] at h1
  rw [inner_sub_right] at h2
  linarith

variable [Fintype ι]

omit [CompleteSpace H] in
private lemma groupOp_eq_groupOpRestrict_of_support_eq
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) :
    groupOp Γ zStar = groupOpRestrict Γ I (restrictToSupport I zStar) := by
  rw [← groupOp_extendByZero Γ I (restrictToSupport I zStar),
    extendByZero_restrictToSupport_of_support_subset hSupp.subset]

/-- If `kktMap Γ I zStar ((lam, w), z) = 0` with `0 < lam` and `groupSupport zStar = I`, then
the dual vector `p = λ⁻¹ (Γ z^* + w - Γ_I z)` satisfies `Γ_I^* p = sign(z)`. -/
theorem groupOpRestrict_adjoint_dual_of_kktMap_eq_zero
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) {lam : ℝ} (hlam : 0 < lam) {w : H} {z : GroupSubspace n I}
    (hkkt : kktMap Γ I zStar ((lam, w), z) = 0) :
    (groupOpRestrict Γ I).adjoint
        (lam⁻¹ • (groupOp Γ zStar + w - groupOpRestrict Γ I z)) =
      groupSignOn z := by
  rw [groupOp_eq_groupOpRestrict_of_support_eq Γ hSupp, map_smul, map_sub, map_add]
  have h0 := hkkt
  rw [kktMap_apply, gramRestrict_apply, gramRestrict_apply] at h0
  have h1 : (groupOpRestrict Γ I).adjoint (groupOpRestrict Γ I (restrictToSupport I zStar)) +
      (groupOpRestrict Γ I).adjoint w - (groupOpRestrict Γ I).adjoint (groupOpRestrict Γ I z) =
      lam • groupSignOn z := by
    ext i k
    have hk := congrArg (fun v : GroupSubspace n I ↦ v i k) h0
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul] at hk ⊢
    linarith
  rw [h1, smul_smul, inv_mul_cancel₀ (ne_of_gt hlam), one_smul]

/-- Dual-variable Lipschitz bound around the precertificate `p_0` (`lem:lipschitz_p`, part 1):
`‖p_{λ,w} - p_0‖ ≤ ‖w‖ / λ + (2 ‖Γ_I^†‖ / m) ‖z - z^*_I‖`. -/
theorem norm_dual_sub_preCertificate_le
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) {lam m : ℝ} (hlam : 0 < lam) (hm : 0 < m)
    {w : H} {z : GroupSubspace n I}
    (hkkt : kktMap Γ I zStar ((lam, w), z) = 0)
    (hz : ∀ i : I, z i ≠ 0) (hzStar : ∀ i : I, m ≤ ‖zStar i.1‖) :
    ‖lam⁻¹ • (groupOp Γ zStar + w - groupOpRestrict Γ I z) - preCertificate Γ I zStar‖ ≤
      ‖w‖ / lam +
        (2 * ‖(groupOpRestrict Γ I).moorePenrose (groupOpRestrict_isClosed_range Γ I)‖ / m) *
          ‖z - restrictToSupport I zStar‖ := by
  set A := groupOpRestrict Γ I
  set U := gramRestrict Γ I
  set P := A.range.starProjection
  set p : H := lam⁻¹ • (groupOp Γ zStar + w - A z)
  set p₀ : H := preCertificate Γ I zStar
  have hadj_p : A.adjoint p = groupSignOn z :=
    groupOpRestrict_adjoint_dual_of_kktMap_eq_zero Γ hSupp hlam hkkt
  have hPp : P p = A (U.moorePenrose (gramRestrict_isClosed_range Γ I) (groupSignOn z)) := by
    rw [← hadj_p]; exact (groupOpRestrict_moorePenrose_gramRestrict_adjoint_apply Γ I p).symm
  have hrange_diff : groupOp Γ zStar - A z ∈ A.range := by
    rw [groupOp_eq_groupOpRestrict_of_support_eq Γ hSupp, ← map_sub]
    exact ⟨restrictToSupport I zStar - z, rfl⟩
  have hP_diff : P (groupOp Γ zStar - A z) = groupOp Γ zStar - A z :=
    Submodule.starProjection_eq_self_iff.mpr hrange_diff
  have hp_perp : p - P p = lam⁻¹ • (w - P w) := by
    have hp_eq : p = lam⁻¹ • (groupOp Γ zStar - A z) + lam⁻¹ • w := by
      simp only [p, ← smul_add]; congr 1; abel
    have hPp_eq : P p = lam⁻¹ • (groupOp Γ zStar - A z) + lam⁻¹ • P w := by
      rw [hp_eq, map_add, map_smul, map_smul, hP_diff]
    rw [hPp_eq, hp_eq, add_sub_add_left_eq_sub, smul_sub]
  have hdecomp : p - p₀ = lam⁻¹ • (w - P w) +
      (A.moorePenrose (groupOpRestrict_isClosed_range Γ I)).adjoint
        (groupSignOn z - groupSignOn (restrictToSupport I zStar)) := by
    have hcomp := congrArg
      (fun T : GroupSubspace n I →L[ℝ] H ↦
        T (groupSignOn z - groupSignOn (restrictToSupport I zStar)))
      (groupOpRestrict_comp_moorePenrose_gramRestrict Γ I)
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [← hcomp, map_sub, map_sub, ← hPp, ← preCertificate_def Γ I zStar, ← hp_perp]; abel
  have hw_perp : ‖w - P w‖ ≤ ‖w‖ := by
    have horth : ⟪P w, w - P w⟫ = 0 :=
      Submodule.sub_starProjection_mem_orthogonal w (P w) (Submodule.starProjection_apply_mem _ w)
    have hpyth : ‖w‖ ^ 2 = ‖P w‖ ^ 2 + ‖w - P w‖ ^ 2 := by
      conv_lhs => rw [show w = P w + (w - P w) by abel, norm_add_sq_real]
      rw [horth]; ring
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖P w‖]) (norm_nonneg w)
  have hterm1 : ‖lam⁻¹ • (w - P w)‖ ≤ ‖w‖ / lam := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlam)), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hw_perp (le_of_lt hlam)
  have hsign : ‖groupSignOn z - groupSignOn (restrictToSupport I zStar)‖ ≤
      (2 / m) * ‖z - restrictToSupport I zStar‖ :=
    norm_groupSignOn_sub_le hm hz fun i ↦ by simpa only [restrictToSupport_apply] using hzStar i
  have hterm2 :
      ‖(A.moorePenrose (groupOpRestrict_isClosed_range Γ I)).adjoint
          (groupSignOn z - groupSignOn (restrictToSupport I zStar))‖ ≤
        (2 * ‖A.moorePenrose (groupOpRestrict_isClosed_range Γ I)‖ / m) *
          ‖z - restrictToSupport I zStar‖ := by
    calc
      _ ≤ ‖(A.moorePenrose (groupOpRestrict_isClosed_range Γ I)).adjoint‖ *
            ‖groupSignOn z - groupSignOn (restrictToSupport I zStar)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖A.moorePenrose (groupOpRestrict_isClosed_range Γ I)‖ *
            ‖groupSignOn z - groupSignOn (restrictToSupport I zStar)‖ := by
        rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖A.moorePenrose (groupOpRestrict_isClosed_range Γ I)‖ *
            ((2 / m) * ‖z - restrictToSupport I zStar‖) :=
        mul_le_mul_of_nonneg_left hsign (norm_nonneg _)
      _ = (2 * ‖A.moorePenrose (groupOpRestrict_isClosed_range Γ I)‖ / m) *
            ‖z - restrictToSupport I zStar‖ := by ring
  rw [hdecomp]
  exact le_trans (norm_add_le _ _) (add_le_add hterm1 hterm2)

/-- Corollary of `norm_dual_sub_preCertificate_le` when `‖z - z^*_I‖ ≤ C * λ`. -/
theorem norm_dual_sub_preCertificate_le_of_lip
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {I : Finset ι} {zStar : GroupSpace n}
    (hSupp : groupSupport zStar = I) {lam m C : ℝ} (hlam : 0 < lam) (hm : 0 < m)
    {w : H} {z : GroupSubspace n I}
    (hkkt : kktMap Γ I zStar ((lam, w), z) = 0)
    (hz : ∀ i : I, z i ≠ 0) (hzStar : ∀ i : I, m ≤ ‖zStar i.1‖)
    (hlip : ‖z - restrictToSupport I zStar‖ ≤ C * lam) :
    ‖lam⁻¹ • (groupOp Γ zStar + w - groupOpRestrict Γ I z) - preCertificate Γ I zStar‖ ≤
      ‖w‖ / lam +
        (2 * C * ‖(groupOpRestrict Γ I).moorePenrose (groupOpRestrict_isClosed_range Γ I)‖ /
          m) * lam := by
  have h1 := norm_dual_sub_preCertificate_le Γ hSupp hlam hm hkkt hz hzStar
  set L : ℝ := ‖(groupOpRestrict Γ I).moorePenrose (groupOpRestrict_isClosed_range Γ I)‖
  have h2 : (2 * L / m) * ‖z - restrictToSupport I zStar‖ ≤ (2 * L / m) * (C * lam) :=
    mul_le_mul_of_nonneg_left hlip (by positivity)
  have h3 : (2 * L / m) * (C * lam) = (2 * C * L / m) * lam := by ring
  linarith

end DualLipschitz

/-! ### Quantitative Certificate Stability and Uniqueness Under `(N)` -/

section CertificateStabilityAndUniqueness

variable {ι : Type*} {n : ι → ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma second_order_taylor_upper_bound {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {a b K : ℝ} (hhess : ∀ t ∈ Set.uIcc a b, iteratedDeriv 2 g t ≤ -K) :
    g b ≤ g a + deriv g a * (b - a) - (K / 2) * (b - a) ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ g t - g a - deriv g a * (t - a) + (K / 2) * (t - a) ^ 2
  let h' : ℝ → ℝ := fun t ↦ deriv g t - deriv g a + K * (t - a)
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hcd1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hdg_diff : Differentiable ℝ (deriv g) := hcd1.differentiable (by norm_num)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have h1 := (hg_diff t).hasDerivAt.sub_const (g a)
    have h2 : HasDerivAt (fun s ↦ deriv g a * (s - a)) (deriv g a) t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul (deriv g a)
    have h3 : HasDerivAt (fun s ↦ (K / 2) * (s - a) ^ 2) (K * (t - a)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) (2 * (t - a)) t := by
        convert ((hasDerivAt_id t).sub_const a).pow 2 using 1
        · funext s; rfl
        · simp
      have hmul := hsq.const_mul (K / 2)
      convert hmul using 1
      ring
    exact (h1.sub h2).add h3
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (iteratedDeriv 2 g t + K) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ deriv g s - deriv g a) (iteratedDeriv 2 g t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hdg_diff t).hasDerivAt.sub_const (deriv g a)
    have h2 : HasDerivAt (fun s ↦ K * (s - a)) K t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul K
    exact h1.add h2
  have hh_a : h a = 0 := by simp [h]
  have hh'_a : h' a = 0 := by simp [h']
  have hhb_nonpos : h b ≤ 0 := by
    rcases le_total a b with hab | hba
    · have hanti' : AntitoneOn h' (Set.Icc a b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (fun t _ ↦ (hh'_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hh'_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hh'_deriv t).deriv]
        linarith [hhess t (by rw [Set.uIcc_of_le hab]; exact Set.Ioo_subset_Icc_self ht)]
      have hanti : AntitoneOn h (Set.Icc a b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hh_deriv t).deriv]
        have := hanti' (Set.left_mem_Icc.mpr hab) (Set.Ioo_subset_Icc_self ht) ht.1.le
        linarith [hh'_a]
      have := hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
      linarith [hh_a]
    · have hanti' : AntitoneOn h' (Set.Icc b a) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc b a)
          (fun t _ ↦ (hh'_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hh'_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hh'_deriv t).deriv]
        linarith [hhess t (by rw [Set.uIcc_of_ge hba]; exact Set.Ioo_subset_Icc_self ht)]
      have hmono : MonotoneOn h (Set.Icc b a) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc b a)
          (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hh_deriv t).deriv]
        have := hanti' (Set.Ioo_subset_Icc_self ht) (Set.right_mem_Icc.mpr hba) ht.2.le
        linarith [hh'_a]
      have := hmono (Set.left_mem_Icc.mpr hba) (Set.right_mem_Icc.mpr hba) hba
      linarith [hh_a]
  dsimp only [h] at hhb_nonpos
  linarith

/-- Quantitative off-support certificate preservation (core of Proposition `thm:stability1`):
if `f_0 = dualCertificateFn γ p_0` satisfies the near/far curvature and margin bounds and `p`
satisfies `f_p(x_i) = 1` on `I` with `‖p - p_0‖` inside the corrected perturbation radius, then
`f_p(x_j) < 1` for every `j ∉ I`. -/
theorem dualCertificateFn_lt_one_off_support {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) {xGrid : ι → ℝ} {I : Finset ι}
    {p p₀ : H} {B₀ B₁ B₂ ε₁ M r μ δ₂ h : ℝ}
    (hB₀_pos : 0 < B₀) (hB₁_pos : 0 < B₁) (hB₂_pos : 0 < B₂)
    (hB₀ : ∀ x : ℝ, ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ B₀)
    (hB₁ : ∀ x : ℝ, ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 1 x).adjoint‖ ≤ B₁)
    (hB₂ : ∀ x : ℝ, ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 2 x).adjoint‖ +
      ‖(discretizedBlockDerivOp γ 1 x).adjoint‖ ^ 2 ≤ B₂)
    (hp_on : ∀ i ∈ I, dualCertificateFn γ p (xGrid i) = 1)
    (hf₀_deriv : ∀ i ∈ I, |deriv (dualCertificateFn γ p₀) (xGrid i)| ≤ ε₁)
    (hf₀_hess : ∀ i ∈ I, ∀ x ∈ Set.Icc (xGrid i - r) (xGrid i + r),
      iteratedDeriv 2 (dualCertificateFn γ p₀) x ≤ -M)
    (hf₀_far : ∀ x : ℝ, (∀ i ∈ I, x ∉ Set.Icc (xGrid i - r) (xGrid i + r)) →
      dualCertificateFn γ p₀ x < 1 - μ)
    (hgrid : ∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|)
    (hM_pos : 0 < M) (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 1)
    (hε₁_nonneg : 0 ≤ ε₁) (hh_gt : ε₁ / (M * (1 - δ₂)) < h / 2)
    (hp_close : ‖p - p₀‖ <
      min 1 ((1 + 2 * ‖p₀‖)⁻¹ *
        min (μ / B₀) (min (δ₂ * M / (2 * B₂))
          ((M * (1 - δ₂) * (h / 2) - ε₁) / (2 * B₁))))) :
    ∀ j ∉ I, dualCertificateFn γ p (xGrid j) < 1 := by
  have h1p₀_pos : 0 < 1 + 2 * ‖p₀‖ := by positivity
  have hM1_pos : 0 < M * (1 - δ₂) := mul_pos hM_pos (sub_pos.mpr hδ₂_lt)
  have hh_pos : 0 < h := by
    have : 0 ≤ ε₁ / (M * (1 - δ₂)) := div_nonneg hε₁_nonneg (le_of_lt hM1_pos)
    linarith
  have hp_le_one : ‖p - p₀‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hp_close (min_le_left _ _))
  have hp_lt_min : (1 + 2 * ‖p₀‖) * ‖p - p₀‖ <
      min (μ / B₀) (min (δ₂ * M / (2 * B₂)) ((M * (1 - δ₂) * (h / 2) - ε₁) / (2 * B₁))) := by
    have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_le hp_close (min_le_right _ _)) h1p₀_pos
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h1p₀_pos), one_mul] at hmul
  have hbound0 : B₀ * (1 + 2 * ‖p₀‖) * ‖p - p₀‖ < μ := by
    have := (lt_div_iff₀ hB₀_pos).mp (lt_of_lt_of_le hp_lt_min (min_le_left _ _)); linarith
  have hbound2 : 2 * B₂ * (1 + 2 * ‖p₀‖) * ‖p - p₀‖ < δ₂ * M := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * B₂)).mp
      (lt_of_lt_of_le hp_lt_min (le_trans (min_le_right _ _) (min_le_left _ _))); linarith
  have hbound1 : 2 * B₁ * (1 + 2 * ‖p₀‖) * ‖p - p₀‖ < M * (1 - δ₂) * (h / 2) - ε₁ := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * B₁)).mp
      (lt_of_lt_of_le hp_lt_min (le_trans (min_le_right _ _) (min_le_right _ _))); linarith
  intro j hj
  by_cases hnear : ∃ i ∈ I, xGrid j ∈ Set.Icc (xGrid i - r) (xGrid i + r)
  · obtain ⟨i, hi, hx_mem⟩ := hnear
    have hi_mem : xGrid i ∈ Set.Icc (xGrid i - r) (xGrid i + r) :=
      ⟨by linarith [hx_mem.1, hx_mem.2], by linarith [hx_mem.1, hx_mem.2]⟩
    have hhess_p : ∀ t ∈ Set.uIcc (xGrid i) (xGrid j),
        iteratedDeriv 2 (dualCertificateFn γ p) t ≤ -(M * (1 - δ₂)) := fun t ht ↦ by
      have ht_mem := Set.uIcc_subset_Icc hi_mem hx_mem ht
      have hupper := (abs_le.mp
        (abs_iteratedDeriv_two_dualCertificateFn_sub_le_of_norm_le_one hγ (hB₂ t) hp_le_one)).2
      linarith [hf₀_hess i hi t ht_mem]
    have htaylor := second_order_taylor_upper_bound (contDiff_two_dualCertificateFn hγ p) hhess_p
    rw [hp_on i hi] at htaylor
    have hderiv_p : |deriv (dualCertificateFn γ p) (xGrid i)| < M * (1 - δ₂) * (h / 2) := by
      have hdiff := abs_deriv_dualCertificateFn_sub_le_of_norm_le_one hγ (hB₁ (xGrid i)) hp_le_one
      have htri := abs_add_le (deriv (dualCertificateFn γ p₀) (xGrid i))
        (deriv (dualCertificateFn γ p) (xGrid i) - deriv (dualCertificateFn γ p₀) (xGrid i))
      rw [add_sub_cancel] at htri
      linarith [hf₀_deriv i hi]
    set d : ℝ := |xGrid j - xGrid i|
    have hd_ge : h ≤ d := hgrid i hi j hj
    have hd_pos : 0 < d := lt_of_lt_of_le hh_pos hd_ge
    have hlin : deriv (dualCertificateFn γ p) (xGrid i) * (xGrid j - xGrid i) ≤
        |deriv (dualCertificateFn γ p) (xGrid i)| * d :=
      le_trans (le_abs_self _) (le_of_eq (abs_mul _ _))
    have hstrict_lin : |deriv (dualCertificateFn γ p) (xGrid i)| < (M * (1 - δ₂) / 2) * d := by
      have : M * (1 - δ₂) * (h / 2) ≤ (M * (1 - δ₂) / 2) * d := by nlinarith
      linarith
    have hquad_neg :
        |deriv (dualCertificateFn γ p) (xGrid i)| * d - (M * (1 - δ₂) / 2) * d ^ 2 < 0 := by
      have := mul_lt_mul_of_pos_right hstrict_lin hd_pos; nlinarith
    rw [← sq_abs (xGrid j - xGrid i)] at htaylor
    linarith
  · push Not at hnear
    have hupper := (abs_le.mp (abs_dualCertificateFn_sub_le_of_norm_le_one (hB₀ (xGrid j))
      hp_le_one)).2
    linarith [hf₀_far (xGrid j) hnear]

variable [Fintype ι]

/-- Uniqueness of a group-Lasso minimizer under the refined nullspace condition `(N)` and strict
off-support dual feasibility `‖Γ_j^* p‖ < 1` for `j ∉ I`. -/
theorem eq_of_isGroupLassoMinimizer_of_strict_dual
    (Γ : ∀ i : ι, EuclideanSpace ℝ (Fin (n i)) →L[ℝ] H) {y : H} {lam : ℝ} (hlam : 0 < lam)
    {I : Finset ι} {z z' : GroupSpace n}
    (hz : IsGroupLassoMinimizer Γ y lam z) (hSupp : groupSupport z = I)
    (hN : SatisfiesNullspaceCondition Γ I z)
    (hstrict : ∀ j ∉ I, ‖(Γ j).adjoint (lam⁻¹ • (y - groupOp Γ z))‖ < 1)
    (hz' : IsGroupLassoMinimizer Γ y lam z') : z' = z := by
  set p : H := lam⁻¹ • (y - groupOp Γ z)
  have hp_z' : p = lam⁻¹ • (y - groupOp Γ z') :=
    (dualSolution_eq_of_isGroupLassoMinimizer Γ y hlam hz).symm.trans
      (dualSolution_eq_of_isGroupLassoMinimizer Γ y hlam hz')
  have hGz : groupOp Γ z' = groupOp Γ z := by
    have h1 : lam • p = y - groupOp Γ z := by
      simp only [p, smul_smul, mul_inv_cancel₀ (ne_of_gt hlam), one_smul]
    have h2 : lam • p = y - groupOp Γ z' := by
      rw [hp_z', smul_smul, mul_inv_cancel₀ (ne_of_gt hlam), one_smul]
    exact sub_right_inj.mp (h2.symm.trans h1)
  have hkkt_z := (isGroupLassoMinimizer_iff_kkt Γ y hlam z).mp hz
  have hkkt_z' := (isGroupLassoMinimizer_iff_kkt Γ y hlam z').mp hz'
  rw [← hp_z'] at hkkt_z'
  obtain ⟨hsign_z, _⟩ := (isGroupLassoSubgrad_iff z ((groupOp Γ).adjoint p)).mp hkkt_z
  obtain ⟨hsign_z', _⟩ := (isGroupLassoSubgrad_iff z' ((groupOp Γ).adjoint p)).mp hkkt_z'
  have hzero_out : ∀ j ∉ I, z' j = 0 := fun j hj ↦ by
    by_contra hzj
    have h1 : (Γ j).adjoint p = groupSign z' j := by
      simpa only [groupOp_adjoint_apply] using hsign_z' j hzj
    have hnorm1 : ‖(Γ j).adjoint p‖ = 1 := by rw [h1, norm_groupSign_apply hzj]
    linarith [hstrict j hj]
  have hsupp_sub : groupSupport z' ⊆ I := fun j hj ↦ by
    by_contra hjI; exact (mem_groupSupport.mp hj) (hzero_out j hjI)
  set v : GroupSubspace n I := restrictToSupport I z' - restrictToSupport I z
  have hGv : groupOpRestrict Γ I v = 0 := by
    rw [show v = restrictToSupport I z' - restrictToSupport I z from rfl, map_sub,
      ← groupOp_extendByZero Γ I (restrictToSupport I z'),
      ← groupOp_extendByZero Γ I (restrictToSupport I z),
      extendByZero_restrictToSupport_of_support_subset hsupp_sub,
      extendByZero_restrictToSupport_of_support_subset hSupp.subset, hGz, sub_self]
  have hQv : groupOrthProjPerp (restrictToSupport I z) v = 0 := by
    ext i k
    have hzi : z i.1 ≠ 0 := mem_groupSupport.mp (hSupp.symm ▸ i.2)
    have hvi : v i = z' i.1 - z i.1 := by simp [v, restrictToSupport_apply]
    have hcol : ∃ c : ℝ, v i = c • z i.1 := by
      by_cases hz'i : z' i.1 = 0
      · refine ⟨-1, ?_⟩
        rw [hvi, hz'i, zero_sub, neg_smul, one_smul]
      · have hs1 : (Γ i.1).adjoint p = groupSign z i.1 := by
          simpa only [groupOp_adjoint_apply] using hsign_z i.1 hzi
        have hs2 : (Γ i.1).adjoint p = groupSign z' i.1 := by
          simpa only [groupOp_adjoint_apply] using hsign_z' i.1 hz'i
        have hseq : (‖z' i.1‖)⁻¹ • z' i.1 = (‖z i.1‖)⁻¹ • z i.1 := by
          simpa only [groupSign_apply] using hs2.symm.trans hs1
        have hz'eq : z' i.1 = (‖z' i.1‖ * (‖z i.1‖)⁻¹) • z i.1 := by
          calc
            z' i.1 = ‖z' i.1‖ • ((‖z' i.1‖)⁻¹ • z' i.1) := by
              rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz'i), one_smul]
            _ = (‖z' i.1‖ * (‖z i.1‖)⁻¹) • z i.1 := by rw [hseq, smul_smul]
        refine ⟨‖z' i.1‖ * (‖z i.1‖)⁻¹ - 1, ?_⟩
        rw [hvi, sub_smul, one_smul, ← hz'eq]
    obtain ⟨c, hc⟩ := hcol
    simp only [groupOrthProjPerp_apply, restrictToSupport_apply, hc, inner_smul_right,
      real_inner_self_eq_norm_sq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    field_simp [norm_ne_zero_iff.mpr hzi]; ring
  have hrestr : restrictToSupport I z' = restrictToSupport I z :=
    sub_eq_zero.mp ((satisfiesNullspaceCondition_iff Γ I z).mp hN v hGv hQv)
  rw [← extendByZero_restrictToSupport_of_support_subset hsupp_sub,
    ← extendByZero_restrictToSupport_of_support_subset hSupp.subset, hrestr]

/-- From a restricted KKT zero `kktMap = 0` with nonvanishing blocks on `I` and strict off-support
certificate `< 1`, `extendByZero I z` is a global group-Lasso minimizer with exact support `I`,
and is the unique minimizer whenever `(N)` holds at `extendByZero I z`. -/
theorem isGroupLassoMinimizer_of_kktMap_eq_zero_of_cert_lt_one {q : ℕ} (γ : Fin q → ℝ → H)
    (xGrid : ι → ℝ) {I : Finset ι} {zStar : GroupSpace (fun _ : ι ↦ q)}
    (hSupp : groupSupport zStar = I) {lam : ℝ} (hlam : 0 < lam) {w : H}
    {z : GroupSubspace (fun _ : ι ↦ q) I} (hz_ne : ∀ i : I, z i ≠ 0)
    (hkkt : kktMap (discretizedGamma γ xGrid) I zStar ((lam, w), z) = 0)
    (hcert : ∀ j ∉ I, dualCertificateFn γ
      (lam⁻¹ • (groupOp (discretizedGamma γ xGrid) zStar + w -
        groupOpRestrict (discretizedGamma γ xGrid) I z)) (xGrid j) < 1) :
    IsGroupLassoMinimizer (discretizedGamma γ xGrid)
        (groupOp (discretizedGamma γ xGrid) zStar + w) lam (extendByZero I z) ∧
      groupSupport (extendByZero I z) = I ∧
      (SatisfiesNullspaceCondition (discretizedGamma γ xGrid) I (extendByZero I z) →
        ∀ z' : GroupSpace (fun _ : ι ↦ q),
          IsGroupLassoMinimizer (discretizedGamma γ xGrid)
            (groupOp (discretizedGamma γ xGrid) zStar + w) lam z' →
          z' = extendByZero I z) := by
  set Γ := discretizedGamma γ xGrid
  set p : H := lam⁻¹ • (groupOp Γ zStar + w - groupOpRestrict Γ I z)
  have hadj_p : (groupOpRestrict Γ I).adjoint p = groupSignOn z :=
    groupOpRestrict_adjoint_dual_of_kktMap_eq_zero Γ hSupp hlam hkkt
  have hstrict_norm : ∀ j ∉ I, ‖(Γ j).adjoint p‖ < 1 := fun j hj ↦ by
    have hsq : ‖(Γ j).adjoint p‖ ^ 2 < 1 := by
      simpa only [Γ, discretizedGamma_apply, dualCertificateFn_def] using hcert j hj
    nlinarith [norm_nonneg ((Γ j).adjoint p)]
  have hsupp_eq : groupSupport (extendByZero I z) = I := by
    ext i; rw [mem_groupSupport]; by_cases hi : i ∈ I <;> simp [hi, hz_ne]
  have hmin : IsGroupLassoMinimizer Γ (groupOp Γ zStar + w) lam (extendByZero I z) := by
    rw [isGroupLassoMinimizer_iff_kkt Γ (groupOp Γ zStar + w) hlam (extendByZero I z),
      groupOp_extendByZero Γ I z, isGroupLassoSubgrad_iff]
    refine ⟨fun i hi_ne ↦ ?_, fun i ↦ ?_⟩
    · have hi : i ∈ I := hsupp_eq ▸ mem_groupSupport.mpr hi_ne
      rw [groupOp_adjoint_apply]
      have h1 : (Γ i).adjoint p = groupSignOn z ⟨i, hi⟩ := by
        simpa only [groupOpRestrict_adjoint_apply] using
          congrArg (fun v : GroupSubspace (fun _ : ι ↦ q) I ↦ v ⟨i, hi⟩) hadj_p
      rw [h1]; ext k; simp [groupSignOn_apply, groupSign_apply, hi]
    · rw [groupOp_adjoint_apply]
      by_cases hi : i ∈ I
      · have h1 : (Γ i).adjoint p = groupSignOn z ⟨i, hi⟩ := by
          simpa only [groupOpRestrict_adjoint_apply] using
            congrArg (fun v : GroupSubspace (fun _ : ι ↦ q) I ↦ v ⟨i, hi⟩) hadj_p
        rw [h1, norm_groupSignOn_apply (hz_ne ⟨i, hi⟩)]
      · exact le_of_lt (hstrict_norm i hi)
  refine ⟨hmin, hsupp_eq, fun hN z' hz' ↦
    eq_of_isGroupLassoMinimizer_of_strict_dual Γ hlam hmin hsupp_eq hN ?_ hz'⟩
  intro j hj; rw [groupOp_extendByZero Γ I z]; exact hstrict_norm j hj

/-- Quantitative certificate stability for discretized group-Lasso (Proposition `thm:stability1`
core): given a restricted KKT zero `z` whose dual vector `p_{λ,w}` lies within the corrected
perturbation radius of `p_0`, `f_{λ,w}(x_j) < 1` off `I`, `extendByZero I z` is a global
group-Lasso minimizer with exact support `I`, and it is unique whenever `(N)` holds. -/
theorem discretized_certificate_stability {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) (xGrid : ι → ℝ)
    {I : Finset ι} {zStar : GroupSpace (fun _ : ι ↦ q)} (hSupp : groupSupport zStar = I)
    {B₀ B₁ B₂ ε₁ M r μ δ₂ h lam : ℝ} {w : H} {z : GroupSubspace (fun _ : ι ↦ q) I}
    (hB₀_pos : 0 < B₀) (hB₁_pos : 0 < B₁) (hB₂_pos : 0 < B₂)
    (hB₀ : ∀ x : ℝ, ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ B₀)
    (hB₁ : ∀ x : ℝ, ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 1 x).adjoint‖ ≤ B₁)
    (hB₂ : ∀ x : ℝ, ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 2 x).adjoint‖ +
      ‖(discretizedBlockDerivOp γ 1 x).adjoint‖ ^ 2 ≤ B₂)
    (hf₀_deriv : ∀ i ∈ I,
      |deriv (dualCertificateFn γ
        (preCertificate (discretizedGamma γ xGrid) I zStar)) (xGrid i)| ≤ ε₁)
    (hf₀_hess : ∀ i ∈ I, ∀ x ∈ Set.Icc (xGrid i - r) (xGrid i + r),
      iteratedDeriv 2 (dualCertificateFn γ
        (preCertificate (discretizedGamma γ xGrid) I zStar)) x ≤ -M)
    (hf₀_far : ∀ x : ℝ, (∀ i ∈ I, x ∉ Set.Icc (xGrid i - r) (xGrid i + r)) →
      dualCertificateFn γ (preCertificate (discretizedGamma γ xGrid) I zStar) x < 1 - μ)
    (hgrid : ∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|)
    (hM_pos : 0 < M) (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 1)
    (hε₁_nonneg : 0 ≤ ε₁) (hh_gt : ε₁ / (M * (1 - δ₂)) < h / 2)
    (hlam : 0 < lam) (hz_ne : ∀ i : I, z i ≠ 0)
    (hkkt : kktMap (discretizedGamma γ xGrid) I zStar ((lam, w), z) = 0)
    (hp_close :
      ‖lam⁻¹ • (groupOp (discretizedGamma γ xGrid) zStar + w -
            groupOpRestrict (discretizedGamma γ xGrid) I z) -
          preCertificate (discretizedGamma γ xGrid) I zStar‖ <
        min 1 ((1 + 2 * ‖preCertificate (discretizedGamma γ xGrid) I zStar‖)⁻¹ *
          min (μ / B₀) (min (δ₂ * M / (2 * B₂))
            ((M * (1 - δ₂) * (h / 2) - ε₁) / (2 * B₁))))) :
    (∀ j ∉ I, dualCertificateFn γ
      (lam⁻¹ • (groupOp (discretizedGamma γ xGrid) zStar + w -
        groupOpRestrict (discretizedGamma γ xGrid) I z)) (xGrid j) < 1) ∧
    IsGroupLassoMinimizer (discretizedGamma γ xGrid)
      (groupOp (discretizedGamma γ xGrid) zStar + w) lam (extendByZero I z) ∧
    groupSupport (extendByZero I z) = I ∧
    (SatisfiesNullspaceCondition (discretizedGamma γ xGrid) I (extendByZero I z) →
      ∀ z' : GroupSpace (fun _ : ι ↦ q),
        IsGroupLassoMinimizer (discretizedGamma γ xGrid)
          (groupOp (discretizedGamma γ xGrid) zStar + w) lam z' →
        z' = extendByZero I z) := by
  set Γ := discretizedGamma γ xGrid
  set p : H := lam⁻¹ • (groupOp Γ zStar + w - groupOpRestrict Γ I z)
  have hadj_p : (groupOpRestrict Γ I).adjoint p = groupSignOn z :=
    groupOpRestrict_adjoint_dual_of_kktMap_eq_zero Γ hSupp hlam hkkt
  have hp_on : ∀ i ∈ I, dualCertificateFn γ p (xGrid i) = 1 := fun i hi ↦ by
    have h1 : (discretizedBlockOp γ (xGrid i)).adjoint p = groupSignOn z ⟨i, hi⟩ := by
      simpa only [Γ, groupOpRestrict_adjoint_apply, discretizedGamma_apply] using
        congrArg (fun v : GroupSubspace (fun _ : ι ↦ q) I ↦ v ⟨i, hi⟩) hadj_p
    rw [dualCertificateFn_def, h1, norm_groupSignOn_apply (hz_ne ⟨i, hi⟩), one_pow]
  have hcert : ∀ j ∉ I, dualCertificateFn γ p (xGrid j) < 1 :=
    dualCertificateFn_lt_one_off_support hγ hB₀_pos hB₁_pos hB₂_pos hB₀ hB₁ hB₂ hp_on
      hf₀_deriv hf₀_hess hf₀_far hgrid hM_pos hδ₂_pos hδ₂_lt hε₁_nonneg hh_gt hp_close
  exact ⟨hcert,
    isGroupLassoMinimizer_of_kktMap_eq_zero_of_cert_lt_one γ xGrid hSupp hlam hz_ne hkkt hcert⟩

/-- Lipschitz-cone form of `discretized_certificate_stability`, combining `lem:lipschitz_p` with
Proposition `thm:stability1` when `‖z - z^*_I‖ ≤ C * λ`. -/
theorem discretized_certificate_stability_of_lip {q : ℕ} {γ : Fin q → ℝ → H}
    (hγ : ∀ k : Fin q, ContDiff ℝ 2 (γ k)) (xGrid : ι → ℝ)
    {I : Finset ι} {zStar : GroupSpace (fun _ : ι ↦ q)} (hSupp : groupSupport zStar = I)
    {B₀ B₁ B₂ ε₁ M r μ δ₂ h lam m C : ℝ} {w : H} {z : GroupSubspace (fun _ : ι ↦ q) I}
    (hB₀_pos : 0 < B₀) (hB₁_pos : 0 < B₁) (hB₂_pos : 0 < B₂)
    (hB₀ : ∀ x : ℝ, ‖(discretizedBlockOp γ x).adjoint‖ ^ 2 ≤ B₀)
    (hB₁ : ∀ x : ℝ, ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 1 x).adjoint‖ ≤ B₁)
    (hB₂ : ∀ x : ℝ, ‖(discretizedBlockOp γ x).comp (discretizedBlockDerivOp γ 2 x).adjoint‖ +
      ‖(discretizedBlockDerivOp γ 1 x).adjoint‖ ^ 2 ≤ B₂)
    (hf₀_deriv : ∀ i ∈ I,
      |deriv (dualCertificateFn γ
        (preCertificate (discretizedGamma γ xGrid) I zStar)) (xGrid i)| ≤ ε₁)
    (hf₀_hess : ∀ i ∈ I, ∀ x ∈ Set.Icc (xGrid i - r) (xGrid i + r),
      iteratedDeriv 2 (dualCertificateFn γ
        (preCertificate (discretizedGamma γ xGrid) I zStar)) x ≤ -M)
    (hf₀_far : ∀ x : ℝ, (∀ i ∈ I, x ∉ Set.Icc (xGrid i - r) (xGrid i + r)) →
      dualCertificateFn γ (preCertificate (discretizedGamma γ xGrid) I zStar) x < 1 - μ)
    (hgrid : ∀ i ∈ I, ∀ j ∉ I, h ≤ |xGrid j - xGrid i|)
    (hM_pos : 0 < M) (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 1)
    (hε₁_nonneg : 0 ≤ ε₁) (hh_gt : ε₁ / (M * (1 - δ₂)) < h / 2)
    (hlam : 0 < lam) (hm : 0 < m) (hz_ne : ∀ i : I, z i ≠ 0)
    (hzStar : ∀ i : I, m ≤ ‖zStar i.1‖)
    (hkkt : kktMap (discretizedGamma γ xGrid) I zStar ((lam, w), z) = 0)
    (hlip : ‖z - restrictToSupport I zStar‖ ≤ C * lam)
    (hcond :
      ‖w‖ / lam +
          (2 * C *
            ‖(groupOpRestrict (discretizedGamma γ xGrid) I).moorePenrose
              (groupOpRestrict_isClosed_range (discretizedGamma γ xGrid) I)‖ / m) * lam <
        min 1 ((1 + 2 * ‖preCertificate (discretizedGamma γ xGrid) I zStar‖)⁻¹ *
          min (μ / B₀) (min (δ₂ * M / (2 * B₂))
            ((M * (1 - δ₂) * (h / 2) - ε₁) / (2 * B₁))))) :
    (∀ j ∉ I, dualCertificateFn γ
      (lam⁻¹ • (groupOp (discretizedGamma γ xGrid) zStar + w -
        groupOpRestrict (discretizedGamma γ xGrid) I z)) (xGrid j) < 1) ∧
    IsGroupLassoMinimizer (discretizedGamma γ xGrid)
      (groupOp (discretizedGamma γ xGrid) zStar + w) lam (extendByZero I z) ∧
    groupSupport (extendByZero I z) = I ∧
    (SatisfiesNullspaceCondition (discretizedGamma γ xGrid) I (extendByZero I z) →
      ∀ z' : GroupSpace (fun _ : ι ↦ q),
        IsGroupLassoMinimizer (discretizedGamma γ xGrid)
          (groupOp (discretizedGamma γ xGrid) zStar + w) lam z' →
        z' = extendByZero I z) :=
  discretized_certificate_stability hγ xGrid hSupp hB₀_pos hB₁_pos hB₂_pos hB₀ hB₁ hB₂
    hf₀_deriv hf₀_hess hf₀_far hgrid hM_pos hδ₂_pos hδ₂_lt hε₁_nonneg hh_gt hlam hz_ne
    hkkt (lt_of_le_of_lt
      (norm_dual_sub_preCertificate_le_of_lip (discretizedGamma γ xGrid) hSupp hlam hm
        hkkt hz_ne hzStar hlip) hcond)

end CertificateStabilityAndUniqueness

end

end Papers.arxiv_2311_09928
