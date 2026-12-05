/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alyaseen, Nikolay Atanasov, Jorge
   Cortes, "Continuity and Boundedness of Minimum-Norm CBF-Safe Controllers", arXiv:2306.07398v1,
   https://arxiv.org/abs/2306.07398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07398.Boundedness
public import Papers.arxiv_2306_07398.Examples

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linear-Test Revisit of the Double-Integrator Weak CBF Examples (Section 5)

Formalization of the Section 5 revisit (`main.tex:1540-1569`) of the two unit-disk
double-integrator weak CBF examples from `arXiv:2306.07398v1`:

1. At $\bar{x} = (1, 0) \in \mathcal{Z}_h = \{(\pm 1, 0)\}$ with $\alpha'(0) = 1$, the `(3 × 2)`
   linear-test matrix $A(1, 0)$ equals $-2 \begin{bmatrix} 1 & 0 \\ 1 & 1 \\ 0 & d \end{bmatrix}$
   with $d = 1$ for `doubleIntInput₁` and $d = 0$ for `doubleIntInput₂`.
2. For `doubleIntInput₁` and any extended class-$\kappa$ function $\alpha$ differentiable at $0$
   with $\alpha'(0) > 0$, the linear system $A(\pm 1, 0) v = [c_1, c_2, 0]^T$ with $c_1 \ge 0$ and
   $c_2 \le 0$ admits only the trivial solution $v = 0$, recovering both local boundedness near
   $(1, 0)$ and global boundedness on the closed unit disk $\mathcal{C}$ directly from the
   Section 5 boundedness theorems.
3. For `doubleIntInput₂` and any extended class-$\kappa$ function $\alpha$ differentiable at $0$,
   the tangential vector $v = (0, 1)$ solves $A(1, 0) v = [0, -2, 0]^T$ ($c_1 = 0 \ge 0$,
   $c_2 = -2 < 0$), recovering tangential-curve blow-up and local/global unboundedness of $u_2^*$
   near $(1, 0)$ directly from the Section 5 unboundedness theorem.

## Main declarations

* `Papers.arxiv_2306_07398.cbfBetaDrift_doubleInt`,
  `Papers.arxiv_2306_07398.cbfBetaDrift_doubleInt_at_e0`,
  `Papers.arxiv_2306_07398.cbfBetaDrift_doubleInt_at_neg_e0`,
  `Papers.arxiv_2306_07398.cbfBetaInput_doubleIntInput₁`,
  `Papers.arxiv_2306_07398.cbfBetaInput_doubleIntInput₂`,
  `Papers.arxiv_2306_07398.cbfBetaInput_doubleIntInput₂_at_e0`: exact first-order linearization
  vectors $\beta_f$ and $\beta_g$ for both double-integrator unit-disk systems.
* `Papers.arxiv_2306_07398.cbfTestMatrix_doubleInt₁_at_e0`,
  `Papers.arxiv_2306_07398.cbfTestMatrix_doubleInt₂_at_e0`: explicit `(3 × 2)` test matrices at
  $\bar{x} = (1, 0)$ when $\alpha'(0) = 1$.
* `Papers.arxiv_2306_07398.no_nontrivial_sol_doubleInt₁_at_e0`,
  `Papers.arxiv_2306_07398.no_nontrivial_sol_doubleInt₁_at_neg_e0`,
  `Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_doubleInt₁_near_e0`,
  `Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_doubleInt₁_of_linearTest`:
  trivial-kernel verification at $(\pm 1, 0)$ and resulting local/global boundedness for
  `doubleIntInput₁`.
* `Papers.arxiv_2306_07398.cbfLinearTest_doubleInt₂_at_e0`,
  `Papers.arxiv_2306_07398.exists_curve_tendsto_norm_minNormSafeController_doubleInt₂_at_e0`:
  tangential linear-test witness $v = (0, 1)$ ($c_1 = 0$, $c_2 = -2$) and resulting curve blow-up
  and local/global unboundedness for `doubleIntInput₂`.
* `Papers.arxiv_2306_07398.indeterminate_linearTest_bounded_vs_unbounded_pair`: witness pair in
  the indeterminate regime $c_1 > 0, c_2 = 0$, sharing identical
  drift, barrier, and linear-test solution ($c_1 = 2, c_2 = 0$) with bounded vs. unbounded
  minimum-norm safe controllers along $\bar{x} + t v$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.07398v1`, Section 5,
`main.tex:1483-1569`, revisiting `\label{ex:doubleIntegrator1}` and `\label{ex:unboundedEg}` via
`\label{eq:mimoLinearTest}`, and the
Section 5 Corollary):
* `main.tex:1548-1556`: `Papers.arxiv_2306_07398.cbfBetaDrift_doubleInt`,
  `Papers.arxiv_2306_07398.cbfBetaDrift_doubleInt_at_e0`,
  `Papers.arxiv_2306_07398.cbfBetaDrift_doubleInt_at_neg_e0`,
  `Papers.arxiv_2306_07398.cbfBetaInput_doubleIntInput₁`,
  `Papers.arxiv_2306_07398.cbfBetaInput_doubleIntInput₂`,
  `Papers.arxiv_2306_07398.cbfBetaInput_doubleIntInput₂_at_e0`,
  `Papers.arxiv_2306_07398.cbfTestMatrix_doubleInt₁_at_e0`,
  `Papers.arxiv_2306_07398.cbfTestMatrix_doubleInt₂_at_e0`.
* `main.tex:1557-1563`: `Papers.arxiv_2306_07398.no_nontrivial_sol_doubleInt₁_at_e0`,
  `Papers.arxiv_2306_07398.no_nontrivial_sol_doubleInt₁_at_neg_e0`,
  `Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_doubleInt₁_near_e0`,
  `Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_doubleInt₁_of_linearTest`.
* `main.tex:1563-1569`: `Papers.arxiv_2306_07398.cbfLinearTest_doubleInt₂_at_e0`,
  `Papers.arxiv_2306_07398.exists_curve_tendsto_norm_minNormSafeController_doubleInt₂_at_e0`.
* `main.tex:1483-1495, 1520-1528`:
  `Papers.arxiv_2306_07398.indeterminate_linearTest_bounded_vs_unbounded_pair`.

## Formalization Notes

In `main.tex:1563-1568`, the tangential solution $v = (0, 1)$ at $\bar{x} = (1, 0)$ has $c_1 = 0$
and $c_2 = -2 < 0$, illustrating the repaired curve-based formulation of
`\label{thm:mimoBoundedness}`(i) documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07398

open Bornology Filter InnerProductSpace Metric Set
open scoped InnerProductSpace Topology

section Section5Revisit

private def doubleIntDriftCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ))

private lemma doubleIntDrift_eq_clm : doubleIntDrift = ⇑doubleIntDriftCLM := by
  ext x i
  fin_cases i <;> simp [doubleIntDriftCLM]

private lemma differentiableAt_doubleIntDrift (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ doubleIntDrift x := by
  rw [doubleIntDrift_eq_clm]
  exact doubleIntDriftCLM.differentiableAt

private lemma differentiableAt_doubleIntInput₂ (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (doubleIntInput₂ i) x := by
  have hEq : doubleIntInput₂ i =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1) ^ 2 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext z j
    simp [doubleIntInput₂_apply]
  rw [hEq]
  exact ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2).smul contDiff_const :
    ContDiff ℝ 1 _).differentiable one_ne_zero) x

private lemma fderiv_gradient_unitDiskBarrier (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (gradient unitDiskBarrier) x =
      (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hEq : gradient unitDiskBarrier =
      ⇑((-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    ext z i
    simp
  rw [hEq]
  exact ContinuousLinearMap.fderiv _

private lemma adjoint_doubleIntDriftCLM_apply (w : EuclideanSpace ℝ (Fin 2)) :
    doubleIntDriftCLM.adjoint w = (w 0) • EuclideanSpace.single 1 (1 : ℝ) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [doubleIntDriftCLM, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    real_inner_smul_right, real_inner_smul_left, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  ring

/-- Exact formula for the drift linearization vector `cbfBetaDrift` of the double-integrator
unit-disk barrier system at any `x ∈ ℝ²` and any `α : ℝ → ℝ`. -/
theorem cbfBetaDrift_doubleInt (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cbfBetaDrift doubleIntDrift unitDiskBarrier α x =
      (-2 * x 1 - 2 * deriv α (unitDiskBarrier x) * x 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (-2 * x 0 - 2 * deriv α (unitDiskBarrier x) * x 1) • EuclideanSpace.single 1 (1 : ℝ) := by
  rw [cbfBetaDrift_apply, fderiv_gradient_unitDiskBarrier, doubleIntDrift_eq_clm,
    ContinuousLinearMap.fderiv, gradient_unitDiskBarrier, adjoint_doubleIntDriftCLM_apply]
  ext i
  fin_cases i <;> simp [doubleIntDriftCLM] <;> ring

/-- At `x̄ = (1, 0)` with `deriv α 0 = 1`, the double-integrator drift linearization vector equals
`(-2, -2) = (-2) • (e₀ + e₁)`. -/
theorem cbfBetaDrift_doubleInt_at_e0 {α : ℝ → ℝ} (hα : deriv α 0 = 1) :
    cbfBetaDrift doubleIntDrift unitDiskBarrier α (EuclideanSpace.single 0 (1 : ℝ)) =
      (-2 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) := by
  rw [cbfBetaDrift_doubleInt]
  ext i
  fin_cases i <;> simp [hα]

/-- At `x̄ = (-1, 0)` with `deriv α 0 = 1`, the double-integrator drift linearization vector equals
`(2, 2) = 2 • (e₀ + e₁)`. -/
theorem cbfBetaDrift_doubleInt_at_neg_e0 {α : ℝ → ℝ} (hα : deriv α 0 = 1) :
    cbfBetaDrift doubleIntDrift unitDiskBarrier α ((-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) =
      (2 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) := by
  rw [cbfBetaDrift_doubleInt]
  ext i
  fin_cases i <;> simp [hα]

/-- For the constant single-input field `doubleIntInput₁`, `cbfBetaInput` equals
`(0, -2) = (-2) • e₁` everywhere on `ℝ²`. -/
theorem cbfBetaInput_doubleIntInput₁ (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    cbfBetaInput doubleIntInput₁ unitDiskBarrier i x =
      (-2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ) := by
  have hconst : doubleIntInput₁ i = fun _ ↦ EuclideanSpace.single 1 (1 : ℝ) :=
    funext (doubleIntInput₁_apply i)
  have hf0 : fderiv ℝ (doubleIntInput₁ i) x = 0 := by
    rw [hconst]
    exact (hasFDerivAt_const (EuclideanSpace.single 1 (1 : ℝ)) x).fderiv
  rw [cbfBetaInput_apply, fderiv_gradient_unitDiskBarrier, hf0, map_zero]
  simp [doubleIntInput₁_apply]

/-- For the degenerate single-input field `doubleIntInput₂`, `cbfBetaInput` equals
`(0, -6 x₁²)` at every `x ∈ ℝ²`. -/
theorem cbfBetaInput_doubleIntInput₂ (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    cbfBetaInput doubleIntInput₂ unitDiskBarrier i x =
      (-6 * (x 1) ^ 2) • EuclideanSpace.single 1 (1 : ℝ) := by
  have h1 := hasGradientAt_gradG_coord isOpen_univ (mem_univ x)
    contDiff_unitDiskBarrier.contDiffOn (i := i) (differentiableAt_doubleIntInput₂ i x)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hfn : (fun y ↦ gradG doubleIntInput₂ unitDiskBarrier y i) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ) * (p1 y) ^ 3 :=
    funext fun y ↦ gradG_doubleIntInput₂_apply y i
  have hfd := ((p1.hasFDerivAt (x := x)).pow 3).const_mul (-2 : ℝ)
  have hdual : (toDual ℝ (EuclideanSpace ℝ (Fin 2)))
      ((-6 * (x 1) ^ 2) • EuclideanSpace.single 1 (1 : ℝ)) =
      (-2 : ℝ) • ((3 : ℕ) • (p1 x) ^ (3 - 1)) • p1 := by
    ext v
    simp only [toDual_apply_apply, real_inner_smul_left,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, FunLike.coe_smul,
      Pi.smul_apply, p1, PiLp.proj_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have h2 : HasGradientAt (fun y ↦ gradG doubleIntInput₂ unitDiskBarrier y i)
      ((-6 * (x 1) ^ 2) • EuclideanSpace.single 1 (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hfn, hdual]
    exact hfd
  exact h1.unique h2

/-- At `x̄ = (1, 0)`, the input-gain linearization vector `cbfBetaInput` for `doubleIntInput₂`
vanishes. -/
theorem cbfBetaInput_doubleIntInput₂_at_e0 (i : Fin 1) :
    cbfBetaInput doubleIntInput₂ unitDiskBarrier i (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
  rw [cbfBetaInput_doubleIntInput₂]
  simp

/-- Explicit `(3 × 2)` linear-test matrix for `doubleIntInput₁` at `x̄ = (1, 0)` when
`deriv α 0 = 1`: `A(1, 0) = (-2) • [[1, 0], [1, 1], [0, 1]]`. -/
theorem cbfTestMatrix_doubleInt₁_at_e0 {α : ℝ → ℝ} (hα : deriv α 0 = 1) :
    cbfTestMatrix doubleIntDrift doubleIntInput₁ unitDiskBarrier α
        (EuclideanSpace.single 0 (1 : ℝ)) =
      (-2 : ℝ) • Matrix.of ![![(1 : ℝ), 0], ![1, 1], ![0, 1]] := by
  ext r j
  refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ ?_) r
  · rw [cbfTestMatrix_zero, gradient_unitDiskBarrier]
    fin_cases j <;> simp
  · rw [show Fin.succ (0 : Fin 2) = (1 : Fin 3) from rfl, cbfTestMatrix_one,
      cbfBetaDrift_doubleInt_at_e0 hα]
    fin_cases j <;> simp
  · rw [Subsingleton.elim i 0, cbfTestMatrix_succ_succ, cbfBetaInput_doubleIntInput₁]
    fin_cases j <;> simp

/-- Explicit `(3 × 2)` linear-test matrix for `doubleIntInput₂` at `x̄ = (1, 0)` when
`deriv α 0 = 1`: `A(1, 0) = (-2) • [[1, 0], [1, 1], [0, 0]]`. -/
theorem cbfTestMatrix_doubleInt₂_at_e0 {α : ℝ → ℝ} (hα : deriv α 0 = 1) :
    cbfTestMatrix doubleIntDrift doubleIntInput₂ unitDiskBarrier α
        (EuclideanSpace.single 0 (1 : ℝ)) =
      (-2 : ℝ) • Matrix.of ![![(1 : ℝ), 0], ![1, 1], ![0, 0]] := by
  ext r j
  refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ ?_) r
  · rw [cbfTestMatrix_zero, gradient_unitDiskBarrier]
    fin_cases j <;> simp
  · rw [show Fin.succ (0 : Fin 2) = (1 : Fin 3) from rfl, cbfTestMatrix_one,
      cbfBetaDrift_doubleInt_at_e0 hα]
    fin_cases j <;> simp
  · rw [Subsingleton.elim i 0, cbfTestMatrix_succ_succ, cbfBetaInput_doubleIntInput₂_at_e0]
    fin_cases j <;> simp

/-- For `doubleIntInput₁` and any `α` with `0 < deriv α 0` (in particular `deriv α 0 = 1`), the
linear test at `x̄ = (1, 0)` with `0 ≤ c₁` and `c₂ ≤ 0` admits only the trivial solution `v = 0`. -/
theorem no_nontrivial_sol_doubleInt₁_at_e0 {α : ℝ → ℝ} (hα : 0 < deriv α 0)
    (v : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ 0)
    (htest : cbfLinearTest doubleIntDrift doubleIntInput₁ unitDiskBarrier α
      (EuclideanSpace.single 0 (1 : ℝ)) v c₁ c₂) :
    v = 0 := by
  obtain ⟨h1, h2, h3⟩ := (cbfLinearTest_iff ..).mp htest
  have hh0 : unitDiskBarrier (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by simp
  rw [gradient_unitDiskBarrier, real_inner_smul_left, EuclideanSpace.inner_single_left] at h1
  rw [cbfBetaDrift_doubleInt, hh0, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at h2
  have h30 := (cbfBetaGMap_eq_zero_iff.mp h3) 0
  rw [cbfBetaInput_doubleIntInput₁, real_inner_smul_left, EuclideanSpace.inner_single_left] at h30
  simp only [RCLike.conj_to_real, one_mul, PiLp.single_eq_same, ne_eq, one_ne_zero,
    not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, mul_one, zero_sub] at h1 h2 h30
  have hv1 : v 1 = 0 := by linarith
  rw [hv1, mul_zero, add_zero] at h2
  have hv0 : v 0 = 0 := le_antisymm (by linarith) (by nlinarith)
  ext i
  fin_cases i <;> simp [hv0, hv1]

/-- For `doubleIntInput₁` and any `α` with `0 < deriv α 0` (in particular `deriv α 0 = 1`), the
linear test at `x̄ = (-1, 0)` with `0 ≤ c₁` and `c₂ ≤ 0` admits only the trivial solution `v = 0`.
-/
theorem no_nontrivial_sol_doubleInt₁_at_neg_e0 {α : ℝ → ℝ} (hα : 0 < deriv α 0)
    (v : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ 0)
    (htest : cbfLinearTest doubleIntDrift doubleIntInput₁ unitDiskBarrier α
      ((-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) v c₁ c₂) :
    v = 0 := by
  obtain ⟨h1, h2, h3⟩ := (cbfLinearTest_iff ..).mp htest
  have hh0 : unitDiskBarrier ((-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) = 0 := by simp
  rw [gradient_unitDiskBarrier, smul_smul, real_inner_smul_left,
    EuclideanSpace.inner_single_left] at h1
  rw [cbfBetaDrift_doubleInt, hh0, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at h2
  have h30 := (cbfBetaGMap_eq_zero_iff.mp h3) 0
  rw [cbfBetaInput_doubleIntInput₁, real_inner_smul_left, EuclideanSpace.inner_single_left] at h30
  simp only [RCLike.conj_to_real, one_mul, PiLp.smul_apply, PiLp.single_eq_same, ne_eq,
    one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero,
    neg_mul, mul_neg, sub_neg_eq_add, zero_add] at h1 h2 h30
  have hv1 : v 1 = 0 := by linarith
  rw [hv1, mul_zero, add_zero] at h2
  have hv0 : v 0 = 0 := le_antisymm (by nlinarith) (by linarith)
  ext i
  fin_cases i <;> simp [hv0, hv1]

/-- Local boundedness of the minimum-norm safe controller for `doubleIntInput₁` near `x̄ = (1, 0)`
for any extended class-$\kappa$ function `α` on `s ⊇ [0, 1]` differentiable at `0` with
`0 < deriv α 0` (in particular `deriv α 0 = 1`), deduced from
`isBounded_image_minNormSafeController_near_of_no_nontrivial_sol`. -/
theorem isBounded_image_minNormSafeController_doubleInt₁_near_e0 {s : Set ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s)
    (hα_diff : DifferentiableAt ℝ α 0) (hα_deriv : 0 < deriv α 0) :
    ∃ r > (0 : ℝ),
      IsBounded
        (minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier α ''
          (cbfSafeSet Set.univ unitDiskBarrier ∩
            Metric.ball (EuclideanSpace.single 0 (1 : ℝ)) r)) :=
  isBounded_image_minNormSafeController_near_of_no_nontrivial_sol
    (isCBFOn_doubleInt₁ hα hs) contDiff_unitDiskBarrier.contDiffOn
    (by rw [cbfDiscontSet_doubleInt₁]; simp) (mem_univ _)
    (differentiableAt_doubleIntDrift _)
    (fun i ↦ by rw [funext (doubleIntInput₁_apply i)]; exact differentiableAt_const _) hα_diff
    (no_nontrivial_sol_doubleInt₁_at_e0 hα_deriv)

/-- Global boundedness of the minimum-norm safe controller for `doubleIntInput₁` on the unit disk
`cbfSafeSet Set.univ unitDiskBarrier` for any extended class-$\kappa$ function `α` on `s ⊇ [0, 1]`
differentiable at `0` with `0 < deriv α 0` (in particular `deriv α 0 = 1`), deduced from the
first-order linear test on `{(1, 0), (-1, 0)}` via
`isBounded_image_minNormSafeController_of_no_nontrivial_sol_on_discontSet`. -/
theorem isBounded_image_minNormSafeController_doubleInt₁_of_linearTest {s : Set ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s)
    (hα_diff : DifferentiableAt ℝ α 0) (hα_deriv : 0 < deriv α 0) :
    IsBounded
      (minNormSafeController doubleIntDrift doubleIntInput₁ unitDiskBarrier α ''
        cbfSafeSet Set.univ unitDiskBarrier) := by
  have hsub : cbfDiscontSetAlpha Set.univ doubleIntDrift doubleIntInput₁ unitDiskBarrier α ⊆
      frontier (cbfSafeSet Set.univ unitDiskBarrier) := by
    rw [cbfDiscontSetAlpha_doubleInt₁_eq hα hs, frontier_cbfSafeSet_unitDiskBarrier]
    rintro x (rfl | rfl) <;> simp
  refine isBounded_image_minNormSafeController_of_no_nontrivial_sol_on_discontSet
    (isCBFOn_doubleInt₁ hα hs) isCompact_cbfSafeSet_unitDiskBarrier hsub
    contDiff_unitDiskBarrier.contDiffOn hα_diff ?_
  rw [cbfDiscontSet_doubleInt₁]
  rintro x (rfl | rfl)
  · exact ⟨differentiableAt_doubleIntDrift _,
      fun i ↦ by rw [funext (doubleIntInput₁_apply i)]; exact differentiableAt_const _,
      no_nontrivial_sol_doubleInt₁_at_e0 hα_deriv⟩
  · exact ⟨differentiableAt_doubleIntDrift _,
      fun i ↦ by rw [funext (doubleIntInput₁_apply i)]; exact differentiableAt_const _,
      no_nontrivial_sol_doubleInt₁_at_neg_e0 hα_deriv⟩

/-- For `doubleIntInput₂` and any `α : ℝ → ℝ`, the tangential vector `v = (0, 1)` solves
`cbfLinearTest` at `x̄ = (1, 0)` with `c₁ = 0` and `c₂ = -2`. -/
theorem cbfLinearTest_doubleInt₂_at_e0 (α : ℝ → ℝ) :
    cbfLinearTest doubleIntDrift doubleIntInput₂ unitDiskBarrier α
      (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 1 (1 : ℝ)) 0 (-2) := by
  rw [cbfLinearTest_iff, cbfBetaGMap_eq_zero_iff]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [gradient_unitDiskBarrier, real_inner_smul_left, EuclideanSpace.inner_single_right]
    simp
  · rw [cbfBetaDrift_doubleInt, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
    simp
  · rw [cbfBetaInput_doubleIntInput₂_at_e0, inner_zero_left]

/-- Local and global unboundedness of the minimum-norm safe controller for `doubleIntInput₂` near
`x̄ = (1, 0)` for every extended class-$\kappa$ function `α` on `s ⊇ [0, 1]` differentiable at `0`
(in particular any `α` with `deriv α 0 = 1`), deduced from
`exists_curve_tendsto_norm_minNormSafeController_atTop` using the tangential linear-test solution
`v = (0, 1)` with `c₁ = 0` and `c₂ = -2 < 0`. -/
theorem exists_curve_tendsto_norm_minNormSafeController_doubleInt₂_at_e0
    {s : Set ℝ} {α : ℝ → ℝ}
    (hα : IsExtendedClassKOn s α) (hs : Icc (0 : ℝ) 1 ⊆ s)
    (hα_diff : DifferentiableAt ℝ α 0) :
    (∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        γ 0 = EuclideanSpace.single 0 (1 : ℝ) ∧
        HasDerivAt γ (EuclideanSpace.single 1 (1 : ℝ)) 0 ∧
        (∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ cbfSafeSet Set.univ unitDiskBarrier) ∧
        Tendsto (fun t : ℝ ↦
          ‖minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier α (γ t)‖)
          (𝓝[>] 0) atTop) ∧
      (∀ r > (0 : ℝ),
        ¬ IsBounded
          (minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier α ''
            (cbfSafeSet Set.univ unitDiskBarrier ∩
              Metric.ball (EuclideanSpace.single 0 (1 : ℝ)) r))) ∧
      ¬ IsBounded
        (minNormSafeController doubleIntDrift doubleIntInput₂ unitDiskBarrier α ''
          cbfSafeSet Set.univ unitDiskBarrier) :=
  exists_curve_tendsto_norm_minNormSafeController_atTop
    (isCBFOn_doubleInt₂ hα hs) contDiff_unitDiskBarrier.contDiffOn
    (by rw [cbfDiscontSet_doubleInt₂]; simp) (mem_univ _)
    (differentiableAt_doubleIntDrift _) (fun i ↦ differentiableAt_doubleIntInput₂ i _) hα_diff
    (cbfLinearTest_doubleInt₂_at_e0 α) le_rfl (by norm_num)

end Section5Revisit

/-! ### 2. Indeterminate regime `c₁ > 0, c₂ = 0` (`fig:undetermined`) -/

section IndeterminateRegime

private lemma norm_sq_fin1_ex (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma gradient_indetBarrier (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - (z 0) ^ 2) x = (-2 : ℝ) • x := by
  have hfn : (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - (z 0) ^ 2) =
      fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) - ⟪z, z⟫_ℝ := by
    ext z
    rw [real_inner_self_eq_norm_sq, norm_sq_fin1_ex]
  have hderiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) - ⟪z, z⟫_ℝ)
      ((-2 : ℝ) • innerSL ℝ x) x := by
    have h0 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).neg.const_add (1 : ℝ)
    have hfn0 : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) + (-fun t ↦ ⟪id t, id t⟫_ℝ) y) =
        fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) - ⟪z, z⟫_ℝ := by
      ext z
      simp [sub_eq_add_neg]
    have hlin0 : -((fderivInnerCLM ℝ (id x, id x)).comp ((ContinuousLinearMap.id ℝ _).prod
        (ContinuousLinearMap.id ℝ _))) = (-2 : ℝ) • innerSL ℝ x := by
      ext v
      simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, FunLike.coe_smul,
        Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm v x]
      ring
    rwa [hfn0, hlin0] at h0
  have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - (z 0) ^ 2)
      ((-2 : ℝ) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hfn]
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) ((-2 : ℝ) • x) =
        (-2 : ℝ) • innerSL ℝ x := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    rwa [hdual]
  exact hgrad.gradient

/-- Witness pair for the indeterminate linear-test regime (`c₁ > 0, c₂ = 0`,
`main.tex:1483-1495, 1520-1528`): at `x̄ = (1) ∈ Z_h` on `[-1, 1]`,
both systems share the same smooth drift and barrier with inward normal direction `v = (-1)`
solving `cbfLinearTest` with `c₁ = 2 > 0` and `c₂ = 0`, so neither Theorem 5.1(i) nor
Theorem 5.1(ii) applies, yet along `x̄ + t • v = 1 - t` (`t → 0⁺`), the controller is bounded for
`g₀(x) = (1 - x₀)² e₀` and blows up to `+∞` for `g₀(x) = (1 - x₀)³ e₀`. -/
theorem indeterminate_linearTest_bounded_vs_unbounded_pair :
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0) ^ 2
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ ((1 - x 0) * (1 + x 0 - (x 0) ^ 2)) • EuclideanSpace.single 0 (1 : ℝ)
    let gB : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ (1 - x 0) ^ 2 • EuclideanSpace.single 0 (1 : ℝ)
    let gU : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ (1 - x 0) ^ 3 • EuclideanSpace.single 0 (1 : ℝ)
    let xBar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let v : EuclideanSpace ℝ (Fin 1) := (-1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    IsCBFOn Set.univ f gB h Set.univ id Set.univ ∧
      IsCBFOn Set.univ f gU h Set.univ id Set.univ ∧
      xBar ∈ cbfDiscontSet Set.univ f gB h ∧
      xBar ∈ cbfDiscontSet Set.univ f gU h ∧
      cbfLinearTest f gB h id xBar v 2 0 ∧
      cbfLinearTest f gU h id xBar v 2 0 ∧
      Tendsto (fun t : ℝ ↦
        ‖minNormSafeController f gB h id (xBar + t • v)‖)
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun t : ℝ ↦
        ‖minNormSafeController f gU h id (xBar + t • v)‖)
        (𝓝[>] 0) atTop := by
  intro h f gB gU xBar v
  have hh_eq : h = fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) - ⟪z, z⟫_ℝ := by
    ext z
    rw [real_inner_self_eq_norm_sq, norm_sq_fin1_ex]
  have hh_cd : ContDiff ℝ 2 h := hh_eq ▸ contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)
  have hh_c1 : ContDiffOn ℝ 1 h Set.univ := (hh_cd.of_le (by norm_num)).contDiffOn
  have hf_cd : ContDiff ℝ 1 f := by
    let p0 : EuclideanSpace ℝ (Fin 1) → ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    have hp0 : ContDiff ℝ 1 p0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    exact ((contDiff_const.sub hp0).mul ((contDiff_const.add hp0).sub (hp0.pow 2))).smul
      contDiff_const
  have hgB_cd : ∀ i : Fin 1, ContDiff ℝ 1 (gB i) := fun _ ↦
    (((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).pow 2).smul
      contDiff_const)
  have hgU_cd : ∀ i : Fin 1, ContDiff ℝ 1 (gU i) := fun _ ↦
    (((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).pow 3).smul
      contDiff_const)
  have hmargin : ∀ x : EuclideanSpace ℝ (Fin 1),
      cbfDriftMargin f h id x = (1 - x 0) ^ 2 * (1 - 2 * (x 0) ^ 2) := fun x ↦ by
    rw [cbfDriftMargin_apply, gradient_indetBarrier, real_inner_smul_left]
    simp only [f, h, id_eq, real_inner_smul_right, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real]
    ring
  have hgradGB : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradG gB h x 0 = -2 * x 0 * (1 - x 0) ^ 2 := fun x ↦ by
    rw [gradG_apply, gradient_indetBarrier, real_inner_smul_left]
    simp only [gB, real_inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
    ring
  have hgradGU : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradG gU h x 0 = -2 * x 0 * (1 - x 0) ^ 3 := fun x ↦ by
    rw [gradG_apply, gradient_indetBarrier, real_inner_smul_left]
    simp only [gU, real_inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
    ring
  have hC_eq : cbfSafeSet Set.univ h = Metric.closedBall 0 1 := by
    ext x
    rw [mem_cbfSafeSet_iff, Metric.mem_closedBall, dist_zero_right]
    simp only [mem_univ, true_and, h, ← norm_sq_fin1_ex, sub_nonneg]
    exact ⟨fun hx ↦ by nlinarith [norm_nonneg x], fun hx ↦ by nlinarith [norm_nonneg x]⟩
  have hreg : ∀ x ∈ frontier (cbfSafeSet Set.univ h), gradient h x ≠ 0 := by
    intro x hx hzero
    rw [hC_eq, frontier_closedBall' 0 1, mem_sphere_zero_iff_norm] at hx
    have hsq : (x 0) ^ 2 = 1 := by rw [← norm_sq_fin1_ex, hx, one_pow]
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hzero
    rw [gradient_indetBarrier] at h0
    simp only [PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0
    rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> linarith
  have hcbfB : IsCBFOn Set.univ f gB h Set.univ id Set.univ := by
    refine isCBFOn_iff.mpr ⟨isOpen_univ, locallyLipschitzOn_univ.mpr hf_cd.locallyLipschitz,
      fun i ↦ locallyLipschitzOn_univ.mpr (hgB_cd i).locallyLipschitz,
      hh_c1, isExtendedClassKOn_id (by simp),
      subset_univ _, Subset.rfl, fun _ _ ↦ trivial, hreg, fun x _ ↦ ?_⟩
    by_cases hzero : x 0 = 0 ∨ x 0 = 1
    · refine ⟨0, mem_cbfInputSet_iff.mpr ?_⟩
      have hG0 : gradG gB h x = 0 := by
        ext i
        rw [Subsingleton.elim i 0, hgradGB]
        rcases hzero with h0x | h0x <;> simp [h0x]
      rw [hG0, inner_zero_left, add_zero, hmargin]
      rcases hzero with h0x | h0x <;> simp [h0x]
    · push Not at hzero
      have hne : gradG gB h x ≠ 0 := fun hg ↦ by
        have h0 : gradG gB h x 0 = 0 := by rw [hg]; simp
        rw [hgradGB] at h0
        exact mul_ne_zero (mul_ne_zero (by norm_num) hzero.1)
          (pow_ne_zero 2 (sub_ne_zero.mpr hzero.2.symm)) h0
      exact ⟨minNormHalfSpace (gradG gB h x) (cbfDriftMargin f h id x),
        mem_cbfInputSet_iff.mpr (minNormHalfSpace_mem (Or.inr hne))⟩
  have hcbfU : IsCBFOn Set.univ f gU h Set.univ id Set.univ := by
    refine isCBFOn_iff.mpr ⟨isOpen_univ, locallyLipschitzOn_univ.mpr hf_cd.locallyLipschitz,
      fun i ↦ locallyLipschitzOn_univ.mpr (hgU_cd i).locallyLipschitz,
      hh_c1, isExtendedClassKOn_id (by simp),
      subset_univ _, Subset.rfl, fun _ _ ↦ trivial, hreg, fun x _ ↦ ?_⟩
    by_cases hzero : x 0 = 0 ∨ x 0 = 1
    · refine ⟨0, mem_cbfInputSet_iff.mpr ?_⟩
      have hG0 : gradG gU h x = 0 := by
        ext i
        rw [Subsingleton.elim i 0, hgradGU]
        rcases hzero with h0x | h0x <;> simp [h0x]
      rw [hG0, inner_zero_left, add_zero, hmargin]
      rcases hzero with h0x | h0x <;> simp [h0x]
    · push Not at hzero
      have hne : gradG gU h x ≠ 0 := fun hg ↦ by
        have h0 : gradG gU h x 0 = 0 := by rw [hg]; simp
        rw [hgradGU] at h0
        exact mul_ne_zero (mul_ne_zero (by norm_num) hzero.1)
          (pow_ne_zero 3 (sub_ne_zero.mpr hzero.2.symm)) h0
      exact ⟨minNormHalfSpace (gradG gU h x) (cbfDriftMargin f h id x),
        mem_cbfInputSet_iff.mpr (minNormHalfSpace_mem (Or.inr hne))⟩
  have hxBar_fr : xBar ∈ frontier (cbfSafeSet Set.univ h) := by
    rw [hC_eq, frontier_closedBall' 0 1, mem_sphere_zero_iff_norm]
    simp [xBar]
  have hxBar_N : ⟪gradient h xBar, f xBar⟫_ℝ = 0 := by
    rw [gradient_indetBarrier, real_inner_smul_left]
    simp [xBar, f]
  have hxBar_GB : gradG gB h xBar = 0 := by
    ext i
    rw [Subsingleton.elim i 0, hgradGB]
    simp [xBar]
  have hxBar_GU : gradG gU h xBar = 0 := by
    ext i
    rw [Subsingleton.elim i 0, hgradGU]
    simp [xBar]
  have hxBar_ZB : xBar ∈ cbfDiscontSet Set.univ f gB h :=
    (mem_cbfDiscontSet_iff ..).mpr ⟨hxBar_fr, hxBar_N, hxBar_GB⟩
  have hxBar_ZU : xBar ∈ cbfDiscontSet Set.univ f gU h :=
    (mem_cbfDiscontSet_iff ..).mpr ⟨hxBar_fr, hxBar_N, hxBar_GU⟩
  have hc1 : ⟪gradient h xBar, v⟫_ℝ = 2 := by
    rw [gradient_indetBarrier, real_inner_smul_left, real_inner_smul_right]
    simp [xBar]
  have hγ_deriv : HasDerivAt (fun t : ℝ ↦ xBar + t • v) v 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xBar
  have hγ0 : xBar + (0 : ℝ) • v = xBar := by simp
  have hc2 : ⟪cbfBetaDrift f h id xBar, v⟫_ℝ = 0 := by
    have hN_fd : HasFDerivAt (cbfDriftMargin f h id)
        (innerSL ℝ (cbfBetaDrift f h id xBar)) (xBar + (0 : ℝ) • v) := by
      rw [hγ0]
      exact hasFDerivAt_cbfDriftMargin isOpen_univ (mem_univ xBar) hh_cd.contDiffOn
        (hf_cd.differentiable one_ne_zero xBar) differentiableAt_id
    have hd1 := hN_fd.comp_hasDerivAt 0 hγ_deriv
    have hfn : (cbfDriftMargin f h id ∘ fun t : ℝ ↦ xBar + t • v) =
        fun t : ℝ ↦ t ^ 2 * (1 - 2 * (1 - t) ^ 2) := by
      ext t
      rw [Function.comp_apply, hmargin]
      have hxt : (xBar + t • v) 0 = 1 - t := by simp [xBar, v, sub_eq_add_neg]
      rw [hxt]
      ring
    have hs : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
      have hfn1 : ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun t : ℝ ↦ 1 - t := rfl
      rw [hfn1] at h
      exact h.congr_deriv (by norm_num)
    have hp : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2) 0 := by
      have h := hs.pow 2
      exact h.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * (1 - t) ^ 2) 4 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hp.const_mul 2)
      have hfn2 : ((fun _ : ℝ ↦ (1 : ℝ)) - fun t ↦ 2 * (1 - t) ^ 2) =
          fun t : ℝ ↦ 1 - 2 * (1 - t) ^ 2 := rfl
      rw [hfn2] at h
      exact h.congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (1 - 2 * (1 - t) ^ 2)) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)
      have h := h1.mul h2
      have hfn3 : ((fun t : ℝ ↦ t ^ 2) * fun t : ℝ ↦ 1 - 2 * (1 - t) ^ 2) =
          fun t : ℝ ↦ t ^ 2 * (1 - 2 * (1 - t) ^ 2) := rfl
      rw [hfn3] at h
      exact h.congr_deriv (by norm_num)
    rw [hfn] at hd1
    have hEq := hd1.unique hd2
    simpa only [innerSL_apply_apply] using hEq
  have hGB_lin : cbfBetaGMap gB h xBar v = 0 := by
    rw [cbfBetaGMap_eq_zero_iff]
    intro i
    rw [Subsingleton.elim i 0]
    have hG_fd := hasGradientAt_gradG_coord isOpen_univ (mem_univ xBar) hh_cd.contDiffOn (i := 0)
      ((hgB_cd 0).differentiable one_ne_zero xBar)
    have hfd : HasFDerivAt (fun y ↦ gradG gB h y 0)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) (cbfBetaInput gB h 0 xBar))
        (xBar + (0 : ℝ) • v) := by
      rw [hγ0]; exact hG_fd.hasFDerivAt
    have hd1 := hfd.comp_hasDerivAt 0 hγ_deriv
    have hfn : ((fun y ↦ gradG gB h y 0) ∘ fun t : ℝ ↦ xBar + t • v) =
        fun t : ℝ ↦ -2 * (1 - t) * t ^ 2 := by
      ext t
      rw [Function.comp_apply, hgradGB]
      have hxt : (xBar + t • v) 0 = 1 - t := by simp [xBar, v, sub_eq_add_neg]
      rw [hxt]
      ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ -2 * (1 - t) * t ^ 2) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -2 * (1 - t)) 2 0 := by
        have hs := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
        have hfn1 : ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun t : ℝ ↦ 1 - t := rfl
        rw [hfn1] at hs
        exact (hs.const_mul (-2)).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)
      have h := h1.mul h2
      have hfn2 : ((fun t : ℝ ↦ -2 * (1 - t)) * fun t : ℝ ↦ t ^ 2) =
          fun t : ℝ ↦ -2 * (1 - t) * t ^ 2 := rfl
      rw [hfn2] at h
      exact h.congr_deriv (by norm_num)
    rw [hfn] at hd1
    have hEq := hd1.unique hd2
    simpa only [InnerProductSpace.toDual_apply_apply] using hEq
  have hGU_lin : cbfBetaGMap gU h xBar v = 0 := by
    rw [cbfBetaGMap_eq_zero_iff]
    intro i
    rw [Subsingleton.elim i 0]
    have hG_fd := hasGradientAt_gradG_coord isOpen_univ (mem_univ xBar) hh_cd.contDiffOn (i := 0)
      ((hgU_cd 0).differentiable one_ne_zero xBar)
    have hfd : HasFDerivAt (fun y ↦ gradG gU h y 0)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))) (cbfBetaInput gU h 0 xBar))
        (xBar + (0 : ℝ) • v) := by
      rw [hγ0]; exact hG_fd.hasFDerivAt
    have hd1 := hfd.comp_hasDerivAt 0 hγ_deriv
    have hfn : ((fun y ↦ gradG gU h y 0) ∘ fun t : ℝ ↦ xBar + t • v) =
        fun t : ℝ ↦ -2 * (1 - t) * t ^ 3 := by
      ext t
      rw [Function.comp_apply, hgradGU]
      have hxt : (xBar + t • v) 0 = 1 - t := by simp [xBar, v, sub_eq_add_neg]
      rw [hxt]
      ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ -2 * (1 - t) * t ^ 3) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -2 * (1 - t)) 2 0 := by
        have hs := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
        have hfn1 : ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun t : ℝ ↦ 1 - t := rfl
        rw [hfn1] at hs
        exact (hs.const_mul (-2)).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 :=
        (hasDerivAt_pow 3 (0 : ℝ)).congr_deriv (by norm_num)
      have h := h1.mul h2
      have hfn2 : ((fun t : ℝ ↦ -2 * (1 - t)) * fun t : ℝ ↦ t ^ 3) =
          fun t : ℝ ↦ -2 * (1 - t) * t ^ 3 := rfl
      rw [hfn2] at h
      exact h.congr_deriv (by norm_num)
    rw [hfn] at hd1
    have hEq := hd1.unique hd2
    simpa only [InnerProductSpace.toDual_apply_apply] using hEq
  have ht_bounds : ∀ t ∈ Ioo (0 : ℝ) (1 / 4),
      cbfDriftMargin f h id (xBar + t • v) < 0 ∧
      ‖minNormSafeController f gB h id (xBar + t • v)‖ =
        (2 * (1 - t) ^ 2 - 1) / (2 * (1 - t)) ∧
      ‖minNormSafeController f gU h id (xBar + t • v)‖ =
        (2 * (1 - t) ^ 2 - 1) / (2 * (1 - t) * t) := by
    intro t ht
    have hxt : (xBar + t • v) 0 = 1 - t := by simp [xBar, v, sub_eq_add_neg]
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hsq_gt : 1 < 2 * (1 - t) ^ 2 := by nlinarith [ht.1, ht.2]
    have hN : cbfDriftMargin f h id (xBar + t • v) = -t ^ 2 * (2 * (1 - t) ^ 2 - 1) := by
      rw [hmargin, hxt]; ring
    have hN_neg : cbfDriftMargin f h id (xBar + t • v) < 0 := by
      rw [hN]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos ht.1)) (sub_pos.mpr hsq_gt)
    have hGB_norm : ‖gradG gB h (xBar + t • v)‖ = 2 * (1 - t) * t ^ 2 := by
      have hsq : ‖gradG gB h (xBar + t • v)‖ ^ 2 = (2 * (1 - t) * t ^ 2) ^ 2 := by
        rw [norm_sq_fin1_ex, hgradGB, hxt]; ring
      nlinarith [norm_nonneg (gradG gB h (xBar + t • v)),
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1t.le) (sq_nonneg t)]
    have hGU_norm : ‖gradG gU h (xBar + t • v)‖ = 2 * (1 - t) * t ^ 3 := by
      have hsq : ‖gradG gU h (xBar + t • v)‖ ^ 2 = (2 * (1 - t) * t ^ 3) ^ 2 := by
        rw [norm_sq_fin1_ex, hgradGU, hxt]; ring
      nlinarith [norm_nonneg (gradG gU h (xBar + t • v)),
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1t.le) (pow_nonneg ht.1.le 3)]
    refine ⟨hN_neg, ?_, ?_⟩
    · rw [norm_minNormSafeController_of_neg hcbfB
          (mem_nonzeroControlSet_iff.mpr ⟨trivial, hN_neg⟩), hN, hGB_norm]
      have ht_ne : t ≠ 0 := ht.1.ne'
      field_simp [ht_ne, h1t.ne']
    · rw [norm_minNormSafeController_of_neg hcbfU
          (mem_nonzeroControlSet_iff.mpr ⟨trivial, hN_neg⟩), hN, hGU_norm]
      have ht_ne : t ≠ 0 := ht.1.ne'
      field_simp [ht_ne, h1t.ne']
  have hsc : Tendsto (fun t : ℝ ↦ (2 * (1 - t) ^ 2 - 1) / (2 * (1 - t))) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (2 * (1 - t) ^ 2 - 1) / (2 * (1 - t))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h0 : ((2 * (1 - (0 : ℝ)) ^ 2 - 1) / (2 * (1 - 0))) = 1 / 2 := by norm_num
    exact h0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_bdd : Tendsto (fun t : ℝ ↦
      ‖minNormSafeController f gB h id (xBar + t • v)‖) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    refine hsc.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    exact (ht_bounds t ht).2.1.symm
  have hlim_unbdd : Tendsto (fun t : ℝ ↦
      ‖minNormSafeController f gU h id (xBar + t • v)‖) (𝓝[>] 0) atTop := by
    have hprod := Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hsc
      tendsto_inv_nhdsGT_zero
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    rw [(ht_bounds t ht).2.2]
    have h1t : 0 < 1 - t := by linarith [ht.2]
    field_simp [ht.1.ne', h1t.ne']
  exact ⟨hcbfB, hcbfU, hxBar_ZB, hxBar_ZU,
    (cbfLinearTest_iff ..).mpr ⟨hc1, hc2, hGB_lin⟩,
    (cbfLinearTest_iff ..).mpr ⟨hc1, hc2, hGU_lin⟩, hlim_bdd, hlim_unbdd⟩

end IndeterminateRegime

end Papers.arxiv_2306_07398

end
