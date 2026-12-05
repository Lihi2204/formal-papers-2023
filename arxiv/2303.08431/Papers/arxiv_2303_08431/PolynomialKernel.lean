module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2303_08431.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kernel Basis Examples: Sinusoidal and Polynomial Feature Maps

This module formalizes the two kernel basis examples following Assumption 4.1 in Section 4 of
`arXiv:2303.08431v1`:
the componentwise sinusoidal feature map `sinKernel` (`arxiv.tex:377`) and the homogeneous
polynomial feature map `polyKernel` (`\label{prop: kernel}`, `arxiv.tex:379-405`), together
with counterexamples to the unadjusted degree-zero and dimension-power claims and the
repaired closed-ball Lipschitz and gradient-Lipschitz bounds.

## Main declarations

* `Papers.arxiv_2303_08431.sinKernel`, `Papers.arxiv_2303_08431.featureAssump_sinKernel`,
  `Papers.arxiv_2303_08431.featureAssump_sinKernel_max`: sinusoidal feature map satisfying
  `FeatureAssump` with exact Lipschitz and gradient-Lipschitz constant `⨆ i, α i` (or
  `max (⨆ i, α i) 1` when `α = 0` or `n = 0`).
* `Papers.arxiv_2303_08431.polyKernel`, `Papers.arxiv_2303_08431.paperPolyLip`,
  `Papers.arxiv_2303_08431.paperPolyGradLip`, `Papers.arxiv_2303_08431.repairedPolyLip`,
  `Papers.arxiv_2303_08431.repairedPolyGradLip`: polynomial kernel map and the paper vs.
  repaired Lipschitz and gradient-Lipschitz constants.
* `Papers.arxiv_2303_08431.prop_kernel_paper_counterexample`,
  `Papers.arxiv_2303_08431.prop_kernel_paper_grad_counterexample`,
  `Papers.arxiv_2303_08431.prop_kernel_deg_zero_counterexample`,
  `Papers.arxiv_2303_08431.prop_kernel_not_global_lip`: concrete counterexamples on
  genuine `EuclideanSpace ℝ (Fin n)` vectors showing why `1 ≤ N i`, the `n ^ N i` factor, and
  restriction to `Metric.closedBall 0 M₀` are required.
* `Papers.arxiv_2303_08431.prop_kernel_repaired`: repaired polynomial-kernel regularity theorem
  on `Metric.closedBall 0 M₀`.

## Source correspondence

* `arxiv.tex`, Section 4,
  Assumption `\label{ass:feature}` (`arxiv.tex:372-377`) and Proposition `\label{prop: kernel}`
  (`arxiv.tex:379-405`), `arXiv:2303.08431v1`.

## Formalization Notes

* In Proposition `\label{prop: kernel}` (`arxiv.tex:379-381`), allowing `N_i = 0` with `α_i > 0`
  yields `φ_i(0) = α_i ≠ 0`, violating `φ(0) = 0`; the repaired theorem assumes `1 ≤ N i`.
* The dimensional power inside both sums is `n ^ N_i` (coming from `‖w_j^i‖ = √n` across `N_i`
  factors `w_1^i, …, w_{N_i}^i ∈ {-1, 1}^n`) rather than `n^2` and `n^3`, and the polynomial
  Lipschitz bounds hold on `Metric.closedBall 0 M₀` rather than globally on `ℝ^n`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2303_08431

/-! ### 1. Sinusoidal Kernel Basis Example (`arxiv.tex:377`) -/

/-- Componentwise sinusoidal kernel `φ(x)_i = α_i * sin(x_i)` (`\label{ass:feature}`,
`arxiv.tex:377`). -/
def sinKernel {n : ℕ} (α : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ α i * Real.sin (x i)

/-- Definitional expansion of `sinKernel`. -/
theorem sinKernel_def {n : ℕ} (α : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sinKernel α x = WithLp.toLp 2 fun i ↦ α i * Real.sin (x i) := by
  rfl

@[simp]
theorem sinKernel_apply {n : ℕ} (α : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    sinKernel α x i = α i * Real.sin (x i) := by
  rfl

@[simp]
theorem sinKernel_zero {n : ℕ} (α : Fin n → ℝ) : sinKernel α 0 = 0 := by
  ext i
  simp

private def sinKernelCLM {n : ℕ} (c : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      c i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))

private lemma sinKernelCLM_apply {n : ℕ} (c : Fin n → ℝ)
    (h : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    sinKernelCLM c h i = c i * h i := by
  rfl

private lemma hasFDerivAt_sinKernel {n : ℕ} (α : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (sinKernel α) (sinKernelCLM fun i ↦ α i * Real.cos (x i)) x := by
  have hcoord : ∀ i : Fin n,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ α i * Real.sin (y i))
        ((α i * Real.cos (x i)) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro i
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
    have hsin := (Real.hasDerivAt_sin (x i)).hasFDerivAt.comp x hproj
    refine (hsin.const_mul (α i)).congr_fderiv ?_
    ext v
    simp
    ring
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_pi.mpr hcoord)

/-- Global differentiability of `sinKernel α`. -/
theorem differentiable_sinKernel {n : ℕ} (α : Fin n → ℝ) : Differentiable ℝ (sinKernel α) :=
  fun x ↦ (hasFDerivAt_sinKernel α x).differentiableAt

/-- Coordinate evaluation of the Fréchet derivative of `sinKernel α`. -/
theorem fderiv_sinKernel_apply {n : ℕ} (α : Fin n → ℝ) (x h : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    fderiv ℝ (sinKernel α) x h i = α i * Real.cos (x i) * h i := by
  rw [(hasFDerivAt_sinKernel α x).fderiv]
  exact sinKernelCLM_apply (fun j ↦ α j * Real.cos (x j)) h i

private lemma iSup_nonneg_of_nonneg {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) :
    0 ≤ ⨆ i, α i := by
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i⟩ := hn
    exact (hα i).trans (le_ciSup (Set.finite_range α).bddAbove i)
  · have := not_nonempty_iff.mp hn
    simp

/-- Exact Lipschitz bound on `sinKernel α` with constant `⨆ i, α i`. -/
theorem lip_sinKernel {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖sinKernel α x - sinKernel α y‖ ≤ (⨆ i, α i) * ‖x - y‖ := by
  set B : ℝ := ⨆ i, α i
  have hB : 0 ≤ B := iSup_nonneg_of_nonneg hα
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : |α i * Real.sin (x i) - α i * Real.sin (y i)| ≤ B * |x i - y i| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (hα i)]
    exact mul_le_mul (le_ciSup (Set.finite_range α).bddAbove i)
      (Real.abs_sin_sub_sin_le (x i) (y i)) (abs_nonneg _) hB
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  simpa only [PiLp.sub_apply, sinKernel_apply] using hsq

/-- Exact gradient-Lipschitz bound on `sinKernel α` with constant `⨆ i, α i`. -/
theorem gradLip_sinKernel {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (sinKernel α) x - fderiv ℝ (sinKernel α) y‖ ≤ (⨆ i, α i) * ‖x - y‖ := by
  set B : ℝ := ⨆ i, α i
  have hB : 0 ≤ B := iSup_nonneg_of_nonneg hα
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (norm_nonneg _)) fun h ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hB (norm_nonneg _)) (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : ((fderiv ℝ (sinKernel α) x - fderiv ℝ (sinKernel α) y) h) i =
      α i * (Real.cos (x i) - Real.cos (y i)) * h i := by
    simp only [FunLike.coe_sub, Pi.sub_apply, PiLp.sub_apply, fderiv_sinKernel_apply]
    ring
  have hcos : |Real.cos (x i) - Real.cos (y i)| ≤ ‖x - y‖ := by
    refine (Real.abs_cos_sub_cos_le (x i) (y i)).trans ?_
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have hle : |α i * (Real.cos (x i) - Real.cos (y i)) * h i| ≤ B * ‖x - y‖ * |h i| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hα i)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_ciSup (Set.finite_range α).bddAbove i) hcos (abs_nonneg _) hB)
      (abs_nonneg _)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
  simp only [sq_abs, mul_pow] at hsq
  rw [hcoord]
  simpa only [mul_pow] using hsq

/-- `sinKernel α` satisfies `FeatureAssump` with sharp constants `ℓ = ℓ' = ⨆ i, α i` whenever
`∀ i, 0 ≤ α i` and `0 < ⨆ i, α i` (`\label{ass:feature}`, `arxiv.tex:377`). -/
theorem featureAssump_sinKernel {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hpos : 0 < ⨆ i, α i) :
    FeatureAssump (sinKernel α) (⨆ i, α i) (⨆ i, α i) :=
  featureAssump_iff.mpr
    ⟨hpos, hpos, differentiable_sinKernel α, sinKernel_zero α,
      lip_sinKernel hα, gradLip_sinKernel hα⟩

/-- `sinKernel α` unconditionally satisfies `FeatureAssump` with positive constants
`max (⨆ i, α i) 1` for all `α` with `∀ i, 0 ≤ α i` (`\label{ass:feature}`, `arxiv.tex:377`). -/
theorem featureAssump_sinKernel_max {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) :
    FeatureAssump (sinKernel α) (max (⨆ i, α i) 1) (max (⨆ i, α i) 1) := by
  have hpos : 0 < max (⨆ i, α i) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine featureAssump_iff.mpr ⟨hpos, hpos, differentiable_sinKernel α, sinKernel_zero α, ?_, ?_⟩
  · intro x y
    exact (lip_sinKernel hα x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro x y
    exact (gradLip_sinKernel hα x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-! ### 2. Polynomial Kernel Basis and Lipschitz Constants (`arxiv.tex:379-381`) -/

/-- Polynomial kernel basis `φ(x)_i = α_i * ∏_{j=1}^{N_i} xᵀ w_j^i` (`\label{prop: kernel}`,
`arxiv.tex:379-381`). -/
def polyKernel {n d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ)
    (w : (i : Fin d) → Fin (N i) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ α i * ∏ j : Fin (N i), ∑ k : Fin n, x k * w i j k

/-- Definitional expansion of `polyKernel`. -/
theorem polyKernel_def {n d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ)
    (w : (i : Fin d) → Fin (N i) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyKernel N α w x =
      WithLp.toLp 2 fun i ↦ α i * ∏ j : Fin (N i), ∑ k : Fin n, x k * w i j k := by
  rfl

@[simp]
theorem polyKernel_apply {n d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ)
    (w : (i : Fin d) → Fin (N i) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin d) :
    polyKernel N α w x i = α i * ∏ j : Fin (N i), ∑ k : Fin n, x k * w i j k := by
  rfl

/-- `polyKernel N α w 0 = 0` whenever every degree `N i` is at least `1`. -/
theorem polyKernel_zero {n d : ℕ} {N : Fin d → ℕ} (hN : ∀ i, 1 ≤ N i) (α : Fin d → ℝ)
    (w : (i : Fin d) → Fin (N i) → Fin n → ℝ) :
    polyKernel N α w 0 = 0 := by
  ext i
  have hprod : (∏ j : Fin (N i), ∑ k : Fin n, (0 : EuclideanSpace ℝ (Fin n)) k * w i j k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, hN i⟩ : Fin (N i))) (by simp)
  rw [polyKernel_apply, hprod, mul_zero]
  rfl

/-- Paper Lipschitz formula `(∑ i, n^2 * α_i^2 * N_i^2 * M₀^{2(N_i - 1)})^{1/2}`
(`\label{prop: kernel}`, `arxiv.tex:380`). -/
def paperPolyLip (n : ℕ) {d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ) (M₀ : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (n : ℝ) ^ 2 * α i ^ 2 * (N i : ℝ) ^ 2 * M₀ ^ (2 * (N i - 1)))

/-- Definitional expansion of `paperPolyLip`. -/
theorem paperPolyLip_def (n : ℕ) {d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ) (M₀ : ℝ) :
    paperPolyLip n N α M₀ =
      Real.sqrt
        (∑ i : Fin d, (n : ℝ) ^ 2 * α i ^ 2 * (N i : ℝ) ^ 2 * M₀ ^ (2 * (N i - 1))) := by
  rfl

/-- Nonnegativity of `paperPolyLip`. -/
theorem paperPolyLip_nonneg (n : ℕ) {d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ) (M₀ : ℝ) :
    0 ≤ paperPolyLip n N α M₀ :=
  Real.sqrt_nonneg _

/-- Paper gradient-Lipschitz formula
`(∑ i, n^3 * α_i^2 * N_i^2 * (N_i - 1)^2 * M₀^{2(N_i - 2)})^{1/2}`
(`\label{prop: kernel}`, `arxiv.tex:380`). -/
def paperPolyGradLip (n : ℕ) {d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ) (M₀ : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d,
    (n : ℝ) ^ 3 * α i ^ 2 * (N i : ℝ) ^ 2 * ((N i : ℝ) - 1) ^ 2 * M₀ ^ (2 * (N i - 2)))

/-- Definitional expansion of `paperPolyGradLip`. -/
theorem paperPolyGradLip_def (n : ℕ) {d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ) (M₀ : ℝ) :
    paperPolyGradLip n N α M₀ =
      Real.sqrt (∑ i : Fin d,
        (n : ℝ) ^ 3 * α i ^ 2 * (N i : ℝ) ^ 2 * ((N i : ℝ) - 1) ^ 2 *
          M₀ ^ (2 * (N i - 2))) := by
  rfl

/-- Nonnegativity of `paperPolyGradLip`. -/
theorem paperPolyGradLip_nonneg (n : ℕ) {d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ) (M₀ : ℝ) :
    0 ≤ paperPolyGradLip n N α M₀ :=
  Real.sqrt_nonneg _

/-- Repaired Lipschitz constant `(∑ i, n^{N_i} * α_i^2 * N_i^2 * M₀^{2(N_i - 1)})^{1/2}` for
`polyKernel` on `Metric.closedBall 0 M₀`. -/
def repairedPolyLip (n : ℕ) {d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ) (M₀ : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (n : ℝ) ^ N i * α i ^ 2 * (N i : ℝ) ^ 2 * M₀ ^ (2 * (N i - 1)))

/-- Definitional expansion of `repairedPolyLip`. -/
theorem repairedPolyLip_def (n : ℕ) {d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ) (M₀ : ℝ) :
    repairedPolyLip n N α M₀ =
      Real.sqrt
        (∑ i : Fin d, (n : ℝ) ^ N i * α i ^ 2 * (N i : ℝ) ^ 2 * M₀ ^ (2 * (N i - 1))) := by
  rfl

/-- Nonnegativity of `repairedPolyLip`. -/
theorem repairedPolyLip_nonneg (n : ℕ) {d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ) (M₀ : ℝ) :
    0 ≤ repairedPolyLip n N α M₀ :=
  Real.sqrt_nonneg _

/-- Repaired gradient-Lipschitz constant
`(∑ i, n^{N_i} * α_i^2 * N_i^2 * (N_i - 1)^2 * M₀^{2(N_i - 2)})^{1/2}` for `polyKernel` on
`Metric.closedBall 0 M₀`. -/
def repairedPolyGradLip (n : ℕ) {d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ) (M₀ : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d,
    (n : ℝ) ^ N i * α i ^ 2 * (N i : ℝ) ^ 2 * ((N i : ℝ) - 1) ^ 2 * M₀ ^ (2 * (N i - 2)))

/-- Definitional expansion of `repairedPolyGradLip`. -/
theorem repairedPolyGradLip_def (n : ℕ) {d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ) (M₀ : ℝ) :
    repairedPolyGradLip n N α M₀ =
      Real.sqrt (∑ i : Fin d,
        (n : ℝ) ^ N i * α i ^ 2 * (N i : ℝ) ^ 2 * ((N i : ℝ) - 1) ^ 2 *
          M₀ ^ (2 * (N i - 2))) := by
  rfl

/-- Nonnegativity of `repairedPolyGradLip`. -/
theorem repairedPolyGradLip_nonneg (n : ℕ) {d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ) (M₀ : ℝ) :
    0 ≤ repairedPolyGradLip n N α M₀ :=
  Real.sqrt_nonneg _

/-! ### 3. Counterexamples to Unadjusted Paper Constants, Degree Zero, and Global Bounds -/

/-- Counterexample refuting the degree-zero normalization claim in `\label{prop: kernel}`
(`arxiv.tex:380`): for `N = ![0]`, `α = ![1]`, `w = 1`, all standing hypotheses hold yet
`polyKernel N α w 0 ≠ 0`. -/
theorem prop_kernel_deg_zero_counterexample (n : ℕ) :
    let N : Fin 1 → ℕ := ![0]
    let α : Fin 1 → ℝ := ![1]
    let w : (i : Fin 1) → Fin (N i) → Fin n → ℝ := 1
    (∀ i, 0 ≤ α i) ∧ (∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ)) ∧
      polyKernel N α w 0 ≠ 0 := by
  intro N α w
  refine ⟨fun i ↦ ?_, fun i j k ↦ ?_, fun h0 ↦ ?_⟩
  · fin_cases i; norm_num [α]
  · exact Fin.elim0 (by simpa [N] using j)
  · have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    have hval : polyKernel N α w 0 0 = 1 := by
      have hempty : IsEmpty (Fin (N 0)) := by simp [N]
      simp [polyKernel_apply, α]
    have hz : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
    linarith

/-- Counterexample refuting global `FeatureAssump` on all of `ℝ^n` for `polyKernel` when a degree
is at least `2`: for `n = 1`, `d = 1`, `N = ![2]`, `α = ![1]`, `w = 1`, `polyKernel N α w` has no
global Lipschitz constant `ℓ` on `ℝ^1`. -/
theorem prop_kernel_not_global_lip :
    let N : Fin 1 → ℕ := ![2]
    let α : Fin 1 → ℝ := ![1]
    let w : (i : Fin 1) → Fin (N i) → Fin 1 → ℝ := 1
    (∀ i, 1 ≤ N i) ∧ (∀ i, 0 ≤ α i) ∧ (∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ)) ∧
      ¬ ∃ ℓ : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 1),
        ‖polyKernel N α w x - polyKernel N α w y‖ ≤ ℓ * ‖x - y‖ := by
  intro N α w
  refine ⟨fun i ↦ by fin_cases i; simp [N], fun i ↦ by fin_cases i; simp [α],
    fun _ _ _ ↦ Or.inr rfl, ?_⟩
  rintro ⟨ℓ, hℓ⟩
  let t : ℝ := max ℓ 0 + 1
  have ht_pos : 0 < t := by positivity
  let x : EuclideanSpace ℝ (Fin 1) := !₂[t]
  have hspec := hℓ x 0
  have hx_norm : ‖x - 0‖ = t := by
    rw [sub_zero]
    refine (sq_eq_sq₀ (norm_nonneg x) ht_pos.le).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [x]
  have hpk_norm : ‖polyKernel N α w x - polyKernel N α w 0‖ = t ^ 2 := by
    rw [polyKernel_zero (fun i ↦ by fin_cases i; simp [N]) α w, sub_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg t)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp only [polyKernel_apply, N, α, w]
    norm_num [Fin.prod_univ_two, Fin.sum_univ_one, x]
  rw [hx_norm, hpk_norm] at hspec
  have hlt : ℓ * t < t ^ 2 := by
    have h1 : ℓ < t := lt_of_le_of_lt (le_max_left ℓ 0) (lt_add_one _)
    nlinarith
  exact hlt.not_ge hspec

/-- Concrete counterexample refuting the `n^2` Lipschitz bound `paperPolyLip` in
`\label{prop: kernel}` (`arxiv.tex:380`): with `n = 2`, `d = 1`, `N = ![3]`, `α = ![1]`, `M₀ = 1`,
`w = 1`, and `x = (7/10, 7/10)`, `y = (3/5, 3/5) ∈ closedBall 0 1`, `paperPolyLip = 6` yet
`6 * ‖x - y‖ < ‖polyKernel N α w x - polyKernel N α w y‖`. -/
theorem prop_kernel_paper_counterexample :
    let N : Fin 1 → ℕ := ![3]
    let α : Fin 1 → ℝ := ![1]
    let w : (i : Fin 1) → Fin (N i) → Fin 2 → ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := !₂[7 / 10, 7 / 10]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[3 / 5, 3 / 5]
    (∀ i, 1 ≤ N i) ∧ (∀ i, 0 ≤ α i) ∧ (∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ)) ∧
      x ∈ Metric.closedBall 0 1 ∧ y ∈ Metric.closedBall 0 1 ∧
      paperPolyLip 2 N α 1 = 6 ∧
      paperPolyLip 2 N α 1 * ‖x - y‖ < ‖polyKernel N α w x - polyKernel N α w y‖ := by
  intro N α w x y
  have hN : ∀ i, 1 ≤ N i := fun i ↦ by fin_cases i; simp [N]
  have hα : ∀ i, 0 ≤ α i := fun i ↦ by fin_cases i; simp [α]
  have hw : ∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ) := fun _ _ _ ↦ Or.inr rfl
  have hx : x ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [x]
  have hy : y ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg y) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [y]
  have hL : paperPolyLip 2 N α 1 = 6 := by
    rw [paperPolyLip_def, Fin.sum_univ_one]
    have h36 : ((2 : ℕ) : ℝ) ^ 2 * α 0 ^ 2 * (N 0 : ℝ) ^ 2 * 1 ^ (2 * (N 0 - 1)) = (6 : ℝ) ^ 2 := by
      norm_num [N, α]
    rw [h36, Real.sqrt_sq (by positivity)]
  have hlt : paperPolyLip 2 N α 1 * ‖x - y‖ < ‖polyKernel N α w x - polyKernel N α w y‖ := by
    rw [hL]
    refine (sq_lt_sq₀ (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, polyKernel_apply, N, α, w]
    norm_num [Fin.sum_univ_two, Fin.prod_univ_three, x, y]
  exact ⟨hN, hα, hw, hx, hy, hL, hlt⟩

/-- Negation of the universal `paperPolyLip` bound stated in `\label{prop: kernel}`. -/
theorem not_prop_kernel_paperPolyLip :
    ¬ (∀ (n d : ℕ) (N : Fin d → ℕ) (α : Fin d → ℝ)
      (w : (i : Fin d) → Fin (N i) → Fin n → ℝ) (M₀ : ℝ),
      0 ≤ M₀ → (∀ i, 1 ≤ N i) → (∀ i, 0 ≤ α i) →
      (∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ)) →
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M₀,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M₀,
      ‖polyKernel N α w x - polyKernel N α w y‖ ≤ paperPolyLip n N α M₀ * ‖x - y‖) := by
  intro h
  obtain ⟨hN, hα, hw, hx, hy, _, hlt⟩ := prop_kernel_paper_counterexample
  exact hlt.not_ge (h 2 1 ![3] ![1] 1 1 zero_le_one hN hα hw _ hx _ hy)

/-! ### 4. Differentiability, Gradient Counterexample, and Repaired Bounds -/

private def polyKernelCoordFDeriv {n : ℕ} (m : ℕ) (α : ℝ) (w : Fin m → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  α • ∑ j : Fin m,
    (∏ k ∈ Finset.univ.erase j, ∑ r : Fin n, x r * w k r) •
      ∑ r : Fin n, w j r • (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

private lemma polyKernelCoordFDeriv_apply {n : ℕ} (m : ℕ) (α : ℝ) (w : Fin m → Fin n → ℝ)
    (x h : EuclideanSpace ℝ (Fin n)) :
    polyKernelCoordFDeriv m α w x h =
      α * ∑ j : Fin m,
        (∏ k ∈ Finset.univ.erase j, ∑ r : Fin n, x r * w k r) * ∑ r : Fin n, h r * w j r := by
  simp only [polyKernelCoordFDeriv, FunLike.coe_smul, FunLike.coe_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply]
  refine congrArg (α * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma hasFDerivAt_polyKernelCoord {n : ℕ} (m : ℕ) (α : ℝ) (w : Fin m → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦
        α * ∏ j : Fin m, ∑ k : Fin n, z k * w j k)
      (polyKernelCoordFDeriv m α w x) x := by
  have hlin : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ r : Fin n, z r * w j r)
        (∑ r : Fin n, w j r • (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
    intro j _
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      ∑ r : Fin n, w j r • (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    have hL : (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ r : Fin n, z r * w j r) = L := by
      ext z
      simp [L, mul_comm]
    rw [hL]
    exact L.hasFDerivAt
  have hprod := HasFDerivAt.finsetProd hlin
  simpa [polyKernelCoordFDeriv] using hprod.const_mul α

private lemma hasFDerivAt_polyKernel {n d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ)
    (w : (i : Fin d) → Fin (N i) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (polyKernel N α w)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ polyKernelCoordFDeriv (N i) (α i) (w i) x)) x :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_polyKernelCoord (N i) (α i) (w i) x)

/-- Global differentiability of `polyKernel N α w`. -/
theorem differentiable_polyKernel {n d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ)
    (w : (i : Fin d) → Fin (N i) → Fin n → ℝ) :
    Differentiable ℝ (polyKernel N α w) :=
  fun x ↦ (hasFDerivAt_polyKernel N α w x).differentiableAt

/-- Coordinate evaluation of the Fréchet derivative of `polyKernel N α w`. -/
theorem fderiv_polyKernel_apply {n d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ)
    (w : (i : Fin d) → Fin (N i) → Fin n → ℝ) (x h : EuclideanSpace ℝ (Fin n)) (i : Fin d) :
    fderiv ℝ (polyKernel N α w) x h i =
      α i * ∑ j : Fin (N i),
        (∏ k ∈ Finset.univ.erase j, ∑ r : Fin n, x r * w i k r) *
          ∑ r : Fin n, h r * w i j r := by
  rw [(hasFDerivAt_polyKernel N α w x).fderiv]
  exact polyKernelCoordFDeriv_apply (N i) (α i) (w i) x h

/-- Counterexample refuting the `n^3` gradient-Lipschitz bound `paperPolyGradLip` in
`\label{prop: kernel}` (`arxiv.tex:380`): with `n = 2`, `d = 1`, `N = ![4]`, `α = ![1]`, `M₀ = 1`,
`w = 1`, and `x = (7/10, 7/10)`, `y = (3/5, 3/5) ∈ closedBall 0 1`,
`paperPolyGradLip * ‖x - y‖ < ‖fderiv ℝ (polyKernel N α w) x - fderiv ℝ (polyKernel N α w) y‖`. -/
theorem prop_kernel_paper_grad_counterexample :
    let N : Fin 1 → ℕ := ![4]
    let α : Fin 1 → ℝ := ![1]
    let w : (i : Fin 1) → Fin (N i) → Fin 2 → ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := !₂[7 / 10, 7 / 10]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[3 / 5, 3 / 5]
    (∀ i, 1 ≤ N i) ∧ (∀ i, 0 ≤ α i) ∧ (∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ)) ∧
      x ∈ Metric.closedBall 0 1 ∧ y ∈ Metric.closedBall 0 1 ∧
      paperPolyGradLip 2 N α 1 * ‖x - y‖ <
        ‖fderiv ℝ (polyKernel N α w) x - fderiv ℝ (polyKernel N α w) y‖ := by
  intro N α w x y
  have hN : ∀ i, 1 ≤ N i := fun i ↦ by fin_cases i; simp [N]
  have hα : ∀ i, 0 ≤ α i := fun i ↦ by fin_cases i; simp [α]
  have hw : ∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ) := fun _ _ _ ↦ Or.inr rfl
  have hx : x ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [x]
  have hy : y ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg y) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [y]
  let h : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hdiff_sq : ‖(fderiv ℝ (polyKernel N α w) x - fderiv ℝ (polyKernel N α w) y) h‖ ^ 2 =
      (1016 / 125 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp only [FunLike.coe_sub, Pi.sub_apply, PiLp.sub_apply, fderiv_polyKernel_apply,
      N, α, w]
    norm_num [Fin.sum_univ_four, Fin.sum_univ_two, Fin.prod_univ_four, x, y, h]
  have hrad_sq : (paperPolyGradLip 2 N α 1 * ‖x - y‖ * ‖h‖) ^ 2 <
      ‖(fderiv ℝ (polyKernel N α w) x - fderiv ℝ (polyKernel N α w) y) h‖ ^ 2 := by
    rw [hdiff_sq, mul_pow, mul_pow, paperPolyGradLip_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [N, α, x, y, h]
  have hlt_h : paperPolyGradLip 2 N α 1 * ‖x - y‖ * ‖h‖ <
      ‖(fderiv ℝ (polyKernel N α w) x - fderiv ℝ (polyKernel N α w) y) h‖ :=
    (sq_lt_sq₀ (mul_nonneg (mul_nonneg (paperPolyGradLip_nonneg _ _ _ _) (norm_nonneg _))
      (norm_nonneg _)) (norm_nonneg _)).mp hrad_sq
  have hlt : paperPolyGradLip 2 N α 1 * ‖x - y‖ <
      ‖fderiv ℝ (polyKernel N α w) x - fderiv ℝ (polyKernel N α w) y‖ := by
    by_contra hle
    push Not at hle
    have hbd := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (polyKernel N α w) x - fderiv ℝ (polyKernel N α w) y) h
    have hmul := mul_le_mul_of_nonneg_right hle (norm_nonneg h)
    linarith
  exact ⟨hN, hα, hw, hx, hy, hlt⟩

/-- Negation of the universal `paperPolyGradLip` bound stated in `\label{prop: kernel}`. -/
theorem not_prop_kernel_paperPolyGradLip :
    ¬ (∀ (n d : ℕ) (N : Fin d → ℕ) (α : Fin d → ℝ)
      (w : (i : Fin d) → Fin (N i) → Fin n → ℝ) (M₀ : ℝ),
      0 ≤ M₀ → (∀ i, 1 ≤ N i) → (∀ i, 0 ≤ α i) →
      (∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ)) →
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M₀,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M₀,
      ‖fderiv ℝ (polyKernel N α w) x - fderiv ℝ (polyKernel N α w) y‖ ≤
        paperPolyGradLip n N α M₀ * ‖x - y‖) := by
  intro h
  obtain ⟨hN, hα, hw, hx, hy, hlt⟩ := prop_kernel_paper_grad_counterexample
  exact hlt.not_ge (h 2 1 ![4] ![1] 1 1 zero_le_one hN hα hw _ hx _ hy)

private lemma abs_sum_mul_sign_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {v : Fin n → ℝ} (hv : ∀ k, v k ∈ ({-1, 1} : Set ℝ)) :
    |∑ k : Fin n, x k * v k| ≤ Real.sqrt n * ‖x‖ := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hinner : ∑ k : Fin n, x k * v k = ⟪u, x⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, u]
  have hu : ‖u‖ = Real.sqrt n := by
    rw [← Real.sqrt_sq (norm_nonneg u), EuclideanSpace.real_norm_sq_eq]
    congr 1
    calc
      ∑ k : Fin n, u k ^ 2 = ∑ _k : Fin n, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hvk : v k = -1 ∨ v k = 1 := by simpa using hv k
        rcases hvk with hk | hk <;> simp [u, hk]
      _ = n := by simp
  rw [hinner, ← hu]
  exact abs_real_inner_le_norm u x

private lemma abs_prod_le_pow_card {ι : Type*} (s : Finset ι) (a : ι → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (ha : ∀ l ∈ s, |a l| ≤ R) :
    |∏ l ∈ s, a l| ≤ R ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.card_insert_of_notMem hks, abs_mul, pow_succ']
    exact mul_le_mul (ha k (Finset.mem_insert_self k s))
      (ih fun l hl ↦ ha l (Finset.mem_insert_of_mem hl)) (abs_nonneg _) hR

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (ha : ∀ k ∈ s, |a k| ≤ R) (hb : ∀ k ∈ s, |b k| ≤ R)
    (hab : ∀ k ∈ s, |a k - b k| ≤ δ) :
    |∏ k ∈ s, a k - ∏ k ∈ s, b k| ≤ (s.card : ℝ) * R ^ (s.card - 1) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.prod_insert hks, Finset.card_insert_of_notMem hks]
    have ha' : ∀ l ∈ s, |a l| ≤ R := fun l hl ↦ ha l (Finset.mem_insert_of_mem hl)
    have hb' : ∀ l ∈ s, |b l| ≤ R := fun l hl ↦ hb l (Finset.mem_insert_of_mem hl)
    have hab' : ∀ l ∈ s, |a l - b l| ≤ δ := fun l hl ↦ hab l (Finset.mem_insert_of_mem hl)
    have hprod_a : |∏ l ∈ s, a l| ≤ R ^ s.card := abs_prod_le_pow_card s a hR ha'
    have hsplit : a k * ∏ l ∈ s, a l - b k * ∏ l ∈ s, b l =
        (a k - b k) * ∏ l ∈ s, a l + b k * (∏ l ∈ s, a l - ∏ l ∈ s, b l) := by
      ring
    have htri : |a k * ∏ l ∈ s, a l - b k * ∏ l ∈ s, b l| ≤
        |a k - b k| * |∏ l ∈ s, a l| + |b k| * |∏ l ∈ s, a l - ∏ l ∈ s, b l| := by
      rw [hsplit, ← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    have hterm1 : |a k - b k| * |∏ l ∈ s, a l| ≤ δ * R ^ s.card :=
      mul_le_mul (hab k (Finset.mem_insert_self k s)) hprod_a (abs_nonneg _) hδ
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hab k (Finset.mem_insert_self k ∅)
    · have hcard : 1 ≤ s.card := Finset.Nonempty.card_pos hne
      have hpow : R * R ^ (s.card - 1) = R ^ s.card := by
        rw [← pow_succ', Nat.sub_add_cancel hcard]
      have hterm2 : |b k| * |∏ l ∈ s, a l - ∏ l ∈ s, b l| ≤
          (s.card : ℝ) * R ^ s.card * δ := by
        calc
          |b k| * |∏ l ∈ s, a l - ∏ l ∈ s, b l|
              ≤ R * ((s.card : ℝ) * R ^ (s.card - 1) * δ) :=
            mul_le_mul (hb k (Finset.mem_insert_self k s)) (ih ha' hb' hab') (abs_nonneg _) hR
          _ = (s.card : ℝ) * (R * R ^ (s.card - 1)) * δ := by ring
          _ = (s.card : ℝ) * R ^ s.card * δ := by rw [hpow]
      have hcast : ((s.card + 1 : ℕ) : ℝ) * R ^ (s.card + 1 - 1) * δ =
          δ * R ^ s.card + (s.card : ℝ) * R ^ s.card * δ := by
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
      exact (htri.trans (add_le_add hterm1 hterm2)).trans_eq hcast.symm

private lemma abs_sum_mul_sign_closedBall_le {n : ℕ} {M₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 M₀)
    {v : Fin n → ℝ} (hv : ∀ k, v k ∈ ({-1, 1} : Set ℝ)) :
    |∑ k : Fin n, x k * v k| ≤ Real.sqrt n * M₀ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact (abs_sum_mul_sign_le x hv).trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg n))

private lemma abs_polyCoord_sub_le {n m : ℕ} {α M₀ : ℝ} {w : Fin m → Fin n → ℝ}
    (hM₀ : 0 ≤ M₀) (hα : 0 ≤ α) (hw : ∀ j k, w j k ∈ ({-1, 1} : Set ℝ))
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall 0 M₀) (hy : y ∈ Metric.closedBall 0 M₀) :
    |α * ∏ j : Fin m, ∑ k : Fin n, x k * w j k -
        α * ∏ j : Fin m, ∑ k : Fin n, y k * w j k| ≤
      Real.sqrt n ^ m * α * (m : ℝ) * M₀ ^ (m - 1) * ‖x - y‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hprod := abs_prod_sub_prod_le (Finset.univ : Finset (Fin m))
      (fun j ↦ ∑ k : Fin n, x k * w j k) (fun j ↦ ∑ k : Fin n, y k * w j k)
      (R := Real.sqrt n * M₀) (δ := Real.sqrt n * ‖x - y‖)
      (mul_nonneg (Real.sqrt_nonneg n) hM₀) (mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg _))
      (fun j _ ↦ abs_sum_mul_sign_closedBall_le hx (hw j))
      (fun j _ ↦ abs_sum_mul_sign_closedBall_le hy (hw j))
      (fun j _ ↦ by
        simpa [← Finset.sum_sub_distrib, ← sub_mul] using
          abs_sum_mul_sign_le (x - y) (hw j))
    rw [Finset.card_univ, Fintype.card_fin] at hprod
    rw [← mul_sub, abs_mul, abs_of_nonneg hα]
    refine (mul_le_mul_of_nonneg_left hprod hα).trans_eq ?_
    rw [mul_pow, show Real.sqrt n ^ m = Real.sqrt n ^ (m - 1) * Real.sqrt n from by
      rw [← pow_succ, Nat.sub_add_cancel hm]]
    ring

private lemma abs_polyCoord_fderiv_sub_le {n m : ℕ} {α M₀ : ℝ} {w : Fin m → Fin n → ℝ}
    (hM₀ : 0 ≤ M₀) (hα : 0 ≤ α) (hw : ∀ j k, w j k ∈ ({-1, 1} : Set ℝ))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 M₀)
    (hy : y ∈ Metric.closedBall 0 M₀) (h : EuclideanSpace ℝ (Fin n)) :
    |α * ∑ j : Fin m,
        ((∏ k ∈ Finset.univ.erase j, ∑ r : Fin n, x r * w k r) -
          (∏ k ∈ Finset.univ.erase j, ∑ r : Fin n, y r * w k r)) *
          ∑ r : Fin n, h r * w j r| ≤
      Real.sqrt n ^ m * α * (m : ℝ) * ((m : ℝ) - 1) * M₀ ^ (m - 2) * ‖x - y‖ * ‖h‖ := by
  rcases lt_or_ge m 2 with hm2 | hm2
  · have hzero : ∀ j : Fin m, (Finset.univ.erase j : Finset (Fin m)) = ∅ := by
      intro j
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_not]
      omega
    have hsum0 : ∑ j : Fin m,
        ((∏ k ∈ Finset.univ.erase j, ∑ r : Fin n, x r * w k r) -
          (∏ k ∈ Finset.univ.erase j, ∑ r : Fin n, y r * w k r)) *
          ∑ r : Fin n, h r * w j r = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hzero j]
    rw [hsum0, mul_zero, abs_zero]
    have hm_le : m = 0 ∨ m = 1 := by omega
    rcases hm_le with rfl | rfl <;> simp
  · have hm_pos : 1 ≤ m := by omega
    have hterm : ∀ j : Fin m,
        |((∏ k ∈ Finset.univ.erase j, ∑ r : Fin n, x r * w k r) -
            (∏ k ∈ Finset.univ.erase j, ∑ r : Fin n, y r * w k r)) *
            ∑ r : Fin n, h r * w j r| ≤
          Real.sqrt n ^ m * ((m : ℝ) - 1) * M₀ ^ (m - 2) * ‖x - y‖ * ‖h‖ := by
      intro j
      have hcard : (Finset.univ.erase j : Finset (Fin m)).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      have hprod := abs_prod_sub_prod_le (Finset.univ.erase j)
        (fun k ↦ ∑ r : Fin n, x r * w k r) (fun k ↦ ∑ r : Fin n, y r * w k r)
        (R := Real.sqrt n * M₀) (δ := Real.sqrt n * ‖x - y‖)
        (mul_nonneg (Real.sqrt_nonneg n) hM₀) (mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg _))
        (fun k _ ↦ abs_sum_mul_sign_closedBall_le hx (hw k))
        (fun k _ ↦ abs_sum_mul_sign_closedBall_le hy (hw k))
        (fun k _ ↦ by
          simpa [← Finset.sum_sub_distrib, ← sub_mul] using
            abs_sum_mul_sign_le (x - y) (hw k))
      rw [hcard, show m - 1 - 1 = m - 2 by omega, Nat.cast_sub hm_pos, Nat.cast_one] at hprod
      have hm1_nn : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm_pos)
      rw [abs_mul]
      refine (mul_le_mul hprod (abs_sum_mul_sign_le h (hw j)) (abs_nonneg _)
        (by positivity)).trans_eq ?_
      rw [mul_pow, show Real.sqrt n ^ m = Real.sqrt n ^ (m - 2) * Real.sqrt n * Real.sqrt n from by
        rw [← pow_succ, ← pow_succ, show m - 2 + 1 + 1 = m by omega]]
      ring
    rw [abs_mul, abs_of_nonneg hα]
    have hsum := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    refine (mul_le_mul_of_nonneg_left hsum hα).trans_eq ?_
    ring

/-- Repaired Lipschitz bound on `Metric.closedBall 0 M₀` for `polyKernel N α w`. -/
theorem lipOn_polyKernel_closedBall {n d : ℕ} {N : Fin d → ℕ} {α : Fin d → ℝ}
    {w : (i : Fin d) → Fin (N i) → Fin n → ℝ} {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hα : ∀ i, 0 ≤ α i) (hw : ∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ))
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall 0 M₀) (hy : y ∈ Metric.closedBall 0 M₀) :
    ‖polyKernel N α w x - polyKernel N α w y‖ ≤ repairedPolyLip n N α M₀ * ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (repairedPolyLip_nonneg n N α M₀) (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, repairedPolyLip_def,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord := abs_polyCoord_sub_le hM₀ (hα i) (hw i) hx hy
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcoord 2
  rw [sq_abs] at hsq
  have hpow : (Real.sqrt n ^ N i) ^ 2 = (n : ℝ) ^ N i := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hM : (M₀ ^ (N i - 1)) ^ 2 = M₀ ^ (2 * (N i - 1)) := by
    rw [← pow_mul, mul_comm]
  simpa only [PiLp.sub_apply, polyKernel_apply, mul_pow, hpow, hM] using hsq

/-- Repaired gradient-Lipschitz bound on `Metric.closedBall 0 M₀` for `polyKernel N α w`. -/
theorem gradLipOn_polyKernel_closedBall {n d : ℕ} {N : Fin d → ℕ} {α : Fin d → ℝ}
    {w : (i : Fin d) → Fin (N i) → Fin n → ℝ} {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hα : ∀ i, 0 ≤ α i) (hw : ∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ))
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall 0 M₀) (hy : y ∈ Metric.closedBall 0 M₀) :
    ‖fderiv ℝ (polyKernel N α w) x - fderiv ℝ (polyKernel N α w) y‖ ≤
      repairedPolyGradLip n N α M₀ * ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (repairedPolyGradLip_nonneg n N α M₀) (norm_nonneg _)) fun h ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (repairedPolyGradLip_nonneg n N α M₀) (norm_nonneg _))
      (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, mul_pow, repairedPolyGradLip_def,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun (i : Fin d) _ ↦ ?_
  have hcoord_eq : ((fderiv ℝ (polyKernel N α w) x - fderiv ℝ (polyKernel N α w) y) h) i =
      α i * ∑ j : Fin (N i),
        ((∏ k ∈ Finset.univ.erase j, ∑ r : Fin n, x r * w i k r) -
          (∏ k ∈ Finset.univ.erase j, ∑ r : Fin n, y r * w i k r)) *
          ∑ r : Fin n, h r * w i j r := by
    simp only [FunLike.coe_sub, Pi.sub_apply, PiLp.sub_apply, fderiv_polyKernel_apply,
      ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  have hcoord := abs_polyCoord_fderiv_sub_le hM₀ (hα i) (hw i) hx hy h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcoord 2
  rw [sq_abs] at hsq
  have hpow : (Real.sqrt n ^ N i) ^ 2 = (n : ℝ) ^ N i := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hM : (M₀ ^ (N i - 2)) ^ 2 = M₀ ^ (2 * (N i - 2)) := by
    rw [← pow_mul, mul_comm]
  rw [hcoord_eq]
  simpa only [mul_pow, hpow, hM] using hsq

/-- `LipschitzOnWith` formulation of `lipOn_polyKernel_closedBall`. -/
theorem lipschitzOnWith_polyKernel {n d : ℕ} {N : Fin d → ℕ} {α : Fin d → ℝ}
    {w : (i : Fin d) → Fin (N i) → Fin n → ℝ} {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hα : ∀ i, 0 ≤ α i) (hw : ∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ)) :
    LipschitzOnWith (repairedPolyLip n N α M₀).toNNReal (polyKernel N α w)
      (Metric.closedBall 0 M₀) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  rw [Real.coe_toNNReal _ (repairedPolyLip_nonneg n N α M₀)]
  exact lipOn_polyKernel_closedBall hM₀ hα hw hx hy

/-- `LipschitzOnWith` formulation of `gradLipOn_polyKernel_closedBall`. -/
theorem lipschitzOnWith_fderiv_polyKernel {n d : ℕ} {N : Fin d → ℕ} {α : Fin d → ℝ}
    {w : (i : Fin d) → Fin (N i) → Fin n → ℝ} {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (hα : ∀ i, 0 ≤ α i) (hw : ∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ)) :
    LipschitzOnWith (repairedPolyGradLip n N α M₀).toNNReal (fderiv ℝ (polyKernel N α w))
      (Metric.closedBall 0 M₀) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  rw [Real.coe_toNNReal _ (repairedPolyGradLip_nonneg n N α M₀)]
  exact gradLipOn_polyKernel_closedBall hM₀ hα hw hx hy

/-- Repaired polynomial-kernel regularity theorem (`\label{prop: kernel}`, `arxiv.tex:379-405`):
for `M₀ ≥ 0`, `∀ i, 1 ≤ N i`, `∀ i, 0 ≤ α i`, and `∀ i j k, w i j k ∈ {-1, 1}`, the polynomial
kernel basis `polyKernel N α w` vanishes at `0`, is globally differentiable, and satisfies the
`repairedPolyLip`-Lipschitz and `repairedPolyGradLip`-gradient-Lipschitz bounds on
`Metric.closedBall 0 M₀`. -/
theorem prop_kernel_repaired {n d : ℕ} (N : Fin d → ℕ) (α : Fin d → ℝ)
    (w : (i : Fin d) → Fin (N i) → Fin n → ℝ) (M₀ : ℝ)
    (hM₀ : 0 ≤ M₀) (hN : ∀ i, 1 ≤ N i) (hα : ∀ i, 0 ≤ α i)
    (hw : ∀ i j k, w i j k ∈ ({-1, 1} : Set ℝ)) :
    polyKernel N α w 0 = 0 ∧
      Differentiable ℝ (polyKernel N α w) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M₀,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M₀,
          ‖polyKernel N α w x - polyKernel N α w y‖ ≤ repairedPolyLip n N α M₀ * ‖x - y‖) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M₀,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M₀,
          ‖fderiv ℝ (polyKernel N α w) x - fderiv ℝ (polyKernel N α w) y‖ ≤
            repairedPolyGradLip n N α M₀ * ‖x - y‖) :=
  ⟨polyKernel_zero hN α w, differentiable_polyKernel N α w,
    fun _ hx _ hy ↦ lipOn_polyKernel_closedBall hM₀ hα hw hx hy,
    fun _ hx _ hy ↦ gradLipOn_polyKernel_closedBall hM₀ hα hw hx hy⟩

end Papers.arxiv_2303_08431

end
end
