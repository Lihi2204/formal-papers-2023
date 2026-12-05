module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André L. Marchildon and David W. Zingg, "A Solution to the Ill-Conditioning of Gradient-Enhanced
Covariance Matrices for Gaussian Processes", arXiv:2307.05855 (v1),
https://arxiv.org/abs/2307.05855v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_05855.RadialKernelMixtures
public import Papers.arxiv_2307_05855.AppendixBounds
public import TauCeti.Probability.Distributions.Gamma.Basic

import Papers.arxiv_2307_05855.ConditioningAndCholesky
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Rational Quadratic Gradient-Enhanced Kernel and Rosenbrock Benchmark Verification

Formalization of the anisotropic rational quadratic kernel (`Eq_kern_RatQd`, Section 6.2) and the
Rosenbrock numerical benchmark (`Eq_Rosenbrock`, `Eq_X_dataset`, `Eq_etaKgtil`, Section 6.1) of
André L. Marchildon and David W. Zingg, *A Solution to the Ill-Conditioning of Gradient-Enhanced
Covariance Matrices for Gaussian Processes* (`arXiv:2307.05855v1`), under standard Lean axioms:

- Rational quadratic kernel `rationalQuadraticKernel`, bridge to
  `TauCeti.Probability.mgf_id_gammaMeasure`, exact `HasDerivAt` first and mixed second partial
  derivatives for `α > 0`, preconditioner identification (`Eq_Pmat_gen`), Gamma scale-mixture
  positive semidefiniteness, correlation-matrix verification, and `O(n_x d)` condition-number bound.
- Dimension-general `rosenbrock` test objective (`Eq_Rosenbrock`) with uniqueness of the global
  minimizer `(1, …, 1)` for `d ≥ 2`.
- Exact 10-point `ℝ²` benchmark dataset `paperDatasetX` (`Eq_X_dataset`) with proved minimum
  pairwise Euclidean distance `v_min = √2 / 500` and quantitative verification
  `1.45 × 10⁻⁹ < etaKgtil 10 2 (10¹⁰) < 1.55 × 10⁻⁹` alongside uniform `κ₂(Σ̃_∇) ≤ 10¹⁰`.

## Main declarations

- `Papers.arxiv_2307_05855.rationalQuadraticKernel`,
  `Papers.arxiv_2307_05855.rationalQuadraticKernel_eq_mgf_gammaMeasure`,
  `Papers.arxiv_2307_05855.rationalQuadraticKernel_hasDerivAt_left`,
  `Papers.arxiv_2307_05855.rationalQuadraticKernel_hasDerivAt_right`,
  `Papers.arxiv_2307_05855.rationalQuadraticKernelDerivLeft_hasDerivAt_right`,
  `Papers.arxiv_2307_05855.rationalQuadraticGradKernelMatrix`,
  `Papers.arxiv_2307_05855.rationalQuadraticPrecondGradKernelMatrix`,
  `Papers.arxiv_2307_05855.posSemidef_rationalQuadraticGradKernelMatrix`,
  `Papers.arxiv_2307_05855.isCorrelationMatrix_rationalQuadraticPrecondGradKernelMatrix`,
  `Papers.arxiv_2307_05855.l2CondNumber_rationalQuadraticPrecondGradCovMatrix_le`.
- `Papers.arxiv_2307_05855.rosenbrock`, `Papers.arxiv_2307_05855.rosenbrock_eq_zero_iff`,
  `Papers.arxiv_2307_05855.paperDatasetX`,
  `Papers.arxiv_2307_05855.paperDatasetX_minPairwiseDist`,
  `Papers.arxiv_2307_05855.etaKgtil_paperDataset_bounds`.

## Source correspondence

- `Sections/paper_core.tex` (`arXiv:2307.05855v1`):
  - Section 6.1: `Eq_Rosenbrock` (l. 512), `Eq_X_dataset` (l. 518–526), and benchmark conditioning
    verification (l. 563–574).
  - Section 6.2: `Eq_kern_RatQd` (l. 589–595).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology
open MeasureTheory

namespace Papers.arxiv_2307_05855

private lemma scaledSqSum_symm_rq {d : ℕ} (γ x y : Fin d → ℝ) :
    (∑ i : Fin d, (γ i * (x i - y i)) ^ 2) = ∑ i : Fin d, (γ i * (y i - x i)) ^ 2 :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasDerivAt_scaledSqSum_rq {d : ℕ} (γ x y : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t ↦ ∑ l : Fin d, (γ l * (Function.update x i t l - y l)) ^ 2)
      (2 * (γ i) ^ 2 * (x i - y i)) (x i) := by
  have hterm (l : Fin d) : HasDerivAt (fun t ↦ (γ l * (Function.update x i t l - y l)) ^ 2)
      (if l = i then 2 * (γ i) ^ 2 * (x i - y i) else 0) (x i) := by
    by_cases hli : l = i
    · subst hli
      have h1 : HasDerivAt (fun t : ℝ ↦ γ l * (t - y l)) (γ l) (x l) := by
        simpa using ((hasDerivAt_id (x l)).sub_const (y l)).const_mul (γ l)
      refine ((h1.pow 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp [Function.update_self])).congr_deriv (by simp only [↓reduceIte]; ring)
    · have hc : (fun t ↦ (γ l * (Function.update x i t l - y l)) ^ 2) =
          fun _ ↦ (γ l * (x l - y l)) ^ 2 := by ext t; simp [Function.update_of_ne hli]
      rw [hc, ite_eq_right_iff.mpr fun h ↦ absurd h hli]; exact hasDerivAt_const (x i) _
  have hs := HasDerivAt.sum fun l (_ : l ∈ Finset.univ) ↦ hterm l
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs
  convert hs using 1; ext t; simp [Finset.sum_apply]

private lemma hasDerivAt_neg_sq_diff_rq {d : ℕ} (γ x y : Fin d → ℝ) (i j : Fin d) :
    HasDerivAt (fun t ↦ -(γ i) ^ 2 * (x i - Function.update y j t i))
      (if i = j then (γ i) ^ 2 else 0) (y j) := by
  by_cases hij : i = j
  · subst hij
    have h1 : HasDerivAt (fun t : ℝ ↦ x i - t) (-1) (y i) :=
      ((hasDerivAt_const (y i) (x i)).sub (hasDerivAt_id (y i))).congr_deriv (by ring)
    simpa [Function.update_self] using h1.const_mul (-(γ i) ^ 2)
  · have hc : (fun t ↦ -(γ i) ^ 2 * (x i - Function.update y j t i)) =
        fun _ ↦ -(γ i) ^ 2 * (x i - y i) := by ext t; simp [Function.update_of_ne hij]
    rw [hc, ite_eq_right_iff.mpr fun h ↦ absurd h hij]; exact hasDerivAt_const (y j) _

/-! ### Rational quadratic kernel and gradient-enhanced correlation matrix (`Eq_kern_RatQd`) -/

section RationalQuadraticKernel

/-- Anisotropic rational quadratic kernel `(1 + r² / (2 α)) ^ (-α)` (`Eq_kern_RatQd`). -/
noncomputable def rationalQuadraticKernel {d : ℕ} (α : ℝ) (γ x y : Fin d → ℝ) : ℝ :=
  (1 + (∑ i : Fin d, (γ i * (x i - y i)) ^ 2) / (2 * α)) ^ (-α)

/-- Definitional expansion of `rationalQuadraticKernel`. -/
theorem rationalQuadraticKernel_def {d : ℕ} (α : ℝ) (γ x y : Fin d → ℝ) :
    rationalQuadraticKernel α γ x y =
      (1 + (∑ i : Fin d, (γ i * (x i - y i)) ^ 2) / (2 * α)) ^ (-α) := by rfl

/-- On the diagonal `x = y`, `rationalQuadraticKernel` equals `1`. -/
@[simp, grind =]
theorem rationalQuadraticKernel_self {d : ℕ} (α : ℝ) (γ x : Fin d → ℝ) :
    rationalQuadraticKernel α γ x x = 1 := by simp [rationalQuadraticKernel_def]

/-- `rationalQuadraticKernel` is symmetric in `x` and `y`. -/
theorem rationalQuadraticKernel_symm {d : ℕ} (α : ℝ) (γ x y : Fin d → ℝ) :
    rationalQuadraticKernel α γ x y = rationalQuadraticKernel α γ y x := by
  simp only [rationalQuadraticKernel_def, scaledSqSum_symm_rq γ x y]

/-- Bridge from `rationalQuadraticKernel` to `TauCeti.Probability.mgf_id_gammaMeasure`. -/
theorem rationalQuadraticKernel_eq_mgf_gammaMeasure {d : ℕ} {α : ℝ} (hα : 0 < α)
    (γ x y : Fin d → ℝ) :
    rationalQuadraticKernel α γ x y =
      ProbabilityTheory.mgf id (ProbabilityTheory.gammaMeasure α α)
        (-(1 / 2 : ℝ) * ∑ i : Fin d, (γ i * (x i - y i)) ^ 2) := by
  have hsum_nn : 0 ≤ ∑ i : Fin d, (γ i * (x i - y i)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [TauCeti.Probability.mgf_id_gammaMeasure hα hα (by nlinarith), rationalQuadraticKernel_def]
  congr 1; field_simp [hα.ne']; ring

/-- First partial derivative `∂k_{rq}(x, y)/∂x_i`. -/
noncomputable def rationalQuadraticKernelDerivLeft {d : ℕ} (α : ℝ) (γ x y : Fin d → ℝ)
    (i : Fin d) : ℝ :=
  -(γ i) ^ 2 * (x i - y i) * (1 + (∑ l : Fin d, (γ l * (x l - y l)) ^ 2) / (2 * α)) ^ (-(α + 1))

/-- Definitional expansion of `rationalQuadraticKernelDerivLeft`. -/
theorem rationalQuadraticKernelDerivLeft_def {d : ℕ} (α : ℝ) (γ x y : Fin d → ℝ) (i : Fin d) :
    rationalQuadraticKernelDerivLeft α γ x y i = -(γ i) ^ 2 * (x i - y i) *
      (1 + (∑ l : Fin d, (γ l * (x l - y l)) ^ 2) / (2 * α)) ^ (-(α + 1)) := by rfl

/-- First partial derivative `∂k_{rq}(x, y)/∂y_j`. -/
noncomputable def rationalQuadraticKernelDerivRight {d : ℕ} (α : ℝ) (γ x y : Fin d → ℝ)
    (j : Fin d) : ℝ :=
  (γ j) ^ 2 * (x j - y j) * (1 + (∑ l : Fin d, (γ l * (x l - y l)) ^ 2) / (2 * α)) ^ (-(α + 1))

/-- Definitional expansion of `rationalQuadraticKernelDerivRight`. -/
theorem rationalQuadraticKernelDerivRight_def {d : ℕ} (α : ℝ) (γ x y : Fin d → ℝ) (j : Fin d) :
    rationalQuadraticKernelDerivRight α γ x y j = (γ j) ^ 2 * (x j - y j) *
      (1 + (∑ l : Fin d, (γ l * (x l - y l)) ^ 2) / (2 * α)) ^ (-(α + 1)) := by rfl

/-- Mixed second partial derivative `∂²k_{rq}(x, y)/(∂x_i ∂y_j)`. -/
noncomputable def rationalQuadraticKernelMixedDeriv {d : ℕ} (α : ℝ) (γ x y : Fin d → ℝ)
    (i j : Fin d) : ℝ :=
  (if i = j then (γ i) ^ 2 else 0) *
      (1 + (∑ l : Fin d, (γ l * (x l - y l)) ^ 2) / (2 * α)) ^ (-(α + 1)) -
    ((α + 1) / α) * (γ i) ^ 2 * (γ j) ^ 2 * (x i - y i) * (x j - y j) *
      (1 + (∑ l : Fin d, (γ l * (x l - y l)) ^ 2) / (2 * α)) ^ (-(α + 2))

/-- Definitional expansion of `rationalQuadraticKernelMixedDeriv`. -/
theorem rationalQuadraticKernelMixedDeriv_def {d : ℕ} (α : ℝ) (γ x y : Fin d → ℝ)
    (i j : Fin d) :
    rationalQuadraticKernelMixedDeriv α γ x y i j = (if i = j then (γ i) ^ 2 else 0) *
        (1 + (∑ l : Fin d, (γ l * (x l - y l)) ^ 2) / (2 * α)) ^ (-(α + 1)) -
      ((α + 1) / α) * (γ i) ^ 2 * (γ j) ^ 2 * (x i - y i) * (x j - y j) *
        (1 + (∑ l : Fin d, (γ l * (x l - y l)) ^ 2) / (2 * α)) ^ (-(α + 2)) := by rfl

private lemma hasDerivAt_rq_pow {d : ℕ} {α : ℝ} (hα : 0 < α) (p : ℝ) (γ x y : Fin d → ℝ)
    (i : Fin d) :
    HasDerivAt
      (fun t ↦ (1 + (∑ l : Fin d, (γ l * (Function.update x i t l - y l)) ^ 2) / (2 * α)) ^ p)
      (p * (1 + (∑ l : Fin d, (γ l * (x l - y l)) ^ 2) / (2 * α)) ^ (p - 1) *
        ((2 * (γ i) ^ 2 * (x i - y i)) / (2 * α))) (x i) := by
  set u : ℝ → ℝ := fun t ↦
    1 + (∑ l : Fin d, (γ l * (Function.update x i t l - y l)) ^ 2) / (2 * α)
  have hu_at : u (x i) = 1 + (∑ l : Fin d, (γ l * (x l - y l)) ^ 2) / (2 * α) := by
    simp [u, Function.update_eq_self]
  have hu_pos : 0 < u (x i) := by
    rw [hu_at]
    have : 0 ≤ ∑ l : Fin d, (γ l * (x l - y l)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have hu_deriv : HasDerivAt u ((2 * (γ i) ^ 2 * (x i - y i)) / (2 * α)) (x i) := by
    simpa [u] using ((hasDerivAt_scaledSqSum_rq γ x y i).div_const (2 * α)).const_add 1
  have hcomp := (Real.hasDerivAt_rpow_const (x := u (x i)) (p := p)
    (Or.inl hu_pos.ne')).comp (x i) hu_deriv
  refine hcomp.congr_deriv ?_
  rw [hu_at]

/-- Exact partial derivative `∂k_{rq}(x, y)/∂x_i` for `α > 0`. -/
theorem rationalQuadraticKernel_hasDerivAt_left {d : ℕ} {α : ℝ} (hα : 0 < α)
    (γ x y : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t ↦ rationalQuadraticKernel α γ (Function.update x i t) y)
      (rationalQuadraticKernelDerivLeft α γ x y i) (x i) := by
  refine (hasDerivAt_rq_pow hα (-α) γ x y i).congr_deriv ?_
  rw [rationalQuadraticKernelDerivLeft_def, show -α - 1 = -(α + 1) by ring]; field_simp [hα.ne']

/-- Exact partial derivative `∂k_{rq}(x, y)/∂y_j` for `α > 0`. -/
theorem rationalQuadraticKernel_hasDerivAt_right {d : ℕ} {α : ℝ} (hα : 0 < α)
    (γ x y : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun t ↦ rationalQuadraticKernel α γ x (Function.update y j t))
      (rationalQuadraticKernelDerivRight α γ x y j) (y j) := by
  rw [show (fun t ↦ rationalQuadraticKernel α γ x (Function.update y j t)) =
      fun t ↦ rationalQuadraticKernel α γ (Function.update y j t) x from
      funext fun _ ↦ rationalQuadraticKernel_symm _ _ _ _]
  refine (rationalQuadraticKernel_hasDerivAt_left hα γ y x j).congr_deriv ?_
  rw [rationalQuadraticKernelDerivLeft_def, rationalQuadraticKernelDerivRight_def,
    scaledSqSum_symm_rq γ y x]; ring

/-- Exact mixed second partial derivative `∂/∂y_j (∂k_{rq}(x, y)/∂x_i)` for `α > 0`. -/
theorem rationalQuadraticKernelDerivLeft_hasDerivAt_right {d : ℕ} {α : ℝ} (hα : 0 < α)
    (γ x y : Fin d → ℝ) (i j : Fin d) :
    HasDerivAt (fun t ↦ rationalQuadraticKernelDerivLeft α γ x (Function.update y j t) i)
      (rationalQuadraticKernelMixedDeriv α γ x y i j) (y j) := by
  have hpow : HasDerivAt
      (fun t ↦ (1 + (∑ l : Fin d, (γ l * (x l - Function.update y j t l)) ^ 2) / (2 * α)) ^
        (-(α + 1)))
      (-(α + 1) * (1 + (∑ l : Fin d, (γ l * (y l - x l)) ^ 2) / (2 * α)) ^ (-(α + 1) - 1) *
        ((2 * (γ j) ^ 2 * (y j - x j)) / (2 * α))) (y j) :=
    (hasDerivAt_rq_pow hα (-(α + 1)) γ y x j).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [scaledSqSum_symm_rq γ (Function.update y j t) x])
  refine ((hasDerivAt_neg_sq_diff_rq γ x y i j).mul hpow).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · dsimp only [Pi.mul_apply]; rw [rationalQuadraticKernelDerivLeft_def]
  · simp only [Function.update_eq_self]
    rw [rationalQuadraticKernelMixedDeriv_def, scaledSqSum_symm_rq γ y x,
      show -(α + 1) - 1 = -(α + 2) by ring]
    field_simp [hα.ne']; ring

/-- Gradient-enhanced rational quadratic kernel matrix `K_{∇,rq}(X; γ, α)`. -/
noncomputable def rationalQuadraticGradKernelMatrix {n_x d : ℕ} (α : ℝ)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | Sum.inl a, Sum.inl b => rationalQuadraticKernel α γ (X a) (X b)
    | Sum.inl a, Sum.inr (j, b) => rationalQuadraticKernelDerivRight α γ (X a) (X b) j
    | Sum.inr (i, a), Sum.inl b => rationalQuadraticKernelDerivLeft α γ (X a) (X b) i
    | Sum.inr (i, a), Sum.inr (j, b) => rationalQuadraticKernelMixedDeriv α γ (X a) (X b) i j

/-- Definitional expansion of `rationalQuadraticGradKernelMatrix`. -/
theorem rationalQuadraticGradKernelMatrix_def {n_x d : ℕ} (α : ℝ) (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) :
    rationalQuadraticGradKernelMatrix α X γ = Matrix.of fun u v ↦ match u, v with
      | Sum.inl a, Sum.inl b => rationalQuadraticKernel α γ (X a) (X b)
      | Sum.inl a, Sum.inr (j, b) => rationalQuadraticKernelDerivRight α γ (X a) (X b) j
      | Sum.inr (i, a), Sum.inl b => rationalQuadraticKernelDerivLeft α γ (X a) (X b) i
      | Sum.inr (i, a), Sum.inr (j, b) => rationalQuadraticKernelMixedDeriv α γ (X a) (X b) i j :=
  by rfl

private lemma rationalQuadraticGradKernelMatrix_eq_radial {n_x d : ℕ} (α : ℝ)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    rationalQuadraticGradKernelMatrix α X γ =
      radialGradMatrix
        (fun q ↦ (1 + q / (2 * α)) ^ (-α))
        (fun q ↦ (1 + q / (2 * α)) ^ (-(α + 1)))
        (fun q ↦ ((α + 1) / α) * (1 + q / (2 * α)) ^ (-(α + 2))) X γ := by
  ext u v; rcases u with a | ⟨i, a⟩ <;> rcases v with b | ⟨j, b⟩ <;>
    simp [rationalQuadraticGradKernelMatrix_def, radialGradMatrix_def, rationalQuadraticKernel_def,
      rationalQuadraticKernelDerivRight_def, rationalQuadraticKernelDerivLeft_def,
      rationalQuadraticKernelMixedDeriv_def]
  ring

/-- Diagonal entries of `rationalQuadraticGradKernelMatrix`. -/
theorem rationalQuadraticGradKernelMatrix_diag {n_x d : ℕ} (α : ℝ) (X : Fin n_x → Fin d → ℝ)
    (γ : Fin d → ℝ) (u : GradIdx n_x d) :
    rationalQuadraticGradKernelMatrix α X γ u u =
      match u with | Sum.inl _ => 1 | Sum.inr (i, _) => (γ i) ^ 2 := by
  rcases u with _ | ⟨_, _⟩ <;>
    simp [rationalQuadraticGradKernelMatrix_def, rationalQuadraticKernelMixedDeriv_def]

/-- For `γ ≥ 0`, `precondMatrix γ` coincides with `√(diag(K_{∇,rq}))` (`Eq_Pmat_gen`). -/
theorem precondMatrix_eq_sqrt_diag_rationalQuadraticGradKernelMatrix {n_x d : ℕ} (α : ℝ)
    (X : Fin n_x → Fin d → ℝ) {γ : Fin d → ℝ} (hγ : ∀ j, 0 ≤ γ j) :
    precondMatrix (n_x := n_x) γ =
      Matrix.diagonal fun u ↦ Real.sqrt (rationalQuadraticGradKernelMatrix α X γ u u) :=
  precondMatrix_eq_sqrt_diag_of _ hγ (rationalQuadraticGradKernelMatrix_diag α X γ)

/-- Preconditioned gradient-enhanced rational quadratic kernel matrix `K̃_{∇,rq}(X; γ, α)`. -/
noncomputable def rationalQuadraticPrecondGradKernelMatrix {n_x d : ℕ} (α : ℝ)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ :=
  rationalQuadraticGradKernelMatrix α (scaledPoints X γ) (fun _ ↦ 1)

/-- Definitional expansion of `rationalQuadraticPrecondGradKernelMatrix`. -/
theorem rationalQuadraticPrecondGradKernelMatrix_def {n_x d : ℕ} (α : ℝ)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    rationalQuadraticPrecondGradKernelMatrix α X γ =
      rationalQuadraticGradKernelMatrix α (scaledPoints X γ) (fun _ ↦ 1) := by rfl

/-- Preconditioning congruence `P⁻¹ * K_{∇,rq} * P⁻¹ = K̃_{∇,rq}` whenever `∀ j, γ j ≠ 0`. -/
theorem precond_conj_rationalQuadraticGradKernelMatrix {n_x d : ℕ} (α : ℝ)
    (X : Fin n_x → Fin d → ℝ) {γ : Fin d → ℝ} (hγ : ∀ j, γ j ≠ 0) :
    (precondMatrix (n_x := n_x) γ)⁻¹ * rationalQuadraticGradKernelMatrix α X γ *
        (precondMatrix (n_x := n_x) γ)⁻¹ =
      rationalQuadraticPrecondGradKernelMatrix α X γ := by
  rw [rationalQuadraticPrecondGradKernelMatrix_def, rationalQuadraticGradKernelMatrix_eq_radial,
    rationalQuadraticGradKernelMatrix_eq_radial]
  exact precond_conj_radialGradMatrix _ _ _ X hγ

private lemma gamma_integral_pow_mul_exp {α q : ℝ} (hα : 0 < α) (hq : 0 ≤ q) (n : ℕ) :
    (Real.Gamma (α + n) / (α ^ n * Real.Gamma α)) * (1 + q / (2 * α)) ^ (-(α + n)) =
      ∫ s : ℝ, s ^ n * Real.exp (-(1 / 2 : ℝ) * s * q) * 1
        ∂(ProbabilityTheory.gammaMeasure α α) := by
  have hαn : 0 < α + n := by positivity
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hαn hα (t := -(1 / 2 : ℝ) * q) (by nlinarith)
  change ∫ s : ℝ, Real.exp (-(1 / 2 : ℝ) * q * s) ∂(ProbabilityTheory.gammaMeasure (α + n) α) =
    (1 - -(1 / 2 : ℝ) * q / α) ^ (-(α + n)) at hmgf
  rw [show 1 - -(1 / 2 : ℝ) * q / α = 1 + q / (2 * α) by field_simp [hα.ne']; ring] at hmgf
  rw [← hmgf, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hαn hα,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα hα, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [Set.mem_Ioi] at hs; simp only [smul_eq_mul, mul_one]
  have hs_pow : s ^ (α - 1) * s ^ n = s ^ (α + n - 1) := by
    rw [← Real.rpow_natCast s n, ← Real.rpow_add hs]; congr 1; ring
  have hα_pow : α ^ (α + n) = α ^ α * α ^ n := by rw [Real.rpow_add hα, Real.rpow_natCast]
  have hg : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hgn : Real.Gamma (α + n) ≠ 0 := (Real.Gamma_pos_of_pos hαn).ne'
  rw [hα_pow, show -(1 / 2 : ℝ) * q * s = -(1 / 2 : ℝ) * s * q by ring,
    show α ^ α / Real.Gamma α * s ^ (α - 1) * Real.exp (-(α * s)) *
        (s ^ n * Real.exp (-(1 / 2 : ℝ) * s * q)) =
      α ^ α / Real.Gamma α * (s ^ (α - 1) * s ^ n) * Real.exp (-(α * s)) *
        Real.exp (-(1 / 2 : ℝ) * s * q) by ring, hs_pow]
  field_simp [hα.ne', hg, hgn]

/-- Positive semidefiniteness of `rationalQuadraticGradKernelMatrix` for `α > 0` via Gamma scale
mixture against `ProbabilityTheory.gammaMeasure α α`. -/
theorem posSemidef_rationalQuadraticGradKernelMatrix {n_x d : ℕ} {α : ℝ} (hα : 0 < α)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (rationalQuadraticGradKernelMatrix α X γ).PosSemidef := by
  rw [rationalQuadraticGradKernelMatrix_eq_radial]
  have hint (k : ℕ) (_ : k ≤ 2) (q : ℝ) (hq : 0 ≤ q) :
      Integrable (fun s : ℝ ↦ s ^ k * Real.exp (-(1 / 2 : ℝ) * s * q) * 1)
        (ProbabilityTheory.gammaMeasure α α) := by
    refine (TauCeti.Probability.integrable_pow_gammaMeasure hα hα k).mono'
      (((measurable_id.pow_const k).mul
        (((measurable_id.const_mul (-(1 / 2 : ℝ))).mul_const q).exp)).mul_const 1
        ).aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α α] with s hs
    have hexp : Real.exp (-(1 / 2 : ℝ) * s * q) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hs.le _) (Real.exp_pos _).le)
      zero_le_one), mul_one]
    exact mul_le_of_le_one_right (pow_nonneg hs.le _) hexp
  have hg : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  refine posSemidef_radialGradMatrix_of_mixture
    (μ := ProbabilityTheory.gammaMeasure α α) (scale := id) (w := fun _ ↦ 1)
    (TauCeti.Probability.ae_pos_gammaMeasure α α) (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    hint ?_ ?_ ?_ X γ
  · intro q hq; simpa [hg] using gamma_integral_pow_mul_exp hα hq 0
  · intro q hq
    have h1 := gamma_integral_pow_mul_exp hα hq 1
    rw [Nat.cast_one, Real.Gamma_add_one hα.ne'] at h1
    simpa [pow_one, mul_div_mul_right _ _ hg, div_self hα.ne'] using h1
  · intro q hq
    have h2 := gamma_integral_pow_mul_exp hα hq 2
    have hG2 : Real.Gamma (α + ((2 : ℕ) : ℝ)) = (α + 1) * (α * Real.Gamma α) := by
      rw [show α + ((2 : ℕ) : ℝ) = (α + 1) + 1 by norm_num; ring,
        Real.Gamma_add_one (by linarith), Real.Gamma_add_one hα.ne']
    rw [hG2, show (α + 1) * (α * Real.Gamma α) / (α ^ 2 * Real.Gamma α) = (α + 1) / α by
      field_simp [hα.ne', hg]] at h2
    simpa [Nat.cast_ofNat] using h2

/-- Positive semidefiniteness of `rationalQuadraticPrecondGradKernelMatrix` for `α > 0`. -/
theorem posSemidef_rationalQuadraticPrecondGradKernelMatrix {n_x d : ℕ} {α : ℝ} (hα : 0 < α)
    (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (rationalQuadraticPrecondGradKernelMatrix α X γ).PosSemidef := by
  rw [rationalQuadraticPrecondGradKernelMatrix_def]
  exact posSemidef_rationalQuadraticGradKernelMatrix hα (scaledPoints X γ) (fun _ ↦ 1)

/-- `rationalQuadraticPrecondGradKernelMatrix α X γ` is a correlation matrix for `α > 0`. -/
theorem isCorrelationMatrix_rationalQuadraticPrecondGradKernelMatrix {n_x d : ℕ} {α : ℝ}
    (hα : 0 < α) (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    IsCorrelationMatrix (rationalQuadraticPrecondGradKernelMatrix α X γ) := by
  rw [isCorrelationMatrix_iff_posSemidef_and_isStandardized]
  refine ⟨posSemidef_rationalQuadraticPrecondGradKernelMatrix hα X γ, fun u ↦ ?_⟩
  rw [rationalQuadraticPrecondGradKernelMatrix_def, rationalQuadraticGradKernelMatrix_diag]
  rcases u with _ | ⟨_, _⟩ <;> simp

/-- Trace-based `ℓ₂` condition-number bound for the preconditioned rational quadratic
gradient-enhanced covariance matrix (`Sec. 6.2`). -/
theorem l2CondNumber_rationalQuadraticPrecondGradCovMatrix_le {n_x d : ℕ} {α : ℝ} (hα : 0 < α)
    (hn : 1 ≤ n_x) {σ_K κ_max η : ℝ} (hσ : σ_K ≠ 0) (hκ : 1 < κ_max)
    (hη : etaKgtilTrace n_x d κ_max ≤ η) (X : Fin n_x → Fin d → ℝ) (γ : Fin d → ℝ) :
    (σ_K ^ 2 • (rationalQuadraticPrecondGradKernelMatrix α X γ +
      η • (1 : Matrix (GradIdx n_x d) (GradIdx n_x d) ℝ))).l2CondNumber ≤ κ_max :=
  l2CondNumber_gradIdx_correlationMatrix_le hn
    (isCorrelationMatrix_rationalQuadraticPrecondGradKernelMatrix hα X γ) hσ hκ hη

end RationalQuadraticKernel

/-! ### Rosenbrock benchmark (`Eq_Rosenbrock`) and 10-point dataset `X` (`Eq_X_dataset`) -/

section RosenbrockAndDataset

/-- The `d`-dimensional Rosenbrock test function (`Eq_Rosenbrock`). -/
def rosenbrock {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin (d - 1),
    (10 * (x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2) ^ 2 + (1 - x ⟨i.1, by omega⟩) ^ 2)

/-- Definitional expansion of `rosenbrock`. -/
theorem rosenbrock_def {d : ℕ} (x : Fin d → ℝ) :
    rosenbrock x = ∑ i : Fin (d - 1),
      (10 * (x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2) ^ 2 +
        (1 - x ⟨i.1, by omega⟩) ^ 2) := by rfl

/-- `rosenbrock x ≥ 0` everywhere. -/
theorem rosenbrock_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ rosenbrock x := by
  rw [rosenbrock_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The Rosenbrock function attains `0` at `x = (1, …, 1)`. -/
@[simp, grind =]
theorem rosenbrock_ones {d : ℕ} : rosenbrock (fun _ : Fin d ↦ (1 : ℝ)) = 0 := by
  simp [rosenbrock_def]

/-- For `d ≥ 2`, `x = (1, …, 1)` is the unique global minimizer of `rosenbrock`. -/
theorem rosenbrock_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℝ) :
    rosenbrock x = 0 ↔ ∀ j : Fin d, x j = 1 := by
  constructor
  · intro h0 j
    rw [rosenbrock_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity] at h0
    by_cases hlt : j.1 < d - 1
    · have hterm := h0 ⟨j.1, hlt⟩ (Finset.mem_univ _)
      have hsq : (1 - x j) ^ 2 = 0 := by nlinarith [sq_nonneg (x ⟨j.1 + 1, by omega⟩ - (x j) ^ 2)]
      linarith [(pow_eq_zero_iff two_ne_zero).mp hsq]
    · have hterm := h0 ⟨d - 2, by omega⟩ (Finset.mem_univ _)
      have hsq1 : (1 - x ⟨d - 2, by omega⟩) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x ⟨d - 2 + 1, by omega⟩ - (x ⟨d - 2, by omega⟩) ^ 2)]
      have hprev : x ⟨d - 2, by omega⟩ = 1 := by linarith [(pow_eq_zero_iff two_ne_zero).mp hsq1]
      have hsq2 : (x ⟨d - 2 + 1, by omega⟩ - (x ⟨d - 2, by omega⟩) ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (1 - x ⟨d - 2, by omega⟩)]
      have hdiff := (pow_eq_zero_iff two_ne_zero).mp hsq2
      rw [show j = ⟨d - 2 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; linarith
  · intro h1; rw [show x = fun _ ↦ (1 : ℝ) from funext h1, rosenbrock_ones]

private def paperDatasetInt : Fin 10 → Fin 2 → ℤ :=
  ![ ![1, 1], ![9, -3], ![7, 7], ![-9, 3], ![-5, 5],
     ![-7, -9], ![-3, -7], ![5, 9], ![3, -1], ![-1, -5] ]

/-- The 10 evaluation points in `ℝ²` from `Eq_X_dataset`. -/
noncomputable def paperDatasetX : Fin 10 → Fin 2 → ℝ :=
  ![ ![1 + 1e-3 * 1, 1 + 1e-3 * 1], ![1 + 1e-3 * 9, 1 - 1e-3 * 3],
     ![1 + 1e-3 * 7, 1 + 1e-3 * 7], ![1 - 1e-3 * 9, 1 + 1e-3 * 3],
     ![1 - 1e-3 * 5, 1 + 1e-3 * 5], ![1 - 1e-3 * 7, 1 - 1e-3 * 9],
     ![1 - 1e-3 * 3, 1 - 1e-3 * 7], ![1 + 1e-3 * 5, 1 + 1e-3 * 9],
     ![1 + 1e-3 * 3, 1 - 1e-3 * 1], ![1 - 1e-3 * 1, 1 - 1e-3 * 5] ]

/-- Definitional expansion of `paperDatasetX`. -/
theorem paperDatasetX_def :
    paperDatasetX =
      ![ ![1 + 1e-3 * 1, 1 + 1e-3 * 1], ![1 + 1e-3 * 9, 1 - 1e-3 * 3],
         ![1 + 1e-3 * 7, 1 + 1e-3 * 7], ![1 - 1e-3 * 9, 1 + 1e-3 * 3],
         ![1 - 1e-3 * 5, 1 + 1e-3 * 5], ![1 - 1e-3 * 7, 1 - 1e-3 * 9],
         ![1 - 1e-3 * 3, 1 - 1e-3 * 7], ![1 + 1e-3 * 5, 1 + 1e-3 * 9],
         ![1 + 1e-3 * 3, 1 - 1e-3 * 1], ![1 - 1e-3 * 1, 1 - 1e-3 * 5] ] := by rfl

private lemma paperDatasetX_eq_int (a : Fin 10) (j : Fin 2) :
    paperDatasetX a j = 1 + (paperDatasetInt a j : ℝ) / 1000 := by
  fin_cases a <;> fin_cases j <;> norm_num [paperDatasetX_def, paperDatasetInt]

private lemma paperDatasetInt_min_sq :
    ∀ p : Fin 10 × Fin 10, p.1 ≠ p.2 →
      (8 : ℤ) ≤ ∑ j : Fin 2, (paperDatasetInt p.1 j - paperDatasetInt p.2 j) ^ 2 := by decide

/-- Exact minimum pairwise Euclidean distance `v_min = √2 / 500` on `paperDatasetX`
(`Eq_X_dataset`), attained by points `0` and `8`. -/
theorem paperDatasetX_minPairwiseDist :
    (∀ a b : Fin 10, a ≠ b →
      Real.sqrt 2 / 500 ≤ Real.sqrt (∑ j : Fin 2, (paperDatasetX a j - paperDatasetX b j) ^ 2)) ∧
    (∃ a b : Fin 10, a ≠ b ∧
      Real.sqrt (∑ j : Fin 2, (paperDatasetX a j - paperDatasetX b j) ^ 2) =
        Real.sqrt 2 / 500) := by
  have hdiff (a b : Fin 10) : (∑ j : Fin 2, (paperDatasetX a j - paperDatasetX b j) ^ 2) =
      ((∑ j : Fin 2, (paperDatasetInt a j - paperDatasetInt b j) ^ 2 : ℤ) : ℝ) / 1000000 := by
    simp only [Fin.sum_univ_two, paperDatasetX_eq_int, Int.cast_add, Int.cast_pow, Int.cast_sub]
    ring
  have hsq_vmin : (Real.sqrt 2 / 500) ^ 2 = (8 : ℝ) / 1000000 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  constructor
  · intro a b hab
    have hint : (8 : ℝ) ≤
        ((∑ j : Fin 2, (paperDatasetInt a j - paperDatasetInt b j) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast paperDatasetInt_min_sq (a, b) hab
    rw [Real.le_sqrt (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hdiff, hsq_vmin]
    linarith
  · refine ⟨0, 8, by decide, ?_⟩
    have h08 : (∑ j : Fin 2, (paperDatasetInt 0 j - paperDatasetInt 8 j) ^ 2 : ℤ) = 8 := by decide
    rw [hdiff, h08, show ((8 : ℤ) : ℝ) / 1000000 = (Real.sqrt 2 / 500) ^ 2 by
      rw [hsq_vmin]; norm_num, Real.sqrt_sq (by positivity)]

/-- Quantitative verification of the Section 6.1 benchmark nugget (`Eq_etaKgtil` on `Eq_X_dataset`):
`1.45 × 10⁻⁹ < etaKgtil 10 2 (10 ^ 10) < 1.55 × 10⁻⁹` and `κ₂(Σ̃_∇) ≤ 10¹⁰` uniformly in `γ`. -/
theorem etaKgtil_paperDataset_bounds :
    (1.45e-9 < etaKgtil 10 2 (10 ^ 10) ∧ etaKgtil 10 2 (10 ^ 10) < 1.55e-9) ∧
    ∀ γ : Fin 2 → ℝ,
      (precondGradCovMatrix 1 paperDatasetX γ
        (etaKgtil 10 2 (10 ^ 10))).l2CondNumber ≤ 10 ^ 10 := by
  have hexp_pow : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp_bds : (0.778 : ℝ) < Real.exp (-(1 / 4 : ℝ)) ∧ Real.exp (-(1 / 4 : ℝ)) < 0.7795 := by
    have hlow : (0.7795 : ℝ)⁻¹ < Real.exp (1 / 4 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le
        (by rw [hexp_pow]; exact lt_trans (by norm_num) Real.exp_one_gt_d9)
    have hhigh : Real.exp (1 / 4 : ℝ) < (0.778 : ℝ)⁻¹ :=
      lt_of_pow_lt_pow_left₀ 4 (by norm_num)
        (by rw [hexp_pow]; exact lt_trans Real.exp_one_lt_d9 (by norm_num))
    rw [Real.exp_neg]
    exact ⟨(lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).mpr hhigh,
      (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr hlow⟩
  have heta_eq : etaKgtil 10 2 (10 ^ 10) =
      (1 + 18 * Real.exp (-(1 / 4 : ℝ))) / ((10 : ℝ) ^ 10 - 1) := by
    have huGF2 : uGFactor 2 = 2 * Real.exp (-(1 / 4 : ℝ)) := by
      rw [uGFactor_def, show ((2 : ℕ) : ℝ) = 2 by norm_num,
        show Real.sqrt (1 + 4 * (2 : ℝ)) = 3 by
          rw [show (1 : ℝ) + 4 * 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      norm_num
    rw [etaKgtil_def, uG_def, huGF2]; norm_num; ring
  refine ⟨⟨by rw [heta_eq, lt_div_iff₀ (by norm_num)]; linarith [hexp_bds.1],
    by rw [heta_eq, div_lt_iff₀ (by norm_num)]; linarith [hexp_bds.2]⟩, fun γ ↦ ?_⟩
  exact l2CondNumber_precondGradCovMatrix_le (by decide : 1 ≤ 10) (by decide : 1 ≤ 2)
    one_ne_zero (by norm_num : (1 : ℝ) < 10 ^ 10) le_rfl paperDatasetX γ

end RosenbrockAndDataset

end Papers.arxiv_2307_05855
