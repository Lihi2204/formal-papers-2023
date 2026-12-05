/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "A New Inexact Gradient Descent Method with Applications to Nonsmooth Convex
   Optimization", arXiv:2303.08785, https://arxiv.org/abs/2303.08785. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_08785/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Preliminaries, Descent Lemma, and Kurdyka–Łojasiewicz Convergence Theory

Formalization of Section 2 of Pham Duy Khanh, Boris S. Mordukhovich, and Dat Ba Tran,
*A New Inexact Gradient Descent Method with Applications to Nonsmooth Convex Optimization*
(`arXiv:2303.08785`), establishing the preliminary Euclidean norm conventions, first-order
stationarity and quadratic upper-bound calculus for Lipschitz-gradient functions, the Absil–Mahony–
Andrews integral Kurdyka–Łojasiewicz (`KL`) property and its connections to Attouch–Bolte
subdifferential KL and smooth semialgebraic functions, global iterate convergence under abstract
primary and complementary descent conditions, and linear versus polynomial convergence rate
estimates under power-law KL profiles.

All Hilbert-space results are formulated on an arbitrary real Hilbert space
`{E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`, which
specializes directly to `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `euclideanMatrixNorm`, `euclideanMatrixNorm_eq_sSup_unitSphere`,
  `exists_norm_eq_one_norm_toEuclideanLin_eq`: operator norm of an `m × n` real
  matrix on `EuclideanSpace ℝ (Fin n)` and its attainment and supremum characterization on the
  unit sphere when `0 < n`.
* `euclideanL1Norm`, `norm_le_euclideanL1Norm`,
  `euclideanL1Norm_le_sqrt_mul_norm`: the `ℓ₁` norm on `EuclideanSpace ℝ (Fin n)`
  and its sharp equivalence bounds with the Euclidean `ℓ₂` norm.
* `IsStationaryPoint`, `hasLipschitzGrad_of_lipschitz_gradient`,
  `apply_le_add_inner_gradient_add_div_norm_sq`,
  `exists_descent_condition_not_lipschitz_gradient`: stationary points, the quadratic
  descent upper bound for functions with Lipschitz gradient, and a smooth counterexample showing
  that the quadratic upper bound does not imply global Lipschitz continuity of the gradient.
* `HasAbsilKLWith`, `HasAbsilKLAt`, `HasAbsilKLPowerAt`,
  `hasAbsilKLPowerAt_iff_exists_nhds`: the integral Kurdyka–Łojasiewicz property with
  nondecreasing profile `ψ` whose reciprocal is integrable on `(0, η)` and its power-law
  specialization `t ↦ M * t ^ q` (`0 < M`, `q ∈ [0, 1)`).
* `hasAbsilKLPowerAt_of_not_isStationaryPoint`,
  `hasAbsilKLAt_of_not_isStationaryPoint`,
  `hasAbsilKLAt_of_hasLocalSubdiffKLAt`,
  `hasAbsilKLPowerAt_of_hasSubdiffLojasiewiczAt`,
  `exists_hasAbsilKLPowerAt_of_isSemialgebraicEReal`,
  `hasAbsilKLAt_of_isSemialgebraicEReal`,
  `isSemialgebraicEReal_mul_coe`,
  `isSemialgebraicEReal_iInf_append`: automatic KL at nonstationary points, bridges
  from Attouch–Bolte subdifferential KL and Łojasiewicz exponents to the Absil KL property, smooth
  semialgebraic automatic KL on `EuclideanSpace ℝ (Fin n)`, and closure of semialgebraic functions
  under finite products and marginal infima.
* `summable_norm_sub_of_absilKL_descent`,
  `tendsto_of_absilKL_descent`: finite-length step summability and global iterate
  convergence under the primary and complementary descent conditions `(H1)` and `(H2)`.
* `absilKLPower_rate_dichotomy`,
  `convergesRLinearlyTo_of_absilKLPower_descent`,
  `exists_norm_sub_le_rpow_of_absilKLPower_descent`,
  `isBigO_norm_sub_rpow_of_absilKLPower_descent`: R-linear convergence for
  `q ∈ (0, 1 / 2]` and `O(k ^ (-((1 - q) / (2 * q - 1))))` polynomial convergence for
  `q ∈ (1 / 2, 1)` along step-direction updates `x (k + 1) = x k + τ • d k`.
* `exists_euclidean_absilKL_linear_witness`: non-vacuity benchmark on
  `EuclideanSpace ℝ (Fin 2)` simultaneously inhabiting all hypotheses and conclusions of the
  abstract KL convergence and rate theorems.

## Source correspondence

From `main.tex` (`arXiv:2303.08785`), Section 2
(`\label{sec prelim}`, lines 202–276):

* Euclidean matrix and `ℓ₁` norms (lines 204–211):
  `euclideanMatrixNorm`, `euclideanMatrixNorm_def`,
  `euclideanMatrixNorm_nonneg`,
  `norm_toEuclideanLin_le_euclideanMatrixNorm`,
  `le_euclideanMatrixNorm_of_norm_eq_one`,
  `exists_norm_eq_one_norm_toEuclideanLin_eq`,
  `euclideanMatrixNorm_eq_sSup_unitSphere`,
  `euclideanL1Norm`, `euclideanL1Norm_def`,
  `euclideanL1Norm_zero`, `euclideanL1Norm_nonneg`,
  `euclideanL1Norm_neg`, `euclideanL1Norm_smul`,
  `euclideanL1Norm_add_le`, `norm_le_euclideanL1Norm`,
  `euclideanL1Norm_le_sqrt_mul_norm`.
* Stationary points, Lipschitz gradient, and eq. (2.1) (`\label{descent condition}`, lines 212–220):
  `IsStationaryPoint`, `isStationaryPoint_def`,
  `isStationaryPoint_iff`, `hasLipschitzGrad_of_lipschitz_gradient`,
  `apply_le_add_inner_gradient_add_div_norm_sq`,
  `sub_le_div_norm_sq_of_isStationaryPoint`,
  `norm_gradient_le_of_isStationaryPoint`,
  `exists_descent_condition_not_lipschitz_gradient`.
* Definition 2.1 (`\label{KL ine}`, lines 224–229):
  `HasAbsilKLWith`, `hasAbsilKLWith_def`,
  `hasAbsilKLWith_iff`, `hasAbsilKLWith_iff_intervalIntegrable`,
  `HasAbsilKLAt`, `hasAbsilKLAt_def`, `hasAbsilKLAt_iff`,
  `HasAbsilKLPowerAt`, `hasAbsilKLPowerAt_def`,
  `hasAbsilKLPowerAt_iff`, `hasAbsilKLWith_rpow_iff`,
  `hasAbsilKLPowerAt_iff_exists_nhds`, `hasAbsilKLAt_of_rpow`.
* Remark 2.2 (`\label{algebraic}`, lines 231–241):
  `hasAbsilKLPowerAt_of_not_isStationaryPoint`,
  `hasAbsilKLAt_of_not_isStationaryPoint`,
  `hasAbsilKLPowerAt_of_contDiffAt_of_not_isStationaryPoint`,
  `hasAbsilKLAt_of_contDiffAt_of_not_isStationaryPoint`,
  `hasAbsilKLAt_of_hasLocalSubdiffKLAt`,
  `hasAbsilKLPowerAt_of_hasSubdiffLojasiewiczAt`,
  `exists_hasAbsilKLPowerAt_of_isSemialgebraicEReal`,
  `hasAbsilKLAt_of_isSemialgebraicEReal`,
  `isSemialgebraicEReal_mul_coe`,
  `isSemialgebraicEReal_iInf_append`.
* Proposition 2.3 (`\label{general convergence under KL}`, lines 245–260):
  `summable_norm_sub_of_absilKL_descent`,
  `tendsto_of_absilKL_descent`.
* Proposition 2.4 (`\label{general rate}`, lines 265–275):
  `absilKLPower_rate_dichotomy`,
  `convergesRLinearlyTo_of_absilKLPower_descent`,
  `exists_norm_sub_le_rpow_of_absilKLPower_descent`,
  `isBigO_norm_sub_rpow_of_absilKLPower_descent`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Asymptotics Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2303_08785

open Optimization

/-! ### Euclidean matrix operator norm and `ℓ₁` vector norm -/

section EuclideanNorms

/-- Euclidean operator norm of an `m × n` real matrix `A`, acting as a continuous linear map
from `EuclideanSpace ℝ (Fin n)` to `EuclideanSpace ℝ (Fin m)`. -/
def euclideanMatrixNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

/-- Definitional unfolding of `euclideanMatrixNorm`. -/
theorem euclideanMatrixNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    euclideanMatrixNorm A = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ := rfl

/-- The Euclidean operator norm of any matrix is nonnegative. -/
theorem euclideanMatrixNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ euclideanMatrixNorm A :=
  norm_nonneg _

/-- Submultiplicative bound `‖A x‖ ≤ ‖A‖ * ‖x‖` for the Euclidean action of `A`. -/
theorem norm_toEuclideanLin_le_euclideanMatrixNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin A x‖ ≤ euclideanMatrixNorm A * ‖x‖ :=
  ((Matrix.toEuclideanLin A).toContinuousLinearMap).le_opNorm x

/-- On the Euclidean unit sphere `‖x‖ = 1`, `‖A x‖ ≤ ‖A‖`. -/
theorem le_euclideanMatrixNorm_of_norm_eq_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    ‖Matrix.toEuclideanLin A x‖ ≤ euclideanMatrixNorm A := by
  simpa [hx] using norm_toEuclideanLin_le_euclideanMatrixNorm A x

/-- When `0 < n`, the Euclidean operator norm of `A` is attained at some unit vector `‖x‖ = 1` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem exists_norm_eq_one_norm_toEuclideanLin_eq {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin n),
      ‖x‖ = 1 ∧ ‖Matrix.toEuclideanLin A x‖ = euclideanMatrixNorm A := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ = 1}
  have hS_eq : S = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by ext x; simp [S]
  have hS_comp : IsCompact S := hS_eq ▸ isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp [S]⟩
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  obtain ⟨x₀, hx₀, hmax⟩ := hS_comp.exists_isMaxOn hS_ne T.continuous.norm.continuousOn
  refine ⟨x₀, hx₀, le_antisymm (le_euclideanMatrixNorm_of_norm_eq_one A hx₀) ?_⟩
  refine T.opNorm_le_bound (norm_nonneg (T x₀)) fun y ↦ ?_
  by_cases hy : y = 0
  · simp [hy]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hu : ‖y‖⁻¹ • y ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ hy_pos.ne']
    have hle : ‖T (‖y‖⁻¹ • y)‖ ≤ ‖T x₀‖ := hmax hu
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy_pos.le),
      inv_mul_le_iff₀ hy_pos, mul_comm] at hle
    exact hle

/-- When `0 < n`, `euclideanMatrixNorm A` equals the supremum of `‖A x‖` over the Euclidean unit
sphere `{x | ‖x‖ = 1}`. -/
theorem euclideanMatrixNorm_eq_sSup_unitSphere {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    euclideanMatrixNorm A =
      sSup ((fun x ↦ ‖Matrix.toEuclideanLin A x‖) ''
        {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1}) := by
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_norm_eq_one_norm_toEuclideanLin_eq hn A
  let vals : Set ℝ :=
    (fun x ↦ ‖Matrix.toEuclideanLin A x‖) '' {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1}
  have hmem : euclideanMatrixNorm A ∈ vals := ⟨x₀, hx₀, hx₀_eq⟩
  have hbdd : BddAbove vals := ⟨euclideanMatrixNorm A, by
    rintro _ ⟨x, hx, rfl⟩; exact le_euclideanMatrixNorm_of_norm_eq_one A hx⟩
  exact le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨_, hmem⟩ <| by
    rintro _ ⟨x, hx, rfl⟩; exact le_euclideanMatrixNorm_of_norm_eq_one A hx)

/-- The `ℓ₁` vector norm `∑ i, |x i|` on `EuclideanSpace ℝ (Fin n)`. -/
def euclideanL1Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |x i|

/-- Definitional unfolding of `euclideanL1Norm`. -/
theorem euclideanL1Norm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    euclideanL1Norm x = ∑ i : Fin n, |x i| := rfl

/-- The `ℓ₁` norm of the zero vector is `0`. -/
@[simp, grind =]
theorem euclideanL1Norm_zero {n : ℕ} :
    euclideanL1Norm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [euclideanL1Norm]

/-- The `ℓ₁` norm of any Euclidean vector is nonnegative. -/
theorem euclideanL1Norm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ euclideanL1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Negation preserves `euclideanL1Norm`. -/
@[simp, grind =]
theorem euclideanL1Norm_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    euclideanL1Norm (-x) = euclideanL1Norm x := by
  simp [euclideanL1Norm]

/-- Positive homogeneity of `euclideanL1Norm` under scalar multiplication. -/
theorem euclideanL1Norm_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanL1Norm (c • x) = |c| * euclideanL1Norm x := by
  simp [euclideanL1Norm, abs_mul, Finset.mul_sum]

/-- Triangle inequality for `euclideanL1Norm`. -/
theorem euclideanL1Norm_add_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanL1Norm (x + y) ≤ euclideanL1Norm x + euclideanL1Norm y := by
  rw [euclideanL1Norm_def, euclideanL1Norm_def, euclideanL1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- The Euclidean `ℓ₂` norm is bounded above by `euclideanL1Norm`. -/
theorem norm_le_euclideanL1Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ euclideanL1Norm x := by
  have hsq : ‖x‖ ^ 2 ≤ euclideanL1Norm x ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, euclideanL1Norm_def]
    simpa only [Real.norm_eq_abs] using
      sum_sq_le_sq_sum_of_nonneg Finset.univ (fun i _ ↦ abs_nonneg (x i))
  nlinarith [norm_nonneg x, euclideanL1Norm_nonneg x]

/-- Cauchy–Schwarz upper bound `‖x‖₁ ≤ √n * ‖x‖` on `EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanL1Norm_le_sqrt_mul_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    euclideanL1Norm x ≤ Real.sqrt n * ‖x‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n ↦ (1 : ℝ)) (fun i : Fin n ↦ |x i|)
  have h1 : (∑ i : Fin n, (1 : ℝ) * |x i|) = euclideanL1Norm x := by simp [euclideanL1Norm]
  have h2 : (∑ _ : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by simp
  have h3 : (∑ i : Fin n, |x i| ^ 2) = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  have hrhs : (n : ℝ) * ‖x‖ ^ 2 = (Real.sqrt n * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [h1, h2, h3, hrhs] at hcs
  nlinarith [euclideanL1Norm_nonneg x, mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg x)]

end EuclideanNorms

/-! ### Stationary points, Lipschitz gradients, and the quadratic descent lemma -/

section DescentCondition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A point `xBar : E` is a stationary point of `f : E → ℝ` if its Hilbert gradient vanishes,
`∇ f xBar = 0`. -/
def IsStationaryPoint (f : E → ℝ) (xBar : E) : Prop :=
  ∇ f xBar = 0

/-- Definitional unfolding of `IsStationaryPoint`. -/
theorem isStationaryPoint_def (f : E → ℝ) (xBar : E) :
    IsStationaryPoint f xBar = (∇ f xBar = 0) := rfl

/-- Simplification characterization of `IsStationaryPoint`. -/
@[simp, grind =]
theorem isStationaryPoint_iff {f : E → ℝ} {xBar : E} :
    IsStationaryPoint f xBar ↔ ∇ f xBar = 0 := Iff.rfl

private lemma toDual_eq_innerSL_hilbert (v : E) :
    InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
  ext w; simp

private lemma norm_fderiv_eq_norm_gradient (f : E → ℝ) (x : E) :
    ‖fderiv ℝ f x‖ = ‖∇ f x‖ := by
  rw [← toDual_gradient, LinearIsometryEquiv.norm_map]

/-- Any differentiable function `f : E → ℝ` whose Hilbert gradient `∇ f` is globally `L`-Lipschitz
with `0 ≤ L` satisfies `TauCeti.HasLipschitzGrad L f (∇ f)`. -/
theorem hasLipschitzGrad_of_lipschitz_gradient {L : ℝ} {f : E → ℝ} (hL : 0 ≤ L)
    (hf : Differentiable ℝ f) (hlip : ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) :
    TauCeti.HasLipschitzGrad L f (∇ f) := by
  refine ⟨hL, fun x ↦ ?_, hlip⟩
  have hd := (hf x).hasGradientAt.hasFDerivAt
  rwa [toDual_eq_innerSL_hilbert] at hd

/-- **Quadratic descent upper bound**: if `f : E → ℝ` is differentiable and its gradient satisfies
`‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖` for all `x, y : E`, then
`f y ≤ f x + ⟪∇ f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2` for all `x, y : E`. -/
theorem apply_le_add_inner_gradient_add_div_norm_sq {f : E → ℝ} {L : ℝ}
    (hf : Differentiable ℝ f) (hlip : ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) (x y : E) :
    f y ≤ f x + ⟪∇ f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hL : 0 ≤ L :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hlip x y)) (norm_sub_pos_iff.2 hxy)
    exact (hasLipschitzGrad_of_lipschitz_gradient hL hf hlip).apply_le_add_inner_add_div_norm_sq x y

/-- At a stationary point `xBar` of a differentiable function `f` with `L`-Lipschitz gradient,
`f x - f xBar ≤ L / 2 * ‖x - xBar‖ ^ 2` for every `x : E`. -/
theorem sub_le_div_norm_sq_of_isStationaryPoint {f : E → ℝ} {L : ℝ} {xBar : E}
    (hf : Differentiable ℝ f) (hlip : ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    (hstat : IsStationaryPoint f xBar) (x : E) :
    f x - f xBar ≤ L / 2 * ‖x - xBar‖ ^ 2 := by
  have hle := apply_le_add_inner_gradient_add_div_norm_sq hf hlip xBar x
  rw [hstat, inner_zero_left, add_zero] at hle
  linarith

/-- At a stationary point `xBar` of a function `f` with `L`-Lipschitz gradient,
`‖∇ f x‖ ≤ L * ‖x - xBar‖` for every `x : E`. -/
theorem norm_gradient_le_of_isStationaryPoint {f : E → ℝ} {L : ℝ} {xBar : E}
    (hlip : ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    (hstat : IsStationaryPoint f xBar) (x : E) :
    ‖∇ f x‖ ≤ L * ‖x - xBar‖ := by
  have h := hlip x xBar
  rwa [hstat, sub_zero] at h

/-- **Failure of the converse to the quadratic descent upper bound**: `f(x) = -x ^ 4` on `ℝ` is
`C¹`-smooth and satisfies the global quadratic upper bound with constant `L = 1`, yet its gradient
is not globally Lipschitz for any constant `L > 0`. -/
theorem exists_descent_condition_not_lipschitz_gradient :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧
      (∀ x y : ℝ, f y ≤ f x + ⟪∇ f x, y - x⟫ + (1 : ℝ) / 2 * ‖y - x‖ ^ 2) ∧
      ¬ ∃ L > 0, ∀ x y : ℝ, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖ := by
  let f : ℝ → ℝ := fun x ↦ -x ^ 4
  have hgrad : ∀ x : ℝ, ∇ f x = -4 * x ^ 3 := fun x ↦ by
    have hd : HasDerivAt f (-(4 * x ^ 3)) x := HasDerivAt.neg (hasDerivAt_pow 4 x)
    have hd' : HasDerivAt f (-4 * x ^ 3) x := by
      convert hd using 1; ring
    exact hd'.hasGradientAt'.gradient
  refine ⟨f, by dsimp [f]; fun_prop, fun x y ↦ ?_, ?_⟩
  · rw [hgrad x, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    dsimp [f]
    have hnn : 0 ≤ (y - x) ^ 2 * ((y + x) ^ 2 + 2 * x ^ 2 + 1 / 2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith [show (-x ^ 4 + (y - x) * (-4 * x ^ 3) + 1 / 2 * (y - x) ^ 2) - (-y ^ 4) =
      (y - x) ^ 2 * ((y + x) ^ 2 + 2 * x ^ 2 + 1 / 2) by ring]
  · rintro ⟨L, _, hlip⟩
    let t : ℝ := max L 1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
    have hineq := hlip t 0
    rw [hgrad t, hgrad 0] at hineq
    simp only [mul_zero, zero_pow (by decide : 3 ≠ 0), sub_zero, Real.norm_eq_abs, abs_mul,
      abs_of_pos ht_pos, abs_pow] at hineq
    have habs4 : |(-4 : ℝ)| = 4 := by norm_num
    rw [habs4] at hineq
    nlinarith [le_max_left L 1, le_max_right L 1, sq_pos_of_pos ht_pos]

end DescentCondition

/-! ### Absil Kurdyka–Łojasiewicz property, power specialization, and variational bridges -/

section AbsilKL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Concrete witness predicate for the Absil–Mahony–Andrews integral Kurdyka–Łojasiewicz property
of `f : E → ℝ` at `xBar` with horizon `η`, neighborhood `U`, and profile `ψ`: `0 < η`, `U ∈ 𝓝 xBar`,
`ψ` is nondecreasing and strictly positive on `(0, η)`, `t ↦ (ψ t)⁻¹` is Lebesgue-integrable on
`(0, η)`, and `ψ (f x - f xBar) ≤ ‖∇ f x‖` for all `x ∈ U` with `f xBar < f x < f xBar + η`. -/
def HasAbsilKLWith (f : E → ℝ) (xBar : E) (η : ℝ) (U : Set E) (ψ : ℝ → ℝ) : Prop :=
  0 < η ∧ U ∈ 𝓝 xBar ∧ MonotoneOn ψ (Set.Ioo 0 η) ∧
    (∀ t ∈ Set.Ioo 0 η, 0 < ψ t) ∧
    MeasureTheory.IntegrableOn (fun t ↦ (ψ t)⁻¹) (Set.Ioo 0 η) MeasureTheory.volume ∧
    ∀ x ∈ U, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖

/-- Definitional unfolding of `HasAbsilKLWith`. -/
theorem hasAbsilKLWith_def (f : E → ℝ) (xBar : E) (η : ℝ) (U : Set E) (ψ : ℝ → ℝ) :
    HasAbsilKLWith f xBar η U ψ =
      (0 < η ∧ U ∈ 𝓝 xBar ∧ MonotoneOn ψ (Set.Ioo 0 η) ∧
        (∀ t ∈ Set.Ioo 0 η, 0 < ψ t) ∧
        MeasureTheory.IntegrableOn (fun t ↦ (ψ t)⁻¹) (Set.Ioo 0 η) MeasureTheory.volume ∧
        ∀ x ∈ U, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖) := rfl

/-- Simplification equivalence for `HasAbsilKLWith`. -/
@[simp, grind =]
theorem hasAbsilKLWith_iff {f : E → ℝ} {xBar : E} {η : ℝ} {U : Set E} {ψ : ℝ → ℝ} :
    HasAbsilKLWith f xBar η U ψ ↔
      0 < η ∧ U ∈ 𝓝 xBar ∧ MonotoneOn ψ (Set.Ioo 0 η) ∧
        (∀ t ∈ Set.Ioo 0 η, 0 < ψ t) ∧
        MeasureTheory.IntegrableOn (fun t ↦ (ψ t)⁻¹) (Set.Ioo 0 η) MeasureTheory.volume ∧
        ∀ x ∈ U, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖ := Iff.rfl

/-- Equivalent formulation of `HasAbsilKLWith` replacing `IntegrableOn` over `(0, η)` by
`IntervalIntegrable` from `0` to `η`. -/
theorem hasAbsilKLWith_iff_intervalIntegrable {f : E → ℝ} {xBar : E} {η : ℝ} {U : Set E}
    {ψ : ℝ → ℝ} :
    HasAbsilKLWith f xBar η U ψ ↔
      0 < η ∧ U ∈ 𝓝 xBar ∧ MonotoneOn ψ (Set.Ioo 0 η) ∧
        (∀ t ∈ Set.Ioo 0 η, 0 < ψ t) ∧
        IntervalIntegrable (fun t ↦ (ψ t)⁻¹) MeasureTheory.volume 0 η ∧
        ∀ x ∈ U, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖ := by
  rw [hasAbsilKLWith_iff]
  refine and_congr_right fun hη ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hη.le).symm

/-- A function `f : E → ℝ` satisfies the Absil Kurdyka–Łojasiewicz property at `xBar` if
`HasAbsilKLWith f xBar η U ψ` holds for some horizon `η > 0`, neighborhood `U ∈ 𝓝 xBar`, and
profile `ψ`. -/
def HasAbsilKLAt (f : E → ℝ) (xBar : E) : Prop :=
  ∃ η U ψ, HasAbsilKLWith f xBar η U ψ

/-- Definitional unfolding of `HasAbsilKLAt`. -/
theorem hasAbsilKLAt_def (f : E → ℝ) (xBar : E) :
    HasAbsilKLAt f xBar = ∃ η U ψ, HasAbsilKLWith f xBar η U ψ := rfl

/-- Simplification equivalence for `HasAbsilKLAt`. -/
@[simp, grind =]
theorem hasAbsilKLAt_iff {f : E → ℝ} {xBar : E} :
    HasAbsilKLAt f xBar ↔ ∃ η U ψ, HasAbsilKLWith f xBar η U ψ := Iff.rfl

/-- Extract `HasAbsilKLAt` from a concrete `HasAbsilKLWith` witness. -/
theorem HasAbsilKLWith.hasAbsilKLAt {f : E → ℝ} {xBar : E} {η : ℝ} {U : Set E} {ψ : ℝ → ℝ}
    (h : HasAbsilKLWith f xBar η U ψ) : HasAbsilKLAt f xBar :=
  ⟨η, U, ψ, h⟩

/-- Power-law specialization of the Absil Kurdyka–Łojasiewicz property at `xBar` with profile
`t ↦ M * t ^ q`. -/
def HasAbsilKLPowerAt (f : E → ℝ) (xBar : E) (M q : ℝ) : Prop :=
  ∃ η U, HasAbsilKLWith f xBar η U (fun t ↦ M * t ^ q)

/-- Definitional unfolding of `HasAbsilKLPowerAt`. -/
theorem hasAbsilKLPowerAt_def (f : E → ℝ) (xBar : E) (M q : ℝ) :
    HasAbsilKLPowerAt f xBar M q = ∃ η U, HasAbsilKLWith f xBar η U (fun t ↦ M * t ^ q) := rfl

/-- Simplification equivalence for `HasAbsilKLPowerAt`. -/
@[simp, grind =]
theorem hasAbsilKLPowerAt_iff {f : E → ℝ} {xBar : E} {M q : ℝ} :
    HasAbsilKLPowerAt f xBar M q ↔ ∃ η U, HasAbsilKLWith f xBar η U (fun t ↦ M * t ^ q) := Iff.rfl

/-- Every power-law Absil KL witness implies `HasAbsilKLAt`. -/
theorem HasAbsilKLPowerAt.hasAbsilKLAt {f : E → ℝ} {xBar : E} {M q : ℝ}
    (h : HasAbsilKLPowerAt f xBar M q) : HasAbsilKLAt f xBar := by
  rcases h with ⟨η, U, hkl⟩; exact ⟨η, U, _, hkl⟩

private lemma integrableOn_inv_mul_rpow_Ioo {η M q : ℝ} (hM : 0 < M) (hq : q < 1) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (M * t ^ q)⁻¹) (Set.Ioo 0 η)
      MeasureTheory.volume := by
  have h1q : 0 < 1 - q := sub_pos.2 hq
  let G : ℝ → ℝ := fun t ↦ M⁻¹ / (1 - q) * t ^ (1 - q)
  have hcont : ContinuousOn G (Set.Icc 0 η) :=
    continuousOn_const.mul (Real.continuous_rpow_const h1q.le).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo 0 η, HasDerivAt G (M⁻¹ * t ^ (-q)) t := fun t ht ↦ by
    have hd := (Real.hasDerivAt_rpow_const (x := t) (p := 1 - q)
      (Or.inl ht.1.ne')).const_mul (M⁻¹ / (1 - q))
    have heq : M⁻¹ / (1 - q) * ((1 - q) * t ^ (1 - q - 1)) = M⁻¹ * t ^ (-q) := by
      rw [← mul_assoc, div_mul_cancel₀ _ h1q.ne']; congr 2; ring
    rwa [heq] at hd
  have hpos : ∀ t ∈ Set.Ioo 0 η, 0 ≤ M⁻¹ * t ^ (-q) := fun t ht ↦
    mul_nonneg (inv_pos.2 hM).le (Real.rpow_pos_of_pos ht.1 (-q)).le
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ ↦ M⁻¹ * t ^ (-q)) (Set.Ioc 0 η)
      MeasureTheory.volume :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hpos
  rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hint
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  change M⁻¹ * t ^ (-q) = (M * t ^ q)⁻¹
  rw [mul_inv, Real.rpow_neg ht.1.le]

/-- For `0 < M` and `q ∈ [0, 1)`, the power profile `t ↦ M * t ^ q` automatically satisfies
monotonicity, strict positivity, and reciprocal integrability on `(0, η)` for every `η > 0`,
reducing `HasAbsilKLWith` to the neighborhood gradient lower bound. -/
theorem hasAbsilKLWith_rpow_iff {f : E → ℝ} {xBar : E} {η : ℝ} {U : Set E} {M q : ℝ}
    (hM : 0 < M) (hq : q ∈ Set.Ico 0 1) :
    HasAbsilKLWith f xBar η U (fun t ↦ M * t ^ q) ↔
      0 < η ∧ U ∈ 𝓝 xBar ∧
        ∀ x ∈ U, f xBar < f x → f x < f xBar + η → M * (f x - f xBar) ^ q ≤ ‖∇ f x‖ := by
  rw [hasAbsilKLWith_iff]
  exact ⟨fun ⟨hη, hU, _, _, _, hkl⟩ ↦ ⟨hη, hU, hkl⟩, fun ⟨hη, hU, hkl⟩ ↦
    ⟨hη, hU,
     fun a ha _ _ hab ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.1.le hab hq.1) hM.le,
     fun t ht ↦ mul_pos hM (Real.rpow_pos_of_pos ht.1 q),
     integrableOn_inv_mul_rpow_Ioo hM hq.2, hkl⟩⟩

/-- For `0 < M` and `q ∈ [0, 1)`, `HasAbsilKLPowerAt f xBar M q` is equivalent to the existence of
`η > 0` and `U ∈ 𝓝 xBar` such that `M * (f x - f xBar) ^ q ≤ ‖∇ f x‖` whenever `x ∈ U` and
`f xBar < f x < f xBar + η`. -/
theorem hasAbsilKLPowerAt_iff_exists_nhds {f : E → ℝ} {xBar : E} {M q : ℝ}
    (hM : 0 < M) (hq : q ∈ Set.Ico 0 1) :
    HasAbsilKLPowerAt f xBar M q ↔
      ∃ η > 0, ∃ U ∈ 𝓝 xBar,
        ∀ x ∈ U, f xBar < f x → f x < f xBar + η → M * (f x - f xBar) ^ q ≤ ‖∇ f x‖ := by
  simp only [hasAbsilKLPowerAt_iff, hasAbsilKLWith_rpow_iff hM hq, exists_and_left]

/-- Sufficient power-law criterion for `HasAbsilKLAt`: if `M * (f x - f xBar) ^ q ≤ ‖∇ f x‖` holds
on `U ∈ 𝓝 xBar` for `f xBar < f x < f xBar + η` with `0 < η`, `0 < M`, and `q ∈ [0, 1)`, then
`HasAbsilKLAt f xBar` holds. -/
theorem hasAbsilKLAt_of_rpow {f : E → ℝ} {xBar : E} {η : ℝ} {U : Set E} {M q : ℝ}
    (hη : 0 < η) (hU : U ∈ 𝓝 xBar) (hM : 0 < M) (hq : q ∈ Set.Ico 0 1)
    (hkl : ∀ x ∈ U, f xBar < f x → f x < f xBar + η → M * (f x - f xBar) ^ q ≤ ‖∇ f x‖) :
    HasAbsilKLAt f xBar :=
  ((hasAbsilKLWith_rpow_iff hM hq).2 ⟨hη, hU, hkl⟩).hasAbsilKLAt

/-- **Automatic power-law KL at nonstationary points**: if `∇ f` is continuous at `xBar` and
`¬ IsStationaryPoint f xBar`, then `HasAbsilKLPowerAt f xBar (‖∇ f xBar‖ / 2) 0` holds. -/
theorem hasAbsilKLPowerAt_of_not_isStationaryPoint {f : E → ℝ} {xBar : E}
    (hcont : ContinuousAt (∇ f) xBar) (hstat : ¬ IsStationaryPoint f xBar) :
    HasAbsilKLPowerAt f xBar (‖∇ f xBar‖ / 2) 0 := by
  have hpos : 0 < ‖∇ f xBar‖ := norm_pos_iff.2 hstat
  rw [hasAbsilKLPowerAt_iff_exists_nhds (half_pos hpos) ⟨le_rfl, zero_lt_one⟩]
  refine ⟨1, zero_lt_one, {x : E | ‖∇ f xBar‖ / 2 < ‖∇ f x‖},
    (continuous_norm.continuousAt.comp hcont).eventually (Ioi_mem_nhds (half_lt_self hpos)),
    fun x hx _ _ ↦ ?_⟩
  rw [Real.rpow_zero, mul_one]
  exact hx.out.le

/-- **Automatic Absil KL at nonstationary points**: if `∇ f` is continuous at `xBar` and
`¬ IsStationaryPoint f xBar`, then `HasAbsilKLAt f xBar` holds. -/
theorem hasAbsilKLAt_of_not_isStationaryPoint {f : E → ℝ} {xBar : E}
    (hcont : ContinuousAt (∇ f) xBar) (hstat : ¬ IsStationaryPoint f xBar) :
    HasAbsilKLAt f xBar :=
  (hasAbsilKLPowerAt_of_not_isStationaryPoint hcont hstat).hasAbsilKLAt

private lemma continuousAt_gradient_of_contDiffAt {f : E → ℝ} {xBar : E}
    (hf : ContDiffAt ℝ 1 f xBar) : ContinuousAt (∇ f) xBar := by
  have hcomp : ∇ f = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f := by
    ext x
    exact ((InnerProductSpace.toDual ℝ E).symm_apply_eq.2 toDual_gradient.symm).symm
  rw [hcomp]
  exact ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt).comp
    (hf.continuousAt_fderiv one_ne_zero)

/-- For a function `C¹` at `xBar`, nonstationarity at `xBar` implies
`HasAbsilKLPowerAt f xBar (‖∇ f xBar‖ / 2) 0`. -/
theorem hasAbsilKLPowerAt_of_contDiffAt_of_not_isStationaryPoint {f : E → ℝ} {xBar : E}
    (hf : ContDiffAt ℝ 1 f xBar) (hstat : ¬ IsStationaryPoint f xBar) :
    HasAbsilKLPowerAt f xBar (‖∇ f xBar‖ / 2) 0 :=
  hasAbsilKLPowerAt_of_not_isStationaryPoint (continuousAt_gradient_of_contDiffAt hf) hstat

/-- For a function `C¹` at `xBar`, nonstationarity at `xBar` implies `HasAbsilKLAt f xBar`. -/
theorem hasAbsilKLAt_of_contDiffAt_of_not_isStationaryPoint {f : E → ℝ} {xBar : E}
    (hf : ContDiffAt ℝ 1 f xBar) (hstat : ¬ IsStationaryPoint f xBar) :
    HasAbsilKLAt f xBar :=
  (hasAbsilKLPowerAt_of_contDiffAt_of_not_isStationaryPoint hf hstat).hasAbsilKLAt

/-- **Attouch–Bolte subdifferential KL implies Absil KL**: if `f : E → ℝ` is `C¹` at `xBar` and its
extended-real coercion satisfies `VariationalAnalysis.HasLocalSubdiffKLAt` at `xBar`, then
`HasAbsilKLAt f xBar` holds via the reciprocal derivative profile `t ↦ (deriv φ t)⁻¹`. -/
theorem hasAbsilKLAt_of_hasLocalSubdiffKLAt {f : E → ℝ} {xBar : E}
    (hf : ContDiffAt ℝ 1 f xBar)
    (hKL : VariationalAnalysis.HasLocalSubdiffKLAt (fun x ↦ (f x : EReal)) xBar) :
    HasAbsilKLAt f xBar := by
  rcases hKL with ⟨_, _, U₀, hU₀, η₀, φ_des, hdes, hkl⟩
  let η : ℝ := η₀ / 2
  have hη : 0 < η := half_pos hdes.eta_pos
  have hη_lt : η < η₀ := half_lt_self hdes.eta_pos
  refine ⟨η, U₀ ∩ {x | ContDiffAt ℝ 1 f x}, fun t ↦ (deriv φ_des t)⁻¹, hη,
    Filter.inter_mem hU₀ (hf.eventually (by decide)), ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    exact inv_anti₀ (hdes.deriv_pos ⟨hb.1, hb.2.trans hη_lt⟩)
      (hdes.antitoneOn_deriv ⟨ha.1, ha.2.trans hη_lt⟩ ⟨hb.1, hb.2.trans hη_lt⟩ hab)
  · exact fun t ht ↦ inv_pos.2 (hdes.deriv_pos ⟨ht.1, ht.2.trans hη_lt⟩)
  · have hcont : ContinuousOn φ_des (Set.Icc 0 η) :=
      hdes.continuousOn.mono fun t ht ↦ ⟨ht.1, ht.2.trans_lt hη_lt⟩
    have hderiv : ∀ t ∈ Set.Ioo 0 η, HasDerivAt φ_des (deriv φ_des t) t := fun t ht ↦
      (hdes.differentiableAt ⟨ht.1, ht.2.trans hη_lt⟩).hasDerivAt
    have hpos : ∀ t ∈ Set.Ioo 0 η, 0 ≤ deriv φ_des t := fun t ht ↦
      (hdes.deriv_pos ⟨ht.1, ht.2.trans hη_lt⟩).le
    have hint : MeasureTheory.IntegrableOn (deriv φ_des) (Set.Ioc 0 η) MeasureTheory.volume :=
      intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hpos
    rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hint
    exact hint.congr_fun (fun t _ ↦ (inv_inv (deriv φ_des t)).symm) measurableSet_Ioo
  · intro x hx hlt hupp
    have hmem : fderiv ℝ f x ∈ VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal)) x := by
      rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hx.2]
      exact Set.mem_singleton _
    have hineq := hkl x hx.1 (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      ⟨by simpa using hlt, by simp only [EReal.toReal_coe]; linarith⟩ (fderiv ℝ f x) hmem
    simp only [EReal.toReal_coe, norm_fderiv_eq_norm_gradient] at hineq
    exact (inv_le_iff_one_le_mul₀' (hdes.deriv_pos ⟨sub_pos.2 hlt, by linarith⟩)).2 hineq

/-- **Subdifferential Łojasiewicz exponent implies power-law Absil KL**: if `f : E → ℝ` is `C¹` at
`xBar` and its extended-real coercion satisfies
`VariationalAnalysis.HasSubdiffLojasiewiczAt (fun x ↦ (f x : EReal)) xBar q`, then there exists
`M > 0` such that `HasAbsilKLPowerAt f xBar M q`. -/
theorem hasAbsilKLPowerAt_of_hasSubdiffLojasiewiczAt {f : E → ℝ} {xBar : E} {q : ℝ}
    (hf : ContDiffAt ℝ 1 f xBar)
    (hKL : VariationalAnalysis.HasSubdiffLojasiewiczAt (fun x ↦ (f x : EReal)) xBar q) :
    ∃ M > 0, HasAbsilKLPowerAt f xBar M q := by
  obtain ⟨hq, _, _, U₀, hU₀, η, hη, M, hM, hkl⟩ :=
    VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm.1 hKL
  refine ⟨M, hM, (hasAbsilKLPowerAt_iff_exists_nhds hM ⟨hq.1.le, hq.2⟩).2
    ⟨η, hη, U₀ ∩ {x | ContDiffAt ℝ 1 f x}, Filter.inter_mem hU₀ (hf.eventually (by decide)),
      fun x hx hlt hupp ↦ ?_⟩⟩
  have hmem : fderiv ℝ f x ∈ VariationalAnalysis.limitingSubdiff (fun y ↦ (f y : EReal)) x := by
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hx.2]
    exact Set.mem_singleton _
  simpa [norm_fderiv_eq_norm_gradient] using hkl x hx.1 (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    ⟨by simpa using hlt, by simpa using hupp⟩ (fderiv ℝ f x) hmem

end AbsilKL

/-! ### Smooth semialgebraic automatic KL and semialgebraic preservation properties -/

section SemialgebraicBridges

/-- **Closure of real-valued semialgebraic functions under pointwise multiplication**: if the
extended-real coercions of `f₁, f₂ : (Fin n → ℝ) → ℝ` satisfy
`VariationalAnalysis.IsSemialgebraicEReal`, then so does the coercion of `x ↦ f₁ x * f₂ x`. -/
theorem isSemialgebraicEReal_mul_coe {n : ℕ} {f₁ f₂ : (Fin n → ℝ) → ℝ}
    (h₁ : VariationalAnalysis.IsSemialgebraicEReal (fun x ↦ (f₁ x : EReal)))
    (h₂ : VariationalAnalysis.IsSemialgebraicEReal (fun x ↦ (f₂ x : EReal))) :
    VariationalAnalysis.IsSemialgebraicEReal (fun x ↦ ((f₁ x * f₂ x : ℝ) : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  let σ₁ : Fin (n + 1) → Fin (n + 1) ⊕ Fin 2 :=
    Fin.lastCases (Sum.inr 0) (fun i ↦ Sum.inl i.castSucc)
  let σ₂ : Fin (n + 1) → Fin (n + 1) ⊕ Fin 2 :=
    Fin.lastCases (Sum.inr 1) (fun i ↦ Sum.inl i.castSucc)
  let Pmul : MvPolynomial (Fin (n + 1) ⊕ Fin 2) ℝ :=
    MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) -
      MvPolynomial.X (Sum.inl (Fin.last n))
  have hrel := ((h₁.2.preimage_comp σ₁).inter (h₂.2.preimage_comp σ₂)).inter
    (TauCeti.isSemialgebraic_eval_eq_zero Pmul)
  convert hrel.setOf_exists_sumElim using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Pmul, map_sub, map_mul,
    MvPolynomial.eval_X, sub_eq_zero, EReal.coe_eq_coe_iff]
  have hinit₁ (y : Fin 2 → ℝ) : Fin.init (Sum.elim z y ∘ σ₁) = Fin.init z :=
    funext fun i ↦ by simp [Fin.init, σ₁]
  have hinit₂ (y : Fin 2 → ℝ) : Fin.init (Sum.elim z y ∘ σ₂) = Fin.init z :=
    funext fun i ↦ by simp [Fin.init, σ₂]
  have hlast₁ (y : Fin 2 → ℝ) : Sum.elim z y (σ₁ (Fin.last n)) = y 0 := by simp [σ₁]
  have hlast₂ (y : Fin 2 → ℝ) : Sum.elim z y (σ₂ (Fin.last n)) = y 1 := by simp [σ₂]
  refine ⟨fun hz ↦ ⟨![f₁ (Fin.init z), f₂ (Fin.init z)],
    ⟨by rw [Function.comp_apply, hlast₁]; simp [hinit₁],
     by rw [Function.comp_apply, hlast₂]; simp [hinit₂]⟩,
    by simpa using hz⟩, ?_⟩
  rintro ⟨y, ⟨hy₁, hy₂⟩, hprod⟩
  rw [hinit₁, Function.comp_apply, hlast₁] at hy₁
  rw [hinit₂, Function.comp_apply, hlast₂] at hy₂
  simp only [Sum.elim_inr, Sum.elim_inl] at hprod
  rw [hy₁, hy₂, hprod]

/-- **Closure of semialgebraic extended-real functions under marginal infimum**: if
`g : (Fin (n + m) → ℝ) → EReal` satisfies `VariationalAnalysis.IsSemialgebraicEReal g` and its
marginal infimum `f x = ⨅ y : Fin m → ℝ, g (Fin.append x y)` never takes `-∞`, then `f` satisfies
`VariationalAnalysis.IsSemialgebraicEReal f`. -/
theorem isSemialgebraicEReal_iInf_append {n m : ℕ} {g : (Fin (n + m) → ℝ) → EReal}
    (hg : VariationalAnalysis.IsSemialgebraicEReal g)
    (hbot : ∀ x : Fin n → ℝ, (⨅ y : Fin m → ℝ, g (Fin.append x y)) ≠ ⊥) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin n → ℝ ↦ ⨅ y : Fin m → ℝ, g (Fin.append x y)) := by
  refine ⟨hbot, ?_⟩
  let embedG : Fin (n + m + 1) → (Fin (n + 1) ⊕ Fin m) ⊕ Fin 1 :=
    Fin.lastCases (Sum.inr 0)
      (Fin.addCases (fun i ↦ Sum.inl (Sum.inl i.castSucc)) (fun j ↦ Sum.inl (Sum.inr j)))
  have hinit_embed (z : Fin (n + 1) → ℝ) (y : Fin m → ℝ) (u : Fin 1 → ℝ) :
      Fin.init (Sum.elim (Sum.elim z y) u ∘ embedG) = Fin.append (Fin.init z) y := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.init, embedG, Fin.append_left]
    · have hj : embedG (Fin.castSucc (Fin.natAdd n j)) = Sum.inl (Sum.inr j) := by
        simp only [embedG, Fin.lastCases_castSucc, Fin.addCases_right]
      simp only [Fin.init, Function.comp_apply, hj, Sum.elim_inl, Sum.elim_inr, Fin.append_right]
  have hlast_embed (z : Fin (n + 1) → ℝ) (y : Fin m → ℝ) (u : Fin 1 → ℝ) :
      (Sum.elim (Sum.elim z y) u ∘ embedG) (Fin.last (n + m)) = u 0 := by simp [embedG]
  let G₁ := {w : (Fin (n + 1) ⊕ Fin m) ⊕ Fin 1 → ℝ |
    g (Fin.init (w ∘ embedG)) = ((w ∘ embedG) (Fin.last (n + m)) : EReal)}
  have hG₁ : TauCeti.IsSemialgebraic G₁ := hg.2.preimage_comp embedG
  let P_lt : MvPolynomial ((Fin (n + 1) ⊕ Fin m) ⊕ Fin 1) ℝ :=
    MvPolynomial.X (Sum.inl (Sum.inl (Fin.last n))) - MvPolynomial.X (Sum.inr 0)
  have hLower := ((hG₁.inter (TauCeti.isSemialgebraic_eval_pos P_lt)).compl.setOf_forall_sumElim
    ).setOf_forall_sumElim
  let embedG2 : Fin (n + m + 1) → ((Fin (n + 1) ⊕ Fin 1) ⊕ Fin m) ⊕ Fin 1 :=
    Fin.lastCases (Sum.inr 0)
      (Fin.addCases (fun i ↦ Sum.inl (Sum.inl (Sum.inl i.castSucc)))
        (fun j ↦ Sum.inl (Sum.inr j)))
  have hinit_embed2 (z : Fin (n + 1) → ℝ) (s : Fin 1 → ℝ) (y : Fin m → ℝ) (u : Fin 1 → ℝ) :
      Fin.init (Sum.elim (Sum.elim (Sum.elim z s) y) u ∘ embedG2) =
        Fin.append (Fin.init z) y := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.init, embedG2, Fin.append_left]
    · have hj : embedG2 (Fin.castSucc (Fin.natAdd n j)) = Sum.inl (Sum.inr j) := by
        simp only [embedG2, Fin.lastCases_castSucc, Fin.addCases_right]
      simp only [Fin.init, Function.comp_apply, hj, Sum.elim_inl, Sum.elim_inr, Fin.append_right]
  have hlast_embed2 (z : Fin (n + 1) → ℝ) (s : Fin 1 → ℝ) (y : Fin m → ℝ) (u : Fin 1 → ℝ) :
      (Sum.elim (Sum.elim (Sum.elim z s) y) u ∘ embedG2) (Fin.last (n + m)) = u 0 := by
    simp [embedG2]
  let G₂ := {w : ((Fin (n + 1) ⊕ Fin 1) ⊕ Fin m) ⊕ Fin 1 → ℝ |
    g (Fin.init (w ∘ embedG2)) = ((w ∘ embedG2) (Fin.last (n + m)) : EReal)}
  have hG₂ : TauCeti.IsSemialgebraic G₂ := hg.2.preimage_comp embedG2
  let P_us : MvPolynomial (((Fin (n + 1) ⊕ Fin 1) ⊕ Fin m) ⊕ Fin 1) ℝ :=
    MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr 0))) - MvPolynomial.X (Sum.inr 0)
  have hExYU := ((hG₂.inter (TauCeti.isSemialgebraic_eval_pos P_us)).setOf_exists_sumElim
    ).setOf_exists_sumElim
  let P_zs : MvPolynomial (Fin (n + 1) ⊕ Fin 1) ℝ :=
    MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl (Fin.last n))
  have hUpper := ((TauCeti.isSemialgebraic_eval_pos P_zs).compl.union hExYU
    ).setOf_forall_sumElim
  convert hLower.inter hUpper using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union,
    P_lt, P_us, P_zs, map_sub, MvPolynomial.eval_X, sub_pos, not_and, not_lt]
  constructor
  · intro hinf
    refine ⟨fun y u hgu ↦ ?_, fun s ↦ ?_⟩
    · change g (Fin.init (Sum.elim (Sum.elim z y) u ∘ embedG)) =
          (((Sum.elim (Sum.elim z y) u ∘ embedG) (Fin.last (n + m))) : EReal) at hgu
      rw [hinit_embed, hlast_embed] at hgu
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hle : (z (Fin.last n) : EReal) ≤ g (Fin.append (Fin.init z) y) :=
        hinf ▸ iInf_le _ y
      rwa [hgu, EReal.coe_le_coe_iff] at hle
    · by_cases hlt : z (Fin.last n) < s 0
      · right
        obtain ⟨y, hy⟩ := iInf_lt_iff.1 (hinf.symm ▸ EReal.coe_lt_coe_iff.2 hlt)
        let u₀ : ℝ := (g (Fin.append (Fin.init z) y)).toReal
        have hu₀_eq : g (Fin.append (Fin.init z) y) = (u₀ : EReal) :=
          (EReal.coe_toReal (ne_top_of_lt hy) (hg.1 _)).symm
        refine ⟨y, ![u₀], ?_, ?_⟩
        · change g (Fin.init (Sum.elim (Sum.elim (Sum.elim z s) y) ![u₀] ∘ embedG2)) =
              (((Sum.elim (Sum.elim (Sum.elim z s) y) ![u₀] ∘ embedG2) (Fin.last (n + m))) : EReal)
          rw [hinit_embed2, hlast_embed2]; simpa using hu₀_eq
        · rw [hu₀_eq, EReal.coe_lt_coe_iff] at hy; simpa using hy
      · left; simpa using hlt
  · rintro ⟨hlow, hupp⟩
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_) (le_iInf fun y ↦ ?_)
    · induction b with
      | bot => exact (not_lt_bot hb).elim
      | top => exact le_top
      | coe s =>
        rw [EReal.coe_lt_coe_iff] at hb
        rcases hupp ![s] with hnot | ⟨y, u, hgu, hus⟩
        · simp only [Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_fin_one] at hnot
          exact (hb.not_ge hnot).elim
        · change g (Fin.init (Sum.elim (Sum.elim (Sum.elim z ![s]) y) u ∘ embedG2)) =
              (((Sum.elim (Sum.elim (Sum.elim z ![s]) y) u ∘ embedG2) (Fin.last (n + m))) : EReal)
              at hgu
          rw [hinit_embed2, hlast_embed2] at hgu
          simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one] at hus
          exact (iInf_le _ y).trans (by rw [hgu]; exact EReal.coe_le_coe_iff.2 hus.le)
    · generalize hgy : g (Fin.append (Fin.init z) y) = v
      induction v with
      | bot => exact (hg.1 _ hgy).elim
      | top => exact le_top
      | coe u =>
        rw [EReal.coe_le_coe_iff]
        have hmem_G₁ : Sum.elim (Sum.elim z y) ![u] ∈ G₁ := by
          change g (Fin.init (Sum.elim (Sum.elim z y) ![u] ∘ embedG)) =
            (((Sum.elim (Sum.elim z y) ![u] ∘ embedG) (Fin.last (n + m))) : EReal)
          rw [hinit_embed, hlast_embed]
          simpa using hgy
        simpa using hlow y ![u] hmem_G₁

/-- **Smooth semialgebraic functions satisfy power-law Absil KL**: if
`f : EuclideanSpace ℝ (Fin n) → ℝ` is `C¹` at `xBar` and its coordinate pullback
`y ↦ (f (WithLp.toLp 2 y) : EReal)` is `VariationalAnalysis.IsSemialgebraicEReal`, then there exist
`M > 0` and `q ∈ [0, 1)` such that `HasAbsilKLPowerAt f xBar M q`. -/
theorem exists_hasAbsilKLPowerAt_of_isSemialgebraicEReal {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f xBar)
    (hsa : VariationalAnalysis.IsSemialgebraicEReal
      (fun y : Fin n → ℝ ↦ (f (WithLp.toLp 2 y) : EReal))) :
    ∃ M > 0, ∃ q ∈ Set.Ico 0 1, HasAbsilKLPowerAt f xBar M q := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  obtain ⟨U₀, hU₀, η, c, q, hc, hq, hdes, hkl⟩ :=
    VariationalAnalysis.exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal
      hsa (e.symm xBar)
  let C_norm : ℝ := ‖(e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ + 1
  have hC_pos : 0 < C_norm := by positivity
  let M : ℝ := (c * C_norm)⁻¹
  have hM : 0 < M := inv_pos.2 (mul_pos hc hC_pos)
  refine ⟨M, hM, q, hq, (hasAbsilKLPowerAt_iff_exists_nhds hM hq).2 ?_⟩
  have hU_nhds : e.symm ⁻¹' U₀ ∩ {x | ContDiffAt ℝ 1 f x} ∈ 𝓝 xBar :=
    Filter.inter_mem (e.symm.continuous.continuousAt.preimage_mem_nhds hU₀)
      (hf.eventually (by decide))
  have happ (z : EuclideanSpace ℝ (Fin n)) : f (WithLp.toLp 2 (e.symm z)) = f z := by
    change f (e (e.symm z)) = f z; rw [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨η, hdes.eta_pos, _, hU_nhds, fun x hx hlt hupp ↦ ?_⟩
  have hmem_pull : (fderiv ℝ f x).comp (e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∈
      VariationalAnalysis.limitingSubdiff
        (fun y : Fin n → ℝ ↦ (f (WithLp.toLp 2 y) : EReal)) (e.symm x) := by
    have hcomp_f : (fun y : Fin n → ℝ ↦ (f (WithLp.toLp 2 y) : EReal)) =
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (f z : EReal)) ∘ e := rfl
    rw [hcomp_f]
    refine (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e).2 ?_
    rw [ContinuousLinearEquiv.apply_symm_apply,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hx.2]
    exact Set.mem_singleton _
  have hineq := hkl (e.symm x) hx.1 (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    ⟨by simpa [happ] using hlt, by simpa [happ] using hupp⟩ _ hmem_pull
  simp only [EReal.toReal_coe, happ] at hineq
  set t : ℝ := f x - f xBar
  have ht_pos : 0 < t := sub_pos.2 hlt
  rw [TauCeti.deriv_lojasiewiczProfile hq.2 ht_pos, Real.rpow_neg ht_pos.le] at hineq
  have hcomp_norm :
      ‖(fderiv ℝ f x).comp (e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
        C_norm * ‖∇ f x‖ := by
    calc ‖(fderiv ℝ f x).comp (e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖
        ≤ ‖fderiv ℝ f x‖ * ‖(e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖(e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖∇ f x‖ := by
          rw [← toDual_gradient, LinearIsometryEquiv.norm_map, mul_comm]
      _ ≤ C_norm * ‖∇ f x‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [C_norm]; linarith) (norm_nonneg _)
  have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht_pos q
  have h1 : 1 ≤ c * (t ^ q)⁻¹ * (C_norm * ‖∇ f x‖) :=
    hineq.trans (mul_le_mul_of_nonneg_left hcomp_norm (mul_pos hc (inv_pos.2 htq_pos)).le)
  have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos hM htq_pos).le
  have hrhs : M * t ^ q * (c * (t ^ q)⁻¹ * (C_norm * ‖∇ f x‖)) = ‖∇ f x‖ := by
    dsimp [M]; field_simp [hc.ne', hC_pos.ne', htq_pos.ne']
  linarith

/-- **Smooth semialgebraic functions satisfy Absil KL**: if `f : EuclideanSpace ℝ (Fin n) → ℝ` is
`C¹` at `xBar` and its coordinate pullback `y ↦ (f (WithLp.toLp 2 y) : EReal)` is
`VariationalAnalysis.IsSemialgebraicEReal`, then `HasAbsilKLAt f xBar` holds. -/
theorem hasAbsilKLAt_of_isSemialgebraicEReal {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f xBar)
    (hsa : VariationalAnalysis.IsSemialgebraicEReal
      (fun y : Fin n → ℝ ↦ (f (WithLp.toLp 2 y) : EReal))) :
    HasAbsilKLAt f xBar := by
  obtain ⟨M, _, q, _, hpow⟩ := exists_hasAbsilKLPowerAt_of_isSemialgebraicEReal hf hsa
  exact hpow.hasAbsilKLAt

end SemialgebraicBridges

/-! ### Global convergence under primary and complementary descent conditions -/

section GlobalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma setIntegral_inv_nonneg_of_pos {η : ℝ} {ψ : ℝ → ℝ}
    (hpos : ∀ s ∈ Set.Ioo 0 η, 0 < ψ s) {t : ℝ} (ht : t < η) :
    0 ≤ ∫ s in Set.Ioo 0 t, (ψ s)⁻¹ := by
  by_cases ht0 : 0 < t
  · exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      inv_nonneg.2 (hpos s ⟨hs.1, hs.2.trans ht⟩).le
  · simp [Set.Ioo_eq_empty ht0]

private lemma mul_inv_le_setIntegral_sub_of_monotoneOn {η : ℝ} {ψ : ℝ → ℝ}
    (hmono : MonotoneOn ψ (Set.Ioo 0 η))
    (hpos : ∀ s ∈ Set.Ioo 0 η, 0 < ψ s)
    (hint : MeasureTheory.IntegrableOn (fun s ↦ (ψ s)⁻¹) (Set.Ioo 0 η) MeasureTheory.volume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 < b) (hbη : b < η) :
    (b - a) * (ψ b)⁻¹ ≤
      (∫ s in Set.Ioo 0 b, (ψ s)⁻¹) - ∫ s in Set.Ioo 0 a, (ψ s)⁻¹ := by
  have hsub_a : Set.Ioc 0 a ⊆ Set.Ioo 0 η := fun s hs ↦ ⟨hs.1, hs.2.trans_lt (hab.trans_lt hbη)⟩
  have hsub_ab : Set.Ioc a b ⊆ Set.Ioo 0 η := fun s hs ↦
    ⟨lt_of_le_of_lt ha hs.1, hs.2.trans_lt hbη⟩
  have hsub_oo : Set.Ioo a b ⊆ Set.Ioo 0 η := fun s hs ↦
    ⟨lt_of_le_of_lt ha hs.1, hs.2.trans hbη⟩
  have hsplit : (∫ s in Set.Ioo 0 b, (ψ s)⁻¹) - (∫ s in Set.Ioo 0 a, (ψ s)⁻¹) =
      ∫ s in Set.Ioo a b, (ψ s)⁻¹ := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo (x := 0) (y := a),
      ← Set.Ioc_union_Ioc_eq_Ioc ha hab,
      MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set hsub_a) (hint.mono_set hsub_ab),
      add_sub_cancel_left, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hsplit]
  have hmono_int : (∫ _s in Set.Ioo a b, (ψ b)⁻¹) ≤ ∫ s in Set.Ioo a b, (ψ s)⁻¹ :=
    MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp))
      (hint.mono_set hsub_oo) measurableSet_Ioo fun s hs ↦
        inv_anti₀ (hpos s (hsub_oo hs)) (hmono (hsub_oo hs) ⟨hb0, hbη⟩ hs.2.le)
  rwa [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.2 hab)] at hmono_int

private lemma tendsto_setIntegral_Ioo_zero {η : ℝ} {ψ : ℝ → ℝ}
    (hint : MeasureTheory.IntegrableOn (fun s ↦ (ψ s)⁻¹) (Set.Ioo 0 η) MeasureTheory.volume) :
    Tendsto (fun t : ℝ ↦ ∫ s in Set.Ioo 0 t, (ψ s)⁻¹) (𝓝[Set.Ico 0 η] 0) (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun t s ↦ (Set.Ioo 0 t).indicator (fun u ↦ (ψ u)⁻¹) s
  let bound : ℝ → ℝ := fun s ↦ ‖(Set.Ioo 0 η).indicator (fun u ↦ (ψ u)⁻¹) s‖
  have hbound_int : MeasureTheory.Integrable bound MeasureTheory.volume :=
    ((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 hint).norm
  have hF_meas : ∀ᶠ t in 𝓝[Set.Ico 0 η] 0,
      MeasureTheory.AEStronglyMeasurable (F t) MeasureTheory.volume := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2
      (hint.mono_set (Set.Ioo_subset_Ioo_right ht.2.le))).aestronglyMeasurable
  have hF_le : ∀ᶠ t in 𝓝[Set.Ico 0 η] 0, ∀ᵐ s ∂MeasureTheory.volume, ‖F t s‖ ≤ bound s := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Eventually.of_forall fun s ↦ by
      by_cases hs : s ∈ Set.Ioo 0 t
      · simp [F, bound, hs, show s ∈ Set.Ioo 0 η from ⟨hs.1, hs.2.trans ht.2⟩]
      · simp [F, bound, hs]
  have hF_lim : ∀ᵐ s ∂MeasureTheory.volume,
      Tendsto (fun t ↦ F t s) (𝓝[Set.Ico 0 η] 0) (𝓝 0) := by
    refine Eventually.of_forall fun s ↦ ?_
    by_cases hs : 0 < s
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with t ht
      simp [F, show s ∉ Set.Ioo 0 t from fun h ↦ (not_lt_of_ge h.2.le) ht.out]
    · exact tendsto_const_nhds.congr fun t ↦ by
        simp [F, show s ∉ Set.Ioo 0 t from fun h ↦ hs h.1]
  simpa [F, MeasureTheory.integral_indicator measurableSet_Ioo] using
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      hF_meas hF_le hbound_int hF_lim

private lemma antitone_from_nat {g : ℕ → ℝ} {N₀ : ℕ} (h : ∀ k ≥ N₀, g (k + 1) ≤ g k)
    {i j : ℕ} (hi : N₀ ≤ i) (hij : i ≤ j) : g j ≤ g i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction m with
  | zero => rfl
  | succ m ih => exact (h (i + m) (hi.trans (Nat.le_add_right i m))).trans ih

private lemma norm_step_le_integral_diff {f : E → ℝ} {x : ℕ → E} {xBar : E}
    {σ η : ℝ} {U : Set E} {ψ : ℝ → ℝ} {k : ℕ}
    (hσ : 0 < σ)
    (hmono : MonotoneOn ψ (Set.Ioo 0 η))
    (hpos : ∀ s ∈ Set.Ioo 0 η, 0 < ψ s)
    (hint : MeasureTheory.IntegrableOn (fun s ↦ (ψ s)⁻¹) (Set.Ioo 0 η) MeasureTheory.volume)
    (hkl : ∀ y ∈ U, f xBar < f y → f y < f xBar + η → ψ (f y - f xBar) ≤ ‖∇ f y‖)
    (hxU : x k ∈ U) (hlt : f xBar < f (x k)) (hupp : f (x k) < f xBar + η)
    (hge_next : f xBar ≤ f (x (k + 1)))
    (hdec : σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1))) :
    ‖x (k + 1) - x k‖ ≤
      σ⁻¹ * ((∫ s in Set.Ioo 0 (f (x k) - f xBar), (ψ s)⁻¹) -
        ∫ s in Set.Ioo 0 (f (x (k + 1)) - f xBar), (ψ s)⁻¹) := by
  set b : ℝ := f (x k) - f xBar
  set a : ℝ := f (x (k + 1)) - f xBar
  have hb0 : 0 < b := sub_pos.2 hlt
  have hbη : b < η := by dsimp [b]; linarith
  have ha0 : 0 ≤ a := sub_nonneg.2 hge_next
  have hab : a ≤ b := by
    have hnn : 0 ≤ σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ := by positivity
    dsimp [a, b]; linarith
  have hψ_pos : 0 < ψ b := hpos b ⟨hb0, hbη⟩
  have h1 : σ * ψ b * ‖x (k + 1) - x k‖ ≤ b - a := by
    calc σ * ψ b * ‖x (k + 1) - x k‖
        ≤ σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hkl (x k) hxU hlt hupp) hσ.le) (norm_nonneg _)
      _ ≤ f (x k) - f (x (k + 1)) := hdec
      _ = b - a := by dsimp [a, b]; ring
  have h2 : ‖x (k + 1) - x k‖ ≤ σ⁻¹ * ((b - a) * (ψ b)⁻¹) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_pos.2 (mul_pos hσ hψ_pos)).le
    rw [inv_mul_cancel_left₀ (mul_pos hσ hψ_pos).ne', mul_inv] at hmul
    linarith [show σ⁻¹ * (ψ b)⁻¹ * (b - a) = σ⁻¹ * ((b - a) * (ψ b)⁻¹) by ring]
  exact h2.trans (mul_le_mul_of_nonneg_left
    (mul_inv_le_setIntegral_sub_of_monotoneOn hmono hpos hint ha0 hab hb0 hbη) (inv_pos.2 hσ).le)

/-- **Finite-length step summability under Absil KL descent**: if `f : E → ℝ` is differentiable,
`x : ℕ → E` eventually satisfies the primary descent condition
`σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1))` (`σ > 0`) and complementary
descent condition `f (x (k + 1)) = f (x k) → x (k + 1) = x k`, and `xBar` is a cluster point of `x`
at which `HasAbsilKLAt f xBar` holds, then `∑ k, ‖x (k + 1) - x k‖ < ∞`. -/
theorem summable_norm_sub_of_absilKL_descent {f : E → ℝ} {x : ℕ → E} {xBar : E}
    (hf : Differentiable ℝ f)
    (hH1 : ∃ σ > 0, ∀ᶠ k in Filter.atTop,
      σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)))
    (hH2 : ∀ᶠ k in Filter.atTop, f (x (k + 1)) = f (x k) → x (k + 1) = x k)
    (hacc : MapClusterPt xBar Filter.atTop x)
    (hKL : HasAbsilKLAt f xBar) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) := by
  obtain ⟨σ, hσ, hev1⟩ := hH1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev1
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hH2
  let N₀ : ℕ := max N₁ N₂
  have hstep_dec : ∀ k ≥ N₀,
      σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)) := fun k hk ↦
    hN₁ k ((le_max_left N₁ N₂).trans hk)
  have hstep_eq : ∀ k ≥ N₀, f (x (k + 1)) = f (x k) → x (k + 1) = x k := fun k hk ↦
    hN₂ k ((le_max_right N₁ N₂).trans hk)
  have hf_anti : ∀ k ≥ N₀, f (x (k + 1)) ≤ f (x k) := fun k hk ↦ by
    linarith [hstep_dec k hk, show 0 ≤ σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ by positivity]
  obtain ⟨φ_sub, hφ_mono, hφ_lim⟩ := hacc.tendsto_subseq
  have hf_sub_lim : Tendsto (fun j ↦ f (x (φ_sub j))) atTop (𝓝 (f xBar)) :=
    (hf.continuous.continuousAt.tendsto).comp hφ_lim
  have hf_ge : ∀ k ≥ N₀, f xBar ≤ f (x k) := fun k hk ↦ by
    refine le_of_tendsto hf_sub_lim ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    exact antitone_from_nat (g := fun n ↦ f (x n)) hf_anti hk (hj.trans (hφ_mono.id_le j))
  by_cases hreach : ∃ K ≥ N₀, f (x K) = f xBar
  · obtain ⟨K, hKN₀, hK_eq⟩ := hreach
    have hconst_x : ∀ j : ℕ, x (K + j + 1) = x (K + j) := fun j ↦ by
      have h1 : f (x (K + j)) = f xBar :=
        le_antisymm
          ((antitone_from_nat (g := fun n ↦ f (x n)) hf_anti hKN₀
            (Nat.le_add_right K j)).trans_eq hK_eq)
          (hf_ge (K + j) (hKN₀.trans (Nat.le_add_right K j)))
      have h2 : f (x (K + j + 1)) = f xBar :=
        le_antisymm
          ((antitone_from_nat (g := fun n ↦ f (x n)) hf_anti hKN₀
            (Nat.le_add_right K (j + 1))).trans_eq hK_eq)
          (hf_ge (K + j + 1) (hKN₀.trans (Nat.le_add_right K (j + 1))))
      exact hstep_eq (K + j) (hKN₀.trans (Nat.le_add_right K j)) (h2.trans h1.symm)
    refine (summable_nat_add_iff K).1 ?_
    have hzero_seq : (fun j : ℕ ↦ ‖x (j + K + 1) - x (j + K)‖) = fun _ ↦ (0 : ℝ) := by
      ext j; rw [Nat.add_comm j K, hconst_x j, sub_self, norm_zero]
    rw [hzero_seq]
    exact summable_zero
  · push Not at hreach
    have hf_gt : ∀ k ≥ N₀, f xBar < f (x k) := fun k hk ↦
      lt_of_le_of_ne (hf_ge k hk) (hreach k hk).symm
    rcases hKL with ⟨η, U, ψ, hη, hU, hmono, hpos, hint, hkl⟩
    obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.1 hU
    let Φ : ℝ → ℝ := fun t ↦ ∫ s in Set.Ioo 0 t, (ψ s)⁻¹
    obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := Metric.mem_nhdsWithin_iff.1
      (tendsto_setIntegral_Ioo_zero hint (Iio_mem_nhds (mul_pos hσ (half_pos hr))))
    let δ : ℝ := min (η / 2) δ₁
    have hδ_pos : 0 < δ := lt_min (half_pos hη) hδ₁_pos
    have hδ_lt_η : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
    have hΦ_small : ∀ t ∈ Set.Ioo 0 δ, σ⁻¹ * Φ t < r / 2 := fun t ht ↦ by
      have hlt : Φ t < σ * (r / 2) := hδ₁_lt
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
            exact ht.2.trans_le (min_le_right _ _),
         ⟨ht.1.le, ht.2.trans hδ_lt_η⟩⟩
      calc σ⁻¹ * Φ t < σ⁻¹ * (σ * (r / 2)) := mul_lt_mul_of_pos_left hlt (inv_pos.2 hσ)
        _ = r / 2 := inv_mul_cancel_left₀ hσ.ne' (r / 2)
    obtain ⟨m₀, hm₀N, hm₀_dist, hm₀_val⟩ :=
      ((eventually_ge_atTop N₀).and
        ((hφ_lim.eventually (Metric.ball_mem_nhds xBar (half_pos hr))).and
          (hf_sub_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right (f xBar) hδ_pos))))).exists
    let K : ℕ := φ_sub m₀
    have hKN₀ : N₀ ≤ K := hm₀N.trans (hφ_mono.id_le m₀)
    let e : ℕ → ℝ := fun j ↦ f (x (K + j)) - f xBar
    have he_pos : ∀ j : ℕ, 0 < e j := fun j ↦
      sub_pos.2 (hf_gt (K + j) (hKN₀.trans (Nat.le_add_right K j)))
    have he0_lt_δ : e 0 < δ := by
      change f (x (K + 0)) - f xBar < δ
      rw [Nat.add_zero]
      linarith
    have he_lt_η : ∀ j : ℕ, e j < η := fun j ↦ by
      have hle : e j ≤ e 0 := by
        dsimp [e]
        linarith [antitone_from_nat (g := fun n ↦ f (x n)) hf_anti hKN₀ (Nat.le_add_right K j)]
      exact hle.trans_lt (he0_lt_δ.trans hδ_lt_η)
    have hind : ∀ m : ℕ,
        (∀ j ≤ m, x (K + j) ∈ Metric.ball xBar r) ∧
          (∑ j ∈ Finset.range m, ‖x (K + j + 1) - x (K + j)‖ ≤ σ⁻¹ * (Φ (e 0) - Φ (e m))) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun j hj ↦ ?_, by simp⟩
        obtain rfl : j = 0 := Nat.le_zero.1 hj
        rw [Nat.add_zero, Metric.mem_ball]
        exact hm₀_dist.trans (half_lt_self hr)
      | succ m ih =>
        have hstep_m : ‖x (K + m + 1) - x (K + m)‖ ≤ σ⁻¹ * (Φ (e m) - Φ (e (m + 1))) :=
          norm_step_le_integral_diff hσ hmono hpos hint hkl (hball_sub (ih.1 m le_rfl))
            (hf_gt (K + m) (hKN₀.trans (Nat.le_add_right K m)))
            (by have := he_lt_η m; dsimp [e] at this; linarith)
            (hf_ge (K + m + 1) (hKN₀.trans (Nat.le_add_right K (m + 1))))
            (hstep_dec (K + m) (hKN₀.trans (Nat.le_add_right K m)))
        have hsum_succ : ∑ j ∈ Finset.range (m + 1), ‖x (K + j + 1) - x (K + j)‖ ≤
            σ⁻¹ * (Φ (e 0) - Φ (e (m + 1))) := by
          rw [Finset.sum_range_succ]; linarith [ih.2]
        refine ⟨fun j hj ↦ ?_, hsum_succ⟩
        rcases Nat.of_le_succ hj with hjm | rfl
        · exact ih.1 j hjm
        · rw [Metric.mem_ball, dist_eq_norm]
          have htele : x (K + (m + 1)) - x K =
              ∑ j ∈ Finset.range (m + 1), (x (K + j + 1) - x (K + j)) := by
            simpa [Nat.add_assoc] using (Finset.sum_range_sub (fun j ↦ x (K + j)) (m + 1)).symm
          have hΦ_nn : 0 ≤ Φ (e (m + 1)) := setIntegral_inv_nonneg_of_pos hpos (he_lt_η (m + 1))
          have hsum_lt : ∑ j ∈ Finset.range (m + 1), ‖x (K + j + 1) - x (K + j)‖ < r / 2 :=
            (hsum_succ.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hσ).le)).trans_lt
              (hΦ_small (e 0) ⟨he_pos 0, he0_lt_δ⟩)
          have hnorm_lt : ‖x (K + (m + 1)) - x K‖ < r / 2 :=
            (htele ▸ norm_sum_le _ _).trans_lt hsum_lt
          have hdistK : ‖x K - xBar‖ < r / 2 := by rwa [← dist_eq_norm]
          calc ‖x (K + (m + 1)) - xBar‖
              = ‖(x (K + (m + 1)) - x K) + (x K - xBar)‖ := by congr 1; abel
            _ ≤ ‖x (K + (m + 1)) - x K‖ + ‖x K - xBar‖ := norm_add_le _ _
            _ < r / 2 + r / 2 := add_lt_add hnorm_lt hdistK
            _ = r := add_halves r
    refine (summable_nat_add_iff K).1 ?_
    refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (c := σ⁻¹ * Φ (e 0)) fun m ↦ ?_
    have heq_sum : (∑ j ∈ Finset.range m, ‖x (j + K + 1) - x (j + K)‖) =
        ∑ j ∈ Finset.range m, ‖x (K + j + 1) - x (K + j)‖ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm j K]
    rw [heq_sum]
    have hΦ_nn : 0 ≤ Φ (e m) := setIntegral_inv_nonneg_of_pos hpos (he_lt_η m)
    exact (hind m).2.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hσ).le)

/-- **Global iterate convergence under Absil KL descent**: if `f : E → ℝ` is differentiable,
`x : ℕ → E` eventually satisfies the primary descent condition
`σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1))` (`σ > 0`) and complementary
descent condition `f (x (k + 1)) = f (x k) → x (k + 1) = x k`, and `xBar` is a cluster point of `x`
at which `HasAbsilKLAt f xBar` holds, then `x` converges to `xBar`. -/
theorem tendsto_of_absilKL_descent {f : E → ℝ} {x : ℕ → E} {xBar : E}
    (hf : Differentiable ℝ f)
    (hH1 : ∃ σ > 0, ∀ᶠ k in Filter.atTop,
      σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)))
    (hH2 : ∀ᶠ k in Filter.atTop, f (x (k + 1)) = f (x k) → x (k + 1) = x k)
    (hacc : MapClusterPt xBar Filter.atTop x)
    (hKL : HasAbsilKLAt f xBar) :
    Tendsto x atTop (𝓝 xBar) := by
  have hcauchy : CauchySeq x :=
    cauchySeq_of_dist_le_of_summable (fun k ↦ ‖x (k + 1) - x k‖)
      (fun k ↦ by rw [dist_eq_norm, norm_sub_rev])
      (summable_norm_sub_of_absilKL_descent hf hH1 hH2 hacc hKL)
  obtain ⟨xLim, hxLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨φ_sub, hφ_mono, hφ_lim⟩ := hacc.tendsto_subseq
  exact tendsto_nhds_unique (hxLim.comp hφ_mono.tendsto_atTop) hφ_lim ▸ hxLim

end GlobalConvergence

/-! ### Convergence rates under power-law Absil KL profiles -/

section ConvergenceRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma norm_step_le_rpow_diff_of_quad_decrease {F_sp : Type*} [NormedAddCommGroup F_sp]
    {v : F_sp} {e₀ e₁ η M q a_dec C₂ : ℝ}
    (hη : 0 < η) (hM : 0 < M) (hq : q ∈ Set.Ico 0 1) (ha : 0 < a_dec) (hC₂ : 0 < C₂)
    (he₁_nn : 0 ≤ e₁) (he_anti : e₁ ≤ e₀) (he₀_lt : e₀ < η)
    (hzero : e₀ = 0 → v = 0)
    (hdec : a_dec * ‖v‖ ^ 2 ≤ e₀ - e₁)
    (hkl : 0 < e₀ → 1 ≤ M⁻¹ * e₀ ^ (-q) * (C₂ * ‖v‖)) :
    ‖v‖ ≤ (C₂ / a_dec) * ((M * (1 - q))⁻¹ * e₀ ^ (1 - q) - (M * (1 - q))⁻¹ * e₁ ^ (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  let M_des : ℝ := (M * (1 - q))⁻¹
  have hM_des : 0 < M_des := inv_pos.2 (mul_pos hM h1q)
  rcases eq_or_lt_of_le (norm_nonneg v) with hnorm0 | hnorm_pos
  · rw [← hnorm0]
    exact mul_nonneg (div_pos hC₂ ha).le
      (sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he₁_nn he_anti h1q.le) hM_des.le))
  · have he₀_pos : 0 < e₀ := by
      by_contra hle; push Not at hle
      have hv0 : v = 0 := hzero (le_antisymm hle (he₁_nn.trans he_anti))
      rw [hv0, norm_zero] at hnorm_pos
      exact lt_irrefl 0 hnorm_pos
    have hdes_prof := TauCeti.isDesingularizingOn_lojasiewiczProfile hη (inv_pos.2 hM) hq
    have hprof_eq (t : ℝ) (ht : 0 ≤ t) :
        TauCeti.lojasiewiczProfile M⁻¹ q t = M_des * t ^ (1 - q) := by
      rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg hq.2 ht]
      dsimp [M_des]; field_simp [hM.ne', h1q.ne']
    have hconc := hdes_prof.mul_sub_le_sub he₁_nn he_anti he₀_lt he₀_pos
    rw [hprof_eq e₀ he₀_pos.le, hprof_eq e₁ he₁_nn,
      TauCeti.deriv_lojasiewiczProfile hq.2 he₀_pos] at hconc
    have h1 : a_dec * ‖v‖ ^ 2 ≤ M⁻¹ * e₀ ^ (-q) * (C₂ * ‖v‖) * (e₀ - e₁) :=
      hdec.trans (le_mul_of_one_le_left (sub_nonneg.2 he_anti) (hkl he₀_pos))
    have h2 : a_dec * ‖v‖ ^ 2 ≤ C₂ * ‖v‖ * (M_des * e₀ ^ (1 - q) - M_des * e₁ ^ (1 - q)) :=
      (show a_dec * ‖v‖ ^ 2 ≤ C₂ * ‖v‖ * (M⁻¹ * e₀ ^ (-q) * (e₀ - e₁)) by linarith).trans
        (mul_le_mul_of_nonneg_left hconc (mul_nonneg hC₂.le hnorm_pos.le))
    have h3 : a_dec * ‖v‖ ≤ C₂ * (M_des * e₀ ^ (1 - q) - M_des * e₁ ^ (1 - q)) :=
      le_of_mul_le_mul_left (a := ‖v‖) (by linarith) hnorm_pos
    rwa [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ a_dec]

private lemma absilKLPower_trichotomy_aux {f : E → ℝ} {x d : ℕ → E} {xBar : E}
    {τ α β M q : ℝ}
    (hf : Differentiable ℝ f)
    (hτ : 0 < τ) (hα : 0 < α) (hβ : 0 < β)
    (hstep : ∀ k, x (k + 1) = x k + τ • d k)
    (hdec : ∀ᶠ k in Filter.atTop, α * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hgrad : ∀ᶠ k in Filter.atTop, ‖∇ f (x k)‖ ≤ β * ‖d k‖)
    (hacc : MapClusterPt xBar Filter.atTop x)
    (hM : 0 < M) (hq : q ∈ Set.Ico 0 1)
    (hKL : HasAbsilKLPowerAt f xBar M q) :
    (q = 0 → ∃ k₀ : ℕ, ∀ k ≥ k₀, x k = xBar) ∧
    (q ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo x xBar) ∧
    (q ∈ Set.Ioo (1 / 2) 1 →
      ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        ‖x k - xBar‖ ≤ C * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
  have hnorm_step : ∀ k, ‖x (k + 1) - x k‖ = τ * ‖d k‖ := fun k ↦ by
    rw [hstep k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.le]
  have hH1 : ∃ σ > 0, ∀ᶠ k in Filter.atTop,
      σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)) := by
    refine ⟨α / (β * τ), div_pos hα (mul_pos hβ hτ), ?_⟩
    filter_upwards [hdec, hgrad] with k hk_dec hk_grad
    rw [hnorm_step k]
    calc α / (β * τ) * ‖∇ f (x k)‖ * (τ * ‖d k‖)
        ≤ α / (β * τ) * (β * ‖d k‖) * (τ * ‖d k‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk_grad (div_pos hα (mul_pos hβ hτ)).le)
            (mul_nonneg hτ.le (norm_nonneg _))
      _ = α * ‖d k‖ ^ 2 := by field_simp [hβ.ne', hτ.ne']
      _ ≤ f (x k) - f (x (k + 1)) := hk_dec
  have hH2 : ∀ᶠ k in Filter.atTop, f (x (k + 1)) = f (x k) → x (k + 1) = x k := by
    filter_upwards [hdec] with k hk_dec heq
    have hd0 : d k = 0 := norm_eq_zero.1
      (sq_eq_zero_iff.1 (le_antisymm (by nlinarith [hk_dec, heq]) (sq_nonneg _)))
    simp [hstep k, hd0]
  have hx : Tendsto x atTop (𝓝 xBar) :=
    tendsto_of_absilKL_descent hf hH1 hH2 hacc hKL.hasAbsilKLAt
  have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xBar)) :=
    (hf.continuous.continuousAt.tendsto).comp hx
  obtain ⟨η, hη, U, hU, hkl_bound⟩ := (hasAbsilKLPowerAt_iff_exists_nhds hM hq).1 hKL
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    hdec.and (hgrad.and ((hx.eventually hU).and
      (hf_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right (f xBar) hη)))))
  let E_seq : ℕ → ℝ := fun k ↦ f (x k) - f xBar
  have hE_anti : ∀ k ≥ N, E_seq (k + 1) ≤ E_seq k := fun k hk ↦ by
    dsimp [E_seq]; linarith [(hN k hk).1, mul_nonneg hα.le (sq_nonneg ‖d k‖)]
  have hE_lim : Tendsto E_seq atTop (𝓝 0) := by simpa [E_seq] using hf_lim.sub_const (f xBar)
  have hE_nn : ∀ k ≥ N, 0 ≤ E_seq k := fun k hk ↦ by
    refine le_of_tendsto hE_lim ?_
    filter_upwards [eventually_ge_atTop k] with m hm
    exact antitone_from_nat hE_anti hk hm
  have hzero : ∀ k ≥ N, E_seq k = 0 → x (k + 1) = x k := fun k hk h0 ↦ by
    have h1 : E_seq (k + 1) = 0 :=
      le_antisymm (h0 ▸ hE_anti k hk) (hE_nn (k + 1) (hk.trans (Nat.le_succ k)))
    have hdiff0 : f (x k) - f (x (k + 1)) = 0 := by dsimp [E_seq] at h0 h1; linarith
    have hd0 : d k = 0 := norm_eq_zero.1
      (sq_eq_zero_iff.1 (le_antisymm (by nlinarith [(hN k hk).1, hdiff0]) (sq_nonneg _)))
    simp [hstep k, hd0]
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  let M_des : ℝ := (M * (1 - q))⁻¹
  let a_dec : ℝ := α / τ ^ 2
  let C₂ : ℝ := β / τ
  have ha_dec : 0 < a_dec := div_pos hα (sq_pos_of_pos hτ)
  have hC₂ : 0 < C₂ := div_pos hβ hτ
  have hkl_inv : ∀ k ≥ N, 0 < E_seq k →
      1 ≤ M⁻¹ * E_seq k ^ (-q) * (C₂ * ‖x (k + 1) - x k‖) := fun k hk hEk_pos ↦ by
    have hsp := hN k hk
    have hkl_k : M * E_seq k ^ q ≤ ‖∇ f (x k)‖ :=
      hkl_bound (x k) hsp.2.2.1 (by dsimp [E_seq] at hEk_pos; linarith) hsp.2.2.2
    have hgrad_k : ‖∇ f (x k)‖ ≤ C₂ * ‖x (k + 1) - x k‖ := by
      rw [hnorm_step k, show C₂ * (τ * ‖d k‖) = β * ‖d k‖ by dsimp [C₂]; field_simp [hτ.ne']]
      exact hsp.2.1
    have hmul := mul_le_mul_of_nonneg_left (hkl_k.trans hgrad_k)
      (mul_pos (inv_pos.2 hM) (Real.rpow_pos_of_pos hEk_pos (-q))).le
    have hlhs : M⁻¹ * E_seq k ^ (-q) * (M * E_seq k ^ q) = 1 := by
      calc M⁻¹ * E_seq k ^ (-q) * (M * E_seq k ^ q)
          = (M⁻¹ * M) * (E_seq k ^ (-q) * E_seq k ^ q) := by ring
        _ = 1 := by
            rw [inv_mul_cancel₀ hM.ne', ← Real.rpow_add hEk_pos, neg_add_cancel, Real.rpow_zero,
              mul_one]
    rwa [hlhs] at hmul
  have hkl_step : ∀ k ≥ N, 0 < E_seq k →
      1 ≤ M_des * (1 - q) * E_seq k ^ (-q) * (C₂ * ‖x (k + 1) - x k‖) := fun k hk hEk_pos ↦ by
    rw [show M_des * (1 - q) = M⁻¹ by dsimp [M_des]; field_simp [hM.ne', h1q.ne']]
    exact hkl_inv k hk hEk_pos
  have hdesc_step : ∀ k ≥ N, ‖x (k + 1) - x k‖ ≤
      (C₂ / a_dec) * (M_des * E_seq k ^ (1 - q) - M_des * E_seq (k + 1) ^ (1 - q)) :=
    fun k hk ↦ norm_step_le_rpow_diff_of_quad_decrease hη hM hq ha_dec hC₂
      (hE_nn (k + 1) (hk.trans (Nat.le_succ k))) (hE_anti k hk)
      (by have := (hN k hk).2.2.2; dsimp [E_seq]; linarith)
      (fun h0 ↦ sub_eq_zero.2 (hzero k hk h0))
      (by rw [hnorm_step k, show a_dec * (τ * ‖d k‖) ^ 2 = α * ‖d k‖ ^ 2 by
            dsimp [a_dec]; field_simp [hτ.ne']]
          have := (hN k hk).1; dsimp [E_seq]; linarith)
      (hkl_inv k hk)
  exact discrete_lojasiewicz_rate_trichotomy (inv_pos.2 (mul_pos hM h1q)) hq
    (div_pos hC₂ ha_dec) hC₂ hx hE_nn hE_anti hE_lim hzero hdesc_step hkl_step

/-- **R-linear convergence under power-law Absil KL with `q ∈ (0, 1 / 2]`**: if `f : E → ℝ` is
differentiable, `x (k + 1) = x k + τ • d k` eventually satisfies sufficient decrease
`α * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1))` and gradient control `‖∇ f (x k)‖ ≤ β * ‖d k‖` with
`τ, α, β > 0`, and `xBar` is a cluster point of `x` where `HasAbsilKLPowerAt f xBar M q` holds with
`M > 0` and `q ∈ (0, 1 / 2]`, then `x` converges R-linearly to `xBar`. -/
theorem convergesRLinearlyTo_of_absilKLPower_descent {f : E → ℝ} {x d : ℕ → E} {xBar : E}
    {τ α β M q : ℝ}
    (hf : Differentiable ℝ f)
    (hτ : 0 < τ) (hα : 0 < α) (hβ : 0 < β)
    (hstep : ∀ k, x (k + 1) = x k + τ • d k)
    (hdec : ∀ᶠ k in Filter.atTop, α * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hgrad : ∀ᶠ k in Filter.atTop, ‖∇ f (x k)‖ ≤ β * ‖d k‖)
    (hacc : MapClusterPt xBar Filter.atTop x)
    (hM : 0 < M) (hq : q ∈ Set.Ioc 0 (1 / 2))
    (hKL : HasAbsilKLPowerAt f xBar M q) :
    ConvergesRLinearlyTo x xBar :=
  (absilKLPower_trichotomy_aux hf hτ hα hβ hstep hdec hgrad hacc hM
    ⟨hq.1.le, by linarith [hq.2]⟩ hKL).2.1 hq

/-- **Explicit polynomial decay bound under power-law Absil KL with `q ∈ (1 / 2, 1)`**: under the
same step-direction descent hypotheses with `q ∈ (1 / 2, 1)`, there exist `C > 0` and `k₀ : ℕ`
such that `‖x k - xBar‖ ≤ C * (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))` for all `k ≥ k₀`. -/
theorem exists_norm_sub_le_rpow_of_absilKLPower_descent {f : E → ℝ} {x d : ℕ → E} {xBar : E}
    {τ α β M q : ℝ}
    (hf : Differentiable ℝ f)
    (hτ : 0 < τ) (hα : 0 < α) (hβ : 0 < β)
    (hstep : ∀ k, x (k + 1) = x k + τ • d k)
    (hdec : ∀ᶠ k in Filter.atTop, α * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hgrad : ∀ᶠ k in Filter.atTop, ‖∇ f (x k)‖ ≤ β * ‖d k‖)
    (hacc : MapClusterPt xBar Filter.atTop x)
    (hM : 0 < M) (hq : q ∈ Set.Ioo (1 / 2) 1)
    (hKL : HasAbsilKLPowerAt f xBar M q) :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ‖x k - xBar‖ ≤ C * (k : ℝ) ^ (-((1 - q) / (2 * q - 1))) :=
  (absilKLPower_trichotomy_aux hf hτ hα hβ hstep hdec hgrad hacc hM
    ⟨by linarith [hq.1], hq.2⟩ hKL).2.2 hq

/-- **Asymptotic `O(k ^ (-((1 - q) / (2 * q - 1))))` rate under power-law Absil KL with
`q ∈ (1 / 2, 1)`**. -/
theorem isBigO_norm_sub_rpow_of_absilKLPower_descent {f : E → ℝ} {x d : ℕ → E} {xBar : E}
    {τ α β M q : ℝ}
    (hf : Differentiable ℝ f)
    (hτ : 0 < τ) (hα : 0 < α) (hβ : 0 < β)
    (hstep : ∀ k, x (k + 1) = x k + τ • d k)
    (hdec : ∀ᶠ k in Filter.atTop, α * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hgrad : ∀ᶠ k in Filter.atTop, ‖∇ f (x k)‖ ≤ β * ‖d k‖)
    (hacc : MapClusterPt xBar Filter.atTop x)
    (hM : 0 < M) (hq : q ∈ Set.Ioo (1 / 2) 1)
    (hKL : HasAbsilKLPowerAt f xBar M q) :
    (fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
  obtain ⟨C, _, k₀, hk₀⟩ :=
    exists_norm_sub_le_rpow_of_absilKLPower_descent hf hτ hα hβ hstep hdec hgrad hacc hM hq hKL
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max k₀ 1)] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 ((le_max_right k₀ 1).trans hk)
  have hrpow_pos : 0 < (k : ℝ) ^ (-((1 - q) / (2 * q - 1))) := Real.rpow_pos_of_pos hk_pos _
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hrpow_pos.le]
  exact hk₀ k ((le_max_left k₀ 1).trans hk)

/-- **Convergence rate dichotomy under power-law Absil KL (`q ∈ (0, 1)`)**: along any step-direction
sequence `x (k + 1) = x k + τ • d k` eventually satisfying `α * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1))`
and `‖∇ f (x k)‖ ≤ β * ‖d k‖` (`τ, α, β > 0`), if `xBar` is a cluster point of `x` where
`HasAbsilKLPowerAt f xBar M q` holds (`M > 0`, `q ∈ (0, 1)`), then:
- `(i)` for `q ∈ (0, 1 / 2]`, `x` converges R-linearly to `xBar`;
- `(ii)` for `q ∈ (1 / 2, 1)`, `‖x k - xBar‖ = O(k ^ (-((1 - q) / (2 * q - 1))))` as `k → ∞`. -/
theorem absilKLPower_rate_dichotomy {f : E → ℝ} {x d : ℕ → E} {xBar : E}
    {τ α β M q : ℝ}
    (hf : Differentiable ℝ f)
    (hτ : 0 < τ) (hα : 0 < α) (hβ : 0 < β)
    (hstep : ∀ k, x (k + 1) = x k + τ • d k)
    (hdec : ∀ᶠ k in Filter.atTop, α * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1)))
    (hgrad : ∀ᶠ k in Filter.atTop, ‖∇ f (x k)‖ ≤ β * ‖d k‖)
    (hacc : MapClusterPt xBar Filter.atTop x)
    (hM : 0 < M) (hq : q ∈ Set.Ioo 0 1)
    (hKL : HasAbsilKLPowerAt f xBar M q) :
    (q ∈ Set.Ioc 0 (1 / 2) → ConvergesRLinearlyTo x xBar) ∧
    (q ∈ Set.Ioo (1 / 2) 1 →
      (fun k : ℕ ↦ ‖x k - xBar‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) :=
  ⟨fun hq₁ ↦ (absilKLPower_trichotomy_aux hf hτ hα hβ hstep hdec hgrad hacc hM
      ⟨hq.1.le, hq.2⟩ hKL).2.1 hq₁,
   fun hq₂ ↦ isBigO_norm_sub_rpow_of_absilKLPower_descent
      hf hτ hα hβ hstep hdec hgrad hacc hM hq₂ hKL⟩

end ConvergenceRates

/-! ### Non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` -/

section Benchmark

/-- Concrete non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)`: the quadratic objective
`f(y) = ‖y‖ ^ 2 / 2` and non-stationary gradient descent trajectory `x (k + 1) = (1 / 2) • x k`
from `x 0 ≠ 0` simultaneously inhabit `Differentiable ℝ f`, `IsStationaryPoint f 0`,
`HasAbsilKLPowerAt f 0 1 (1 / 2)`, `HasAbsilKLAt f 0`, the primary and complementary descent
conditions, `MapClusterPt 0 atTop x`, `Summable (fun k ↦ ‖x (k + 1) - x k‖)`, and
`ConvergesRLinearlyTo x 0`. -/
theorem exists_euclidean_absilKL_linear_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x d : ℕ → EuclideanSpace ℝ (Fin 2)),
      x 0 ≠ 0 ∧
      Differentiable ℝ f ∧
      IsStationaryPoint f 0 ∧
      HasAbsilKLPowerAt f 0 1 (1 / 2) ∧
      HasAbsilKLAt f 0 ∧
      (∀ k, x (k + 1) = x k + (1 / 2 : ℝ) • d k ∧ x (k + 1) ≠ x k) ∧
      (∀ k, (3 / 8 : ℝ) * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1))) ∧
      (∀ k, ‖∇ f (x k)‖ ≤ 1 * ‖d k‖) ∧
      (∃ σ > 0, ∀ k, σ * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1))) ∧
      (∀ k, f (x (k + 1)) = f (x k) → x (k + 1) = x k) ∧
      MapClusterPt 0 Filter.atTop x ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ConvergesRLinearlyTo x 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((1 / 2 : ℝ) ^ k) • e₀
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ -x k
  have hgrad_at : ∀ y : EuclideanSpace ℝ (Fin 2), HasGradientAt f y y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL_hilbert]
    exact TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt y
  have hf_diff : Differentiable ℝ f := fun y ↦ (hgrad_at y).differentiableAt
  have hgrad_eq : ∀ y : EuclideanSpace ℝ (Fin 2), ∇ f y = y := fun y ↦ (hgrad_at y).gradient
  have hstat : IsStationaryPoint f 0 := by rw [isStationaryPoint_iff, hgrad_eq]
  have hpow : HasAbsilKLPowerAt f 0 1 (1 / 2) := by
    rw [hasAbsilKLPowerAt_iff_exists_nhds zero_lt_one ⟨by norm_num, by norm_num⟩]
    refine ⟨1, zero_lt_one, Set.univ, Filter.univ_mem, fun y _ _ _ ↦ ?_⟩
    rw [hgrad_eq, one_mul, ← Real.sqrt_eq_rpow]
    dsimp [f]
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
    exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y‖] : ‖y‖ ^ 2 / 2 ≤ ‖y‖ ^ 2)).trans_eq
      (Real.sqrt_sq (norm_nonneg y))
  have hx_norm : ∀ k : ℕ, ‖x k‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by simp [x, norm_smul, he₀_norm]
  have hd_norm : ∀ k : ℕ, ‖d k‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by simp [d, hx_norm]
  have hstep_eq : ∀ k : ℕ, x (k + 1) = x k + (1 / 2 : ℝ) • d k := fun k ↦ by
    dsimp [x, d]
    rw [pow_succ', smul_neg, ← sub_eq_add_neg, smul_smul, ← sub_smul]
    exact congrArg (· • e₀) (by ring)
  have hstep_ne : ∀ k : ℕ, x (k + 1) ≠ x k := fun k h ↦ by
    have hn := congrArg norm h
    rw [hx_norm (k + 1), hx_norm k, pow_succ'] at hn
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity]
  have hdec : ∀ k : ℕ, (3 / 8 : ℝ) * ‖d k‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := fun k ↦ by
    dsimp [f]; rw [hx_norm k, hx_norm (k + 1), hd_norm k, pow_succ']; ring_nf; linarith
  have hgrad_le : ∀ k : ℕ, ‖∇ f (x k)‖ ≤ 1 * ‖d k‖ := fun k ↦ by
    rw [hgrad_eq, hx_norm k, hd_norm k, one_mul]
  have hH1_all : ∀ k : ℕ,
      (3 / 4 : ℝ) * ‖∇ f (x k)‖ * ‖x (k + 1) - x k‖ ≤ f (x k) - f (x (k + 1)) := fun k ↦ by
    have hdiff_norm : ‖x (k + 1) - x k‖ = (1 / 2 : ℝ) * ‖d k‖ := by
      rw [hstep_eq k, add_sub_cancel_left, norm_smul]; norm_num
    rw [hgrad_eq, hx_norm k, hdiff_norm, hd_norm k]
    have hdec_k := hdec k
    rw [hd_norm k] at hdec_k
    linarith [show (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) =
      (3 / 8 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 by ring]
  have hH2_all : ∀ k : ℕ, f (x (k + 1)) = f (x k) → x (k + 1) = x k := fun k heq ↦ by
    have hle := hdec k
    rw [heq, sub_self, hd_norm k] at hle
    linarith [show (0 : ℝ) < (3 / 8 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 by positivity]
  have hx_tendsto : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [hx_norm] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hacc : MapClusterPt 0 Filter.atTop x := hx_tendsto.mapClusterPt
  have hsum := summable_norm_sub_of_absilKL_descent hf_diff
    ⟨3 / 4, by norm_num, Eventually.of_forall hH1_all⟩
    (Eventually.of_forall hH2_all) hacc hpow.hasAbsilKLAt
  have hrlin := convergesRLinearlyTo_of_absilKLPower_descent hf_diff
    (by norm_num) (by norm_num) zero_lt_one hstep_eq
    (Eventually.of_forall hdec) (Eventually.of_forall hgrad_le)
    hacc zero_lt_one ⟨by norm_num, le_rfl⟩ hpow
  exact ⟨f, x, d, by intro h0; have := congrArg norm h0; simp [hx_norm] at this,
    hf_diff, hstat, hpow, hpow.hasAbsilKLAt, fun k ↦ ⟨hstep_eq k, hstep_ne k⟩,
    hdec, hgrad_le, ⟨3 / 4, by norm_num, hH1_all⟩, hH2_all, hacc, hsum, hrlin⟩

end Benchmark

end Papers.arxiv_2303_08785

end
