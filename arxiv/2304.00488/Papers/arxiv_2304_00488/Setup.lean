module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v2),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# Problem Setup, General Position, and Hyperbolic Entropy

This module formalizes the mathematical setup of Section 1 (`Sections/setup.tex`) of Scott Pesme
and Nicolas Flammarion, *Saddle-to-Saddle Dynamics in Diagonal Linear Networks*
(`arXiv:2304.00488v2`):

- Canonical Euclidean carriers (`EuclideanSpace ℝ (Fin d)` and `WeightSpace d`), Hadamard product,
  feature matrix rows/columns, and quadratic regression loss `quadLoss`.
- Diagonal linear network parameterization `dlnLoss`, its gradient `dlnGrad`, and real-analyticity.
- General position assumption `GeneralPosition` (`ass:general_pos`).
- Hyperbolic entropy potential `hypEntropy`, rescaled potential `rescaledHypEntropy`, their
  gradients, strict convexity, and Bregman divergence `bregmanDiv`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Metric Set Topology Real
open scoped BigOperators ContDiff InnerProductSpace

namespace Papers.arxiv_2304_00488

/-! ### Carriers, Hadamard Product, and Quadratic Loss -/

/-- The `2d`-dimensional Euclidean weight space `w = (u, v) ∈ ℝ^d × ℝ^d` endowed with the `ℓ₂`
inner product. -/
abbrev WeightSpace (d : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))

/-- Coordinatewise Hadamard product `u ⊙ v` on `EuclideanSpace ℝ (Fin d)`. -/
def hadamard {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ u i * v i

/-- Coordinatewise absolute value `|β|` on `EuclideanSpace ℝ (Fin d)`. -/
def vecAbs {d : ℕ} (β : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ |β i|

/-- Constant all-ones vector `1` in `EuclideanSpace ℝ (Fin d)`. -/
def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

/-- Prediction vector `β_w = u ⊙ v` associated to weights `w = (u, v)`. -/
def betaOfWeight {d : ℕ} (w : WeightSpace d) : EuclideanSpace ℝ (Fin d) :=
  hadamard (WithLp.equiv 2 _ w).1 (WithLp.equiv 2 _ w).2

theorem hadamard_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    hadamard u v = WithLp.toLp 2 fun i ↦ u i * v i := rfl

@[simp] theorem hadamard_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hadamard u v i = u i * v i := rfl

theorem hadamard_comm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    hadamard u v = hadamard v u := by
  ext i
  simp [mul_comm]

theorem hadamard_assoc {d : ℕ} (u v w : EuclideanSpace ℝ (Fin d)) :
    hadamard (hadamard u v) w = hadamard u (hadamard v w) := by
  ext i
  simp [mul_assoc]

@[simp] theorem hadamard_zero_left {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    hadamard 0 v = 0 := by
  ext i
  simp

@[simp] theorem hadamard_zero_right {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    hadamard u 0 = 0 := by
  ext i
  simp

theorem hadamard_add_left {d : ℕ} (u₁ u₂ v : EuclideanSpace ℝ (Fin d)) :
    hadamard (u₁ + u₂) v = hadamard u₁ v + hadamard u₂ v := by
  ext i
  simp [add_mul]

theorem hadamard_add_right {d : ℕ} (u v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    hadamard u (v₁ + v₂) = hadamard u v₁ + hadamard u v₂ := by
  ext i
  simp [mul_add]

theorem hadamard_smul_left {d : ℕ} (c : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    hadamard (c • u) v = c • hadamard u v := by
  ext i
  simp [mul_assoc]

theorem hadamard_smul_right {d : ℕ} (c : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    hadamard u (c • v) = c • hadamard u v := by
  ext i
  simp [mul_left_comm]

theorem vecAbs_def {d : ℕ} (β : EuclideanSpace ℝ (Fin d)) :
    vecAbs β = WithLp.toLp 2 fun i ↦ |β i| := rfl

@[simp] theorem vecAbs_apply {d : ℕ} (β : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vecAbs β i = |β i| := rfl

theorem onesVec_def (d : ℕ) : onesVec d = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := rfl

@[simp] theorem onesVec_apply (d : ℕ) (i : Fin d) : onesVec d i = 1 := rfl

@[simp] theorem hadamard_onesVec {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    hadamard u (onesVec d) = u := by
  ext i
  simp

@[simp] theorem onesVec_hadamard {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    hadamard (onesVec d) v = v := by
  ext i
  simp

theorem betaOfWeight_def {d : ℕ} (w : WeightSpace d) :
    betaOfWeight w = hadamard (WithLp.equiv 2 _ w).1 (WithLp.equiv 2 _ w).2 := rfl

@[simp] theorem betaOfWeight_apply {d : ℕ} (w : WeightSpace d) (i : Fin d) :
    betaOfWeight w i = (WithLp.equiv 2 _ w).1 i * (WithLp.equiv 2 _ w).2 i := rfl

@[simp] theorem betaOfWeight_toLp {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    betaOfWeight (WithLp.toLp 2 (u, v)) = hadamard u v := rfl

@[simp] theorem betaOfWeight_zero (d : ℕ) : betaOfWeight (0 : WeightSpace d) = 0 := by
  ext i
  simp

/-- The `j`-th column `x̃_j ∈ ℝ^n` of the feature matrix `X ∈ ℝ^{n × d}`. -/
def matrixCol {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (j : Fin d) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ X i j

theorem matrixCol_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (j : Fin d) :
    matrixCol X j = WithLp.toLp 2 fun i ↦ X i j := rfl

@[simp] theorem matrixCol_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (j : Fin d) (i : Fin n) :
    matrixCol X j i = X i j := rfl

/-- The `i`-th sample row `x_i ∈ ℝ^d` of the feature matrix `X ∈ ℝ^{n × d}`. -/
def matrixRow {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ X i j

theorem matrixRow_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    matrixRow X i = WithLp.toLp 2 fun j ↦ X i j := rfl

@[simp] theorem matrixRow_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (j : Fin d) :
    matrixRow X i j = X i j := rfl

/-- Quadratic linear-regression loss `L(β) = (1 / (2n)) ∑_{i=1}^n (⟨β, x_i⟩ - y_i)^2`. -/
def quadLoss {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (⟪β, matrixRow X i⟫_ℝ - y i) ^ 2

theorem quadLoss_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) :
    quadLoss X y β = (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (⟪β, matrixRow X i⟫_ℝ - y i) ^ 2 := rfl

/-- Non-convex 2-layer diagonal linear network loss `F(u, v) = L(u ⊙ v)`. -/
def dlnLoss {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (w : WeightSpace d) : ℝ :=
  quadLoss X y (betaOfWeight w)

theorem dlnLoss_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (w : WeightSpace d) : dlnLoss X y w = quadLoss X y (betaOfWeight w) := rfl

/-- Explicit matrix-vector formula for the residual `X β - y`. -/
def residualVec {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ⟪β, matrixRow X i⟫_ℝ - y i

theorem residualVec_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) :
    residualVec X y β = WithLp.toLp 2 fun i ↦ ⟪β, matrixRow X i⟫_ℝ - y i := rfl

@[simp] theorem residualVec_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    residualVec X y β i = ⟪β, matrixRow X i⟫_ℝ - y i := rfl

theorem inner_matrixRow_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n)
    (β : EuclideanSpace ℝ (Fin d)) :
    ⟪β, matrixRow X i⟫_ℝ = ∑ j : Fin d, X i j * β j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [matrixRow_apply]

theorem quadLoss_eq_norm_sq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) :
    quadLoss X y β = (2 * (n : ℝ))⁻¹ * ‖residualVec X y β‖ ^ 2 := by
  simp only [quadLoss, residualVec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

theorem quadLoss_nonneg {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadLoss X y β := by
  rw [quadLoss]
  positivity

/-- Explicit gradient vector `∇L(β) = (1/n) Xᵀ (X β - y)`. -/
def quadGrad {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * (⟪β, matrixRow X i⟫_ℝ - y i)

theorem quadGrad_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (β : EuclideanSpace ℝ (Fin d)) :
    quadGrad X y β =
      WithLp.toLp 2 fun j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * (⟪β, matrixRow X i⟫_ℝ - y i) := rfl

@[simp] theorem quadGrad_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    quadGrad X y β j = (n : ℝ)⁻¹ * ∑ i : Fin n, X i j * (⟪β, matrixRow X i⟫_ℝ - y i) := rfl

theorem hasGradientAt_quadLoss {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadLoss X y) (quadGrad X y β) β := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord : ∀ i : Fin n,
      HasFDerivAt (fun b : EuclideanSpace ℝ (Fin d) ↦ (⟪b, matrixRow X i⟫_ℝ - y i) ^ 2)
        ((2 * (⟪β, matrixRow X i⟫_ℝ - y i)) •
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (matrixRow X i))) β := by
    intro i
    have hlin : HasFDerivAt (fun b : EuclideanSpace ℝ (Fin d) ↦ ⟪b, matrixRow X i⟫_ℝ - y i)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (matrixRow X i)) β := by
      have h1 : (fun b : EuclideanSpace ℝ (Fin d) ↦ ⟪b, matrixRow X i⟫_ℝ - y i) =
          fun b ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (matrixRow X i) b -
            y i := by
        ext b
        rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      rw [h1]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (matrixRow X i)).hasFDerivAt.sub_const (y i)
    simpa [pow_two, smul_smul] using hlin.pow 2
  have hsum : HasFDerivAt (fun b : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin n, (⟪b, matrixRow X i⟫_ℝ - y i) ^ 2)
      (∑ i : Fin n, (2 * (⟪β, matrixRow X i⟫_ℝ - y i)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (matrixRow X i)) β :=
    HasFDerivAt.fun_sum fun i _ ↦ hcoord i
  have hmul : HasFDerivAt (quadLoss X y)
      ((2 * (n : ℝ))⁻¹ • ∑ i : Fin n, (2 * (⟪β, matrixRow X i⟫_ℝ - y i)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (matrixRow X i)) β :=
    hsum.const_smul ((2 * (n : ℝ))⁻¹)
  convert hmul using 1
  ext h
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [PiLp.inner_apply]
  have hswap : ∑ i : Fin n, (2 * (⟪β, matrixRow X i⟫_ℝ - y i)) *
      ⟪matrixRow X i, h⟫_ℝ =
      ∑ j : Fin d, (∑ i : Fin n, 2 * (⟪β, matrixRow X i⟫_ℝ - y i) * X i j) * h j := by
    have hinner_i : ∀ i : Fin n, ⟪matrixRow X i, h⟫_ℝ = ∑ j : Fin d, X i j * h j := fun i ↦ by
      rw [real_inner_comm, inner_matrixRow_eq]
    simp_rw [hinner_i, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  by_cases hn : (n : ℝ) = 0
  · simp [quadGrad, hn]
  · simp_rw [quadGrad, RCLike.inner_apply, conj_trivial]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    change h.ofLp j * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * (⟪β, matrixRow X i⟫_ℝ - y.ofLp i)) =
      (2 * (n : ℝ))⁻¹ *
        ∑ i : Fin n, 2 * (⟪β, matrixRow X i⟫_ℝ - y.ofLp i) * X i j * h.ofLp j
    have hs : ∑ i : Fin n, 2 * (⟪β, matrixRow X i⟫_ℝ - y.ofLp i) * X i j * h.ofLp j =
        2 * h.ofLp j * ∑ i : Fin n, X i j * (⟪β, matrixRow X i⟫_ℝ - y.ofLp i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs]
    field_simp [hn]

@[simp] theorem gradient_quadLoss {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) :
    gradient (quadLoss X y) β = quadGrad X y β :=
  (hasGradientAt_quadLoss X y β).gradient

theorem quadLoss_taylor {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β₁ β₂ : EuclideanSpace ℝ (Fin d)) :
    quadLoss X y β₂ = quadLoss X y β₁ + ⟪quadGrad X y β₁, β₂ - β₁⟫_ℝ +
      (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ⟪β₂ - β₁, matrixRow X i⟫_ℝ ^ 2 := by
  have hdiff : ∀ i : Fin n,
      (⟪β₂, matrixRow X i⟫_ℝ - y i) ^ 2 = (⟪β₁, matrixRow X i⟫_ℝ - y i) ^ 2 +
        2 * (⟪β₁, matrixRow X i⟫_ℝ - y i) * ⟪β₂ - β₁, matrixRow X i⟫_ℝ +
        ⟪β₂ - β₁, matrixRow X i⟫_ℝ ^ 2 := fun i ↦ by
    have hsub : ⟪β₂, matrixRow X i⟫_ℝ - y i =
        (⟪β₁, matrixRow X i⟫_ℝ - y i) + ⟪β₂ - β₁, matrixRow X i⟫_ℝ := by
      rw [inner_sub_left]; ring
    rw [hsub]; ring
  have hinner : ⟪quadGrad X y β₁, β₂ - β₁⟫_ℝ =
      (2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
        2 * (⟪β₁, matrixRow X i⟫_ℝ - y i) * ⟪β₂ - β₁, matrixRow X i⟫_ℝ := by
    rw [PiLp.inner_apply]
    by_cases hn : (n : ℝ) = 0
    · have hn0 : n = 0 := Nat.cast_eq_zero.1 hn
      subst hn0
      simp [quadGrad]
    · have hterm : ∀ j : Fin d,
          ⟪(quadGrad X y β₁).ofLp j, (β₂ - β₁).ofLp j⟫_ℝ =
            ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * (⟪β₁, matrixRow X i⟫_ℝ - y i)) *
              (β₂ j - β₁ j) := fun j ↦ by
        simp [quadGrad, mul_comm]
      simp_rw [hterm, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hmid : ∑ x : Fin n, ∑ x_1 : Fin d,
          (n : ℝ)⁻¹ * (X x x_1 * (⟪β₁, matrixRow X x⟫_ℝ - y.ofLp x)) *
            (β₂.ofLp x_1 - β₁.ofLp x_1) =
          (n : ℝ)⁻¹ * ∑ x : Fin n, (⟪β₁, matrixRow X x⟫_ℝ - y.ofLp x) *
            ⟪β₂ - β₁, matrixRow X x⟫_ℝ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_matrixRow_eq X i (β₂ - β₁), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (n : ℝ)⁻¹ * (X i j * (⟪β₁, matrixRow X i⟫_ℝ - y.ofLp i)) *
          (β₂.ofLp j - β₁.ofLp j) =
          (n : ℝ)⁻¹ * ((⟪β₁, matrixRow X i⟫_ℝ - y.ofLp i) * (X i j * (β₂ - β₁).ofLp j))
        simp only [PiLp.sub_apply]
        ring
      rw [hmid]
      have hr : (2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
          2 * (⟪β₁, matrixRow X i⟫_ℝ - y i) * ⟪β₂ - β₁, matrixRow X i⟫_ℝ =
          (n : ℝ)⁻¹ * ∑ x : Fin n, (⟪β₁, matrixRow X x⟫_ℝ - y.ofLp x) *
            ⟪β₂ - β₁, matrixRow X x⟫_ℝ := by
        have h2 : ∑ i : Fin n, 2 * (⟪β₁, matrixRow X i⟫_ℝ - y i) * ⟪β₂ - β₁, matrixRow X i⟫_ℝ =
            2 * ∑ i : Fin n, (⟪β₁, matrixRow X i⟫_ℝ - y i) * ⟪β₂ - β₁, matrixRow X i⟫_ℝ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h2]
        field_simp [hn]
      rw [Finset.mul_sum] at hr
      exact hr.symm
  simp only [quadLoss]
  simp_rw [hdiff, Finset.sum_add_distrib]
  rw [hinner]
  ring

theorem convexOn_quadLoss {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ConvexOn ℝ univ (quadLoss X y) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : ∀ i : Fin n,
      ⟪a • β₁ + b • β₂, matrixRow X i⟫_ℝ - y i =
        a * (⟪β₁, matrixRow X i⟫_ℝ - y i) + b * (⟪β₂, matrixRow X i⟫_ℝ - y i) := fun i ↦ by
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    calc a * ⟪β₁, matrixRow X i⟫_ℝ + b * ⟪β₂, matrixRow X i⟫_ℝ - y i
        = a * ⟪β₁, matrixRow X i⟫_ℝ + b * ⟪β₂, matrixRow X i⟫_ℝ - (a + b) * y i := by
          rw [hab, one_mul]
      _ = _ := by ring
  have hsq : ∀ i : Fin n,
      (⟪a • β₁ + b • β₂, matrixRow X i⟫_ℝ - y i) ^ 2 ≤
        a * (⟪β₁, matrixRow X i⟫_ℝ - y i) ^ 2 + b * (⟪β₂, matrixRow X i⟫_ℝ - y i) ^ 2 := by
    intro i
    rw [hlin i]
    have hdiff : a * (⟪β₁, matrixRow X i⟫_ℝ - y i) ^ 2 +
        b * (⟪β₂, matrixRow X i⟫_ℝ - y i) ^ 2 -
        (a * (⟪β₁, matrixRow X i⟫_ℝ - y i) + b * (⟪β₂, matrixRow X i⟫_ℝ - y i)) ^ 2 =
        a * b * ((⟪β₁, matrixRow X i⟫_ℝ - y i) - (⟪β₂, matrixRow X i⟫_ℝ - y i)) ^ 2 := by
      have ha' : 1 - a = b := by linarith
      have hb' : 1 - b = a := by linarith
      calc a * (⟪β₁, matrixRow X i⟫_ℝ - y i) ^ 2 + b * (⟪β₂, matrixRow X i⟫_ℝ - y i) ^ 2 -
            (a * (⟪β₁, matrixRow X i⟫_ℝ - y i) + b * (⟪β₂, matrixRow X i⟫_ℝ - y i)) ^ 2
          = a * (1 - a) * (⟪β₁, matrixRow X i⟫_ℝ - y i) ^ 2 +
            b * (1 - b) * (⟪β₂, matrixRow X i⟫_ℝ - y i) ^ 2 -
            2 * a * b * (⟪β₁, matrixRow X i⟫_ℝ - y i) * (⟪β₂, matrixRow X i⟫_ℝ - y i) := by ring
        _ = _ := by rw [ha', hb']; ring
    linarith [mul_nonneg (mul_nonneg ha hb)
      (sq_nonneg ((⟪β₁, matrixRow X i⟫_ℝ - y i) - (⟪β₂, matrixRow X i⟫_ℝ - y i)))]
  simp only [quadLoss, smul_eq_mul]
  calc (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (⟪a • β₁ + b • β₂, matrixRow X i⟫_ℝ - y i) ^ 2
      ≤ (2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
          (a * (⟪β₁, matrixRow X i⟫_ℝ - y i) ^ 2 + b * (⟪β₂, matrixRow X i⟫_ℝ - y i) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsq i) (by positivity)
    _ = a * ((2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (⟪β₁, matrixRow X i⟫_ℝ - y i) ^ 2) +
        b * ((2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (⟪β₂, matrixRow X i⟫_ℝ - y i) ^ 2) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

theorem analyticOnNhd_quadLoss {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : AnalyticOnNhd ℝ (quadLoss X y) univ := by
  have hlin : ∀ i : Fin n,
      AnalyticOnNhd ℝ (fun β : EuclideanSpace ℝ (Fin d) ↦ ⟪β, matrixRow X i⟫_ℝ - y i) univ := by
    intro i
    have hf : (fun β : EuclideanSpace ℝ (Fin d) ↦ ⟪β, matrixRow X i⟫_ℝ - y i) =
        fun β ↦
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (matrixRow X i)) β - y i := by
      ext b
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hf]
    exact (ContinuousLinearMap.analyticOnNhd _ univ).sub analyticOnNhd_const
  have hsum := Finset.analyticOnNhd_sum (𝕜 := ℝ) (N := Finset.univ)
    (f := fun i (β : EuclideanSpace ℝ (Fin d)) ↦ (⟪β, matrixRow X i⟫_ℝ - y i) ^ 2)
    fun i _ ↦ (hlin i).pow 2
  have hsum' : AnalyticOnNhd ℝ (fun β : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin n, (⟪β, matrixRow X i⟫_ℝ - y i) ^ 2) univ := by
    convert hsum using 1
    ext β
    simp [Finset.sum_apply]
  exact analyticOnNhd_const.mul hsum'

/-- Continuous linear map projecting `WeightSpace d` onto its `u`-component. -/
def weightFstCLM (d : ℕ) : WeightSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (WithLp.equiv 2 _ w).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun w ↦ by
      have hsq : ‖(WithLp.equiv 2 _ w).1‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hle : ‖(WithLp.equiv 2 _ w).1‖ ≤ ‖w‖ := by
        rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg (norm_nonneg w)]
        exact sq_le_sq.1 hsq
      simpa using hle)

/-- Continuous linear map projecting `WeightSpace d` onto its `v`-component. -/
def weightSndCLM (d : ℕ) : WeightSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (WithLp.equiv 2 _ w).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun w ↦ by
      have hsq : ‖(WithLp.equiv 2 _ w).2‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_left (sq_nonneg _)
      have hle : ‖(WithLp.equiv 2 _ w).2‖ ≤ ‖w‖ := by
        rw [← abs_of_nonneg (norm_nonneg _), ← abs_of_nonneg (norm_nonneg w)]
        exact sq_le_sq.1 hsq
      simpa using hle)

@[simp] theorem weightFstCLM_apply {d : ℕ} (w : WeightSpace d) :
    weightFstCLM d w = (WithLp.equiv 2 _ w).1 := rfl

@[simp] theorem weightSndCLM_apply {d : ℕ} (w : WeightSpace d) :
    weightSndCLM d w = (WithLp.equiv 2 _ w).2 := rfl

/-- Explicit gradient vector of `F(u, v) = L(u ⊙ v)`:
`∇F(u, v) = (∇L(u ⊙ v) ⊙ v, ∇L(u ⊙ v) ⊙ u)`. -/
def dlnGrad {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (w : WeightSpace d) : WeightSpace d :=
  (WithLp.equiv 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).symm
    (hadamard (quadGrad X y (betaOfWeight w)) (WithLp.equiv 2 _ w).2,
     hadamard (quadGrad X y (betaOfWeight w)) (WithLp.equiv 2 _ w).1)

theorem dlnGrad_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    (w : WeightSpace d) :
    dlnGrad X y w =
      (WithLp.equiv 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).symm
        (hadamard (quadGrad X y (betaOfWeight w)) (WithLp.equiv 2 _ w).2,
         hadamard (quadGrad X y (betaOfWeight w)) (WithLp.equiv 2 _ w).1) := rfl

@[simp] theorem dlnGrad_fst {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : WeightSpace d) :
    (WithLp.equiv 2 _ (dlnGrad X y w)).1 =
      hadamard (quadGrad X y (betaOfWeight w)) (WithLp.equiv 2 _ w).2 := rfl

@[simp] theorem dlnGrad_snd {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : WeightSpace d) :
    (WithLp.equiv 2 _ (dlnGrad X y w)).2 =
      hadamard (quadGrad X y (betaOfWeight w)) (WithLp.equiv 2 _ w).1 := rfl

@[simp] theorem dlnGrad_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : dlnGrad X y 0 = 0 := by
  have hz : (0 : WeightSpace d) =
      (WithLp.equiv 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).symm (0, 0) := rfl
  rw [dlnGrad_def, hz]
  congr 1
  simp

/-- Coordinate projection `(u, v) ↦ u_i` on `WeightSpace d`. -/
def coordFstCLM (d : ℕ) (i : Fin d) : WeightSpace d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    ((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp (weightFstCLM d))

/-- Coordinate projection `(u, v) ↦ v_i` on `WeightSpace d`. -/
def coordSndCLM (d : ℕ) (i : Fin d) : WeightSpace d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    ((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp (weightSndCLM d))

theorem hasFDerivAt_betaOfWeight {d : ℕ} (w : WeightSpace d) :
    HasFDerivAt (betaOfWeight (d := d))
      ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          ((WithLp.equiv 2 _ w).2 i • coordFstCLM d i) +
          ((WithLp.equiv 2 _ w).1 i • coordSndCLM d i))) w := by
  have heq : betaOfWeight (d := d) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
        fun (x : WeightSpace d) (i : Fin d) ↦ coordFstCLM d i x * coordSndCLM d i x := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp w ?_
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  exact ((coordFstCLM d i).hasFDerivAt.mul (coordSndCLM d i).hasFDerivAt).congr_fderiv
    (by
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul,
        coordFstCLM, coordSndCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearEquiv.coe_coe, weightFstCLM_apply, weightSndCLM_apply]
      change (WithLp.equiv 2 _ w).1 i * (WithLp.equiv 2 _ v).2 i +
          (WithLp.equiv 2 _ w).2 i * (WithLp.equiv 2 _ v).1 i =
        (WithLp.equiv 2 _ w).2 i * (WithLp.equiv 2 _ v).1 i +
          (WithLp.equiv 2 _ w).1 i * (WithLp.equiv 2 _ v).2 i
      ring)

theorem hasGradientAt_dlnLoss {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : WeightSpace d) :
    HasGradientAt (dlnLoss X y) (dlnGrad X y w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hL := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_quadLoss X y (betaOfWeight w))
  have hcomp := hL.comp w (hasFDerivAt_betaOfWeight w)
  refine hcomp.congr_fderiv ?_
  ext h
  rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
    ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.coe_pi', coordFstCLM, coordSndCLM, RCLike.inner_apply, conj_trivial]
  change ∑ x : Fin d, ((WithLp.equiv 2 _ w).2 x * (WithLp.equiv 2 _ h).1 x +
        (WithLp.equiv 2 _ w).1 x * (WithLp.equiv 2 _ h).2 x) *
      quadGrad X y (betaOfWeight w) x =
    ∑ x : Fin d, (WithLp.equiv 2 _ h).1 x *
        (quadGrad X y (betaOfWeight w) x * (WithLp.equiv 2 _ w).2 x) +
      ∑ x : Fin d, (WithLp.equiv 2 _ h).2 x *
        (quadGrad X y (betaOfWeight w) x * (WithLp.equiv 2 _ w).1 x)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem gradient_dlnLoss {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : WeightSpace d) :
    gradient (dlnLoss X y) w = dlnGrad X y w :=
  (hasGradientAt_dlnLoss X y w).gradient

theorem analyticOnNhd_betaOfWeight (d : ℕ) :
    AnalyticOnNhd ℝ (betaOfWeight (d := d)) univ := by
  have heq : betaOfWeight (d := d) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
        fun (x : WeightSpace d) (i : Fin d) ↦ coordFstCLM d i x * coordSndCLM d i x := rfl
  rw [heq]
  refine ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.analyticOnNhd univ).comp
    ?_ (mapsTo_univ _ _)
  exact AnalyticOnNhd.pi (f := fun i (x : WeightSpace d) ↦ coordFstCLM d i x * coordSndCLM d i x)
    fun i ↦ ((coordFstCLM d i).analyticOnNhd univ).mul ((coordSndCLM d i).analyticOnNhd univ)

theorem analyticOnNhd_dlnLoss {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : AnalyticOnNhd ℝ (dlnLoss X y) univ :=
  (analyticOnNhd_quadLoss X y).comp (analyticOnNhd_betaOfWeight d) (mapsTo_univ _ _)

theorem quadGrad_eq_zero_iff_isMinOn {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) :
    quadGrad X y β = 0 ↔ IsMinOn (quadLoss X y) univ β := by
  constructor
  · intro hgrad β' _
    have ht := quadLoss_taylor X y β β'
    have hnn : 0 ≤ (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ⟪β' - β, matrixRow X i⟫_ℝ ^ 2 := by positivity
    rw [hgrad, inner_zero_left] at ht
    change quadLoss X y β ≤ quadLoss X y β'
    linarith
  · intro hmin
    by_contra hne
    have hnorm_pos : 0 < ‖quadGrad X y β‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hne)
    have hinner_eq : ⟪quadGrad X y β, quadGrad X y β⟫_ℝ = ‖quadGrad X y β‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    by_cases hn : n = 0
    · subst hn
      apply hne
      ext j
      simp [quadGrad_apply]
    · set M : ℝ := ∑ i : Fin n, ‖matrixRow X i‖ ^ 2 + 1
      have hM_pos : 0 < M := by positivity
      let t : ℝ := 1 / (2 * M)
      have ht_pos : 0 < t := by positivity
      have ht2 := quadLoss_taylor X y β (β - t • quadGrad X y β)
      have hle2 : quadLoss X y β ≤ quadLoss X y (β - t • quadGrad X y β) := hmin (Set.mem_univ _)
      have hsub2 : β - t • quadGrad X y β - β = -(t • quadGrad X y β) := by abel
      rw [hsub2, inner_neg_right, inner_smul_right] at ht2
      have hsum_le : ∑ i : Fin n, ⟪-(t • quadGrad X y β), matrixRow X i⟫_ℝ ^ 2 ≤
          t ^ 2 * M * ‖quadGrad X y β‖ ^ 2 := by
        calc ∑ i : Fin n, ⟪-(t • quadGrad X y β), matrixRow X i⟫_ℝ ^ 2
            = t ^ 2 * ∑ i : Fin n, ⟪quadGrad X y β, matrixRow X i⟫_ℝ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial, neg_sq]
              ring
          _ ≤ t ^ 2 * ∑ i : Fin n, ‖quadGrad X y β‖ ^ 2 * ‖matrixRow X i‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg t)
              rw [← mul_pow]
              exact sq_le_sq.2 (by
                simpa [Real.norm_eq_abs, abs_mul] using
                  abs_real_inner_le_norm (quadGrad X y β) (matrixRow X i))
          _ = t ^ 2 * (∑ i : Fin n, ‖matrixRow X i‖ ^ 2) * ‖quadGrad X y β‖ ^ 2 := by
              rw [← Finset.mul_sum]
              ring
          _ ≤ t ^ 2 * M * ‖quadGrad X y β‖ ^ 2 := by
              have hleM : ∑ i : Fin n, ‖matrixRow X i‖ ^ 2 ≤ M := by
                dsimp [M]
                linarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hleM (sq_nonneg t)) (sq_nonneg _)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
      have hq_le : (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ⟪-(t • quadGrad X y β), matrixRow X i⟫_ℝ ^ 2 ≤
          (1 / 2 : ℝ) * (t ^ 2 * M * ‖quadGrad X y β‖ ^ 2) := by
        have hinv : (2 * (n : ℝ))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by linarith)
        calc (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ⟪-(t • quadGrad X y β), matrixRow X i⟫_ℝ ^ 2
            ≤ (2 : ℝ)⁻¹ * ∑ i : Fin n, ⟪-(t • quadGrad X y β), matrixRow X i⟫_ℝ ^ 2 :=
              mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ ≤ (2 : ℝ)⁻¹ * (t ^ 2 * M * ‖quadGrad X y β‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (by norm_num)
          _ = (1 / 2 : ℝ) * (t ^ 2 * M * ‖quadGrad X y β‖ ^ 2) := by norm_num
      have ht_val : t * M = 1 / 2 := by
        dsimp [t]
        field_simp [hM_pos.ne']
      have hquad_eq : (1 / 2 : ℝ) * (t ^ 2 * M * ‖quadGrad X y β‖ ^ 2) =
          (1 / 4 : ℝ) * (t * ‖quadGrad X y β‖ ^ 2) := by
        calc (1 / 2 : ℝ) * (t ^ 2 * M * ‖quadGrad X y β‖ ^ 2)
            = (1 / 2 : ℝ) * ((t * M) * (t * ‖quadGrad X y β‖ ^ 2)) := by ring
          _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (t * ‖quadGrad X y β‖ ^ 2)) := by rw [ht_val]
          _ = (1 / 4 : ℝ) * (t * ‖quadGrad X y β‖ ^ 2) := by ring
      have hlt0 : (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ⟪-(t • quadGrad X y β), matrixRow X i⟫_ℝ ^ 2 <
          t * ‖quadGrad X y β‖ ^ 2 := by
        calc (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, ⟪-(t • quadGrad X y β), matrixRow X i⟫_ℝ ^ 2
            ≤ (1 / 4 : ℝ) * (t * ‖quadGrad X y β‖ ^ 2) := hq_le.trans_eq hquad_eq
          _ < t * ‖quadGrad X y β‖ ^ 2 := by nlinarith [mul_pos ht_pos hnorm_pos]
      rw [hinner_eq] at ht2
      linarith

theorem inner_quadGrad_sub_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {β βstar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (quadLoss X y) univ βstar) :
    ⟪quadGrad X y β, β - βstar⟫_ℝ = 2 * (quadLoss X y β - quadLoss X y βstar) := by
  have hgrad0 : quadGrad X y βstar = 0 := (quadGrad_eq_zero_iff_isMinOn X y βstar).2 hmin
  have ht1 := quadLoss_taylor X y βstar β
  have ht2 := quadLoss_taylor X y β βstar
  rw [hgrad0, inner_zero_left, add_zero] at ht1
  have hsym : ∑ i : Fin n, ⟪βstar - β, matrixRow X i⟫_ℝ ^ 2 =
      ∑ i : Fin n, ⟪β - βstar, matrixRow X i⟫_ℝ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show βstar - β = -(β - βstar) by abel, inner_neg_left, neg_sq]
  rw [hsym] at ht2
  have hneg : ⟪quadGrad X y β, βstar - β⟫_ℝ = -⟪quadGrad X y β, β - βstar⟫_ℝ := by
    rw [show βstar - β = -(β - βstar) by abel, inner_neg_right]
  rw [hneg] at ht2
  linarith

/-! ### Assumption 1: General Position -/

/-- **Assumption 1 (`ass:general_pos`)**: For any `k ≤ min n d`, any `k` distinct columns
`x̃_{j₁}, …, x̃_{j_k}` of `X`, and arbitrary signs `σ₁, …, σ_k ∈ {-1, 1}`, the affine span of
`{σ₁ x̃_{j₁}, …, σ_k x̃_{j_k}}` contains no signed column `± x̃_{j₀}` for `j₀ ∉ {j₁, …, j_k}`. -/
def GeneralPosition {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  ∀ (k : ℕ), k ≤ min n d →
    ∀ (idx : Fin k ↪ Fin d) (σ : Fin k → ℝ), (∀ a, σ a = 1 ∨ σ a = -1) →
    ∀ (j₀ : Fin d), j₀ ∉ Set.range idx → ∀ (σ₀ : ℝ), σ₀ = 1 ∨ σ₀ = -1 →
      σ₀ • matrixCol X j₀ ∉ affineSpan ℝ (Set.range fun a : Fin k ↦ σ a • matrixCol X (idx a))

theorem generalPosition_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    GeneralPosition X ↔
      ∀ (k : ℕ), k ≤ min n d →
        ∀ (idx : Fin k ↪ Fin d) (σ : Fin k → ℝ), (∀ a, σ a = 1 ∨ σ a = -1) →
        ∀ (j₀ : Fin d), j₀ ∉ Set.range idx → ∀ (σ₀ : ℝ), σ₀ = 1 ∨ σ₀ = -1 →
          σ₀ • matrixCol X j₀ ∉
            affineSpan ℝ (Set.range fun a : Fin k ↦ σ a • matrixCol X (idx a)) :=
  Iff.rfl

/-- Affine-combination characterization of membership in the affine span of a finite family. -/
theorem mem_affineSpan_range_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (f : Fin k → E) (z : E) :
    z ∈ affineSpan ℝ (Set.range f) ↔
      ∃ c : Fin k → ℝ, ∑ a : Fin k, c a = 1 ∧ ∑ a : Fin k, c a • f a = z := by
  have hcomb : ∀ (c : Fin k → ℝ), ∑ a : Fin k, c a = 1 →
      Finset.univ.affineCombination ℝ f c = ∑ a : Fin k, c a • f a := by
    intro c hc
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one Finset.univ c f hc 0,
      Finset.weightedVSubOfPoint_apply]
    simp
  constructor
  · intro hz
    obtain ⟨c, hc1, hcz⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hz
    exact ⟨c, hc1, (hcomb c hc1).symm.trans hcz.symm⟩
  · rintro ⟨c, hc1, hcz⟩
    rw [← hcz, ← hcomb c hc1]
    exact affineCombination_mem_affineSpan hc1 f

/-! ### Hyperbolic Entropy Potential -/

/-- Hyperbolic entropy mirror potential
`φ_α(β) = (1/2) ∑_i (β_i arsinh(β_i / α^2) - √(β_i^2 + α^4) + α^2)`. -/
def hypEntropy (d : ℕ) (α : ℝ) (β : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i : Fin d, (β i * Real.arsinh (β i / α ^ 2) - √(β i ^ 2 + α ^ 4) + α ^ 2)

theorem hypEntropy_def (d : ℕ) (α : ℝ) (β : EuclideanSpace ℝ (Fin d)) :
    hypEntropy d α β =
      (2 : ℝ)⁻¹ * ∑ i : Fin d,
        (β i * Real.arsinh (β i / α ^ 2) - √(β i ^ 2 + α ^ 4) + α ^ 2) := rfl

/-- Rescaled hyperbolic entropy potential `φ̃_α(β) = (1 / ln(1/α)) φ_α(β)`. -/
def rescaledHypEntropy (d : ℕ) (α : ℝ) (β : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.log (1 / α))⁻¹ * hypEntropy d α β

theorem rescaledHypEntropy_def (d : ℕ) (α : ℝ) (β : EuclideanSpace ℝ (Fin d)) :
    rescaledHypEntropy d α β = (Real.log (1 / α))⁻¹ * hypEntropy d α β := rfl

/-- Explicit gradient `∇φ_α(β)_i = (1/2) arsinh(β_i / α^2)`. -/
def gradHypEntropy (d : ℕ) (α : ℝ) (β : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (2 : ℝ)⁻¹ * Real.arsinh (β i / α ^ 2)

theorem gradHypEntropy_def (d : ℕ) (α : ℝ) (β : EuclideanSpace ℝ (Fin d)) :
    gradHypEntropy d α β = WithLp.toLp 2 fun i ↦ (2 : ℝ)⁻¹ * Real.arsinh (β i / α ^ 2) := rfl

/-- Explicit gradient `∇φ̃_α(β)_i = (1 / (2 ln(1/α))) arsinh(β_i / α^2)`. -/
def gradRescaledHypEntropy (d : ℕ) (α : ℝ) (β : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.log (1 / α))⁻¹ • gradHypEntropy d α β

theorem gradRescaledHypEntropy_def (d : ℕ) (α : ℝ) (β : EuclideanSpace ℝ (Fin d)) :
    gradRescaledHypEntropy d α β = (Real.log (1 / α))⁻¹ • gradHypEntropy d α β := rfl

@[simp] theorem hypEntropy_zero (d : ℕ) (α : ℝ) : hypEntropy d α 0 = 0 := by
  have h4 : (0 : ℝ) ^ 2 + α ^ 4 = (α ^ 2) ^ 2 := by ring
  simp only [hypEntropy, PiLp.zero_apply, zero_mul, zero_div, Real.arsinh_zero, h4,
    Real.sqrt_sq (sq_nonneg α)]
  simp

@[simp] theorem rescaledHypEntropy_zero (d : ℕ) (α : ℝ) : rescaledHypEntropy d α 0 = 0 := by
  simp [rescaledHypEntropy]

@[simp] theorem gradHypEntropy_zero (d : ℕ) (α : ℝ) : gradHypEntropy d α 0 = 0 := by
  ext i
  simp [gradHypEntropy]

@[simp] theorem gradRescaledHypEntropy_zero (d : ℕ) (α : ℝ) :
    gradRescaledHypEntropy d α 0 = 0 := by
  simp [gradRescaledHypEntropy]

@[simp] theorem gradHypEntropy_apply (d : ℕ) (α : ℝ) (β : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradHypEntropy d α β i = (2 : ℝ)⁻¹ * Real.arsinh (β i / α ^ 2) := rfl

@[simp] theorem gradRescaledHypEntropy_apply (d : ℕ) (α : ℝ) (β : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    gradRescaledHypEntropy d α β i = (2 * Real.log (1 / α))⁻¹ * Real.arsinh (β i / α ^ 2) := by
  simp only [gradRescaledHypEntropy, PiLp.smul_apply, smul_eq_mul, gradHypEntropy_apply]
  ring

theorem hasDerivAt_hypEntropy_coord {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.arsinh (t / α ^ 2) - √(t ^ 2 + α ^ 4) + α ^ 2)
      (Real.arsinh (x / α ^ 2)) x := by
  have harsinh : HasDerivAt (fun t : ℝ ↦ Real.arsinh (t / α ^ 2))
      ((√(1 + (x / α ^ 2) ^ 2))⁻¹ * (α ^ 2)⁻¹) x := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / α ^ 2) ((α ^ 2)⁻¹) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (α ^ 2)⁻¹
    simpa [smul_eq_mul] using hdiv.arsinh
  have hterm1 : HasDerivAt (fun t : ℝ ↦ t * Real.arsinh (t / α ^ 2))
      (1 * Real.arsinh (x / α ^ 2) + x * ((√(1 + (x / α ^ 2) ^ 2))⁻¹ * (α ^ 2)⁻¹)) x :=
    (hasDerivAt_id x).mul harsinh
  have hsqrt : HasDerivAt (fun t : ℝ ↦ √(t ^ 2 + α ^ 4))
      ((2 * x) / (2 * √(x ^ 2 + α ^ 4))) x := by
    have hpos : x ^ 2 + α ^ 4 ≠ 0 := by positivity
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + α ^ 4) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (α ^ 4))
    exact hsq.sqrt hpos
  have hsub := (hterm1.sub hsqrt).add_const (α ^ 2)
  refine hsub.congr_deriv ?_
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hα2pos : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hden : √(x ^ 2 + α ^ 4) = α ^ 2 * √(1 + (x / α ^ 2) ^ 2) := by
    have hmul : x ^ 2 + α ^ 4 = (α ^ 2) ^ 2 * (1 + (x / α ^ 2) ^ 2) := by
      field_simp [hα2]
      ring
    rw [hmul, Real.sqrt_mul (sq_nonneg (α ^ 2)), Real.sqrt_sq hα2pos.le]
  rw [hden, one_mul]
  have hspos : √(1 + (x / α ^ 2) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp [hα2, hspos]
  ring

theorem hasGradientAt_hypEntropy {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    (β : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (hypEntropy d α) (gradHypEntropy d α β) β := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let coordE : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
      ((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap)
  have hcoord : ∀ i : Fin d,
      HasFDerivAt (fun b : EuclideanSpace ℝ (Fin d) ↦
        b i * Real.arsinh (b i / α ^ 2) - √(b i ^ 2 + α ^ 4) + α ^ 2)
        (Real.arsinh (β i / α ^ 2) • coordE i) β := by
    intro i
    have h1 := (hasDerivAt_hypEntropy_coord hα (β i)).comp_hasFDerivAt β (coordE i).hasFDerivAt
    exact h1.congr_fderiv (by ext v; simp)
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hcoord i).const_smul ((2 : ℝ)⁻¹)
  have hfn : ((2 : ℝ)⁻¹ • fun a : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, (a i * Real.arsinh (a i / α ^ 2) - √(a i ^ 2 + α ^ 4) + α ^ 2)) =
      hypEntropy d α := by
    ext a
    simp [hypEntropy]
  rw [hfn] at hsum
  refine hsum.congr_fderiv ?_
  ext h
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  dsimp only [coordE]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, RCLike.inner_apply,
    conj_trivial, gradHypEntropy_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (2 : ℝ)⁻¹ * (Real.arsinh (β.ofLp i / α ^ 2) * h.ofLp i) =
    h.ofLp i * ((2 : ℝ)⁻¹ * Real.arsinh (β.ofLp i / α ^ 2))
  ring

theorem hasGradientAt_rescaledHypEntropy {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    (β : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (rescaledHypEntropy d α) (gradRescaledHypEntropy d α β) β := by
  have h1 := (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_hypEntropy hα β)).const_smul
    ((Real.log (1 / α))⁻¹)
  have hfn : ((Real.log (1 / α))⁻¹ • hypEntropy d α) = rescaledHypEntropy d α := by
    ext a
    simp [rescaledHypEntropy]
  rw [hfn] at h1
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h1.congr_fderiv ?_
  ext h
  rw [InnerProductSpace.toDual_apply_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, gradRescaledHypEntropy, inner_smul_left, smul_eq_mul,
    starRingEnd_apply, star_trivial]

/-- Strict convexity of `hypEntropy d α` for `α ≠ 0`. -/
theorem strictConvexOn_hypEntropy {d : ℕ} {α : ℝ} (hα : α ≠ 0) :
    StrictConvexOn ℝ univ (hypEntropy d α) := by
  have hcoord : StrictConvexOn ℝ univ
      (fun t : ℝ ↦ t * Real.arsinh (t / α ^ 2) - √(t ^ 2 + α ^ 4) + α ^ 2) := by
    refine strictConvexOn_of_deriv2_pos convex_univ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ t * Real.arsinh (t / α ^ 2) - √(t ^ 2 + α ^ 4) + α ^ 2) :=
        ((continuous_id.mul ((continuous_id.div_const _).arsinh)).sub
          ((continuous_pow 2 |>.add continuous_const).sqrt)).add continuous_const
      exact hc.continuousOn
    · intro x _
      have hderiv_eq : deriv (fun t : ℝ ↦ t * Real.arsinh (t / α ^ 2) - √(t ^ 2 + α ^ 4) + α ^ 2) =
          fun t : ℝ ↦ Real.arsinh (t / α ^ 2) :=
        funext fun t ↦ (hasDerivAt_hypEntropy_coord hα t).deriv
      change 0 < deriv (deriv (fun t : ℝ ↦
        t * Real.arsinh (t / α ^ 2) - √(t ^ 2 + α ^ 4) + α ^ 2)) x
      rw [hderiv_eq]
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.arsinh (t / α ^ 2))
          ((√(1 + (x / α ^ 2) ^ 2))⁻¹ * (α ^ 2)⁻¹) x := by
        simpa [div_eq_mul_inv, smul_eq_mul] using ((hasDerivAt_id x).mul_const (α ^ 2)⁻¹).arsinh
      rw [hd2.deriv]
      positivity
  refine ⟨convex_univ, fun β₁ _ β₂ _ hne a b ha hb hab ↦ ?_⟩
  have hne_coord : ∃ i₀ : Fin d, β₁ i₀ ≠ β₂ i₀ := by
    by_contra hall
    push Not at hall
    exact hne (PiLp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hne_coord
  have hle : ∀ i : Fin d,
      ((a • β₁ + b • β₂) i * Real.arsinh ((a • β₁ + b • β₂) i / α ^ 2) -
          √((a • β₁ + b • β₂) i ^ 2 + α ^ 4) + α ^ 2) ≤
        a * (β₁ i * Real.arsinh (β₁ i / α ^ 2) - √(β₁ i ^ 2 + α ^ 4) + α ^ 2) +
        b * (β₂ i * Real.arsinh (β₂ i / α ^ 2) - √(β₂ i ^ 2 + α ^ 4) + α ^ 2) := fun i ↦ by
    simpa [smul_eq_mul] using hcoord.convexOn.2 (Set.mem_univ (β₁ i)) (Set.mem_univ (β₂ i))
      ha.le hb.le hab
  have hlt :
      ((a • β₁ + b • β₂) i₀ * Real.arsinh ((a • β₁ + b • β₂) i₀ / α ^ 2) -
          √((a • β₁ + b • β₂) i₀ ^ 2 + α ^ 4) + α ^ 2) <
        a * (β₁ i₀ * Real.arsinh (β₁ i₀ / α ^ 2) - √(β₁ i₀ ^ 2 + α ^ 4) + α ^ 2) +
        b * (β₂ i₀ * Real.arsinh (β₂ i₀ / α ^ 2) - √(β₂ i₀ ^ 2 + α ^ 4) + α ^ 2) := by
    simpa [smul_eq_mul] using hcoord.2 (Set.mem_univ (β₁ i₀)) (Set.mem_univ (β₂ i₀)) hi₀ ha hb hab
  have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
  simp only [hypEntropy, smul_eq_mul]
  have hlt_mul := mul_lt_mul_of_pos_left hsum_lt (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hrhs : (2 : ℝ)⁻¹ * ∑ i : Fin d,
      (a * (β₁ i * Real.arsinh (β₁ i / α ^ 2) - √(β₁ i ^ 2 + α ^ 4) + α ^ 2) +
       b * (β₂ i * Real.arsinh (β₂ i / α ^ 2) - √(β₂ i ^ 2 + α ^ 4) + α ^ 2)) =
      a * ((2 : ℝ)⁻¹ * ∑ i : Fin d, (β₁ i * Real.arsinh (β₁ i / α ^ 2) -
        √(β₁ i ^ 2 + α ^ 4) + α ^ 2)) +
      b * ((2 : ℝ)⁻¹ * ∑ i : Fin d, (β₂ i * Real.arsinh (β₂ i / α ^ 2) -
        √(β₂ i ^ 2 + α ^ 4) + α ^ 2)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  exact hlt_mul.trans_eq hrhs

/-- Strict convexity of `rescaledHypEntropy d α` for `α ∈ (0, 1)`. -/
theorem strictConvexOn_rescaledHypEntropy {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictConvexOn ℝ univ (rescaledHypEntropy d α) := by
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα.1 hα.2)
  have hsc := strictConvexOn_hypEntropy (d := d) hα.1.ne'
  refine ⟨convex_univ, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  simp only [rescaledHypEntropy, smul_eq_mul]
  have hlt := mul_lt_mul_of_pos_left (hsc.2 hx hy hne ha hb hab) (inv_pos.2 hlog)
  simpa [smul_eq_mul, mul_add, mul_left_comm] using hlt

/-- Bregman divergence `D_φ(β₁, β₂) = φ(β₁) - φ(β₂) - ⟨∇φ(β₂), β₁ - β₂⟩`. -/
def bregmanDiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (g : E → E) (β₁ β₂ : E) : ℝ :=
  φ β₁ - φ β₂ - ⟪g β₂, β₁ - β₂⟫_ℝ

theorem bregmanDiv_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (g : E → E) (β₁ β₂ : E) :
    bregmanDiv φ g β₁ β₂ = φ β₁ - φ β₂ - ⟪g β₂, β₁ - β₂⟫_ℝ := rfl

@[simp] theorem bregmanDiv_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (g : E → E) (β : E) : bregmanDiv φ g β β = 0 := by
  simp [bregmanDiv]

theorem bregmanDiv_nonneg_of_convexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ φ)
    (hgrad : ∀ x, HasGradientAt φ (g x) x) (β₁ β₂ : E) :
    0 ≤ bregmanDiv φ g β₁ β₂ := by
  let f : ℝ → ℝ := fun s ↦ φ (β₂ + s • (β₁ - β₂))
  have hderiv : HasDerivAt f ⟪g β₂, β₁ - β₂⟫_ℝ 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ β₂ + s • (β₁ - β₂)) ((1 : ℝ) • (β₁ - β₂)) (0 : ℝ) :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (β₁ - β₂)).const_add β₂
    have hgrad0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ E (g β₂))
        (β₂ + (0 : ℝ) • (β₁ - β₂)) := by
      simpa using hasGradientAt_iff_hasFDerivAt.1 (hgrad β₂)
    have hcomp := hgrad0.comp_hasDerivAt 0 hline
    change HasDerivAt f ((InnerProductSpace.toDual ℝ E (g β₂)) ((1 : ℝ) • (β₁ - β₂))) 0 at hcomp
    rw [one_smul, InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have htend : Tendsto (fun s : ℝ ↦ (f s - f 0) / s) (𝓝[>] 0) (𝓝 ⟪g β₂, β₁ - β₂⟫_ℝ) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left (nhdsGT_le_nhdsNE 0)
    refine h1.congr' (Eventually.of_forall fun s ↦ ?_)
    simp [slope_def_field]
  have hbound : ⟪g β₂, β₁ - β₂⟫_ℝ ≤ φ β₁ - φ β₂ := by
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hsum1 : (1 - t) + t = 1 := by ring
    have hc := hconv.2 (Set.mem_univ β₂) (Set.mem_univ β₁) (by linarith [ht.2]) ht.1.le hsum1
    have heq : (1 - t) • β₂ + t • β₁ = β₂ + t • (β₁ - β₂) := by module
    rw [heq, smul_eq_mul, smul_eq_mul] at hc
    have hsub : f t - f 0 ≤ t * (φ β₁ - φ β₂) := by
      dsimp [f]
      simp only [zero_smul, add_zero]
      linarith
    exact (div_le_iff₀ ht.1).2 (by linarith)
  dsimp [bregmanDiv]
  linarith

end Papers.arxiv_2304_00488
