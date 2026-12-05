module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Cao, Muhammad Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson, "Sensor Fault
Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based Observers",
arXiv:2304.08837 (v1), https://arxiv.org/abs/2304.08837. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.Optimization.Control.Controllability.Hautus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# ReLU Neural Network Lipschitz Bounds, Kuramoto Dynamics, and Kronecker Observer Matrices

This module formalizes the ReLU neural network Lipschitz/contraction bound (Remark 2 and Remark 3)
and the Kuramoto oscillator network benchmark and Kronecker-structured NN-KKL observer matrices
from Section 4 of Cao, Niazi, Barreau, and Johansson (`arXiv:2304.08837v1`).

## Main declarations

1. **ReLU neural network Lipschitz bounds**:
   - `Papers.arxiv_2304_08837.lipschitzWith_relu_scalar`,
     `Papers.arxiv_2304_08837.norm_multidimAct_relu_sub_le`,
   - `Papers.arxiv_2304_08837.annChainWeightNormProd`,
     `Papers.arxiv_2304_08837.annWeightNormProd`,
   - `Papers.arxiv_2304_08837.norm_realize_relu_sub_le`,
     `Papers.arxiv_2304_08837.norm_realizeEuclidVec_relu_sub_le`,
     `Papers.arxiv_2304_08837.annWeightNormProd_lt_one_of_forall_lt_one`.
2. **Kuramoto oscillator network dynamics and partial-state measurement map**:
   - `Papers.arxiv_2304_08837.kuramotoVectorField`,
     `Papers.arxiv_2304_08837.contDiff_kuramotoVectorField`,
     `Papers.arxiv_2304_08837.kuramotoLipschitzConst`,
     `Papers.arxiv_2304_08837.norm_kuramotoVectorField_sub_le`,
   - `Papers.arxiv_2304_08837.kuramotoOutputMap`,
     `Papers.arxiv_2304_08837.lipschitzWith_kuramotoOutputMap`,
     `Papers.arxiv_2304_08837.lipschitzWith_kuramotoOutputCoord`.
3. **Kronecker-structured observer matrices and 10-node Kuramoto benchmark**:
   - `Papers.arxiv_2304_08837.observerStateMatrix`,
     `Papers.arxiv_2304_08837.observerInputMatrix`,
     `Papers.arxiv_2304_08837.observerStateMatrix_eq_diagonal`,
     `Papers.arxiv_2304_08837.isHurwitzStable_observerStateMatrix_iff`,
     `Papers.arxiv_2304_08837.opNorm_observerInputMatrix`,
     `Papers.arxiv_2304_08837.isControllable_observerPair_of_injective`,
   - `Papers.arxiv_2304_08837.kuramotoLambda`,
     `Papers.arxiv_2304_08837.kuramotoLambda_mem_Icc`,
     `Papers.arxiv_2304_08837.kuramotoLambda_zero`,
     `Papers.arxiv_2304_08837.kuramotoLambda_last`,
     `Papers.arxiv_2304_08837.kuramotoLambda_min_abs`,
     `Papers.arxiv_2304_08837.kuramotoLambda_injective`,
     `Papers.arxiv_2304_08837.isHurwitzStable_kuramotoObserverA`,
     `Papers.arxiv_2304_08837.isControllable_kuramotoObserverPair`,
     `Papers.arxiv_2304_08837.opNorm_kuramotoObserverB`.

## Source correspondence

- Paper: John Cao, M. Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson,
  "Sensor Fault Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based
  Observers", `arXiv:2304.08837v1`.
- Remark 2 and Remark 3 (ReLU Lipschitz constant and weight-norm product contraction criterion):
  `lipschitzWith_relu_scalar`, `norm_multidimAct_relu_sub_le`, `annChainWeightNormProd`,
  `annWeightNormProd`, `norm_realize_relu_sub_le`, `norm_realizeEuclidVec_relu_sub_le`,
  `annWeightNormProd_lt_one_of_forall_lt_one`.
- Section 4 (`\label{simluation_results}`, Experimental Setup):
  `kuramotoVectorField`, `contDiff_kuramotoVectorField`, `norm_kuramotoVectorField_sub_le`,
  `kuramotoOutputMap`, `lipschitzWith_kuramotoOutputMap`, `lipschitzWith_kuramotoOutputCoord`,
  `observerStateMatrix`, `observerInputMatrix`, `isHurwitzStable_observerStateMatrix_iff`,
  `opNorm_observerInputMatrix`, `isControllable_observerPair_of_injective`, `kuramotoLambda`,
  `kuramotoLambda_min_abs`, `isHurwitzStable_kuramotoObserverA`,
  `isControllable_kuramotoObserverPair`, `opNorm_kuramotoObserverB`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_08837

open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ## 1. ReLU Neural Network Lipschitz and Contraction Bounds -/

section ReluLipschitz

/-- The scalar ReLU activation `x ↦ max 0 x` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_relu_scalar : LipschitzWith 1 (fun x : ℝ ↦ max (0 : ℝ) x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, max_comm 0 x, max_comm 0 y]
  exact abs_max_sub_max_le_abs x y 0

/-- Coordinatewise ReLU activation `multidimAct (max 0)` is `1`-Lipschitz with respect to the
Euclidean norm on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_multidimAct_relu_sub_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (NeuralNetwork.multidimAct (fun t : ℝ ↦ max (0 : ℝ) t) x.ofLp) -
      WithLp.toLp 2 (NeuralNetwork.multidimAct (fun t : ℝ ↦ max (0 : ℝ) t) y.ofLp)‖ ≤
      ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord :
      ‖(WithLp.toLp 2 (NeuralNetwork.multidimAct (fun t : ℝ ↦ max (0 : ℝ) t) x.ofLp) -
          WithLp.toLp 2 (NeuralNetwork.multidimAct (fun t : ℝ ↦ max (0 : ℝ) t) y.ofLp)) i‖ ≤
        ‖(x - y) i‖ := by
    simpa [Real.norm_eq_abs, NeuralNetwork.multidimAct_apply, max_comm (0 : ℝ)] using
      abs_max_sub_max_le_abs (x i) (y i) (0 : ℝ)
  exact pow_le_pow_left₀ (norm_nonneg _) hcoord 2

/-- Product of the Euclidean spectral norms `‖L.weight‖` (with respect to `Matrix.Norms.L2Operator`,
equivalently the operator norm of `L.weight.toEuclideanLin.toContinuousLinearMap`) across all
affine layers in an `ANNChain`. -/
noncomputable def annChainWeightNormProd : {m n : ℕ} → NeuralNetwork.ANNChain m n → ℝ
  | _, _, .single L => ‖L.weight‖
  | _, _, .cons head tail => ‖head.weight‖ * annChainWeightNormProd tail

@[simp, grind =]
lemma annChainWeightNormProd_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    annChainWeightNormProd (.single L) = ‖L.weight‖ := by rfl

@[simp, grind =]
lemma annChainWeightNormProd_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) :
    annChainWeightNormProd (.cons head tail) =
      ‖head.weight‖ * annChainWeightNormProd tail := by rfl

/-- The layer weight-norm product of an `ANNChain` is nonnegative. -/
theorem annChainWeightNormProd_nonneg {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    0 ≤ annChainWeightNormProd c := by
  induction c with
  | single L => exact norm_nonneg L.weight
  | cons head tail ih => exact mul_nonneg (norm_nonneg head.weight) ih

/-- Product of the Euclidean spectral norms of all layer weight matrices in a neural network `Φ`. -/
noncomputable def annWeightNormProd (Φ : NeuralNetwork.ANN) : ℝ :=
  annChainWeightNormProd Φ.chain

/-- Definitional unfolding of `annWeightNormProd`. -/
theorem annWeightNormProd_def (Φ : NeuralNetwork.ANN) :
    annWeightNormProd Φ = annChainWeightNormProd Φ.chain := by rfl

@[simp, grind =]
lemma annWeightNormProd_mk (m n : ℕ) (c : NeuralNetwork.ANNChain m n) :
    annWeightNormProd (NeuralNetwork.ANN.mk m n c) = annChainWeightNormProd c := by rfl

@[simp, grind =]
lemma annWeightNormProd_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    annWeightNormProd (NeuralNetwork.ANN.single L) = ‖L.weight‖ := by rfl

/-- The layer weight-norm product `annWeightNormProd Φ` is always nonnegative. -/
theorem annWeightNormProd_nonneg (Φ : NeuralNetwork.ANN) : 0 ≤ annWeightNormProd Φ :=
  annChainWeightNormProd_nonneg Φ.chain

private lemma norm_affineLayer_eval_sub_le {m n : ℕ} (L : NeuralNetwork.AffineLayer m n)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (L.eval x.ofLp) - WithLp.toLp 2 (L.eval y.ofLp)‖ ≤
      ‖L.weight‖ * ‖x - y‖ := by
  have hsub :
      WithLp.toLp 2 (L.eval x.ofLp) - WithLp.toLp 2 (L.eval y.ofLp) =
        (EuclideanSpace.equiv (Fin n) ℝ).symm (L.weight *ᵥ (x - y).ofLp) := by
    ext i
    simp [NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec_sub]
  rw [hsub]
  exact L.weight.l2_opNorm_mulVec (x - y)

private lemma norm_chain_realize_relu_sub_le {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (c.realize (fun t : ℝ ↦ max (0 : ℝ) t) x.ofLp) -
      WithLp.toLp 2 (c.realize (fun t : ℝ ↦ max (0 : ℝ) t) y.ofLp)‖ ≤
      annChainWeightNormProd c * ‖x - y‖ := by
  induction c with
  | single L =>
    simpa [NeuralNetwork.ANNChain.realize_single, annChainWeightNormProd_single] using
      norm_affineLayer_eval_sub_le L x y
  | cons head tail ih =>
    let u : EuclideanSpace ℝ (Fin _) :=
      WithLp.toLp 2 (NeuralNetwork.multidimAct (fun t : ℝ ↦ max (0 : ℝ) t) (head.eval x.ofLp))
    let v : EuclideanSpace ℝ (Fin _) :=
      WithLp.toLp 2 (NeuralNetwork.multidimAct (fun t : ℝ ↦ max (0 : ℝ) t) (head.eval y.ofLp))
    calc
      ‖WithLp.toLp 2 ((NeuralNetwork.ANNChain.cons head tail).realize
            (fun t : ℝ ↦ max (0 : ℝ) t) x.ofLp) -
          WithLp.toLp 2 ((NeuralNetwork.ANNChain.cons head tail).realize
            (fun t : ℝ ↦ max (0 : ℝ) t) y.ofLp)‖
        = ‖WithLp.toLp 2 (tail.realize (fun t : ℝ ↦ max (0 : ℝ) t) u.ofLp) -
            WithLp.toLp 2 (tail.realize (fun t : ℝ ↦ max (0 : ℝ) t) v.ofLp)‖ := by rfl
      _ ≤ annChainWeightNormProd tail * ‖u - v‖ := ih u v
      _ ≤ annChainWeightNormProd tail *
            ‖WithLp.toLp 2 (head.eval x.ofLp) - WithLp.toLp 2 (head.eval y.ofLp)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (annChainWeightNormProd_nonneg tail)
          exact norm_multidimAct_relu_sub_le
            (WithLp.toLp 2 (head.eval x.ofLp)) (WithLp.toLp 2 (head.eval y.ofLp))
      _ ≤ annChainWeightNormProd tail * (‖head.weight‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (norm_affineLayer_eval_sub_le head x y)
            (annChainWeightNormProd_nonneg tail)
      _ = annChainWeightNormProd (.cons head tail) * ‖x - y‖ := by
          rw [annChainWeightNormProd_cons]
          ring

/-- **ReLU neural network Euclidean Lipschitz bound**: for any feedforward network
`Φ : NeuralNetwork.ANN` (with arbitrary input and output dimensions) and any
`x, y : EuclideanSpace ℝ (Fin Φ.inDim)`, the ReLU realization satisfies
`‖Φ(x) - Φ(y)‖ ≤ (∏_k ‖W^{(k)}‖₂) * ‖x - y‖`. -/
theorem norm_realize_relu_sub_le (Φ : NeuralNetwork.ANN)
    (x y : EuclideanSpace ℝ (Fin Φ.inDim)) :
    ‖WithLp.toLp 2 (Φ.realize (fun t : ℝ ↦ max (0 : ℝ) t) x.ofLp) -
      WithLp.toLp 2 (Φ.realize (fun t : ℝ ↦ max (0 : ℝ) t) y.ofLp)‖ ≤
      annWeightNormProd Φ * ‖x - y‖ :=
  norm_chain_realize_relu_sub_le Φ.chain x y

/-- **ReLU `realizeEuclidVec` Lipschitz bound**: for any square-dimensioned `Φ : NeuralNetwork.ANN`
(`hin : Φ.inDim = d`, `hout : Φ.outDim = d`), its Euclidean vector realization
`Φ.realizeEuclidVec (max 0) hin hout` has Lipschitz constant `annWeightNormProd Φ`. -/
theorem norm_realizeEuclidVec_relu_sub_le (Φ : NeuralNetwork.ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖Φ.realizeEuclidVec (fun t : ℝ ↦ max (0 : ℝ) t) hin hout x -
      Φ.realizeEuclidVec (fun t : ℝ ↦ max (0 : ℝ) t) hin hout y‖ ≤
      annWeightNormProd Φ * ‖x - y‖ := by
  rcases Φ with ⟨m, n, c⟩
  dsimp only at hin hout
  subst hin
  subst hout
  simpa [NeuralNetwork.ANN.realizeEuclidVec_def, NeuralNetwork.ANN.realizeAt_rfl] using
    norm_chain_realize_relu_sub_le c x y

private lemma annChainWeightNormProd_lt_one_of_forall_lt_one {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n)
    (h : ∀ j < c.length, ‖(c.layerAt j).weight‖ < 1) :
    annChainWeightNormProd c < 1 := by
  induction c with
  | single L =>
    exact h 0 Nat.zero_lt_one
  | cons head tail ih =>
    have hhead : ‖head.weight‖ < 1 := h 0 (Nat.succ_pos _)
    have htail : annChainWeightNormProd tail < 1 :=
      ih fun j hj ↦ h (j + 1) (Nat.succ_lt_succ hj)
    rw [annChainWeightNormProd_cons]
    calc
      ‖head.weight‖ * annChainWeightNormProd tail
        ≤ ‖head.weight‖ * 1 :=
          mul_le_mul_of_nonneg_left htail.le (norm_nonneg head.weight)
      _ = ‖head.weight‖ := mul_one _
      _ < 1 := hhead

/-- **Contraction criterion via layer spectral norms**: if every affine layer weight matrix
`Φ.layerAt j` (`j < Φ.length`) has Euclidean operator norm strictly less than `1`, then
`annWeightNormProd Φ < 1`, ensuring that the ReLU network realization is a strict contraction. -/
theorem annWeightNormProd_lt_one_of_forall_lt_one (Φ : NeuralNetwork.ANN)
    (h : ∀ j < Φ.length, ‖(Φ.layerAt j).weight‖ < 1) :
    annWeightNormProd Φ < 1 :=
  annChainWeightNormProd_lt_one_of_forall_lt_one Φ.chain h

end ReluLipschitz

/-! ## 2. Kuramoto Oscillator Network Dynamics and Measurement Map -/

section KuramotoDynamics

/-- Vector field of the `n`-node Kuramoto oscillator network:
`(kuramotoVectorField ω a θ)_i = ω_i + ∑_j a_{ij} sin(θ_i - θ_j)`. -/
noncomputable def kuramotoVectorField {n : ℕ} (ω : Fin n → ℝ) (a : Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ ω i + ∑ j : Fin n, a i j * Real.sin (θ i - θ j))

/-- Definitional unfolding of `kuramotoVectorField`. -/
theorem kuramotoVectorField_def {n : ℕ} (ω : Fin n → ℝ) (a : Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    kuramotoVectorField ω a θ =
      WithLp.toLp 2 (fun i ↦ ω i + ∑ j : Fin n, a i j * Real.sin (θ i - θ j)) := by rfl

/-- Coordinatewise evaluation of `kuramotoVectorField`. -/
@[simp, grind =]
lemma kuramotoVectorField_apply {n : ℕ} (ω : Fin n → ℝ) (a : Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    kuramotoVectorField ω a θ i = ω i + ∑ j : Fin n, a i j * Real.sin (θ i - θ j) := by rfl

/-- Smoothness (`C^∞`) of the Kuramoto vector field on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_kuramotoVectorField {n : ℕ} (ω : Fin n → ℝ) (a : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (kuramotoVectorField ω a) := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hcomp :
      kuramotoVectorField ω a =
        fun θ ↦ e (fun i ↦ ω i + ∑ j : Fin n, a i j * Real.sin (θ i - θ j)) := by rfl
  rw [hcomp]
  refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  refine contDiff_const.add (ContDiff.sum fun j _ ↦ ?_)
  have hproj : ∀ k : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun θ : EuclideanSpace ℝ (Fin n) ↦ θ k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul (Real.contDiff_sin.comp ((hproj i).sub (hproj j)))

/-- Explicit global Euclidean Lipschitz constant `2 * √(n * ∑_{i,j} a_{ij}^2)` for the `n`-node
Kuramoto vector field with coupling matrix `a`. -/
noncomputable def kuramotoLipschitzConst {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  2 * Real.sqrt ((n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (a i j) ^ 2)

/-- Definitional unfolding of `kuramotoLipschitzConst`. -/
theorem kuramotoLipschitzConst_def {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) :
    kuramotoLipschitzConst a =
      2 * Real.sqrt ((n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (a i j) ^ 2) := by rfl

/-- `kuramotoLipschitzConst a` is nonnegative. -/
theorem kuramotoLipschitzConst_nonneg {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ kuramotoLipschitzConst a := by
  rw [kuramotoLipschitzConst_def]
  positivity

/-- **Global Euclidean Lipschitz bound for the Kuramoto vector field**: for all phase vectors
`θ, φ : EuclideanSpace ℝ (Fin n)`,
`‖kuramotoVectorField ω a θ - kuramotoVectorField ω a φ‖ ≤ kuramotoLipschitzConst a * ‖θ - φ‖`. -/
theorem norm_kuramotoVectorField_sub_le {n : ℕ} (ω : Fin n → ℝ)
    (a : Matrix (Fin n) (Fin n) ℝ) (θ φ : EuclideanSpace ℝ (Fin n)) :
    ‖kuramotoVectorField ω a θ - kuramotoVectorField ω a φ‖ ≤
      kuramotoLipschitzConst a * ‖θ - φ‖ := by
  have hcoord : ∀ i : Fin n,
      ‖(kuramotoVectorField ω a θ - kuramotoVectorField ω a φ) i‖ ^ 2 ≤
        (4 * (n : ℝ) * ∑ j : Fin n, (a i j) ^ 2) * ‖θ - φ‖ ^ 2 := by
    intro i
    have hdiff :
        (kuramotoVectorField ω a θ - kuramotoVectorField ω a φ) i =
          ∑ j : Fin n, a i j * (Real.sin (θ i - θ j) - Real.sin (φ i - φ j)) := by
      simp only [PiLp.sub_apply, kuramotoVectorField_apply, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib, ← mul_sub]
    have habs :
        |(kuramotoVectorField ω a θ - kuramotoVectorField ω a φ) i| ≤
          ∑ j : Fin n, |a i j| * (|θ i - φ i| + |θ j - φ j|) := by
      rw [hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsin : |Real.sin (θ i - θ j) - Real.sin (φ i - φ j)| ≤
          |(θ i - θ j) - (φ i - φ j)| := Real.abs_sin_sub_sin_le _ _
      refine hsin.trans ?_
      rw [show (θ i - θ j) - (φ i - φ j) = (θ i - φ i) - (θ j - φ j) by ring]
      exact abs_sub (θ i - φ i) (θ j - φ j)
    have hcs :
        (∑ j : Fin n, |a i j| * (|θ i - φ i| + |θ j - φ j|)) ^ 2 ≤
          (∑ j : Fin n, (a i j) ^ 2) *
            (∑ j : Fin n, (|θ i - φ i| + |θ j - φ j|) ^ 2) := by
      simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun j ↦ |a i j|) (fun j ↦ |θ i - φ i| + |θ j - φ j|)
    have hsum_d :
        ∑ j : Fin n, (|θ i - φ i| + |θ j - φ j|) ^ 2 ≤ 4 * (n : ℝ) * ‖θ - φ‖ ^ 2 := by
      have hterm : ∀ j : Fin n,
          (|θ i - φ i| + |θ j - φ j|) ^ 2 ≤ 2 * |θ i - φ i| ^ 2 + 2 * |θ j - φ j| ^ 2 := by
        intro j
        nlinarith [sq_nonneg (|θ i - φ i| - |θ j - φ j|)]
      have hle1 :
          ∑ j : Fin n, (|θ i - φ i| + |θ j - φ j|) ^ 2 ≤
            2 * (n : ℝ) * |θ i - φ i| ^ 2 + 2 * ‖θ - φ‖ ^ 2 := by
        calc
          ∑ j : Fin n, (|θ i - φ i| + |θ j - φ j|) ^ 2
            ≤ ∑ j : Fin n, (2 * |θ i - φ i| ^ 2 + 2 * |θ j - φ j| ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = 2 * (n : ℝ) * |θ i - φ i| ^ 2 + 2 * ∑ j : Fin n, |θ j - φ j| ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.mul_sum]
              ring
          _ = 2 * (n : ℝ) * |θ i - φ i| ^ 2 + 2 * ‖θ - φ‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp [Real.norm_eq_abs]
      have hle_i : |θ i - φ i| ^ 2 ≤ ‖θ - φ‖ ^ 2 := by
        have hpi : ‖(θ - φ) i‖ ≤ ‖θ - φ‖ := PiLp.norm_apply_le (θ - φ) i
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) hpi 2
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact False.elim (Fin.elim0 i)
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [norm_nonneg (θ - φ), sq_nonneg ‖θ - φ‖]
    have hsq :
        |(kuramotoVectorField ω a θ - kuramotoVectorField ω a φ) i| ^ 2 ≤
          (4 * (n : ℝ) * ∑ j : Fin n, (a i j) ^ 2) * ‖θ - φ‖ ^ 2 := by
      calc
        |(kuramotoVectorField ω a θ - kuramotoVectorField ω a φ) i| ^ 2
          ≤ (∑ j : Fin n, |a i j| * (|θ i - φ i| + |θ j - φ j|)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ (∑ j : Fin n, (a i j) ^ 2) *
              (∑ j : Fin n, (|θ i - φ i| + |θ j - φ j|) ^ 2) := hcs
        _ ≤ (∑ j : Fin n, (a i j) ^ 2) * (4 * (n : ℝ) * ‖θ - φ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_d (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        _ = (4 * (n : ℝ) * ∑ j : Fin n, (a i j) ^ 2) * ‖θ - φ‖ ^ 2 := by ring
    simpa [Real.norm_eq_abs] using hsq
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (kuramotoLipschitzConst_nonneg a) (norm_nonneg _))).mp ?_
  have hS_nonneg : 0 ≤ (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (a i j) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg n)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hL_sq : (kuramotoLipschitzConst a) ^ 2 =
      4 * (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (a i j) ^ 2 := by
    rw [kuramotoLipschitzConst_def, mul_pow, Real.sq_sqrt hS_nonneg]
    ring
  rw [EuclideanSpace.norm_sq_eq, mul_pow, hL_sq]
  calc
    ∑ i : Fin n, ‖(kuramotoVectorField ω a θ - kuramotoVectorField ω a φ) i‖ ^ 2
      ≤ ∑ i : Fin n, (4 * (n : ℝ) * ∑ j : Fin n, (a i j) ^ 2) * ‖θ - φ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (4 * (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (a i j) ^ 2) * ‖θ - φ‖ ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Partial-state measurement map extracting the first `ny` phase angles `θ₁, ..., θ_{ny}`
from an `nx`-node Kuramoto state vector when `ny ≤ nx`. -/
def kuramotoOutputMap {nx ny : ℕ} (h : ny ≤ nx) (θ : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin ny) :=
  WithLp.toLp 2 (fun i ↦ θ ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩)

/-- Definitional unfolding of `kuramotoOutputMap`. -/
theorem kuramotoOutputMap_def {nx ny : ℕ} (h : ny ≤ nx) (θ : EuclideanSpace ℝ (Fin nx)) :
    kuramotoOutputMap h θ =
      WithLp.toLp 2 (fun i ↦ θ ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩) := by rfl

/-- Coordinatewise evaluation of `kuramotoOutputMap`. -/
@[simp, grind =]
lemma kuramotoOutputMap_apply {nx ny : ℕ} (h : ny ≤ nx) (θ : EuclideanSpace ℝ (Fin nx))
    (i : Fin ny) :
    kuramotoOutputMap h θ i = θ ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩ := by rfl

/-- The partial-state measurement map `kuramotoOutputMap h` is `1`-Lipschitz (`ℓ_h = 1`). -/
theorem lipschitzWith_kuramotoOutputMap {nx ny : ℕ} (h : ny ≤ nx) :
    LipschitzWith 1 (kuramotoOutputMap h) := by
  refine LipschitzWith.of_dist_le_mul fun θ φ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  let emb : Fin ny ↪ Fin nx := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have hsum :
      ∑ i : Fin ny, ‖(kuramotoOutputMap h θ - kuramotoOutputMap h φ) i‖ ^ 2 =
        ∑ j ∈ Finset.univ.map emb, ‖(θ - φ) j‖ ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  rw [hsum]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _

/-- Each sensor coordinate `θ ↦ kuramotoOutputMap h θ i` is `1`-Lipschitz (`ℓ_{h_i} = 1`). -/
theorem lipschitzWith_kuramotoOutputCoord {nx ny : ℕ} (h : ny ≤ nx) (i : Fin ny) :
    LipschitzWith 1 (fun θ : EuclideanSpace ℝ (Fin nx) ↦ kuramotoOutputMap h θ i) := by
  refine LipschitzWith.of_dist_le_mul fun θ φ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  simpa [kuramotoOutputMap_apply] using
    PiLp.norm_apply_le (θ - φ) ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩

end KuramotoDynamics

/-! ## 3. Kronecker-Structured Observer Matrices and 10-Node Kuramoto Setup -/

section KroneckerObserver

/-- Kronecker-structured observer state matrix `A = Λ ⊗ I_{n_y}` where `Λ = diag(lam)`. -/
def observerStateMatrix {m : ℕ} (lam : Fin m → ℝ) (ny : ℕ) :
    Matrix (Fin m × Fin ny) (Fin m × Fin ny) ℝ :=
  Matrix.kroneckerMap (· * ·) (Matrix.diagonal lam) (1 : Matrix (Fin ny) (Fin ny) ℝ)

/-- Definitional unfolding of `observerStateMatrix`. -/
theorem observerStateMatrix_def {m : ℕ} (lam : Fin m → ℝ) (ny : ℕ) :
    observerStateMatrix lam ny =
      Matrix.kroneckerMap (· * ·) (Matrix.diagonal lam) (1 : Matrix (Fin ny) (Fin ny) ℝ) := by rfl

/-- Kronecker-structured observer input matrix `B = Γ ⊗ I_{n_y}` with `Γ = (1, ..., 1)ᵀ ∈ ℝ^m`,
whose `((k, i), j)` entry is `1` if `i = j` and `0` otherwise. -/
def observerInputMatrix (m ny : ℕ) : Matrix (Fin m × Fin ny) (Fin ny) ℝ :=
  Matrix.of fun p j ↦ if p.2 = j then 1 else 0

/-- Definitional unfolding of `observerInputMatrix`. -/
theorem observerInputMatrix_def (m ny : ℕ) :
    observerInputMatrix m ny = Matrix.of fun p j ↦ if p.2 = j then 1 else 0 := by rfl

/-- Entrywise evaluation of `observerInputMatrix`. -/
@[simp, grind =]
lemma observerInputMatrix_apply (m ny : ℕ) (p : Fin m × Fin ny) (j : Fin ny) :
    observerInputMatrix m ny p j = if p.2 = j then 1 else 0 := by rfl

/-- The Kronecker observer state matrix `diag(lam) ⊗ I_{n_y}` is the diagonal matrix
`diag((k, i) ↦ lam k)`. -/
theorem observerStateMatrix_eq_diagonal {m : ℕ} (lam : Fin m → ℝ) (ny : ℕ) :
    observerStateMatrix lam ny = Matrix.diagonal (fun p : Fin m × Fin ny ↦ lam p.1) := by
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  simp only [observerStateMatrix_def, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases hk : k₁ = k₂ <;> by_cases hi : i₁ = i₂ <;> simp [hk, hi]

private lemma diagonal_map_ofReal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal d).map (algebraMap ℝ ℂ) = Matrix.diagonal (fun i ↦ ((d i : ℝ) : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- **Hurwitz stability of `A = diag(lam) ⊗ I_{n_y}`**: for `0 < ny`, the observer state matrix
`observerStateMatrix lam ny` is Hurwitz stable if and only if every diagonal entry `lam k` is
strictly negative. -/
theorem isHurwitzStable_observerStateMatrix_iff {m ny : ℕ} (hny : 0 < ny) (lam : Fin m → ℝ) :
    (observerStateMatrix lam ny).IsHurwitzStable ↔ ∀ k : Fin m, lam k < 0 := by
  rw [observerStateMatrix_eq_diagonal, Matrix.isHurwitzStable_iff_forall_eigenvector]
  constructor
  · intro hH k
    let p₀ : Fin m × Fin ny := (k, ⟨0, hny⟩)
    let v : Fin m × Fin ny → ℂ := Pi.single p₀ 1
    have hv : v ≠ 0 := by
      intro h0
      have := congrFun h0 p₀
      simp [v] at this
    have heig :
        ((Matrix.diagonal fun p : Fin m × Fin ny ↦ lam p.1).map (algebraMap ℝ ℂ)) *ᵥ v =
          ((lam k : ℝ) : ℂ) • v := by
      rw [diagonal_map_ofReal]
      ext p
      by_cases hp : p = p₀
      · subst hp
        simp [v, Matrix.mulVec_diagonal, p₀]
      · simp [v, Matrix.mulVec_diagonal, hp]
    simpa using hH ((lam k : ℝ) : ℂ) v hv heig
  · intro hneg z v hv hmv
    obtain ⟨p, hp⟩ : ∃ p : Fin m × Fin ny, v p ≠ 0 := Function.ne_iff.mp hv
    rw [diagonal_map_ofReal] at hmv
    have hp_eq := congrFun hmv p
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hp_eq
    have hz : z = ((lam p.1 : ℝ) : ℂ) := mul_right_cancel₀ hp hp_eq.symm
    rw [hz, Complex.ofReal_re]
    exact hneg p.1

/-- **Euclidean operator norm of `B = Γ ⊗ I_{n_y}`**: for `0 < ny`, the `ℓ₂` operator norm
(maximum singular value) of `observerInputMatrix m ny` with respect to
`Matrix.Norms.L2Operator` equals `√m`. -/
theorem opNorm_observerInputMatrix {m ny : ℕ} (hny : 0 < ny) :
    ‖observerInputMatrix m ny‖ = Real.sqrt (m : ℝ) := by
  let T : EuclideanSpace ℝ (Fin ny) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin ny) :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m × Fin ny) (n := Fin ny)).trans
      LinearMap.toContinuousLinearMap (observerInputMatrix m ny)
  have hnorm_eq : ‖observerInputMatrix m ny‖ = ‖T‖ := by rfl
  rw [hnorm_eq]
  have hTx_sq : ∀ x : EuclideanSpace ℝ (Fin ny), ‖T x‖ ^ 2 = (m : ℝ) * ‖x‖ ^ 2 := by
    intro x
    have hcoord : ∀ p : Fin m × Fin ny, (T x) p = x p.2 := by
      intro p
      change ((observerInputMatrix m ny) *ᵥ x.ofLp) p = x p.2
      simp [Matrix.mulVec, dotProduct, observerInputMatrix_apply]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc
      ∑ p : Fin m × Fin ny, ‖(T x) p‖ ^ 2
        = ∑ k : Fin m, ∑ j : Fin ny, ‖x j‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hcoord (k, j)]
      _ = (m : ℝ) * ∑ j : Fin ny, ‖x j‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hTx : ∀ x : EuclideanSpace ℝ (Fin ny), ‖T x‖ = Real.sqrt (m : ℝ) * ‖x‖ := by
    intro x
    have hsq : ‖T x‖ ^ 2 = (Real.sqrt (m : ℝ) * ‖x‖) ^ 2 := by
      rw [hTx_sq x, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ (hTx x).le
  · let e : EuclideanSpace ℝ (Fin ny) := EuclideanSpace.single ⟨0, hny⟩ (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    simpa [hTx e, he] using T.le_opNorm e

/-- **Controllability of the Kronecker observer pair `(A, B)`**: if the diagonal entries
`lam : Fin m → ℝ` are pairwise distinct (`Function.Injective lam`), then
`(observerStateMatrix lam ny, observerInputMatrix m ny)` is controllable. -/
theorem isControllable_observerPair_of_injective {m ny : ℕ} {lam : Fin m → ℝ}
    (hinj : Function.Injective lam) :
    Matrix.IsControllable (observerStateMatrix lam ny) (observerInputMatrix m ny) := by
  rw [observerStateMatrix_eq_diagonal, Matrix.isControllable_real_iff_pbh]
  intro μ v hv hAv hBv
  obtain ⟨⟨k₀, j₀⟩, hv0⟩ : ∃ p : Fin m × Fin ny, v p ≠ 0 := Function.ne_iff.mp hv
  rw [Matrix.diagonal_transpose, diagonal_map_ofReal] at hAv
  have hdiag :
      ∀ p : Fin m × Fin ny, ((lam p.1 : ℝ) : ℂ) * v p = μ * v p := by
    intro p
    have hp := congrFun hAv p
    simpa [Matrix.mulVec_diagonal] using hp
  have hμ : μ = ((lam k₀ : ℝ) : ℂ) := mul_right_cancel₀ hv0 (hdiag (k₀, j₀)).symm
  have hzero_other : ∀ k : Fin m, k ≠ k₀ → v (k, j₀) = 0 := by
    intro k hk
    have hmul : (((lam k : ℝ) : ℂ) - ((lam k₀ : ℝ) : ℂ)) * v (k, j₀) = 0 := by
      have h1 := hdiag (k, j₀)
      rw [hμ] at h1
      linear_combination h1
    have hne : ((lam k : ℝ) : ℂ) - ((lam k₀ : ℝ) : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hinj.ne hk))
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hsum0 : ∑ k : Fin m, v (k, j₀) = 0 := by
    have hj := congrFun hBv j₀
    have hrow :
        (((observerInputMatrix m ny)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v) j₀ =
          ∑ k : Fin m, v (k, j₀) := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [observerInputMatrix_apply, Matrix.transpose_apply, apply_ite Complex.ofReal]
    rw [hrow] at hj
    exact hj
  have hsingle : ∑ k : Fin m, v (k, j₀) = v (k₀, j₀) :=
    Finset.sum_eq_single k₀ (fun k _ hk ↦ hzero_other k hk)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  exact hv0 (hsingle.symm.trans hsum0)

/-! ### Concrete 10-Node Kuramoto Experimental Setup (`nx = 10`, `ny = 5`, `m = 21`, `nz = 105`) -/

/-- Linearly spaced eigenvalues in `[-21, -15]` for the 10-node Kuramoto NN-KKL observer
(`m = 2 * 10 + 1 = 21`, `n_y = 5`, `n_z = 21 * 5 = 105`). -/
noncomputable def kuramotoLambda (k : Fin 21) : ℝ :=
  -15 - 6 * (k : ℝ) / 20

/-- Definitional unfolding of `kuramotoLambda`. -/
theorem kuramotoLambda_def (k : Fin 21) :
    kuramotoLambda k = -15 - 6 * (k : ℝ) / 20 := by rfl

/-- Every eigenvalue `kuramotoLambda k` lies in `[-21, -15]`. -/
theorem kuramotoLambda_mem_Icc (k : Fin 21) :
    kuramotoLambda k ∈ Set.Icc (-21 : ℝ) (-15 : ℝ) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.1
  have hk20 : (k : ℝ) ≤ 20 := by
    have : k.1 ≤ 20 := Nat.le_of_lt_succ k.2
    exact_mod_cast this
  rw [kuramotoLambda_def]
  constructor <;> linarith

/-- The first eigenvalue `kuramotoLambda 0` equals `-15`. -/
@[simp, grind =]
theorem kuramotoLambda_zero : kuramotoLambda 0 = -15 := by
  rw [kuramotoLambda_def]
  norm_num

/-- The last eigenvalue `kuramotoLambda ⟨20, _⟩` equals `-21`. -/
@[simp, grind =]
theorem kuramotoLambda_last : kuramotoLambda ⟨20, by decide⟩ = -21 := by
  rw [kuramotoLambda_def]
  norm_num

/-- The minimum absolute value among the 21 Kuramoto observer eigenvalues `kuramotoLambda` is `15`
(matching the spectral abscissa gap `c = 15` of the diagonal Hurwitz matrix `A = Λ ⊗ I_5`). -/
theorem kuramotoLambda_min_abs :
    Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 21 ↦ |kuramotoLambda k|) = 15 := by
  refine le_antisymm ?_ ?_
  · calc
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 21 ↦ |kuramotoLambda k|)
        ≤ |kuramotoLambda 0| := Finset.inf'_le _ (Finset.mem_univ (0 : Fin 21))
      _ = 15 := by norm_num [kuramotoLambda_zero]
  · rw [Finset.le_inf'_iff]
    intro k _
    have hk := kuramotoLambda_mem_Icc k
    rw [le_abs]
    right
    linarith [hk.2]

/-- The 21 eigenvalues `kuramotoLambda` are pairwise distinct. -/
theorem kuramotoLambda_injective : Function.Injective kuramotoLambda := by
  intro i j hij
  rw [kuramotoLambda_def, kuramotoLambda_def] at hij
  have hcast : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hcast)

/-- The 10-node Kuramoto observer state matrix `A = diag(kuramotoLambda) ⊗ I_5` is Hurwitz
stable. -/
theorem isHurwitzStable_kuramotoObserverA :
    (observerStateMatrix kuramotoLambda 5).IsHurwitzStable := by
  rw [isHurwitzStable_observerStateMatrix_iff (by decide : 0 < 5)]
  intro k
  linarith [(kuramotoLambda_mem_Icc k).2]

/-- The 10-node Kuramoto observer matrix pair `(A, B)` is controllable. -/
theorem isControllable_kuramotoObserverPair :
    Matrix.IsControllable (observerStateMatrix kuramotoLambda 5) (observerInputMatrix 21 5) :=
  isControllable_observerPair_of_injective kuramotoLambda_injective

/-- The Euclidean operator norm of the 10-node Kuramoto observer input matrix
`B = Γ_{21} ⊗ I_5` is `√21`. -/
theorem opNorm_kuramotoObserverB :
    ‖observerInputMatrix 21 5‖ = Real.sqrt 21 := by
  simpa using opNorm_observerInputMatrix (m := 21) (ny := 5) (by decide : 0 < 5)

end KroneckerObserver

end Papers.arxiv_2304_08837
