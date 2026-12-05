module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Tang, "Synthesis of Data-Driven
   Nonlinear State Observers using Lipschitz-Bounded Neural Networks", arXiv:2310.03187 (v1),
   https://arxiv.org/abs/2310.03187v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03187.Preliminaries
public import Papers.arxiv_2310_03187.GeneralizationBound
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Analysis.ODE.Observability
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic

/-!
# Lorenz System Case Study and Joint Non-Vacuity Analysis

This module formalizes Section 4 ("Case Study") of Wentao Tang, *"Synthesis of Data-Driven Nonlinear
State Observers using Lipschitz-Bounded Neural Networks"* (`arXiv:2310.03187v1`), together with a
joint intended-domain non-vacuity witness for the generalization loss theorem, in Lean with standard
axioms:

1. **Chaotic Lorenz System and KKL Filter Setup**:
   - The 3-dimensional Lorenz vector field `lorenzField` (Eq. (20)), scalar output map
     `lorenzOutput` ($y = x_2$ in 1-based indexing), equilibrium verification `lorenzField_zero`,
     smoothness `differentiable_lorenzField`, and `lorenzSystem : AutonomousSystem 3 1`.
   - The 4-dimensional diagonal Hurwitz filter `(lorenzLtiA, lorenzLtiB)` with
     `lorenzLtiA = -diag(8, 4, 2, 1)` and `lorenzLtiB = [1, 1, 1, 1]ᵀ`, Hurwitz stability
     `isHurwitzStable_lorenzLtiA`, Vandermonde nondegeneracy `det_vandermonde_lorenzNodes`,
     Kalman controllability `isControllable_lorenzLti`, and exact continuous-time $H_2$ norm
     `ltiH2NormSq_lorenzLti` (`15 / 16`) and `ltiH2Norm_lorenzLti` (`√(15 / 16)`).
2. **Two-Hidden-Layer Width-8 Wang–Manchester Observer Architecture**:
   - Explicit nontrivial 2-hidden-layer width-8 Wang–Manchester ReLU observer network
     `lorenzObserverNet γ hγ` with `depth = 3`, `hiddenDims = [8, 8]`, `paramCount = 292`,
     nonzero Cayley parameters, and certified global Lipschitz constant `γ`.
   - The noise-vs-Lipschitz trade-off inequalities `observer_error_tradeoff_bound` and
     `generalization_noise_lipschitz_tradeoff`, capturing the low-noise approximation benefit of
     larger Lipschitz bounds versus the high-noise amplification penalty (Figs. 3–4).
3. **Joint Intended-Domain Non-Vacuity Witness**:
   - `exists_nondegenerate_kkl_generalization_witness`: simultaneous instantiation of
     `KKLObserverSystem 2 1 5` (`nz = 5 ≥ 2 * 2 + 1`, `h2NormSq = 153 / 280 > 0`), a nonlinear
     quadratic plant on `Metric.closedBall 0 1`, an exact nonlinear polynomial KKL immersion
     solving `obs.SolvesPDE sys T`, a nontrivial 2-layer Wang–Manchester ReLU readout network, and
     a non-degenerate product probability space with non-constant i.i.d. bounded states, nonzero
     mean-zero stochastic observer noise, nonzero transient decay error, and strictly positive
     generalization loss.

## Main declarations

- `Papers.arxiv_2310_03187.lorenzField`, `lorenzField_def`, `lorenzField_apply`,
  `lorenzField_zero`, `differentiable_lorenzField`.
- `Papers.arxiv_2310_03187.lorenzOutput`, `lorenzOutput_def`, `lorenzOutput_apply`,
  `lorenzOutput_zero`, `lorenzSystem`, `lorenzSystem_def`.
- `Papers.arxiv_2310_03187.lorenzLtiA`, `lorenzLtiA_def`, `lorenzLtiB`, `lorenzLtiB_def`,
  `isHurwitzStable_lorenzLtiA`, `det_vandermonde_lorenzNodes`, `isControllable_lorenzLti`,
  `ltiH2NormSq_lorenzLti`, `ltiH2Norm_lorenzLti`.
- `Papers.arxiv_2310_03187.lorenzObserverNet`, `lorenzObserverNet_depth`,
  `lorenzObserverNet_hiddenDims`, `lorenzObserverNet_paramCount`,
  `lipschitzWith_lorenzObserverNet`, `evalNeuralObserver_lorenzObserverNet_zero`,
  `sandwichChainNonzeroCayley`, `lorenzObserverNet_cayley_nontrivial`,
  `observer_error_tradeoff_bound`, `lorenzObserverNet_tradeoff_bound`,
  `generalization_noise_lipschitz_tradeoff`.
- `Papers.arxiv_2310_03187.exists_nondegenerate_kkl_generalization_witness`.

## Source correspondence

Formalizes Section 4 (`\label{sec:examples}`, lines 292–361) of
`LipschitzNeuralObserver_20230911.tex` (`arXiv:2310.03187v1`):
- Eq. (20) (lines 294–300): `lorenzField`, `lorenzField_zero`, `differentiable_lorenzField`.
- Lines 301–302: `lorenzOutput`, `lorenzSystem`, `lorenzLtiA`, `lorenzLtiB`,
  `isHurwitzStable_lorenzLtiA`, `isControllable_lorenzLti`, `ltiH2NormSq_lorenzLti`,
  `ltiH2Norm_lorenzLti`.
- Line 303: `lorenzObserverNet`, `lorenzObserverNet_depth`, `lorenzObserverNet_hiddenDims`,
  `lorenzObserverNet_paramCount`, `lipschitzWith_lorenzObserverNet`.
- Figs. 3–4 (lines 321–361): `observer_error_tradeoff_bound`,
  `generalization_noise_lipschitz_tradeoff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2310_03187

/-! ### 1. Chaotic Lorenz System and KKL Filter Setup -/

section LorenzSystemSetup

/-- Vector field `f : ℝ³ → ℝ³` of the chaotic Lorenz system (Section 4, Eq. (20)):
`\dot{x}_0 = 10 (x_1 - x_0)`, `\dot{x}_1 = x_0 (28 - 10 x_2) - x_1`,
`\dot{x}_2 = 10 x_0 x_1 - (8 / 3) x_2`. -/
noncomputable def lorenzField (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![10 * (x 1 - x 0), x 0 * (28 - 10 * x 2) - x 1, 10 * x 0 * x 1 - (8 / 3) * x 2]

/-- Definitional unfolding of `lorenzField`. -/
theorem lorenzField_def (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzField x = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![10 * (x 1 - x 0), x 0 * (28 - 10 * x 2) - x 1, 10 * x 0 * x 1 - (8 / 3) * x 2] := rfl

/-- Coordinate evaluation rule for `lorenzField`. -/
@[simp, grind =]
theorem lorenzField_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lorenzField x i =
      ![10 * (x 1 - x 0), x 0 * (28 - 10 * x 2) - x 1, 10 * x 0 * x 1 - (8 / 3) * x 2] i := rfl

/-- The origin `0 : EuclideanSpace ℝ (Fin 3)` is an equilibrium of `lorenzField`. -/
@[simp]
theorem lorenzField_zero : lorenzField 0 = 0 := by
  ext i
  fin_cases i <;> simp [lorenzField_apply]

/-- Global Fréchet differentiability of `lorenzField`. -/
theorem differentiable_lorenzField : Differentiable ℝ lorenzField := by
  have hp0 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
  have hp1 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
  have hp2 : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
  have hpi : Differentiable ℝ
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ![10 * (x 1 - x 0), x 0 * (28 - 10 * x 2) - x 1, 10 * x 0 * x 1 - (8 / 3) * x 2]) := by
    rw [differentiable_pi]
    intro i
    fin_cases i
    · exact (hp1.sub hp0).const_mul 10
    · exact (hp0.mul ((hp2.const_mul 10).const_sub 28)).sub hp1
    · exact ((hp0.const_mul 10).mul hp1).sub (hp2.const_mul (8 / 3))
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.differentiable.comp hpi

/-- Scalar measurement map `h(x) = x_1` (`y = x_2` in 1-based indexing) for the Lorenz
case study. -/
noncomputable def lorenzOutput (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm ![x 1]

/-- Definitional unfolding of `lorenzOutput`. -/
theorem lorenzOutput_def (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzOutput x = (EuclideanSpace.equiv (Fin 1) ℝ).symm ![x 1] := rfl

/-- Coordinate evaluation rule for `lorenzOutput`. -/
@[simp, grind =]
theorem lorenzOutput_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 1) :
    lorenzOutput x i = ![x 1] i := rfl

/-- Evaluating `lorenzOutput` at `0` yields `0`. -/
@[simp]
theorem lorenzOutput_zero : lorenzOutput 0 = 0 := by
  ext i
  fin_cases i
  simp [lorenzOutput_apply]

/-- Autonomous nonlinear dynamical system `lorenzSystem : AutonomousSystem 3 1` on `Set.univ`
combining `lorenzField` and `lorenzOutput`. -/
noncomputable def lorenzSystem : AutonomousSystem 3 1 :=
  ⟨Set.univ, lorenzField, lorenzOutput⟩

/-- Definitional unfolding of `lorenzSystem`. -/
theorem lorenzSystem_def :
    lorenzSystem = ⟨Set.univ, lorenzField, lorenzOutput⟩ := rfl

/-- Diagonal Hurwitz filter matrix `A = -diag(8, 4, 2, 1)` of the 4D Lorenz KKL observer. -/
noncomputable def lorenzLtiA : Matrix (Fin 4) (Fin 4) ℝ :=
  -Matrix.diagonal ![8, 4, 2, 1]

/-- Definitional unfolding of `lorenzLtiA`. -/
theorem lorenzLtiA_def :
    lorenzLtiA = -Matrix.diagonal ![8, 4, 2, 1] := rfl

/-- Input coupling vector `B = [1, 1, 1, 1]ᵀ` of the 4D Lorenz KKL observer. -/
def lorenzLtiB : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `lorenzLtiB`. -/
theorem lorenzLtiB_def :
    lorenzLtiB = Matrix.of fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℝ) := rfl

/-- Hurwitz stability of `lorenzLtiA = -diag(8, 4, 2, 1)`. -/
theorem isHurwitzStable_lorenzLtiA : lorenzLtiA.IsHurwitzStable := by
  refine Dynamics.isHurwitzStable_neg_diagonal ![8, 4, 2, 1] fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Nonvanishing of the `4 × 4` Vandermonde determinant on the distinct filter poles
`-8, -4, -2, -1`. -/
theorem det_vandermonde_lorenzNodes :
    (Matrix.vandermonde (![-8, -4, -2, -1] : Fin 4 → ℝ)).det ≠ 0 := by
  rw [Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

private theorem isControllable_neg_diagonal_ones {N : ℕ} (d : Fin N → ℝ)
    (hd : Function.Injective d) :
    (-Matrix.diagonal d).IsControllable (Matrix.of fun (_ : Fin N) (_ : Fin 1) ↦ (1 : ℝ)) := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_fin]
  intro v hv
  rw [Fintype.card_fin] at hv
  refine Matrix.eq_zero_of_scaledVandermonde_mulVec_eq_zero
    (neg_injective.comp hd) (fun _ ↦ one_ne_zero) ?_
  ext k
  have hk := congrFun (hv k) 0
  rw [Matrix.mulVec, dotProduct] at hk ⊢
  refine Eq.trans ?_ hk
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.scaledVandermonde_apply, Function.comp_apply, one_mul]
  have hpow : ∀ m : ℕ,
      ((Matrix.of fun (_ : Fin N) (_ : Fin 1) ↦ (1 : ℝ))ᵀ * (-Matrix.diagonal d)ᵀ ^ m) 0 j =
        (-d j) ^ m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, Matrix.mul_one]
      rfl
    | succ m ihm =>
      rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
      have hrow : ∀ l : Fin N, (-Matrix.diagonal d)ᵀ l j = if l = j then -d j else 0 := by
        intro l
        rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.diagonal_apply]
        by_cases hlj : l = j
        · subst hlj
          simp
        · simp [hlj, Ne.symm hlj]
      simp only [hrow, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ihm,
        pow_succ]
  rw [hpow k]

/-- Kalman controllability of `(lorenzLtiA, lorenzLtiB)` via Vandermonde nondegeneracy on the
distinct eigenvalues `-8, -4, -2, -1`. -/
theorem isControllable_lorenzLti : lorenzLtiA.IsControllable lorenzLtiB := by
  refine isControllable_neg_diagonal_ones ![8, 4, 2, 1] fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Exact squared continuous-time LTI $H_2$ norm
`Dynamics.ltiH2NormSq lorenzLtiA lorenzLtiB = 15 / 16` for `A = -diag(8, 4, 2, 1)` and
`B = [1, 1, 1, 1]ᵀ`. -/
theorem ltiH2NormSq_lorenzLti :
    Dynamics.ltiH2NormSq lorenzLtiA lorenzLtiB = 15 / 16 := by
  rw [lorenzLtiA_def, Dynamics.ltiH2NormSq_neg_diagonal ![8, 4, 2, 1]
    (fun i ↦ by fin_cases i <;> norm_num)]
  simp [lorenzLtiB_def, Fin.sum_univ_four]
  norm_num

/-- Exact continuous-time LTI $H_2$ norm
`Dynamics.ltiH2Norm lorenzLtiA lorenzLtiB = Real.sqrt (15 / 16)`. -/
theorem ltiH2Norm_lorenzLti :
    Dynamics.ltiH2Norm lorenzLtiA lorenzLtiB = Real.sqrt (15 / 16) := by
  rw [Dynamics.ltiH2Norm_def, ltiH2NormSq_lorenzLti]

end LorenzSystemSetup

/-! ### 2. Two-Hidden-Layer Width-8 Wang–Manchester Observer Architecture -/

section LorenzObserverArchitecture

private noncomputable def halfEmbedMatrix (c d : ℕ) : Matrix (Fin c) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 / 2 : ℝ) else 0

private lemma sandwichLayer_eval_zero {c d : ℕ} (L : SandwichLayer c d) (hb : L.b = 0) :
    L.eval NeuralNetwork.relu 0 = 0 := by
  ext i
  rw [NeuralNetwork.SandwichLayer.eval_apply]
  have hb0 : L.b = fun _ ↦ 0 := hb
  have h0vec : (⇑(0 : EuclideanSpace ℝ (Fin c)) : Fin c → ℝ) = 0 := rfl
  simp only [h0vec, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, hb0, add_zero]
  have hrelu0 : NeuralNetwork.relu 0 = 0 := by simp [NeuralNetwork.relu_def]
  have hvec0 : (fun j : Fin d ↦ Real.exp (L.s j) * NeuralNetwork.relu 0) = 0 := by
    ext j
    simp [hrelu0]
  rw [hvec0, Matrix.mulVec_zero, Pi.zero_apply, mul_zero]
  rfl

private lemma halfSandwichLayer_eval_zero {c d : ℕ} (H : NeuralNetwork.HalfSandwichLayer c d)
    (γ : ℝ) (hb : H.b = 0) :
    H.eval γ 0 = 0 := by
  ext i
  rw [NeuralNetwork.HalfSandwichLayer.eval_apply]
  have hb0 : H.b i = 0 := congrFun hb i
  have h0vec : (⇑(0 : EuclideanSpace ℝ (Fin c)) : Fin c → ℝ) = 0 := rfl
  simp only [h0vec, Matrix.mulVec_zero, Pi.zero_apply, hb0, add_zero, mul_zero]
  rfl

/-- Explicit nontrivial 2-hidden-layer width-8 Wang–Manchester ReLU observer network
`lorenzObserverNet γ hγ : NeuralObserverNet 4 8 3` with certified global Lipschitz constant `γ ≥ 0`
and nonzero Cayley parameters `X = I` and `Y = (1/2) E` on every layer. -/
noncomputable def lorenzObserverNet (γ : ℝ) (hγ : 0 ≤ γ) : NeuralObserverNet 4 8 3 where
  layers :=
    NeuralNetwork.SandwichChain.cons
      ({ X := 1
         Y := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 / 2 : ℝ) else 0
         s := fun _ ↦ 0
         b := fun _ ↦ 0 } : SandwichLayer 4 8)
      (NeuralNetwork.SandwichChain.cons
        ({ X := 1
           Y := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 / 2 : ℝ) else 0
           s := fun _ ↦ 0
           b := fun _ ↦ 0 } : SandwichLayer 8 8)
        NeuralNetwork.SandwichChain.nil)
  outLayer :=
    ({ X := 1
       Y := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 / 2 : ℝ) else 0
       b := fun _ ↦ 0 } : NeuralNetwork.HalfSandwichLayer 8 3)
  lipBound := γ
  lipBound_nonneg := hγ

/-- Layer depth `3` (two hidden sandwich layers plus one half-sandwich readout layer) of
`lorenzObserverNet`. -/
theorem lorenzObserverNet_depth (γ : ℝ) (hγ : 0 ≤ γ) :
    (lorenzObserverNet γ hγ).depth = 3 := rfl

/-- Hidden layer dimensions `[8, 8]` of `lorenzObserverNet`. -/
theorem lorenzObserverNet_hiddenDims (γ : ℝ) (hγ : 0 ≤ γ) :
    (lorenzObserverNet γ hγ).hiddenDims = [8, 8] := rfl

/-- Exact total parameter count `292` of `lorenzObserverNet` (Section 4, line 303:
`(8^2 + 4*8 + 16) + (8^2 + 8*8 + 16) + (3^2 + 8*3 + 3) = 112 + 144 + 36 = 292`). -/
theorem lorenzObserverNet_paramCount (γ : ℝ) (hγ : 0 ≤ γ) :
    (lorenzObserverNet γ hγ).paramCount = 292 := by
  simp [lorenzObserverNet]

/-- Global `γ`-Lipschitz certificate for `evalNeuralObserver (lorenzObserverNet γ hγ)`. -/
theorem lipschitzWith_lorenzObserverNet (γ : ℝ) (hγ : 0 ≤ γ) :
    LipschitzWith ⟨γ, hγ⟩ (evalNeuralObserver (lorenzObserverNet γ hγ)) :=
  lipschitzWith_evalNeuralObserver (lorenzObserverNet γ hγ)

/-- Evaluating `evalNeuralObserver (lorenzObserverNet γ hγ)` at `0` yields `0`. -/
theorem evalNeuralObserver_lorenzObserverNet_zero (γ : ℝ) (hγ : 0 ≤ γ) :
    evalNeuralObserver (lorenzObserverNet γ hγ) 0 = 0 := by
  simp only [evalNeuralObserver_def, NeuralNetwork.WangManchesterNet.eval_def, smul_zero]
  have hchain : (lorenzObserverNet γ hγ).layers.eval NeuralNetwork.relu 0 = 0 := by
    simp only [lorenzObserverNet, NeuralNetwork.SandwichChain.eval_cons,
      NeuralNetwork.SandwichChain.eval_nil]
    rw [sandwichLayer_eval_zero _ rfl, sandwichLayer_eval_zero _ rfl]
  rw [hchain]
  exact halfSandwichLayer_eval_zero _ _ rfl

/-- Predicate asserting that every hidden sandwich layer in a `SandwichChain` has nonzero
Cayley parameters `X` and `Y`. -/
def sandwichChainNonzeroCayley : {c d : ℕ} → NeuralNetwork.SandwichChain c d → Prop
  | _, _, .nil => True
  | _, _, .cons L rest => L.X ≠ 0 ∧ L.Y ≠ 0 ∧ sandwichChainNonzeroCayley rest

/-- Non-degeneracy of the Cayley parameters `(X, Y)` on every hidden and output layer of
`lorenzObserverNet`. -/
theorem lorenzObserverNet_cayley_nontrivial (γ : ℝ) (hγ : 0 ≤ γ) :
    sandwichChainNonzeroCayley (lorenzObserverNet γ hγ).layers ∧
      (lorenzObserverNet γ hγ).outLayer.X ≠ 0 ∧
      (lorenzObserverNet γ hγ).outLayer.Y ≠ 0 := by
  refine ⟨⟨fun hX ↦ ?_, fun hY ↦ ?_, fun hX ↦ ?_, fun hY ↦ ?_, trivial⟩,
    fun hX ↦ ?_, fun hY ↦ ?_⟩
  · have h00 :
        ({ X := 1
           Y := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 / 2 : ℝ) else 0
           s := fun _ ↦ 0
           b := fun _ ↦ 0 } : SandwichLayer 4 8).X 0 0 = 0 := by rw [hX]; rfl
    change (1 : ℝ) = 0 at h00
    norm_num at h00
  · have h00 :
        ({ X := 1
           Y := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 / 2 : ℝ) else 0
           s := fun _ ↦ 0
           b := fun _ ↦ 0 } : SandwichLayer 4 8).Y 0 0 = 0 := by rw [hY]; rfl
    change (1 / 2 : ℝ) = 0 at h00
    norm_num at h00
  · have h00 :
        ({ X := 1
           Y := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 / 2 : ℝ) else 0
           s := fun _ ↦ 0
           b := fun _ ↦ 0 } : SandwichLayer 8 8).X 0 0 = 0 := by rw [hX]; rfl
    change (1 : ℝ) = 0 at h00
    norm_num at h00
  · have h00 :
        ({ X := 1
           Y := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (1 / 2 : ℝ) else 0
           s := fun _ ↦ 0
           b := fun _ ↦ 0 } : SandwichLayer 8 8).Y 0 0 = 0 := by rw [hY]; rfl
    change (1 / 2 : ℝ) = 0 at h00
    norm_num at h00
  · have h00 : (lorenzObserverNet γ hγ).outLayer.X 0 0 = 0 := by rw [hX]; rfl
    change (1 : ℝ) = 0 at h00
    norm_num at h00
  · have h00 : (lorenzObserverNet γ hγ).outLayer.Y 0 0 = 0 := by rw [hY]; rfl
    change (1 / 2 : ℝ) = 0 at h00
    norm_num at h00

/-- Noise-vs-Lipschitz trade-off bound (Section 4, Figs. 3–4): comparing two readout maps
`S₁, S₂` with certified Lipschitz bounds `0 ≤ γ₁ ≤ γ₂` and uniform clean approximation residuals
`δ₂ ≤ δ₁` on `𝒳`, both readouts obey `‖Sₖ z - x‖ ≤ γₖ * ‖z - T x‖ + δₖ`, with the looser bound
`γ₂` achieving a tighter upper bound at `z = T x` and whenever `(γ₂ - γ₁) * ‖z - T x‖ ≤ δ₁ - δ₂`,
and the tighter bound `γ₁` achieving a tighter upper bound whenever
`δ₁ - δ₂ ≤ (γ₂ - γ₁) * ‖z - T x‖`. -/
theorem observer_error_tradeoff_bound {n nz : ℕ} {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂)
    {S₁ S₂ : EuclideanSpace ℝ (Fin nz) → EuclideanSpace ℝ (Fin n)}
    (hS₁ : LipschitzWith ⟨γ₁, hγ₁⟩ S₁)
    (hS₂ : LipschitzWith ⟨γ₂, hγ₁.trans hγ₁₂⟩ S₂)
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin nz))
    (𝒳 : Set (EuclideanSpace ℝ (Fin n)))
    {δ₁ δ₂ : ℝ} (hδ₂₁ : δ₂ ≤ δ₁)
    (happrox₁ : ∀ x ∈ 𝒳, ‖S₁ (T x) - x‖ ≤ δ₁)
    (happrox₂ : ∀ x ∈ 𝒳, ‖S₂ (T x) - x‖ ≤ δ₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ 𝒳)
    (z : EuclideanSpace ℝ (Fin nz)) :
    ‖S₁ z - x‖ ≤ γ₁ * ‖z - T x‖ + δ₁ ∧
    ‖S₂ z - x‖ ≤ γ₂ * ‖z - T x‖ + δ₂ ∧
    (z = T x → γ₂ * ‖z - T x‖ + δ₂ ≤ γ₁ * ‖z - T x‖ + δ₁) ∧
    ((γ₂ - γ₁) * ‖z - T x‖ ≤ δ₁ - δ₂ →
      γ₂ * ‖z - T x‖ + δ₂ ≤ γ₁ * ‖z - T x‖ + δ₁) ∧
    (δ₁ - δ₂ ≤ (γ₂ - γ₁) * ‖z - T x‖ →
      γ₁ * ‖z - T x‖ + δ₁ ≤ γ₂ * ‖z - T x‖ + δ₂) := by
  have hb₁ : ‖S₁ z - x‖ ≤ γ₁ * ‖z - T x‖ + δ₁ := by
    have h1 := Dynamics.norm_stateEstimate_sub_le hS₁ T (fun _ ↦ x) (fun _ ↦ z) 0
    have h2 := happrox₁ x hx
    change ‖S₁ z - x‖ ≤ γ₁ * ‖z - T x‖ + ‖S₁ (T x) - x‖ at h1
    linarith
  have hb₂ : ‖S₂ z - x‖ ≤ γ₂ * ‖z - T x‖ + δ₂ := by
    have h1 := Dynamics.norm_stateEstimate_sub_le hS₂ T (fun _ ↦ x) (fun _ ↦ z) 0
    have h2 := happrox₂ x hx
    change ‖S₂ z - x‖ ≤ γ₂ * ‖z - T x‖ + ‖S₂ (T x) - x‖ at h1
    linarith
  refine ⟨hb₁, hb₂, ?_, fun hlow ↦ by linarith, fun hhigh ↦ by linarith⟩
  rintro rfl
  simp [hδ₂₁]

/-- Specialization of `observer_error_tradeoff_bound` to two 2-hidden-layer width-8 Lorenz
Wang–Manchester observer networks `lorenzObserverNet γ₁ hγ₁` and
`lorenzObserverNet γ₂ (hγ₁.trans hγ₁₂)`. -/
theorem lorenzObserverNet_tradeoff_bound {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂)
    (T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (𝒳 : Set (EuclideanSpace ℝ (Fin 3)))
    {δ₁ δ₂ : ℝ} (hδ₂₁ : δ₂ ≤ δ₁)
    (happrox₁ : ∀ x ∈ 𝒳, ‖evalNeuralObserver (lorenzObserverNet γ₁ hγ₁) (T x) - x‖ ≤ δ₁)
    (happrox₂ :
      ∀ x ∈ 𝒳, ‖evalNeuralObserver (lorenzObserverNet γ₂ (hγ₁.trans hγ₁₂)) (T x) - x‖ ≤ δ₂)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ 𝒳)
    (z : EuclideanSpace ℝ (Fin 4)) :
    ‖evalNeuralObserver (lorenzObserverNet γ₁ hγ₁) z - x‖ ≤ γ₁ * ‖z - T x‖ + δ₁ ∧
    ‖evalNeuralObserver (lorenzObserverNet γ₂ (hγ₁.trans hγ₁₂)) z - x‖ ≤
      γ₂ * ‖z - T x‖ + δ₂ ∧
    (z = T x → γ₂ * ‖z - T x‖ + δ₂ ≤ γ₁ * ‖z - T x‖ + δ₁) ∧
    ((γ₂ - γ₁) * ‖z - T x‖ ≤ δ₁ - δ₂ →
      γ₂ * ‖z - T x‖ + δ₂ ≤ γ₁ * ‖z - T x‖ + δ₁) ∧
    (δ₁ - δ₂ ≤ (γ₂ - γ₁) * ‖z - T x‖ →
      γ₁ * ‖z - T x‖ + δ₁ ≤ γ₂ * ‖z - T x‖ + δ₂) :=
  observer_error_tradeoff_bound hγ₁ hγ₁₂
    (lipschitzWith_lorenzObserverNet γ₁ hγ₁)
    (lipschitzWith_lorenzObserverNet γ₂ (hγ₁.trans hγ₁₂))
    T 𝒳 hδ₂₁ happrox₁ happrox₂ hx z

/-- Generalization-level noise-vs-Lipschitz trade-off (Section 4, Fig. 3): for `0 ≤ γ₁ ≤ γ₂`,
`generalizationExcess` increases monotonically with `γ`, so when baseline squared error improves
from `R₀₁` to `R₀₂ ≤ R₀₁`, the looser Lipschitz bound `γ₂` yields a smaller total generalization
bound at `σ = 0, ε = 0, α = 2` and whenever the excess gap is at most `R₀₁ - R₀₂`, while the
tighter Lipschitz bound `γ₁` yields a smaller total generalization bound once the excess gap
exceeds `R₀₁ - R₀₂`. -/
theorem generalization_noise_lipschitz_tradeoff
    {γ₁ γ₂ L_T D b₀ h σ α ε R₀₁ R₀₂ : ℝ} {m : ℕ}
    (hγ₁ : 0 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hLT : 0 ≤ L_T) (hD : 0 ≤ D)
    (hb₀ : 0 ≤ b₀) (hh : 0 ≤ h) (hσ : 0 ≤ σ) (hα : 0 < α) (hε : 0 ≤ ε)
    (hR : R₀₂ ≤ R₀₁) :
    generalizationExcess γ₁ L_T D b₀ h σ α ε m ≤
      generalizationExcess γ₂ L_T D b₀ h σ α ε m ∧
    (σ = 0 → ε = 0 → α = 2 →
      R₀₂ + generalizationExcess γ₂ L_T D b₀ h σ α ε m ≤
        R₀₁ + generalizationExcess γ₁ L_T D b₀ h σ α ε m) ∧
    (generalizationExcess γ₂ L_T D b₀ h σ α ε m -
        generalizationExcess γ₁ L_T D b₀ h σ α ε m ≤ R₀₁ - R₀₂ →
      R₀₂ + generalizationExcess γ₂ L_T D b₀ h σ α ε m ≤
        R₀₁ + generalizationExcess γ₁ L_T D b₀ h σ α ε m) ∧
    (R₀₁ - R₀₂ ≤
        generalizationExcess γ₂ L_T D b₀ h σ α ε m -
          generalizationExcess γ₁ L_T D b₀ h σ α ε m →
      R₀₁ + generalizationExcess γ₁ L_T D b₀ h σ α ε m ≤
        R₀₂ + generalizationExcess γ₂ L_T D b₀ h σ α ε m) := by
  have hmono := generalizationExcess_mono_lipschitz
    (L₁ := γ₁) (L₂ := γ₂) (L_T := L_T) (D := D) (b₀ := b₀) (h := h) (σ := σ) (α := α) (ε := ε)
    (m := m) hγ₁ hγ₁₂ hLT hD hb₀ hh hσ hα hε
  refine ⟨hmono, ?_, fun hlow ↦ by linarith, fun hhigh ↦ by linarith⟩
  rintro rfl rfl rfl
  simp [hR]

end LorenzObserverArchitecture

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

section JointNonVacuityWitness

private lemma transpose_mul_halfEmbedMatrix {c d : ℕ} (hcd : d ≤ c) :
    (halfEmbedMatrix c d)ᵀ * halfEmbedMatrix c d =
      Matrix.diagonal (fun _ : Fin d ↦ (1 / 4 : ℝ)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  let ki : Fin c := ⟨i.1, Nat.lt_of_lt_of_le i.2 hcd⟩
  rw [Finset.sum_eq_single ki]
  · simp only [Matrix.transpose_apply, halfEmbedMatrix, Matrix.of_apply, ki]
    by_cases hij : i = j
    · subst hij
      norm_num
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [hne, hij]
  · intro k _ hki
    have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hki (Fin.ext h)
    simp [halfEmbedMatrix, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ ki))

private lemma one_add_cayleyKernel_halfEmbed {c d : ℕ} (hcd : d ≤ c) :
    1 + NeuralNetwork.cayleyKernel (1 : Matrix (Fin d) (Fin d) ℝ) (halfEmbedMatrix c d) =
      Matrix.diagonal (fun _ : Fin d ↦ (5 / 4 : ℝ)) := by
  ext i j
  rw [Matrix.add_apply, NeuralNetwork.cayleyKernel_apply, transpose_mul_halfEmbedMatrix hcd]
  simp only [Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm]; norm_num

private lemma inv_one_add_cayleyKernel_halfEmbed {c d : ℕ} (hcd : d ≤ c) :
    (1 + NeuralNetwork.cayleyKernel (1 : Matrix (Fin d) (Fin d) ℝ) (halfEmbedMatrix c d))⁻¹ =
      Matrix.diagonal (fun _ : Fin d ↦ (4 / 5 : ℝ)) := by
  rw [one_add_cayleyKernel_halfEmbed hcd]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

private lemma cayleyTransformM_halfEmbed {c d : ℕ} (hcd : d ≤ c) :
    NeuralNetwork.cayleyTransformM (1 : Matrix (Fin d) (Fin d) ℝ) (halfEmbedMatrix c d) =
      Matrix.diagonal (fun _ : Fin d ↦ (3 / 5 : ℝ)) := by
  rw [NeuralNetwork.cayleyTransformM_def, inv_one_add_cayleyKernel_halfEmbed hcd]
  ext i j
  rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.sub_apply,
      NeuralNetwork.cayleyKernel_apply, Matrix.one_apply, transpose_mul_halfEmbedMatrix hcd]
    by_cases hij : i = j <;> simp [hij, Ne.symm]; norm_num
  · intro k _ hkj
    simp [Ne.symm hkj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j))

private lemma cayleyTransformN_halfEmbed_mulVec {c d : ℕ} (hcd : d ≤ c)
    (z : EuclideanSpace ℝ (Fin c)) (i : Fin d) :
    (NeuralNetwork.cayleyTransformN (1 : Matrix (Fin d) (Fin d) ℝ)
      (halfEmbedMatrix c d) *ᵥ ⇑z) i =
      (-4 / 5 : ℝ) * z ⟨i.1, Nat.lt_of_lt_of_le i.2 hcd⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let ki : Fin c := ⟨i.1, Nat.lt_of_lt_of_le i.2 hcd⟩
  rw [Finset.sum_eq_single ki]
  · rw [NeuralNetwork.cayleyTransformN_apply, inv_one_add_cayleyKernel_halfEmbed hcd,
      Matrix.mul_diagonal]
    simp only [halfEmbedMatrix, Matrix.of_apply, ki, ↓reduceIte]
    ring
  · intro k _ hki
    rw [NeuralNetwork.cayleyTransformN_apply, inv_one_add_cayleyKernel_halfEmbed hcd,
      Matrix.mul_diagonal]
    have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hki (Fin.ext h)
    simp [halfEmbedMatrix, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ ki))

private noncomputable def witnessNodes : Fin 5 → ℝ := ![3, 4, 5, 6, 7]

private noncomputable def witnessFilterA : Matrix (Fin 5) (Fin 5) ℝ :=
  -Matrix.diagonal witnessNodes

private def witnessFilterB : Matrix (Fin 5) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

private noncomputable def witnessKKLObserver : KKLObserverSystem 2 1 5 where
  stateMat := witnessFilterA
  inputMat := witnessFilterB
  hurwitz := Dynamics.isHurwitzStable_neg_diagonal witnessNodes fun i ↦ by
    fin_cases i <;> norm_num [witnessNodes]
  controllable := isControllable_neg_diagonal_ones witnessNodes fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [witnessNodes] at hij ⊢
  dim_ge := by norm_num

private theorem witnessKKLObserver_h2NormSq :
    witnessKKLObserver.h2NormSq = 153 / 280 := by
  rw [KKLObserverSystem.h2NormSq_def]
  dsimp [witnessKKLObserver, witnessFilterA]
  rw [Dynamics.ltiH2NormSq_neg_diagonal witnessNodes
    (fun i ↦ by fin_cases i <;> norm_num [witnessNodes])]
  simp [witnessFilterB, witnessNodes, Fin.sum_univ_five]
  norm_num

private noncomputable def witnessPlantField (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-x 0, -2 * x 1 + x 0 ^ 2]

private noncomputable def witnessPlantOutput (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm ![x 0 + x 1]

private noncomputable def witnessPlantSystem : ScalarAutonomousSystem 2 where
  domain := Metric.closedBall 0 1
  drift := witnessPlantField
  output := witnessPlantOutput

private noncomputable def witnessImmersion (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 5) :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm fun i ↦
    (1 / (witnessNodes i - 1)) * x 0 + (1 / (witnessNodes i - 2)) * x 1 -
      (1 / (witnessNodes i - 2) ^ 2) * x 0 ^ 2

private noncomputable def witnessImmersionFDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  { toFun := fun v ↦ (EuclideanSpace.equiv (Fin 5) ℝ).symm fun i ↦
      (1 / (witnessNodes i - 1) - 2 / (witnessNodes i - 2) ^ 2 * x 0) * v 0 +
        (1 / (witnessNodes i - 2)) * v 1
    map_add' := fun u v ↦ by
      ext i
      simp only [PiLp.add_apply, PiLp.continuousLinearEquiv_symm_apply]
      ring
    map_smul' := fun c u ↦ by
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.continuousLinearEquiv_symm_apply,
        RingHom.id_apply]
      ring
    cont := by
      refine (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
      exact ((continuous_const.mul (EuclideanSpace.proj 0).continuous).add
        (continuous_const.mul (EuclideanSpace.proj 1).continuous)) }

private theorem hasFDerivAt_witnessImmersion (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt witnessImmersion (witnessImmersionFDeriv x) x := by
  have hcoord : ∀ i : Fin 5,
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (1 / (witnessNodes i - 1)) * y 0 + (1 / (witnessNodes i - 2)) * y 1 -
            (1 / (witnessNodes i - 2) ^ 2) * y 0 ^ 2)
        ((1 / (witnessNodes i - 1) - 2 / (witnessNodes i - 2) ^ 2 * x 0) •
          (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          (1 / (witnessNodes i - 2)) •
          (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    intro i
    have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have h1 := hp0.const_mul (1 / (witnessNodes i - 1))
    have h2 := hp1.const_mul (1 / (witnessNodes i - 2))
    have h3 := (hp0.pow 2).const_mul (1 / (witnessNodes i - 2) ^ 2)
    refine ((h1.add h2).sub h3).congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
    ring
  have hpi := hasFDerivAt_pi.mpr hcoord
  have hcomp := (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  simp [witnessImmersionFDeriv]

private theorem solvesPDE_witnessImmersion :
    witnessKKLObserver.SolvesPDE witnessPlantSystem witnessImmersion := by
  rw [KKLObserverSystem.solvesPDE_iff, Dynamics.isKKLImmersion_iff]
  refine ⟨fun x _ ↦ (hasFDerivAt_witnessImmersion x).differentiableAt.differentiableWithinAt,
    fun x _ ↦ ?_⟩
  rw [(hasFDerivAt_witnessImmersion x).fderiv]
  ext i
  have hAx : (witnessFilterA *ᵥ (witnessImmersion x).ofLp) i =
      -witnessNodes i * witnessImmersion x i := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [witnessFilterA]
    · intro j _ hji
      simp [witnessFilterA, Ne.symm hji]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i))
  have hBx : (witnessFilterB *ᵥ (witnessPlantOutput x).ofLp) i = x 0 + x 1 := by
    simp [witnessFilterB, witnessPlantOutput, Matrix.mulVec, dotProduct]
  have hd1 : witnessNodes i - 1 ≠ 0 := by fin_cases i <;> norm_num [witnessNodes]
  have hd2 : witnessNodes i - 2 ≠ 0 := by fin_cases i <;> norm_num [witnessNodes]
  change (witnessImmersionFDeriv x (witnessPlantField x)) i =
    (witnessKKLObserver.stateMat *ᵥ (witnessImmersion x).ofLp +
      witnessKKLObserver.inputMat *ᵥ (witnessPlantOutput x).ofLp) i
  rw [Pi.add_apply]
  change (witnessImmersionFDeriv x (witnessPlantField x)) i =
    (witnessFilterA *ᵥ (witnessImmersion x).ofLp) i +
      (witnessFilterB *ᵥ (witnessPlantOutput x).ofLp) i
  rw [hAx, hBx]
  simp only [witnessImmersionFDeriv, witnessImmersion, witnessPlantField,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

private theorem witnessImmersion_zero : witnessImmersion 0 = 0 := by
  ext i
  simp [witnessImmersion]

private theorem lipschitzOnWith_witnessImmersion :
    LipschitzOnWith 12 witnessImmersion (Metric.closedBall 0 1) := by
  refine (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ (hasFDerivAt_witnessImmersion x).differentiableAt) fun x hx ↦ ?_
  rw [(hasFDerivAt_witnessImmersion x).fderiv]
  change ‖witnessImmersionFDeriv x‖ ≤ (12 : ℝ)
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hx_norm : ‖x‖ ≤ 1 := by simpa [dist_eq_norm] using mem_closedBall_zero_iff.mp hx
  have hx0 : |x 0| ≤ 1 := (PiLp.norm_apply_le x 0).trans hx_norm
  have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := PiLp.norm_apply_le v 1
  have hterm : ∀ i : Fin 5, ((witnessImmersionFDeriv x v) i) ^ 2 ≤ 16 * ‖v‖ ^ 2 := by
    intro i
    have hc1 : |1 / (witnessNodes i - 1)| ≤ (1 / 2 : ℝ) := by
      fin_cases i <;> norm_num [witnessNodes]
    have hc2 : |1 / (witnessNodes i - 2)| ≤ (1 : ℝ) := by
      fin_cases i <;> norm_num [witnessNodes]
    have hc3 : |2 / (witnessNodes i - 2) ^ 2| ≤ (2 : ℝ) := by
      fin_cases i <;> norm_num [witnessNodes]
    have habs : |(witnessImmersionFDeriv x v) i| ≤ 4 * ‖v‖ := by
      change |(1 / (witnessNodes i - 1) - 2 / (witnessNodes i - 2) ^ 2 * x 0) * v 0 +
        (1 / (witnessNodes i - 2)) * v 1| ≤ 4 * ‖v‖
      calc
        |(1 / (witnessNodes i - 1) - 2 / (witnessNodes i - 2) ^ 2 * x 0) * v 0 +
            (1 / (witnessNodes i - 2)) * v 1|
          ≤ |(1 / (witnessNodes i - 1) - 2 / (witnessNodes i - 2) ^ 2 * x 0) * v 0| +
              |(1 / (witnessNodes i - 2)) * v 1| := abs_add_le _ _
        _ = |1 / (witnessNodes i - 1) - 2 / (witnessNodes i - 2) ^ 2 * x 0| * |v 0| +
              |1 / (witnessNodes i - 2)| * |v 1| := by rw [abs_mul, abs_mul]
        _ ≤ (|1 / (witnessNodes i - 1)| + |2 / (witnessNodes i - 2) ^ 2| * |x 0|) * |v 0| +
              |1 / (witnessNodes i - 2)| * |v 1| := by
            gcongr
            exact (abs_sub _ _).trans (by rw [abs_mul])
        _ ≤ (1 / 2 + 2 * 1) * ‖v‖ + 1 * ‖v‖ := by gcongr
        _ ≤ 4 * ‖v‖ := by linarith [norm_nonneg v]
    calc
      ((witnessImmersionFDeriv x v) i) ^ 2
          = |(witnessImmersionFDeriv x v) i| ^ 2 := (sq_abs _).symm
      _ ≤ (4 * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 16 * ‖v‖ ^ 2 := by ring
  calc
    ∑ i : Fin 5, ((witnessImmersionFDeriv x v) i) ^ 2
        ≤ ∑ _i : Fin 5, (16 * ‖v‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 80 * ‖v‖ ^ 2 := by simp; ring
    _ ≤ (12 * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖v‖]

private noncomputable def witnessReadoutNet : NeuralObserverNet 5 4 2 where
  layers :=
    NeuralNetwork.SandwichChain.cons
      ⟨1, halfEmbedMatrix 5 4, fun _ ↦ 0, fun _ ↦ 0⟩
      NeuralNetwork.SandwichChain.nil
  outLayer := ⟨1, halfEmbedMatrix 4 2, fun _ ↦ 0⟩
  lipBound := 2
  lipBound_nonneg := by norm_num

private theorem evalNeuralObserver_witnessReadoutNet_of_nonneg
    {z : EuclideanSpace ℝ (Fin 5)} (hz : ∀ k : Fin 5, 0 ≤ z k) :
    evalNeuralObserver witnessReadoutNet z = 0 := by
  rw [evalNeuralObserver_def, NeuralNetwork.WangManchesterNet.eval_def]
  let z' : EuclideanSpace ℝ (Fin 5) := Real.sqrt witnessReadoutNet.lipBound • z
  have hz' : ∀ k : Fin 5, 0 ≤ z' k := fun k ↦
    mul_nonneg (Real.sqrt_nonneg _) (hz k)
  let L₁ : SandwichLayer 5 4 := ⟨1, halfEmbedMatrix 5 4, fun _ ↦ 0, fun _ ↦ 0⟩
  have hL₁ : L₁.eval NeuralNetwork.relu z' = 0 := by
    ext i
    rw [NeuralNetwork.SandwichLayer.eval_apply]
    have hvec : (fun j : Fin 4 ↦ Real.exp (L₁.s j) * NeuralNetwork.relu
        (√2 * Real.exp (-L₁.s j) * (NeuralNetwork.cayleyTransformN L₁.X L₁.Y *ᵥ ⇑z') j +
          L₁.b j)) = 0 := by
      ext j
      have hN : (NeuralNetwork.cayleyTransformN L₁.X L₁.Y *ᵥ ⇑z') j =
          (-4 / 5 : ℝ) * z' ⟨j.1, by omega⟩ :=
        cayleyTransformN_halfEmbed_mulVec (by omega) z' j
      have harg : √2 * Real.exp (-L₁.s j) *
          (NeuralNetwork.cayleyTransformN L₁.X L₁.Y *ᵥ ⇑z') j + L₁.b j ≤ 0 := by
        rw [hN]
        have hs0 : L₁.s j = 0 := rfl
        have hb0 : L₁.b j = 0 := rfl
        rw [hs0, hb0, neg_zero, Real.exp_zero, mul_one, add_zero]
        have hzk : 0 ≤ z' ⟨j.1, by omega⟩ := hz' ⟨j.1, by omega⟩
        have hsqrt : 0 ≤ (√2 : ℝ) := Real.sqrt_nonneg 2
        nlinarith
      have hrelu : NeuralNetwork.relu (√2 * Real.exp (-L₁.s j) *
          (NeuralNetwork.cayleyTransformN L₁.X L₁.Y *ᵥ ⇑z') j + L₁.b j) = 0 := by
        rw [NeuralNetwork.relu_def]
        exact max_eq_right harg
      simp [hrelu]
    rw [hvec, Matrix.mulVec_zero, Pi.zero_apply, mul_zero]
    rfl
  have hchain : witnessReadoutNet.layers.eval NeuralNetwork.relu z' = 0 := by
    simp [witnessReadoutNet, L₁, hL₁]
  rw [hchain]
  exact halfSandwichLayer_eval_zero _ _ rfl

private theorem evalNeuralObserver_witnessReadoutNet_nontrivial :
    ∃ z : EuclideanSpace ℝ (Fin 5), evalNeuralObserver witnessReadoutNet z ≠ 0 := by
  let z : EuclideanSpace ℝ (Fin 5) := (EuclideanSpace.equiv (Fin 5) ℝ).symm ![-1, 0, 0, 0, 0]
  refine ⟨z, fun h0 ↦ ?_⟩
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  rw [PiLp.zero_apply, evalNeuralObserver_def, NeuralNetwork.WangManchesterNet.eval_def] at hcoord
  let z' : EuclideanSpace ℝ (Fin 5) := Real.sqrt witnessReadoutNet.lipBound • z
  have hz' : z' = (EuclideanSpace.equiv (Fin 5) ℝ).symm ![-√2, 0, 0, 0, 0] := by
    ext k
    have hlip : witnessReadoutNet.lipBound = 2 := rfl
    fin_cases k <;> simp [z', z, hlip]
  let L₁ : SandwichLayer 5 4 := ⟨1, halfEmbedMatrix 5 4, fun _ ↦ 0, fun _ ↦ 0⟩
  have hL₁_eval : L₁.eval NeuralNetwork.relu z' =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![24 * √2 / 25, 0, 0, 0] := by
    ext i
    rw [NeuralNetwork.SandwichLayer.eval_apply]
    have hM := cayleyTransformM_halfEmbed (c := 5) (d := 4) (by omega)
    change √2 * ((NeuralNetwork.cayleyTransformM L₁.X L₁.Y)ᵀ *ᵥ
      (fun j : Fin 4 ↦ Real.exp (L₁.s j) * NeuralNetwork.relu
        (√2 * Real.exp (-L₁.s j) * (NeuralNetwork.cayleyTransformN L₁.X L₁.Y *ᵥ ⇑z') j +
          L₁.b j))) i = ![24 * √2 / 25, 0, 0, 0] i
    have hM_eq : (NeuralNetwork.cayleyTransformM L₁.X L₁.Y)ᵀ =
        Matrix.diagonal (fun _ : Fin 4 ↦ (3 / 5 : ℝ)) := by
      change (NeuralNetwork.cayleyTransformM 1 (halfEmbedMatrix 5 4))ᵀ = _
      rw [hM, Matrix.diagonal_transpose]
    rw [hM_eq, Matrix.mulVec_diagonal]
    have hvec : ∀ j : Fin 4, Real.exp (L₁.s j) * NeuralNetwork.relu
        (√2 * Real.exp (-L₁.s j) * (NeuralNetwork.cayleyTransformN L₁.X L₁.Y *ᵥ ⇑z') j +
          L₁.b j) = ![8 / 5, 0, 0, 0] j := by
      intro j
      have hN : (NeuralNetwork.cayleyTransformN L₁.X L₁.Y *ᵥ ⇑z') j =
          (-4 / 5 : ℝ) * z' ⟨j.1, by omega⟩ :=
        cayleyTransformN_halfEmbed_mulVec (by omega) z' j
      have hs0 : L₁.s j = 0 := rfl
      have hb0 : L₁.b j = 0 := rfl
      rw [hN, hs0, hb0, neg_zero, Real.exp_zero, one_mul, mul_one, add_zero]
      fin_cases j <;> dsimp only
      · simp only [hz', Fin.zero_eta, Fin.isValue, PiLp.continuousLinearEquiv_symm_apply,
          Matrix.cons_val_zero, NeuralNetwork.relu_def]
        have hpos : (0 : ℝ) ≤ √2 * ((-4 / 5 : ℝ) * -√2) := by nlinarith [Real.sqrt_nonneg 2]
        rw [max_eq_left hpos]
        calc
          √2 * ((-4 / 5 : ℝ) * -√2) = (4 / 5 : ℝ) * (√2 * √2) := by ring
          _ = (4 / 5 : ℝ) * 2 := by rw [Real.mul_self_sqrt (by norm_num)]
          _ = 8 / 5 := by norm_num
      · simp [hz', NeuralNetwork.relu_def]
      · simp [hz', NeuralNetwork.relu_def]
      · simp [hz', NeuralNetwork.relu_def]
    rw [hvec i]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      ring
    · simp
    · simp
    · simp
  have hchain : witnessReadoutNet.layers.eval NeuralNetwork.relu z' =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![24 * √2 / 25, 0, 0, 0] := by
    simpa [witnessReadoutNet, L₁] using hL₁_eval
  rw [hchain] at hcoord
  rw [NeuralNetwork.HalfSandwichLayer.eval_apply] at hcoord
  have hN_out :
      (NeuralNetwork.cayleyTransformN witnessReadoutNet.outLayer.X
        witnessReadoutNet.outLayer.Y *ᵥ
        ⇑((EuclideanSpace.equiv (Fin 4) ℝ).symm ![24 * √2 / 25, 0, 0, 0])) 0 =
        (-4 / 5 : ℝ) * (24 * √2 / 25 : ℝ) := by
    have h := cayleyTransformN_halfEmbed_mulVec (c := 4) (d := 2) (by omega)
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm ![24 * √2 / 25, 0, 0, 0]) 0
    simpa [witnessReadoutNet] using h
  have hlip : witnessReadoutNet.lipBound = 2 := rfl
  have hbout : witnessReadoutNet.outLayer.b 0 = 0 := rfl
  rw [hN_out, hlip, hbout, add_zero] at hcoord
  have hcoord' : (-96 / 125 : ℝ) * (√2 * √2) = 0 := by linarith
  rw [Real.mul_self_sqrt (by norm_num)] at hcoord'
  norm_num at hcoord'

private noncomputable def witnessBaseMeasure : Measure (Bool × Bool) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Bool × Bool))

private theorem isProbabilityMeasure_witnessBaseMeasure :
    IsProbabilityMeasure witnessBaseMeasure := by
  refine ⟨?_⟩
  simp only [witnessBaseMeasure, Measure.uniformOfFinset_apply, Set.mem_univ,
    Finset.filter_true, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.reduceMul,
    Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)

private noncomputable def witnessMeasure : Measure (Fin 2 → Bool × Bool) :=
  Measure.pi fun _ : Fin 2 ↦ witnessBaseMeasure

private theorem isProbabilityMeasure_witnessMeasure :
    IsProbabilityMeasure witnessMeasure :=
  @Measure.pi.instIsProbabilityMeasure (Fin 2) (fun _ ↦ Bool × Bool) _ (fun _ ↦ inferInstance)
    (fun _ ↦ witnessBaseMeasure) (fun _ ↦ isProbabilityMeasure_witnessBaseMeasure)

private noncomputable def witnessStateZero : EuclideanSpace ℝ (Fin 2) := 0

private noncomputable def witnessStateOne : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1 / 2]

private noncomputable def witnessStateRV (i : Fin 2) (ω : Fin 2 → Bool × Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  if (ω i).1 then witnessStateOne else witnessStateZero

private noncomputable def witnessNoiseUnit : EuclideanSpace ℝ (Fin 5) :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm ![1 / 4, 0, 0, 0, 0]

private noncomputable def witnessNoiseRV (i : Fin 2) (ω : Fin 2 → Bool × Bool) :
    EuclideanSpace ℝ (Fin 5) :=
  if (ω i).2 then witnessNoiseUnit else -witnessNoiseUnit

private noncomputable def witnessTransientRV (_ : Fin 2) (_ : Fin 2 → Bool × Bool) :
    EuclideanSpace ℝ (Fin 5) :=
  (EuclideanSpace.equiv (Fin 5) ℝ).symm ![1 / 8, 0, 0, 0, 0]

private def piFinTwoProdEquiv :
    (Fin 2 → Bool × Bool) ≃ (Bool × Bool) × (Bool × Bool) where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    cases p
    rfl

private lemma integral_witnessMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : (Fin 2 → Bool × Bool) → E) :
    ∫ ω, f ω ∂witnessMeasure =
      ∑ a : Bool × Bool, ∑ b : Bool × Bool, (1 / 16 : ℝ) • f ![a, b] := by
  have hprob0 := isProbabilityMeasure_witnessBaseMeasure
  have hprob := isProbabilityMeasure_witnessMeasure
  rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite)]
  have hmeas : ∀ ω : Fin 2 → Bool × Bool, witnessMeasure.real {ω} = (1 / 16 : ℝ) := by
    intro ω
    have hsing : ({ω} : Set (Fin 2 → Bool × Bool)) = Set.pi Set.univ (fun i ↦ {ω i}) := by
      ext g
      simp [funext_iff]
    rw [MeasureTheory.measureReal_def, witnessMeasure, hsing, Measure.pi_pi]
    simp [witnessBaseMeasure, Measure.uniformOfFinset_apply_singleton]
    norm_num
  simp_rw [hmeas]
  rw [Fintype.sum_equiv piFinTwoProdEquiv _
    (fun p ↦ (1 / 16 : ℝ) • f ![p.1, p.2]) (fun ω ↦ by
      have heq : ![ω 0, ω 1] = ω := by
        funext i
        fin_cases i <;> rfl
      simp [piFinTwoProdEquiv, heq])]
  exact Fintype.sum_prod_type _

private lemma norm_witnessStateOne : ‖witnessStateOne‖ = 1 / 2 := by
  have hsq : ‖witnessStateOne‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [witnessStateOne]
  simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using congrArg Real.sqrt hsq

private lemma norm_witnessNoiseUnit : ‖witnessNoiseUnit‖ = 1 / 4 := by
  have hsq : ‖witnessNoiseUnit‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five]
    simp [witnessNoiseUnit]
  simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)] using congrArg Real.sqrt hsq

private lemma norm_witnessTransientRV (i : Fin 2) (ω : Fin 2 → Bool × Bool) :
    ‖witnessTransientRV i ω‖ = 1 / 8 := by
  have hsq : ‖witnessTransientRV i ω‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five]
    simp [witnessTransientRV]
  simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)] using congrArg Real.sqrt hsq

private lemma evalReadout_immersion_stateZero :
    evalNeuralObserver witnessReadoutNet (witnessImmersion witnessStateZero) = 0 := by
  have hzero : witnessStateZero = 0 := rfl
  rw [hzero, witnessImmersion_zero]
  exact evalNeuralObserver_witnessReadoutNet_of_nonneg fun _ ↦ le_rfl

private lemma evalReadout_immersion_stateOne :
    evalNeuralObserver witnessReadoutNet (witnessImmersion witnessStateOne) = 0 := by
  refine evalNeuralObserver_witnessReadoutNet_of_nonneg fun k ↦ ?_
  have hkpos : 0 < witnessNodes k - 2 := by fin_cases k <;> norm_num [witnessNodes]
  have hx0 : witnessStateOne 0 = 0 := rfl
  have hx1 : witnessStateOne 1 = 1 / 2 := rfl
  change (1 / (witnessNodes k - 1)) * witnessStateOne 0 +
      (1 / (witnessNodes k - 2)) * witnessStateOne 1 -
      (1 / (witnessNodes k - 2) ^ 2) * witnessStateOne 0 ^ 2 ≥ 0
  rw [hx0, hx1]
  simp only [mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero,
    zero_add]
  positivity

private lemma integral_witnessNoiseRV_eq_zero (i : Fin 2) :
    ∫ ω, witnessNoiseRV i ω ∂witnessMeasure = 0 := by
  rw [integral_witnessMeasure]
  fin_cases i <;> simp [witnessNoiseRV, Fintype.sum_prod_type]
  abel

private lemma integral_mean_sq_witnessNoiseRV :
    ∫ ω, (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖witnessNoiseRV i ω‖ ^ 2 ∂witnessMeasure = 1 / 16 := by
  have hprob := isProbabilityMeasure_witnessMeasure
  have hconst : (fun ω : Fin 2 → Bool × Bool ↦
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖witnessNoiseRV i ω‖ ^ 2) = fun _ ↦ (1 / 16 : ℝ) := by
    ext ω
    have hnorm : ∀ i : Fin 2, ‖witnessNoiseRV i ω‖ ^ 2 = (1 / 16 : ℝ) := by
      intro i
      dsimp [witnessNoiseRV]
      split_ifs <;> simp [norm_witnessNoiseUnit] <;> norm_num
    simp [hnorm]
  rw [hconst, MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul]

private lemma generalizationLoss_witness (i : Fin 2) :
    generalizationLoss witnessMeasure (evalNeuralObserver witnessReadoutNet)
      witnessImmersion (witnessStateRV i) = 1 / 8 := by
  rw [generalizationLoss_def, integral_witnessMeasure]
  have hpoint : ∀ ω : Fin 2 → Bool × Bool,
      ‖witnessStateRV i ω -
        evalNeuralObserver witnessReadoutNet (witnessImmersion (witnessStateRV i ω))‖ ^ 2 =
        if (ω i).1 then (1 / 4 : ℝ) else 0 := by
    intro ω
    simp only [witnessStateRV]
    split_ifs
    · rw [evalReadout_immersion_stateOne, sub_zero, norm_witnessStateOne]
      norm_num
    · rw [evalReadout_immersion_stateZero, sub_zero]
      simp [witnessStateZero]
  simp_rw [hpoint]
  fin_cases i <;>
    simp [Fintype.sum_prod_type] <;>
    norm_num

/-- **Joint Intended-Domain Non-Vacuity Theorem**: simultaneously instantiates
`KKLObserverSystem 2 1 5` (`nz = 5 ≥ 2 * 2 + 1`, `h2NormSq = 153 / 280 > 0`), a nonlinear
quadratic autonomous system on `𝒳 = Metric.closedBall 0 1` (`0 ∈ 𝒳`, radius `D = 1 > 0`),
an exact nonlinear polynomial KKL immersion `T` solving `obs.SolvesPDE sys T` with `T 0 = 0` and
`LipschitzOnWith L_T T 𝒳` (`L_T = 12 > 0`), a nontrivial 2-layer Wang–Manchester ReLU readout
network `net : NeuralObserverNet 5 4 2` (`net.lipBound = 2 > 0`, nonzero Cayley parameters,
non-constant evaluation, `evalNeuralObserver net (T 0) = 0`), and a non-degenerate product
probability space with non-constant i.i.d. bounded states `X`, nonzero mean-zero stochastic
observer noise `V` (`0 < 𝔼[mean ‖V‖²] ≤ obs.h2Norm ^ 2 * σ ^ 2`), nonzero transient decay error
`V'` (`‖V' i ω‖ ≤ ε` with `ε = 1 / 8 > 0`), strictly positive generalization loss (`1 / 8 > 0`),
and the full high-probability generalization bound of
`wangManchester_kkl_ltiH2_generalization_loss_bound`. -/
theorem exists_nondegenerate_kkl_generalization_witness :
    ∃ (obs : KKLObserverSystem 2 1 5)
      (sys : ScalarAutonomousSystem 2)
      (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 5))
      (L_T : ℝ≥0)
      (net : NeuralObserverNet 5 4 2)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2))
      (V V' : Fin 2 → Ω → EuclideanSpace ℝ (Fin 5))
      (ε σ α : ℝ),
      sys.domain = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ sys.domain ∧
      obs.h2NormSq = 153 / 280 ∧
      0 < obs.h2NormSq ∧
      obs.SolvesPDE sys T ∧
      T 0 = 0 ∧
      (0 : ℝ) < L_T ∧
      LipschitzOnWith L_T T sys.domain ∧
      net.lipBound = 2 ∧
      sandwichChainNonzeroCayley net.layers ∧
      net.outLayer.X ≠ 0 ∧
      net.outLayer.Y ≠ 0 ∧
      evalNeuralObserver net (T 0) = 0 ∧
      (∃ z : EuclideanSpace ℝ (Fin 5), evalNeuralObserver net z ≠ 0) ∧
      (∃ ω₁ ω₂ : Ω, X 0 ω₁ ≠ X 0 ω₂) ∧
      ProbabilityTheory.iIndepFun X μ ∧
      (∀ i : Fin 2, Measurable (X i)) ∧
      (∀ i : Fin 2, ∀ᵐ ω ∂μ, X i ω ∈ sys.domain) ∧
      (∀ i : Fin 2, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ 1) ∧
      (∀ i : Fin 2, ∫ ω, V i ω ∂μ = 0) ∧
      MeasureTheory.Integrable (fun ω ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖V i ω‖ ^ 2) μ ∧
      0 < ∫ ω, (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖V i ω‖ ^ 2 ∂μ ∧
      ∫ ω, (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖V i ω‖ ^ 2 ∂μ ≤ obs.h2Norm ^ 2 * σ ^ 2 ∧
      0 < ε ∧
      (∀ i : Fin 2, ∀ ω : Ω, ‖V' i ω‖ ≤ ε) ∧
      (∃ (i : Fin 2) (ω : Ω), V' i ω ≠ 0) ∧
      0 < α ∧ α ≤ 1 ∧
      0 < generalizationLoss μ (evalNeuralObserver net) T (X 0) ∧
      1 - α ≤ μ.real {ω |
        generalizationLoss μ (evalNeuralObserver net) T (X 0) ≤
          empiricalLoss 2 (evalNeuralObserver net)
            (fun i ↦ X i ω) (fun i ↦ T (X i ω) + V i ω + V' i ω) +
          generalizationExcess net.lipBound L_T 1 0 obs.h2Norm σ α ε 2} := by
  have hprob0 := isProbabilityMeasure_witnessBaseMeasure
  have hprob := isProbabilityMeasure_witnessMeasure
  refine ⟨witnessKKLObserver, witnessPlantSystem, witnessImmersion, 12, witnessReadoutNet,
    Fin 2 → Bool × Bool, inferInstance, witnessMeasure, hprob,
    witnessStateRV, witnessNoiseRV, witnessTransientRV, 1 / 8, 1, 1 / 10, ?_⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ witnessPlantSystem.domain :=
    Metric.mem_closedBall_self zero_le_one
  have hh2_pos : (0 : ℝ) < witnessKKLObserver.h2NormSq := by
    rw [witnessKKLObserver_h2NormSq]
    norm_num
  have hnet_XY : sandwichChainNonzeroCayley witnessReadoutNet.layers ∧
      witnessReadoutNet.outLayer.X ≠ 0 ∧ witnessReadoutNet.outLayer.Y ≠ 0 := by
    refine ⟨⟨fun hX ↦ ?_, fun hY ↦ ?_, trivial⟩, fun hX ↦ ?_, fun hY ↦ ?_⟩
    · have h00 :
          ({ X := 1, Y := halfEmbedMatrix 5 4, s := fun _ ↦ 0, b := fun _ ↦ 0 } :
            SandwichLayer 5 4).X 0 0 = 0 := by rw [hX]; rfl
      change (1 : ℝ) = 0 at h00
      norm_num at h00
    · have h00 :
          ({ X := 1, Y := halfEmbedMatrix 5 4, s := fun _ ↦ 0, b := fun _ ↦ 0 } :
            SandwichLayer 5 4).Y 0 0 = 0 := by rw [hY]; rfl
      change (1 / 2 : ℝ) = 0 at h00
      norm_num at h00
    · have h00 : witnessReadoutNet.outLayer.X 0 0 = 0 := by rw [hX]; rfl
      change (1 : ℝ) = 0 at h00
      norm_num at h00
    · have h00 : witnessReadoutNet.outLayer.Y 0 0 = 0 := by rw [hY]; rfl
      change (1 / 2 : ℝ) = 0 at h00
      norm_num at h00
  have hnet_T0 : evalNeuralObserver witnessReadoutNet (witnessImmersion 0) = 0 := by
    rw [witnessImmersion_zero]
    exact evalNeuralObserver_witnessReadoutNet_of_nonneg fun _ ↦ le_rfl
  have hX_nonconst : ∃ ω₁ ω₂ : Fin 2 → Bool × Bool,
      witnessStateRV 0 ω₁ ≠ witnessStateRV 0 ω₂ := by
    refine ⟨fun _ ↦ (true, true), fun _ ↦ (false, true), fun heq ↦ ?_⟩
    have hnorm : ‖witnessStateOne‖ = ‖witnessStateZero‖ := by
      simpa [witnessStateRV] using congrArg norm heq
    rw [norm_witnessStateOne] at hnorm
    have h0 : ‖witnessStateZero‖ = 0 := norm_zero
    linarith
  have hX_indep : ProbabilityTheory.iIndepFun witnessStateRV witnessMeasure := by
    let g : Fin 2 → (Bool × Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun _ b ↦ if b.1 then witnessStateOne else witnessStateZero
    have hind : ProbabilityTheory.iIndepFun (fun i ω ↦ g i (ω i)) witnessMeasure :=
      @ProbabilityTheory.iIndepFun_pi (Fin 2) _ (fun _ ↦ Bool × Bool)
        _ (fun _ ↦ witnessBaseMeasure) (fun _ ↦ isProbabilityMeasure_witnessBaseMeasure)
        (fun _ ↦ EuclideanSpace ℝ (Fin 2)) _ g
        (fun _ ↦ Measurable.of_discrete.aemeasurable)
    exact hind
  have hX_meas : ∀ i : Fin 2, Measurable (witnessStateRV i) :=
    fun _ ↦ Measurable.of_discrete
  have hX_bound : ∀ i : Fin 2, ∀ᵐ ω ∂witnessMeasure, ‖witnessStateRV i ω‖ ≤ 1 := by
    intro i
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp [witnessStateRV]
    split_ifs
    · rw [norm_witnessStateOne]
      norm_num
    · simp [witnessStateZero]
  have hX_mem : ∀ i : Fin 2, ∀ᵐ ω ∂witnessMeasure,
      witnessStateRV i ω ∈ witnessPlantSystem.domain := by
    intro i
    filter_upwards [hX_bound i] with ω hω
    simpa [witnessPlantSystem, dist_eq_norm] using hω
  have hX_exp : ∀ i : Fin 2,
      ∫ ω, ‖witnessStateRV i ω -
        witnessReadoutNet.eval NeuralNetwork.relu (witnessImmersion (witnessStateRV i ω))‖ ^ 2
        ∂witnessMeasure =
        generalizationLoss witnessMeasure (evalNeuralObserver witnessReadoutNet)
          witnessImmersion (witnessStateRV 0) := by
    intro i
    change generalizationLoss witnessMeasure (evalNeuralObserver witnessReadoutNet)
      witnessImmersion (witnessStateRV i) =
      generalizationLoss witnessMeasure (evalNeuralObserver witnessReadoutNet)
        witnessImmersion (witnessStateRV 0)
    rw [generalizationLoss_witness i, generalizationLoss_witness 0]
  have hV_int : MeasureTheory.Integrable
      (fun ω ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖witnessNoiseRV i ω‖ ^ 2) witnessMeasure :=
    MeasureTheory.Integrable.of_finite
  have hV_pos : 0 < ∫ ω, (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖witnessNoiseRV i ω‖ ^ 2 ∂witnessMeasure := by
    rw [integral_mean_sq_witnessNoiseRV]
    norm_num
  have hV_exp : ∫ ω, (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖witnessNoiseRV i ω‖ ^ 2 ∂witnessMeasure ≤
      witnessKKLObserver.h2Norm ^ 2 * (1 : ℝ) ^ 2 := by
    rw [integral_mean_sq_witnessNoiseRV, witnessKKLObserver.sq_h2Norm, witnessKKLObserver_h2NormSq]
    norm_num
  have hV'_bound : ∀ (i : Fin 2) (ω : Fin 2 → Bool × Bool),
      ‖witnessTransientRV i ω‖ ≤ (1 / 8 : ℝ) :=
    fun i ω ↦ (norm_witnessTransientRV i ω).le
  have hV'_ne : ∃ (i : Fin 2) (ω : Fin 2 → Bool × Bool), witnessTransientRV i ω ≠ 0 := by
    refine ⟨0, fun _ ↦ (true, true), fun h0 ↦ ?_⟩
    have hn := norm_witnessTransientRV 0 (fun _ ↦ (true, true))
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hgen_pos : 0 < generalizationLoss witnessMeasure (evalNeuralObserver witnessReadoutNet)
      witnessImmersion (witnessStateRV 0) := by
    rw [generalizationLoss_witness 0]
    norm_num
  have hgen_bound := wangManchester_kkl_ltiH2_generalization_loss_bound
    (μ := witnessMeasure) (hm := by omega)
    (α := (1 / 10 : ℝ)) (hα_pos := by norm_num) (hα_le := by norm_num)
    witnessReadoutNet witnessKKLObserver.stateMat witnessKKLObserver.inputMat
    lipschitzOnWith_witnessImmersion h0_mem hnet_T0 (D := 1) (hD := zero_le_one)
    hX_indep hX_meas hX_mem hX_bound hX_exp
    (ε := (1 / 8 : ℝ)) (hε := by norm_num) hV'_bound (σ := 1) (hσ := zero_le_one)
    hV_int hV_exp
    (Z := fun i ω ↦ witnessImmersion (witnessStateRV i ω) +
      witnessNoiseRV i ω + witnessTransientRV i ω)
    (fun _ _ ↦ rfl)
  change 1 - (1 / 10 : ℝ) ≤ witnessMeasure.real {ω |
    generalizationLoss witnessMeasure (evalNeuralObserver witnessReadoutNet)
      witnessImmersion (witnessStateRV 0) ≤
      empiricalLoss 2 (evalNeuralObserver witnessReadoutNet)
        (fun i ↦ witnessStateRV i ω)
        (fun i ↦ witnessImmersion (witnessStateRV i ω) +
          witnessNoiseRV i ω + witnessTransientRV i ω) +
      generalizationExcess witnessReadoutNet.lipBound 12 1 0
        witnessKKLObserver.h2Norm 1 (1 / 10) (1 / 8) 2} at hgen_bound
  exact ⟨rfl, h0_mem, witnessKKLObserver_h2NormSq, hh2_pos, solvesPDE_witnessImmersion,
    witnessImmersion_zero, by norm_num, lipschitzOnWith_witnessImmersion, rfl,
    hnet_XY.1, hnet_XY.2.1, hnet_XY.2.2, hnet_T0, evalNeuralObserver_witnessReadoutNet_nontrivial,
    hX_nonconst, hX_indep, hX_meas, hX_mem, hX_bound, integral_witnessNoiseRV_eq_zero,
    hV_int, hV_pos, hV_exp, by norm_num, hV'_bound, hV'_ne, by norm_num, by norm_num,
    hgen_pos, hgen_bound⟩

end JointNonVacuityWitness

end Papers.arxiv_2310_03187
