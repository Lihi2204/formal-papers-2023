module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Sun, Weidong Mei, Lipeng Zhu, Rui Zhang,
   "User Power Measurement Based IRS Channel Estimation via Single-Layer Neural Network",
   arXiv:2309.08275 (v1), https://arxiv.org/abs/2309.08275v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2309_08275.SingleLayerNN

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Backpropagation Gradient, Gradient Descent, and Validation Selection

This module formalizes the backpropagation gradient calculation, gradient descent update,
mean-squared-error (MSE) training loss, and validation-based model selection from Section III-B of
He Sun, Weidong Mei, Lipeng Zhu, and Rui Zhang, *"User Power Measurement Based IRS Channel
Estimation via Single-Layer Neural Network"* (`arXiv:2309.08275v1`), under standard Lean axioms:

1. **Parameter vectorization**: isometric correspondence `nnOfParams` and `paramsOfNN` between
   weight vectors $\boldsymbol{\gamma}_k = [\boldsymbol{w}_{1,k}^T, \boldsymbol{w}_{2,k}^T]^T \in
   \mathbb{R}^{2N+2}$ and `SingleLayerNN N` structures.
2. **Hidden-neuron trigonometric feature vectors and Fréchet derivatives**: explicit partial
   derivative vectors `hiddenGradA` and `hiddenGradB`, orthogonality and squared-norm identities,
   and Fréchet derivative characterizations `hasFDerivAt_hiddenNeuronA`,
   `hasFDerivAt_hiddenNeuronB`, and `hasFDerivAt_sampleOutput`.
3. **MSE training loss, backpropagation gradient, and gradient descent**: empirical MSE loss
   `trainingLoss`, exact chain-rule gradient `lossGradient`, Fréchet differentiability theorem
   `hasFDerivAt_trainingLoss`, and gradient descent iteration `gdStep` / `gdTrajectory` with
   noiseless stationary-point invariance `gdTrajectory_noiseless_fixed`.
4. **Validation error and model selection**: held-out validation error `validationError`, minimum
   validation iteration selector `bestValidationIndex`, selected weight matrix `selectedWeights`,
   selected complex channel estimate `selectedComplexChannel`, and optimality theorem
   `exists_bestValidationIteration`.

## Main declarations

- `nnOfParams`, `paramsOfNN`, `nnOfParams_paramsOfNN`, `paramsOfNN_nnOfParams`,
  `nnOfParams_complexWeights_eq`
- `hiddenGradA`, `hiddenGradB`, `hiddenGradA_eq_realifyVec`, `hiddenGradB_eq_realifyVec`,
  `inner_hiddenGradA_hiddenGradB`, `norm_sq_hiddenGradA`, `norm_sq_hiddenGradB`
- `hiddenNeuronA`, `hiddenNeuronB`, `hiddenNeuronA_eq_inner`, `hiddenNeuronB_eq_inner`,
  `hasFDerivAt_hiddenNeuronA`, `hasFDerivAt_hiddenNeuronB`
- `sampleOutput`, `sampleOutput_eq`, `sampleOutput_eq_signalPower`, `sampleOutputGrad`,
  `hasFDerivAt_sampleOutput`
- `trainingLoss`, `trainingLoss_nonneg`, `trainingLoss_eq_zero_iff`,
  `trainingLoss_noiseless_eq_zero`, `lossGradient`, `hasFDerivAt_trainingLoss`,
  `lossGradient_noiseless_eq_zero`, `gdStep`, `gdTrajectory`, `gdStep_eq_self_of_grad_eq_zero`,
  `gdTrajectory_const_of_grad_eq_zero`, `gdTrajectory_noiseless_fixed`
- `validationError`, `validationError_nonneg`, `validationError_eq_sum_filter`,
  `sum_sq_error_eq_training_add_validation`, `bestValidationIndex`, `bestValidationIndex_le`,
  `selectedParams`, `selectedWeights`, `selectedComplexChannel`,
  `selectedWeights_eq_realChannelMatrix`, `exists_bestValidationIteration`

## Source correspondence

- Section III-B (`NN-enabled Channel Estimation`, `arXiv:2309.08275v1`):
  - Weight parameter vector $\boldsymbol{\gamma}_k = [\boldsymbol{w}_{1,k}^T,
    \boldsymbol{w}_{2,k}^T]^T$: `nnOfParams`, `paramsOfNN`, `nnOfParams_paramsOfNN`,
    `paramsOfNN_nnOfParams`.
  - MSE training loss: `trainingLoss`, `trainingLoss_nonneg`,
    `trainingLoss_eq_zero_iff`, `trainingLoss_noiseless_eq_zero`.
  - Gradient descent update: `gdStep`, `gdTrajectory`,
    `gdTrajectory_const_of_grad_eq_zero`, `gdTrajectory_noiseless_fixed`.
  - Backpropagation chain rule and neuron partial derivatives:
    `hiddenGradA`, `hiddenGradB`, `hasFDerivAt_hiddenNeuronA`, `hasFDerivAt_hiddenNeuronB`,
    `sampleOutputGrad`, `hasFDerivAt_sampleOutput`, `lossGradient`, `hasFDerivAt_trainingLoss`.
  - Validation set evaluation and optimal iteration selection:
    `validationError`, `validationError_eq_sum_filter`, `bestValidationIndex`, `selectedWeights`,
    `selectedComplexChannel`, `exists_bestValidationIteration`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2309_08275

section ParameterVector

/-- Simplification of `Fin.append` evaluated at `Fin.addNat`. -/
private lemma fin_append_addNat {n : ℕ} {α : Type*} (u v : Fin n → α) (r : Fin n) :
    Fin.append u v (Fin.addNat r n) = v r := by
  rw [← Fin.natAdd_eq_addNat, Fin.append_right]

/-- Split a sum over `Fin (2 * N + 2)` into the first `N + 1` indices and the second `N + 1`
indices. -/
private lemma sum_univ_two_mul_add_two {M : Type*} [AddCommMonoid M] (N : ℕ)
    (f : Fin (2 * N + 2) → M) :
    (∑ i : Fin (2 * N + 2), f i) =
      (∑ r : Fin (N + 1), f (Fin.cast (by omega) (Fin.castAdd (N + 1) r))) +
        (∑ r : Fin (N + 1), f (Fin.cast (by omega) (Fin.natAdd (N + 1) r))) := by
  have hcast :
      (∑ i : Fin (2 * N + 2), f i) =
        ∑ j : Fin ((N + 1) + (N + 1)), f (Fin.cast (by omega) j) :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [hcast, Fin.sum_univ_add]

/-- Construct a `SingleLayerNN N` from a stacked real parameter vector
$\boldsymbol{\gamma}_k = [\boldsymbol{w}_{1,k}^T, \boldsymbol{w}_{2,k}^T]^T$. -/
def nnOfParams {N : ℕ} (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) : SingleLayerNN N where
  realWeights := WithLp.toLp 2 fun r ↦ γ (Fin.cast (by omega) (Fin.castAdd (N + 1) r))
  imagWeights := WithLp.toLp 2 fun r ↦ γ (Fin.cast (by omega) (Fin.natAdd (N + 1) r))

/-- Definitional unfolding of `nnOfParams`. -/
lemma nnOfParams_def {N : ℕ} (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    nnOfParams γ =
      { realWeights := WithLp.toLp 2 fun r ↦ γ (Fin.cast (by omega) (Fin.castAdd (N + 1) r))
        imagWeights := WithLp.toLp 2 fun r ↦ γ (Fin.cast (by omega) (Fin.natAdd (N + 1) r)) } := rfl

/-- Coordinate evaluation of `(nnOfParams γ).realWeights`. -/
@[simp, grind =]
lemma nnOfParams_realWeights_apply {N : ℕ} (γ : EuclideanSpace ℝ (Fin (2 * N + 2)))
    (r : Fin (N + 1)) :
    (nnOfParams γ).realWeights r = γ (Fin.cast (by omega) (Fin.castAdd (N + 1) r)) := rfl

/-- Coordinate evaluation of `(nnOfParams γ).imagWeights`. -/
@[simp, grind =]
lemma nnOfParams_imagWeights_apply {N : ℕ} (γ : EuclideanSpace ℝ (Fin (2 * N + 2)))
    (r : Fin (N + 1)) :
    (nnOfParams γ).imagWeights r = γ (Fin.cast (by omega) (Fin.natAdd (N + 1) r)) := rfl

/-- Stack the real and imaginary weight blocks of a `SingleLayerNN N` into the parameter vector
$\boldsymbol{\gamma}_k = [\boldsymbol{w}_{1,k}^T, \boldsymbol{w}_{2,k}^T]^T \in
\mathbb{R}^{2N+2}$. -/
noncomputable def paramsOfNN {N : ℕ} (net : SingleLayerNN N) :
    EuclideanSpace ℝ (Fin (2 * N + 2)) :=
  realifyVec N net.complexWeights

/-- Definitional unfolding of `paramsOfNN`. -/
lemma paramsOfNN_def {N : ℕ} (net : SingleLayerNN N) :
    paramsOfNN net = realifyVec N net.complexWeights := rfl

/-- First $N + 1$ coordinates of `paramsOfNN net` extract `net.realWeights`. -/
@[simp, grind =]
lemma paramsOfNN_apply_castAdd {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2)
    (net : SingleLayerNN N) (r : Fin (N + 1)) :
    paramsOfNN net (Fin.cast h (Fin.castAdd (N + 1) r)) = net.realWeights r := by
  rw [paramsOfNN_def, realifyVec_apply_castAdd, SingleLayerNN.complexWeights_apply]

/-- Second $N + 1$ coordinates of `paramsOfNN net` extract `net.imagWeights` (`Fin.addNat`). -/
@[simp, grind =]
lemma paramsOfNN_apply_addNat {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2)
    (net : SingleLayerNN N) (r : Fin (N + 1)) :
    paramsOfNN net (Fin.cast h (Fin.addNat r (N + 1))) = net.imagWeights r := by
  rw [paramsOfNN_def, realifyVec_apply_addNat, SingleLayerNN.complexWeights_apply]

/-- Second $N + 1$ coordinates of `paramsOfNN net` extract `net.imagWeights` (`Fin.natAdd`). -/
@[grind =]
lemma paramsOfNN_apply_natAdd {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2)
    (net : SingleLayerNN N) (r : Fin (N + 1)) :
    paramsOfNN net (Fin.cast h (Fin.natAdd (N + 1) r)) = net.imagWeights r := by
  rw [Fin.natAdd_eq_addNat, paramsOfNN_apply_addNat]

/-- Converting a `SingleLayerNN N` to parameters and back recovers the original network. -/
@[simp, grind =]
theorem nnOfParams_paramsOfNN {N : ℕ} (net : SingleLayerNN N) :
    nnOfParams (paramsOfNN net) = net := by
  ext r
  · rw [nnOfParams_realWeights_apply, paramsOfNN_apply_castAdd]
  · rw [nnOfParams_imagWeights_apply, paramsOfNN_apply_natAdd]

/-- Converting a parameter vector $\boldsymbol{\gamma}_k \in \mathbb{R}^{2N+2}$ to a network and
back recovers $\boldsymbol{\gamma}_k$. -/
@[simp, grind =]
theorem paramsOfNN_nnOfParams {N : ℕ} (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    paramsOfNN (nnOfParams γ) = γ := by
  ext i
  have hi : Fin.cast (by omega : (N + 1) + (N + 1) = 2 * N + 2) (Fin.cast (by omega) i) = i :=
    Fin.ext rfl
  set j : Fin ((N + 1) + (N + 1)) := Fin.cast (by omega) i
  rw [← hi]
  cases j using Fin.addCases with
  | left r => rw [paramsOfNN_apply_castAdd, nnOfParams_realWeights_apply]
  | right r =>
    rw [Fin.natAdd_eq_addNat, paramsOfNN_apply_addNat, nnOfParams_imagWeights_apply,
      Fin.natAdd_eq_addNat]

/-- The complex channel vector represented by `nnOfParams γ` equals `(realifyVec N).symm γ`. -/
@[simp, grind =]
theorem nnOfParams_complexWeights_eq {N : ℕ} (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    (nnOfParams γ).complexWeights = (realifyVec N).symm γ := rfl

/-- Parameter vector corresponding to `SingleLayerNN.ofChannel h` equals `realifyVec N h`. -/
@[simp, grind =]
theorem paramsOfNN_ofChannel {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) :
    paramsOfNN (SingleLayerNN.ofChannel h) = realifyVec N h := by
  rw [paramsOfNN_def, SingleLayerNN.complexWeights_ofChannel]

/-- Network built from `realifyVec N h` equals `SingleLayerNN.ofChannel h`. -/
@[simp, grind =]
theorem nnOfParams_realifyVec {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) :
    nnOfParams (realifyVec N h) = SingleLayerNN.ofChannel h := by
  rw [← paramsOfNN_ofChannel, nnOfParams_paramsOfNN]

end ParameterVector

section TrigonometricFeatures

/-- Gradient feature vector
$[1, \cos(\theta_1), \dots, \cos(\theta_N), 0, -\sin(\theta_1), \dots, -\sin(\theta_N)]^T \in
\mathbb{R}^{2N+2}$ representing $\frac{\partial a_k}{\partial \boldsymbol{\gamma}_k}$. -/
noncomputable def hiddenGradA {N : ℕ} (θ : Fin N → ℝ) : EuclideanSpace ℝ (Fin (2 * N + 2)) :=
  WithLp.toLp 2
    (Fin.append
      (Fin.cases (1 : ℝ) fun i : Fin N ↦ Real.cos (θ i))
      (Fin.cases (0 : ℝ) fun i : Fin N ↦ -Real.sin (θ i)) ∘
      Fin.cast (by omega))

/-- Definitional unfolding of `hiddenGradA`. -/
lemma hiddenGradA_def {N : ℕ} (θ : Fin N → ℝ) :
    hiddenGradA θ =
      WithLp.toLp 2
        (Fin.append
          (Fin.cases (1 : ℝ) fun i : Fin N ↦ Real.cos (θ i))
          (Fin.cases (0 : ℝ) fun i : Fin N ↦ -Real.sin (θ i)) ∘
          Fin.cast (by omega)) := rfl

/-- Leading entry of the first block of `hiddenGradA θ` equals $1$. -/
@[simp, grind =]
lemma hiddenGradA_castAdd_zero {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2) (θ : Fin N → ℝ) :
    hiddenGradA θ (Fin.cast h (Fin.castAdd (N + 1) 0)) = 1 := by dsimp [hiddenGradA]; simp

/-- Trailing entries of the first block of `hiddenGradA θ` equal $\cos(\theta_i)$. -/
@[simp, grind =]
lemma hiddenGradA_castAdd_succ {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2) (θ : Fin N → ℝ)
    (i : Fin N) :
    hiddenGradA θ (Fin.cast h (Fin.castAdd (N + 1) i.succ)) = Real.cos (θ i) := by
  dsimp [hiddenGradA]; simp

/-- Leading entry of the second block of `hiddenGradA θ` equals $0$ (`Fin.addNat`). -/
@[simp, grind =]
lemma hiddenGradA_addNat_zero {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2) (θ : Fin N → ℝ) :
    hiddenGradA θ (Fin.cast h (Fin.addNat 0 (N + 1))) = 0 := by
  dsimp [hiddenGradA]; simp [fin_append_addNat]

/-- Leading entry of the second block of `hiddenGradA θ` equals $0$ (`Fin.natAdd`). -/
@[grind =]
lemma hiddenGradA_natAdd_zero {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2) (θ : Fin N → ℝ) :
    hiddenGradA θ (Fin.cast h (Fin.natAdd (N + 1) 0)) = 0 := by
  rw [Fin.natAdd_eq_addNat, hiddenGradA_addNat_zero]

/-- Trailing entries of the second block of `hiddenGradA θ` equal $-\sin(\theta_i)$
(`Fin.addNat`). -/
@[simp, grind =]
lemma hiddenGradA_addNat_succ {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2) (θ : Fin N → ℝ)
    (i : Fin N) :
    hiddenGradA θ (Fin.cast h (Fin.addNat i.succ (N + 1))) = -Real.sin (θ i) := by
  dsimp [hiddenGradA]; simp [fin_append_addNat]

/-- Trailing entries of the second block of `hiddenGradA θ` equal $-\sin(\theta_i)$
(`Fin.natAdd`). -/
@[grind =]
lemma hiddenGradA_natAdd_succ {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2) (θ : Fin N → ℝ)
    (i : Fin N) :
    hiddenGradA θ (Fin.cast h (Fin.natAdd (N + 1) i.succ)) = -Real.sin (θ i) := by
  rw [Fin.natAdd_eq_addNat, hiddenGradA_addNat_succ]

/-- The first hidden-neuron gradient vector `hiddenGradA θ` coincides with the realified extended
reflection vector `realifyVec N (extReflectionVec θ)`. -/
theorem hiddenGradA_eq_realifyVec {N : ℕ} (θ : Fin N → ℝ) :
    hiddenGradA θ = realifyVec N (extReflectionVec θ) := by
  ext i
  have hi : Fin.cast (by omega : (N + 1) + (N + 1) = 2 * N + 2) (Fin.cast (by omega) i) = i :=
    Fin.ext rfl
  set j : Fin ((N + 1) + (N + 1)) := Fin.cast (by omega) i
  rw [← hi]
  cases j using Fin.addCases with
  | left r => cases r using Fin.cases with
    | zero => simp
    | succ k => rw [hiddenGradA_castAdd_succ, realifyVec_apply_castAdd, extReflectionVec_succ,
        ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  | right r =>
    rw [Fin.natAdd_eq_addNat]
    cases r using Fin.cases with
    | zero => simp
    | succ k => rw [hiddenGradA_addNat_succ, realifyVec_apply_addNat, extReflectionVec_succ,
        ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- Gradient feature vector
$[0, \sin(\theta_1), \dots, \sin(\theta_N), 1, \cos(\theta_1), \dots, \cos(\theta_N)]^T \in
\mathbb{R}^{2N+2}$ representing $\frac{\partial b_k}{\partial \boldsymbol{\gamma}_k}$. -/
noncomputable def hiddenGradB {N : ℕ} (θ : Fin N → ℝ) : EuclideanSpace ℝ (Fin (2 * N + 2)) :=
  WithLp.toLp 2
    (Fin.append
      (Fin.cases (0 : ℝ) fun i : Fin N ↦ Real.sin (θ i))
      (Fin.cases (1 : ℝ) fun i : Fin N ↦ Real.cos (θ i)) ∘
      Fin.cast (by omega))

/-- Definitional unfolding of `hiddenGradB`. -/
lemma hiddenGradB_def {N : ℕ} (θ : Fin N → ℝ) :
    hiddenGradB θ =
      WithLp.toLp 2
        (Fin.append
          (Fin.cases (0 : ℝ) fun i : Fin N ↦ Real.sin (θ i))
          (Fin.cases (1 : ℝ) fun i : Fin N ↦ Real.cos (θ i)) ∘
          Fin.cast (by omega)) := rfl

/-- Leading entry of the first block of `hiddenGradB θ` equals $0$. -/
@[simp, grind =]
lemma hiddenGradB_castAdd_zero {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2) (θ : Fin N → ℝ) :
    hiddenGradB θ (Fin.cast h (Fin.castAdd (N + 1) 0)) = 0 := by dsimp [hiddenGradB]; simp

/-- Trailing entries of the first block of `hiddenGradB θ` equal $\sin(\theta_i)$. -/
@[simp, grind =]
lemma hiddenGradB_castAdd_succ {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2) (θ : Fin N → ℝ)
    (i : Fin N) :
    hiddenGradB θ (Fin.cast h (Fin.castAdd (N + 1) i.succ)) = Real.sin (θ i) := by
  dsimp [hiddenGradB]; simp

/-- Leading entry of the second block of `hiddenGradB θ` equals $1$ (`Fin.addNat`). -/
@[simp, grind =]
lemma hiddenGradB_addNat_zero {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2) (θ : Fin N → ℝ) :
    hiddenGradB θ (Fin.cast h (Fin.addNat 0 (N + 1))) = 1 := by
  dsimp [hiddenGradB]; simp [fin_append_addNat]

/-- Leading entry of the second block of `hiddenGradB θ` equals $1$ (`Fin.natAdd`). -/
@[grind =]
lemma hiddenGradB_natAdd_zero {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2) (θ : Fin N → ℝ) :
    hiddenGradB θ (Fin.cast h (Fin.natAdd (N + 1) 0)) = 1 := by
  rw [Fin.natAdd_eq_addNat, hiddenGradB_addNat_zero]

/-- Trailing entries of the second block of `hiddenGradB θ` equal $\cos(\theta_i)$
(`Fin.addNat`). -/
@[simp, grind =]
lemma hiddenGradB_addNat_succ {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2) (θ : Fin N → ℝ)
    (i : Fin N) :
    hiddenGradB θ (Fin.cast h (Fin.addNat i.succ (N + 1))) = Real.cos (θ i) := by
  dsimp [hiddenGradB]; simp [fin_append_addNat]

/-- Trailing entries of the second block of `hiddenGradB θ` equal $\cos(\theta_i)$
(`Fin.natAdd`). -/
@[grind =]
lemma hiddenGradB_natAdd_succ {N : ℕ} (h : (N + 1) + (N + 1) = 2 * N + 2) (θ : Fin N → ℝ)
    (i : Fin N) :
    hiddenGradB θ (Fin.cast h (Fin.natAdd (N + 1) i.succ)) = Real.cos (θ i) := by
  rw [Fin.natAdd_eq_addNat, hiddenGradB_addNat_succ]

/-- The second hidden-neuron gradient vector `hiddenGradB θ` coincides with the realification of
$j \boldsymbol{v}$. -/
theorem hiddenGradB_eq_realifyVec {N : ℕ} (θ : Fin N → ℝ) :
    hiddenGradB θ = realifyVec N (Complex.I • extReflectionVec θ) := by
  ext i
  have hi : Fin.cast (by omega : (N + 1) + (N + 1) = 2 * N + 2) (Fin.cast (by omega) i) = i :=
    Fin.ext rfl
  set j : Fin ((N + 1) + (N + 1)) := Fin.cast (by omega) i
  rw [← hi]
  cases j using Fin.addCases with
  | left r => cases r using Fin.cases with
    | zero => simp
    | succ k => rw [hiddenGradB_castAdd_succ, realifyVec_apply_castAdd, PiLp.smul_apply,
        smul_eq_mul, extReflectionVec_succ, ← Complex.ofReal_neg, Complex.I_mul_re,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
  | right r =>
    rw [Fin.natAdd_eq_addNat]
    cases r using Fin.cases with
    | zero => simp
    | succ k => rw [hiddenGradB_addNat_succ, realifyVec_apply_addNat, PiLp.smul_apply,
        smul_eq_mul, extReflectionVec_succ, ← Complex.ofReal_neg, Complex.I_mul_im,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- The two hidden-neuron gradient vectors `hiddenGradA θ` and `hiddenGradB θ` are orthogonal in
$\mathbb{R}^{2N+2}$. -/
theorem inner_hiddenGradA_hiddenGradB {N : ℕ} (θ : Fin N → ℝ) :
    ⟪hiddenGradA θ, hiddenGradB θ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, sum_univ_two_mul_add_two N, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, hiddenGradA_castAdd_zero,
    hiddenGradB_castAdd_zero, hiddenGradA_castAdd_succ, hiddenGradB_castAdd_succ,
    hiddenGradA_natAdd_zero, hiddenGradB_natAdd_zero, hiddenGradA_natAdd_succ,
    hiddenGradB_natAdd_succ, mul_zero, zero_mul, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  ring

/-- Squared Euclidean norm of `hiddenGradA θ` equals $N + 1$. -/
theorem norm_sq_hiddenGradA {N : ℕ} (θ : Fin N → ℝ) :
    ‖hiddenGradA θ‖ ^ 2 = (N : ℝ) + 1 := by
  rw [hiddenGradA_eq_realifyVec, (realifyVec N).norm_map, norm_sq_extReflectionVec]

/-- Squared Euclidean norm of `hiddenGradB θ` equals $N + 1$. -/
theorem norm_sq_hiddenGradB {N : ℕ} (θ : Fin N → ℝ) :
    ‖hiddenGradB θ‖ ^ 2 = (N : ℝ) + 1 := by
  rw [hiddenGradB_eq_realifyVec, (realifyVec N).norm_map, norm_smul, Complex.norm_I, one_mul,
    norm_sq_extReflectionVec]

end TrigonometricFeatures

section HiddenNeuronsAndOutput

/-- First hidden neuron output $a_k(\boldsymbol{\gamma}_k) = (\boldsymbol{x}^T
\boldsymbol{W}_k)_0$ as a function of the stacked parameter vector $\boldsymbol{\gamma}_k \in
\mathbb{R}^{2N+2}$. -/
noncomputable def hiddenNeuronA {N : ℕ} (θ : Fin N → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) : ℝ :=
  ((nnOfParams γ).hiddenLayer (realifyVec N (extReflectionVec θ))) 0

/-- Definitional unfolding of `hiddenNeuronA`. -/
lemma hiddenNeuronA_def {N : ℕ} (θ : Fin N → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    hiddenNeuronA θ γ = ((nnOfParams γ).hiddenLayer (realifyVec N (extReflectionVec θ))) 0 := rfl

/-- Second hidden neuron output $b_k(\boldsymbol{\gamma}_k) = (\boldsymbol{x}^T
\boldsymbol{W}_k)_1$ as a function of the stacked parameter vector $\boldsymbol{\gamma}_k \in
\mathbb{R}^{2N+2}$. -/
noncomputable def hiddenNeuronB {N : ℕ} (θ : Fin N → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) : ℝ :=
  ((nnOfParams γ).hiddenLayer (realifyVec N (extReflectionVec θ))) 1

/-- Definitional unfolding of `hiddenNeuronB`. -/
lemma hiddenNeuronB_def {N : ℕ} (θ : Fin N → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    hiddenNeuronB θ γ = ((nnOfParams γ).hiddenLayer (realifyVec N (extReflectionVec θ))) 1 := rfl

/-- Inner-product representation $a_k(\boldsymbol{\gamma}_k) = \langle
\frac{\partial a_k}{\partial \boldsymbol{\gamma}_k}, \boldsymbol{\gamma}_k \rangle_{\mathbb{R}}$. -/
theorem hiddenNeuronA_eq_inner {N : ℕ} (θ : Fin N → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    hiddenNeuronA θ γ = ⟪hiddenGradA θ, γ⟫_ℝ := by
  rw [hiddenNeuronA_def, SingleLayerNN.hiddenLayer_apply, Matrix.vecMul, dotProduct,
    sum_univ_two_mul_add_two N, PiLp.inner_apply, sum_univ_two_mul_add_two N,
    SingleLayerNN.weightMatrix_def, ← hiddenGradA_eq_realifyVec]
  simp only [skewBlockMatrix_castAdd_zero, skewBlockMatrix_natAdd_zero,
    nnOfParams_realWeights_apply, nnOfParams_imagWeights_apply, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Inner-product representation $b_k(\boldsymbol{\gamma}_k) = \langle
\frac{\partial b_k}{\partial \boldsymbol{\gamma}_k}, \boldsymbol{\gamma}_k \rangle_{\mathbb{R}}$. -/
theorem hiddenNeuronB_eq_inner {N : ℕ} (θ : Fin N → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    hiddenNeuronB θ γ = ⟪hiddenGradB θ, γ⟫_ℝ := by
  rw [hiddenNeuronB_def, SingleLayerNN.hiddenLayer_apply, Matrix.vecMul, dotProduct,
    sum_univ_two_mul_add_two N, PiLp.inner_apply, sum_univ_two_mul_add_two N,
    SingleLayerNN.weightMatrix_def, ← hiddenGradA_eq_realifyVec, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [skewBlockMatrix_castAdd_one, skewBlockMatrix_natAdd_one,
    nnOfParams_realWeights_apply, nnOfParams_imagWeights_apply, hiddenGradA_castAdd_zero,
    hiddenGradA_castAdd_succ, hiddenGradA_natAdd_zero, hiddenGradA_natAdd_succ,
    hiddenGradB_castAdd_zero, hiddenGradB_castAdd_succ, hiddenGradB_natAdd_zero,
    hiddenGradB_natAdd_succ, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    one_mul, zero_mul, mul_zero, zero_add]
  have hsum1 :
      (∑ x : Fin N, -Real.sin (θ x) * -γ (Fin.cast (by omega) (Fin.castAdd (N + 1) x.succ))) =
        ∑ x : Fin N, γ (Fin.cast (by omega) (Fin.castAdd (N + 1) x.succ)) * Real.sin (θ x) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  have hsum2 :
      (∑ x : Fin N, Real.cos (θ x) * γ (Fin.cast (by omega) (Fin.natAdd (N + 1) x.succ))) =
        ∑ x : Fin N, γ (Fin.cast (by omega) (Fin.natAdd (N + 1) x.succ)) * Real.cos (θ x) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum1, hsum2]
  ring

/-- Complex inner-product representation $a_k(\boldsymbol{\gamma}_k) = \mathrm{Re}(\langle
\boldsymbol{v}, \boldsymbol{w}_k \rangle_{\mathbb{C}})$. -/
theorem hiddenNeuronA_eq_re_inner {N : ℕ} (θ : Fin N → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    hiddenNeuronA θ γ = (⟪extReflectionVec θ, (realifyVec N).symm γ⟫_ℂ).re := by
  rw [hiddenNeuronA_def, SingleLayerNN.hiddenLayer_realifyVec_zero, nnOfParams_complexWeights_eq]

/-- Complex inner-product representation $b_k(\boldsymbol{\gamma}_k) = \mathrm{Im}(\langle
\boldsymbol{v}, \boldsymbol{w}_k \rangle_{\mathbb{C}})$. -/
theorem hiddenNeuronB_eq_im_inner {N : ℕ} (θ : Fin N → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    hiddenNeuronB θ γ = (⟪extReflectionVec θ, (realifyVec N).symm γ⟫_ℂ).im := by
  rw [hiddenNeuronB_def, SingleLayerNN.hiddenLayer_realifyVec_one, nnOfParams_complexWeights_eq]

/-- Exact Fréchet derivative of the first hidden neuron output $a_k(\boldsymbol{\gamma}_k)$ with
respect to $\boldsymbol{\gamma}_k \in \mathbb{R}^{2N+2}$. -/
theorem hasFDerivAt_hiddenNeuronA {N : ℕ} (θ : Fin N → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    HasFDerivAt (hiddenNeuronA θ) (innerSL ℝ (hiddenGradA θ)) γ := by
  rw [show hiddenNeuronA θ = innerSL ℝ (hiddenGradA θ) from funext (hiddenNeuronA_eq_inner θ)]
  exact (innerSL ℝ (hiddenGradA θ)).hasFDerivAt

/-- Exact Fréchet derivative of the second hidden neuron output $b_k(\boldsymbol{\gamma}_k)$ with
respect to $\boldsymbol{\gamma}_k \in \mathbb{R}^{2N+2}$. -/
theorem hasFDerivAt_hiddenNeuronB {N : ℕ} (θ : Fin N → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    HasFDerivAt (hiddenNeuronB θ) (innerSL ℝ (hiddenGradB θ)) γ := by
  rw [show hiddenNeuronB θ = innerSL ℝ (hiddenGradB θ) from funext (hiddenNeuronB_eq_inner θ)]
  exact (innerSL ℝ (hiddenGradB θ)).hasFDerivAt

/-- `fderiv` formula for the first hidden neuron output $a_k(\boldsymbol{\gamma}_k)$. -/
@[simp]
theorem fderiv_hiddenNeuronA {N : ℕ} (θ : Fin N → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    fderiv ℝ (hiddenNeuronA θ) γ = innerSL ℝ (hiddenGradA θ) :=
  (hasFDerivAt_hiddenNeuronA θ γ).fderiv

/-- `fderiv` formula for the second hidden neuron output $b_k(\boldsymbol{\gamma}_k)$. -/
@[simp]
theorem fderiv_hiddenNeuronB {N : ℕ} (θ : Fin N → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    fderiv ℝ (hiddenNeuronB θ) γ = innerSL ℝ (hiddenGradB θ) :=
  (hasFDerivAt_hiddenNeuronB θ γ).fderiv

/-- Single-sample forward output $\hat{p}_k(\boldsymbol{v}; \boldsymbol{\gamma}_k) =
a_k(\boldsymbol{\gamma}_k)^2 + b_k(\boldsymbol{\gamma}_k)^2$ of the single-layer neural
network. -/
noncomputable def sampleOutput {N : ℕ} (θ : Fin N → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) : ℝ :=
  (nnOfParams γ).forward (realifyVec N (extReflectionVec θ))

/-- Definitional unfolding of `sampleOutput`. -/
lemma sampleOutput_def {N : ℕ} (θ : Fin N → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    sampleOutput θ γ = (nnOfParams γ).forward (realifyVec N (extReflectionVec θ)) := rfl

/-- Single-sample network output is always nonnegative. -/
lemma sampleOutput_nonneg {N : ℕ} (θ : Fin N → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    0 ≤ sampleOutput θ γ := (nnOfParams γ).forward_nonneg _

/-- Expansion of `sampleOutput θ γ` as $a_k(\boldsymbol{\gamma}_k)^2 +
b_k(\boldsymbol{\gamma}_k)^2$. -/
theorem sampleOutput_eq {N : ℕ} (θ : Fin N → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    sampleOutput θ γ = hiddenNeuronA θ γ ^ 2 + hiddenNeuronB θ γ ^ 2 :=
  (nnOfParams γ).forward_eq_sum_sq (realifyVec N (extReflectionVec θ))

/-- Equivalence between `sampleOutput θ γ` and the complex received signal power
$|\langle \boldsymbol{v}, \boldsymbol{w}_k \rangle_{\mathbb{C}}|^2$. -/
theorem sampleOutput_eq_signalPower {N : ℕ} (θ : Fin N → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    sampleOutput θ γ = signalPower ((realifyVec N).symm γ) (extReflectionVec θ) := by
  rw [sampleOutput_def, SingleLayerNN.forward_realifyVec, nnOfParams_complexWeights_eq]

/-- Evaluating `sampleOutput θ` at `realifyVec N h` recovers the exact complex signal power
$p_k(\boldsymbol{v})$. -/
@[simp, grind =]
theorem sampleOutput_realifyVec {N : ℕ} (θ : Fin N → ℝ) (h : EuclideanSpace ℂ (Fin (N + 1))) :
    sampleOutput θ (realifyVec N h) = signalPower h (extReflectionVec θ) := by
  rw [sampleOutput_eq_signalPower, (realifyVec N).symm_apply_apply]

/-- Backpropagation gradient vector
$\frac{\partial \hat{p}_k}{\partial \boldsymbol{\gamma}_k} =
2 a_k \frac{\partial a_k}{\partial \boldsymbol{\gamma}_k} +
2 b_k \frac{\partial b_k}{\partial \boldsymbol{\gamma}_k} \in \mathbb{R}^{2N+2}$
for a single reflection sample $\boldsymbol{\theta}$. -/
noncomputable def sampleOutputGrad {N : ℕ} (θ : Fin N → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) : EuclideanSpace ℝ (Fin (2 * N + 2)) :=
  (2 * hiddenNeuronA θ γ) • hiddenGradA θ + (2 * hiddenNeuronB θ γ) • hiddenGradB θ

/-- Definitional unfolding of `sampleOutputGrad`. -/
lemma sampleOutputGrad_def {N : ℕ} (θ : Fin N → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    sampleOutputGrad θ γ =
      (2 * hiddenNeuronA θ γ) • hiddenGradA θ + (2 * hiddenNeuronB θ γ) • hiddenGradB θ := rfl

/-- Exact Fréchet derivative of the single-sample network output
$\hat{p}_k(\boldsymbol{v}; \boldsymbol{\gamma}_k)$ via the chain rule. -/
theorem hasFDerivAt_sampleOutput {N : ℕ} (θ : Fin N → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    HasFDerivAt (sampleOutput θ) (innerSL ℝ (sampleOutputGrad θ γ)) γ := by
  have hfun : sampleOutput θ = fun γ' ↦ hiddenNeuronA θ γ' ^ 2 + hiddenNeuronB θ γ' ^ 2 :=
    funext (sampleOutput_eq θ)
  rw [hfun]
  refine (((hasFDerivAt_hiddenNeuronA θ γ).pow 2).add
    ((hasFDerivAt_hiddenNeuronB θ γ).pow 2)).congr_fderiv ?_
  ext δ
  change
    ((2 : ℕ) • hiddenNeuronA θ γ ^ (2 - 1)) * ⟪hiddenGradA θ, δ⟫_ℝ +
        ((2 : ℕ) • hiddenNeuronB θ γ ^ (2 - 1)) * ⟪hiddenGradB θ, δ⟫_ℝ =
      ⟪(2 * hiddenNeuronA θ γ) • hiddenGradA θ + (2 * hiddenNeuronB θ γ) • hiddenGradB θ, δ⟫_ℝ
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp [nsmul_eq_mul]

/-- `fderiv` formula for the single-sample network output
$\hat{p}_k(\boldsymbol{v}; \boldsymbol{\gamma}_k)$. -/
@[simp]
theorem fderiv_sampleOutput {N : ℕ} (θ : Fin N → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    fderiv ℝ (sampleOutput θ) γ = innerSL ℝ (sampleOutputGrad θ γ) :=
  (hasFDerivAt_sampleOutput θ γ).fderiv

end HiddenNeuronsAndOutput

section TrainingLossAndGradientDescent

/-- Mean-squared-error (MSE) training loss
$\mathcal{L}_{\boldsymbol{W}_k}(\boldsymbol{\gamma}_k) =
\frac{1}{M_0} \sum_{m=1}^{M_0} (\hat{p}_k(\boldsymbol{v}_m; \boldsymbol{\gamma}_k) -
\bar{p}_k(\boldsymbol{v}_m))^2$
over $M_0$ training samples. -/
noncomputable def trainingLoss {M₀ N : ℕ} (θs : Fin M₀ → Fin N → ℝ) (meas : Fin M₀ → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) : ℝ :=
  (∑ m : Fin M₀, (sampleOutput (θs m) γ - meas m) ^ 2) / (M₀ : ℝ)

/-- Definitional unfolding of `trainingLoss`. -/
lemma trainingLoss_def {M₀ N : ℕ} (θs : Fin M₀ → Fin N → ℝ) (meas : Fin M₀ → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    trainingLoss θs meas γ =
      (∑ m : Fin M₀, (sampleOutput (θs m) γ - meas m) ^ 2) / (M₀ : ℝ) := rfl

/-- The MSE training loss is always nonnegative. -/
lemma trainingLoss_nonneg {M₀ N : ℕ} (θs : Fin M₀ → Fin N → ℝ) (meas : Fin M₀ → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) : 0 ≤ trainingLoss θs meas γ :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg M₀)

/-- When $M_0 \ge 1$, the MSE training loss vanishes if and only if the network output matches
every training measurement. -/
theorem trainingLoss_eq_zero_iff {M₀ N : ℕ} [NeZero M₀] (θs : Fin M₀ → Fin N → ℝ)
    (meas : Fin M₀ → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    trainingLoss θs meas γ = 0 ↔ ∀ m : Fin M₀, sampleOutput (θs m) γ = meas m := by
  have hM₀ : (M₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₀)
  rw [trainingLoss_def, div_eq_zero_iff, or_iff_left hM₀,
    Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg (sampleOutput (θs m) γ - meas m)]
  simp [sub_eq_zero]

/-- In the noiseless setting $\bar{p}_k(\boldsymbol{v}_m) = p_k(\boldsymbol{v}_m)$, the exact
realified channel vector $\boldsymbol{\gamma}_k = \mathrm{realify}(\boldsymbol{h}_k)$ achieves
zero MSE training loss. -/
theorem trainingLoss_noiseless_eq_zero {M₀ N : ℕ} (θs : Fin M₀ → Fin N → ℝ)
    (meas : Fin M₀ → ℝ) (h : EuclideanSpace ℂ (Fin (N + 1)))
    (hmeas : ∀ m : Fin M₀, meas m = signalPower h (extReflectionVec (θs m))) :
    trainingLoss θs meas (realifyVec N h) = 0 := by
  rw [trainingLoss_def]; simp [hmeas]

/-- Full backpropagation gradient of the MSE training loss with respect to
$\boldsymbol{\gamma}_k \in \mathbb{R}^{2N+2}$:
$F(\boldsymbol{\gamma}_k) = \frac{1}{M_0} \sum_{m=1}^{M_0}
2(\hat{p}_k(\boldsymbol{v}_m; \boldsymbol{\gamma}_k) - \bar{p}_k(\boldsymbol{v}_m))
\frac{\partial \hat{p}_k(\boldsymbol{v}_m; \boldsymbol{\gamma}_k)}{\partial
\boldsymbol{\gamma}_k}$. -/
noncomputable def lossGradient {M₀ N : ℕ} (θs : Fin M₀ → Fin N → ℝ) (meas : Fin M₀ → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) : EuclideanSpace ℝ (Fin (2 * N + 2)) :=
  ((1 : ℝ) / (M₀ : ℝ)) •
    ∑ m : Fin M₀, (2 * (sampleOutput (θs m) γ - meas m)) • sampleOutputGrad (θs m) γ

/-- Definitional unfolding of `lossGradient`. -/
lemma lossGradient_def {M₀ N : ℕ} (θs : Fin M₀ → Fin N → ℝ) (meas : Fin M₀ → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    lossGradient θs meas γ =
      ((1 : ℝ) / (M₀ : ℝ)) •
        ∑ m : Fin M₀, (2 * (sampleOutput (θs m) γ - meas m)) • sampleOutputGrad (θs m) γ := rfl

/-- Exact Fréchet derivative of the MSE training loss with respect to $\boldsymbol{\gamma}_k \in
\mathbb{R}^{2N+2}$. -/
theorem hasFDerivAt_trainingLoss {M₀ N : ℕ} (θs : Fin M₀ → Fin N → ℝ) (meas : Fin M₀ → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    HasFDerivAt (trainingLoss θs meas) (innerSL ℝ (lossGradient θs meas γ)) γ := by
  have hfun :
      trainingLoss θs meas =
        fun γ' ↦ ((1 : ℝ) / (M₀ : ℝ)) • ∑ m : Fin M₀, (sampleOutput (θs m) γ' - meas m) ^ 2 := by
    ext γ'; rw [trainingLoss_def, smul_eq_mul, one_div_mul_eq_div]
  rw [hfun]
  have hterm :
      ∀ m ∈ (Finset.univ : Finset (Fin M₀)),
        HasFDerivAt (fun γ' ↦ (sampleOutput (θs m) γ' - meas m) ^ 2)
          (((2 : ℕ) • (sampleOutput (θs m) γ - meas m) ^ (2 - 1)) •
            innerSL ℝ (sampleOutputGrad (θs m) γ)) γ :=
    fun m _ ↦ ((hasFDerivAt_sampleOutput (θs m) γ).sub_const (meas m)).pow 2
  have hsum :
      HasFDerivAt (fun γ' ↦ ∑ m : Fin M₀, (sampleOutput (θs m) γ' - meas m) ^ 2)
        (∑ m : Fin M₀, ((2 : ℕ) • (sampleOutput (θs m) γ - meas m) ^ (2 - 1)) •
          innerSL ℝ (sampleOutputGrad (θs m) γ)) γ := by
    have hs := HasFDerivAt.sum hterm
    have hfn :
        (∑ m : Fin M₀, fun γ' ↦ (sampleOutput (θs m) γ' - meas m) ^ 2) =
          fun γ' ↦ ∑ m : Fin M₀, (sampleOutput (θs m) γ' - meas m) ^ 2 := by
      ext γ'; simp
    rwa [hfn] at hs
  refine (hsum.const_smul ((1 : ℝ) / (M₀ : ℝ))).congr_fderiv ?_
  ext δ
  simp only [smul_apply, sum_apply, smul_eq_mul]
  change
    ((1 : ℝ) / (M₀ : ℝ)) *
        ∑ m : Fin M₀,
          ((2 : ℕ) • (sampleOutput (θs m) γ - meas m) ^ (2 - 1)) *
            ⟪sampleOutputGrad (θs m) γ, δ⟫_ℝ =
      ⟪((1 : ℝ) / (M₀ : ℝ)) •
        ∑ m : Fin M₀, (2 * (sampleOutput (θs m) γ - meas m)) • sampleOutputGrad (θs m) γ, δ⟫_ℝ
  rw [inner_smul_left, sum_inner]
  simp_rw [inner_smul_left]
  simp [nsmul_eq_mul]

/-- `fderiv` formula for the MSE training loss. -/
@[simp]
theorem fderiv_trainingLoss {M₀ N : ℕ} (θs : Fin M₀ → Fin N → ℝ) (meas : Fin M₀ → ℝ)
    (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    fderiv ℝ (trainingLoss θs meas) γ = innerSL ℝ (lossGradient θs meas γ) :=
  (hasFDerivAt_trainingLoss θs meas γ).fderiv

/-- Whenever the network output matches every training measurement, the backpropagation loss
gradient vanishes. -/
theorem lossGradient_eq_zero_of_forall_eq {M₀ N : ℕ} (θs : Fin M₀ → Fin N → ℝ)
    (meas : Fin M₀ → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2)))
    (hEq : ∀ m : Fin M₀, sampleOutput (θs m) γ = meas m) :
    lossGradient θs meas γ = 0 := by
  rw [lossGradient_def]; simp [hEq]

/-- In the noiseless setting $\bar{p}_k(\boldsymbol{v}_m) = p_k(\boldsymbol{v}_m)$, the
backpropagation gradient vanishes at the exact realified channel vector
$\boldsymbol{\gamma}_k = \mathrm{realify}(\boldsymbol{h}_k)$. -/
theorem lossGradient_noiseless_eq_zero {M₀ N : ℕ} (θs : Fin M₀ → Fin N → ℝ)
    (meas : Fin M₀ → ℝ) (h : EuclideanSpace ℂ (Fin (N + 1)))
    (hmeas : ∀ m : Fin M₀, meas m = signalPower h (extReflectionVec (θs m))) :
    lossGradient θs meas (realifyVec N h) = 0 :=
  lossGradient_eq_zero_of_forall_eq θs meas (realifyVec N h) fun m ↦ by
    rw [sampleOutput_realifyVec, hmeas m]

/-- Single gradient descent update step $\boldsymbol{\gamma}_{t+1} =
\boldsymbol{\gamma}_t - \rho F(\boldsymbol{\gamma}_t)$ with learning rate $\rho$. -/
def gdStep {E : Type*} [Sub E] [SMul ℝ E] (ρ : ℝ) (grad : E → E) (γ : E) : E :=
  γ - ρ • grad γ

/-- Definitional unfolding of `gdStep`. -/
lemma gdStep_def {E : Type*} [Sub E] [SMul ℝ E] (ρ : ℝ) (grad : E → E) (γ : E) :
    gdStep ρ grad γ = γ - ρ • grad γ := rfl

/-- Gradient descent parameter trajectory $t \mapsto \boldsymbol{\gamma}_t$ initialized at
$\boldsymbol{\gamma}_0$. -/
def gdTrajectory {E : Type*} [Sub E] [SMul ℝ E] (ρ : ℝ) (grad : E → E) (γ₀ : E) : ℕ → E :=
  fun t ↦ (gdStep ρ grad)^[t] γ₀

/-- Definitional unfolding of `gdTrajectory`. -/
lemma gdTrajectory_def {E : Type*} [Sub E] [SMul ℝ E] (ρ : ℝ) (grad : E → E) (γ₀ : E) :
    gdTrajectory ρ grad γ₀ = fun t ↦ (gdStep ρ grad)^[t] γ₀ := rfl

/-- At iteration $t = 0$, the gradient descent trajectory equals the initial point
$\boldsymbol{\gamma}_0$. -/
@[simp, grind =]
lemma gdTrajectory_zero {E : Type*} [Sub E] [SMul ℝ E] (ρ : ℝ) (grad : E → E) (γ₀ : E) :
    gdTrajectory ρ grad γ₀ 0 = γ₀ := rfl

/-- Recurrence relation $\boldsymbol{\gamma}_{t+1} = \mathrm{gdStep}\,\rho\,\mathrm{grad}\,
\boldsymbol{\gamma}_t$ along a gradient descent trajectory. -/
@[simp, grind =]
lemma gdTrajectory_succ {E : Type*} [Sub E] [SMul ℝ E] (ρ : ℝ) (grad : E → E) (γ₀ : E)
    (t : ℕ) :
    gdTrajectory ρ grad γ₀ (t + 1) = gdStep ρ grad (gdTrajectory ρ grad γ₀ t) :=
  Function.iterate_succ_apply' (gdStep ρ grad) t γ₀

/-- A point with zero gradient is a fixed point of `gdStep ρ grad`. -/
lemma gdStep_eq_self_of_grad_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ρ : ℝ) {grad : E → E} {γ : E} (hgrad : grad γ = 0) : gdStep ρ grad γ = γ := by
  rw [gdStep_def, hgrad, smul_zero, sub_zero]

/-- Starting gradient descent at a stationary point (`grad γ₀ = 0`) leaves the entire trajectory
constant. -/
theorem gdTrajectory_const_of_grad_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ρ : ℝ) {grad : E → E} {γ₀ : E} (hgrad : grad γ₀ = 0) (t : ℕ) :
    gdTrajectory ρ grad γ₀ t = γ₀ := by
  induction t with
  | zero => rfl
  | succ n ih => rw [gdTrajectory_succ, ih, gdStep_eq_self_of_grad_eq_zero ρ hgrad]

/-- In the noiseless regime, the exact realified channel vector
$\boldsymbol{\gamma}_k = \mathrm{realify}(\boldsymbol{h}_k)$ is a fixed point of the
backpropagation gradient descent trajectory for every iteration $t \in \mathbb{N}$. -/
theorem gdTrajectory_noiseless_fixed {M₀ N : ℕ} (ρ : ℝ) (θs : Fin M₀ → Fin N → ℝ)
    (meas : Fin M₀ → ℝ) (h : EuclideanSpace ℂ (Fin (N + 1)))
    (hmeas : ∀ m : Fin M₀, meas m = signalPower h (extReflectionVec (θs m))) (t : ℕ) :
    gdTrajectory ρ (lossGradient θs meas) (realifyVec N h) t = realifyVec N h :=
  gdTrajectory_const_of_grad_eq_zero ρ (lossGradient_noiseless_eq_zero θs meas h hmeas) t

end TrainingLossAndGradientDescent

section ValidationModelSelection

/-- Validation-set squared error
$\sum_{m = M_0}^{M - 1} (\hat{p}_k(\boldsymbol{v}_m; \boldsymbol{\gamma}_k) -
\bar{p}_k(\boldsymbol{v}_m))^2$
summed over the held-out validation samples (indices `m ≥ M₀`). -/
noncomputable def validationError {M : ℕ} (M₀ : ℕ) {N : ℕ} (θs : Fin M → Fin N → ℝ)
    (meas : Fin M → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) : ℝ :=
  ∑ m : Fin M, if M₀ ≤ (m : ℕ) then (sampleOutput (θs m) γ - meas m) ^ 2 else 0

/-- Definitional unfolding of `validationError`. -/
lemma validationError_def {M : ℕ} (M₀ : ℕ) {N : ℕ} (θs : Fin M → Fin N → ℝ)
    (meas : Fin M → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    validationError M₀ θs meas γ =
      ∑ m : Fin M, if M₀ ≤ (m : ℕ) then (sampleOutput (θs m) γ - meas m) ^ 2 else 0 := rfl

/-- The validation-set squared error is always nonnegative. -/
lemma validationError_nonneg {M : ℕ} (M₀ : ℕ) {N : ℕ} (θs : Fin M → Fin N → ℝ)
    (meas : Fin M → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    0 ≤ validationError M₀ θs meas γ :=
  Finset.sum_nonneg fun m _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]

/-- Filtered-sum characterization of `validationError` over `{m : Fin M | M₀ ≤ m}`. -/
theorem validationError_eq_sum_filter {M : ℕ} (M₀ : ℕ) {N : ℕ} (θs : Fin M → Fin N → ℝ)
    (meas : Fin M → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    validationError M₀ θs meas γ =
      ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ M₀ ≤ (m : ℕ)),
        (sampleOutput (θs m) γ - meas m) ^ 2 := by
  rw [validationError_def, Finset.sum_filter]

/-- In the noiseless setting $\bar{p}_k(\boldsymbol{v}_m) = p_k(\boldsymbol{v}_m)$, the exact
realified channel vector achieves zero validation error. -/
theorem validationError_noiseless_eq_zero {M : ℕ} (M₀ : ℕ) {N : ℕ} (θs : Fin M → Fin N → ℝ)
    (meas : Fin M → ℝ) (h : EuclideanSpace ℂ (Fin (N + 1)))
    (hmeas : ∀ m : Fin M, meas m = signalPower h (extReflectionVec (θs m))) :
    validationError M₀ θs meas (realifyVec N h) = 0 := by
  rw [validationError_def]
  exact Finset.sum_eq_zero fun m _ ↦ by split_ifs <;> [simp [hmeas m]; rfl]

/-- Partition identity decomposing the total squared error over $M$ samples into $M_0$ times the
training MSE loss on the first $M_0$ samples plus the held-out validation error on the remaining
$M - M_0$ samples. -/
theorem sum_sq_error_eq_training_add_validation {M : ℕ} (M₀ : ℕ) {N : ℕ} (hM₀ : M₀ ≤ M)
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → ℝ) (γ : EuclideanSpace ℝ (Fin (2 * N + 2))) :
    (M₀ : ℝ) *
        trainingLoss (fun m : Fin M₀ ↦ θs (Fin.castLE hM₀ m))
          (fun m : Fin M₀ ↦ meas (Fin.castLE hM₀ m)) γ +
      validationError M₀ θs meas γ =
      ∑ m : Fin M, (sampleOutput (θs m) γ - meas m) ^ 2 := by
  have hmul :
      (M₀ : ℝ) *
          trainingLoss (fun m : Fin M₀ ↦ θs (Fin.castLE hM₀ m))
            (fun m : Fin M₀ ↦ meas (Fin.castLE hM₀ m)) γ =
        ∑ m : Fin M₀,
          (sampleOutput (θs (Fin.castLE hM₀ m)) γ - meas (Fin.castLE hM₀ m)) ^ 2 := by
    rw [trainingLoss_def]
    rcases eq_or_ne M₀ 0 with rfl | hne
    · simp
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hne)
  have htrain :
      (M₀ : ℝ) *
          trainingLoss (fun m : Fin M₀ ↦ θs (Fin.castLE hM₀ m))
            (fun m : Fin M₀ ↦ meas (Fin.castLE hM₀ m)) γ =
        ∑ m : Fin M, if (m : ℕ) < M₀ then (sampleOutput (θs m) γ - meas m) ^ 2 else 0 := by
    rw [hmul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ ↦ Fin.castLE hM₀ m) (fun m _ ↦ by simp [m.isLt])
      (fun _ _ _ _ h ↦ Fin.castLE_injective hM₀ h) ?_ (fun _ _ ↦ rfl)
    intro m hm
    rw [Finset.mem_filter] at hm
    exact ⟨⟨(m : ℕ), hm.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [htrain, validationError_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs with h1 h2
  · omega
  · rw [add_zero]
  · rw [zero_add]
  · omega

/-- Index $t^\star \in \mathrm{Fin}\,Z$ (representing iteration round $(t^\star : \mathbb{N}) + 1
\in \{1, \dots, Z\}$) minimizing the validation error `valErr` across all $Z \ge 1$ training
rounds. -/
noncomputable def bestValidationIndex {Z : ℕ} [NeZero Z] (valErr : Fin Z → ℝ) : Fin Z :=
  Classical.choose
    (Finset.exists_min_image (Finset.univ : Finset (Fin Z)) valErr Finset.univ_nonempty)

/-- Definitional unfolding of `bestValidationIndex`. -/
lemma bestValidationIndex_def {Z : ℕ} [NeZero Z] (valErr : Fin Z → ℝ) :
    bestValidationIndex valErr =
      Classical.choose
        (Finset.exists_min_image (Finset.univ : Finset (Fin Z)) valErr Finset.univ_nonempty) :=
  rfl

/-- `bestValidationIndex valErr` attains a validation error no larger than that of any iteration
$t \in \mathrm{Fin}\,Z$. -/
theorem bestValidationIndex_le {Z : ℕ} [NeZero Z] (valErr : Fin Z → ℝ) (t : Fin Z) :
    valErr (bestValidationIndex valErr) ≤ valErr t :=
  (Classical.choose_spec
    (Finset.exists_min_image (Finset.univ : Finset (Fin Z)) valErr Finset.univ_nonempty)).2
    t (Finset.mem_univ t)

/-- The validation error at `bestValidationIndex valErr` equals the minimum over `Fin Z`. -/
theorem valErr_bestValidationIndex_eq_inf' {Z : ℕ} [NeZero Z] (valErr : Fin Z → ℝ) :
    valErr (bestValidationIndex valErr) = Finset.univ.inf' Finset.univ_nonempty valErr := by
  refine le_antisymm ?_ (Finset.inf'_le valErr (Finset.mem_univ _))
  rw [Finset.le_inf'_iff]
  exact fun t _ ↦ bestValidationIndex_le valErr t

/-- Selected parameter vector $\boldsymbol{\gamma}_{k, t^\star}$ after the validation-optimal
training round $1 \le t^\star \le Z$. -/
noncomputable def selectedParams {M : ℕ} (M₀ : ℕ) {N : ℕ} (Z : ℕ) [NeZero Z]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → ℝ) (traj : ℕ → EuclideanSpace ℝ (Fin (2 * N + 2))) :
    EuclideanSpace ℝ (Fin (2 * N + 2)) :=
  traj
    ((bestValidationIndex fun t : Fin Z ↦
      validationError M₀ θs meas (traj ((t : ℕ) + 1)) : ℕ) + 1)

/-- Definitional unfolding of `selectedParams`. -/
lemma selectedParams_def {M : ℕ} (M₀ : ℕ) {N : ℕ} (Z : ℕ) [NeZero Z]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → ℝ) (traj : ℕ → EuclideanSpace ℝ (Fin (2 * N + 2))) :
    selectedParams M₀ Z θs meas traj =
      traj ((bestValidationIndex fun t : Fin Z ↦
        validationError M₀ θs meas (traj ((t : ℕ) + 1)) : ℕ) + 1) := rfl

/-- Selected neural network weight matrix $\boldsymbol{W}_k^\divideontimes \in
\mathbb{R}^{(2N+2) \times 2}$ obtained from the validation-optimal iteration $1 \le t^\star \le Z$.
-/
noncomputable def selectedWeights {M : ℕ} (M₀ : ℕ) {N : ℕ} (Z : ℕ) [NeZero Z]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → ℝ) (traj : ℕ → EuclideanSpace ℝ (Fin (2 * N + 2))) :
    Matrix (Fin (2 * N + 2)) (Fin 2) ℝ :=
  (nnOfParams (selectedParams M₀ Z θs meas traj)).weightMatrix

/-- Definitional unfolding of `selectedWeights`. -/
lemma selectedWeights_def {M : ℕ} (M₀ : ℕ) {N : ℕ} (Z : ℕ) [NeZero Z]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → ℝ) (traj : ℕ → EuclideanSpace ℝ (Fin (2 * N + 2))) :
    selectedWeights M₀ Z θs meas traj =
      (nnOfParams (selectedParams M₀ Z θs meas traj)).weightMatrix := rfl

/-- Selected complex cascaded channel estimate $\boldsymbol{w}_k^\divideontimes =
\boldsymbol{w}_{1,k}^\divideontimes + j\boldsymbol{w}_{2,k}^\divideontimes \in \mathbb{C}^{N+1}$
extracted from the validation-optimal neural network weights. -/
noncomputable def selectedComplexChannel {M : ℕ} (M₀ : ℕ) {N : ℕ} (Z : ℕ) [NeZero Z]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → ℝ) (traj : ℕ → EuclideanSpace ℝ (Fin (2 * N + 2))) :
    EuclideanSpace ℂ (Fin (N + 1)) :=
  (nnOfParams (selectedParams M₀ Z θs meas traj)).complexWeights

/-- Definitional unfolding of `selectedComplexChannel`. -/
lemma selectedComplexChannel_def {M : ℕ} (M₀ : ℕ) {N : ℕ} (Z : ℕ) [NeZero Z]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → ℝ) (traj : ℕ → EuclideanSpace ℝ (Fin (2 * N + 2))) :
    selectedComplexChannel M₀ Z θs meas traj =
      (nnOfParams (selectedParams M₀ Z θs meas traj)).complexWeights := rfl

/-- Coordinatewise decomposition $\boldsymbol{w}_k^\divideontimes =
\boldsymbol{w}_{1,k}^\divideontimes + j\boldsymbol{w}_{2,k}^\divideontimes$ of the selected
complex channel estimate. -/
@[simp, grind =]
lemma selectedComplexChannel_apply {M : ℕ} (M₀ : ℕ) {N : ℕ} (Z : ℕ) [NeZero Z]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → ℝ) (traj : ℕ → EuclideanSpace ℝ (Fin (2 * N + 2)))
    (r : Fin (N + 1)) :
    selectedComplexChannel M₀ Z θs meas traj r =
      ((nnOfParams (selectedParams M₀ Z θs meas traj)).realWeights r : ℂ) +
        ((nnOfParams (selectedParams M₀ Z θs meas traj)).imagWeights r : ℂ) * Complex.I := by
  rw [selectedComplexChannel_def, SingleLayerNN.complexWeights_apply]
  apply Complex.ext <;> simp

/-- `selectedWeights` equals `realChannelMatrix (selectedComplexChannel ...)`. -/
theorem selectedWeights_eq_realChannelMatrix {M : ℕ} (M₀ : ℕ) {N : ℕ} (Z : ℕ) [NeZero Z]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → ℝ) (traj : ℕ → EuclideanSpace ℝ (Fin (2 * N + 2))) :
    selectedWeights M₀ Z θs meas traj =
      realChannelMatrix (selectedComplexChannel M₀ Z θs meas traj) := by
  rw [selectedWeights_def, selectedComplexChannel_def,
    ← SingleLayerNN.weightMatrix_ofChannel, SingleLayerNN.ofChannel_complexWeights]

/-- `selectedComplexChannel` equals `(realifyVec N).symm` applied to `selectedParams`. -/
theorem selectedComplexChannel_eq_realifyVec_symm {M : ℕ} (M₀ : ℕ) {N : ℕ} (Z : ℕ) [NeZero Z]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → ℝ) (traj : ℕ → EuclideanSpace ℝ (Fin (2 * N + 2))) :
    selectedComplexChannel M₀ Z θs meas traj =
      (realifyVec N).symm (selectedParams M₀ Z θs meas traj) := rfl

/-- Validation-based model selection theorem: for any $Z \ge 1$, the index
`tStar = bestValidationIndex ...` (representing iteration round `(tStar : ℕ) + 1` in $1 \dots Z$)
achieves the minimum validation error over all $Z$ training rounds, and the selected parameter
vector yields `selectedWeights` and `selectedComplexChannel`. -/
theorem exists_bestValidationIteration {M : ℕ} (M₀ : ℕ) {N : ℕ} (Z : ℕ) [NeZero Z]
    (θs : Fin M → Fin N → ℝ) (meas : Fin M → ℝ) (traj : ℕ → EuclideanSpace ℝ (Fin (2 * N + 2))) :
    ∃ tStar : Fin Z,
      tStar = bestValidationIndex (fun t : Fin Z ↦
        validationError M₀ θs meas (traj ((t : ℕ) + 1))) ∧
      (1 ≤ (tStar : ℕ) + 1 ∧ (tStar : ℕ) + 1 ≤ Z) ∧
      (∀ t : Fin Z,
        validationError M₀ θs meas (traj ((tStar : ℕ) + 1)) ≤
          validationError M₀ θs meas (traj ((t : ℕ) + 1))) ∧
      (nnOfParams (traj ((tStar : ℕ) + 1))).weightMatrix =
        selectedWeights M₀ Z θs meas traj ∧
      (nnOfParams (traj ((tStar : ℕ) + 1))).complexWeights =
        selectedComplexChannel M₀ Z θs meas traj := by
  let valErr : Fin Z → ℝ := fun t ↦ validationError M₀ θs meas (traj ((t : ℕ) + 1))
  refine ⟨bestValidationIndex valErr, rfl, ⟨Nat.succ_pos _, (bestValidationIndex valErr).isLt⟩,
    bestValidationIndex_le valErr, rfl, rfl⟩

/-- If the validation-selected network matches $\|\boldsymbol{x}^T \boldsymbol{R}_k\|^2$ on all
real inputs $\boldsymbol{x} \in \mathbb{R}^{2N+2}$, then the true stacked channel satisfies
$\boldsymbol{h}_k = e^{j\phi_k} \boldsymbol{w}_k^\divideontimes$ for some
$\phi_k \in [0, 2\pi)$. -/
theorem exists_exp_smul_selectedComplexChannel_of_forall_forward_eq {M : ℕ} (M₀ : ℕ) {N : ℕ}
    (Z : ℕ) [NeZero Z] (θs : Fin M → Fin N → ℝ) (meas : Fin M → ℝ)
    (traj : ℕ → EuclideanSpace ℝ (Fin (2 * N + 2))) (h : EuclideanSpace ℂ (Fin (N + 1)))
    (hEq : ∀ x : EuclideanSpace ℝ (Fin (2 * N + 2)),
      (nnOfParams (selectedParams M₀ Z θs meas traj)).forward x =
        ‖WithLp.toLp 2 ((realChannelMatrix h).vecMul x.ofLp)‖ ^ 2) :
    ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧
      h = Complex.exp ((φ : ℂ) * Complex.I) • selectedComplexChannel M₀ Z θs meas traj :=
  channel_eq_exp_smul_of_forall_forward_eq _ h hEq

end ValidationModelSelection

section BenchmarkSanityCheck

/-- Concrete $N = 1$ sanity check verifying that at $\boldsymbol{h} = [1, j]^T$ and
$\theta_0 = 2\pi$, `sampleOutput` matches $|\langle \boldsymbol{v}, \boldsymbol{h} \rangle|^2 =
2$, and the backpropagation gradient `lossGradient` vanishes on noiseless measurements. -/
theorem backprop_noiseless_benchmark_example :
    let h : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
    let θs : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![2 * Real.pi]
    let meas : Fin 1 → ℝ := fun m ↦ signalPower h (extReflectionVec (θs m))
    sampleOutput (θs 0) (realifyVec 1 h) = 2 ∧
      trainingLoss θs meas (realifyVec 1 h) = 0 ∧
      lossGradient θs meas (realifyVec 1 h) = 0 := by
  intro h θs meas
  refine ⟨?_, trainingLoss_noiseless_eq_zero θs meas h fun _ ↦ rfl,
    lossGradient_noiseless_eq_zero θs meas h fun _ ↦ rfl⟩
  rw [sampleOutput_realifyVec]
  simpa [h, θs, SingleLayerNN.forward_ofChannel] using singleLayerNN_forward_example

end BenchmarkSanityCheck

end Papers.arxiv_2309_08275
