module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Ergys Çokaj, Andrea Leone,
   Sigrid Leyendecker, Davide Murari, Brynjulf Owren, Rodrigo T. Sato Martín de Almagro, and
   Martina Stavole, "Neural networks for the approximation of Euler's elastica", arXiv:2312.00644
   (v2), https://arxiv.org/abs/2312.00644. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Neural Network Foundations, Multiplicative Architecture, and Discrete Elastica Network

This module formalizes the neural network foundations (Section 3), the discrete internal-node
network and stride-4 neighbor-difference SPD loss (Section 4), the multiplicative neural network
architecture `MULT` (Appendix A), and the discrete/continuous optimizer and hyperparameter
configurations (Appendix B) from Celledoni et al., *"Neural networks for the approximation of
Euler's elastica"* (`arXiv:2312.00644v2`).

## Main declarations

- **Feedforward composition, MLP layers, empirical MSE, and gradient descent**:
  `EulerElastica.layerComp`, `EulerElastica.continuous_layerComp`,
  `EulerElastica.contDiff_layerComp`, `EulerElastica.mlpLayer`,
  `EulerElastica.mlpLayer_eq_comp_eval`, `EulerElastica.continuous_mlpLayer`,
  `EulerElastica.contDiff_mlpLayer`, `EulerElastica.contDiff_mlpLayer_tanh`,
  `EulerElastica.contDiff_ann_realize_tanh`, `EulerElastica.empiricalMSE`,
  `EulerElastica.empiricalMSE_nonneg`, `EulerElastica.empiricalMSE_eq_zero_iff`,
  `EulerElastica.isMinOn_empiricalMSE_of_exact`, `EulerElastica.gdStep`,
  `EulerElastica.hasDerivAt_loss_gdStep`,
  `EulerElastica.hasDerivAt_loss_gdStep_neg_of_gradient_ne_zero`,
  `EulerElastica.discreteAdamParams`, `EulerElastica.discreteAdamParams_isAdmissible`,
  `EulerElastica.continuousAdamParams`, `EulerElastica.continuousAdamParams_isAdmissible`.
- **Multiplicative neural network architecture (`MULT`)**:
  `EulerElastica.MultNet`, `EulerElastica.MultNet.multU`, `EulerElastica.MultNet.multV`,
  `EulerElastica.MultNet.multHidden`, `EulerElastica.MultNet.multGate`,
  `EulerElastica.MultNet.eval`, `EulerElastica.MultNet.contDiff_multU`,
  `EulerElastica.MultNet.contDiff_multV`, `EulerElastica.MultNet.contDiff_multHidden`,
  `EulerElastica.MultNet.contDiff_eval`, `EulerElastica.MultNet.contDiff_eval_tanh`,
  `EulerElastica.multGateComb_mem_Icc`, `EulerElastica.MultNet.multHidden_succ_mem_Icc`,
  `EulerElastica.abs_tanh_le_one`, `EulerElastica.MultNet.abs_multHidden_le_three`,
  `EulerElastica.MultNet.abs_multHidden_tanh_le_three`, `EulerElastica.MultNet.paramCount`,
  `EulerElastica.MultNet.paramCount_table7_qCont`,
  `EulerElastica.MultNet.paramCount_table9_thetaCont`,
  `EulerElastica.ann_realize_id_is_affine`, `EulerElastica.not_exists_affine_mul_fin2`,
  `EulerElastica.not_exists_ann_realize_id_mul_fin2`, `EulerElastica.productMultNet`,
  `EulerElastica.productMultNet_eval_id`, `EulerElastica.exists_multNet_eval_id_mul_fin2`.
- **Weighted SPD norms, stride-4 neighbor differences, and discrete network loss**:
  `EulerElastica.weightedNormSq`, `EulerElastica.weightedNorm`,
  `EulerElastica.weightedNormSq_nonneg`, `EulerElastica.weightedNormSq_pos_of_ne_zero`,
  `EulerElastica.weightedNormSq_eq_zero_iff`, `EulerElastica.weightedNorm_nonneg`,
  `EulerElastica.weightedNorm_eq_zero_iff`, `EulerElastica.weightedNorm_smul`,
  `EulerElastica.weightedNormSq_cauchy_schwarz`, `EulerElastica.weightedNorm_add_le`,
  `EulerElastica.forwardShiftMatrix`, `EulerElastica.forwardShiftMatrix_pow_mulVec_apply`,
  `EulerElastica.neighborDiffMatrix`, `EulerElastica.neighborDiffMatrix_mulVec_apply_of_lt`,
  `EulerElastica.discreteWeightMatrix`, `EulerElastica.isSymm_discreteWeightMatrix`,
  `EulerElastica.weightedNormSq_discreteWeightMatrix`,
  `EulerElastica.posDef_discreteWeightMatrix`,
  `EulerElastica.posDef_discreteWeightMatrix_paper_configs`,
  `EulerElastica.exists_neg_not_posDef_discreteWeightMatrix`,
  `EulerElastica.nodeComponent`, `EulerElastica.nodeComponentEquiv`,
  `EulerElastica.finBlockFourEquiv`, `EulerElastica.packInternalNodes`,
  `EulerElastica.neighborDiffMatrix_packInternalNodes_apply`,
  `EulerElastica.dotProduct_packInternalNodes_self`, `EulerElastica.appendBoundaryNodes`,
  `EulerElastica.appendBoundaryNodes_zero_error`, `EulerElastica.discreteNetLoss`,
  `EulerElastica.discreteNetLoss_nonneg`, `EulerElastica.discreteNetLoss_mono`,
  `EulerElastica.discreteNetLoss_zero_gamma`,
  `EulerElastica.discreteNetLoss_zero_eq_overallRootMeanSquareError_sq`,
  `EulerElastica.discreteNetLoss_eq_zero_iff`.

## Source correspondence

From `mainV2.tex` (`arXiv:2312.00644v2`):

- `\label{secdeeplearning}`, `\label{eq:fnncomposition}` (Eq. 8), `\label{eq:mlpnn}` (Eq. 9):
  `layerComp`, `continuous_layerComp`, `contDiff_layerComp`, `mlpLayer`,
  `mlpLayer_eq_comp_eval`, `continuous_mlpLayer`, `contDiff_mlpLayer`,
  `contDiff_mlpLayer_tanh`, `contDiff_ann_realize_tanh`.
- `\label{eq:mseloss}`: `empiricalMSE`, `empiricalMSE_nonneg`, `empiricalMSE_eq_zero_iff`,
  `isMinOn_empiricalMSE_of_exact`.
- `\label{eq:gd}`, Section 4.1 (line 329), and Section 5.1 (line 471): `gdStep`,
  `gdStep_of_gradient_eq_zero`, `hasDerivAt_loss_gdStep`,
  `hasDerivAt_loss_gdStep_neg_of_gradient_ne_zero`, `discreteAdamParams`,
  `discreteAdamParams_isAdmissible`, `continuousAdamParams`,
  `continuousAdamParams_isAdmissible`.
- `\label{sec:other_nns}`, `\label{eq:fistStepMult}`, `\label{eq:lastStepMult}`:
  `MultNet`, `MultNet.multU`, `MultNet.multV`, `MultNet.multHidden`, `MultNet.multGate`,
  `MultNet.eval`, `MultNet.contDiff_eval`, `MultNet.contDiff_eval_tanh`,
  `multGateComb_mem_Icc`, `MultNet.multHidden_succ_mem_Icc`, `abs_tanh_le_one`,
  `MultNet.abs_multHidden_le_three`, `MultNet.paramCount`, `ann_realize_id_is_affine`,
  `not_exists_affine_mul_fin2`, `not_exists_ann_realize_id_mul_fin2`, `productMultNet`,
  `productMultNet_eval_id`.
- `\label{nndiscrete}`, `\label{lossdiscrete}` (Eq. 11): `weightedNormSq`, `weightedNorm`,
  `weightedNormSq_cauchy_schwarz`, `weightedNorm_add_le`, `forwardShiftMatrix`,
  `neighborDiffMatrix`, `discreteWeightMatrix`, `posDef_discreteWeightMatrix`,
  `exists_neg_not_posDef_discreteWeightMatrix`, `packInternalNodes`,
  `neighborDiffMatrix_packInternalNodes_apply`, `appendBoundaryNodes`,
  `appendBoundaryNodes_zero_error`, `discreteNetLoss`, `discreteNetLoss_nonneg`,
  `discreteNetLoss_mono`, `discreteNetLoss_zero_gamma`, `discreteNetLoss_eq_zero_iff`.
- `\label{app2}` (Tables 5, 7, and 9; Section 4.1 line 369):
  `posDef_discreteWeightMatrix_paper_configs`, `MultNet.paramCount_table7_qCont`,
  `MultNet.paramCount_table9_thetaCont`.

-/

@[expose] public section

namespace Papers.arxiv_2312_00644

/-! ### Section 3: Feedforward Composition, MLP Layers, Empirical MSE, and Gradient Descent -/

section FeedforwardFoundations

/-- Sequential left-to-right composition `f_{ℓ-1} ∘ ⋯ ∘ f_0` of `ℓ` homogeneous transformations
`f : Fin ℓ → (α → α)` applied to an input `x : α`. -/
def layerComp {α : Type*} {ℓ : ℕ} (f : Fin ℓ → α → α) (x : α) : α :=
  Fin.foldl ℓ (fun acc j ↦ f j acc) x

lemma layerComp_def {α : Type*} {ℓ : ℕ} (f : Fin ℓ → α → α) (x : α) :
    layerComp f x = Fin.foldl ℓ (fun acc j ↦ f j acc) x := rfl
@[simp, grind =] lemma layerComp_zero {α : Type*} (f : Fin 0 → α → α) (x : α) :
    layerComp f x = x := rfl

/-- Unfolding the final transformation of `layerComp` on `ℓ + 1` layers. -/
theorem layerComp_succ_last {α : Type*} {ℓ : ℕ} (f : Fin (ℓ + 1) → α → α) (x : α) :
    layerComp f x = f (Fin.last ℓ) (layerComp (fun j ↦ f j.castSucc) x) :=
  Fin.foldl_succ_last (fun acc j ↦ f j acc) x

/-- Unfolding the first transformation of `layerComp` on `ℓ + 1` layers. -/
theorem layerComp_succ_first {α : Type*} {ℓ : ℕ} (f : Fin (ℓ + 1) → α → α) (x : α) :
    layerComp f x = layerComp (fun j ↦ f j.succ) (f 0 x) :=
  Fin.foldl_succ (fun acc j ↦ f j acc) x

/-- If every layer `f j` is continuous on `α`, then `layerComp f` is continuous. -/
theorem continuous_layerComp {α : Type*} [TopologicalSpace α] {ℓ : ℕ}
    {f : Fin ℓ → α → α} (hf : ∀ j, Continuous (f j)) : Continuous (layerComp f) := by
  induction ℓ with
  | zero => exact continuous_id
  | succ ℓ ih =>
    rw [show layerComp f = f (Fin.last ℓ) ∘ layerComp (fun j ↦ f j.castSucc) from
      funext (layerComp_succ_last f)]
    exact (hf (Fin.last ℓ)).comp (ih fun j ↦ hf j.castSucc)

/-- If every layer `f j` on `Fin d → ℝ` is `ContDiff ℝ k`, then `layerComp f` is `ContDiff ℝ k`. -/
theorem contDiff_layerComp {d ℓ : ℕ} {k : WithTop ℕ∞}
    {f : Fin ℓ → (Fin d → ℝ) → (Fin d → ℝ)} (hf : ∀ j, ContDiff ℝ k (f j)) :
    ContDiff ℝ k (layerComp f) := by
  induction ℓ with
  | zero => exact contDiff_id
  | succ ℓ ih =>
    rw [show layerComp f = f (Fin.last ℓ) ∘ layerComp (fun j ↦ f j.castSucc) from
      funext (layerComp_succ_last f)]
    exact (hf (Fin.last ℓ)).comp (ih fun j ↦ hf j.castSucc)

/-- Single multi-layer perceptron (MLP) layer `x ↦ σ(A x + b)` mapping `Fin m → ℝ` to `Fin n → ℝ`
via an affine transformation `(A, b)` followed by coordinatewise activation `σ`. -/
def mlpLayer (σ : ℝ → ℝ) {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (x : Fin m → ℝ) : Fin n → ℝ :=
  NeuralNetwork.multidimAct σ (A.mulVec x + b)

lemma mlpLayer_def (σ : ℝ → ℝ) {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (x : Fin m → ℝ) : mlpLayer σ A b x = NeuralNetwork.multidimAct σ (A.mulVec x + b) := rfl
@[simp, grind =] lemma mlpLayer_apply (σ : ℝ → ℝ) {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (x : Fin m → ℝ) (i : Fin n) :
    mlpLayer σ A b x i = σ ((A.mulVec x) i + b i) := rfl

/-- For any `L : NeuralNetwork.AffineLayer m n`, `mlpLayer σ L.weight L.bias` coincides with
`NeuralNetwork.multidimAct σ ∘ L.eval`. -/
theorem mlpLayer_eq_comp_eval (σ : ℝ → ℝ) {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    mlpLayer σ L.weight L.bias = NeuralNetwork.multidimAct σ ∘ L.eval := by
  ext x i
  rw [mlpLayer_apply, Function.comp_apply, NeuralNetwork.multidimAct_apply,
    NeuralNetwork.AffineLayer.eval_apply]

/-- Compatibility with `NeuralNetwork.ANNChain.realize`: prepending `head` to `tail` evaluates
`tail.realize σ` on `mlpLayer σ head.weight head.bias x`. -/
theorem annChain_realize_cons_eq_mlpLayer (σ : ℝ → ℝ) {m k n : ℕ}
    (head : NeuralNetwork.AffineLayer m k) (tail : NeuralNetwork.ANNChain k n) (x : Fin m → ℝ) :
    (NeuralNetwork.ANNChain.cons head tail).realize σ x =
      tail.realize σ (mlpLayer σ head.weight head.bias x) := by
  rw [NeuralNetwork.ANNChain.realize_cons, mlpLayer_eq_comp_eval, Function.comp_apply]

/-- If the scalar activation `σ : ℝ → ℝ` is continuous, then `mlpLayer σ A b` is continuous. -/
theorem continuous_mlpLayer {σ : ℝ → ℝ} (hσ : Continuous σ) {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) : Continuous (mlpLayer σ A b) := by
  let L : NeuralNetwork.AffineLayer m n := ⟨A, b⟩
  change Continuous (mlpLayer σ L.weight L.bias)
  rw [mlpLayer_eq_comp_eval]
  exact (NeuralNetwork.continuous_multidimAct hσ).comp L.continuous_eval

/-- If `σ : ℝ → ℝ` is `ContDiff ℝ k`, then `mlpLayer σ A b` is `ContDiff ℝ k`. -/
theorem contDiff_mlpLayer {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ) {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) : ContDiff ℝ k (mlpLayer σ A b) := by
  let L : NeuralNetwork.AffineLayer m n := ⟨A, b⟩
  change ContDiff ℝ k (mlpLayer σ L.weight L.bias)
  rw [mlpLayer_eq_comp_eval]
  exact (NeuralNetwork.contDiff_multidimAct hσ).comp L.contDiff_eval

/-- Every `Real.tanh`-activated MLP layer is smooth (`C^∞`). -/
theorem contDiff_mlpLayer_tanh {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) :
    ContDiff ℝ ⊤ (mlpLayer Real.tanh A b) :=
  contDiff_mlpLayer NeuralNetwork.contDiff_tanh A b

/-- Every `Real.tanh`-activated `Φ : NeuralNetwork.ANN` realizes a smooth (`C^∞`) map. -/
theorem contDiff_ann_realize_tanh (Φ : NeuralNetwork.ANN) :
    ContDiff ℝ ⊤ (Φ.realize Real.tanh) :=
  Φ.contDiff_realize_tanh

end FeedforwardFoundations

section EmpiricalMSE

variable {M : ℕ} {X F : Type*}

/-- Empirical mean squared error `(1 / M) * ∑ i, ‖f (x i) - y i‖ ^ 2` of `f : X → F` over `M`
training pairs `(x i, y i)`. When `M = 0`, real division totalizes `1 / 0` to `0`; faithfulness
requires `0 < M`. -/
noncomputable def empiricalMSE [SeminormedAddCommGroup F]
    (x : Fin M → X) (y : Fin M → F) (f : X → F) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M, ‖f (x i) - y i‖ ^ 2

lemma empiricalMSE_def [SeminormedAddCommGroup F] (x : Fin M → X) (y : Fin M → F) (f : X → F) :
    empiricalMSE x y f = (1 / (M : ℝ)) * ∑ i : Fin M, ‖f (x i) - y i‖ ^ 2 := rfl

/-- `empiricalMSE` is always nonnegative. -/
theorem empiricalMSE_nonneg [SeminormedAddCommGroup F]
    (x : Fin M → X) (y : Fin M → F) (f : X → F) : 0 ≤ empiricalMSE x y f :=
  mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Any map `f` matching all target values `y i` at `x i` has zero `empiricalMSE`. -/
theorem empiricalMSE_eq_zero_of_exact [SeminormedAddCommGroup F]
    (x : Fin M → X) (y : Fin M → F) {f : X → F} (hf : ∀ i : Fin M, f (x i) = y i) :
    empiricalMSE x y f = 0 := by
  rw [empiricalMSE_def]
  have hterm : ∀ i : Fin M, ‖f (x i) - y i‖ ^ 2 = 0 := fun i ↦ by simp [hf i]
  simp [hterm]

/-- On a normed target space `F` with `0 < M` samples, `empiricalMSE` vanishes if and only if
`f (x i) = y i` for every sample `i : Fin M`. -/
theorem empiricalMSE_eq_zero_iff [NormedAddCommGroup F] (hM : 0 < M)
    (x : Fin M → X) (y : Fin M → F) (f : X → F) :
    empiricalMSE x y f = 0 ↔ ∀ i : Fin M, f (x i) = y i := by
  have hfac : (1 / (M : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
  rw [empiricalMSE_def, mul_eq_zero, or_iff_right hfac,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Any map matching `y i` at every `x i` is a global minimizer of `empiricalMSE x y`. -/
theorem isMinOn_empiricalMSE_of_exact [SeminormedAddCommGroup F]
    (x : Fin M → X) (y : Fin M → F) {f : X → F} (hf : ∀ i : Fin M, f (x i) = y i) :
    IsMinOn (empiricalMSE x y) Set.univ f := fun g _ ↦ by
  rw [empiricalMSE_eq_zero_of_exact x y hf]
  exact empiricalMSE_nonneg x y g

end EmpiricalMSE

section GradientDescentAndAdam

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Single gradient descent parameter update `ρ ↦ ρ - η • gradient loss ρ` with learning rate
`η : ℝ` on a complete real inner product space `P`. When `loss` is not differentiable at `ρ`,
`gradient loss ρ` defaults to `0` and `gdStep` fixes `ρ`. -/
noncomputable def gdStep (η : ℝ) (loss : P → ℝ) (ρ : P) : P :=
  ρ - η • gradient loss ρ

lemma gdStep_def (η : ℝ) (loss : P → ℝ) (ρ : P) : gdStep η loss ρ = ρ - η • gradient loss ρ := rfl
@[simp, grind =] lemma gdStep_zero_lr (loss : P → ℝ) (ρ : P) : gdStep 0 loss ρ = ρ := by
  simp [gdStep_def]
/-- Any stationary parameter `gradient loss ρ = 0` is a fixed point of `gdStep η loss` for every
step size `η`. -/
@[simp, grind =] theorem gdStep_of_gradient_eq_zero (η : ℝ) {loss : P → ℝ} {ρ : P}
    (hg : gradient loss ρ = 0) : gdStep η loss ρ = ρ := by
  simp [gdStep_def, hg]

/-- Exact first-order rate of change of `loss` along the gradient descent ray `η ↦ gdStep η loss ρ`
at `η = 0`: for any differentiable `loss` at `ρ`, the directional derivative equals
`-‖gradient loss ρ‖ ^ 2`. -/
theorem hasDerivAt_loss_gdStep {loss : P → ℝ} {ρ : P} (hloss : DifferentiableAt ℝ loss ρ) :
    HasDerivAt (fun η : ℝ ↦ loss (gdStep η loss ρ)) (-‖gradient loss ρ‖ ^ 2) 0 := by
  have hsub : HasDerivAt ((fun _ : ℝ ↦ ρ) - fun η : ℝ ↦ id η • gradient loss ρ)
      (0 - (1 : ℝ) • gradient loss ρ) 0 :=
    (hasDerivAt_const (0 : ℝ) ρ).sub ((hasDerivAt_id (0 : ℝ)).smul_const (gradient loss ρ))
  have hray : HasDerivAt (fun η : ℝ ↦ gdStep η loss ρ) (-gradient loss ρ) 0 := by
    convert hsub using 1 <;> [rfl; simp]
  have hcomp := hloss.hasFDerivAt.comp_hasDerivAt_of_eq 0 hray (gdStep_zero_lr loss ρ).symm
  have hval : (fderiv ℝ loss ρ) (-gradient loss ρ) = -‖gradient loss ρ‖ ^ 2 := by
    rw [← inner_gradient_left, inner_neg_right, real_inner_self_eq_norm_sq]
  rwa [hval] at hcomp

/-- Strict first-order descent at any non-stationary parameter `gradient loss ρ ≠ 0`: `loss` is
automatically differentiable at `ρ`, and the derivative of `η ↦ loss (gdStep η loss ρ)` at `0` is
`-‖gradient loss ρ‖ ^ 2 < 0`. -/
theorem hasDerivAt_loss_gdStep_neg_of_gradient_ne_zero {loss : P → ℝ} {ρ : P}
    (hg : gradient loss ρ ≠ 0) :
    HasDerivAt (fun η : ℝ ↦ loss (gdStep η loss ρ)) (-‖gradient loss ρ‖ ^ 2) 0 ∧
      -‖gradient loss ρ‖ ^ 2 < 0 := by
  have hdiff : DifferentiableAt ℝ loss ρ := by
    by_contra hnd; exact hg (gradient_eq_zero_of_not_differentiableAt hnd)
  exact ⟨hasDerivAt_loss_gdStep hdiff,
    by linarith [sq_pos_of_pos (norm_pos_iff.mpr hg)]⟩

end GradientDescentAndAdam

/-- Adam optimizer hyperparameters for discrete-network training (`lr = 10⁻³`, with moment decays
`β₁ = 0.9`, `β₂ = 0.999`, and stabilizer `ε = 10⁻⁸`). -/
noncomputable def discreteAdamParams : Optimization.AdamParams :=
  Optimization.adamDefaultParams

lemma discreteAdamParams_def : discreteAdamParams = Optimization.adamDefaultParams := rfl
@[simp, grind =] lemma discreteAdamParams_lr : discreteAdamParams.lr = 1 / 1000 :=
  Optimization.adamDefaultParams_lr

/-- The discrete-network Adam training configuration (`lr = 10⁻³`) is admissible. -/
theorem discreteAdamParams_isAdmissible : discreteAdamParams.IsAdmissible :=
  Optimization.adamDefaultParams_isAdmissible

/-- Adam optimizer hyperparameters for continuous-network training (`lr = 5 × 10⁻³`, with moment
decays `β₁ = 0.9`, `β₂ = 0.999`, and stabilizer `ε = 10⁻⁸`). -/
noncomputable def continuousAdamParams : Optimization.AdamParams where
  lr := 5 / 1000
  beta1 := 9 / 10
  beta2 := 999 / 1000
  eps := 1 / 100000000

lemma continuousAdamParams_def :
    continuousAdamParams =
      { lr := 5 / 1000, beta1 := 9 / 10, beta2 := 999 / 1000, eps := 1 / 100000000 } := rfl
@[simp, grind =] lemma continuousAdamParams_lr : continuousAdamParams.lr = 5 / 1000 := rfl

/-- The continuous-network Adam training configuration (`lr = 5 × 10⁻³`) is admissible. -/
theorem continuousAdamParams_isAdmissible : continuousAdamParams.IsAdmissible := by
  rw [Optimization.AdamParams.isAdmissible_iff, continuousAdamParams_def]; norm_num

/-! ### Appendix A & B: Multiplicative Neural Network Architecture (`MULT`) -/

section MultiplicativeNetwork

/-- Parameter bundle `ρ = {W₁, b₁, W₂, b₂, W₃, b₃, (W_j^z, b_j^z)_{j=1}^ℓ, W, b}` of the
multiplicative neural network (`MULT`) with input dimension `dIn`, hidden width `dHidden`,
output dimension `dOut`, and `ℓ` multiplicative gating blocks. -/
@[ext]
structure MultNet (dIn dHidden dOut ℓ : ℕ) where
  /-- First input encoding weight matrix `W₁ ∈ ℝ^{dHidden × dIn}`. -/
  w1 : Matrix (Fin dHidden) (Fin dIn) ℝ
  /-- Second input encoding weight matrix `W₂ ∈ ℝ^{dHidden × dIn}`. -/
  w2 : Matrix (Fin dHidden) (Fin dIn) ℝ
  /-- Initial hidden-state weight matrix `W₃ ∈ ℝ^{dHidden × dIn}`. -/
  w3 : Matrix (Fin dHidden) (Fin dIn) ℝ
  /-- First input encoding bias `b₁ ∈ ℝ^{dHidden}`. -/
  b1 : Fin dHidden → ℝ
  /-- Second input encoding bias `b₂ ∈ ℝ^{dHidden}`. -/
  b2 : Fin dHidden → ℝ
  /-- Initial hidden-state bias `b₃ ∈ ℝ^{dHidden}`. -/
  b3 : Fin dHidden → ℝ
  /-- Gating weight matrices `W_j^z ∈ ℝ^{dHidden × dHidden}` for `j = 1, …, ℓ`. -/
  wz : Fin ℓ → Matrix (Fin dHidden) (Fin dHidden) ℝ
  /-- Gating bias vectors `b_j^z ∈ ℝ^{dHidden}` for `j = 1, …, ℓ`. -/
  bz : Fin ℓ → Fin dHidden → ℝ
  /-- Output affine weight matrix `W ∈ ℝ^{dOut × dHidden}`. -/
  wOut : Matrix (Fin dOut) (Fin dHidden) ℝ
  /-- Output affine bias vector `b ∈ ℝ^{dOut}`. -/
  bOut : Fin dOut → ℝ

namespace MultNet

section ForwardAndSmoothness

variable {dIn dHidden dOut ℓ : ℕ}

/-- First multiplicative branch `U = σ(W₁ x + b₁)` of a `MultNet`. -/
def multU (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ) (x : Fin dIn → ℝ) : Fin dHidden → ℝ :=
  mlpLayer σ net.w1 net.b1 x

lemma multU_def (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ) (x : Fin dIn → ℝ) :
    net.multU σ x = mlpLayer σ net.w1 net.b1 x := rfl
@[simp, grind =] lemma multU_apply (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ)
    (x : Fin dIn → ℝ) (r : Fin dHidden) :
    net.multU σ x r = σ ((net.w1.mulVec x) r + net.b1 r) := rfl

/-- Second multiplicative branch `V = σ(W₂ x + b₂)` of a `MultNet`. -/
def multV (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ) (x : Fin dIn → ℝ) : Fin dHidden → ℝ :=
  mlpLayer σ net.w2 net.b2 x

lemma multV_def (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ) (x : Fin dIn → ℝ) :
    net.multV σ x = mlpLayer σ net.w2 net.b2 x := rfl
@[simp, grind =] lemma multV_apply (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ)
    (x : Fin dIn → ℝ) (r : Fin dHidden) :
    net.multV σ x r = σ ((net.w2.mulVec x) r + net.b2 r) := rfl

/-- Hidden-state sequence `H_1, …, H_{ℓ+1}` (indexed by `Fin (ℓ + 1)`) of a `MultNet`, initialized
at `H_1 = σ(W₃ x + b₃)` and updated by `H_{j+2} = (1 - Z_{j+1}) ⊙ U + Z_{j+1} ⊙ V`. -/
def multHidden (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ) (x : Fin dIn → ℝ)
    (j : Fin (ℓ + 1)) : Fin dHidden → ℝ :=
  go j.1 (Nat.le_of_lt_succ j.2)
where
  /-- Recursive helper computing hidden state `H_{k+1}` for `k ≤ ℓ`. -/
  go : (k : ℕ) → k ≤ ℓ → Fin dHidden → ℝ
    | 0, _ => mlpLayer σ net.w3 net.b3 x
    | k + 1, hk =>
      let prev := go k (Nat.le_of_succ_le hk)
      let z := mlpLayer σ (net.wz ⟨k, hk⟩) (net.bz ⟨k, hk⟩) prev
      fun r ↦ (1 - z r) * net.multU σ x r + z r * net.multV σ x r

/-- Gating vector `Z_j = σ(W_j^z H_j + b_j^z)` at block `j : Fin ℓ` of a `MultNet`. -/
def multGate (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ) (x : Fin dIn → ℝ)
    (j : Fin ℓ) : Fin dHidden → ℝ :=
  mlpLayer σ (net.wz j) (net.bz j) (net.multHidden σ x j.castSucc)

lemma multGate_def (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ) (x : Fin dIn → ℝ) (j : Fin ℓ) :
    net.multGate σ x j = mlpLayer σ (net.wz j) (net.bz j) (net.multHidden σ x j.castSucc) := rfl
@[simp, grind =] lemma multGate_apply (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ)
    (x : Fin dIn → ℝ) (j : Fin ℓ) (r : Fin dHidden) :
    net.multGate σ x j r =
      σ (((net.wz j).mulVec (net.multHidden σ x j.castSucc)) r + net.bz j r) := rfl
@[simp, grind =] theorem multHidden_zero (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ)
    (x : Fin dIn → ℝ) : net.multHidden σ x 0 = mlpLayer σ net.w3 net.b3 x := rfl
@[simp, grind =] theorem multHidden_succ (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ)
    (x : Fin dIn → ℝ) (j : Fin ℓ) :
    net.multHidden σ x j.succ = fun r ↦
      (1 - net.multGate σ x j r) * net.multU σ x r + net.multGate σ x j r * net.multV σ x r := rfl

/-- Forward output `f_ρ^{MULT}(x) = W H_{ℓ+1} + b` of a `MultNet`. -/
def eval (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ) (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  net.wOut.mulVec (net.multHidden σ x (Fin.last ℓ)) + net.bOut

lemma eval_def (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ) (x : Fin dIn → ℝ) :
    net.eval σ x = net.wOut.mulVec (net.multHidden σ x (Fin.last ℓ)) + net.bOut := rfl
@[simp, grind =] lemma eval_apply (σ : ℝ → ℝ) (net : MultNet dIn dHidden dOut ℓ)
    (x : Fin dIn → ℝ) (i : Fin dOut) :
    net.eval σ x i = (net.wOut.mulVec (net.multHidden σ x (Fin.last ℓ))) i + net.bOut i := rfl

/-- Smoothness of `MultNet.multU` when `σ` is `ContDiff ℝ k`. -/
theorem contDiff_multU {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (net : MultNet dIn dHidden dOut ℓ) : ContDiff ℝ k (net.multU σ) :=
  contDiff_mlpLayer hσ net.w1 net.b1

/-- Smoothness of `MultNet.multV` when `σ` is `ContDiff ℝ k`. -/
theorem contDiff_multV {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (net : MultNet dIn dHidden dOut ℓ) : ContDiff ℝ k (net.multV σ) :=
  contDiff_mlpLayer hσ net.w2 net.b2

private lemma contDiff_multHiddenGo {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (net : MultNet dIn dHidden dOut ℓ) :
    ∀ (m : ℕ) (hm : m ≤ ℓ), ContDiff ℝ k (fun x ↦ multHidden.go σ net x m hm)
  | 0, _ => contDiff_mlpLayer hσ net.w3 net.b3
  | m + 1, hm => by
    have hprev := contDiff_multHiddenGo hσ net m (Nat.le_of_succ_le hm)
    have hz := (contDiff_mlpLayer hσ (net.wz ⟨m, hm⟩) (net.bz ⟨m, hm⟩)).comp hprev
    refine contDiff_pi.mpr fun r ↦ ?_
    have hzr := (contDiff_apply ℝ (fun _ : Fin dHidden ↦ ℝ) r).comp hz
    have hur := (contDiff_apply ℝ (fun _ : Fin dHidden ↦ ℝ) r).comp (net.contDiff_multU hσ)
    have hvr := (contDiff_apply ℝ (fun _ : Fin dHidden ↦ ℝ) r).comp (net.contDiff_multV hσ)
    exact ((contDiff_const.sub hzr).mul hur).add (hzr.mul hvr)

/-- Smoothness of every hidden state `x ↦ net.multHidden σ x j` when `σ` is `ContDiff ℝ k`. -/
theorem contDiff_multHidden {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (net : MultNet dIn dHidden dOut ℓ) (j : Fin (ℓ + 1)) :
    ContDiff ℝ k (fun x ↦ net.multHidden σ x j) :=
  contDiff_multHiddenGo hσ net j.1 (Nat.le_of_lt_succ j.2)

/-- Smoothness of every gating block `x ↦ net.multGate σ x j` when `σ` is `ContDiff ℝ k`. -/
theorem contDiff_multGate {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (net : MultNet dIn dHidden dOut ℓ) (j : Fin ℓ) : ContDiff ℝ k (fun x ↦ net.multGate σ x j) :=
  (contDiff_mlpLayer hσ (net.wz j) (net.bz j)).comp (net.contDiff_multHidden hσ j.castSucc)

/-- Smoothness of the `MultNet` forward map `net.eval σ` when `σ` is `ContDiff ℝ k`. -/
theorem contDiff_eval {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (net : MultNet dIn dHidden dOut ℓ) : ContDiff ℝ k (net.eval σ) := by
  let L : NeuralNetwork.AffineLayer dHidden dOut := ⟨net.wOut, net.bOut⟩
  change ContDiff ℝ k (L.eval ∘ fun x ↦ net.multHidden σ x (Fin.last ℓ))
  exact L.contDiff_eval.comp (net.contDiff_multHidden hσ (Fin.last ℓ))

/-- Every `Real.tanh`-activated `MultNet` realizes a smooth (`C^∞`) map. -/
theorem contDiff_eval_tanh (net : MultNet dIn dHidden dOut ℓ) :
    ContDiff ℝ ⊤ (net.eval Real.tanh) :=
  net.contDiff_eval NeuralNetwork.contDiff_tanh

end ForwardAndSmoothness

end MultNet

/-- Convex-hull property of a `[0, 1]` multiplicative gate: whenever `z ∈ [0, 1]`, the gated
combination `(1 - z) * u + z * v` lies in `[min u v, max u v]`. -/
theorem multGateComb_mem_Icc {z u v : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (1 - z) * u + z * v ∈ Set.Icc (min u v) (max u v) := by
  rcases hz with ⟨hz0, hz1⟩
  exact ⟨by nlinarith [min_le_left u v, min_le_right u v],
    by nlinarith [le_max_left u v, le_max_right u v]⟩

/-- If `net.multGate σ x j r ∈ [0, 1]`, then `net.multHidden σ x j.succ r` lies in the interval
spanned by `net.multU σ x r` and `net.multV σ x r`. -/
theorem MultNet.multHidden_succ_mem_Icc {dIn dHidden dOut ℓ : ℕ} {σ : ℝ → ℝ}
    (net : MultNet dIn dHidden dOut ℓ) (x : Fin dIn → ℝ) (j : Fin ℓ) (r : Fin dHidden)
    (hz : net.multGate σ x j r ∈ Set.Icc (0 : ℝ) 1) :
    net.multHidden σ x j.succ r ∈
      Set.Icc (min (net.multU σ x r) (net.multV σ x r))
        (max (net.multU σ x r) (net.multV σ x r)) :=
  multGateComb_mem_Icc hz

/-- The hyperbolic tangent activation satisfies `|Real.tanh t| ≤ 1` for every `t : ℝ`. -/
theorem abs_tanh_le_one (t : ℝ) : |Real.tanh t| ≤ 1 := by
  rw [Real.tanh_eq]
  have hp : 0 < Real.exp t := Real.exp_pos t
  have hm : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hden : 0 < Real.exp t + Real.exp (-t) := add_pos hp hm
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform depth-independent hidden-state bound for `MultNet`: whenever `|σ t| ≤ 1` for all
`t : ℝ`, every hidden coordinate `|net.multHidden σ x j r|` is at most `3`, uniformly across all
depths `ℓ`, layer indices `j : Fin (ℓ + 1)`, coordinates `r`, weights `net`, and inputs `x`. -/
theorem MultNet.abs_multHidden_le_three {dIn dHidden dOut ℓ : ℕ} {σ : ℝ → ℝ}
    (hσ : ∀ t : ℝ, |σ t| ≤ 1) (net : MultNet dIn dHidden dOut ℓ)
    (x : Fin dIn → ℝ) (j : Fin (ℓ + 1)) (r : Fin dHidden) :
    |net.multHidden σ x j r| ≤ 3 := by
  cases j using Fin.cases with
  | zero =>
    rw [MultNet.multHidden_zero, mlpLayer_apply]
    exact (hσ _).trans (by norm_num)
  | succ k =>
    rw [MultNet.multHidden_succ]
    have hz : |net.multGate σ x k r| ≤ 1 := hσ _
    have hu : |net.multU σ x r| ≤ 1 := hσ _
    have hv : |net.multV σ x r| ≤ 1 := hσ _
    have h1z : |1 - net.multGate σ x k r| ≤ 2 := by
      have htri := abs_sub (1 : ℝ) (net.multGate σ x k r); rw [abs_one] at htri; linarith
    calc
      |(1 - net.multGate σ x k r) * net.multU σ x r +
          net.multGate σ x k r * net.multV σ x r|
        ≤ |1 - net.multGate σ x k r| * |net.multU σ x r| +
            |net.multGate σ x k r| * |net.multV σ x r| := by
          simpa only [abs_mul] using
            abs_add_le ((1 - net.multGate σ x k r) * net.multU σ x r)
              (net.multGate σ x k r * net.multV σ x r)
      _ ≤ 2 * 1 + 1 * 1 :=
        add_le_add (mul_le_mul h1z hu (abs_nonneg _) (by norm_num))
          (mul_le_mul hz hv (abs_nonneg _) zero_le_one)
      _ = 3 := by norm_num

/-- Uniform depth-independent hidden-state bound `|net.multHidden Real.tanh x j r| ≤ 3`. -/
theorem MultNet.abs_multHidden_tanh_le_three {dIn dHidden dOut ℓ : ℕ}
    (net : MultNet dIn dHidden dOut ℓ) (x : Fin dIn → ℝ) (j : Fin (ℓ + 1)) (r : Fin dHidden) :
    |net.multHidden Real.tanh x j r| ≤ 3 :=
  net.abs_multHidden_le_three abs_tanh_le_one x j r

/-- Total number of scalar parameters in `MultNet dIn dHidden dOut ℓ`, summing the three input
affine blocks `(W₁, b₁), (W₂, b₂), (W₃, b₃)`, the `ℓ` gating blocks `(W_j^z, b_j^z)`, and the
output affine block `(W, b)`. -/
def MultNet.paramCount (dIn dHidden dOut ℓ : ℕ) : ℕ :=
  3 * (dHidden * dIn + dHidden) + ℓ * (dHidden * dHidden + dHidden) + (dOut * dHidden + dOut)

lemma MultNet.paramCount_def (dIn dHidden dOut ℓ : ℕ) :
    MultNet.paramCount dIn dHidden dOut ℓ =
      3 * (dHidden * dIn + dHidden) + ℓ * (dHidden * dHidden + dHidden) +
        (dOut * dHidden + dOut) := rfl

/-- Decomposition of `MultNet.paramCount` into `AffineLayer.paramCount` across the constituent
affine blocks of `net : MultNet dIn dHidden dOut ℓ`. -/
theorem MultNet.paramCount_eq_sum_affineLayers {dIn dHidden dOut ℓ : ℕ}
    (net : MultNet dIn dHidden dOut ℓ) :
    MultNet.paramCount dIn dHidden dOut ℓ =
      (NeuralNetwork.AffineLayer.mk net.w1 net.b1).paramCount +
        (NeuralNetwork.AffineLayer.mk net.w2 net.b2).paramCount +
        (NeuralNetwork.AffineLayer.mk net.w3 net.b3).paramCount +
        (∑ j : Fin ℓ, (NeuralNetwork.AffineLayer.mk (net.wz j) (net.bz j)).paramCount) +
        (NeuralNetwork.AffineLayer.mk net.wOut net.bOut).paramCount := by
  simp only [MultNet.paramCount_def, NeuralNetwork.AffineLayer.paramCount_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Exact parameter count `71,446` of a multiplicative network `MultNet 9 106 2 6` (`dIn = 9`,
`dHidden = 106`, `dOut = 2`, `ℓ = 6`). -/
theorem MultNet.paramCount_table7_qCont : MultNet.paramCount 9 106 2 6 = 71446 := by decide

/-- Exact parameter count `28,131` of a multiplicative network `MultNet 3 58 1 8` (`dIn = 3`,
`dHidden = 58`, `dOut = 1`, `ℓ = 8`). -/
theorem MultNet.paramCount_table9_thetaCont : MultNet.paramCount 3 58 1 8 = 28131 := by decide

/-! #### Multiplicative Expressivity Separation over Linear-Activation MLPs -/

private lemma annChain_realize_id_is_affineLayer {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    ∃ L : NeuralNetwork.AffineLayer m n, ∀ x : Fin m → ℝ, c.realize id x = L.eval x := by
  induction c with
  | single L => exact ⟨L, fun _ ↦ rfl⟩
  | cons head tail ih =>
    rcases ih with ⟨Ltail, hLtail⟩
    refine ⟨Ltail.comp head, fun x ↦ ?_⟩
    rw [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.multidimAct_id, hLtail,
      NeuralNetwork.AffineLayer.eval_comp]

/-- Every feedforward `NeuralNetwork.ANN` with identity activation `σ = id` collapses to a single
affine transformation `x ↦ A.mulVec x + b`. -/
theorem ann_realize_id_is_affine (Φ : NeuralNetwork.ANN) :
    ∃ (A : Matrix (Fin Φ.outDim) (Fin Φ.inDim) ℝ) (b : Fin Φ.outDim → ℝ),
      ∀ x : Fin Φ.inDim → ℝ, Φ.realize id x = A.mulVec x + b := by
  obtain ⟨L, hL⟩ := annChain_realize_id_is_affineLayer Φ.chain
  refine ⟨L.weight, L.bias, fun x ↦ ?_⟩
  rcases Φ with ⟨inDim, outDim, chain⟩
  rw [NeuralNetwork.ANN.realize_mk, hL x, L.eval_def]

/-- No affine transformation `(Fin 2 → ℝ) → (Fin 1 → ℝ)` can represent the bilinear coordinate
product `x ↦ (fun _ ↦ x 0 * x 1)`. -/
theorem not_exists_affine_mul_fin2 :
    ¬ ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ),
      ∀ x : Fin 2 → ℝ, A.mulVec x + b = fun _ ↦ x 0 * x 1 := by
  rintro ⟨A, b, hAb⟩
  have evalAt : ∀ u v : ℝ, A 0 0 * u + A 0 1 * v + b 0 = u * v := fun u v ↦ by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_assoc] using congrFun (hAb ![u, v]) 0
  linarith [evalAt 0 0, evalAt 1 0, evalAt 0 1, evalAt 1 1]

/-- No feedforward `NeuralNetwork.ANN` of arbitrary depth and width with input dimension `2`,
output dimension `1`, and identity activation `σ = id` can realize `x ↦ (fun _ ↦ x 0 * x 1)`. -/
theorem not_exists_ann_realize_id_mul_fin2 :
    ¬ ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 1),
      ∀ x : Fin 2 → ℝ, Φ.realizeAt id hin hout x = fun _ ↦ x 0 * x 1 := by
  rintro ⟨⟨inDim, outDim, chain⟩, hin, hout, hΦ⟩
  simp only at hin hout; subst hin; subst hout
  obtain ⟨A, b, hAb⟩ := ann_realize_id_is_affine ⟨2, 1, chain⟩
  exact not_exists_affine_mul_fin2 ⟨A, b, fun x ↦ (hAb x).symm.trans (hΦ x)⟩

/-- Explicit minimal `MultNet 2 1 1 1` realizing the exact bilinear product `x 0 * x 1` under the
identity activation `σ = id`, via `U(x) = 0`, `V(x) = x 0`, and `Z₁(x) = H₁(x) = x 1`. -/
def productMultNet : MultNet 2 1 1 1 where
  w1 := 0
  w2 := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  w3 := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  b1 := 0
  b2 := 0
  b3 := 0
  wz := fun _ ↦ 1
  bz := 0
  wOut := 1
  bOut := 0

/-- Under `σ = id`, `productMultNet` computes the exact product `x 0 * x 1` for all `x`. -/
theorem productMultNet_eval_id (x : Fin 2 → ℝ) :
    productMultNet.eval id x 0 = x 0 * x 1 := by
  have hlast : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [MultNet.eval_apply, hlast, MultNet.multHidden_succ]
  simp [productMultNet, Matrix.mulVec, dotProduct]
  ring

/-- Existence witness separating `MultNet` from linear-activation feedforward MLPs. -/
theorem exists_multNet_eval_id_mul_fin2 :
    ∃ net : MultNet 2 1 1 1, ∀ x : Fin 2 → ℝ, net.eval id x 0 = x 0 * x 1 :=
  ⟨productMultNet, productMultNet_eval_id⟩

end MultiplicativeNetwork

/-! ### Section 4: Weighted SPD Norms, Neighbor-Difference Matrix, and Discrete Network Loss -/

section WeightedNorm

variable {d : ℕ}

/-- Weighted quadratic form `vᵀ W v = dotProduct v (W.mulVec v)` on `Fin d → ℝ`. -/
def weightedNormSq (W : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  dotProduct v (W.mulVec v)

lemma weightedNormSq_def (W : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    weightedNormSq W v = dotProduct v (W.mulVec v) := rfl

/-- Weighted norm `‖v‖_W = √(vᵀ W v)` associated with `W : Matrix (Fin d) (Fin d) ℝ`. When
`vᵀ W v < 0`, `Real.sqrt` totalizes to `0`; genuine norm properties require `W.PosDef`. -/
noncomputable def weightedNorm (W : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (weightedNormSq W v)

lemma weightedNorm_def (W : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    weightedNorm W v = Real.sqrt (weightedNormSq W v) := rfl
@[simp, grind =] lemma weightedNormSq_zero (W : Matrix (Fin d) (Fin d) ℝ) :
    weightedNormSq W 0 = 0 := by simp [weightedNormSq_def]
@[simp, grind =] lemma weightedNorm_zero (W : Matrix (Fin d) (Fin d) ℝ) :
    weightedNorm W 0 = 0 := by simp [weightedNorm_def]
@[simp, grind =] lemma weightedNormSq_smul (W : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : Fin d → ℝ) : weightedNormSq W (c • v) = c ^ 2 * weightedNormSq W v := by
  simp only [weightedNormSq_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring
@[simp, grind =] lemma weightedNormSq_neg (W : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    weightedNormSq W (-v) = weightedNormSq W v := by simpa using weightedNormSq_smul W (-1) v

private lemma dotProduct_mulVec_symm {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm)
    (u v : Fin d → ℝ) : dotProduct u (W.mulVec v) = dotProduct v (W.mulVec u) := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hW.eq]

private lemma weightedNormSq_linear_comb {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsSymm)
    (a b : ℝ) (u v : Fin d → ℝ) :
    weightedNormSq W (a • u + b • v) =
      a ^ 2 * weightedNormSq W u + 2 * a * b * dotProduct u (W.mulVec v) +
        b ^ 2 * weightedNormSq W v := by
  simp only [weightedNormSq_def, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_mulVec_symm hW v u]; ring

/-- Nonnegativity of `weightedNormSq W v` for a positive semidefinite matrix `W`. -/
theorem weightedNormSq_nonneg_of_posSemidef {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W.PosSemidef) (v : Fin d → ℝ) : 0 ≤ weightedNormSq W v := by
  simpa [weightedNormSq_def] using hW.dotProduct_mulVec_nonneg v

/-- Nonnegativity `0 ≤ weightedNormSq W v` for any positive definite matrix `W`. -/
theorem weightedNormSq_nonneg {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) (v : Fin d → ℝ) :
    0 ≤ weightedNormSq W v :=
  weightedNormSq_nonneg_of_posSemidef hW.posSemidef v

/-- Strict positivity `0 < weightedNormSq W v` for `W.PosDef` and `v ≠ 0`. -/
theorem weightedNormSq_pos_of_ne_zero {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef)
    {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < weightedNormSq W v := by
  simpa [weightedNormSq_def] using hW.dotProduct_mulVec_pos hv

/-- Definiteness of `weightedNormSq`: for `W.PosDef`, `weightedNormSq W v = 0 ↔ v = 0`. -/
theorem weightedNormSq_eq_zero_iff {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef)
    (v : Fin d → ℝ) : weightedNormSq W v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ by simp [hv]⟩
  by_contra hv; exact (weightedNormSq_pos_of_ne_zero hW hv).ne' h

/-- Nonnegativity `0 ≤ weightedNorm W v`. -/
theorem weightedNorm_nonneg (W : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    0 ≤ weightedNorm W v := Real.sqrt_nonneg _

/-- For `W.PosDef`, `(weightedNorm W v) ^ 2 = weightedNormSq W v`. -/
theorem weightedNorm_sq {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) (v : Fin d → ℝ) :
    weightedNorm W v ^ 2 = weightedNormSq W v := Real.sq_sqrt (weightedNormSq_nonneg hW v)

/-- Definiteness of `weightedNorm`: for `W.PosDef`, `weightedNorm W v = 0 ↔ v = 0`. -/
theorem weightedNorm_eq_zero_iff {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) (v : Fin d → ℝ) :
    weightedNorm W v = 0 ↔ v = 0 := by
  rw [weightedNorm_def, Real.sqrt_eq_zero (weightedNormSq_nonneg hW v),
    weightedNormSq_eq_zero_iff hW]

/-- Absolute homogeneity `‖c • v‖_W = |c| * ‖v‖_W`. -/
theorem weightedNorm_smul (W : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (v : Fin d → ℝ) :
    weightedNorm W (c • v) = |c| * weightedNorm W v := by
  rw [weightedNorm_def, weightedNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← weightedNorm_def]

/-- Cauchy–Schwarz inequality `(uᵀ W v)² ≤ (uᵀ W u) (vᵀ W v)` for `W.PosDef`. -/
theorem weightedNormSq_cauchy_schwarz {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef)
    (u v : Fin d → ℝ) :
    dotProduct u (W.mulVec v) ^ 2 ≤ weightedNormSq W u * weightedNormSq W v := by
  have hsymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hW.isHermitian
  by_cases hv : v = 0
  · simp [hv]
  · have hBv : 0 < weightedNormSq W v := weightedNormSq_pos_of_ne_zero hW hv
    set s := dotProduct u (W.mulVec v); set b := weightedNormSq W v
    have hnonneg : 0 ≤ weightedNormSq W (b • u + (-s) • v) := weightedNormSq_nonneg hW _
    rw [weightedNormSq_linear_comb hsymm b (-s) u v,
      show b ^ 2 * weightedNormSq W u + 2 * b * (-s) * s + (-s) ^ 2 * b =
        b * (weightedNormSq W u * b - s ^ 2) by ring] at hnonneg
    linarith [nonneg_of_mul_nonneg_right hnonneg hBv]

/-- Subadditivity (triangle inequality) `‖u + v‖_W ≤ ‖u‖_W + ‖v‖_W` for `W.PosDef`. -/
theorem weightedNorm_add_le {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.PosDef) (u v : Fin d → ℝ) :
    weightedNorm W (u + v) ≤ weightedNorm W u + weightedNorm W v := by
  have hsymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hW.isHermitian
  have hprod : dotProduct u (W.mulVec v) ≤ weightedNorm W u * weightedNorm W v := by
    calc
      dotProduct u (W.mulVec v) ≤ |dotProduct u (W.mulVec v)| := le_abs_self _
      _ = Real.sqrt (dotProduct u (W.mulVec v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (weightedNormSq W u * weightedNormSq W v) :=
        Real.sqrt_le_sqrt (weightedNormSq_cauchy_schwarz hW u v)
      _ = weightedNorm W u * weightedNorm W v :=
        Real.sqrt_mul (weightedNormSq_nonneg hW u) (weightedNormSq W v)
  have hexp : weightedNormSq W (u + v) =
      weightedNormSq W u + 2 * dotProduct u (W.mulVec v) + weightedNormSq W v := by
    simpa using weightedNormSq_linear_comb hsymm 1 1 u v
  have hsq : weightedNorm W (u + v) ^ 2 ≤ (weightedNorm W u + weightedNorm W v) ^ 2 := by
    rw [weightedNorm_sq hW, hexp, add_sq, weightedNorm_sq hW, weightedNorm_sq hW]; linarith
  nlinarith [weightedNorm_nonneg W (u + v), weightedNorm_nonneg W u, weightedNorm_nonneg W v]

end WeightedNorm

section ShiftAndWeightMatrices

/-- Superdiagonal forward shift matrix `S ∈ ℝ^{d × d}` with `S_{i, j} = 1` when `i + 1 = j` and
`0` otherwise. -/
def forwardShiftMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0

lemma forwardShiftMatrix_def (d : ℕ) :
    forwardShiftMatrix d = Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0 := rfl
@[simp, grind =] lemma forwardShiftMatrix_apply (d : ℕ) (i j : Fin d) :
    forwardShiftMatrix d i j = if i.1 + 1 = j.1 then 1 else 0 := rfl

/-- Single-step action of `forwardShiftMatrix d` on `v : Fin d → ℝ`. -/
theorem forwardShiftMatrix_mulVec_apply {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    (forwardShiftMatrix d).mulVec v i = if h : i.1 + 1 < d then v ⟨i.1 + 1, h⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
    · simp
    · intro j _ hj; simp [show i.1 + 1 ≠ j.1 from fun heq ↦ hj (Fin.ext heq.symm)]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 + 1 ≠ j.1 by omega]

/-- Iterated forward-shift action: `((forwardShiftMatrix d ^ k).mulVec v) i` equals
`v ⟨i.1 + k, _⟩` when `i.1 + k < d`, and `0` otherwise. -/
theorem forwardShiftMatrix_pow_mulVec_apply {d : ℕ} (k : ℕ) (v : Fin d → ℝ) (i : Fin d) :
    (forwardShiftMatrix d ^ k).mulVec v i = if h : i.1 + k < d then v ⟨i.1 + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero => simp [i.2]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, forwardShiftMatrix_mulVec_apply]
    split_ifs with h1 hk
    · rw [ih ⟨i.1 + 1, h1⟩]
      split_ifs with h2
      · exact congrArg v (Fin.ext (by dsimp only; omega))
      · dsimp only at h2; omega
    · rw [ih ⟨i.1 + 1, h1⟩]
      split_ifs with h2
      · dsimp only at h2; omega
      · rfl
    · omega
    · rfl

/-- Stride-4 neighbor difference matrix `G = S⁴ - I ∈ ℝ^{d × d}`, pairing each internal-node
state component with the corresponding component of the next internal node. -/
def neighborDiffMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  forwardShiftMatrix d ^ 4 - 1

lemma neighborDiffMatrix_def (d : ℕ) : neighborDiffMatrix d = forwardShiftMatrix d ^ 4 - 1 := rfl

/-- General coordinate formula for `(neighborDiffMatrix d).mulVec v`. -/
theorem neighborDiffMatrix_mulVec_apply {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    (neighborDiffMatrix d).mulVec v i =
      (if h : i.1 + 4 < d then v ⟨i.1 + 4, h⟩ else 0) - v i := by
  rw [neighborDiffMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec,
    forwardShiftMatrix_pow_mulVec_apply]

/-- Neighboring-node difference property: whenever `i + 4 < d`, `(G v)_i = v_{i + 4} - v_i`. -/
theorem neighborDiffMatrix_mulVec_apply_of_lt {d : ℕ} (v : Fin d → ℝ) (i : Fin d)
    (hi : i.1 + 4 < d) : (neighborDiffMatrix d).mulVec v i = v ⟨i.1 + 4, hi⟩ - v i := by
  rw [neighborDiffMatrix_mulVec_apply]; split_ifs; rfl

/-- Discrete loss weight matrix `W = I + γ Gᵀ G ∈ ℝ^{d × d}` combining L² fidelity with
stride-4 neighbor-difference regularization weighted by `γ : ℝ`. -/
def discreteWeightMatrix (d : ℕ) (γ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + γ • ((neighborDiffMatrix d).transpose * neighborDiffMatrix d)

lemma discreteWeightMatrix_def (d : ℕ) (γ : ℝ) :
    discreteWeightMatrix d γ =
      1 + γ • ((neighborDiffMatrix d).transpose * neighborDiffMatrix d) := rfl
@[simp, grind =] lemma discreteWeightMatrix_zero (d : ℕ) : discreteWeightMatrix d 0 = 1 := by
  simp [discreteWeightMatrix_def]

/-- `discreteWeightMatrix d γ` is symmetric for every dimension `d : ℕ` and every `γ : ℝ`. -/
theorem isSymm_discreteWeightMatrix (d : ℕ) (γ : ℝ) : (discreteWeightMatrix d γ).IsSymm := by
  rw [Matrix.IsSymm, discreteWeightMatrix_def, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Exact quadratic-form decomposition `vᵀ (I + γ Gᵀ G) v = vᵀ v + γ (G v)ᵀ (G v)`. -/
theorem weightedNormSq_discreteWeightMatrix {d : ℕ} (γ : ℝ) (v : Fin d → ℝ) :
    weightedNormSq (discreteWeightMatrix d γ) v =
      dotProduct v v +
        γ * dotProduct ((neighborDiffMatrix d).mulVec v) ((neighborDiffMatrix d).mulVec v) := by
  rw [weightedNormSq_def, discreteWeightMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Positive definiteness of `W = I + γ Gᵀ G`: for every dimension `d : ℕ` and every `γ ≥ 0`,
`(discreteWeightMatrix d γ).PosDef` holds. -/
theorem posDef_discreteWeightMatrix (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (discreteWeightMatrix d γ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_discreteWeightMatrix d γ)) fun v hv ↦ ?_
  change 0 < weightedNormSq (discreteWeightMatrix d γ) v
  rw [weightedNormSq_discreteWeightMatrix]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hv_pos : 0 < dotProduct v v :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact add_pos_of_pos_of_nonneg hv_pos
    (mul_nonneg hγ (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _))

/-- Positive definiteness of `discreteWeightMatrix 196 γ` (`4 * (50 - 1) = 196`) at regularization
weights `γ = 3.853 × 10⁻³` and `γ = 7.323 × 10⁻³`. -/
theorem posDef_discreteWeightMatrix_paper_configs :
    (discreteWeightMatrix 196 (3853 / 1000000)).PosDef ∧
      (discreteWeightMatrix 196 (7323 / 1000000)).PosDef :=
  ⟨posDef_discreteWeightMatrix 196 (by norm_num), posDef_discreteWeightMatrix 196 (by norm_num)⟩

private def firstBasisVec (d : ℕ) : Fin d → ℝ :=
  fun i ↦ if i.1 = 0 then 1 else 0

private lemma firstBasisVec_ne_zero {d : ℕ} (hd : 1 ≤ d) : firstBasisVec d ≠ 0 := fun h0 ↦ by
  have h := congrFun h0 ⟨0, hd⟩; simp [firstBasisVec] at h

private lemma weightedNormSq_discreteWeightMatrix_firstBasisVec {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) :
    weightedNormSq (discreteWeightMatrix d γ) (firstBasisVec d) = 1 + γ := by
  let v₀ := firstBasisVec d
  have hv₀_dot : dotProduct v₀ v₀ = 1 := by
    rw [dotProduct, Finset.sum_eq_single ⟨0, hd⟩]
    · simp [v₀, firstBasisVec]
    · intro j _ hj; simp [v₀, firstBasisVec, show j.1 ≠ 0 from fun heq ↦ hj (Fin.ext heq)]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have hGv₀ : (neighborDiffMatrix d).mulVec v₀ = -v₀ := by
    ext i; rw [neighborDiffMatrix_mulVec_apply, Pi.neg_apply]
    have hshift : (if h : i.1 + 4 < d then v₀ ⟨i.1 + 4, h⟩ else 0) = 0 := by
      split_ifs with h <;> [simp [v₀, firstBasisVec]; rfl]
    rw [hshift, zero_sub]
  rw [weightedNormSq_discreteWeightMatrix, hGv₀, neg_dotProduct_neg, hv₀_dot, mul_one]

/-- Sharpness of `0 ≤ γ` in `posDef_discreteWeightMatrix`: whenever `1 ≤ d`, there exists
`γ < 0` for which `discreteWeightMatrix d γ` is not positive definite. -/
theorem exists_neg_not_posDef_discreteWeightMatrix {d : ℕ} (hd : 1 ≤ d) :
    ∃ γ < (0 : ℝ), ¬ (discreteWeightMatrix d γ).PosDef := by
  refine ⟨-2, by norm_num, fun hpd ↦ ?_⟩
  have hpos := weightedNormSq_pos_of_ne_zero hpd (firstBasisVec_ne_zero hd)
  rw [weightedNormSq_discreteWeightMatrix_firstBasisVec hd (-2)] at hpos; linarith

end ShiftAndWeightMatrices

/-! ### Internal-Node Packing, Boundary Post-Processing, and Discrete Weighted MSE Loss -/

section DiscreteLossAndPacking

/-- Extract scalar component `c ∈ {0, 1, 2, 3}` of a planar position-tangent pair
`(q, dq) ∈ ℝ² × ℝ²`, ordered as `(q 0, q 1, dq 0, dq 1)`. -/
def nodeComponent (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ
  | ⟨0, _⟩ => p.1 0
  | ⟨1, _⟩ => p.1 1
  | ⟨2, _⟩ => p.2 0
  | ⟨3, _⟩ => p.2 1

@[simp, grind =] lemma nodeComponent_zero
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : nodeComponent p 0 = p.1 0 := rfl
@[simp, grind =] lemma nodeComponent_one
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : nodeComponent p 1 = p.1 1 := rfl
@[simp, grind =] lemma nodeComponent_two
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : nodeComponent p 2 = p.2 0 := rfl
@[simp, grind =] lemma nodeComponent_three
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : nodeComponent p 3 = p.2 1 := rfl

@[simp, grind =] lemma nodeComponent_add
    (p q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (c : Fin 4) :
    nodeComponent (p + q) c = nodeComponent p c + nodeComponent q c := by
  match c with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

@[simp, grind =] lemma nodeComponent_smul (a : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (c : Fin 4) :
    nodeComponent (a • p) c = a * nodeComponent p c := by
  match c with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-- Linear equivalence between a planar position-tangent pair `(q, dq) ∈ ℝ² × ℝ²` and its
4-component coordinate vector `(q 0, q 1, dq 0, dq 1) ∈ ℝ^4`. -/
def nodeComponentEquiv :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := nodeComponent
  invFun v := (WithLp.toLp 2 ![v 0, v 1], WithLp.toLp 2 ![v 2, v 3])
  map_add' p q := funext (nodeComponent_add p q)
  map_smul' a p := funext (nodeComponent_smul a p)
  left_inv p := by
    ext ⟨j, hj⟩ <;> (rcases j with _ | _ | j <;> [rfl; rfl; omega])
  right_inv v := by
    ext ⟨c, hc⟩; rcases c with _ | _ | _ | _ | c <;> [rfl; rfl; rfl; rfl; omega]

@[simp, grind =] lemma nodeComponentEquiv_apply
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (c : Fin 4) :
    nodeComponentEquiv p c = nodeComponent p c := rfl

@[simp, grind =] lemma nodeComponentEquiv_symm_apply (v : Fin 4 → ℝ) :
    nodeComponentEquiv.symm v = (WithLp.toLp 2 ![v 0, v 1], WithLp.toLp 2 ![v 2, v 3]) := rfl

/-- Block-indexing equivalence `Fin m × Fin 4 ≃ Fin (4 * m)` mapping `(k, c)` to `4 * k + c`. -/
def finBlockFourEquiv (m : ℕ) : Fin m × Fin 4 ≃ Fin (4 * m) where
  toFun kc := ⟨4 * kc.1.1 + kc.2.1, by omega⟩
  invFun idx := (⟨idx.1 / 4, by omega⟩, ⟨idx.1 % 4, by omega⟩)
  left_inv _ := Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  right_inv _ := Fin.ext (by dsimp only; omega)

@[simp, grind =] lemma finBlockFourEquiv_apply (m : ℕ) (kc : Fin m × Fin 4) :
    finBlockFourEquiv m kc = ⟨4 * kc.1.1 + kc.2.1, by omega⟩ := rfl

@[simp, grind =] lemma finBlockFourEquiv_symm_apply (m : ℕ) (idx : Fin (4 * m)) :
    (finBlockFourEquiv m).symm idx = (⟨idx.1 / 4, by omega⟩, ⟨idx.1 % 4, by omega⟩) := rfl

/-- Linear equivalence packing `m` internal-node planar position-tangent pairs
`((q_1, q'_1), …, (q_m, q'_m))` into a flat vector `y ∈ ℝ^{4m}`. -/
def packInternalNodes (m : ℕ) :
    (Fin m → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (Fin (4 * m) → ℝ) where
  toFun y idx :=
    let kc := (finBlockFourEquiv m).symm idx
    nodeComponent (y kc.1) kc.2
  invFun v k := nodeComponentEquiv.symm fun c ↦ v (finBlockFourEquiv m (k, c))
  map_add' _ _ := by ext idx; exact nodeComponent_add _ _ _
  map_smul' a _ := by ext idx; exact nodeComponent_smul a _ _
  left_inv y := by
    ext k : 1
    have hfun : (fun c : Fin 4 ↦
        nodeComponent (y ((finBlockFourEquiv m).symm (finBlockFourEquiv m (k, c))).1)
          ((finBlockFourEquiv m).symm (finBlockFourEquiv m (k, c))).2) =
        nodeComponentEquiv (y k) := by
      ext c; rw [(finBlockFourEquiv m).symm_apply_apply]; rfl
    change nodeComponentEquiv.symm (fun c ↦
      nodeComponent (y ((finBlockFourEquiv m).symm (finBlockFourEquiv m (k, c))).1)
        ((finBlockFourEquiv m).symm (finBlockFourEquiv m (k, c))).2) = y k
    rw [hfun, LinearEquiv.symm_apply_apply]
  right_inv v := by
    ext idx
    change nodeComponentEquiv (nodeComponentEquiv.symm fun c ↦
      v (finBlockFourEquiv m (((finBlockFourEquiv m).symm idx).1, c)))
      ((finBlockFourEquiv m).symm idx).2 = v idx
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg v ((finBlockFourEquiv m).apply_symm_apply idx)

@[simp, grind =] lemma packInternalNodes_apply_block {m : ℕ}
    (y : Fin m → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (k : Fin m) (c : Fin 4) (h : 4 * k.1 + c.1 < 4 * m) :
    packInternalNodes m y ⟨4 * k.1 + c.1, h⟩ = nodeComponent (y k) c := by
  have hsymm : (finBlockFourEquiv m).symm ⟨4 * k.1 + c.1, h⟩ = (k, c) :=
    (finBlockFourEquiv m).symm_apply_eq.mpr rfl
  change nodeComponent (y ((finBlockFourEquiv m).symm ⟨4 * k.1 + c.1, h⟩).1)
    ((finBlockFourEquiv m).symm ⟨4 * k.1 + c.1, h⟩).2 = nodeComponent (y k) c
  rw [hsymm]

@[simp, grind =] lemma packInternalNodes_symm_apply {m : ℕ}
    (v : Fin (4 * m) → ℝ) (k : Fin m) :
    (packInternalNodes m).symm v k =
      nodeComponentEquiv.symm (fun c ↦ v (finBlockFourEquiv m (k, c))) := rfl

/-- Stride-4 neighbor difference on packed internal nodes: for every internal node `k : Fin m`
with `k + 1 < m` and every component `c : Fin 4`, `neighborDiffMatrix (4 * m)` evaluates at
`4 * k + c` to the exact component difference between node `k + 1` and node `k`. -/
theorem neighborDiffMatrix_packInternalNodes_apply {m : ℕ}
    (y : Fin m → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (k : Fin m) (hk : k.1 + 1 < m) (c : Fin 4) :
    (neighborDiffMatrix (4 * m)).mulVec (packInternalNodes m y) ⟨4 * k.1 + c.1, by omega⟩ =
      nodeComponent (y ⟨k.1 + 1, hk⟩) c - nodeComponent (y k) c := by
  have hi : (4 * k.1 + c.1) + 4 < 4 * m := by omega
  rw [neighborDiffMatrix_mulVec_apply_of_lt _ _ hi]
  have hidx : (⟨(4 * k.1 + c.1) + 4, hi⟩ : Fin (4 * m)) =
      ⟨4 * (⟨k.1 + 1, hk⟩ : Fin m).1 + c.1, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hidx, packInternalNodes_apply_block, packInternalNodes_apply_block]

/-- Euclidean norm isometric identity for `packInternalNodes`: the squared Euclidean dot product
of `packInternalNodes m y` equals the sum of squared planar position and tangent norms across all
`m` internal nodes. -/
theorem dotProduct_packInternalNodes_self {m : ℕ}
    (y : Fin m → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    dotProduct (packInternalNodes m y) (packInternalNodes m y) =
      ∑ k : Fin m, (‖(y k).1‖ ^ 2 + ‖(y k).2‖ ^ 2) := by
  rw [dotProduct, ← (finBlockFourEquiv m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [finBlockFourEquiv, Equiv.coe_fn_mk, packInternalNodes_apply_block, Fin.sum_univ_four,
    nodeComponent_zero, nodeComponent_one, nodeComponent_two, nodeComponent_three,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ring

/-- Post-processing trajectory assembly placing exact left boundary conditions `(q0, dq0)` at
node `0`, `m` predicted internal states at nodes `1, …, m`, and exact right boundary conditions
`(qN, dqN)` at node `m + 1`. -/
def appendBoundaryNodes {m : ℕ} (q0 dq0 qN dqN : EuclideanSpace ℝ (Fin 2))
    (internal : Fin m → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (idx : Fin (m + 2)) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  if h0 : idx.1 = 0 then (q0, dq0)
  else if hlt : idx.1 < m + 1 then internal ⟨idx.1 - 1, by omega⟩
  else (qN, dqN)

lemma appendBoundaryNodes_def {m : ℕ} (q0 dq0 qN dqN : EuclideanSpace ℝ (Fin 2))
    (internal : Fin m → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (idx : Fin (m + 2)) :
    appendBoundaryNodes q0 dq0 qN dqN internal idx =
      if h0 : idx.1 = 0 then (q0, dq0)
      else if hlt : idx.1 < m + 1 then internal ⟨idx.1 - 1, by omega⟩
      else (qN, dqN) := rfl
@[simp, grind =] theorem appendBoundaryNodes_zero {m : ℕ}
    (q0 dq0 qN dqN : EuclideanSpace ℝ (Fin 2))
    (internal : Fin m → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    appendBoundaryNodes q0 dq0 qN dqN internal 0 = (q0, dq0) := rfl
@[simp, grind =] theorem appendBoundaryNodes_last {m : ℕ}
    (q0 dq0 qN dqN : EuclideanSpace ℝ (Fin 2))
    (internal : Fin m → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    appendBoundaryNodes q0 dq0 qN dqN internal (Fin.last (m + 1)) = (qN, dqN) := by
  simp [appendBoundaryNodes_def]

@[simp, grind =] theorem appendBoundaryNodes_internal {m : ℕ}
    (q0 dq0 qN dqN : EuclideanSpace ℝ (Fin 2))
    (internal : Fin m → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (k : Fin m) :
    appendBoundaryNodes q0 dq0 qN dqN internal k.castSucc.succ = internal k := by
  rw [appendBoundaryNodes_def]
  split_ifs with h0 hlt
  · simp [Fin.val_succ] at h0
  · exact congrArg internal (Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc]))
  · exfalso; simp only [Fin.val_succ, Fin.val_castSucc] at hlt; omega

/-- Zero endpoint error after boundary post-processing: any predicted internal profile `pred` and
reference internal profile `target` sharing boundary data `(q0, dq0, qN, dqN)` agree identically
at both boundary nodes `0` and `Fin.last (m + 1)`. -/
theorem appendBoundaryNodes_zero_error {m : ℕ} (q0 dq0 qN dqN : EuclideanSpace ℝ (Fin 2))
    (pred target : Fin m → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    appendBoundaryNodes q0 dq0 qN dqN pred 0 -
        appendBoundaryNodes q0 dq0 qN dqN target 0 = 0 ∧
      appendBoundaryNodes q0 dq0 qN dqN pred (Fin.last (m + 1)) -
        appendBoundaryNodes q0 dq0 qN dqN target (Fin.last (m + 1)) = 0 := by
  rw [appendBoundaryNodes_zero, appendBoundaryNodes_zero, appendBoundaryNodes_last,
    appendBoundaryNodes_last, sub_self, sub_self]
  exact ⟨rfl, rfl⟩

/-- Weighted discrete-network mean squared error
`(1 / (4 * M * m)) * ∑ i, ‖qNet (x i) - y i‖_W²` over `M` boundary-condition inputs `x i ∈ ℝ^8`
and `m = N - 1` internal nodes `y i ∈ ℝ^{4m}`, weighted by `W = discreteWeightMatrix (4 * m) γ`.
When `M = 0` or `m = 0`, real division totalizes `1 / 0` to `0`; faithfulness requires `0 < M` and
`0 < m`. -/
noncomputable def discreteNetLoss {M m : ℕ} (γ : ℝ) (x : Fin M → Fin 8 → ℝ)
    (y : Fin M → Fin (4 * m) → ℝ) (qNet : (Fin 8 → ℝ) → Fin (4 * m) → ℝ) : ℝ :=
  (1 / (4 * (M : ℝ) * (m : ℝ))) *
    ∑ i : Fin M, weightedNormSq (discreteWeightMatrix (4 * m) γ) (qNet (x i) - y i)

lemma discreteNetLoss_def {M m : ℕ} (γ : ℝ) (x : Fin M → Fin 8 → ℝ)
    (y : Fin M → Fin (4 * m) → ℝ) (qNet : (Fin 8 → ℝ) → Fin (4 * m) → ℝ) :
    discreteNetLoss γ x y qNet =
      (1 / (4 * (M : ℝ) * (m : ℝ))) *
        ∑ i : Fin M, weightedNormSq (discreteWeightMatrix (4 * m) γ) (qNet (x i) - y i) := rfl

/-- Nonnegativity `0 ≤ discreteNetLoss γ x y qNet` whenever `0 ≤ γ`. -/
theorem discreteNetLoss_nonneg {M m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (x : Fin M → Fin 8 → ℝ)
    (y : Fin M → Fin (4 * m) → ℝ) (qNet : (Fin 8 → ℝ) → Fin (4 * m) → ℝ) :
    0 ≤ discreteNetLoss γ x y qNet := by
  rw [discreteNetLoss_def]
  have hfac : 0 ≤ 1 / (4 * (M : ℝ) * (m : ℝ)) :=
    div_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M)) (Nat.cast_nonneg m))
  exact mul_nonneg hfac (Finset.sum_nonneg fun i _ ↦
    weightedNormSq_nonneg (posDef_discreteWeightMatrix (4 * m) hγ) (qNet (x i) - y i))

/-- Monotonicity of `discreteNetLoss` in the neighbor-difference regularization weight `γ`:
`γ₁ ≤ γ₂ → discreteNetLoss γ₁ x y qNet ≤ discreteNetLoss γ₂ x y qNet`. -/
theorem discreteNetLoss_mono {M m : ℕ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (x : Fin M → Fin 8 → ℝ)
    (y : Fin M → Fin (4 * m) → ℝ) (qNet : (Fin 8 → ℝ) → Fin (4 * m) → ℝ) :
    discreteNetLoss γ₁ x y qNet ≤ discreteNetLoss γ₂ x y qNet := by
  rw [discreteNetLoss_def, discreteNetLoss_def]
  have hfac : 0 ≤ 1 / (4 * (M : ℝ) * (m : ℝ)) :=
    div_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M)) (Nat.cast_nonneg m))
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hfac
  rw [weightedNormSq_discreteWeightMatrix, weightedNormSq_discreteWeightMatrix]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right hγ (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)) _

/-- At `γ = 0`, `discreteNetLoss` coincides with the unweighted componentwise mean squared error
across all `M` samples and `4 * m` output coordinates. -/
theorem discreteNetLoss_zero_gamma {M m : ℕ} (x : Fin M → Fin 8 → ℝ)
    (y : Fin M → Fin (4 * m) → ℝ) (qNet : (Fin 8 → ℝ) → Fin (4 * m) → ℝ) :
    discreteNetLoss 0 x y qNet =
      (1 / (4 * (M : ℝ) * (m : ℝ))) *
        ∑ i : Fin M, ∑ j : Fin (4 * m), (qNet (x i) j - y i j) ^ 2 := by
  rw [discreteNetLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [discreteWeightMatrix_zero, weightedNormSq_def, Matrix.one_mulVec, dotProduct,
    Pi.sub_apply, sq]

/-- At `γ = 0`, `discreteNetLoss` equals the squared multi-output overall root mean square error
`NeuralNetwork.overallRootMeanSquareError (fun i ↦ qNet (x i)) y ^ 2`. -/
theorem discreteNetLoss_zero_eq_overallRootMeanSquareError_sq {M m : ℕ} (x : Fin M → Fin 8 → ℝ)
    (y : Fin M → Fin (4 * m) → ℝ) (qNet : (Fin 8 → ℝ) → Fin (4 * m) → ℝ) :
    discreteNetLoss 0 x y qNet =
      NeuralNetwork.overallRootMeanSquareError (fun i ↦ qNet (x i)) y ^ 2 := by
  rw [discreteNetLoss_zero_gamma, NeuralNetwork.overallRootMeanSquareError_eq_sqrt_double_sum]
  have hnum : 0 ≤ (∑ i : Fin M, ∑ j : Fin (4 * m), (qNet (x i) j - y i j) ^ 2) /
      ((Fintype.card (Fin M) : ℝ) * (Fintype.card (Fin (4 * m)) : ℝ)) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [Real.sq_sqrt hnum]
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Exact zero characterization of `discreteNetLoss`: for `0 < M`, `0 < m`, and `0 ≤ γ`,
`discreteNetLoss γ x y qNet = 0` if and only if `qNet (x i) = y i` for every sample `i : Fin M`. -/
theorem discreteNetLoss_eq_zero_iff {M m : ℕ} {γ : ℝ} (hM : 0 < M) (hm : 0 < m) (hγ : 0 ≤ γ)
    (x : Fin M → Fin 8 → ℝ) (y : Fin M → Fin (4 * m) → ℝ)
    (qNet : (Fin 8 → ℝ) → Fin (4 * m) → ℝ) :
    discreteNetLoss γ x y qNet = 0 ↔ ∀ i : Fin M, qNet (x i) = y i := by
  have hfac : 1 / (4 * (M : ℝ) * (m : ℝ)) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hM.ne'))
      (Nat.cast_ne_zero.mpr hm.ne'))
  have hpd : (discreteWeightMatrix (4 * m) γ).PosDef := posDef_discreteWeightMatrix (4 * m) hγ
  rw [discreteNetLoss_def, mul_eq_zero, or_iff_right hfac,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ weightedNormSq_nonneg hpd (qNet (x i) - y i)]
  simp only [Finset.mem_univ, forall_const, weightedNormSq_eq_zero_iff hpd, sub_eq_zero]

end DiscreteLossAndPacking

end Papers.arxiv_2312_00644
