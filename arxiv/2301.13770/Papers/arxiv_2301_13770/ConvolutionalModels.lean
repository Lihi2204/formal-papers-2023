module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Energy-Conserving Neural Network for Turbulence Closure Modeling",
   arXiv:2301.13770, https://arxiv.org/abs/2301.13770. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13770.ClosureFramework
public import PaperLib.NumericalAnalysis.CircularConvolution

/-!
# Circular Convolutional Closures, Shift Equivariance, Training Losses, and Baselines

Formalizes Sections 3.3–3.4, 4.1.1, 4.2 (architecture specification), and 4.3 (NRMSE and I-NRMSE
error metrics) of van Gastelen, Edeling, and Sanderse
(`arXiv:2301.13770`), building multi-layer 1D circular CNNs on `NeuralNetwork.circularConv1D`,
proving full periodic shift equivariance of the structure-preserving closure framework, and
formalizing the training losses, baseline closures (`CNN`, `SM`), and NRMSE evaluation metrics.

## Main declarations

- Multi-layer 1D circular CNN: `circularConvLayer` (`circularConvLayer_def`), `CircularCNN`,
  `CircularCNN.numHiddenLayers`, `CircularCNN.paramCount`, `CircularCNN.evalHidden`,
  `CircularCNN.eval`, `CircularCNN.eval_circShiftSeq`.
- Periodic shift equivariance and CNN closure operators: `circShiftZMod` (`circShiftZMod_def`),
  `circShiftZMod₂` (`circShiftZMod₂_def`), `periodicStencilMatrix_mulVec_circShiftZMod`,
  `closureCNNInput`, `closureCNNChannel`, `closureOperatorQ`, `closureOperatorK`,
  `extendedRHSFromOps_circShift`, `extendedRHS_cnn_circShift`.
- Training losses: `derivativeLoss`, `derivativeLoss_nonneg`, `trajectoryLoss`,
  `trajectoryLoss_nonneg`.
- Baseline closures and error metrics: `vanillaCNNClosure`, `discreteMomentum_vanillaCNNClosure`,
  `smagorinskyViscosity`, `smagorinskyClosure`, `discreteMomentum_smagorinskyClosure`,
  `weightedInner_smagorinskyClosure_nonpos`, `nrmse`, `nrmse_nonneg`, `integratedNrmse`,
  `integratedNrmse_nonneg`.
- End-to-end Burgers and KdV CNN closure systems: `burgersRHS_circShift`, `kdvRHS_circShift`,
  `burgersClosure_structure_preserving`, `kdvClosure_structure_preserving`, `burgersPaperCNN`,
  `burgersPaperCNN_nonvacuity`.

## Source correspondence

- `sections/framework.tex`:
  - : `CircularCNN`, `CircularCNN.numHiddenLayers`,
    `CircularCNN.paramCount`, `CircularCNN.eval`, `CircularCNN.eval_circShiftSeq`,
    `closureCNNInput`, `closureOperatorQ`, `closureOperatorK`, `extendedRHSFromOps_circShift`,
    `extendedRHS_cnn_circShift`.
  - , : `derivativeLoss`,
    `trajectoryLoss`.
- `sections/results.tex`:
  - Section 4.1.1: `vanillaCNNClosure`,
    `discreteMomentum_vanillaCNNClosure`.
  - Section 4.1.1 (Smagorinsky baseline, lines 22–25): `smagorinskyViscosity`,
    `smagorinskyClosure`, `discreteMomentum_smagorinskyClosure`,
    `weightedInner_smagorinskyClosure_nonpos`.
  - Section 4.2 & 4.5 (Burgers/KdV CNN architecture and structure preservation, lines 34, 161–187):
    `burgersRHS_circShift`, `kdvRHS_circShift`, `burgersClosure_structure_preserving`,
    `kdvClosure_structure_preserving`, `burgersPaperCNN`, `burgersPaperCNN_nonvacuity`.
  - Section 4.3 (NRMSE and I-NRMSE, lines 42, 48): `nrmse`, `integratedNrmse`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2301_13770

/-! ### Multi-Layer 1D Circular CNN and Cyclic Shift Equivariance -/

section CircularCNNModel

/-- Stride-`1` circular 1D convolutional layer with output length normalized to `T` via
`NeuralNetwork.convOutLen_one`. -/
def circularConvLayer {T K C N_f : ℕ} (hT : 0 < T) (hK : 0 < K)
    (W : NeuralNetwork.ConvKernel N_f K C) (φ : ℝ → ℝ)
    (X : Matrix (Fin T) (Fin C) ℝ) : Matrix (Fin T) (Fin N_f) ℝ :=
  Matrix.of fun i n ↦
    NeuralNetwork.circularConv1D 1 hT hK Nat.one_pos W φ X
      (i.cast (NeuralNetwork.convOutLen_one T).symm) n

lemma circularConvLayer_def {T K C N_f : ℕ} (hT : 0 < T) (hK : 0 < K)
    (W : NeuralNetwork.ConvKernel N_f K C) (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin C) ℝ) :
    circularConvLayer hT hK W φ X = Matrix.of fun i n ↦
      NeuralNetwork.circularConv1D 1 hT hK Nat.one_pos W φ X
        (i.cast (NeuralNetwork.convOutLen_one T).symm) n := by rfl

@[simp, grind =]
theorem circularConvLayer_apply {T K C N_f : ℕ} (hT : 0 < T) (hK : 0 < K)
    (W : NeuralNetwork.ConvKernel N_f K C) (φ : ℝ → ℝ) (X : Matrix (Fin T) (Fin C) ℝ)
    (i : Fin T) (n : Fin N_f) :
    circularConvLayer hT hK W φ X i n =
      NeuralNetwork.circularConv1D 1 hT hK Nat.one_pos W φ X
        (i.cast (NeuralNetwork.convOutLen_one T).symm) n := by rfl

private lemma circShiftEquiv_cast_convOutLen_one {T : ℕ} (δ : ℕ) (i : Fin T) :
    NeuralNetwork.circShiftEquiv (NeuralNetwork.convOutLen T 1) δ
        (i.cast (NeuralNetwork.convOutLen_one T).symm) =
      (NeuralNetwork.circShiftEquiv T δ i).cast (NeuralNetwork.convOutLen_one T).symm := by
  ext
  rw [← Int.ofNat_inj]
  simp only [Fin.val_cast, NeuralNetwork.circShiftEquiv_apply,
    NeuralNetwork.intCast_circularIndex, NeuralNetwork.convOutLen_one]

/-- Every stride-`1` circular convolutional layer commutes with cyclic sequence shifts for any
weights, biases, and activation function `φ`. -/
theorem circularConvLayer_circShiftSeq {T K C N_f : ℕ} (hT : 0 < T) (hK : 0 < K)
    (W : NeuralNetwork.ConvKernel N_f K C) (φ : ℝ → ℝ) (δ : ℕ)
    (X : Matrix (Fin T) (Fin C) ℝ) :
    circularConvLayer hT hK W φ (NeuralNetwork.circShiftSeq T C δ X) =
      NeuralNetwork.circShiftSeq T N_f δ (circularConvLayer hT hK W φ X) := by
  ext i n
  rw [circularConvLayer_apply, NeuralNetwork.circularConv1D_circShiftSeq,
    NeuralNetwork.circShiftSeq_apply, NeuralNetwork.circShiftSeq_apply,
    circularConvLayer_apply, circShiftEquiv_cast_convOutLen_one]

/-- Multi-layer 1D circular convolutional neural network with `inCh` input channels,
`hiddenLayers.length + 1` activated hidden layers of width `hiddenCh` (`inputLayer` followed by
each hidden-to-hidden kernel in `hiddenLayers`), `outCh` linear output channels, kernel width
`kerSize`, and hidden activation `activation`. -/
@[ext]
structure CircularCNN (inCh hiddenCh outCh kerSize : ℕ) where
  /-- First activated convolutional kernel mapping `inCh` channels to the first hidden layer of
  width `hiddenCh`. -/
  inputLayer : NeuralNetwork.ConvKernel hiddenCh kerSize inCh
  /-- Subsequent activated hidden-to-hidden convolutional kernels preserving `hiddenCh` channels
  (empty for 1 hidden layer, length 1 for 2 hidden layers, etc.). -/
  hiddenLayers : List (NeuralNetwork.ConvKernel hiddenCh kerSize hiddenCh)
  /-- Final linear convolutional kernel mapping `hiddenCh` channels to `outCh` output channels. -/
  outputLayer : NeuralNetwork.ConvKernel outCh kerSize hiddenCh
  /-- Pointwise activation applied after `inputLayer` and after each kernel in `hiddenLayers`. -/
  activation : ℝ → ℝ

/-- Number of activated hidden layers (`inputLayer` plus `hiddenLayers`). -/
def CircularCNN.numHiddenLayers {inCh hiddenCh outCh kerSize : ℕ}
    (net : CircularCNN inCh hiddenCh outCh kerSize) : ℕ :=
  net.hiddenLayers.length + 1

lemma CircularCNN.numHiddenLayers_def {inCh hiddenCh outCh kerSize : ℕ}
    (net : CircularCNN inCh hiddenCh outCh kerSize) :
    net.numHiddenLayers = net.hiddenLayers.length + 1 := by rfl

/-- Total number of trainable scalar weights and biases across all convolutional kernels of
`net`. -/
def CircularCNN.paramCount {inCh hiddenCh outCh kerSize : ℕ}
    (net : CircularCNN inCh hiddenCh outCh kerSize) : ℕ :=
  (inCh * kerSize + 1) * hiddenCh +
    net.hiddenLayers.length * ((hiddenCh * kerSize + 1) * hiddenCh) +
    (hiddenCh * kerSize + 1) * outCh

lemma CircularCNN.paramCount_def {inCh hiddenCh outCh kerSize : ℕ}
    (net : CircularCNN inCh hiddenCh outCh kerSize) :
    net.paramCount =
      (inCh * kerSize + 1) * hiddenCh +
        net.hiddenLayers.length * ((hiddenCh * kerSize + 1) * hiddenCh) +
        (hiddenCh * kerSize + 1) * outCh := by rfl

/-- Recursive evaluation of a list of hidden stride-`1` circular convolutional layers. -/
def CircularCNN.evalHidden {T hiddenCh kerSize : ℕ} (hT : 0 < T) (hK : 0 < kerSize)
    (σ : ℝ → ℝ) :
    List (NeuralNetwork.ConvKernel hiddenCh kerSize hiddenCh) →
      Matrix (Fin T) (Fin hiddenCh) ℝ → Matrix (Fin T) (Fin hiddenCh) ℝ
  | [], X => X
  | W :: Ws, X => CircularCNN.evalHidden hT hK σ Ws (circularConvLayer hT hK W σ X)

@[simp, grind =]
theorem CircularCNN.evalHidden_nil {T hiddenCh kerSize : ℕ} (hT : 0 < T) (hK : 0 < kerSize)
    (σ : ℝ → ℝ) (X : Matrix (Fin T) (Fin hiddenCh) ℝ) :
    CircularCNN.evalHidden hT hK σ [] X = X := by rfl

@[simp, grind =]
theorem CircularCNN.evalHidden_cons {T hiddenCh kerSize : ℕ} (hT : 0 < T) (hK : 0 < kerSize)
    (σ : ℝ → ℝ) (W : NeuralNetwork.ConvKernel hiddenCh kerSize hiddenCh)
    (Ws : List (NeuralNetwork.ConvKernel hiddenCh kerSize hiddenCh))
    (X : Matrix (Fin T) (Fin hiddenCh) ℝ) :
    CircularCNN.evalHidden hT hK σ (W :: Ws) X =
      CircularCNN.evalHidden hT hK σ Ws (circularConvLayer hT hK W σ X) := by rfl

/-- Cyclic shift equivariance lifted recursively across arbitrary hidden layer stacks. -/
theorem CircularCNN.evalHidden_circShiftSeq {T hiddenCh kerSize : ℕ} (hT : 0 < T)
    (hK : 0 < kerSize) (σ : ℝ → ℝ) (δ : ℕ)
    (layers : List (NeuralNetwork.ConvKernel hiddenCh kerSize hiddenCh))
    (X : Matrix (Fin T) (Fin hiddenCh) ℝ) :
    CircularCNN.evalHidden hT hK σ layers (NeuralNetwork.circShiftSeq T hiddenCh δ X) =
      NeuralNetwork.circShiftSeq T hiddenCh δ (CircularCNN.evalHidden hT hK σ layers X) := by
  induction layers generalizing X with
  | nil => rfl
  | cons W Ws ih =>
    rw [CircularCNN.evalHidden_cons, circularConvLayer_circShiftSeq, ih,
      CircularCNN.evalHidden_cons]

/-- Forward pass of a multi-layer 1D circular CNN on a `T × inCh` periodic sequence with
hidden activation `net.activation` and linear output activation. -/
def CircularCNN.eval {T inCh hiddenCh outCh kerSize : ℕ}
    (net : CircularCNN inCh hiddenCh outCh kerSize) (hT : 0 < T) (hK : 0 < kerSize)
    (X : Matrix (Fin T) (Fin inCh) ℝ) : Matrix (Fin T) (Fin outCh) ℝ :=
  let h0 := circularConvLayer hT hK net.inputLayer net.activation X
  let hL := CircularCNN.evalHidden hT hK net.activation net.hiddenLayers h0
  circularConvLayer hT hK net.outputLayer id hL

lemma CircularCNN.eval_def {T inCh hiddenCh outCh kerSize : ℕ}
    (net : CircularCNN inCh hiddenCh outCh kerSize) (hT : 0 < T) (hK : 0 < kerSize)
    (X : Matrix (Fin T) (Fin inCh) ℝ) :
    net.eval hT hK X =
      circularConvLayer hT hK net.outputLayer id
        (CircularCNN.evalHidden hT hK net.activation net.hiddenLayers
          (circularConvLayer hT hK net.inputLayer net.activation X)) := by rfl

/-- Full cyclic shift equivariance of `CircularCNN.eval` for arbitrary weights, biases, depth,
and hidden activation function. -/
theorem CircularCNN.eval_circShiftSeq {T inCh hiddenCh outCh kerSize : ℕ}
    (net : CircularCNN inCh hiddenCh outCh kerSize) (hT : 0 < T) (hK : 0 < kerSize)
    (δ : ℕ) (X : Matrix (Fin T) (Fin inCh) ℝ) :
    net.eval hT hK (NeuralNetwork.circShiftSeq T inCh δ X) =
      NeuralNetwork.circShiftSeq T outCh δ (net.eval hT hK X) := by
  rw [CircularCNN.eval_def, CircularCNN.eval_def, circularConvLayer_circShiftSeq,
    CircularCNN.evalHidden_circShiftSeq, circularConvLayer_circShiftSeq]

end CircularCNNModel

/-! ### Periodic Shift Equivariance of the Closure Operators and Extended RHS -/

section ShiftEquivariance

/-- Cyclic shift by `δ` on `ZMod I`: `(circShiftZMod I δ f) i = f (i - δ)`. -/
def circShiftZMod (I δ : ℕ) (f : ZMod I → ℝ) : ZMod I → ℝ :=
  fun i ↦ f (i - (δ : ZMod I))

lemma circShiftZMod_def (I δ : ℕ) (f : ZMod I → ℝ) :
    circShiftZMod I δ f = fun i ↦ f (i - (δ : ZMod I)) := by rfl

@[simp, grind =]
theorem circShiftZMod_apply (I δ : ℕ) (f : ZMod I → ℝ) (i : ZMod I) :
    circShiftZMod I δ f i = f (i - (δ : ZMod I)) := by rfl

/-- Componentwise cyclic shift by `δ` on the extended state space `ZMod I ⊕ ZMod I`. -/
def circShiftZMod₂ (I δ : ℕ) (a : ZMod I ⊕ ZMod I → ℝ) : ZMod I ⊕ ZMod I → ℝ :=
  Sum.elim (circShiftZMod I δ (a ∘ Sum.inl)) (circShiftZMod I δ (a ∘ Sum.inr))

lemma circShiftZMod₂_def (I δ : ℕ) (a : ZMod I ⊕ ZMod I → ℝ) :
    circShiftZMod₂ I δ a =
      Sum.elim (circShiftZMod I δ (a ∘ Sum.inl)) (circShiftZMod I δ (a ∘ Sum.inr)) := by rfl

@[simp, grind =]
theorem circShiftZMod₂_inl (I δ : ℕ) (a : ZMod I ⊕ ZMod I → ℝ) (i : ZMod I) :
    circShiftZMod₂ I δ a (Sum.inl i) = a (Sum.inl (i - (δ : ZMod I))) := by rfl

@[simp, grind =]
theorem circShiftZMod₂_inr (I δ : ℕ) (a : ZMod I ⊕ ZMod I → ℝ) (i : ZMod I) :
    circShiftZMod₂ I δ a (Sum.inr i) = a (Sum.inr (i - (δ : ZMod I))) := by rfl

theorem circShiftZMod₂_sum_elim (I δ : ℕ) (u s : ZMod I → ℝ) :
    circShiftZMod₂ I δ (Sum.elim u s) =
      Sum.elim (circShiftZMod I δ u) (circShiftZMod I δ s) := by
  ext x
  cases x <;> rfl

/-- Shift equivariance of `periodicStencilMatrix`: centered periodic stencils commute with
`circShiftZMod I δ`. -/
theorem periodicStencilMatrix_mulVec_circShiftZMod (I : ℕ) [NeZero I] (B δ : ℕ)
    (b : ℤ → ℝ) (f : ZMod I → ℝ) :
    periodicStencilMatrix I B b *ᵥ circShiftZMod I δ f =
      circShiftZMod I δ (periodicStencilMatrix I B b *ᵥ f) := by
  ext i
  simp only [periodicStencilMatrix_mulVec_apply, circShiftZMod_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_sub_right_comm]

/-- Shift equivariance of the transpose of a periodic centered stencil matrix. -/
theorem periodicStencilMatrix_transpose_mulVec_circShiftZMod (I : ℕ) [NeZero I] (B δ : ℕ)
    (b : ℤ → ℝ) (f : ZMod I → ℝ) :
    (periodicStencilMatrix I B b)ᵀ *ᵥ circShiftZMod I δ f =
      circShiftZMod I δ ((periodicStencilMatrix I B b)ᵀ *ᵥ f) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, periodicStencilMatrix_apply,
    circShiftZMod_apply, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : ∀ l : ZMod I, (i = l + (j : ZMod I)) ↔ (l = i - (j : ZMod I)) := fun l ↦
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  have hiff' : ∀ l : ZMod I, (i - (δ : ZMod I) = l + (j : ZMod I)) ↔
      (l = i - (δ : ZMod I) - (j : ZMod I)) := fun l ↦
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  simp_rw [hiff, hiff', ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sub_right_comm]

private lemma constrainedBlockOp_mulVec_circShiftZMod₂ (I : ℕ) [NeZero I] (B δ : ℕ)
    (b11 b12 b21 b22 : ℤ → ℝ) (a : ZMod I ⊕ ZMod I → ℝ) :
    constrainedBlockOp I B b11 b12 b21 b22 *ᵥ circShiftZMod₂ I δ a =
      circShiftZMod₂ I δ (constrainedBlockOp I B b11 b12 b21 b22 *ᵥ a) := by
  rw [constrainedBlockOp_def, circShiftZMod₂_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, periodicStencilMatrix_mulVec_circShiftZMod,
    periodicStencilMatrix_mulVec_circShiftZMod, periodicStencilMatrix_mulVec_circShiftZMod,
    periodicStencilMatrix_mulVec_circShiftZMod]
  ext x
  cases x <;> simp [Matrix.fromBlocks_mulVec]

private lemma constrainedBlockOp_transpose_mulVec_circShiftZMod₂ (I : ℕ) [NeZero I] (B δ : ℕ)
    (b11 b12 b21 b22 : ℤ → ℝ) (a : ZMod I ⊕ ZMod I → ℝ) :
    (constrainedBlockOp I B b11 b12 b21 b22)ᵀ *ᵥ circShiftZMod₂ I δ a =
      circShiftZMod₂ I δ ((constrainedBlockOp I B b11 b12 b21 b22)ᵀ *ᵥ a) := by
  rw [constrainedBlockOp_def, Matrix.fromBlocks_transpose, circShiftZMod₂_def,
    Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    periodicStencilMatrix_transpose_mulVec_circShiftZMod,
    periodicStencilMatrix_transpose_mulVec_circShiftZMod,
    periodicStencilMatrix_transpose_mulVec_circShiftZMod,
    periodicStencilMatrix_transpose_mulVec_circShiftZMod]
  ext x
  cases x <;> simp [Matrix.fromBlocks_mulVec]

private lemma natCast_circShiftEquiv {I : ℕ} (δ : ℕ) (i : Fin I) :
    ((NeuralNetwork.circShiftEquiv I δ i).1 : ZMod I) = (i.1 : ZMod I) - (δ : ZMod I) := by
  rw [NeuralNetwork.circShiftEquiv_apply]
  have hcast : (((NeuralNetwork.circularIndex i.pos ((i : ℤ) - (δ : ℤ)) : ℕ) : ℤ) : ZMod I) =
      (((i : ℤ) - (δ : ℤ)) % (I : ℤ) : ZMod I) := by
    rw [NeuralNetwork.intCast_circularIndex]
  rw [Int.cast_natCast] at hcast
  rw [hcast, ZMod.intCast_mod]
  push_cast
  rfl

private lemma circShiftEquiv_zmodVal {I : ℕ} [NeZero I] (δ : ℕ) (i : ZMod I) :
    NeuralNetwork.circShiftEquiv I δ ⟨i.val, ZMod.val_lt i⟩ =
      ⟨(i - (δ : ZMod I)).val, ZMod.val_lt _⟩ := by
  apply Fin.ext
  have h1 : ((NeuralNetwork.circShiftEquiv I δ ⟨i.val, ZMod.val_lt i⟩).1 : ZMod I) =
      i - (δ : ZMod I) := by
    rw [natCast_circShiftEquiv, ZMod.natCast_zmod_val]
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt (NeuralNetwork.circShiftEquiv I δ ⟨i.val, ZMod.val_lt i⟩).isLt] at h2
  exact h2

/-- Assemble the 3-channel CNN input matrix `[ū, s, f_H(ū)]` on `Fin I × Fin 3` from coarse
fields on `ZMod I`. -/
def closureCNNInput (I : ℕ) (f_H : (ZMod I → ℝ) → (ZMod I → ℝ))
    (u s : ZMod I → ℝ) : Matrix (Fin I) (Fin 3) ℝ :=
  Matrix.of fun i c ↦
    match c with
    | ⟨0, _⟩ => u (i.1 : ZMod I)
    | ⟨1, _⟩ => s (i.1 : ZMod I)
    | ⟨2, _⟩ => f_H u (i.1 : ZMod I)

lemma closureCNNInput_def (I : ℕ) (f_H : (ZMod I → ℝ) → (ZMod I → ℝ))
    (u s : ZMod I → ℝ) :
    closureCNNInput I f_H u s = Matrix.of fun i c ↦
      match c with
      | ⟨0, _⟩ => u (i.1 : ZMod I)
      | ⟨1, _⟩ => s (i.1 : ZMod I)
      | ⟨2, _⟩ => f_H u (i.1 : ZMod I) := by rfl

theorem closureCNNInput_circShiftZMod (I : ℕ) (δ : ℕ)
    {f_H : (ZMod I → ℝ) → (ZMod I → ℝ)} {u s : ZMod I → ℝ}
    (hf : f_H (circShiftZMod I δ u) = circShiftZMod I δ (f_H u)) :
    closureCNNInput I f_H (circShiftZMod I δ u) (circShiftZMod I δ s) =
      NeuralNetwork.circShiftSeq I 3 δ (closureCNNInput I f_H u s) := by
  ext i c
  fin_cases c <;>
    simp only [closureCNNInput_def, Matrix.of_apply, NeuralNetwork.circShiftSeq_apply,
      circShiftZMod_apply, hf, natCast_circShiftEquiv]

/-- Extract output channel `c : Fin 4` of the 4-channel circular CNN back onto `ZMod I`. -/
def closureCNNChannel {I hiddenCh kerSize : ℕ} [NeZero I]
    (net : CircularCNN 3 hiddenCh 4 kerSize) (hK : 0 < kerSize)
    (f_H : (ZMod I → ℝ) → (ZMod I → ℝ)) (c : Fin 4)
    (u s : ZMod I → ℝ) : ZMod I → ℝ :=
  fun i ↦ net.eval (NeZero.pos I) hK (closureCNNInput I f_H u s) ⟨i.val, ZMod.val_lt i⟩ c

lemma closureCNNChannel_def {I hiddenCh kerSize : ℕ} [NeZero I]
    (net : CircularCNN 3 hiddenCh 4 kerSize) (hK : 0 < kerSize)
    (f_H : (ZMod I → ℝ) → (ZMod I → ℝ)) (c : Fin 4) (u s : ZMod I → ℝ) :
    closureCNNChannel net hK f_H c u s =
      fun i ↦ net.eval (NeZero.pos I) hK (closureCNNInput I f_H u s) ⟨i.val, ZMod.val_lt i⟩ c := by
  rfl

theorem closureCNNChannel_circShiftZMod {I hiddenCh kerSize : ℕ} [NeZero I]
    (net : CircularCNN 3 hiddenCh 4 kerSize) (hK : 0 < kerSize) (δ : ℕ)
    {f_H : (ZMod I → ℝ) → (ZMod I → ℝ)} (c : Fin 4) {u s : ZMod I → ℝ}
    (hf : f_H (circShiftZMod I δ u) = circShiftZMod I δ (f_H u)) :
    closureCNNChannel net hK f_H c (circShiftZMod I δ u) (circShiftZMod I δ s) =
      circShiftZMod I δ (closureCNNChannel net hK f_H c u s) := by
  ext i
  rw [closureCNNChannel_def, circShiftZMod_apply, closureCNNChannel_def,
    closureCNNInput_circShiftZMod I δ hf, CircularCNN.eval_circShiftSeq]
  dsimp only
  rw [NeuralNetwork.circShiftSeq_apply, circShiftEquiv_zmodVal]

/-- CNN-parameterized diffusive closure operator `Q(u, s) = diag(q₁, q₂) * B₁`, built from output
channels `0` and `1` of the 4-channel circular CNN. -/
def closureOperatorQ {I hiddenCh kerSize : ℕ} [NeZero I]
    (net : CircularCNN 3 hiddenCh 4 kerSize) (hK : 0 < kerSize)
    (f_H : (ZMod I → ℝ) → (ZMod I → ℝ))
    (B₁ : Matrix (ZMod I ⊕ ZMod I) (ZMod I ⊕ ZMod I) ℝ)
    (u s : ZMod I → ℝ) : Matrix (ZMod I ⊕ ZMod I) (ZMod I ⊕ ZMod I) ℝ :=
  diffusiveOp (closureCNNChannel net hK f_H 0 u s) (closureCNNChannel net hK f_H 1 u s) B₁

lemma closureOperatorQ_def {I hiddenCh kerSize : ℕ} [NeZero I]
    (net : CircularCNN 3 hiddenCh 4 kerSize) (hK : 0 < kerSize)
    (f_H : (ZMod I → ℝ) → (ZMod I → ℝ))
    (B₁ : Matrix (ZMod I ⊕ ZMod I) (ZMod I ⊕ ZMod I) ℝ)
    (u s : ZMod I → ℝ) :
    closureOperatorQ net hK f_H B₁ u s =
      diffusiveOp (closureCNNChannel net hK f_H 0 u s) (closureCNNChannel net hK f_H 1 u s) B₁ := by
  rfl

/-- CNN-parameterized advective closure operator `K(u, s) = B₂ᵀ * diag(k₁, k₂) * B₃`, built from
output channels `2` and `3` of the 4-channel circular CNN. -/
def closureOperatorK {I hiddenCh kerSize : ℕ} [NeZero I]
    (net : CircularCNN 3 hiddenCh 4 kerSize) (hK : 0 < kerSize)
    (f_H : (ZMod I → ℝ) → (ZMod I → ℝ))
    (B₂ B₃ : Matrix (ZMod I ⊕ ZMod I) (ZMod I ⊕ ZMod I) ℝ)
    (u s : ZMod I → ℝ) : Matrix (ZMod I ⊕ ZMod I) (ZMod I ⊕ ZMod I) ℝ :=
  advectiveOp (closureCNNChannel net hK f_H 2 u s) (closureCNNChannel net hK f_H 3 u s) B₂ B₃

lemma closureOperatorK_def {I hiddenCh kerSize : ℕ} [NeZero I]
    (net : CircularCNN 3 hiddenCh 4 kerSize) (hK : 0 < kerSize)
    (f_H : (ZMod I → ℝ) → (ZMod I → ℝ))
    (B₂ B₃ : Matrix (ZMod I ⊕ ZMod I) (ZMod I ⊕ ZMod I) ℝ)
    (u s : ZMod I → ℝ) :
    closureOperatorK net hK f_H B₂ B₃ u s =
      advectiveOp (closureCNNChannel net hK f_H 2 u s)
        (closureCNNChannel net hK f_H 3 u s) B₂ B₃ := by rfl

private lemma diagonal_mulVec_circShiftZMod₂ {I : ℕ} [NeZero I] (δ : ℕ)
    (d a : ZMod I ⊕ ZMod I → ℝ) :
    Matrix.diagonal (circShiftZMod₂ I δ d) *ᵥ circShiftZMod₂ I δ a =
      circShiftZMod₂ I δ (Matrix.diagonal d *ᵥ a) := by
  ext x
  cases x <;> simp [Matrix.mulVec_diagonal]

/-- Full periodic shift equivariance of `extendedRHSFromOps` on a uniform grid `Ω = fun _ ↦ H`
with constrained periodic stencil operators and shift-equivariant coarse RHS and field maps. -/
theorem extendedRHSFromOps_circShift (I : ℕ) [NeZero I] (B δ : ℕ) (H : ℝ)
    {f_H : (ZMod I → ℝ) → (ZMod I → ℝ)}
    {q₁ q₂ k₁ k₂ : (ZMod I → ℝ) → (ZMod I → ℝ) → ZMod I → ℝ}
    (b1₁₁ b1₁₂ b1₂₁ b1₂₂ b2₁₁ b2₁₂ b2₂₁ b2₂₂ b3₁₁ b3₁₂ b3₂₁ b3₂₂ : ℤ → ℝ)
    {u s : ZMod I → ℝ}
    (hf : f_H (circShiftZMod I δ u) = circShiftZMod I δ (f_H u))
    (hq₁ : q₁ (circShiftZMod I δ u) (circShiftZMod I δ s) = circShiftZMod I δ (q₁ u s))
    (hq₂ : q₂ (circShiftZMod I δ u) (circShiftZMod I δ s) = circShiftZMod I δ (q₂ u s))
    (hk₁ : k₁ (circShiftZMod I δ u) (circShiftZMod I δ s) = circShiftZMod I δ (k₁ u s))
    (hk₂ : k₂ (circShiftZMod I δ u) (circShiftZMod I δ s) = circShiftZMod I δ (k₂ u s)) :
    extendedRHSFromOps (fun _ ↦ H) f_H q₁ q₂ k₁ k₂
        (constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂)
        (constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
        (constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂)
        (circShiftZMod I δ u) (circShiftZMod I δ s) =
      circShiftZMod₂ I δ
        (extendedRHSFromOps (fun _ ↦ H) f_H q₁ q₂ k₁ k₂
          (constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂)
          (constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
          (constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂) u s) := by
  let B₁ := constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂
  let B₂ := constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂
  let B₃ := constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂
  have hShift_a : Sum.elim (circShiftZMod I δ u) (circShiftZMod I δ s) =
      circShiftZMod₂ I δ (Sum.elim u s) := (circShiftZMod₂_sum_elim I δ u s).symm
  have hShift_k : Sum.elim (k₁ (circShiftZMod I δ u) (circShiftZMod I δ s))
      (k₂ (circShiftZMod I δ u) (circShiftZMod I δ s)) =
      circShiftZMod₂ I δ (Sum.elim (k₁ u s) (k₂ u s)) := by
    rw [hk₁, hk₂, ← circShiftZMod₂_sum_elim]
  have hShift_qSq : (fun x ↦ Sum.elim (q₁ (circShiftZMod I δ u) (circShiftZMod I δ s))
      (q₂ (circShiftZMod I δ u) (circShiftZMod I δ s)) x ^ 2) =
      circShiftZMod₂ I δ (fun x ↦ Sum.elim (q₁ u s) (q₂ u s) x ^ 2) := by
    ext x
    cases x <;> simp [hq₁, hq₂]
  have hterm1 : (B₂ᵀ * Matrix.diagonal (circShiftZMod₂ I δ (Sum.elim (k₁ u s) (k₂ u s))) * B₃) *ᵥ
      circShiftZMod₂ I δ (Sum.elim u s) =
      circShiftZMod₂ I δ ((B₂ᵀ * Matrix.diagonal (Sum.elim (k₁ u s) (k₂ u s)) * B₃) *ᵥ
        Sum.elim u s) := by
    simp only [← Matrix.mulVec_mulVec]
    rw [constrainedBlockOp_mulVec_circShiftZMod₂, diagonal_mulVec_circShiftZMod₂,
      constrainedBlockOp_transpose_mulVec_circShiftZMod₂]
  have hterm2 : (B₃ᵀ * Matrix.diagonal (circShiftZMod₂ I δ (Sum.elim (k₁ u s) (k₂ u s))) * B₂) *ᵥ
      circShiftZMod₂ I δ (Sum.elim u s) =
      circShiftZMod₂ I δ ((B₃ᵀ * Matrix.diagonal (Sum.elim (k₁ u s) (k₂ u s)) * B₂) *ᵥ
        Sum.elim u s) := by
    simp only [← Matrix.mulVec_mulVec]
    rw [constrainedBlockOp_mulVec_circShiftZMod₂, diagonal_mulVec_circShiftZMod₂,
      constrainedBlockOp_transpose_mulVec_circShiftZMod₂]
  have hterm3 : (B₁ᵀ * Matrix.diagonal
        (circShiftZMod₂ I δ (fun x ↦ Sum.elim (q₁ u s) (q₂ u s) x ^ 2)) * B₁) *ᵥ
      circShiftZMod₂ I δ (Sum.elim u s) =
      circShiftZMod₂ I δ ((B₁ᵀ * Matrix.diagonal
        (fun x ↦ Sum.elim (q₁ u s) (q₂ u s) x ^ 2) * B₁) *ᵥ Sum.elim u s) := by
    simp only [← Matrix.mulVec_mulVec]
    rw [constrainedBlockOp_mulVec_circShiftZMod₂, diagonal_mulVec_circShiftZMod₂,
      constrainedBlockOp_transpose_mulVec_circShiftZMod₂]
  rw [extendedRHSFromOps_def, extendedRHSFromOps_def]
  change Sum.elim (f_H (circShiftZMod I δ u)) 0 +
      invMassMatrix₂ (fun _ ↦ H) *
        ((B₂ᵀ * Matrix.diagonal (Sum.elim (k₁ (circShiftZMod I δ u) (circShiftZMod I δ s))
            (k₂ (circShiftZMod I δ u) (circShiftZMod I δ s))) * B₃ -
          B₃ᵀ * Matrix.diagonal (Sum.elim (k₁ (circShiftZMod I δ u) (circShiftZMod I δ s))
            (k₂ (circShiftZMod I δ u) (circShiftZMod I δ s))) * B₂) *ᵥ
          Sum.elim (circShiftZMod I δ u) (circShiftZMod I δ s) -
          (B₁ᵀ * Matrix.diagonal (fun x ↦ Sum.elim (q₁ (circShiftZMod I δ u) (circShiftZMod I δ s))
            (q₂ (circShiftZMod I δ u) (circShiftZMod I δ s)) x ^ 2) * B₁) *ᵥ
          Sum.elim (circShiftZMod I δ u) (circShiftZMod I δ s)) =
    circShiftZMod₂ I δ (Sum.elim (f_H u) 0 +
      invMassMatrix₂ (fun _ ↦ H) *
        ((B₂ᵀ * Matrix.diagonal (Sum.elim (k₁ u s) (k₂ u s)) * B₃ -
          B₃ᵀ * Matrix.diagonal (Sum.elim (k₁ u s) (k₂ u s)) * B₂) *ᵥ Sum.elim u s -
          (B₁ᵀ * Matrix.diagonal (fun x ↦ Sum.elim (q₁ u s) (q₂ u s) x ^ 2) * B₁) *ᵥ
            Sum.elim u s))
  rw [hf, hShift_a, hShift_k, hShift_qSq, Matrix.sub_mulVec, Matrix.sub_mulVec,
    hterm1, hterm2, hterm3]
  ext x
  cases x <;> simp

/-- End-to-end periodic shift equivariance of the complete CNN-parameterized structure-preserving
closure right-hand side on a uniform grid `Ω = fun _ ↦ H`, requiring only shift equivariance of
the coarse discretization `f_H`. -/
theorem extendedRHS_cnn_circShift {I hiddenCh kerSize : ℕ} [NeZero I]
    (net : CircularCNN 3 hiddenCh 4 kerSize) (hK : 0 < kerSize) (B δ : ℕ) (H : ℝ)
    {f_H : (ZMod I → ℝ) → (ZMod I → ℝ)}
    (b1₁₁ b1₁₂ b1₂₁ b1₂₂ b2₁₁ b2₁₂ b2₂₁ b2₂₂ b3₁₁ b3₁₂ b3₂₁ b3₂₂ : ℤ → ℝ)
    {u s : ZMod I → ℝ}
    (hf : f_H (circShiftZMod I δ u) = circShiftZMod I δ (f_H u)) :
    extendedRHS (fun _ ↦ H) f_H
        (closureOperatorK net hK f_H
          (constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
          (constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂))
        (closureOperatorQ net hK f_H (constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂))
        (circShiftZMod I δ u) (circShiftZMod I δ s) =
      circShiftZMod₂ I δ
        (extendedRHS (fun _ ↦ H) f_H
          (closureOperatorK net hK f_H
            (constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
            (constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂))
          (closureOperatorQ net hK f_H (constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂)) u s) := by
  have hrewrite : ∀ u' s',
      extendedRHS (fun _ ↦ H) f_H
        (closureOperatorK net hK f_H
          (constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
          (constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂))
        (closureOperatorQ net hK f_H (constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂)) u' s' =
      extendedRHSFromOps (fun _ ↦ H) f_H
        (closureCNNChannel net hK f_H 0) (closureCNNChannel net hK f_H 1)
        (closureCNNChannel net hK f_H 2) (closureCNNChannel net hK f_H 3)
        (constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂)
        (constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂)
        (constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂) u' s' := fun u' s' ↦ by
    rw [extendedRHSFromOps_eq_extendedRHS]
    rfl
  rw [hrewrite, hrewrite]
  exact extendedRHSFromOps_circShift I B δ H
    b1₁₁ b1₁₂ b1₂₁ b1₂₂ b2₁₁ b2₁₂ b2₂₁ b2₂₂ b3₁₁ b3₁₂ b3₂₁ b3₂₂ hf
    (closureCNNChannel_circShiftZMod net hK δ 0 hf)
    (closureCNNChannel_circShiftZMod net hK δ 1 hf)
    (closureCNNChannel_circShiftZMod net hK δ 2 hf)
    (closureCNNChannel_circShiftZMod net hK δ 3 hf)

end ShiftEquivariance

/-! ### Training Losses, Baseline Closures (CNN, Smagorinsky), and NRMSE Metrics -/

section LossesBaselinesMetrics

/-- Derivative-fitting loss over `p` DNS snapshots:
`L(X_u; Θ) = (1 / p) ∑_m ‖G(T u_m) - T f_h(u_m)‖₂²`. -/
noncomputable def derivativeLoss {ιc ιf : Type*} [Fintype ιc] [Fintype ιf] {p : ℕ}
    (T : Matrix (ιc ⊕ ιc) ιf ℝ) (f_h : (ιf → ℝ) → (ιf → ℝ))
    (G : (ιc ⊕ ιc → ℝ) → (ιc ⊕ ιc → ℝ)) (snapshots : Fin p → ιf → ℝ) : ℝ :=
  (1 / (p : ℝ)) * ∑ m : Fin p,
    (G (T *ᵥ snapshots m) - T *ᵥ f_h (snapshots m)) ⬝ᵥ
      (G (T *ᵥ snapshots m) - T *ᵥ f_h (snapshots m))

lemma derivativeLoss_def {ιc ιf : Type*} [Fintype ιc] [Fintype ιf] {p : ℕ}
    (T : Matrix (ιc ⊕ ιc) ιf ℝ) (f_h : (ιf → ℝ) → (ιf → ℝ))
    (G : (ιc ⊕ ιc → ℝ) → (ιc ⊕ ιc → ℝ)) (snapshots : Fin p → ιf → ℝ) :
    derivativeLoss T f_h G snapshots =
      (1 / (p : ℝ)) * ∑ m : Fin p,
        (G (T *ᵥ snapshots m) - T *ᵥ f_h (snapshots m)) ⬝ᵥ
          (G (T *ᵥ snapshots m) - T *ᵥ f_h (snapshots m)) := by rfl

/-- The derivative-fitting loss is non-negative. -/
theorem derivativeLoss_nonneg {ιc ιf : Type*} [Fintype ιc] [Fintype ιf] {p : ℕ}
    (T : Matrix (ιc ⊕ ιc) ιf ℝ) (f_h : (ιf → ℝ) → (ιf → ℝ))
    (G : (ιc ⊕ ιc → ℝ) → (ιc ⊕ ιc → ℝ)) (snapshots : Fin p → ιf → ℝ) :
    0 ≤ derivativeLoss T f_h G snapshots := by
  rw [derivativeLoss_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg p))
    (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun x _ ↦ mul_self_nonneg _)

/-- Multi-step trajectory-fitting loss over `p` DNS snapshots and `n` coarse time steps with
fine-to-coarse step ratio `stepRatio = Δt̄ / Δt`:
`L_n(X_u; Θ) = (1 / (p * n)) ∑_m ∑_{k=1}^n ‖S̄^k(T u_m) - T S^{k * stepRatio}(u_m)‖₂²`. -/
noncomputable def trajectoryLoss {ιc ιf : Type*} [Fintype ιc] [Fintype ιf] {p : ℕ}
    (n stepRatio : ℕ) (T : Matrix (ιc ⊕ ιc) ιf ℝ)
    (coarseStep : (ιc ⊕ ιc → ℝ) → (ιc ⊕ ιc → ℝ))
    (fineStep : (ιf → ℝ) → (ιf → ℝ))
    (snapshots : Fin p → ιf → ℝ) : ℝ :=
  (1 / ((p * n : ℕ) : ℝ)) * ∑ m : Fin p, ∑ k : Fin n,
    (coarseStep^[k.1 + 1] (T *ᵥ snapshots m) -
        T *ᵥ fineStep^[(k.1 + 1) * stepRatio] (snapshots m)) ⬝ᵥ
      (coarseStep^[k.1 + 1] (T *ᵥ snapshots m) -
        T *ᵥ fineStep^[(k.1 + 1) * stepRatio] (snapshots m))

lemma trajectoryLoss_def {ιc ιf : Type*} [Fintype ιc] [Fintype ιf] {p : ℕ}
    (n stepRatio : ℕ) (T : Matrix (ιc ⊕ ιc) ιf ℝ)
    (coarseStep : (ιc ⊕ ιc → ℝ) → (ιc ⊕ ιc → ℝ))
    (fineStep : (ιf → ℝ) → (ιf → ℝ))
    (snapshots : Fin p → ιf → ℝ) :
    trajectoryLoss n stepRatio T coarseStep fineStep snapshots =
      (1 / ((p * n : ℕ) : ℝ)) * ∑ m : Fin p, ∑ k : Fin n,
        (coarseStep^[k.1 + 1] (T *ᵥ snapshots m) -
            T *ᵥ fineStep^[(k.1 + 1) * stepRatio] (snapshots m)) ⬝ᵥ
          (coarseStep^[k.1 + 1] (T *ᵥ snapshots m) -
            T *ᵥ fineStep^[(k.1 + 1) * stepRatio] (snapshots m)) := by rfl

/-- The trajectory-fitting loss is non-negative. -/
theorem trajectoryLoss_nonneg {ιc ιf : Type*} [Fintype ιc] [Fintype ιf] {p : ℕ}
    (n stepRatio : ℕ) (T : Matrix (ιc ⊕ ιc) ιf ℝ)
    (coarseStep : (ιc ⊕ ιc → ℝ) → (ιc ⊕ ιc → ℝ))
    (fineStep : (ιf → ℝ) → (ιf → ℝ))
    (snapshots : Fin p → ιf → ℝ) :
    0 ≤ trajectoryLoss n stepRatio T coarseStep fineStep snapshots := by
  rw [trajectoryLoss_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg (p * n)))
    (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun x _ ↦ mul_self_nonneg _)

/-- Vanilla CNN baseline closure obtained by applying the coarse forward-difference operator to
the CNN output field: `c̃ = Q̄ * cnnOut`. -/
noncomputable def vanillaCNNClosure (I : ℕ) [NeZero I] (H : ℝ) (cnnOut : ZMod I → ℝ) :
    ZMod I → ℝ :=
  forwardDiffMatrix I H *ᵥ cnnOut

lemma vanillaCNNClosure_def (I : ℕ) [NeZero I] (H : ℝ) (cnnOut : ZMod I → ℝ) :
    vanillaCNNClosure I H cnnOut = forwardDiffMatrix I H *ᵥ cnnOut := by rfl

/-- Exact discrete momentum conservation of the vanilla CNN baseline closure on periodic grids. -/
theorem discreteMomentum_vanillaCNNClosure (I : ℕ) [NeZero I] (H : ℝ) (cnnOut : ZMod I → ℝ) :
    discreteMomentum (fun _ ↦ H) (vanillaCNNClosure I H cnnOut) = 0 := by
  rw [discreteMomentum_apply, vanillaCNNClosure_def]
  simp_rw [forwardDiffMatrix_mulVec_apply]
  have hsum : ∑ i : ZMod I, (cnnOut (i + 1) - cnnOut i) = 0 := by
    have hshift : ∑ i : ZMod I, cnnOut (i + 1) = ∑ i : ZMod I, cnnOut i :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod I)) cnnOut
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  calc
    ∑ i : ZMod I, H * ((cnnOut (i + 1) - cnnOut i) / H)
        = H * ((∑ i : ZMod I, (cnnOut (i + 1) - cnnOut i)) / H) := by
          rw [← Finset.mul_sum, Finset.sum_div]
    _ = 0 := by rw [hsum, zero_div, mul_zero]

/-- Constant Smagorinsky eddy viscosity field `ν_t(C_s)_i = (H C_s)² |(Q̄ ū)_i|`. -/
noncomputable def smagorinskyViscosity (I : ℕ) [NeZero I] (H Cs : ℝ) (u : ZMod I → ℝ)
    (i : ZMod I) : ℝ :=
  (H * Cs) ^ 2 * |(forwardDiffMatrix I H *ᵥ u) i|

lemma smagorinskyViscosity_def (I : ℕ) [NeZero I] (H Cs : ℝ) (u : ZMod I → ℝ) (i : ZMod I) :
    smagorinskyViscosity I H Cs u i = (H * Cs) ^ 2 * |(forwardDiffMatrix I H *ᵥ u) i| := by rfl

theorem smagorinskyViscosity_nonneg (I : ℕ) [NeZero I] (H Cs : ℝ) (u : ZMod I → ℝ)
    (i : ZMod I) :
    0 ≤ smagorinskyViscosity I H Cs u i :=
  mul_nonneg (sq_nonneg _) (abs_nonneg _)

/-- Discrete constant Smagorinsky closure `-Q̄ᵀ diag(ν_t(C_s)) Q̄ ū`. -/
noncomputable def smagorinskyClosure (I : ℕ) [NeZero I] (H Cs : ℝ) (u : ZMod I → ℝ) :
    ZMod I → ℝ :=
  varDiffusionMatrix I H (smagorinskyViscosity I H Cs u) *ᵥ u

lemma smagorinskyClosure_def (I : ℕ) [NeZero I] (H Cs : ℝ) (u : ZMod I → ℝ) :
    smagorinskyClosure I H Cs u =
      varDiffusionMatrix I H (smagorinskyViscosity I H Cs u) *ᵥ u := by rfl

/-- Exact discrete momentum conservation of the constant Smagorinsky closure. -/
theorem discreteMomentum_smagorinskyClosure (I : ℕ) [NeZero I] (H Cs : ℝ) (u : ZMod I → ℝ) :
    discreteMomentum (fun _ ↦ H) (smagorinskyClosure I H Cs u) = 0 := by
  rw [discreteMomentum_apply, ← Finset.mul_sum, smagorinskyClosure_def,
    sum_varDiffusionMatrix_mulVec, mul_zero]

/-- Non-positivity of kinetic energy production for the constant Smagorinsky closure on a uniform
grid with `0 ≤ H`. -/
theorem weightedInner_smagorinskyClosure_nonpos (I : ℕ) [NeZero I] {H : ℝ} (hH : 0 ≤ H)
    (Cs : ℝ) (u : ZMod I → ℝ) :
    weightedInner (fun _ ↦ H) u (smagorinskyClosure I H Cs u) ≤ 0 := by
  have hw : weightedInner (fun _ ↦ H) u (smagorinskyClosure I H Cs u) =
      H * (u ⬝ᵥ smagorinskyClosure I H Cs u) := by
    rw [weightedInner_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hw, smagorinskyClosure_def]
  exact mul_nonpos_of_nonneg_of_nonpos hH
    (dotProduct_varDiffusionMatrix_mulVec_nonpos I H (smagorinskyViscosity_nonneg I H Cs u) u)

/-- Normalized root-mean-squared error `NRMSE(u, uRef) = √((1 / ∑_i Ω_i) ‖u - uRef‖_Ω²)`. -/
noncomputable def nrmse {ιc : Type*} [Fintype ιc] (Ω u uRef : ιc → ℝ) : ℝ :=
  Real.sqrt ((1 / ∑ i : ιc, Ω i) * weightedNormSq Ω (u - uRef))

lemma nrmse_def {ιc : Type*} [Fintype ιc] (Ω u uRef : ιc → ℝ) :
    nrmse Ω u uRef = Real.sqrt ((1 / ∑ i : ιc, Ω i) * weightedNormSq Ω (u - uRef)) := by rfl

/-- Non-negativity of `nrmse`. -/
theorem nrmse_nonneg {ιc : Type*} [Fintype ιc] (Ω u uRef : ιc → ℝ) :
    0 ≤ nrmse Ω u uRef :=
  Real.sqrt_nonneg _

/-- Exact recovery gives zero NRMSE. -/
theorem nrmse_self {ιc : Type*} [Fintype ιc] (Ω u : ιc → ℝ) :
    nrmse Ω u u = 0 := by
  simp [nrmse_def, weightedNormSq_apply]

/-- Time-integrated NRMSE over `M` steps of size `dt` on horizon `T`:
`I-NRMSE = (1 / T) ∑_{k=0}^{M-1} dt * NRMSE(u(k dt), uRef(k dt))`. -/
noncomputable def integratedNrmse {ιc : Type*} [Fintype ιc] (M : ℕ) (T dt : ℝ)
    (Ω : ιc → ℝ) (u uRef : ℝ → ιc → ℝ) : ℝ :=
  (1 / T) * ∑ k : Fin M, dt * nrmse Ω (u ((k.1 : ℝ) * dt)) (uRef ((k.1 : ℝ) * dt))

lemma integratedNrmse_def {ιc : Type*} [Fintype ιc] (M : ℕ) (T dt : ℝ)
    (Ω : ιc → ℝ) (u uRef : ℝ → ιc → ℝ) :
    integratedNrmse M T dt Ω u uRef =
      (1 / T) * ∑ k : Fin M, dt * nrmse Ω (u ((k.1 : ℝ) * dt)) (uRef ((k.1 : ℝ) * dt)) := by rfl

/-- Non-negativity of `integratedNrmse` when `0 ≤ T` and `0 ≤ dt`. -/
theorem integratedNrmse_nonneg {ιc : Type*} [Fintype ιc] (M : ℕ) {T dt : ℝ}
    (hT : 0 ≤ T) (hdt : 0 ≤ dt) (Ω : ιc → ℝ) (u uRef : ℝ → ιc → ℝ) :
    0 ≤ integratedNrmse M T dt Ω u uRef := by
  rw [integratedNrmse_def]
  exact mul_nonneg (one_div_nonneg.mpr hT)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg hdt (nrmse_nonneg Ω _ _))

/-- Exact trajectory recovery gives zero integrated NRMSE. -/
theorem integratedNrmse_self {ιc : Type*} [Fintype ιc] (M : ℕ) (T dt : ℝ)
    (Ω : ιc → ℝ) (u : ℝ → ιc → ℝ) :
    integratedNrmse M T dt Ω u u = 0 := by
  simp [integratedNrmse_def, nrmse_self]

end LossesBaselinesMetrics

/-! ### End-to-End Burgers and KdV CNN Closure Structure Preservation -/

section ConcreteClosureSystems

/-- Cyclic shift equivariance of the periodic Burgers semi-discretization `burgersRHS`. -/
theorem burgersRHS_circShift (I : ℕ) [NeZero I] (c H ν : ℝ) (δ : ℕ) (u : ZMod I → ℝ) :
    burgersRHS I c H ν (circShiftZMod I δ u) = circShiftZMod I δ (burgersRHS I c H ν u) := by
  ext i
  rw [burgersRHS_def, circShiftZMod_apply, burgersRHS_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, skewConvMatrix_mulVec_apply,
    diffusionMatrix_eq_varDiffusionMatrix_one, varDiffusionMatrix_mulVec_apply,
    circShiftZMod_apply, one_mul, add_sub_right_comm, sub_right_comm]

/-- Cyclic shift equivariance of the periodic KdV semi-discretization `kdvRHS`. -/
theorem kdvRHS_circShift (I : ℕ) [NeZero I] (c ε μ H : ℝ) (δ : ℕ) (u : ZMod I → ℝ) :
    kdvRHS I c ε μ H (circShiftZMod I δ u) = circShiftZMod I δ (kdvRHS I c ε μ H u) := by
  ext i
  rw [kdvRHS_def, circShiftZMod_apply, kdvRHS_def]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, skewConvMatrix_mulVec_apply,
    thirdOrderSkewMatrix_mulVec_apply, circShiftZMod_apply, add_sub_right_comm, sub_right_comm]

/-- End-to-end structure preservation for the complete CNN-parameterized Burgers closure system on
a uniform periodic grid: for arbitrary network weights, kernel size `kerSize > 0`, stencil
half-width `B`, convective prefactor `c`, grid spacing `H > 0`, viscosity `ν ≥ 0`, and arbitrary
unconstrained stencil parameters, the extended Burgers closure RHS simultaneously satisfies exact
momentum conservation, non-positive kinetic-energy rate, and periodic cyclic shift equivariance. -/
theorem burgersClosure_structure_preserving {I hiddenCh kerSize : ℕ} [NeZero I]
    (net : CircularCNN 3 hiddenCh 4 kerSize) (hK : 0 < kerSize) (B : ℕ)
    {c H ν : ℝ} (hH : 0 < H) (hν : 0 ≤ ν)
    (b1₁₁ b1₁₂ b1₂₁ b1₂₂ b2₁₁ b2₁₂ b2₂₁ b2₂₂ b3₁₁ b3₁₂ b3₂₁ b3₂₂ : ℤ → ℝ)
    (u s : ZMod I → ℝ) :
    let B₁ := constrainedBlockOp I B b1₁₁ b1₁₂ b1₂₁ b1₂₂
    let B₂ := constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂
    let B₃ := constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂
    let fH := burgersRHS I c H ν
    let K := closureOperatorK net hK fH B₂ B₃
    let Q := closureOperatorQ net hK fH B₁
    weightedInner (massMatrix₂ (fun _ ↦ H)) (Sum.elim (1 : ZMod I → ℝ) 0)
        (extendedRHS (fun _ ↦ H) fH K Q u s) = 0 ∧
      weightedInner (massMatrix₂ (fun _ ↦ H)) (Sum.elim u s)
        (extendedRHS (fun _ ↦ H) fH K Q u s) ≤ 0 ∧
      ∀ δ : ℕ, extendedRHS (fun _ ↦ H) fH K Q (circShiftZMod I δ u) (circShiftZMod I δ s) =
        circShiftZMod₂ I δ (extendedRHS (fun _ ↦ H) fH K Q u s) := by
  intro B₁ B₂ B₃ fH K Q
  have hmom_fH : discreteMomentum (fun _ ↦ H) (fH u) = 0 := by
    rw [discreteMomentum_apply]
    simp only [fH, burgersRHS_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    have h1 : ∑ i : ZMod I, H * (skewConvMatrix I c H u *ᵥ u) i = 0 := by
      rw [← Finset.mul_sum, sum_skewConvMatrix_mulVec_self, mul_zero]
    have h2 : ∑ i : ZMod I, H * (ν * (diffusionMatrix I H *ᵥ u) i) = 0 := by
      have hsm : ∑ i : ZMod I, (diffusionMatrix I H *ᵥ u) i = 0 := by
        rw [diffusionMatrix_eq_varDiffusionMatrix_one]
        exact sum_varDiffusionMatrix_mulVec I H (fun _ ↦ 1) u
      calc
        ∑ i : ZMod I, H * (ν * (diffusionMatrix I H *ᵥ u) i)
            = H * ν * ∑ i : ZMod I, (diffusionMatrix I H *ᵥ u) i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hsm, mul_zero]
    rw [h1, h2, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · have heq : extendedRHS (fun _ ↦ H) fH K Q u s =
        extendedRHSFromOps (fun _ ↦ H) fH
          (closureCNNChannel net hK fH 0) (closureCNNChannel net hK fH 1)
          (closureCNNChannel net hK fH 2) (closureCNNChannel net hK fH 3) B₁ B₂ B₃ u s := by
      rw [extendedRHSFromOps_eq_extendedRHS]
      rfl
    rw [heq]
    exact momentum_extendedRHSFromOps I B (fun _ ↦ hH.ne')
      (closureCNNChannel net hK fH 0) (closureCNNChannel net hK fH 1)
      (closureCNNChannel net hK fH 2) (closureCNNChannel net hK fH 3)
      b1₁₁ b1₁₂ b1₂₁ b1₂₂ b2₁₁ b2₁₂ b2₂₁ b2₂₂ b3₁₁ b3₁₂ b3₂₁ b3₂₂ hmom_fH
  · rw [weightedInner_extendedRHS (fun _ ↦ hH.ne')]
    have hf : weightedInner (fun _ ↦ H) u (fH u) ≤ 0 :=
      burgersRHS_energy_rate_nonpos I hH.le hν u
    have hsq : 0 ≤ (Q u s *ᵥ Sum.elim u s) ⬝ᵥ (Q u s *ᵥ Sum.elim u s) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith
  · intro δ
    exact extendedRHS_cnn_circShift net hK B δ H
      b1₁₁ b1₁₂ b1₂₁ b1₂₂ b2₁₁ b2₁₂ b2₂₁ b2₂₂ b3₁₁ b3₁₂ b3₂₁ b3₂₂
      (burgersRHS_circShift I c H ν δ u)

/-- End-to-end structure preservation for the conservative CNN-parameterized KdV closure system
(`Q = 0`, matching the paper's omission of the dissipative term for KdV): exact momentum
conservation, exact energy conservation, and periodic cyclic shift equivariance. -/
theorem kdvClosure_structure_preserving {I hiddenCh kerSize : ℕ} [NeZero I]
    (net : CircularCNN 3 hiddenCh 4 kerSize) (hK : 0 < kerSize) (B : ℕ)
    {c ε μ H : ℝ} (hH : H ≠ 0)
    (b2₁₁ b2₁₂ b2₂₁ b2₂₂ b3₁₁ b3₁₂ b3₂₁ b3₂₂ : ℤ → ℝ)
    (u s : ZMod I → ℝ) :
    let B₂ := constrainedBlockOp I B b2₁₁ b2₁₂ b2₂₁ b2₂₂
    let B₃ := constrainedBlockOp I B b3₁₁ b3₁₂ b3₂₁ b3₂₂
    let fH := kdvRHS I c ε μ H
    let K := closureOperatorK net hK fH B₂ B₃
    weightedInner (massMatrix₂ (fun _ ↦ H)) (Sum.elim (1 : ZMod I → ℝ) 0)
        (extendedRHS (fun _ ↦ H) fH K (fun _ _ ↦ 0) u s) = 0 ∧
      weightedInner (massMatrix₂ (fun _ ↦ H)) (Sum.elim u s)
        (extendedRHS (fun _ ↦ H) fH K (fun _ _ ↦ 0) u s) = 0 ∧
      ∀ δ : ℕ, extendedRHS (fun _ ↦ H) fH K (fun _ _ ↦ 0)
          (circShiftZMod I δ u) (circShiftZMod I δ s) =
        circShiftZMod₂ I δ (extendedRHS (fun _ ↦ H) fH K (fun _ _ ↦ 0) u s) := by
  intro B₂ B₃ fH K
  have hmom_fH : discreteMomentum (fun _ ↦ H) (fH u) = 0 := by
    dsimp only [fH]
    rw [discreteMomentum_def, kdvRHS_def, weightedInner_sub_right, weightedInner_smul_right,
      weightedInner_smul_right]
    have h1 : weightedInner (fun _ ↦ H) (fun _ ↦ 1) (skewConvMatrix I c H u *ᵥ u) = 0 := by
      rw [weightedInner_apply]
      simp only [one_mul, ← Finset.mul_sum, sum_skewConvMatrix_mulVec_self, mul_zero]
    have h2 : weightedInner (fun _ ↦ H) (fun _ ↦ 1) (thirdOrderSkewMatrix I H *ᵥ u) = 0 := by
      rw [weightedInner_apply]
      simp only [one_mul, ← Finset.mul_sum, sum_thirdOrderSkewMatrix_mulVec, mul_zero]
    rw [h1, h2, mul_zero, mul_zero, sub_self]
  have hzero_ops : ∀ u' s',
      extendedRHS (fun _ ↦ H) fH K (fun _ _ ↦ 0) u' s' =
        extendedRHSFromOps (fun _ ↦ H) fH
          (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
          (closureCNNChannel net hK fH 2) (closureCNNChannel net hK fH 3)
          (constrainedBlockOp I B (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0))
          B₂ B₃ u' s' := fun u' s' ↦ by
    rw [extendedRHSFromOps_eq_extendedRHS]
    have hdiff0 : diffusiveOp (fun _ : ZMod I ↦ (0 : ℝ)) (fun _ ↦ 0)
        (constrainedBlockOp I B (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) = 0 := by
      rw [diffusiveOp_def]
      have hdiag : Matrix.diagonal
          (Sum.elim (fun _ : ZMod I ↦ (0 : ℝ)) (fun _ : ZMod I ↦ (0 : ℝ))) = 0 := by
        ext x y
        cases x <;> cases y <;> simp [Matrix.diagonal_apply]
      rw [hdiag, Matrix.zero_mul]
    rw [extendedRHS_def, extendedRHS_def, hdiff0]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hzero_ops]
    exact momentum_extendedRHSFromOps I B (fun _ ↦ hH)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      (closureCNNChannel net hK fH 2) (closureCNNChannel net hK fH 3)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      b2₁₁ b2₁₂ b2₂₁ b2₂₂ b3₁₁ b3₁₂ b3₂₁ b3₂₂ hmom_fH
  · rw [weightedInner_extendedRHS (fun _ ↦ hH), Matrix.zero_mulVec, dotProduct_zero, sub_zero]
    dsimp only [fH]
    rw [kdvRHS_def, weightedInner_sub_right, weightedInner_smul_right, weightedInner_smul_right]
    have hw_eq : ∀ v : ZMod I → ℝ, weightedInner (fun _ ↦ H) u v = H * (u ⬝ᵥ v) := fun v ↦ by
      rw [weightedInner_apply, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hw_eq, hw_eq, dotProduct_skewConvMatrix_mulVec_self, dotProduct_thirdOrderSkewMatrix_mulVec,
      mul_zero, mul_zero, mul_zero, sub_self]
  · intro δ
    rw [hzero_ops, hzero_ops]
    exact extendedRHSFromOps_circShift I B δ H
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      b2₁₁ b2₁₂ b2₂₁ b2₂₂ b3₁₁ b3₁₂ b3₂₁ b3₂₂
      (kdvRHS_circShift I c ε μ H δ u)
      rfl rfl
      (closureCNNChannel_circShiftZMod net hK δ 2 (kdvRHS_circShift I c ε μ H δ u))
      (closureCNNChannel_circShiftZMod net hK δ 3 (kdvRHS_circShift I c ε μ H δ u))

/-- Concrete instantiation of `CircularCNN` matching the paper's Burgers architecture: 3 input
channels `[ū, s, f_H(ū)]`, 2 activated hidden layers of width 20 (`inputLayer` plus one
hidden-to-hidden layer in `hiddenLayers`), 4 linear output channels `[q₁, q₂, k₁, k₂]`, kernel
width 5, and ReLU hidden activation, giving `2,744` CNN parameters (`2,744 + 36 = 2,780` total
with the three `B = 1` block stencil matrices). -/
def burgersPaperCNN : CircularCNN 3 20 4 5 where
  inputLayer := ⟨fun _ _ _ ↦ 1, fun _ ↦ 0⟩
  hiddenLayers := [⟨fun _ _ _ ↦ 1, fun _ ↦ 0⟩]
  outputLayer := ⟨fun _ _ _ ↦ 1, fun _ ↦ 0⟩
  activation := fun x ↦ max 0 x

/-- Intended-domain non-vacuity check: `burgersPaperCNN` has exactly 2 activated hidden layers
(`2,744` CNN + `36` stencil = `2,780` parameters), produces strictly positive output on a unit
constant field, and instantiates the Burgers structure-preserving closure system (`I = 20`,
`B = 1`, `c = 1 / 6`, `H = 1 / 10`, `ν = 1 / 100`). -/
theorem burgersPaperCNN_nonvacuity :
    burgersPaperCNN.numHiddenLayers = 2 ∧
      burgersPaperCNN.paramCount + 3 * 4 * (2 * 1 + 1) = 2780 ∧
      0 < closureCNNChannel (I := 20) burgersPaperCNN (by decide)
        (burgersRHS 20 (1 / 6) (1 / 10) (1 / 100)) 0 (fun _ ↦ 1) (fun _ ↦ 1) 0 ∧
      ∀ (u s : ZMod 20 → ℝ),
        let B₁ := constrainedBlockOp 20 1 (fun j ↦ (j : ℝ)) (fun _ ↦ 1) (fun j ↦ (j : ℝ))
          (fun _ ↦ 1)
        let B₂ := constrainedBlockOp 20 1 (fun j ↦ (j : ℝ)) (fun _ ↦ 1) (fun j ↦ (j : ℝ))
          (fun _ ↦ 1)
        let B₃ := constrainedBlockOp 20 1 (fun j ↦ (j : ℝ)) (fun _ ↦ 1) (fun j ↦ (j : ℝ))
          (fun _ ↦ 1)
        let fH := burgersRHS 20 (1 / 6) (1 / 10) (1 / 100)
        let K := closureOperatorK burgersPaperCNN (by decide) fH B₂ B₃
        let Q := closureOperatorQ burgersPaperCNN (by decide) fH B₁
        weightedInner (massMatrix₂ (fun _ ↦ (1 / 10 : ℝ))) (Sum.elim (1 : ZMod 20 → ℝ) 0)
            (extendedRHS (fun _ ↦ 1 / 10) fH K Q u s) = 0 ∧
          weightedInner (massMatrix₂ (fun _ ↦ (1 / 10 : ℝ))) (Sum.elim u s)
            (extendedRHS (fun _ ↦ 1 / 10) fH K Q u s) ≤ 0 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have hstep : ∀ {T K C N_f : ℕ} (hT : 0 < T) (hK : 0 < K) (hC : 0 < C)
        (φ : ℝ → ℝ) (_hφ : ∀ x, 0 < x → 0 < φ x)
        (X : Matrix (Fin T) (Fin C) ℝ) (_hX : ∀ i c, 0 < X i c)
        (i : Fin T) (n : Fin N_f),
        0 < circularConvLayer hT hK
          (⟨fun _ _ _ ↦ 1, fun _ ↦ 0⟩ : NeuralNetwork.ConvKernel N_f K C) φ X i n := by
      intro T K C N_f hT hK hC φ hφ X hX i n
      rw [circularConvLayer_apply, NeuralNetwork.circularConv1D_apply,
        NeuralNetwork.conv1DRaw_apply]
      apply hφ
      rw [add_zero]
      exact Finset.sum_pos (fun k _ ↦ Finset.sum_pos (fun c _ ↦ by
        rw [one_mul, NeuralNetwork.circularPad_apply]; exact hX _ c) ⟨⟨0, hC⟩, Finset.mem_univ _⟩)
        ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    have hIn : ∀ i c, 0 ≤ closureCNNInput 20 (burgersRHS 20 (1 / 6) (1 / 10) (1 / 100))
        (fun _ ↦ 1) (fun _ ↦ 1) i c := by
      intro i c
      fin_cases c
      · simp [closureCNNInput_def]
      · simp [closureCNNInput_def]
      · have hconst : burgersRHS 20 (1 / 6) (1 / 10) (1 / 100) (fun _ ↦ 1) = 0 := by
          ext x
          rw [burgersRHS_def]
          simp [skewConvMatrix_mulVec_apply, diffusionMatrix_eq_varDiffusionMatrix_one,
            varDiffusionMatrix_mulVec_apply]
        rw [closureCNNInput_def, Matrix.of_apply]
        change 0 ≤ burgersRHS 20 (1 / 6) (1 / 10) (1 / 100) (fun _ ↦ 1) _
        rw [hconst]
        rfl
    have hL0 : ∀ i n, 0 < circularConvLayer (by decide : 0 < 20) (by decide : 0 < 5)
        burgersPaperCNN.inputLayer burgersPaperCNN.activation
        (closureCNNInput 20 (burgersRHS 20 (1 / 6) (1 / 10) (1 / 100))
          (fun _ ↦ 1) (fun _ ↦ 1)) i n := by
      intro i n
      rw [circularConvLayer_apply, NeuralNetwork.circularConv1D_apply,
        NeuralNetwork.conv1DRaw_apply]
      change 0 < max 0 _
      rw [lt_max_iff]
      right
      change 0 < (∑ k : Fin 5, ∑ c : Fin 3, (1 : ℝ) * _) + 0
      rw [add_zero]
      refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
      refine Finset.sum_pos' (fun c _ ↦ by
          rw [one_mul, NeuralNetwork.circularPad_apply]; exact hIn _ c)
        ⟨⟨0, by decide⟩, Finset.mem_univ _, by
          rw [one_mul, NeuralNetwork.circularPad_apply]
          simp [closureCNNInput_def]⟩
    have hrelu : ∀ x : ℝ, 0 < x → 0 < max (0 : ℝ) x := fun x hx ↦ lt_max_of_lt_right hx
    have hL1 := hstep (N_f := 20) (by decide : 0 < 20) (by decide : 0 < 5) (by decide : 0 < 20)
      (fun x ↦ max 0 x) hrelu _ hL0
    have hOut := hstep (N_f := 4) (by decide : 0 < 20) (by decide : 0 < 5) (by decide : 0 < 20)
      id (fun _ hx ↦ hx) _ hL1
    rw [closureCNNChannel_def, CircularCNN.eval_def]
    exact hOut ⟨(0 : ZMod 20).val, ZMod.val_lt _⟩ 0
  · intro u s
    have hsp := burgersClosure_structure_preserving (I := 20) burgersPaperCNN (by decide) 1
      (c := 1 / 6) (H := 1 / 10) (ν := 1 / 100) (by norm_num) (by norm_num)
      (fun j ↦ (j : ℝ)) (fun _ ↦ 1) (fun j ↦ (j : ℝ)) (fun _ ↦ 1)
      (fun j ↦ (j : ℝ)) (fun _ ↦ 1) (fun j ↦ (j : ℝ)) (fun _ ↦ 1)
      (fun j ↦ (j : ℝ)) (fun _ ↦ 1) (fun j ↦ (j : ℝ)) (fun _ ↦ 1) u s
    exact ⟨hsp.1, hsp.2.1⟩

end ConcreteClosureSystems

end Papers.arxiv_2301_13770
