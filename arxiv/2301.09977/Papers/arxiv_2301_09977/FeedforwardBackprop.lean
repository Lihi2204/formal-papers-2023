module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Damadi, Golnaz Moharrer, Mostafa
   Cham, "The Backpropagation algorithm for a math student", arXiv:2301.09977 (v3),
   https://arxiv.org/abs/2301.09977v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.ParameterBackprop
public import Papers.arxiv_2301_09977.ActivationLoss
public import Papers.arxiv_2301_09977.FeedforwardDefs
public import Papers.arxiv_2301_09977.Operators

/-!
# Feedforward Backpropagation Algorithm and 1-, 2-, and 3-Layer Specializations

Recalls and specializes the parameter Jacobian, input sensitivity, adjoint sensitivity, and
Algorithm 1 (`alg:backprop`) gradient theorems of `arXiv:2301.09977v3` from
`PaperLib.NumericalAnalysis.NeuralNetwork.ParameterBackprop` onto the constructors in
`Papers.arxiv_2301_09977.FeedforwardDefs`, including the 1-layer (`§3.1`), 2-layer (`§3.2`),
and 3-layer / LeNet (`§3.3`) specializations and concrete Sigmoid and ReLU non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2301_09977

open scoped Gradient Matrix
open PaperLib

/-! ### Single-Layer Affine Jacobian and Gradient (Subsection 3.1) -/

section OneLayer

/-- Fréchet differentiability of `affinePreAct dIn dOut x` with derivative
`oneLayerParamFDerivCLM dIn dOut x`. -/
theorem hasFDerivAt_affinePreAct (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    HasFDerivAt (affinePreAct dIn dOut x) (oneLayerParamFDerivCLM dIn dOut x) θ :=
  NeuralNetwork.hasFDerivAt_affinePreAct dIn dOut x θ

/-- `affinePreAct dIn dOut x` is Fréchet differentiable at every parameter vector `θ`. -/
theorem differentiableAt_affinePreAct (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    DifferentiableAt ℝ (affinePreAct dIn dOut x) θ :=
  NeuralNetwork.differentiableAt_affinePreAct dIn dOut x θ

/-- Parameter dimension `4 * 3 + 3 = 15` of the `4`-input, `3`-output network in §3.1. -/
theorem oneLayer_4x3_paramDim : 3 * 4 + 3 = 15 := by norm_num

/-- **Subsection 3.1 Jacobian Theorem**: the Euclidean Jacobian matrix `J_θ z(θ)` of a single
affine layer `z(W, b) = Wᵀ x + b` equals `oneLayerParamJacobian dIn dOut x = [I ⊗ xᵀ | I]`. -/
theorem jacobian_affinePreAct (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    CalculusMatrix.euclideanJacobianMat (affinePreAct dIn dOut x) θ =
      oneLayerParamJacobian dIn dOut x :=
  NeuralNetwork.euclideanJacobianMat_affinePreAct dIn dOut x θ

/-- **Subsection 3.1 One-Layer Gradient Theorem**: for any differentiable loss function
`loss : EuclideanSpace ℝ (Fin dOut) → ℝ`, the parameter gradient equals
`(oneLayerParamJacobian dIn dOut x)ᵀ *ᵥ ∇_z loss(z(θ))`. -/
theorem gradient_oneLayer_loss {dIn dOut : ℕ}
    {loss : EuclideanSpace ℝ (Fin dOut) → ℝ}
    (x : Fin dIn → ℝ) (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut)))
    (hloss : DifferentiableAt ℝ loss (affinePreAct dIn dOut x θ)) :
    (∇ (fun t ↦ loss (affinePreAct dIn dOut x t)) θ).ofLp =
      (oneLayerParamJacobian dIn dOut x)ᵀ.mulVec
        (∇ loss (affinePreAct dIn dOut x θ)).ofLp :=
  NeuralNetwork.gradient_oneLayer_loss x θ hloss

/-- Fréchet differentiability of `u ↦ Wᵀ *ᵥ u + b` with derivative
`affineInputFDerivCLM Wᵀ`. -/
lemma hasFDerivAt_affineInput {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ)
    (x : EuclideanSpace ℝ (Fin dIn)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin dIn) ↦ euclidOfFun (Wᵀ.mulVec u.ofLp + b))
      (affineInputFDerivCLM Wᵀ) x :=
  NeuralNetwork.hasFDerivAt_affineInput ⟨Wᵀ, b⟩ x

/-- The Euclidean input Jacobian matrix of `u ↦ Wᵀ *ᵥ u + b` equals `Wᵀ`. -/
lemma jacobian_affineInput {dIn dOut : ℕ}
    (W : Matrix (Fin dIn) (Fin dOut) ℝ) (b : Fin dOut → ℝ)
    (x : EuclideanSpace ℝ (Fin dIn)) :
    CalculusMatrix.euclideanJacobianMat
        (fun u : EuclideanSpace ℝ (Fin dIn) ↦ euclidOfFun (Wᵀ.mulVec u.ofLp + b)) x = Wᵀ :=
  NeuralNetwork.euclideanJacobianMat_affineInput ⟨Wᵀ, b⟩ x

/-- Explicit block-vector formula for `oneLayerNet` matching Subsection 3.1. -/
theorem oneLayerNet_backpropGrad_eq {d₀ d₁ : ℕ}
    (W : Matrix (Fin d₀) (Fin d₁) ℝ) (b : Fin d₁ → ℝ)
    (σ : (oneLayerNet W b).VectorActSchedule) (x : Fin d₀ → ℝ) (δOut : Fin d₁ → ℝ) :
    (oneLayerNet W b).backpropParamGrad σ x δOut =
      (oneLayerParamJacobian d₀ d₁ x)ᵀ.mulVec δOut :=
  NeuralNetwork.ANNChain.backpropParamGrad_single ⟨Wᵀ, b⟩ σ x δOut

/-- **Subsection 3.1 Single-Layer `ANNChain` Gradient Theorem**: for differentiable loss `loss`,
`backpropParamGrad` on `oneLayerNet` equals the parameter gradient. -/
theorem gradient_oneLayerNet_eq_backprop {d₀ d₁ : ℕ}
    (W : Matrix (Fin d₀) (Fin d₁) ℝ) (b : Fin d₁ → ℝ)
    (σ : (oneLayerNet W b).VectorActSchedule) (x : Fin d₀ → ℝ)
    {loss : EuclideanSpace ℝ (Fin d₁) → ℝ}
    (hloss : DifferentiableAt ℝ loss
      ((oneLayerNet W b).evalPreAct σ x (oneLayerNet W b).packParams)) :
    (oneLayerNet W b).backpropParamGrad σ x
        (∇ loss ((oneLayerNet W b).evalPreAct σ x (oneLayerNet W b).packParams)).ofLp =
      (∇ (fun θ ↦ loss ((oneLayerNet W b).evalPreAct σ x θ))
        (oneLayerNet W b).packParams).ofLp :=
  NeuralNetwork.ANNChain.backpropParamGrad_eq_gradient (oneLayerNet W b) σ trivial hloss

end OneLayer

/-! ### General `L`-Layer Jacobians and Algorithm 1 (`alg:backprop`) -/

section GeneralChain

/-- **Input Jacobian Theorem**: under pointwise differentiability `c.DifferentiableAtInput σ x`,
`c.inputJacobian σ x` equals the Euclidean Jacobian matrix `J_x z^[L](x)`. -/
theorem inputJacobian_eq_jacobian {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (σ : c.VectorActSchedule) {x : Fin m → ℝ} (hdiff : c.DifferentiableAtInput σ x) :
    c.inputJacobian σ x =
      CalculusMatrix.euclideanJacobianMat
        (fun u : EuclideanSpace ℝ (Fin m) ↦ c.evalPreAct σ u.ofLp c.packParams)
        (euclidOfFun x) :=
  NeuralNetwork.ANNChain.inputJacobian_eq_euclideanJacobianMat c σ hdiff

/-- **Parameter Jacobian Theorem**: under pointwise differentiability `c.DifferentiableAtInput σ x`,
`c.paramJacobian σ x` equals the Euclidean Jacobian matrix `J_θ z^[L](x; c.packParams)`. -/
theorem paramJacobian_eq_jacobian {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (σ : c.VectorActSchedule) {x : Fin m → ℝ} (hdiff : c.DifferentiableAtInput σ x) :
    c.paramJacobian σ x =
      CalculusMatrix.euclideanJacobianMat (c.evalPreAct σ x) c.packParams :=
  NeuralNetwork.ANNChain.paramJacobian_eq_euclideanJacobianMat c σ hdiff

/-- Backward adjoint sensitivity `c.adjointAtOutput σ x δOut` equals
`(c.inputJacobian σ x)ᵀ *ᵥ δOut`. -/
theorem adjointAtOutput_eq_inputJacobian_transpose_mulVec {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) (σ : c.VectorActSchedule)
    (x : Fin m → ℝ) (δOut : Fin n → ℝ) :
    c.adjointAtOutput σ x δOut = (c.inputJacobian σ x)ᵀ.mulVec δOut :=
  NeuralNetwork.ANNChain.adjointAtOutput_eq_inputJacobian_transpose_mulVec c σ x δOut

/-- **Adjoint Sensitivity Theorem**: under pointwise differentiability
`c.DifferentiableAtInput σ x`, `c.adjointAtOutput σ x δOut` equals `(J_x z^[L](x))ᵀ *ᵥ δOut`. -/
theorem adjointAtOutput_eq_jacobian_transpose {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (σ : c.VectorActSchedule) {x : Fin m → ℝ} (hdiff : c.DifferentiableAtInput σ x)
    (δOut : Fin n → ℝ) :
    c.adjointAtOutput σ x δOut =
      (CalculusMatrix.euclideanJacobianMat
        (fun u : EuclideanSpace ℝ (Fin m) ↦ c.evalPreAct σ u.ofLp c.packParams)
        (euclidOfFun x))ᵀ.mulVec δOut :=
  NeuralNetwork.ANNChain.adjointAtOutput_eq_euclideanJacobianMat_transpose c σ hdiff δOut

/-- **Algorithm 1 Matrix-Product Identity (`backprop_alg.tex:28-112`)**:
`c.backpropParamGrad σ x δOut` equals `(c.paramJacobian σ x)ᵀ *ᵥ δOut`. -/
theorem backpropGrad_eq_paramJacobian_transpose_mulVec {m n : ℕ}
    (c : NeuralNetwork.ANNChain m n) (σ : c.VectorActSchedule)
    (x : Fin m → ℝ) (δOut : Fin n → ℝ) :
    c.backpropParamGrad σ x δOut = (c.paramJacobian σ x)ᵀ.mulVec δOut :=
  NeuralNetwork.ANNChain.backpropParamGrad_eq_paramJacobian_transpose_mulVec c σ x δOut

/-- **Main Backpropagation Theorem (`alg:backprop`, `backprop_alg.tex:1-142`)**: for any
`L`-layer `ANNChain` `c` satisfying `c.DifferentiableAtInput σ x` and loss differentiable at
`c.evalPreAct σ x c.packParams`, `c.backpropParamGrad` equals
`(∇_θ (loss ∘ c.evalPreAct σ x)).ofLp`. -/
theorem backpropGrad_eq_gradient {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (σ : c.VectorActSchedule) {x : Fin m → ℝ} (hdiff : c.DifferentiableAtInput σ x)
    {loss : EuclideanSpace ℝ (Fin n) → ℝ}
    (hloss : DifferentiableAt ℝ loss (c.evalPreAct σ x c.packParams)) :
    c.backpropParamGrad σ x (∇ loss (c.evalPreAct σ x c.packParams)).ofLp =
      (∇ (fun θ ↦ loss (c.evalPreAct σ x θ)) c.packParams).ofLp :=
  NeuralNetwork.ANNChain.backpropParamGrad_eq_gradient c σ hdiff hloss

/-- **Algorithm 1 with Softmax + Cross-Entropy (`alg:backprop`, Table 1 Row 2, Subsections
3.1–3.3)**: for any `L`-layer `ANNChain` `c` satisfying `c.DifferentiableAtInput σ x` and any
target `y` with `∑ i, y_i = 1`, backpropagating `-(y - softmax(z^[L]))` yields the exact
parameter gradient `∇_θ CE(y, softmax(z^[L](θ)))`. -/
theorem backpropGrad_ceLoss_softmax_eq_gradient {dIn dOut : ℕ} [NeZero dOut]
    (c : NeuralNetwork.ANNChain dIn dOut) (σ : c.VectorActSchedule) {x : Fin dIn → ℝ}
    (hdiff : c.DifferentiableAtInput σ x) (y : EuclideanSpace ℝ (Fin dOut))
    (hy : ∑ i : Fin dOut, y.ofLp i = 1) :
    c.backpropParamGrad σ x
        (-(y.ofLp - InformationTheory.softmax (c.evalPreAct σ x c.packParams).ofLp)) =
      (∇ (fun θ ↦ InformationTheory.crossEntropy y.ofLp
        (InformationTheory.softmax (c.evalPreAct σ x θ).ofLp)) c.packParams).ofLp := by
  rw [← gradient_ceLoss_softmax y (c.evalPreAct σ x c.packParams) hy]
  exact backpropGrad_eq_gradient c σ hdiff
    (differentiableAt_ceLoss_softmax y (c.evalPreAct σ x c.packParams) hy)

end GeneralChain

/-! ### Two-Layer and Three-Layer / LeNet Specializations (Subsections 3.2 and 3.3) -/

section TwoAndThreeLayer

/-- Explicit block-vector formula for `twoLayerNet` matching Subsection 3.2
(`IJCNN2023_conference.tex:724-758`). -/
theorem twoLayerNet_backpropGrad_eq {d₀ d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (x : Fin d₀ → ℝ) (δOut : Fin d₂ → ℝ) :
    let z₁ := euclidOfFun (W₁ᵀ.mulVec x + b₁)
    let a₁ := (act₁ z₁).ofLp
    (twoLayerNet W₁ b₁ W₂ b₂).backpropParamGrad
        (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂) x δOut =
      Fin.append
        ((oneLayerParamJacobian d₀ d₁ x)ᵀ.mulVec
          ((CalculusMatrix.euclideanJacobianMat act₁ z₁)ᵀ.mulVec (W₂.mulVec δOut)))
        ((oneLayerParamJacobian d₁ d₂ a₁)ᵀ.mulVec δOut) := by
  have h1 := NeuralNetwork.ANNChain.backpropParamGrad_cons ⟨W₁ᵀ, b₁⟩
    (NeuralNetwork.ANNChain.single ⟨W₂ᵀ, b₂⟩)
    (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂) x δOut
  have hadj :
      (NeuralNetwork.ANNChain.single (⟨W₂ᵀ, b₂⟩ : NeuralNetwork.AffineLayer d₁ d₂)).adjointAtOutput
          (fun j ↦ twoLayerActSchedule W₁ b₁ act₁ W₂ b₂ (j + 1))
          (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂ 0
            (CalculusMatrix.euclidOfFun
              ((⟨W₁ᵀ, b₁⟩ : NeuralNetwork.AffineLayer d₀ d₁).eval x))).ofLp
          δOut =
        W₂.mulVec δOut :=
    (NeuralNetwork.ANNChain.adjointAtOutput_single
      (⟨W₂ᵀ, b₂⟩ : NeuralNetwork.AffineLayer d₁ d₂) _ _ δOut).trans
      (congrArg (·.mulVec δOut) (Matrix.transpose_transpose W₂))
  have htail :
      (NeuralNetwork.ANNChain.single (⟨W₂ᵀ,
        b₂⟩ : NeuralNetwork.AffineLayer d₁ d₂)).backpropParamGrad
          (fun j ↦ twoLayerActSchedule W₁ b₁ act₁ W₂ b₂ (j + 1))
          (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂ 0
            (CalculusMatrix.euclidOfFun
              ((⟨W₁ᵀ, b₁⟩ : NeuralNetwork.AffineLayer d₀ d₁).eval x))).ofLp
          δOut =
        (oneLayerParamJacobian d₁ d₂
          (act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁))).ofLp)ᵀ.mulVec δOut :=
    NeuralNetwork.ANNChain.backpropParamGrad_single
      (⟨W₂ᵀ, b₂⟩ : NeuralNetwork.AffineLayer d₁ d₂) _ _ δOut
  refine h1.trans ?_
  refine congrArg₂ Fin.append ?_ htail
  exact congrArg (fun v ↦ (oneLayerParamJacobian d₀ d₁ x)ᵀ.mulVec
    ((CalculusMatrix.euclideanJacobianMat act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁)))ᵀ.mulVec v))
    hadj

/-- **Subsection 3.2 Two-Layer Gradient Theorem**: for `act₁` differentiable at `W₁ᵀ x + b₁`
and differentiable loss `loss`, `backpropParamGrad` on `twoLayerNet` equals the parameter
gradient. -/
theorem gradient_twoLayerNet_eq_backprop {d₀ d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    {act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (x : Fin d₀ → ℝ)
    (hact₁ : DifferentiableAt ℝ act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁)))
    {loss : EuclideanSpace ℝ (Fin d₂) → ℝ}
    (hloss : DifferentiableAt ℝ loss ((twoLayerNet W₁ b₁ W₂ b₂).evalPreAct
      (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂) x (twoLayerNet W₁ b₁ W₂ b₂).packParams)) :
    (twoLayerNet W₁ b₁ W₂ b₂).backpropParamGrad (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂) x
        (∇ loss ((twoLayerNet W₁ b₁ W₂ b₂).evalPreAct
          (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂) x
          (twoLayerNet W₁ b₁ W₂ b₂).packParams)).ofLp =
      (∇ (fun θ ↦ loss ((twoLayerNet W₁ b₁ W₂ b₂).evalPreAct
        (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂) x θ))
        (twoLayerNet W₁ b₁ W₂ b₂).packParams).ofLp :=
  backpropGrad_eq_gradient (twoLayerNet W₁ b₁ W₂ b₂)
    (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂)
    ((twoLayerNet_differentiableAtInput W₁ b₁ act₁ W₂ b₂ x).mpr hact₁) hloss

/-- Explicit block-vector formula for `threeLayerNet` matching Subsection 3.3
(`IJCNN2023_conference.tex:856-929`). -/
theorem threeLayerNet_backpropGrad_eq {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (act₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ)
    (x : Fin d₀ → ℝ) (δOut : Fin d₃ → ℝ) :
    let z₁ := euclidOfFun (W₁ᵀ.mulVec x + b₁)
    let a₁ := (act₁ z₁).ofLp
    let z₂ := euclidOfFun (W₂ᵀ.mulVec a₁ + b₂)
    let a₂ := (act₂ z₂).ofLp
    let δ₂ := W₃.mulVec δOut
    let δ₁ := W₂.mulVec ((CalculusMatrix.euclideanJacobianMat act₂ z₂)ᵀ.mulVec δ₂)
    (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).backpropParamGrad
        (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃) x δOut =
      Fin.append
        ((oneLayerParamJacobian d₀ d₁ x)ᵀ.mulVec
          ((CalculusMatrix.euclideanJacobianMat act₁ z₁)ᵀ.mulVec δ₁))
        (Fin.append
          ((oneLayerParamJacobian d₁ d₂ a₁)ᵀ.mulVec
            ((CalculusMatrix.euclideanJacobianMat act₂ z₂)ᵀ.mulVec δ₂))
          ((oneLayerParamJacobian d₂ d₃ a₂)ᵀ.mulVec δOut)) := by
  let z₁ := euclidOfFun (W₁ᵀ.mulVec x + b₁)
  let a₁ := (act₁ z₁).ofLp
  let z₂ := euclidOfFun (W₂ᵀ.mulVec a₁ + b₂)
  let a₂ := (act₂ z₂).ofLp
  let δ₂ := W₃.mulVec δOut
  let δ₁ := W₂.mulVec ((CalculusMatrix.euclideanJacobianMat act₂ z₂)ᵀ.mulVec δ₂)
  have h1 := NeuralNetwork.ANNChain.backpropParamGrad_cons ⟨W₁ᵀ, b₁⟩
    (twoLayerNet W₂ b₂ W₃ b₃)
    (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃) x δOut
  have hshift₁ :
      (fun j ↦ threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ (j + 1)) =
        twoLayerActSchedule W₂ b₂ act₂ W₃ b₃ :=
    threeLayerActSchedule_shift W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃
  have hadj₂ :
      (NeuralNetwork.ANNChain.single (⟨W₃ᵀ, b₃⟩ : NeuralNetwork.AffineLayer d₂ d₃)).adjointAtOutput
          (fun j ↦ twoLayerActSchedule W₂ b₂ act₂ W₃ b₃ (j + 1)) a₂ δOut =
        δ₂ :=
    (NeuralNetwork.ANNChain.adjointAtOutput_single
      (⟨W₃ᵀ, b₃⟩ : NeuralNetwork.AffineLayer d₂ d₃) _ a₂ δOut).trans
      (congrArg (·.mulVec δOut) (Matrix.transpose_transpose W₃))
  have hadj₁ :
      (twoLayerNet W₂ b₂ W₃ b₃).adjointAtOutput (twoLayerActSchedule W₂ b₂ act₂ W₃ b₃) a₁ δOut =
        δ₁ := by
    have ha := NeuralNetwork.ANNChain.adjointAtOutput_cons ⟨W₂ᵀ, b₂⟩
      (NeuralNetwork.ANNChain.single ⟨W₃ᵀ, b₃⟩)
      (twoLayerActSchedule W₂ b₂ act₂ W₃ b₃) a₁ δOut
    refine ha.trans ?_
    exact congrArg (fun v ↦ W₂.mulVec
      ((CalculusMatrix.euclideanJacobianMat act₂ z₂)ᵀ.mulVec v)) hadj₂
  have htail :
      (twoLayerNet W₂ b₂ W₃ b₃).backpropParamGrad (twoLayerActSchedule W₂ b₂ act₂ W₃ b₃) a₁ δOut =
        Fin.append
          ((oneLayerParamJacobian d₁ d₂ a₁)ᵀ.mulVec
            ((CalculusMatrix.euclideanJacobianMat act₂ z₂)ᵀ.mulVec δ₂))
          ((oneLayerParamJacobian d₂ d₃ a₂)ᵀ.mulVec δOut) :=
    twoLayerNet_backpropGrad_eq W₂ b₂ act₂ W₃ b₃ a₁ δOut
  refine h1.trans ?_
  have hadj₁' :
      (twoLayerNet W₂ b₂ W₃ b₃).adjointAtOutput
          (fun j ↦ threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ (j + 1))
          (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ 0
            (CalculusMatrix.euclidOfFun
              ((⟨W₁ᵀ, b₁⟩ : NeuralNetwork.AffineLayer d₀ d₁).eval x))).ofLp
          δOut =
        δ₁ := by
    change (twoLayerNet W₂ b₂ W₃ b₃).adjointAtOutput
      (fun j ↦ threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ (j + 1)) a₁ δOut = δ₁
    rw [hshift₁]
    exact hadj₁
  have htail' :
      (twoLayerNet W₂ b₂ W₃ b₃).backpropParamGrad
          (fun j ↦ threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ (j + 1))
          (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ 0
            (CalculusMatrix.euclidOfFun
              ((⟨W₁ᵀ, b₁⟩ : NeuralNetwork.AffineLayer d₀ d₁).eval x))).ofLp
          δOut =
        Fin.append
          ((oneLayerParamJacobian d₁ d₂ a₁)ᵀ.mulVec
            ((CalculusMatrix.euclideanJacobianMat act₂ z₂)ᵀ.mulVec δ₂))
          ((oneLayerParamJacobian d₂ d₃ a₂)ᵀ.mulVec δOut) := by
    change (twoLayerNet W₂ b₂ W₃ b₃).backpropParamGrad
      (fun j ↦ threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ (j + 1)) a₁ δOut = _
    rw [hshift₁]
    exact htail
  refine congrArg₂ Fin.append ?_ htail'
  exact congrArg (fun v ↦ (oneLayerParamJacobian d₀ d₁ x)ᵀ.mulVec
    ((CalculusMatrix.euclideanJacobianMat act₁ z₁)ᵀ.mulVec v)) hadj₁'

/-- **Subsection 3.3 Three-Layer / LeNet Gradient Theorem**: for `act₁, act₂` differentiable
along the forward pass at `x` and differentiable loss `loss`, `backpropParamGrad` equals the
parameter gradient. -/
theorem gradient_threeLayerNet_eq_backprop {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    {act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    {act₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) (x : Fin d₀ → ℝ)
    (hact₁ : DifferentiableAt ℝ act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁)))
    (hact₂ : DifferentiableAt ℝ act₂
      (euclidOfFun (W₂ᵀ.mulVec (act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁))).ofLp + b₂)))
    {loss : EuclideanSpace ℝ (Fin d₃) → ℝ}
    (hloss : DifferentiableAt ℝ loss ((threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).evalPreAct
      (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃) x
      (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).packParams)) :
    (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).backpropParamGrad
        (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃) x
        (∇ loss ((threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).evalPreAct
          (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃) x
          (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).packParams)).ofLp =
      (∇ (fun θ ↦ loss ((threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).evalPreAct
        (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃) x θ))
        (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).packParams).ofLp :=
  backpropGrad_eq_gradient (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃)
    (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃)
    ((threeLayerNet_differentiableAtInput W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ x).mpr ⟨hact₁, hact₂⟩)
    hloss

/-- Parameter dimension `266,610` of LeNet `784 → 300 → 100 → 10` (`fig:threelayernetwork`). -/
theorem leNet300_100_10_paramDim :
    (threeLayerNet (0 : Matrix (Fin 784) (Fin 300) ℝ) 0
      (0 : Matrix (Fin 300) (Fin 100) ℝ) 0
      (0 : Matrix (Fin 100) (Fin 10) ℝ) 0).paramBlockDim = 266610 := by
  rw [threeLayerNet_paramBlockDim]

end TwoAndThreeLayer

/-! ### Non-Vacuity Witnesses (2-Layer Sigmoid and 3-Layer ReLU + Softmax/CE) -/

section Witnesses

private lemma oneLayerParamJacobian_transpose_mulVec_bias (dIn dOut : ℕ) (u : Fin dIn → ℝ)
    (δ : Fin dOut → ℝ) (i : Fin dOut) :
    ((oneLayerParamJacobian dIn dOut u)ᵀ.mulVec δ) (Fin.natAdd (dOut * dIn) i) = δ i := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ k : Fin dOut,
      (oneLayerParamJacobian dIn dOut u)ᵀ (Fin.natAdd (dOut * dIn) i) k * δ k =
        if k = i then δ i else 0 := by
    intro k
    have hjac :
        oneLayerParamJacobian dIn dOut u k (Fin.natAdd (dOut * dIn) i) =
          (Matrix.of fun r idx ↦
            Fin.addCases
              (fun k₁ : Fin (dOut * dIn) ↦
                if r = (finProdFinEquiv.symm k₁).1 then u (finProdFinEquiv.symm k₁).2 else 0)
              (fun r₁ : Fin dOut ↦ if r = r₁ then 1 else 0) idx)
            k (Fin.natAdd (dOut * dIn) i) :=
      congrArg (fun M : Matrix (Fin dOut) (Fin (dOut * dIn + dOut)) ℝ ↦
        M k (Fin.natAdd (dOut * dIn) i)) (NeuralNetwork.oneLayerParamJacobian_def dIn dOut u)
    rw [Matrix.transpose_apply, hjac, Matrix.of_apply, Fin.addCases_right]
    split_ifs with hk
    · subst hk; simp
    · simp
  simp_rw [hterm, Finset.sum_ite_eq']
  simp

/-- **Non-vacuity witness for `backpropGrad_eq_gradient`**: the `4 → 5 → 3` two-layer network
of Subsection 3.2 (`fig:twolayernetwork`) with nonzero weights, nonlinear coordinatewise sigmoid
hidden activation, and one-hot Softmax + Cross-Entropy loss jointly satisfies all hypotheses and
the conclusion of Algorithm 1. -/
theorem exists_backpropGrad_eq_gradient_witness :
    ∃ (c : NeuralNetwork.ANNChain 4 3) (σ : c.VectorActSchedule)
      (x : Fin 4 → ℝ) (y : EuclideanSpace ℝ (Fin 3)),
      c.length = 2 ∧
      c.HasPosDims ∧
      c.paramBlockDim = 43 ∧
      (∑ i : Fin 3, y.ofLp i = 1) ∧
      c.DifferentiableAtInput σ x ∧
      DifferentiableAt ℝ
        (fun z ↦ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp))
        (c.evalPreAct σ x c.packParams) ∧
      c.backpropParamGrad σ x
        (∇ (fun z ↦ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp))
          (c.evalPreAct σ x c.packParams)).ofLp ≠ 0 ∧
      c.backpropParamGrad σ x
        (∇ (fun z ↦ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp))
          (c.evalPreAct σ x c.packParams)).ofLp =
        (∇ (fun θ ↦ InformationTheory.crossEntropy y.ofLp
          (InformationTheory.softmax (c.evalPreAct σ x θ).ofLp)) c.packParams).ofLp := by
  let W₁ : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun _ _ ↦ 1
  let b₁ : Fin 5 → ℝ := fun _ ↦ 1
  let W₂ : Matrix (Fin 5) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
  let b₂ : Fin 3 → ℝ := fun _ ↦ 0
  let act₁ : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
    fun u ↦ WithLp.toLp 2 (NeuralNetwork.multidimAct Real.sigmoid u.ofLp)
  let c : NeuralNetwork.ANNChain 4 3 := twoLayerNet W₁ b₁ W₂ b₂
  let σ : c.VectorActSchedule := twoLayerActSchedule W₁ b₁ act₁ W₂ b₂
  let x : Fin 4 → ℝ := fun _ ↦ 1
  let y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hy : ∑ i : Fin 3, y.ofLp i = 1 := by
    simp [y, EuclideanSpace.single, PiLp.single_apply]
  have hact₁ : DifferentiableAt ℝ act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁)) :=
    differentiableAt_elemAct fun _ ↦ (Real.hasDerivAt_sigmoid _).differentiableAt
  have hdiff : c.DifferentiableAtInput σ x :=
    (twoLayerNet_differentiableAtInput W₁ b₁ act₁ W₂ b₂ x).mpr hact₁
  have hloss :
      DifferentiableAt ℝ
        (fun z ↦ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp))
        (c.evalPreAct σ x c.packParams) :=
    differentiableAt_ceLoss_softmax y (c.evalPreAct σ x c.packParams) hy
  have hpos : c.HasPosDims := by
    rw [show c = twoLayerNet W₁ b₁ W₂ b₂ from rfl, twoLayerNet_def,
      NeuralNetwork.ANNChain.hasPosDims_cons, NeuralNetwork.ANNChain.hasPosDims_single]
    omega
  have hne :
      c.backpropParamGrad σ x
        (∇ (fun z ↦ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp))
          (c.evalPreAct σ x c.packParams)).ofLp ≠ 0 := by
    intro hzero
    let idx : Fin c.paramBlockDim := Fin.natAdd (5 * 4 + 5) (Fin.natAdd (3 * 5) (0 : Fin 3))
    have hidx := congrArg (fun v : Fin c.paramBlockDim → ℝ ↦ v idx) hzero
    have hcons := congrArg (fun v ↦ v idx)
      (NeuralNetwork.ANNChain.backpropParamGrad_cons (head := ⟨W₁ᵀ, b₁⟩)
        (tail := NeuralNetwork.ANNChain.single ⟨W₂ᵀ, b₂⟩) σ x
        (∇ (fun z ↦ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp))
          (c.evalPreAct σ x c.packParams)).ofLp)
    have hsingle := congrArg (fun v ↦ v (Fin.natAdd (3 * 5) (0 : Fin 3)))
      (NeuralNetwork.ANNChain.backpropParamGrad_single (L := ⟨W₂ᵀ, b₂⟩) (fun j ↦ σ (j + 1))
        (σ 0 (euclidOfFun ((⟨W₁ᵀ, b₁⟩ : NeuralNetwork.AffineLayer 4 5).eval x))).ofLp
        (∇ (fun z ↦ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp))
          (c.evalPreAct σ x c.packParams)).ofLp)
    have hstep :
        c.backpropParamGrad σ x
          (∇ (fun z ↦ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp))
            (c.evalPreAct σ x c.packParams)).ofLp idx =
          (∇ (fun z ↦ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp))
            (c.evalPreAct σ x c.packParams)).ofLp (0 : Fin 3) := by
      refine hcons.trans ((Fin.append_right _ _ _).trans (hsingle.trans ?_))
      exact oneLayerParamJacobian_transpose_mulVec_bias 5 3 _ _ (0 : Fin 3)
    have hgrad_ce := congrArg (fun v : Fin 3 → ℝ ↦ v (0 : Fin 3))
      (gradient_ceLoss_softmax y (c.evalPreAct σ x c.packParams) hy)
    have hval :
        c.backpropParamGrad σ x
          (∇ (fun z ↦ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp))
            (c.evalPreAct σ x c.packParams)).ofLp idx =
          -(1 - InformationTheory.softmax (c.evalPreAct σ x c.packParams).ofLp 0) := by
      refine hstep.trans (hgrad_ce.trans ?_)
      simp [y, EuclideanSpace.single]
    have hlt : InformationTheory.softmax (c.evalPreAct σ x c.packParams).ofLp 0 < 1 :=
      softmax_lt_one (by decide : 1 < 3) _ 0
    rw [hval] at hidx
    simp only [Pi.zero_apply] at hidx
    linarith
  exact ⟨c, σ, x, y, rfl, hpos, rfl, hy, hdiff, hloss, hne,
    backpropGrad_eq_gradient c σ hdiff hloss⟩

/-- **Three-layer ReLU + Softmax/CE non-vacuity witness**: a `2 → 2 → 2 → 3` three-layer
network (`threeLayerNet`) with nonzero weights and input, coordinatewise `NeuralNetwork.relu`
hidden activations with mixed positive and negative pre-activations away from zero, and one-hot
Softmax + Cross-Entropy loss jointly satisfies `DifferentiableAtInput`, Softmax/CE
differentiability, strictly nonzero parameter gradient, and exact Algorithm 1 backpropagation
equality. -/
theorem exists_threeLayer_relu_softmax_witness :
    ∃ (c : NeuralNetwork.ANNChain 2 3) (x : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 3)),
      let σ : c.VectorActSchedule := c.elemActSchedule (fun _ ↦ NeuralNetwork.relu)
      c.length = 3 ∧
      c.HasPosDims ∧
      c.paramBlockDim = 21 ∧
      (∑ i : Fin 3, y.ofLp i = 1) ∧
      c.DifferentiableAtInput σ x ∧
      DifferentiableAt ℝ
        (fun z ↦ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp))
        (c.evalPreAct σ x c.packParams) ∧
      c.backpropParamGrad σ x
        (-(y.ofLp - InformationTheory.softmax (c.evalPreAct σ x c.packParams).ofLp)) ≠ 0 ∧
      c.backpropParamGrad σ x
        (-(y.ofLp - InformationTheory.softmax (c.evalPreAct σ x c.packParams).ofLp)) =
        (∇ (fun θ ↦ InformationTheory.crossEntropy y.ofLp
          (InformationTheory.softmax (c.evalPreAct σ x θ).ofLp)) c.packParams).ofLp := by
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, -2]]
  let b₁ : Fin 2 → ℝ := ![0, -1]
  let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![1, 1]]
  let b₂ : Fin 2 → ℝ := ![1, 0]
  let W₃ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, -1], ![0, 1, 1]]
  let b₃ : Fin 3 → ℝ := ![0, 1, 0]
  let c : NeuralNetwork.ANNChain 2 3 := threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃
  let σ : c.VectorActSchedule := c.elemActSchedule (fun _ ↦ NeuralNetwork.relu)
  let x : Fin 2 → ℝ := ![2, 1]
  let y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hy : ∑ i : Fin 3, y.ofLp i = 1 := by
    simp [y, EuclideanSpace.single, PiLp.single_apply]
  have hz₁_val : W₁ᵀ.mulVec x + b₁ = ![2, -1] := by
    ext j
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
    fin_cases j <;> norm_num [W₁, b₁, x]
  have hz₁ : ∀ i : Fin 2, (euclidOfFun (W₁ᵀ.mulVec x + b₁)).ofLp i ≠ 0 := by
    intro i
    rw [euclidOfFun_ofLp, hz₁_val]
    fin_cases i <;> norm_num
  have hact₁ : DifferentiableAt ℝ (σ 0) (euclidOfFun (W₁ᵀ.mulVec x + b₁)) :=
    differentiableAt_elemAct_relu hz₁
  have hrelu_eval :
      (σ 0 (euclidOfFun (W₁ᵀ.mulVec x + b₁))).ofLp = ![2, 0] := by
    have h : NeuralNetwork.multidimAct NeuralNetwork.relu (W₁ᵀ.mulVec x + b₁) = ![2, 0] := by
      ext j
      rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.relu_def, hz₁_val]
      fin_cases j <;> norm_num
    exact h
  have hz₂_val : W₂ᵀ.mulVec ![2, 0] + b₂ = ![3, -2] := by
    ext j
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
    fin_cases j <;> norm_num [W₂, b₂]
  have hz₂ :
      ∀ i : Fin 2,
        (euclidOfFun (W₂ᵀ.mulVec (σ 0 (euclidOfFun (W₁ᵀ.mulVec x + b₁))).ofLp + b₂)).ofLp i ≠
          0 := by
    intro i
    rw [hrelu_eval, euclidOfFun_ofLp, hz₂_val]
    fin_cases i <;> norm_num
  have hact₂ :
      DifferentiableAt ℝ (σ 1)
        (euclidOfFun (W₂ᵀ.mulVec (σ 0 (euclidOfFun (W₁ᵀ.mulVec x + b₁))).ofLp + b₂)) :=
    differentiableAt_elemAct_relu hz₂
  have hdiff : c.DifferentiableAtInput σ x := by
    exact ⟨hact₁, hact₂, trivial⟩
  have hloss :
      DifferentiableAt ℝ
        (fun z ↦ InformationTheory.crossEntropy y.ofLp (InformationTheory.softmax z.ofLp))
        (c.evalPreAct σ x c.packParams) :=
    differentiableAt_ceLoss_softmax y (c.evalPreAct σ x c.packParams) hy
  have hpos : c.HasPosDims := by
    dsimp only [c]
    rw [threeLayerNet_def, NeuralNetwork.ANNChain.hasPosDims_cons,
      NeuralNetwork.ANNChain.hasPosDims_cons, NeuralNetwork.ANNChain.hasPosDims_single]
    omega
  have hne :
      c.backpropParamGrad σ x
        (-(y.ofLp - InformationTheory.softmax (c.evalPreAct σ x c.packParams).ofLp)) ≠ 0 := by
    intro hzero
    let idxMid : Fin (twoLayerNet W₂ b₂ W₃ b₃).paramBlockDim :=
      Fin.natAdd (2 * 2 + 2) (Fin.natAdd (3 * 2) (1 : Fin 3))
    let idx : Fin c.paramBlockDim := Fin.natAdd (2 * 2 + 2) idxMid
    have hidx := congrArg (fun v : Fin c.paramBlockDim → ℝ ↦ v idx) hzero
    have hcons₁ := congrArg (fun v ↦ v idx)
      (NeuralNetwork.ANNChain.backpropParamGrad_cons (head := ⟨W₁ᵀ, b₁⟩)
        (tail := twoLayerNet W₂ b₂ W₃ b₃) σ x
        (-(y.ofLp - InformationTheory.softmax (c.evalPreAct σ x c.packParams).ofLp)))
    have hcons₂ := congrArg (fun v ↦ v idxMid)
      (NeuralNetwork.ANNChain.backpropParamGrad_cons (head := ⟨W₂ᵀ, b₂⟩)
        (tail := NeuralNetwork.ANNChain.single ⟨W₃ᵀ, b₃⟩)
        (fun j ↦ σ (j + 1))
        (σ 0 (euclidOfFun ((⟨W₁ᵀ, b₁⟩ : NeuralNetwork.AffineLayer 2 2).eval x))).ofLp
        (-(y.ofLp - InformationTheory.softmax (c.evalPreAct σ x c.packParams).ofLp)))
    have hsingle := congrArg (fun v ↦ v (Fin.natAdd (3 * 2) (1 : Fin 3)))
      (NeuralNetwork.ANNChain.backpropParamGrad_single (L := ⟨W₃ᵀ, b₃⟩)
        (fun j ↦ σ (j + 2))
        (σ 1 (euclidOfFun ((⟨W₂ᵀ, b₂⟩ : NeuralNetwork.AffineLayer 2 2).eval
          (σ 0 (euclidOfFun ((⟨W₁ᵀ, b₁⟩ : NeuralNetwork.AffineLayer 2 2).eval x))).ofLp))).ofLp
        (-(y.ofLp - InformationTheory.softmax (c.evalPreAct σ x c.packParams).ofLp)))
    have hstep :
        c.backpropParamGrad σ x
            (-(y.ofLp - InformationTheory.softmax (c.evalPreAct σ x c.packParams).ofLp)) idx =
          -(1 - InformationTheory.softmax (c.evalPreAct σ x c.packParams).ofLp 1) := by
      refine hcons₁.trans ((Fin.append_right _ _ _).trans (hcons₂.trans
        ((Fin.append_right _ _ _).trans (hsingle.trans ?_))))
      refine (oneLayerParamJacobian_transpose_mulVec_bias 2 3 _ _ (1 : Fin 3)).trans ?_
      simp [y, EuclideanSpace.single]
    have hlt : InformationTheory.softmax (c.evalPreAct σ x c.packParams).ofLp 1 < 1 :=
      softmax_lt_one (by decide : 1 < 3) _ 1
    rw [hstep] at hidx
    simp only [Pi.zero_apply] at hidx
    linarith
  exact ⟨c, x, y, rfl, hpos, rfl, hy, hdiff, hloss, hne,
    backpropGrad_ceLoss_softmax_eq_gradient c σ hdiff y hy⟩

end Witnesses

end Papers.arxiv_2301_09977
