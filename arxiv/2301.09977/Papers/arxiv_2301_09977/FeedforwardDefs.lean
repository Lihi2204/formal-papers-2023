module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Damadi, Golnaz Moharrer, Mostafa
   Cham, "The Backpropagation algorithm for a math student", arXiv:2301.09977 (v1),
   https://arxiv.org/abs/2301.09977v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.ParameterBackprop
public import Papers.arxiv_2301_09977.Operators

/-!
# Single-Layer Operators and 1-, 2-, and 3-Layer `ANNChain` Constructors

Recalls single-layer parameter and input Jacobian operators from
`PaperLib.NumericalAnalysis.NeuralNetwork.ParameterBackprop` and specializes
`NeuralNetwork.ANNChain` and `NeuralNetwork.ANNChain.VectorActSchedule` to the 1-, 2-, and
3-layer feedforward architectures (`z = Wᵀ x + b` convention) of `arXiv:2301.09977v1`
(Subsections 3.1–3.3).
-/

public section

namespace Papers.arxiv_2301_09977

open scoped Matrix

/-! ### Single-Layer Affine Pre-Activation and Jacobian Operators (Subsection 3.1) -/

section OneLayerDefs

/-- Reconstruct an `AffineLayer dIn dOut` from a packed Euclidean parameter vector. -/
abbrev affineLayerOfParams := @NeuralNetwork.affineLayerOfParams

/-- Pre-activation affine map `θ = [Vec(W)ᵀ, bᵀ]ᵀ ↦ Wᵀ *ᵥ x + b` via `AffineLayer.eval`. -/
abbrev affinePreAct := @NeuralNetwork.affinePreAct

lemma affinePreAct_ofLp (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (θ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) (i : Fin dOut) :
    (affinePreAct dIn dOut x θ).ofLp i =
      (∑ j : Fin dIn, unpackWeight dIn dOut θ j i * x j) + unpackBias dIn dOut θ i :=
  NeuralNetwork.affinePreAct_ofLp dIn dOut x θ i

/-- Block Jacobian matrix `[I_{dOut} ⊗ xᵀ | I_{dOut}]` of dimension `dOut × (dOut * dIn + dOut)`.
-/
abbrev oneLayerParamJacobian := @NeuralNetwork.oneLayerParamJacobian

/-- Fréchet derivative CLM `dθ ↦ euclidOfFun ((oneLayerParamJacobian dIn dOut x).mulVec dθ.ofLp)`
of `affinePreAct dIn dOut x`. -/
noncomputable abbrev oneLayerParamFDerivCLM := @NeuralNetwork.oneLayerParamFDerivCLM

lemma oneLayerParamFDerivCLM_apply (dIn dOut : ℕ) (x : Fin dIn → ℝ)
    (dθ : EuclideanSpace ℝ (Fin (dOut * dIn + dOut))) :
    oneLayerParamFDerivCLM dIn dOut x dθ =
      euclidOfFun ((oneLayerParamJacobian dIn dOut x).mulVec dθ.ofLp) :=
  NeuralNetwork.oneLayerParamFDerivCLM_apply dIn dOut x dθ

/-- Fréchet derivative CLM `dx ↦ euclidOfFun (W.mulVec dx.ofLp)` for an affine layer weight
matrix `W : Matrix (Fin dOut) (Fin dIn) ℝ`. -/
noncomputable abbrev affineInputFDerivCLM := @NeuralNetwork.affineInputFDerivCLM

lemma affineInputFDerivCLM_apply {dIn dOut : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (dx : EuclideanSpace ℝ (Fin dIn)) :
    affineInputFDerivCLM W dx = euclidOfFun (W.mulVec dx.ofLp) :=
  NeuralNetwork.affineInputFDerivCLM_apply W dx

/-- Evaluating `evalPreAct` at `c.packParams` with constant scalar activation `a` on hidden layers
coincides coordinatewise with `c.realize a x`. -/
theorem evalPreAct_elemActSchedule_eq_realize {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (c.evalPreAct (c.elemActSchedule (fun _ ↦ a)) x c.packParams).ofLp = c.realize a x :=
  NeuralNetwork.ANNChain.evalPreAct_elemActSchedule_eq_realize c a x

end OneLayerDefs

/-! ### 1-, 2-, and 3-Layer `ANNChain` Constructors and Schedules (Subsections 3.1–3.3) -/

section LayerConstructors

/-- Construct a single-layer `ANNChain d₀ d₁` with weight `Wᵀ` and bias `b` (Subsection 3.1). -/
abbrev oneLayerNet {d₀ d₁ : ℕ}
    (W : Matrix (Fin d₀) (Fin d₁) ℝ) (b : Fin d₁ → ℝ) : NeuralNetwork.ANNChain d₀ d₁ :=
  NeuralNetwork.ANNChain.single ⟨Wᵀ, b⟩

lemma oneLayerNet_def {d₀ d₁ : ℕ} (W : Matrix (Fin d₀) (Fin d₁) ℝ) (b : Fin d₁ → ℝ) :
    oneLayerNet W b = NeuralNetwork.ANNChain.single ⟨Wᵀ, b⟩ := rfl

@[simp] lemma oneLayerNet_length {d₀ d₁ : ℕ}
    (W : Matrix (Fin d₀) (Fin d₁) ℝ) (b : Fin d₁ → ℝ) : (oneLayerNet W b).length = 1 := rfl

@[simp] lemma oneLayerNet_paramBlockDim {d₀ d₁ : ℕ}
    (W : Matrix (Fin d₀) (Fin d₁) ℝ) (b : Fin d₁ → ℝ) :
    (oneLayerNet W b).paramBlockDim = d₁ * d₀ + d₁ := rfl

lemma oneLayerNet_packParams {d₀ d₁ : ℕ} (W : Matrix (Fin d₀) (Fin d₁) ℝ) (b : Fin d₁ → ℝ) :
    (oneLayerNet W b).packParams = packParams W b := rfl

lemma oneLayerNet_differentiableAtInput {d₀ d₁ : ℕ}
    (W : Matrix (Fin d₀) (Fin d₁) ℝ) (b : Fin d₁ → ℝ)
    (σ : (oneLayerNet W b).VectorActSchedule) (x : Fin d₀ → ℝ) :
    (oneLayerNet W b).DifferentiableAtInput σ x ↔ True := Iff.rfl

lemma oneLayerNet_evalPreAct_packParams {d₀ d₁ : ℕ}
    (W : Matrix (Fin d₀) (Fin d₁) ℝ) (b : Fin d₁ → ℝ)
    (σ : (oneLayerNet W b).VectorActSchedule) (x : Fin d₀ → ℝ) :
    (oneLayerNet W b).evalPreAct σ x (oneLayerNet W b).packParams =
      euclidOfFun (Wᵀ.mulVec x + b) :=
  NeuralNetwork.affinePreAct_packWeightBias ⟨Wᵀ, b⟩ x

/-- Construct a two-layer `ANNChain d₀ d₂` with weights `W₁ᵀ, W₂ᵀ` and biases `b₁, b₂` (§3.2). -/
abbrev twoLayerNet {d₀ d₁ d₂ : ℕ} (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ) : NeuralNetwork.ANNChain d₀ d₂ :=
  NeuralNetwork.ANNChain.cons ⟨W₁ᵀ, b₁⟩ (NeuralNetwork.ANNChain.single ⟨W₂ᵀ, b₂⟩)

lemma twoLayerNet_def {d₀ d₁ d₂ : ℕ} (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ) :
    twoLayerNet W₁ b₁ W₂ b₂ =
      NeuralNetwork.ANNChain.cons ⟨W₁ᵀ, b₁⟩ (NeuralNetwork.ANNChain.single ⟨W₂ᵀ, b₂⟩) := rfl

lemma twoLayerNet_length {d₀ d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ) :
    (twoLayerNet W₁ b₁ W₂ b₂).length = 2 := rfl

@[simp] lemma twoLayerNet_dimAt_one {d₀ d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ) :
    (twoLayerNet W₁ b₁ W₂ b₂).dimAt 1 = d₁ := rfl

@[simp] lemma twoLayerNet_paramBlockDim {d₀ d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ) :
    (twoLayerNet W₁ b₁ W₂ b₂).paramBlockDim = (d₁ * d₀ + d₁) + (d₂ * d₁ + d₂) := rfl

lemma twoLayerNet_packParams {d₀ d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ) :
    (twoLayerNet W₁ b₁ W₂ b₂).packParams =
      euclidOfFun (Fin.append (packParams W₁ b₁).ofLp (packParams W₂ b₂).ofLp) := rfl

/-- Hidden-layer vector activation schedule for `twoLayerNet` (`0 ↦ act₁`, `_ + 1 ↦ id`). -/
@[expose] def twoLayerActSchedule {d₀ d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ) :
    (twoLayerNet W₁ b₁ W₂ b₂).VectorActSchedule
  | 0 => act₁
  | _ + 1 => id

@[simp] lemma twoLayerActSchedule_zero {d₀ d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ) :
    twoLayerActSchedule W₁ b₁ act₁ W₂ b₂ 0 = act₁ := rfl

@[simp] lemma twoLayerActSchedule_succ {d₀ d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ) (j : ℕ) :
    twoLayerActSchedule W₁ b₁ act₁ W₂ b₂ (j + 1) = id := rfl

lemma twoLayerNet_differentiableAtInput {d₀ d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ) (x : Fin d₀ → ℝ) :
    (twoLayerNet W₁ b₁ W₂ b₂).DifferentiableAtInput
        (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂) x ↔
      DifferentiableAt ℝ act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁)) :=
  (and_true _).to_iff

lemma twoLayerNet_evalPreAct_packParams {d₀ d₁ d₂ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ) (x : Fin d₀ → ℝ) :
    (twoLayerNet W₁ b₁ W₂ b₂).evalPreAct
        (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂) x (twoLayerNet W₁ b₁ W₂ b₂).packParams =
      euclidOfFun (W₂ᵀ.mulVec (act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁))).ofLp + b₂) := by
  have h1 := NeuralNetwork.ANNChain.evalPreAct_cons ⟨W₁ᵀ, b₁⟩
    (NeuralNetwork.ANNChain.single ⟨W₂ᵀ, b₂⟩)
    (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂) x (twoLayerNet W₁ b₁ W₂ b₂).packParams
  have h2 := NeuralNetwork.ANNChain.evalPreAct_single ⟨W₂ᵀ, b₂⟩
    (fun j ↦ twoLayerActSchedule W₁ b₁ act₁ W₂ b₂ (j + 1))
    (twoLayerActSchedule W₁ b₁ act₁ W₂ b₂ 0
      (NeuralNetwork.affinePreAct d₀ d₁ x
        (NeuralNetwork.ANNChain.headParams (twoLayerNet W₁ b₁ W₂ b₂).packParams))).ofLp
    (NeuralNetwork.ANNChain.tailParams (twoLayerNet W₁ b₁ W₂ b₂).packParams)
  refine h1.trans (h2.trans ?_)
  rw [twoLayerActSchedule_zero,
    NeuralNetwork.ANNChain.headParams_packParams_cons,
    NeuralNetwork.ANNChain.tailParams_packParams_cons,
    NeuralNetwork.ANNChain.packParams_single,
    NeuralNetwork.affinePreAct_packWeightBias,
    NeuralNetwork.affinePreAct_packWeightBias]
  rfl

/-- Construct a three-layer `ANNChain d₀ d₃` with weights `W₁ᵀ, W₂ᵀ, W₃ᵀ` and biases
`b₁, b₂, b₃` (§3.3). -/
abbrev threeLayerNet {d₀ d₁ d₂ d₃ : ℕ} (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) : NeuralNetwork.ANNChain d₀ d₃ :=
  NeuralNetwork.ANNChain.cons ⟨W₁ᵀ, b₁⟩
    (NeuralNetwork.ANNChain.cons ⟨W₂ᵀ, b₂⟩ (NeuralNetwork.ANNChain.single ⟨W₃ᵀ, b₃⟩))

lemma threeLayerNet_def {d₀ d₁ d₂ d₃ : ℕ} (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) :
    threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃ =
      NeuralNetwork.ANNChain.cons ⟨W₁ᵀ, b₁⟩
        (NeuralNetwork.ANNChain.cons ⟨W₂ᵀ, b₂⟩ (NeuralNetwork.ANNChain.single ⟨W₃ᵀ, b₃⟩)) := rfl

lemma threeLayerNet_length {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) :
    (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).length = 3 := rfl

@[simp] lemma threeLayerNet_dimAt_one {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) :
    (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).dimAt 1 = d₁ := rfl

@[simp] lemma threeLayerNet_dimAt_two {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) :
    (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).dimAt 2 = d₂ := rfl

@[simp] lemma threeLayerNet_paramBlockDim {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) :
    (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).paramBlockDim =
      (d₁ * d₀ + d₁) + ((d₂ * d₁ + d₂) + (d₃ * d₂ + d₃)) := rfl

lemma threeLayerNet_packParams {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) :
    (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).packParams =
      euclidOfFun (Fin.append (packParams W₁ b₁).ofLp
        (euclidOfFun (Fin.append (packParams W₂ b₂).ofLp (packParams W₃ b₃).ofLp)).ofLp) := rfl

/-- Hidden-layer vector activation schedule for `threeLayerNet` (`0 ↦ act₁`, `1 ↦ act₂`,
`_ + 2 ↦ id`). -/
@[expose] def threeLayerActSchedule {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (act₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) :
    (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).VectorActSchedule
  | 0 => act₁
  | 1 => act₂
  | _ + 2 => id

@[simp] lemma threeLayerActSchedule_zero {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (act₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) :
    threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ 0 = act₁ := rfl

@[simp] lemma threeLayerActSchedule_one {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (act₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) :
    threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ 1 = act₂ := rfl

@[simp] lemma threeLayerActSchedule_succ_succ {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (act₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) (j : ℕ) :
    threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ (j + 2) = id := rfl

lemma threeLayerActSchedule_shift {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (act₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) :
    (fun j ↦ threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ (j + 1)) =
      twoLayerActSchedule W₂ b₂ act₂ W₃ b₃ :=
  funext fun j ↦ by cases j <;> rfl

lemma threeLayerNet_differentiableAtInput {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (act₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) (x : Fin d₀ → ℝ) :
    (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).DifferentiableAtInput
        (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃) x ↔
      DifferentiableAt ℝ act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁)) ∧
        DifferentiableAt ℝ act₂
          (euclidOfFun (W₂ᵀ.mulVec (act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁))).ofLp + b₂)) :=
  and_congr_right fun _ ↦ (and_true _).to_iff

lemma threeLayerNet_evalPreAct_packParams {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : Matrix (Fin d₀) (Fin d₁) ℝ) (b₁ : Fin d₁ → ℝ)
    (act₁ : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁))
    (W₂ : Matrix (Fin d₁) (Fin d₂) ℝ) (b₂ : Fin d₂ → ℝ)
    (act₂ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂))
    (W₃ : Matrix (Fin d₂) (Fin d₃) ℝ) (b₃ : Fin d₃ → ℝ) (x : Fin d₀ → ℝ) :
    (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).evalPreAct
        (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃) x
        (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).packParams =
      euclidOfFun (W₃ᵀ.mulVec
        (act₂ (euclidOfFun
          (W₂ᵀ.mulVec (act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁))).ofLp + b₂))).ofLp + b₃) := by
  have h1 := NeuralNetwork.ANNChain.evalPreAct_cons ⟨W₁ᵀ, b₁⟩
    (twoLayerNet W₂ b₂ W₃ b₃)
    (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃) x
    (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).packParams
  have hz1 :
      NeuralNetwork.affinePreAct d₀ d₁ x
        (NeuralNetwork.ANNChain.headParams (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).packParams) =
      euclidOfFun (W₁ᵀ.mulVec x + b₁) := by
    rw [NeuralNetwork.ANNChain.headParams_packParams_cons]
    exact NeuralNetwork.affinePreAct_packWeightBias ⟨W₁ᵀ, b₁⟩ x
  refine h1.trans ?_
  calc (twoLayerNet W₂ b₂ W₃ b₃).evalPreAct
        (fun j ↦ threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ (j + 1))
        (threeLayerActSchedule W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃ 0
          (NeuralNetwork.affinePreAct d₀ d₁ x
            (NeuralNetwork.ANNChain.headParams (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).packParams))).ofLp
        (NeuralNetwork.ANNChain.tailParams (threeLayerNet W₁ b₁ W₂ b₂ W₃ b₃).packParams)
      = (twoLayerNet W₂ b₂ W₃ b₃).evalPreAct (twoLayerActSchedule W₂ b₂ act₂ W₃ b₃)
          (act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁))).ofLp
          (twoLayerNet W₂ b₂ W₃ b₃).packParams := by
        congr 1
        · exact threeLayerActSchedule_shift W₁ b₁ act₁ W₂ b₂ act₂ W₃ b₃
        · rw [hz1]; rfl
        · exact NeuralNetwork.ANNChain.tailParams_packParams_cons ⟨W₁ᵀ, b₁⟩
            (twoLayerNet W₂ b₂ W₃ b₃)
    _ = euclidOfFun (W₃ᵀ.mulVec
          (act₂ (euclidOfFun
            (W₂ᵀ.mulVec (act₁ (euclidOfFun (W₁ᵀ.mulVec x + b₁))).ofLp + b₂))).ofLp + b₃) :=
        twoLayerNet_evalPreAct_packParams W₂ b₂ act₂ W₃ b₃ _

end LayerConstructors

end Papers.arxiv_2301_09977
