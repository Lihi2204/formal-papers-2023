module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Barreiro-Gomez, Jorge I. Poveda,
   "Recurrent Neural Network ODE Output for Classification Problems Follows the Replicator
   Dynamics", arXiv:2312.03304v1, https://arxiv.org/abs/2312.03304. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Softmax
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2312_03304.Networks
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Recurrent Neural Networks, Euler ODE Approximation, and Classification Loss

This module formalizes Sections 2.2 and 2.3 (`\label{sec:background}`) of Barreiro-Gomez and
Poveda (`arXiv:2312.03304`):

1. **Class I (single-layer) and Class II (deep) one-to-many RNNs (`\label{eq:RNN_1}`,
   `\label{eq:RNN_2}`)**:
   `ClassIRNNParams` and `ClassIIRNNParams` formalize the discrete-time recurrences
   $a^{\langle 0 \rangle} = \sigma_{\mathrm{i}}(W_x x + b_x)$,
   $a^{\langle t+1 \rangle} = \xi^\theta_{[d_0, d_L]}(a^{\langle t \rangle})$, and
   $y^{\langle t \rangle} = \sigma_{\mathrm{o}}(W_y a^{\langle t \rangle} + b_y)$, together with
   an exact embedding `ClassIRNNParams.toClassII` showing Class I is a special case of Class II.
2. **Lipschitz regularity (`\label{regularityassumption}`) and RNN ODE (`\label{discretization}`,
   `\label{eq:RNN_shadow}`)**:
   `ClassIIRNNParams.IsRegular` formalizes Assumption 1, `ClassIIRNNParams.eulerVectorField`
   defines $\tilde{\xi}^\theta(a) = \tau^{-1}(\xi^\theta_{[d_0, d_L]}(a) - a)$ with exact discrete
   Euler step identity `hiddenState_succ_eq_euler_step`, Lipschitz continuity of
   $\tilde{\xi}^\theta$ (`exists_lipschitzWith_eulerVectorField`), and existence and uniqueness of
   the global solution to $\dot{a}(t) = \tilde{\xi}^\theta(a(t))$, $a(0) = \phi^{\mathrm{in}}(x)$
   via `ODE.globalSolution` (`globalODESolution`, `isGlobalODESolution_globalODESolution`,
   `eq_globalODESolution`).
3. **Classification problem and cross-entropy loss (`Section 2.3`)**:
   `oneHotLabel`, `softmaxOutputLayer`, and `classificationCrossEntropyLoss` formalize the
   one-hot target encoding, softmax readout, and multi-step cross-entropy training objective,
   proving `classificationCrossEntropyLoss_eq_neg_sum_log` and nonnegativity
   `classificationCrossEntropyLoss_nonneg` on probability-simplex predictions.

## Main declarations

- `ClassIRNNParams`, `ClassIRNNParams.hiddenState`, `ClassIRNNParams.output`,
  `ClassIRNNParams.toClassII`
- `ClassIIRNNParams`, `ClassIIRNNParams.inputLayer`, `ClassIIRNNParams.hiddenMap`,
  `ClassIIRNNParams.outputLayer`, `ClassIIRNNParams.hiddenState`, `ClassIIRNNParams.output`
- `ClassIIRNNParams.IsRegular`, `ClassIIRNNParams.isRegular_of_activations`
- `ClassIIRNNParams.eulerVectorField`, `ClassIIRNNParams.hiddenState_succ_eq_euler_step`,
  `ClassIIRNNParams.exists_lipschitzWith_eulerVectorField`
- `ClassIIRNNParams.IsODESolution`, `ClassIIRNNParams.IsGlobalODESolution`,
  `ClassIIRNNParams.globalODESolution`, `ClassIIRNNParams.isGlobalODESolution_globalODESolution`,
  `ClassIIRNNParams.eq_globalODESolution`
- `oneHotLabel`, `softmaxOutputLayer`, `classificationCrossEntropyLoss`,
  `classificationCrossEntropyLoss_eq_neg_sum_log`, `classificationCrossEntropyLoss_nonneg`

## Source correspondence

Anchored to `lcsys.tex` (`arXiv:2312.03304`):

- Definition 3 (`\label{eq:RNN_1,eq:RNN_1a,eq:RNN_1b,eq:RNN_1c}`, `lcsys.tex:142-155`):
  `ClassIRNNParams`, `ClassIRNNParams.hiddenState`, `ClassIRNNParams.output`.
- Definition 4 (`\label{eq:RNN_2,eq:RNN_2a,eq:RNN_2b,eq:RNN_2c}`, `lcsys.tex:164-179`):
  `ClassIIRNNParams`, `ClassIIRNNParams.hiddenState`, `ClassIIRNNParams.output`.
- Assumption 1 (`\label{regularityassumption}`, `lcsys.tex:184-186`):
  `ClassIIRNNParams.IsRegular`, `ClassIIRNNParams.isRegular_of_activations`.
- Euler discretization and RNN ODE (`\label{discretization}`, `\label{eq:RNN_shadow}`,
  `\label{eq:RNN_parameters}`, `lcsys.tex:189-221`):
  `ClassIIRNNParams.eulerVectorField`, `ClassIIRNNParams.hiddenState_succ_eq_euler_step`,
  `ClassIIRNNParams.IsODESolution`, `ClassIIRNNParams.IsGlobalODESolution`,
  `ClassIIRNNParams.globalODESolution`.
- Classification objective (`Section 2.3`, `lcsys.tex:223-253`):
  `oneHotLabel`, `softmaxOutputLayer`, `classificationCrossEntropyLoss`,
  `classificationCrossEntropyLoss_eq_neg_sum_log`, `classificationCrossEntropyLoss_nonneg`.
-/

public section

open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2312_03304

/-! ### Class I (shallow) one-to-many recurrent neural networks (`\label{eq:RNN_1}`) -/

section ClassIRNN

/-- Parameters `(W_x, b_x, W_a, b_a, W_y, b_y)` and activation functions `(σ_i, σ_h, σ_o)` for a
Class I single-layer one-to-many RNN (`\label{eq:RNN_1}`) with input dimension `M`, hidden
dimension `d₀`, and output dimension `N`. -/
@[ext]
structure ClassIRNNParams (M d0 N : ℕ) where
  /-- Input-layer activation `σ_i`. -/
  σIn : ℝ → ℝ
  /-- Recurrent hidden-layer activation `σ_h`. -/
  σHid : ℝ → ℝ
  /-- Output-layer activation `σ_o`. -/
  σOut : ℝ → ℝ
  /-- Input-to-hidden weight matrix `W_x ∈ ℝ^{d₀ × M}`. -/
  wX : Matrix (Fin d0) (Fin M) ℝ
  /-- Input-to-hidden bias `b_x ∈ ℝ^{d₀}`. -/
  bX : Fin d0 → ℝ
  /-- Recurrent hidden-to-hidden weight matrix `W_a ∈ ℝ^{d₀ × d₀}`. -/
  wA : Matrix (Fin d0) (Fin d0) ℝ
  /-- Recurrent hidden bias `b_a ∈ ℝ^{d₀}`. -/
  bA : Fin d0 → ℝ
  /-- Hidden-to-output weight matrix `W_y ∈ ℝ^{N × d₀}`. -/
  wY : Matrix (Fin N) (Fin d0) ℝ
  /-- Output bias `b_y ∈ ℝ^N`. -/
  bY : Fin N → ℝ

/-- Input map `ϕ^{in}(x) = σ_i(W_x x + b_x)` of a Class I RNN (`\label{eq:RNN_1a}`). -/
@[expose] def ClassIRNNParams.inputLayer {M d0 N : ℕ} (p : ClassIRNNParams M d0 N)
    (x : Fin M → ℝ) : Fin d0 → ℝ :=
  affineLayerEval p.σIn p.wX p.bX x

/-- Recurrent step map `a ↦ σ_h(W_a a + b_a)` of a Class I RNN (`\label{eq:RNN_1b}`). -/
@[expose] def ClassIRNNParams.stepLayer {M d0 N : ℕ} (p : ClassIRNNParams M d0 N)
    (a : Fin d0 → ℝ) : Fin d0 → ℝ :=
  affineLayerEval p.σHid p.wA p.bA a

/-- Output map `ϕ^{out}(a) = σ_o(W_y a + b_y)` of a Class I RNN (`\label{eq:RNN_1c}`). -/
@[expose] def ClassIRNNParams.outputLayer {M d0 N : ℕ} (p : ClassIRNNParams M d0 N)
    (a : Fin d0 → ℝ) : Fin N → ℝ :=
  affineLayerEval p.σOut p.wY p.bY a

/-- Discrete-time hidden state trajectory `a^{⟨t⟩}` of a Class I RNN (`\label{eq:RNN_1}`). -/
@[expose] def ClassIRNNParams.hiddenState {M d0 N : ℕ} (p : ClassIRNNParams M d0 N)
    (x : Fin M → ℝ) : ℕ → Fin d0 → ℝ
  | 0 => p.inputLayer x
  | t + 1 => p.stepLayer (p.hiddenState x t)

/-- Base case `a^{⟨0⟩} = σ_i(W_x x + b_x)` of `ClassIRNNParams.hiddenState`. -/
@[simp, grind =]
lemma ClassIRNNParams.hiddenState_zero {M d0 N : ℕ} (p : ClassIRNNParams M d0 N)
    (x : Fin M → ℝ) :
    p.hiddenState x 0 = p.inputLayer x :=
  rfl

/-- Recursive step `a^{⟨t+1⟩} = σ_h(W_a a^{⟨t⟩} + b_a)` of `ClassIRNNParams.hiddenState`. -/
@[simp, grind =]
lemma ClassIRNNParams.hiddenState_succ {M d0 N : ℕ} (p : ClassIRNNParams M d0 N)
    (x : Fin M → ℝ) (t : ℕ) :
    p.hiddenState x (t + 1) = p.stepLayer (p.hiddenState x t) :=
  rfl

/-- Discrete-time output trajectory `y^{⟨t⟩} = σ_o(W_y a^{⟨t⟩} + b_y)` (`\label{eq:RNN_1c}`). -/
@[expose] def ClassIRNNParams.output {M d0 N : ℕ} (p : ClassIRNNParams M d0 N)
    (x : Fin M → ℝ) (t : ℕ) : Fin N → ℝ :=
  p.outputLayer (p.hiddenState x t)

end ClassIRNN

/-! ### Class II (deep) one-to-many recurrent neural networks (`\label{eq:RNN_2}`) -/

section ClassIIRNN

/-- Trainable parameters `θ̂ = (W_x, b_x, W_y, b_y, θ)` (`\label{eq:RNN_parameters}`) for a
Class II one-to-many RNN (`\label{eq:RNN_2}`) whose recurrent block is an `L`-layer network
`ξ^θ_{[d₀, d_L]}` with compatible input and output dimensions `d_L = d₀`
(`hSquare : arch.widths (Fin.last L) = arch.widths 0`). -/
@[ext]
structure ClassIIRNNParams (M N L : ℕ) (arch : FeedforwardArch L)
    (hSquare : arch.widths (Fin.last L) = arch.widths 0) where
  /-- Feedforward parameters `θ` of the recurrent block `ξ^θ_{[d₀, d_L]}`. -/
  θ : FeedforwardParams arch
  /-- Input-layer activation `σ_i`. -/
  σIn : ℝ → ℝ
  /-- Output-layer activation `σ_o`. -/
  σOut : ℝ → ℝ
  /-- Input-to-hidden weight matrix `W_x ∈ ℝ^{d₀ × M}`. -/
  wX : Matrix (Fin (arch.widths 0)) (Fin M) ℝ
  /-- Input-to-hidden bias `b_x ∈ ℝ^{d₀}`. -/
  bX : Fin (arch.widths 0) → ℝ
  /-- Hidden-to-output weight matrix `W_y ∈ ℝ^{N × d₀}`. -/
  wY : Matrix (Fin N) (Fin (arch.widths 0)) ℝ
  /-- Output bias `b_y ∈ ℝ^N`. -/
  bY : Fin N → ℝ

/-- Input layer `ϕ^{in}(x) = σ_i(W_x x + b_x)` (`\label{eq:RNN_2a}`). -/
@[expose] def ClassIIRNNParams.inputLayer {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (x : Fin M → ℝ) : Fin (arch.widths 0) → ℝ :=
  affineLayerEval p.σIn p.wX p.bX x

/-- Recurrent block `ξ^θ_{[d₀, d_L]} : ℝ^{d₀} → ℝ^{d₀}` identified along `d_L = d₀`. -/
@[expose] def ClassIIRNNParams.hiddenMap {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (a : Fin (arch.widths 0) → ℝ) :
    Fin (arch.widths 0) → ℝ :=
  fun i ↦ p.θ.eval a (Fin.cast hSquare.symm i)

/-- Definitional unfolding of `ClassIIRNNParams.hiddenMap`. -/
lemma ClassIIRNNParams.hiddenMap_def {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (a : Fin (arch.widths 0) → ℝ) :
    p.hiddenMap a = fun i ↦ p.θ.eval a (Fin.cast hSquare.symm i) :=
  rfl

/-- Coordinatewise evaluation of `ClassIIRNNParams.hiddenMap`. -/
@[simp, grind =]
lemma ClassIIRNNParams.hiddenMap_apply {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (a : Fin (arch.widths 0) → ℝ)
    (i : Fin (arch.widths 0)) :
    p.hiddenMap a i = p.θ.eval a (Fin.cast hSquare.symm i) :=
  rfl

/-- Output layer `ϕ^{out}(a) = σ_o(W_y a + b_y)` (`\label{eq:RNN_2c}`). -/
@[expose] def ClassIIRNNParams.outputLayer {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (a : Fin (arch.widths 0) → ℝ) : Fin N → ℝ :=
  affineLayerEval p.σOut p.wY p.bY a

/-- Discrete-time hidden state trajectory `a^{⟨t⟩}` of a Class II RNN (`\label{eq:RNN_2}`). -/
@[expose] def ClassIIRNNParams.hiddenState {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (x : Fin M → ℝ) : ℕ → Fin (arch.widths 0) → ℝ
  | 0 => p.inputLayer x
  | t + 1 => p.hiddenMap (p.hiddenState x t)

/-- Base case `a^{⟨0⟩} = σ_i(W_x x + b_x)` of `ClassIIRNNParams.hiddenState`. -/
@[simp, grind =]
lemma ClassIIRNNParams.hiddenState_zero {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (x : Fin M → ℝ) :
    p.hiddenState x 0 = p.inputLayer x :=
  rfl

/-- Recursive step `a^{⟨t+1⟩} = ξ^θ_{[d₀, d_L]}(a^{⟨t⟩})` of `ClassIIRNNParams.hiddenState`. -/
@[simp, grind =]
lemma ClassIIRNNParams.hiddenState_succ {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (x : Fin M → ℝ) (t : ℕ) :
    p.hiddenState x (t + 1) = p.hiddenMap (p.hiddenState x t) :=
  rfl

/-- Discrete-time output trajectory `y^{⟨t⟩} = σ_o(W_y a^{⟨t⟩} + b_y)` (`\label{eq:RNN_2c}`). -/
@[expose] def ClassIIRNNParams.output {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (x : Fin M → ℝ) (t : ℕ) : Fin N → ℝ :=
  p.outputLayer (p.hiddenState x t)

/-- One-layer feedforward architecture realizing the recurrent block of a Class I RNN. -/
@[expose] def ClassIRNNParams.toRecurrentArch {M d0 N : ℕ} (p : ClassIRNNParams M d0 N) :
    FeedforwardArch 1 where
  widths _ := d0
  activations _ := p.σHid

/-- Embed a Class I RNN as a Class II RNN with a `1`-layer recurrent block (`Remark 1`). -/
@[expose] def ClassIRNNParams.toClassII {M d0 N : ℕ} (p : ClassIRNNParams M d0 N) :
    ClassIIRNNParams M N 1 p.toRecurrentArch rfl where
  θ := ⟨fun _ ↦ p.wA, fun _ ↦ p.bA⟩
  σIn := p.σIn
  σOut := p.σOut
  wX := p.wX
  bX := p.bX
  wY := p.wY
  bY := p.bY

/-- Exact trajectory agreement between a Class I RNN and its Class II embedding `p.toClassII`. -/
theorem ClassIRNNParams.toClassII_hiddenState_eq {M d0 N : ℕ} (p : ClassIRNNParams M d0 N)
    (x : Fin M → ℝ) (t : ℕ) :
    p.toClassII.hiddenState x t = p.hiddenState x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change p.toClassII.hiddenMap (p.toClassII.hiddenState x t) = p.stepLayer (p.hiddenState x t)
    rw [ih]
    rfl

end ClassIIRNN

/-! ### Regularity assumption (`\label{regularityassumption}`), Euler vector field, and RNN ODE -/

section RNNOde

/-- **Assumption 1 (`\label{regularityassumption}`)**: the input activation `σ_i`, output
activation `σ_o`, and recurrent block `ξ^θ_{[d₀, d_L]}` are globally Lipschitz continuous. -/
@[expose] def ClassIIRNNParams.IsRegular {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K p.σIn) ∧
  (∃ K : ℝ≥0, LipschitzWith K p.σOut) ∧
  (∃ K : ℝ≥0, LipschitzWith K p.hiddenMap)

/-- Sufficient condition for Assumption 1 (`\label{regularityassumption}`): global Lipschitz
continuity of `σ_i`, `σ_o`, and each layer activation `arch.activations t` implies `p.IsRegular`.
-/
theorem ClassIIRNNParams.isRegular_of_activations {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare)
    (hIn : ∃ K : ℝ≥0, LipschitzWith K p.σIn)
    (hOut : ∃ K : ℝ≥0, LipschitzWith K p.σOut)
    (hAct : ∀ t : Fin L, ∃ K : ℝ≥0, LipschitzWith K (arch.activations t)) :
    p.IsRegular := by
  refine ⟨hIn, hOut, ?_⟩
  obtain ⟨K, hK⟩ := p.θ.exists_lipschitzWith_eval hAct
  refine ⟨K, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro i
  calc
    dist (p.hiddenMap a i) (p.hiddenMap b i)
      = dist (p.θ.eval a (Fin.cast hSquare.symm i)) (p.θ.eval b (Fin.cast hSquare.symm i)) := rfl
    _ ≤ dist (p.θ.eval a) (p.θ.eval b) := dist_le_pi_dist _ _ _
    _ ≤ (K : ℝ) * dist a b := hK.dist_le_mul a b

/-- Continuous-time RNN ODE vector field `\label{discretization}`:
`ξ̃^θ(a) := (ξ^θ_{[d₀, d_L]}(a) - a) / τ`. -/
@[expose] noncomputable def ClassIIRNNParams.eulerVectorField {M N L : ℕ}
    {arch : FeedforwardArch L} {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (τ : ℝ) (a : Fin (arch.widths 0) → ℝ) :
    Fin (arch.widths 0) → ℝ :=
  fun i ↦ (p.hiddenMap a i - a i) / τ

/-- Definitional unfolding of `ClassIIRNNParams.eulerVectorField`. -/
lemma ClassIIRNNParams.eulerVectorField_def {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (τ : ℝ) (a : Fin (arch.widths 0) → ℝ) :
    p.eulerVectorField τ a = fun i ↦ (p.hiddenMap a i - a i) / τ :=
  rfl

/-- Coordinatewise evaluation of `ClassIIRNNParams.eulerVectorField`. -/
@[simp, grind =]
lemma ClassIIRNNParams.eulerVectorField_apply {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (τ : ℝ) (a : Fin (arch.widths 0) → ℝ)
    (i : Fin (arch.widths 0)) :
    p.eulerVectorField τ a i = (p.hiddenMap a i - a i) / τ :=
  rfl

/-- Exact forward-Euler identity (`\label{discretization}`, Section 2.3): for `τ ≠ 0`, the
discrete RNN step `a^{⟨t+1⟩} = ξ^θ(a^{⟨t⟩})` coincides with `a^{⟨t⟩} + τ • ξ̃^θ(a^{⟨t⟩})`. -/
theorem ClassIIRNNParams.hiddenState_succ_eq_euler_step {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) {τ : ℝ} (hτ : τ ≠ 0) (x : Fin M → ℝ) (t : ℕ) :
    p.hiddenState x (t + 1) =
      fun i ↦ p.hiddenState x t i + τ * p.eulerVectorField τ (p.hiddenState x t) i := by
  ext i
  rw [ClassIIRNNParams.hiddenState_succ, ClassIIRNNParams.eulerVectorField_apply,
    mul_div_cancel₀ _ hτ, add_sub_cancel]

/-- Under Assumption 1 (`p.IsRegular`), the RNN ODE vector field `p.eulerVectorField τ` is
globally Lipschitz continuous for every step parameter `τ : ℝ`. -/
theorem ClassIIRNNParams.exists_lipschitzWith_eulerVectorField {M N L : ℕ}
    {arch : FeedforwardArch L} {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (hreg : p.IsRegular) (τ : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (p.eulerVectorField τ) := by
  obtain ⟨_, _, K, hK⟩ := hreg
  refine ⟨‖τ⁻¹‖₊ * (K + 1), LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [ClassIIRNNParams.eulerVectorField_apply, ClassIIRNNParams.eulerVectorField_apply,
    Real.dist_eq, ← sub_div, div_eq_inv_mul, abs_mul]
  have hdiff : |(p.hiddenMap a i - a i) - (p.hiddenMap b i - b i)| ≤
      ((K : ℝ) + 1) * dist a b := by
    have hrew : (p.hiddenMap a i - a i) - (p.hiddenMap b i - b i) =
        (p.hiddenMap a i - p.hiddenMap b i) - (a i - b i) := by ring
    rw [hrew]
    have h1 : |p.hiddenMap a i - p.hiddenMap b i| ≤ (K : ℝ) * dist a b := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist _ _ i).trans (hK.dist_le_mul a b)
    have h2 : |a i - b i| ≤ dist a b := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist a b i
    calc
      |(p.hiddenMap a i - p.hiddenMap b i) - (a i - b i)|
        ≤ |p.hiddenMap a i - p.hiddenMap b i| + |a i - b i| := abs_sub _ _
      _ ≤ (K : ℝ) * dist a b + dist a b := add_le_add h1 h2
      _ = ((K : ℝ) + 1) * dist a b := by ring
  calc
    |τ⁻¹| * |(p.hiddenMap a i - a i) - (p.hiddenMap b i - b i)|
      ≤ |τ⁻¹| * (((K : ℝ) + 1) * dist a b) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = ((‖τ⁻¹‖₊ * (K + 1) : ℝ≥0) : ℝ) * dist a b := by
        rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs]
        ring

/-- Proposition that `a : ℝ → Fin (arch.widths 0) → ℝ` solves the RNN ODE (`\label{eq:RNN_shadow}`)
`ȧ(t) = ξ̃^θ(a(t))`, `a(0) = ϕ^{in}(x)` on `[0, T]`. -/
@[expose] def ClassIIRNNParams.IsODESolution {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (τ : ℝ) (x : Fin M → ℝ) (T : ℝ)
    (a : ℝ → Fin (arch.widths 0) → ℝ) : Prop :=
  a 0 = p.inputLayer x ∧
  ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt a (p.eulerVectorField τ (a t)) (Set.Icc 0 T) t

/-- Proposition that `a : ℝ → Fin (arch.widths 0) → ℝ` solves the RNN ODE globally for all
`t : ℝ` (`Remark 3`). -/
@[expose] def ClassIIRNNParams.IsGlobalODESolution {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (τ : ℝ) (x : Fin M → ℝ)
    (a : ℝ → Fin (arch.widths 0) → ℝ) : Prop :=
  a 0 = p.inputLayer x ∧
  ∀ t : ℝ, HasDerivAt a (p.eulerVectorField τ (a t)) t

/-- Every global solution of the RNN ODE restricts to a solution on `[0, T]` for any `T : ℝ`. -/
theorem ClassIIRNNParams.IsGlobalODESolution.isODESolution {M N L : ℕ}
    {arch : FeedforwardArch L} {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    {p : ClassIIRNNParams M N L arch hSquare} {τ : ℝ} {x : Fin M → ℝ}
    {a : ℝ → Fin (arch.widths 0) → ℝ} (ha : p.IsGlobalODESolution τ x a) (T : ℝ) :
    p.IsODESolution τ x T a :=
  ⟨ha.1, fun t _ ↦ (ha.2 t).hasDerivWithinAt⟩

/-- Canonical global solution `t ↦ a(t)` to the Lipschitz RNN ODE (`\label{eq:RNN_shadow}`)
constructed via `ODE.globalSolution` under Assumption 1 (`p.IsRegular`). -/
noncomputable def ClassIIRNNParams.globalODESolution {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (hreg : p.IsRegular) (τ : ℝ)
    (x : Fin M → ℝ) : ℝ → Fin (arch.widths 0) → ℝ :=
  ODE.globalSolution (p.eulerVectorField τ)
    (p.exists_lipschitzWith_eulerVectorField hreg τ).choose_spec (p.inputLayer x)

/-- The canonical trajectory `p.globalODESolution hreg τ x` satisfies `p.IsGlobalODESolution`. -/
theorem ClassIIRNNParams.isGlobalODESolution_globalODESolution {M N L : ℕ}
    {arch : FeedforwardArch L} {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (hreg : p.IsRegular) (τ : ℝ)
    (x : Fin M → ℝ) :
    p.IsGlobalODESolution τ x (p.globalODESolution hreg τ x) :=
  ⟨ODE.globalSolution_zero _ _ _, fun t ↦ ODE.hasDerivAt_globalSolution _ _ _ t⟩

/-- Uniqueness of the RNN ODE trajectory: any global solution `a` agrees identically with
`p.globalODESolution hreg τ x` for all `t : ℝ`. -/
theorem ClassIIRNNParams.eq_globalODESolution {M N L : ℕ} {arch : FeedforwardArch L}
    {hSquare : arch.widths (Fin.last L) = arch.widths 0}
    (p : ClassIIRNNParams M N L arch hSquare) (hreg : p.IsRegular) (τ : ℝ)
    (x : Fin M → ℝ) {a : ℝ → Fin (arch.widths 0) → ℝ}
    (ha : p.IsGlobalODESolution τ x a) :
    a = p.globalODESolution hreg τ x := by
  have heq := ODE.eq_globalSolution (p.eulerVectorField τ)
    (p.exists_lipschitzWith_eulerVectorField hreg τ).choose_spec ha.2
  rw [ha.1] at heq
  exact heq

end RNNOde

/-! ### Classification problem and cross-entropy training objective (`Section 2.3`) -/

section ClassificationProblem

/-- One-hot label indicator `l^j_i ∈ {0, 1}` (`Section 2.3`, `lcsys.tex:228-232`): equals `1` if
`i = trueLabel` and `0` otherwise. -/
@[expose] def oneHotLabel {N : ℕ} (trueLabel : Fin N) (i : Fin N) : ℝ :=
  if i = trueLabel then 1 else 0

/-- Softmax output layer `ϕ^{out}(a) = softmax(W_y a + b_y)` mapping hidden states `a ∈ ℝ^{dOut}`
to class probability vectors in `Δ ⊂ ℝ^N` (`\label{outputrepresentation}`). -/
@[expose] noncomputable def softmaxOutputLayer {dOut N : ℕ} (W_y : Matrix (Fin N) (Fin dOut) ℝ)
    (b_y : Fin N → ℝ) (a : Fin dOut → ℝ) : Fin N → ℝ :=
  (Finset.univ : Finset (Fin N)).softmax (W_y *ᵥ a + b_y)

/-- Definitional unfolding of `softmaxOutputLayer`. -/
lemma softmaxOutputLayer_def {dOut N : ℕ} (W_y : Matrix (Fin N) (Fin dOut) ℝ)
    (b_y : Fin N → ℝ) (a : Fin dOut → ℝ) :
    softmaxOutputLayer W_y b_y a = (Finset.univ : Finset (Fin N)).softmax (W_y *ᵥ a + b_y) :=
  rfl

/-- Coordinatewise evaluation of `softmaxOutputLayer`. -/
@[simp, grind =]
lemma softmaxOutputLayer_apply {dOut N : ℕ} (W_y : Matrix (Fin N) (Fin dOut) ℝ)
    (b_y : Fin N → ℝ) (a : Fin dOut → ℝ) (i : Fin N) :
    softmaxOutputLayer W_y b_y a i = (Finset.univ : Finset (Fin N)).softmax (W_y *ᵥ a + b_y) i :=
  rfl

/-- Multi-step cross-entropy classification loss (`Section 2.3`, `lcsys.tex:238`):
`L(θ̂) = - ∑_{k ∈ 𝒯} ∑_{j ∈ 𝒟} ∑_{i ∈ ℒ} l^j_i log(y^{j⟨k⟩}_i)`. -/
@[expose] noncomputable def classificationCrossEntropyLoss {T D N : ℕ}
    (labels : Fin D → Fin N) (preds : Fin T → Fin D → Fin N → ℝ) : ℝ :=
  - ∑ k : Fin T, ∑ j : Fin D, ∑ i : Fin N, oneHotLabel (labels j) i * Real.log (preds k j i)

/-- Simplification of `classificationCrossEntropyLoss` by collapsing the one-hot inner sum over
`i : Fin N` to the true class `labels j`. -/
theorem classificationCrossEntropyLoss_eq_neg_sum_log {T D N : ℕ}
    (labels : Fin D → Fin N) (preds : Fin T → Fin D → Fin N → ℝ) :
    classificationCrossEntropyLoss labels preds =
      - ∑ k : Fin T, ∑ j : Fin D, Real.log (preds k j (labels j)) := by
  simp only [classificationCrossEntropyLoss, oneHotLabel, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Nonnegativity of `classificationCrossEntropyLoss` whenever all predicted output vectors
`preds k j` lie in the probability simplex (`ProbabilityTheory.IsProbDist (preds k j)`). -/
theorem classificationCrossEntropyLoss_nonneg {T D N : ℕ}
    (labels : Fin D → Fin N) (preds : Fin T → Fin D → Fin N → ℝ)
    (hprob : ∀ (k : Fin T) (j : Fin D), ProbabilityTheory.IsProbDist (preds k j)) :
    0 ≤ classificationCrossEntropyLoss labels preds := by
  rw [classificationCrossEntropyLoss_eq_neg_sum_log, neg_nonneg]
  refine Finset.sum_nonpos fun k _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  exact Real.log_nonpos ((hprob k j).nonneg (labels j)) ((hprob k j).le_one (labels j))

end ClassificationProblem

end Papers.arxiv_2312_03304
