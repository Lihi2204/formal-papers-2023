module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Barreiro-Gomez, Jorge I. Poveda,
   "Recurrent Neural Network ODE Output for Classification Problems Follows the Replicator
   Dynamics", arXiv:2312.03304v2, https://arxiv.org/abs/2312.03304. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Affine-Activation Layers and Feedforward Neural Network Families

This module formalizes Section 2.1 (`\label{sec:background}`) of Barreiro-Gomez and Poveda
(`arXiv:2312.03304`):

1. **Affine-activation layers (`\label{eq:layers}`)**:
   `affineLayerEval` evaluates $x \mapsto \sigma(W x + b)$ coordinatewise, and `layerSet`
   formalizes the set $\mathbb{L}^\sigma_{[d_{\mathrm{in}}, d_{\mathrm{out}}]}$ of all layers from
   $\mathbb{R}^{d_{\mathrm{in}}}$ to $\mathbb{R}^{d_{\mathrm{out}}}$ with activation $\sigma$,
   together with coordinatewise expansion (`affineLayerEval_apply_eq_bias_add_sum`) and global
   Lipschitz continuity when $\sigma$ is Lipschitz (`lipschitzWith_affineLayerEval`).
2. **Feedforward neural network architectures and parameter families (`\label{defiNN}`,
   `\label{eq:family_NN}`, `\label{thetaeq}`)**:
   `FeedforwardArch` and `FeedforwardParams` package heterogeneous hidden widths and layerwise
   activations $(\sigma_{\mathrm{i}}, \sigma_{\mathrm{h}_k}, \sigma_{\mathrm{o}})$ for any depth
   $L \ge 2$ (`Remark 1`), with recursive prefix evaluation `FeedforwardParams.evalPrefix`
   (`Remark 2`, `\label{eq:nn_layers_superscript}`), the realized function family
   `feedforwardFamily` (`\Xi_{[d_0, d_L]}`), characterization via trainable parameters
   (`mem_feedforwardFamily_iff_exists_params`), an exact factorization through
   `TauCeti.Neuromanifold.MLPSpec` (`eval_eq_outputActivation_comp_mlpRealize`), and global
   Lipschitz continuity under Lipschitz activations (`exists_lipschitzWith_eval`).

## Main declarations

- `affineLayerEval`, `affineLayerEval_def`, `affineLayerEval_apply`,
  `affineLayerEval_apply_eq_bias_add_sum`, `lipschitzWith_affineLayerEval`
- `layerSet`, `layerSet_def`, `mem_layerSet_iff`, `affineLayerEval_mem_layerSet`
- `FeedforwardArch`, `FeedforwardParams`, `FeedforwardParams.evalPrefix`,
  `FeedforwardParams.eval`, `FeedforwardParams.eval_eq_output_layer`
- `feedforwardFamily`, `mem_feedforwardFamily_iff_exists_params`
- `FeedforwardArch.toMLPSpec`, `FeedforwardParams.toMLPParams`,
  `FeedforwardParams.eval_eq_outputActivation_comp_mlpRealize`
- `FeedforwardParams.exists_lipschitzWith_eval`

## Source correspondence

Anchored to `lcsys.tex` (`arXiv:2312.03304`):

- Definition 1 (`\label{eq:layers}`, `lcsys.tex:65-79`):
  `affineLayerEval`, `affineLayerEval_apply_eq_bias_add_sum`, `layerSet`, `mem_layerSet_iff`.
- Trainable parameters (`\label{thetaeq}`, `lcsys.tex:82-88`) and Definition 2
  (`\label{defiNN,eq:family_NN}`, `lcsys.tex:90-106`):
  `FeedforwardArch`, `FeedforwardParams`, `feedforwardFamily`,
  `mem_feedforwardFamily_iff_exists_params`.
- Remark 1 (`lcsys.tex:108-110`) and Remark 2 (`\label{eq:nn_layers_superscript}`,
  `lcsys.tex:112-127`):
  `FeedforwardParams.evalPrefix`, `FeedforwardParams.evalPrefix_zero`,
  `FeedforwardParams.evalPrefix_succ`, `FeedforwardParams.eval_eq_output_layer`.
-/

public section

open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2312_03304

/-! ### Affine-activation layers (`\label{eq:layers}`) -/

section Layers

/-- Evaluation of a single neural-network layer with weight matrix `W`, bias vector `b`, and
scalar activation function `σ : ℝ → ℝ`: `x ↦ fun j ↦ σ ((W *ᵥ x + b) j)`. -/
@[expose] def affineLayerEval {dIn dOut : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b : Fin dOut → ℝ) (x : Fin dIn → ℝ) : Fin dOut → ℝ :=
  fun j ↦ σ ((W *ᵥ x + b) j)

/-- Definitional unfolding of `affineLayerEval`. -/
lemma affineLayerEval_def {dIn dOut : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b : Fin dOut → ℝ) (x : Fin dIn → ℝ) :
    affineLayerEval σ W b x = fun j ↦ σ ((W *ᵥ x + b) j) :=
  rfl

/-- Coordinatewise evaluation formula for `affineLayerEval`. -/
@[simp, grind =]
lemma affineLayerEval_apply {dIn dOut : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin dOut) (Fin dIn) ℝ)
    (b : Fin dOut → ℝ) (x : Fin dIn → ℝ) (j : Fin dOut) :
    affineLayerEval σ W b x j = σ ((W *ᵥ x + b) j) :=
  rfl

/-- Coordinatewise expansion of `affineLayerEval` matching `\label{eq:layers}`:
`affineLayerEval σ W b x j = σ (b j + ∑ l, W j l * x l)`. -/
theorem affineLayerEval_apply_eq_bias_add_sum {dIn dOut : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ) (x : Fin dIn → ℝ) (j : Fin dOut) :
    affineLayerEval σ W b x j = σ (b j + ∑ l : Fin dIn, W j l * x l) := by
  simp only [affineLayerEval_apply, Pi.add_apply, Matrix.mulVec, dotProduct, add_comm]

/-- The set `𝕃^σ_{[dIn, dOut]}` (`\label{eq:layers}`) of all maps `(Fin dIn → ℝ) → (Fin dOut → ℝ)`
realized by an affine map followed by coordinatewise application of `σ`. -/
@[expose] def layerSet (σ : ℝ → ℝ) (dIn dOut : ℕ) : Set ((Fin dIn → ℝ) → (Fin dOut → ℝ)) :=
  {φ | ∃ (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ), φ = affineLayerEval σ W b}

/-- Definitional unfolding of `layerSet`. -/
lemma layerSet_def (σ : ℝ → ℝ) (dIn dOut : ℕ) :
    layerSet σ dIn dOut =
      {φ | ∃ (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ), φ = affineLayerEval σ W b} :=
  rfl

/-- Membership characterization for `layerSet`. -/
@[simp, grind =]
lemma mem_layerSet_iff {σ : ℝ → ℝ} {dIn dOut : ℕ}
    {φ : (Fin dIn → ℝ) → (Fin dOut → ℝ)} :
    φ ∈ layerSet σ dIn dOut ↔
      ∃ (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ), φ = affineLayerEval σ W b :=
  Iff.rfl

/-- Every `affineLayerEval σ W b` belongs to `layerSet σ dIn dOut`. -/
lemma affineLayerEval_mem_layerSet {dIn dOut : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ) :
    affineLayerEval σ W b ∈ layerSet σ dIn dOut :=
  ⟨W, b, rfl⟩

/-- If `σ : ℝ → ℝ` is `K`-Lipschitz, then `affineLayerEval σ W b` is globally Lipschitz with
respect to the supremum norm on `Fin dIn → ℝ` and `Fin dOut → ℝ`, with Lipschitz constant
`K * ∑ j, ∑ l, ‖W j l‖₊`. -/
theorem lipschitzWith_affineLayerEval {dIn dOut : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (W : Matrix (Fin dOut) (Fin dIn) ℝ) (b : Fin dOut → ℝ) :
    LipschitzWith (K * ∑ j : Fin dOut, ∑ l : Fin dIn, ‖W j l‖₊) (affineLayerEval σ W b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  intro j
  have hσ_step : dist (σ ((W *ᵥ x + b) j)) (σ ((W *ᵥ y + b) j)) ≤
      (K : ℝ) * dist ((W *ᵥ x + b) j) ((W *ᵥ y + b) j) :=
    hσ.dist_le_mul _ _
  have hrow : dist ((W *ᵥ x + b) j) ((W *ᵥ y + b) j) ≤
      (∑ r : Fin dOut, ∑ l : Fin dIn, (‖W r l‖₊ : ℝ)) * dist x y := by
    rw [Real.dist_eq, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub, Matrix.mulVec,
      Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    have hinner :
        |∑ l : Fin dIn, (W j l * x l - W j l * y l)| ≤
          (∑ l : Fin dIn, (‖W j l‖₊ : ℝ)) * dist x y := by
      calc
        |∑ l : Fin dIn, (W j l * x l - W j l * y l)|
          ≤ ∑ l : Fin dIn, |W j l * x l - W j l * y l| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l : Fin dIn, (‖W j l‖₊ : ℝ) * dist (x l) (y l) :=
            Finset.sum_congr rfl fun l _ ↦ by
              rw [← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs, Real.dist_eq]
        _ ≤ ∑ l : Fin dIn, (‖W j l‖₊ : ℝ) * dist x y :=
            Finset.sum_le_sum fun l _ ↦
              mul_le_mul_of_nonneg_left (dist_le_pi_dist x y l) (NNReal.coe_nonneg _)
        _ = (∑ l : Fin dIn, (‖W j l‖₊ : ℝ)) * dist x y := (Finset.sum_mul _ _ _).symm
    have houter :
        ∑ l : Fin dIn, (‖W j l‖₊ : ℝ) ≤ ∑ r : Fin dOut, ∑ l : Fin dIn, (‖W r l‖₊ : ℝ) :=
      Finset.single_le_sum (f := fun r : Fin dOut ↦ ∑ l : Fin dIn, (‖W r l‖₊ : ℝ))
        (fun r _ ↦ Finset.sum_nonneg fun l _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ j)
    exact hinner.trans (mul_le_mul_of_nonneg_right houter dist_nonneg)
  calc
    dist (affineLayerEval σ W b x j) (affineLayerEval σ W b y j)
      = dist (σ ((W *ᵥ x + b) j)) (σ ((W *ᵥ y + b) j)) := rfl
    _ ≤ (K : ℝ) * dist ((W *ᵥ x + b) j) ((W *ᵥ y + b) j) := hσ_step
    _ ≤ (K : ℝ) * ((∑ r : Fin dOut, ∑ l : Fin dIn, (‖W r l‖₊ : ℝ)) * dist x y) :=
        mul_le_mul_of_nonneg_left hrow (NNReal.coe_nonneg K)
    _ = ((K * ∑ r : Fin dOut, ∑ l : Fin dIn, ‖W r l‖₊ : ℝ≥0) : ℝ) * dist x y := by
        push_cast
        ring

end Layers

/-! ### Feedforward neural network architectures and parameter families (`\label{defiNN}`) -/

section FeedforwardNetworks

/-- Architecture specification for an `L`-layer feedforward neural network with widths
`d₀, d₁, ..., d_L` (`widths : Fin (L + 1) → ℕ`) and layerwise activation functions
`activations : Fin L → ℝ → ℝ` (input activation at `0`, hidden activations at `1 ≤ k ≤ L - 2`,
and output activation at `L - 1`). -/
@[ext]
structure FeedforwardArch (L : ℕ) where
  /-- Layer dimensions `d₀, d₁, ..., d_L`. -/
  widths : Fin (L + 1) → ℕ
  /-- Activation function `σ^{(t)}` applied after affine transformation at layer `t`. -/
  activations : Fin L → ℝ → ℝ

/-- Input dimension `d₀` of a feedforward architecture. -/
@[expose] def FeedforwardArch.inputDim {L : ℕ} (arch : FeedforwardArch L) : ℕ :=
  arch.widths 0

/-- Output dimension `d_L` of a feedforward architecture. -/
@[expose] def FeedforwardArch.outputDim {L : ℕ} (arch : FeedforwardArch L) : ℕ :=
  arch.widths (Fin.last L)

/-- Input-layer activation `σ_i` when `L ≥ 1`. -/
@[expose] def FeedforwardArch.inputActivation {L : ℕ} (arch : FeedforwardArch (L + 1)) : ℝ → ℝ :=
  arch.activations 0

/-- Output-layer activation `σ_o` when `L ≥ 1`. -/
@[expose] def FeedforwardArch.outputActivation {L : ℕ} (arch : FeedforwardArch (L + 1)) : ℝ → ℝ :=
  arch.activations (Fin.last L)

/-- Trainable parameters `θ = {(W^{(t)}, b^{(t)})}_{t=0}^{L-1}` (`\label{thetaeq}`) for a
feedforward architecture `arch`. -/
@[ext]
structure FeedforwardParams {L : ℕ} (arch : FeedforwardArch L) where
  /-- Weight matrices `W^{(t)} ∈ ℝ^{d_{t+1} × d_t}` for `t ∈ {0, ..., L - 1}`. -/
  weights : (t : Fin L) → Matrix (Fin (arch.widths t.succ)) (Fin (arch.widths t.castSucc)) ℝ
  /-- Bias vectors `b^{(t)} ∈ ℝ^{d_{t+1}}` for `t ∈ {0, ..., L - 1}`. -/
  biases : (t : Fin L) → Fin (arch.widths t.succ) → ℝ

/-- Recursive layer-by-layer forward evaluation (`\label{eq:nn_layers_superscript}`):
`evalPrefix θ x 0 = x` and `evalPrefix θ x (t + 1) = σ^{(t)}(W^{(t)} evalPrefix θ x t + b^{(t)})`.
-/
@[expose] def FeedforwardParams.evalPrefix {L : ℕ} {arch : FeedforwardArch L}
    (θ : FeedforwardParams arch)
    (x : Fin (arch.widths 0) → ℝ) (k : Fin (L + 1)) : Fin (arch.widths k) → ℝ :=
  Fin.induction x
    (fun t acc ↦ affineLayerEval (arch.activations t) (θ.weights t) (θ.biases t) acc) k

/-- Base case `a^{(0)} = x` of `FeedforwardParams.evalPrefix`. -/
@[simp, grind =]
lemma FeedforwardParams.evalPrefix_zero {L : ℕ} {arch : FeedforwardArch L}
    (θ : FeedforwardParams arch) (x : Fin (arch.widths 0) → ℝ) :
    θ.evalPrefix x 0 = x :=
  Fin.induction_zero _ _

/-- Recursive step `a^{(t+1)} = σ^{(t)}(W^{(t)} a^{(t)} + b^{(t)})`
(`\label{eq:nn_layers_superscript}`) of `FeedforwardParams.evalPrefix`. -/
@[simp, grind =]
lemma FeedforwardParams.evalPrefix_succ {L : ℕ} {arch : FeedforwardArch L}
    (θ : FeedforwardParams arch) (x : Fin (arch.widths 0) → ℝ) (t : Fin L) :
    θ.evalPrefix x t.succ =
      affineLayerEval (arch.activations t) (θ.weights t) (θ.biases t) (θ.evalPrefix x t.castSucc) :=
  Fin.induction_succ _ _ t

/-- Input-to-output mapping `ξ^θ_{[d₀, d_L]} : ℝ^{d₀} → ℝ^{d_L}` defined by `θ`. -/
@[expose] def FeedforwardParams.eval {L : ℕ} {arch : FeedforwardArch L}
    (θ : FeedforwardParams arch)
    (x : Fin (arch.widths 0) → ℝ) : Fin (arch.widths (Fin.last L)) → ℝ :=
  θ.evalPrefix x (Fin.last L)

/-- Definitional unfolding of `FeedforwardParams.eval`. -/
lemma FeedforwardParams.eval_def {L : ℕ} {arch : FeedforwardArch L} (θ : FeedforwardParams arch)
    (x : Fin (arch.widths 0) → ℝ) :
    θ.eval x = θ.evalPrefix x (Fin.last L) :=
  rfl

/-- Output-layer equation (`\label{eq:nn_layers_superscript}`): for a network with `L + 1` layers,
`θ.eval x = σ_o(W^{(L)} a^{(L)} + b^{(L)})`. -/
theorem FeedforwardParams.eval_eq_output_layer {L : ℕ} {arch : FeedforwardArch (L + 1)}
    (θ : FeedforwardParams arch) (x : Fin (arch.widths 0) → ℝ) :
    θ.eval x =
      affineLayerEval arch.outputActivation (θ.weights (Fin.last L)) (θ.biases (Fin.last L))
        (θ.evalPrefix x (Fin.last L).castSucc) :=
  θ.evalPrefix_succ x (Fin.last L)

/-- Recursive composition of a tuple of layer maps `φ_t : ℝ^{d_t} → ℝ^{d_{t+1}}` up to depth
`k ≤ L`. -/
@[expose] def composeLayersPrefix {L : ℕ} {widths : Fin (L + 1) → ℕ}
    (φ : (t : Fin L) → (Fin (widths t.castSucc) → ℝ) → (Fin (widths t.succ) → ℝ))
    (x : Fin (widths 0) → ℝ) (k : Fin (L + 1)) : Fin (widths k) → ℝ :=
  Fin.induction x (fun t acc ↦ φ t acc) k

/-- Base case of `composeLayersPrefix`. -/
@[simp]
lemma composeLayersPrefix_zero {L : ℕ} {widths : Fin (L + 1) → ℕ}
    (φ : (t : Fin L) → (Fin (widths t.castSucc) → ℝ) → (Fin (widths t.succ) → ℝ))
    (x : Fin (widths 0) → ℝ) :
    composeLayersPrefix φ x 0 = x :=
  Fin.induction_zero _ _

/-- Inductive step of `composeLayersPrefix`. -/
@[simp]
lemma composeLayersPrefix_succ {L : ℕ} {widths : Fin (L + 1) → ℕ}
    (φ : (t : Fin L) → (Fin (widths t.castSucc) → ℝ) → (Fin (widths t.succ) → ℝ))
    (x : Fin (widths 0) → ℝ) (t : Fin L) :
    composeLayersPrefix φ x t.succ = φ t (composeLayersPrefix φ x t.castSucc) :=
  Fin.induction_succ _ _ t

/-- The set `Ξ_{[d₀, d_L]}` (`\label{defiNN,eq:family_NN}`) of neural networks realized by
composing layers `φ^{(t)} ∈ 𝕃^{σ^{(t)}}_{[d_t, d_{t+1}]}` for `t = 0, ..., L - 1`. -/
@[expose] def feedforwardFamily {L : ℕ} (arch : FeedforwardArch L) :
    Set ((Fin (arch.widths 0) → ℝ) → (Fin (arch.widths (Fin.last L)) → ℝ)) :=
  {ξ | ∃ φ : (t : Fin L) → (Fin (arch.widths t.castSucc) → ℝ) → (Fin (arch.widths t.succ) → ℝ),
    (∀ t : Fin L,
      φ t ∈ layerSet (arch.activations t) (arch.widths t.castSucc) (arch.widths t.succ)) ∧
    ξ = fun x ↦ composeLayersPrefix φ x (Fin.last L)}

/-- Characterization of `feedforwardFamily arch` (`\label{eq:family_NN}`) by parameter tuples
`θ : FeedforwardParams arch` (`\label{thetaeq}`): a function `ξ` belongs to `Ξ_{[d₀, d_L]}` if and
only if `ξ = θ.eval` for some parameter tuple `θ`. -/
theorem mem_feedforwardFamily_iff_exists_params {L : ℕ} {arch : FeedforwardArch L}
    {ξ : (Fin (arch.widths 0) → ℝ) → (Fin (arch.widths (Fin.last L)) → ℝ)} :
    ξ ∈ feedforwardFamily arch ↔ ∃ θ : FeedforwardParams arch, ξ = θ.eval := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    choose W b hWb using hφ
    refine ⟨⟨W, b⟩, funext fun x ↦ ?_⟩
    suffices hpref : ∀ k : Fin (L + 1),
        composeLayersPrefix φ x k = (FeedforwardParams.mk W b).evalPrefix x k from
      hpref (Fin.last L)
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ t ih =>
      simp only [composeLayersPrefix_succ, FeedforwardParams.evalPrefix_succ]
      rw [hWb t, ih]
  · rintro ⟨θ, rfl⟩
    refine ⟨fun t ↦ affineLayerEval (arch.activations t) (θ.weights t) (θ.biases t),
      fun t ↦ affineLayerEval_mem_layerSet _ _ _, funext fun x ↦ ?_⟩
    suffices hpref : ∀ k : Fin (L + 1),
        θ.evalPrefix x k = composeLayersPrefix
          (fun t ↦ affineLayerEval (arch.activations t) (θ.weights t) (θ.biases t)) x k from
      hpref (Fin.last L)
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ t ih =>
      simp only [FeedforwardParams.evalPrefix_succ, composeLayersPrefix_succ]
      rw [ih]

/-! ### Bridge to `TauCeti.Neuromanifold.MLPSpec` and global Lipschitz regularity -/

/-- Forget the final output activation of `arch : FeedforwardArch (L + 1)` to obtain a
`TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)` whose first `L` layers carry `arch.activations` and
whose final affine readout is unactivated. -/
@[expose] def FeedforwardArch.toMLPSpec {L : ℕ} (arch : FeedforwardArch (L + 1)) :
    TauCeti.Neuromanifold.MLPSpec ℝ (L + 1) where
  width := arch.widths
  activation j := arch.activations j.castSucc

/-- Convert `θ : FeedforwardParams arch` into parameters of `arch.toMLPSpec`. -/
@[expose] def FeedforwardParams.toMLPParams {L : ℕ} {arch : FeedforwardArch (L + 1)}
    (θ : FeedforwardParams arch) : arch.toMLPSpec.Parameters :=
  fun t ↦ (θ.weights t, θ.biases t)

/-- Exact factorization of `FeedforwardParams.eval` through `TauCeti.Neuromanifold.MLPSpec.realize`:
`θ.eval x` equals coordinatewise application of `arch.outputActivation` to
`arch.toMLPSpec.realize θ.toMLPParams x`. -/
theorem FeedforwardParams.eval_eq_outputActivation_comp_mlpRealize {L : ℕ}
    {arch : FeedforwardArch (L + 1)} (θ : FeedforwardParams arch)
    (x : Fin (arch.widths 0) → ℝ) :
    θ.eval x = fun j ↦ arch.outputActivation (arch.toMLPSpec.realize θ.toMLPParams x j) := by
  let x' : Fin (arch.toMLPSpec.width 0) → ℝ := x
  have hpref : ∀ k : Fin (L + 1),
      θ.evalPrefix x k.castSucc = arch.toMLPSpec.evalPrefix θ.toMLPParams x' k.castSucc := by
    intro k
    induction k using Fin.induction with
    | zero =>
      change θ.evalPrefix x 0 = arch.toMLPSpec.evalPrefix θ.toMLPParams x' 0
      rw [FeedforwardParams.evalPrefix_zero, TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero]
    | succ j ih =>
      have h1 : θ.evalPrefix x j.succ.castSucc =
          affineLayerEval (arch.activations j.castSucc) (θ.weights j.castSucc)
            (θ.biases j.castSucc) (θ.evalPrefix x j.castSucc.castSucc) :=
        θ.evalPrefix_succ x j.castSucc
      have h2 : arch.toMLPSpec.evalPrefix θ.toMLPParams x' j.succ.castSucc =
          arch.toMLPSpec.evalPrefix θ.toMLPParams x' j.castSucc.succ := rfl
      rw [h1, h2, TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ,
        TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc, ← ih]
      rfl
  have hlast : arch.toMLPSpec.realize θ.toMLPParams x' =
      (θ.weights (Fin.last L)) *ᵥ arch.toMLPSpec.evalPrefix θ.toMLPParams x' (Fin.last L).castSucc +
        θ.biases (Fin.last L) :=
    TauCeti.Neuromanifold.MLPSpec.realize_succ arch.toMLPSpec θ.toMLPParams x'
  change θ.eval x = fun j ↦ arch.outputActivation (arch.toMLPSpec.realize θ.toMLPParams x' j)
  rw [FeedforwardParams.eval_eq_output_layer, hlast, ← hpref (Fin.last L)]
  rfl

/-- If every layer activation `arch.activations t` is globally Lipschitz
(`\label{regularityassumption}`), then `θ.eval` is globally Lipschitz with respect to the
supremum norm. -/
theorem FeedforwardParams.exists_lipschitzWith_eval {L : ℕ} {arch : FeedforwardArch L}
    (θ : FeedforwardParams arch)
    (hact : ∀ t : Fin L, ∃ K : ℝ≥0, LipschitzWith K (arch.activations t)) :
    ∃ K : ℝ≥0, LipschitzWith K θ.eval := by
  suffices hpref : ∀ k : Fin (L + 1), ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ θ.evalPrefix x k) from
    hpref (Fin.last L)
  intro k
  induction k using Fin.induction with
  | zero =>
    exact ⟨1, LipschitzWith.id⟩
  | succ t ih =>
    obtain ⟨K_prev, hprev⟩ := ih
    obtain ⟨K_act, hact_t⟩ := hact t
    have hlayer := lipschitzWith_affineLayerEval hact_t (θ.weights t) (θ.biases t)
    exact ⟨_, hlayer.comp hprev⟩

end FeedforwardNetworks

end Papers.arxiv_2312_03304
