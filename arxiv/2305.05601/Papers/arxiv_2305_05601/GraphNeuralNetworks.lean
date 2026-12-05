module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Fioresi, F. Zanchetta, "Deep Learning
   and Geometric Deep Learning: an introduction for mathematicians and physicists",
   arXiv:2305.05601 (v1), https://arxiv.org/abs/2305.05601v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2305_05601.Classification
public import Papers.arxiv_2305_05601.GraphLaplacian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Neural Networks, Message Passing, GCN, GraphSAGE, and GAT

This module formalizes Subsections 4.4–4.7 (`dl-notes2.tex`, lines 1369–1713) of R. Fioresi and
F. Zanchetta, *Deep Learning and Geometric Deep Learning: an introduction for mathematicians and
physicists* (`arXiv:2305.05601v1`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main Definitions and Results

- **Semi-supervised node classification (`dl-notes2.tex`, lines 1369–1452)**:
  - `nodeFeaturesToMatrix`, `matrixToNodeFeatures`, and `nodeFeaturesEquivMatrix`: canonical
    equivalence `(V → Fin n → ℝ) ≃ Matrix V (Fin n) ℝ` identifying node feature maps with
    feature matrices `H ∈ ℝ^{|V| × n}`.
  - `nodeClassificationLoss` and `nodeClassificationLoss_nonneg`: semi-supervised empirical
    cross-entropy loss over a training vertex subset `train : Finset V`.
- **Encoder–decoder GNN score (`dl-notes2.tex`, lines 1453–1470)**:
  - `gnnEncoderDecoderScore` and `gnnLinearDecoderScore`: composition of a graph encoder
    `Matrix V (Fin n) ℝ → (Fin pEnc → ℝ) → Matrix V (Fin c) ℝ` with a nodewise decoder or
    linear classifier `linearMap WDec`.
- **Message-passing convolution and Euler heat discretization (,
  `dl-notes2.tex`, lines 1472–1493)**:
  - `mpLayerStep` and `mpEncoderLayers`: single message-passing graph convolution step and
    recursive `ℓ`-layer encoder, with `0`-layer identity and `(ℓ + 1)`-layer recursion laws.
  - `mpLayerStep_zero_bias_matrix` and `mpLayerStep_zero_bias_id_euler_heat`: matrix formulation
    `σ(D⁻¹ A_G H Wᵀ)` when `B = 0`, and 1-step Euler heat discretization
    `HNext - H = -(diffusiveLaplacian G * H)` when `B = 0`, `σ = id`, and `W = 1`.
- **Kipf–Welling GCN and GraphSAGE (, `dl-notes2.tex`, lines 1495–1501)**:
  - `selfLoopAdjMatrix` (`Â_G = A_G + I`), `kipfWellingLayerStep`, `kipfWellingLayerStep_eq_matrix`,
    `mpLayerStep_equal_weights_matrix`, and `errata_kwconv_vs_mpLayerStep_counterexample`
    documenting the discrepancy between setting `B_k = W_k` in
    and `σ(D⁻¹ Â_G H Wᵀ)` in  whenever `deg(v) ≠ 1`.
  - `graphSageLayerStep` and `graphSageLayerStep_eq_matrix`: unnormalized neighborhood
    aggregation `σ(A_G H Wᵀ + H Bᵀ)`.
- **Zachary Karate Club 3-layer GCN (, `dl-notes2.tex`, lines 1512–1639)**:
  - `karateInitFeatures`, `karateEncoder` (`34 → 4 → 4 → 2` with `Real.tanh`), `karateGcnScore`
    (with `4 × 2` linear classifier), `IsOnePerClassSplit`, `exists_karate_split`, and concrete
    non-vacuity on the `34`-cycle graph `cycleGraph34`.
- **Graph Attention Networks (, `dl-notes2.tex`, lines 1641–1713)**:
  - `gatAttentionCoeff`, `gatLayerStep`, `gatAttentionCoeff_pos`, `sum_gatAttentionCoeff_eq_one`,
    and `gatLayerStep_zero_attention_eq_mpLayerStep` (uniform attention reduction to
    `mpLayerStep` with zero bias).
  - `leakyRelu`, `continuous_leakyRelu`, `velickovicAttention`, `velickovicGatLayerStep`,
    `concatHeads`, `multiHeadGatLayerStep`, `elu`, `continuous_elu`, and the 2-layer Cora GAT
    architecture (`2708` nodes, `1433 → 8 × 8 = 64` with `elu 1`, `64 → 7` with softmax).
-/

public section

namespace Papers.arxiv_2305_05601

open Finset Matrix

/-! ## Subsection 4.4: Semi-Supervised Node Classification Setup -/

section NodeClassificationSetup

/-- Convert a vertex feature map `h : V → Fin n → ℝ` into a `|V| × n` feature matrix `H`. -/
def nodeFeaturesToMatrix {V : Type*} {n : ℕ} (h : V → Fin n → ℝ) : Matrix V (Fin n) ℝ :=
  Matrix.of h

/-- Function-level definitional identity for `nodeFeaturesToMatrix`. -/
theorem nodeFeaturesToMatrix_def {V : Type*} {n : ℕ} (h : V → Fin n → ℝ) :
    nodeFeaturesToMatrix h = Matrix.of h := by
  rfl

/-- Entrywise evaluation of `nodeFeaturesToMatrix`. -/
@[simp, grind =]
theorem nodeFeaturesToMatrix_apply {V : Type*} {n : ℕ} (h : V → Fin n → ℝ) (v : V) (j : Fin n) :
    nodeFeaturesToMatrix h v j = h v j := by
  rfl

/-- View a `|V| × n` feature matrix `H` as a vector-valued vertex feature map `V → Fin n → ℝ`. -/
def matrixToNodeFeatures {V : Type*} {n : ℕ} (H : Matrix V (Fin n) ℝ) (v : V) (j : Fin n) : ℝ :=
  H v j

/-- Function-level definitional identity for `matrixToNodeFeatures`. -/
theorem matrixToNodeFeatures_def {V : Type*} {n : ℕ} (H : Matrix V (Fin n) ℝ) :
    matrixToNodeFeatures H = fun v j ↦ H v j := by
  rfl

/-- Entrywise evaluation of `matrixToNodeFeatures`. -/
@[simp, grind =]
theorem matrixToNodeFeatures_apply {V : Type*} {n : ℕ} (H : Matrix V (Fin n) ℝ)
    (v : V) (j : Fin n) :
    matrixToNodeFeatures H v j = H v j := by
  rfl

/-- Canonical equivalence `(V → Fin n → ℝ) ≃ Matrix V (Fin n) ℝ` identifying node feature
functions with feature matrices. -/
def nodeFeaturesEquivMatrix {V : Type*} {n : ℕ} : (V → Fin n → ℝ) ≃ Matrix V (Fin n) ℝ where
  toFun := nodeFeaturesToMatrix
  invFun := matrixToNodeFeatures
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward application of `nodeFeaturesEquivMatrix`. -/
@[simp, grind =]
theorem nodeFeaturesEquivMatrix_apply {V : Type*} {n : ℕ} (h : V → Fin n → ℝ) :
    nodeFeaturesEquivMatrix h = nodeFeaturesToMatrix h := by
  rfl

/-- Inverse application of `nodeFeaturesEquivMatrix`. -/
@[simp, grind =]
theorem nodeFeaturesEquivMatrix_symm_apply {V : Type*} {n : ℕ} (H : Matrix V (Fin n) ℝ) :
    nodeFeaturesEquivMatrix.symm H = matrixToNodeFeatures H := by
  rfl

/-- Semi-supervised empirical cross-entropy loss over a labelled training subset
`train : Finset V`, using the full feature matrix `H` while summing only over `v ∈ train`. -/
noncomputable def nodeClassificationLoss {V : Type*} {n p C : ℕ}
    (s : Matrix V (Fin n) ℝ → (Fin p → ℝ) → V → Fin C → ℝ)
    (H : Matrix V (Fin n) ℝ) (y : V → Fin C)
    (train : Finset V) (w : Fin p → ℝ) : ℝ :=
  (1 / (train.card : ℝ)) *
    ∑ v ∈ train, crossEntropyLoss (fun (_ : Fin 0 → ℝ) w' ↦ s H w' v) (y v) 0 w

/-- Function-level definitional identity for `nodeClassificationLoss`. -/
theorem nodeClassificationLoss_def {V : Type*} {n p C : ℕ}
    (s : Matrix V (Fin n) ℝ → (Fin p → ℝ) → V → Fin C → ℝ)
    (H : Matrix V (Fin n) ℝ) (y : V → Fin C) (train : Finset V) :
    nodeClassificationLoss s H y train = fun w ↦
      (1 / (train.card : ℝ)) *
        ∑ v ∈ train, crossEntropyLoss (fun (_ : Fin 0 → ℝ) w' ↦ s H w' v) (y v) 0 w := by
  rfl

/-- Evaluation formula for `nodeClassificationLoss`. -/
@[simp, grind =]
theorem nodeClassificationLoss_apply {V : Type*} {n p C : ℕ}
    (s : Matrix V (Fin n) ℝ → (Fin p → ℝ) → V → Fin C → ℝ)
    (H : Matrix V (Fin n) ℝ) (y : V → Fin C) (train : Finset V) (w : Fin p → ℝ) :
    nodeClassificationLoss s H y train w =
      (1 / (train.card : ℝ)) *
        ∑ v ∈ train, crossEntropyLoss (fun (_ : Fin 0 → ℝ) w' ↦ s H w' v) (y v) 0 w := by
  rfl

/-- The semi-supervised node classification loss `nodeClassificationLoss` is nonnegative. -/
theorem nodeClassificationLoss_nonneg {V : Type*} {n p C : ℕ}
    (s : Matrix V (Fin n) ℝ → (Fin p → ℝ) → V → Fin C → ℝ)
    (H : Matrix V (Fin n) ℝ) (y : V → Fin C) (train : Finset V) (w : Fin p → ℝ) :
    0 ≤ nodeClassificationLoss s H y train w := by
  rw [nodeClassificationLoss_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ ↦ ?_)
  exact crossEntropyLoss_nonneg (fun (_ : Fin 0 → ℝ) w' ↦ s H w' v) (y v) 0 w

end NodeClassificationSetup

/-! ## Subsection 4.5: Encoder–Decoder GNN Score and Message-Passing Convolutions -/

section EncoderDecoderAndMessagePassing

/-- Encoder–decoder GNN score function composing a graph encoder
`enc : Matrix V (Fin n) ℝ → (Fin pEnc → ℝ) → Matrix V (Fin c) ℝ` with a nodewise decoder
`dec : (Fin c → ℝ) → (Fin pDec → ℝ) → (Fin C → ℝ)`. -/
def gnnEncoderDecoderScore {V : Type*} {n c C pEnc pDec : ℕ}
    (enc : Matrix V (Fin n) ℝ → (Fin pEnc → ℝ) → Matrix V (Fin c) ℝ)
    (dec : (Fin c → ℝ) → (Fin pDec → ℝ) → (Fin C → ℝ))
    (H : Matrix V (Fin n) ℝ) (wEnc : Fin pEnc → ℝ) (wDec : Fin pDec → ℝ)
    (v : V) : Fin C → ℝ :=
  dec (matrixToNodeFeatures (enc H wEnc) v) wDec

/-- Function-level definitional identity for `gnnEncoderDecoderScore`. -/
theorem gnnEncoderDecoderScore_def {V : Type*} {n c C pEnc pDec : ℕ}
    (enc : Matrix V (Fin n) ℝ → (Fin pEnc → ℝ) → Matrix V (Fin c) ℝ)
    (dec : (Fin c → ℝ) → (Fin pDec → ℝ) → (Fin C → ℝ)) :
    gnnEncoderDecoderScore enc dec = fun H wEnc wDec v ↦
      dec (matrixToNodeFeatures (enc H wEnc) v) wDec := by
  rfl

/-- Evaluation formula for `gnnEncoderDecoderScore` at node `v`. -/
@[simp, grind =]
theorem gnnEncoderDecoderScore_apply {V : Type*} {n c C pEnc pDec : ℕ}
    (enc : Matrix V (Fin n) ℝ → (Fin pEnc → ℝ) → Matrix V (Fin c) ℝ)
    (dec : (Fin c → ℝ) → (Fin pDec → ℝ) → (Fin C → ℝ))
    (H : Matrix V (Fin n) ℝ) (wEnc : Fin pEnc → ℝ) (wDec : Fin pDec → ℝ) (v : V) :
    gnnEncoderDecoderScore enc dec H wEnc wDec v =
      dec (matrixToNodeFeatures (enc H wEnc) v) wDec := by
  rfl

/-- Specialization of the encoder–decoder GNN score to a linear classifier decoder
`linearMap WDec` with weight matrix `WDec : Matrix (Fin C) (Fin c) ℝ`. -/
def gnnLinearDecoderScore {V : Type*} {n c C pEnc : ℕ}
    (enc : Matrix V (Fin n) ℝ → (Fin pEnc → ℝ) → Matrix V (Fin c) ℝ)
    (WDec : Matrix (Fin C) (Fin c) ℝ)
    (H : Matrix V (Fin n) ℝ) (wEnc : Fin pEnc → ℝ) (v : V) : Fin C → ℝ :=
  linearMap WDec (matrixToNodeFeatures (enc H wEnc) v)

/-- Function-level definitional identity for `gnnLinearDecoderScore`. -/
theorem gnnLinearDecoderScore_def {V : Type*} {n c C pEnc : ℕ}
    (enc : Matrix V (Fin n) ℝ → (Fin pEnc → ℝ) → Matrix V (Fin c) ℝ)
    (WDec : Matrix (Fin C) (Fin c) ℝ) :
    gnnLinearDecoderScore enc WDec = fun H wEnc v ↦
      linearMap WDec (matrixToNodeFeatures (enc H wEnc) v) := by
  rfl

/-- Evaluation formula for `gnnLinearDecoderScore` at node `v`. -/
@[simp, grind =]
theorem gnnLinearDecoderScore_apply {V : Type*} {n c C pEnc : ℕ}
    (enc : Matrix V (Fin n) ℝ → (Fin pEnc → ℝ) → Matrix V (Fin c) ℝ)
    (WDec : Matrix (Fin C) (Fin c) ℝ)
    (H : Matrix V (Fin n) ℝ) (wEnc : Fin pEnc → ℝ) (v : V) :
    gnnLinearDecoderScore enc WDec H wEnc v =
      linearMap WDec (matrixToNodeFeatures (enc H wEnc) v) := by
  rfl

/-- `gnnLinearDecoderScore` is the linear-decoder instance of `gnnEncoderDecoderScore`. -/
theorem gnnLinearDecoderScore_eq_gnnEncoderDecoderScore {V : Type*} {n c C pEnc : ℕ}
    (enc : Matrix V (Fin n) ℝ → (Fin pEnc → ℝ) → Matrix V (Fin c) ℝ)
    (WDec : Matrix (Fin C) (Fin c) ℝ)
    (H : Matrix V (Fin n) ℝ) (wEnc : Fin pEnc → ℝ) (v : V) :
    gnnLinearDecoderScore enc WDec H wEnc v =
      gnnEncoderDecoderScore enc (fun z (_ : Fin 0 → ℝ) ↦ linearMap WDec z) H wEnc 0 v := by
  rfl

/-- Single message-passing graph convolution step:
`h_v^k = σ (W *ᵥ ∑_{u ∈ N(v)} (1 / deg(v)) • h_u + B *ᵥ h_v)`. -/
noncomputable def mpLayerStep {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d' : ℕ} (σ : ℝ → ℝ) (W B : Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) (v : V) : Fin d' → ℝ :=
  NeuralNetwork.multidimAct σ
    (W.mulVec (∑ u ∈ G.neighborFinset v, (1 / (G.degree v : ℝ)) • h u) + B.mulVec (h v))

/-- Function-level definitional identity for `mpLayerStep`. -/
theorem mpLayerStep_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d' : ℕ} (σ : ℝ → ℝ) (W B : Matrix (Fin d') (Fin d) ℝ) :
    mpLayerStep G σ W B = fun h v ↦
      NeuralNetwork.multidimAct σ
        (W.mulVec (∑ u ∈ G.neighborFinset v, (1 / (G.degree v : ℝ)) • h u) + B.mulVec (h v)) := by
  rfl

/-- Evaluation formula for `mpLayerStep` at vertex `v`. -/
@[simp, grind =]
theorem mpLayerStep_apply {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d' : ℕ} (σ : ℝ → ℝ) (W B : Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) (v : V) :
    mpLayerStep G σ W B h v =
      NeuralNetwork.multidimAct σ
        (W.mulVec (∑ u ∈ G.neighborFinset v, (1 / (G.degree v : ℝ)) • h u) + B.mulVec (h v)) := by
  rfl

/-- Recursive `ℓ`-layer message-passing encoder (`k = 1, ..., ℓ`) mapping initial features
`h₀ : V → Fin (dims 0) → ℝ` through layers with weight matrices `Ws k` and `Bs k`. -/
noncomputable def mpEncoderLayers {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : ℝ → ℝ) :
    (ℓ : ℕ) → (dims : Fin (ℓ + 1) → ℕ) →
      (∀ k : Fin ℓ, Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) ℝ) →
      (∀ k : Fin ℓ, Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) ℝ) →
      (V → Fin (dims 0) → ℝ) → (V → Fin (dims (Fin.last ℓ)) → ℝ)
  | 0, _, _, _, h₀ => h₀
  | ℓ + 1, dims, Ws, Bs, h₀ =>
      mpLayerStep G σ (Ws (Fin.last ℓ)) (Bs (Fin.last ℓ))
        (mpEncoderLayers G σ ℓ (Fin.init dims)
          (fun k ↦ Ws k.castSucc) (fun k ↦ Bs k.castSucc) h₀)

/-- Zero-layer message-passing encoder reduces to the identity on initial features `h₀`. -/
@[simp, grind =]
theorem mpEncoderLayers_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : ℝ → ℝ) (dims : Fin 1 → ℕ)
    (Ws : ∀ k : Fin 0, Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) ℝ)
    (Bs : ∀ k : Fin 0, Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) ℝ)
    (h₀ : V → Fin (dims 0) → ℝ) :
    mpEncoderLayers G σ 0 dims Ws Bs h₀ = h₀ := by
  rfl

/-- `(ℓ + 1)`-layer recursion law for `mpEncoderLayers`. -/
@[simp, grind =]
theorem mpEncoderLayers_succ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : ℝ → ℝ) (ℓ : ℕ) (dims : Fin (ℓ + 2) → ℕ)
    (Ws : ∀ k : Fin (ℓ + 1), Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) ℝ)
    (Bs : ∀ k : Fin (ℓ + 1), Matrix (Fin (dims k.succ)) (Fin (dims k.castSucc)) ℝ)
    (h₀ : V → Fin (dims 0) → ℝ) :
    mpEncoderLayers G σ (ℓ + 1) dims Ws Bs h₀ =
      mpLayerStep G σ (Ws (Fin.last ℓ)) (Bs (Fin.last ℓ))
        (mpEncoderLayers G σ ℓ (Fin.init dims)
          (fun k ↦ Ws k.castSucc) (fun k ↦ Bs k.castSucc) h₀) := by
  rfl

private lemma mul_transpose_apply {V : Type*} {d d' : ℕ}
    (M : Matrix V (Fin d) ℝ) (W : Matrix (Fin d') (Fin d) ℝ) (v : V) (j : Fin d') :
    (M * Wᵀ) v j = ∑ k : Fin d, M v k * W j k := by
  rw [Matrix.mul_apply]
  rfl

private lemma inv_degreeMatrix_mul_adjMatrix_mul_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    {d : ℕ} (H : Matrix V (Fin d) ℝ) (v : V) (k : Fin d) :
    (((degreeMatrix G)⁻¹ * G.adjMatrix ℝ * H) v k) =
      ∑ u ∈ G.neighborFinset v, (1 / (G.degree v : ℝ)) * H u k := by
  rw [Matrix.mul_apply, inv_degreeMatrix_of_degree_pos hdeg]
  have hterm : ∀ u : V,
      ((Matrix.diagonal fun w ↦ (G.degree w : ℝ)⁻¹) * G.adjMatrix ℝ) v u * H u k =
        if G.Adj v u then (1 / (G.degree v : ℝ)) * H u k else 0 := by
    intro u
    rw [Matrix.diagonal_mul, SimpleGraph.adjMatrix_apply]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  congr 1
  ext u
  simp

private lemma adjMatrix_mul_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (H : Matrix V (Fin d) ℝ) (v : V) (k : Fin d) :
    (G.adjMatrix ℝ * H) v k = ∑ u ∈ G.neighborFinset v, H u k := by
  rw [Matrix.mul_apply]
  have hterm : ∀ u : V, G.adjMatrix ℝ v u * H u k = if G.Adj v u then H u k else 0 := by
    intro u
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  congr 1
  ext u
  simp

/-- Matrix formulation of `mpLayerStep` with zero self-weight (`B = 0`) on a graph without
isolated vertices (`∀ v, 0 < G.degree v`): `H^k = σ(D⁻¹ A_G H^{k-1} Wᵀ)`. -/
theorem mpLayerStep_zero_bias_matrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    {d d' : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin d') (Fin d) ℝ)
    (H : Matrix V (Fin d) ℝ) (v : V) (j : Fin d') :
    mpLayerStep G σ W 0 (matrixToNodeFeatures H) v j =
      σ (((degreeMatrix G)⁻¹ * G.adjMatrix ℝ * H * Wᵀ) v j) := by
  rw [mpLayerStep_apply, NeuralNetwork.multidimAct_apply, Matrix.zero_mulVec, add_zero,
    Matrix.mulVec, dotProduct, mul_transpose_apply]
  congr 1
  have hrhs : ∀ k : Fin d,
      ((degreeMatrix G)⁻¹ * G.adjMatrix ℝ * H) v k * W j k =
        ∑ u ∈ G.neighborFinset v, ((1 / (G.degree v : ℝ)) * H u k) * W j k := by
    intro k
    rw [inv_degreeMatrix_mul_adjMatrix_mul_apply G hdeg H v k, Finset.sum_mul]
  have hlhs : ∀ k : Fin d,
      W j k * (∑ u ∈ G.neighborFinset v, (1 / (G.degree v : ℝ)) • matrixToNodeFeatures H u) k =
        ∑ u ∈ G.neighborFinset v, ((1 / (G.degree v : ℝ)) * H u k) * W j k := by
    intro k
    rw [Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_comm (W j k) ((1 / (G.degree v : ℝ)) * H u k)
  simp_rw [hrhs, hlhs]

/-- When `B = 0`, `σ = id`, and `W = 1` on a graph without isolated vertices, the matrix update
`HNext` of `mpLayerStep` satisfies the 1-step Euler discretization
`HNext - H = -(diffusiveLaplacian G * H)` of the graph heat equation. -/
theorem mpLayerStep_zero_bias_id_euler_heat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    {d : ℕ} (H : Matrix V (Fin d) ℝ) :
    let HNext := nodeFeaturesToMatrix (mpLayerStep G id 1 0 (matrixToNodeFeatures H))
    HNext - H = -(diffusiveLaplacian G * H) := by
  intro HNext
  have hnext : HNext = (degreeMatrix G)⁻¹ * G.adjMatrix ℝ * H := by
    ext v j
    dsimp only [HNext]
    rw [nodeFeaturesToMatrix_apply, mpLayerStep_zero_bias_matrix G hdeg id 1 H v j]
    simp [Matrix.transpose_one, Matrix.mul_one]
  rw [hnext, diffusiveLaplacian_eq_one_sub G hdeg, Matrix.sub_mul, Matrix.one_mul, neg_sub]

/-- Adjacency matrix with self-loops `Â_G = A_G + I`. -/
def selfLoopAdjMatrix {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  G.adjMatrix ℝ + 1

/-- Function-level definitional identity for `selfLoopAdjMatrix`. -/
theorem selfLoopAdjMatrix_def {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    selfLoopAdjMatrix G = G.adjMatrix ℝ + 1 := by
  rfl

/-- Entrywise evaluation of `selfLoopAdjMatrix`. -/
@[simp, grind =]
theorem selfLoopAdjMatrix_apply {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    selfLoopAdjMatrix G u v = G.adjMatrix ℝ u v + (1 : Matrix V V ℝ) u v := by
  rfl

/-- Kipf–Welling graph convolution layer step:
`h_v' = σ (W *ᵥ ((1 / deg(v)) • (∑_{u ∈ N(v)} h_u + h_v)))`, corresponding to `σ(D⁻¹ Â_G H Wᵀ)`. -/
noncomputable def kipfWellingLayerStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d' : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) (v : V) : Fin d' → ℝ :=
  NeuralNetwork.multidimAct σ
    (W.mulVec ((1 / (G.degree v : ℝ)) • (∑ u ∈ G.neighborFinset v, h u + h v)))

/-- Function-level definitional identity for `kipfWellingLayerStep`. -/
theorem kipfWellingLayerStep_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d' : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin d') (Fin d) ℝ) :
    kipfWellingLayerStep G σ W = fun h v ↦
      NeuralNetwork.multidimAct σ
        (W.mulVec ((1 / (G.degree v : ℝ)) • (∑ u ∈ G.neighborFinset v, h u + h v))) := by
  rfl

/-- Evaluation formula for `kipfWellingLayerStep` at vertex `v`. -/
@[simp, grind =]
theorem kipfWellingLayerStep_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d' : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) (v : V) :
    kipfWellingLayerStep G σ W h v =
      NeuralNetwork.multidimAct σ
        (W.mulVec ((1 / (G.degree v : ℝ)) • (∑ u ∈ G.neighborFinset v, h u + h v))) := by
  rfl

/-- Matrix formulation of `kipfWellingLayerStep` on a graph without isolated vertices:
`f(H, A_G)_{v, j} = σ ((D⁻¹ Â_G H Wᵀ)_{v, j})`. -/
theorem kipfWellingLayerStep_eq_matrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    {d d' : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin d') (Fin d) ℝ)
    (H : Matrix V (Fin d) ℝ) (v : V) (j : Fin d') :
    kipfWellingLayerStep G σ W (matrixToNodeFeatures H) v j =
      σ (((degreeMatrix G)⁻¹ * selfLoopAdjMatrix G * H * Wᵀ) v j) := by
  have hzero := mpLayerStep_zero_bias_matrix G hdeg id W H v j
  rw [mpLayerStep_apply, NeuralNetwork.multidimAct_apply, Matrix.zero_mulVec, add_zero, id_eq,
    id_eq] at hzero
  rw [kipfWellingLayerStep_apply, NeuralNetwork.multidimAct_apply]
  congr 1
  have hdecomp :
      ((degreeMatrix G)⁻¹ * selfLoopAdjMatrix G * H * Wᵀ) v j =
        ((degreeMatrix G)⁻¹ * G.adjMatrix ℝ * H * Wᵀ) v j +
          ((degreeMatrix G)⁻¹ * (1 : Matrix V V ℝ) * H * Wᵀ) v j := by
    rw [selfLoopAdjMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_apply]
  rw [hdecomp, ← hzero]
  have hself :
      ((degreeMatrix G)⁻¹ * (1 : Matrix V V ℝ) * H * Wᵀ) v j =
        (W.mulVec ((1 / (G.degree v : ℝ)) • matrixToNodeFeatures H v)) j := by
    rw [Matrix.mul_one, inv_degreeMatrix_of_degree_pos hdeg, mul_transpose_apply, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.diagonal_mul]
    simp only [Pi.smul_apply, smul_eq_mul, one_div]
    exact mul_comm ((G.degree v : ℝ)⁻¹ * H v k) (W j k)
  rw [hself, ← Pi.add_apply, ← Matrix.mulVec_add, smul_add, Finset.smul_sum]

/-- Exact matrix form of `mpLayerStep G σ W W` (`B_k = W_k` in ):
`σ (((D⁻¹ A_G + I) H Wᵀ)_{v, j})`. -/
theorem mpLayerStep_equal_weights_matrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    {d d' : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin d') (Fin d) ℝ)
    (H : Matrix V (Fin d) ℝ) (v : V) (j : Fin d') :
    mpLayerStep G σ W W (matrixToNodeFeatures H) v j =
      σ ((((degreeMatrix G)⁻¹ * G.adjMatrix ℝ + (1 : Matrix V V ℝ)) * H * Wᵀ) v j) := by
  have hzero := mpLayerStep_zero_bias_matrix G hdeg id W H v j
  rw [mpLayerStep_apply, NeuralNetwork.multidimAct_apply, Matrix.zero_mulVec, add_zero, id_eq,
    id_eq] at hzero
  rw [mpLayerStep_apply, NeuralNetwork.multidimAct_apply, Pi.add_apply, hzero]
  congr 1
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  rw [mul_transpose_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact mul_comm _ _

/-- When `G.degree v = 1`, `kipfWellingLayerStep G σ W` agrees with `mpLayerStep G σ W W`. -/
theorem kipfWellingLayerStep_eq_mpLayerStep_of_degree_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin d') (Fin d) ℝ) (h : V → Fin d → ℝ) {v : V} (hv : G.degree v = 1) :
    kipfWellingLayerStep G σ W h v = mpLayerStep G σ W W h v := by
  rw [kipfWellingLayerStep_apply, mpLayerStep_apply]
  congr 1
  rw [hv, Nat.cast_one, div_one, one_smul]
  simp_rw [one_smul]
  exact Matrix.mulVec_add W _ _

/-- Counterexample showing that setting `B_k = W_k` in  gives
`((D⁻¹ A_G + I) H Wᵀ)` rather than `D⁻¹ (A_G + I) H Wᵀ` at vertices of
degree `≠ 1`: at the middle vertex `1` (`deg = 2`) of `pathThreeGraph` with `σ = id`, `W = 1`,
and `H = 1`, coordinate `1` evaluates to `1` versus `1 / 2`. -/
theorem errata_kwconv_vs_mpLayerStep_counterexample :
    let H₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let W₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
    mpLayerStep pathThreeGraph id W₁ W₁ (matrixToNodeFeatures H₁) 1 1 = 1 ∧
    kipfWellingLayerStep pathThreeGraph id W₁ (matrixToNodeFeatures H₁) 1 1 = 1 / 2 ∧
    mpLayerStep pathThreeGraph id W₁ W₁ (matrixToNodeFeatures H₁) 1 1 ≠
      kipfWellingLayerStep pathThreeGraph id W₁ (matrixToNodeFeatures H₁) 1 1 := by
  intro H₁ W₁
  have hnb : pathThreeGraph.neighborFinset 1 = {0, 2} := by
    ext u
    fin_cases u <;> simp
  have hdeg : (pathThreeGraph.degree 1 : ℝ) = 2 := by
    rw [← pathThreeGraph.card_neighborFinset_eq_degree, hnb]
    norm_num
  have h1 : mpLayerStep pathThreeGraph id W₁ W₁ (matrixToNodeFeatures H₁) 1 1 = 1 := by
    rw [mpLayerStep_apply, NeuralNetwork.multidimAct_apply, hnb, hdeg,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    simp only [id_eq, W₁, H₁, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, matrixToNodeFeatures_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte]
    norm_num
  have h2 : kipfWellingLayerStep pathThreeGraph id W₁ (matrixToNodeFeatures H₁) 1 1 = 1 / 2 := by
    rw [kipfWellingLayerStep_apply, NeuralNetwork.multidimAct_apply, hnb, hdeg,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    simp only [id_eq, W₁, H₁, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, matrixToNodeFeatures_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- GraphSAGE unnormalized message-passing layer step (`dl-notes2.tex`, line 1500):
`h_v' = σ (W *ᵥ ∑_{u ∈ N(v)} h_u + B *ᵥ h_v)`. -/
def graphSageLayerStep {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d' : ℕ} (σ : ℝ → ℝ) (W B : Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) (v : V) : Fin d' → ℝ :=
  NeuralNetwork.multidimAct σ
    (W.mulVec (∑ u ∈ G.neighborFinset v, h u) + B.mulVec (h v))

/-- Function-level definitional identity for `graphSageLayerStep`. -/
theorem graphSageLayerStep_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d' : ℕ} (σ : ℝ → ℝ) (W B : Matrix (Fin d') (Fin d) ℝ) :
    graphSageLayerStep G σ W B = fun h v ↦
      NeuralNetwork.multidimAct σ
        (W.mulVec (∑ u ∈ G.neighborFinset v, h u) + B.mulVec (h v)) := by
  rfl

/-- Evaluation formula for `graphSageLayerStep` at vertex `v`. -/
@[simp, grind =]
theorem graphSageLayerStep_apply {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d' : ℕ} (σ : ℝ → ℝ) (W B : Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) (v : V) :
    graphSageLayerStep G σ W B h v =
      NeuralNetwork.multidimAct σ
        (W.mulVec (∑ u ∈ G.neighborFinset v, h u) + B.mulVec (h v)) := by
  rfl

/-- Matrix formulation of `graphSageLayerStep`:
`graphSageLayerStep G σ W B (matrixToNodeFeatures H) v j = σ ((A_G * H * Wᵀ + H * Bᵀ) v j)`. -/
theorem graphSageLayerStep_eq_matrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d d' : ℕ} (σ : ℝ → ℝ) (W B : Matrix (Fin d') (Fin d) ℝ)
    (H : Matrix V (Fin d) ℝ) (v : V) (j : Fin d') :
    graphSageLayerStep G σ W B (matrixToNodeFeatures H) v j =
      σ ((G.adjMatrix ℝ * H * Wᵀ + H * Bᵀ) v j) := by
  rw [graphSageLayerStep_apply, NeuralNetwork.multidimAct_apply, Pi.add_apply, Matrix.add_apply]
  congr 1
  congr 1
  · rw [Matrix.mulVec, dotProduct, mul_transpose_apply]
    have hrhs : ∀ k : Fin d,
        (G.adjMatrix ℝ * H) v k * W j k =
          ∑ u ∈ G.neighborFinset v, H u k * W j k := by
      intro k
      rw [adjMatrix_mul_apply G H v k, Finset.sum_mul]
    have hlhs : ∀ k : Fin d,
        W j k * (∑ u ∈ G.neighborFinset v, matrixToNodeFeatures H u) k =
          ∑ u ∈ G.neighborFinset v, H u k * W j k := by
      intro k
      rw [Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact mul_comm _ _
    simp_rw [hrhs, hlhs]
  · rw [Matrix.mulVec, dotProduct, mul_transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact mul_comm _ _

end EncoderDecoderAndMessagePassing

/-! ## Subsection 4.6: Zachary Karate Club 3-Layer GCN Architecture -/

section ZacharyKarateClub

/-- Initial featureless node feature matrix `H₀ = I₃₄` for the 34-node Zachary Karate Club
network (, `dl-notes2.tex`, line 1534). -/
def karateInitFeatures : Matrix (Fin 34) (Fin 34) ℝ := 1

/-- Function-level definitional identity for `karateInitFeatures`. -/
theorem karateInitFeatures_def :
    karateInitFeatures = (1 : Matrix (Fin 34) (Fin 34) ℝ) := by
  rfl

/-- Entrywise evaluation of `karateInitFeatures`. -/
@[simp, grind =]
theorem karateInitFeatures_apply (u v : Fin 34) :
    karateInitFeatures u v = (1 : Matrix (Fin 34) (Fin 34) ℝ) u v := by
  rfl

/-- Three-layer `Real.tanh` Kipf–Welling GCN encoder `34 → 4 → 4 → 2` for the Zachary Karate
Club architecture (, `dl-notes2.tex`, lines 1556–1587). -/
noncomputable def karateEncoder (G : SimpleGraph (Fin 34)) [DecidableRel G.Adj]
    (W₁ : Matrix (Fin 4) (Fin 34) ℝ) (W₂ : Matrix (Fin 4) (Fin 4) ℝ)
    (W₃ : Matrix (Fin 2) (Fin 4) ℝ)
    (H : Matrix (Fin 34) (Fin 34) ℝ) : Matrix (Fin 34) (Fin 2) ℝ :=
  nodeFeaturesToMatrix
    (kipfWellingLayerStep G Real.tanh W₃
      (kipfWellingLayerStep G Real.tanh W₂
        (kipfWellingLayerStep G Real.tanh W₁ (matrixToNodeFeatures H))))

/-- Function-level definitional identity for `karateEncoder`. -/
theorem karateEncoder_def (G : SimpleGraph (Fin 34)) [DecidableRel G.Adj]
    (W₁ : Matrix (Fin 4) (Fin 34) ℝ) (W₂ : Matrix (Fin 4) (Fin 4) ℝ)
    (W₃ : Matrix (Fin 2) (Fin 4) ℝ) :
    karateEncoder G W₁ W₂ W₃ = fun H ↦
      nodeFeaturesToMatrix
        (kipfWellingLayerStep G Real.tanh W₃
          (kipfWellingLayerStep G Real.tanh W₂
            (kipfWellingLayerStep G Real.tanh W₁ (matrixToNodeFeatures H)))) := by
  rfl

/-- Entrywise evaluation of `karateEncoder`. -/
@[simp, grind =]
theorem karateEncoder_apply (G : SimpleGraph (Fin 34)) [DecidableRel G.Adj]
    (W₁ : Matrix (Fin 4) (Fin 34) ℝ) (W₂ : Matrix (Fin 4) (Fin 4) ℝ)
    (W₃ : Matrix (Fin 2) (Fin 4) ℝ)
    (H : Matrix (Fin 34) (Fin 34) ℝ) (v : Fin 34) (j : Fin 2) :
    karateEncoder G W₁ W₂ W₃ H v j =
      kipfWellingLayerStep G Real.tanh W₃
        (kipfWellingLayerStep G Real.tanh W₂
          (kipfWellingLayerStep G Real.tanh W₁ (matrixToNodeFeatures H))) v j := by
  rfl

/-- Zachary Karate Club 4-class GCN score function composing `karateEncoder` on
`karateInitFeatures` with a `4 × 2` linear classifier `linearMap WDec`
(`dl-notes2.tex`, lines 1588–1590). -/
noncomputable def karateGcnScore (G : SimpleGraph (Fin 34)) [DecidableRel G.Adj]
    (W₁ : Matrix (Fin 4) (Fin 34) ℝ) (W₂ : Matrix (Fin 4) (Fin 4) ℝ)
    (W₃ : Matrix (Fin 2) (Fin 4) ℝ) (WDec : Matrix (Fin 4) (Fin 2) ℝ)
    (v : Fin 34) : Fin 4 → ℝ :=
  gnnLinearDecoderScore (fun H (_ : Fin 0 → ℝ) ↦ karateEncoder G W₁ W₂ W₃ H)
    WDec karateInitFeatures 0 v

/-- Function-level definitional identity for `karateGcnScore`. -/
theorem karateGcnScore_def (G : SimpleGraph (Fin 34)) [DecidableRel G.Adj]
    (W₁ : Matrix (Fin 4) (Fin 34) ℝ) (W₂ : Matrix (Fin 4) (Fin 4) ℝ)
    (W₃ : Matrix (Fin 2) (Fin 4) ℝ) (WDec : Matrix (Fin 4) (Fin 2) ℝ) :
    karateGcnScore G W₁ W₂ W₃ WDec = fun v ↦
      linearMap WDec (matrixToNodeFeatures (karateEncoder G W₁ W₂ W₃ karateInitFeatures) v) := by
  rfl

/-- Evaluation formula for `karateGcnScore` at vertex `v`. -/
@[simp, grind =]
theorem karateGcnScore_apply (G : SimpleGraph (Fin 34)) [DecidableRel G.Adj]
    (W₁ : Matrix (Fin 4) (Fin 34) ℝ) (W₂ : Matrix (Fin 4) (Fin 4) ℝ)
    (W₃ : Matrix (Fin 2) (Fin 4) ℝ) (WDec : Matrix (Fin 4) (Fin 2) ℝ) (v : Fin 34) :
    karateGcnScore G W₁ W₂ W₃ WDec v =
      linearMap WDec (matrixToNodeFeatures (karateEncoder G W₁ W₂ W₃ karateInitFeatures) v) := by
  rfl

/-- Predicate specifying a semi-supervised 1-per-class training split with no test set
(`dl-notes2.tex`, lines 1610–1612). -/
def IsOnePerClassSplit {N C : ℕ} (y : Fin N → Fin C) (S : DatasetSplit N) : Prop :=
  S.test = ∅ ∧ ∀ c : Fin C, (S.train.filter fun v ↦ y v = c).card = 1

/-- Definitional characterization of `IsOnePerClassSplit`. -/
@[simp]
theorem isOnePerClassSplit_iff {N C : ℕ} (y : Fin N → Fin C) (S : DatasetSplit N) :
    IsOnePerClassSplit y S ↔
      S.test = ∅ ∧ ∀ c : Fin C, (S.train.filter fun v ↦ y v = c).card = 1 := by
  rfl

/-- Existence of a semi-supervised 1-per-class split `(train.card = 4, val.card = 30, test = ∅)`
on `Fin 34` (`dl-notes2.tex`, lines 1610–1612). -/
theorem exists_karate_split :
    ∃ (y : Fin 34 → Fin 4) (S : DatasetSplit 34),
      IsOnePerClassSplit y S ∧ S.train.card = 4 ∧ S.val.card = 30 ∧ S.test = ∅ := by
  let train : Finset (Fin 34) := {0, 1, 2, 3}
  let val : Finset (Fin 34) := Finset.univ \ train
  let S : DatasetSplit 34 :=
    { train := train
      val := val
      test := ∅
      disjoint_train_val := Finset.disjoint_sdiff
      disjoint_train_test := Finset.disjoint_empty_right _
      disjoint_val_test := Finset.disjoint_empty_right _
      union_eq_univ := by
        simp [val, Finset.union_sdiff_of_subset (Finset.subset_univ _)] }
  let y : Fin 34 → Fin 4 := fun v ↦ ⟨v.1 % 4, Nat.mod_lt _ (by decide)⟩
  have htr : S.train.card = 4 := by decide
  have hval : S.val.card = 30 := by decide
  refine ⟨y, S, ⟨rfl, fun c ↦ ?_⟩, htr, hval, rfl⟩
  change (train.filter fun v ↦ y v = c).card = 1
  fin_cases c <;> decide

/-- Concrete `34`-cycle simple graph on `Fin 34`, witnessing a `34`-vertex undirected graph
without isolated vertices for the Zachary Karate Club architecture. -/
def cycleGraph34 : SimpleGraph (Fin 34) where
  Adj u v := u ≠ v ∧ ((u.1 + 1) % 34 = v.1 ∨ (v.1 + 1) % 34 = u.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `cycleGraph34`. -/
instance instDecidableRelCycleGraph34 : DecidableRel cycleGraph34.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u.1 + 1) % 34 = v.1 ∨ (v.1 + 1) % 34 = u.1)))

/-- Every vertex of `cycleGraph34` has degree `2 > 0`. -/
theorem degree_pos_cycleGraph34 (v : Fin 34) : 0 < cycleGraph34.degree v := by
  have hdeg : cycleGraph34.degree v = 2 := by
    fin_cases v <;> decide
  omega

/-- Non-vacuity and concrete evaluation of the 3-layer Zachary Karate Club GCN architecture on
`cycleGraph34`: every vertex has positive degree, at zero weights the encoder and score vanish,
and the semi-supervised node classification loss is nonnegative. -/
theorem karate_architecture_nonvacuous :
    (∀ v : Fin 34, 0 < cycleGraph34.degree v) ∧
    karateEncoder cycleGraph34 0 0 0 karateInitFeatures = 0 ∧
    (∀ v : Fin 34, karateGcnScore cycleGraph34 0 0 0 0 v = 0) ∧
    ∃ (y : Fin 34 → Fin 4) (S : DatasetSplit 34),
      IsOnePerClassSplit y S ∧
      0 ≤ nodeClassificationLoss
        (fun _ (_ : Fin 0 → ℝ) v ↦ karateGcnScore cycleGraph34 0 0 0 0 v)
        karateInitFeatures y S.train 0 := by
  have henc : karateEncoder cycleGraph34 0 0 0 karateInitFeatures = 0 := by
    ext v j
    simp [karateEncoder, kipfWellingLayerStep, NeuralNetwork.multidimAct_apply, Real.tanh_zero]
  have hscore : ∀ v : Fin 34, karateGcnScore cycleGraph34 0 0 0 0 v = 0 := by
    intro v
    ext c
    simp [karateGcnScore, gnnLinearDecoderScore, linearMap_apply, henc]
  obtain ⟨y, S, hsplit, _, _, _⟩ := exists_karate_split
  exact ⟨degree_pos_cycleGraph34, henc, hscore, y, S, hsplit,
    nodeClassificationLoss_nonneg _ karateInitFeatures y S.train 0⟩

end ZacharyKarateClub

/-! ## Subsection 4.7: Graph Attention Networks (GAT) and Cora Architecture -/

section GraphAttentionNetworks

/-- Normalized GAT attention coefficient `α_{vu} = softmax_{w ∈ N(v)} (a(W h_v, W h_w))_u`
(, `dl-notes2.tex`, lines 1668–1673). -/
noncomputable def gatAttentionCoeff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ}
    (a : (Fin d' → ℝ) → (Fin d' → ℝ) → ℝ)
    (W : Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) (v u : V) : ℝ :=
  Finset.softmax (G.neighborFinset v)
    (fun w ↦ a (W.mulVec (h v)) (W.mulVec (h w))) u

/-- Function-level definitional identity for `gatAttentionCoeff`. -/
theorem gatAttentionCoeff_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ}
    (a : (Fin d' → ℝ) → (Fin d' → ℝ) → ℝ)
    (W : Matrix (Fin d') (Fin d) ℝ) (h : V → Fin d → ℝ) (v : V) :
    gatAttentionCoeff G a W h v =
      Finset.softmax (G.neighborFinset v)
        (fun w ↦ a (W.mulVec (h v)) (W.mulVec (h w))) := by
  rfl

/-- Evaluation formula for `gatAttentionCoeff`. -/
@[simp, grind =]
theorem gatAttentionCoeff_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ}
    (a : (Fin d' → ℝ) → (Fin d' → ℝ) → ℝ)
    (W : Matrix (Fin d') (Fin d) ℝ) (h : V → Fin d → ℝ) (v u : V) :
    gatAttentionCoeff G a W h v u =
      Finset.softmax (G.neighborFinset v)
        (fun w ↦ a (W.mulVec (h v)) (W.mulVec (h w))) u := by
  rfl

/-- Single-head Graph Attention Layer update (, `dl-notes2.tex`, line 1676):
`h_v' = σ (∑_{u ∈ N(v)} α_{vu} • (W *ᵥ h_u))`. -/
noncomputable def gatLayerStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ} (σ : ℝ → ℝ)
    (a : (Fin d' → ℝ) → (Fin d' → ℝ) → ℝ)
    (W : Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) (v : V) : Fin d' → ℝ :=
  NeuralNetwork.multidimAct σ
    (∑ u ∈ G.neighborFinset v, gatAttentionCoeff G a W h v u • W.mulVec (h u))

/-- Function-level definitional identity for `gatLayerStep`. -/
theorem gatLayerStep_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ} (σ : ℝ → ℝ)
    (a : (Fin d' → ℝ) → (Fin d' → ℝ) → ℝ)
    (W : Matrix (Fin d') (Fin d) ℝ) :
    gatLayerStep G σ a W = fun h v ↦
      NeuralNetwork.multidimAct σ
        (∑ u ∈ G.neighborFinset v, gatAttentionCoeff G a W h v u • W.mulVec (h u)) := by
  rfl

/-- Evaluation formula for `gatLayerStep` at vertex `v`. -/
@[simp, grind =]
theorem gatLayerStep_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ} (σ : ℝ → ℝ)
    (a : (Fin d' → ℝ) → (Fin d' → ℝ) → ℝ)
    (W : Matrix (Fin d') (Fin d) ℝ) (h : V → Fin d → ℝ) (v : V) :
    gatLayerStep G σ a W h v =
      NeuralNetwork.multidimAct σ
        (∑ u ∈ G.neighborFinset v, gatAttentionCoeff G a W h v u • W.mulVec (h u)) := by
  rfl

/-- Every GAT attention coefficient `gatAttentionCoeff G a W h v u` is strictly positive when
`u ∈ G.neighborFinset v`. -/
theorem gatAttentionCoeff_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ}
    (a : (Fin d' → ℝ) → (Fin d' → ℝ) → ℝ)
    (W : Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) {v u : V} (hu : u ∈ G.neighborFinset v) :
    0 < gatAttentionCoeff G a W h v u :=
  Finset.softmax_pos ⟨u, hu⟩ _ u

/-- Whenever `v` has at least one neighbor, its GAT attention coefficients sum to `1`. -/
theorem sum_gatAttentionCoeff_eq_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ}
    (a : (Fin d' → ℝ) → (Fin d' → ℝ) → ℝ)
    (W : Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) {v : V} (hv : (G.neighborFinset v).Nonempty) :
    ∑ u ∈ G.neighborFinset v, gatAttentionCoeff G a W h v u = 1 :=
  Finset.sum_softmax hv _

/-- Under a uniform (zero) attention mechanism `a = 0` at a vertex `v` of positive degree,
`gatLayerStep G σ 0 W` reduces to `mpLayerStep G σ W 0`. -/
theorem gatLayerStep_zero_attention_eq_mpLayerStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin d') (Fin d) ℝ) (h : V → Fin d → ℝ)
    {v : V} (hdeg : 0 < G.degree v) :
    gatLayerStep G σ 0 W h v = mpLayerStep G σ W 0 h v := by
  have hcard : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg
  have hv : (G.neighborFinset v).Nonempty := Finset.card_pos.mp hcard
  rw [gatLayerStep_apply, mpLayerStep_apply, Matrix.zero_mulVec, add_zero]
  congr 1
  have hcoeff : ∀ u : V, gatAttentionCoeff G 0 W h v u = 1 / (G.degree v : ℝ) := by
    intro u
    rw [gatAttentionCoeff_apply]
    change Finset.softmax (G.neighborFinset v) (fun _ ↦ (0 : ℝ)) u = 1 / (G.degree v : ℝ)
    rw [Finset.softmax_const hv (0 : ℝ) u, G.card_neighborFinset_eq_degree, one_div]
  simp_rw [hcoeff, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]

/-- LeakyReLU activation function with negative-slope parameter `α`
(`dl-notes2.tex`, line 1682). -/
noncomputable def leakyRelu (α x : ℝ) : ℝ :=
  if 0 ≤ x then x else α * x

/-- Function-level definitional identity for `leakyRelu`. -/
theorem leakyRelu_def (α : ℝ) :
    leakyRelu α = fun x ↦ if 0 ≤ x then x else α * x := by
  rfl

/-- Pointwise evaluation of `leakyRelu`. -/
@[simp, grind =]
theorem leakyRelu_apply (α x : ℝ) :
    leakyRelu α x = if 0 ≤ x then x else α * x := by
  rfl

/-- `leakyRelu α` is continuous on `ℝ` for every slope parameter `α : ℝ`. -/
theorem continuous_leakyRelu (α : ℝ) : Continuous (leakyRelu α) := by
  rw [leakyRelu_def]
  refine Continuous.if (fun x hx ↦ ?_) continuous_id (by fun_prop)
  change x ∈ frontier (Set.Ici (0 : ℝ)) at hx
  rw [frontier_Ici, Set.mem_singleton_iff] at hx
  simp [hx]

/-- Veličković et al. attentional scoring mechanism
`e_{vu} = LeakyReLU_α (aVec ⬝ᵥ [z₁ || z₂])` (`dl-notes2.tex`, lines 1679–1692). -/
noncomputable def velickovicAttention {d' : ℕ} (α : ℝ) (aVec : Fin (d' + d') → ℝ)
    (z₁ z₂ : Fin d' → ℝ) : ℝ :=
  leakyRelu α (dotProduct aVec (Fin.append z₁ z₂))

/-- Function-level definitional identity for `velickovicAttention`. -/
theorem velickovicAttention_def {d' : ℕ} (α : ℝ) (aVec : Fin (d' + d') → ℝ) :
    velickovicAttention α aVec = fun z₁ z₂ ↦ leakyRelu α (dotProduct aVec (Fin.append z₁ z₂)) := by
  rfl

/-- Evaluation formula for `velickovicAttention`. -/
@[simp, grind =]
theorem velickovicAttention_apply {d' : ℕ} (α : ℝ) (aVec : Fin (d' + d') → ℝ)
    (z₁ z₂ : Fin d' → ℝ) :
    velickovicAttention α aVec z₁ z₂ = leakyRelu α (dotProduct aVec (Fin.append z₁ z₂)) := by
  rfl

/-- Single-head Veličković et al. Graph Attention Layer step (`dl-notes2.tex`, line 1688). -/
noncomputable def velickovicGatLayerStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ} (σ : ℝ → ℝ) (α : ℝ)
    (aVec : Fin (d' + d') → ℝ) (W : Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) (v : V) : Fin d' → ℝ :=
  gatLayerStep G σ (velickovicAttention α aVec) W h v

/-- Function-level definitional identity for `velickovicGatLayerStep`. -/
theorem velickovicGatLayerStep_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ} (σ : ℝ → ℝ) (α : ℝ)
    (aVec : Fin (d' + d') → ℝ) (W : Matrix (Fin d') (Fin d) ℝ) :
    velickovicGatLayerStep G σ α aVec W =
      gatLayerStep G σ (velickovicAttention α aVec) W := by
  rfl

/-- Evaluation formula for `velickovicGatLayerStep` at vertex `v`. -/
@[simp, grind =]
theorem velickovicGatLayerStep_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d' : ℕ} (σ : ℝ → ℝ) (α : ℝ)
    (aVec : Fin (d' + d') → ℝ) (W : Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) (v : V) :
    velickovicGatLayerStep G σ α aVec W h v =
      gatLayerStep G σ (velickovicAttention α aVec) W h v := by
  rfl

/-- Concatenate `K` feature vectors in `ℝ^{d'}` into a single feature vector in `ℝ^{K * d'}`
via `finProdFinEquiv.symm`. -/
def concatHeads {K d' : ℕ} (heads : Fin K → Fin d' → ℝ) : Fin (K * d') → ℝ :=
  fun idx ↦ heads (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Function-level definitional identity for `concatHeads`. -/
theorem concatHeads_def {K d' : ℕ} (heads : Fin K → Fin d' → ℝ) :
    concatHeads heads =
      fun idx ↦ heads (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  rfl

/-- Coordinatewise evaluation of `concatHeads` at a paired head/channel index. -/
@[simp, grind =]
theorem concatHeads_finProdFinEquiv {K d' : ℕ} (heads : Fin K → Fin d' → ℝ)
    (k : Fin K) (j : Fin d') :
    concatHeads heads (finProdFinEquiv (k, j)) = heads k j := by
  simp [concatHeads]

/-- Multi-head Graph Attention Layer concatenating `K` independent attention heads into
`Fin (K * d') → ℝ` (`dl-notes2.tex`, line 1694). -/
noncomputable def multiHeadGatLayerStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d d' : ℕ} (σ : ℝ → ℝ)
    (as : Fin K → (Fin d' → ℝ) → (Fin d' → ℝ) → ℝ)
    (Ws : Fin K → Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) (v : V) : Fin (K * d') → ℝ :=
  concatHeads fun k ↦ gatLayerStep G σ (as k) (Ws k) h v

/-- Function-level definitional identity for `multiHeadGatLayerStep`. -/
theorem multiHeadGatLayerStep_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d d' : ℕ} (σ : ℝ → ℝ)
    (as : Fin K → (Fin d' → ℝ) → (Fin d' → ℝ) → ℝ)
    (Ws : Fin K → Matrix (Fin d') (Fin d) ℝ) :
    multiHeadGatLayerStep G σ as Ws = fun h v ↦
      concatHeads fun k ↦ gatLayerStep G σ (as k) (Ws k) h v := by
  rfl

/-- Evaluation of `multiHeadGatLayerStep` at head `k` and output channel `j`. -/
@[simp, grind =]
theorem multiHeadGatLayerStep_finProdFinEquiv {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {K d d' : ℕ} (σ : ℝ → ℝ)
    (as : Fin K → (Fin d' → ℝ) → (Fin d' → ℝ) → ℝ)
    (Ws : Fin K → Matrix (Fin d') (Fin d) ℝ)
    (h : V → Fin d → ℝ) (v : V) (k : Fin K) (j : Fin d') :
    multiHeadGatLayerStep G σ as Ws h v (finProdFinEquiv (k, j)) =
      gatLayerStep G σ (as k) (Ws k) h v j := by
  simp [multiHeadGatLayerStep]

/-- Exponential Linear Unit (`ELU`) activation function `ELU_α(x) = x` for `0 ≤ x` and
`α * (exp x - 1)` for `x < 0` (`dl-notes2.tex`, line 1712). -/
noncomputable def elu (α x : ℝ) : ℝ :=
  if 0 ≤ x then x else α * (Real.exp x - 1)

/-- Function-level definitional identity for `elu`. -/
theorem elu_def (α : ℝ) :
    elu α = fun x ↦ if 0 ≤ x then x else α * (Real.exp x - 1) := by
  rfl

/-- Pointwise evaluation of `elu`. -/
@[simp, grind =]
theorem elu_apply (α x : ℝ) :
    elu α x = if 0 ≤ x then x else α * (Real.exp x - 1) := by
  rfl

/-- `elu α` is continuous on `ℝ` for every parameter `α : ℝ`. -/
theorem continuous_elu (α : ℝ) : Continuous (elu α) := by
  rw [elu_def]
  refine Continuous.if (fun x hx ↦ ?_) continuous_id (by fun_prop)
  change x ∈ frontier (Set.Ici (0 : ℝ)) at hx
  rw [frontier_Ici, Set.mem_singleton_iff] at hx
  simp [hx]

/-- First multi-head GAT layer `ELU(GATConv(1433, 8))` with `8` heads (`8 * 8 = 64` output
features) on the `2708`-node Cora citation graph (`dl-notes2.tex`, line 1708). -/
noncomputable def coraHiddenLayer (G : SimpleGraph (Fin 2708)) [DecidableRel G.Adj]
    (α₁ : ℝ) (aVecs₁ : Fin 8 → Fin (8 + 8) → ℝ)
    (Ws₁ : Fin 8 → Matrix (Fin 8) (Fin 1433) ℝ)
    (h₀ : Fin 2708 → Fin 1433 → ℝ) (v : Fin 2708) : Fin (8 * 8) → ℝ :=
  multiHeadGatLayerStep G (elu 1) (fun k ↦ velickovicAttention α₁ (aVecs₁ k)) Ws₁ h₀ v

/-- Function-level definitional identity for `coraHiddenLayer`. -/
theorem coraHiddenLayer_def (G : SimpleGraph (Fin 2708)) [DecidableRel G.Adj]
    (α₁ : ℝ) (aVecs₁ : Fin 8 → Fin (8 + 8) → ℝ)
    (Ws₁ : Fin 8 → Matrix (Fin 8) (Fin 1433) ℝ) :
    coraHiddenLayer G α₁ aVecs₁ Ws₁ = fun h₀ v ↦
      multiHeadGatLayerStep G (elu 1) (fun k ↦ velickovicAttention α₁ (aVecs₁ k)) Ws₁ h₀ v := by
  rfl

/-- Evaluation formula for `coraHiddenLayer` at vertex `v`. -/
@[simp, grind =]
theorem coraHiddenLayer_apply (G : SimpleGraph (Fin 2708)) [DecidableRel G.Adj]
    (α₁ : ℝ) (aVecs₁ : Fin 8 → Fin (8 + 8) → ℝ)
    (Ws₁ : Fin 8 → Matrix (Fin 8) (Fin 1433) ℝ)
    (h₀ : Fin 2708 → Fin 1433 → ℝ) (v : Fin 2708) :
    coraHiddenLayer G α₁ aVecs₁ Ws₁ h₀ v =
      multiHeadGatLayerStep G (elu 1) (fun k ↦ velickovicAttention α₁ (aVecs₁ k)) Ws₁ h₀ v := by
  rfl

/-- Second single-head GAT layer `GATConv(64, 7)` followed by softmax class probabilities for
the 7-class Cora node classification architecture (`dl-notes2.tex`, lines 1708–1712). -/
noncomputable def coraGatProb (G : SimpleGraph (Fin 2708)) [DecidableRel G.Adj]
    (α₁ : ℝ) (aVecs₁ : Fin 8 → Fin (8 + 8) → ℝ)
    (Ws₁ : Fin 8 → Matrix (Fin 8) (Fin 1433) ℝ)
    (α₂ : ℝ) (aVec₂ : Fin (7 + 7) → ℝ) (W₂ : Matrix (Fin 7) (Fin 64) ℝ)
    (h₀ : Fin 2708 → Fin 1433 → ℝ) (v : Fin 2708) (c : Fin 7) : ℝ :=
  Finset.softmax Finset.univ
    (velickovicGatLayerStep G id α₂ aVec₂ W₂
      (fun u ↦ NeuralNetwork.castVec (by decide : 64 = 8 * 8)
        (coraHiddenLayer G α₁ aVecs₁ Ws₁ h₀ u)) v) c

/-- Function-level definitional identity for `coraGatProb`. -/
theorem coraGatProb_def (G : SimpleGraph (Fin 2708)) [DecidableRel G.Adj]
    (α₁ : ℝ) (aVecs₁ : Fin 8 → Fin (8 + 8) → ℝ)
    (Ws₁ : Fin 8 → Matrix (Fin 8) (Fin 1433) ℝ)
    (α₂ : ℝ) (aVec₂ : Fin (7 + 7) → ℝ) (W₂ : Matrix (Fin 7) (Fin 64) ℝ) :
    coraGatProb G α₁ aVecs₁ Ws₁ α₂ aVec₂ W₂ = fun h₀ v c ↦
      Finset.softmax Finset.univ
        (velickovicGatLayerStep G id α₂ aVec₂ W₂
          (fun u ↦ NeuralNetwork.castVec (by decide : 64 = 8 * 8)
            (coraHiddenLayer G α₁ aVecs₁ Ws₁ h₀ u)) v) c := by
  rfl

/-- Evaluation formula for `coraGatProb`. -/
@[simp, grind =]
theorem coraGatProb_apply (G : SimpleGraph (Fin 2708)) [DecidableRel G.Adj]
    (α₁ : ℝ) (aVecs₁ : Fin 8 → Fin (8 + 8) → ℝ)
    (Ws₁ : Fin 8 → Matrix (Fin 8) (Fin 1433) ℝ)
    (α₂ : ℝ) (aVec₂ : Fin (7 + 7) → ℝ) (W₂ : Matrix (Fin 7) (Fin 64) ℝ)
    (h₀ : Fin 2708 → Fin 1433 → ℝ) (v : Fin 2708) (c : Fin 7) :
    coraGatProb G α₁ aVecs₁ Ws₁ α₂ aVec₂ W₂ h₀ v c =
      Finset.softmax Finset.univ
        (velickovicGatLayerStep G id α₂ aVec₂ W₂
          (fun u ↦ NeuralNetwork.castVec (by decide : 64 = 8 * 8)
            (coraHiddenLayer G α₁ aVecs₁ Ws₁ h₀ u)) v) c := by
  rfl

/-- Dimension consistency and probability simplex properties of the 2-layer Cora GAT
architecture (`8 × 8 = 64` hidden width, `1 × 7 = 7` output classes, `20 * 7 + 500 + 1000 ≤ 2708`
train/validation/test sample budget, strictly positive class probabilities summing to `1`). -/
theorem cora_gat_architecture_properties (G : SimpleGraph (Fin 2708)) [DecidableRel G.Adj]
    (α₁ : ℝ) (aVecs₁ : Fin 8 → Fin (8 + 8) → ℝ)
    (Ws₁ : Fin 8 → Matrix (Fin 8) (Fin 1433) ℝ)
    (α₂ : ℝ) (aVec₂ : Fin (7 + 7) → ℝ) (W₂ : Matrix (Fin 7) (Fin 64) ℝ)
    (h₀ : Fin 2708 → Fin 1433 → ℝ) (v : Fin 2708) :
    8 * 8 = 64 ∧ 1 * 7 = 7 ∧ 20 * 7 + 500 + 1000 ≤ 2708 ∧
    (∀ c : Fin 7, 0 < coraGatProb G α₁ aVecs₁ Ws₁ α₂ aVec₂ W₂ h₀ v c) ∧
    ∑ c : Fin 7, coraGatProb G α₁ aVecs₁ Ws₁ α₂ aVec₂ W₂ h₀ v c = 1 :=
  ⟨rfl, rfl, by decide,
    fun c ↦ Finset.softmax_pos Finset.univ_nonempty _ c,
    Finset.sum_softmax Finset.univ_nonempty _⟩

end GraphAttentionNetworks

end Papers.arxiv_2305_05601

end
