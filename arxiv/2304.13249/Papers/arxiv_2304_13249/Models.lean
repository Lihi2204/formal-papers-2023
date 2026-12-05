module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Ohno, Misato Nakabayashi, "A
   Security Verification Framework of Cryptographic Protocols Using Machine Learning",
   arXiv:2304.13249, https://arxiv.org/abs/2304.13249. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.PredictionMarket.LMSR
public import CslibFrontier.MachineLearning.LossMinimization.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2304_13249.Syntax

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Deep Learning Models for Cryptographic Protocol Verification

Formalizes the neural network architectures and training objective from
Ohno & Nakabayashi, *A Security Verification Framework of Cryptographic Protocols Using Machine
Learning* (`arXiv:2304.13249`, Section 3.3 Equations (1)–(9), Section 4.3, and Figure 4).

Reuses canonical upstream definitions from `Mathlib` (`Real.sigmoid`, `Real.tanh`,
`Matrix.mulVec`), `TauCeti` (`TauCeti.Analysis.SpecialFunctions.Hyperbolic`), and
`CslibFrontier` (`Cslib.GameTheory.PredictionMarket.lmsrPrice` for softmax and
`Cslib.MachineLearning.empiricalRisk` for empirical cross-entropy loss).

## Main definitions

* `RNNParams`, `RNNParams.step`, `RNNParams.run`: recurrent neural network (Eq. (1),
  `main.tex:344-353`).
* `GateParams`, `LSTMParams`, `LSTMParams.step`, `LSTMParams.run`: long short-term memory
  network with sigmoid forget, input, and output gates (Eqs. (2)–(3), `main.tex:354-361`).
* `TreeLSTMParams`, `TreeLSTMParams.eval`: Child-Sum Tree-LSTM over arbitrary finite rooted
  trees `LabeledTree` (Eqs. (4)–(7), `main.tex:363-378`).
* `softmax`, `crossEntropySingle`, `empiricalCrossEntropyLoss`: softmax classifier distribution
  via `Cslib.GameTheory.PredictionMarket.lmsrPrice 1` (Eq. (8), `main.tex:380-385`) and empirical
  cross-entropy loss via `Cslib.MachineLearning.empiricalRisk` (Eq. (9), `main.tex:386-392`).
* `ProtocolVerifier`: the two-stage Tree-LSTM + LSTM + linear-softmax protocol verification model
  of Section 4.3 and Figure 4 (`main.tex:786-804`).

## Main results

* `RNNParams.abs_run_lt_one`, `LSTMParams.abs_run_snd_lt_one`,
  `TreeLSTMParams.abs_eval_snd_lt_one`: every hidden state coordinate lies strictly in `(-1, 1)`.
* `LSTMParams.abs_run_fst_le_length`, `TreeLSTMParams.abs_eval_fst_lt_nodeCount`: exact memory
  cell bounds in terms of sequence length and tree node count.
* `TreeLSTMParams.eval_childPerm`: sibling-order permutation invariance of Child-Sum Tree-LSTM.
* `softmax_apply`, `softmax_lt_iff`, `empiricalCrossEntropyLoss_eq`,
  `empiricalCrossEntropyLoss_pos_of_softmax`, `ProtocolVerifier.predictProbs_mem_openProbSimplex`.
-/

namespace Papers.arxiv_2304_13249

public section

universe u v w

/-! ### Elementwise Vector Activations and Hadamard Product -/

/-- Elementwise hyperbolic tangent on $\mathbb{R}^n$ (`main.tex:351`). -/
noncomputable def vecTanh {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.tanh (v i)

/-- Elementwise logistic sigmoid on $\mathbb{R}^n$, taking values in $(0, 1)^n \subset [0, 1]^n$. -/
noncomputable def vecSigmoid {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.sigmoid (v i)

/-- Elementwise (Hadamard) product $u \odot v$ of vectors in $\mathbb{R}^n$ (`main.tex:361`). -/
def hadamard {n : ℕ} (u v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ u i * v i

@[simp]
theorem vecTanh_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    vecTanh v i = Real.tanh (v i) := by rfl

@[simp]
theorem vecSigmoid_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    vecSigmoid v i = Real.sigmoid (v i) := by rfl

@[simp]
theorem hadamard_apply {n : ℕ} (u v : Fin n → ℝ) (i : Fin n) :
    hadamard u v i = u i * v i := by rfl

/-- For every real `x`, `|Real.tanh x| < 1`. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [abs_lt]
  refine ⟨?_, Real.tanh_lt_one x⟩
  have h := Real.tanh_lt_one (-x)
  rw [Real.tanh_neg] at h
  linarith

/-- Every coordinate of `vecTanh v` has absolute value strictly less than `1`. -/
theorem abs_vecTanh_lt_one {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    |vecTanh v i| < 1 :=
  abs_tanh_lt_one (v i)

/-- Every coordinate of `vecSigmoid v` lies strictly in `(0, 1)`. -/
theorem vecSigmoid_pos {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    0 < vecSigmoid v i :=
  Real.sigmoid_pos (v i)

/-- Every coordinate of `vecSigmoid v` is strictly less than `1`. -/
theorem vecSigmoid_lt_one {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    vecSigmoid v i < 1 :=
  Real.sigmoid_lt_one (v i)

/-- Every coordinate of `vecSigmoid v` lies in `[0, 1]`. -/
theorem vecSigmoid_mem_Icc {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    vecSigmoid v i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sigmoid_nonneg (v i), Real.sigmoid_le_one (v i)⟩

/-! ### Recurrent Neural Network (Eq. (1), `main.tex:344-353`) -/

/-- Parameters of a standard recurrent neural network with input dimension `d` and latent
dimension `n`: weight matrices $W \in \mathbb{R}^{n \times d}$, $U \in \mathbb{R}^{n \times n}$,
and bias $b \in \mathbb{R}^n$ (`main.tex:350`). -/
@[ext]
structure RNNParams (d n : ℕ) : Type where
  /-- Input-to-hidden weight matrix $W \in \mathbb{R}^{n \times d}$. -/
  W : Matrix (Fin n) (Fin d) ℝ
  /-- Hidden-to-hidden weight matrix $U \in \mathbb{R}^{n \times n}$. -/
  U : Matrix (Fin n) (Fin n) ℝ
  /-- Bias vector $b \in \mathbb{R}^n$. -/
  b : Fin n → ℝ

namespace RNNParams

/-- Single RNN transition step $h_t = \tanh(W x_t + U h_{t-1} + b)$ (Eq. (1), `main.tex:348`). -/
noncomputable def step {d n : ℕ} (p : RNNParams d n) (h : Fin n → ℝ) (x : Fin d → ℝ) : Fin n → ℝ :=
  vecTanh (p.W.mulVec x + p.U.mulVec h + p.b)

/-- Coordinate formula for `RNNParams.step` (Eq. (1)). -/
theorem step_apply {d n : ℕ} (p : RNNParams d n) (h : Fin n → ℝ) (x : Fin d → ℝ) (i : Fin n) :
    p.step h x i = Real.tanh ((p.W.mulVec x + p.U.mulVec h + p.b) i) := by rfl

/-- Run an RNN over a sequence $(x_t)_{t=1}^T$ starting from $h_0 = 0$ (`main.tex:352`). -/
noncomputable def run {d n : ℕ} (p : RNNParams d n) (xs : List (Fin d → ℝ)) : Fin n → ℝ :=
  xs.foldl p.step 0

@[simp]
theorem run_nil {d n : ℕ} (p : RNNParams d n) : p.run [] = 0 := by rfl

/-- Appending one input vector applies `RNNParams.step` to the current latent state. -/
theorem run_append_singleton {d n : ℕ} (p : RNNParams d n) (xs : List (Fin d → ℝ))
    (x : Fin d → ℝ) : p.run (xs ++ [x]) = p.step (p.run xs) x := by
  simp [run, List.foldl_append]

/-- Every coordinate of `RNNParams.step` lies strictly in `(-1, 1)`. -/
theorem abs_step_lt_one {d n : ℕ} (p : RNNParams d n) (h : Fin n → ℝ) (x : Fin d → ℝ)
    (i : Fin n) : |p.step h x i| < 1 :=
  abs_vecTanh_lt_one _ i

/-- Every coordinate of `RNNParams.run` lies strictly in `(-1, 1)`. -/
theorem abs_run_lt_one {d n : ℕ} (p : RNNParams d n) (xs : List (Fin d → ℝ)) (i : Fin n) :
    |p.run xs i| < 1 := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x _ =>
    rw [run_append_singleton]
    exact p.abs_step_lt_one _ x i

end RNNParams

/-! ### LSTM Network (Eqs. (2)–(3), `main.tex:354-361`) -/

/-- Parameters of a gating unit $\sigma(W x + U h + b) \in (0, 1)^n \subset [0, 1]^n$ used by
LSTM and Tree-LSTM forget, input, and output gates (`main.tex:361, 377`). -/
@[ext]
structure GateParams (d n : ℕ) : Type where
  /-- Input weight matrix $W \in \mathbb{R}^{n \times d}$. -/
  W : Matrix (Fin n) (Fin d) ℝ
  /-- Hidden-state weight matrix $U \in \mathbb{R}^{n \times n}$. -/
  U : Matrix (Fin n) (Fin n) ℝ
  /-- Bias vector $b \in \mathbb{R}^n$. -/
  b : Fin n → ℝ

namespace GateParams

/-- Evaluate a gate unit $\sigma(W x + U h + b) \in (0, 1)^n$. -/
noncomputable def eval {d n : ℕ} (g : GateParams d n) (h : Fin n → ℝ) (x : Fin d → ℝ) :
    Fin n → ℝ :=
  vecSigmoid (g.W.mulVec x + g.U.mulVec h + g.b)

/-- Coordinate formula for `GateParams.eval`. -/
theorem eval_apply {d n : ℕ} (g : GateParams d n) (h : Fin n → ℝ) (x : Fin d → ℝ) (i : Fin n) :
    g.eval h x i = Real.sigmoid ((g.W.mulVec x + g.U.mulVec h + g.b) i) := by rfl

/-- Every gate value is strictly positive. -/
theorem eval_pos {d n : ℕ} (g : GateParams d n) (h : Fin n → ℝ) (x : Fin d → ℝ) (i : Fin n) :
    0 < g.eval h x i :=
  vecSigmoid_pos _ i

/-- Every gate value is strictly less than `1`. -/
theorem eval_lt_one {d n : ℕ} (g : GateParams d n) (h : Fin n → ℝ) (x : Fin d → ℝ) (i : Fin n) :
    g.eval h x i < 1 :=
  vecSigmoid_lt_one _ i

/-- Every gate value lies in `[0, 1]` (`main.tex:361, 377`). -/
theorem eval_mem_Icc {d n : ℕ} (g : GateParams d n) (h : Fin n → ℝ) (x : Fin d → ℝ) (i : Fin n) :
    g.eval h x i ∈ Set.Icc (0 : ℝ) 1 :=
  vecSigmoid_mem_Icc _ i

/-- Zero-parameter gate (`W = 0, U = 0, b = 0`), constantly equal to `1/2`. -/
@[expose] def zero (d n : ℕ) : GateParams d n :=
  ⟨0, 0, 0⟩

@[simp]
theorem eval_zero {d n : ℕ} (h : Fin n → ℝ) (x : Fin d → ℝ) (i : Fin n) :
    (GateParams.zero d n).eval h x i = (2 : ℝ)⁻¹ := by
  simp [eval_apply, GateParams.zero, Real.sigmoid_zero]

end GateParams

/-- Parameters of a Long Short-Term Memory (LSTM) cell with input dimension `d` and latent
dimension `n` (Eqs. (2)–(3), `main.tex:354-361`). -/
@[ext]
structure LSTMParams (d n : ℕ) : Type where
  /-- Forget gate $f_t \in [0, 1]^n$. -/
  forgetGate : GateParams d n
  /-- Input gate $i_t \in [0, 1]^n$. -/
  inputGate : GateParams d n
  /-- Output gate $o_t \in [0, 1]^n$. -/
  outputGate : GateParams d n
  /-- Candidate cell input weight matrix $W \in \mathbb{R}^{n \times d}$. -/
  cellW : Matrix (Fin n) (Fin d) ℝ
  /-- Candidate cell recurrent weight matrix $U \in \mathbb{R}^{n \times n}$. -/
  cellU : Matrix (Fin n) (Fin n) ℝ
  /-- Candidate cell bias $b \in \mathbb{R}^n$. -/
  cellB : Fin n → ℝ

namespace LSTMParams

/-- Single LSTM transition step updating `(c_{t-1}, h_{t-1})` to `(c_t, h_t)` via Equations (2)–(3)
(`main.tex:358-359`). -/
noncomputable def step {d n : ℕ} (p : LSTMParams d n) (state : (Fin n → ℝ) × (Fin n → ℝ))
    (x : Fin d → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  let cPrev := state.1
  let hPrev := state.2
  let f := p.forgetGate.eval hPrev x
  let i := p.inputGate.eval hPrev x
  let o := p.outputGate.eval hPrev x
  let cand := vecTanh (p.cellW.mulVec x + p.cellU.mulVec hPrev + p.cellB)
  let cNext := hadamard f cPrev + hadamard i cand
  let hNext := hadamard o (vecTanh cNext)
  (cNext, hNext)

/-- Equation (2) (`main.tex:358`): memory cell update rule. -/
theorem step_fst_apply {d n : ℕ} (p : LSTMParams d n) (c h : Fin n → ℝ) (x : Fin d → ℝ)
    (k : Fin n) :
    (p.step (c, h) x).1 k =
      p.forgetGate.eval h x k * c k +
      p.inputGate.eval h x k * Real.tanh ((p.cellW.mulVec x + p.cellU.mulVec h + p.cellB) k) := by
  rfl

/-- Equation (3) (`main.tex:359`): hidden state update rule. -/
theorem step_snd_apply {d n : ℕ} (p : LSTMParams d n) (c h : Fin n → ℝ) (x : Fin d → ℝ)
    (k : Fin n) :
    (p.step (c, h) x).2 k =
      p.outputGate.eval h x k * Real.tanh ((p.step (c, h) x).1 k) := by
  rfl

/-- Run an LSTM over a sequence $(x_t)_{t=1}^T$ starting from zero cell and hidden state
$(c_0, h_0) = (0, 0)$. -/
noncomputable def run {d n : ℕ} (p : LSTMParams d n) (xs : List (Fin d → ℝ)) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  xs.foldl p.step (0, 0)

@[simp]
theorem run_nil {d n : ℕ} (p : LSTMParams d n) : p.run [] = (0, 0) := by rfl

@[simp]
theorem run_singleton {d n : ℕ} (p : LSTMParams d n) (x : Fin d → ℝ) :
    p.run [x] = p.step (0, 0) x := by rfl

/-- Appending one input vector applies `LSTMParams.step` to the running `(c, h)` pair. -/
theorem run_append_singleton {d n : ℕ} (p : LSTMParams d n) (xs : List (Fin d → ℝ))
    (x : Fin d → ℝ) : p.run (xs ++ [x]) = p.step (p.run xs) x := by
  simp [run, List.foldl_append]

/-- Every coordinate of the LSTM hidden state after a step lies strictly in `(-1, 1)`. -/
theorem abs_step_snd_lt_one {d n : ℕ} (p : LSTMParams d n) (c h : Fin n → ℝ) (x : Fin d → ℝ)
    (k : Fin n) : |(p.step (c, h) x).2 k| < 1 := by
  rw [step_snd_apply, abs_mul]
  have ho0 : 0 < p.outputGate.eval h x k := p.outputGate.eval_pos h x k
  have ho1 : p.outputGate.eval h x k < 1 := p.outputGate.eval_lt_one h x k
  have ht : |Real.tanh ((p.step (c, h) x).1 k)| < 1 := abs_tanh_lt_one _
  rw [abs_of_pos ho0]
  nlinarith [abs_nonneg (Real.tanh ((p.step (c, h) x).1 k))]

/-- Every coordinate of the LSTM hidden state output on any sequence lies strictly in `(-1, 1)`. -/
theorem abs_run_snd_lt_one {d n : ℕ} (p : LSTMParams d n) (xs : List (Fin d → ℝ)) (k : Fin n) :
    |(p.run xs).2 k| < 1 := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x _ =>
    rw [run_append_singleton]
    exact p.abs_step_snd_lt_one _ _ x k

/-- Memory-cell growth bound for LSTM: each step increases `|c_t k|` by strictly less than `1`,
so `|(p.run xs).1 k| ≤ xs.length`. -/
theorem abs_run_fst_le_length {d n : ℕ} (p : LSTMParams d n) (xs : List (Fin d → ℝ)) (k : Fin n) :
    |(p.run xs).1 k| ≤ (xs.length : ℝ) := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [run_append_singleton, List.length_append, List.length_singleton, Nat.cast_add,
      Nat.cast_one]
    have hstep := p.step_fst_apply (p.run xs).1 (p.run xs).2 x k
    rw [hstep]
    have hf0 : 0 < p.forgetGate.eval (p.run xs).2 x k := p.forgetGate.eval_pos _ x k
    have hf1 : p.forgetGate.eval (p.run xs).2 x k < 1 := p.forgetGate.eval_lt_one _ x k
    have hi0 : 0 < p.inputGate.eval (p.run xs).2 x k := p.inputGate.eval_pos _ x k
    have hi1 : p.inputGate.eval (p.run xs).2 x k < 1 := p.inputGate.eval_lt_one _ x k
    have ht : |Real.tanh ((p.cellW.mulVec x + p.cellU.mulVec (p.run xs).2 + p.cellB) k)| < 1 :=
      abs_tanh_lt_one _
    have htri := abs_add_le
      (p.forgetGate.eval (p.run xs).2 x k * (p.run xs).1 k)
      (p.inputGate.eval (p.run xs).2 x k *
        Real.tanh ((p.cellW.mulVec x + p.cellU.mulVec (p.run xs).2 + p.cellB) k))
    rw [abs_mul, abs_mul, abs_of_pos hf0, abs_of_pos hi0] at htri
    have h1 : p.forgetGate.eval (p.run xs).2 x k * |(p.run xs).1 k| ≤ |(p.run xs).1 k| := by
      nlinarith [abs_nonneg ((p.run xs).1 k)]
    have h2 : p.inputGate.eval (p.run xs).2 x k *
        |Real.tanh ((p.cellW.mulVec x + p.cellU.mulVec (p.run xs).2 + p.cellB) k)| ≤ 1 := by
      nlinarith [abs_nonneg
        (Real.tanh ((p.cellW.mulVec x + p.cellU.mulVec (p.run xs).2 + p.cellB) k))]
    linarith

end LSTMParams

/-! ### Child-Sum Tree-LSTM (Eqs. (4)–(7), `main.tex:363-378`) -/

/-- Parameters of a Child-Sum Tree-LSTM with node input dimension `d` and latent dimension `n`
(Tai et al. 2015; Eqs. (4)–(7), `main.tex:365-378`). -/
@[ext]
structure TreeLSTMParams (d n : ℕ) : Type where
  /-- Input gate $i_j \in [0, 1]^n$ driven by node input $x_j$ and child sum $\tilde{h}_j$. -/
  inputGate : GateParams d n
  /-- Child forget gate $f_{jk} \in [0, 1]^n$ driven by node input $x_j$ and child state $h_k$. -/
  forgetGate : GateParams d n
  /-- Output gate $o_j \in [0, 1]^n$ driven by node input $x_j$ and child sum $\tilde{h}_j$. -/
  outputGate : GateParams d n
  /-- Candidate cell input weight matrix $W_c \in \mathbb{R}^{n \times d}$ (Eq. (6)). -/
  cellW : Matrix (Fin n) (Fin d) ℝ
  /-- Candidate cell child-sum weight matrix $U_c \in \mathbb{R}^{n \times n}$ (Eq. (6)). -/
  cellU : Matrix (Fin n) (Fin n) ℝ
  /-- Candidate cell bias $b_c \in \mathbb{R}^n$ (Eq. (6)). -/
  cellB : Fin n → ℝ

namespace TreeLSTMParams

/-- Combine child `(c_k, h_k)` states at a node with input vector `x` according to Child-Sum
Tree-LSTM Equations (4)–(7) (`main.tex:370-375`). -/
noncomputable def combineNode {d n : ℕ} (p : TreeLSTMParams d n) (x : Fin d → ℝ)
    (childStates : List ((Fin n → ℝ) × (Fin n → ℝ))) : (Fin n → ℝ) × (Fin n → ℝ) :=
  let hTilde : Fin n → ℝ := (childStates.map Prod.snd).sum
  let iGate := p.inputGate.eval hTilde x
  let oGate := p.outputGate.eval hTilde x
  let u := vecTanh (p.cellW.mulVec x + p.cellU.mulVec hTilde + p.cellB)
  let cSum : Fin n → ℝ :=
    (childStates.map fun ch ↦ hadamard (p.forgetGate.eval ch.2 x) ch.1).sum
  let c := hadamard iGate u + cSum
  let h := hadamard oGate (vecTanh c)
  (c, h)

/-- Bottom-up evaluation of Child-Sum Tree-LSTM on a finite rooted `LabeledTree`, returning the
root memory cell and hidden state `(c_root, h_root)` (Eqs. (4)–(7), `main.tex:370-375`). -/
noncomputable def eval {α : Type u} {d n : ℕ} (p : TreeLSTMParams d n) (emb : α → Fin d → ℝ) :
    LabeledTree α → (Fin n → ℝ) × (Fin n → ℝ)
  | .node a cs =>
    p.combineNode (emb a) (cs.attach.map fun ⟨c, _⟩ ↦ p.eval emb c)
termination_by t => sizeOf t
decreasing_by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem ‹c ∈ cs›
  simp only [LabeledTree.node.sizeOf_spec]
  omega

/-- Recursive node equation for `TreeLSTMParams.eval`. -/
@[simp]
theorem eval_node {α : Type u} {d n : ℕ} (p : TreeLSTMParams d n) (emb : α → Fin d → ℝ)
    (a : α) (cs : List (LabeledTree α)) :
    p.eval emb (.node a cs) = p.combineNode (emb a) (cs.map (p.eval emb)) := by
  rw [eval]
  congr 1
  simp

/-- Coordinate formula for `combineNode` memory cell (Eqs. (4)–(6), `main.tex:371-373`). -/
theorem combineNode_fst_apply {d n : ℕ} (p : TreeLSTMParams d n) (x : Fin d → ℝ)
    (childStates : List ((Fin n → ℝ) × (Fin n → ℝ))) (idx : Fin n) :
    (p.combineNode x childStates).1 idx =
      p.inputGate.eval (childStates.map Prod.snd).sum x idx *
        Real.tanh ((p.cellW.mulVec x + p.cellU.mulVec (childStates.map Prod.snd).sum +
          p.cellB) idx) +
      ((childStates.map fun ch ↦ hadamard (p.forgetGate.eval ch.2 x) ch.1).sum) idx := by
  rfl

/-- Coordinate formula for `combineNode` hidden state (Eq. (7), `main.tex:374`). -/
theorem combineNode_snd_apply {d n : ℕ} (p : TreeLSTMParams d n) (x : Fin d → ℝ)
    (childStates : List ((Fin n → ℝ) × (Fin n → ℝ))) (idx : Fin n) :
    (p.combineNode x childStates).2 idx =
      p.outputGate.eval (childStates.map Prod.snd).sum x idx *
        Real.tanh ((p.combineNode x childStates).1 idx) := by
  rfl

/-- Every coordinate of the Tree-LSTM hidden state lies strictly in `(-1, 1)`. -/
theorem abs_combineNode_snd_lt_one {d n : ℕ} (p : TreeLSTMParams d n) (x : Fin d → ℝ)
    (childStates : List ((Fin n → ℝ) × (Fin n → ℝ))) (idx : Fin n) :
    |(p.combineNode x childStates).2 idx| < 1 := by
  rw [combineNode_snd_apply, abs_mul]
  let hTilde := (childStates.map Prod.snd).sum
  have ho0 : 0 < p.outputGate.eval hTilde x idx := p.outputGate.eval_pos hTilde x idx
  have ho1 : p.outputGate.eval hTilde x idx < 1 := p.outputGate.eval_lt_one hTilde x idx
  have ht : |Real.tanh ((p.combineNode x childStates).1 idx)| < 1 := abs_tanh_lt_one _
  rw [abs_of_pos ho0]
  nlinarith [abs_nonneg (Real.tanh ((p.combineNode x childStates).1 idx))]

/-- Every coordinate of `(p.eval emb t).2` lies strictly in `(-1, 1)`. -/
theorem abs_eval_snd_lt_one {α : Type u} {d n : ℕ} (p : TreeLSTMParams d n)
    (emb : α → Fin d → ℝ) (t : LabeledTree α) (idx : Fin n) :
    |(p.eval emb t).2 idx| < 1 := by
  cases t with
  | node a cs =>
    rw [eval_node]
    exact p.abs_combineNode_snd_lt_one (emb a) (cs.map (p.eval emb)) idx

private theorem list_sum_apply {n : ℕ} (l : List (Fin n → ℝ)) (idx : Fin n) :
    l.sum idx = (l.map fun v ↦ v idx).sum := by
  induction l with
  | nil => simp
  | cons v vs ih =>
    simp [ih]

/-- Sharp inductive bound on Child-Sum Tree-LSTM memory cells: every coordinate of
`(p.eval emb t).1` has absolute value strictly bounded by `t.nodeCount`. -/
theorem abs_eval_fst_lt_nodeCount {α : Type u} {d n : ℕ} (p : TreeLSTMParams d n)
    (emb : α → Fin d → ℝ) (t : LabeledTree α) (idx : Fin n) :
    |(p.eval emb t).1 idx| < (t.nodeCount : ℝ) := by
  induction t using LabeledTree.induction with
  | hnode a cs ih =>
    rw [eval_node, combineNode_fst_apply, LabeledTree.nodeCount_node, Nat.cast_add, Nat.cast_one]
    have hfirst :
        |p.inputGate.eval ((cs.map (p.eval emb)).map Prod.snd).sum (emb a) idx *
          Real.tanh ((p.cellW.mulVec (emb a) +
            p.cellU.mulVec ((cs.map (p.eval emb)).map Prod.snd).sum + p.cellB) idx)| < 1 := by
      rw [abs_mul]
      let hTilde := ((cs.map (p.eval emb)).map Prod.snd).sum
      have hi0 : 0 < p.inputGate.eval hTilde (emb a) idx :=
        p.inputGate.eval_pos hTilde (emb a) idx
      have hi1 : p.inputGate.eval hTilde (emb a) idx < 1 :=
        p.inputGate.eval_lt_one hTilde (emb a) idx
      have ht := abs_tanh_lt_one
        ((p.cellW.mulVec (emb a) + p.cellU.mulVec hTilde + p.cellB) idx)
      rw [abs_of_pos hi0]
      nlinarith [abs_nonneg
        (Real.tanh ((p.cellW.mulVec (emb a) + p.cellU.mulVec hTilde + p.cellB) idx))]
    have hsecond :
        |(((cs.map (p.eval emb)).map fun ch ↦
            hadamard (p.forgetGate.eval ch.2 (emb a)) ch.1).sum) idx| ≤
        ((cs.map LabeledTree.nodeCount).sum : ℝ) := by
      clear hfirst
      rw [list_sum_apply]
      induction cs with
      | nil => simp
      | cons c rest hrest =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have hc_lt : |(p.eval emb c).1 idx| < (c.nodeCount : ℝ) :=
          ih c (List.mem_cons_self ..)
        have hfg0 : 0 < p.forgetGate.eval (p.eval emb c).2 (emb a) idx :=
          p.forgetGate.eval_pos _ (emb a) idx
        have hfg1 : p.forgetGate.eval (p.eval emb c).2 (emb a) idx < 1 :=
          p.forgetGate.eval_lt_one _ (emb a) idx
        have hhead :
            |hadamard (p.forgetGate.eval (p.eval emb c).2 (emb a)) (p.eval emb c).1 idx| ≤
            (c.nodeCount : ℝ) := by
          rw [hadamard_apply, abs_mul, abs_of_pos hfg0]
          nlinarith [abs_nonneg ((p.eval emb c).1 idx)]
        have htail := hrest (fun x hx ↦ ih x (List.mem_cons_of_mem c hx))
        have htri := abs_add_le
          (hadamard (p.forgetGate.eval (p.eval emb c).2 (emb a)) (p.eval emb c).1 idx)
          (((rest.map (p.eval emb)).map fun ch ↦
              hadamard (p.forgetGate.eval ch.2 (emb a)) ch.1).map fun v ↦ v idx).sum
        linarith
    have htri := abs_add_le
      (p.inputGate.eval ((cs.map (p.eval emb)).map Prod.snd).sum (emb a) idx *
        Real.tanh ((p.cellW.mulVec (emb a) +
          p.cellU.mulVec ((cs.map (p.eval emb)).map Prod.snd).sum + p.cellB) idx))
      ((((cs.map (p.eval emb)).map fun ch ↦
          hadamard (p.forgetGate.eval ch.2 (emb a)) ch.1).sum) idx)
    linarith

/-- Child-Sum Tree-LSTM `combineNode` is invariant under permuting its list of child states
(reflecting the unordered child-set sums $k \in C(j)$ in Eqs. (4)–(5)). -/
theorem combineNode_perm {d n : ℕ} (p : TreeLSTMParams d n) (x : Fin d → ℝ)
    {s₁ s₂ : List ((Fin n → ℝ) × (Fin n → ℝ))} (hp : List.Perm s₁ s₂) :
    p.combineNode x s₁ = p.combineNode x s₂ := by
  have hh : (s₁.map Prod.snd).sum = (s₂.map Prod.snd).sum := by
    funext idx
    rw [list_sum_apply, list_sum_apply]
    exact ((hp.map Prod.snd).map fun v ↦ v idx).sum_eq
  have hc : (s₁.map fun ch ↦ hadamard (p.forgetGate.eval ch.2 x) ch.1).sum =
      (s₂.map fun ch ↦ hadamard (p.forgetGate.eval ch.2 x) ch.1).sum := by
    funext idx
    rw [list_sum_apply, list_sum_apply]
    exact ((hp.map (fun ch ↦ hadamard (p.forgetGate.eval ch.2 x) ch.1)).map
      fun v ↦ v idx).sum_eq
  have hfst : (p.combineNode x s₁).1 = (p.combineNode x s₂).1 := by
    funext idx
    rw [combineNode_fst_apply, combineNode_fst_apply, hh, hc]
  refine Prod.ext hfst ?_
  funext idx
  rw [combineNode_snd_apply, combineNode_snd_apply, hh, hfst]

/-- Sibling-order permutation invariance of Child-Sum Tree-LSTM: if `t₁` and `t₂` are related by
`LabeledTree.ChildPerm`, then `p.eval emb t₁ = p.eval emb t₂`. -/
theorem eval_childPerm {α : Type u} {d n : ℕ} (p : TreeLSTMParams d n) (emb : α → Fin d → ℝ)
    {t₁ t₂ : LabeledTree α} (h : LabeledTree.ChildPerm t₁ t₂) :
    p.eval emb t₁ = p.eval emb t₂ := by
  induction t₁ using LabeledTree.induction generalizing t₂ with
  | hnode a cs₁ ih =>
    cases h with
    | node hp hf =>
      rw [eval_node, eval_node]
      have h1 : p.combineNode (emb a) (cs₁.map (p.eval emb)) =
          p.combineNode (emb a) (List.map (p.eval emb) _) :=
        p.combineNode_perm (emb a) (hp.map (p.eval emb))
      rw [h1]
      congr 1
      exact hf.map_eq (fun c hc d ↦ ih c (hp.mem_iff.mpr hc))

end TreeLSTMParams

/-! ### Softmax Classifier and Empirical Cross-Entropy Loss (Eqs. (8)–(9), `main.tex:380-392`) -/

/-- Softmax probability distribution over finite label set `Ω`, defined directly as the unit-scale
LMSR price distribution `Cslib.GameTheory.PredictionMarket.lmsrPrice 1` from `CslibFrontier`
(Eq. (8), `main.tex:382`). -/
noncomputable abbrev softmax {Ω : Type*} [Fintype Ω] (z : Ω → ℝ) : Ω → ℝ :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice 1 z

/-- Equation (8) (`main.tex:382`): explicit formula
$\mathrm{softmax}(z)_i = e^{z_i} / \sum_j e^{z_j}$. -/
theorem softmax_apply {Ω : Type*} [Fintype Ω] (z : Ω → ℝ) (i : Ω) :
    softmax z i = Real.exp (z i) / ∑ j : Ω, Real.exp (z j) := by
  simp [softmax, Cslib.GameTheory.PredictionMarket.lmsrPrice_apply]

/-- Every softmax probability is strictly positive when `Ω` is nonempty. -/
theorem softmax_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω] (z : Ω → ℝ) (i : Ω) :
    0 < softmax z i :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice_pos 1 z i

/-- Softmax probabilities sum to `1`. -/
theorem sum_softmax {Ω : Type*} [Fintype Ω] [Nonempty Ω] (z : Ω → ℝ) :
    ∑ i : Ω, softmax z i = 1 :=
  Cslib.GameTheory.PredictionMarket.sum_lmsrPrice 1 z

/-- Softmax maps every logit vector into the open probability simplex `openProbSimplex Ω`. -/
theorem softmax_mem_openProbSimplex {Ω : Type*} [Fintype Ω] [Nonempty Ω] (z : Ω → ℝ) :
    softmax z ∈ Cslib.GameTheory.PredictionMarket.openProbSimplex Ω :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice_mem_openProbSimplex 1 z

/-- Shift invariance of softmax: adding a constant `c` to every logit leaves `softmax` unchanged. -/
theorem softmax_add_const {Ω : Type*} [Fintype Ω] (z : Ω → ℝ) (c : ℝ) :
    softmax (fun i ↦ z i + c) = softmax z :=
  Cslib.GameTheory.PredictionMarket.lmsrPrice_add_const z c

/-- Every softmax probability is bounded above by `1`. -/
theorem softmax_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (z : Ω → ℝ) (i : Ω) :
    softmax z i ≤ 1 := by
  rw [← sum_softmax z]
  exact Finset.single_le_sum (fun j _ ↦ le_of_lt (softmax_pos z j)) (Finset.mem_univ i)

/-- When there are at least two distinct labels (`Nontrivial Ω`), every softmax probability is
strictly less than `1`. -/
theorem softmax_lt_one_of_nontrivial {Ω : Type*} [Fintype Ω] [Nontrivial Ω] (z : Ω → ℝ) (i : Ω) :
    softmax z i < 1 := by
  classical
  obtain ⟨j, hji⟩ := exists_ne i
  have hsum : ∑ k : Ω, softmax z k = 1 := sum_softmax z
  have hpair : softmax z i + softmax z j ≤ ∑ k : Ω, softmax z k := by
    have hsub : ({i, j} : Finset Ω) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ ↦ le_of_lt (softmax_pos z k))
    rwa [Finset.sum_pair hji.symm] at hle
  have hjpos : 0 < softmax z j := softmax_pos z j
  linarith

/-- Strict order / argmax preservation of softmax: `softmax z i < softmax z j ↔ z i < z j`. -/
theorem softmax_lt_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω] (z : Ω → ℝ) (i j : Ω) :
    softmax z i < softmax z j ↔ z i < z j := by
  rw [softmax_apply, softmax_apply]
  have hden : 0 < ∑ k : Ω, Real.exp (z k) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos (z k)) Finset.univ_nonempty
  rw [div_lt_div_iff_of_pos_right hden, Real.exp_lt_exp]

/-- Weak order preservation of softmax: `softmax z i ≤ softmax z j ↔ z i ≤ z j`. -/
theorem softmax_le_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω] (z : Ω → ℝ) (i j : Ω) :
    softmax z i ≤ softmax z j ↔ z i ≤ z j := by
  rw [softmax_apply, softmax_apply]
  have hden : 0 < ∑ k : Ω, Real.exp (z k) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos (z k)) Finset.univ_nonempty
  rw [div_le_div_iff_of_pos_right hden, Real.exp_le_exp]

/-- Per-sample negative log-likelihood (cross-entropy) $-\log p_\theta(y \mid x)$
(`main.tex:388`). -/
noncomputable def crossEntropySingle {W : Type u} {X : Type v} {Y : Type w}
    (modelProb : W → X → Y → ℝ) (w : W) (xy : X × Y) : ℝ :=
  -Real.log (modelProb w xy.1 xy.2)

/-- Empirical cross-entropy training loss over a labeled dataset
$\mathcal{D} = \{(x_i, y_i)\}_{i=1}^N$, defined via `Cslib.MachineLearning.empiricalRisk`
(Eq. (9), `main.tex:388`). -/
noncomputable abbrev empiricalCrossEntropyLoss {W : Type u} {X : Type v} {Y : Type w}
    (modelProb : W → X → Y → ℝ) {N : ℕ} (D : Fin N → X × Y) (w : W) : ℝ :=
  Cslib.MachineLearning.empiricalRisk (crossEntropySingle modelProb) D w

/-- Equation (9) (`main.tex:388`): explicit average formula
$L = \frac{1}{N} \sum_{i=1}^N -\log p(y_i \mid x_i)$. -/
theorem empiricalCrossEntropyLoss_eq {W : Type u} {X : Type v} {Y : Type w}
    (modelProb : W → X → Y → ℝ) {N : ℕ} (D : Fin N → X × Y) (w : W) :
    empiricalCrossEntropyLoss modelProb D w =
      (1 / (N : ℝ)) * ∑ i : Fin N, -Real.log (modelProb w (D i).1 (D i).2) := by
  rw [empiricalCrossEntropyLoss, Cslib.MachineLearning.empiricalRisk_eq_sum_div]
  simp only [crossEntropySingle, one_div]
  ring

/-- Nonnegativity of empirical cross-entropy loss whenever predicted probabilities lie in
`(0, 1]`. -/
theorem empiricalCrossEntropyLoss_nonneg {W : Type u} {X : Type v} {Y : Type w}
    (modelProb : W → X → Y → ℝ) {N : ℕ} (D : Fin N → X × Y) (w : W)
    (hpos : ∀ i : Fin N, 0 < modelProb w (D i).1 (D i).2)
    (hle : ∀ i : Fin N, modelProb w (D i).1 (D i).2 ≤ 1) :
    0 ≤ empiricalCrossEntropyLoss modelProb D w := by
  rw [empiricalCrossEntropyLoss_eq]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro i _
  have hlog : Real.log (modelProb w (D i).1 (D i).2) ≤ 0 :=
    Real.log_nonpos (le_of_lt (hpos i)) (hle i)
  linarith

/-- Strict positivity of empirical cross-entropy loss for any softmax classifier on a nonempty
dataset with at least two classes (`main.tex:405`). -/
theorem empiricalCrossEntropyLoss_pos_of_softmax {W : Type u} {X : Type v} {Y : Type w}
    [Fintype Y] [Nontrivial Y] (logitsFn : W → X → Y → ℝ) {N : ℕ} (hN : 0 < N)
    (D : Fin N → X × Y) (w : W) :
    0 < empiricalCrossEntropyLoss (fun w' x ↦ softmax (logitsFn w' x)) D w := by
  rw [empiricalCrossEntropyLoss_eq]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  apply mul_pos (by positivity)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact Finset.univ_nonempty
  apply Finset.sum_pos _ hne
  intro i _
  have hlt : softmax (logitsFn w (D i).1) (D i).2 < 1 :=
    softmax_lt_one_of_nontrivial _ _
  have hpos : 0 < softmax (logitsFn w (D i).1) (D i).2 :=
    softmax_pos _ _
  have hlog : Real.log (softmax (logitsFn w (D i).1) (D i).2) < 0 :=
    Real.log_neg hpos hlt
  linarith

/-! ### Two-Stage Protocol Verification Architecture (Section 4.3, Figure 4, `main.tex:786-804`) -/

/-- The proposed two-stage neural network verifier for cryptographic protocols (Section 4.3 and
Figure 4, `main.tex:786-804`):
1. Embed each behavior, function, and atomic node into $\mathbb{R}^d$.
2. Encode each message syntax tree with a Child-Sum Tree-LSTM (`treeLSTM`) into $\mathbb{R}^n$.
3. Encode the sequence of message latent vectors with an LSTM (`seqLSTM`) into $\mathbb{R}^n$.
4. Apply a linear output layer (`clsW`, `clsB`) and `softmax` to produce class probabilities. -/
@[ext]
structure ProtocolVerifier (Behav : Type u) (Atom : Type v) (Func : Type w)
    (d n numClasses : ℕ) : Type (max u v w) where
  /-- Node-label embedding $x_j \in \mathbb{R}^d$ (`main.tex:793`). -/
  embed : NodeLabel Behav Atom Func → Fin d → ℝ
  /-- Stage 1: Child-Sum Tree-LSTM processing each message syntax tree (`main.tex:792`). -/
  treeLSTM : TreeLSTMParams d n
  /-- Stage 2: Sequential LSTM processing the sequence of message latent vectors
  (`main.tex:792, 794`). -/
  seqLSTM : LSTMParams n n
  /-- Linear classification output weight matrix (`main.tex:795`). -/
  clsW : Matrix (Fin numClasses) (Fin n) ℝ
  /-- Linear classification output bias (`main.tex:795`). -/
  clsB : Fin numClasses → ℝ

namespace ProtocolVerifier

/-- Stage 1: encode a single protocol message step via its syntax tree and Tree-LSTM, returning
its root latent vector $h \in \mathbb{R}^n$ (`main.tex:791, 794`). -/
noncomputable def encodeMessage {Behav : Type u} {Atom : Type v} {Func : Type w} {d n K : ℕ}
    (v : ProtocolVerifier Behav Atom Func d n K)
    (step : ProtocolStep Behav Atom Func) : Fin n → ℝ :=
  (v.treeLSTM.eval v.embed step.toLabeledTree).2

/-- Characterization of `encodeMessage` via `TreeLSTMParams.eval`. -/
theorem encodeMessage_eq {Behav : Type u} {Atom : Type v} {Func : Type w} {d n K : ℕ}
    (v : ProtocolVerifier Behav Atom Func d n K) (step : ProtocolStep Behav Atom Func) :
    v.encodeMessage step = (v.treeLSTM.eval v.embed step.toLabeledTree).2 := by rfl

/-- Stage 2: encode an entire protocol by applying `encodeMessage` to each message and passing the
resulting sequence to the sequential LSTM (`main.tex:794`). -/
noncomputable def encodeProtocol {Behav : Type u} {Atom : Type v} {Func : Type w} {d n K : ℕ}
    (v : ProtocolVerifier Behav Atom Func d n K)
    (P : Protocol Behav Atom Func) : Fin n → ℝ :=
  (v.seqLSTM.run (P.map v.encodeMessage)).2

/-- Characterization of `encodeProtocol` via `LSTMParams.run`. -/
theorem encodeProtocol_eq {Behav : Type u} {Atom : Type v} {Func : Type w} {d n K : ℕ}
    (v : ProtocolVerifier Behav Atom Func d n K) (P : Protocol Behav Atom Func) :
    v.encodeProtocol P = (v.seqLSTM.run (P.map v.encodeMessage)).2 := by rfl

/-- Unnormalized class logits produced by the linear output layer (`main.tex:795`). -/
noncomputable def logits {Behav : Type u} {Atom : Type v} {Func : Type w} {d n K : ℕ}
    (v : ProtocolVerifier Behav Atom Func d n K)
    (P : Protocol Behav Atom Func) : Fin K → ℝ :=
  v.clsW.mulVec (v.encodeProtocol P) + v.clsB

/-- Coordinate formula for `ProtocolVerifier.logits`. -/
theorem logits_apply {Behav : Type u} {Atom : Type v} {Func : Type w} {d n K : ℕ}
    (v : ProtocolVerifier Behav Atom Func d n K) (P : Protocol Behav Atom Func) (c : Fin K) :
    v.logits P c = (v.clsW.mulVec (v.encodeProtocol P) + v.clsB) c := by rfl

/-- Estimated security-label probability distribution $p(y \mid P)$ via softmax (Eq. (8),
`main.tex:380-384, 795`). -/
noncomputable def predictProbs {Behav : Type u} {Atom : Type v} {Func : Type w} {d n K : ℕ}
    (v : ProtocolVerifier Behav Atom Func d n K)
    (P : Protocol Behav Atom Func) : Fin K → ℝ :=
  softmax (v.logits P)

/-- Characterization of `predictProbs` via `softmax` and `logits`. -/
theorem predictProbs_eq {Behav : Type u} {Atom : Type v} {Func : Type w} {d n K : ℕ}
    (v : ProtocolVerifier Behav Atom Func d n K) (P : Protocol Behav Atom Func) :
    v.predictProbs P = softmax (v.logits P) := by rfl

/-- Binary security prediction (`true` iff class 1 probability is at least class 0 probability,
for a 2-class verifier `K = 2`). -/
noncomputable def predictBinary {Behav : Type u} {Atom : Type v} {Func : Type w} {d n : ℕ}
    (v : ProtocolVerifier Behav Atom Func d n 2)
    (P : Protocol Behav Atom Func) : Bool :=
  @ite Bool (v.predictProbs P 0 ≤ v.predictProbs P 1) (Classical.propDecidable _) true false

/-- For any positive number of classes, `predictProbs` produces a valid strictly positive
probability distribution summing to `1`. -/
theorem predictProbs_mem_openProbSimplex {Behav : Type u} {Atom : Type v} {Func : Type w}
    {d n K : ℕ} [NeZero K] (v : ProtocolVerifier Behav Atom Func d n K)
    (P : Protocol Behav Atom Func) :
    v.predictProbs P ∈ Cslib.GameTheory.PredictionMarket.openProbSimplex (Fin K) :=
  softmax_mem_openProbSimplex (v.logits P)

/-- Binary prediction agrees with comparing the raw logits of class 0 and class 1. -/
theorem predictBinary_eq_true_iff {Behav : Type u} {Atom : Type v} {Func : Type w} {d n : ℕ}
    (v : ProtocolVerifier Behav Atom Func d n 2) (P : Protocol Behav Atom Func) :
    v.predictBinary P = true ↔ v.logits P 0 ≤ v.logits P 1 := by
  rw [predictBinary]
  split_ifs with h
  · rw [predictProbs_eq, softmax_le_iff] at h
    simp [h]
  · rw [predictProbs_eq, softmax_le_iff] at h
    simp [h]

/-- Every coordinate of `encodeProtocol v P` lies strictly in `(-1, 1)`. -/
theorem abs_encodeProtocol_lt_one {Behav : Type u} {Atom : Type v} {Func : Type w} {d n K : ℕ}
    (v : ProtocolVerifier Behav Atom Func d n K) (P : Protocol Behav Atom Func) (i : Fin n) :
    |v.encodeProtocol P i| < 1 :=
  v.seqLSTM.abs_run_snd_lt_one (P.map v.encodeMessage) i

end ProtocolVerifier

end

end Papers.arxiv_2304_13249
