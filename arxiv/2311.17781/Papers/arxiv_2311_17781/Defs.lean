module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Won-Yong Shin, "Propagate &
   Distill: Towards Effective Graph Learners Using Propagation-Embracing MLPs", arXiv:2311.17781
   (v1), https://arxiv.org/abs/2311.17781v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Combinatorics.SpectralGraph.GroverWalk
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral

/-!
# Core Definitions for Propagate & Distill (`arXiv:2311.17781v1`)

This module defines the self-loop normalized adjacency matrix, propagation Laplacian, knowledge
distillation losses, propagation operators, graph signal denoising energies, and homophilous regular
graph self-correction models studied in Yong-Min Shin and Won-Yong Shin, *Propagate & Distill:
Towards Effective Graph Learners Using Propagation-Embracing MLPs* (`arXiv:2311.17781v1`),
formalized under standard Lean axioms.

Canonical upstream carriers are reused directly:
* `SimpleGraph`, `SimpleGraph.adjMatrix`, `SimpleGraph.degMatrix`, `SimpleGraph.lapMatrix`, and
  `Pi.single` from Mathlib;
* `SimpleGraph.invSqrtDegMatrix`, `SimpleGraph.normLapMatrix`, `SimpleGraph.symNormAdjMatrix`, and
  `SimpleGraph.normAdjMatrix` from `PaperLib.Combinatorics.SpectralGraph`;
* `Finset.softmax` from `PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`;
* `InformationTheory.discreteKLDiv` from `PaperLib.InformationTheory.Entropy.Shannon`;
* `Matrix.frobNorm` from `PaperLib.LinearAlgebra.TensorUnfolding.MatrixSpectral`.

## Main declarations

* `Papers.arxiv_2311_17781.invSqrtDegSelfLoopMatrix`,
  `Papers.arxiv_2311_17781.symmNormAdjSelfLoopMatrix`, `Papers.arxiv_2311_17781.propLapMatrix`:
  self-loop normalized adjacency $\tilde{A}_{\mathrm{self}} = (D + I)^{-1/2}(A + I)(D + I)^{-1/2}$
  and propagation Laplacian $L = I - \tilde{A}$.
* `Papers.arxiv_2311_17781.oneHotMatrix`, `Papers.arxiv_2311_17781.rowNormalize`,
  `Papers.arxiv_2311_17781.softmaxMatrix`, `Papers.arxiv_2311_17781.crossEntropyVec`,
  `Papers.arxiv_2311_17781.klDivMatrix`, `Papers.arxiv_2311_17781.distillLoss`:
  node probability matrices and knowledge distillation losses.
* `Papers.arxiv_2311_17781.pprKernel`, `Papers.arxiv_2311_17781.pprMatrix`,
  `Papers.arxiv_2311_17781.invPropMatrix`, `Papers.arxiv_2311_17781.invKdLoss`,
  `Papers.arxiv_2311_17781.convKdLoss`, `Papers.arxiv_2311_17781.pndStepMatrix`,
  `Papers.arxiv_2311_17781.pndStep`, `Papers.arxiv_2311_17781.pndPropagate`,
  `Papers.arxiv_2311_17781.pndLoss`, `Papers.arxiv_2311_17781.pndFixStep`,
  `Papers.arxiv_2311_17781.pndFixPropagate`, `Papers.arxiv_2311_17781.pndFixLoss`:
  Personalized PageRank, `InvKD`, `P&D`, and `P&D-fix` operators and objectives.
* `Papers.arxiv_2311_17781.gsdRegularizer`, `Papers.arxiv_2311_17781.gsdObjective`:
  Graph Signal Denoising regularizer and objective via `Matrix.frobNorm`.
* `Papers.arxiv_2311_17781.IsHomophilousRegularGraph`,
  `Papers.arxiv_2311_17781.teacherClassVec`, `Papers.arxiv_2311_17781.uniformTeacherMatrix`,
  `Papers.arxiv_2311_17781.singleNodePerturbedTeacherMatrix`,
  `Papers.arxiv_2311_17781.epsPerturbedTeacherMatrix`,
  `Papers.arxiv_2311_17781.discreteTeacherMatrix`,
  `Papers.arxiv_2311_17781.corruptedVertexProb`,
  `Papers.arxiv_2311_17781.corruptedLabelWeight`,
  `Papers.arxiv_2311_17781.IsUniformNeighborError`,
  `Papers.arxiv_2311_17781.IsGlobalErrorRate`, `Papers.arxiv_2311_17781.correctionConst`,
  `Papers.arxiv_2311_17781.errorPenalty`, `Papers.arxiv_2311_17781.errorToleranceBound`:
  homophilous regular graph self-correction models, i.i.d. teacher error weights, and constants.

## Source correspondence

* Section 2, Equations (1)–(4).
* Appendix A, Equation (5).
* Appendix D, Equation (6).
* Appendix E, convolution ablation objective $\mathcal{L}_{\mathrm{conv}}$.
* Appendix H, Equations (7)–(23).

## Formalization Notes

See `README.md#formalization-notes` for formalization notes on closed-interval left-endpoint
ties in Equations (8) and (20) and expected vs. deterministic neighbor errors in Theorem H.1.
-/

public section

namespace Papers.arxiv_2311_17781

open Finset Matrix SimpleGraph

noncomputable section

variable {V Y : Type*}

/-! ### 1. Self-Loop Normalized Adjacency and Propagation Laplacian Matrices -/

/-- Inverse square-root degree matrix with self-loops
$(D + I)^{-1/2} = \mathrm{diag}((\deg_G(i) + 1)^{-1/2})$. -/
def invSqrtDegSelfLoopMatrix (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹

theorem invSqrtDegSelfLoopMatrix_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] :
    invSqrtDegSelfLoopMatrix G =
      Matrix.diagonal fun i ↦ (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ := by rfl

@[simp]
theorem invSqrtDegSelfLoopMatrix_apply (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (i j : V) :
    invSqrtDegSelfLoopMatrix G i j =
      if i = j then (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ else 0 := by
  rw [invSqrtDegSelfLoopMatrix_def, Matrix.diagonal_apply]

/-- Symmetrically normalized adjacency matrix with self-loops
$\tilde{A}_{\mathrm{self}} = (D + I)^{-1/2}(A + I)(D + I)^{-1/2}$. -/
def symmNormAdjSelfLoopMatrix (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] : Matrix V V ℝ :=
  invSqrtDegSelfLoopMatrix G * (G.adjMatrix ℝ + 1) * invSqrtDegSelfLoopMatrix G

theorem symmNormAdjSelfLoopMatrix_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] :
    symmNormAdjSelfLoopMatrix G =
      invSqrtDegSelfLoopMatrix G * (G.adjMatrix ℝ + 1) * invSqrtDegSelfLoopMatrix G := by rfl

@[simp]
theorem symmNormAdjSelfLoopMatrix_apply (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (i j : V) :
    symmNormAdjSelfLoopMatrix G i j =
      (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ * (G.adjMatrix ℝ i j + (1 : Matrix V V ℝ) i j) *
        (Real.sqrt ((G.degree j : ℝ) + 1))⁻¹ := by
  simp [symmNormAdjSelfLoopMatrix, invSqrtDegSelfLoopMatrix]

/-- Propagation Laplacian matrix $L = I_{|\mathcal{V}|} - \tilde{A}$ associated with `A_tilde`. -/
def propLapMatrix [DecidableEq V] (A_tilde : Matrix V V ℝ) : Matrix V V ℝ :=
  1 - A_tilde

theorem propLapMatrix_def [DecidableEq V] (A_tilde : Matrix V V ℝ) :
    propLapMatrix A_tilde = 1 - A_tilde := by rfl

@[simp]
theorem propLapMatrix_apply [DecidableEq V] (A_tilde : Matrix V V ℝ) (i j : V) :
    propLapMatrix A_tilde i j = (1 : Matrix V V ℝ) i j - A_tilde i j := by rfl

/-! ### 2. One-Hot Labels, Softmax, Cross-Entropy, KL Divergence & Distillation Losses -/

/-- One-hot ground-truth label matrix $Y \in \mathbb{R}^{|\mathcal{V}| \times |\mathcal{Y}|}$ for
`y : V → Y`, whose `i`-th row is the standard basis vector `Pi.single (y i) 1`. -/
def oneHotMatrix [DecidableEq Y] (y : V → Y) : Matrix V Y ℝ :=
  fun i ↦ Pi.single (y i) 1

theorem oneHotMatrix_def [DecidableEq Y] (y : V → Y) :
    oneHotMatrix y = fun i ↦ Pi.single (y i) 1 := by rfl

@[simp]
theorem oneHotMatrix_apply [DecidableEq Y] (y : V → Y) (i : V) (c : Y) :
    oneHotMatrix y i c = if c = y i then 1 else 0 := by
  simp [oneHotMatrix_def, Pi.single_apply]

/-- Normalization of a class-score vector by its total mass:
$\mathrm{rowNormalize}(\mathbf{v})_c = v_c / \sum_{c'} v_{c'}$. -/
def rowNormalize [Fintype Y] (v : Y → ℝ) : Y → ℝ :=
  fun c ↦ v c / ∑ c' : Y, v c'

theorem rowNormalize_def [Fintype Y] (v : Y → ℝ) :
    rowNormalize v = fun c ↦ v c / ∑ c' : Y, v c' := by rfl

@[simp]
theorem rowNormalize_apply [Fintype Y] (v : Y → ℝ) (c : Y) :
    rowNormalize v c = v c / ∑ c' : Y, v c' := by rfl

/-- Row-wise softmax probability matrix $P = \mathrm{softmax}(H)$ of a node logit matrix `H`,
applying `Finset.softmax` over `Finset.univ` to each row `H i`. -/
def softmaxMatrix [Fintype Y] (H : Matrix V Y ℝ) : Matrix V Y ℝ :=
  fun i ↦ (Finset.univ : Finset Y).softmax (H i)

theorem softmaxMatrix_def [Fintype Y] (H : Matrix V Y ℝ) :
    softmaxMatrix H = fun i ↦ (Finset.univ : Finset Y).softmax (H i) := by rfl

theorem softmaxMatrix_row [Fintype Y] (H : Matrix V Y ℝ) (i : V) :
    softmaxMatrix H i = (Finset.univ : Finset Y).softmax (H i) := by rfl

@[simp]
theorem softmaxMatrix_apply [Fintype Y] (H : Matrix V Y ℝ) (i : V) (c : Y) :
    softmaxMatrix H i c = Real.exp (H i c) / ∑ c' : Y, Real.exp (H i c') :=
  Finset.softmax_apply Finset.univ (H i) c

/-- Cross-entropy loss
$\mathrm{CE}(\mathbf{p}, \mathbf{y}) = -\sum_{c \in \mathcal{Y}} y_c \log p_c$ matching a student
distribution `p` to a target distribution `y`. -/
def crossEntropyVec [Fintype Y] (p y : Y → ℝ) : ℝ :=
  -∑ c : Y, y c * Real.log (p c)

theorem crossEntropyVec_def [Fintype Y] (p y : Y → ℝ) :
    crossEntropyVec p y = -∑ c : Y, y c * Real.log (p c) := by rfl

/-- Node-summed knowledge-distillation Kullback–Leibler divergence
$\mathrm{KL}(P^s, P^t) = \sum_{i \in \mathcal{V}} D_{\mathrm{KL}}(\mathbf{p}_i^t \Vert
\mathbf{p}_i^s) = \sum_{i \in \mathcal{V}} \sum_{c \in \mathcal{Y}} P_{i,c}^t \log(P_{i,c}^t /
P_{i,c}^s)$ matching student rows `P i` to teacher target rows `Q i` via
`InformationTheory.discreteKLDiv`. -/
def klDivMatrix [Fintype V] [Fintype Y] (P Q : Matrix V Y ℝ) : ℝ :=
  ∑ i : V, InformationTheory.discreteKLDiv (Q i) (P i)

theorem klDivMatrix_def [Fintype V] [Fintype Y] (P Q : Matrix V Y ℝ) :
    klDivMatrix P Q = ∑ i : V, InformationTheory.discreteKLDiv (Q i) (P i) := by rfl

@[simp]
theorem klDivMatrix_self [Fintype V] [Fintype Y] (P : Matrix V Y ℝ) :
    klDivMatrix P P = 0 := by
  simp [klDivMatrix_def, InformationTheory.discreteKLDiv_self]

/-- Mixed GNN-to-MLP knowledge distillation loss
$\mathcal{L}_{\mathrm{Distill}} = \alpha \sum_{i \in \mathcal{V}_T}
\mathrm{CE}(\mathbf{p}_i^s, \mathbf{y}_i) +
(1 - \alpha) \sum_{i \in \mathcal{V}} \mathrm{KL}(\mathbf{p}_i^s, \mathbf{p}_i^t)$. -/
def distillLoss [Fintype V] [Fintype Y] [DecidableEq Y] (α : ℝ) (V_T : Finset V)
    (Ps Pt : Matrix V Y ℝ) (y : V → Y) : ℝ :=
  α * (∑ i ∈ V_T, crossEntropyVec (Ps i) (Pi.single (y i) 1)) + (1 - α) * klDivMatrix Ps Pt

theorem distillLoss_def [Fintype V] [Fintype Y] [DecidableEq Y] (α : ℝ) (V_T : Finset V)
    (Ps Pt : Matrix V Y ℝ) (y : V → Y) :
    distillLoss α V_T Ps Pt y =
      α * (∑ i ∈ V_T, crossEntropyVec (Ps i) (Pi.single (y i) 1)) +
        (1 - α) * klDivMatrix Ps Pt := by rfl

/-! ### 3. Personalized PageRank, Inverse Propagation (`InvKD`), `P&D`, and `P&D-fix` -/

/-- Personalized PageRank inverse kernel matrix $I_{|\mathcal{V}|} - \gamma \tilde{A}$. -/
def pprKernel [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) : Matrix V V ℝ :=
  1 - γ • A_tilde

theorem pprKernel_def [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) :
    pprKernel γ A_tilde = 1 - γ • A_tilde := by rfl

@[simp]
theorem pprKernel_apply [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) (i j : V) :
    pprKernel γ A_tilde i j = (1 : Matrix V V ℝ) i j - γ * A_tilde i j := by rfl

/-- Personalized PageRank propagation matrix
$\Pi_{\mathrm{PPR}} = (1 - \gamma)(I_{|\mathcal{V}|} - \gamma \tilde{A})^{-1}$. -/
def pprMatrix [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 - γ) • (pprKernel γ A_tilde)⁻¹

theorem pprMatrix_def [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) :
    pprMatrix γ A_tilde = (1 - γ) • (pprKernel γ A_tilde)⁻¹ := by rfl

/-- Skip-connected inverse propagation matrix $2 I_{|\mathcal{V}|} - \gamma \tilde{A}$ used in
`InvKD`. -/
def invPropMatrix [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) : Matrix V V ℝ :=
  (2 : ℝ) • (1 : Matrix V V ℝ) - γ • A_tilde

theorem invPropMatrix_def [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) :
    invPropMatrix γ A_tilde = (2 : ℝ) • (1 : Matrix V V ℝ) - γ • A_tilde := by rfl

@[simp]
theorem invPropMatrix_apply [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) (i j : V) :
    invPropMatrix γ A_tilde i j = 2 * (1 : Matrix V V ℝ) i j - γ * A_tilde i j := by rfl

/-- Inverse propagation knowledge distillation loss (`InvKD`):
$\mathcal{L}_{\mathrm{KL}} = \mathrm{KL}((2 I_{|\mathcal{V}|} - \gamma \tilde{A}) P^s, P^t)$. -/
def invKdLoss [Fintype V] [DecidableEq V] [Fintype Y] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (Ps Pt : Matrix V Y ℝ) : ℝ :=
  klDivMatrix (invPropMatrix γ A_tilde * Ps) Pt

theorem invKdLoss_def [Fintype V] [DecidableEq V] [Fintype Y] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (Ps Pt : Matrix V Y ℝ) :
    invKdLoss γ A_tilde Ps Pt = klDivMatrix (invPropMatrix γ A_tilde * Ps) Pt := by rfl

/-- Convolution ablation knowledge distillation loss
$\mathcal{L}_{\mathrm{conv}} = \mathrm{KL}(\tilde{A} P^s, P^t)$. -/
def convKdLoss [Fintype V] [Fintype Y] (A_tilde : Matrix V V ℝ) (Ps Pt : Matrix V Y ℝ) : ℝ :=
  klDivMatrix (A_tilde * Ps) Pt

theorem convKdLoss_def [Fintype V] [Fintype Y] (A_tilde : Matrix V V ℝ) (Ps Pt : Matrix V Y ℝ) :
    convKdLoss A_tilde Ps Pt = klDivMatrix (A_tilde * Ps) Pt := by rfl

/-- Single-step propagation matrix $\gamma \tilde{A} + (1 - \gamma) I_{|\mathcal{V}|}$ of `P&D`. -/
def pndStepMatrix [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) : Matrix V V ℝ :=
  γ • A_tilde + (1 - γ) • (1 : Matrix V V ℝ)

theorem pndStepMatrix_def [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) :
    pndStepMatrix γ A_tilde = γ • A_tilde + (1 - γ) • (1 : Matrix V V ℝ) := by rfl

@[simp]
theorem pndStepMatrix_apply [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) (i j : V) :
    pndStepMatrix γ A_tilde i j = γ * A_tilde i j + (1 - γ) * (1 : Matrix V V ℝ) i j := by rfl

/-- One recursive propagation step of `P&D`:
$P_{l+1}^t = \gamma \tilde{A} P_l^t + (1 - \gamma) P_l^t$. -/
def pndStep [Fintype V] (γ : ℝ) (A_tilde : Matrix V V ℝ) (P : Matrix V Y ℝ) : Matrix V Y ℝ :=
  γ • (A_tilde * P) + (1 - γ) • P

theorem pndStep_def [Fintype V] (γ : ℝ) (A_tilde : Matrix V V ℝ) (P : Matrix V Y ℝ) :
    pndStep γ A_tilde P = γ • (A_tilde * P) + (1 - γ) • P := by rfl

@[simp]
theorem pndStep_apply [Fintype V] (γ : ℝ) (A_tilde : Matrix V V ℝ) (P : Matrix V Y ℝ)
    (i : V) (c : Y) :
    pndStep γ A_tilde P i c = γ * (∑ j : V, A_tilde i j * P j c) + (1 - γ) * P i c := by rfl

/-- $T$-step recursive propagation operator $\bar{\Pi}(P^t, \tilde{A})$ of `P&D`. -/
def pndPropagate [Fintype V] (γ : ℝ) (A_tilde : Matrix V V ℝ) (T : ℕ) (Pt : Matrix V Y ℝ) :
    Matrix V Y ℝ :=
  (pndStep γ A_tilde)^[T] Pt

theorem pndPropagate_def [Fintype V] (γ : ℝ) (A_tilde : Matrix V V ℝ) (T : ℕ)
    (Pt : Matrix V Y ℝ) :
    pndPropagate γ A_tilde T Pt = (pndStep γ A_tilde)^[T] Pt := by rfl

@[simp]
theorem pndPropagate_zero [Fintype V] (γ : ℝ) (A_tilde : Matrix V V ℝ) (Pt : Matrix V Y ℝ) :
    pndPropagate γ A_tilde 0 Pt = Pt := by rfl

/-- `P&D` knowledge distillation loss
$\mathcal{L}_{\mathrm{P\&D}} = \mathrm{KL}(P^s, \bar{\Pi}(P^t, \tilde{A}))$. -/
def pndLoss [Fintype V] [Fintype Y] (γ : ℝ) (A_tilde : Matrix V V ℝ) (T : ℕ)
    (Ps Pt : Matrix V Y ℝ) : ℝ :=
  klDivMatrix Ps (pndPropagate γ A_tilde T Pt)

theorem pndLoss_def [Fintype V] [Fintype Y] (γ : ℝ) (A_tilde : Matrix V V ℝ) (T : ℕ)
    (Ps Pt : Matrix V Y ℝ) :
    pndLoss γ A_tilde T Ps Pt = klDivMatrix Ps (pndPropagate γ A_tilde T Pt) := by rfl

/-- One recursive propagation step of `P&D-fix`, clamping rows of training nodes
$j \in \mathcal{V}_T$ back to the initial teacher probabilities $P^t[j, :]$. -/
def pndFixStep [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) (V_T : Finset V)
    (Pt P : Matrix V Y ℝ) : Matrix V Y ℝ :=
  fun i c ↦ if i ∈ V_T then Pt i c else pndStep γ A_tilde P i c

theorem pndFixStep_def [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (V_T : Finset V) (Pt P : Matrix V Y ℝ) :
    pndFixStep γ A_tilde V_T Pt P =
      fun i c ↦ if i ∈ V_T then Pt i c else pndStep γ A_tilde P i c := by rfl

@[simp]
theorem pndFixStep_apply_of_mem [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    {V_T : Finset V} (Pt P : Matrix V Y ℝ) {j : V} (hj : j ∈ V_T) (c : Y) :
    pndFixStep γ A_tilde V_T Pt P j c = Pt j c := by
  simp [pndFixStep_def, hj]

@[simp]
theorem pndFixStep_apply_of_notMem [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    {V_T : Finset V} (Pt P : Matrix V Y ℝ) {j : V} (hj : j ∉ V_T) (c : Y) :
    pndFixStep γ A_tilde V_T Pt P j c = pndStep γ A_tilde P j c := by
  simp [pndFixStep_def, hj]

/-- $T$-step recursive propagation operator $\bar{\Pi}_{\mathrm{fix}}(P^t, \tilde{A})$ of
`P&D-fix`. -/
def pndFixPropagate [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (V_T : Finset V) (T : ℕ) (Pt : Matrix V Y ℝ) : Matrix V Y ℝ :=
  (pndFixStep γ A_tilde V_T Pt)^[T] Pt

theorem pndFixPropagate_def [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (V_T : Finset V) (T : ℕ) (Pt : Matrix V Y ℝ) :
    pndFixPropagate γ A_tilde V_T T Pt = (pndFixStep γ A_tilde V_T Pt)^[T] Pt := by rfl

@[simp]
theorem pndFixPropagate_zero [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (V_T : Finset V) (Pt : Matrix V Y ℝ) :
    pndFixPropagate γ A_tilde V_T 0 Pt = Pt := by rfl

/-- `P&D-fix` knowledge distillation loss
$\mathcal{L}_{\mathrm{P\&D\text{-}fix}} =
\mathrm{KL}(P^s, \bar{\Pi}_{\mathrm{fix}}(P^t, \tilde{A}))$. -/
def pndFixLoss [Fintype V] [DecidableEq V] [Fintype Y] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (V_T : Finset V) (T : ℕ) (Ps Pt : Matrix V Y ℝ) : ℝ :=
  klDivMatrix Ps (pndFixPropagate γ A_tilde V_T T Pt)

theorem pndFixLoss_def [Fintype V] [DecidableEq V] [Fintype Y] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (V_T : Finset V) (T : ℕ) (Ps Pt : Matrix V Y ℝ) :
    pndFixLoss γ A_tilde V_T T Ps Pt = klDivMatrix Ps (pndFixPropagate γ A_tilde V_T T Pt) := by
  rfl

/-! ### 4. Graph Signal Denoising Energy Components -/

/-- Graph Laplacian signal smoothing regularizer
$\mathrm{tr}(F^\top L F) = \mathrm{tr}(F^\top (I_{|\mathcal{V}|} - \tilde{A}) F)$. -/
def gsdRegularizer [Fintype V] [DecidableEq V] [Fintype Y] (A_tilde : Matrix V V ℝ)
    (F : Matrix V Y ℝ) : ℝ :=
  Matrix.trace (Fᵀ * propLapMatrix A_tilde * F)

theorem gsdRegularizer_def [Fintype V] [DecidableEq V] [Fintype Y] (A_tilde : Matrix V V ℝ)
    (F : Matrix V Y ℝ) :
    gsdRegularizer A_tilde F = Matrix.trace (Fᵀ * propLapMatrix A_tilde * F) := by rfl

/-- Graph Signal Denoising (GSD) objective function
$\mathcal{L}_{\mathrm{GSD}}(F) = \|F - S\|_F^2 + ((1 - \gamma)^{-1} - 1)\mathrm{tr}(F^\top L F)$
for recovering a clean graph signal `F` from a noisy signal `S`, stated using the canonical
Frobenius norm `Matrix.frobNorm`. -/
def gsdObjective [Fintype V] [DecidableEq V] [Fintype Y] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (S F : Matrix V Y ℝ) : ℝ :=
  PaperLib.Matrix.frobNorm (F - S) ^ 2 + (1 / (1 - γ) - 1) * gsdRegularizer A_tilde F

theorem gsdObjective_def [Fintype V] [DecidableEq V] [Fintype Y] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (S F : Matrix V Y ℝ) :
    gsdObjective γ A_tilde S F =
      PaperLib.Matrix.frobNorm (F - S) ^ 2 + (1 / (1 - γ) - 1) * gsdRegularizer A_tilde F := by
  rfl

/-! ### 5. Homophilous Regular Graph and Self-Correction Models -/

/-- Homophilous $d$-regular simple graph property: `G` is regular of degree `d`, a fraction `h` of
every vertex's neighbors share its ground-truth class label `y v`, and the remaining `1 - h`
fraction of neighbors are distributed uniformly across the remaining `|Y| - 1` classes. -/
structure IsHomophilousRegularGraph [Fintype V] [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → Y) (d : ℕ) (h : ℝ) : Prop where
  /-- Every vertex of `G` has degree `d`. -/
  isRegular : G.IsRegularOfDegree d
  /-- For every vertex `v`, a fraction `h` of its `d` neighbors share the class label `y v`. -/
  card_same_label : ∀ v : V,
    (((G.neighborFinset v).filter (fun u ↦ y u = y v)).card : ℝ) = h * (d : ℝ)
  /-- For every vertex `v` and every class `c ≠ y v`, a fraction `(1 - h) / (|Y| - 1)` of its `d`
  neighbors have class label `c`. -/
  card_other_label : ∀ v : V, ∀ c : Y, c ≠ y v →
    (((G.neighborFinset v).filter (fun u ↦ y u = c)).card : ℝ) =
      (1 - h) / ((Fintype.card Y : ℝ) - 1) * (d : ℝ)

/-- Class probability vector assigning mass `r` to a distinguished class `c₀` and uniform residual
mass `(1 - r) / (|Y| - 1)` to every other class `c ≠ c₀`. -/
def teacherClassVec [Fintype Y] [DecidableEq Y] (c₀ : Y) (r : ℝ) : Y → ℝ :=
  fun c ↦ if c = c₀ then r else (1 - r) / ((Fintype.card Y : ℝ) - 1)

theorem teacherClassVec_def [Fintype Y] [DecidableEq Y] (c₀ : Y) (r : ℝ) :
    teacherClassVec c₀ r =
      fun c ↦ if c = c₀ then r else (1 - r) / ((Fintype.card Y : ℝ) - 1) := by rfl

@[simp]
theorem teacherClassVec_apply [Fintype Y] [DecidableEq Y] (c₀ : Y) (r : ℝ) (c : Y) :
    teacherClassVec c₀ r c =
      if c = c₀ then r else (1 - r) / ((Fintype.card Y : ℝ) - 1) := by rfl

/-- Ideal teacher probability matrix $P^t$ assigning probability `p` to each vertex's ground-truth
class `y i` and `(1 - p) / (|Y| - 1)` to every other class. -/
def uniformTeacherMatrix [Fintype Y] [DecidableEq Y] (y : V → Y) (p : ℝ) : Matrix V Y ℝ :=
  fun i ↦ teacherClassVec (y i) p

theorem uniformTeacherMatrix_def [Fintype Y] [DecidableEq Y] (y : V → Y) (p : ℝ) :
    uniformTeacherMatrix y p = fun i ↦ teacherClassVec (y i) p := by rfl

@[simp]
theorem uniformTeacherMatrix_apply [Fintype Y] [DecidableEq Y] (y : V → Y) (p : ℝ)
    (i : V) (c : Y) :
    uniformTeacherMatrix y p i c =
      if c = y i then p else (1 - p) / ((Fintype.card Y : ℝ) - 1) := by rfl

/-- Teacher probability matrix when the teacher errs solely at `v_star` (assigning probability `q`
to `y v_star` and `(1 - q) / (|Y| - 1)` to other classes) and assigns confidence `p` to the true
class at every other vertex `i ≠ v_star`. -/
def singleNodePerturbedTeacherMatrix [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (p q : ℝ) : Matrix V Y ℝ :=
  fun i ↦ if i = v_star then teacherClassVec (y i) q else teacherClassVec (y i) p

theorem singleNodePerturbedTeacherMatrix_def [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (p q : ℝ) :
    singleNodePerturbedTeacherMatrix y v_star p q =
      fun i ↦ if i = v_star then teacherClassVec (y i) q else teacherClassVec (y i) p := by rfl

@[simp]
theorem singleNodePerturbedTeacherMatrix_apply [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (p q : ℝ) (i : V) (c : Y) :
    singleNodePerturbedTeacherMatrix y v_star p q i c =
      if i = v_star then
        if c = y i then q else (1 - q) / ((Fintype.card Y : ℝ) - 1)
      else
        if c = y i then p else (1 - p) / ((Fintype.card Y : ℝ) - 1) := by
  by_cases hi : i = v_star <;> simp [singleNodePerturbedTeacherMatrix_def, hi]

/-- Expected teacher probability matrix under an independent error rate $\epsilon$ on vertices
`i ≠ v_star`: vertex `v_star` has row `teacherClassVec (y v_star) q`, while each `i ≠ v_star`
predicts `y i` with probability `1 - ε` and each wrong class uniformly with probability
`ε / (|Y| - 1)`. -/
def epsPerturbedTeacherMatrix [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (p q ε : ℝ) : Matrix V Y ℝ :=
  fun i c ↦
    if i = v_star then
      if c = y i then q else (1 - q) / ((Fintype.card Y : ℝ) - 1)
    else
      if c = y i then
        (1 - ε) * p + ε * ((1 - p) / ((Fintype.card Y : ℝ) - 1))
      else
        (ε / ((Fintype.card Y : ℝ) - 1)) * p +
          (((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2) * (1 - p)

theorem epsPerturbedTeacherMatrix_def [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (p q ε : ℝ) :
    epsPerturbedTeacherMatrix y v_star p q ε =
      fun i c ↦
        if i = v_star then
          if c = y i then q else (1 - q) / ((Fintype.card Y : ℝ) - 1)
        else
          if c = y i then
            (1 - ε) * p + ε * ((1 - p) / ((Fintype.card Y : ℝ) - 1))
          else
            (ε / ((Fintype.card Y : ℝ) - 1)) * p +
              (((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2) * (1 - p) := by
  rfl

@[simp]
theorem epsPerturbedTeacherMatrix_apply [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (p q ε : ℝ) (i : V) (c : Y) :
    epsPerturbedTeacherMatrix y v_star p q ε i c =
      if i = v_star then
        if c = y i then q else (1 - q) / ((Fintype.card Y : ℝ) - 1)
      else
        if c = y i then
          (1 - ε) * p + ε * ((1 - p) / ((Fintype.card Y : ℝ) - 1))
        else
          (ε / ((Fintype.card Y : ℝ) - 1)) * p +
            (((Fintype.card Y : ℝ) - 1 - ε) / ((Fintype.card Y : ℝ) - 1) ^ 2) * (1 - p) := by rfl

/-- Deterministic discrete teacher probability matrix where `v_star` has row
`teacherClassVec (y v_star) q` and every other vertex `i ≠ v_star` has row
`teacherClassVec (y_hat i) p` determined by its predicted class `y_hat i`. -/
def discreteTeacherMatrix [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y y_hat : V → Y) (v_star : V) (p q : ℝ) : Matrix V Y ℝ :=
  fun i ↦ if i = v_star then teacherClassVec (y i) q else teacherClassVec (y_hat i) p

theorem discreteTeacherMatrix_def [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y y_hat : V → Y) (v_star : V) (p q : ℝ) :
    discreteTeacherMatrix y y_hat v_star p q =
      fun i ↦ if i = v_star then teacherClassVec (y i) q else teacherClassVec (y_hat i) p := by rfl

@[simp]
theorem discreteTeacherMatrix_apply [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y y_hat : V → Y) (v_star : V) (p q : ℝ) (i : V) (c : Y) :
    discreteTeacherMatrix y y_hat v_star p q i c =
      if i = v_star then
        if c = y i then q else (1 - q) / ((Fintype.card Y : ℝ) - 1)
      else
        if c = y_hat i then p else (1 - p) / ((Fintype.card Y : ℝ) - 1) := by
  by_cases hi : i = v_star <;> simp [discreteTeacherMatrix_def, hi]

/-- Single-vertex predicted-class probability under an independent class-symmetric teacher error
rate `ε` outside `v_star` (with `v_star` pinned to `y v_star` as a canonical placeholder since
`discreteTeacherMatrix` ignores `y_hat v_star`): each `u ≠ v_star` predicts `y u` with probability
`1 - ε` and each `c ≠ y u` with probability `ε / (|Y| - 1)`. -/
def corruptedVertexProb [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (ε : ℝ) (u : V) (c : Y) : ℝ :=
  if u = v_star then
    if c = y u then 1 else 0
  else
    if c = y u then 1 - ε else ε / ((Fintype.card Y : ℝ) - 1)

theorem corruptedVertexProb_def [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (ε : ℝ) (u : V) (c : Y) :
    corruptedVertexProb y v_star ε u c =
      if u = v_star then
        if c = y u then 1 else 0
      else
        if c = y u then 1 - ε else ε / ((Fintype.card Y : ℝ) - 1) := by rfl

@[simp]
theorem corruptedVertexProb_apply [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (ε : ℝ) (u : V) (c : Y) :
    corruptedVertexProb y v_star ε u c =
      if u = v_star then
        if c = y u then 1 else 0
      else
        if c = y u then 1 - ε else ε / ((Fintype.card Y : ℝ) - 1) := by rfl

/-- Product probability weight over discrete teacher prediction assignments `y_hat : V → Y` when
vertices `u ≠ v_star` independently err with rate `ε` uniformly across wrong classes. -/
def corruptedLabelWeight [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (ε : ℝ) (y_hat : V → Y) : ℝ :=
  ∏ u : V, corruptedVertexProb y v_star ε u (y_hat u)

theorem corruptedLabelWeight_def [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq Y]
    (y : V → Y) (v_star : V) (ε : ℝ) (y_hat : V → Y) :
    corruptedLabelWeight y v_star ε y_hat =
      ∏ u : V, corruptedVertexProb y v_star ε u (y_hat u) := by rfl

/-- Global teacher error-rate condition: among the `|V| - 1` vertices other than `v_star`, exactly
`ε (|V| - 1)` vertices have an incorrect predicted class `y_hat u ≠ y u`. -/
def IsGlobalErrorRate [Fintype V] [DecidableEq V] [DecidableEq Y]
    (y y_hat : V → Y) (v_star : V) (ε : ℝ) : Prop :=
  (((Finset.univ.erase v_star).filter (fun u ↦ y_hat u ≠ y u)).card : ℝ) =
    ε * ((Fintype.card V : ℝ) - 1)

@[simp]
theorem isGlobalErrorRate_iff [Fintype V] [DecidableEq V] [DecidableEq Y]
    (y y_hat : V → Y) (v_star : V) (ε : ℝ) :
    IsGlobalErrorRate y y_hat v_star ε ↔
      (((Finset.univ.erase v_star).filter (fun u ↦ y_hat u ≠ y u)).card : ℝ) =
        ε * ((Fintype.card V : ℝ) - 1) := by rfl

/-- Balanced discrete neighbor-error realization around `v_star`: within each ground-truth class
fiber of `G.neighborFinset v_star`, a fraction `1 - ε` of neighbors are predicted correctly and a
fraction `ε / (|Y| - 1)` are predicted as each wrong class. -/
structure IsUniformNeighborError [Fintype V] [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y y_hat : V → Y) (v_star : V)
    (d : ℕ) (h ε : ℝ) : Prop where
  /-- Among neighbors of `v_star` with true label `y v_star`, `(1 - ε) h d` predict `y v_star`. -/
  card_same_pred_same :
    (((G.neighborFinset v_star).filter
      (fun u ↦ y u = y v_star ∧ y_hat u = y v_star)).card : ℝ) = (1 - ε) * h * (d : ℝ)
  /-- Among neighbors of `v_star` with true label `y v_star`, `(ε / (|Y| - 1)) h d` predict `c`
  for each `c ≠ y v_star`. -/
  card_same_pred_other : ∀ c : Y, c ≠ y v_star →
    (((G.neighborFinset v_star).filter
      (fun u ↦ y u = y v_star ∧ y_hat u = c)).card : ℝ) =
        (ε / ((Fintype.card Y : ℝ) - 1)) * h * (d : ℝ)
  /-- For each `c₁ ≠ y v_star`, `(1 - ε) ((1 - h) / (|Y| - 1)) d` neighbors of `v_star` with true
  label `c₁` predict `c₁`. -/
  card_other_pred_same : ∀ c₁ : Y, c₁ ≠ y v_star →
    (((G.neighborFinset v_star).filter
      (fun u ↦ y u = c₁ ∧ y_hat u = c₁)).card : ℝ) =
        (1 - ε) * ((1 - h) / ((Fintype.card Y : ℝ) - 1)) * (d : ℝ)
  /-- For each `c₁ ≠ y v_star` and `c₂ ≠ c₁`, `(ε / (|Y| - 1)) ((1 - h) / (|Y| - 1)) d` neighbors
  of `v_star` with true label `c₁` predict `c₂`. -/
  card_other_pred_other : ∀ c₁ c₂ : Y, c₁ ≠ y v_star → c₂ ≠ c₁ →
    (((G.neighborFinset v_star).filter
      (fun u ↦ y u = c₁ ∧ y_hat u = c₂)).card : ℝ) =
        (ε / ((Fintype.card Y : ℝ) - 1)) * ((1 - h) / ((Fintype.card Y : ℝ) - 1)) * (d : ℝ)

/-- Approximate self-correction constant $C = (1 + 1 / K) h p - (h + p) / K$. -/
def correctionConst (K h p : ℝ) : ℝ :=
  (1 + 1 / K) * h * p - (h + p) / K

theorem correctionConst_def (K h p : ℝ) :
    correctionConst K h p = (1 + 1 / K) * h * p - (h + p) / K := by rfl

/-- Teacher-error penalty $b(\epsilon) = (C + h p / K) \epsilon$. -/
def errorPenalty (K h p ε : ℝ) : ℝ :=
  (correctionConst K h p + h * p / K) * ε

theorem errorPenalty_def (K h p ε : ℝ) :
    errorPenalty K h p ε = (correctionConst K h p + h * p / K) * ε := by rfl

/-- Upper bound $(K h - 1) / ((K + 1) h - 1)$ on the tolerable teacher error rate $\epsilon$. -/
def errorToleranceBound (K h : ℝ) : ℝ :=
  (K * h - 1) / ((K + 1) * h - 1)

theorem errorToleranceBound_def (K h : ℝ) :
    errorToleranceBound K h = (K * h - 1) / ((K + 1) * h - 1) := by rfl

end

end Papers.arxiv_2311_17781
