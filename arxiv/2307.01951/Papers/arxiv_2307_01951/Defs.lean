module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, Joan Bruna,
   "A Neural Collapse Perspective on Feature Evolution in Graph Neural Networks",
   arXiv:2307.01951 (v2), https://arxiv.org/abs/2307.01951. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.Analysis.Matrix.NuclearNorm
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Core Definitions for `arxiv-2307.01951`

Core mathematical definitions from Section 2, Section 3, Section 4, Appendix C, Appendix D,
Appendix F, and Appendix G of Kothapalli, Tirer, and Bruna (`arXiv:2307.01951v2`).

All declarations live strictly inside `namespace Papers.«arxiv-2307.01951»` and use canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph`, `Matrix`, `Matrix.nuclearNorm`,
`Matrix.covariancePseudoInverse`, and `Matrix.Norms.Frobenius`).
-/

public section

namespace Papers.arxiv_2307_01951

open scoped BigOperators Matrix Matrix.Norms.Frobenius

/-! ### 1. Frobenius Norm Helpers and Balanced Community Geometry -/

/-- Squared Frobenius norm `∑ i, ∑ j, (M i j) ^ 2` of a real matrix `M`. -/
noncomputable def frobeniusSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (M i j) ^ 2

theorem frobeniusSq_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusSq M = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  unfold frobeniusSq; rfl

@[simp]
theorem frobeniusSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusSq (0 : Matrix m n ℝ) = 0 := by
  simp [frobeniusSq]

theorem frobeniusSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobeniusSq M := by
  unfold frobeniusSq
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobeniusSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusSq M = 0 ↔ M = 0 := by
  unfold frobeniusSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j))]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h
    ext i j
    have hi := Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ sq_nonneg (M i j')) |>.mp (h i)
    exact sq_eq_zero_iff.mp (hi j (Finset.mem_univ j))
  · intro h i
    subst h
    simp

theorem frobeniusSq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : frobeniusSq M = (M * Mᵀ).trace := by
  unfold frobeniusSq
  simp [Matrix.trace, Matrix.mul_apply, sq]

theorem frobeniusSq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : frobeniusSq M = (Mᵀ * M).trace := by
  rw [frobeniusSq_eq_trace_mul_transpose, Matrix.trace_mul_comm]

theorem frobeniusSq_eq_norm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusSq M = ‖M‖ ^ 2 := by
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_mul_transpose,
    frobeniusSq_eq_trace_mul_transpose]

theorem frobeniusSq_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (M : Matrix m n ℝ) :
    frobeniusSq (c • M) = c ^ 2 * frobeniusSq M := by
  simp only [frobeniusSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- Frobenius norm `‖M‖_F = √(frobeniusSq M)`. -/
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  Real.sqrt (frobeniusSq M)

theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm M = Real.sqrt (frobeniusSq M) := by
  unfold frobeniusNorm; rfl

theorem frobeniusNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm M = ‖M‖ := by
  unfold frobeniusNorm
  rw [frobeniusSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg M)]

/-- One-hot target matrix `Y = I_C ⊗ 1_nᵀ ∈ ℝ^{C × (C × n)}` (`camera_ready.tex:492`). -/
noncomputable def targetMatrix (C n : ℕ) : Matrix (Fin C) (Fin C × Fin n) ℝ :=
  Matrix.of fun c' (c, _) ↦ if c' = c then 1 else 0

@[simp]
theorem targetMatrix_apply (C n : ℕ) (c' c : Fin C) (i : Fin n) :
    targetMatrix C n c' (c, i) = if c' = c then 1 else 0 := by
  unfold targetMatrix; rfl

/-- Block-averaging orthogonal projection `Π_blk = (1/n) Yᵀ Y` onto class-constant columns. -/
noncomputable def blockAvgProj (C n : ℕ) : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ :=
  Matrix.of fun (c₁, _) (c₂, _) ↦ if c₁ = c₂ then (n : ℝ)⁻¹ else 0

@[simp]
theorem blockAvgProj_apply (C n : ℕ) (c₁ c₂ : Fin C) (i₁ i₂ : Fin n) :
    blockAvgProj C n (c₁, i₁) (c₂, i₂) = if c₁ = c₂ then (n : ℝ)⁻¹ else 0 := by
  unfold blockAvgProj; rfl

theorem blockAvgProj_eq_smul_targetMatrix (C n : ℕ) :
    blockAvgProj C n = (n : ℝ)⁻¹ • ((targetMatrix C n)ᵀ * targetMatrix C n) := by
  ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
  simp only [blockAvgProj_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    targetMatrix_apply, smul_eq_mul]
  by_cases h : c₁ = c₂
  · subst h
    simp [Finset.sum_ite_eq']
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    · ring
    · intro c _
      by_cases hc : c = c₁
      · subst hc; simp [h]
      · simp [hc]

theorem blockAvgProj_transpose (C n : ℕ) : (blockAvgProj C n)ᵀ = blockAvgProj C n := by
  ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
  simp [eq_comm]

theorem blockAvgProj_mul_self (C : ℕ) {n : ℕ} (hn : 0 < n) :
    blockAvgProj C n * blockAvgProj C n = blockAvgProj C n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩
  simp only [Matrix.mul_apply, blockAvgProj_apply, Fintype.sum_prod_type]
  by_cases h : c₁ = c₂
  · subst h
    simp [hn0]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hc : c₁ = c
    · subst hc
      simp [h]
    · simp [hc]

/-- Column sum (degree) of a square matrix `A : Matrix V V ℝ` at node `v`. -/
noncomputable def colDeg {V : Type*} [Fintype V] (A : Matrix V V ℝ) (v : V) : ℝ :=
  ∑ u : V, A u v

theorem colDeg_def {V : Type*} [Fintype V] (A : Matrix V V ℝ) (v : V) :
    colDeg A v = ∑ u : V, A u v := by
  unfold colDeg; rfl

/-- Degree-normalized adjacency matrix `Â = A D⁻¹` (`camera_ready.tex:343`). -/
noncomputable def normalizedAdj {V : Type*} [Fintype V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ A u v / colDeg A v

@[simp]
theorem normalizedAdj_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ) (u v : V) :
    normalizedAdj A u v = A u v / colDeg A v := by
  unfold normalizedAdj; rfl

/-- Degree-normalized adjacency matrix of a `SimpleGraph V`. -/
noncomputable def graphNormAdj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  normalizedAdj (G.adjMatrix ℝ)

@[simp]
theorem graphNormAdj_apply {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    graphNormAdj G u v = G.adjMatrix ℝ u v / colDeg (G.adjMatrix ℝ) v := by
  unfold graphNormAdj; simp

theorem colDeg_adjMatrix_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    colDeg (G.adjMatrix ℝ) v = (G.degree v : ℝ) := by
  rw [colDeg_def, ← G.card_neighborFinset_eq_degree]
  simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole]
  norm_cast
  congr 1
  ext u
  simp [G.mem_neighborFinset, SimpleGraph.adj_comm]

theorem graphNormAdj_eq_adjMatrix_mul_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphNormAdj G =
      G.adjMatrix ℝ * Matrix.diagonal (fun v ↦ (G.degree v : ℝ)⁻¹) := by
  ext u v
  simp [graphNormAdj_apply, colDeg_adjMatrix_eq_degree, Matrix.mul_diagonal, div_eq_mul_inv]

/-- Fraction `s_{c c', i} = |N_{c'}(v_{c,i})| / |N(v_{c,i})|` of neighbors of `v_{c,i}`
in class `c'` (`camera_ready.tex:519`). -/
noncomputable def neighborFrac {C n : ℕ} (G : SimpleGraph (Fin C × Fin n))
    [DecidableRel G.Adj] (c c' : Fin C) (i : Fin n) : ℝ :=
  (∑ j : Fin n, G.adjMatrix ℝ (c, i) (c', j)) / (G.degree (c, i) : ℝ)

theorem neighborFrac_def {C n : ℕ} (G : SimpleGraph (Fin C × Fin n))
    [DecidableRel G.Adj] (c c' : Fin C) (i : Fin n) :
    neighborFrac G c c' i =
      (∑ j : Fin n, G.adjMatrix ℝ (c, i) (c', j)) / (G.degree (c, i) : ℝ) := by
  unfold neighborFrac; rfl

theorem neighborFrac_eq_sum_col {C n : ℕ} (G : SimpleGraph (Fin C × Fin n))
    [DecidableRel G.Adj] (c c' : Fin C) (i : Fin n) :
    neighborFrac G c c' i = ∑ j : Fin n, graphNormAdj G (c', j) (c, i) := by
  simp only [neighborFrac_def, graphNormAdj_apply, colDeg_adjMatrix_eq_degree, ← Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]

/-- Condition **C** for simple graphs (`camera_ready.tex:521-522`): within each community `c`,
every node has the same neighbor-fraction tuple `(s_{c 1, i}, ..., s_{c C, i})`. -/
def SatisfiesCondC {C n : ℕ} (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ c c' : Fin C, ∀ i j : Fin n, neighborFrac G c c' i = neighborFrac G c c' j

theorem satisfiesCondC_def {C n : ℕ} (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj] :
    SatisfiesCondC G ↔
      ∀ c c' : Fin C, ∀ i j : Fin n, neighborFrac G c c' i = neighborFrac G c c' j := by
  unfold SatisfiesCondC; rfl

/-- Matrix-level Condition **C** for general normalized adjacency matrices `Â`. -/
def MatrixSatisfiesCondC {C n : ℕ}
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) : Prop :=
  ∀ c c' : Fin C, ∀ i j : Fin n,
    (∑ k : Fin n, Ahat (c', k) (c, i)) = (∑ k : Fin n, Ahat (c', k) (c, j))

theorem matrixSatisfiesCondC_def {C n : ℕ}
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) :
    MatrixSatisfiesCondC Ahat ↔
      ∀ c c' : Fin C, ∀ i j : Fin n,
        (∑ k : Fin n, Ahat (c', k) (c, i)) = (∑ k : Fin n, Ahat (c', k) (c, j)) := by
  unfold MatrixSatisfiesCondC; rfl

theorem satisfiesCondC_iff_matrixSatisfiesCondC {C n : ℕ} (G : SimpleGraph (Fin C × Fin n))
    [DecidableRel G.Adj] :
    SatisfiesCondC G ↔ MatrixSatisfiesCondC (graphNormAdj G) := by
  simp only [satisfiesCondC_def, matrixSatisfiesCondC_def, neighborFrac_eq_sum_col]

theorem targetMatrix_mul_graphNormAdj_condC {C n : ℕ} (G : SimpleGraph (Fin C × Fin n))
    [DecidableRel G.Adj] (hC : SatisfiesCondC G) :
    ∃ S : Matrix (Fin C) (Fin C) ℝ, targetMatrix C n * graphNormAdj G = S * targetMatrix C n := by
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    ext c ⟨_, i⟩
    exact Fin.elim0 i
  | succ m =>
    refine ⟨Matrix.of fun c' c ↦ neighborFrac G c c' ⟨0, Nat.succ_pos m⟩, ?_⟩
    ext c' ⟨c, i⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, targetMatrix_apply, ite_mul, one_mul,
      zero_mul, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single c' (fun x _ hx ↦ by simp [Ne.symm hx])
      (fun h ↦ absurd (Finset.mem_univ c') h)]
    rw [Finset.sum_eq_single c (fun x _ hx ↦ by simp [hx])
      (fun h ↦ absurd (Finset.mem_univ c) h)]
    simp only [↓reduceIte, ← neighborFrac_eq_sum_col]
    exact hC c c' i ⟨0, Nat.succ_pos m⟩

/-- Normalized Laplacian `NL(G) = I - D^{-1/2} A D^{-1/2}` (`camera_ready.tex:695`). -/
noncomputable def normalizedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  1 - Matrix.diagonal (fun v ↦ (Real.sqrt (G.degree v : ℝ))⁻¹) * G.adjMatrix ℝ *
    Matrix.diagonal (fun v ↦ (Real.sqrt (G.degree v : ℝ))⁻¹)

/-- Bethe Hessian `BH(G, r) = (r^2 - 1) I - r A + D` (`camera_ready.tex:696`). -/
noncomputable def betheHessian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) : Matrix V V ℝ :=
  (r ^ 2 - 1) • (1 : Matrix V V ℝ) - r • G.adjMatrix ℝ +
    Matrix.diagonal (fun v ↦ (G.degree v : ℝ))

/-- Projected power-iteration step `x^{(l)} = B̃ w^{(l-1)}` (`camera_ready.tex:700`). -/
noncomputable def projectedPowerStep {V : Type*} [Fintype V]
    (Btilde : Matrix V V ℝ) (v x : V → ℝ) : V → ℝ :=
  let perp := x - (x ⬝ᵥ v) • v
  let w := (Real.sqrt (perp ⬝ᵥ perp))⁻¹ • perp
  Btilde *ᵥ w

/-! ### 2. GNN Forward Layers, Losses, Means, Covariances, and NC Metrics -/

/-- Pre-activation linear graph layer `X^{(l)} = W_1 H + W_2 H Â` (`camera_ready.tex:339`). -/
noncomputable def gnnPreActF {V : Type*} [Fintype V] {d d' : ℕ}
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ) (H : Matrix (Fin d) V ℝ)
    (Ahat : Matrix V V ℝ) : Matrix (Fin d') V ℝ :=
  W1 * H + W2 * H * Ahat

/-- Graph convolution layer with identity skip `H^{(l)} = σ(W_1 H + W_2 H Â)`
(`camera_ready.tex:339`). -/
noncomputable def gnnLayerF {V : Type*} [Fintype V] {d d' : ℕ} (σ : ℝ → ℝ)
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ) (H : Matrix (Fin d) V ℝ)
    (Ahat : Matrix V V ℝ) : Matrix (Fin d') V ℝ :=
  (gnnPreActF W1 W2 H Ahat).map σ

/-- Graph convolution layer without skip `H^{(l)} = σ(W_2 H Â)` (`camera_ready.tex:347`). -/
noncomputable def gnnLayerF' {V : Type*} [Fintype V] {d d' : ℕ} (σ : ℝ → ℝ)
    (W2 : Matrix (Fin d') (Fin d) ℝ) (H : Matrix (Fin d) V ℝ)
    (Ahat : Matrix V V ℝ) : Matrix (Fin d') V ℝ :=
  (W2 * H * Ahat).map σ

/-- Permutation-invariant MSE loss `min_{π ∈ S_C} (1 / (2 N)) ‖Z - P_π Y‖_F^2`
(`camera_ready.tex:317`). -/
noncomputable def permInvariantMSE {C n : ℕ} (Z : Matrix (Fin C) (Fin C × Fin n) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun π : Equiv.Perm (Fin C) ↦
    (2 * ((C * n : ℕ) : ℝ))⁻¹ *
      frobeniusSq (Z - Matrix.of fun c v ↦ targetMatrix C n (π c) v)

/-- Clustering overlap `(max_{π ∈ S_C} acc(π) - 1/C) / (1 - 1/C)` (`camera_ready.tex:408-409`). -/
noncomputable def overlap {C n : ℕ} (yhat y : Fin C × Fin n → Fin C) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun π : Equiv.Perm (Fin C) ↦
    ((∑ v : Fin C × Fin n, if yhat v = π (y v) then (1 : ℝ) else 0) /
      ((C * n : ℕ) : ℝ) - (C : ℝ)⁻¹) / (1 - (C : ℝ)⁻¹)

/-- Feature column vector `h_{c,i}` of matrix `H : Matrix (Fin d) (Fin C × Fin n) ℝ`. -/
def hCol {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) (c : Fin C) (i : Fin n) :
    Fin d → ℝ :=
  fun r ↦ H r (c, i)

@[simp]
theorem hCol_apply {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) (c : Fin C) (i : Fin n)
    (r : Fin d) : hCol H c i r = H r (c, i) := by
  unfold hCol; rfl

/-- Class mean `h̄_c = (1/n) ∑_{i=1}^n h_{c,i}` (`camera_ready.tex:356`). -/
noncomputable def classMean {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) (c : Fin C) :
    Fin d → ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, hCol H c i

theorem classMean_apply {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) (c : Fin C)
    (r : Fin d) : classMean H c r = (n : ℝ)⁻¹ * ∑ i : Fin n, H r (c, i) := by
  simp [classMean]

/-- Global mean `h̄_G = (1/(C n)) ∑_{c,i} h_{c,i}` (`camera_ready.tex:356`). -/
noncomputable def globalMean {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    Fin d → ℝ :=
  ((C * n : ℕ) : ℝ)⁻¹ • ∑ c : Fin C, ∑ i : Fin n, hCol H c i

theorem globalMean_apply {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) (r : Fin d) :
    globalMean H r = ((C * n : ℕ) : ℝ)⁻¹ * ∑ c : Fin C, ∑ i : Fin n, H r (c, i) := by
  simp [globalMean]

/-- Class-mean matrix `H̄ = [h̄_1 ... h̄_C] ∈ ℝ^{d × C}` (`camera_ready.tex:966`). -/
noncomputable def classMeanMatrix {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    Matrix (Fin d) (Fin C) ℝ :=
  Matrix.of fun r c ↦ classMean H c r

theorem classMeanMatrix_apply {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ)
    (r : Fin d) (c : Fin C) : classMeanMatrix H r c = classMean H c r := by
  unfold classMeanMatrix; rfl

/-- Block expansion `M ⊗ 1_nᵀ ∈ ℝ^{d × (C × n)}` of a class matrix `M ∈ ℝ^{d × C}`. -/
def blockExpand {d C n : ℕ} (M : Matrix (Fin d) (Fin C) ℝ) :
    Matrix (Fin d) (Fin C × Fin n) ℝ :=
  Matrix.of fun r (c, _) ↦ M r c

@[simp]
theorem blockExpand_apply {d C n : ℕ} (M : Matrix (Fin d) (Fin C) ℝ)
    (r : Fin d) (c : Fin C) (i : Fin n) : blockExpand (n := n) M r (c, i) = M r c := by
  unfold blockExpand; rfl

theorem mul_blockAvgProj_eq_blockExpand_classMeanMatrix {d C n : ℕ}
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    H * blockAvgProj C n = blockExpand (classMeanMatrix H) := by
  ext r ⟨c, i⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockAvgProj_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single c (fun x _ hx ↦ by simp [hx])
    (fun h ↦ absurd (Finset.mem_univ c) h)]
  simp [blockExpand_apply, classMeanMatrix_apply, classMean_apply, Finset.mul_sum, mul_comm]

/-- Neighborhood-aggregated column identity: `(H * graphNormAdj G)` at `(c, i)` equals the
average of neighbor columns (`camera_ready.tex:370`). -/
theorem hCol_mul_graphNormAdj {d C n : ℕ} (G : SimpleGraph (Fin C × Fin n)) [DecidableRel G.Adj]
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) (c : Fin C) (i : Fin n) (r : Fin d) :
    hCol (H * graphNormAdj G) c i r =
      (∑ v ∈ G.neighborFinset (c, i), H r v) / (G.degree (c, i) : ℝ) := by
  simp only [hCol_apply, Matrix.mul_apply, graphNormAdj_apply, colDeg_adjMatrix_eq_degree,
    div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, SimpleGraph.adjMatrix_apply, mul_ite, mul_one,
    mul_zero]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun v _ ↦ v) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset] at hv ⊢
    exact hv.symm
  · intro _ _ _ _ h; exact h
  · intro v hv
    refine ⟨v, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (G.mem_neighborFinset (c, i) v).mp hv |>.symm
  · intro _ _; rfl

private lemma posSemidef_vecMulVec_self {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine ⟨by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun x ↦ ?_⟩
  have hsq : (x.sum fun i xi ↦ xi * v i) ^ 2 =
      x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.vecMulVec v v i j * xj := by
    rw [Finsupp.sum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.vecMulVec_apply]
    ring
  rw [← hsq]
  exact sq_nonneg _

/-- Within-class covariance matrix `Σ_W(H) = (1/(C n)) ∑_{c,i} (h_{c,i} - h̄_c)(h_{c,i} - h̄_c)ᵀ`
(`camera_ready.tex:377`). -/
noncomputable def sigmaW {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((C * n : ℕ) : ℝ)⁻¹ •
    ∑ c : Fin C, ∑ i : Fin n, Matrix.vecMulVec (hCol H c i - classMean H c)
      (hCol H c i - classMean H c)

/-- Between-class covariance `Σ_B(H) = (1/C) ∑_c (h̄_c - h̄_G)(h̄_c - h̄_G)ᵀ`
(`camera_ready.tex:378`). -/
noncomputable def sigmaB {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (C : ℝ)⁻¹ •
    ∑ c : Fin C, Matrix.vecMulVec (classMean H c - globalMean H)
      (classMean H c - globalMean H)

/-- Uncentered class-mean Gram matrix `Σ̃_B(H) = (1/C) ∑_c h̄_c h̄_cᵀ`
(`camera_ready.tex:1927-1936`). -/
noncomputable def tildeSigmaB {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (C : ℝ)⁻¹ • ∑ c : Fin C, Matrix.vecMulVec (classMean H c) (classMean H c)

/-- Total second-moment matrix `Σ̃_T(H) = (1/(C n)) ∑_{c,i} h_{c,i} h_{c,i}ᵀ`
(`camera_ready.tex:2142, 2281`). -/
noncomputable def tildeSigmaT {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((C * n : ℕ) : ℝ)⁻¹ •
    ∑ c : Fin C, ∑ i : Fin n, Matrix.vecMulVec (hCol H c i) (hCol H c i)

/-- Global-mean outer product `Σ_G(H) = h̄_G h̄_Gᵀ` (`camera_ready.tex:1946-1948`). -/
noncomputable def sigmaG {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec (globalMean H) (globalMean H)

theorem sigmaW_posSemidef {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    (sigmaW H).PosSemidef := by
  unfold sigmaW
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  exact Finset.sum_induction _ _ (fun _ _ ↦ Matrix.PosSemidef.add) Matrix.PosSemidef.zero
    fun c _ ↦ Finset.sum_induction _ _ (fun _ _ ↦ Matrix.PosSemidef.add) Matrix.PosSemidef.zero
      fun i _ ↦ posSemidef_vecMulVec_self _

theorem sigmaB_posSemidef {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    (sigmaB H).PosSemidef := by
  unfold sigmaB
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  exact Finset.sum_induction _ _ (fun _ _ ↦ Matrix.PosSemidef.add) Matrix.PosSemidef.zero
    fun c _ ↦ posSemidef_vecMulVec_self _

theorem tildeSigmaB_posSemidef {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    (tildeSigmaB H).PosSemidef := by
  unfold tildeSigmaB
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  exact Finset.sum_induction _ _ (fun _ _ ↦ Matrix.PosSemidef.add) Matrix.PosSemidef.zero
    fun c _ ↦ posSemidef_vecMulVec_self _

/-- Original NC1 metric `(1/C) Tr(Σ_W(H) Σ_B(H)^†)` (`camera_ready.tex:382`). -/
noncomputable def nc1 {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : ℝ :=
  (C : ℝ)⁻¹ * (sigmaW H * (sigmaB H).covariancePseudoInverse).trace

/-- Alternative trace-ratio NC1 metric `NC̃_1(H) = Tr(Σ_W(H)) / Tr(Σ_B(H))`
(`camera_ready.tex:382`). -/
noncomputable def nc1Tilde {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : ℝ :=
  (sigmaW H).trace / (sigmaB H).trace

/-- SNR variance collapse metric for raw features `H` (`camera_ready.tex:963`). -/
noncomputable def snrNC1 {d C n : ℕ} (W1 : Matrix (Fin C) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : ℝ :=
  let Hblk := blockExpand (n := n) (classMeanMatrix H)
  frobeniusNorm (W1 * Hblk) / frobeniusNorm (W1 * (H - Hblk))

/-- SNR variance collapse metric for aggregated features `H Â` (`camera_ready.tex:964`). -/
noncomputable def snrNC1Agg {d C n : ℕ} (W2 : Matrix (Fin C) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) : ℝ :=
  let HA := H * Ahat
  let Hblk := blockExpand (n := n) (classMeanMatrix HA)
  frobeniusNorm (W2 * Hblk) / frobeniusNorm (W2 * (HA - Hblk))

/-- Centered Simplex ETF target matrix `(I_C - (1/C) 1_C 1_Cᵀ) / √(C - 1)`
(`camera_ready.tex:970-971`). -/
noncomputable def simplexETF (C : ℕ) : Matrix (Fin C) (Fin C) ℝ :=
  (Real.sqrt (C - 1 : ℝ))⁻¹ •
    ((1 : Matrix (Fin C) (Fin C) ℝ) - Matrix.of fun _ _ ↦ (C : ℝ)⁻¹)

/-- Orthogonal frame target matrix `(1 / √C) I_C` (`camera_ready.tex:976-977`). -/
noncomputable def orthogonalFrame (C : ℕ) : Matrix (Fin C) (Fin C) ℝ :=
  (Real.sqrt C)⁻¹ • (1 : Matrix (Fin C) (Fin C) ℝ)

/-- Generic Gram distance to a target normalized Gram matrix `T`. -/
noncomputable def normalizedGramDist {C r : ℕ} (M : Matrix (Fin C) (Fin r) ℝ)
    (T : Matrix (Fin C) (Fin C) ℝ) : ℝ :=
  let G := M * Mᵀ
  frobeniusNorm ((frobeniusNorm G)⁻¹ • G - T)

/-- Weight NC2 Simplex ETF metric (`camera_ready.tex:970-971`). -/
noncomputable def nc2ETF {C d : ℕ} (W : Matrix (Fin C) (Fin d) ℝ) : ℝ :=
  normalizedGramDist W (simplexETF C)

/-- Weight NC2 Orthogonal Frame metric (`camera_ready.tex:976-977`). -/
noncomputable def nc2OF {C d : ℕ} (W : Matrix (Fin C) (Fin d) ℝ) : ℝ :=
  normalizedGramDist W (orthogonalFrame C)

/-- Re-centered class-mean matrix `H̃ = [h̄_1 - h̄_G ... h̄_C - h̄_G]`
(`camera_ready.tex:984`). -/
noncomputable def centeredClassMeanMatrix {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    Matrix (Fin d) (Fin C) ℝ :=
  Matrix.of fun r c ↦ classMean H c r - globalMean H r

/-- Feature NC2 Simplex ETF metric (`camera_ready.tex:981-982`). -/
noncomputable def nc2FeatETF {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : ℝ :=
  let Ht := centeredClassMeanMatrix H
  normalizedGramDist Htᵀ (simplexETF C)

/-- Feature NC2 Orthogonal Frame metric (`camera_ready.tex:987-988`). -/
noncomputable def nc2FeatOF {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : ℝ :=
  let Hb := classMeanMatrix H
  normalizedGramDist Hbᵀ (orthogonalFrame C)

/-- Generic NC3 weight-feature alignment metric (`camera_ready.tex:993, 997`). -/
noncomputable def nc3 {C d n : ℕ} (W : Matrix (Fin C) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : ℝ :=
  let Hb := classMeanMatrix H
  frobeniusNorm ((frobeniusNorm W)⁻¹ • W - (frobeniusNorm Hb)⁻¹ • Hbᵀ)

/-- NC3 Simplex ETF alignment metric (`camera_ready.tex:1001, 1005`). -/
noncomputable def nc3ETF {C d n : ℕ} (W : Matrix (Fin C) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : ℝ :=
  let P := W * centeredClassMeanMatrix H
  frobeniusNorm ((frobeniusNorm P)⁻¹ • P - simplexETF C)

/-- NC3 Orthogonal Frame alignment metric (`camera_ready.tex:1009, 1013`). -/
noncomputable def nc3OF {C d n : ℕ} (W : Matrix (Fin C) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : ℝ :=
  let P := W * classMeanMatrix H
  frobeniusNorm ((frobeniusNorm P)⁻¹ • P - orthogonalFrame C)

/-! ### 3. gUFM Risk, Convex Relaxation, Collapse, and Non-Degeneracy -/

/-- Single-graph (`K = 1`) gUFM empirical risk (`camera_ready.tex:1032`):
`R(W_2, H) = (1/(2N)) ‖W_2 H Â - Y‖_F^2 + (λ_H/2) ‖H‖_F^2 + (λ_{W_2}/2) ‖W_2‖_F^2`. -/
noncomputable def gufmRisk {d C n : ℕ}
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (lamH lamW2 : ℝ)
    (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : ℝ :=
  (2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq (W2 * H * Ahat - targetMatrix C n) +
    (lamH / 2) * frobeniusSq H + (lamW2 / 2) * frobeniusSq W2

theorem gufmRisk_def {d C n : ℕ}
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (lamH lamW2 : ℝ)
    (W2 : Matrix (Fin C) (Fin d) ℝ) (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    gufmRisk Ahat lamH lamW2 W2 H =
      (2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq (W2 * H * Ahat - targetMatrix C n) +
        (lamH / 2) * frobeniusSq H + (lamW2 / 2) * frobeniusSq W2 := by
  unfold gufmRisk; rfl

/-- Multi-graph (`K` graphs) gUFM empirical risk (`camera_ready.tex:487-488`). -/
noncomputable def gufmMultiRisk {K d C n : ℕ}
    (As : Fin K → Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ)
    (lamH : Fin K → ℝ) (lamW2 : ℝ) (W2 : Matrix (Fin C) (Fin d) ℝ)
    (Hs : Fin K → Matrix (Fin d) (Fin C × Fin n) ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K,
    ((2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq (W2 * Hs k * As k - targetMatrix C n) +
      (lamH k / 2) * frobeniusSq (Hs k)) + (lamW2 / 2) * frobeniusSq W2

/-- Convex nuclear-norm gUFM objective (`camera_ready.tex:1095`):
`R(Z) = (1/(2N)) ‖Z Â - Y‖_F^2 + λ_Z ‖Z‖_*`. -/
noncomputable def gufmConvexRisk {C n : ℕ}
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (lamZ : ℝ)
    (Z : Matrix (Fin C) (Fin C × Fin n) ℝ) : ℝ :=
  (2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq (Z * Ahat - targetMatrix C n) +
    lamZ * Matrix.nuclearNorm Z

theorem gufmConvexRisk_def {C n : ℕ}
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) (lamZ : ℝ)
    (Z : Matrix (Fin C) (Fin C × Fin n) ℝ) :
    gufmConvexRisk Ahat lamZ Z =
      (2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq (Z * Ahat - targetMatrix C n) +
        lamZ * Matrix.nuclearNorm Z := by
  unfold gufmConvexRisk; rfl

/-- Exact feature collapse (`camera_ready.tex:499-500`): `h_{c, i} = h_{c, j}` for all
`c, i, j`. -/
def IsCollapsed {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) : Prop :=
  ∀ c : Fin C, ∀ i j : Fin n, hCol H c i = hCol H c j

theorem isCollapsed_iff_exists_blockExpand {d C n : ℕ} [NeZero n]
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    IsCollapsed H ↔ ∃ Hbar : Matrix (Fin d) (Fin C) ℝ, H = blockExpand Hbar := by
  constructor
  · intro h
    refine ⟨classMeanMatrix H, ?_⟩
    ext r ⟨c, i⟩
    simp only [blockExpand_apply, classMeanMatrix_apply, classMean_apply]
    have hi : ∑ j : Fin n, H r (c, j) = (n : ℝ) * H r (c, i) := by
      have hcol : ∀ j : Fin n, H r (c, j) = H r (c, i) := fun j ↦ congrFun (h c j i) r
      simp [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [hi, inv_mul_cancel_left₀ hn0]
  · rintro ⟨Hbar, rfl⟩ c i j
    ext r
    simp

theorem isCollapsed_iff_mul_blockAvgProj {d C : ℕ} {n : ℕ} (hn : 0 < n)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    IsCollapsed H ↔ H * blockAvgProj C n = H := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [mul_blockAvgProj_eq_blockExpand_classMeanMatrix H, isCollapsed_iff_exists_blockExpand]
  constructor
  · rintro ⟨Hbar, rfl⟩
    ext r ⟨c, i⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [classMeanMatrix_apply, classMean_apply, hn0]
  · intro h
    exact ⟨classMeanMatrix H, h.symm⟩

theorem isCollapsed_iff_sigmaW_eq_zero {d C n : ℕ} (hC : 0 < C) (hn : 0 < n)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    IsCollapsed H ↔ sigmaW H = 0 := by
  have hCN0 : ((C * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hC hn).ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · intro h
    unfold sigmaW
    rw [Finset.sum_eq_zero]
    · simp
    · intro c _
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmean : classMean H c = hCol H c i := by
        ext r
        have hcol : ∀ j : Fin n, H r (c, j) = H r (c, i) := fun j ↦ congrFun (h c j i) r
        simp [classMean_apply, hcol, hn0]
      simp [hmean]
  · intro h
    have hdiag : ∀ r : Fin d, sigmaW H r r = 0 := fun r ↦ by rw [h]; rfl
    intro c i j
    have hdiff0 : ∀ c' k, hCol H c' k - classMean H c' = 0 := by
      intro c' k
      ext r
      have hr := hdiag r
      simp only [sigmaW, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, inv_eq_zero, mul_eq_zero, hCN0, false_or] at hr
      have hc' := Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _) |>.mp hr c' (Finset.mem_univ c')
      have hk := Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ mul_self_nonneg _) |>.mp
        hc' k (Finset.mem_univ k)
      exact mul_self_eq_zero.mp hk
    have hi := sub_eq_zero.mp (hdiff0 c i)
    have hj := sub_eq_zero.mp (hdiff0 c j)
    exact hi.trans hj.symm

theorem isCollapsed_mul_left {d d' C n : ℕ} (W : Matrix (Fin d') (Fin d) ℝ)
    {H : Matrix (Fin d) (Fin C × Fin n) ℝ} (hH : IsCollapsed H) :
    IsCollapsed (W * H) := by
  intro c i j
  ext r
  simp only [hCol_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congrFun (hH c i j) k
  simp only [hCol_apply] at hk
  rw [hk]

/-- Non-degeneracy of a gUFM product `Z = W_2 * H ∈ ℝ^{C × N}` (`camera_ready.tex:528` footnote):
`Z` has full row rank `C`. -/
def IsFullRankProduct {C n : ℕ} (Z : Matrix (Fin C) (Fin C × Fin n) ℝ) : Prop :=
  Z.rank = C

theorem isFullRankProduct_iff_linearIndependent_rows {C n : ℕ}
    (Z : Matrix (Fin C) (Fin C × Fin n) ℝ) :
    IsFullRankProduct Z ↔ LinearIndependent ℝ (fun c : Fin C ↦ Z c) := by
  unfold IsFullRankProduct
  rw [Matrix.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, eq_comm]
  simp [Set.finrank, Matrix.row]
  rfl

/-- Exact recovery condition `|√a - √b| > √C` (`camera_ready.tex:330`). -/
def ExactRecoveryRegime (C : ℕ) (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ Real.sqrt C < |Real.sqrt a - Real.sqrt b|

theorem exactRecoveryRegime_def (C : ℕ) (a b : ℝ) :
    ExactRecoveryRegime C a b ↔ 0 ≤ a ∧ 0 ≤ b ∧ Real.sqrt C < |Real.sqrt a - Real.sqrt b| := by
  unfold ExactRecoveryRegime; rfl

/-! ### 4. Definitional API Lemmas -/

theorem normalizedLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    normalizedLaplacian G =
      1 - Matrix.diagonal (fun v ↦ (Real.sqrt (G.degree v : ℝ))⁻¹) * G.adjMatrix ℝ *
        Matrix.diagonal (fun v ↦ (Real.sqrt (G.degree v : ℝ))⁻¹) := by
  unfold normalizedLaplacian; rfl

theorem betheHessian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) :
    betheHessian G r =
      (r ^ 2 - 1) • (1 : Matrix V V ℝ) - r • G.adjMatrix ℝ +
        Matrix.diagonal (fun v ↦ (G.degree v : ℝ)) := by
  unfold betheHessian; rfl

theorem projectedPowerStep_def {V : Type*} [Fintype V]
    (Btilde : Matrix V V ℝ) (v x : V → ℝ) :
    projectedPowerStep Btilde v x =
      let perp := x - (x ⬝ᵥ v) • v
      Btilde *ᵥ ((Real.sqrt (perp ⬝ᵥ perp))⁻¹ • perp) := by
  unfold projectedPowerStep; rfl

theorem gnnPreActF_def {V : Type*} [Fintype V] {d d' : ℕ}
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ) (H : Matrix (Fin d) V ℝ) (Ahat : Matrix V V ℝ) :
    gnnPreActF W1 W2 H Ahat = W1 * H + W2 * H * Ahat := by
  unfold gnnPreActF; rfl

theorem gnnLayerF_def {V : Type*} [Fintype V] {d d' : ℕ} (σ : ℝ → ℝ)
    (W1 W2 : Matrix (Fin d') (Fin d) ℝ) (H : Matrix (Fin d) V ℝ) (Ahat : Matrix V V ℝ) :
    gnnLayerF σ W1 W2 H Ahat = (gnnPreActF W1 W2 H Ahat).map σ := by
  unfold gnnLayerF; rfl

theorem gnnLayerF'_def {V : Type*} [Fintype V] {d d' : ℕ} (σ : ℝ → ℝ)
    (W2 : Matrix (Fin d') (Fin d) ℝ) (H : Matrix (Fin d) V ℝ) (Ahat : Matrix V V ℝ) :
    gnnLayerF' σ W2 H Ahat = (W2 * H * Ahat).map σ := by
  unfold gnnLayerF'; rfl

theorem permInvariantMSE_def {C n : ℕ} (Z : Matrix (Fin C) (Fin C × Fin n) ℝ) :
    permInvariantMSE Z =
      Finset.univ.inf' Finset.univ_nonempty fun π : Equiv.Perm (Fin C) ↦
        (2 * ((C * n : ℕ) : ℝ))⁻¹ *
          frobeniusSq (Z - Matrix.of fun c v ↦ targetMatrix C n (π c) v) := by
  unfold permInvariantMSE; rfl

theorem overlap_def {C n : ℕ} (yhat y : Fin C × Fin n → Fin C) :
    overlap yhat y =
      Finset.univ.sup' Finset.univ_nonempty fun π : Equiv.Perm (Fin C) ↦
        ((∑ v : Fin C × Fin n, if yhat v = π (y v) then (1 : ℝ) else 0) /
          ((C * n : ℕ) : ℝ) - (C : ℝ)⁻¹) / (1 - (C : ℝ)⁻¹) := by
  unfold overlap; rfl

theorem classMean_def {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) (c : Fin C) :
    classMean H c = (n : ℝ)⁻¹ • ∑ i : Fin n, hCol H c i := by
  unfold classMean; rfl

theorem globalMean_def {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    globalMean H = ((C * n : ℕ) : ℝ)⁻¹ • ∑ c : Fin C, ∑ i : Fin n, hCol H c i := by
  unfold globalMean; rfl

theorem sigmaW_def {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    sigmaW H =
      ((C * n : ℕ) : ℝ)⁻¹ •
        ∑ c : Fin C, ∑ i : Fin n, Matrix.vecMulVec (hCol H c i - classMean H c)
          (hCol H c i - classMean H c) := by
  unfold sigmaW; rfl

theorem sigmaB_def {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    sigmaB H =
      (C : ℝ)⁻¹ •
        ∑ c : Fin C, Matrix.vecMulVec (classMean H c - globalMean H)
          (classMean H c - globalMean H) := by
  unfold sigmaB; rfl

theorem tildeSigmaB_def {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    tildeSigmaB H = (C : ℝ)⁻¹ • ∑ c : Fin C, Matrix.vecMulVec (classMean H c) (classMean H c) := by
  unfold tildeSigmaB; rfl

theorem tildeSigmaT_def {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    tildeSigmaT H =
      ((C * n : ℕ) : ℝ)⁻¹ •
        ∑ c : Fin C, ∑ i : Fin n, Matrix.vecMulVec (hCol H c i) (hCol H c i) := by
  unfold tildeSigmaT; rfl

theorem sigmaG_def {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    sigmaG H = Matrix.vecMulVec (globalMean H) (globalMean H) := by
  unfold sigmaG; rfl

theorem nc1_def {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    nc1 H = (C : ℝ)⁻¹ * (sigmaW H * (sigmaB H).covariancePseudoInverse).trace := by
  unfold nc1; rfl

theorem nc1Tilde_def {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    nc1Tilde H = (sigmaW H).trace / (sigmaB H).trace := by
  unfold nc1Tilde; rfl

theorem snrNC1_def {d C n : ℕ} (W1 : Matrix (Fin C) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    snrNC1 W1 H =
      frobeniusNorm (W1 * blockExpand (n := n) (classMeanMatrix H)) /
        frobeniusNorm (W1 * (H - blockExpand (n := n) (classMeanMatrix H))) := by
  unfold snrNC1; rfl

theorem snrNC1Agg_def {d C n : ℕ} (W2 : Matrix (Fin C) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ)
    (Ahat : Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ) :
    snrNC1Agg W2 H Ahat =
      frobeniusNorm (W2 * blockExpand (n := n) (classMeanMatrix (H * Ahat))) /
        frobeniusNorm (W2 * (H * Ahat - blockExpand (n := n) (classMeanMatrix (H * Ahat)))) := by
  unfold snrNC1Agg; rfl

theorem simplexETF_def (C : ℕ) :
    simplexETF C =
      (Real.sqrt (C - 1 : ℝ))⁻¹ •
        ((1 : Matrix (Fin C) (Fin C) ℝ) - Matrix.of fun _ _ ↦ (C : ℝ)⁻¹) := by
  unfold simplexETF; rfl

theorem orthogonalFrame_def (C : ℕ) :
    orthogonalFrame C = (Real.sqrt C)⁻¹ • (1 : Matrix (Fin C) (Fin C) ℝ) := by
  unfold orthogonalFrame; rfl

theorem normalizedGramDist_def {C r : ℕ} (M : Matrix (Fin C) (Fin r) ℝ)
    (T : Matrix (Fin C) (Fin C) ℝ) :
    normalizedGramDist M T =
      frobeniusNorm ((frobeniusNorm (M * Mᵀ))⁻¹ • (M * Mᵀ) - T) := by
  unfold normalizedGramDist; rfl

theorem nc2ETF_def {C d : ℕ} (W : Matrix (Fin C) (Fin d) ℝ) :
    nc2ETF W = normalizedGramDist W (simplexETF C) := by
  unfold nc2ETF; rfl

theorem nc2OF_def {C d : ℕ} (W : Matrix (Fin C) (Fin d) ℝ) :
    nc2OF W = normalizedGramDist W (orthogonalFrame C) := by
  unfold nc2OF; rfl

theorem centeredClassMeanMatrix_apply {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ)
    (r : Fin d) (c : Fin C) :
    centeredClassMeanMatrix H r c = classMean H c r - globalMean H r := by
  unfold centeredClassMeanMatrix; rfl

theorem nc2FeatETF_def {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    nc2FeatETF H = normalizedGramDist (centeredClassMeanMatrix H)ᵀ (simplexETF C) := by
  unfold nc2FeatETF; rfl

theorem nc2FeatOF_def {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    nc2FeatOF H = normalizedGramDist (classMeanMatrix H)ᵀ (orthogonalFrame C) := by
  unfold nc2FeatOF; rfl

theorem nc3_def {C d n : ℕ} (W : Matrix (Fin C) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    nc3 W H =
      frobeniusNorm ((frobeniusNorm W)⁻¹ • W -
        (frobeniusNorm (classMeanMatrix H))⁻¹ • (classMeanMatrix H)ᵀ) := by
  unfold nc3; rfl

theorem nc3ETF_def {C d n : ℕ} (W : Matrix (Fin C) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    nc3ETF W H =
      frobeniusNorm ((frobeniusNorm (W * centeredClassMeanMatrix H))⁻¹ •
        (W * centeredClassMeanMatrix H) - simplexETF C) := by
  unfold nc3ETF; rfl

theorem nc3OF_def {C d n : ℕ} (W : Matrix (Fin C) (Fin d) ℝ)
    (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    nc3OF W H =
      frobeniusNorm ((frobeniusNorm (W * classMeanMatrix H))⁻¹ •
        (W * classMeanMatrix H) - orthogonalFrame C) := by
  unfold nc3OF; rfl

theorem gufmMultiRisk_def {K d C n : ℕ}
    (As : Fin K → Matrix (Fin C × Fin n) (Fin C × Fin n) ℝ)
    (lamH : Fin K → ℝ) (lamW2 : ℝ) (W2 : Matrix (Fin C) (Fin d) ℝ)
    (Hs : Fin K → Matrix (Fin d) (Fin C × Fin n) ℝ) :
    gufmMultiRisk As lamH lamW2 W2 Hs =
      (K : ℝ)⁻¹ * ∑ k : Fin K,
        ((2 * ((C * n : ℕ) : ℝ))⁻¹ * frobeniusSq (W2 * Hs k * As k - targetMatrix C n) +
          (lamH k / 2) * frobeniusSq (Hs k)) + (lamW2 / 2) * frobeniusSq W2 := by
  unfold gufmMultiRisk; rfl

theorem isCollapsed_def {d C n : ℕ} (H : Matrix (Fin d) (Fin C × Fin n) ℝ) :
    IsCollapsed H ↔ ∀ c : Fin C, ∀ i j : Fin n, hCol H c i = hCol H c j := by
  unfold IsCollapsed; rfl

theorem isFullRankProduct_def {C n : ℕ} (Z : Matrix (Fin C) (Fin C × Fin n) ℝ) :
    IsFullRankProduct Z ↔ Z.rank = C := by
  unfold IsFullRankProduct; rfl

end Papers.arxiv_2307_01951
