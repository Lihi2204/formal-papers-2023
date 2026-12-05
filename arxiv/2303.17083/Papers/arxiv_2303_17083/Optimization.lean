module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Tadashi Wadayama and Ayano Nakai-Kasai, "Stochastic
Dynamics of Noisy Average Consensus: Analysis and Optimization",
arXiv:2303.17083 (2023-03-29), https://arxiv.org/abs/2303.17083.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2303_17083/README.md. -/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Matrix.Normed

/-!
# Optimization Problems, Penalty Functions, and Feasibility Rounding Algorithms

This module formalizes Section 5 ("Minimization of mean squared error") of Tadashi Wadayama and
Ayano Nakai-Kasai, *Stochastic Dynamics of Noisy Average Consensus: Analysis and Optimization*
(`arXiv:2303.17083v1`), on finite simple graphs `G : SimpleGraph (Fin n)` and real matrices
`L : Matrix (Fin n) (Fin n) ℝ`:

1. **Feasibility predicates for Optimization Problems A and B**:
   - `IsFeasibleOptA`: symmetry `L = Lᵀ`, row-sum condition `L *ᵥ 1 = 0`,
     degree-sequence proximity `‖WithLp.toLp 2 (L.diag - d)‖ < θ`, and off-diagonal sparsity
     `∀ i j, i ≠ j → ¬ G.Adj i j → L i j = 0`.
   - `IsFeasibleOptB`: symmetry `L = Lᵀ`, row-sum condition `L *ᵥ 1 = 0`,
     diagonal-sum proximity `|∑ i, L i i - D| < θ`, and off-diagonal sparsity
     `∀ i j, i ≠ j → ¬ G.Adj i j → L i j = 0`.
   - Unweighted Laplacian feasibility witnesses `lapMatrix_isFeasibleOptA` and
     `lapMatrix_isFeasibleOptB`.
2. **Non-edge mask matrix and penalty functions**:
   - `nonEdgeMask`: symmetric `{0, 1}` mask supported on off-diagonal non-edges
     `i ≠ j ∧ ¬ G.Adj i j`, with Hadamard zero-pattern equivalence
     `hadamard_nonEdgeMask_eq_zero_iff`.
   - `penaltyOptA` and `penaltyOptB`: Frobenius- and $\ell_2$-norm
     penalty terms $P_A(\bm{L})$ and $P_B(\bm{L})$, nonnegativity, exact zero characterizations
     when $\rho_1, \rho_2, \rho_3, \rho_4 > 0$, and penalty-to-feasibility transfer.
3. **Mini-batch DU-EM loss and training loop (Algorithm 1)**:
   - `duEmLoss`: mini-batch empirical MSE objective plus penalty $P(\bm{L})$, and
     nonnegativity under `penaltyOptA` and `penaltyOptB`.
   - `duEmIterates`, `duEmOptimizeOptA`, `duEmOptimizeOptB`: gradient-descent training loop
     followed by feasibility rounding and conditional feasibility guarantees.
4. **Feasibility rounding algorithms (Algorithms 2 and 3)**:
   - `roundOptA` and `roundOptB`: symmetrization, support projection onto
     `G`, and diagonal row-sum correction `A - Matrix.diagonal (A *ᵥ 1)`.
   - Exact symmetry, kernel annihilation `L_out *ᵥ 1 = 0`, off-diagonal sparsity, exact diagonal
     residual formula, conditional feasibility (`roundOptA_isFeasibleOptA`,
     `roundOptB_isFeasibleOptB`), equality `roundOptB G L_in = roundOptA G L_in d`,
     weighted out-Laplacian identification (`roundOptA_eq_outLaplacian`,
     `roundOptB_eq_outLaplacian`), fixed-point/idempotence on feasible matrices, and a
     concrete asymmetric noisy `Fin 3` path witness.

## Main declarations

- `IsFeasibleOptA`, `IsFeasibleOptA.isSymm`,
  `IsFeasibleOptA.mulVec_one`, `IsFeasibleOptA.norm_diag_sub_lt`,
  `IsFeasibleOptA.apply_of_not_adj`, `lapMatrix_isFeasibleOptA`
- `IsFeasibleOptB`, `IsFeasibleOptB.isSymm`,
  `IsFeasibleOptB.mulVec_one`, `IsFeasibleOptB.abs_sum_diag_sub_lt`,
  `IsFeasibleOptB.apply_of_not_adj`, `lapMatrix_isFeasibleOptB`
- `nonEdgeMask`, `isSymm_nonEdgeMask`,
  `hadamard_nonEdgeMask_eq_zero_iff`
- `penaltyOptA`, `penaltyOptA_nonneg`,
  `penaltyOptA_eq_zero_iff`, `isFeasibleOptA_of_penaltyOptA_eq_zero`,
  `norm_diag_sub_lt_of_penaltyOptA_lt`
- `penaltyOptB`, `penaltyOptB_nonneg`,
  `penaltyOptB_eq_zero_iff`, `isFeasibleOptB_of_penaltyOptB_eq_zero`,
  `abs_sum_diag_sub_lt_of_penaltyOptB_lt`
- `duEmLoss`, `duEmLoss_nonneg`, `duEmLoss_penaltyOptA_nonneg`,
  `duEmLoss_penaltyOptB_nonneg`, `duEmIterates`, `duEmOptimizeOptA`, `duEmOptimizeOptB`,
  `duEmOptimizeOptA_isFeasibleOptA`, `duEmOptimizeOptB_isFeasibleOptB`
- `roundOptA`, `roundOptA_isSymm`, `roundOptA_mulVec_one`,
  `roundOptA_apply_of_not_adj`, `roundOptA_diag_sub_eq`,
  `roundOptA_isFeasibleOptA`, `roundOptA_eq_outLaplacian`,
  `roundOptA_eq_self_of_isFeasibleOptA`
- `roundOptB`, `roundOptB_eq_roundOptA`,
  `roundOptB_isSymm`, `roundOptB_mulVec_one`,
  `roundOptB_apply_of_not_adj`, `roundOptB_isFeasibleOptB`,
  `roundOptB_eq_outLaplacian`, `roundOptB_eq_self_of_isFeasibleOptB`,
  `roundOptA_path3_witness`

## Source correspondence

Corresponds to `arXiv.tex`, `\label{sec:DU}` (Section 5):
- Optimization problem A: `IsFeasibleOptA`, `lapMatrix_isFeasibleOptA`.
- Optimization problem B: `IsFeasibleOptB`,
  `lapMatrix_isFeasibleOptB`.
- Mask matrix and penalty functions $P_A(\bm{L}), P_B(\bm{L})$: `nonEdgeMask`,
  `penaltyOptA`, `penaltyOptB`.
- Mini-batch DU-EM loss function $E_{\mathcal{M}}(\bm{L})$ and Algorithm 1:
  `duEmLoss`, `duEmIterates`, `duEmOptimizeOptA`, `duEmOptimizeOptB`.
- Rounding algorithms:
  `roundOptA`, `roundOptA_isFeasibleOptA`, `roundOptB`,
  `roundOptB_isFeasibleOptB`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17083

open SimpleGraph
open scoped Matrix

/-! ### 1. Feasibility Predicates for Optimization Problems A and B -/

section Feasibility

/-- Feasibility predicate for Optimization Problem A on a finite simple graph
`G : SimpleGraph (Fin n)` with target degree sequence `d : Fin n → ℝ` and tolerance `θ : ℝ`:
`L` is symmetric (`L = Lᵀ`), annihilates the all-ones vector (`L *ᵥ 1 = 0`), satisfies the
Euclidean degree-proximity bound `‖WithLp.toLp 2 (L.diag - d)‖ < θ`, and vanishes on
off-diagonal non-edges (`i ≠ j → ¬ G.Adj i j → L i j = 0`).

Since `G` is loopless (`¬ G.Adj i i`) while the diagonal entries `L i i` are governed by the
degree-sequence constraint, the non-edge sparsity condition applies to distinct non-adjacent pairs
`i ≠ j` with `¬ G.Adj i j`, matching Algorithm 2. -/
def IsFeasibleOptA {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℝ) (θ : ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L = Lᵀ ∧ L *ᵥ 1 = 0 ∧ ‖WithLp.toLp 2 (L.diag - d)‖ < θ ∧
    ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → L i j = 0

/-- Definitional unfolding of `SimpleGraph.IsFeasibleOptA`. -/
theorem isFeasibleOptA_def {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℝ) (θ : ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    IsFeasibleOptA G d θ L =
      (L = Lᵀ ∧ L *ᵥ 1 = 0 ∧ ‖WithLp.toLp 2 (L.diag - d)‖ < θ ∧
        ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → L i j = 0) :=
  rfl

/-- Characterization of `SimpleGraph.IsFeasibleOptA` as a conjunction of its four constraints. -/
@[simp, grind =]
theorem isFeasibleOptA_iff {n : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℝ) (θ : ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    IsFeasibleOptA G d θ L ↔
      L = Lᵀ ∧ L *ᵥ 1 = 0 ∧ ‖WithLp.toLp 2 (L.diag - d)‖ < θ ∧
        ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → L i j = 0 :=
  Iff.rfl

/-- A matrix feasible for Optimization Problem A is symmetric (`L.IsSymm`). -/
theorem IsFeasibleOptA.isSymm {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℝ} {θ : ℝ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsFeasibleOptA G d θ L) : L.IsSymm :=
  hL.1.symm

/-- A matrix feasible for Optimization Problem A annihilates the all-ones vector. -/
theorem IsFeasibleOptA.mulVec_one {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℝ} {θ : ℝ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsFeasibleOptA G d θ L) : L *ᵥ 1 = 0 :=
  hL.2.1

/-- A matrix feasible for Optimization Problem A satisfies `‖WithLp.toLp 2 (L.diag - d)‖ < θ`. -/
theorem IsFeasibleOptA.norm_diag_sub_lt {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℝ}
    {θ : ℝ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsFeasibleOptA G d θ L) :
    ‖WithLp.toLp 2 (L.diag - d)‖ < θ :=
  hL.2.2.1

/-- A matrix feasible for Optimization Problem A vanishes on off-diagonal non-edges. -/
theorem IsFeasibleOptA.apply_of_not_adj {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℝ}
    {θ : ℝ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsFeasibleOptA G d θ L) {i j : Fin n}
    (hne : i ≠ j) (hadj : ¬ G.Adj i j) : L i j = 0 :=
  hL.2.2.2 i j hne hadj

/-- Feasibility predicate for Optimization Problem B on a finite simple graph
`G : SimpleGraph (Fin n)` with target diagonal sum `D : ℝ` and tolerance `θ : ℝ`:
`L` is symmetric (`L = Lᵀ`), annihilates the all-ones vector (`L *ᵥ 1 = 0`), satisfies the
diagonal-sum proximity bound `|∑ i, L i i - D| < θ`, and vanishes on off-diagonal non-edges
(`i ≠ j → ¬ G.Adj i j → L i j = 0`). -/
def IsFeasibleOptB {n : ℕ} (G : SimpleGraph (Fin n)) (D θ : ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L = Lᵀ ∧ L *ᵥ 1 = 0 ∧ |∑ i : Fin n, L i i - D| < θ ∧
    ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → L i j = 0

/-- Definitional unfolding of `SimpleGraph.IsFeasibleOptB`. -/
theorem isFeasibleOptB_def {n : ℕ} (G : SimpleGraph (Fin n)) (D θ : ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    IsFeasibleOptB G D θ L =
      (L = Lᵀ ∧ L *ᵥ 1 = 0 ∧ |∑ i : Fin n, L i i - D| < θ ∧
        ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → L i j = 0) :=
  rfl

/-- Characterization of `SimpleGraph.IsFeasibleOptB` as a conjunction of its four constraints. -/
@[simp, grind =]
theorem isFeasibleOptB_iff {n : ℕ} (G : SimpleGraph (Fin n)) (D θ : ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    IsFeasibleOptB G D θ L ↔
      L = Lᵀ ∧ L *ᵥ 1 = 0 ∧ |∑ i : Fin n, L i i - D| < θ ∧
        ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → L i j = 0 :=
  Iff.rfl

/-- A matrix feasible for Optimization Problem B is symmetric (`L.IsSymm`). -/
theorem IsFeasibleOptB.isSymm {n : ℕ} {G : SimpleGraph (Fin n)} {D θ : ℝ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsFeasibleOptB G D θ L) : L.IsSymm :=
  hL.1.symm

/-- A matrix feasible for Optimization Problem B annihilates the all-ones vector. -/
theorem IsFeasibleOptB.mulVec_one {n : ℕ} {G : SimpleGraph (Fin n)} {D θ : ℝ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsFeasibleOptB G D θ L) : L *ᵥ 1 = 0 :=
  hL.2.1

/-- A matrix feasible for Optimization Problem B satisfies `|∑ i, L i i - D| < θ`. -/
theorem IsFeasibleOptB.abs_sum_diag_sub_lt {n : ℕ} {G : SimpleGraph (Fin n)} {D θ : ℝ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsFeasibleOptB G D θ L) :
    |∑ i : Fin n, L i i - D| < θ :=
  hL.2.2.1

/-- A matrix feasible for Optimization Problem B vanishes on off-diagonal non-edges. -/
theorem IsFeasibleOptB.apply_of_not_adj {n : ℕ} {G : SimpleGraph (Fin n)} {D θ : ℝ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsFeasibleOptB G D θ L) {i j : Fin n}
    (hne : i ≠ j) (hadj : ¬ G.Adj i j) : L i j = 0 :=
  hL.2.2.2 i j hne hadj

/-- The unweighted graph Laplacian `G.lapMatrix ℝ` is feasible for Optimization Problem A with the
combinatorial degree sequence `fun i ↦ (G.degree i : ℝ)` for every `0 < θ`. -/
theorem lapMatrix_isFeasibleOptA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {θ : ℝ} (hθ : 0 < θ) :
    IsFeasibleOptA G (fun i ↦ (G.degree i : ℝ)) θ (G.lapMatrix ℝ) := by
  refine ⟨(G.isSymm_lapMatrix ℝ).symm, G.lapMatrix_mulVec_one_eq_zero ℝ, ?_, ?_⟩
  · have hdiag : (G.lapMatrix ℝ).diag - (fun i ↦ (G.degree i : ℝ)) = 0 := by
      ext i
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
    simpa [hdiag] using hθ
  · intro i j hne hadj
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hne, hadj]

/-- The unweighted graph Laplacian `G.lapMatrix ℝ` is feasible for Optimization Problem B with
target diagonal sum `∑ i, (G.degree i : ℝ)` for every `0 < θ`. -/
theorem lapMatrix_isFeasibleOptB {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {θ : ℝ} (hθ : 0 < θ) :
    IsFeasibleOptB G (∑ i : Fin n, (G.degree i : ℝ)) θ (G.lapMatrix ℝ) := by
  refine ⟨(G.isSymm_lapMatrix ℝ).symm, G.lapMatrix_mulVec_one_eq_zero ℝ, ?_, ?_⟩
  · have hsum : ∑ i : Fin n, G.lapMatrix ℝ i i = ∑ i : Fin n, (G.degree i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
    simpa [hsum] using hθ
  · intro i j hne hadj
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hne, hadj]

end Feasibility

/-! ### 2. Non-Edge Mask Matrix and Penalty Functions -/

section MaskAndPenalty

/-- The off-diagonal non-edge mask matrix `M` of `G : SimpleGraph (Fin n)`, taking value `1` on
distinct non-adjacent pairs `i ≠ j ∧ ¬ G.Adj i j` and `0` elsewhere. -/
def nonEdgeMask {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j ∧ ¬ G.Adj i j then 1 else 0

/-- Definitional unfolding of `SimpleGraph.nonEdgeMask`. -/
theorem nonEdgeMask_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    nonEdgeMask G = Matrix.of fun i j ↦ if i ≠ j ∧ ¬ G.Adj i j then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.nonEdgeMask`. -/
@[simp, grind =]
theorem nonEdgeMask_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    nonEdgeMask G i j = if i ≠ j ∧ ¬ G.Adj i j then 1 else 0 :=
  rfl

/-- On the diagonal, `SimpleGraph.nonEdgeMask` equals `0`. -/
theorem nonEdgeMask_apply_diag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    nonEdgeMask G i i = 0 := by
  simp

/-- On adjacent vertices, `SimpleGraph.nonEdgeMask` equals `0`. -/
theorem nonEdgeMask_apply_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {i j : Fin n} (hadj : G.Adj i j) :
    nonEdgeMask G i j = 0 := by
  simp [hadj]

/-- On distinct non-adjacent vertices, `SimpleGraph.nonEdgeMask` equals `1`. -/
theorem nonEdgeMask_apply_of_ne_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {i j : Fin n} (hne : i ≠ j) (hadj : ¬ G.Adj i j) :
    nonEdgeMask G i j = 1 := by
  simp [hne, hadj]

/-- `SimpleGraph.nonEdgeMask` equals its transpose. -/
@[simp]
theorem transpose_nonEdgeMask {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (nonEdgeMask G)ᵀ = nonEdgeMask G := by
  ext i j
  simp [ne_comm, G.adj_comm]

/-- `SimpleGraph.nonEdgeMask` is a symmetric matrix. -/
theorem isSymm_nonEdgeMask {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (nonEdgeMask G).IsSymm :=
  transpose_nonEdgeMask G

/-- Entrywise evaluation of the Hadamard product `L ⊙ nonEdgeMask G`. -/
theorem hadamard_nonEdgeMask_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (L ⊙ nonEdgeMask G) i j = if i ≠ j ∧ ¬ G.Adj i j then L i j else 0 := by
  rw [Matrix.hadamard_apply, nonEdgeMask_apply]
  split_ifs <;> ring

/-- The Hadamard product `L ⊙ nonEdgeMask G` vanishes if and only if `L` vanishes on all
off-diagonal non-edges of `G`. -/
theorem hadamard_nonEdgeMask_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Matrix (Fin n) (Fin n) ℝ) :
    L ⊙ nonEdgeMask G = 0 ↔ ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → L i j = 0 := by
  refine ⟨fun h i j hne hadj ↦ ?_, fun h ↦ ?_⟩
  · have hij := congrFun₂ h i j
    simpa [hadamard_nonEdgeMask_apply, hne, hadj] using hij
  · ext i j
    rw [hadamard_nonEdgeMask_apply, Matrix.zero_apply]
    split_ifs with hij
    · exact h i j hij.1 hij.2
    · rfl

section Penalties

open scoped Matrix.Norms.Frobenius

/-- Penalty function $P_A(\bm{L})$ for Optimization Problem A:
$P_A(\bm{L}) = \rho_1 \|\bm{L} - \bm{L}^\top\|_F^2 + \rho_2 \|\bm{L}\mathbf{1}\|_2^2 +
\rho_3 \|\mathrm{diag}(\bm{L}) - \bm{d}\|_2^2 + \rho_4 \|\bm{L} \odot \bm{M}\|_F^2$. -/
noncomputable def penaltyOptA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Fin n → ℝ) (ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ρ₁ * ‖L - Lᵀ‖ ^ 2 + ρ₂ * ‖WithLp.toLp 2 (L *ᵥ 1)‖ ^ 2 +
    ρ₃ * ‖WithLp.toLp 2 (L.diag - d)‖ ^ 2 + ρ₄ * ‖L ⊙ nonEdgeMask G‖ ^ 2

/-- Definitional unfolding of `SimpleGraph.penaltyOptA`. -/
theorem penaltyOptA_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Fin n → ℝ) (ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    penaltyOptA G d ρ₁ ρ₂ ρ₃ ρ₄ L =
      ρ₁ * ‖L - Lᵀ‖ ^ 2 + ρ₂ * ‖WithLp.toLp 2 (L *ᵥ 1)‖ ^ 2 +
        ρ₃ * ‖WithLp.toLp 2 (L.diag - d)‖ ^ 2 + ρ₄ * ‖L ⊙ nonEdgeMask G‖ ^ 2 :=
  rfl

/-- Penalty function $P_B(\bm{L})$ for Optimization Problem B:
$P_B(\bm{L}) = \rho_1 \|\bm{L} - \bm{L}^\top\|_F^2 + \rho_2 \|\bm{L}\mathbf{1}\|_2^2 +
\rho_3 (\sum_{i=1}^n L_{ii} - D)^2 + \rho_4 \|\bm{L} \odot \bm{M}\|_F^2$. -/
noncomputable def penaltyOptB {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ρ₁ * ‖L - Lᵀ‖ ^ 2 + ρ₂ * ‖WithLp.toLp 2 (L *ᵥ 1)‖ ^ 2 +
    ρ₃ * (∑ i : Fin n, L i i - D) ^ 2 + ρ₄ * ‖L ⊙ nonEdgeMask G‖ ^ 2

/-- Definitional unfolding of `SimpleGraph.penaltyOptB`. -/
theorem penaltyOptB_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    penaltyOptB G D ρ₁ ρ₂ ρ₃ ρ₄ L =
      ρ₁ * ‖L - Lᵀ‖ ^ 2 + ρ₂ * ‖WithLp.toLp 2 (L *ᵥ 1)‖ ^ 2 +
        ρ₃ * (∑ i : Fin n, L i i - D) ^ 2 + ρ₄ * ‖L ⊙ nonEdgeMask G‖ ^ 2 :=
  rfl

/-- For nonnegative penalty coefficients, `SimpleGraph.penaltyOptA` is nonnegative. -/
theorem penaltyOptA_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Fin n → ℝ) {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ} (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂) (h₃ : 0 ≤ ρ₃) (h₄ : 0 ≤ ρ₄)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ penaltyOptA G d ρ₁ ρ₂ ρ₃ ρ₄ L := by
  rw [penaltyOptA_def]
  positivity

/-- For nonnegative penalty coefficients, `SimpleGraph.penaltyOptB` is nonnegative. -/
theorem penaltyOptB_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℝ) {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ} (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂) (h₃ : 0 ≤ ρ₃) (h₄ : 0 ≤ ρ₄)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ penaltyOptB G D ρ₁ ρ₂ ρ₃ ρ₄ L := by
  rw [penaltyOptB_def]
  positivity

/-- For strictly positive penalty coefficients, `penaltyOptA G d ρ₁ ρ₂ ρ₃ ρ₄ L = 0` holds if and
only if `L` is symmetric, annihilates `1`, has diagonal `d`, and vanishes on off-diagonal
non-edges of `G`. -/
theorem penaltyOptA_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Fin n → ℝ) {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) (h₃ : 0 < ρ₃) (h₄ : 0 < ρ₄)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    penaltyOptA G d ρ₁ ρ₂ ρ₃ ρ₄ L = 0 ↔
      L = Lᵀ ∧ L *ᵥ 1 = 0 ∧ L.diag = d ∧ ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → L i j = 0 := by
  rw [penaltyOptA_def]
  have ht1 : 0 ≤ ρ₁ * ‖L - Lᵀ‖ ^ 2 := by positivity
  have ht2 : 0 ≤ ρ₂ * ‖WithLp.toLp 2 (L *ᵥ 1)‖ ^ 2 := by positivity
  have ht3 : 0 ≤ ρ₃ * ‖WithLp.toLp 2 (L.diag - d)‖ ^ 2 := by positivity
  have ht4 : 0 ≤ ρ₄ * ‖L ⊙ nonEdgeMask G‖ ^ 2 := by positivity
  have hzero :
      ρ₁ * ‖L - Lᵀ‖ ^ 2 + ρ₂ * ‖WithLp.toLp 2 (L *ᵥ 1)‖ ^ 2 +
        ρ₃ * ‖WithLp.toLp 2 (L.diag - d)‖ ^ 2 + ρ₄ * ‖L ⊙ nonEdgeMask G‖ ^ 2 = 0 ↔
          ρ₁ * ‖L - Lᵀ‖ ^ 2 = 0 ∧ ρ₂ * ‖WithLp.toLp 2 (L *ᵥ 1)‖ ^ 2 = 0 ∧
            ρ₃ * ‖WithLp.toLp 2 (L.diag - d)‖ ^ 2 = 0 ∧ ρ₄ * ‖L ⊙ nonEdgeMask G‖ ^ 2 = 0 :=
    ⟨fun h ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
     fun ⟨a, b, c, e⟩ ↦ by linarith⟩
  rw [hzero]
  simp only [mul_eq_zero, h₁.ne', h₂.ne', h₃.ne', h₄.ne', false_or, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    hadamard_nonEdgeMask_eq_zero_iff]
  constructor
  · rintro ⟨hsymm, hrow, hdiag, hmask⟩
    have hrow' : L *ᵥ 1 = 0 := WithLp.toLp_injective 2 hrow
    have hdiag' : L.diag - d = 0 := WithLp.toLp_injective 2 hdiag
    exact ⟨hsymm, hrow', sub_eq_zero.mp hdiag', hmask⟩
  · rintro ⟨hsymm, hrow, hdiag, hmask⟩
    exact ⟨hsymm, congrArg (WithLp.toLp 2) hrow,
      by rw [hdiag, sub_self]; rfl, hmask⟩

/-- For strictly positive penalty coefficients, `penaltyOptB G D ρ₁ ρ₂ ρ₃ ρ₄ L = 0` holds if and
only if `L` is symmetric, annihilates `1`, has diagonal sum `D`, and vanishes on off-diagonal
non-edges of `G`. -/
theorem penaltyOptB_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℝ) {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) (h₃ : 0 < ρ₃) (h₄ : 0 < ρ₄)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    penaltyOptB G D ρ₁ ρ₂ ρ₃ ρ₄ L = 0 ↔
      L = Lᵀ ∧ L *ᵥ 1 = 0 ∧ ∑ i : Fin n, L i i = D ∧
        ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → L i j = 0 := by
  rw [penaltyOptB_def]
  have ht1 : 0 ≤ ρ₁ * ‖L - Lᵀ‖ ^ 2 := by positivity
  have ht2 : 0 ≤ ρ₂ * ‖WithLp.toLp 2 (L *ᵥ 1)‖ ^ 2 := by positivity
  have ht3 : 0 ≤ ρ₃ * (∑ i : Fin n, L i i - D) ^ 2 := by positivity
  have ht4 : 0 ≤ ρ₄ * ‖L ⊙ nonEdgeMask G‖ ^ 2 := by positivity
  have hzero :
      ρ₁ * ‖L - Lᵀ‖ ^ 2 + ρ₂ * ‖WithLp.toLp 2 (L *ᵥ 1)‖ ^ 2 +
        ρ₃ * (∑ i : Fin n, L i i - D) ^ 2 + ρ₄ * ‖L ⊙ nonEdgeMask G‖ ^ 2 = 0 ↔
          ρ₁ * ‖L - Lᵀ‖ ^ 2 = 0 ∧ ρ₂ * ‖WithLp.toLp 2 (L *ᵥ 1)‖ ^ 2 = 0 ∧
            ρ₃ * (∑ i : Fin n, L i i - D) ^ 2 = 0 ∧ ρ₄ * ‖L ⊙ nonEdgeMask G‖ ^ 2 = 0 :=
    ⟨fun h ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
     fun ⟨a, b, c, e⟩ ↦ by linarith⟩
  rw [hzero]
  simp only [mul_eq_zero, h₁.ne', h₂.ne', h₃.ne', h₄.ne', false_or, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    hadamard_nonEdgeMask_eq_zero_iff]
  constructor
  · rintro ⟨hsymm, hrow, hsum, hmask⟩
    exact ⟨hsymm, WithLp.toLp_injective 2 hrow, hsum, hmask⟩
  · rintro ⟨hsymm, hrow, hsum, hmask⟩
    exact ⟨hsymm, congrArg (WithLp.toLp 2) hrow, hsum, hmask⟩

/-- A zero `penaltyOptA` value (with positive coefficients and `0 < θ`) implies `IsFeasibleOptA`. -/
theorem isFeasibleOptA_of_penaltyOptA_eq_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : Fin n → ℝ) {θ ρ₁ ρ₂ ρ₃ ρ₄ : ℝ} (hθ : 0 < θ)
    (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) (h₃ : 0 < ρ₃) (h₄ : 0 < ρ₄)
    {L : Matrix (Fin n) (Fin n) ℝ} (hP : penaltyOptA G d ρ₁ ρ₂ ρ₃ ρ₄ L = 0) :
    IsFeasibleOptA G d θ L := by
  obtain ⟨hsymm, hrow, hdiag, hmask⟩ :=
    (penaltyOptA_eq_zero_iff G d h₁ h₂ h₃ h₄ L).mp hP
  refine ⟨hsymm, hrow, ?_, hmask⟩
  simpa [hdiag] using hθ

/-- A zero `penaltyOptB` value (with positive coefficients and `0 < θ`) implies `IsFeasibleOptB`. -/
theorem isFeasibleOptB_of_penaltyOptB_eq_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (D : ℝ) {θ ρ₁ ρ₂ ρ₃ ρ₄ : ℝ} (hθ : 0 < θ)
    (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) (h₃ : 0 < ρ₃) (h₄ : 0 < ρ₄)
    {L : Matrix (Fin n) (Fin n) ℝ} (hP : penaltyOptB G D ρ₁ ρ₂ ρ₃ ρ₄ L = 0) :
    IsFeasibleOptB G D θ L := by
  obtain ⟨hsymm, hrow, hsum, hmask⟩ :=
    (penaltyOptB_eq_zero_iff G D h₁ h₂ h₃ h₄ L).mp hP
  refine ⟨hsymm, hrow, ?_, hmask⟩
  simpa [hsum] using hθ

/-- A strict penalty bound `penaltyOptA G d ρ₁ ρ₂ ρ₃ ρ₄ L < ρ₃ * θ ^ 2` guarantees the degree
tolerance `‖WithLp.toLp 2 (L.diag - d)‖ < θ`. -/
theorem norm_diag_sub_lt_of_penaltyOptA_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Fin n → ℝ) {θ ρ₁ ρ₂ ρ₃ ρ₄ : ℝ} (hθ : 0 ≤ θ) (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂)
    (h₃ : 0 < ρ₃) (h₄ : 0 ≤ ρ₄) {L : Matrix (Fin n) (Fin n) ℝ}
    (hP : penaltyOptA G d ρ₁ ρ₂ ρ₃ ρ₄ L < ρ₃ * θ ^ 2) :
    ‖WithLp.toLp 2 (L.diag - d)‖ < θ := by
  rw [penaltyOptA_def] at hP
  have ht1 : 0 ≤ ρ₁ * ‖L - Lᵀ‖ ^ 2 := by positivity
  have ht2 : 0 ≤ ρ₂ * ‖WithLp.toLp 2 (L *ᵥ 1)‖ ^ 2 := by positivity
  have ht4 : 0 ≤ ρ₄ * ‖L ⊙ nonEdgeMask G‖ ^ 2 := by positivity
  have hsq : ‖WithLp.toLp 2 (L.diag - d)‖ ^ 2 < θ ^ 2 := by nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) hθ).mp hsq

/-- A strict penalty bound `penaltyOptB G D ρ₁ ρ₂ ρ₃ ρ₄ L < ρ₃ * θ ^ 2` guarantees the diagonal-sum
tolerance `|∑ i, L i i - D| < θ`. -/
theorem abs_sum_diag_sub_lt_of_penaltyOptB_lt {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (D : ℝ) {θ ρ₁ ρ₂ ρ₃ ρ₄ : ℝ} (hθ : 0 ≤ θ) (h₁ : 0 ≤ ρ₁)
    (h₂ : 0 ≤ ρ₂) (h₃ : 0 < ρ₃) (h₄ : 0 ≤ ρ₄) {L : Matrix (Fin n) (Fin n) ℝ}
    (hP : penaltyOptB G D ρ₁ ρ₂ ρ₃ ρ₄ L < ρ₃ * θ ^ 2) :
    |∑ i : Fin n, L i i - D| < θ := by
  rw [penaltyOptB_def] at hP
  have ht1 : 0 ≤ ρ₁ * ‖L - Lᵀ‖ ^ 2 := by positivity
  have ht2 : 0 ≤ ρ₂ * ‖WithLp.toLp 2 (L *ᵥ 1)‖ ^ 2 := by positivity
  have ht4 : 0 ≤ ρ₄ * ‖L ⊙ nonEdgeMask G‖ ^ 2 := by positivity
  have hsq : |∑ i : Fin n, L i i - D| ^ 2 < θ ^ 2 := by
    rw [sq_abs]
    nlinarith
  exact (sq_lt_sq₀ (abs_nonneg _) hθ).mp hsq

end Penalties

end MaskAndPenalty

/-! ### 3. Mini-Batch DU-EM Loss Function -/

section LossFunction

/-- The mini-batch deep-unfolded Euler-Maruyama (DU-EM) loss function
$E_{\mathcal{M}}(\bm{L}) = \frac{1}{K} \sum_{k=1}^K \|\bm{\chi}_k - \gamma_k \mathbf{1}\|_2^2 +
P(\bm{L})$, where `xN k` represents the terminal EM state $\bm{\chi}(\bm{c}_k)$, `c k` is the
initial vector with empirical mean $\gamma_k = \frac{1}{n} \sum_{i=1}^n c_{k,i}$, and `P` is a
penalty function on `L`. -/
noncomputable def duEmLoss {K n : ℕ} (xN c : Fin K → EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ → ℝ) (L : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, ‖xN k - ((n : ℝ)⁻¹ * ∑ i : Fin n, c k i) •
    WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))‖ ^ 2 + P L

/-- Definitional unfolding of `SimpleGraph.duEmLoss`. -/
theorem duEmLoss_def {K n : ℕ} (xN c : Fin K → EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ → ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    duEmLoss xN c P L =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ‖xN k - ((n : ℝ)⁻¹ * ∑ i : Fin n, c k i) •
        WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))‖ ^ 2 + P L :=
  rfl

/-- `SimpleGraph.duEmLoss` is nonnegative whenever `0 ≤ P L`. -/
theorem duEmLoss_nonneg {K n : ℕ} (xN c : Fin K → EuclideanSpace ℝ (Fin n))
    {P : Matrix (Fin n) (Fin n) ℝ → ℝ} {L : Matrix (Fin n) (Fin n) ℝ} (hP : 0 ≤ P L) :
    0 ≤ duEmLoss xN c P L := by
  rw [duEmLoss_def]
  have hsum : 0 ≤ ∑ k : Fin K, ‖xN k - ((n : ℝ)⁻¹ * ∑ i : Fin n, c k i) •
      WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmse : 0 ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖xN k - ((n : ℝ)⁻¹ * ∑ i : Fin n, c k i) •
      WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) hsum
  linarith

/-- For nonnegative penalty weights, `SimpleGraph.duEmLoss` with `penaltyOptA` is nonnegative. -/
theorem duEmLoss_penaltyOptA_nonneg {K n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (xN c : Fin K → EuclideanSpace ℝ (Fin n)) (d : Fin n → ℝ) {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂) (h₃ : 0 ≤ ρ₃) (h₄ : 0 ≤ ρ₄)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ duEmLoss xN c (penaltyOptA G d ρ₁ ρ₂ ρ₃ ρ₄) L :=
  duEmLoss_nonneg xN c (penaltyOptA_nonneg G d h₁ h₂ h₃ h₄ L)

/-- For nonnegative penalty weights, `SimpleGraph.duEmLoss` with `penaltyOptB` is nonnegative. -/
theorem duEmLoss_penaltyOptB_nonneg {K n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (xN c : Fin K → EuclideanSpace ℝ (Fin n)) (D : ℝ) {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h₁ : 0 ≤ ρ₁) (h₂ : 0 ≤ ρ₂) (h₃ : 0 ≤ ρ₃) (h₄ : 0 ≤ ρ₄)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ duEmLoss xN c (penaltyOptB G D ρ₁ ρ₂ ρ₃ ρ₄) L :=
  duEmLoss_nonneg xN c (penaltyOptB_nonneg G D h₁ h₂ h₃ h₄ L)

end LossFunction

/-! ### 4. Feasibility Rounding Algorithms (Algorithms 2 and 3) -/

section Rounding

/-- Feasibility rounding matrix construction for Optimization Problem A (Algorithm 2):
symmetrizes `L_in` into `S := (2 : ℝ)⁻¹ • (L_in + L_inᵀ)`, assigns `d` on the diagonal and `0` on
off-diagonal non-edges to form `A`, and subtracts the row-sum residual `ε := A *ᵥ 1` from the
diagonal (`A - Matrix.diagonal ε`). -/
noncomputable def roundOptA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let S : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (L_in + L_inᵀ)
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i = j then d i else if G.Adj i j then S i j else 0
  let ε : Fin n → ℝ := A *ᵥ 1
  A - Matrix.diagonal ε

/-- Definitional unfolding of `SimpleGraph.roundOptA`. -/
theorem roundOptA_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    roundOptA G L_in d =
      let S : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (L_in + L_inᵀ)
      let A : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j ↦ if i = j then d i else if G.Adj i j then S i j else 0
      A - Matrix.diagonal (A *ᵥ 1) :=
  rfl

/-- Feasibility rounding matrix construction for Optimization Problem B (Algorithm 3):
symmetrizes `L_in` into `S := (2 : ℝ)⁻¹ • (L_in + L_inᵀ)`, zeroes off-diagonal non-edges to form
`A`, and subtracts the row-sum residual `ε := A *ᵥ 1` from the diagonal
(`A - Matrix.diagonal ε`). -/
noncomputable def roundOptB {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let S : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (L_in + L_inᵀ)
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i = j ∨ G.Adj i j then S i j else 0
  let ε : Fin n → ℝ := A *ᵥ 1
  A - Matrix.diagonal ε

/-- Definitional unfolding of `SimpleGraph.roundOptB`. -/
theorem roundOptB_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) :
    roundOptB G L_in =
      let S : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (L_in + L_inᵀ)
      let A : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j ↦ if i = j ∨ G.Adj i j then S i j else 0
      A - Matrix.diagonal (A *ᵥ 1) :=
  rfl

private lemma sum_ite_adj_eq_neighborFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (f : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, if i = j then (0 : ℝ) else if G.Adj i j then f j else 0) =
      ∑ j ∈ G.neighborFinset i, f j := by
  have hterm : ∀ j : Fin n,
      (if i = j then (0 : ℝ) else if G.Adj i j then f j else 0) =
        if G.Adj i j then f j else 0 := fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [G.mem_neighborFinset]

private lemma roundAux_mulVec_one_diag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Matrix (Fin n) (Fin n) ℝ) (diagVal : Fin n → ℝ) (i : Fin n) :
    ((Matrix.of fun r s ↦
        if r = s then diagVal r else if G.Adj r s then S r s else 0) *ᵥ 1) i =
      diagVal i + ∑ j ∈ G.neighborFinset i, S i j := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Pi.one_apply, mul_one, Matrix.of_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
  congr 1
  have herase :
      ∑ j ∈ Finset.univ.erase i, (if i = j then diagVal i else if G.Adj i j then S i j else 0) =
        ∑ j : Fin n, (if i = j then (0 : ℝ) else if G.Adj i j then S i j else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp [hne]
  rw [herase, sum_ite_adj_eq_neighborFinset]

/-- Diagonal entry formula for `SimpleGraph.roundOptA`. -/
@[simp]
theorem roundOptA_apply_diag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (i : Fin n) :
    roundOptA G L_in d i i =
      - ∑ j ∈ G.neighborFinset i, (2 : ℝ)⁻¹ * (L_in i j + L_in j i) := by
  rw [roundOptA_def]
  simp only [Matrix.sub_apply, Matrix.of_apply, ↓reduceIte, Matrix.diagonal_apply_eq]
  rw [roundAux_mulVec_one_diag]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

/-- Off-diagonal entry formula for `SimpleGraph.roundOptA` on adjacent vertices. -/
theorem roundOptA_apply_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) {i j : Fin n} (hadj : G.Adj i j) :
    roundOptA G L_in d i j = (2 : ℝ)⁻¹ * (L_in i j + L_in j i) := by
  rw [roundOptA_def]
  simp only [Matrix.sub_apply, Matrix.of_apply, hadj.ne, ↓reduceIte, hadj,
    Matrix.diagonal_apply_ne _ hadj.ne, sub_zero, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]

/-- Off-diagonal entry formula for `SimpleGraph.roundOptA` on distinct non-adjacent vertices. -/
theorem roundOptA_apply_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) {i j : Fin n} (hne : i ≠ j)
    (hadj : ¬ G.Adj i j) :
    roundOptA G L_in d i j = 0 := by
  rw [roundOptA_def]
  simp only [Matrix.sub_apply, Matrix.of_apply, hne, ↓reduceIte, hadj,
    Matrix.diagonal_apply_ne _ hne, sub_zero]

/-- `SimpleGraph.roundOptA` always returns a symmetric matrix. -/
theorem roundOptA_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (roundOptA G L_in d).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  rcases eq_or_ne i j with rfl | hne
  · rfl
  · by_cases hadj : G.Adj i j
    · rw [roundOptA_apply_of_adj G L_in d hadj, roundOptA_apply_of_adj G L_in d hadj.symm,
        add_comm]
    · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
      rw [roundOptA_apply_of_not_adj G L_in d hne hadj,
        roundOptA_apply_of_not_adj G L_in d hne.symm hadj']

/-- `SimpleGraph.roundOptA` always annihilates the all-ones vector: `roundOptA G L_in d *ᵥ 1 = 0`.
-/
theorem roundOptA_mulVec_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    roundOptA G L_in d *ᵥ 1 = 0 := by
  rw [roundOptA_def]
  ext i
  simp [Matrix.sub_mulVec, Matrix.mulVec_diagonal]

/-- Exact diagonal residual formula for Algorithm 2:
`diag(roundOptA G L_in d) - d = -ε`, where `ε_i = d_i + ∑_{j ∈ N_i} (L_{in,ij} + L_{in,ji})/2`.
-/
theorem roundOptA_diag_sub_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (roundOptA G L_in d).diag - d =
      -(fun i ↦ ∑ j ∈ G.neighborFinset i, ((2 : ℝ)⁻¹ * (L_in i j + L_in j i)) + d i) := by
  ext i
  simp only [Pi.sub_apply, Matrix.diag_apply, Pi.neg_apply, roundOptA_apply_diag]
  ring

/-- **Algorithm 2 Feasibility Rounding Theorem**: `roundOptA G L_in d` unconditionally satisfies the
symmetry, row-sum, and non-edge sparsity constraints of Optimization Problem A, and hence is
feasible whenever the diagonal residual check `‖WithLp.toLp 2 ((roundOptA G L_in d).diag - d)‖ < θ`
passes. -/
theorem roundOptA_isFeasibleOptA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) {θ : ℝ}
    (hθ : ‖WithLp.toLp 2 ((roundOptA G L_in d).diag - d)‖ < θ) :
    IsFeasibleOptA G d θ (roundOptA G L_in d) :=
  ⟨(roundOptA_isSymm G L_in d).symm, roundOptA_mulVec_one G L_in d, hθ,
    fun _ _ hne hadj ↦ roundOptA_apply_of_not_adj G L_in d hne hadj⟩

/-- `roundOptA G L_in d` coincides with the weighted out-Laplacian `Matrix.outLaplacian` of the
symmetrized edge-weight matrix
`fun i j ↦ if G.Adj i j then -(2 : ℝ)⁻¹ * (L_in i j + L_in j i) else 0`. -/
theorem roundOptA_eq_outLaplacian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    roundOptA G L_in d =
      (Matrix.of fun i j ↦
        if G.Adj i j then -(2 : ℝ)⁻¹ * (L_in i j + L_in j i) else 0).outLaplacian := by
  ext i j
  rcases eq_or_ne i j with rfl | hne
  · rw [roundOptA_apply_diag, Matrix.outLaplacian_diag, Matrix.of_apply, ite_eq_right G.irrefl,
      sub_zero, Matrix.outWeight_def]
    simp only [Matrix.of_apply, ← Finset.sum_filter, G.neighborFinset_eq_filter]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [Matrix.outLaplacian_apply_of_ne _ hne, Matrix.of_apply]
    by_cases hadj : G.Adj i j
    · rw [roundOptA_apply_of_adj G L_in d hadj, ite_eq_left hadj]
      ring
    · rw [roundOptA_apply_of_not_adj G L_in d hne hadj, ite_eq_right hadj, neg_zero]

/-- On any matrix already satisfying symmetry, zero row sums, and off-diagonal sparsity on `G`,
`roundOptA` acts as the identity. -/
theorem roundOptA_eq_self_of_isSymm_of_mulVec_one {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {L_in : Matrix (Fin n) (Fin n) ℝ} (d : Fin n → ℝ)
    (hsymm : L_in = L_inᵀ) (hrow : L_in *ᵥ 1 = 0)
    (hmask : ∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → L_in i j = 0) :
    roundOptA G L_in d = L_in := by
  ext i j
  have hsymm_entry : ∀ r s, L_in s r = L_in r s := fun r s ↦ by
    have h := congrFun₂ hsymm r s
    simpa [Matrix.transpose_apply] using h.symm
  rcases eq_or_ne i j with rfl | hne
  · rw [roundOptA_apply_diag]
    have hi : (L_in *ᵥ 1) i = 0 := congrFun hrow i
    rw [Matrix.mulVec, dotProduct] at hi
    simp only [Pi.one_apply, mul_one] at hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    have hsum : ∑ k ∈ Finset.univ.erase i, L_in i k = ∑ k ∈ G.neighborFinset i, L_in i k := by
      have hsub : G.neighborFinset i ⊆ Finset.univ.erase i := fun k hk ↦
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset i k).mp hk).ne', Finset.mem_univ k⟩
      rw [← Finset.sum_sdiff hsub]
      have hzero : ∑ k ∈ Finset.univ.erase i \ G.neighborFinset i, L_in i k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hmem := Finset.mem_sdiff.mp hk
        have hne_ik : i ≠ k := (Finset.mem_erase.mp hmem.1).1.symm
        have hnot_adj : ¬ G.Adj i k := fun hadj ↦
          hmem.2 ((G.mem_neighborFinset i k).mpr hadj)
        exact hmask i k hne_ik hnot_adj
      rw [hzero, zero_add]
    have havg : ∑ k ∈ G.neighborFinset i, (2 : ℝ)⁻¹ * (L_in i k + L_in k i) =
        ∑ k ∈ G.neighborFinset i, L_in i k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hsymm_entry i k]
      ring
    linarith
  · by_cases hadj : G.Adj i j
    · rw [roundOptA_apply_of_adj G L_in d hadj, hsymm_entry i j]
      ring
    · rw [roundOptA_apply_of_not_adj G L_in d hne hadj, hmask i j hne hadj]

/-- In particular, `roundOptA` fixes every matrix that is already feasible for Optimization
Problem A. -/
theorem roundOptA_eq_self_of_isFeasibleOptA {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {d : Fin n → ℝ} {θ : ℝ} {L_in : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsFeasibleOptA G d θ L_in) :
    roundOptA G L_in d = L_in :=
  roundOptA_eq_self_of_isSymm_of_mulVec_one G d hL.1 hL.2.1 hL.2.2.2

/-- Because the diagonal offset cancels after subtracting the row sum `A *ᵥ 1`, Algorithm 3
(`roundOptB G L_in`) produces the exact same matrix as `roundOptA G L_in d` for every `d`. -/
theorem roundOptB_eq_roundOptA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    roundOptB G L_in = roundOptA G L_in d := by
  rw [roundOptB_def, roundOptA_def]
  let S : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (L_in + L_inᵀ)
  have hmat :
      (Matrix.of fun r s ↦ if r = s ∨ G.Adj r s then S r s else 0) =
      (Matrix.of fun r s ↦ if r = s then S r r else if G.Adj r s then S r s else 0) := by
    ext r s
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]
  change (Matrix.of fun i j ↦ if i = j ∨ G.Adj i j then S i j else 0) -
      Matrix.diagonal ((Matrix.of fun i j ↦ if i = j ∨ G.Adj i j then S i j else 0) *ᵥ 1) =
    (Matrix.of fun i j ↦ if i = j then d i else if G.Adj i j then S i j else 0) -
      Matrix.diagonal
        ((Matrix.of fun i j ↦ if i = j then d i else if G.Adj i j then S i j else 0) *ᵥ 1)
  rw [hmat]
  ext i j
  rcases eq_or_ne i j with rfl | hne
  · simp only [Matrix.sub_apply, Matrix.of_apply, ↓reduceIte, Matrix.diagonal_apply_eq]
    rw [roundAux_mulVec_one_diag, roundAux_mulVec_one_diag]
    ring
  · simp only [Matrix.sub_apply, Matrix.of_apply, hne, ↓reduceIte,
      Matrix.diagonal_apply_ne _ hne, sub_zero]

/-- Diagonal entry formula for `SimpleGraph.roundOptB`. -/
@[simp]
theorem roundOptB_apply_diag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    roundOptB G L_in i i =
      - ∑ j ∈ G.neighborFinset i, (2 : ℝ)⁻¹ * (L_in i j + L_in j i) := by
  rw [roundOptB_eq_roundOptA G L_in 0, roundOptA_apply_diag]

/-- Off-diagonal entry formula for `SimpleGraph.roundOptB` on adjacent vertices. -/
theorem roundOptB_apply_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hadj : G.Adj i j) :
    roundOptB G L_in i j = (2 : ℝ)⁻¹ * (L_in i j + L_in j i) := by
  rw [roundOptB_eq_roundOptA G L_in 0, roundOptA_apply_of_adj G L_in 0 hadj]

/-- Off-diagonal entry formula for `SimpleGraph.roundOptB` on distinct non-adjacent vertices. -/
theorem roundOptB_apply_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hne : i ≠ j) (hadj : ¬ G.Adj i j) :
    roundOptB G L_in i j = 0 := by
  rw [roundOptB_eq_roundOptA G L_in 0, roundOptA_apply_of_not_adj G L_in 0 hne hadj]

/-- `SimpleGraph.roundOptB` always returns a symmetric matrix. -/
theorem roundOptB_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) :
    (roundOptB G L_in).IsSymm := by
  rw [roundOptB_eq_roundOptA G L_in 0]
  exact roundOptA_isSymm G L_in 0

/-- `SimpleGraph.roundOptB` always annihilates the all-ones vector: `roundOptB G L_in *ᵥ 1 = 0`.
-/
theorem roundOptB_mulVec_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) :
    roundOptB G L_in *ᵥ 1 = 0 := by
  rw [roundOptB_eq_roundOptA G L_in 0]
  exact roundOptA_mulVec_one G L_in 0

/-- **Algorithm 3 Feasibility Rounding Theorem**: `roundOptB G L_in` unconditionally satisfies the
symmetry, row-sum, and non-edge sparsity constraints of Optimization Problem B, and hence is
feasible whenever the diagonal-sum residual check `|∑ i, roundOptB G L_in i i - D| < θ` passes. -/
theorem roundOptB_isFeasibleOptB {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) {D θ : ℝ}
    (hθ : |∑ i : Fin n, roundOptB G L_in i i - D| < θ) :
    IsFeasibleOptB G D θ (roundOptB G L_in) :=
  ⟨(roundOptB_isSymm G L_in).symm, roundOptB_mulVec_one G L_in, hθ,
    fun _ _ hne hadj ↦ roundOptB_apply_of_not_adj G L_in hne hadj⟩

/-- `roundOptB G L_in` coincides with the weighted out-Laplacian `Matrix.outLaplacian` of the
symmetrized edge-weight matrix
`fun i j ↦ if G.Adj i j then -(2 : ℝ)⁻¹ * (L_in i j + L_in j i) else 0`. -/
theorem roundOptB_eq_outLaplacian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L_in : Matrix (Fin n) (Fin n) ℝ) :
    roundOptB G L_in =
      (Matrix.of fun i j ↦
        if G.Adj i j then -(2 : ℝ)⁻¹ * (L_in i j + L_in j i) else 0).outLaplacian := by
  rw [roundOptB_eq_roundOptA G L_in 0]
  exact roundOptA_eq_outLaplacian G L_in 0

/-- `roundOptB` fixes every matrix that is already feasible for Optimization Problem B. -/
theorem roundOptB_eq_self_of_isFeasibleOptB {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {D θ : ℝ} {L_in : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsFeasibleOptB G D θ L_in) :
    roundOptB G L_in = L_in := by
  rw [roundOptB_eq_roundOptA G L_in 0]
  exact roundOptA_eq_self_of_isSymm_of_mulVec_one G 0 hL.1 hL.2.1 hL.2.2.2

end Rounding

/-! ### 5. Concrete Asymmetric Rounding Witness on a `Fin 3` Path -/

section Witness

/-- Concrete non-vacuity witness on the `3`-vertex path `0 — 1 — 2`: starting from a strictly
asymmetric matrix `L_in` with nonzero non-edge entries `(0, 2)` and `(2, 0)`, Algorithm 2
(`roundOptA`) produces a matrix strictly feasible for `IsFeasibleOptA` (with non-uniform target
degree sequence `d = (1, 2, 1)` and `θ = 1 / 2`) and Algorithm 3 (`roundOptB`) produces the same
matrix, strictly feasible for `IsFeasibleOptB` (with `D = 4` and `θ = 1 / 2`). -/
theorem roundOptA_path3_witness :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (L_in : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      L_in ≠ L_inᵀ ∧ L_in 0 2 ≠ 0 ∧
        IsFeasibleOptA G d (1 / 2 : ℝ) (roundOptA G L_in d) ∧
        IsFeasibleOptB G 4 (1 / 2 : ℝ) (roundOptB G L_in) := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j ↦ i.val + 1 = j.val
  classical
  let L_in : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => 5
    | 0, 1 => -(1 : ℝ)
    | 0, 2 => 3
    | 1, 0 => -(11 / 10 : ℝ)
    | 1, 1 => 2
    | 1, 2 => -(9 / 10 : ℝ)
    | 2, 0 => 1
    | 2, 1 => -(11 / 10 : ℝ)
    | 2, 2 => 7
    | _, _ => 0
  let d : Fin 3 → ℝ := fun i ↦ match i.val with | 1 => 2 | _ => 1
  have hne_symm : L_in ≠ L_inᵀ := by
    intro h
    have h12 : L_in 1 2 = L_in 2 1 := by
      have h0 := congrFun₂ h 1 2
      simpa [Matrix.transpose_apply] using h0
    dsimp [L_in] at h12
    norm_num at h12
  have h02 : L_in 0 2 ≠ 0 := by dsimp [L_in]; norm_num
  have hdiag : ∀ i : Fin 3, roundOptA G L_in d i i = match i.val with
      | 0 => 21 / 20
      | 1 => 41 / 20
      | 2 => 1
      | _ => 0 := by
    intro i
    rw [roundOptA_apply_diag, G.neighborFinset_eq_filter, Finset.sum_filter, Fin.sum_univ_three]
    fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, G, L_in, SimpleGraph.fromRel_adj,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, ne_eq]
      norm_num
  have hA : IsFeasibleOptA G d (1 / 2 : ℝ) (roundOptA G L_in d) := by
    refine roundOptA_isFeasibleOptA G L_in d ?_
    have hnorm_sq : ‖WithLp.toLp 2 ((roundOptA G L_in d).diag - d)‖ ^ 2 = (1 / 200 : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [Pi.sub_apply, Matrix.diag_apply, hdiag 0, hdiag 1, hdiag 2]
      dsimp [d]
      norm_num
    have hlt_sq : ‖WithLp.toLp 2 ((roundOptA G L_in d).diag - d)‖ ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [hnorm_sq]; norm_num
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hlt_sq
  have hB : IsFeasibleOptB G 4 (1 / 2 : ℝ) (roundOptB G L_in) := by
    refine roundOptB_isFeasibleOptB G L_in ?_
    rw [roundOptB_eq_roundOptA G L_in d, Fin.sum_univ_three, hdiag 0, hdiag 1, hdiag 2]
    norm_num
  exact ⟨G, inferInstance, L_in, d, hne_symm, h02, hA, hB⟩

end Witness

/-! ### 6. Algorithm 1: Iterative DU-EM Optimization Process -/

section AlgorithmOne

/-- `I`-step iterative optimization trajectory $\bm{L}_0 = \bm{O}^{n \times n}$,
$\bm{L}_{i+1} = \mathrm{update}(i, \bm{L}_i)$ modeling lines 1–6 of Algorithm 1.
-/
def duEmIterates {n : ℕ}
    (update : ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (I : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Nat.rec 0 update I

/-- Zero-iteration base case of `SimpleGraph.duEmIterates`. -/
@[simp]
theorem duEmIterates_zero {n : ℕ}
    (update : ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    duEmIterates update 0 = 0 :=
  rfl

/-- Successor step of `SimpleGraph.duEmIterates`. -/
@[simp]
theorem duEmIterates_succ {n : ℕ}
    (update : ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    duEmIterates update (i + 1) = update i (duEmIterates update i) :=
  rfl

/-- Complete Algorithm 1 pipeline for Optimization Problem A: runs `I`
iterations of `update` starting from `0` and applies `roundOptA G · d`. -/
noncomputable def duEmOptimizeOptA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (update : ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (I : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  roundOptA G (duEmIterates update I) d

/-- Definitional unfolding of `SimpleGraph.duEmOptimizeOptA`. -/
theorem duEmOptimizeOptA_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (update : ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (I : ℕ) :
    duEmOptimizeOptA G update d I = roundOptA G (duEmIterates update I) d :=
  rfl

/-- Complete Algorithm 1 pipeline for Optimization Problem B: runs `I`
iterations of `update` starting from `0` and applies `roundOptB G ·`. -/
noncomputable def duEmOptimizeOptB {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (update : ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (I : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  roundOptB G (duEmIterates update I)

/-- Definitional unfolding of `SimpleGraph.duEmOptimizeOptB`. -/
theorem duEmOptimizeOptB_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (update : ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (I : ℕ) :
    duEmOptimizeOptB G update I = roundOptB G (duEmIterates update I) :=
  rfl

/-- The rounded output of Algorithm 1 for Optimization Problem A is always feasible whenever the
degree-sequence tolerance check `‖WithLp.toLp 2 ((duEmOptimizeOptA ...).diag - d)‖ < θ` passes. -/
theorem duEmOptimizeOptA_isFeasibleOptA {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (update : ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (I : ℕ) {θ : ℝ}
    (hθ : ‖WithLp.toLp 2 ((duEmOptimizeOptA G update d I).diag - d)‖ < θ) :
    IsFeasibleOptA G d θ (duEmOptimizeOptA G update d I) :=
  roundOptA_isFeasibleOptA G (duEmIterates update I) d hθ

/-- The rounded output of Algorithm 1 for Optimization Problem B is always feasible whenever the
diagonal-sum tolerance check `|∑ i, duEmOptimizeOptB ... i i - D| < θ` passes. -/
theorem duEmOptimizeOptB_isFeasibleOptB {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (update : ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (I : ℕ) {D θ : ℝ}
    (hθ : |∑ i : Fin n, duEmOptimizeOptB G update I i i - D| < θ) :
    IsFeasibleOptB G D θ (duEmOptimizeOptB G update I) :=
  roundOptB_isFeasibleOptB G (duEmIterates update I) hθ

end AlgorithmOne

end Papers.arxiv_2303_17083
