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

public import Papers.arxiv_2311_17781.Defs
public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency

/-!
# Graph Propagation Operators and Knowledge Distillation Losses (`arXiv:2311.17781v1`)

This module establishes the algebraic, spectral-bridge, information-theoretic, and
simplex-invariance properties of the normalized adjacency matrices, distillation objectives,
Personalized PageRank operators, and recursive label-propagation operators (`P&D` and `P&D-fix`)
from Yong-Min Shin and Won-Yong Shin, *Propagate & Distill: Towards Effective Graph Learners Using
Propagation-Embracing MLPs* (`arXiv:2311.17781v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_17781.degMatrix_eq_diagonal_mulVec_one`,
  `Papers.arxiv_2311_17781.symNormAdjMatrix_eq_normSymmAdjMatrix`,
  `Papers.arxiv_2311_17781.propLapMatrix_normSymmAdjMatrix`,
  `Papers.arxiv_2311_17781.propLapMatrix_symNormAdjMatrix_eq_normLapMatrix`,
  `Papers.arxiv_2311_17781.symNormAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree`:
  degree-matrix identity, entrywise nonnegativity, regular-graph simplifications, and canonical
  bridges among `SimpleGraph.symNormAdjMatrix`, `SimpleGraph.normSymmAdjMatrix`,
  `SimpleGraph.normLapMatrix`, and `SimpleGraph.normAdjMatrix`.
* `Papers.arxiv_2311_17781.rowNormalize_smul`,
  `Papers.arxiv_2311_17781.softmax_univ_eq_rowNormalize_exp`,
  `Papers.arxiv_2311_17781.softmaxMatrix_pos`, `Papers.arxiv_2311_17781.sum_softmaxMatrix_row`,
  `Papers.arxiv_2311_17781.crossEntropyVec_single`,
  `Papers.arxiv_2311_17781.discreteKLDiv_eq_crossEntropyVec_sub`,
  `Papers.arxiv_2311_17781.klDivMatrix_nonneg`,
  `Papers.arxiv_2311_17781.klDivMatrix_eq_zero_iff`,
  `Papers.arxiv_2311_17781.distillLoss_zero_alpha`,
  `Papers.arxiv_2311_17781.distillLoss_one_alpha`:
  scale invariance of row normalization, probability-simplex properties of one-hot and softmax
  matrices, cross-entropy minus entropy decomposition and Gibbs' inequality for `klDivMatrix`, and
  endpoint reductions of `distillLoss`.
* `Papers.arxiv_2311_17781.pprKernel_eq_add_propLapMatrix`,
  `Papers.arxiv_2311_17781.pprMatrix_inv_eq`,
  `Papers.arxiv_2311_17781.pprMatrix_inv_mul_eq_iff`,
  `Papers.arxiv_2311_17781.rowNormalize_pprMatrix_inv_mul`,
  `Papers.arxiv_2311_17781.klDivMatrix_rowNormalize_pprMatrix_inv_mul`,
  `Papers.arxiv_2311_17781.invPropMatrix_eq_one_add_pprKernel`,
  `Papers.arxiv_2311_17781.pndPropagate_eq_pow_mul`,
  `Papers.arxiv_2311_17781.pprKernel_mul_geom_sum`,
  `Papers.arxiv_2311_17781.sum_pndPropagate_row_eq_one`,
  `Papers.arxiv_2311_17781.pndPropagate_nonneg`,
  `Papers.arxiv_2311_17781.pndFixPropagate_apply_of_mem`,
  `Papers.arxiv_2311_17781.sum_pndFixPropagate_row_eq_one`,
  `Papers.arxiv_2311_17781.pndFixPropagate_nonneg`:
  PPR kernel and inverse identities, row-normalization scale cancellation of $(1 - \gamma)^{-1}$,
  truncated Neumann series identity, skip-connection decomposition of `InvKD`, training-node
  clamping invariance, and probability-simplex preservation for `P&D` and `P&D-fix`.

## Source correspondence

* Section 2, Equations (1)–(4), and
  Footnote 1 on scale-invariant normalization of $\Pi_{\mathrm{PPR}}^{-1}$.
* Appendix A, degree relation $D = \mathrm{diag}(A \mathbf{1})$ and
  Equation (5).
* Appendix E, skip-connected inverse propagation vs. Laplacian and convolution ablation identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_17781

open Finset Matrix SimpleGraph

noncomputable section

variable {V Y : Type*}

/-! ### 1. Graph Matrices and Canonical Spectral-Graph Bridges -/

/-- The degree matrix $D$ of a finite simple graph `G` satisfies
$D = \mathrm{diag}(A \mathbf{1}_{|\mathcal{V}|})$. -/
theorem degMatrix_eq_diagonal_mulVec_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] :
    G.degMatrix ℝ = Matrix.diagonal (G.adjMatrix ℝ *ᵥ 1) := by
  ext i j
  simp [SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_mulVec_apply]

/-- Every entry of `G.symNormAdjMatrix` is nonnegative. -/
theorem symNormAdjMatrix_nonneg (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (i j : V) :
    0 ≤ G.symNormAdjMatrix i j := by
  rw [G.symNormAdjMatrix_apply]
  split_ifs
  · positivity
  · exact le_rfl

/-- When every vertex of `G` has positive degree, `G.symNormAdjMatrix` coincides with Fan Chung's
symmetric normalized adjacency matrix `G.normSymmAdjMatrix`. -/
theorem symNormAdjMatrix_eq_normSymmAdjMatrix {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    G.symNormAdjMatrix = G.normSymmAdjMatrix := by
  rw [G.symNormAdjMatrix_eq_one_sub_normLapMatrix hdeg, G.normSymmAdjMatrix_def]

/-- Applying `propLapMatrix` to `G.normSymmAdjMatrix` recovers `G.normLapMatrix` unconditionally on
any finite simple graph `G`. -/
theorem propLapMatrix_normSymmAdjMatrix (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] :
    propLapMatrix G.normSymmAdjMatrix = G.normLapMatrix := by
  rw [propLapMatrix_def, G.normLapMatrix_eq_one_sub_normSymmAdjMatrix]

/-- When every vertex of `G` has positive degree, `propLapMatrix G.symNormAdjMatrix` equals the
canonical normalized Laplacian `G.normLapMatrix`. -/
theorem propLapMatrix_symNormAdjMatrix_eq_normLapMatrix {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    propLapMatrix G.symNormAdjMatrix = G.normLapMatrix := by
  rw [propLapMatrix_def, G.one_sub_symNormAdjMatrix_eq_normLapMatrix hdeg]

/-- On a `d`-regular finite simple graph `G`, `G.symNormAdjMatrix` equals `(d : ℝ)⁻¹ • A`. -/
theorem symNormAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.symNormAdjMatrix = (d : ℝ)⁻¹ • G.adjMatrix ℝ := by
  rw [G.symNormAdjMatrix_eq_normAdjMatrix hd, G.normAdjMatrix_def, one_div]

/-- Diagonal evaluation of `invSqrtDegSelfLoopMatrix G` at vertex `i`. -/
theorem invSqrtDegSelfLoopMatrix_apply_self (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (i : V) :
    invSqrtDegSelfLoopMatrix G i i = (Real.sqrt ((G.degree i : ℝ) + 1))⁻¹ := by simp

/-- The self-loop inverse square-root degree matrix `invSqrtDegSelfLoopMatrix G` is symmetric. -/
theorem isSymm_invSqrtDegSelfLoopMatrix (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] :
    (invSqrtDegSelfLoopMatrix G).IsSymm := by
  rw [invSqrtDegSelfLoopMatrix_def]; exact Matrix.isSymm_diagonal _

/-- Symmetry of `invSqrtDegSelfLoopMatrix G` written as a transpose identity. -/
@[simp]
theorem transpose_invSqrtDegSelfLoopMatrix (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] :
    (invSqrtDegSelfLoopMatrix G)ᵀ = invSqrtDegSelfLoopMatrix G :=
  isSymm_invSqrtDegSelfLoopMatrix G

/-- Every entry of `symmNormAdjSelfLoopMatrix G` is nonnegative. -/
theorem symmNormAdjSelfLoopMatrix_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (i j : V) :
    0 ≤ symmNormAdjSelfLoopMatrix G i j := by
  rw [symmNormAdjSelfLoopMatrix_apply]
  have h1 : 0 ≤ G.adjMatrix ℝ i j := by by_cases hadj : G.Adj i j <;> simp [hadj]
  have h2 : 0 ≤ (1 : Matrix V V ℝ) i j := by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  positivity

/-- The self-loop normalized adjacency matrix `symmNormAdjSelfLoopMatrix G` is symmetric. -/
theorem isSymm_symmNormAdjSelfLoopMatrix (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] :
    (symmNormAdjSelfLoopMatrix G).IsSymm := by
  ext i j; simp [G.adj_comm, Matrix.one_apply, eq_comm, mul_comm, mul_left_comm]

/-- Symmetry of `symmNormAdjSelfLoopMatrix G` written as a transpose identity. -/
@[simp]
theorem transpose_symmNormAdjSelfLoopMatrix (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] :
    (symmNormAdjSelfLoopMatrix G)ᵀ = symmNormAdjSelfLoopMatrix G :=
  isSymm_symmNormAdjSelfLoopMatrix G

/-- The self-loop normalized adjacency matrix `symmNormAdjSelfLoopMatrix G` is Hermitian. -/
theorem isHermitian_symmNormAdjSelfLoopMatrix (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] :
    (symmNormAdjSelfLoopMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmNormAdjSelfLoopMatrix G)

/-- If `A_tilde` is symmetric, then its propagation Laplacian `propLapMatrix A_tilde` is
symmetric. -/
theorem isSymm_propLapMatrix [DecidableEq V] {A_tilde : Matrix V V ℝ} (h : A_tilde.IsSymm) :
    (propLapMatrix A_tilde).IsSymm := by
  rw [propLapMatrix_def]; exact Matrix.isSymm_one.sub h

/-- Transpose of `propLapMatrix A_tilde` when `A_tilde` is symmetric. -/
theorem transpose_propLapMatrix [DecidableEq V] {A_tilde : Matrix V V ℝ} (h : A_tilde.IsSymm) :
    (propLapMatrix A_tilde)ᵀ = propLapMatrix A_tilde :=
  isSymm_propLapMatrix h

/-- On a `d`-regular graph `G` with `0 < d`, the all-ones vector is fixed by `G.symNormAdjMatrix`.
-/
theorem symNormAdjMatrix_mulVec_one_of_isRegularOfDegree {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) (hd_pos : 0 < d) :
    G.symNormAdjMatrix *ᵥ 1 = 1 := by
  rw [symNormAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree hd, Matrix.smul_mulVec]
  ext i
  simp only [Pi.smul_apply, Pi.one_apply, SimpleGraph.adjMatrix_mulVec_apply, sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, hd i, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne')

/-- On a `d`-regular graph `G` with `0 < d`, every row of `G.symNormAdjMatrix` sums to `1`. -/
theorem sum_symNormAdjMatrix_row_of_isRegularOfDegree {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) (hd_pos : 0 < d)
    (i : V) :
    ∑ j : V, G.symNormAdjMatrix i j = 1 := by
  simpa [Matrix.mulVec, dotProduct] using
    congr_fun (symNormAdjMatrix_mulVec_one_of_isRegularOfDegree hd hd_pos) i

/-- On a `d`-regular graph `G`, `symmNormAdjSelfLoopMatrix G` simplifies to
$((d : \mathbb{R}) + 1)^{-1} (A + I)$. -/
theorem symmNormAdjSelfLoopMatrix_eq_smul_of_isRegularOfDegree {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    symmNormAdjSelfLoopMatrix G = ((d : ℝ) + 1)⁻¹ • (G.adjMatrix ℝ + 1) := by
  ext i j
  rw [symmNormAdjSelfLoopMatrix_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    hd i, hd j]
  have hsqrt : (Real.sqrt ((d : ℝ) + 1))⁻¹ * (Real.sqrt ((d : ℝ) + 1))⁻¹ = ((d : ℝ) + 1)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  calc
    (Real.sqrt ((d : ℝ) + 1))⁻¹ * (G.adjMatrix ℝ i j + (1 : Matrix V V ℝ) i j) *
        (Real.sqrt ((d : ℝ) + 1))⁻¹
      = ((Real.sqrt ((d : ℝ) + 1))⁻¹ * (Real.sqrt ((d : ℝ) + 1))⁻¹) *
          (G.adjMatrix ℝ i j + (1 : Matrix V V ℝ) i j) := by ring
    _ = ((d : ℝ) + 1)⁻¹ * (G.adjMatrix ℝ i j + (1 : Matrix V V ℝ) i j) := by rw [hsqrt]

/-- On a `d`-regular graph `G`, the all-ones vector is fixed by `symmNormAdjSelfLoopMatrix G`. -/
theorem symmNormAdjSelfLoopMatrix_mulVec_one_of_isRegularOfDegree {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    symmNormAdjSelfLoopMatrix G *ᵥ 1 = 1 := by
  rw [symmNormAdjSelfLoopMatrix_eq_smul_of_isRegularOfDegree hd, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.one_apply, SimpleGraph.adjMatrix_mulVec_apply,
    sum_const, SimpleGraph.card_neighborFinset_eq_degree, hd i, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact inv_mul_cancel₀ (by positivity)

/-- On a `d`-regular graph `G`, every row of `symmNormAdjSelfLoopMatrix G` sums to `1`. -/
theorem sum_symmNormAdjSelfLoopMatrix_row_of_isRegularOfDegree {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] {d : ℕ} (hd : G.IsRegularOfDegree d) (i : V) :
    ∑ j : V, symmNormAdjSelfLoopMatrix G i j = 1 := by
  simpa [Matrix.mulVec, dotProduct] using
    congr_fun (symmNormAdjSelfLoopMatrix_mulVec_one_of_isRegularOfDegree hd) i

/-! ### 2. Softmax, Cross-Entropy, KL Divergence, and Distillation Losses -/

/-- Every entry of `oneHotMatrix y` is nonnegative. -/
theorem oneHotMatrix_nonneg [DecidableEq Y] (y : V → Y) (i : V) (c : Y) :
    0 ≤ oneHotMatrix y i c := by
  by_cases h : c = y i <;> simp [h]

/-- Every row of `oneHotMatrix y` sums to `1`. -/
theorem sum_oneHotMatrix_row [Fintype Y] [DecidableEq Y] (y : V → Y) (i : V) :
    ∑ c : Y, oneHotMatrix y i c = 1 := by
  simp [oneHotMatrix_apply]

/-- Scale invariance of `rowNormalize` under nonzero scalar multiplication. -/
theorem rowNormalize_smul [Fintype Y] {c : ℝ} (hc : c ≠ 0) (v : Y → ℝ) :
    rowNormalize (c • v) = rowNormalize v := by
  ext y
  simp only [rowNormalize_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  exact mul_div_mul_left (v y) (∑ c' : Y, v c') hc

/-- Canonical `Finset.softmax` over `Finset.univ` coincides with `rowNormalize` of entrywise
exponentials. -/
theorem softmax_univ_eq_rowNormalize_exp [Fintype Y] (h : Y → ℝ) :
    (Finset.univ : Finset Y).softmax h = rowNormalize (fun c ↦ Real.exp (h c)) := by
  ext c; rw [Finset.softmax_apply, rowNormalize_apply]

/-- On a nonempty finite label set `Y`, every entry of `softmaxMatrix H` is strictly positive. -/
theorem softmaxMatrix_pos [Fintype Y] [Nonempty Y] (H : Matrix V Y ℝ) (i : V) (c : Y) :
    0 < softmaxMatrix H i c := by
  rw [show softmaxMatrix H i c = (Finset.univ : Finset Y).softmax (H i) c from
    congr_fun (softmaxMatrix_row H i) c]
  exact Finset.softmax_pos univ_nonempty (H i) c

/-- Every entry of `softmaxMatrix H` is nonnegative. -/
theorem softmaxMatrix_nonneg [Fintype Y] (H : Matrix V Y ℝ) (i : V) (c : Y) :
    0 ≤ softmaxMatrix H i c := by
  rw [show softmaxMatrix H i c = (Finset.univ : Finset Y).softmax (H i) c from
    congr_fun (softmaxMatrix_row H i) c]
  exact Finset.softmax_nonneg Finset.univ (H i) c

/-- On a nonempty finite label set `Y`, every row of `softmaxMatrix H` sums to `1`. -/
theorem sum_softmaxMatrix_row [Fintype Y] [Nonempty Y] (H : Matrix V Y ℝ) (i : V) :
    ∑ c : Y, softmaxMatrix H i c = 1 := by
  simp_rw [show ∀ c : Y, softmaxMatrix H i c = (Finset.univ : Finset Y).softmax (H i) c from
    fun c ↦ congr_fun (softmaxMatrix_row H i) c]
  exact Finset.sum_softmax univ_nonempty (H i)

/-- Cross-entropy against the one-hot target `Pi.single y₀ 1` equals $-\log p_{y_0}$. -/
@[simp]
theorem crossEntropyVec_single [Fintype Y] [DecidableEq Y] (p : Y → ℝ) (y₀ : Y) :
    crossEntropyVec p (Pi.single y₀ 1) = -Real.log (p y₀) := by
  simp [crossEntropyVec_def, Pi.single_apply]

/-- Decomposition of `InformationTheory.discreteKLDiv q p` into student-to-target cross-entropy
`crossEntropyVec p q` minus the target Shannon entropy $-\sum_c q_c \log q_c$ whenever `p` has
nowhere-vanishing coordinates. -/
theorem discreteKLDiv_eq_crossEntropyVec_sub [Fintype Y] {p q : Y → ℝ} (hp : ∀ c, p c ≠ 0) :
    InformationTheory.discreteKLDiv q p =
      crossEntropyVec p q - (-∑ c : Y, q c * Real.log (q c)) := by
  rw [InformationTheory.discreteKLDiv_eq_sum, crossEntropyVec_def, sub_neg_eq_add, neg_add_eq_sub,
    ← sum_sub_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  by_cases hq : q c = 0
  · simp [hq]
  · rw [Real.log_div hq (hp c)]
    ring

private lemma klDiv_summand_nonneg_and_eq_zero {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    0 ≤ v * Real.log (v / u) - (v - u) ∧
      (v * Real.log (v / u) - (v - u) = 0 → u = v) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · exact ⟨by linarith, fun h ↦ absurd h (by linarith)⟩
  · have hqp : 0 < u / v := div_pos hu hv_pos
    have hlog := Real.log_le_sub_one_of_pos hqp
    rw [show Real.log (u / v) = -Real.log (v / u) by rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hv_pos.le
    have hsimp : v * (u / v - 1) = u - v := by field_simp [hv_pos.ne']
    refine ⟨by linarith, fun h0 ↦ ?_⟩
    by_contra huv
    have hratio_ne : u / v ≠ 1 := fun h1 ↦ huv ((div_eq_one_iff_eq hv_pos.ne').mp h1)
    have hlog_ne : Real.log (u / v) ≠ 0 := fun hlog0 ↦
      hratio_ne (by rw [← Real.exp_log hqp, hlog0, Real.exp_zero])
    have hstrict := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log hqp] at hstrict
    have hlog' : Real.log (u / v) < u / v - 1 := by linarith
    rw [show Real.log (u / v) = -Real.log (v / u) by rw [← inv_div, Real.log_inv]] at hlog'
    have hmul' := mul_lt_mul_of_pos_left hlog' hv_pos
    linarith

/-- Equality characterization in Gibbs' inequality for `InformationTheory.discreteKLDiv`: for a
strictly positive vector `p` and a nonnegative vector `q` with equal total mass,
`InformationTheory.discreteKLDiv q p = 0` iff `p = q`. -/
theorem discreteKLDiv_eq_zero_iff_of_pos [Fintype Y] {p q : Y → ℝ} (hp : ∀ c, 0 < p c)
    (hq : ∀ c, 0 ≤ q c) (hsum : ∑ c, p c = ∑ c, q c) :
    InformationTheory.discreteKLDiv q p = 0 ↔ p = q := by
  refine ⟨fun hkl ↦ ?_, fun h ↦ h ▸ InformationTheory.discreteKLDiv_self p⟩
  have hdiff : ∑ c : Y, (q c * Real.log (q c / p c) - (q c - p c)) = 0 := by
    rw [sum_sub_distrib, sum_sub_distrib, ← InformationTheory.discreteKLDiv_eq_sum, hkl, hsum,
      sub_self, sub_zero]
  have hzero := (sum_eq_zero_iff_of_nonneg
    fun c _ ↦ (klDiv_summand_nonneg_and_eq_zero (hp c) (hq c)).1).mp hdiff
  ext c
  exact (klDiv_summand_nonneg_and_eq_zero (hp c) (hq c)).2 (hzero c (mem_univ c))

/-- Node-summed Gibbs' inequality: if `P` has strictly positive entries, `Q` has nonnegative
entries, and matching rows of `P` and `Q` have equal sum, then `0 ≤ klDivMatrix P Q`. -/
theorem klDivMatrix_nonneg [Fintype V] [Fintype Y] {P Q : Matrix V Y ℝ}
    (hP : ∀ i c, 0 < P i c) (hQ : ∀ i c, 0 ≤ Q i c) (hsum : ∀ i, ∑ c, P i c = ∑ c, Q i c) :
    0 ≤ klDivMatrix P Q := by
  rw [klDivMatrix_def]
  refine sum_nonneg fun i _ ↦ ?_
  exact InformationTheory.discreteKLDiv_nonneg_of_sum_le (hQ i) (fun c ↦ (hP i c).le) (hsum i).le
    fun c hpc ↦ absurd hpc (hP i c).ne'

/-- Equality characterization for `klDivMatrix`: under row-wise positivity of `P`, nonnegativity of
`Q`, and equal row sums, `klDivMatrix P Q = 0` iff `P = Q`. -/
theorem klDivMatrix_eq_zero_iff [Fintype V] [Fintype Y] {P Q : Matrix V Y ℝ}
    (hP : ∀ i c, 0 < P i c) (hQ : ∀ i c, 0 ≤ Q i c) (hsum : ∀ i, ∑ c, P i c = ∑ c, Q i c) :
    klDivMatrix P Q = 0 ↔ P = Q := by
  have hrow_nn : ∀ i : V, 0 ≤ InformationTheory.discreteKLDiv (Q i) (P i) := fun i ↦
    InformationTheory.discreteKLDiv_nonneg_of_sum_le (hQ i) (fun c ↦ (hP i c).le) (hsum i).le
      fun c hpc ↦ absurd hpc (hP i c).ne'
  rw [klDivMatrix_def, sum_eq_zero_iff_of_nonneg fun i _ ↦ hrow_nn i]
  refine ⟨fun h ↦ ?_, fun h _ _ ↦ by rw [h, InformationTheory.discreteKLDiv_self]⟩
  ext i c
  exact congr_fun
    ((discreteKLDiv_eq_zero_iff_of_pos (hP i) (hQ i) (hsum i)).mp (h i (mem_univ i))) c

/-- At `α = 0`, `distillLoss` reduces to the pure KL divergence `klDivMatrix Ps Pt`. -/
@[simp]
theorem distillLoss_zero_alpha [Fintype V] [Fintype Y] [DecidableEq Y] (V_T : Finset V)
    (Ps Pt : Matrix V Y ℝ) (y : V → Y) :
    distillLoss 0 V_T Ps Pt y = klDivMatrix Ps Pt := by simp [distillLoss_def]

/-- At `α = 1`, `distillLoss` reduces to the supervised cross-entropy sum over `V_T`. -/
@[simp]
theorem distillLoss_one_alpha [Fintype V] [Fintype Y] [DecidableEq Y] (V_T : Finset V)
    (Ps Pt : Matrix V Y ℝ) (y : V → Y) :
    distillLoss 1 V_T Ps Pt y = ∑ i ∈ V_T, crossEntropyVec (Ps i) (Pi.single (y i) 1) := by
  simp [distillLoss_def]

/-! ### 3. Personalized PageRank, `InvKD`, `P&D`, and `P&D-fix` -/

/-- At propagation strength `γ = 0`, `pprKernel 0 A_tilde` is the identity matrix. -/
@[simp]
theorem pprKernel_zero [DecidableEq V] (A_tilde : Matrix V V ℝ) : pprKernel 0 A_tilde = 1 := by
  simp [pprKernel_def]

/-- At propagation strength `γ = 1`, `pprKernel 1 A_tilde` equals `propLapMatrix A_tilde`. -/
@[simp]
theorem pprKernel_one [DecidableEq V] (A_tilde : Matrix V V ℝ) :
    pprKernel 1 A_tilde = propLapMatrix A_tilde := by simp [pprKernel_def, propLapMatrix_def]

/-- Convex decomposition of `pprKernel` into the identity matrix and `propLapMatrix`:
$I - \gamma \tilde{A} = (1 - \gamma) I + \gamma (I - \tilde{A})$. -/
theorem pprKernel_eq_add_propLapMatrix [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) :
    pprKernel γ A_tilde = (1 - γ) • (1 : Matrix V V ℝ) + γ • propLapMatrix A_tilde := by
  ext i j
  simp only [pprKernel_apply, Matrix.add_apply, Matrix.smul_apply, propLapMatrix_apply,
    smul_eq_mul]
  ring

/-- Left-multiplying `pprMatrix γ A_tilde` by an invertible `pprKernel γ A_tilde` yields
`(1 - γ) • 1`. -/
theorem pprKernel_mul_pprMatrix [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (hU : IsUnit (pprKernel γ A_tilde)) :
    pprKernel γ A_tilde * pprMatrix γ A_tilde = (1 - γ) • (1 : Matrix V V ℝ) := by
  rw [pprMatrix_def, Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)]

/-- Right-multiplying `pprMatrix γ A_tilde` by an invertible `pprKernel γ A_tilde` yields
`(1 - γ) • 1`. -/
theorem pprMatrix_mul_pprKernel [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (hU : IsUnit (pprKernel γ A_tilde)) :
    pprMatrix γ A_tilde * pprKernel γ A_tilde = (1 - γ) • (1 : Matrix V V ℝ) := by
  rw [pprMatrix_def, Matrix.smul_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)]

/-- When `γ ≠ 1` and `pprKernel γ A_tilde` is invertible, the inverse of `pprMatrix γ A_tilde` is
$(1 - \gamma)^{-1} (I - \gamma \tilde{A})$. -/
theorem pprMatrix_inv_eq [Fintype V] [DecidableEq V] {γ : ℝ} (hγ : γ ≠ 1)
    {A_tilde : Matrix V V ℝ} (hU : IsUnit (pprKernel γ A_tilde)) :
    (pprMatrix γ A_tilde)⁻¹ = (1 - γ)⁻¹ • pprKernel γ A_tilde := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, pprMatrix_mul_pprKernel γ A_tilde hU, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr hγ.symm), one_smul]

/-- Equivalence between matching student predictions `Ps` to `pprMatrix γ A_tilde * Pt` and matching
inverse-propagated student predictions `(pprMatrix γ A_tilde)⁻¹ * Ps` to `Pt` when `γ ≠ 1` and
`pprKernel γ A_tilde` is invertible. -/
theorem pprMatrix_inv_mul_eq_iff [Fintype V] [DecidableEq V] {γ : ℝ} (hγ : γ ≠ 1)
    {A_tilde : Matrix V V ℝ} (hU : IsUnit (pprKernel γ A_tilde)) (Ps Pt : Matrix V Y ℝ) :
    (pprMatrix γ A_tilde)⁻¹ * Ps = Pt ↔ Ps = pprMatrix γ A_tilde * Pt := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hleft : (pprMatrix γ A_tilde)⁻¹ * pprMatrix γ A_tilde = 1 := by
    rw [pprMatrix_inv_eq hγ hU, Matrix.smul_mul, pprKernel_mul_pprMatrix γ A_tilde hU,
      smul_smul, inv_mul_cancel₀ h1γ, one_smul]
  have hright : pprMatrix γ A_tilde * (pprMatrix γ A_tilde)⁻¹ = 1 := by
    rw [pprMatrix_inv_eq hγ hU, Matrix.mul_smul, pprMatrix_mul_pprKernel γ A_tilde hU,
      smul_smul, inv_mul_cancel₀ h1γ, one_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, ← Matrix.mul_assoc, hright, Matrix.one_mul]
  · rw [h, ← Matrix.mul_assoc, hleft, Matrix.one_mul]

/-- Row-wise normalization cancels the scalar factor $(1 - \gamma)^{-1}$ in
$(\Pi_{\mathrm{PPR}})^{-1} P^s = (1 - \gamma)^{-1} (I - \gamma \tilde{A}) P^s$ whenever `γ ≠ 1` and
`pprKernel γ A_tilde` is invertible. -/
theorem rowNormalize_pprMatrix_inv_mul [Fintype V] [DecidableEq V] [Fintype Y] {γ : ℝ}
    (hγ : γ ≠ 1) {A_tilde : Matrix V V ℝ} (hU : IsUnit (pprKernel γ A_tilde))
    (Ps : Matrix V Y ℝ) (i : V) :
    rowNormalize (((pprMatrix γ A_tilde)⁻¹ * Ps) i) =
      rowNormalize ((pprKernel γ A_tilde * Ps) i) := by
  have hrow : ((pprMatrix γ A_tilde)⁻¹ * Ps) i = (1 - γ)⁻¹ • ((pprKernel γ A_tilde * Ps) i) := by
    rw [pprMatrix_inv_eq hγ hU, Matrix.smul_mul]; rfl
  rw [hrow, rowNormalize_smul (inv_ne_zero (sub_ne_zero.mpr hγ.symm))]

/-- Row-normalized KL divergence is invariant to dropping the $(1 - \gamma)^{-1}$ factor from
$(\Pi_{\mathrm{PPR}})^{-1} P^s$ whenever `γ ≠ 1` and `pprKernel γ A_tilde` is invertible. -/
theorem klDivMatrix_rowNormalize_pprMatrix_inv_mul [Fintype V] [DecidableEq V] [Fintype Y]
    {γ : ℝ} (hγ : γ ≠ 1) {A_tilde : Matrix V V ℝ} (hU : IsUnit (pprKernel γ A_tilde))
    (Ps Pt : Matrix V Y ℝ) :
    klDivMatrix (fun i ↦ rowNormalize (((pprMatrix γ A_tilde)⁻¹ * Ps) i))
        (fun i ↦ rowNormalize (Pt i)) =
      klDivMatrix (fun i ↦ rowNormalize ((pprKernel γ A_tilde * Ps) i))
        (fun i ↦ rowNormalize (Pt i)) := by
  congr 1; ext i c
  exact congr_fun (rowNormalize_pprMatrix_inv_mul hγ hU Ps i) c

/-- Skip-connection decomposition of the `InvKD` propagation matrix:
$2 I - \gamma \tilde{A} = I + (I - \gamma \tilde{A})$. -/
theorem invPropMatrix_eq_one_add_pprKernel [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ) :
    invPropMatrix γ A_tilde = 1 + pprKernel γ A_tilde := by
  ext i j; simp only [invPropMatrix_apply, Matrix.add_apply, pprKernel_apply]; ring

/-- At `γ = 1`, `invPropMatrix 1 A_tilde` equals $I + L = I + (I - \tilde{A})$. -/
theorem invPropMatrix_one_eq_one_add_propLapMatrix [DecidableEq V] (A_tilde : Matrix V V ℝ) :
    invPropMatrix 1 A_tilde = 1 + propLapMatrix A_tilde := by
  rw [invPropMatrix_eq_one_add_pprKernel, pprKernel_one]

/-- One `P&D` recursive step equals left-multiplication by `pndStepMatrix γ A_tilde`. -/
theorem pndStep_eq_pndStepMatrix_mul [Fintype V] [DecidableEq V] (γ : ℝ)
    (A_tilde : Matrix V V ℝ) (P : Matrix V Y ℝ) :
    pndStep γ A_tilde P = pndStepMatrix γ A_tilde * P := by
  rw [pndStep_def, pndStepMatrix_def, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul]

/-- Step-`(T + 1)` unfolding of `pndPropagate`. -/
theorem pndPropagate_succ [Fintype V] (γ : ℝ) (A_tilde : Matrix V V ℝ) (T : ℕ)
    (Pt : Matrix V Y ℝ) :
    pndPropagate γ A_tilde (T + 1) Pt = pndStep γ A_tilde (pndPropagate γ A_tilde T Pt) := by
  rw [pndPropagate_def, pndPropagate_def, Function.iterate_succ_apply']

/-- Single-step specialization `pndPropagate γ A_tilde 1 Pt = pndStep γ A_tilde Pt`. -/
theorem pndPropagate_one [Fintype V] (γ : ℝ) (A_tilde : Matrix V V ℝ) (Pt : Matrix V Y ℝ) :
    pndPropagate γ A_tilde 1 Pt = pndStep γ A_tilde Pt := by
  rw [pndPropagate_succ, pndPropagate_zero]

/-- Closed-form matrix-power representation of `T`-step `P&D` propagation:
$\bar{\Pi}(P^t, \tilde{A}) = (\gamma \tilde{A} + (1 - \gamma) I)^T P^t$. -/
theorem pndPropagate_eq_pow_mul [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (T : ℕ) (Pt : Matrix V Y ℝ) :
    pndPropagate γ A_tilde T Pt = (pndStepMatrix γ A_tilde) ^ T * Pt := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pndPropagate_succ, ih, pndStep_eq_pndStepMatrix_mul, ← Matrix.mul_assoc, ← pow_succ']

/-- Truncated Neumann series identity for `pprKernel`:
$(I - \gamma \tilde{A}) \sum_{k=0}^{T-1} (\gamma \tilde{A})^k = I - (\gamma \tilde{A})^T$. -/
theorem pprKernel_mul_geom_sum [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (T : ℕ) :
    pprKernel γ A_tilde * (∑ k ∈ Finset.range T, (γ • A_tilde) ^ k) =
      1 - (γ • A_tilde) ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Matrix.mul_add, ih]
    have hterm : pprKernel γ A_tilde * (γ • A_tilde) ^ T =
        (γ • A_tilde) ^ T - (γ • A_tilde) ^ (T + 1) := by
      rw [pprKernel_def, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
    rw [hterm, sub_add_sub_cancel]

/-- If `A_tilde` is row-stochastic and every row of `P` sums to `1`, then every row of
`pndStep γ A_tilde P` sums to `1`. -/
theorem sum_pndStep_row_eq_one [Fintype V] [Fintype Y] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (P : Matrix V Y ℝ) (hA : ∀ i : V, ∑ j : V, A_tilde i j = 1)
    (hP : ∀ i : V, ∑ c : Y, P i c = 1) (i : V) :
    ∑ c : Y, pndStep γ A_tilde P i c = 1 := by
  simp only [pndStep_apply, sum_add_distrib, ← mul_sum]
  have hsum : ∑ c : Y, ∑ j : V, A_tilde i j * P j c = 1 := by
    rw [sum_comm]; simp_rw [← mul_sum, hP, mul_one, hA i]
  rw [hsum, hP i]; ring

/-- If `A_tilde` is row-stochastic and every row of `Pt` sums to `1`, then every row of
`pndPropagate γ A_tilde T Pt` sums to `1` for all `T : ℕ`. -/
theorem sum_pndPropagate_row_eq_one [Fintype V] [Fintype Y] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (T : ℕ) (Pt : Matrix V Y ℝ) (hA : ∀ i : V, ∑ j : V, A_tilde i j = 1)
    (hPt : ∀ i : V, ∑ c : Y, Pt i c = 1) (i : V) :
    ∑ c : Y, pndPropagate γ A_tilde T Pt i c = 1 := by
  induction T generalizing i with
  | zero => rw [pndPropagate_zero]; exact hPt i
  | succ T ih =>
    rw [pndPropagate_succ]
    exact sum_pndStep_row_eq_one γ A_tilde (pndPropagate γ A_tilde T Pt) hA ih i

/-- For `γ ∈ [0, 1]` and entrywise nonnegative `A_tilde` and `P`, `pndStep` preserves entrywise
nonnegativity. -/
theorem pndStep_nonneg [Fintype V] {γ : ℝ} {A_tilde : Matrix V V ℝ} {P : Matrix V Y ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hA : ∀ i j : V, 0 ≤ A_tilde i j)
    (hP : ∀ i : V, ∀ c : Y, 0 ≤ P i c) (i : V) (c : Y) :
    0 ≤ pndStep γ A_tilde P i c := by
  rw [pndStep_apply]
  have h1 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁
  have h2 : 0 ≤ ∑ j : V, A_tilde i j * P j c :=
    sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hP j c)
  have h3 := hP i c
  positivity

/-- For `γ ∈ [0, 1]` and entrywise nonnegative `A_tilde` and `Pt`, `pndPropagate` is entrywise
nonnegative for all `T : ℕ`. -/
theorem pndPropagate_nonneg [Fintype V] {γ : ℝ} {A_tilde : Matrix V V ℝ} (T : ℕ)
    {Pt : Matrix V Y ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hA : ∀ i j : V, 0 ≤ A_tilde i j)
    (hPt : ∀ i : V, ∀ c : Y, 0 ≤ Pt i c) (i : V) (c : Y) :
    0 ≤ pndPropagate γ A_tilde T Pt i c := by
  induction T generalizing i c with
  | zero => rw [pndPropagate_zero]; exact hPt i c
  | succ T ih =>
    rw [pndPropagate_succ]
    exact pndStep_nonneg hγ₀ hγ₁ hA ih i c

/-- At `T = 0` steps, `pndLoss` reduces to `klDivMatrix Ps Pt`. -/
@[simp]
theorem pndLoss_zero [Fintype V] [Fintype Y] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (Ps Pt : Matrix V Y ℝ) :
    pndLoss γ A_tilde 0 Ps Pt = klDivMatrix Ps Pt := by
  rw [pndLoss_def, pndPropagate_zero]

/-- Step-`(T + 1)` unfolding of `pndFixPropagate`. -/
theorem pndFixPropagate_succ [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (V_T : Finset V) (T : ℕ) (Pt : Matrix V Y ℝ) :
    pndFixPropagate γ A_tilde V_T (T + 1) Pt =
      pndFixStep γ A_tilde V_T Pt (pndFixPropagate γ A_tilde V_T T Pt) := by
  rw [pndFixPropagate_def, pndFixPropagate_def, Function.iterate_succ_apply']

/-- In `P&D-fix`, every training node `j ∈ V_T` retains its initial teacher probability row `Pt j`
after any number of propagation iterations `T : ℕ`. -/
@[simp]
theorem pndFixPropagate_apply_of_mem [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    {V_T : Finset V} (T : ℕ) (Pt : Matrix V Y ℝ) {j : V} (hj : j ∈ V_T) :
    pndFixPropagate γ A_tilde V_T T Pt j = Pt j := by
  induction T with
  | zero => rw [pndFixPropagate_zero]
  | succ T _ => ext c; rw [pndFixPropagate_succ, pndFixStep_apply_of_mem _ _ _ _ hj]

/-- When `V_T` is empty, `pndFixPropagate` coincides with `pndPropagate`. -/
@[simp]
theorem pndFixPropagate_empty [Fintype V] [DecidableEq V] (γ : ℝ) (A_tilde : Matrix V V ℝ)
    (T : ℕ) (Pt : Matrix V Y ℝ) :
    pndFixPropagate γ A_tilde ∅ T Pt = pndPropagate γ A_tilde T Pt := by
  have hstep : pndFixStep γ A_tilde ∅ Pt = pndStep γ A_tilde := by ext P i c; simp
  rw [pndFixPropagate_def, pndPropagate_def, hstep]

/-- If `A_tilde` is row-stochastic and every row of `Pt` and `P` sums to `1`, then every row of
`pndFixStep γ A_tilde V_T Pt P` sums to `1`. -/
theorem sum_pndFixStep_row_eq_one [Fintype V] [DecidableEq V] [Fintype Y] (γ : ℝ)
    (A_tilde : Matrix V V ℝ) (V_T : Finset V) (Pt P : Matrix V Y ℝ)
    (hA : ∀ i : V, ∑ j : V, A_tilde i j = 1) (hPt : ∀ i : V, ∑ c : Y, Pt i c = 1)
    (hP : ∀ i : V, ∑ c : Y, P i c = 1) (i : V) :
    ∑ c : Y, pndFixStep γ A_tilde V_T Pt P i c = 1 := by
  by_cases hi : i ∈ V_T
  · simp [hi, hPt i]
  · simp only [pndFixStep_apply_of_notMem _ _ _ _ hi]
    exact sum_pndStep_row_eq_one γ A_tilde P hA hP i

/-- If `A_tilde` is row-stochastic and every row of `Pt` sums to `1`, then every row of
`pndFixPropagate γ A_tilde V_T T Pt` sums to `1` for all `T : ℕ`. -/
theorem sum_pndFixPropagate_row_eq_one [Fintype V] [DecidableEq V] [Fintype Y] (γ : ℝ)
    (A_tilde : Matrix V V ℝ) (V_T : Finset V) (T : ℕ) (Pt : Matrix V Y ℝ)
    (hA : ∀ i : V, ∑ j : V, A_tilde i j = 1) (hPt : ∀ i : V, ∑ c : Y, Pt i c = 1) (i : V) :
    ∑ c : Y, pndFixPropagate γ A_tilde V_T T Pt i c = 1 := by
  induction T generalizing i with
  | zero => rw [pndFixPropagate_zero]; exact hPt i
  | succ T ih =>
    rw [pndFixPropagate_succ]
    exact sum_pndFixStep_row_eq_one γ A_tilde V_T Pt _ hA hPt ih i

/-- For `γ ∈ [0, 1]` and entrywise nonnegative `A_tilde`, `Pt`, and `P`, `pndFixStep` preserves
entrywise nonnegativity. -/
theorem pndFixStep_nonneg [Fintype V] [DecidableEq V] {γ : ℝ} {A_tilde : Matrix V V ℝ}
    (V_T : Finset V) {Pt P : Matrix V Y ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hA : ∀ i j : V, 0 ≤ A_tilde i j) (hPt : ∀ i : V, ∀ c : Y, 0 ≤ Pt i c)
    (hP : ∀ i : V, ∀ c : Y, 0 ≤ P i c) (i : V) (c : Y) :
    0 ≤ pndFixStep γ A_tilde V_T Pt P i c := by
  by_cases hi : i ∈ V_T
  · simp [hi, hPt i c]
  · rw [pndFixStep_apply_of_notMem _ _ _ _ hi]
    exact pndStep_nonneg hγ₀ hγ₁ hA hP i c

/-- For `γ ∈ [0, 1]` and entrywise nonnegative `A_tilde` and `Pt`, `pndFixPropagate` is entrywise
nonnegative for all `T : ℕ`. -/
theorem pndFixPropagate_nonneg [Fintype V] [DecidableEq V] {γ : ℝ} {A_tilde : Matrix V V ℝ}
    (V_T : Finset V) (T : ℕ) {Pt : Matrix V Y ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hA : ∀ i j : V, 0 ≤ A_tilde i j) (hPt : ∀ i : V, ∀ c : Y, 0 ≤ Pt i c) (i : V) (c : Y) :
    0 ≤ pndFixPropagate γ A_tilde V_T T Pt i c := by
  induction T generalizing i c with
  | zero => rw [pndFixPropagate_zero]; exact hPt i c
  | succ T ih =>
    rw [pndFixPropagate_succ]
    exact pndFixStep_nonneg V_T hγ₀ hγ₁ hA hPt ih i c

end

end Papers.arxiv_2311_17781
