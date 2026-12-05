module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AverageSmoothness
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Network State Spaces, Averaging Matrices, and Spectral Mixing Bounds

This module formalizes the network decision spaces, consensus orthogonal projection,
block-maximum norm, graph-compatible symmetric stochastic averaging matrices, the Metropolis
and lazy positive-definite averaging matrix constructions, the spectral mixing factor
$\beta = \max\{|\lambda_2(W)|, |\lambda_n(W)|\}$, and the Kronecker mixing operator
$\mathbf{W} = W \otimes I_d$ for `arXiv:2312.06508v2`
(`arxiv.tex`, Notation, Section II, Section IV, and
Appendices B, C, H).

All results in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Formalization notes: None in this module.
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace Matrix

/-! ### State Spaces, Block-Max Norm, and Consensus Projection -/

/-- Local decision space $\mathbb{R}^d$ at each network node. -/
abbrev LocalSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Stacked network state space $\mathbb{R}^{nd}$ equipped with the $\ell_2$ inner product. -/
abbrev NetState (n d : ℕ) := PiLp 2 (fun _ : Fin n ↦ LocalSpace d)

section StateSpace
variable {n d : ℕ}

/-- Block-wise maximum norm $\|\mathbf{x}\|_\infty^b = \max_i \|x_i\|$ on stacked states. -/
noncomputable def blockMaxNorm (x : NetState n d) : ℝ := ‖WithLp.ofLp x‖

theorem blockMaxNorm_def (x : NetState n d) : blockMaxNorm x = ‖WithLp.ofLp x‖ := by rfl

theorem blockMaxNorm_nonneg (x : NetState n d) : 0 ≤ blockMaxNorm x :=
  norm_nonneg (WithLp.ofLp x)

@[simp] theorem blockMaxNorm_zero : blockMaxNorm (0 : NetState n d) = 0 := by simp [blockMaxNorm]

@[simp] theorem blockMaxNorm_neg (x : NetState n d) : blockMaxNorm (-x) = blockMaxNorm x := by
  simp [blockMaxNorm]

theorem blockMaxNorm_sub_comm (x y : NetState n d) :
    blockMaxNorm (x - y) = blockMaxNorm (y - x) := by
  simpa [blockMaxNorm] using norm_sub_rev (WithLp.ofLp x) (WithLp.ofLp y)

theorem blockMaxNorm_triangle (x y : NetState n d) :
    blockMaxNorm (x + y) ≤ blockMaxNorm x + blockMaxNorm y := by
  simpa [blockMaxNorm] using norm_add_le (WithLp.ofLp x) (WithLp.ofLp y)

theorem norm_node_le_blockMaxNorm (x : NetState n d) (i : Fin n) : ‖x i‖ ≤ blockMaxNorm x :=
  norm_le_pi_norm (WithLp.ofLp x) i

theorem blockMaxNorm_le_iff {x : NetState n d} {c : ℝ} (hc : 0 ≤ c) :
    blockMaxNorm x ≤ c ↔ ∀ i, ‖x i‖ ≤ c :=
  pi_norm_le_iff_of_nonneg hc

@[simp] theorem blockMaxNorm_eq_zero_iff {x : NetState n d} : blockMaxNorm x = 0 ↔ x = 0 := by
  rw [blockMaxNorm, norm_eq_zero, WithLp.ofLp_eq_zero]

theorem blockMaxNorm_eq_sup' [NeZero n] (x : NetState n d) :
    blockMaxNorm x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖x i‖) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ norm_node_le_blockMaxNorm x i)
  have h0 := (norm_nonneg (x 0)).trans (Finset.le_sup' (fun i ↦ ‖x i‖) (Finset.mem_univ 0))
  exact (blockMaxNorm_le_iff h0).mpr fun i ↦ Finset.le_sup' (fun j ↦ ‖x j‖) (Finset.mem_univ i)

theorem tendsto_netState_iff_ofLp {α : Type*} {l : Filter α}
    {u : α → NetState n d} {x : NetState n d} :
    Filter.Tendsto u l (nhds x) ↔
      Filter.Tendsto (fun a ↦ WithLp.ofLp (u a)) l (nhds (WithLp.ofLp x)) :=
  ⟨fun h ↦ ((PiLp.continuous_ofLp 2 _).tendsto x).comp h,
    fun h ↦ ((PiLp.continuous_toLp 2 _).tendsto (WithLp.ofLp x)).comp h⟩

theorem tendsto_netState_iff_blockMaxNorm {α : Type*} {l : Filter α}
    {u : α → NetState n d} {x : NetState n d} :
    Filter.Tendsto u l (nhds x) ↔ Filter.Tendsto (fun a ↦ blockMaxNorm (u a - x)) l (nhds 0) := by
  rw [tendsto_netState_iff_ofLp, tendsto_iff_norm_sub_tendsto_zero]; rfl

/-- Consensus network state $\mathbf{1}_n \otimes z$ repeating $z \in \mathbb{R}^d$. -/
abbrev consensusVec (n : ℕ) {d : ℕ} (z : LocalSpace d) : NetState n d :=
  Optimization.consensusVec (Fin n) z

theorem consensusVec_def (n : ℕ) {d : ℕ} (z : LocalSpace d) :
    consensusVec n z = WithLp.toLp 2 (fun _ : Fin n ↦ z) :=
  Optimization.consensusVec_def (Fin n) z

theorem consensusVec_apply (n : ℕ) {d : ℕ} (z : LocalSpace d) (i : Fin n) :
    consensusVec n z i = z :=
  Optimization.consensusVec_apply (Fin n) z i

/-- Node-wise arithmetic mean $\bar{x} = \frac{1}{n}\sum_{i=1}^n x_i$. -/
noncomputable abbrev avgNode (x : NetState n d) : LocalSpace d := Optimization.meanVec x

theorem avgNode_def (x : NetState n d) : avgNode x = (n : ℝ)⁻¹ • ∑ i : Fin n, x i := by
  rw [avgNode, Optimization.meanVec_def, Fintype.card_fin]

theorem avgNode_consensusVec [NeZero n] (z : LocalSpace d) :
    avgNode (consensusVec n z) = z :=
  Optimization.meanVec_consensusVec (Fin n) z

/-- Orthogonal projection $\bar{\mathbf{x}} = \mathbf{1}_n \otimes \bar{x}$ onto consensus. -/
noncomputable abbrev consensusProj (x : NetState n d) : NetState n d :=
  Optimization.consensusVec (Fin n) (Optimization.meanVec x)

theorem consensusProj_def (x : NetState n d) : consensusProj x = consensusVec n (avgNode x) :=
  rfl

theorem consensusProj_apply (x : NetState n d) (i : Fin n) : consensusProj x i = avgNode x :=
  consensusVec_apply n (avgNode x) i

theorem consensusProj_consensusVec [NeZero n] (z : LocalSpace d) :
    consensusProj (consensusVec n z) = consensusVec n z := by
  rw [consensusProj_def, avgNode_consensusVec]

theorem consensusProj_idem [NeZero n] (x : NetState n d) :
    consensusProj (consensusProj x) = consensusProj x :=
  consensusProj_consensusVec (avgNode x)

theorem sum_sub_avgNode [NeZero n] (x : NetState n d) :
    ∑ i : Fin n, (x i - avgNode x) = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, avgNode_def, smul_inv_smul₀ hn, sub_self]

theorem inner_sub_consensusProj_consensusVec [NeZero n] (x : NetState n d) (z : LocalSpace d) :
    ⟪x - consensusProj x, consensusVec n z⟫_ℝ = 0 :=
  Optimization.inner_sub_consensusVec_meanVec x z

theorem norm_sub_consensusProj_sq [NeZero n] (x : NetState n d) :
    ‖x - consensusProj x‖ ^ 2 = ‖x‖ ^ 2 - (n : ℝ) * ‖avgNode x‖ ^ 2 := by
  simpa [Fintype.card_fin] using Optimization.norm_sub_consensusVec_meanVec_sq x

theorem norm_sub_consensusProj_le [NeZero n] (x : NetState n d) :
    ‖x - consensusProj x‖ ≤ ‖x‖ :=
  Optimization.norm_sub_consensusVec_meanVec_le x

theorem norm_sub_consensusProj_le_norm_sub_consensusVec [NeZero n]
    (x : NetState n d) (z : LocalSpace d) :
    ‖x - consensusProj x‖ ≤ ‖x - consensusVec n z‖ := by
  have hd : x - consensusVec n z = (x - consensusProj x) + consensusVec n (avgNode x - z) :=
    PiLp.ext fun i ↦ by simp
  have hsq : ‖x - consensusProj x‖ ^ 2 ≤ ‖x - consensusVec n z‖ ^ 2 := by
    rw [hd, norm_add_sq_real, inner_sub_consensusProj_consensusVec x (avgNode x - z)]
    linarith [sq_nonneg ‖consensusVec n (avgNode x - z)‖]
  nlinarith [norm_nonneg (x - consensusProj x), norm_nonneg (x - consensusVec n z)]

theorem norm_node_sub_avgNode_le (x : NetState n d) (i : Fin n) :
    ‖x i - avgNode x‖ ≤ ‖x - consensusProj x‖ := by
  simpa using PiLp.norm_apply_le (x - consensusProj x) i

end StateSpace

/-! ### Averaging Matrices, Metropolis Weights, and Lazy Positive-Definite Matrices -/

/-- A matrix $W \in \mathbb{R}^{n \times n}$ is an averaging matrix associated with $G$ if it is
entrywise nonnegative, symmetric, row-stochastic, and vanishes off-diagonally iff non-adjacent. -/
@[expose]
def IsAveragingMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ W.IsSymm ∧ (∀ i, ∑ j, W i j = 1) ∧
    (∀ i j, W i j = 0 ↔ ¬ G.Adj i j ∧ i ≠ j)

theorem isAveragingMatrix_iff {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} :
    IsAveragingMatrix G W ↔
      (∀ i j, 0 ≤ W i j) ∧ W.IsSymm ∧ (∀ i, ∑ j, W i j = 1) ∧
        (∀ i j, W i j = 0 ↔ ¬ G.Adj i j ∧ i ≠ j) :=
  Iff.rfl

namespace IsAveragingMatrix
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}

theorem nonneg (hW : IsAveragingMatrix G W) : ∀ i j, 0 ≤ W i j := hW.1

theorem isSymm (hW : IsAveragingMatrix G W) : W.IsSymm := hW.2.1

theorem row_sum (hW : IsAveragingMatrix G W) : ∀ i, ∑ j, W i j = 1 := hW.2.2.1

theorem eq_zero_iff (hW : IsAveragingMatrix G W) :
    ∀ i j, W i j = 0 ↔ ¬ G.Adj i j ∧ i ≠ j := hW.2.2.2

theorem isHermitian (hW : IsAveragingMatrix G W) : W.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hW.isSymm.eq]

theorem col_sum (hW : IsAveragingMatrix G W) (j : Fin n) : ∑ i, W i j = 1 := by
  simp_rw [← hW.isSymm.apply _ j]; exact hW.row_sum j

theorem mem_doublyStochastic (hW : IsAveragingMatrix G W) : W ∈ doublyStochastic ℝ (Fin n) :=
  mem_doublyStochastic_iff_sum.mpr ⟨hW.nonneg, hW.row_sum, hW.col_sum⟩

theorem diag_pos (hW : IsAveragingMatrix G W) (i : Fin n) : 0 < W i i :=
  lt_of_le_of_ne (hW.nonneg i i) fun h ↦ ((hW.eq_zero_iff i i).mp h.symm).2 rfl

theorem pos_of_adj (hW : IsAveragingMatrix G W) {i j : Fin n} (hadj : G.Adj i j) : 0 < W i j :=
  lt_of_le_of_ne (hW.nonneg i j) fun h ↦ ((hW.eq_zero_iff i j).mp h.symm).1 hadj

theorem le_one (hW : IsAveragingMatrix G W) (i j : Fin n) : W i j ≤ 1 := by
  rw [← hW.row_sum i]; exact Finset.single_le_sum (fun k _ ↦ hW.nonneg i k) (Finset.mem_univ j)

theorem diag_lt_one (hW : IsAveragingMatrix G W) (hn : 2 ≤ n) (hG : G.Connected) (i : Fin n) :
    W i i < 1 := by
  have hex : ∃ j : Fin n, G.Adj i j := by
    by_contra hno; push Not at hno
    let k : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hki : k ≠ i := fun hEq ↦ by
      have hval := congrArg Fin.val hEq
      by_cases hi0 : i.val = 0 <;> simp [k, hi0] at hval; omega
    have hreach := (SimpleGraph.reachable_iff_reflTransGen i k).mp (hG i k)
    have heq : ∀ u, Relation.ReflTransGen G.Adj i u → u = i := fun u hu ↦ by
      induction hu with
      | refl => rfl
      | tail _ hadj ih => subst ih; exact (hno _ hadj).elim
    exact hki (heq k hreach)
  rcases hex with ⟨j, hadj⟩
  have hle : W i i + W i j ≤ ∑ l : Fin n, W i l := by
    simpa [Finset.sum_pair (G.ne_of_adj hadj)] using
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset (Fin n)))
        fun l _ _ ↦ hW.nonneg i l
  linarith [hW.pos_of_adj hadj, hW.row_sum i]

end IsAveragingMatrix

/-- Metropolis averaging matrix associated with $G$, with off-diagonal edge weights
$1 / (\max(\deg(i), \deg(j)) + 1)$ and complementary diagonal weights. -/
noncomputable def metropolisMatrix {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if i = j then
      1 - ∑ k ∈ Finset.univ.erase i,
        @ite ℝ (G.Adj i k) (Classical.propDecidable _)
          (1 / ((max (G.neighborSet i).ncard (G.neighborSet k).ncard : ℝ) + 1)) 0
    else
      @ite ℝ (G.Adj i j) (Classical.propDecidable _)
        (1 / ((max (G.neighborSet i).ncard (G.neighborSet j).ncard : ℝ) + 1)) 0

theorem metropolisMatrix_diag {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    metropolisMatrix G i i = 1 - ∑ j ∈ Finset.univ.erase i, metropolisMatrix G i j := by
  simp only [metropolisMatrix, ↓reduceIte]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]

theorem metropolisMatrix_offDiag_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin n}
    (hadj : G.Adj i j) :
    metropolisMatrix G i j =
      1 / ((max (G.neighborSet i).ncard (G.neighborSet j).ncard : ℝ) + 1) := by
  simp [metropolisMatrix, G.ne_of_adj hadj, hadj]

theorem metropolisMatrix_offDiag_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (hnadj : ¬ G.Adj i j) : metropolisMatrix G i j = 0 := by
  simp [metropolisMatrix, hij, hnadj]

theorem isAveragingMatrix_metropolisMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsAveragingMatrix G (metropolisMatrix G) := by
  classical
  have hdiag_pos : ∀ i : Fin n, 0 < metropolisMatrix G i i := fun i ↦ by
    rw [metropolisMatrix_diag]
    have hsub : ∑ j ∈ Finset.univ.erase i, metropolisMatrix G i j =
        ∑ j ∈ G.neighborFinset i, 1 / ((max (G.degree i) (G.degree j) : ℝ) + 1) := by
      rw [← Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((G.mem_neighborFinset i j).mp hj)).symm, Finset.mem_univ j⟩)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [metropolisMatrix_offDiag_of_adj G ((G.mem_neighborFinset i j).mp hj),
          G.ncard_neighborSet, G.ncard_neighborSet]
      · exact fun j hj hnot ↦ metropolisMatrix_offDiag_of_not_adj G
          (Finset.ne_of_mem_erase hj).symm (by simpa [SimpleGraph.mem_neighborFinset] using hnot)
    rw [hsub]
    have hdeg_pos : (0 : ℝ) < (G.degree i : ℝ) + 1 := by positivity
    have hsum_le : (∑ j ∈ G.neighborFinset i, 1 / ((max (G.degree i) (G.degree j) : ℝ) + 1)) ≤
        (G.degree i : ℝ) / ((G.degree i : ℝ) + 1) :=
      (Finset.sum_le_sum fun j _ ↦ one_div_le_one_div_of_le hdeg_pos
        (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1)).trans_eq
        (by simp [SimpleGraph.card_neighborFinset_eq_degree, div_eq_mul_inv])
    linarith [(div_lt_one hdeg_pos).mpr (by linarith : (G.degree i : ℝ) < (G.degree i : ℝ) + 1)]
  refine ⟨fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; exact (hdiag_pos i).le
    · by_cases hadj : G.Adj i j
      · rw [metropolisMatrix_offDiag_of_adj G hadj]; positivity
      · rw [metropolisMatrix_offDiag_of_not_adj G hij hadj]
  · by_cases hij : i = j
    · subst hij; rfl
    · by_cases hadj : G.Adj j i
      · simp only [Matrix.transpose_apply, metropolisMatrix_offDiag_of_adj G hadj,
          metropolisMatrix_offDiag_of_adj G hadj.symm, max_comm]
      · simp only [Matrix.transpose_apply, metropolisMatrix_offDiag_of_not_adj G (Ne.symm hij) hadj,
          metropolisMatrix_offDiag_of_not_adj G hij (mt SimpleGraph.Adj.symm hadj)]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), metropolisMatrix_diag]; ring
  · by_cases hij : i = j
    · subst hij; simp [(hdiag_pos i).ne']
    · by_cases hadj : G.Adj i j
      · rw [metropolisMatrix_offDiag_of_adj G hadj]
        simp only [hadj, not_true_eq_false, false_and, iff_false]
        exact ne_of_gt (by positivity)
      · simp [metropolisMatrix_offDiag_of_not_adj G hij hadj, hadj, hij]

/-- Lazy averaging matrix $(W + I) / 2$, guaranteeing strict positive definiteness. -/
noncomputable def lazyMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (W + 1)

theorem lazyMatrix_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    lazyMatrix W = (1 / 2 : ℝ) • (W + 1) := by rfl

@[simp] theorem lazyMatrix_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    lazyMatrix W i j = (1 / 2 : ℝ) * (W i j + (1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
  simp [lazyMatrix]

theorem IsAveragingMatrix.lazy {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsAveragingMatrix G W) : IsAveragingMatrix G (lazyMatrix W) := by
  refine ⟨fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [lazyMatrix_apply]
    have h1 : (0 : ℝ) ≤ (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    linarith [hW.nonneg i j]
  · simp only [Matrix.transpose_apply, lazyMatrix_apply, Matrix.one_apply, hW.isSymm.apply j i,
      eq_comm]
  · simp_rw [lazyMatrix_apply, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hW.row_sum i]
    have hone : ∑ x : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i x = 1 := by simp [Matrix.one_apply]
    rw [hone]; ring
  · rw [lazyMatrix_apply]
    by_cases hij : i = j
    · subst hij; have hne : W i i + 1 ≠ 0 := by linarith [hW.diag_pos i]
      simp [hne]
    · rw [Matrix.one_apply_ne hij, add_zero, mul_eq_zero]; simpa using hW.eq_zero_iff i j

private theorem quadForm_stochastic_sum {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) (s : ℝ) (x : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, W i j * (x i + s * x j) ^ 2 =
      (1 + s ^ 2) * (x ⬝ᵥ x) + 2 * s * (x ⬝ᵥ (W *ᵥ x)) := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, W i j * (x i) ^ 2 = x ⬝ᵥ x := by
    simp_rw [← Finset.sum_mul, hW.row_sum, one_mul, dotProduct, sq]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, W i j * (x j) ^ 2 = x ⬝ᵥ x := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hW.col_sum, one_mul, dotProduct, sq]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, W i j * (x i * x j) = x ⬝ᵥ (W *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    ∑ i, ∑ j, W i j * (x i + s * x j) ^ 2
        = (∑ i, ∑ j, W i j * (x i) ^ 2) + 2 * s * (∑ i, ∑ j, W i j * (x i * x j)) +
            s ^ 2 * (∑ i, ∑ j, W i j * (x j) ^ 2) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (1 + s ^ 2) * (x ⬝ᵥ x) + 2 * s * (x ⬝ᵥ (W *ᵥ x)) := by rw [h1, h2, h3]; ring

theorem IsAveragingMatrix.posDef_lazy {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) : (lazyMatrix W).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hW.lazy.isHermitian fun x hx ↦ ?_
  have hex : ∃ i : Fin n, x i ≠ 0 := by contrapose! hx; ext i; exact hx i
  rcases hex with ⟨i₀, hi₀⟩
  have hquad : star x ⬝ᵥ (lazyMatrix W *ᵥ x) =
      (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j * (x i + 1 * x j) ^ 2 := by
    have hq := quadForm_stochastic_sum hW 1 x
    simp only [star_trivial, lazyMatrix, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]; linarith
  rw [hquad]
  have hterm : 0 < W i₀ i₀ * (x i₀ + 1 * x i₀) ^ 2 :=
    mul_pos (hW.diag_pos i₀) (sq_pos_of_ne_zero (fun h ↦ hi₀ (by linarith)))
  have hrow : W i₀ i₀ * (x i₀ + 1 * x i₀) ^ 2 ≤ ∑ j : Fin n, W i₀ j * (x i₀ + 1 * x j) ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ W i₀ j * (x i₀ + 1 * x j) ^ 2)
      (fun j _ ↦ mul_nonneg (hW.nonneg i₀ j) (sq_nonneg _)) (Finset.mem_univ i₀)
  have hsum : (∑ j : Fin n, W i₀ j * (x i₀ + 1 * x j) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, W i j * (x i + 1 * x j) ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ ∑ j : Fin n, W i j * (x i + 1 * x j) ^ 2)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW.nonneg i j) (sq_nonneg _))
      (Finset.mem_univ i₀)
  linarith

/-! ### Spectral Mixing Parameter $\beta$ and Kronecker Mixing Operator $\mathbf{W}$ -/

/-- Spectral mixing factor $\beta = \max\{|\lambda_2(W)|, |\lambda_n(W)|\}$ for $n \ge 2$. -/
noncomputable def mixingBeta {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.IsHermitian) (hn : 2 ≤ n) : ℝ :=
  max |hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩|
    |hW.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩|

theorem mixingBeta_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) (hn : 2 ≤ n) :
    mixingBeta W hW hn =
      max |hW.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩|
        |hW.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩| := by rfl

theorem mixingBeta_nonneg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.IsHermitian) (hn : 2 ≤ n) : 0 ≤ mixingBeta W hW hn :=
  le_max_of_le_left (abs_nonneg _)

private noncomputable def onesEuclid (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

private theorem inner_sub_toEuclideanLin_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W) (u : EuclideanSpace ℝ (Fin n)) :
    2 * ⟪u - Matrix.toEuclideanLin W u, u⟫_ℝ =
      ∑ i : Fin n, ∑ j : Fin n, W i j * (u i - u j) ^ 2 := by
  have hq : ∑ i : Fin n, ∑ j : Fin n, W i j * (u i - u j) ^ 2 =
      2 * (u.ofLp ⬝ᵥ u.ofLp) - 2 * (u.ofLp ⬝ᵥ (W *ᵥ u.ofLp)) := by
    have h := quadForm_stochastic_sum hW (-1) u.ofLp
    have hlhs : (∑ i : Fin n, ∑ j : Fin n, W i j * (u i - u j) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, W i j * (u.ofLp i + -1 * u.ofLp j) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs, h]; ring
  have huu : u.ofLp ⬝ᵥ u.ofLp = ⟪u, u⟫_ℝ := by
    rw [PiLp.inner_apply]; simp only [dotProduct, RCLike.inner_apply, conj_trivial]
  have hWu : u.ofLp ⬝ᵥ (W *ᵥ u.ofLp) = ⟪Matrix.toEuclideanLin W u, u⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp only [Matrix.toLpLin_apply, dotProduct, RCLike.inner_apply, conj_trivial]
  rw [hq, huu, hWu, inner_sub_left]; ring

private theorem eigenvalues₀_le_one {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsAveragingMatrix G W)
    (k : Fin (Fintype.card (Fin n))) : hW.isHermitian.eigenvalues₀ k ≤ 1 := by
  let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
  let b := hSym.eigenvectorBasis finrank_euclideanSpace
  have heig : Matrix.toEuclideanLin W (b k) = (hW.isHermitian.eigenvalues₀ k) • b k :=
    hSym.apply_eigenvectorBasis finrank_euclideanSpace k
  have hinner1 : ⟪b k, b k⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
  have hnonneg : 0 ≤ 2 * ⟪b k - Matrix.toEuclideanLin W (b k), b k⟫_ℝ := by
    rw [inner_sub_toEuclideanLin_eq hW (b k)]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hW.nonneg i j) (sq_nonneg _)
  rw [heig, inner_sub_left, real_inner_smul_left, hinner1] at hnonneg; linarith

private theorem sorted_eigenbasis_props {n : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n) (hG : G.Connected) (hW : IsAveragingMatrix G W) :
    let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
    let b := hSym.eigenvectorBasis finrank_euclideanSpace
    let idx0 : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
    let idx1 : Fin (Fintype.card (Fin n)) := ⟨1, by rw [Fintype.card_fin]; omega⟩
    let idxLast : Fin (Fintype.card (Fin n)) := ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
    hW.isHermitian.eigenvalues₀ idx0 = 1 ∧ hW.isHermitian.eigenvalues₀ idx1 < 1 ∧
      -1 < hW.isHermitian.eigenvalues₀ idxLast ∧ ∃ c0 : ℝ, b idx0 = c0 • onesEuclid n := by
  intro hSym b idx0 idx1 idxLast
  have heig : ∀ k, Matrix.toEuclideanLin W (b k) = (hW.isHermitian.eigenvalues₀ k) • b k :=
    fun k ↦ hSym.apply_eigenvectorBasis finrank_euclideanSpace k
  have heq1_const : ∀ k, hW.isHermitian.eigenvalues₀ k = 1 → ∃ c : ℝ, b k = c • onesEuclid n := by
    intro k hk1
    have hsum : ∑ i : Fin n, ∑ j : Fin n, W i j * (b k i - b k j) ^ 2 = 0 := by
      have h0 : ⟪b k - Matrix.toEuclideanLin W (b k), b k⟫_ℝ = 0 := by
        rw [heig k, hk1, one_smul, sub_self, inner_zero_left]
      linarith [inner_sub_toEuclideanLin_eq hW (b k)]
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hW.nonneg i j) (sq_nonneg _)).mp hsum
    have hadj_eq : ∀ u v : Fin n, G.Adj u v → b k u = b k v := fun u v huv ↦ by
      have he := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hW.nonneg u j) (sq_nonneg _)).mp (hrow0 u (Finset.mem_univ u)) v
          (Finset.mem_univ v)
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (hW.pos_of_adj huv).ne')]
    let v0 : Fin n := ⟨0, by omega⟩
    refine ⟨b k v0, PiLp.ext fun i ↦ ?_⟩
    have hreach := (SimpleGraph.reachable_iff_reflTransGen v0 i).mp (hG v0 i)
    have hci : b k v0 = b k i := by
      induction hreach with
      | refl => rfl
      | tail _ hab ih => exact ih.trans (hadj_eq _ _ hab)
    simpa [onesEuclid] using hci.symm
  have hones_eig : Matrix.toEuclideanLin W (onesEuclid n) = onesEuclid n := PiLp.ext fun i ↦ by
    simp [onesEuclid, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hW.row_sum i]
  have hex_one : ∃ k, hW.isHermitian.eigenvalues₀ k = 1 := by
    by_contra hno; push Not at hno
    have hex_repr : ∃ k, b.repr (onesEuclid n) k ≠ 0 := by
      by_contra hall0; push Not at hall0
      have h0 : onesEuclid n = 0 := b.repr.injective (PiLp.ext fun k ↦ by simp [hall0 k])
      have : (1 : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h0
      norm_num at this
    rcases hex_repr with ⟨k, hk_ne⟩
    have hrepr : b.repr (Matrix.toEuclideanLin W (onesEuclid n)) k =
        hW.isHermitian.eigenvalues₀ k * b.repr (onesEuclid n) k := by
      rw [b.repr_apply_apply, b.repr_apply_apply, ← hSym (b k) (onesEuclid n), heig k,
        real_inner_smul_left]
    rw [hones_eig] at hrepr
    exact hno k (mul_right_cancel₀ hk_ne (by linarith))
  have hidx0 : hW.isHermitian.eigenvalues₀ idx0 = 1 := by
    rcases hex_one with ⟨k, hk⟩
    have hidx0_le : idx0 ≤ k := Fin.le_iff_val_le_val.mpr (Nat.zero_le k.val)
    have hge := hW.isHermitian.eigenvalues₀_antitone hidx0_le
    linarith [eigenvalues₀_le_one hW idx0]
  have hidx1 : hW.isHermitian.eigenvalues₀ idx1 < 1 := by
    refine lt_of_le_of_ne (eigenvalues₀_le_one hW idx1) fun h1 ↦ ?_
    rcases heq1_const idx0 hidx0 with ⟨c0, hc0⟩
    rcases heq1_const idx1 h1 with ⟨c1, hc1⟩
    have horth : ⟪b idx0, b idx1⟫_ℝ = 0 :=
      b.orthonormal.2 (by intro h; simpa [idx0, idx1] using congrArg Fin.val h)
    have hones_in : ⟪onesEuclid n, onesEuclid n⟫_ℝ = (n : ℝ) := by
      rw [PiLp.inner_apply]; simp [onesEuclid]
    rw [hc0, hc1, real_inner_smul_left, real_inner_smul_right, hones_in] at horth
    have hc0_ne : c0 ≠ 0 := fun h ↦ by
      have hn1 := b.orthonormal.1 idx0; rw [hc0, h, zero_smul, norm_zero] at hn1; norm_num at hn1
    have hc1_ne : c1 ≠ 0 := fun h ↦ by
      have hn1 := b.orthonormal.1 idx1; rw [hc1, h, zero_smul, norm_zero] at hn1; norm_num at hn1
    exact mul_ne_zero hc0_ne (mul_ne_zero hc1_ne (by positivity)) horth
  have hlast : -1 < hW.isHermitian.eigenvalues₀ idxLast := by
    have hbk_ne : (b idxLast).ofLp ≠ 0 := fun h0 ↦ by
      have hn1 := b.orthonormal.1 idxLast
      have hbz : b idxLast = 0 := WithLp.ofLp_injective 2 h0
      rw [hbz, norm_zero] at hn1; norm_num at hn1
    have hpd := hW.posDef_lazy.dotProduct_mulVec_pos hbk_ne
    have hmul : W *ᵥ (b idxLast).ofLp = (hW.isHermitian.eigenvalues₀ idxLast) • (b idxLast).ofLp :=
      congrArg WithLp.ofLp (heig idxLast)
    have hdot1 : (b idxLast).ofLp ⬝ᵥ (b idxLast).ofLp = 1 := by
      have hi : ⟪b idxLast, b idxLast⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 idxLast, one_pow]
      rw [PiLp.inner_apply] at hi
      simpa only [dotProduct, RCLike.inner_apply, conj_trivial] using hi
    simp only [star_trivial, lazyMatrix, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, hmul, dotProduct_smul, dotProduct_add, hdot1, smul_eq_mul] at hpd
    linarith
  exact ⟨hidx0, hidx1, hlast, heq1_const idx0 hidx0⟩

theorem mixingBeta_lt_one {n : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}
    (hn : 2 ≤ n) (hG : G.Connected) (hW : IsAveragingMatrix G W) :
    mixingBeta W hW.isHermitian hn < 1 := by
  obtain ⟨_, h1_lt, hlast_gt, _⟩ := sorted_eigenbasis_props hn hG hW
  have hmono : hW.isHermitian.eigenvalues₀ ⟨n - 1, by rw [Fintype.card_fin]; omega⟩ ≤
      hW.isHermitian.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ :=
    hW.isHermitian.eigenvalues₀_antitone (by simp only [Fin.mk_le_mk]; omega)
  rw [mixingBeta_def, max_lt_iff, abs_lt, abs_lt]
  exact ⟨⟨by linarith, h1_lt⟩, ⟨hlast_gt, by linarith⟩⟩

/-- Kronecker mixing operator $\mathbf{W} = W \otimes I_d$ on stacked network states. -/
noncomputable def mixOp {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    NetState n d →L[ℝ] NetState n d :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ LocalSpace d)
  e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      ∑ j : Fin n, W i j • ((ContinuousLinearMap.proj j).comp e.toContinuousLinearMap))

section MixOp
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ}

theorem mixOp_apply_eq (W : Matrix (Fin n) (Fin n) ℝ) (x : NetState n d) :
    mixOp W x = WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, W i j • x j) :=
  PiLp.ext fun i ↦ by simp [mixOp]

@[simp] theorem mixOp_apply (W : Matrix (Fin n) (Fin n) ℝ) (x : NetState n d) (i : Fin n) :
    mixOp W x i = ∑ j : Fin n, W i j • x j := by simp [mixOp]

@[simp] theorem mixOp_one :
    mixOp (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ (NetState n d) := by
  ext x : 1; exact PiLp.ext fun i ↦ by simp [Matrix.one_apply]

theorem mixOp_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    (mixOp (d := d) A).comp (mixOp B) = mixOp (A * B) := by
  ext x : 1; refine PiLp.ext fun i ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, mixOp_apply, Matrix.mul_apply,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem mixOp_symm_inner (hW : W.IsSymm) (x y : NetState n d) :
    ⟪mixOp W x, y⟫_ℝ = ⟪x, mixOp W y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [mixOp_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hW.apply j i]

theorem mixOp_consensusVec (hrow : ∀ i, ∑ j, W i j = 1) (z : LocalSpace d) :
    mixOp W (consensusVec n z) = consensusVec n z :=
  PiLp.ext fun i ↦ by simp [← Finset.sum_smul, hrow i]

theorem mixOp_consensusProj (hW : IsAveragingMatrix G W) (x : NetState n d) :
    mixOp W (consensusProj x) = consensusProj x :=
  mixOp_consensusVec hW.row_sum (avgNode x)

private noncomputable def coordSlice (c : Fin d) (x : NetState n d) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ x i c)

private theorem norm_sq_eq_sum_coordSlice (x : NetState n d) :
    ‖x‖ ^ 2 = ∑ c : Fin d, ‖coordSlice c x‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, coordSlice, Real.norm_eq_abs, sq_abs]; exact Finset.sum_comm

private theorem inner_eq_sum_coordSlice (x y : NetState n d) :
    ⟪x, y⟫_ℝ = ∑ c : Fin d, ⟪coordSlice c x, coordSlice c y⟫_ℝ := by
  simp only [PiLp.inner_apply, coordSlice]; exact Finset.sum_comm

private theorem coordSlice_mixOp (W : Matrix (Fin n) (Fin n) ℝ) (c : Fin d) (x : NetState n d) :
    coordSlice c (mixOp W x) = Matrix.toEuclideanLin W (coordSlice c x) :=
  PiLp.ext fun i ↦ by
    simp [coordSlice, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum]

theorem inner_sub_mixOp_eq (hW : IsAveragingMatrix G W) (x : NetState n d) :
    ⟪x, x - mixOp W x⟫_ℝ = (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * ‖x i - x j‖ ^ 2 := by
  rw [real_inner_comm, inner_eq_sum_coordSlice]
  have hlhs : ∀ c : Fin d, ⟪coordSlice c (x - mixOp W x), coordSlice c x⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i, ∑ j, W i j * (x i c - x j c) ^ 2 := fun c ↦ by
    have hsub : coordSlice c (x - mixOp W x) =
        coordSlice c x - Matrix.toEuclideanLin W (coordSlice c x) := by
      rw [← coordSlice_mixOp]; rfl
    have heq := inner_sub_toEuclideanLin_eq hW (coordSlice c x)
    dsimp only [coordSlice] at heq hsub ⊢
    rw [hsub]; linarith
  simp_rw [hlhs, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin d))]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

theorem inner_sub_mixOp_nonneg (hW : IsAveragingMatrix G W) (x : NetState n d) :
    0 ≤ ⟪x, x - mixOp W x⟫_ℝ := by
  rw [inner_sub_mixOp_eq hW x]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW.nonneg i j) (sq_nonneg _))

private theorem inner_onesEuclid_coordSlice_sub_consensusProj [NeZero n]
    (c : Fin d) (x : NetState n d) :
    ⟪onesEuclid n, coordSlice c (x - consensusProj x)⟫_ℝ = 0 := by
  have hzero := congrArg (fun v : LocalSpace d ↦ v c) (sum_sub_avgNode x)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] at hzero
  simpa [PiLp.inner_apply, onesEuclid, coordSlice] using hzero

theorem norm_mixOp_sub_consensusProj_le (hn : 2 ≤ n) (hG : G.Connected)
    (hW : IsAveragingMatrix G W) (x : NetState n d) :
    ‖mixOp W (x - consensusProj x)‖ ≤
      mixingBeta W hW.isHermitian hn * ‖x - consensusProj x‖ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨_, _, _, ⟨c0, hc0⟩⟩ := sorted_eigenbasis_props hn hG hW
  let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
  let b := hSym.eigenvectorBasis finrank_euclideanSpace
  let idx0 : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
  let idx1 : Fin (Fintype.card (Fin n)) := ⟨1, by rw [Fintype.card_fin]; omega⟩
  let idxLast : Fin (Fintype.card (Fin n)) := ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
  let β := mixingBeta W hW.isHermitian hn
  have habs_le : ∀ k : Fin (Fintype.card (Fin n)), k ≠ idx0 →
      |hW.isHermitian.eigenvalues₀ k| ≤ β := fun k hk ↦ by
    have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
    have hup : hW.isHermitian.eigenvalues₀ k ≤ hW.isHermitian.eigenvalues₀ idx1 :=
      hW.isHermitian.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hk_pos)
    have hlo : hW.isHermitian.eigenvalues₀ idxLast ≤ hW.isHermitian.eigenvalues₀ k :=
      hW.isHermitian.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr
        (Nat.le_sub_one_of_lt (by simpa [Fintype.card_fin] using k.isLt)))
    have hlo_abs : -|hW.isHermitian.eigenvalues₀ idxLast| ≤ hW.isHermitian.eigenvalues₀ idxLast :=
      neg_abs_le _
    have hlo_β : |hW.isHermitian.eigenvalues₀ idxLast| ≤ β := le_max_right _ _
    exact abs_le.mpr ⟨by linarith, hup.trans ((le_abs_self _).trans (le_max_left _ _))⟩
  let y := x - consensusProj x
  have hsq : ‖mixOp W y‖ ^ 2 ≤ (β * ‖y‖) ^ 2 := by
    rw [norm_sq_eq_sum_coordSlice, mul_pow, norm_sq_eq_sum_coordSlice, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    let u := coordSlice c y
    rw [coordSlice_mixOp, LinearMap.sq_norm_apply_eq_sum_of_eigenbasis (Matrix.toEuclideanLin W) b
      (fun k ↦ hSym.apply_eigenvectorBasis finrank_euclideanSpace k) u,
      ← b.repr.norm_map u, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k = idx0
    · subst hk
      have hr0 : b.repr u idx0 = 0 := by
        rw [b.repr_apply_apply, hc0, real_inner_smul_left,
          inner_onesEuclid_coordSlice_sub_consensusProj c x, mul_zero]
      simp [hr0]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (habs_le k hk) 2
  nlinarith [norm_nonneg (mixOp W y),
    mul_nonneg (mixingBeta_nonneg W hW.isHermitian hn) (norm_nonneg y)]

theorem one_sub_mixingBeta_mul_norm_sq_le_inner (hn : 2 ≤ n) (hG : G.Connected)
    (hW : IsAveragingMatrix G W) (x : NetState n d) :
    (1 - mixingBeta W hW.isHermitian hn) * ‖x - consensusProj x‖ ^ 2 ≤
      ⟪x, x - mixOp W x⟫_ℝ := by
  have : NeZero n := ⟨by omega⟩
  set y := x - consensusProj x with hy
  have hx_sub : x - mixOp W x = y - mixOp W y := by
    rw [hy, map_sub, mixOp_consensusProj hW x]; abel
  have horth1 : ⟪consensusProj x, y⟫_ℝ = 0 := by
    rw [real_inner_comm, hy]; exact inner_sub_consensusProj_consensusVec x (avgNode x)
  have horth2 : ⟪consensusProj x, mixOp W y⟫_ℝ = 0 := by
    rw [← mixOp_symm_inner hW.isSymm, mixOp_consensusProj hW x]; exact horth1
  have hx_eq : x = y + consensusProj x := by rw [hy, sub_add_cancel]
  have hinner_eq : ⟪x, x - mixOp W x⟫_ℝ = ‖y‖ ^ 2 - ⟪y, mixOp W y⟫_ℝ := by
    have h1 : ⟪y, y - mixOp W y⟫_ℝ = ⟪y, y⟫_ℝ - ⟪y, mixOp W y⟫_ℝ := inner_sub_right _ _ _
    have h2 : ⟪consensusProj x, y - mixOp W y⟫_ℝ =
        ⟪consensusProj x, y⟫_ℝ - ⟪consensusProj x, mixOp W y⟫_ℝ := inner_sub_right _ _ _
    calc
      ⟪x, x - mixOp W x⟫_ℝ = ⟪y + consensusProj x, y - mixOp W y⟫_ℝ := by rw [hx_sub, ← hx_eq]
      _ = ⟪y, y - mixOp W y⟫_ℝ + ⟪consensusProj x, y - mixOp W y⟫_ℝ := inner_add_left _ _ _
      _ = ‖y‖ ^ 2 - ⟪y, mixOp W y⟫_ℝ := by
            rw [h1, h2, horth1, horth2, sub_self, add_zero, real_inner_self_eq_norm_sq]
  have hWy : ‖mixOp W y‖ ≤ mixingBeta W hW.isHermitian hn * ‖y‖ := by
    rw [hy]; exact norm_mixOp_sub_consensusProj_le hn hG hW x
  have hcs : ⟪y, mixOp W y⟫_ℝ ≤ mixingBeta W hW.isHermitian hn * ‖y‖ ^ 2 :=
    (real_inner_le_norm y (mixOp W y)).trans <| by
      have hm := mul_le_mul_of_nonneg_left hWy (norm_nonneg y)
      linarith [show ‖y‖ * (mixingBeta W hW.isHermitian hn * ‖y‖) =
        mixingBeta W hW.isHermitian hn * ‖y‖ ^ 2 by ring]
  linarith

theorem one_sub_mixingBeta_mul_norm_le_norm_sub_mixOp (hn : 2 ≤ n) (hG : G.Connected)
    (hW : IsAveragingMatrix G W) (x : NetState n d) :
    (1 - mixingBeta W hW.isHermitian hn) * ‖x - consensusProj x‖ ≤ ‖x - mixOp W x‖ := by
  have : NeZero n := ⟨by omega⟩
  have hx_sub : x - mixOp W x = (x - consensusProj x) - mixOp W (x - consensusProj x) := by
    rw [map_sub, mixOp_consensusProj hW x]; abel
  rw [hx_sub]
  linarith [norm_sub_norm_le (x - consensusProj x) (mixOp W (x - consensusProj x)),
    norm_mixOp_sub_consensusProj_le hn hG hW x]

/-! ### Positive-Definite Averaging Matrix Properties for DGD-ATC -/

theorem mixOp_inv_mul_cancel (hPD : W.PosDef) (x : NetState n d) :
    mixOp W⁻¹ (mixOp W x) = x := by
  have hdet : IsUnit W.det := isUnit_iff_ne_zero.mpr hPD.det_pos.ne'
  change ((mixOp W⁻¹).comp (mixOp W)) x = x
  rw [mixOp_mul, Matrix.nonsing_inv_mul W hdet, mixOp_one, ContinuousLinearMap.id_apply]

theorem mixOp_mul_inv_cancel (hPD : W.PosDef) (x : NetState n d) :
    mixOp W (mixOp W⁻¹ x) = x := by
  have hdet : IsUnit W.det := isUnit_iff_ne_zero.mpr hPD.det_pos.ne'
  change ((mixOp W).comp (mixOp W⁻¹)) x = x
  rw [mixOp_mul, Matrix.mul_nonsing_inv W hdet, mixOp_one, ContinuousLinearMap.id_apply]

theorem mixOp_inv_consensusVec (hW : IsAveragingMatrix G W) (hPD : W.PosDef) (z : LocalSpace d) :
    mixOp W⁻¹ (consensusVec n z) = consensusVec n z := by
  conv_lhs => rw [← mixOp_consensusVec hW.row_sum z]
  exact mixOp_inv_mul_cancel hPD (consensusVec n z)

private theorem posDef_eigenvalues₀_pos (hW : IsAveragingMatrix G W) (hPD : W.PosDef)
    (k : Fin (Fintype.card (Fin n))) : 0 < hW.isHermitian.eigenvalues₀ k := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have h := hPD.eigenvalues_pos (e k)
  simpa [Matrix.IsHermitian.eigenvalues, e] using h

theorem norm_mixOp_le_of_posDef (hW : IsAveragingMatrix G W) (hPD : W.PosDef) (x : NetState n d) :
    ‖mixOp W x‖ ≤ ‖x‖ := by
  let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
  let b := hSym.eigenvectorBasis finrank_euclideanSpace
  have hsq : ‖mixOp W x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_coordSlice, norm_sq_eq_sum_coordSlice]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    let u := coordSlice c x
    rw [coordSlice_mixOp, LinearMap.sq_norm_apply_eq_sum_of_eigenbasis (Matrix.toEuclideanLin W) b
      (fun k ↦ hSym.apply_eigenvectorBasis finrank_euclideanSpace k) u,
      ← b.repr.norm_map u, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hpos := posDef_eigenvalues₀_pos hW hPD k
    have hle1 := eigenvalues₀_le_one hW k
    have hsq1 : ‖(hSym.eigenvalues finrank_euclideanSpace k : ℝ)‖ ^ 2 ≤ 1 := by
      change ‖(hW.isHermitian.eigenvalues₀ k : ℝ)‖ ^ 2 ≤ 1
      rw [Real.norm_eq_abs, abs_of_pos hpos]; nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hsq1
  nlinarith [norm_nonneg (mixOp W x), norm_nonneg x]

private theorem inner_inv_sub_coordSlice_eq (hW : IsAveragingMatrix G W) (hPD : W.PosDef)
    (u : EuclideanSpace ℝ (Fin n)) :
    let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
    let b := hSym.eigenvectorBasis finrank_euclideanSpace
    ⟪u, Matrix.toEuclideanLin W⁻¹ u - u⟫_ℝ =
      ∑ k, ((hW.isHermitian.eigenvalues₀ k)⁻¹ - 1) * ‖b.repr u k‖ ^ 2 := by
  intro hSym b
  have hdet : IsUnit W.det := isUnit_iff_ne_zero.mpr hPD.det_pos.ne'
  have heig_inv : ∀ k, Matrix.toEuclideanLin (W⁻¹ - 1) (b k) =
      (((hW.isHermitian.eigenvalues₀ k)⁻¹ - 1 : ℝ) : ℝ) • b k := fun k ↦ by
    have heig : W *ᵥ (b k).ofLp = (hW.isHermitian.eigenvalues₀ k) • (b k).ofLp :=
      congrArg WithLp.ofLp (hSym.apply_eigenvectorBasis finrank_euclideanSpace k)
    have hpos := posDef_eigenvalues₀_pos hW hPD k
    have hWinv : W⁻¹ *ᵥ (b k).ofLp = (hW.isHermitian.eigenvalues₀ k)⁻¹ • (b k).ofLp := by
      calc
        W⁻¹ *ᵥ (b k).ofLp = W⁻¹ *ᵥ ((hW.isHermitian.eigenvalues₀ k)⁻¹ • (W *ᵥ (b k).ofLp)) := by
          rw [heig, inv_smul_smul₀ hpos.ne']
        _ = (hW.isHermitian.eigenvalues₀ k)⁻¹ • ((W⁻¹ * W) *ᵥ (b k).ofLp) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = (hW.isHermitian.eigenvalues₀ k)⁻¹ • (b k).ofLp := by
          rw [Matrix.nonsing_inv_mul W hdet, Matrix.one_mulVec]
    exact PiLp.ext fun i ↦ by simp [Matrix.toLpLin_apply, hWinv, sub_mul]
  have hlhs : ⟪u, Matrix.toEuclideanLin W⁻¹ u - u⟫_ℝ =
      RCLike.re ⟪Matrix.toEuclideanLin (W⁻¹ - 1) u, u⟫_ℝ := by
    rw [real_inner_comm]; congr 1
    exact PiLp.ext fun i ↦ by simp [Matrix.toLpLin_apply]
  exact hlhs.trans (LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis
    (Matrix.toEuclideanLin (W⁻¹ - 1)) b heig_inv u)

theorem inner_mixOp_inv_sub_nonneg (hW : IsAveragingMatrix G W) (hPD : W.PosDef)
    (x : NetState n d) : 0 ≤ ⟪x, mixOp W⁻¹ x - x⟫_ℝ := by
  rw [inner_eq_sum_coordSlice]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  have hsub : coordSlice c (mixOp W⁻¹ x - x) =
      Matrix.toEuclideanLin W⁻¹ (coordSlice c x) - coordSlice c x := by
    rw [← coordSlice_mixOp]; rfl
  rw [hsub, inner_inv_sub_coordSlice_eq hW hPD (coordSlice c x)]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (sq_nonneg _)
  exact sub_nonneg.mpr
    ((one_le_inv₀ (posDef_eigenvalues₀_pos hW hPD k)).mpr (eigenvalues₀_le_one hW k))

theorem mixingBeta_pos_of_posDef (hn : 2 ≤ n) (hW : IsAveragingMatrix G W) (hPD : W.PosDef) :
    0 < mixingBeta W hW.isHermitian hn := by
  have hpos := posDef_eigenvalues₀_pos hW hPD ⟨1, by rw [Fintype.card_fin]; omega⟩
  exact lt_of_lt_of_le (abs_pos.mpr hpos.ne') (le_max_left _ _)

theorem one_sub_mixingBeta_mul_norm_sq_le_inner_inv (hn : 2 ≤ n) (hG : G.Connected)
    (hW : IsAveragingMatrix G W) (hPD : W.PosDef) (x : NetState n d) :
    (1 - mixingBeta W hW.isHermitian hn) * ‖x - consensusProj x‖ ^ 2 ≤
      mixingBeta W hW.isHermitian hn * ⟪x, mixOp W⁻¹ x - x⟫_ℝ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hidx0_eq, _, _, ⟨c0, hc0⟩⟩ := sorted_eigenbasis_props hn hG hW
  let hSym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
  let b := hSym.eigenvectorBasis finrank_euclideanSpace
  let idx0 : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; omega⟩
  let idx1 : Fin (Fintype.card (Fin n)) := ⟨1, by rw [Fintype.card_fin]; omega⟩
  let β := mixingBeta W hW.isHermitian hn
  let y := x - consensusProj x
  rw [norm_sq_eq_sum_coordSlice, inner_eq_sum_coordSlice, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  let u := coordSlice c x
  let u0 := coordSlice c y
  have hsub : coordSlice c (mixOp W⁻¹ x - x) = Matrix.toEuclideanLin W⁻¹ u - u := by
    rw [← coordSlice_mixOp]; rfl
  rw [hsub, inner_inv_sub_coordSlice_eq hW hPD u, ← b.repr.norm_map u0,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk0 : k = idx0
  · subst hk0
    have hr0 : b.repr u0 idx0 = 0 := by
      rw [b.repr_apply_apply, hc0, real_inner_smul_left,
        inner_onesEuclid_coordSlice_sub_consensusProj c x, mul_zero]
    have hi0 : hW.isHermitian.eigenvalues₀ idx0 = 1 := hidx0_eq
    rw [hr0, hi0]; simp
  · have hrepr_eq : b.repr u0 k = b.repr u k := by
      have hu_diff : u - u0 = (avgNode x c) • onesEuclid n := PiLp.ext fun i ↦ by
        simp [u, u0, y, coordSlice, onesEuclid]
      have hc0_ne : c0 ≠ 0 := fun h0 ↦ by
        have hn1 := b.orthonormal.1 idx0; rw [hc0, h0, zero_smul, norm_zero] at hn1; norm_num at hn1
      have horth : ⟪b k, b idx0⟫_ℝ = 0 := b.orthonormal.2 hk0
      rw [hc0, real_inner_smul_right] at horth
      have hbk_ones : ⟪b k, onesEuclid n⟫_ℝ = 0 := (mul_eq_zero.mp horth).resolve_left hc0_ne
      have hd0 : b.repr (u - u0) k = 0 := by
        rw [b.repr_apply_apply, hu_diff, real_inner_smul_right, hbk_ones, mul_zero]
      rw [map_sub, PiLp.sub_apply, sub_eq_zero] at hd0; exact hd0.symm
    rw [hrepr_eq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hpos := posDef_eigenvalues₀_pos hW hPD k
    have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero fun h0 ↦ hk0 (Fin.ext h0)
    have hle_β : hW.isHermitian.eigenvalues₀ k ≤ β :=
      (hW.isHermitian.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr hk_pos)).trans
        ((le_abs_self _).trans (le_max_left _ _))
    calc
      1 - β = ((1 - β) * hW.isHermitian.eigenvalues₀ k) * (hW.isHermitian.eigenvalues₀ k)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
      _ ≤ (β * (1 - hW.isHermitian.eigenvalues₀ k)) * (hW.isHermitian.eigenvalues₀ k)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
      _ = β * ((hW.isHermitian.eigenvalues₀ k)⁻¹ - 1) := by
        rw [mul_assoc]; congr 1; rw [sub_mul, one_mul, mul_inv_cancel₀ hpos.ne']

end MixOp

end Papers.arxiv_2312_06508
