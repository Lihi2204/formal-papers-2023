module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinglun Li, Li Shen, Guanghao Li, Quanjun
   Yin, Dacheng Tao, "DFedADMM: Dual Constraints Controlled Model Inconsistency for
   Decentralized Federated Learning", arXiv:2308.08290 (v1), https://arxiv.org/abs/2308.08290.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08290.SetupAndAlgorithms
public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Gossip Mixing Matrices, Spectral Contraction, and Communication Topologies

This module formalizes symmetric doubly-stochastic gossip / mixing matrices on undirected client
communication graphs, the spectral gap $1 - \psi(\mathbf{W}) \in (0, 1]$, the operator-norm
contraction bound $\|\mathbf{W}^t - \mathbf{P}\|_{\mathrm{op}} \le \psi(\mathbf{W})^t$ (using
the canonical consensus matrix `Matrix.completeConsensus (Fin m)`), the five decentralized
communication topologies of Figure 1 (`SimpleGraph.cycleGraph`, `expTopologyGraph`,
`Combinatorics.Grid.rectGridGraph`, `SimpleGraph.completeGraph`, and `randomTopologyGraph6`), and
explicit gossip matrix instantiations on both the complete topology ($\psi = 0$) and the sparse
4-client cycle topology ($\psi = 1/2 \in (0, 1)$) of *DFedADMM: Dual Constraints Controlled Model
Inconsistency for Decentralized Federated Learning* (`arXiv:2308.08290v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2308_08290.IsGossipMatrix`,
  `Papers.arxiv_2308_08290.spectralRadiusPsi`, `Papers.arxiv_2308_08290.spectralGap`,
  `Papers.arxiv_2308_08290.spectralGap_mem_Ioc`:
  gossip matrix axioms, second-largest eigenvalue magnitude $\psi(\mathbf{W})$, and spectral gap
  $1 - \psi(\mathbf{W}) \in (0, 1]$.
- `Papers.arxiv_2308_08290.norm_gossipUpdate_pow_sub_completeConsensus_sq_le`,
  `Papers.arxiv_2308_08290.sum_mulVec_pow_sub_completeConsensus_sq_le`,
  `Papers.arxiv_2308_08290.norm_toEuclideanLin_pow_sub_completeConsensus_le`:
  Hilbert-space, Euclidean-vector, and operator-norm contraction bounds
  $\|\mathbf{W}^t - \mathbf{P}\|_{\mathrm{op}} \le \psi(\mathbf{W})^t$.
- `Papers.arxiv_2308_08290.expTopologyGraph6`, `Papers.arxiv_2308_08290.expTopologyGraph`,
  `Papers.arxiv_2308_08290.randomTopologyGraph6`,
  `Papers.arxiv_2308_08290.fig1_topology_hierarchy`:
  paper-specific decentralized communication topologies from Figure 1 alongside canonical
  `SimpleGraph.cycleGraph`, `Combinatorics.Grid.rectGridGraph`, and `SimpleGraph.completeGraph`.
- `Papers.arxiv_2308_08290.isGossipMatrix_completeGraph`,
  `Papers.arxiv_2308_08290.ring4GossipMatrix`,
  `Papers.arxiv_2308_08290.isGossipMatrix_cycleGraph4`,
  `Papers.arxiv_2308_08290.spectralRadiusPsi_cycleGraph4`:
  complete-graph ($\psi = 0$) and sparse 4-cycle ($\psi = 1/2$) gossip matrix instantiations.

## Source correspondence

- Section 3.1, Figure `\label{fig:topo}`: `SimpleGraph.cycleGraph`, `expTopologyGraph6`,
  `expTopologyGraph`, `Combinatorics.Grid.rectGridGraph`, `SimpleGraph.completeGraph`,
  `randomTopologyGraph6`, `fig1_topology_hierarchy`, `isGossipMatrix_completeGraph`,
  `isGossipMatrix_cycleGraph4`
- Section 4, Definition `\label{mixing matrix}` (Definition 1): `IsGossipMatrix`,
  `spectralRadiusPsi`, `spectralGap`, `spectralGap_mem_Ioc`
- Appendix, Lemma `\label{mi}` (Lemma 1) and `\label{trans}` (Eq. 17):
  `IsGossipMatrix.mul_completeConsensus`, `IsGossipMatrix.completeConsensus_mul`,
  `norm_gossipUpdate_pow_sub_completeConsensus_sq_le`,
  `sum_mulVec_pow_sub_completeConsensus_sq_le`,
  `norm_toEuclideanLin_pow_sub_completeConsensus_le`

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2308_08290

/-! ### Uniform Averaging Matrix and Gossip Matrix Spectral Theory -/

private theorem isHermitian_completeConsensus (m : ℕ) :
    (Matrix.completeConsensus (Fin m)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isSymm_completeConsensus (Fin m)

/-- Gossip aggregation with `Matrix.completeConsensus (Fin m)` projects onto the client average
$\overline{z}$. -/
@[simp] theorem gossipUpdate_completeConsensus {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (z : Fin m → E) (i : Fin m) :
    gossipUpdate (Matrix.completeConsensus (Fin m)) z i = clientMean z := by
  simp [gossipUpdate_def, Matrix.completeConsensus_apply, clientMean_def, Finset.smul_sum]

/-- Gossip / mixing matrix conditions on an undirected graph $G$ over $m$ clients. -/
def IsGossipMatrix {m : ℕ} (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j ∧ W i j ≤ 1) ∧
  (∀ i j, (i ≠ j ∧ ¬ G.Adj i j → W i j = 0) ∧ (i = j ∨ G.Adj i j → 0 < W i j)) ∧
  W.IsSymm ∧
  (∀ v : Fin m → ℝ, (1 - W) *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c) ∧
  (1 - W).PosSemidef ∧ (W + 1).PosDef
theorem isGossipMatrix_def {m : ℕ} (G : SimpleGraph (Fin m)) (W : Matrix (Fin m) (Fin m) ℝ) :
    IsGossipMatrix G W =
      ((∀ i j, 0 ≤ W i j ∧ W i j ≤ 1) ∧
      (∀ i j, (i ≠ j ∧ ¬ G.Adj i j → W i j = 0) ∧ (i = j ∨ G.Adj i j → 0 < W i j)) ∧
      W.IsSymm ∧
      (∀ v : Fin m → ℝ, (1 - W) *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c) ∧
      (1 - W).PosSemidef ∧ (W + 1).PosDef) := by rfl
@[simp, grind =] theorem isGossipMatrix_iff {m : ℕ} (G : SimpleGraph (Fin m))
    (W : Matrix (Fin m) (Fin m) ℝ) :
    IsGossipMatrix G W ↔
      (∀ i j, 0 ≤ W i j ∧ W i j ≤ 1) ∧
      (∀ i j, (i ≠ j ∧ ¬ G.Adj i j → W i j = 0) ∧ (i = j ∨ G.Adj i j → 0 < W i j)) ∧
      W.IsSymm ∧
      (∀ v : Fin m → ℝ, (1 - W) *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c) ∧
      (1 - W).PosSemidef ∧ (W + 1).PosDef := by rfl

namespace IsGossipMatrix
variable {m : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}

theorem entry_nonneg (hW : IsGossipMatrix G W) (i j : Fin m) : 0 ≤ W i j := by exact (hW.1 i j).1
theorem entry_le_one (hW : IsGossipMatrix G W) (i j : Fin m) : W i j ≤ 1 := by exact (hW.1 i j).2
theorem eq_zero_of_not_adj (hW : IsGossipMatrix G W) {i j : Fin m}
    (hne : i ≠ j) (hnadj : ¬ G.Adj i j) : W i j = 0 := by exact (hW.2.1 i j).1 ⟨hne, hnadj⟩
theorem pos_of_eq_or_adj (hW : IsGossipMatrix G W) {i j : Fin m}
    (h : i = j ∨ G.Adj i j) : 0 < W i j := by exact (hW.2.1 i j).2 h
theorem isSymm (hW : IsGossipMatrix G W) : W.IsSymm := by exact hW.2.2.1
theorem isHermitian (hW : IsGossipMatrix G W) : W.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hW.isSymm
theorem null_one_sub (hW : IsGossipMatrix G W) (v : Fin m → ℝ) :
    (1 - W) *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ ↦ c := by exact hW.2.2.2.1 v
theorem posSemidef_one_sub (hW : IsGossipMatrix G W) : (1 - W).PosSemidef := by
  exact hW.2.2.2.2.1
theorem posDef_add_one (hW : IsGossipMatrix G W) : (W + 1).PosDef := by exact hW.2.2.2.2.2

/-- The all-ones vector $\mathbf{1}$ is a right eigenvector of $\mathbf{W}$ with eigenvalue $1$. -/
theorem mulVec_one (hW : IsGossipMatrix G W) : W *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  have h0 : (1 - W) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := (hW.null_one_sub _).mpr ⟨1, rfl⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0; exact h0.symm

/-- Every row of a gossip matrix $\mathbf{W}$ sums to $1$. -/
theorem row_sum_eq_one (hW : IsGossipMatrix G W) (i : Fin m) : ∑ j : Fin m, W i j = 1 := by
  simpa [Matrix.mulVec, dotProduct] using congr_fun hW.mulVec_one i

/-- Every column of a gossip matrix $\mathbf{W}$ sums to $1$. -/
theorem col_sum_eq_one (hW : IsGossipMatrix G W) (j : Fin m) : ∑ i : Fin m, W i j = 1 := by
  have h : ∑ i : Fin m, W i j = ∑ i : Fin m, W j i :=
    Finset.sum_congr rfl fun i _ ↦ hW.isSymm.apply j i
  rw [h, hW.row_sum_eq_one j]

/-- Stationary projection identity $\mathbf{W}\mathbf{P} = \mathbf{P}$. -/
theorem mul_completeConsensus (hW : IsGossipMatrix G W) :
    W * Matrix.completeConsensus (Fin m) = Matrix.completeConsensus (Fin m) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.completeConsensus_apply, ← Finset.sum_mul, hW.row_sum_eq_one i]

/-- Stationary projection identity $\mathbf{P}\mathbf{W} = \mathbf{P}$. -/
theorem completeConsensus_mul (hW : IsGossipMatrix G W) :
    Matrix.completeConsensus (Fin m) * W = Matrix.completeConsensus (Fin m) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.completeConsensus_apply, ← Finset.mul_sum, hW.col_sum_eq_one j]

/-- For every $t \in \mathbb{N}$, $\mathbf{W}^t \mathbf{P} = \mathbf{P}$. -/
theorem pow_mul_completeConsensus (hW : IsGossipMatrix G W) (t : ℕ) :
    W ^ t * Matrix.completeConsensus (Fin m) = Matrix.completeConsensus (Fin m) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, Matrix.mul_assoc, hW.mul_completeConsensus, ih]

/-- Factorization $\mathbf{W}^t - \mathbf{P} = \mathbf{W}^t (\mathbf{I} - \mathbf{P})$. -/
theorem pow_sub_completeConsensus_eq (hW : IsGossipMatrix G W) (t : ℕ) :
    W ^ t - Matrix.completeConsensus (Fin m) =
      W ^ t * (1 - Matrix.completeConsensus (Fin m)) := by
  rw [Matrix.mul_sub, Matrix.mul_one, hW.pow_mul_completeConsensus t]
end IsGossipMatrix

private theorem dotProduct_eigenvectorBasis_self {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hH : W.IsHermitian) (k : Fin m) :
    dotProduct (⇑(hH.eigenvectorBasis k)) (⇑(hH.eigenvectorBasis k)) = 1 := by
  have h1 := hH.eigenvectorBasis.orthonormal.1 k
  have h2 : ⟪hH.eigenvectorBasis k, hH.eigenvectorBasis k⟫_ℝ = ‖hH.eigenvectorBasis k‖ ^ 2 :=
    real_inner_self_eq_norm_sq _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, h1, one_pow] at h2; exact h2

private theorem eigenvectorBasis_ne_zero {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hH : W.IsHermitian) (k : Fin m) : (⇑(hH.eigenvectorBasis k) : Fin m → ℝ) ≠ 0 := by
  intro h0; have hd := dotProduct_eigenvectorBasis_self hH k
  rw [h0, dotProduct_zero] at hd; exact zero_ne_one hd

/-- Every eigenvalue of a gossip matrix satisfies $\mu_k \le 1$. -/
theorem IsGossipMatrix.eigenvalues_le_one {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) (k : Fin m) :
    hW.isHermitian.eigenvalues k ≤ 1 := by
  set u : Fin m → ℝ := ⇑(hW.isHermitian.eigenvectorBasis k)
  have hnonneg := hW.posSemidef_one_sub.dotProduct_mulVec_nonneg u
  have hmul : (1 - W) *ᵥ u = (1 - hW.isHermitian.eigenvalues k) • u := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hW.isHermitian.mulVec_eigenvectorBasis,
      sub_smul, one_smul]
  rw [hmul, dotProduct_smul, star_trivial, dotProduct_eigenvectorBasis_self, smul_eq_mul,
    mul_one] at hnonneg
  linarith

/-- Every eigenvalue of a gossip matrix satisfies $-1 < \mu_k$. -/
theorem IsGossipMatrix.neg_one_lt_eigenvalues {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) (k : Fin m) :
    -1 < hW.isHermitian.eigenvalues k := by
  set u : Fin m → ℝ := ⇑(hW.isHermitian.eigenvectorBasis k)
  have hpos := hW.posDef_add_one.re_dotProduct_pos (eigenvectorBasis_ne_zero hW.isHermitian k)
  have hmul : (W + 1) *ᵥ u = (hW.isHermitian.eigenvalues k + 1) • u := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, hW.isHermitian.mulVec_eigenvectorBasis,
      add_smul, one_smul]
  rw [hmul, dotProduct_smul, star_trivial, dotProduct_eigenvectorBasis_self, smul_eq_mul,
    mul_one, RCLike.re_to_real] at hpos
  linarith

/-- Sorted eigenvalues $\psi_j(\mathbf{W})$ of a gossip matrix satisfy $\psi_j \le 1$. -/
theorem IsGossipMatrix.eigenvalues₀_le_one {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W)
    (j : Fin (Fintype.card (Fin m))) : hW.isHermitian.eigenvalues₀ j ≤ 1 := by
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h : hW.isHermitian.eigenvalues₀ j = hW.isHermitian.eigenvalues (e j) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [h]; exact hW.eigenvalues_le_one (e j)

/-- Sorted eigenvalues $\psi_j(\mathbf{W})$ of a gossip matrix satisfy $-1 < \psi_j$. -/
theorem IsGossipMatrix.neg_one_lt_eigenvalues₀ {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W)
    (j : Fin (Fintype.card (Fin m))) : -1 < hW.isHermitian.eigenvalues₀ j := by
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h : hW.isHermitian.eigenvalues₀ j = hW.isHermitian.eigenvalues (e j) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [h]; exact hW.neg_one_lt_eigenvalues (e j)

private theorem eigenvectorBasis_const_of_eigenvalues_eq_one {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) {k : Fin m}
    (hk : hW.isHermitian.eigenvalues k = 1) :
    ∃ c : ℝ, (⇑(hW.isHermitian.eigenvectorBasis k) : Fin m → ℝ) = fun _ ↦ c := by
  rw [← hW.null_one_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
    hW.isHermitian.mulVec_eigenvectorBasis, hk, one_smul, sub_self]

private theorem eigenvalues_eq_one_unique {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) {k₁ k₂ : Fin m}
    (h1 : hW.isHermitian.eigenvalues k₁ = 1) (h2 : hW.isHermitian.eigenvalues k₂ = 1) :
    k₁ = k₂ := by
  by_contra hne
  have : NeZero m := ⟨fun hm ↦ by subst hm; exact Fin.elim0 k₁⟩
  obtain ⟨c₁, hc₁⟩ := eigenvectorBasis_const_of_eigenvalues_eq_one hW h1
  obtain ⟨c₂, hc₂⟩ := eigenvectorBasis_const_of_eigenvalues_eq_one hW h2
  have hnorm₁ := dotProduct_eigenvectorBasis_self hW.isHermitian k₁
  rw [hc₁] at hnorm₁
  simp only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hnorm₁
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ by simp [h0] at hnorm₁
  have hnorm₂ := dotProduct_eigenvectorBasis_self hW.isHermitian k₂
  rw [hc₂] at hnorm₂
  simp only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hnorm₂
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ by simp [h0] at hnorm₂
  have horth : ⟪hW.isHermitian.eigenvectorBasis k₁, hW.isHermitian.eigenvectorBasis k₂⟫_ℝ = 0 :=
    hW.isHermitian.eigenvectorBasis.orthonormal.2 hne
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hc₁, hc₂] at horth
  simp only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at horth
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  exact mul_ne_zero hm_ne (mul_ne_zero hc₂_ne hc₁_ne) horth

private theorem eigenvectorUnitary_transpose_mul_self {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hH : W.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ *
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self hH.eigenvectorUnitary

private theorem eigenvectorUnitary_mul_transpose_self {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hH : W.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self hH.eigenvectorUnitary

private theorem exists_eigenvalues_eq_one {m : ℕ} [NeZero m] {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) :
    ∃ k : Fin m, hW.isHermitian.eigenvalues k = 1 := by
  by_contra! hne
  let U : Matrix (Fin m) (Fin m) ℝ := hW.isHermitian.eigenvectorUnitary
  let oneVec : Fin m → ℝ := fun _ ↦ 1
  have hsum : U *ᵥ (Uᵀ *ᵥ oneVec) = oneVec := by
    rw [Matrix.mulVec_mulVec, eigenvectorUnitary_mul_transpose_self hW.isHermitian,
      Matrix.one_mulVec]
  have hzero : Uᵀ *ᵥ oneVec = 0 := by
    ext k
    have hcol : (Uᵀ *ᵥ oneVec) k = dotProduct (⇑(hW.isHermitian.eigenvectorBasis k)) oneVec := by
      simp [U, Matrix.mulVec, dotProduct]
    have h1 : dotProduct (⇑(hW.isHermitian.eigenvectorBasis k)) (W *ᵥ oneVec) =
        dotProduct (W *ᵥ ⇑(hW.isHermitian.eigenvectorBasis k)) oneVec := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW.isSymm.eq]
    rw [hW.mulVec_one, hW.isHermitian.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul] at h1
    have hdot0 : dotProduct (⇑(hW.isHermitian.eigenvectorBasis k)) oneVec = 0 := by
      have hprod : (1 - hW.isHermitian.eigenvalues k) *
          dotProduct (⇑(hW.isHermitian.eigenvectorBasis k)) oneVec = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (hne k).symm)
    rw [hcol, hdot0, Pi.zero_apply]
  rw [hzero, Matrix.mulVec_zero] at hsum
  exact zero_ne_one (congr_fun hsum ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩)

/-- The top sorted eigenvalue $\psi_1(\mathbf{W})$ of a gossip matrix equals $1$. -/
theorem IsGossipMatrix.eigenvalues₀_zero_eq_one {m : ℕ} [NeZero m] {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) :
    hW.isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact Nat.pos_of_ne_zero (NeZero.ne m)⟩ = 1 := by
  obtain ⟨k, hk⟩ := exists_eigenvalues_eq_one hW
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hk0 : hW.isHermitian.eigenvalues₀ (e.symm k) = 1 := by
    simpa [Matrix.IsHermitian.eigenvalues, e] using hk
  have hge : 1 ≤ hW.isHermitian.eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact Nat.pos_of_ne_zero (NeZero.ne m)⟩ := by
    rw [← hk0]; exact hW.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  exact le_antisymm (hW.eigenvalues₀_le_one _) hge

/-- Every sorted eigenvalue $\psi_j(\mathbf{W})$ with index $j \ge 1$ satisfies $\psi_j < 1$. -/
theorem IsGossipMatrix.eigenvalues₀_lt_one_of_pos {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W)
    (j : Fin (Fintype.card (Fin m))) (hj : 0 < j.val) :
    hW.isHermitian.eigenvalues₀ j < 1 := by
  have : NeZero m := ⟨fun hm ↦ by subst hm; exact Nat.not_lt_zero j.val j.isLt⟩
  refine lt_of_le_of_ne (hW.eigenvalues₀_le_one j) ?_
  intro heq
  let j₀ : Fin (Fintype.card (Fin m)) :=
    ⟨0, by rw [Fintype.card_fin]; exact Nat.pos_of_ne_zero (NeZero.ne m)⟩
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h1 : hW.isHermitian.eigenvalues (e j₀) = 1 := by
    change hW.isHermitian.eigenvalues₀ (e.symm (e j₀)) = 1
    rw [Equiv.symm_apply_apply]; exact hW.eigenvalues₀_zero_eq_one
  have h2 : hW.isHermitian.eigenvalues (e j) = 1 := by
    change hW.isHermitian.eigenvalues₀ (e.symm (e j)) = 1
    rw [Equiv.symm_apply_apply]; exact heq
  have heq_j : j₀ = j := e.injective (eigenvalues_eq_one_unique hW h1 h2)
  have : (0 : ℕ) = j.val := congr_arg Fin.val heq_j
  omega

/-- Second-largest eigenvalue magnitude $\psi(\mathbf{W})$. -/
noncomputable def spectralRadiusPsi {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) : ℝ :=
  if h : 2 ≤ m then
    max
      |hW.isHermitian.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩|
      |hW.isHermitian.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩|
  else 0

/-- Spectral gap $1 - \psi(\mathbf{W})$ of a gossip matrix $\mathbf{W}$. -/
noncomputable def spectralGap {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) : ℝ := 1 - spectralRadiusPsi hW
theorem spectralGap_def {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) :
    spectralGap hW = 1 - spectralRadiusPsi hW := by rfl

/-- Nonnegativity $0 \le \psi(\mathbf{W})$. -/
theorem spectralRadiusPsi_nonneg {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) : 0 ≤ spectralRadiusPsi hW := by
  unfold spectralRadiusPsi; split_ifs with h
  · exact le_max_of_le_left (abs_nonneg _)
  · exact le_rfl

/-- For every gossip matrix $\mathbf{W}$, $\psi(\mathbf{W}) < 1$. -/
theorem spectralRadiusPsi_lt_one {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) : spectralRadiusPsi hW < 1 := by
  unfold spectralRadiusPsi; split_ifs with h
  · refine max_lt ?_ ?_
    · rw [abs_lt]; exact ⟨hW.neg_one_lt_eigenvalues₀ _, hW.eigenvalues₀_lt_one_of_pos _ (by simp)⟩
    · rw [abs_lt]
      exact ⟨hW.neg_one_lt_eigenvalues₀ _, hW.eigenvalues₀_lt_one_of_pos _ (by simp; omega)⟩
  · norm_num

/-- Strict positivity $0 < 1 - \psi(\mathbf{W})$ of the spectral gap. -/
theorem spectralGap_pos {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) : 0 < spectralGap hW := by
  unfold spectralGap; linarith [spectralRadiusPsi_lt_one hW]

/-- Upper bound $1 - \psi(\mathbf{W}) \le 1$ on the spectral gap. -/
theorem spectralGap_le_one {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) : spectralGap hW ≤ 1 := by
  unfold spectralGap; linarith [spectralRadiusPsi_nonneg hW]

/-- The spectral gap $1 - \psi(\mathbf{W})$ belongs to $(0, 1]$. -/
theorem spectralGap_mem_Ioc {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) :
    spectralGap hW ∈ Set.Ioc 0 1 := by exact ⟨spectralGap_pos hW, spectralGap_le_one hW⟩

/-- Every non-unit eigenvalue $\mu_k \ne 1$ satisfies $|\mu_k| \le \psi(\mathbf{W})$. -/
theorem IsGossipMatrix.abs_eigenvalues_le_spectralRadiusPsi {m : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : IsGossipMatrix G W) {k : Fin m}
    (hk : hW.isHermitian.eigenvalues k ≠ 1) :
    |hW.isHermitian.eigenvalues k| ≤ spectralRadiusPsi hW := by
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin _)
  set j := e.symm k
  have hj_eq : hW.isHermitian.eigenvalues k = hW.isHermitian.eigenvalues₀ j := rfl
  have : NeZero m := ⟨fun hm ↦ by subst hm; exact Fin.elim0 k⟩
  have hj_pos : 1 ≤ j.val := by
    by_contra h0
    have hj_val0 : j.val = 0 := by omega
    have hj0 : j = ⟨0, by rw [Fintype.card_fin]; exact Nat.pos_of_ne_zero (NeZero.ne m)⟩ :=
      Fin.ext hj_val0
    rw [hj_eq, hj0, hW.eigenvalues₀_zero_eq_one] at hk; exact hk rfl
  have hj_lt_m : j.val < m := j.isLt.trans_eq (Fintype.card_fin m)
  have hm2 : 2 ≤ m := by omega
  unfold spectralRadiusPsi; split_ifs; rw [hj_eq]
  have hle1 : hW.isHermitian.eigenvalues₀ j ≤
      hW.isHermitian.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ :=
    hW.isHermitian.eigenvalues₀_antitone hj_pos
  have hle2 : hW.isHermitian.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩ ≤
      hW.isHermitian.eigenvalues₀ j := by
    refine hW.isHermitian.eigenvalues₀_antitone ?_; change j.val ≤ m - 1; omega
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h3 : -|hW.isHermitian.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩| ≤
        hW.isHermitian.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩ := neg_abs_le _
    linarith [le_max_right
      |hW.isHermitian.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩|
      |hW.isHermitian.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩|]
  · have h3 : hW.isHermitian.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩ ≤
        |hW.isHermitian.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩| := le_abs_self _
    linarith [le_max_left
      |hW.isHermitian.eigenvalues₀ ⟨1, by rw [Fintype.card_fin]; omega⟩|
      |hW.isHermitian.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩|]

private theorem sum_norm_gossipUpdate_sq_of_transpose_mul_self {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : Uᵀ * U = 1) (Z : Fin m → E) :
    ∑ i : Fin m, ‖gossipUpdate U Z i‖ ^ 2 = ∑ k : Fin m, ‖Z k‖ ^ 2 := by
  have hnorm_inner : ∀ v : E, ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := fun v ↦ (real_inner_self_eq_norm_sq v).symm
  simp_rw [hnorm_inner, gossipUpdate_def, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  calc
    ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m, U i k * (U i l * ⟪Z k, Z l⟫_ℝ)
      = ∑ k : Fin m, ∑ l : Fin m, (∑ i : Fin m, Uᵀ k i * U i l) * ⟪Z k, Z l⟫_ℝ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.transpose_apply]; ring
    _ = ∑ k : Fin m, ∑ l : Fin m, (Uᵀ * U) k l * ⟪Z k, Z l⟫_ℝ := rfl
    _ = ∑ k : Fin m, ⟪Z k, Z k⟫_ℝ := by
        rw [hU]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.one_apply]

private theorem pow_mul_eigenvectorUnitary {m : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hH : W.IsHermitian) (t : ℕ) :
    W ^ t * (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) =
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
        Matrix.diagonal (fun k ↦ hH.eigenvalues k ^ t) := by
  have h1 : W * (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) =
      (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal hH.eigenvalues := by
    ext i k; have hcol := congr_fun (hH.mulVec_eigenvectorBasis k) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hcol
  induction t with
  | zero => simp [Matrix.diagonal_one]
  | succ t ih =>
    calc
      W ^ (t + 1) * (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
        = W ^ t * (W * (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) := by
          rw [pow_succ, Matrix.mul_assoc]
      _ = (W ^ t * (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) *
            Matrix.diagonal hH.eigenvalues := by rw [h1, Matrix.mul_assoc]
      _ = (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
            Matrix.diagonal (fun k ↦ hH.eigenvalues k ^ (t + 1)) := by
          rw [ih, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]; rfl

/-- Mean-centering a client family reduces or preserves total squared norm. -/
theorem sum_norm_sub_clientMean_sq_le {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : Fin m → E) :
    ∑ i : Fin m, ‖X i - clientMean X‖ ^ 2 ≤ ∑ i : Fin m, ‖X i‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsum_X : ∑ i : Fin m, X i = (m : ℝ) • clientMean X := by
    rw [clientMean_def, smul_smul, mul_inv_cancel₀ hm_ne, one_smul]
  have hident : ∑ i : Fin m, ‖X i - clientMean X‖ ^ 2 =
      ∑ i : Fin m, ‖X i‖ ^ 2 - (m : ℝ) * ‖clientMean X‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, hsum_X, real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hnonneg : 0 ≤ (m : ℝ) * ‖clientMean X‖ ^ 2 := mul_nonneg hm_pos.le (sq_nonneg _)
  linarith

/-- Spectral contraction of $\mathbf{W}^t - \mathbf{P}$ on client states $X \in E^m$. -/
theorem norm_gossipUpdate_pow_sub_completeConsensus_sq_le {m : ℕ} [NeZero m]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) (t : ℕ) (X : Fin m → E) :
    ∑ i : Fin m, ‖gossipUpdate (W ^ t - Matrix.completeConsensus (Fin m)) X i‖ ^ 2 ≤
      (spectralRadiusPsi hW ^ t) ^ 2 * ∑ i : Fin m, ‖X i‖ ^ 2 := by
  let Y : Fin m → E := gossipUpdate (1 - Matrix.completeConsensus (Fin m)) X
  have hY_apply : ∀ i : Fin m, Y i = X i - clientMean X := fun i ↦ by
    change (gossipUpdate (1 - Matrix.completeConsensus (Fin m)) X) i = X i - clientMean X
    rw [gossipUpdate_sub_left, Pi.sub_apply, gossipUpdate_one, gossipUpdate_completeConsensus]
  have hY_sum : ∑ i : Fin m, Y i = 0 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    simp_rw [hY_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, clientMean_def, smul_smul, mul_inv_cancel₀ hm_ne,
      one_smul, sub_self]
  let U : Matrix (Fin m) (Fin m) ℝ := hW.isHermitian.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := eigenvectorUnitary_transpose_mul_self hW.isHermitian
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_mul_transpose_self hW.isHermitian
  let YHat : Fin m → E := gossipUpdate Uᵀ Y
  have hY_rec : gossipUpdate U YHat = Y := by rw [gossipUpdate_comp, hUUt, gossipUpdate_one]
  have hWtY : gossipUpdate (W ^ t - Matrix.completeConsensus (Fin m)) X =
      gossipUpdate U
        (gossipUpdate (Matrix.diagonal (fun k ↦ hW.isHermitian.eigenvalues k ^ t)) YHat) := by
    rw [hW.pow_sub_completeConsensus_eq t, ← gossipUpdate_comp]
    change gossipUpdate (W ^ t) Y = _
    rw [← hY_rec, gossipUpdate_comp (W ^ t) U, pow_mul_eigenvectorUnitary hW.isHermitian t,
      ← gossipUpdate_comp]
  rw [hWtY, sum_norm_gossipUpdate_sq_of_transpose_mul_self hUtU]
  have hdiag_apply : ∀ k : Fin m,
      ‖gossipUpdate (Matrix.diagonal (fun j ↦ hW.isHermitian.eigenvalues j ^ t)) YHat k‖ ^ 2 =
        (hW.isHermitian.eigenvalues k ^ t) ^ 2 * ‖YHat k‖ ^ 2 := fun k ↦ by
    have h1 : gossipUpdate (Matrix.diagonal (fun j ↦ hW.isHermitian.eigenvalues j ^ t)) YHat k =
        (hW.isHermitian.eigenvalues k ^ t) • YHat k := by
      simp [gossipUpdate_def, Matrix.diagonal_apply]
    rw [h1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hdiag_apply]
  have hterm_le : ∀ k : Fin m,
      (hW.isHermitian.eigenvalues k ^ t) ^ 2 * ‖YHat k‖ ^ 2 ≤
        (spectralRadiusPsi hW ^ t) ^ 2 * ‖YHat k‖ ^ 2 := fun k ↦ by
    by_cases hk : hW.isHermitian.eigenvalues k = 1
    · obtain ⟨c, hc⟩ := eigenvectorBasis_const_of_eigenvalues_eq_one hW hk
      have hYHat_zero : YHat k = 0 := by
        have hUk : ∀ j : Fin m, Uᵀ k j = c := fun j ↦ by
          change (⇑(hW.isHermitian.eigenvectorBasis k) : Fin m → ℝ) j = c; rw [hc]
        dsimp only [YHat]
        rw [gossipUpdate_def]
        simp_rw [hUk, ← Finset.smul_sum, hY_sum, smul_zero]
      simp [hYHat_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (hW.isHermitian.eigenvalues k ^ t), abs_pow]
      exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) t)
        (pow_le_pow_left₀ (abs_nonneg _) (hW.abs_eigenvalues_le_spectralRadiusPsi hk) t) 2
  have hParseval_Y : ∑ k : Fin m, ‖YHat k‖ ^ 2 = ∑ i : Fin m, ‖Y i‖ ^ 2 := by
    have hUt : (Uᵀ)ᵀ * Uᵀ = 1 := by simpa using hUUt
    exact sum_norm_gossipUpdate_sq_of_transpose_mul_self hUt Y
  calc
    ∑ k : Fin m, (hW.isHermitian.eigenvalues k ^ t) ^ 2 * ‖YHat k‖ ^ 2
      ≤ ∑ k : Fin m, (spectralRadiusPsi hW ^ t) ^ 2 * ‖YHat k‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = (spectralRadiusPsi hW ^ t) ^ 2 * ∑ k : Fin m, ‖YHat k‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = (spectralRadiusPsi hW ^ t) ^ 2 * ∑ i : Fin m, ‖Y i‖ ^ 2 := by rw [hParseval_Y]
    _ ≤ (spectralRadiusPsi hW ^ t) ^ 2 * ∑ i : Fin m, ‖X i‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        simp_rw [hY_apply]; exact sum_norm_sub_clientMean_sq_le X

/-- Square-root form of the spectral contraction bound for $\mathbf{W}^t - \mathbf{P}$. -/
theorem sqrt_sum_norm_gossipUpdate_pow_sub_completeConsensus_sq_le {m : ℕ} [NeZero m]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) (t : ℕ) (X : Fin m → E) :
    Real.sqrt (∑ i : Fin m, ‖gossipUpdate (W ^ t - Matrix.completeConsensus (Fin m)) X i‖ ^ 2) ≤
      spectralRadiusPsi hW ^ t * Real.sqrt (∑ i : Fin m, ‖X i‖ ^ 2) := by
  have hsqrt :=
    Real.sqrt_le_sqrt (norm_gossipUpdate_pow_sub_completeConsensus_sq_le hW t X)
  rwa [Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (spectralRadiusPsi_nonneg hW) t)] at hsqrt

/-- Scalar Euclidean contraction for $\mathbf{W}^t - \mathbf{P}$ on $\mathbb{R}^m$. -/
theorem sum_mulVec_pow_sub_completeConsensus_sq_le {m : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) (t : ℕ) (v : Fin m → ℝ) :
    ∑ i : Fin m, (((W ^ t - Matrix.completeConsensus (Fin m)) *ᵥ v) i) ^ 2 ≤
      (spectralRadiusPsi hW ^ t) ^ 2 * ∑ i : Fin m, v i ^ 2 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have : NeZero m := ⟨hm⟩
    have h := norm_gossipUpdate_pow_sub_completeConsensus_sq_le hW t v
    have hEq : ∀ i : Fin m, gossipUpdate (W ^ t - Matrix.completeConsensus (Fin m)) v i =
        ((W ^ t - Matrix.completeConsensus (Fin m)) *ᵥ v) i := fun i ↦ by
      simp [gossipUpdate_def, Matrix.mulVec, dotProduct]
    simpa [hEq, Real.norm_eq_abs, sq_abs] using h

/-- Operator-norm contraction $\|\mathbf{W}^t - \mathbf{P}\|_{\mathrm{op}} \le \psi(\mathbf{W})^t$
on `EuclideanSpace ℝ (Fin m)`. -/
theorem norm_toEuclideanLin_pow_sub_completeConsensus_le {m : ℕ}
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : IsGossipMatrix G W) (t : ℕ) :
    ‖LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (W ^ t - Matrix.completeConsensus (Fin m)))‖ ≤
      spectralRadiusPsi hW ^ t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (spectralRadiusPsi_nonneg hW) t)
    fun v ↦ ?_
  have hsq : ‖LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (W ^ t - Matrix.completeConsensus (Fin m))) v‖ ^ 2 ≤
      (spectralRadiusPsi hW ^ t * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have happly :
        (LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (W ^ t - Matrix.completeConsensus (Fin m))) v).ofLp =
          (W ^ t - Matrix.completeConsensus (Fin m)) *ᵥ v.ofLp :=
      congr_arg WithLp.ofLp
        (Matrix.toLpLin_apply 2 2 (W ^ t - Matrix.completeConsensus (Fin m)) v)
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [happly]
    exact sum_mulVec_pow_sub_completeConsensus_sq_le hW t v.ofLp
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (pow_nonneg (spectralRadiusPsi_nonneg hW) t) (norm_nonneg _))] at hsqrt

/-! ### Figure 1 Decentralized Communication Topologies -/

/-- Six-client chordal exponential communication topology depicted in Figure 1(b), where each
client communicates with its distance-$1$ ring neighbors $(i \pm 1) \bmod 6$ and its distance-$2$
neighbors $(i \pm 2) \bmod 6$ (equivalently, every non-antipodal pair on the $6$-cycle). -/
def expTopologyGraph6 : SimpleGraph (Fin 6) where
  Adj i j :=
    i ≠ j ∧
      ((i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val ∨
        (i.val + 2) % 6 = j.val ∨ (j.val + 2) % 6 = i.val)
  symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- General undirected power-of-two exponential communication topology on $m$ clients. -/
def expTopologyGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j :=
    i ≠ j ∧ ∃ p : ℕ, (i.val + 2 ^ p) % m = j.val ∨ (j.val + 2 ^ p) % m = i.val
  symm := ⟨fun _ _ ⟨hne, p, hp⟩ ↦ ⟨hne.symm, p, hp.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- On $6$ clients, the Figure 1(b) topology `expTopologyGraph6` coincides with
`expTopologyGraph 6`. -/
theorem expTopologyGraph6_eq : expTopologyGraph6 = expTopologyGraph 6 := by
  have hpow : ∀ p : ℕ, 2 ^ p % 6 = 1 ∨ 2 ^ p % 6 = 2 ∨ 2 ^ p % 6 = 4 := by
    intro p; induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ']
      rcases ih with h | h | h <;> omega
  ext i j
  simp only [expTopologyGraph6, expTopologyGraph]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases h with h | h | h | h
    · exact ⟨0, Or.inl (by simpa using h)⟩
    · exact ⟨0, Or.inr (by simpa using h)⟩
    · exact ⟨1, Or.inl (by simpa using h)⟩
    · exact ⟨1, Or.inr (by simpa using h)⟩
  · rintro ⟨hne, p, hp⟩
    refine ⟨hne, ?_⟩
    rcases hpow p with h1 | h2 | h4 <;> rcases hp with hp | hp <;> omega

/-- Six-client sample random communication topology depicted in Figure 1(e): the $6$-cycle
`SimpleGraph.cycleGraph 6` augmented with chords $\{0,2\}, \{1,3\}, \{1,5\}, \{3,5\}$ (equivalently
`expTopologyGraph6` with chords $\{0,4\}$ and $\{2,4\}$ removed). -/
def randomTopologyGraph6 : SimpleGraph (Fin 6) where
  Adj i j :=
    expTopologyGraph6.Adj i j ∧
      ¬ ((i.val = 0 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 0) ∨
        (i.val = 2 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 2))
  symm := ⟨fun _ _ ⟨hadj, hno⟩ ↦ ⟨hadj.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ expTopologyGraph6.loopless.irrefl _ h.1⟩

/-- The $6$-client Figure 1 topologies form a strict chain
`SimpleGraph.cycleGraph 6 ≤ randomTopologyGraph6 ≤ expTopologyGraph6 ≤`
`SimpleGraph.completeGraph (Fin 6)`. -/
theorem fig1_topology_hierarchy :
    (SimpleGraph.cycleGraph 6 ≤ randomTopologyGraph6 ∧
      SimpleGraph.cycleGraph 6 ≠ randomTopologyGraph6) ∧
    (randomTopologyGraph6 ≤ expTopologyGraph6 ∧ randomTopologyGraph6 ≠ expTopologyGraph6) ∧
    (expTopologyGraph6 ≤ SimpleGraph.completeGraph (Fin 6) ∧
      expTopologyGraph6 ≠ SimpleGraph.completeGraph (Fin 6)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i j hij
    have hne : i ≠ j := (SimpleGraph.cycleGraph 6).ne_of_adj hij
    have hcyc6 : ∀ u v : Fin 6, (SimpleGraph.cycleGraph 6).Adj u v ↔
        ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val) := by decide
    rw [hcyc6 i j] at hij
    refine ⟨⟨hne, by rcases hij with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]⟩, ?_⟩
    omega
  · intro h
    have hadj : (SimpleGraph.cycleGraph 6).Adj 0 2 := by
      rw [h]; exact ⟨⟨by decide, Or.inr (Or.inr (Or.inl rfl))⟩, by omega⟩
    revert hadj; decide
  · intro _ _ h; exact h.1
  · intro h
    have hadj : randomTopologyGraph6.Adj 0 4 := by
      rw [h]; exact ⟨by decide, Or.inr (Or.inr (Or.inr rfl))⟩
    exact hadj.2 (Or.inl ⟨rfl, rfl⟩)
  · intro _ _ h; exact h.1
  · intro h
    have hadj : expTopologyGraph6.Adj 0 3 := by
      rw [h]; simp
    rcases hadj with ⟨_, h1 | h2 | h3 | h4⟩ <;> omega

/-- The $3 \times 3$ grid communication topology `Combinatorics.Grid.rectGridGraph 3 3` of
Figure 1(c) is strictly sparser than the complete graph on $9$ clients. -/
theorem fig1_grid_3x3_ne_top : Combinatorics.Grid.rectGridGraph 3 3 ≠ ⊤ := by
  intro h
  have hadj : (Combinatorics.Grid.rectGridGraph 3 3).Adj (0, 0) (2, 2) := by
    rw [h]; decide
  rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hadj
  rcases hadj with ⟨h1, _⟩ | ⟨h2, _⟩ <;> simp_all

private theorem posSemidef_of_isHermitian_idempotent {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hH : A.IsHermitian) (hIdem : A * A = A) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  have h1 : star x ⬝ᵥ (A *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    have hAt : Aᵀ = A := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hH.eq]
    calc
      star x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((A * A) *ᵥ x) := by rw [star_trivial, hIdem]
      _ = x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) := by rw [← Matrix.mulVec_mulVec, hAt]
      _ = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- On the fully connected topology $K_m$ ($m \ge 1$), `Matrix.completeConsensus (Fin m)` is a
valid gossip matrix. -/
theorem isGossipMatrix_completeGraph (m : ℕ) [NeZero m] :
    IsGossipMatrix (SimpleGraph.completeGraph (Fin m)) (Matrix.completeConsensus (Fin m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hP_pos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr hm_pos
  have hP_le_one : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm_ge_one
  refine ⟨fun _ _ ↦ ?_,
    fun _ _ ↦ ⟨fun h ↦ (h.2 h.1).elim, fun _ ↦ ?_⟩,
    Matrix.isSymm_completeConsensus (Fin m), ?_, ?_, ?_⟩
  · rw [Matrix.completeConsensus_apply, Fintype.card_fin]; exact ⟨hP_pos.le, hP_le_one⟩
  · rw [Matrix.completeConsensus_apply, Fintype.card_fin]; exact hP_pos
  · intro v; constructor
    · intro hv; rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
      refine ⟨(m : ℝ)⁻¹ * ∑ j : Fin m, v j, ?_⟩
      ext i; have hi := congr_fun hv i
      simpa [Matrix.completeConsensus_mulVec_apply, Fintype.card_fin] using hi
    · rintro ⟨c, rfl⟩
      have hPv : Matrix.completeConsensus (Fin m) *ᵥ (fun _ : Fin m ↦ c) = fun _ ↦ c := by
        ext i; simp [Matrix.completeConsensus_mulVec_apply, Fintype.card_fin, hm_pos.ne']
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPv, sub_self]
  · refine posSemidef_of_isHermitian_idempotent
      (Matrix.isHermitian_one.sub (isHermitian_completeConsensus m)) ?_
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.completeConsensus_mul_self, sub_self, sub_zero]
  · have hP_psd : (Matrix.completeConsensus (Fin m)).PosSemidef :=
      posSemidef_of_isHermitian_idempotent (isHermitian_completeConsensus m)
        Matrix.completeConsensus_mul_self
    have h1_pd : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      rw [Matrix.one_mulVec, star_trivial]
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    exact Matrix.PosDef.posSemidef_add hP_psd h1_pd

/-- `Matrix.completeConsensus (Fin m)` on the complete graph $K_m$ has $\psi(\mathbf{P}) = 0$. -/
theorem spectralRadiusPsi_completeGraph (m : ℕ) [NeZero m] :
    spectralRadiusPsi (isGossipMatrix_completeGraph m) = 0 := by
  set hW := isGossipMatrix_completeGraph m
  have heig_zero_or_one :
      ∀ k : Fin m, hW.isHermitian.eigenvalues k = 0 ∨ hW.isHermitian.eigenvalues k = 1 := by
    intro k
    set u : Fin m → ℝ := ⇑(hW.isHermitian.eigenvectorBasis k)
    have h1 : Matrix.completeConsensus (Fin m) *ᵥ u = hW.isHermitian.eigenvalues k • u :=
      hW.isHermitian.mulVec_eigenvectorBasis k
    have h2 : Matrix.completeConsensus (Fin m) *ᵥ
        (Matrix.completeConsensus (Fin m) *ᵥ u) =
        (hW.isHermitian.eigenvalues k ^ 2) • u := by
      rw [h1, Matrix.mulVec_smul, h1, smul_smul, sq]
    rw [Matrix.mulVec_mulVec, Matrix.completeConsensus_mul_self, h1] at h2
    have hdot := congr_arg (dotProduct u) h2
    rw [dotProduct_smul, dotProduct_smul, dotProduct_eigenvectorBasis_self, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one] at hdot
    have hfac : hW.isHermitian.eigenvalues k * (hW.isHermitian.eigenvalues k - 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h1'
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1')
  have heig₀_zero :
      ∀ (j : Fin (Fintype.card (Fin m))), 0 < j.val → hW.isHermitian.eigenvalues₀ j = 0 := by
    intro j hj
    have hlt := hW.eigenvalues₀_lt_one_of_pos j hj
    let e : Fin (Fintype.card (Fin m)) ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin _)
    have heq : hW.isHermitian.eigenvalues₀ j = hW.isHermitian.eigenvalues (e j) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rcases heig_zero_or_one (e j) with h0 | h1
    · rw [heq, h0]
    · rw [heq, h1] at hlt; exact (lt_irrefl 1 hlt).elim
  unfold spectralRadiusPsi; split_ifs with hm2
  · rw [heig₀_zero ⟨1, by rw [Fintype.card_fin]; omega⟩ (by simp),
      heig₀_zero ⟨m - 1, by rw [Fintype.card_fin]; omega⟩ (by simp; omega),
      abs_zero, max_self]
  · rfl

/-! ### Sparse 4-Client Ring Gossip Matrix Instantiation ($\psi = 1/2$) -/

/-- The 4-client cycle topology is strictly sparser than the complete graph $K_4$. -/
theorem cycleGraph4_ne_top : SimpleGraph.cycleGraph 4 ≠ ⊤ := by
  rw [ne_eq, SimpleGraph.cycleGraph_eq_top_iff]
  omega

/-- Lazy random-walk gossip matrix
$\mathbf{W} = \frac{1}{2}\mathbf{I} + \frac{1}{4}\mathbf{A}_{C_4}$
on the 4-client cycle topology `SimpleGraph.cycleGraph 4`. -/
noncomputable def ring4GossipMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (1 / 2 : ℝ)
    else if (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val then (1 / 4 : ℝ)
    else 0

/-- `ring4GossipMatrix` satisfies all gossip-matrix properties on the sparse 4-client cycle. -/
theorem isGossipMatrix_cycleGraph4 :
    IsGossipMatrix (SimpleGraph.cycleGraph 4) ring4GossipMatrix := by
  have hsymm : ring4GossipMatrix.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ring4GossipMatrix]
  have hHerm_sub : (1 - ring4GossipMatrix).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_one, hsymm.eq]
  have hHerm_add : (ring4GossipMatrix + 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      Matrix.transpose_one, hsymm.eq]
  refine ⟨?_, ?_, hsymm, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [ring4GossipMatrix]
  · intro i j
    have hcyc4 : ∀ u v : Fin 4, (SimpleGraph.cycleGraph 4).Adj u v ↔
        ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val) := by decide
    rw [hcyc4 i j]
    fin_cases i <;> fin_cases j <;> simp [ring4GossipMatrix]
  · intro v; constructor
    · intro hv
      have h0 := congr_fun hv 0
      have h1 := congr_fun hv 1
      have h2 := congr_fun hv 2
      have h3 := congr_fun hv 3
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        ring4GossipMatrix] at h0 h1 h2 h3
      norm_num [Matrix.sub_apply, Matrix.one_apply] at h0 h1 h2 h3
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i
      · rfl
      · change v 1 = v 0; linarith
      · change v 2 = v 0; linarith
      · change v 3 = v 0; linarith
    · rintro ⟨c, rfl⟩
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ring4GossipMatrix] <;>
        ring
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm_sub fun x ↦ ?_
    have hquad : star x ⬝ᵥ ((1 - ring4GossipMatrix) *ᵥ x) =
        (1 / 4 : ℝ) * ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 +
          (x 2 - x 3) ^ 2 + (x 3 - x 0) ^ 2) := by
      simp only [star_trivial, dotProduct, Fin.sum_univ_four, Matrix.mulVec, ring4GossipMatrix]
      norm_num [Matrix.sub_apply, Matrix.one_apply]; ring
    rw [hquad]; positivity
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm_add fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ ((ring4GossipMatrix + 1) *ᵥ x) =
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) +
          (1 / 4 : ℝ) * ((x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 +
            (x 2 + x 3) ^ 2 + (x 3 + x 0) ^ 2) := by
      simp only [star_trivial, dotProduct, Fin.sum_univ_four, Matrix.mulVec, ring4GossipMatrix]
      norm_num [Matrix.add_apply, Matrix.one_apply]; ring
    rw [hquad]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hsum_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      have h0 : 0 ≤ x 0 ^ 2 := sq_nonneg _
      have h1 : 0 ≤ x 1 ^ 2 := sq_nonneg _
      have h2 : 0 ≤ x 2 ^ 2 := sq_nonneg _
      have h3 : 0 ≤ x 3 ^ 2 := sq_nonneg _
      fin_cases i
      · have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi; linarith
      · have hp : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi; linarith
      · have hp : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hi; linarith
      · have hp : 0 < x 3 ^ 2 := sq_pos_of_ne_zero hi; linarith
    have hrest : 0 ≤ (1 / 4 : ℝ) * ((x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 +
        (x 2 + x 3) ^ 2 + (x 3 + x 0) ^ 2) := by positivity
    linarith

/-- The sparse 4-client cycle gossip matrix has exact spectral radius $\psi(\mathbf{W}) = 1 / 2$.
-/
theorem spectralRadiusPsi_cycleGraph4 :
    spectralRadiusPsi isGossipMatrix_cycleGraph4 = 1 / 2 := by
  set hW := isGossipMatrix_cycleGraph4
  have hminpoly : ∀ v : Fin 4 → ℝ,
      ring4GossipMatrix *ᵥ
        ((ring4GossipMatrix - (1 / 2 : ℝ) • 1) *ᵥ ((ring4GossipMatrix - 1) *ᵥ v)) = 0 := by
    intro v; ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ring4GossipMatrix, Matrix.one_apply] <;>
      ring
  have heig_tri : ∀ k : Fin 4,
      hW.isHermitian.eigenvalues k = 0 ∨
        hW.isHermitian.eigenvalues k = 1 / 2 ∨
        hW.isHermitian.eigenvalues k = 1 := by
    intro k
    set u : Fin 4 → ℝ := ⇑(hW.isHermitian.eigenvectorBasis k)
    set μ := hW.isHermitian.eigenvalues k
    have hu1 : (ring4GossipMatrix - 1) *ᵥ u = (μ - 1) • u := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hW.isHermitian.mulVec_eigenvectorBasis,
        sub_smul, one_smul]
    have hu2 : (ring4GossipMatrix - (1 / 2 : ℝ) • 1) *ᵥ u = (μ - 1 / 2) • u := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hW.isHermitian.mulVec_eigenvectorBasis, sub_smul]
    have h0 := hminpoly u
    rw [hu1, Matrix.mulVec_smul, hu2, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hW.isHermitian.mulVec_eigenvectorBasis, smul_smul, smul_smul] at h0
    have hdot := congr_arg (dotProduct u) h0
    rw [dotProduct_smul, dotProduct_zero, dotProduct_eigenvectorBasis_self, smul_eq_mul,
      mul_one] at hdot
    rcases mul_eq_zero.mp hdot with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inr (Or.inr (sub_eq_zero.mp h1))
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inl h3
  have hpsi_le : spectralRadiusPsi hW ≤ 1 / 2 := by
    have hj_le : ∀ (j : Fin (Fintype.card (Fin 4))), 0 < j.val →
        |hW.isHermitian.eigenvalues₀ j| ≤ 1 / 2 := by
      intro j hj
      have hlt := hW.eigenvalues₀_lt_one_of_pos j hj
      let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := Fintype.equivOfCardEq (Fintype.card_fin _)
      have heq : hW.isHermitian.eigenvalues₀ j = hW.isHermitian.eigenvalues (e j) := by
        simp [Matrix.IsHermitian.eigenvalues, e]
      rcases heig_tri (e j) with h0 | hhalf | h1
      · rw [heq, h0]; norm_num
      · rw [heq, hhalf]; norm_num
      · rw [heq, h1] at hlt; exact (lt_irrefl 1 hlt).elim
    unfold spectralRadiusPsi; split_ifs with hm2
    · exact max_le (hj_le ⟨1, by simp⟩ (by simp)) (hj_le ⟨3, by simp⟩ (by simp))
    · omega
  have hhalf_le : (1 / 2 : ℝ) ≤ spectralRadiusPsi hW := by
    let w : Fin 4 → ℝ := ![1, 0, -1, 0]
    have hw_mul : gossipUpdate (ring4GossipMatrix ^ 1 - Matrix.completeConsensus (Fin 4)) w =
        (1 / 2 : ℝ) • w := by
      ext i
      fin_cases i <;>
        norm_num [gossipUpdate_def, Fin.sum_univ_four, ring4GossipMatrix,
          Matrix.completeConsensus_apply, w]
    have hbound := norm_gossipUpdate_pow_sub_completeConsensus_sq_le hW 1 w
    rw [hw_mul, pow_one] at hbound
    have hsum_w : ∑ i : Fin 4, ‖w i‖ ^ 2 = 2 := by
      simp [Fin.sum_univ_four, w]
      norm_num
    have hsum_hw : ∑ i : Fin 4, ‖((1 / 2 : ℝ) • w) i‖ ^ 2 = 1 / 2 := by
      simp [Fin.sum_univ_four, w]
      norm_num
    rw [hsum_w, hsum_hw] at hbound
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ spectralRadiusPsi hW ^ 2 := by linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.sqrt_sq (spectralRadiusPsi_nonneg hW)] at hsqrt
  exact le_antisymm hpsi_le hhalf_le

end Papers.arxiv_2308_08290
