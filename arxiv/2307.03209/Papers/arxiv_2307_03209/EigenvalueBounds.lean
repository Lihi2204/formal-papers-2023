module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Laplacian Spectra of
   Semigraphs", arXiv:2307.03209, https://arxiv.org/abs/2307.03209. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03209.LaplacianPSD

/-!
# Bounds on the Largest Laplacian Eigenvalue of Semigraphs

This module formalizes the eigenvalue bounds in Section 3 of Pralhad M. Shinde,
*Laplacian Spectra of Semigraphs* (`arXiv:2307.03209`), establishing sharp repaired versions of
Theorems 3.1 and 3.3 (the formal disproofs of the two overstated literal bounds appear in
`Papers/arxiv_2307_03209/Counterexamples.lean` and are logged in
`README.md#formalization-notes`):

1. **Theorem 3.1 & Remark 3.2 (`main.tex:293-313`)**:
   - Exact Rayleigh/Cholesky-style lower bound `Δ + (1 / Δ) ∑_{k ≠ v₀} a_{v₀ k}² ≤ λₙ`.
   - Universal sharp repair: `Δ + 1 / 4 ≤ λₙ` for every semigraph with at least one edge.
   - Quarter-edge-free repair: `Δ + 1 / 2 ≤ λₙ`.
   - Full-edge / max-degree-pure repair: `Δ + 1 ≤ λₙ` (recovering Bapat Theorem 4.12 for graphs).
2. **Theorem 3.3 & Remark 3.4 (`main.tex:314-359`)**:
   - Degree decomposition `d_i = d_i^S + d_i^{1/2} + d_i^{1/4} + ∑_{l ≥ 2} d_i^l`.
   - Weighted common-neighbor quantity `C_w(i, j)` (derived in proof lines 350–351) vs. the
     unweighted literal `C(i, j)` (line 316).
   - Repaired Theorem 3.3: `∃ i j, G.Adjacent i j ∧ λₙ ≤ d_i + d_j - C_w(i, j)` (and the sharper
     `min`-weight bound `λₙ ≤ d_i + d_j - ∑_k min(a_{ik}, a_{jk})`).
-/

namespace Papers.arxiv_2307_03209

open scoped BigOperators Matrix InnerProductSpace

public section

namespace Semigraph

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ### Eigenbasis Helpers for the Largest Laplacian Eigenvalue -/

private lemma toEuclideanLin_inner_eq_quadForm (G : Semigraph V) (x : V → ℝ) :
    x ⬝ᵥ G.laplacianMatrix *ᵥ x =
      ⟪WithLp.toLp 2 x, G.laplacianMatrix.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]

private lemma quadForm_eq_sum_eigenvalues₀ (G : Semigraph V) (x : V → ℝ) :
    let hL := G.laplacianMatrix_isHermitian
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    x ⬝ᵥ G.laplacianMatrix *ᵥ x =
      ∑ i : Fin (Fintype.card V), hL.eigenvalues₀ i * (b.repr (WithLp.toLp 2 x) i) ^ 2 := by
  intro hL hT b
  set u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  rw [G.toEuclideanLin_inner_eq_quadForm x]
  change ⟪u, G.laplacianMatrix.toEuclideanLin u⟫_ℝ = _
  have hdecomp := (b.sum_repr' u).symm
  conv_lhs => rw [hdecomp]
  simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heig : G.laplacianMatrix.toEuclideanLin (b i) = hL.eigenvalues₀ i • b i :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace i
  have horth := orthonormal_iff_ite.mp b.orthonormal
  rw [Finset.sum_eq_single i]
  · rw [heig, inner_smul_right, horth i i, b.repr_apply_apply]; simp; ring
  · intro j _ hji
    rw [heig, inner_smul_right, horth j i]; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma quadForm_le_maxLaplacianEigenvalue_mul [Nonempty V] (G : Semigraph V) (x : V → ℝ) :
    x ⬝ᵥ G.laplacianMatrix *ᵥ x ≤ G.maxLaplacianEigenvalue * (x ⬝ᵥ x) := by
  set hL := G.laplacianMatrix_isHermitian
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hu_dot : x ⬝ᵥ x = ∑ i : Fin (Fintype.card V), (b.repr u i) ^ 2 := by
    have h1 : ‖u‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, dotProduct, sq]
    have h2 : ‖b.repr u‖ ^ 2 = ‖u‖ ^ 2 := by rw [b.repr.norm_map u]
    rw [← h1, ← h2, EuclideanSpace.norm_sq_eq]
    simp [sq]
  rw [G.quadForm_eq_sum_eigenvalues₀ x, hu_dot, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : hL.eigenvalues₀ i ≤ G.maxLaplacianEigenvalue := by
    rw [G.maxLaplacianEigenvalue_eq_eigenvalues₀_zero]
    exact hL.eigenvalues₀_antitone (Fin.zero_le i)
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- For any vector `x`, `‖L x‖² ≤ λₙ (xᵀ L x)` (since `0 ≤ λᵢ ≤ λₙ` for all eigenvalues of `L`). -/
theorem sum_sq_laplacianMatrix_mulVec_le_maxEigenvalue [Nonempty V] (G : Semigraph V) (x : V → ℝ) :
    ∑ v : V, (G.laplacianMatrix *ᵥ x) v ^ 2 ≤
      G.maxLaplacianEigenvalue * (x ⬝ᵥ G.laplacianMatrix *ᵥ x) := by
  set hL := G.laplacianMatrix_isHermitian
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have heig : ∀ i, G.laplacianMatrix.toEuclideanLin (b i) = hL.eigenvalues₀ i • b i :=
    fun i ↦ hT.apply_eigenvectorBasis finrank_euclideanSpace i
  have hnorm_sq :
      ∑ v : V, (G.laplacianMatrix *ᵥ x) v ^ 2 =
        ∑ i : Fin (Fintype.card V), (hL.eigenvalues₀ i) ^ 2 * (b.repr u i) ^ 2 := by
    have h1 : ‖G.laplacianMatrix.toEuclideanLin u‖ ^ 2 =
        ∑ v : V, (G.laplacianMatrix *ᵥ x) v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, Matrix.toEuclideanLin, Matrix.toLpLin_apply, sq]
    rw [← h1, ← b.repr.norm_map (G.laplacianMatrix.toEuclideanLin u), EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : b.repr (G.laplacianMatrix.toEuclideanLin u) i =
        hL.eigenvalues₀ i * b.repr u i := by
      rw [b.repr_apply_apply, ← hT (b i) u, heig i, inner_smul_left, RCLike.conj_to_real,
        ← b.repr_apply_apply]
    rw [hcoord, Real.norm_eq_abs, sq_abs]; ring
  rw [hnorm_sq, G.quadForm_eq_sum_eigenvalues₀ x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnonneg : 0 ≤ hL.eigenvalues₀ i := by
    simpa [laplacianEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] using
      G.laplacianEigenvalues_nonneg i.rev
  have hle : hL.eigenvalues₀ i ≤ G.maxLaplacianEigenvalue := by
    rw [G.maxLaplacianEigenvalue_eq_eigenvalues₀_zero]
    exact hL.eigenvalues₀_antitone (Fin.zero_le i)
  have hsq : hL.eigenvalues₀ i ^ 2 ≤ G.maxLaplacianEigenvalue * hL.eigenvalues₀ i := by
    nlinarith
  nlinarith [sq_nonneg (b.repr u i)]

/-- Rayleigh quotient lower bound for `G.maxLaplacianEigenvalue`: if `L x = μ • x` with `x ≠ 0`,
then `μ ≤ G.maxLaplacianEigenvalue`. -/
theorem le_maxLaplacianEigenvalue_of_eigenvector [Nonempty V] (G : Semigraph V) {x : V → ℝ}
    {μ : ℝ} (hx : x ≠ 0) (heig : G.laplacianMatrix *ᵥ x = μ • x) :
    μ ≤ G.maxLaplacianEigenvalue := by
  have hdot_pos : 0 < x ⬝ᵥ x := by
    rw [dotProduct]
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun u _ ↦ mul_self_nonneg (x u))
      ⟨v, Finset.mem_univ v, mul_self_pos.mpr hv⟩
  have hq := G.quadForm_le_maxLaplacianEigenvalue_mul x
  rw [heig, dotProduct_smul, smul_eq_mul] at hq
  nlinarith

/-- If `G` has at least one edge, then `0 < G.maxDegree`. -/
theorem maxDegree_pos_of_edges_nonempty [Nonempty V] (G : Semigraph V) (he : G.edges.Nonempty) :
    0 < G.maxDegree := by
  obtain ⟨e, hemem⟩ := he
  induction e using SemigraphEdge.ind with
  | h l hl hn =>
    have h0 : 0 < l.length := by omega
    have h1 : 1 < l.length := by omega
    set u := l[0]'h0
    set v := l[1]'h1
    have hu : u ∈ SemigraphEdge.mk l hl hn := SemigraphEdge.mem_mk.mpr (List.getElem_mem h0)
    have hv : v ∈ SemigraphEdge.mk l hl hn := SemigraphEdge.mem_mk.mpr (List.getElem_mem h1)
    have huv : u ≠ v := by
      intro heq
      have hinj : (⟨0, h0⟩ : Fin l.length) = ⟨1, h1⟩ :=
        List.nodup_iff_injective_getElem.mp hn heq
      simp at hinj
    have hadj : G.Adjacent u v := (G.adjacent_iff u v).mpr ⟨huv, _, hemem, hu, hv⟩
    have hpos : 0 < G.adjMatrix u v := (G.adjMatrix_pos_iff u v).mpr hadj
    have hdeg_pos : 0 < G.degree u := by
      rw [degree_def]
      exact Finset.sum_pos' (fun w _ ↦ G.adjMatrix_nonneg u w) ⟨v, Finset.mem_univ v, hpos⟩
    exact lt_of_lt_of_le hdeg_pos (G.degree_le_maxDegree u)

/-- If `G` has at least one edge, then `0 < G.maxLaplacianEigenvalue`. -/
theorem maxLaplacianEigenvalue_pos_of_edges_nonempty [Nonempty V] (G : Semigraph V)
    (he : G.edges.Nonempty) : 0 < G.maxLaplacianEigenvalue := by
  obtain ⟨v₀, hv₀⟩ := G.exists_degree_eq_maxDegree
  have hdeg_pos : 0 < G.degree v₀ := hv₀ ▸ G.maxDegree_pos_of_edges_nonempty he
  set x : V → ℝ := Pi.single v₀ 1
  have hquad : x ⬝ᵥ G.laplacianMatrix *ᵥ x = G.degree v₀ := by
    simp [x, dotProduct, Matrix.mulVec, Pi.single_apply, laplacianMatrix_apply]
  have hdot : x ⬝ᵥ x = 1 := by
    simp [x, dotProduct, Pi.single_apply]
  have hq := G.quadForm_le_maxLaplacianEigenvalue_mul x
  rw [hquad, hdot, mul_one] at hq
  linarith

/-! ### Theorem 3.1 & Remark 3.2: Exact Lower Bound and Sharp Repairs (`main.tex:293-313`) -/

/-- Exact Cholesky/Rayleigh lower bound on `λₙ`: for any maximum-degree vertex `v₀` of a semigraph
with at least one edge, `Δ + (1 / Δ) ∑_{v ≠ v₀} a_{v₀ v}² ≤ λₙ`. -/
theorem maxLaplacianEigenvalue_ge_maxDegree_add_sq_div [Nonempty V] (G : Semigraph V)
    (he : G.edges.Nonempty) {v₀ : V} (hv₀ : G.degree v₀ = G.maxDegree) :
    G.maxDegree + (∑ v ∈ Finset.univ.erase v₀, G.adjMatrix v₀ v ^ 2) / G.maxDegree ≤
      G.maxLaplacianEigenvalue := by
  have hΔ : 0 < G.maxDegree := G.maxDegree_pos_of_edges_nonempty he
  set x : V → ℝ := Pi.single v₀ 1
  have hmul : ∀ v : V, (G.laplacianMatrix *ᵥ x) v = G.laplacianMatrix v v₀ := fun v ↦ by
    simp [x, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hquad : x ⬝ᵥ G.laplacianMatrix *ᵥ x = G.maxDegree := by
    rw [← hv₀]
    simp [x, dotProduct, Matrix.mulVec, Pi.single_apply, laplacianMatrix_apply]
  have hsum_sq :
      ∑ v : V, (G.laplacianMatrix *ᵥ x) v ^ 2 =
        G.maxDegree ^ 2 + ∑ v ∈ Finset.univ.erase v₀, G.adjMatrix v₀ v ^ 2 := by
    simp_rw [hmul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), laplacianMatrix_diag, hv₀]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
    rw [G.laplacianMatrix_offDiag hne, neg_sq]
    have hsym : G.adjMatrix v v₀ = G.adjMatrix v₀ v := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun G.adjMatrix_symm v₀) v
    rw [hsym]
  have hineq := G.sum_sq_laplacianMatrix_mulVec_le_maxEigenvalue x
  rw [hsum_sq, hquad] at hineq
  have hdiv :
      (∑ v ∈ Finset.univ.erase v₀, G.adjMatrix v₀ v ^ 2) / G.maxDegree ≤
        G.maxLaplacianEigenvalue - G.maxDegree :=
    (div_le_iff₀ hΔ).mpr (by nlinarith)
  linarith

/-- Universal lower bound for general semigraphs with at least one edge: `λₙ ≥ Δ + 1 / 4`.
This constant `1 / 4` is sharp for semigraphs with quarter edges (and cannot be improved to `1`). -/
theorem maxLaplacianEigenvalue_ge_maxDegree_add_quarter [Nonempty V] (G : Semigraph V)
    (he : G.edges.Nonempty) :
    G.maxDegree + 1 / 4 ≤ G.maxLaplacianEigenvalue := by
  obtain ⟨v₀, hv₀⟩ := G.exists_degree_eq_maxDegree
  have hΔ : 0 < G.maxDegree := G.maxDegree_pos_of_edges_nonempty he
  have hbase := G.maxLaplacianEigenvalue_ge_maxDegree_add_sq_div he hv₀
  have hsum :
      (1 / 4 : ℝ) * G.maxDegree ≤ ∑ v ∈ Finset.univ.erase v₀, G.adjMatrix v₀ v ^ 2 := by
    rw [← hv₀, degree_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
      adjMatrix_diag, zero_add, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hadj : G.Adjacent v₀ v
    · have hge := G.quarter_le_adjMatrix_of_adjacent hadj
      have hpos := (G.adjMatrix_pos_iff v₀ v).mpr hadj
      nlinarith
    · rw [G.adjMatrix_eq_zero_of_not_adjacent hadj]; norm_num
  have hdiv : (1 / 4 : ℝ) ≤
      (∑ v ∈ Finset.univ.erase v₀, G.adjMatrix v₀ v ^ 2) / G.maxDegree := by
    rw [le_div_iff₀ hΔ]; linarith
  linarith

/-- Lower bound for quarter-edge-free semigraphs with at least one edge: `λₙ ≥ Δ + 1 / 2`
(asymptotically sharp on `S^3_{2, n}`). -/
theorem maxLaplacianEigenvalue_ge_maxDegree_add_half [Nonempty V] (G : Semigraph V)
    (he : G.edges.Nonempty) (hnoq : ∀ u v, ¬ G.IsQuarterPair u v) :
    G.maxDegree + 1 / 2 ≤ G.maxLaplacianEigenvalue := by
  obtain ⟨v₀, hv₀⟩ := G.exists_degree_eq_maxDegree
  have hΔ : 0 < G.maxDegree := G.maxDegree_pos_of_edges_nonempty he
  have hbase := G.maxLaplacianEigenvalue_ge_maxDegree_add_sq_div he hv₀
  have hsum :
      (1 / 2 : ℝ) * G.maxDegree ≤ ∑ v ∈ Finset.univ.erase v₀, G.adjMatrix v₀ v ^ 2 := by
    rw [← hv₀, degree_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
      adjMatrix_diag, zero_add, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hadj : G.Adjacent v₀ v
    · rcases (G.adjacent_iff v₀ v).mp hadj with ⟨hne, e, hemem, hv₀e, hve⟩
      have hge : (1 / 2 : ℝ) ≤ G.adjMatrix v₀ v := by
        rw [G.adjMatrix_eq_edgeWeight hemem hv₀e hve hne, edgeWeight_def]
        split_ifs with h1 h2 h3
        · exact absurd ((G.isQuarterPair_iff v₀ v).mpr
            ⟨hne, e, hemem, hv₀e, hve, h2.1, h2.2.1, h2.2.2⟩) (hnoq v₀ v)
        · norm_num
        · have h1' : 1 ≤ e.edgeDist v₀ v :=
            SemigraphEdge.edgeDist_pos_iff.mpr ⟨hv₀e, hve, hne⟩
          have : (1 : ℝ) ≤ (e.edgeDist v₀ v : ℝ) := by exact_mod_cast h1'
          linarith
        · exact absurd ⟨hv₀e, hve, hne⟩ h1
      nlinarith
    · rw [G.adjMatrix_eq_zero_of_not_adjacent hadj]; norm_num
  have hdiv : (1 / 2 : ℝ) ≤
      (∑ v ∈ Finset.univ.erase v₀, G.adjMatrix v₀ v ^ 2) / G.maxDegree := by
    rw [le_div_iff₀ hΔ]; linarith
  linarith

/-- Lower bound `λₙ ≥ Δ + 1` when `G` has at least one edge and a maximum-degree vertex has no
incident quarter or partial half edges. -/
theorem maxLaplacianEigenvalue_ge_maxDegree_add_one_of_no_half_quarter [Nonempty V]
    (G : Semigraph V) (he : G.edges.Nonempty) {v₀ : V} (hv₀ : G.degree v₀ = G.maxDegree)
    (hnoq : ∀ v, ¬ G.IsQuarterPair v₀ v) (hnoh : ∀ v, ¬ G.IsPartialHalfPair v₀ v) :
    G.maxDegree + 1 ≤ G.maxLaplacianEigenvalue := by
  have hΔ : 0 < G.maxDegree := G.maxDegree_pos_of_edges_nonempty he
  have hbase := G.maxLaplacianEigenvalue_ge_maxDegree_add_sq_div he hv₀
  have hsum :
      G.maxDegree ≤ ∑ v ∈ Finset.univ.erase v₀, G.adjMatrix v₀ v ^ 2 := by
    rw [← hv₀, degree_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
      adjMatrix_diag, zero_add]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hadj : G.Adjacent v₀ v
    · rcases (G.adjacent_iff v₀ v).mp hadj with ⟨hne, e, hemem, hv₀e, hve⟩
      have hge : (1 : ℝ) ≤ G.adjMatrix v₀ v := by
        rw [G.adjMatrix_eq_edgeWeight hemem hv₀e hve hne, edgeWeight_def]
        split_ifs with h1 h2 h3
        · exact absurd ((G.isQuarterPair_iff v₀ v).mpr
            ⟨hne, e, hemem, hv₀e, hve, h2.1, h2.2.1, h2.2.2⟩) (hnoq v)
        · exact absurd ((G.isPartialHalfPair_iff v₀ v).mpr
            ⟨hnoq v, e, hemem, h3.1, h3.2⟩) (hnoh v)
        · have h1' : 1 ≤ e.edgeDist v₀ v :=
            SemigraphEdge.edgeDist_pos_iff.mpr ⟨hv₀e, hve, hne⟩
          exact_mod_cast h1'
        · exact absurd ⟨hv₀e, hve, hne⟩ h1
      nlinarith
    · rw [G.adjMatrix_eq_zero_of_not_adjacent hadj]; norm_num
  have hdiv : (1 : ℝ) ≤
      (∑ v ∈ Finset.univ.erase v₀, G.adjMatrix v₀ v ^ 2) / G.maxDegree := by
    rw [le_div_iff₀ hΔ]; linarith
  linarith

/-- Specialization of `maxLaplacianEigenvalue_ge_maxDegree_add_one_of_no_half_quarter` to
semigraphs whose edges are all full edges (including ordinary graphs). -/
theorem maxLaplacianEigenvalue_ge_maxDegree_add_one_of_full [Nonempty V] (G : Semigraph V)
    (he : G.edges.Nonempty) (hfull : ∀ e ∈ G.edges, G.IsFullEdge e) :
    G.maxDegree + 1 ≤ G.maxLaplacianEigenvalue := by
  obtain ⟨v₀, hv₀⟩ := G.exists_degree_eq_maxDegree
  refine G.maxLaplacianEigenvalue_ge_maxDegree_add_one_of_no_half_quarter he hv₀ ?_ ?_
  · intro v hq
    rcases (G.isQuarterPair_iff v₀ v).mp hq with ⟨_, e, hemem, hv₀e, _, hlen, hm₀, _⟩
    have hend : e.IsEnd v₀ := SemigraphEdge.isEnd_of_length_two hlen hv₀e
    have hpe : G.IsPureEnd v₀ := ((G.isFullEdge_iff e).mp (hfull e hemem)).2 v₀ hend
    exact ((G.isPureEnd_iff_not_isMiddleEnd_of_isEnd hemem hend).mp hpe) hm₀
  · intro v hh
    rcases (G.isPartialHalfPair_iff v₀ v).mp hh with ⟨_, e, hemem, _, ⟨he0, hm0⟩ | ⟨hev, hmv⟩⟩
    · exact ((G.isPureEnd_iff_not_isMiddleEnd_of_isEnd hemem he0).mp
        (((G.isFullEdge_iff e).mp (hfull e hemem)).2 v₀ he0)) hm0
    · exact ((G.isPureEnd_iff_not_isMiddleEnd_of_isEnd hemem hev).mp
        (((G.isFullEdge_iff e).mp (hfull e hemem)).2 v hev)) hmv

/-! ### Degree Parts and Common-Neighbor Quantities (`main.tex:314-316`) -/

/-- Degree contribution `d_i^S` from incident partial edges (`main.tex:314`). -/
noncomputable def degPartial (G : Semigraph V) (i : V) : ℝ :=
  ∑ _k ∈ Finset.univ.filter (fun k ↦ G.IsPartialEdgePair k i), (1 : ℝ)

/-- Degree contribution `d_i^{1/2}` from incident partial half edges (`main.tex:314`). -/
noncomputable def degPartialHalf (G : Semigraph V) (i : V) : ℝ :=
  ∑ _k ∈ Finset.univ.filter (fun k ↦ G.IsPartialHalfPair k i), (1 / 2 : ℝ)

/-- Degree contribution `d_i^{1/4}` from incident quarter edges (`main.tex:314`). -/
noncomputable def degQuarter (G : Semigraph V) (i : V) : ℝ :=
  ∑ _k ∈ Finset.univ.filter (fun k ↦ G.IsQuarterPair k i), (1 / 4 : ℝ)

/-- Degree contribution `d_i^l` from adjacent vertices at distance `l ≥ 2` (`main.tex:314`). -/
noncomputable def degDist (G : Semigraph V) (l : ℕ) (i : V) : ℝ :=
  ∑ _k ∈ Finset.univ.filter (fun k ↦ G.IsDistPair l k i), (l : ℝ)

/-- Number `C_S(i, j)` of common partial-edge neighbors of `i` and `j` (`main.tex:316`). -/
def commonPartial (G : Semigraph V) (i j : V) : ℕ :=
  (Finset.univ.filter (fun k ↦ G.IsPartialEdgePair k i ∧ G.IsPartialEdgePair k j)).card

lemma commonPartial_def (G : Semigraph V) (i j : V) :
    G.commonPartial i j =
      (Finset.univ.filter (fun k ↦ G.IsPartialEdgePair k i ∧ G.IsPartialEdgePair k j)).card := by
  rfl

/-- Number `C_{1/2}(i, j)` of common partial-half-edge neighbors of `i` and `j` (`main.tex:316`). -/
def commonPartialHalf (G : Semigraph V) (i j : V) : ℕ :=
  (Finset.univ.filter (fun k ↦ G.IsPartialHalfPair k i ∧ G.IsPartialHalfPair k j)).card

lemma commonPartialHalf_def (G : Semigraph V) (i j : V) :
    G.commonPartialHalf i j =
      (Finset.univ.filter (fun k ↦ G.IsPartialHalfPair k i ∧ G.IsPartialHalfPair k j)).card := by
  rfl

/-- Number `C_{1/4}(i, j)` of common quarter-edge neighbors of `i` and `j` (`main.tex:316`). -/
def commonQuarter (G : Semigraph V) (i j : V) : ℕ :=
  (Finset.univ.filter (fun k ↦ G.IsQuarterPair k i ∧ G.IsQuarterPair k j)).card

lemma commonQuarter_def (G : Semigraph V) (i j : V) :
    G.commonQuarter i j =
      (Finset.univ.filter (fun k ↦ G.IsQuarterPair k i ∧ G.IsQuarterPair k j)).card := by
  rfl

/-- Number `C_l(i, j)` of common neighbors at distance `l ≥ 2` from both `i` and `j`
(`main.tex:316`). -/
def commonDist (G : Semigraph V) (l : ℕ) (i j : V) : ℕ :=
  (Finset.univ.filter (fun k ↦ G.IsDistPair l k i ∧ G.IsDistPair l k j)).card

lemma commonDist_def (G : Semigraph V) (l : ℕ) (i j : V) :
    G.commonDist l i j =
      (Finset.univ.filter (fun k ↦ G.IsDistPair l k i ∧ G.IsDistPair l k j)).card := by
  rfl

/-- Literal common-neighbor quantity `C(i, j) = C_S + C_{1/2} + C_{1/4} + ∑_{l=2}^{|V|-1} l C_l`
printed on `main.tex:316` (omitting weights `1/2` and `1/4`). -/
noncomputable def commonLiteral (G : Semigraph V) (i j : V) : ℝ :=
  (G.commonPartial i j : ℝ) + (G.commonPartialHalf i j : ℝ) + (G.commonQuarter i j : ℝ) +
    ∑ l ∈ Finset.Icc 2 (Fintype.card V - 1), (l : ℝ) * (G.commonDist l i j : ℝ)

/-- Weighted common-neighbor quantity `C_w(i, j) = C_S + (1/2) C_{1/2} + (1/4) C_{1/4} +
∑_{l=2}^{|V|-1} l C_l` appearing in the weighted upper bound on `λₙ`. -/
noncomputable def commonWeighted (G : Semigraph V) (i j : V) : ℝ :=
  (G.commonPartial i j : ℝ) + (1 / 2 : ℝ) * (G.commonPartialHalf i j : ℝ) +
    (1 / 4 : ℝ) * (G.commonQuarter i j : ℝ) +
    ∑ l ∈ Finset.Icc 2 (Fintype.card V - 1), (l : ℝ) * (G.commonDist l i j : ℝ)

lemma commonWeighted_def (G : Semigraph V) (i j : V) :
    G.commonWeighted i j =
      (G.commonPartial i j : ℝ) + (1 / 2 : ℝ) * (G.commonPartialHalf i j : ℝ) +
        (1 / 4 : ℝ) * (G.commonQuarter i j : ℝ) +
        ∑ l ∈ Finset.Icc 2 (Fintype.card V - 1), (l : ℝ) * (G.commonDist l i j : ℝ) := by
  rfl

lemma commonLiteral_def (G : Semigraph V) (i j : V) :
    G.commonLiteral i j =
      (G.commonPartial i j : ℝ) + (G.commonPartialHalf i j : ℝ) + (G.commonQuarter i j : ℝ) +
        ∑ l ∈ Finset.Icc 2 (Fintype.card V - 1), (l : ℝ) * (G.commonDist l i j : ℝ) := by
  rfl

private lemma edgeDist_lt_card (e : SemigraphEdge V) (u v : V) :
    e.edgeDist u v < Fintype.card V := by
  induction e using SemigraphEdge.ind with
  | h l hl hn =>
    simp only [SemigraphEdge.edgeDist_mk]
    split_ifs with h
    · have hlen : l.length ≤ Fintype.card V := by
        calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hn).symm
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card V := Finset.card_univ
      have hu := List.idxOf_lt_length_iff.mpr h.1
      have hv := List.idxOf_lt_length_iff.mpr h.2
      omega
    · exact Fintype.card_pos_iff.mpr ⟨l[0]'(by omega)⟩

/-- Degree decomposition `d_i = d_i^S + d_i^{1/2} + d_i^{1/4} + ∑_{l=2}^{|V|-1} d_i^l`
(`main.tex:314`). -/
theorem degree_eq_sum_parts (G : Semigraph V) (i : V) :
    G.degree i =
      G.degPartial i + G.degPartialHalf i + G.degQuarter i +
        ∑ l ∈ Finset.Icc 2 (Fintype.card V - 1), G.degDist l i := by
  rw [degree_def, degPartial, degPartialHalf, degQuarter]
  simp_rw [degDist, Finset.sum_filter]
  rw [Finset.sum_comm (s := Finset.Icc 2 (Fintype.card V - 1)) (t := Finset.univ)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsym : G.adjMatrix i k = G.adjMatrix k i := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun G.adjMatrix_symm k) i
  rw [hsym]
  by_cases hq : G.IsQuarterPair k i
  · have h1 : ¬ G.IsPartialEdgePair k i := fun h ↦ ((G.isPartialEdgePair_iff k i).mp h).2.1 hq
    have h2 : ¬ G.IsPartialHalfPair k i := fun h ↦ ((G.isPartialHalfPair_iff k i).mp h).1 hq
    have h3 : ∀ l ∈ Finset.Icc 2 (Fintype.card V - 1), ¬ G.IsDistPair l k i := fun l _ hd ↦ by
      have hqa := G.adjMatrix_eq_quarter hq
      have hda := G.adjMatrix_eq_dist hd
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast ((G.isDistPair_iff l k i).mp hd).1
      linarith
    simp only [h1, h2, hq, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_zero (fun l hl ↦ by simp [h3 l hl]), add_zero, G.adjMatrix_eq_quarter hq]
  · by_cases hh : G.IsPartialHalfPair k i
    · have h1 : ¬ G.IsPartialEdgePair k i := fun h ↦ ((G.isPartialEdgePair_iff k i).mp h).2.2 hh
      have h3 : ∀ l ∈ Finset.Icc 2 (Fintype.card V - 1), ¬ G.IsDistPair l k i := fun l _ hd ↦ by
        have hha := G.adjMatrix_eq_half hh
        have hda := G.adjMatrix_eq_dist hd
        have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast ((G.isDistPair_iff l k i).mp hd).1
        linarith
      simp only [h1, hh, hq, ↓reduceIte, zero_add, add_zero]
      rw [Finset.sum_eq_zero (fun l hl ↦ by simp [h3 l hl]), add_zero, G.adjMatrix_eq_half hh]
    · by_cases hp : G.IsPartialEdgePair k i
      · have h3 : ∀ l ∈ Finset.Icc 2 (Fintype.card V - 1), ¬ G.IsDistPair l k i := fun l _ hd ↦ by
          have hpa := G.adjMatrix_eq_one_of_partialEdge hp
          have hda := G.adjMatrix_eq_dist hd
          have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast ((G.isDistPair_iff l k i).mp hd).1
          linarith
        simp only [hp, hh, hq, ↓reduceIte, add_zero]
        rw [Finset.sum_eq_zero (fun l hl ↦ by simp [h3 l hl]), add_zero,
          G.adjMatrix_eq_one_of_partialEdge hp]
      · simp only [hp, hh, hq, ↓reduceIte, zero_add]
        by_cases hadj : G.Adjacent k i
        · rcases (G.adjacent_iff k i).mp hadj with ⟨hne, e, hemem, hke, hie⟩
          set l₀ := e.edgeDist k i
          have hpos : 0 < l₀ := SemigraphEdge.edgeDist_pos_iff.mpr ⟨hke, hie, hne⟩
          have hne1 : l₀ ≠ 1 := by
            intro h1
            have hc : G.ConsecAdjacent k i :=
              (G.consecAdjacent_iff k i).mpr
                ⟨e, hemem, (SemigraphEdge.consecAdj_iff e k i).mpr h1⟩
            exact hp ((G.isPartialEdgePair_iff k i).mpr ⟨hc, hq, hh⟩)
          have hl₀2 : 2 ≤ l₀ := by omega
          have hl₀lt : l₀ < Fintype.card V := edgeDist_lt_card e k i
          have hl₀mem : l₀ ∈ Finset.Icc 2 (Fintype.card V - 1) :=
            Finset.mem_Icc.mpr ⟨hl₀2, by omega⟩
          have hdp : G.IsDistPair l₀ k i := (G.isDistPair_iff l₀ k i).mpr ⟨hl₀2, e, hemem, rfl⟩
          rw [G.adjMatrix_eq_dist hdp, Finset.sum_eq_single l₀]
          · simp [hdp]
          · intro l _ hne'
            have hnot : ¬ G.IsDistPair l k i := fun h' ↦ by
              have h1 := G.adjMatrix_eq_dist hdp
              have h2 := G.adjMatrix_eq_dist h'
              exact hne' (Nat.cast_injective (h1.symm.trans h2)).symm
            simp [hnot]
          · intro h; exact absurd hl₀mem h
        · rw [G.adjMatrix_eq_zero_of_not_adjacent hadj]
          symm
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hnot : ¬ G.IsDistPair l k i := fun hdist ↦ by
            rcases (G.isDistPair_iff l k i).mp hdist with ⟨hl, e, hemem, hd⟩
            have hpos : 0 < e.edgeDist k i := by omega
            obtain ⟨hke, hie, hne⟩ := SemigraphEdge.edgeDist_pos_iff.mp hpos
            exact hadj ((G.adjacent_iff k i).mpr ⟨hne, e, hemem, hke, hie⟩)
          simp [hnot]

private lemma commonWeighted_le_sum_min (G : Semigraph V) (i j : V) :
    G.commonWeighted i j ≤ ∑ k : V, min (G.adjMatrix i k) (G.adjMatrix j k) := by
  have hterm : ∀ k : V,
      (if G.IsPartialEdgePair k i ∧ G.IsPartialEdgePair k j then (1 : ℝ) else 0) +
      (if G.IsPartialHalfPair k i ∧ G.IsPartialHalfPair k j then (1 / 2 : ℝ) else 0) +
      (if G.IsQuarterPair k i ∧ G.IsQuarterPair k j then (1 / 4 : ℝ) else 0) +
      (∑ l ∈ Finset.Icc 2 (Fintype.card V - 1),
        if G.IsDistPair l k i ∧ G.IsDistPair l k j then (l : ℝ) else 0) ≤
      min (G.adjMatrix i k) (G.adjMatrix j k) := by
    intro k
    have hsym_i : G.adjMatrix i k = G.adjMatrix k i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun G.adjMatrix_symm k) i
    have hsym_j : G.adjMatrix j k = G.adjMatrix k j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun G.adjMatrix_symm k) j
    rw [hsym_i, hsym_j]
    have hmin_nn : 0 ≤ min (G.adjMatrix k i) (G.adjMatrix k j) :=
      le_min (G.adjMatrix_nonneg k i) (G.adjMatrix_nonneg k j)
    by_cases hq : G.IsQuarterPair k i ∧ G.IsQuarterPair k j
    · have h1 : ¬ (G.IsPartialEdgePair k i ∧ G.IsPartialEdgePair k j) :=
        fun h ↦ ((G.isPartialEdgePair_iff k i).mp h.1).2.1 hq.1
      have h2 : ¬ (G.IsPartialHalfPair k i ∧ G.IsPartialHalfPair k j) :=
        fun h ↦ ((G.isPartialHalfPair_iff k i).mp h.1).1 hq.1
      have h3 : ∀ l ∈ Finset.Icc 2 (Fintype.card V - 1),
          ¬ (G.IsDistPair l k i ∧ G.IsDistPair l k j) := by
        intro l _ hd
        have ha1 := G.adjMatrix_eq_quarter hq.1
        have ha2 := G.adjMatrix_eq_dist hd.1
        have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast ((G.isDistPair_iff l k i).mp hd.1).1
        linarith
      simp only [h1, h2, hq.1, hq.2, and_self, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_zero (fun l hl ↦ by simp [h3 l hl]), add_zero,
        G.adjMatrix_eq_quarter hq.1, G.adjMatrix_eq_quarter hq.2, min_self]
    · by_cases hh : G.IsPartialHalfPair k i ∧ G.IsPartialHalfPair k j
      · have h1 : ¬ (G.IsPartialEdgePair k i ∧ G.IsPartialEdgePair k j) :=
          fun h ↦ ((G.isPartialEdgePair_iff k i).mp h.1).2.2 hh.1
        have h3 : ∀ l ∈ Finset.Icc 2 (Fintype.card V - 1),
            ¬ (G.IsDistPair l k i ∧ G.IsDistPair l k j) := by
          intro l _ hd
          have ha1 := G.adjMatrix_eq_half hh.1
          have ha2 := G.adjMatrix_eq_dist hd.1
          have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast ((G.isDistPair_iff l k i).mp hd.1).1
          linarith
        simp only [h1, hh.1, hh.2, and_self, hq, ↓reduceIte, zero_add, add_zero]
        rw [Finset.sum_eq_zero (fun l hl ↦ by simp [h3 l hl]), add_zero,
          G.adjMatrix_eq_half hh.1, G.adjMatrix_eq_half hh.2, min_self]
      · by_cases hp : G.IsPartialEdgePair k i ∧ G.IsPartialEdgePair k j
        · have h3 : ∀ l ∈ Finset.Icc 2 (Fintype.card V - 1),
              ¬ (G.IsDistPair l k i ∧ G.IsDistPair l k j) := by
            intro l _ hd
            have ha1 := G.adjMatrix_eq_one_of_partialEdge hp.1
            have ha2 := G.adjMatrix_eq_dist hd.1
            have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast ((G.isDistPair_iff l k i).mp hd.1).1
            linarith
          simp only [hp.1, hp.2, and_self, hh, hq, ↓reduceIte, add_zero]
          rw [Finset.sum_eq_zero (fun l hl ↦ by simp [h3 l hl]), add_zero,
            G.adjMatrix_eq_one_of_partialEdge hp.1, G.adjMatrix_eq_one_of_partialEdge hp.2,
            min_self]
        · simp only [hp, hh, hq, ↓reduceIte, zero_add]
          by_cases hd : ∃ l ∈ Finset.Icc 2 (Fintype.card V - 1),
              G.IsDistPair l k i ∧ G.IsDistPair l k j
          · obtain ⟨l₀, hl₀mem, hl₀⟩ := hd
            rw [Finset.sum_eq_single l₀]
            · simp only [hl₀.1, hl₀.2, and_self, ↓reduceIte]
              rw [G.adjMatrix_eq_dist hl₀.1, G.adjMatrix_eq_dist hl₀.2, min_self]
            · intro l _ hne
              have hnot : ¬ (G.IsDistPair l k i ∧ G.IsDistPair l k j) := by
                intro hl'
                have h1 := G.adjMatrix_eq_dist hl₀.1
                have h2 := G.adjMatrix_eq_dist hl'.1
                have heq : (l₀ : ℝ) = (l : ℝ) := h1.symm.trans h2
                exact hne (Nat.cast_injective heq).symm
              simp [hnot]
            · intro h; exact absurd hl₀mem h
          · have hzero : ∀ l ∈ Finset.Icc 2 (Fintype.card V - 1),
                ¬ (G.IsDistPair l k i ∧ G.IsDistPair l k j) :=
              fun l hl hpair ↦ hd ⟨l, hl, hpair⟩
            rw [Finset.sum_eq_zero (fun l hl ↦ by simp [hzero l hl])]
            exact hmin_nn
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ hterm k)
  refine le_trans ?_ hsum
  rw [commonWeighted_def]
  simp only [Finset.sum_add_distrib, commonPartial, commonPartialHalf, commonQuarter, commonDist]
  have hS : (↑(Finset.univ.filter fun k ↦ G.IsPartialEdgePair k i ∧ G.IsPartialEdgePair k j).card :
      ℝ) = ∑ k : V, if G.IsPartialEdgePair k i ∧ G.IsPartialEdgePair k j then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  have hH : (1 / 2 : ℝ) *
      (↑(Finset.univ.filter fun k ↦ G.IsPartialHalfPair k i ∧ G.IsPartialHalfPair k j).card : ℝ) =
      ∑ k : V, if G.IsPartialHalfPair k i ∧ G.IsPartialHalfPair k j then (1 / 2 : ℝ) else 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
  have hQ : (1 / 4 : ℝ) *
      (↑(Finset.univ.filter fun k ↦ G.IsQuarterPair k i ∧ G.IsQuarterPair k j).card : ℝ) =
      ∑ k : V, if G.IsQuarterPair k i ∧ G.IsQuarterPair k j then (1 / 4 : ℝ) else 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
  have hD :
      ∑ l ∈ Finset.Icc 2 (Fintype.card V - 1),
        (l : ℝ) * (↑(Finset.univ.filter fun k ↦ G.IsDistPair l k i ∧ G.IsDistPair l k j).card : ℝ) =
      ∑ k : V, ∑ l ∈ Finset.Icc 2 (Fintype.card V - 1),
        if G.IsDistPair l k i ∧ G.IsDistPair l k j then (l : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
  rw [hS, hH, hQ, hD]

/-! ### Theorem 3.3 & Remark 3.4: Weighted Upper Bound (`main.tex:319-359`) -/

/-- Strong `min`-weight upper bound on `λₙ`: for every semigraph `G` with at least one edge,
there exist adjacent vertices `i, j` such that `λₙ ≤ d_i + d_j - ∑_k min(a_{ik}, a_{jk})`. -/
theorem exists_adj_maxLaplacianEigenvalue_le_sum_min [Nonempty V] (G : Semigraph V)
    (he : G.edges.Nonempty) :
    ∃ i j : V, G.Adjacent i j ∧
      G.maxLaplacianEigenvalue ≤
        G.degree i + G.degree j - ∑ k : V, min (G.adjMatrix i k) (G.adjMatrix j k) := by
  set hL := G.laplacianMatrix_isHermitian
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set idx0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  set x : V → ℝ := fun v ↦ b idx0 v
  have hlam_pos : 0 < G.maxLaplacianEigenvalue :=
    G.maxLaplacianEigenvalue_pos_of_edges_nonempty he
  have hx_eig : G.laplacianMatrix *ᵥ x = G.maxLaplacianEigenvalue • x := by
    have heig : G.laplacianMatrix.toEuclideanLin (b idx0) = hL.eigenvalues₀ idx0 • b idx0 :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx0
    rw [← G.maxLaplacianEigenvalue_eq_eigenvalues₀_zero] at heig
    ext v
    have hv := congrArg (fun u : EuclideanSpace ℝ V ↦ u v) heig
    simpa [x, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hv
  have hx_ne : x ≠ 0 := by
    intro h0
    have hnorm := b.orthonormal.1 idx0
    have hzero : b idx0 = 0 := by
      ext v; exact congrFun h0 v
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hx_sum : ∑ v : V, x v = 0 := by
    have h1 : (1 : V → ℝ) ⬝ᵥ (G.laplacianMatrix *ᵥ x) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.laplacianMatrix_isSymm.eq,
        G.laplacianMatrix_mulVec_one, zero_dotProduct]
    rw [hx_eig, dotProduct_smul, smul_eq_mul] at h1
    have hdot : (1 : V → ℝ) ⬝ᵥ x = 0 := (mul_eq_zero.mp h1).resolve_left hlam_pos.ne'
    simpa [dotProduct] using hdot
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hxi_pos : 0 < x i := by
    by_contra hle
    push Not at hle
    have hall_le : ∀ v : V, x v ≤ 0 := fun v ↦ (hi_max v (Finset.mem_univ v)).trans hle
    have hall_zero : ∀ v : V, x v = 0 := by
      intro v
      by_contra hne
      have hlt : x v < 0 := lt_of_le_of_ne (hall_le v) hne
      have hsum_neg : ∑ u : V, x u < 0 :=
        Finset.sum_neg' (fun u _ ↦ hall_le u) ⟨v, Finset.mem_univ v, hlt⟩
      linarith
    exact hx_ne (funext hall_zero)
  have hcomp_i : G.maxLaplacianEigenvalue * x i =
      G.degree i * x i - ∑ k : V, G.adjMatrix i k * x k := by
    have h := congrFun hx_eig i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, laplacianMatrix_apply,
      sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at h
    exact h.symm
  have hdiff_i : G.maxLaplacianEigenvalue * x i =
      ∑ k : V, G.adjMatrix i k * (x i - x k) := by
    rw [hcomp_i, degree_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  set nbrs : Finset V := Finset.univ.filter (fun k ↦ G.Adjacent i k)
  have hnbrs_ne : nbrs.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∑ k : V, G.adjMatrix i k * (x i - x k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬ G.Adjacent i k := by
        intro hadj
        have : k ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hadj⟩
        rw [hempty] at this; simp at this
      rw [G.adjMatrix_eq_zero_of_not_adjacent hnot, zero_mul]
    rw [hzero] at hdiff_i
    nlinarith
  obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image nbrs x hnbrs_ne
  have hij : G.Adjacent i j := (Finset.mem_filter.mp hj_mem).2
  have hxj_lt : x j < x i := by
    by_contra hge
    push Not at hge
    have hsum_le : ∑ k : V, G.adjMatrix i k * (x i - x k) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ ↦ ?_
      by_cases hadj : G.Adjacent i k
      · have hkm : k ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hadj⟩
        have hjk : x j ≤ x k := hj_min k hkm
        exact mul_nonpos_of_nonneg_of_nonpos (G.adjMatrix_nonneg i k) (by linarith)
      · rw [G.adjMatrix_eq_zero_of_not_adjacent hadj, zero_mul]
    nlinarith
  have hcomp_j : G.maxLaplacianEigenvalue * x j =
      G.degree j * x j - ∑ k : V, G.adjMatrix j k * x k := by
    have h := congrFun hx_eig j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, laplacianMatrix_apply,
      sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at h
    exact h.symm
  have hsub :
      G.maxLaplacianEigenvalue * (x i - x j) =
        G.degree i * x i - G.degree j * x j +
          ∑ k : V, (-(G.adjMatrix i k - min (G.adjMatrix i k) (G.adjMatrix j k)) * x k +
            (G.adjMatrix j k - min (G.adjMatrix i k) (G.adjMatrix j k)) * x k) := by
    have h1 : G.maxLaplacianEigenvalue * (x i - x j) =
        G.degree i * x i - G.degree j * x j -
          ∑ k : V, G.adjMatrix i k * x k + ∑ k : V, G.adjMatrix j k * x k := by
      linarith
    rw [h1]
    have h2 :
        ∑ k : V, (-(G.adjMatrix i k - min (G.adjMatrix i k) (G.adjMatrix j k)) * x k +
          (G.adjMatrix j k - min (G.adjMatrix i k) (G.adjMatrix j k)) * x k) =
        ∑ k : V, G.adjMatrix j k * x k - ∑ k : V, G.adjMatrix i k * x k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hsum_le :
      ∑ k : V, (-(G.adjMatrix i k - min (G.adjMatrix i k) (G.adjMatrix j k)) * x k +
        (G.adjMatrix j k - min (G.adjMatrix i k) (G.adjMatrix j k)) * x k) ≤
      ∑ k : V, (-(G.adjMatrix i k - min (G.adjMatrix i k) (G.adjMatrix j k)) * x j +
        (G.adjMatrix j k - min (G.adjMatrix i k) (G.adjMatrix j k)) * x i) := by
    refine Finset.sum_le_sum fun k _ ↦ add_le_add ?_ ?_
    · have hc : 0 ≤ G.adjMatrix i k - min (G.adjMatrix i k) (G.adjMatrix j k) :=
        sub_nonneg.mpr (min_le_left _ _)
      by_cases hadj : G.Adjacent i k
      · have hjk : x j ≤ x k := hj_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hadj⟩)
        nlinarith
      · have h0 : G.adjMatrix i k = 0 := G.adjMatrix_eq_zero_of_not_adjacent hadj
        have hmin0 : min (G.adjMatrix i k) (G.adjMatrix j k) = 0 := by
          rw [h0]; exact min_eq_left (G.adjMatrix_nonneg j k)
        rw [hmin0, h0]; norm_num
    · have hc : 0 ≤ G.adjMatrix j k - min (G.adjMatrix i k) (G.adjMatrix j k) :=
        sub_nonneg.mpr (min_le_right _ _)
      have hki : x k ≤ x i := hi_max k (Finset.mem_univ k)
      nlinarith
  have hrhs :
      G.degree i * x i - G.degree j * x j +
        ∑ k : V, (-(G.adjMatrix i k - min (G.adjMatrix i k) (G.adjMatrix j k)) * x j +
          (G.adjMatrix j k - min (G.adjMatrix i k) (G.adjMatrix j k)) * x i) =
      (G.degree i + G.degree j - ∑ k : V, min (G.adjMatrix i k) (G.adjMatrix j k)) *
        (x i - x j) := by
    simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, ← degree_def]
    ring
  refine ⟨i, j, hij, ?_⟩
  have hmul_le : G.maxLaplacianEigenvalue * (x i - x j) ≤
      (G.degree i + G.degree j - ∑ k : V, min (G.adjMatrix i k) (G.adjMatrix j k)) *
        (x i - x j) := by
    linarith
  exact le_of_mul_le_mul_right hmul_le (sub_pos.mpr hxj_lt)

/-- Weighted common-neighbor upper bound on `λₙ`: for every semigraph `G` with at least one edge,
there exist adjacent vertices `i, j` such that `λₙ ≤ d_i + d_j - C_w(i, j)`. -/
theorem exists_adj_maxLaplacianEigenvalue_le_weighted [Nonempty V] (G : Semigraph V)
    (he : G.edges.Nonempty) :
    ∃ i j : V, G.Adjacent i j ∧
      G.maxLaplacianEigenvalue ≤ G.degree i + G.degree j - G.commonWeighted i j := by
  obtain ⟨i, j, hij, hle⟩ := G.exists_adj_maxLaplacianEigenvalue_le_sum_min he
  exact ⟨i, j, hij, hle.trans (by linarith [G.commonWeighted_le_sum_min i j])⟩

/-- Specialization of the weighted upper bound to full-edge semigraphs (including ordinary graphs):
`C_w(i, j) = C(i, j)` and `∃ i ~ j, λₙ ≤ d_i + d_j - C(i, j)`. -/
theorem exists_adj_maxLaplacianEigenvalue_le_literal_of_full [Nonempty V] (G : Semigraph V)
    (he : G.edges.Nonempty) (hfull : ∀ e ∈ G.edges, G.IsFullEdge e) :
    ∃ i j : V, G.Adjacent i j ∧
      G.maxLaplacianEigenvalue ≤ G.degree i + G.degree j - G.commonLiteral i j := by
  obtain ⟨i, j, hij, hle⟩ := G.exists_adj_maxLaplacianEigenvalue_le_weighted he
  have hH0 : G.commonPartialHalf i j = 0 := by
    rw [commonPartialHalf, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    rcases (G.isPartialHalfPair_iff k i).mp hk.1 with ⟨_, e, hemem, _, ⟨hek, hmk⟩ | ⟨hei, hmi⟩⟩
    · exact ((G.isPureEnd_iff_not_isMiddleEnd_of_isEnd hemem hek).mp
        (((G.isFullEdge_iff e).mp (hfull e hemem)).2 k hek)) hmk
    · exact ((G.isPureEnd_iff_not_isMiddleEnd_of_isEnd hemem hei).mp
        (((G.isFullEdge_iff e).mp (hfull e hemem)).2 i hei)) hmi
  have hQ0 : G.commonQuarter i j = 0 := by
    rw [commonQuarter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hk
    rcases (G.isQuarterPair_iff k i).mp hk.1 with ⟨_, e, hemem, hke, _, hlen, hmk, _⟩
    have hend := SemigraphEdge.isEnd_of_length_two hlen hke
    exact ((G.isPureEnd_iff_not_isMiddleEnd_of_isEnd hemem hend).mp
      (((G.isFullEdge_iff e).mp (hfull e hemem)).2 k hend)) hmk
  have heq : G.commonWeighted i j = G.commonLiteral i j := by
    simp [commonWeighted_def, commonLiteral_def, hH0, hQ0]
  exact ⟨i, j, hij, heq ▸ hle⟩

end Semigraph

end

end Papers.arxiv_2307_03209
