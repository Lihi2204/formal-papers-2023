module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuaiyu Zhou, Yiheng Wei, Jinde Cao, Yang
   Liu, "Multi/Single-stage structured zero-gradient-sum approach for prescribed-time
   optimization", arXiv:2310.18915, https://arxiv.org/abs/2310.18915. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import TauCeti.Analysis.Matrix.CovariancePseudoInverse
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Weighted Graph Laplacian Spectral Theory for `arxiv-2310.18915`

This module formalizes Subsection II-B of Zhou, Wei, Cao, and Liu, "Multi/Single-stage structured
zero-gradient-sum approach for prescribed-time optimization" (`arXiv:2310.18915v1`), under standard
Lean axioms.

## Main declarations

- `IsConnectedUndirectedGraph`, `isConnectedUndirectedGraph_adjMatrix`, `completeLaplacian`,
  `ascWeightedLapEigenvalue`, `secondWeightedLapEigenvalue`.
- Lemma 2: `posSemidef_outLaplacian`, `vecMul_one_outLaplacian`,
  `outLaplacian_mulVec_one`, `ascWeightedLapEigenvalue_zero`, `ascWeightedLapEigenvalue_mono`,
  `secondWeightedLapEigenvalue_pos`, `ascWeightedLapEigenvalue_pos_of_pos`,
  `ascWeightedLapEigenvalue_eq_zero_iff`, `exists_posDef_mul_outLaplacian_eq_centeringProj`.
- Lemma 3: `weightedVecLap`, `weightedVecLap_apply_coord`,
  `weightedVecLap_eq_kronecker`, `sum_weightedVecLap_eq_zero`,
  `sum_inner_weightedVecLap_eq_dirichlet`, `forall_weightedVecLap_eq_zero_iff`.
- Lemma 4: `loewner_completeLaplacian_le_card_smul_outLaplacian`,
  `sum_norm_sub_mean_sq_eq`, `secondWeightedLapEigenvalue_mul_sum_norm_sub_mean_sq_le`.

## Source correspondence

- `\label{Assumption1}`: `IsConnectedUndirectedGraph`, `isConnectedUndirectedGraph_adjMatrix`.
- `\label{lem0}`: `posSemidef_outLaplacian`, `vecMul_one_outLaplacian`, `outLaplacian_mulVec_one`,
  `ascWeightedLapEigenvalue_zero`, `secondWeightedLapEigenvalue_pos`,
  `ascWeightedLapEigenvalue_pos_of_pos`, `ascWeightedLapEigenvalue_eq_zero_iff`,
  `exists_posDef_mul_outLaplacian_eq_centeringProj`.
- `\label{lem5}`: `weightedVecLap`, `sum_inner_weightedVecLap_eq_dirichlet`.
- `\label{lem6}`: `loewner_completeLaplacian_le_card_smul_outLaplacian`,
  `secondWeightedLapEigenvalue_mul_sum_norm_sub_mean_sq_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_18915

section WeightedGraphTheory

section BasicGraphDefs

variable {V : Type*}

/-- Connected, loopless, undirected (symmetric) weighted graph predicate on a nonempty finite
vertex set `V` with nonnegative edge weights. -/
def IsConnectedUndirectedGraph (A : Matrix V V ℝ) : Prop :=
  Nonempty V ∧ A.IsSymm ∧ A.IsNonnegWeightMatrix ∧ (∀ i, A i i = 0) ∧ A.IsStronglyConnected

/-- Definitional unfolding of `IsConnectedUndirectedGraph`. -/
lemma isConnectedUndirectedGraph_def (A : Matrix V V ℝ) :
    IsConnectedUndirectedGraph A =
      (Nonempty V ∧ A.IsSymm ∧ A.IsNonnegWeightMatrix ∧ (∀ i, A i i = 0) ∧
        A.IsStronglyConnected) := rfl

/-- Characterization of `IsConnectedUndirectedGraph`. -/
@[simp, grind =]
lemma isConnectedUndirectedGraph_iff {A : Matrix V V ℝ} :
    IsConnectedUndirectedGraph A ↔
      Nonempty V ∧ A.IsSymm ∧ A.IsNonnegWeightMatrix ∧ (∀ i, A i i = 0) ∧
        A.IsStronglyConnected := Iff.rfl

lemma IsConnectedUndirectedGraph.nonempty {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) : Nonempty V := hG.1

lemma IsConnectedUndirectedGraph.isSymm {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) : A.IsSymm := hG.2.1

lemma IsConnectedUndirectedGraph.isNonneg {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) : A.IsNonnegWeightMatrix := hG.2.2.1

lemma IsConnectedUndirectedGraph.diag_zero {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) (i : V) : A i i = 0 := hG.2.2.2.1 i

lemma IsConnectedUndirectedGraph.isStronglyConnected {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) : A.IsStronglyConnected := hG.2.2.2.2

lemma IsConnectedUndirectedGraph.isWeightBalanced [Fintype V] {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) : A.IsWeightBalanced := hG.isSymm.isWeightBalanced

lemma IsConnectedUndirectedGraph.toSimpleGraph_connected {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) : A.supportDigraph.toSimpleGraphInclusive.Connected :=
  let _ := hG.nonempty
  ⟨(hG.isSymm.isStronglyConnected_iff_preconnected).mp hG.isStronglyConnected⟩

/-- Any connected finite `SimpleGraph V` induces an `IsConnectedUndirectedGraph` via its adjacency
matrix `G.adjMatrix ℝ`. -/
theorem isConnectedUndirectedGraph_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) : IsConnectedUndirectedGraph (G.adjMatrix ℝ) := by
  have hsymm : (G.adjMatrix ℝ).IsSymm := by
    ext i j; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hnonneg : (G.adjMatrix ℝ).IsNonnegWeightMatrix := fun i j ↦ by
    simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hdiag : ∀ i, G.adjMatrix ℝ i i = 0 := fun i ↦ by simp
  have hconn : (G.adjMatrix ℝ).IsStronglyConnected := by
    rw [hsymm.isStronglyConnected_iff_preconnected]
    have hEq : (G.adjMatrix ℝ).supportDigraph.toSimpleGraphInclusive = G := by
      ext x y
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
        Matrix.supportDigraph_adj, SimpleGraph.adjMatrix_apply]
      constructor
      · rintro ⟨_, h | h⟩
        · split_ifs at h with h1 <;> norm_num at h; exact h1
        · split_ifs at h with h2 <;> norm_num at h; exact G.symm.symm _ _ h2
      · intro h; exact ⟨G.ne_of_adj h, Or.inl (by simp [h])⟩
    rw [hEq]
    exact hG.preconnected
  exact ⟨hG.nonempty, hsymm, hnonneg, hdiag, hconn⟩

/-- Equality between `(G.adjMatrix ℝ).outLaplacian` and `G.lapMatrix ℝ`. -/
theorem outLaplacian_adjMatrix_eq_lapMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (G.adjMatrix ℝ).outLaplacian = G.lapMatrix ℝ := by
  ext i j
  simp only [Matrix.outLaplacian_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.outWeight_def, SimpleGraph.adjMatrix_apply,
    G.degree_eq_sum_if_adj (R := ℝ) i]

/-- Complete-graph Laplacian `L_{\overline{\mathcal{G}}} = N Π` on vertex type `V`. -/
noncomputable def completeLaplacian (V : Type*) [Fintype V] [DecidableEq V] : Matrix V V ℝ :=
  (Fintype.card V : ℝ) • Matrix.centeringProj V

/-- Definitional unfolding of `completeLaplacian`. -/
lemma completeLaplacian_def (V : Type*) [Fintype V] [DecidableEq V] :
    completeLaplacian V = (Fintype.card V : ℝ) • Matrix.centeringProj V := rfl

/-- Entrywise evaluation of `completeLaplacian`. -/
@[simp, grind =]
lemma completeLaplacian_apply (V : Type*) [Fintype V] [DecidableEq V] (i j : V) :
    completeLaplacian V i j = if i = j then (Fintype.card V : ℝ) - 1 else -1 := by
  have hne : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  rw [completeLaplacian_def, Matrix.smul_apply, Matrix.centeringProj_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [mul_sub, hne]
  · simp [hij, hne]

/-- `completeLaplacian V` coincides with the combinatorial Laplacian
`(⊤ : SimpleGraph V).lapMatrix ℝ` of the complete graph on `V`. -/
theorem completeLaplacian_eq_top_lapMatrix (V : Type*) [Fintype V] [DecidableEq V] :
    completeLaplacian V = (⊤ : SimpleGraph V).lapMatrix ℝ := by
  ext i j
  rw [completeLaplacian_apply]
  have hdeg : ((⊤ : SimpleGraph V).degree i : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [SimpleGraph.complete_graph_degree, Nat.cast_sub hpos, Nat.cast_one]
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.top_adj, ne_eq]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, not_true_eq_false, sub_zero, hdeg]
  · simp [hij]

/-- Ascending eigenvalues `0 = λ₁(L) ≤ λ₂(L) ≤ … ≤ λ_N(L)` of `A.outLaplacian`. -/
noncomputable def ascWeightedLapEigenvalue [Fintype V] (A : Matrix V V ℝ) :
    Fin (Fintype.card V) → ℝ :=
  let _ := Classical.decEq V
  if h : (A.outLaplacian).IsHermitian then fun i ↦ h.eigenvalues₀ i.rev else 0

/-- Definitional unfolding of `ascWeightedLapEigenvalue`. -/
lemma ascWeightedLapEigenvalue_def [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    ascWeightedLapEigenvalue A =
      if h : (A.outLaplacian).IsHermitian then fun i ↦ h.eigenvalues₀ i.rev
      else (0 : Fin (Fintype.card V) → ℝ) := by
  unfold ascWeightedLapEigenvalue
  congr!

/-- Evaluation of `ascWeightedLapEigenvalue` when `A.IsSymm`. -/
lemma ascWeightedLapEigenvalue_apply [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm)
    (i : Fin (Fintype.card V)) :
    ascWeightedLapEigenvalue A i =
      (Matrix.isHermitian_iff_isSymm.mpr
        ((Matrix.isSymm_outLaplacian_iff A).mpr hA)).eigenvalues₀ i.rev := by
  have hH : (A.outLaplacian).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_outLaplacian_iff A).mpr hA)
  rw [ascWeightedLapEigenvalue_def]
  exact congrFun (dite_eq_left hH) i

/-- Second-smallest Laplacian eigenvalue `λ₂(L)` (algebraic connectivity) of `A.outLaplacian` on a
nontrivial finite vertex set `V`. -/
noncomputable def secondWeightedLapEigenvalue [Fintype V] (A : Matrix V V ℝ) [Nontrivial V] : ℝ :=
  ascWeightedLapEigenvalue A ⟨1, Fintype.one_lt_card⟩

/-- Definitional unfolding of `secondWeightedLapEigenvalue`. -/
lemma secondWeightedLapEigenvalue_def [Fintype V] (A : Matrix V V ℝ) [Nontrivial V] :
    secondWeightedLapEigenvalue A = ascWeightedLapEigenvalue A ⟨1, Fintype.one_lt_card⟩ := rfl

/-- For any simple graph `G`, `ascWeightedLapEigenvalue (G.adjMatrix ℝ)` agrees with
`G.ascLapEigenvalue`. -/
theorem ascWeightedLapEigenvalue_adjMatrix [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ascWeightedLapEigenvalue (G.adjMatrix ℝ) = G.ascLapEigenvalue := by
  classical
  ext i
  have hsym : (G.adjMatrix ℝ).IsSymm := by
    ext a b; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  rw [ascWeightedLapEigenvalue_apply hsym i, G.ascLapEigenvalue_apply]
  congr!
  exact outLaplacian_adjMatrix_eq_lapMatrix G

/-- For any simple graph `G` on a nontrivial finite vertex set, `secondWeightedLapEigenvalue` of
`G.adjMatrix ℝ` equals `G.algebraicConnectivity`. -/
theorem secondWeightedLapEigenvalue_adjMatrix [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    secondWeightedLapEigenvalue (G.adjMatrix ℝ) = G.algebraicConnectivity := by
  classical
  rw [secondWeightedLapEigenvalue_def, ascWeightedLapEigenvalue_adjMatrix,
    G.ascLapEigenvalue_one_eq_algebraicConnectivity]

end BasicGraphDefs

section Lemma2SpectralAndPseudoInv

variable {V : Type*} [Fintype V]

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone [DecidableEq V] {L : Matrix V V ℝ}
    (hL : L.IsHermitian) (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, L *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    hL.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin L
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = L := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := by
      apply PiLp.ext; intro x
      simp only [B', OrthonormalBasis.reindex_apply, T, Matrix.toLpLin_apply, PiLp.smul_apply,
        smul_eq_mul, WithLp.ofLp_toLp]
      exact congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : L.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : L.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : L.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (L.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hlam.sortedGE_ofFn
  exact List.ofFn_inj.mp (hL.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

/-- Positive semidefiniteness of `A.outLaplacian` for any connected undirected nonnegative
graph `A`. -/
theorem posSemidef_outLaplacian [DecidableEq V] {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) :
    A.outLaplacian.PosSemidef := by
  rw [← Matrix.symOutLaplacian_eq_of_isSymm hG.isSymm]
  exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced hG.isNonneg hG.isWeightBalanced

/-- Left nullvector property `\mathbf{1}_N ^ \top L = 0` of the graph Laplacian. -/
theorem vecMul_one_outLaplacian [DecidableEq V] {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) :
    (1 : V → ℝ) ᵥ* A.outLaplacian = 0 :=
  (Matrix.isWeightBalanced_iff_vecMul_one_outLaplacian A).mp hG.isWeightBalanced

/-- Right nullvector property `L \mathbf{1}_N = 0` of the graph Laplacian. -/
theorem outLaplacian_mulVec_one [DecidableEq V] (A : Matrix V V ℝ) :
    A.outLaplacian *ᵥ (1 : V → ℝ) = 0 :=
  Matrix.outLaplacian_mulVec_const A 1

/-- Nonnegativity of all ascending eigenvalues of `A.outLaplacian`. -/
theorem ascWeightedLapEigenvalue_nonneg {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    (i : Fin (Fintype.card V)) : 0 ≤ ascWeightedLapEigenvalue A i := by
  classical
  rw [ascWeightedLapEigenvalue_apply hG.isSymm i]
  let hH : A.outLaplacian.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_outLaplacian_iff A).mpr hG.isSymm)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heq : hH.eigenvalues₀ i.rev = hH.eigenvalues (e i.rev) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  change 0 ≤ hH.eigenvalues₀ i.rev
  rw [heq, hH.eigenvalues_eq]
  simpa only [RCLike.re_to_real, star_trivial] using
    (posSemidef_outLaplacian hG).dotProduct_mulVec_nonneg ⇑(hH.eigenvectorBasis (e i.rev))

/-- Monotonicity of the ascending eigenvalues of `A.outLaplacian`. -/
theorem ascWeightedLapEigenvalue_mono {A : Matrix V V ℝ} (hA : A.IsSymm) :
    Monotone (ascWeightedLapEigenvalue A) := by
  classical
  intro i j hij
  rw [ascWeightedLapEigenvalue_apply hA, ascWeightedLapEigenvalue_apply hA]
  exact (Matrix.isHermitian_iff_isSymm.mpr
    ((Matrix.isSymm_outLaplacian_iff A).mpr hA)).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- The smallest ascending eigenvalue of `A.outLaplacian` equals `0`. -/
theorem ascWeightedLapEigenvalue_zero {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A) :
    ascWeightedLapEigenvalue A ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ = 0 := by
  classical
  let _ := hG.nonempty
  let hH : A.outLaplacian.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_outLaplacian_iff A).mpr hG.isSymm)
  have hge := ascWeightedLapEigenvalue_nonneg hG ⟨0, Fintype.card_pos⟩
  have h0_mem : (0 : ℝ) ∈ Set.range hH.eigenvalues := by
    rw [← hH.spectrum_real_eq_range_eigenvalues, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨1, ?_, ?_⟩
    · intro h0
      obtain ⟨v₀⟩ := hG.nonempty
      exact one_ne_zero (congrFun h0 v₀)
    · simp [outLaplacian_mulVec_one]
  obtain ⟨v, hv⟩ := h0_mem
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v
  have hle : ascWeightedLapEigenvalue A ⟨0, Fintype.card_pos⟩ ≤ hH.eigenvalues₀ j := by
    rw [ascWeightedLapEigenvalue_apply hG.isSymm]
    refine hH.eigenvalues₀_antitone ?_
    change j ≤ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev
    rw [Fin.le_def, Fin.val_rev]
    have hjlt : j.val < Fintype.card V := j.isLt
    change j.val ≤ Fintype.card V - (0 + 1)
    omega
  have hj : hH.eigenvalues₀ j = 0 := hv
  linarith

private lemma orthogonal_ones_eigen_decomp [DecidableEq V] {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) [Nontrivial V] :
    ∃ (bW : OrthonormalBasis (Fin (Fintype.card V - 1)) ℝ
        (ℝ ∙ (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))))ᗮ)
      (lamW : Fin (Fintype.card V - 1) → ℝ),
      Antitone lamW ∧
      (∀ j, A.outLaplacian *ᵥ ⇑(bW j : EuclideanSpace ℝ V) =
        lamW j • ⇑(bW j : EuclideanSpace ℝ V)) ∧
      secondWeightedLapEigenvalue A = lamW ⟨Fintype.card V - 2, by
        have := Fintype.one_lt_card (α := V); omega⟩ := by
  set n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A.outLaplacian
  have hH : A.outLaplacian.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_outLaplacian_iff A).mpr hG.isSymm)
  have hL_symm : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    simpa [L, Matrix.toLpLin_apply, ones, Pi.one_def] using
      congr_fun (outLaplacian_mulVec_one A) x
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := hG.nonempty
    have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀; simp [ones] at hv₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd; omega
  let bW : OrthonormalBasis (Fin (n - 1)) ℝ W := hLW_symm.eigenvectorBasis hm
  let lamW : Fin (n - 1) → ℝ := hLW_symm.eigenvalues hm
  let c : ℝ := 1 / Real.sqrt (n : ℝ)
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • ones
  let lam : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then lamW ⟨k.val, hk⟩ else 0
  have hones_sq : ⟪ones, ones⟫_ℝ = (n : ℝ) := by rw [PiLp.inner_apply]; simp [ones, n]
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp only [Bvec, hi, hj, ↓reduceDIte]
      have hij : (⟨i.val, hi⟩ : Fin (n - 1)) = ⟨j.val, hj⟩ ↔ i = j := by simp [Fin.ext_iff]
      simpa [hij] using orthonormal_iff_ite.mp bW.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_right,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨i.val, hi⟩).2, mul_zero]
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      have horth : ⟪ones, (bW ⟨j.val, hj⟩ : EuclideanSpace ℝ V)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW ⟨j.val, hj⟩).2
      simp only [Bvec, hi, hj, ↓reduceDIte, hne, ↓reduceIte, inner_smul_left, starRingEnd_apply,
        star_trivial, horth, mul_zero]
    · have heq : i = j := Fin.ext (by omega)
      simp only [Bvec, hj, ↓reduceDIte, heq, ↓reduceIte, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq, c]
      have hne0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp; rw [Real.sq_sqrt hn_pos.le]
  let B : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ V) :=
    OrthonormalBasis.mk hB_orth
      (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  have hBk : ∀ k : Fin n, B k = Bvec k := fun k ↦ by dsimp [B]; rw [OrthonormalBasis.coe_mk]
  have hBeig : ∀ k : Fin n, A.outLaplacian *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    rw [hBk k]
    by_cases hk : k.val < n - 1
    · simp only [Bvec, lam, hk, ↓reduceDIte]
      exact congrArg WithLp.ofLp (congrArg Subtype.val
        (hLW_symm.apply_eigenvectorBasis hm ⟨k.val, hk⟩))
    · simp only [Bvec, lam, hk, ↓reduceDIte, zero_smul]
      exact congrArg WithLp.ofLp (show L (c • ones) = 0 by rw [map_smul, hL_ones, smul_zero])
  have hlamW_nn : ∀ j : Fin (n - 1), 0 ≤ lamW j := fun j ↦ by
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have hpsd := (posSemidef_outLaplacian hG).dotProduct_mulVec_nonneg u
    have heig : A.outLaplacian *ᵥ u = lamW j • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
    have hu1 : u ⬝ᵥ u = 1 := by
      have hnorm : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [dotProduct, sq, u, Real.norm_eq_abs] using hnorm
    simpa only [star_trivial, heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using hpsd
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hj : j.val < n - 1
    · have hi : i.val < n - 1 := lt_of_le_of_lt hij hj
      simp only [lam, hi, hj, ↓reduceDIte]
      exact hLW_symm.eigenvalues_antitone hm hij
    · by_cases hi : i.val < n - 1
      · simp only [lam, hi, hj, ↓reduceDIte]; exact hlamW_nn ⟨i.val, hi⟩
      · simp only [lam, hi, hj, ↓reduceDIte, le_rfl]
  have heig0 : hH.eigenvalues₀ = lam :=
    eigenvalues₀_eq_of_orthonormalBasis_antitone hH B lam hlam_anti hBeig
  refine ⟨bW, lamW, hLW_symm.eigenvalues_antitone hm, fun j ↦
    congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j)), ?_⟩
  rw [secondWeightedLapEigenvalue_def, ascWeightedLapEigenvalue_apply hG.isSymm]
  have heig_eq :
      (Matrix.isHermitian_iff_isSymm.mpr
        ((Matrix.isSymm_outLaplacian_iff A).mpr hG.isSymm)).eigenvalues₀
          ((⟨1, Fintype.one_lt_card⟩ : Fin n).rev) =
        lam ((⟨1, Fintype.one_lt_card⟩ : Fin n).rev) :=
    congrFun heig0 _
  change (Matrix.isHermitian_iff_isSymm.mpr
        ((Matrix.isSymm_outLaplacian_iff A).mpr hG.isSymm)).eigenvalues₀
          ((⟨1, Fintype.one_lt_card⟩ : Fin n).rev) = _
  rw [heig_eq]
  have hlt : ((⟨1, Fintype.one_lt_card⟩ : Fin n)).rev.val < n - 1 := by
    simp only [Fin.val_rev]; omega
  simp only [lam, hlt, ↓reduceDIte]
  congr 2

/-- Strict positivity of the algebraic connectivity `λ₂(L)` on a connected undirected graph
with at least two vertices. -/
theorem secondWeightedLapEigenvalue_pos {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    [Nontrivial V] : 0 < secondWeightedLapEigenvalue A := by
  classical
  obtain ⟨bW, lamW, _, heig, hlam2⟩ := orthogonal_ones_eigen_decomp hG
  rw [hlam2]
  set j₀ : Fin (Fintype.card V - 1) := ⟨Fintype.card V - 2, by
    have := Fintype.one_lt_card (α := V); omega⟩
  let u : EuclideanSpace ℝ V := (bW j₀ : EuclideanSpace ℝ V)
  have hu_ne : (⇑u : V → ℝ) ≠ 0 := by
    intro h0
    have hnorm : ‖(bW j₀ : EuclideanSpace ℝ V)‖ = 1 := by
      change ‖(bW j₀ : _)‖ = 1; exact bW.orthonormal.1 j₀
    have hz : u = 0 := PiLp.ext fun i ↦ congrFun h0 i
    simp [u, hz] at hnorm
  have hu_sum : ∑ i : V, u i = 0 := by
    have hmem := (bW j₀).2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
    simpa [u, PiLp.inner_apply] using hmem
  have hpos := Matrix.dotProduct_outLaplacian_mulVec_pos_of_sum_eq_zero hG.isNonneg
    hG.isWeightBalanced hG.isStronglyConnected hu_ne hu_sum
  have hu1 : (⇑u : V → ℝ) ⬝ᵥ ⇑u = 1 := by
    have hnorm : ‖u‖ ^ 2 = 1 := by
      change ‖(bW j₀ : _)‖ ^ 2 = 1; rw [bW.orthonormal.1 j₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [dotProduct, sq, Real.norm_eq_abs] using hnorm
  rw [heig j₀, dotProduct_smul, smul_eq_mul, hu1, mul_one] at hpos
  exact hpos

/-- All remaining ascending eigenvalues `λ_i(L)` (`0 < i.val`) of a connected undirected graph
are strictly positive (`0 = λ₁ < λ₂ ≤ ⋯ ≤ λ_N`). -/
theorem ascWeightedLapEigenvalue_pos_of_pos {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    {i : Fin (Fintype.card V)} (hi : 0 < i.val) :
    0 < ascWeightedLapEigenvalue A i := by
  have hnt : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have := i.isLt; omega)
  have hmono := ascWeightedLapEigenvalue_mono hG.isSymm
    (show (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) ≤ i from hi)
  exact (secondWeightedLapEigenvalue_pos hG).trans_le hmono

/-- The zero eigenvalue of `A.outLaplacian` on a connected undirected graph is simple:
`ascWeightedLapEigenvalue A i = 0 ↔ i.val = 0`. -/
theorem ascWeightedLapEigenvalue_eq_zero_iff {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    (i : Fin (Fintype.card V)) :
    ascWeightedLapEigenvalue A i = 0 ↔ i.val = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact (ascWeightedLapEigenvalue_pos_of_pos hG (Nat.pos_of_ne_zero hne)).ne' h0
  · intro h0
    have hi : i = ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ := Fin.ext h0
    subst hi
    exact ascWeightedLapEigenvalue_zero hG

/-- Rayleigh lower bound for `secondWeightedLapEigenvalue` on mean-zero vectors. -/
theorem secondWeightedLapEigenvalue_mul_dotProduct_le [DecidableEq V] {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) [Nontrivial V] {y : V → ℝ} (hy : ∑ i : V, y i = 0) :
    secondWeightedLapEigenvalue A * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A.outLaplacian *ᵥ y) := by
  obtain ⟨bW, lamW, hanti, heig, hlam2⟩ := orthogonal_ones_eigen_decomp hG
  rw [hlam2]
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hxW : x ∈ W := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]
    simpa [x, ones] using hy
  let xW : W := ⟨x, hxW⟩
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A.outLaplacian
  have hT_coord : ∀ j : Fin (Fintype.card V - 1),
      T (bW j : EuclideanSpace ℝ V) = lamW j • (bW j : EuclideanSpace ℝ V) := fun j ↦
    PiLp.ext fun i ↦ congrFun (heig j) i
  have hx_norm : y ⬝ᵥ y = ∑ j : Fin (Fintype.card V - 1), (bW.repr xW j) ^ 2 := by
    have h1 : y ⬝ᵥ y = ‖xW‖ ^ 2 := by
      change y ⬝ᵥ y = ‖x‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq, x, Real.norm_eq_abs]
    rw [h1, ← LinearIsometryEquiv.norm_map bW.repr, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  have hx_quad : y ⬝ᵥ (A.outLaplacian *ᵥ y) =
      ∑ j : Fin (Fintype.card V - 1), lamW j * (bW.repr xW j) ^ 2 := by
    have hx_sum : x =
        ∑ j : Fin (Fintype.card V - 1), bW.repr xW j • (bW j : EuclideanSpace ℝ V) := by
      have hrep := congrArg Subtype.val (bW.sum_repr xW)
      simpa [xW, Submodule.coe_sum, Submodule.coe_smul] using hrep.symm
    have hTx : T x = ∑ j : Fin (Fintype.card V - 1),
        (bW.repr xW j * lamW j) • (bW j : EuclideanSpace ℝ V) := by
      conv_lhs => rw [hx_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hT_coord j, smul_smul]
    have hdot : y ⬝ᵥ (A.outLaplacian *ᵥ y) = ⟪x, T x⟫_ℝ := by
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]; rfl
    rw [hdot, hTx, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right]
    have hinner : ⟪x, (bW j : EuclideanSpace ℝ V)⟫_ℝ = bW.repr xW j := by
      rw [bW.repr_apply_apply]; exact real_inner_comm _ _
    rw [hinner]; ring
  rw [hx_norm, hx_quad, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hjle : j ≤ ⟨Fintype.card V - 2, by have := Fintype.one_lt_card (α := V); omega⟩ := by
    change j.val ≤ Fintype.card V - 2; omega
  exact mul_le_mul_of_nonneg_right (hanti hjle) (sq_nonneg _)

/-- Existence of a positive definite generalized inverse `Υ : Matrix V V ℝ` satisfying
`A.outLaplacian * Υ = Matrix.centeringProj V` and `Υ * A.outLaplacian = Matrix.centeringProj V`. -/
theorem exists_posDef_mul_outLaplacian_eq_centeringProj [DecidableEq V] {A : Matrix V V ℝ}
    (hG : IsConnectedUndirectedGraph A) :
    ∃ Υ : Matrix V V ℝ,
      Υ.PosDef ∧
      A.outLaplacian * Υ = Matrix.centeringProj V ∧
      Υ * A.outLaplacian = Matrix.centeringProj V := by
  let _ := hG.nonempty
  set L : Matrix V V ℝ := A.outLaplacian
  set Lpinv : Matrix V V ℝ := L.covariancePseudoInverse
  set c : ℝ := (Fintype.card V : ℝ)⁻¹
  set J : Matrix V V ℝ := Matrix.of fun _ _ : V ↦ (1 : ℝ)
  set Υ : Matrix V V ℝ := Lpinv + c • J
  have hpsd : L.PosSemidef := posSemidef_outLaplacian hG
  have hL_range_proj : L * Lpinv = Matrix.centeringProj V := by
    have hlin_L : (L * Lpinv).toEuclideanLin = L.toEuclideanLin.range.starProjection :=
      Matrix.toEuclideanLin_mul_covariancePseudoInverse hpsd
    let P : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
      (Matrix.centeringProj V).toEuclideanLin
    have hP_symm : P.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_centeringProj V)
    have hP_idem : IsIdempotentElem P := by
      ext x i
      have hmul := congrArg (fun M : Matrix V V ℝ ↦ (M.toEuclideanLin x) i)
        (Matrix.centeringProj_mul_centeringProj V)
      simpa [P, Matrix.toLpLin_mul_same] using hmul
    have hP_proj : P.IsSymmetricProjection := ⟨hP_idem, hP_symm⟩
    have hrange_le : LinearMap.range L.toEuclideanLin ≤ LinearMap.range P := by
      rintro y ⟨x, rfl⟩
      refine ⟨L.toEuclideanLin x, PiLp.ext fun i ↦ ?_⟩
      change (Matrix.centeringProj V *ᵥ (L *ᵥ ⇑x)) i = (L *ᵥ ⇑x) i
      have hsum : ∑ j : V, (L *ᵥ ⇑x) j = 0 := by
        have hdot : (1 : V → ℝ) ⬝ᵥ (L *ᵥ ⇑x) = 0 := by
          rw [Matrix.dotProduct_mulVec, vecMul_one_outLaplacian hG, zero_dotProduct]
        simpa [dotProduct] using hdot
      rw [Matrix.centeringProj_mulVec_eq_self_of_sum_eq_zero V hsum]
    have hker_L : LinearMap.ker L.toEuclideanLin =
        ℝ ∙ WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)) := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hx
        have hmul : L *ᵥ ⇑x = 0 := funext fun i ↦ congrFun (congrArg WithLp.ofLp hx) i
        obtain ⟨α, hα⟩ := Matrix.eq_const_of_outLaplacian_mulVec_eq_zero hG.isNonneg
          hG.isStronglyConnected hmul
        exact ⟨α, PiLp.ext fun i ↦ by simp [hα]⟩
      · rintro ⟨α, rfl⟩
        exact PiLp.ext fun i ↦ by
          change (L *ᵥ (α • (1 : V → ℝ))) i = 0
          rw [Matrix.mulVec_smul, show L *ᵥ (1 : V → ℝ) = 0 from outLaplacian_mulVec_one A,
            smul_zero, Pi.zero_apply]
    have hker_P : LinearMap.ker P = ℝ ∙ WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)) := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hx
        refine ⟨c * ∑ j : V, x j, PiLp.ext fun i ↦ ?_⟩
        have hi := congrFun (congrArg WithLp.ofLp hx) i
        simp only [P, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.centeringProj_mulVec_apply,
          PiLp.zero_apply, sub_eq_zero] at hi
        simp [c, hi]
      · rintro ⟨α, rfl⟩
        exact PiLp.ext fun i ↦ by
          change (Matrix.centeringProj V *ᵥ (α • (1 : V → ℝ))) i = 0
          rw [Matrix.mulVec_smul, Matrix.centeringProj_mulVec_one, smul_zero, Pi.zero_apply]
    have hfin_eq : Module.finrank ℝ (LinearMap.range L.toEuclideanLin) =
        Module.finrank ℝ (LinearMap.range P) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L.toEuclideanLin
      have h2 := LinearMap.finrank_range_add_finrank_ker P
      rw [hker_L, ← hker_P] at h1
      omega
    have hrange_eq : LinearMap.range L.toEuclideanLin = LinearMap.range P :=
      Submodule.eq_of_le_of_finrank_eq hrange_le hfin_eq
    have hproj_eq : (L * Lpinv).toEuclideanLin = P := by
      rw [hlin_L]
      exact (Submodule.isSymmetricProjection_starProjection _).ext hP_proj
        (by simpa using hrange_eq)
    exact Matrix.toEuclideanLin.injective hproj_eq
  have hLJ : L * J = 0 := by
    ext i j
    have hmul : (A.outLaplacian *ᵥ (1 : V → ℝ)) i = 0 := congr_fun (outLaplacian_mulVec_one A) i
    simpa [L, Matrix.mul_apply, Matrix.mulVec, dotProduct, J] using hmul
  have hJL : J * L = 0 := by
    ext i j
    have hmul : ((1 : V → ℝ) ᵥ* A.outLaplacian) j = 0 := congr_fun (vecMul_one_outLaplacian hG) j
    simpa [L, Matrix.mul_apply, Matrix.vecMul, dotProduct, J] using hmul
  have hmul1 : L * Υ = Matrix.centeringProj V := by
    dsimp [Υ]
    rw [Matrix.mul_add, Matrix.mul_smul, hLJ, smul_zero, add_zero, hL_range_proj]
  have hmul2 : Υ * L = Matrix.centeringProj V := by
    rw [show Υ * L = Lpinv * L + c • (J * L) by simp [Υ, Matrix.add_mul],
      hJL, smul_zero, add_zero, ← (Matrix.commute_covariancePseudoInverse L).eq, hL_range_proj]
  have hΥ_herm : Υ.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    have hLpinv_sym : Lpinv.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (Matrix.posSemidef_covariancePseudoInverse L).isHermitian
    simp [Υ, Matrix.add_apply, hLpinv_sym.apply i j, J]
  have hΥ_pd : Υ.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hΥ_herm, fun x hx ↦ ?_⟩
    have hc_pos : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hquad : star x ⬝ᵥ (Υ *ᵥ x) =
        star x ⬝ᵥ (Lpinv *ᵥ x) + c * (∑ i : V, x i) ^ 2 := by
      have hJx : (J *ᵥ x) = fun _ ↦ ∑ i : V, x i := by
        ext i; simp [Matrix.mulVec, dotProduct, J]
      simp only [Υ, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, star_trivial, hJx]
      have hdot_sum : x ⬝ᵥ (fun _ : V ↦ ∑ i : V, x i) = (∑ i : V, x i) ^ 2 := by
        simp [dotProduct, ← Finset.sum_mul, sq]
      rw [smul_eq_mul, hdot_sum]
    have h1 : 0 ≤ star x ⬝ᵥ (Lpinv *ᵥ x) :=
      (Matrix.posSemidef_covariancePseudoInverse L).dotProduct_mulVec_nonneg x
    have h2 : 0 ≤ c * (∑ i : V, x i) ^ 2 := by positivity
    rw [hquad]
    refine lt_of_le_of_ne (add_nonneg h1 h2) fun h0 ↦ ?_
    have h1_zero : star x ⬝ᵥ (Lpinv *ᵥ x) = 0 := by linarith
    have h2_zero : c * (∑ i : V, x i) ^ 2 = 0 := by linarith
    have hsum_zero : ∑ i : V, x i = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h2_zero).resolve_left hc_pos.ne')
    have hLpinv_x : Lpinv *ᵥ x = 0 :=
      (Matrix.posSemidef_covariancePseudoInverse L).dotProduct_mulVec_zero_iff.mp h1_zero
    have hx_proj : Matrix.centeringProj V *ᵥ x = x :=
      Matrix.centeringProj_mulVec_eq_self_of_sum_eq_zero V hsum_zero
    rw [← hL_range_proj, ← Matrix.mulVec_mulVec, hLpinv_x, Matrix.mulVec_zero] at hx_proj
    exact hx hx_proj.symm
  exact ⟨Υ, hΥ_pd, hmul1, hmul2⟩

end Lemma2SpectralAndPseudoInv

section Lemma3AndLemma4

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Vector-valued weighted graph Laplacian `(L ⊗ I_n) x` on
`x : V → EuclideanSpace ℝ (Fin n)`. -/
def weightedVecLap (A : Matrix V V ℝ) (x : V → EuclideanSpace ℝ (Fin n)) (i : V) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ j : V, A i j • (x i - x j)

/-- Definitional unfolding of `weightedVecLap`. -/
lemma weightedVecLap_def (A : Matrix V V ℝ) (x : V → EuclideanSpace ℝ (Fin n)) :
    weightedVecLap A x = fun i ↦ ∑ j : V, A i j • (x i - x j) := rfl

/-- Pointwise evaluation of `weightedVecLap`. -/
@[simp, grind =]
lemma weightedVecLap_apply (A : Matrix V V ℝ) (x : V → EuclideanSpace ℝ (Fin n)) (i : V) :
    weightedVecLap A x i = ∑ j : V, A i j • (x i - x j) := rfl

/-- For a simple graph `G`, `weightedVecLap (G.adjMatrix ℝ)` agrees with `G.vecLap`. -/
theorem weightedVecLap_adjMatrix_eq_vecLap (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → EuclideanSpace ℝ (Fin n)) :
    weightedVecLap (G.adjMatrix ℝ) x = G.vecLap x := by
  ext i k
  simp only [weightedVecLap_apply, SimpleGraph.vecLap_apply, SimpleGraph.adjMatrix_apply,
    ite_smul, one_smul, zero_smul]
  rw [← Finset.sum_filter (s := Finset.univ)]
  have hfilt : Finset.univ.filter (fun j : V ↦ G.Adj i j) = G.neighborFinset i := by
    ext j; simp [SimpleGraph.mem_neighborFinset]
  rw [hfilt]

/-- Coordinatewise agreement of `weightedVecLap A x i k` with `A.outLaplacian *ᵥ (fun j ↦ x j k)`.
-/
theorem weightedVecLap_apply_coord [DecidableEq V] (A : Matrix V V ℝ)
    (x : V → EuclideanSpace ℝ (Fin n)) (i : V) (k : Fin n) :
    weightedVecLap A x i k = (A.outLaplacian *ᵥ fun j ↦ x j k) i := by
  simp [weightedVecLap_apply, Matrix.outLaplacian_mulVec_apply, WithLp.ofLp_sum]

/-- Explicit Kronecker-product identification `(L ⊗ I_n) x` with `weightedVecLap A x`. -/
theorem weightedVecLap_eq_kronecker [DecidableEq V] (A : Matrix V V ℝ)
    (x : V → EuclideanSpace ℝ (Fin n)) (i : V) (k : Fin n) :
    ((A.outLaplacian.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
      fun p : V × Fin n ↦ x p.1 p.2) (i, k) = weightedVecLap A x i k := by
  rw [weightedVecLap_apply_coord, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hinner : ∀ j : V, ∑ l : Fin n, A.outLaplacian i j * (if k = l then (1 : ℝ) else 0) *
      x j l = A.outLaplacian i j * x j k := fun j ↦ by
    simp [mul_ite, mul_one, mul_zero]
  simp_rw [hinner]
  rfl

/-- Zero-sum property of `weightedVecLap` for any weight-balanced (e.g. symmetric) matrix `A`. -/
theorem sum_weightedVecLap_eq_zero {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced)
    (x : V → EuclideanSpace ℝ (Fin n)) :
    ∑ i : V, weightedVecLap A x i = 0 := by
  classical
  ext k
  have hsum : ∑ i : V, (A.outLaplacian *ᵥ fun j ↦ x j k) i = 0 := by
    have h1 : (1 : V → ℝ) ᵥ* A.outLaplacian = 0 :=
      (Matrix.isWeightBalanced_iff_vecMul_one_outLaplacian A).mp hbal
    have h2 : (1 : V → ℝ) ⬝ᵥ (A.outLaplacian *ᵥ fun j ↦ x j k) =
        ((1 : V → ℝ) ᵥ* A.outLaplacian) ⬝ᵥ (fun j ↦ x j k) := by
      rw [Matrix.dotProduct_mulVec]
    calc ∑ i : V, (A.outLaplacian *ᵥ fun j ↦ x j k) i
          = (1 : V → ℝ) ⬝ᵥ (A.outLaplacian *ᵥ fun j ↦ x j k) := by simp [dotProduct]
      _ = ((1 : V → ℝ) ᵥ* A.outLaplacian) ⬝ᵥ (fun j ↦ x j k) := h2
      _ = 0 := by rw [h1, zero_dotProduct]
  have hcoord : (∑ i : V, weightedVecLap A x i) k =
      ∑ i : V, (A.outLaplacian *ᵥ fun j ↦ x j k) i := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ weightedVecLap_apply_coord A x i k
  rw [hcoord, hsum, PiLp.zero_apply]

/-- Subtracting a constant vector leaves `weightedVecLap` unchanged. -/
theorem weightedVecLap_sub_const (A : Matrix V V ℝ) (x : V → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n)) :
    weightedVecLap A (fun i ↦ x i - c) = weightedVecLap A x := by
  ext i k
  simp only [weightedVecLap_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Centering `x` by its vertex average leaves `weightedVecLap` unchanged. -/
theorem weightedVecLap_sub_mean (A : Matrix V V ℝ) (x : V → EuclideanSpace ℝ (Fin n)) :
    weightedVecLap A (fun i ↦ x i - (Fintype.card V : ℝ)⁻¹ • ∑ j : V, x j) =
      weightedVecLap A x :=
  weightedVecLap_sub_const A x _

/-- Graph Dirichlet identity
`\boldsymbol{x}^\top (L \otimes I_n) \boldsymbol{x} = \frac{1}{2} \sum_{i,j} a_{ij} ‖x_i - x_j‖²`.
-/
theorem sum_inner_weightedVecLap_eq_dirichlet {A : Matrix V V ℝ} (hbal : A.IsWeightBalanced)
    (x : V → EuclideanSpace ℝ (Fin n)) :
    ∑ i : V, ⟪x i, weightedVecLap A x i⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, A i j * ‖x i - x j‖ ^ 2 := by
  simpa only [weightedVecLap_apply, one_div] using Matrix.sum_inner_dirichlet_eq hbal x

/-- Shifted Dirichlet identity for `(c - x_i)` and `(x_i - c)` against `weightedVecLap A x`. -/
theorem sum_inner_sub_const_weightedVecLap_eq_dirichlet {A : Matrix V V ℝ}
    (hbal : A.IsWeightBalanced) (c : EuclideanSpace ℝ (Fin n))
    (x : V → EuclideanSpace ℝ (Fin n)) :
    ∑ i : V, ⟪c - x i, weightedVecLap A x i⟫_ℝ =
      -((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, A i j * ‖x i - x j‖ ^ 2) := by
  have hc : ∑ i : V, ⟪c, weightedVecLap A x i⟫_ℝ = 0 := by
    rw [← inner_sum, sum_weightedVecLap_eq_zero hbal x, inner_zero_right]
  simp_rw [inner_sub_left, Finset.sum_sub_distrib, hc, zero_sub,
    sum_inner_weightedVecLap_eq_dirichlet hbal x]

/-- Matrix Loewner inequality comparing the complete graph Laplacian and `N • L`:
`λ₂(L) L_{\overline{\mathcal{G}}} ≤ N L`. -/
theorem loewner_completeLaplacian_le_card_smul_outLaplacian [DecidableEq V]
    {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A) [Nontrivial V] :
    ((Fintype.card V : ℝ) • A.outLaplacian -
      secondWeightedLapEigenvalue A • completeLaplacian V).PosSemidef := by
  have hsym : ((Fintype.card V : ℝ) • A.outLaplacian -
      secondWeightedLapEigenvalue A • completeLaplacian V).IsSymm := by
    ext i j
    have hL : A.outLaplacian.IsSymm := (Matrix.isSymm_outLaplacian_iff A).mpr hG.isSymm
    have hC : (completeLaplacian V).IsSymm := by
      ext a b; simp [completeLaplacian_apply, eq_comm]
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, hL.eq, hC.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsym, fun y ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  let z : V → ℝ := Matrix.centeringProj V *ᵥ y
  have hz_sum : ∑ i : V, z i = 0 := Matrix.sum_centeringProj_mulVec V y
  have hcomp_quad : y ⬝ᵥ (completeLaplacian V *ᵥ y) = (Fintype.card V : ℝ) * (z ⬝ᵥ z) := by
    rw [completeLaplacian_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have hz_idem : Matrix.centeringProj V *ᵥ z = z := by
      simp only [z, Matrix.mulVec_mulVec, Matrix.centeringProj_mul_centeringProj]
    calc y ⬝ᵥ z = y ⬝ᵥ (Matrix.centeringProj V *ᵥ z) := by rw [hz_idem]
      _ = (y ᵥ* Matrix.centeringProj V) ⬝ᵥ z := by rw [Matrix.dotProduct_mulVec]
      _ = ((Matrix.centeringProj V)ᵀ *ᵥ y) ⬝ᵥ z := by rw [← Matrix.mulVec_transpose]
      _ = (Matrix.centeringProj V *ᵥ y) ⬝ᵥ z := by rw [(Matrix.isSymm_centeringProj V).eq]
  have hL_quad : y ⬝ᵥ (A.outLaplacian *ᵥ y) = z ⬝ᵥ (A.outLaplacian *ᵥ z) := by
    let ymean : ℝ := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, y i
    have hy_split : y = z + fun _ ↦ ymean := by
      ext i; simp [z, Matrix.centeringProj_mulVec_apply, ymean]
    have hLy : A.outLaplacian *ᵥ y = A.outLaplacian *ᵥ z := by
      rw [hy_split, Matrix.mulVec_add, Matrix.outLaplacian_mulVec_const, add_zero]
    have h1L : (fun _ : V ↦ ymean) ⬝ᵥ (A.outLaplacian *ᵥ z) = 0 := by
      have hdot : (1 : V → ℝ) ⬝ᵥ (A.outLaplacian *ᵥ z) = 0 := by
        rw [Matrix.dotProduct_mulVec, vecMul_one_outLaplacian hG, zero_dotProduct]
      calc (fun _ : V ↦ ymean) ⬝ᵥ (A.outLaplacian *ᵥ z)
            = ymean * ((1 : V → ℝ) ⬝ᵥ (A.outLaplacian *ᵥ z)) := by
              simp [dotProduct, Finset.mul_sum]
        _ = 0 := by rw [hdot, mul_zero]
    rw [hLy]
    conv_lhs => rw [hy_split, add_dotProduct, h1L, add_zero]
  rw [hcomp_quad, hL_quad]
  have hray := secondWeightedLapEigenvalue_mul_dotProduct_le hG hz_sum
  nlinarith [show (0 : ℝ) ≤ Fintype.card V from Nat.cast_nonneg _]

/-- Identity relating centered variance `∑ i, ‖x i - x̄‖ ^ 2` to the complete-graph vector
Laplacian quadratic form. -/
theorem sum_norm_sub_mean_sq_eq [Nonempty V] [DecidableEq V]
    (x : V → EuclideanSpace ℝ (Fin n)) :
    let xbar := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, x i
    ∑ i : V, ‖x i - xbar‖ ^ 2 =
      (1 / (Fintype.card V : ℝ)) *
        ∑ i : V, ⟪x i, weightedVecLap ((⊤ : SimpleGraph V).adjMatrix ℝ) x i⟫_ℝ := by
  intro xbar
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (Fintype.card V : ℝ) ≠ 0 := hN_pos.ne'
  have hsum_zero : ∑ i : V, (x i - xbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V) xbar]
    simp only [xbar, smul_smul, mul_inv_cancel₀ hN_ne, one_smul, sub_self]
  have htop_apply : ∀ i : V,
      weightedVecLap ((⊤ : SimpleGraph V).adjMatrix ℝ) x i =
        (Fintype.card V : ℝ) • (x i - xbar) := fun i ↦ by
    simp only [weightedVecLap_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, ne_eq,
      ite_smul, one_smul, zero_smul]
    have hsplit : ∑ j : V, (if i ≠ j then x i - x j else 0) = ∑ j : V, (x i - x j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
  have hinner : ∑ i : V, ⟪x i, weightedVecLap ((⊤ : SimpleGraph V).adjMatrix ℝ) x i⟫_ℝ =
      (Fintype.card V : ℝ) * ∑ i : V, ‖x i - xbar‖ ^ 2 := by
    simp_rw [htop_apply, inner_smul_right, ← Finset.mul_sum]
    congr 1
    calc ∑ i : V, ⟪x i, x i - xbar⟫_ℝ
          = ∑ i : V, ⟪(x i - xbar) + xbar, x i - xbar⟫_ℝ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [sub_add_cancel]
      _ = ∑ i : V, (‖x i - xbar‖ ^ 2 + ⟪xbar, x i - xbar⟫_ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_add_left, real_inner_self_eq_norm_sq]
      _ = ∑ i : V, ‖x i - xbar‖ ^ 2 + ⟪xbar, ∑ i : V, (x i - xbar)⟫_ℝ := by
            rw [Finset.sum_add_distrib, inner_sum]
      _ = ∑ i : V, ‖x i - xbar‖ ^ 2 := by rw [hsum_zero, inner_zero_right, add_zero]
  rw [hinner, one_div, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]

/-- Vector Rayleigh consensus inequality:
`λ₂(L) ∑_i ‖x_i - x̄‖² ≤ ∑_i ⟪x_i, weightedVecLap A x i⟫`. -/
theorem secondWeightedLapEigenvalue_mul_sum_norm_sub_mean_sq_le
    {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A) [Nontrivial V]
    (x : V → EuclideanSpace ℝ (Fin n)) :
    let xbar := (Fintype.card V : ℝ)⁻¹ • ∑ i : V, x i
    secondWeightedLapEigenvalue A * ∑ i : V, ‖x i - xbar‖ ^ 2 ≤
      ∑ i : V, ⟪x i, weightedVecLap A x i⟫_ℝ := by
  classical
  intro xbar
  let z : V → EuclideanSpace ℝ (Fin n) := fun i ↦ x i - xbar
  have hN_ne : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hG.nonempty).ne'
  have hz_sum : ∑ i : V, z i = 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, xbar,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_ne, one_smul, sub_self]
  have hz_lap : ∑ i : V, ⟪x i, weightedVecLap A x i⟫_ℝ =
      ∑ i : V, ⟪z i, weightedVecLap A z i⟫_ℝ := by
    rw [weightedVecLap_sub_const A x xbar]
    have hxbar : ∑ i : V, ⟪xbar, weightedVecLap A x i⟫_ℝ = 0 := by
      rw [← inner_sum, sum_weightedVecLap_eq_zero hG.isWeightBalanced x, inner_zero_right]
    simp_rw [z, inner_sub_left, Finset.sum_sub_distrib, hxbar, sub_zero]
  rw [hz_lap]
  have hcoord_lap : ∑ i : V, ⟪z i, weightedVecLap A z i⟫_ℝ =
      ∑ k : Fin n, (fun i ↦ z i k) ⬝ᵥ (A.outLaplacian *ᵥ fun i ↦ z i k) := by
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, weightedVecLap_apply_coord]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcoord_norm : ∑ i : V, ‖z i‖ ^ 2 =
      ∑ k : Fin n, (fun i ↦ z i k) ⬝ᵥ (fun i ↦ z i k) := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [dotProduct, sq]
  rw [hcoord_lap, hcoord_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hzk : ∑ i : V, z i k = 0 := by
    simpa [WithLp.ofLp_sum] using congr_fun (congrArg WithLp.ofLp hz_sum) k
  exact secondWeightedLapEigenvalue_mul_dotProduct_le hG hzk

/-- Kernel characterization of `weightedVecLap` on connected undirected weighted graphs:
`(L ⊗ I_n) x = 0` iff all agent states agree. -/
theorem forall_weightedVecLap_eq_zero_iff {A : Matrix V V ℝ} (hG : IsConnectedUndirectedGraph A)
    (x : V → EuclideanSpace ℝ (Fin n)) :
    (∀ i : V, weightedVecLap A x i = 0) ↔ ∃ c : EuclideanSpace ℝ (Fin n), ∀ i : V, x i = c := by
  constructor
  · intro h0
    have hinner : ∑ i : V, ⟪x i, weightedVecLap A x i⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, inner_zero_right]
    rw [sum_inner_weightedVecLap_eq_dirichlet hG.isWeightBalanced x] at hinner
    have hdir : ∑ i : V, ∑ j : V, A i j * ‖x i - x j‖ ^ 2 = 0 := by linarith
    have hall := (Matrix.sum_mul_norm_sub_sq_eq_zero_iff hG.isNonneg hG.isStronglyConnected x).mp
      hdir
    obtain ⟨i₀⟩ := hG.nonempty
    exact ⟨x i₀, fun i ↦ hall i i₀⟩
  · rintro ⟨c, hc⟩ i
    simp [weightedVecLap_apply, hc]

end Lemma3AndLemma4

end WeightedGraphTheory

end Papers.arxiv_2310_18915
