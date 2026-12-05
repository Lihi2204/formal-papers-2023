module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruohan Wang, Zhiyong Sun, "Modelling and
   Kron reduction of power flow networks in directed graphs", arXiv:2302.08896 (v1),
   https://arxiv.org/abs/2302.08896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08896.Defs
public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import PaperLib.LinearAlgebra.Matrix.MMatrix

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
import Papers.arxiv_2302_08896.LaplacianProperties
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Graph Realization of Weighted Laplacians and Connectivity Under Kron Reduction

Formalizes Section 4.3 of Wang and Sun (`arXiv:2302.08896v1`) under standard Lean axioms:

1. **Graph realization of weighted Laplacian matrices (Theorem 4.5)**: `realizedWeightedDigraph`,
   `realizedWeightedDigraph_weightedLaplacian_eq`, `eigenvalue_re_nonneg_of_laplacian_conditions`,
   `not_realizedWeightedDigraph_isSymmetric_of_oriented`, and `graph_realization_of_laplacian`.
2. **Nonsingular M-matrix property of `eliminatedBlock` and Schur-complement Laplacian closure**:
   `eliminatedBlock_isNonsingularMMatrix`, `schurComplementOf_weightedLaplacian_isLaplacian`,
   and `reflTransGen_realizedDigraph_schurComplement`.
3. **Preservation of strong and quasi-strong connectivity (Theorems 4.6 and 4.7)**:
   `stronglyConnected_schurComplement`, `quasiStronglyConnected_schurComplement`, and
   `quasiStronglyConnected_schurComplement_of_sourceSet_subset`.

## Main declarations

- `realizedWeightedDigraph`, `realizedWeightedDigraph_adj`, `realizedWeightedDigraph_weight`
- `diag_nonneg_of_offDiag_nonpos_rowSum_zero`, `realizedWeightedDigraph_weightedLaplacian_eq`,
  `eigenvalue_re_nonneg_of_laplacian_conditions`,
  `not_realizedWeightedDigraph_isSymmetric_of_oriented`, `graph_realization_of_laplacian`
- `eliminatedBlock_isNonsingularMMatrix`, `schurComplementOf_weightedLaplacian_isLaplacian`,
  `reflTransGen_realizedDigraph_schurComplement`
- `stronglyConnected_schurComplement`, `quasiStronglyConnected_schurComplement`,
  `quasiStronglyConnected_schurComplement_of_sourceSet_subset`

## Source correspondence

- `templateArxiv.tex` (`arXiv:2302.08896v1`):
  - Section 4.3 (`\label{theorem-graph-to-Laplacian}`, Theorem 4.5):
    `realizedWeightedDigraph`, `realizedWeightedDigraph_weightedLaplacian_eq`,
    `eigenvalue_re_nonneg_of_laplacian_conditions`,
    `not_realizedWeightedDigraph_isSymmetric_of_oriented`, `graph_realization_of_laplacian`.
  - Section 4.3 (`\label{theoremSC-SC}`, Theorem 4.6):
    `eliminatedBlock_isNonsingularMMatrix`, `schurComplementOf_weightedLaplacian_isLaplacian`,
    `reflTransGen_realizedDigraph_schurComplement`, `stronglyConnected_schurComplement`.
  - Section 4.3 (`\label{quais-quasi}`, Theorem 4.7):
    `quasiStronglyConnected_schurComplement`,
    `quasiStronglyConnected_schurComplement_of_sourceSet_subset`.
-/

public section

open scoped Matrix
open Finset Relation

namespace Papers.arxiv_2302_08896

/-! ### 1. Graph realization of weighted Laplacian matrices (Theorem 4.5) -/

section GraphRealization

/-- Any matrix with non-positive off-diagonal entries and zero row sums automatically has
non-negative diagonal entries. -/
theorem diag_nonneg_of_offDiag_nonpos_rowSum_zero {V : Type*} [Fintype V] (L : Matrix V V ℝ)
    (hoff : ∀ i j : V, i ≠ j → L i j ≤ 0) (hrow : ∀ i : V, ∑ j : V, L i j = 0) (i : V) :
    0 ≤ L i i := by
  classical
  have h0 := hrow i
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ L i j) (Finset.mem_univ i)] at h0
  have hsum : ∑ j ∈ Finset.univ.erase i, L i j ≤ 0 :=
    Finset.sum_nonpos fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite loopless weighted directed graph realized by a weighted Laplacian candidate
`L : Matrix V V ℝ`, with directed arcs `i → j` whenever `i ≠ j` and `L i j < 0`, carrying positive
weight `-L i j > 0`. -/
noncomputable def realizedWeightedDigraph (L : Matrix V V ℝ) : FiniteWeightedDigraph V where
  digraph := { Adj := fun i j ↦ i ≠ j ∧ L i j < 0 }
  decAdj := Classical.decRel _
  loopless := fun _ h ↦ h.1 rfl
  weight := fun e ↦ -L e.1.1 e.1.2
  weight_pos := fun e ↦ neg_pos.mpr e.2.2

/-- Definitional unfolding of `realizedWeightedDigraph`. -/
lemma realizedWeightedDigraph_def (L : Matrix V V ℝ) :
    realizedWeightedDigraph L =
      { digraph := { Adj := fun i j ↦ i ≠ j ∧ L i j < 0 }
        decAdj := Classical.decRel _
        loopless := fun _ h ↦ h.1 rfl
        weight := fun e ↦ -L e.1.1 e.1.2
        weight_pos := fun e ↦ neg_pos.mpr e.2.2 } := by
  unfold realizedWeightedDigraph; rfl

/-- Adjacency characterization in `(realizedWeightedDigraph L).digraph`. -/
@[simp, grind =]
theorem realizedWeightedDigraph_adj (L : Matrix V V ℝ) (i j : V) :
    (realizedWeightedDigraph L).digraph.Adj i j ↔ i ≠ j ∧ L i j < 0 := Iff.rfl

/-- Edge weights in `realizedWeightedDigraph L` are `-L i j`. -/
@[simp, grind =]
theorem realizedWeightedDigraph_weight (L : Matrix V V ℝ) (e : (realizedWeightedDigraph L).Edge) :
    (realizedWeightedDigraph L).weight e = -L e.1.1 e.1.2 := by
  unfold realizedWeightedDigraph; rfl

/-- Every real square matrix `L` with non-positive off-diagonal entries and zero row sums
(hence automatically non-negative diagonal entries) is the weighted Laplacian `H_o * B * Hᵀ` of
`realizedWeightedDigraph L`. -/
theorem realizedWeightedDigraph_weightedLaplacian_eq (L : Matrix V V ℝ)
    (hoff : ∀ i j : V, i ≠ j → L i j ≤ 0)
    (hrow : ∀ i : V, ∑ j : V, L i j = 0) :
    (realizedWeightedDigraph L).weightedLaplacian = L := by
  let G := realizedWeightedDigraph L
  have hoff_eq : ∀ {i j : V}, i ≠ j → G.weightedLaplacian i j = L i j := fun {i j} hij ↦ by
    rw [weightedLaplacian_apply_of_ne G hij, G.adjMatrix_apply]
    by_cases hlt : L i j < 0
    · simp [G, hij, hlt]
    · simp [G, hij, le_antisymm (hoff i j hij) (not_lt.mp hlt)]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hsumG := weightedLaplacian_rowSum_zero G i
    have hsumL := hrow i
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ G.weightedLaplacian i k) (Finset.mem_univ i),
      Finset.sum_congr rfl (fun k hk ↦ hoff_eq (Finset.ne_of_mem_erase hk).symm)] at hsumG
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ L i k) (Finset.mem_univ i)] at hsumL
    linarith
  · exact hoff_eq hij

/-- Under the Laplacian conditions on `L`, every complex eigenvalue `μ` of `L` has non-negative
real part `0 ≤ μ.re`, and if `L ≠ Lᵀ` then the realized weighted adjacency matrix is
asymmetric. -/
theorem eigenvalue_re_nonneg_of_laplacian_conditions (L : Matrix V V ℝ)
    (hoff : ∀ i j : V, i ≠ j → L i j ≤ 0)
    (hrow : ∀ i : V, ∑ j : V, L i j = 0) :
    (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (L.map Complex.ofReal)) μ → 0 ≤ μ.re) ∧
      (L ≠ Lᵀ →
        (realizedWeightedDigraph L).adjMatrix ≠ (realizedWeightedDigraph L).adjMatrixᵀ) := by
  refine ⟨fun μ hμ ↦ ?_, fun hnsymm hadj_symm ↦ hnsymm ?_⟩
  · let LC : Matrix V V ℂ := L.map Complex.ofReal
    obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinDisc_of_hasEigenvalue hμ
    rw [Matrix.mem_gershgorinDisc_iff] at hi
    have hrow_i : ∑ j ∈ Finset.univ.erase i, L i j = -L i i := by
      have h0 := hrow i
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ L i j) (Finset.mem_univ i)] at h0
      linarith
    have hrad : LC.offDiagRowSum i = L i i := by
      rw [Matrix.offDiagRowSum_def, Finset.sum_congr rfl (fun j hj ↦ by
        simp only [LC, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
        exact abs_of_nonpos (hoff i j (Finset.ne_of_mem_erase hj).symm)),
        Finset.sum_neg_distrib, hrow_i, neg_neg]
    have hre : L i i - μ.re ≤ ‖μ - LC i i‖ := by
      have h1 := Complex.re_le_norm (LC i i - μ)
      rw [norm_sub_rev] at h1; simpa [LC] using h1
    linarith
  · rw [← realizedWeightedDigraph_weightedLaplacian_eq L hoff hrow]
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hij_adj : (realizedWeightedDigraph L).adjMatrix i j =
          (realizedWeightedDigraph L).adjMatrix j i :=
        (congrFun (congrFun hadj_symm j) i).symm
      rw [Matrix.transpose_apply, weightedLaplacian_apply_of_ne _ hij,
        weightedLaplacian_apply_of_ne _ (Ne.symm hij), hij_adj]

/-- If `L` is asymmetric and admits no antiparallel negative entries, then the underlying digraph
of `realizedWeightedDigraph L` is not symmetric. -/
theorem not_realizedWeightedDigraph_isSymmetric_of_oriented (L : Matrix V V ℝ)
    (hoff : ∀ i j : V, i ≠ j → L i j ≤ 0)
    (hrow : ∀ i : V, ∑ j : V, L i j = 0) (hori : ∀ i j : V, L i j < 0 → L j i = 0)
    (hnsymm : L ≠ Lᵀ) : ¬ (realizedWeightedDigraph L).digraph.IsSymmetric := by
  intro hsymm; apply hnsymm
  rw [← realizedWeightedDigraph_weightedLaplacian_eq L hoff hrow]
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hlt : L i j < 0
    · exfalso; linarith [hori i j hlt, (hsymm ⟨hij, hlt⟩).2]
    · have hij0 : L i j = 0 := le_antisymm (hoff i j hij) (not_lt.mp hlt)
      have hji0 : L j i = 0 := le_antisymm (hoff j i (Ne.symm hij))
        (not_lt.mp fun hlt' ↦ hlt (hsymm ⟨Ne.symm hij, hlt'⟩).2)
      simp [Matrix.transpose_apply, weightedLaplacian_apply_of_ne, hij, Ne.symm hij, hij0, hji0]

/-- **Graph realization of weighted Laplacian matrices (Theorem 4.5)**: any real square matrix `L`
with non-positive off-diagonal entries and zero row sums is realized by
`G = realizedWeightedDigraph L` as both its conventional directed Laplacian `G.convLaplacian = L`
and its incidence-based weighted Laplacian
`G.outIncidenceMatrix * G.weightDiagonal * G.incidenceMatrixᵀ = L` with strictly positive diagonal
weights. -/
theorem graph_realization_of_laplacian (L : Matrix V V ℝ)
    (hoff : ∀ i j : V, i ≠ j → L i j ≤ 0)
    (hrow : ∀ i : V, ∑ j : V, L i j = 0) :
    let G := realizedWeightedDigraph L
    G.convLaplacian = L ∧
      G.outIncidenceMatrix * G.weightDiagonal * G.incidenceMatrixᵀ = L ∧
      (∀ e : G.Edge, 0 < G.weightDiagonal e e) := by
  dsimp only
  have hlap := realizedWeightedDigraph_weightedLaplacian_eq L hoff hrow
  refine ⟨?_, ?_, ?_⟩
  · rw [← weightedLaplacian_eq_convLaplacian, hlap]
  · rw [← FiniteWeightedDigraph.weightedLaplacian_def, hlap]
  · intro e
    rw [FiniteWeightedDigraph.weightDiagonal_def, Matrix.diagonal_apply_eq]
    exact (realizedWeightedDigraph L).weight_pos e

end GraphRealization

/-! ### 2. Nonsingular M-matrix property and graph realization of Schur complements -/

section SchurComplementProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eliminatedBlock_isZMatrix (G : FiniteWeightedDigraph V) (α : Finset V) :
    (eliminatedBlock G.weightedLaplacian α).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro i j hij
  rw [eliminatedBlock_def, Matrix.submatrix_apply,
    weightedLaplacian_apply_of_ne G (fun h ↦ hij (Subtype.ext h)), neg_nonpos]
  exact G.adjMatrix_nonneg i.1 j.1

private lemma eliminatedBlock_isRowDiagDominant (G : FiniteWeightedDigraph V) (α : Finset V) :
    (eliminatedBlock G.weightedLaplacian α).IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]; intro i
  rw [Matrix.offDiagRowSum_def, eliminatedBlock_def, Matrix.submatrix_apply,
    weightedLaplacian_apply_diag G i.1, Matrix.outWeight_def,
    Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ G.adjMatrix_nonneg i.1 k),
    Finset.sum_congr rfl (fun j hj ↦ by
      rw [Matrix.submatrix_apply, weightedLaplacian_apply_of_ne G
        (fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h.symm)), Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (G.adjMatrix_nonneg i.1 j.1)])]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    fun j _ _ ↦ G.adjMatrix_nonneg i.1 j.1).trans ?_
  let hemb : {v : V // v ∉ α} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  exact (Finset.sum_map _ hemb _).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun k _ _ ↦ G.adjMatrix_nonneg i.1 k)

/-- Whenever `eliminatedBlock G.weightedLaplacian α` is invertible, it is a nonsingular M-matrix
(so its inverse is entrywise non-negative with strictly positive diagonal entries). -/
theorem eliminatedBlock_isNonsingularMMatrix (G : FiniteWeightedDigraph V) (α : Finset V)
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian α)) :
    (eliminatedBlock G.weightedLaplacian α).IsNonsingularMMatrix := by
  let M := eliminatedBlock G.weightedLaplacian α
  have hZ : M.IsZMatrix := eliminatedBlock_isZMatrix G α
  have hdom : M.IsRowDiagDominant := eliminatedBlock_isRowDiagDominant G α
  have hM : M.IsMMatrix := by
    rw [Matrix.isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
    refine ⟨hZ, fun ε hε ↦ ?_⟩
    have hZε : (M + ε • (1 : Matrix {v : V // v ∉ α} {v : V // v ∉ α} ℝ)).IsZMatrix := by
      rw [Matrix.isZMatrix_iff]; intro i j hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero,
        add_zero]
      exact hZ.offDiag_nonpos hij
    have hdiag_nonneg : ∀ i : {v : V // v ∉ α}, 0 ≤ M i i := fun i ↦ by
      dsimp only [M]
      rw [eliminatedBlock_def, Matrix.submatrix_apply]
      exact weightedLaplacian_diag_nonneg G i.1
    have hdiagε : ∀ i, 0 < (M + ε • (1 : Matrix {v : V // v ∉ α} {v : V // v ∉ α} ℝ)) i i :=
      fun i ↦ by
        have h0 := hdiag_nonneg i
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        linarith
    have hsdom :
        (M + ε • (1 : Matrix {v : V // v ∉ α} {v : V // v ∉ α} ℝ)).IsStrictlyRowDiagDominant := by
      rw [Matrix.isStrictlyRowDiagDominant_iff]; intro i
      have hoff_eq :
          (M + ε • (1 : Matrix {v : V // v ∉ α} {v : V // v ∉ α} ℝ)).offDiagRowSum i =
            M.offDiagRowSum i := by
        rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
      rw [hoff_eq, Real.norm_of_nonneg (hdiagε i).le]
      have h0 := hdiag_nonneg i
      have hdom_i : M.offDiagRowSum i ≤ M i i := by simpa [Real.norm_of_nonneg h0] using hdom i
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith
    exact Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hZε, Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hsdom hdiagε⟩
  rcases isEmpty_or_nonempty {v : V // v ∉ α} with hEmpty | hNonempty
  · have hspec : spectrum ℂ ((0 : Matrix {v : V // v ∉ α} {v : V // v ∉ α} ℝ).map
        Complex.ofReal) = ∅ := by
      ext μ; simp [Subsingleton.elim _ (1 : Matrix {v : V // v ∉ α} {v : V // v ∉ α} ℂ)]
    have hρ0 : Matrix.perronRoot (0 : Matrix {v : V // v ∉ α} {v : V // v ∉ α} ℝ) = 0 := by
      rw [Matrix.perronRoot_def, spectralRadius_eq_of_unital, hspec]; simp
    exact ⟨1, 0, zero_le_one, Matrix.isEntrywiseNonneg_zero,
      by rw [hρ0]; exact zero_lt_one, Subsingleton.elim _ _⟩
  · obtain ⟨r, N, hr0, hN, hρ_le, hEq⟩ := hM
    refine ⟨r, N, hr0, hN, lt_of_le_of_ne hρ_le fun hρ_eq ↦ ?_, hEq⟩
    obtain ⟨ρ, hρ_nonneg, hspec, v, _, hvne, hNv⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
    have hρ_val : Matrix.perronRoot N = ρ := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hρ_nonneg]
    have hMv0 : M *ᵥ v = 0 := by
      rw [hEq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hNv, ← hρ_val, hρ_eq,
        sub_self]
    exact hvne ((Matrix.mulVec_injective_iff_isUnit.mpr hunit)
      (hMv0.trans (Matrix.mulVec_zero M).symm))

private lemma coupling_nonneg (G : FiniteWeightedDigraph V) (α : Finset V)
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian α)) (x y : α) :
    0 ≤ (retainedElimBlock G.weightedLaplacian α *
      (eliminatedBlock G.weightedLaplacian α)⁻¹ *
      elimRetainedBlock G.weightedLaplacian α) x y := by
  have hM := eliminatedBlock_isNonsingularMMatrix G α hunit
  rw [Matrix.mul_apply]; refine Finset.sum_nonneg fun q _ ↦ ?_
  rw [Matrix.mul_apply]
  have hLqy : elimRetainedBlock G.weightedLaplacian α q y ≤ 0 := by
    rw [elimRetainedBlock_def, Matrix.submatrix_apply,
      weightedLaplacian_apply_of_ne G (fun h : q.1 = y.1 ↦ q.2 (h ▸ y.2))]
    exact neg_nonpos.mpr (G.adjMatrix_nonneg q.1 y.1)
  refine mul_nonneg_of_nonpos_of_nonpos (Finset.sum_nonpos fun p _ ↦ ?_) hLqy
  have hLxp : retainedElimBlock G.weightedLaplacian α x p ≤ 0 := by
    rw [retainedElimBlock_def, Matrix.submatrix_apply,
      weightedLaplacian_apply_of_ne G (fun h : x.1 = p.1 ↦ p.2 (h ▸ x.2))]
    exact neg_nonpos.mpr (G.adjMatrix_nonneg x.1 p.1)
  exact mul_nonpos_of_nonpos_of_nonneg hLxp (hM.inv_nonneg p q)

/-- When `eliminatedBlock G.weightedLaplacian α` is invertible,
`schurComplementOf G.weightedLaplacian α` satisfies all Laplacian conditions and therefore equals
`(realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α)).weightedLaplacian`. -/
theorem schurComplementOf_weightedLaplacian_isLaplacian
    (G : FiniteWeightedDigraph V) (α : Finset V)
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian α)) :
    let L_red := schurComplementOf G.weightedLaplacian α
    (∀ i : α, 0 ≤ L_red i i) ∧ (∀ i j : α, i ≠ j → L_red i j ≤ 0) ∧
      (∀ i : α, ∑ j : α, L_red i j = 0) ∧
      (realizedWeightedDigraph L_red).weightedLaplacian = L_red := by
  dsimp only
  have hoff : ∀ i j : α, i ≠ j → schurComplementOf G.weightedLaplacian α i j ≤ 0 :=
    fun i j hij ↦ by
      rw [schurComplementOf_def, Matrix.sub_apply, retainedBlock_def, Matrix.submatrix_apply,
        weightedLaplacian_apply_of_ne G (fun h ↦ hij (Subtype.ext h))]
      linarith [neg_nonpos.mpr (G.adjMatrix_nonneg i.1 j.1), coupling_nonneg G α hunit i j]
  have hrow : ∀ i : α, ∑ j : α, schurComplementOf G.weightedLaplacian α i j = 0 := by
    let oneA : α → ℝ := fun _ ↦ 1
    let oneB : {v : V // v ∉ α} → ℝ := fun _ ↦ 1
    have hsplit_row : ∀ u : V, (∑ j : α, G.weightedLaplacian u j.1) +
        ∑ p : {v : V // v ∉ α}, G.weightedLaplacian u p.1 = 0 := fun u ↦ by
      rw [Finset.sum_coe_sort α (fun v ↦ G.weightedLaplacian u v),
        (Finset.sum_subtype (αᶜ) (fun _ ↦ Finset.mem_compl)
          (fun v ↦ G.weightedLaplacian u v)).symm, Finset.sum_add_sum_compl]
      exact weightedLaplacian_rowSum_zero G u
    have hvecB : eliminatedBlock G.weightedLaplacian α *ᵥ oneB =
        -(elimRetainedBlock G.weightedLaplacian α *ᵥ oneA) := by
      ext p; have hp := hsplit_row p.1
      simp only [Matrix.mulVec, dotProduct, oneA, oneB, mul_one, Pi.neg_apply,
        elimRetainedBlock_def, Matrix.submatrix_apply] at hp ⊢
      rw [eliminatedBlock_def]; simp only [Matrix.submatrix_apply]; linarith
    have hinv_oneB : oneB = -((eliminatedBlock G.weightedLaplacian α)⁻¹ *ᵥ
        (elimRetainedBlock G.weightedLaplacian α *ᵥ oneA)) := by
      calc oneB = ((eliminatedBlock G.weightedLaplacian α)⁻¹ *
            eliminatedBlock G.weightedLaplacian α) *ᵥ oneB := by
            rw [Matrix.nonsing_inv_mul _
              ((eliminatedBlock G.weightedLaplacian α).isUnit_iff_isUnit_det.mp hunit),
              Matrix.one_mulVec]
        _ = -((eliminatedBlock G.weightedLaplacian α)⁻¹ *ᵥ
              (elimRetainedBlock G.weightedLaplacian α *ᵥ oneA)) := by
            rw [← Matrix.mulVec_mulVec, hvecB, Matrix.mulVec_neg]
    have hvecA : schurComplementOf G.weightedLaplacian α *ᵥ oneA = 0 := by
      rw [schurComplementOf_def, Matrix.sub_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec oneA (retainedElimBlock G.weightedLaplacian α),
        ← Matrix.mulVec_mulVec oneA (eliminatedBlock G.weightedLaplacian α)⁻¹]
      have hcancel : retainedElimBlock G.weightedLaplacian α *ᵥ
          ((eliminatedBlock G.weightedLaplacian α)⁻¹ *ᵥ
            (elimRetainedBlock G.weightedLaplacian α *ᵥ oneA)) =
          -(retainedElimBlock G.weightedLaplacian α *ᵥ oneB) := by
        rw [hinv_oneB, Matrix.mulVec_neg, neg_neg]
      rw [hcancel, sub_neg_eq_add]; ext i; have hi := hsplit_row i.1
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, oneA, oneB, mul_one, Pi.zero_apply,
        retainedBlock_def, retainedElimBlock_def, Matrix.submatrix_apply] at hi ⊢
      exact hi
    exact fun i ↦ by simpa [Matrix.mulVec, dotProduct, oneA] using congrFun hvecA i
  have hdiag : ∀ i : α, 0 ≤ schurComplementOf G.weightedLaplacian α i i := fun i ↦ by
    have h0 := hrow i
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ schurComplementOf G.weightedLaplacian α i j) (Finset.mem_univ i)] at h0
    have hnonpos : ∑ j ∈ Finset.univ.erase i, schurComplementOf G.weightedLaplacian α i j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
    linarith
  exact ⟨hdiag, hoff, hrow,
    realizedWeightedDigraph_weightedLaplacian_eq _ hoff hrow⟩

private lemma eliminatedBlock_inv_pos_of_reflTransGen (G : FiniteWeightedDigraph V) (α : Finset V)
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian α)) {p q : {v : V // v ∉ α}}
    (hpq : ReflTransGen (fun a b : {v : V // v ∉ α} ↦ G.digraph.Adj a.1 b.1) p q) :
    0 < (eliminatedBlock G.weightedLaplacian α)⁻¹ p q := by
  have hM := eliminatedBlock_isNonsingularMMatrix G α hunit
  induction hpq with
  | refl => exact hM.diag_inv_pos p
  | @tail r s _ hrs ih =>
    by_cases hps : p = s
    · subst hps; exact hM.diag_inv_pos p
    · have hrs_ne : r ≠ s := fun h ↦ G.loopless.not_adj_self r.1 (h ▸ hrs)
      have hmul : ((eliminatedBlock G.weightedLaplacian α)⁻¹ *
          eliminatedBlock G.weightedLaplacian α) p s = 0 := by
        rw [Matrix.nonsing_inv_mul _
          ((eliminatedBlock G.weightedLaplacian α).isUnit_iff_isUnit_det.mp hunit),
          Matrix.one_apply_ne hps]
      rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ
        (fun k ↦ (eliminatedBlock G.weightedLaplacian α)⁻¹ p k *
          eliminatedBlock G.weightedLaplacian α k s) (Finset.mem_univ s)] at hmul
      have hsum_pos : 0 < ∑ k ∈ Finset.univ.erase s,
          (eliminatedBlock G.weightedLaplacian α)⁻¹ p k *
            (-eliminatedBlock G.weightedLaplacian α k s) := by
        refine Finset.sum_pos' (fun k hk ↦ mul_nonneg (hM.inv_nonneg p k)
          (neg_nonneg.mpr (hM.isZMatrix.offDiag_nonpos (Finset.mem_erase.mp hk).1)))
          ⟨r, Finset.mem_erase.mpr ⟨hrs_ne, Finset.mem_univ r⟩, mul_pos ih ?_⟩
        rw [eliminatedBlock_def, Matrix.submatrix_apply,
          weightedLaplacian_apply_of_ne G (fun h ↦ hrs_ne (Subtype.ext h)), neg_neg]
        exact (G.adjMatrix_pos_iff r.1 s.1).mpr hrs
      have heq : ∑ k ∈ Finset.univ.erase s,
          (eliminatedBlock G.weightedLaplacian α)⁻¹ p k *
            (-eliminatedBlock G.weightedLaplacian α k s) =
          -(∑ k ∈ Finset.univ.erase s,
            (eliminatedBlock G.weightedLaplacian α)⁻¹ p k *
              eliminatedBlock G.weightedLaplacian α k s) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      exact pos_of_mul_pos_left (by linarith) (hM.diag_pos s).le

private lemma schurComplement_adj_of_direct (G : FiniteWeightedDigraph V) (α : Finset V)
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian α))
    {x y : α} (hxy : x ≠ y) (hadj : G.digraph.Adj x.1 y.1) :
    (realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α)).digraph.Adj x y := by
  rw [realizedWeightedDigraph_adj]; refine ⟨hxy, ?_⟩
  rw [schurComplementOf_def, Matrix.sub_apply, retainedBlock_def, Matrix.submatrix_apply,
    weightedLaplacian_apply_of_ne G (fun h ↦ hxy (Subtype.ext h))]
  linarith [neg_lt_zero.mpr ((G.adjMatrix_pos_iff x.1 y.1).mpr hadj),
    coupling_nonneg G α hunit x y]

private lemma schurComplement_adj_of_excursion (G : FiniteWeightedDigraph V) (α : Finset V)
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian α))
    {x y : α} (hxy : x ≠ y) {p q : {v : V // v ∉ α}} (hxp : G.digraph.Adj x.1 p.1)
    (hpq : ReflTransGen (fun a b : {v : V // v ∉ α} ↦ G.digraph.Adj a.1 b.1) p q)
    (hqy : G.digraph.Adj q.1 y.1) :
    (realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α)).digraph.Adj x y := by
  have hM := eliminatedBlock_isNonsingularMMatrix G α hunit
  rw [realizedWeightedDigraph_adj]; refine ⟨hxy, ?_⟩
  rw [schurComplementOf_def, Matrix.sub_apply, retainedBlock_def, Matrix.submatrix_apply,
    weightedLaplacian_apply_of_ne G (fun h ↦ hxy (Subtype.ext h))]
  have hterm_nonneg : ∀ (p' q' : {v : V // v ∉ α}),
      0 ≤ (-retainedElimBlock G.weightedLaplacian α x p') *
        (eliminatedBlock G.weightedLaplacian α)⁻¹ p' q' *
        (-elimRetainedBlock G.weightedLaplacian α q' y) := fun p' q' ↦ by
    have hLxp' : 0 ≤ -retainedElimBlock G.weightedLaplacian α x p' := by
      rw [retainedElimBlock_def, Matrix.submatrix_apply,
        weightedLaplacian_apply_of_ne G (fun h : x.1 = p'.1 ↦ p'.2 (h ▸ x.2)), neg_neg]
      exact G.adjMatrix_nonneg x.1 p'.1
    have hLqy' : 0 ≤ -elimRetainedBlock G.weightedLaplacian α q' y := by
      rw [elimRetainedBlock_def, Matrix.submatrix_apply,
        weightedLaplacian_apply_of_ne G (fun h : q'.1 = y.1 ↦ q'.2 (h ▸ y.2)), neg_neg]
      exact G.adjMatrix_nonneg q'.1 y.1
    exact mul_nonneg (mul_nonneg hLxp' (hM.inv_nonneg p' q')) hLqy'
  have h2 : 0 < (retainedElimBlock G.weightedLaplacian α *
      (eliminatedBlock G.weightedLaplacian α)⁻¹ *
      elimRetainedBlock G.weightedLaplacian α) x y := by
    have heq : (retainedElimBlock G.weightedLaplacian α *
        (eliminatedBlock G.weightedLaplacian α)⁻¹ *
        elimRetainedBlock G.weightedLaplacian α) x y =
      ∑ q' : {v : V // v ∉ α}, ∑ p' : {v : V // v ∉ α},
        (-retainedElimBlock G.weightedLaplacian α x p') *
          (eliminatedBlock G.weightedLaplacian α)⁻¹ p' q' *
          (-elimRetainedBlock G.weightedLaplacian α q' y) := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun q' _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun p' _ ↦ by ring
    rw [heq]
    refine Finset.sum_pos' (fun q' _ ↦ Finset.sum_nonneg fun p' _ ↦ hterm_nonneg p' q')
      ⟨q, Finset.mem_univ q, Finset.sum_pos' (fun p' _ ↦ hterm_nonneg p' q)
        ⟨p, Finset.mem_univ p, ?_⟩⟩
    have hLxp_pos : 0 < -retainedElimBlock G.weightedLaplacian α x p := by
      rw [retainedElimBlock_def, Matrix.submatrix_apply,
        weightedLaplacian_apply_of_ne G (fun h : x.1 = p.1 ↦ p.2 (h ▸ x.2)), neg_neg]
      exact (G.adjMatrix_pos_iff x.1 p.1).mpr hxp
    have hLqy_pos : 0 < -elimRetainedBlock G.weightedLaplacian α q y := by
      rw [elimRetainedBlock_def, Matrix.submatrix_apply,
        weightedLaplacian_apply_of_ne G (fun h : q.1 = y.1 ↦ q.2 (h ▸ y.2)), neg_neg]
      exact (G.adjMatrix_pos_iff q.1 y.1).mpr hqy
    exact mul_pos (mul_pos hLxp_pos (eliminatedBlock_inv_pos_of_reflTransGen G α hunit hpq))
      hLqy_pos
  linarith [neg_nonpos.mpr (G.adjMatrix_nonneg x.1 y.1)]

/-- Directed reachability in `G.digraph` between retained vertices `u v : α` is preserved in
`(realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α)).digraph` by contracting
eliminated excursions through `αᶜ`. -/
theorem reflTransGen_realizedDigraph_schurComplement (G : FiniteWeightedDigraph V) (α : Finset V)
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian α)) {u v : α}
    (huv : ReflTransGen G.digraph.Adj u.1 v.1) :
    ReflTransGen
      (realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α)).digraph.Adj u v := by
  let D_red := (realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α)).digraph
  have hwalk : ∀ {w : V}, ReflTransGen G.digraph.Adj u.1 w →
      (∀ hw : w ∈ α, ReflTransGen D_red.Adj u ⟨w, hw⟩) ∧
        (∀ hw : w ∉ α, ∃ (x : α) (p : {v : V // v ∉ α}),
          ReflTransGen D_red.Adj u x ∧ G.digraph.Adj x.1 p.1 ∧
            ReflTransGen (fun a b : {v : V // v ∉ α} ↦ G.digraph.Adj a.1 b.1) p ⟨w, hw⟩) := by
    intro w h; induction h with
    | refl => exact ⟨fun hw ↦ by convert ReflTransGen.refl, fun hw ↦ (hw u.2).elim⟩
    | @tail z w _ hzw ih =>
      refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · by_cases hz : z ∈ α
        · by_cases hzw_eq : (⟨z, hz⟩ : α) = ⟨w, hw⟩
          · exact hzw_eq ▸ ih.1 hz
          · exact (ih.1 hz).tail (schurComplement_adj_of_direct G α hunit hzw_eq hzw)
        · obtain ⟨x, p, hux, hxp, hpz⟩ := ih.2 hz
          by_cases hxw_eq : x = ⟨w, hw⟩
          · exact hxw_eq ▸ hux
          · exact hux.tail (schurComplement_adj_of_excursion G α hunit hxw_eq hxp hpz hzw)
      · by_cases hz : z ∈ α
        · exact ⟨⟨z, hz⟩, ⟨w, hw⟩, ih.1 hz, hzw, .refl⟩
        · obtain ⟨x, p, hux, hxp, hpz⟩ := ih.2 hz
          exact ⟨x, p, hux, hxp, hpz.tail hzw⟩
  simpa using (hwalk huv).1 v.2

end SchurComplementProperties

/-! ### 3. Preservation of strong and quasi-strong connectivity (Theorems 4.6 and 4.7) -/

section ConnectivityPreservation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Preservation of strong connectivity (Theorem 4.6)**:
if `G.digraph` is strongly connected and `eliminatedBlock G.weightedLaplacian α` is invertible,
then the reduced weighted digraph
`realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α)` is strongly connected and has
weighted Laplacian `schurComplementOf G.weightedLaplacian α`. -/
theorem stronglyConnected_schurComplement (G : FiniteWeightedDigraph V) (α : Finset V)
    (hsc : G.digraph.IsStronglyConnected)
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian α)) :
    (realizedWeightedDigraph
        (schurComplementOf G.weightedLaplacian α)).digraph.IsStronglyConnected ∧
      (realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α)).weightedLaplacian =
        schurComplementOf G.weightedLaplacian α :=
  ⟨fun u v ↦ reflTransGen_realizedDigraph_schurComplement G α hunit (hsc u.1 v.1),
    (schurComplementOf_weightedLaplacian_isLaplacian G α hunit).2.2.2⟩

/-- **Preservation of quasi-strong connectivity (repaired Theorem 4.7)**:
if `G.digraph` is quasi-strongly connected, `eliminatedBlock G.weightedLaplacian α` is invertible,
and `α` retains at least one root vertex `r : α` reaching all of `V`, then
`realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α)` is quasi-strongly connected
and has weighted Laplacian `schurComplementOf G.weightedLaplacian α`. -/
theorem quasiStronglyConnected_schurComplement (G : FiniteWeightedDigraph V) (α : Finset V)
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian α))
    (hroot : ∃ r : α, ∀ v : V, ReflTransGen G.digraph.Adj r.1 v) :
    (realizedWeightedDigraph
        (schurComplementOf G.weightedLaplacian α)).digraph.IsQuasiStronglyConnected ∧
      (realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α)).weightedLaplacian =
        schurComplementOf G.weightedLaplacian α := by
  obtain ⟨r, hr⟩ := hroot
  exact ⟨⟨r, fun v ↦ reflTransGen_realizedDigraph_schurComplement G α hunit (hr v.1)⟩,
    (schurComplementOf_weightedLaplacian_isLaplacian G α hunit).2.2.2⟩

/-- Source-retention specialization of `quasiStronglyConnected_schurComplement`: if `G.digraph` is
quasi-strongly connected, has at least one source vertex, and retains all source vertices
(`sourceSet G.digraph ⊆ α`), then any source vertex is a root in `α` and the Kron-reduced digraph
is quasi-strongly connected. -/
theorem quasiStronglyConnected_schurComplement_of_sourceSet_subset
    (G : FiniteWeightedDigraph V) (α : Finset V) (hqsc : G.digraph.IsQuasiStronglyConnected)
    (hunit : IsUnit (eliminatedBlock G.weightedLaplacian α))
    (hsrc_ne : (sourceSet G.digraph).Nonempty) (hsrc_sub : ∀ s ∈ sourceSet G.digraph, s ∈ α) :
    (realizedWeightedDigraph
        (schurComplementOf G.weightedLaplacian α)).digraph.IsQuasiStronglyConnected ∧
      (realizedWeightedDigraph (schurComplementOf G.weightedLaplacian α)).weightedLaplacian =
        schurComplementOf G.weightedLaplacian α := by
  obtain ⟨r₀, hr₀⟩ := hqsc; obtain ⟨s, hs⟩ := hsrc_ne
  have hr₀_eq_s : r₀ = s := by
    cases hr₀ s with
    | refl => rfl
    | @tail u _ _ hus => exact (isSource_iff.mp (mem_sourceSet_iff.mp hs) u hus).elim
  exact quasiStronglyConnected_schurComplement G α hunit
    ⟨⟨s, hsrc_sub s hs⟩, fun v ↦ by simpa [hr₀_eq_s] using hr₀ v⟩

end ConnectivityPreservation

end Papers.arxiv_2302_08896
