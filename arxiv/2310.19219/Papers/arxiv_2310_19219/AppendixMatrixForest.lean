module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "On the Poisson equation for nonreversible Markov jump processes",
   arXiv:2310.19219 (v1), https://arxiv.org/abs/2310.19219, DOI:
   https://doi.org/10.1063/5.0184909. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.LaplacianGroupInverse
public import Papers.arxiv_2310_19219.GraphicalPoisson

/-!
# Matrix-Forest Theorem, Laplacian Group Inverse, and Algebraic Poisson Proofs

This module formalizes the directed Matrix-Forest and Chebotarev–Agaev Laplacian group-inverse
representations and uses them to give independent resolvent and generalized-inverse proofs of the
graphical Poisson quasipotential and mean first-passage formulas for finite irreducible Markov
jump processes:

## Main declarations

1. **Weighted digraph adjacency, out-weight diagonal, and Laplacian**:
   `digraphAdjacency`, `digraphOutDegreeDiag`, `digraphLaplacian`,
   `digraphLaplacian_eq_outLaplacianMatrix_rateDigraph`,
   `backwardGenerator_eq_neg_digraphLaplacian`.
2. **Drazin/group inverse and Matrix-Forest representations**:
   `isGroupInvertible_digraphLaplacian`, `isGroupInvertible_backwardGenerator`,
   `drazinIndex_backwardGenerator_le_one`, `drazinIndex_backwardGenerator_eq_one`,
   `isUnit_one_add_smul_digraphLaplacian`, `inv_one_add_smul_digraphLaplacian_apply`,
   `inv_one_add_smul_digraphLaplacian_apply_irreducible`,
   `drazinInverse_digraphLaplacian_apply_int`, `drazinInverse_digraphLaplacian_apply`,
   `drazinInverse_digraphLaplacian_apply_irreducible`, `drazinInverse_backwardGenerator_apply`.
3. **Resolvent limit and group-inverse derivation of the centered quasipotential**:
   `tendsto_resolvent_quasipotential`,
   `neg_drazinInverse_backwardGenerator_mulVec_eq_graphicalQuasipotential`,
   `backwardGenerator_mulVec_neg_drazinInverse_add_eq_zero`,
   `isCentered_neg_drazinInverse_backwardGenerator_mulVec`.
4. **Group-inverse matrix formula for mean first-passage times**:
   `onesMatrix`, `invStationaryDiag`, `matrixDiagPart`, `groupInverseFirstPassageMatrix`,
   `backwardGenerator_mul_onesMatrix`, `backwardGenerator_mul_groupInverseFirstPassageMatrix`,
   `backwardGenerator_mul_drazinInverse_mul_invStationaryDiag_of_ne`,
   `backwardGenerator_mul_groupInverseFirstPassageMatrix_add_one_of_ne`,
   `eq_groupInverseFirstPassageMatrix_iff`,
   `groupInverseFirstPassageMatrix_apply_eq_graphicalFirstPassageTime`.

All results are proved under standard Lean axioms.

## Source correspondence

`version1.tex` (`arXiv:2310.19219v1`), Appendix B (`\label{broa}`,
lines 851–982):
- Appendix B.1 (`\label{Laplacian}`, `\eqref{lapla}`, lines 853–864): `digraphAdjacency`,
  `digraphOutDegreeDiag`, `digraphLaplacian`, `digraphLaplacian_eq_outLaplacianMatrix_rateDigraph`,
  `backwardGenerator_eq_neg_digraphLaplacian`.
- Appendix B.2 (`\label{dg}`, `\eqref{D}`, `\eqref{G}`, Theorem B.1 `\eqref{aDla}`,
  `\eqref{apDlaga1}`, Theorem B.2 `\label{lalpgroup}`, `\eqref{apGla}`, `\eqref{aGlaga1}`,
  `\eqref{Glaga1}`, lines 865–913): `isGroupInvertible_digraphLaplacian`,
  `eq_drazinInverse_digraphLaplacian_iff`, `isGroupInvertible_backwardGenerator`,
  `drazinIndex_backwardGenerator_le_one`, `drazinIndex_backwardGenerator_eq_one`,
  `isUnit_one_add_smul_digraphLaplacian`, `inv_one_add_smul_digraphLaplacian_apply`,
  `inv_one_add_smul_digraphLaplacian_apply_irreducible`,
  `drazinInverse_digraphLaplacian_apply_int`, `drazinInverse_digraphLaplacian_apply`,
  `drazinInverse_digraphLaplacian_apply_irreducible`, `drazinInverse_backwardGenerator_apply`.
- Appendix B.3 (second proof of Theorem IV.2, lines 915–933):
  `resolvent_quasipotential_eq_forest_sum`, `tendsto_resolvent_quasipotential`,
  `neg_drazinInverse_backwardGenerator_mulVec_apply`,
  `neg_drazinInverse_backwardGenerator_mulVec_eq_graphicalQuasipotential`,
  `backwardGenerator_mulVec_neg_drazinInverse_add_eq_zero`,
  `isCentered_neg_drazinInverse_backwardGenerator_mulVec`.
- Appendix B.4 (second proof of Theorem IV.3, Theorem B.3 `\label{mftg}`, `\eqref{inter}`,
  lines 934–982): `onesMatrix`, `invStationaryDiag`, `matrixDiagPart`,
  `groupInverseFirstPassageMatrix`, `backwardGenerator_mul_onesMatrix`,
  `backwardGenerator_mul_groupInverseFirstPassageMatrix`,
  `backwardGenerator_mul_drazinInverse_mul_invStationaryDiag_eq_tree_sum`,
  `backwardGenerator_mul_drazinInverse_mul_invStationaryDiag_of_ne`,
  `backwardGenerator_mul_groupInverseFirstPassageMatrix_add_one_of_ne`,
  `eq_groupInverseFirstPassageMatrix_iff`,
  `groupInverseFirstPassageMatrix_apply_eq_graphicalFirstPassageTime`.
-/

public section

open Filter
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2310_19219

/-! ### 1. Adjacency matrix, out-weight diagonal, and weighted digraph Laplacian -/

section DigraphLaplacian

variable {V : Type*}

/-- Adjacency matrix `A(𝒢)_{x, y} = w(x, y)` of a weighted directed graph on vertex type `V`. -/
def digraphAdjacency (w : V → V → ℝ) : Matrix V V ℝ := Matrix.of w
/-- Unapplied definitional expansion of `digraphAdjacency`. -/
theorem digraphAdjacency_def (w : V → V → ℝ) : digraphAdjacency w = Matrix.of w := by rfl
/-- Entrywise evaluation of `digraphAdjacency`. -/
@[simp, grind =] theorem digraphAdjacency_apply (w : V → V → ℝ) (x y : V) :
    digraphAdjacency w x y = w x y := by rfl

/-- Diagonal matrix `D(𝒢)` of vertex out-weights `D(𝒢)_{x, x} = ∑ y, w(x, y)`. -/
def digraphOutDegreeDiag [Fintype V] [DecidableEq V] (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun x ↦ ∑ y : V, w x y)
/-- Unapplied definitional expansion of `digraphOutDegreeDiag`. -/
theorem digraphOutDegreeDiag_def [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    digraphOutDegreeDiag w = Matrix.diagonal (fun x ↦ ∑ y : V, w x y) := by rfl
/-- Entrywise evaluation of `digraphOutDegreeDiag`. -/
@[simp, grind =] theorem digraphOutDegreeDiag_apply [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (x y : V) :
    digraphOutDegreeDiag w x y = if x = y then ∑ z : V, w x z else 0 :=
  Matrix.diagonal_apply _ x y
/-- Diagonal evaluation `digraphOutDegreeDiag w x x = ∑ y, w x y`. -/
theorem digraphOutDegreeDiag_apply_self [Fintype V] [DecidableEq V] (w : V → V → ℝ) (x : V) :
    digraphOutDegreeDiag w x x = ∑ y : V, w x y := Matrix.diagonal_apply_eq _ x
/-- Off-diagonal vanishing `digraphOutDegreeDiag w x y = 0` for `x ≠ y`. -/
theorem digraphOutDegreeDiag_apply_of_ne [Fintype V] [DecidableEq V] (w : V → V → ℝ) {x y : V}
    (hxy : x ≠ y) : digraphOutDegreeDiag w x y = 0 := Matrix.diagonal_apply_ne _ hxy

/-- Out-degree Laplacian matrix `ℒ(𝒢) = D(𝒢) - A(𝒢)` of a weighted directed graph. -/
def digraphLaplacian [Fintype V] [DecidableEq V] (w : V → V → ℝ) : Matrix V V ℝ :=
  digraphOutDegreeDiag w - digraphAdjacency w
/-- Unapplied definitional expansion of `digraphLaplacian`. -/
theorem digraphLaplacian_def [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    digraphLaplacian w = digraphOutDegreeDiag w - digraphAdjacency w := by rfl
/-- Entrywise evaluation of `digraphLaplacian`. -/
@[simp, grind =] theorem digraphLaplacian_apply [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (x y : V) :
    digraphLaplacian w x y = (if x = y then ∑ z : V, w x z else 0) - w x y := by
  simp [digraphLaplacian]
/-- Diagonal evaluation `digraphLaplacian w x x = ∑ y, w x y` for loopless weights (`w x x = 0`). -/
theorem digraphLaplacian_apply_diag [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw_diag : ∀ x : V, w x x = 0) (x : V) :
    digraphLaplacian w x x = ∑ y : V, w x y := by simp [digraphLaplacian_apply, hw_diag x]
/-- Off-diagonal evaluation `digraphLaplacian w x y = -w x y` (`x ≠ y`). -/
theorem digraphLaplacian_apply_of_ne [Fintype V] [DecidableEq V] (w : V → V → ℝ) {x y : V}
    (hxy : x ≠ y) : digraphLaplacian w x y = -w x y := by
  rw [digraphLaplacian_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hxy, zero_sub]
/-- Every row of `digraphLaplacian w` sums to zero. -/
theorem sum_digraphLaplacian_row [Fintype V] [DecidableEq V] (w : V → V → ℝ) (x : V) :
    ∑ y : V, digraphLaplacian w x y = 0 := by simp [digraphLaplacian_apply, Finset.sum_sub_distrib]

private lemma sum_outEdges_filter_tgt_eq_weight [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw_nonneg : ∀ x y : V, 0 ≤ w x y) {u v : V} (huv : u ≠ v) :
    ∑ e ∈ ((rateDigraph w).outEdges u).filter (fun e ↦ (rateDigraph w).tgt e = v),
      arcWeight w e = w u v := by
  by_cases hpos : 0 < w u v
  · let e₀ : JumpArc w := ⟨(u, v), (supportDigraph_adj w u v).mpr ⟨huv, hpos⟩⟩
    have hfilter : ((rateDigraph w).outEdges u).filter (fun e ↦ (rateDigraph w).tgt e = v) =
        {e₀} := by
      ext e
      simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges, rateDigraph_src,
        rateDigraph_tgt, Finset.mem_singleton]
      exact ⟨fun ⟨hs, ht⟩ ↦ Subtype.ext (Prod.ext hs ht), fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
    rw [hfilter, Finset.sum_singleton, arcWeight_apply]
  · have hzero : w u v = 0 := le_antisymm (not_lt.mp hpos) (hw_nonneg u v)
    have hempty : ((rateDigraph w).outEdges u).filter (fun e ↦ (rateDigraph w).tgt e = v) =
        ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges, rateDigraph_src,
        rateDigraph_tgt] at he
      exact hpos (he.1 ▸ he.2 ▸ supportDigraph_rate_pos e.2)
    rw [hempty, Finset.sum_empty, hzero]

/-- For any nonnegative loopless weight kernel `w`, `digraphLaplacian w` agrees with the
out-degree Laplacian `(rateDigraph w).outLaplacianMatrix (arcWeight w)` of its induced weighted
support multigraph. -/
theorem digraphLaplacian_eq_outLaplacianMatrix_rateDigraph [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hw_nonneg : ∀ x y : V, 0 ≤ w x y) (hw_diag : ∀ x : V, w x x = 0) :
    digraphLaplacian w = (rateDigraph w).outLaplacianMatrix (arcWeight w) := by
  ext u v
  rw [DirectedMultigraph.outLaplacianMatrix_apply]
  split_ifs with huv
  · subst huv
    have hempty : ((rateDigraph w).outEdges u).filter (fun e ↦ (rateDigraph w).tgt e = u) =
        ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      simp only [Finset.mem_filter, DirectedMultigraph.mem_outEdges, rateDigraph_src,
        rateDigraph_tgt] at he
      exact supportDigraph_ne e.2 (he.1.trans he.2.symm)
    have hpart : ∑ v ∈ Finset.univ.erase u,
        ∑ e ∈ ((rateDigraph w).outEdges u).filter (fun e ↦ (rateDigraph w).tgt e = v),
          arcWeight w e = ∑ e ∈ (rateDigraph w).outEdges u, arcWeight w e := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_filter, DirectedMultigraph.mem_outEdges, rateDigraph_src, rateDigraph_tgt]
        exact ⟨fun ⟨v, _, hs, _⟩ ↦ hs,
          fun hs ↦ ⟨e.1.2, (hs ▸ supportDigraph_ne e.2).symm, hs, rfl⟩⟩
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        simp only [Finset.mem_filter] at he₁ he₂
        exact hne (he₁.2.symm.trans he₂.2)
    rw [hempty, Finset.sum_empty, sub_zero, ← hpart, digraphLaplacian_apply_diag hw_diag u,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hw_diag u, zero_add]
    exact Finset.sum_congr rfl fun v hv ↦
      (sum_outEdges_filter_tgt_eq_weight hw_nonneg (Finset.ne_of_mem_erase hv).symm).symm
  · rw [zero_sub, sum_outEdges_filter_tgt_eq_weight hw_nonneg huv,
      digraphLaplacian_apply_of_ne w huv]

/-- For any loopless rate kernel (`∀ x, k x x = 0`), the backward Markov generator equals minus
the digraph Laplacian: `backwardGenerator k = -digraphLaplacian k`. -/
theorem backwardGenerator_eq_neg_digraphLaplacian_of_diag_zero [Fintype V] [DecidableEq V]
    {k : V → V → ℝ} (hk_diag : ∀ x : V, k x x = 0) :
    backwardGenerator k = -digraphLaplacian k := by
  ext x y
  rw [Matrix.neg_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [backwardGenerator_apply_diag_erase, digraphLaplacian_apply_diag hk_diag,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hk_diag x, zero_add]
  · rw [backwardGenerator_apply_of_ne hxy, digraphLaplacian_apply_of_ne k hxy, neg_neg]

/-- For irreducible jump rates `k`, `backwardGenerator k = -digraphLaplacian k`. -/
theorem backwardGenerator_eq_neg_digraphLaplacian [Fintype V] [DecidableEq V]
    {k : V → V → ℝ} (hk : IsIrreducibleJumpRates k) :
    backwardGenerator k = -digraphLaplacian k :=
  backwardGenerator_eq_neg_digraphLaplacian_of_diag_zero hk.diag_zero

/-- Equivalent negated form `digraphLaplacian k = -backwardGenerator k` for irreducible rates. -/
theorem digraphLaplacian_eq_neg_backwardGenerator [Fintype V] [DecidableEq V]
    {k : V → V → ℝ} (hk : IsIrreducibleJumpRates k) :
    digraphLaplacian k = -backwardGenerator k := by
  rw [backwardGenerator_eq_neg_digraphLaplacian hk, neg_neg]

end DigraphLaplacian

/-! ### 2. Group inverse, Matrix-Forest resolvent, and Chebotarev–Agaev formulas -/

section ResolventAndGroupInverse

variable {V K : Type*}

/-- Every weighted digraph Laplacian on a nonempty finite vertex set is non-invertible. -/
theorem not_isUnit_digraphLaplacian [Fintype V] [Nonempty V] [DecidableEq V] (w : V → V → ℝ) :
    ¬ IsUnit (digraphLaplacian w) := by
  intro hu
  obtain ⟨u, hu_eq⟩ := hu
  have hmul : digraphLaplacian w *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
    ext x
    simp [Matrix.mulVec, dotProduct]
  have h1 : (fun _ : V ↦ (1 : ℝ)) = 0 := by
    calc (fun _ : V ↦ (1 : ℝ))
        = (↑u⁻¹ * (u : Matrix V V ℝ)) *ᵥ (fun _ : V ↦ (1 : ℝ)) := by simp
      _ = ↑u⁻¹ *ᵥ (digraphLaplacian w *ᵥ (fun _ : V ↦ (1 : ℝ))) := by
          rw [hu_eq, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  obtain ⟨x₀⟩ := ‹Nonempty V›
  exact one_ne_zero (congr_fun h1 x₀)

/-- Every nonnegative loopless digraph Laplacian is group-invertible (Drazin index at most `1`). -/
theorem isGroupInvertible_digraphLaplacian [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw_nonneg : ∀ x y : V, 0 ≤ w x y) (hw_diag : ∀ x : V, w x x = 0) :
    IsGroupInvertible (digraphLaplacian w) := by
  rw [digraphLaplacian_eq_outLaplacianMatrix_rateDigraph hw_nonneg hw_diag]
  exact (rateDigraph w).isGroupInvertible_outLaplacianMatrix (arcWeight_nonneg w)

/-- The Drazin index of any nonnegative loopless digraph Laplacian is at most `1`. -/
theorem drazinIndex_digraphLaplacian_le_one [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw_nonneg : ∀ x y : V, 0 ≤ w x y) (hw_diag : ∀ x : V, w x x = 0) :
    drazinIndex (digraphLaplacian w) ≤ 1 := by
  rw [digraphLaplacian_eq_outLaplacianMatrix_rateDigraph hw_nonneg hw_diag]
  exact (rateDigraph w).drazinIndex_outLaplacianMatrix_le_one (arcWeight_nonneg w)

/-- Unique characterization of `drazinInverse (digraphLaplacian w)` as the group inverse solving
`ℒ X ℒ = ℒ`, `X ℒ X = X`, and `ℒ X = X ℒ`. -/
theorem eq_drazinInverse_digraphLaplacian_iff [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw_nonneg : ∀ x y : V, 0 ≤ w x y) (hw_diag : ∀ x : V, w x x = 0) (X : Matrix V V ℝ) :
    X = drazinInverse (digraphLaplacian w) ↔
      digraphLaplacian w * X * digraphLaplacian w = digraphLaplacian w ∧
        X * digraphLaplacian w * X = X ∧
        digraphLaplacian w * X = X * digraphLaplacian w := by
  refine ⟨fun hX ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ Matrix.eq_drazinInverse_of_group_inverse h1 h2 h3⟩
  rw [hX]
  exact Matrix.isDrazinInverseOf_one_iff_mul_and_comm.mp
    (Matrix.IsGroupInvertible.isDrazinInverseOf_drazinInverse
      (isGroupInvertible_digraphLaplacian hw_nonneg hw_diag))

/-- For irreducible jump rates `k`, `backwardGenerator k` is group-invertible. -/
theorem isGroupInvertible_backwardGenerator [Fintype K] [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    IsGroupInvertible (backwardGenerator k) := by
  rw [backwardGenerator_eq_neg_digraphLaplacian hk, Matrix.isGroupInvertible_neg_iff]
  exact isGroupInvertible_digraphLaplacian hk.nonneg hk.diag_zero

/-- For irreducible jump rates `k`, `drazinIndex (backwardGenerator k) ≤ 1`. -/
theorem drazinIndex_backwardGenerator_le_one [Fintype K] [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    drazinIndex (backwardGenerator k) ≤ 1 := by
  rw [backwardGenerator_eq_neg_digraphLaplacian hk, Matrix.drazinIndex_neg]
  exact drazinIndex_digraphLaplacian_le_one hk.nonneg hk.diag_zero

/-- On any finite nonempty state space, `backwardGenerator k` for irreducible jump rates has
Drazin index equal to `1`. -/
theorem drazinIndex_backwardGenerator_eq_one [Fintype K] [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) :
    drazinIndex (backwardGenerator k) = 1 := by
  have hle := drazinIndex_backwardGenerator_le_one hk
  have hdraz := (isGroupInvertible_backwardGenerator hk).isDrazinInvertible
  have hnotUnit : ¬ IsUnit (backwardGenerator k) := fun hu ↦
    not_isUnit_digraphLaplacian k
      (by simpa [backwardGenerator_eq_neg_digraphLaplacian hk] using hu.neg)
  have hge : 1 ≤ drazinIndex (backwardGenerator k) :=
    hdraz.one_le_drazinIndex_iff_not_isUnit.mpr hnotUnit
  exact le_antisymm hle hge

/-- Unique group-inverse characterization of `drazinInverse (backwardGenerator k)`. -/
theorem eq_drazinInverse_backwardGenerator_iff [Fintype K] [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (X : Matrix K K ℝ) :
    X = drazinInverse (backwardGenerator k) ↔
      backwardGenerator k * X * backwardGenerator k = backwardGenerator k ∧
        X * backwardGenerator k * X = X ∧
        backwardGenerator k * X = X * backwardGenerator k := by
  refine ⟨fun hX ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ Matrix.eq_drazinInverse_of_group_inverse h1 h2 h3⟩
  rw [hX]
  exact Matrix.isDrazinInverseOf_one_iff_mul_and_comm.mp
    (Matrix.IsGroupInvertible.isDrazinInverseOf_drazinInverse
      (isGroupInvertible_backwardGenerator hk))

/-- Sign relation `L^# = -ℒ^#` between the group inverses of `backwardGenerator k` and
`digraphLaplacian k`. -/
theorem drazinInverse_backwardGenerator_eq_neg [Fintype K] [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    drazinInverse (backwardGenerator k) = -drazinInverse (digraphLaplacian k) := by
  rw [backwardGenerator_eq_neg_digraphLaplacian hk, Matrix.drazinInverse_neg]

/-- Invertibility of `1 + α • digraphLaplacian w` for `0 < α` and nonnegative loopless weights. -/
theorem isUnit_one_add_smul_digraphLaplacian [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw_nonneg : ∀ x y : V, 0 ≤ w x y) (hw_diag : ∀ x : V, w x x = 0) {α : ℝ} (hα : 0 < α) :
    IsUnit ((1 : Matrix V V ℝ) + α • digraphLaplacian w) := by
  rw [digraphLaplacian_eq_outLaplacianMatrix_rateDigraph hw_nonneg hw_diag]
  exact (rateDigraph w).isUnit_one_add_smul_outLaplacianMatrix hα.le (arcWeight_nonneg w)

/-- Directed Matrix-Forest Theorem for the resolvent `(1 + α • digraphLaplacian w)⁻¹` (`0 < α`). -/
theorem inv_one_add_smul_digraphLaplacian_apply [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw_nonneg : ∀ x y : V, 0 ≤ w x y) (hw_diag : ∀ x : V, w x x = 0) {α : ℝ} (hα : 0 < α)
    (x y : V) :
    ((1 : Matrix V V ℝ) + α • digraphLaplacian w)⁻¹ x y =
      (∑ m ∈ Finset.range (Fintype.card V - (rateDigraph w).inForestDim + 1),
          α ^ m * (rateDigraph w).rootedInForestWeightSum (arcWeight w) m x y) /
        (∑ m ∈ Finset.range (Fintype.card V - (rateDigraph w).inForestDim + 1),
          α ^ m * (rateDigraph w).inForestWeightSum (arcWeight w) m) := by
  rw [digraphLaplacian_eq_outLaplacianMatrix_rateDigraph hw_nonneg hw_diag]
  exact (rateDigraph w).inv_one_add_smul_outLaplacianMatrix_apply hα.le (arcWeight_nonneg w) x y

/-- Strongly connected (`inForestDim = 1`) specialization of the Matrix-Forest resolvent formula,
splitting off the top-degree (`m = |K| - 1`) spanning-tree term `α ^ (|K| - 1) * w(y)`. -/
theorem inv_one_add_smul_digraphLaplacian_apply_irreducible [Fintype K] [Nonempty K]
    [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {α : ℝ} (hα : 0 < α)
    (x y : K) :
    ((1 : Matrix K K ℝ) + α • digraphLaplacian k)⁻¹ x y =
      (∑ m ∈ Finset.range (Fintype.card K - 1),
          α ^ m * (rateDigraph k).rootedInForestWeightSum (arcWeight k) m x y) /
        (∑ m ∈ Finset.range (Fintype.card K),
          α ^ m * (rateDigraph k).inForestWeightSum (arcWeight k) m) +
      (α ^ (Fintype.card K - 1) * vertexTreeWeight k y) /
        (∑ m ∈ Finset.range (Fintype.card K),
          α ^ m * (rateDigraph k).inForestWeightSum (arcWeight k) m) := by
  have hcard : Fintype.card K - 1 + 1 = Fintype.card K := Nat.sub_add_cancel Fintype.card_pos
  rw [inv_one_add_smul_digraphLaplacian_apply hk.nonneg hk.diag_zero hα x y,
    inForestDim_rateDigraph_eq_one hk, hcard]
  conv_lhs => rw [← hcard, Finset.sum_range_succ, hcard]
  rw [(rateDigraph k).rootedInForestWeightSum_sub_one_eq_arborescenceWeightSum,
    ← vertexTreeWeight_apply, add_div]

/-- General integer-indexed Chebotarev–Agaev forest representation of
`drazinInverse (digraphLaplacian w)`, valid for arbitrary forest dimension (including edgeless
graphs where `(rateDigraph w).inForestDim = Fintype.card V`). -/
theorem drazinInverse_digraphLaplacian_apply_int [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw_nonneg : ∀ x y : V, 0 ≤ w x y) (hw_diag : ∀ x : V, w x x = 0) (x y : V) :
    drazinInverse (digraphLaplacian w) x y =
      (1 / (rateDigraph w).inForestWeightSum (arcWeight w)
          (Fintype.card V - (rateDigraph w).inForestDim)) *
        ((rateDigraph w).rootedInForestWeightSumInt (arcWeight w)
            ((Fintype.card V : ℤ) - (rateDigraph w).inForestDim - 1) x y -
          (rateDigraph w).inForestWeightSumInt (arcWeight w)
              ((Fintype.card V : ℤ) - (rateDigraph w).inForestDim - 1) *
            ((rateDigraph w).rootedInForestWeightSum (arcWeight w)
                (Fintype.card V - (rateDigraph w).inForestDim) x y /
              (rateDigraph w).inForestWeightSum (arcWeight w)
                (Fintype.card V - (rateDigraph w).inForestDim))) := by
  rw [digraphLaplacian_eq_outLaplacianMatrix_rateDigraph hw_nonneg hw_diag]
  exact (rateDigraph w).drazinInverse_outLaplacianMatrix_apply_int (arcWeight_pos w) x y

/-- Natural-number-indexed Chebotarev–Agaev forest representation of
`drazinInverse (digraphLaplacian w)` when `(rateDigraph w).inForestDim < Fintype.card V`. -/
theorem drazinInverse_digraphLaplacian_apply [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw_nonneg : ∀ x y : V, 0 ≤ w x y) (hw_diag : ∀ x : V, w x x = 0)
    (hdim : (rateDigraph w).inForestDim < Fintype.card V) (x y : V) :
    drazinInverse (digraphLaplacian w) x y =
      (1 / (rateDigraph w).inForestWeightSum (arcWeight w)
          (Fintype.card V - (rateDigraph w).inForestDim)) *
        ((rateDigraph w).rootedInForestWeightSum (arcWeight w)
            (Fintype.card V - (rateDigraph w).inForestDim - 1) x y -
          (rateDigraph w).inForestWeightSum (arcWeight w)
              (Fintype.card V - (rateDigraph w).inForestDim - 1) *
            ((rateDigraph w).rootedInForestWeightSum (arcWeight w)
                (Fintype.card V - (rateDigraph w).inForestDim) x y /
              (rateDigraph w).inForestWeightSum (arcWeight w)
                (Fintype.card V - (rateDigraph w).inForestDim))) := by
  rw [digraphLaplacian_eq_outLaplacianMatrix_rateDigraph hw_nonneg hw_diag]
  exact (rateDigraph w).drazinInverse_outLaplacianMatrix_apply (arcWeight_pos w) hdim x y

/-- Strongly connected specialization of the Laplacian group inverse: for irreducible jump rates
`k`, `ℒ^#_{x, y} = (1 / W) * (w(x → y) - W_2 * ρ^s(y))` for all `x, y : K`. -/
theorem drazinInverse_digraphLaplacian_apply_irreducible [Fintype K] [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (x y : K) :
    drazinInverse (digraphLaplacian k) x y =
      (1 / totalTreeWeight k) *
        (twoTreeRootedWeight k x y - totalTwoTreeWeight k * stationaryDist k y) := by
  rcases lt_or_ge (Fintype.card K) 2 with hK | hK
  · have hsub : Subsingleton K := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hL0 : digraphLaplacian k = 0 := by
      ext u v
      have huv : u = v := hsub.elim u v
      subst huv
      rw [digraphLaplacian_apply_diag hk.diag_zero, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun z _ ↦ hsub.elim u z ▸ hk.diag_zero u
    rw [hL0, drazinInverse_zero, Matrix.zero_apply,
      twoTreeRootedWeight_eq_zero_of_card_lt_two hK x y,
      totalTwoTreeWeight_eq_zero_of_card_lt_two hK]
    ring
  · rw [digraphLaplacian_eq_outLaplacianMatrix_rateDigraph hk.nonneg hk.diag_zero,
      (rateDigraph k).drazinInverse_outLaplacianMatrix_apply_of_inForestDim_eq_one
        (arcWeight_pos k) hK (inForestDim_rateDigraph_eq_one hk) x y]
    have hW : ∑ r : K, (rateDigraph k).arborescenceWeightSum (arcWeight k) r =
        totalTreeWeight k := by
      simp_rw [← vertexTreeWeight_apply, ← totalTreeWeight_def]
    rw [hW, ← twoTreeRootedWeight_eq_rootedInForestWeightSum_of_two_le hK x y,
      ← totalTwoTreeWeight_eq_inForestWeightSum_of_two_le hK, ← vertexTreeWeight_apply,
      ← stationaryDist_eq_vertexTreeWeight_div hk y]

/-- Graphical representation of the group inverse of the backward Markov generator:
`L^#_{x, y} = -(w(x → y) / W) + ρ^s(y) * (W_2 / W)`. -/
theorem drazinInverse_backwardGenerator_apply [Fintype K] [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (x y : K) :
    drazinInverse (backwardGenerator k) x y =
      -(twoTreeRootedWeight k x y / totalTreeWeight k) +
        stationaryDist k y * (totalTwoTreeWeight k / totalTreeWeight k) := by
  rw [drazinInverse_backwardGenerator_eq_neg hk, Matrix.neg_apply,
    drazinInverse_digraphLaplacian_apply_irreducible hk x y]
  ring

end ResolventAndGroupInverse

/-! ### 3. Resolvent limit and group-inverse proof of the centered Poisson quasipotential -/

section ResolventAndGroupInverseQuasipotential

variable {K : Type*}

/-- Resolvent sign identity `1 - α • backwardGenerator k = 1 + α • digraphLaplacian k`. -/
theorem one_sub_smul_backwardGenerator_eq [Fintype K] [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (α : ℝ) :
    (1 : Matrix K K ℝ) - α • backwardGenerator k = 1 + α • digraphLaplacian k := by
  rw [backwardGenerator_eq_neg_digraphLaplacian hk, smul_neg, sub_neg_eq_add]

/-- For irreducible jump rates `k` and `0 < α`, `1 - α • backwardGenerator k` is invertible. -/
theorem isUnit_one_sub_smul_backwardGenerator [Fintype K] [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {α : ℝ} (hα : 0 < α) :
    IsUnit ((1 : Matrix K K ℝ) - α • backwardGenerator k) := by
  rw [one_sub_smul_backwardGenerator_eq hk]
  exact isUnit_one_add_smul_digraphLaplacian hk.nonneg hk.diag_zero hα

private lemma sum_vertexTreeWeight_mul_eq_zero_of_isCentered [Fintype K] [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) :
    ∑ y : K, vertexTreeWeight k y * f y = 0 := by
  have hW_ne : totalTreeWeight k ≠ 0 := totalTreeWeight_ne_zero hk
  have hterm : ∀ y : K, vertexTreeWeight k y * f y =
      totalTreeWeight k * (f y * stationaryDist k y) := fun y ↦ by
    rw [stationaryDist_eq_vertexTreeWeight_div hk y]
    field_simp [hW_ne]
  simp_rw [hterm, ← Finset.mul_sum, ← stationaryMean_apply, hf.stationaryMean_eq_zero, mul_zero]

/-- For centered `f` and `0 < α`, Kirchhoff's formula cancels the `m = |K| - 1` spanning-tree
term in `∑ y, (α • (1 - α • L)⁻¹) x y * f y`, leaving the rational forest sum over
`m ∈ Finset.range (Fintype.card K - 1)`. -/
theorem resolvent_quasipotential_eq_forest_sum [Fintype K] [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f)
    {α : ℝ} (hα : 0 < α) (x : K) :
    ∑ y : K, (α • ((1 : Matrix K K ℝ) - α • backwardGenerator k)⁻¹) x y * f y =
      ∑ y : K,
        ((∑ m ∈ Finset.range (Fintype.card K - 1),
            α ^ (m + 1) * (rateDigraph k).rootedInForestWeightSum (arcWeight k) m x y) /
          (∑ m ∈ Finset.range (Fintype.card K),
            α ^ m * (rateDigraph k).inForestWeightSum (arcWeight k) m)) * f y := by
  set G := rateDigraph k; set wt := arcWeight k
  set D : ℝ := ∑ m ∈ Finset.range (Fintype.card K), α ^ m * G.inForestWeightSum wt m
  have hrew : ∀ y : K,
      (α • ((1 : Matrix K K ℝ) - α • backwardGenerator k)⁻¹) x y * f y =
        ((∑ m ∈ Finset.range (Fintype.card K - 1),
            α ^ (m + 1) * G.rootedInForestWeightSum wt m x y) / D) * f y +
          (α ^ Fintype.card K / D) * (vertexTreeWeight k y * f y) := by
    intro y
    rw [one_sub_smul_backwardGenerator_eq hk, Matrix.smul_apply, smul_eq_mul,
      inv_one_add_smul_digraphLaplacian_apply_irreducible hk hα x y]
    change (α * ((∑ m ∈ Finset.range (Fintype.card K - 1),
        α ^ m * G.rootedInForestWeightSum wt m x y) / D +
      (α ^ (Fintype.card K - 1) * vertexTreeWeight k y) / D)) * f y = _
    have hpow : α * α ^ (Fintype.card K - 1) = α ^ Fintype.card K := by
      rw [← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
    have hsum_α : α * ∑ m ∈ Finset.range (Fintype.card K - 1),
          α ^ m * G.rootedInForestWeightSum wt m x y =
        ∑ m ∈ Finset.range (Fintype.card K - 1),
          α ^ (m + 1) * G.rootedInForestWeightSum wt m x y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [← mul_assoc, ← pow_succ']
    rw [mul_add, mul_div_assoc', mul_div_assoc', hsum_α, ← mul_assoc α, hpow]; ring
  simp_rw [hrew]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_vertexTreeWeight_mul_eq_zero_of_isCentered hk hf, mul_zero, add_zero]

/-- Spectral projector entry `(1 - L * L^#)_{x, y} = stationaryDist k y` onto the kernel of
`backwardGenerator k`. -/
theorem one_sub_backwardGenerator_mul_drazinInverse_apply [Fintype K] [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (x y : K) :
    ((1 : Matrix K K ℝ) - backwardGenerator k * drazinInverse (backwardGenerator k)) x y =
      stationaryDist k y := by
  have hprod : backwardGenerator k * drazinInverse (backwardGenerator k) =
      (rateDigraph k).outLaplacianMatrix (arcWeight k) *
        drazinInverse ((rateDigraph k).outLaplacianMatrix (arcWeight k)) := by
    rw [backwardGenerator_eq_neg_outLaplacianMatrix hk, Matrix.drazinInverse_neg, neg_mul_neg]
  rw [hprod,
    (rateDigraph k).one_sub_outLaplacianMatrix_mul_drazinInverse_apply_of_inForestDim_eq_one
      (arcWeight_pos k) (inForestDim_rateDigraph_eq_one hk) x y]
  have hW : ∑ r : K, (rateDigraph k).arborescenceWeightSum (arcWeight k) r = totalTreeWeight k := by
    simp_rw [← vertexTreeWeight_apply, ← totalTreeWeight_def]
  rw [hW, ← vertexTreeWeight_apply, ← stationaryDist_eq_vertexTreeWeight_div hk y]

/-- Action of `-drazinInverse (backwardGenerator k)` on an arbitrary observable `f : K → ℝ` in
terms of `graphicalQuasipotential k f` and `stationaryMean k f`. -/
theorem neg_drazinInverse_backwardGenerator_mulVec_apply [Fintype K] [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (x : K) :
    (-(drazinInverse (backwardGenerator k) *ᵥ f)) x =
      graphicalQuasipotential k f x -
        (totalTwoTreeWeight k / totalTreeWeight k) * stationaryMean k f := by
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, graphicalQuasipotential_apply,
    stationaryMean_apply, Finset.mul_sum]
  simp_rw [drazinInverse_backwardGenerator_apply hk]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Group-inverse Poisson solution identity: for centered `f`, `-(L^# *ᵥ f)` coincides with
`graphicalQuasipotential k f`. -/
theorem neg_drazinInverse_backwardGenerator_mulVec_eq_graphicalQuasipotential
    [Fintype K] [Nonempty K] [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {f : K → ℝ} (hf : IsCentered k f) :
    -(drazinInverse (backwardGenerator k) *ᵥ f) = graphicalQuasipotential k f := by
  ext x
  rw [neg_drazinInverse_backwardGenerator_mulVec_apply hk f x, hf.stationaryMean_eq_zero,
    mul_zero, sub_zero]

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {c : ι → ℝ}
    (hg : ∀ i ∈ s, Filter.Tendsto (g i) Filter.atTop (nhds (c i))) :
    Filter.Tendsto (fun α : ℝ ↦ ∑ i ∈ s, g i α) Filter.atTop (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Resolvent limit derivation of the graphical quasipotential: for centered `f`,
`∑ y, (α • (1 - α • L)⁻¹) x y * f y → graphicalQuasipotential k f x` as `α → +∞`. -/
theorem tendsto_resolvent_quasipotential [Fintype K] [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x : K) :
    Filter.Tendsto
      (fun α : ℝ ↦ ∑ y : K, (α • ((1 : Matrix K K ℝ) - α • backwardGenerator k)⁻¹) x y * f y)
      Filter.atTop (nhds (graphicalQuasipotential k f x)) := by
  set G := rateDigraph k; set wt := arcWeight k
  let P₀ : Matrix K K ℝ := 1 - G.outLaplacianMatrix wt * drazinInverse (G.outLaplacianMatrix wt)
  have hP0 : ∀ y : K, P₀ x y = stationaryDist k y := fun y ↦ by
    have hprod : G.outLaplacianMatrix wt * drazinInverse (G.outLaplacianMatrix wt) =
        backwardGenerator k * drazinInverse (backwardGenerator k) := by
      rw [backwardGenerator_eq_neg_outLaplacianMatrix hk, Matrix.drazinInverse_neg, neg_mul_neg]
    dsimp only [P₀]; rw [hprod, one_sub_backwardGenerator_mul_drazinInverse_apply hk x y]
  have hP0_sum : ∀ α : ℝ, ∑ y : K, α * P₀ x y * f y = 0 := fun α ↦ by
    simp_rw [hP0]
    have hpull : ∑ y : K, α * stationaryDist k y * f y = α * stationaryMean k f := by
      rw [stationaryMean_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hpull, hf.stationaryMean_eq_zero, mul_zero]
  have hlim_sum : Filter.Tendsto
      (fun α : ℝ ↦ ∑ y : K, α * ((1 + α • G.outLaplacianMatrix wt)⁻¹ x y - P₀ x y) * f y)
      Filter.atTop (nhds (∑ y : K, drazinInverse (G.outLaplacianMatrix wt) x y * f y)) :=
    tendsto_sum_finset Finset.univ fun y _ ↦
      (G.tendsto_smul_inv_one_add_smul_outLaplacianMatrix_sub_atTop (arcWeight_nonneg k) x y).mul
        (tendsto_const_nhds (x := f y))
  have htarget : ∑ y : K, drazinInverse (G.outLaplacianMatrix wt) x y * f y =
      graphicalQuasipotential k f x := by
    rw [← neg_drazinInverse_backwardGenerator_mulVec_eq_graphicalQuasipotential hk hf]
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct,
      backwardGenerator_eq_neg_outLaplacianMatrix hk, Matrix.drazinInverse_neg, Matrix.neg_apply,
      neg_mul, Finset.sum_neg_distrib, neg_neg, G, wt]
  rw [← htarget]
  refine hlim_sum.congr fun α ↦ ?_
  have hsub : ∀ y : K,
      α * ((1 + α • G.outLaplacianMatrix wt)⁻¹ x y - P₀ x y) * f y =
        (α • ((1 : Matrix K K ℝ) - α • backwardGenerator k)⁻¹) x y * f y - α * P₀ x y * f y := by
    intro y
    rw [one_sub_smul_backwardGenerator_eq hk,
      digraphLaplacian_eq_outLaplacianMatrix_rateDigraph hk.nonneg hk.diag_zero,
      Matrix.smul_apply, smul_eq_mul]; ring
  simp_rw [hsub]; rw [Finset.sum_sub_distrib, hP0_sum α, sub_zero]

/-- Stationary left-kernel invariance `ρ^s ᵥ* L^# = 0` proved directly from group-inverse algebra
(`L^# * L * L^# = L^#` and `L * L^# = L^# * L`). -/
theorem stationaryDist_vecMul_drazinInverse_backwardGenerator [Fintype K] [Nonempty K]
    [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) :
    stationaryDist k ᵥ* drazinInverse (backwardGenerator k) = 0 := by
  let L := backwardGenerator k; let X := drazinInverse L
  rcases (eq_drazinInverse_backwardGenerator_iff hk X).mp rfl with ⟨_, hXLX, hcomm⟩
  have hfactor : X = L * (X * X) := by rw [← Matrix.mul_assoc, hcomm, hXLX]
  calc stationaryDist k ᵥ* X
      = stationaryDist k ᵥ* (L * (X * X)) := by conv_lhs => rw [hfactor]
    _ = (stationaryDist k ᵥ* L) ᵥ* (X * X) := (Matrix.vecMul_vecMul _ _ _).symm
    _ = 0 := by rw [stationaryDist_vecMul_backwardGenerator hk, Matrix.zero_vecMul]

/-- Direct group-inverse proof that `-(L^# *ᵥ f)` is centered for every observable `f : K → ℝ`. -/
theorem isCentered_neg_drazinInverse_backwardGenerator_mulVec [Fintype K] [Nonempty K]
    [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (f : K → ℝ) :
    IsCentered k (-(drazinInverse (backwardGenerator k) *ᵥ f)) := by
  rw [isCentered_iff, stationaryMean_neg, stationaryMean_apply]
  have hdot : ∑ x : K, (drazinInverse (backwardGenerator k) *ᵥ f) x * stationaryDist k x =
      (stationaryDist k ᵥ* drazinInverse (backwardGenerator k)) ⬝ᵥ f := by
    change (drazinInverse (backwardGenerator k) *ᵥ f) ⬝ᵥ stationaryDist k = _
    rw [dotProduct_comm, Matrix.dotProduct_mulVec]
  rw [hdot, stationaryDist_vecMul_drazinInverse_backwardGenerator hk, zero_dotProduct, neg_zero]

/-- Direct group-inverse proof that `V = -(L^# *ᵥ f)` solves `L *ᵥ V + f = 0` whenever `f` is
centered (`1 - L * L^# = 1 ⊗ ρ^s`). -/
theorem backwardGenerator_mulVec_neg_drazinInverse_add_eq_zero [Fintype K] [Nonempty K]
    [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f : K → ℝ}
    (hf : IsCentered k f) :
    backwardGenerator k *ᵥ (-(drazinInverse (backwardGenerator k) *ᵥ f)) + f = 0 := by
  let L := backwardGenerator k
  have hproj : ((1 : Matrix K K ℝ) - L * drazinInverse L) *ᵥ f = 0 := by
    ext x
    simp only [Matrix.mulVec, dotProduct, L,
      one_sub_backwardGenerator_mul_drazinInverse_apply hk x, Pi.zero_apply]
    simpa only [stationaryMean_apply, mul_comm] using hf.stationaryMean_eq_zero
  calc L *ᵥ (-(drazinInverse L *ᵥ f)) + f
      = -((L * drazinInverse L) *ᵥ f) + (1 : Matrix K K ℝ) *ᵥ f := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.one_mulVec]
    _ = ((1 : Matrix K K ℝ) - L * drazinInverse L) *ᵥ f := by
        rw [Matrix.sub_mulVec, sub_eq_neg_add]
    _ = 0 := hproj

end ResolventAndGroupInverseQuasipotential

/-! ### 4. Group-inverse matrix representation of mean first-passage times -/

section GroupInverseFirstPassage

variable {K : Type*}

/-- All-ones matrix `𝟙` on `K` with every entry equal to `1`. -/
def onesMatrix (K : Type*) : Matrix K K ℝ := Matrix.of (fun _ _ ↦ 1)
/-- Unapplied definitional expansion of `onesMatrix`. -/
theorem onesMatrix_def (K : Type*) : onesMatrix K = Matrix.of (fun _ _ ↦ 1) := by rfl
/-- Entrywise evaluation `onesMatrix K x y = 1`. -/
@[simp, grind =] theorem onesMatrix_apply (K : Type*) (x y : K) : onesMatrix K x y = 1 := by rfl

/-- Diagonal matrix `D` with diagonal entries `D_{x, x} = 1 / stationaryDist k x`. -/
noncomputable def invStationaryDiag [Fintype K] [Nonempty K] [DecidableEq K] (k : K → K → ℝ) :
    Matrix K K ℝ := Matrix.diagonal (fun x ↦ 1 / stationaryDist k x)
/-- Unapplied definitional expansion of `invStationaryDiag`. -/
theorem invStationaryDiag_def [Fintype K] [Nonempty K] [DecidableEq K] (k : K → K → ℝ) :
    invStationaryDiag k = Matrix.diagonal (fun x ↦ 1 / stationaryDist k x) := by rfl
/-- Entrywise evaluation of `invStationaryDiag`. -/
@[simp, grind =] theorem invStationaryDiag_apply [Fintype K] [Nonempty K] [DecidableEq K]
    (k : K → K → ℝ) (x y : K) :
    invStationaryDiag k x y = if x = y then 1 / stationaryDist k x else 0 :=
  Matrix.diagonal_apply _ x y
/-- Diagonal evaluation `invStationaryDiag k x x = 1 / stationaryDist k x`. -/
theorem invStationaryDiag_apply_self [Fintype K] [Nonempty K] [DecidableEq K] (k : K → K → ℝ)
    (x : K) : invStationaryDiag k x x = 1 / stationaryDist k x := Matrix.diagonal_apply_eq _ x
/-- Off-diagonal vanishing `invStationaryDiag k x y = 0` (`x ≠ y`). -/
theorem invStationaryDiag_apply_of_ne [Fintype K] [Nonempty K] [DecidableEq K] (k : K → K → ℝ)
    {x y : K} (hxy : x ≠ y) : invStationaryDiag k x y = 0 := Matrix.diagonal_apply_ne _ hxy

/-- Diagonal part `M_{dg}` obtained from `M : Matrix K K ℝ` by zeroing all off-diagonal entries. -/
def matrixDiagPart [DecidableEq K] (M : Matrix K K ℝ) : Matrix K K ℝ :=
  Matrix.diagonal (fun x ↦ M x x)
/-- Unapplied definitional expansion of `matrixDiagPart`. -/
theorem matrixDiagPart_def [DecidableEq K] (M : Matrix K K ℝ) :
    matrixDiagPart M = Matrix.diagonal (fun x ↦ M x x) := by rfl
/-- Entrywise evaluation of `matrixDiagPart`. -/
@[simp, grind =] theorem matrixDiagPart_apply [DecidableEq K] (M : Matrix K K ℝ) (x y : K) :
    matrixDiagPart M x y = if x = y then M x x else 0 := Matrix.diagonal_apply _ x y
/-- Diagonal evaluation `matrixDiagPart M x x = M x x`. -/
theorem matrixDiagPart_apply_self [DecidableEq K] (M : Matrix K K ℝ) (x : K) :
    matrixDiagPart M x x = M x x := Matrix.diagonal_apply_eq _ x
/-- Off-diagonal vanishing `matrixDiagPart M x y = 0` (`x ≠ y`). -/
theorem matrixDiagPart_apply_of_ne [DecidableEq K] (M : Matrix K K ℝ) {x y : K} (hxy : x ≠ y) :
    matrixDiagPart M x y = 0 := Matrix.diagonal_apply_ne _ hxy
/-- Entrywise evaluation `(𝟙 * M_{dg})_{x, z} = M_{z, z}`. -/
@[simp, grind =] theorem onesMatrix_mul_matrixDiagPart_apply [Fintype K] [DecidableEq K]
    (M : Matrix K K ℝ) (x z : K) : (onesMatrix K * matrixDiagPart M) x z = M z z := by
  simp [Matrix.mul_apply]

/-- Group-inverse mean first-passage time matrix `τ = (L^# - 𝟙 L^#_{dg}) D`. -/
noncomputable def groupInverseFirstPassageMatrix [Fintype K] [Nonempty K] [DecidableEq K]
    (k : K → K → ℝ) : Matrix K K ℝ :=
  (drazinInverse (backwardGenerator k) -
    onesMatrix K * matrixDiagPart (drazinInverse (backwardGenerator k))) * invStationaryDiag k
/-- Unapplied definitional expansion of `groupInverseFirstPassageMatrix`. -/
theorem groupInverseFirstPassageMatrix_def [Fintype K] [Nonempty K] [DecidableEq K]
    (k : K → K → ℝ) :
    groupInverseFirstPassageMatrix k =
      (drazinInverse (backwardGenerator k) -
        onesMatrix K * matrixDiagPart (drazinInverse (backwardGenerator k))) *
        invStationaryDiag k := by rfl
/-- Entrywise evaluation `τ_{x, z} = (L^#_{x, z} - L^#_{z, z}) / stationaryDist k z`. -/
theorem groupInverseFirstPassageMatrix_apply [Fintype K] [Nonempty K] [DecidableEq K]
    (k : K → K → ℝ) (x z : K) :
    groupInverseFirstPassageMatrix k x z =
      (drazinInverse (backwardGenerator k) x z - drazinInverse (backwardGenerator k) z z) /
        stationaryDist k z := by
  rw [groupInverseFirstPassageMatrix_def, invStationaryDiag_def, Matrix.mul_diagonal,
    Matrix.sub_apply, onesMatrix_mul_matrixDiagPart_apply, mul_one_div]
/-- Diagonal vanishing `groupInverseFirstPassageMatrix k z z = 0`. -/
@[simp, grind =] theorem groupInverseFirstPassageMatrix_self [Fintype K] [Nonempty K]
    [DecidableEq K] (k : K → K → ℝ) (z : K) :
    groupInverseFirstPassageMatrix k z z = 0 := by
  rw [groupInverseFirstPassageMatrix_apply, sub_self, zero_div]

/-- Right-annihilation of the all-ones matrix by `backwardGenerator k`: `L * 𝟙 = 0`. -/
theorem backwardGenerator_mul_onesMatrix [Fintype K] (k : K → K → ℝ) :
    backwardGenerator k * onesMatrix K = 0 := by
  ext x z
  simpa [Matrix.mul_apply] using sum_backwardGenerator_row k x

/-- Cancellation of the `𝟙 L^#_{dg}` column shift under left multiplication by `L`:
`L * (L^# - 𝟙 L^#_{dg}) * D = L * L^# * D`. -/
theorem backwardGenerator_mul_groupInverseFirstPassageMatrix [Fintype K] [Nonempty K]
    [DecidableEq K] (k : K → K → ℝ) :
    backwardGenerator k * groupInverseFirstPassageMatrix k =
      backwardGenerator k * drazinInverse (backwardGenerator k) * invStationaryDiag k := by
  rw [groupInverseFirstPassageMatrix_def, ← Matrix.mul_assoc, Matrix.mul_sub,
    ← Matrix.mul_assoc (backwardGenerator k) (onesMatrix K), backwardGenerator_mul_onesMatrix k,
    Matrix.zero_mul, sub_zero]

/-- Jump-rate expansion `(L L^# D)_{x, z} = (1 / ρ^s(z)) ∑ y, k(x, y) (L^#_{y, z} - L^#_{x, z})`. -/
theorem backwardGenerator_mul_drazinInverse_mul_invStationaryDiag_eq_sum
    [Fintype K] [Nonempty K] [DecidableEq K] (k : K → K → ℝ) (x z : K) :
    (backwardGenerator k * drazinInverse (backwardGenerator k) * invStationaryDiag k) x z =
      (1 / stationaryDist k z) *
        ∑ y : K, k x y *
          (drazinInverse (backwardGenerator k) y z -
            drazinInverse (backwardGenerator k) x z) := by
  have hcol : (backwardGenerator k * drazinInverse (backwardGenerator k)) x z =
      applyGenerator k (fun y ↦ drazinInverse (backwardGenerator k) y z) x := by
    rw [← backwardGenerator_mulVec_apply]
    rfl
  rw [invStationaryDiag_def, Matrix.mul_diagonal, hcol, applyGenerator_apply, mul_comm]

/-- Graphical two-tree expansion `(L L^# D)_{x, z} = -(1 / w(z)) ∑ y, k(x, y) (w(y → z) - w(x → z))`
obtained by substituting the group-inverse formula and Kirchhoff's stationary distribution. -/
theorem backwardGenerator_mul_drazinInverse_mul_invStationaryDiag_eq_tree_sum
    [Fintype K] [Nonempty K] [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (x z : K) :
    (backwardGenerator k * drazinInverse (backwardGenerator k) * invStationaryDiag k) x z =
      -(1 / vertexTreeWeight k z) *
        ∑ y : K, k x y * (twoTreeRootedWeight k y z - twoTreeRootedWeight k x z) := by
  have hW_ne : totalTreeWeight k ≠ 0 := totalTreeWeight_ne_zero hk
  have hwz_ne : vertexTreeWeight k z ≠ 0 := (vertexTreeWeight_pos hk z).ne'
  rw [backwardGenerator_mul_drazinInverse_mul_invStationaryDiag_eq_sum]
  have hdiff : ∀ y : K,
      drazinInverse (backwardGenerator k) y z - drazinInverse (backwardGenerator k) x z =
        -(twoTreeRootedWeight k y z - twoTreeRootedWeight k x z) / totalTreeWeight k := fun y ↦ by
    rw [drazinInverse_backwardGenerator_apply hk y z,
      drazinInverse_backwardGenerator_apply hk x z]
    ring
  simp_rw [hdiff]
  have hsum : ∑ y : K, k x y *
        (-(twoTreeRootedWeight k y z - twoTreeRootedWeight k x z) / totalTreeWeight k) =
      -(1 / totalTreeWeight k) *
        ∑ y : K, k x y * (twoTreeRootedWeight k y z - twoTreeRootedWeight k x z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, stationaryDist_eq_vertexTreeWeight_div hk z, ← mul_assoc]
  congr 1
  field_simp [hW_ne, hwz_ne]

/-- Off-diagonal combinatorial evaluation `(L L^# D)_{x, z} = -1` for `x ≠ z`, proved via the
two-tree split identity `w(y → z) - w(x → z) = w(ℱ^{x, y → z}) - w(ℱ^{y, x → z})` and edge-swap /
tree-gluing sum `∑ y, k(x, y) (w(ℱ^{x, y → z}) - w(ℱ^{y, x → z})) = w(z)`. -/
theorem backwardGenerator_mul_drazinInverse_mul_invStationaryDiag_of_ne
    [Fintype K] [Nonempty K] [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {x z : K} (hxz : x ≠ z) :
    (backwardGenerator k * drazinInverse (backwardGenerator k) * invStationaryDiag k) x z =
      -1 := by
  have hwz_ne : vertexTreeWeight k z ≠ 0 := (vertexTreeWeight_pos hk z).ne'
  rw [backwardGenerator_mul_drazinInverse_mul_invStationaryDiag_eq_tree_sum hk x z]
  simp_rw [twoTreeRootedWeight_sub_eq_twoTreeSplitWeight_sub]
  rw [sum_rate_mul_twoTreeSplitWeight_sub_of_ne hk hxz]
  field_simp [hwz_ne]

/-- Off-diagonal evaluation `(backwardGenerator k * groupInverseFirstPassageMatrix k) x z = -1`
for distinct states `x ≠ z`. -/
theorem backwardGenerator_mul_groupInverseFirstPassageMatrix_of_ne
    [Fintype K] [Nonempty K] [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {x z : K} (hxz : x ≠ z) :
    (backwardGenerator k * groupInverseFirstPassageMatrix k) x z = -1 := by
  rw [backwardGenerator_mul_groupInverseFirstPassageMatrix,
    backwardGenerator_mul_drazinInverse_mul_invStationaryDiag_of_ne hk hxz]

/-- Matrix mean first-passage Poisson equation `(L τ)_{x, z} + 1 = 0` for `x ≠ z` solved by
`τ = groupInverseFirstPassageMatrix k`. -/
theorem backwardGenerator_mul_groupInverseFirstPassageMatrix_add_one_of_ne
    [Fintype K] [Nonempty K] [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {x z : K} (hxz : x ≠ z) :
    (backwardGenerator k * groupInverseFirstPassageMatrix k) x z + 1 = 0 := by
  rw [backwardGenerator_mul_groupInverseFirstPassageMatrix_of_ne hk hxz, neg_add_cancel]

/-- Column-difference identity `L^#_{x, z} - L^#_{z, z} = w(x, z) / W` for the group inverse of
the backward generator. -/
theorem drazinInverse_backwardGenerator_sub_diag_apply [Fintype K] [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (x z : K) :
    drazinInverse (backwardGenerator k) x z - drazinInverse (backwardGenerator k) z z =
      twoTreeSeparatedWeight k x z / totalTreeWeight k := by
  rw [drazinInverse_backwardGenerator_apply hk x z, drazinInverse_backwardGenerator_apply hk z z]
  have hcancel :
      (-(twoTreeRootedWeight k x z / totalTreeWeight k) +
          stationaryDist k z * (totalTwoTreeWeight k / totalTreeWeight k)) -
        (-(twoTreeRootedWeight k z z / totalTreeWeight k) +
          stationaryDist k z * (totalTwoTreeWeight k / totalTreeWeight k)) =
      (twoTreeRootedWeight k z z - twoTreeRootedWeight k x z) / totalTreeWeight k := by ring
  rw [hcancel, twoTreeRootedWeight_self_sub_eq_twoTreeSeparatedWeight]

/-- Direct entrywise recovery of the graphical mean first-passage formula `τ(x, z) = w(x, z) / w(z)`
(`τ(z, z) = 0`) from `groupInverseFirstPassageMatrix k = (L^# - 𝟙 L^#_{dg}) D`. -/
theorem groupInverseFirstPassageMatrix_apply_eq_graphicalFirstPassageTime
    [Fintype K] [Nonempty K] [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (x z : K) :
    groupInverseFirstPassageMatrix k x z = graphicalFirstPassageTime k x z := by
  have hW_ne : totalTreeWeight k ≠ 0 := totalTreeWeight_ne_zero hk
  rw [groupInverseFirstPassageMatrix_apply, drazinInverse_backwardGenerator_sub_diag_apply hk x z,
    stationaryDist_eq_vertexTreeWeight_div hk z, div_div_div_cancel_right₀ hW_ne,
    graphicalFirstPassageTime_eq_div]

/-- Matrix-level equality between `groupInverseFirstPassageMatrix k` and
`Matrix.of (graphicalFirstPassageTime k)`. -/
theorem groupInverseFirstPassageMatrix_eq_graphicalFirstPassageTime
    [Fintype K] [Nonempty K] [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) :
    groupInverseFirstPassageMatrix k = Matrix.of (graphicalFirstPassageTime k) :=
  Matrix.ext fun x z ↦ groupInverseFirstPassageMatrix_apply_eq_graphicalFirstPassageTime hk x z

/-- Complete uniqueness characterization of `groupInverseFirstPassageMatrix k` as the unique
matrix `τ : Matrix K K ℝ` satisfying `τ z z = 0` for all `z` and `(L τ)_{x, z} + 1 = 0` for all
`x ≠ z`. -/
theorem eq_groupInverseFirstPassageMatrix_iff [Fintype K] [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (τ : Matrix K K ℝ) :
    ((∀ z : K, τ z z = 0) ∧
      ∀ x z : K, x ≠ z → (backwardGenerator k * τ) x z + 1 = 0) ↔
      τ = groupInverseFirstPassageMatrix k := by
  refine ⟨fun ⟨hdiag, hoff⟩ ↦ ?_, fun hτ ↦ hτ ▸
    ⟨groupInverseFirstPassageMatrix_self k,
      fun _ _ hxz ↦ backwardGenerator_mul_groupInverseFirstPassageMatrix_add_one_of_ne hk hxz⟩⟩
  ext x z
  have hcol : (fun u ↦ τ u z) = fun u ↦ graphicalFirstPassageTime k u z := by
    refine (eq_graphicalFirstPassageTime_iff hk z (fun u ↦ τ u z)).mp ⟨hdiag z, fun u huz ↦ ?_⟩
    rw [← backwardGenerator_mulVec_apply]
    exact hoff u z huz
  rw [congr_fun hcol x, ← groupInverseFirstPassageMatrix_apply_eq_graphicalFirstPassageTime hk x z]

/-- Intended-domain witness verification on the non-reversible 3-state biased cycle jump rate
system `biasedCycleRatesFin3`: the digraph Laplacian is non-symmetric, the backward generator has
Drazin index `1`, `1 + digraphLaplacian` is invertible, and `groupInverseFirstPassageMatrix`
recovers the strictly positive mean first-passage times. -/
theorem appendixMatrixForest_witness_biasedCycleRatesFin3 :
    ¬ (digraphLaplacian biasedCycleRatesFin3).IsSymm ∧
      drazinIndex (backwardGenerator biasedCycleRatesFin3) = 1 ∧
      IsUnit ((1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 : ℝ) • digraphLaplacian biasedCycleRatesFin3) ∧
      groupInverseFirstPassageMatrix biasedCycleRatesFin3 0 1 =
        graphicalFirstPassageTime biasedCycleRatesFin3 0 1 ∧
      0 < groupInverseFirstPassageMatrix biasedCycleRatesFin3 0 1 := by
  have hk := isIrreducibleJumpRates_biasedCycleRatesFin3
  refine ⟨?_, drazinIndex_backwardGenerator_eq_one hk,
    isUnit_one_add_smul_digraphLaplacian hk.nonneg hk.diag_zero zero_lt_one,
    groupInverseFirstPassageMatrix_apply_eq_graphicalFirstPassageTime hk 0 1, ?_⟩
  · intro hsymm
    have h01 : digraphLaplacian biasedCycleRatesFin3 1 0 =
        digraphLaplacian biasedCycleRatesFin3 0 1 := congr_fun (congr_fun hsymm.eq 0) 1
    rw [digraphLaplacian_apply_of_ne _ (by decide),
      digraphLaplacian_apply_of_ne _ (by decide)] at h01
    norm_num [biasedCycleRatesFin3_apply] at h01
  · rw [groupInverseFirstPassageMatrix_apply_eq_graphicalFirstPassageTime hk 0 1]
    exact graphicalFirstPassageTime_pos_of_ne hk (by decide)

end GroupInverseFirstPassage

end Papers.arxiv_2310_19219
