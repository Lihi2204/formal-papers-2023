module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Santiago Grijalva,
   "Phase Retrieval via Model-Free Power Flow Jacobian Recovery", arXiv:2305.09661 (v1),
   https://arxiv.org/abs/2305.09661. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralBlockGershgorin
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2305_09661.SymmetryAndPhaseRetrieval

/-!
# Repaired Gershgorin and Block-Gershgorin Phase Retrieval Guarantees

This module formalizes the repaired Gershgorin phase-angle recovery conditions, the
block-Gershgorin full-Jacobian nonsingularity criteria, the submatrix spectral-norm bound, the
three-phase unbalanced Jacobian extension, and a joint non-vacuity witness for
`arXiv:2305.09661v1`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2305_09661.gershgorinActiveColCond`,
  `Papers.arxiv_2305_09661.gershgorinActiveRowCond`,
  `Papers.arxiv_2305_09661.gershgorinReactiveColCond`,
  `Papers.arxiv_2305_09661.gershgorinReactiveRowCond` (with `_def`, `_iff`, and `_subset`).
- `Papers.arxiv_2305_09661.phaselessDpdth_isStrictlyColDiagDominant`,
  `Papers.arxiv_2305_09661.phaselessDpdth_isStrictlyRowDiagDominant`,
  `Papers.arxiv_2305_09661.isUnit_phaselessDpdth_of_gershgorinActiveCond`,
  `Papers.arxiv_2305_09661.phaselessDqdth_isStrictlyColDiagDominant`,
  `Papers.arxiv_2305_09661.phaselessDqdth_isStrictlyRowDiagDominant`,
  `Papers.arxiv_2305_09661.isUnit_phaselessDqdth_of_gershgorinReactiveCond`.
- `Papers.arxiv_2305_09661.existsUnique_deltaTheta_active_of_gershgorin`,
  `Papers.arxiv_2305_09661.existsUnique_deltaTheta_reactive_of_gershgorin`,
  `Papers.arxiv_2305_09661.thm1_active_recovery_on_busSubset`,
  `Papers.arxiv_2305_09661.thm1_reactive_recovery_on_busSubset`,
  `Papers.arxiv_2305_09661.thm1_active_eq_reactive_recovery_on_busSubset`.
- `Papers.arxiv_2305_09661.HasFullRankDiagonalBlocks`,
  `Papers.arxiv_2305_09661.hasFullRankDiagonalBlocks_iff_isUnit`,
  `Papers.arxiv_2305_09661.l2_opNorm_transpose_inv_mul_transpose`,
  `Papers.arxiv_2305_09661.isUnit_phaselessJacobian_of_blockGershgorin_of_prod`,
  `Papers.arxiv_2305_09661.isUnit_phaselessJacobian_of_blockGershgorin`,
  `Papers.arxiv_2305_09661.thm2_jacobian_nonsingular_and_unique_recovery`.
- `Papers.arxiv_2305_09661.l2_opNorm_submatrix_le`,
  `Papers.arxiv_2305_09661.l2_opNorm_principalSubmatrix_le`,
  `Papers.arxiv_2305_09661.threePhase_unbalanced_phaselessJacobian`,
  `Papers.arxiv_2305_09661.gershgorin_recovery_nonvacuity`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2305.09661v1`):
  - Section 3.3.1 (`\label{thm:disc-delta-theta}`, `\eqref{eq:thm1:q-conditions}`,
    `\eqref{eq:thm1:p-conditions}`, Appendix `\ref{apdx:thm1-proof}`):
    repaired `gershgorinActiveColCond`, `gershgorinActiveRowCond`, `gershgorinReactiveColCond`,
    `gershgorinReactiveRowCond`, diagonal-dominance theorems, unique phase-angle recovery
    theorems, and subset heredity.
  - Section 3.3.2 (`\label{assum:full-rank-diagonal-blocks}`,
    `\eqref{eq:thm2_row_offdiag}`, `\eqref{eq:thm2_column_offdiag}`,
    Appendix `\ref{apdx:thm2-proof}`): `HasFullRankDiagonalBlocks`,
    `l2_opNorm_transpose_inv_mul_transpose`, `isUnit_phaselessJacobian_of_blockGershgorin`,
    `thm2_jacobian_nonsingular_and_unique_recovery`, `l2_opNorm_submatrix_le`, and
    `l2_opNorm_principalSubmatrix_le`.
  - Appendix C.1: `threePhase_unbalanced_phaselessJacobian`.

## Formalization Notes

- Repaired Theorem `\ref{thm:disc-delta-theta}` (`\eqref{eq:thm1:q-conditions}`,
  `\eqref{eq:thm1:p-conditions}`): replaces the paper's erroneous minus signs with plus signs on
  the diagonal sensitivity terms (refuted in `Counterexamples.lean`, Erratum 2a) and moves the
  column-vs-row disjunction outside `∀ i ∈ B` (refuted in `Counterexamples.lean`, Erratum 2b).
- Repaired Theorem `\ref{thm:disc}` (`\eqref{eq:thm2_column_offdiag}`): corrects the
  transpose-side inversion order from `A⁻¹ * C` and `D⁻¹ * B` to `C * A⁻¹` and `B * D⁻¹`
  (refuted in `Counterexamples.lean`, Erratum 3b), proved via
  `l2_opNorm_transpose_inv_mul_transpose`.
- Appendix `\ref{apdx:thm2-proof}` subset argument: formalizes the true submatrix spectral-norm
  monotone bound `l2_opNorm_submatrix_le` without the invalid subset-heredity claim refuted by
  `erratum4_thm2_subset_heredity_false`.
-/

public section

namespace Papers.arxiv_2305_09661

open scoped Matrix Matrix.Norms.L2Operator

/-! ### Repaired Gershgorin phase-angle recovery conditions -/

/-- Repaired column-sum active-power Gershgorin dominance condition ensuring strict column
diagonal dominance of `phaselessDpdth dqdvMat v q` when `0 < v`. -/
def gershgorinActiveColCond {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dqdvMat : Matrix κ κ ℝ) (v q : κ → ℝ) : Prop :=
  ∀ i : κ,
    (1 / 2 : ℝ) * v i * ((∑ k ∈ Finset.univ.erase i, |dqdvMat k i|) + |dqdvMat i i|) < |q i|

/-- Definitional expansion of `gershgorinActiveColCond`. -/
theorem gershgorinActiveColCond_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dqdvMat : Matrix κ κ ℝ) (v q : κ → ℝ) :
    gershgorinActiveColCond dqdvMat v q =
      (∀ i : κ,
        (1 / 2 : ℝ) * v i * ((∑ k ∈ Finset.univ.erase i, |dqdvMat k i|) + |dqdvMat i i|) <
          |q i|) := by
  rfl

/-- Logical equivalence for `gershgorinActiveColCond`. -/
@[simp] theorem gershgorinActiveColCond_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dqdvMat : Matrix κ κ ℝ} {v q : κ → ℝ} :
    gershgorinActiveColCond dqdvMat v q ↔
      ∀ i : κ,
        (1 / 2 : ℝ) * v i * ((∑ k ∈ Finset.univ.erase i, |dqdvMat k i|) + |dqdvMat i i|) <
          |q i| := by
  rfl

/-- Repaired row-sum active-power Gershgorin dominance condition ensuring strict row diagonal
dominance of `phaselessDpdth dqdvMat v q` when `0 < v`. -/
def gershgorinActiveRowCond {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dqdvMat : Matrix κ κ ℝ) (v q : κ → ℝ) : Prop :=
  ∀ i : κ,
    (1 / 2 : ℝ) * ((∑ k ∈ Finset.univ.erase i, v k * |dqdvMat i k|) + v i * |dqdvMat i i|) <
      |q i|

/-- Definitional expansion of `gershgorinActiveRowCond`. -/
theorem gershgorinActiveRowCond_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dqdvMat : Matrix κ κ ℝ) (v q : κ → ℝ) :
    gershgorinActiveRowCond dqdvMat v q =
      (∀ i : κ,
        (1 / 2 : ℝ) * ((∑ k ∈ Finset.univ.erase i, v k * |dqdvMat i k|) + v i * |dqdvMat i i|) <
          |q i|) := by
  rfl

/-- Logical equivalence for `gershgorinActiveRowCond`. -/
@[simp] theorem gershgorinActiveRowCond_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dqdvMat : Matrix κ κ ℝ} {v q : κ → ℝ} :
    gershgorinActiveRowCond dqdvMat v q ↔
      ∀ i : κ,
        (1 / 2 : ℝ) * ((∑ k ∈ Finset.univ.erase i, v k * |dqdvMat i k|) + v i * |dqdvMat i i|) <
          |q i| := by
  rfl

/-- Repaired column-sum reactive-power Gershgorin dominance condition ensuring strict column
diagonal dominance of `phaselessDqdth dpdvMat v p` when `0 < v`. -/
def gershgorinReactiveColCond {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dpdvMat : Matrix κ κ ℝ) (v p : κ → ℝ) : Prop :=
  ∀ i : κ,
    (1 / 2 : ℝ) * v i * ((∑ k ∈ Finset.univ.erase i, |dpdvMat k i|) + |dpdvMat i i|) < |p i|

/-- Definitional expansion of `gershgorinReactiveColCond`. -/
theorem gershgorinReactiveColCond_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dpdvMat : Matrix κ κ ℝ) (v p : κ → ℝ) :
    gershgorinReactiveColCond dpdvMat v p =
      (∀ i : κ,
        (1 / 2 : ℝ) * v i * ((∑ k ∈ Finset.univ.erase i, |dpdvMat k i|) + |dpdvMat i i|) <
          |p i|) := by
  rfl

/-- Logical equivalence for `gershgorinReactiveColCond`. -/
@[simp] theorem gershgorinReactiveColCond_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dpdvMat : Matrix κ κ ℝ} {v p : κ → ℝ} :
    gershgorinReactiveColCond dpdvMat v p ↔
      ∀ i : κ,
        (1 / 2 : ℝ) * v i * ((∑ k ∈ Finset.univ.erase i, |dpdvMat k i|) + |dpdvMat i i|) <
          |p i| := by
  rfl

/-- Repaired row-sum reactive-power Gershgorin dominance condition ensuring strict row diagonal
dominance of `phaselessDqdth dpdvMat v p` when `0 < v`. -/
def gershgorinReactiveRowCond {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dpdvMat : Matrix κ κ ℝ) (v p : κ → ℝ) : Prop :=
  ∀ i : κ,
    (1 / 2 : ℝ) * ((∑ k ∈ Finset.univ.erase i, v k * |dpdvMat i k|) + v i * |dpdvMat i i|) <
      |p i|

/-- Definitional expansion of `gershgorinReactiveRowCond`. -/
theorem gershgorinReactiveRowCond_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dpdvMat : Matrix κ κ ℝ) (v p : κ → ℝ) :
    gershgorinReactiveRowCond dpdvMat v p =
      (∀ i : κ,
        (1 / 2 : ℝ) * ((∑ k ∈ Finset.univ.erase i, v k * |dpdvMat i k|) + v i * |dpdvMat i i|) <
          |p i|) := by
  rfl

/-- Logical equivalence for `gershgorinReactiveRowCond`. -/
@[simp] theorem gershgorinReactiveRowCond_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dpdvMat : Matrix κ κ ℝ} {v p : κ → ℝ} :
    gershgorinReactiveRowCond dpdvMat v p ↔
      ∀ i : κ,
        (1 / 2 : ℝ) * ((∑ k ∈ Finset.univ.erase i, v k * |dpdvMat i k|) + v i * |dpdvMat i i|) <
          |p i| := by
  rfl

private lemma two_abs_le_abs_sub_two_add (a b c : ℝ) (hc : 0 < c) :
    2 * |b| ≤ |c * a - 2 * b| + c * |a| := by
  have htri : |2 * b| ≤ |c * a - 2 * b| + |c * a| := by
    calc
      |2 * b| = |-(2 * b)| := (abs_neg _).symm
      _ = |(c * a - 2 * b) - c * a| := by congr 1; ring
      _ ≤ |c * a - 2 * b| + |c * a| := abs_sub _ _
  rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos hc] at htri

private lemma two_abs_le_abs_neg_add_two_add (a b c : ℝ) (hc : 0 < c) :
    2 * |b| ≤ |-(c * a) + 2 * b| + c * |a| := by
  have htri : |2 * b| ≤ |-(c * a) + 2 * b| + |c * a| := by
    calc
      |2 * b| = |(-(c * a) + 2 * b) + c * a| := by congr 1; ring
      _ ≤ |-(c * a) + 2 * b| + |c * a| := abs_add_le _ _
  rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos hc] at htri

/-- Strict column diagonal dominance of `phaselessDpdth` under `0 < v` and
`gershgorinActiveColCond`. -/
theorem phaselessDpdth_isStrictlyColDiagDominant {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dqdvMat : Matrix κ κ ℝ} {v q : κ → ℝ} (hv : ∀ i, 0 < v i)
    (h : gershgorinActiveColCond dqdvMat v q) :
    (phaselessDpdth dqdvMat v q).IsStrictlyColDiagDominant := by
  rw [Matrix.isStrictlyColDiagDominant_iff]
  intro i
  have hi := (gershgorinActiveColCond_iff.mp h) i
  have hvi : 0 < v i := hv i
  have hcol : (phaselessDpdth dqdvMat v q).offDiagColSum i =
      v i * ∑ k ∈ Finset.univ.erase i, |dqdvMat k i| := by
    rw [Matrix.offDiagColSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rw [phaselessDpdth_apply]
    simp only [hki, ite_false, Real.norm_eq_abs, abs_mul, abs_of_pos hvi]
  have hdiag : 2 * |q i| ≤ ‖phaselessDpdth dqdvMat v q i i‖ + v i * |dqdvMat i i| := by
    rw [phaselessDpdth_apply]
    simp only [ite_true, Real.norm_eq_abs]
    exact two_abs_le_abs_sub_two_add (dqdvMat i i) (q i) (v i) hvi
  rw [hcol]
  linarith

/-- Strict row diagonal dominance of `phaselessDpdth` under `0 < v` and
`gershgorinActiveRowCond`. -/
theorem phaselessDpdth_isStrictlyRowDiagDominant {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dqdvMat : Matrix κ κ ℝ} {v q : κ → ℝ} (hv : ∀ i, 0 < v i)
    (h : gershgorinActiveRowCond dqdvMat v q) :
    (phaselessDpdth dqdvMat v q).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  have hi := (gershgorinActiveRowCond_iff.mp h) i
  have hvi : 0 < v i := hv i
  have hrow : (phaselessDpdth dqdvMat v q).offDiagRowSum i =
      ∑ k ∈ Finset.univ.erase i, v k * |dqdvMat i k| := by
    rw [Matrix.offDiagRowSum_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [phaselessDpdth_apply]
    simp only [hik, ite_false, Real.norm_eq_abs, abs_mul, abs_of_pos (hv k)]
  have hdiag : 2 * |q i| ≤ ‖phaselessDpdth dqdvMat v q i i‖ + v i * |dqdvMat i i| := by
    rw [phaselessDpdth_apply]
    simp only [ite_true, Real.norm_eq_abs]
    exact two_abs_le_abs_sub_two_add (dqdvMat i i) (q i) (v i) hvi
  rw [hrow]
  linarith

/-- Invertibility of `phaselessDpdth` under `0 < v` and either active-power Gershgorin
dominance condition. -/
theorem isUnit_phaselessDpdth_of_gershgorinActiveCond {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dqdvMat : Matrix κ κ ℝ} {v q : κ → ℝ} (hv : ∀ i, 0 < v i)
    (h : gershgorinActiveColCond dqdvMat v q ∨ gershgorinActiveRowCond dqdvMat v q) :
    IsUnit (phaselessDpdth dqdvMat v q) :=
  h.elim (fun hc ↦ (phaselessDpdth_isStrictlyColDiagDominant hv hc).isUnit)
    fun hr ↦ (phaselessDpdth_isStrictlyRowDiagDominant hv hr).isUnit

/-- Strict column diagonal dominance of `phaselessDqdth` under `0 < v` and
`gershgorinReactiveColCond`. -/
theorem phaselessDqdth_isStrictlyColDiagDominant {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dpdvMat : Matrix κ κ ℝ} {v p : κ → ℝ} (hv : ∀ i, 0 < v i)
    (h : gershgorinReactiveColCond dpdvMat v p) :
    (phaselessDqdth dpdvMat v p).IsStrictlyColDiagDominant := by
  rw [Matrix.isStrictlyColDiagDominant_iff]
  intro i
  have hi := (gershgorinReactiveColCond_iff.mp h) i
  have hvi : 0 < v i := hv i
  have hcol : (phaselessDqdth dpdvMat v p).offDiagColSum i =
      v i * ∑ k ∈ Finset.univ.erase i, |dpdvMat k i| := by
    rw [Matrix.offDiagColSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rw [phaselessDqdth_apply]
    simp only [hki, ite_false, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hvi]
  have hdiag : 2 * |p i| ≤ ‖phaselessDqdth dpdvMat v p i i‖ + v i * |dpdvMat i i| := by
    rw [phaselessDqdth_apply]
    simp only [ite_true, Real.norm_eq_abs]
    exact two_abs_le_abs_neg_add_two_add (dpdvMat i i) (p i) (v i) hvi
  rw [hcol]
  linarith

/-- Strict row diagonal dominance of `phaselessDqdth` under `0 < v` and
`gershgorinReactiveRowCond`. -/
theorem phaselessDqdth_isStrictlyRowDiagDominant {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dpdvMat : Matrix κ κ ℝ} {v p : κ → ℝ} (hv : ∀ i, 0 < v i)
    (h : gershgorinReactiveRowCond dpdvMat v p) :
    (phaselessDqdth dpdvMat v p).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  have hi := (gershgorinReactiveRowCond_iff.mp h) i
  have hvi : 0 < v i := hv i
  have hrow : (phaselessDqdth dpdvMat v p).offDiagRowSum i =
      ∑ k ∈ Finset.univ.erase i, v k * |dpdvMat i k| := by
    rw [Matrix.offDiagRowSum_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [phaselessDqdth_apply]
    simp only [hik, ite_false, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (hv k)]
  have hdiag : 2 * |p i| ≤ ‖phaselessDqdth dpdvMat v p i i‖ + v i * |dpdvMat i i| := by
    rw [phaselessDqdth_apply]
    simp only [ite_true, Real.norm_eq_abs]
    exact two_abs_le_abs_neg_add_two_add (dpdvMat i i) (p i) (v i) hvi
  rw [hrow]
  linarith

/-- Invertibility of `phaselessDqdth` under `0 < v` and either reactive-power Gershgorin
dominance condition. -/
theorem isUnit_phaselessDqdth_of_gershgorinReactiveCond {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dpdvMat : Matrix κ κ ℝ} {v p : κ → ℝ} (hv : ∀ i, 0 < v i)
    (h : gershgorinReactiveColCond dpdvMat v p ∨ gershgorinReactiveRowCond dpdvMat v p) :
    IsUnit (phaselessDqdth dpdvMat v p) :=
  h.elim (fun hc ↦ (phaselessDqdth_isStrictlyColDiagDominant hv hc).isUnit)
    fun hr ↦ (phaselessDqdth_isStrictlyRowDiagDominant hv hr).isUnit

/-- Model-free unique active-power phase-angle recovery under the repaired Gershgorin dominance
conditions. -/
theorem existsUnique_deltaTheta_active_of_gershgorin {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dpdvMat dqdvMat : Matrix κ κ ℝ) (v q : κ → ℝ) (hv : ∀ i, 0 < v i)
    (h : gershgorinActiveColCond dqdvMat v q ∨ gershgorinActiveRowCond dqdvMat v q) :
    ∀ dp dv : κ → ℝ, ∃! dtheta : κ → ℝ,
      dp = phaselessDpdth dqdvMat v q *ᵥ dtheta + dpdvMat *ᵥ dv ∧
        dtheta = deltaThetaFromActive (phaselessDpdth dqdvMat v q) dpdvMat dp dv := by
  have hunit : IsUnit (phaselessDpdth dqdvMat v q) :=
    isUnit_phaselessDpdth_of_gershgorinActiveCond hv h
  intro dp dv
  refine ⟨deltaThetaFromActive (phaselessDpdth dqdvMat v q) dpdvMat dp dv,
    ⟨(mulVec_deltaThetaFromActive_add hunit dp dv).symm, rfl⟩, ?_⟩
  rintro dtheta ⟨hlin, _⟩
  exact eq_deltaThetaFromActive_of_mulVec_eq hunit hlin

/-- Model-free unique reactive-power phase-angle recovery under the repaired Gershgorin dominance
conditions. -/
theorem existsUnique_deltaTheta_reactive_of_gershgorin {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dpdvMat dqdvMat : Matrix κ κ ℝ) (v p : κ → ℝ) (hv : ∀ i, 0 < v i)
    (h : gershgorinReactiveColCond dpdvMat v p ∨ gershgorinReactiveRowCond dpdvMat v p) :
    ∀ dq dv : κ → ℝ, ∃! dtheta : κ → ℝ,
      dq = phaselessDqdth dpdvMat v p *ᵥ dtheta + dqdvMat *ᵥ dv ∧
        dtheta = deltaThetaFromReactive (phaselessDqdth dpdvMat v p) dqdvMat dq dv := by
  have hunit : IsUnit (phaselessDqdth dpdvMat v p) :=
    isUnit_phaselessDqdth_of_gershgorinReactiveCond hv h
  intro dq dv
  refine ⟨deltaThetaFromReactive (phaselessDqdth dpdvMat v p) dqdvMat dq dv,
    ⟨(mulVec_deltaThetaFromReactive_add hunit dq dv).symm, rfl⟩, ?_⟩
  rintro dtheta ⟨hlin, _⟩
  exact eq_deltaThetaFromReactive_of_mulVec_eq hunit hlin

/-- Network-grounded active-power phase-angle recovery on a bus subset `Bset` under the
repaired Gershgorin dominance conditions. -/
theorem thm1_active_recovery_on_busSubset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (hv : ∀ i ∈ Bset, 0 < v i)
    (h : gershgorinActiveColCond (dqdvSub G B θ v Bset) (fun i ↦ v i)
        (fun i ↦ reactivePower G B θ v i) ∨
      gershgorinActiveRowCond (dqdvSub G B θ v Bset) (fun i ↦ v i)
        (fun i ↦ reactivePower G B θ v i)) :
    IsUnit (dpdthSub G B θ v Bset) ∧
      ∀ dp dv : ↥Bset → ℝ, ∃! dtheta : ↥Bset → ℝ,
        dp = dpdthSub G B θ v Bset *ᵥ dtheta + dpdvSub G B θ v Bset *ᵥ dv ∧
          dtheta = deltaThetaFromActive
            (phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i)
              (fun i ↦ reactivePower G B θ v i))
            (dpdvSub G B θ v Bset) dp dv := by
  have hvSub : ∀ i : ↥Bset, 0 < (fun j : ↥Bset ↦ v j) i := fun i ↦ hv i.1 i.2
  have hunitPh :
      IsUnit (phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i)
        (fun i ↦ reactivePower G B θ v i)) :=
    isUnit_phaselessDpdth_of_gershgorinActiveCond hvSub h
  have hunit : IsUnit (dpdthSub G B θ v Bset) := by
    rwa [← phaselessDpdth_sub_eq_dpdthSub G B θ v Bset]
  refine ⟨hunit, fun dp dv ↦ ?_⟩
  simpa only [phaselessDpdth_sub_eq_dpdthSub] using
    existsUnique_deltaTheta_active_of_gershgorin (dpdvSub G B θ v Bset) (dqdvSub G B θ v Bset)
      (fun i ↦ v i) (fun i ↦ reactivePower G B θ v i) hvSub h dp dv

/-- Network-grounded reactive-power phase-angle recovery on a bus subset `Bset` under the
repaired Gershgorin dominance conditions. -/
theorem thm1_reactive_recovery_on_busSubset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (hv : ∀ i ∈ Bset, 0 < v i)
    (h : gershgorinReactiveColCond (dpdvSub G B θ v Bset) (fun i ↦ v i)
        (fun i ↦ activePower G B θ v i) ∨
      gershgorinReactiveRowCond (dpdvSub G B θ v Bset) (fun i ↦ v i)
        (fun i ↦ activePower G B θ v i)) :
    IsUnit (dqdthSub G B θ v Bset) ∧
      ∀ dq dv : ↥Bset → ℝ, ∃! dtheta : ↥Bset → ℝ,
        dq = dqdthSub G B θ v Bset *ᵥ dtheta + dqdvSub G B θ v Bset *ᵥ dv ∧
          dtheta = deltaThetaFromReactive
            (phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i)
              (fun i ↦ activePower G B θ v i))
            (dqdvSub G B θ v Bset) dq dv := by
  have hvSub : ∀ i : ↥Bset, 0 < (fun j : ↥Bset ↦ v j) i := fun i ↦ hv i.1 i.2
  have hunitPh :
      IsUnit (phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i)
        (fun i ↦ activePower G B θ v i)) :=
    isUnit_phaselessDqdth_of_gershgorinReactiveCond hvSub h
  have hunit : IsUnit (dqdthSub G B θ v Bset) := by
    rwa [← phaselessDqdth_sub_eq_dqdthSub G B θ v Bset]
  refine ⟨hunit, fun dq dv ↦ ?_⟩
  simpa only [phaselessDqdth_sub_eq_dqdthSub] using
    existsUnique_deltaTheta_reactive_of_gershgorin (dpdvSub G B θ v Bset) (dqdvSub G B θ v Bset)
      (fun i ↦ v i) (fun i ↦ activePower G B θ v i) hvSub h dq dv

/-- When both active-power and reactive-power Gershgorin conditions hold on `Bset` and
`(dp, dq, dv, dtheta)` satisfy the linearized power flow equations, both closed-form formulas
recover `dtheta` and coincide. -/
theorem thm1_active_eq_reactive_recovery_on_busSubset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) (hv : ∀ i ∈ Bset, 0 < v i)
    (hAct : gershgorinActiveColCond (dqdvSub G B θ v Bset) (fun i ↦ v i)
        (fun i ↦ reactivePower G B θ v i) ∨
      gershgorinActiveRowCond (dqdvSub G B θ v Bset) (fun i ↦ v i)
        (fun i ↦ reactivePower G B θ v i))
    (hReact : gershgorinReactiveColCond (dpdvSub G B θ v Bset) (fun i ↦ v i)
        (fun i ↦ activePower G B θ v i) ∨
      gershgorinReactiveRowCond (dpdvSub G B θ v Bset) (fun i ↦ v i)
        (fun i ↦ activePower G B θ v i))
    {dp dq dv dtheta : ↥Bset → ℝ}
    (hLinP : dp = dpdthSub G B θ v Bset *ᵥ dtheta + dpdvSub G B θ v Bset *ᵥ dv)
    (hLinQ : dq = dqdthSub G B θ v Bset *ᵥ dtheta + dqdvSub G B θ v Bset *ᵥ dv) :
    deltaThetaFromActive
        (phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i) (fun i ↦ reactivePower G B θ v i))
        (dpdvSub G B θ v Bset) dp dv = dtheta ∧
      deltaThetaFromReactive
        (phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i) (fun i ↦ activePower G B θ v i))
        (dqdvSub G B θ v Bset) dq dv = dtheta ∧
      deltaThetaFromActive
        (phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i) (fun i ↦ reactivePower G B θ v i))
        (dpdvSub G B θ v Bset) dp dv =
      deltaThetaFromReactive
        (phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i) (fun i ↦ activePower G B θ v i))
        (dqdvSub G B θ v Bset) dq dv := by
  have hP : IsUnit (dpdthSub G B θ v Bset) :=
    (thm1_active_recovery_on_busSubset G B θ v Bset hv hAct).1
  have hQ : IsUnit (dqdthSub G B θ v Bset) :=
    (thm1_reactive_recovery_on_busSubset G B θ v Bset hv hReact).1
  have hAeq :
      deltaThetaFromActive
          (phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i) (fun i ↦ reactivePower G B θ v i))
          (dpdvSub G B θ v Bset) dp dv = dtheta := by
    rw [phaselessDpdth_sub_eq_dpdthSub]
    exact (eq_deltaThetaFromActive_of_mulVec_eq hP hLinP).symm
  have hReq :
      deltaThetaFromReactive
          (phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i) (fun i ↦ activePower G B θ v i))
          (dqdvSub G B θ v Bset) dq dv = dtheta := by
    rw [phaselessDqdth_sub_eq_dqdthSub]
    exact (eq_deltaThetaFromReactive_of_mulVec_eq hQ hLinQ).symm
  exact ⟨hAeq, hReq, hAeq.trans hReq.symm⟩

private lemma sum_erase_coe_eq {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ↥S)
    (f : ι → ℝ) :
    (∑ k ∈ (Finset.univ : Finset ↥S).erase i, f k.1) = ∑ k ∈ S.erase i.1, f k := by
  refine Finset.sum_bij (fun k _ ↦ k.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ fun _ _ ↦ rfl
  · intro k hk
    exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h), k.2⟩
  · intro x hx
    obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
    exact ⟨⟨x, hxS⟩, Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Subtype.val h),
      Finset.mem_univ _⟩, rfl⟩

/-- Subset heredity for `gershgorinActiveColCond` on principal submatrices. -/
theorem gershgorinActiveColCond_subset {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℝ} {v q : ι → ℝ} {Bsub Bset : Finset ι} (hsub : Bsub ⊆ Bset)
    (hv : ∀ i ∈ Bset, 0 < v i)
    (h : gershgorinActiveColCond (M.submatrix Subtype.val Subtype.val : Matrix ↥Bset ↥Bset ℝ)
      (fun i ↦ v i) (fun i ↦ q i)) :
    gershgorinActiveColCond (M.submatrix Subtype.val Subtype.val : Matrix ↥Bsub ↥Bsub ℝ)
      (fun i ↦ v i) (fun i ↦ q i) := by
  rw [gershgorinActiveColCond_iff] at h ⊢
  intro i
  have hi' := h ⟨i.1, hsub i.2⟩
  dsimp only [Matrix.submatrix_apply] at hi' ⊢
  rw [sum_erase_coe_eq Bset ⟨i.1, hsub i.2⟩ (fun k ↦ |M k i.1|)] at hi'
  rw [sum_erase_coe_eq Bsub i (fun k ↦ |M k i.1|)]
  have hsum : ∑ k ∈ Bsub.erase i.1, |M k i.1| ≤ ∑ k ∈ Bset.erase i.1, |M k i.1| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i.1 hsub)
      fun k _ _ ↦ abs_nonneg _
  have hmul : (1 / 2 : ℝ) * v i.1 * ((∑ k ∈ Bsub.erase i.1, |M k i.1|) + |M i.1 i.1|) ≤
      (1 / 2 : ℝ) * v i.1 * ((∑ k ∈ Bset.erase i.1, |M k i.1|) + |M i.1 i.1|) :=
    mul_le_mul_of_nonneg_left (add_le_add hsum le_rfl)
      (mul_nonneg (by norm_num) (hv i.1 (hsub i.2)).le)
  exact hmul.trans_lt hi'

/-- Subset heredity for `gershgorinActiveRowCond` on principal submatrices. -/
theorem gershgorinActiveRowCond_subset {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℝ} {v q : ι → ℝ} {Bsub Bset : Finset ι} (hsub : Bsub ⊆ Bset)
    (hv : ∀ i ∈ Bset, 0 < v i)
    (h : gershgorinActiveRowCond (M.submatrix Subtype.val Subtype.val : Matrix ↥Bset ↥Bset ℝ)
      (fun i ↦ v i) (fun i ↦ q i)) :
    gershgorinActiveRowCond (M.submatrix Subtype.val Subtype.val : Matrix ↥Bsub ↥Bsub ℝ)
      (fun i ↦ v i) (fun i ↦ q i) := by
  rw [gershgorinActiveRowCond_iff] at h ⊢
  intro i
  have hi' := h ⟨i.1, hsub i.2⟩
  dsimp only [Matrix.submatrix_apply] at hi' ⊢
  rw [sum_erase_coe_eq Bset ⟨i.1, hsub i.2⟩ (fun k ↦ v k * |M i.1 k|)] at hi'
  rw [sum_erase_coe_eq Bsub i (fun k ↦ v k * |M i.1 k|)]
  have hsum :
      ∑ k ∈ Bsub.erase i.1, v k * |M i.1 k| ≤ ∑ k ∈ Bset.erase i.1, v k * |M i.1 k| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i.1 hsub)
      fun k hk _ ↦ mul_nonneg (hv k (Finset.erase_subset _ _ hk)).le (abs_nonneg _)
  have hmul :
      (1 / 2 : ℝ) * ((∑ k ∈ Bsub.erase i.1, v k * |M i.1 k|) + v i.1 * |M i.1 i.1|) ≤
        (1 / 2 : ℝ) * ((∑ k ∈ Bset.erase i.1, v k * |M i.1 k|) + v i.1 * |M i.1 i.1|) :=
    mul_le_mul_of_nonneg_left (add_le_add hsum le_rfl) (by norm_num)
  exact hmul.trans_lt hi'

/-- Subset heredity for `gershgorinReactiveColCond` on principal submatrices. -/
theorem gershgorinReactiveColCond_subset {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℝ} {v p : ι → ℝ} {Bsub Bset : Finset ι} (hsub : Bsub ⊆ Bset)
    (hv : ∀ i ∈ Bset, 0 < v i)
    (h : gershgorinReactiveColCond (M.submatrix Subtype.val Subtype.val : Matrix ↥Bset ↥Bset ℝ)
      (fun i ↦ v i) (fun i ↦ p i)) :
    gershgorinReactiveColCond (M.submatrix Subtype.val Subtype.val : Matrix ↥Bsub ↥Bsub ℝ)
      (fun i ↦ v i) (fun i ↦ p i) := by
  rw [gershgorinReactiveColCond_iff, ← gershgorinActiveColCond_iff]
  exact gershgorinActiveColCond_subset hsub hv (M := M) (q := p)
    (by rwa [gershgorinActiveColCond_iff, ← gershgorinReactiveColCond_iff])

/-- Subset heredity for `gershgorinReactiveRowCond` on principal submatrices. -/
theorem gershgorinReactiveRowCond_subset {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℝ} {v p : ι → ℝ} {Bsub Bset : Finset ι} (hsub : Bsub ⊆ Bset)
    (hv : ∀ i ∈ Bset, 0 < v i)
    (h : gershgorinReactiveRowCond (M.submatrix Subtype.val Subtype.val : Matrix ↥Bset ↥Bset ℝ)
      (fun i ↦ v i) (fun i ↦ p i)) :
    gershgorinReactiveRowCond (M.submatrix Subtype.val Subtype.val : Matrix ↥Bsub ↥Bsub ℝ)
      (fun i ↦ v i) (fun i ↦ p i) := by
  rw [gershgorinReactiveRowCond_iff, ← gershgorinActiveRowCond_iff]
  exact gershgorinActiveRowCond_subset hsub hv (M := M) (q := p)
    (by rwa [gershgorinActiveRowCond_iff, ← gershgorinReactiveRowCond_iff])

/-! ### Full-rank diagonal blocks and repaired block-Gershgorin Jacobian invertibility -/

/-- Full-rank hypothesis on the two diagonal Jacobian blocks `dqdvMat` and
`phaselessDpdth dqdvMat v q`. -/
def HasFullRankDiagonalBlocks {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dqdvMat : Matrix κ κ ℝ) (v q : κ → ℝ) : Prop :=
  dqdvMat.rank = Fintype.card κ ∧ (phaselessDpdth dqdvMat v q).rank = Fintype.card κ

/-- Definitional expansion of `HasFullRankDiagonalBlocks`. -/
theorem hasFullRankDiagonalBlocks_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dqdvMat : Matrix κ κ ℝ) (v q : κ → ℝ) :
    HasFullRankDiagonalBlocks dqdvMat v q =
      (dqdvMat.rank = Fintype.card κ ∧ (phaselessDpdth dqdvMat v q).rank = Fintype.card κ) := by
  rfl

/-- Logical equivalence for `HasFullRankDiagonalBlocks`. -/
@[simp] theorem hasFullRankDiagonalBlocks_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dqdvMat : Matrix κ κ ℝ} {v q : κ → ℝ} :
    HasFullRankDiagonalBlocks dqdvMat v q ↔
      dqdvMat.rank = Fintype.card κ ∧ (phaselessDpdth dqdvMat v q).rank = Fintype.card κ := by
  rfl

private lemma rank_eq_card_iff_isUnit {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) : A.rank = Fintype.card κ ↔ IsUnit A := by
  constructor
  · intro hrank
    have hsum := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hrange : Module.finrank ℝ (LinearMap.range A.mulVecLin) = A.rank := rfl
    rw [hrange, hrank, Module.finrank_fintype_fun_eq_card] at hsum
    have hker : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by omega
    have hinj : Function.Injective A.mulVec :=
      LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
    exact Matrix.mulVec_injective_iff_isUnit.mp hinj
  · exact Matrix.rank_of_isUnit A

/-- `HasFullRankDiagonalBlocks dqdvMat v q` holds if and only if both `dqdvMat` and
`phaselessDpdth dqdvMat v q` are matrix units. -/
theorem hasFullRankDiagonalBlocks_iff_isUnit {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dqdvMat : Matrix κ κ ℝ} {v q : κ → ℝ} :
    HasFullRankDiagonalBlocks dqdvMat v q ↔
      IsUnit dqdvMat ∧ IsUnit (phaselessDpdth dqdvMat v q) := by
  rw [hasFullRankDiagonalBlocks_iff, rank_eq_card_iff_isUnit, rank_eq_card_iff_isUnit]

/-- Transpose identity for the `ℓ₂` operator norm relating `(Aᵀ)⁻¹ * Cᵀ` and `C * A⁻¹`. -/
theorem l2_opNorm_transpose_inv_mul_transpose {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A C : Matrix κ κ ℝ) :
    ‖(Aᵀ)⁻¹ * Cᵀ‖ = ‖C * A⁻¹‖ := by
  calc
    ‖(Aᵀ)⁻¹ * Cᵀ‖ = ‖(A⁻¹)ᵀ * Cᵀ‖ := by rw [Matrix.transpose_nonsing_inv]
    _ = ‖(C * A⁻¹)ᵀ‖ := by rw [← Matrix.transpose_mul]
    _ = ‖(C * A⁻¹)ᴴ‖ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    _ = ‖C * A⁻¹‖ := Matrix.l2_opNorm_conjTranspose _

/-- Model-free block-Gershgorin invertibility of `phaselessJacobian` under the product
spectral-norm condition. -/
theorem isUnit_phaselessJacobian_of_blockGershgorin_of_prod {κ : Type*} [Fintype κ]
    [DecidableEq κ] {dpdvMat dqdvMat : Matrix κ κ ℝ} {v p q : κ → ℝ}
    (hRank : HasFullRankDiagonalBlocks dqdvMat v q)
    (hNorm :
      ‖(phaselessDpdth dqdvMat v q)⁻¹ * dpdvMat‖ *
          ‖dqdvMat⁻¹ * phaselessDqdth dpdvMat v p‖ < 1 ∨
        ‖phaselessDqdth dpdvMat v p * (phaselessDpdth dqdvMat v q)⁻¹‖ *
          ‖dpdvMat * dqdvMat⁻¹‖ < 1) :
    IsUnit (phaselessJacobian dpdvMat dqdvMat v p q) := by
  obtain ⟨hD, hA⟩ := hasFullRankDiagonalBlocks_iff_isUnit.mp hRank
  rw [phaselessJacobian_def]
  rcases hNorm with hLeft | hRight
  · exact Matrix.isUnit_fromBlocks_of_l2_opNorm_inv_mul_prod_lt_one hA hD hLeft
  · exact Matrix.isUnit_fromBlocks_of_l2_opNorm_mul_inv_prod_lt_one hA hD hRight

/-- Model-free block-Gershgorin invertibility of `phaselessJacobian` under either the left-inverse
or right-inverse spectral-norm conditions. -/
theorem isUnit_phaselessJacobian_of_blockGershgorin {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dpdvMat dqdvMat : Matrix κ κ ℝ} {v p q : κ → ℝ}
    (hRank : HasFullRankDiagonalBlocks dqdvMat v q)
    (hNorm :
      (‖(phaselessDpdth dqdvMat v q)⁻¹ * dpdvMat‖ < 1 ∧
          ‖dqdvMat⁻¹ * phaselessDqdth dpdvMat v p‖ < 1) ∨
        (‖phaselessDqdth dpdvMat v p * (phaselessDpdth dqdvMat v q)⁻¹‖ < 1 ∧
          ‖dpdvMat * dqdvMat⁻¹‖ < 1)) :
    IsUnit (phaselessJacobian dpdvMat dqdvMat v p q) := by
  obtain ⟨hD, hA⟩ := hasFullRankDiagonalBlocks_iff_isUnit.mp hRank
  rw [phaselessJacobian_def]
  rcases hNorm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Matrix.isUnit_fromBlocks_of_l2_opNorm_inv_mul_lt_one hA hD h1 h2
  · exact Matrix.isUnit_fromBlocks_of_l2_opNorm_mul_inv_lt_one hA hD h1 h2

/-- Network-grounded block-Gershgorin nonsingularity, full rank, and unique state perturbation
recovery for `powerFlowJacobian` on a PQ bus subset `Bset`. -/
theorem thm2_jacobian_nonsingular_and_unique_recovery {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι)
    (hRank : HasFullRankDiagonalBlocks (dqdvSub G B θ v Bset) (fun i ↦ v i)
      (fun i ↦ reactivePower G B θ v i))
    (hNorm :
      (‖(phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i)
            (fun i ↦ reactivePower G B θ v i))⁻¹ * dpdvSub G B θ v Bset‖ < 1 ∧
          ‖(dqdvSub G B θ v Bset)⁻¹ *
            phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i)
              (fun i ↦ activePower G B θ v i)‖ < 1) ∨
        (‖phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i) (fun i ↦ activePower G B θ v i) *
            (phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i)
              (fun i ↦ reactivePower G B θ v i))⁻¹‖ < 1 ∧
          ‖dpdvSub G B θ v Bset * (dqdvSub G B θ v Bset)⁻¹‖ < 1)) :
    IsUnit (powerFlowJacobian G B θ v Bset) ∧
      (powerFlowJacobian G B θ v Bset).rank = Fintype.card (↥Bset ⊕ ↥Bset) ∧
      ∀ dp dq : ↥Bset → ℝ, ∃! dx : ↥Bset ⊕ ↥Bset → ℝ,
        powerFlowJacobian G B θ v Bset *ᵥ dx = Sum.elim dp dq ∧
          dx = (powerFlowJacobian G B θ v Bset)⁻¹ *ᵥ Sum.elim dp dq := by
  have hunit : IsUnit (powerFlowJacobian G B θ v Bset) := by
    rw [← phaselessJacobian_eq_powerFlowJacobian G B θ v Bset]
    exact isUnit_phaselessJacobian_of_blockGershgorin hRank hNorm
  refine ⟨hunit, Matrix.rank_of_isUnit _ hunit, fun dp dq ↦ ?_⟩
  have hdet : IsUnit (powerFlowJacobian G B θ v Bset).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  refine ⟨(powerFlowJacobian G B θ v Bset)⁻¹ *ᵥ Sum.elim dp dq, ⟨?_, rfl⟩, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rintro dx ⟨_, rfl⟩
    rfl

/-! ### Submatrix spectral-norm monotonicity and three-phase unbalanced extension -/

/-- Monotonicity of the `ℓ₂` operator norm under injective row and column submatrix embeddings. -/
theorem l2_opNorm_submatrix_le {κ μ ι ν : Type*}
    [Fintype κ] [Fintype μ] [Fintype ι] [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    (M : Matrix ι ν ℝ) {f : κ → ι} {g : μ → ν}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ‖M.submatrix f g‖ ≤ ‖M‖ := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  let S : Matrix κ μ ℝ := M.submatrix f g
  let yFun : ν → ℝ := fun j ↦ ∑ j₀ : μ, if g j₀ = j then x.ofLp j₀ else 0
  let y : EuclideanSpace ℝ ν := (EuclideanSpace.equiv ν ℝ).symm yFun
  have hy_apply : ∀ j₀ : μ, y.ofLp (g j₀) = x.ofLp j₀ := fun j₀ ↦ by
    change yFun (g j₀) = x.ofLp j₀
    simp only [yFun, hg.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hy_notin : ∀ j : ν, j ∉ Finset.image g Finset.univ → y.ofLp j = 0 := by
    intro j hj
    change yFun j = 0
    refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
    have hne : g j₀ ≠ j := fun heq ↦ hj (Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, heq⟩)
    simp only [hne, ite_false]
  have hy_norm : ‖y‖ = ‖x‖ := by
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_sdiff (Finset.subset_univ (Finset.image g Finset.univ))]
      have hzero : ∑ j ∈ Finset.univ \ Finset.image g Finset.univ, ‖y.ofLp j‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hy_notin j (Finset.mem_sdiff.mp hj).2, norm_zero, zero_pow (by norm_num)]
      rw [hzero, zero_add, Finset.sum_image (fun a _ b _ h ↦ hg h)]
      exact Finset.sum_congr rfl fun j₀ _ ↦ by rw [hy_apply j₀]
    nlinarith [norm_nonneg y, norm_nonneg x]
  have hmulVec : ∀ i : κ, (S *ᵥ x.ofLp) i = (M *ᵥ y.ofLp) (f i) := by
    intro i
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
      ← Finset.sum_sdiff (Finset.subset_univ (Finset.image g Finset.univ))]
    have hzero : ∑ j ∈ Finset.univ \ Finset.image g Finset.univ, M (f i) j * y.ofLp j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hy_notin j (Finset.mem_sdiff.mp hj).2, mul_zero]
    rw [hzero, zero_add, Finset.sum_image (fun a _ b _ h ↦ hg h)]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [hy_apply j₀]; rfl
  change ‖(EuclideanSpace.equiv κ ℝ).symm (S *ᵥ x.ofLp)‖ ≤ ‖M‖ * ‖x‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mp ?_
  have hsq : ‖(EuclideanSpace.equiv κ ℝ).symm (S *ᵥ x.ofLp)‖ ^ 2 ≤
      ‖(EuclideanSpace.equiv ι ℝ).symm (M *ᵥ y.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ i : κ, ‖(S *ᵥ x.ofLp) i‖ ^ 2 ≤ ∑ i : ι, ‖(M *ᵥ y.ofLp) i‖ ^ 2
    have hsub : ∑ i : κ, ‖(S *ᵥ x.ofLp) i‖ ^ 2 =
        ∑ k ∈ Finset.image f Finset.univ, ‖(M *ᵥ y.ofLp) k‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hf h)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [hmulVec i]
    rw [hsub]
    exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg _
  have hM_mul : ‖(EuclideanSpace.equiv ι ℝ).symm (M *ᵥ y.ofLp)‖ ≤ ‖M‖ * ‖x‖ := by
    simpa only [hy_norm] using M.l2_opNorm_mulVec y
  exact hsq.trans
    ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mpr hM_mul)

/-- Principal-submatrix `ℓ₂` operator-norm monotonicity for nested bus subsets `Bsub ⊆ Bset`. -/
theorem l2_opNorm_principalSubmatrix_le {ι : Type*} [DecidableEq ι]
    {Bsub Bset : Finset ι} (hsub : Bsub ⊆ Bset) (M : Matrix ↥Bset ↥Bset ℝ) :
    ‖M.submatrix (fun i : ↥Bsub ↦ ⟨i.1, hsub i.2⟩) (fun i : ↥Bsub ↦ ⟨i.1, hsub i.2⟩)‖ ≤ ‖M‖ :=
  l2_opNorm_submatrix_le M
    (fun _ _ h ↦ Subtype.ext (congrArg (fun k : ↥Bset ↦ k.1) h))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun k : ↥Bset ↦ k.1) h))

/-- Three-phase unbalanced extension: on `Fin n × Fin 3` without symmetry assumptions on `G` or
`B`, `phaselessJacobian` equals `powerFlowJacobian` and the complex sensitivity matrices `dsdv`
and `dsdth` have real and imaginary parts matching `dpdv`, `dqdv`, `dpdth`, and `dqdth` whenever
all phase voltage magnitudes are nonzero. -/
theorem threePhase_unbalanced_phaselessJacobian (n : ℕ)
    (G B : Matrix (Fin n × Fin 3) (Fin n × Fin 3) ℝ) (θ v : Fin n × Fin 3 → ℝ)
    (hv : ∀ i, v i ≠ 0) :
    phaselessJacobian (dpdvSub G B θ v Finset.univ) (dqdvSub G B θ v Finset.univ)
        (fun i ↦ v i) (fun i ↦ activePower G B θ v i) (fun i ↦ reactivePower G B θ v i) =
      powerFlowJacobian G B θ v Finset.univ ∧
    (∀ i k, (dsdv G B θ v i k).re = dpdv G B θ v i k) ∧
    (∀ i k, (dsdv G B θ v i k).im = dqdv G B θ v i k) ∧
    (∀ i k, (dsdth G B θ v i k).re = dpdth G B θ v i k) ∧
    (∀ i k, (dsdth G B θ v i k).im = dqdth G B θ v i k) :=
  ⟨phaselessJacobian_eq_powerFlowJacobian G B θ v Finset.univ,
    fun i k ↦ dsdv_re G B θ v i k (hv k),
    fun i k ↦ dsdv_im G B θ v i k (hv k),
    fun i k ↦ dsdth_re G B θ v i k,
    fun i k ↦ dsdth_im G B θ v i k⟩

/-! ### Non-vacuity witness on a genuinely non-diagonal three-bus network -/

private lemma sum_erase_eq_sub_univ_local {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (i : α) :
    (∑ j ∈ Finset.univ.erase i, f j) = (∑ j : α, f j) - f i :=
  eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i))

private lemma mem_pair_fin3_local {i : Fin 3} (hi : i ∈ ({0, 1} : Finset (Fin 3))) :
    i = 0 ∨ i = 1 := by
  simpa using hi

private lemma univ_eq_pair_fin3_local :
    (Finset.univ : Finset ↥({0, 1} : Finset (Fin 3))) = {⟨0, by simp⟩, ⟨1, by simp⟩} := by
  ext ⟨x, hx⟩
  fin_cases x <;> simp at hx ⊢

private lemma sum_univ_pair_fin3_local (g : ↥({0, 1} : Finset (Fin 3)) → ℝ) :
    (∑ k : ↥({0, 1} : Finset (Fin 3)), g k) = g ⟨0, by simp⟩ + g ⟨1, by simp⟩ := by
  rw [univ_eq_pair_fin3_local, Finset.sum_pair]; simp

private lemma matrix_pair_ext_local
    {A B : Matrix ↥({0, 1} : Finset (Fin 3)) ↥({0, 1} : Finset (Fin 3)) ℝ}
    (h00 : A ⟨0, by simp⟩ ⟨0, by simp⟩ = B ⟨0, by simp⟩ ⟨0, by simp⟩)
    (h01 : A ⟨0, by simp⟩ ⟨1, by simp⟩ = B ⟨0, by simp⟩ ⟨1, by simp⟩)
    (h10 : A ⟨1, by simp⟩ ⟨0, by simp⟩ = B ⟨1, by simp⟩ ⟨0, by simp⟩)
    (h11 : A ⟨1, by simp⟩ ⟨1, by simp⟩ = B ⟨1, by simp⟩ ⟨1, by simp⟩) :
    A = B := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rcases mem_pair_fin3_local hi with rfl | rfl <;>
    rcases mem_pair_fin3_local hj with rfl | rfl <;>
    first | exact h00 | exact h01 | exact h10 | exact h11

private lemma sum_sq_pair_fin3_local
    (M : Matrix ↥({0, 1} : Finset (Fin 3)) ↥({0, 1} : Finset (Fin 3)) ℝ) :
    (∑ i : ↥({0, 1} : Finset (Fin 3)), ∑ j : ↥({0, 1} : Finset (Fin 3)), (M i j) ^ 2) =
      M ⟨0, by simp⟩ ⟨0, by simp⟩ ^ 2 + M ⟨0, by simp⟩ ⟨1, by simp⟩ ^ 2 +
        (M ⟨1, by simp⟩ ⟨0, by simp⟩ ^ 2 + M ⟨1, by simp⟩ ⟨1, by simp⟩ ^ 2) := by
  rw [sum_univ_pair_fin3_local, sum_univ_pair_fin3_local, sum_univ_pair_fin3_local]

private lemma isUnit_and_inv_eq_of_mul_eq_one_local {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℝ} (hAB : A * B = 1) :
    IsUnit A ∧ A⁻¹ = B := by
  have hmul : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact ⟨A.isUnit_iff_isUnit_det.mpr (left_ne_zero_of_mul_eq_one hmul).isUnit,
    Matrix.inv_eq_right_inv hAB⟩

private lemma l2_opNorm_le_of_sum_sq_le_local {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hM : ∑ i : α, ∑ j : α, (M i j) ^ 2 ≤ r ^ 2) :
    ‖M‖ ≤ r := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg x))).mp ?_
  have hrow : ∀ i : α,
      ‖(Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) M x).ofLp i‖ ^ 2 ≤
        (∑ j : α, (M i j) ^ 2) * ‖x‖ ^ 2 := by
    intro i
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs,
      EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) (fun j ↦ x.ofLp j)
  have hsum : ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) M x‖ ^ 2 ≤
      (∑ i : α, ∑ j : α, (M i j) ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ hrow i
  calc
    ‖Matrix.toEuclideanCLM (n := α) (𝕜 := ℝ) M x‖ ^ 2
        ≤ (∑ i : α, ∑ j : α, (M i j) ^ 2) * ‖x‖ ^ 2 := hsum
    _ ≤ r ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
    _ = (r * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm

/-- Joint non-vacuity witness on a symmetric three-bus network (`Fin 3`, PQ bus subset `{0, 1}`)
with nonzero off-diagonal blocks `dpdthSub` and `dqdvSub` and nonzero perturbation vectors:
all four repaired Gershgorin phase-angle conditions, the full-rank diagonal-blocks assumption,
both left-inverse and right-inverse block-Gershgorin spectral-norm bounds, full-Jacobian
invertibility and rank, and exact linearized phase-angle recovery hold simultaneously. -/
theorem gershgorin_recovery_nonvacuity :
    ∃ (G B : Matrix (Fin 3) (Fin 3) ℝ) (θ v : Fin 3 → ℝ) (Bset : Finset (Fin 3))
      (dp dq dv dtheta : ↥Bset → ℝ),
      G.IsSymm ∧ B.IsSymm ∧ Bset.Nonempty ∧ Bset ≠ Finset.univ ∧ (∀ i, 0 < v i) ∧
        dp ≠ 0 ∧ dq ≠ 0 ∧ dv ≠ 0 ∧ dtheta ≠ 0 ∧
        (∃ i k : ↥Bset, i ≠ k ∧ dpdthSub G B θ v Bset i k ≠ 0) ∧
        (∃ i k : ↥Bset, i ≠ k ∧ dqdvSub G B θ v Bset i k ≠ 0) ∧
        gershgorinActiveColCond (dqdvSub G B θ v Bset) (fun i ↦ v i)
          (fun i ↦ reactivePower G B θ v i) ∧
        gershgorinActiveRowCond (dqdvSub G B θ v Bset) (fun i ↦ v i)
          (fun i ↦ reactivePower G B θ v i) ∧
        gershgorinReactiveColCond (dpdvSub G B θ v Bset) (fun i ↦ v i)
          (fun i ↦ activePower G B θ v i) ∧
        gershgorinReactiveRowCond (dpdvSub G B θ v Bset) (fun i ↦ v i)
          (fun i ↦ activePower G B θ v i) ∧
        HasFullRankDiagonalBlocks (dqdvSub G B θ v Bset) (fun i ↦ v i)
          (fun i ↦ reactivePower G B θ v i) ∧
        (‖(phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i)
              (fun i ↦ reactivePower G B θ v i))⁻¹ * dpdvSub G B θ v Bset‖ < 1 ∧
          ‖(dqdvSub G B θ v Bset)⁻¹ *
            phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i)
              (fun i ↦ activePower G B θ v i)‖ < 1) ∧
        (‖phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i)
              (fun i ↦ activePower G B θ v i) *
            (phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i)
              (fun i ↦ reactivePower G B θ v i))⁻¹‖ < 1 ∧
          ‖dpdvSub G B θ v Bset * (dqdvSub G B θ v Bset)⁻¹‖ < 1) ∧
        IsUnit (powerFlowJacobian G B θ v Bset) ∧
        (powerFlowJacobian G B θ v Bset).rank = Fintype.card (↥Bset ⊕ ↥Bset) ∧
        powerFlowJacobian G B θ v Bset *ᵥ Sum.elim dtheta dv = Sum.elim dp dq ∧
        deltaThetaFromActive (phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i)
            (fun i ↦ reactivePower G B θ v i)) (dpdvSub G B θ v Bset) dp dv = dtheta ∧
        deltaThetaFromReactive (phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i)
            (fun i ↦ activePower G B θ v i)) (dqdvSub G B θ v Bset) dq dv = dtheta := by
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4], ![1 / 4, 1 / 4, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-4, 1, -6], ![1, -4, -6], ![-6, -6, 0]]
  let θ : Fin 3 → ℝ := ![0, 0, 0]
  let v : Fin 3 → ℝ := ![1, 1, 1]
  let Bset : Finset (Fin 3) := {0, 1}
  let dtheta : ↥Bset → ℝ := fun _ ↦ 1
  let dv : ↥Bset → ℝ := fun _ ↦ 1
  let dp : ↥Bset → ℝ := dpdthSub G B θ v Bset *ᵥ dtheta + dpdvSub G B θ v Bset *ᵥ dv
  let dq : ↥Bset → ℝ := dqdthSub G B θ v Bset *ᵥ dtheta + dqdvSub G B θ v Bset *ᵥ dv
  have hG : G.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hBne : Bset ≠ Finset.univ := by
    intro h; have h2 : (2 : Fin 3) ∈ Bset := h ▸ Finset.mem_univ 2; simp [Bset] at h2
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hp0 : activePower G B θ v 0 = 1 := by
    rw [activePower_apply, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hp1 : activePower G B θ v 1 = 1 := by
    rw [activePower_apply, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hq0 : reactivePower G B θ v 0 = 9 := by
    rw [reactivePower_apply, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hq1 : reactivePower G B θ v 1 = 9 := by
    rw [reactivePower_apply, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdpth00 : dpdth G B θ v 0 0 = -5 := by
    rw [dpdth_apply, sum_erase_eq_sub_univ_local, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdpth01 : dpdth G B θ v 0 1 = -1 := by rw [dpdth_apply]; simp [G, B, θ, v]
  have hdpth10 : dpdth G B θ v 1 0 = -1 := by rw [dpdth_apply]; simp [G, B, θ, v]
  have hdpth11 : dpdth G B θ v 1 1 = -5 := by
    rw [dpdth_apply, sum_erase_eq_sub_univ_local, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdp00 : dpdv G B θ v 0 0 = 3 / 2 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ_local, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdp01 : dpdv G B θ v 0 1 = 1 / 4 := by rw [dpdv_apply]; simp [G, B, θ, v]
  have hdp10 : dpdv G B θ v 1 0 = 1 / 4 := by rw [dpdv_apply]; simp [G, B, θ, v]
  have hdp11 : dpdv G B θ v 1 1 = 3 / 2 := by
    rw [dpdv_apply, sum_erase_eq_sub_univ_local, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdqth00 : dqdth G B θ v 0 0 = 1 / 2 := by
    rw [dqdth_apply, sum_erase_eq_sub_univ_local, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdqth01 : dqdth G B θ v 0 1 = -(1 / 4) := by rw [dqdth_apply]; simp [G, B, θ, v]
  have hdqth10 : dqdth G B θ v 1 0 = -(1 / 4) := by rw [dqdth_apply]; simp [G, B, θ, v]
  have hdqth11 : dqdth G B θ v 1 1 = 1 / 2 := by
    rw [dqdth_apply, sum_erase_eq_sub_univ_local, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdq00 : dqdv G B θ v 0 0 = 13 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ_local, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hdq01 : dqdv G B θ v 0 1 = -1 := by rw [dqdv_apply]; simp [G, B, θ, v]
  have hdq10 : dqdv G B θ v 1 0 = -1 := by rw [dqdv_apply]; simp [G, B, θ, v]
  have hdq11 : dqdv G B θ v 1 1 = 13 := by
    rw [dqdv_apply, sum_erase_eq_sub_univ_local, Fin.sum_univ_three]; simp [G, B, θ, v]; norm_num
  have hActCol : gershgorinActiveColCond (dqdvSub G B θ v Bset) (fun i ↦ v i)
      (fun i ↦ reactivePower G B θ v i) := by
    rintro ⟨i, hi⟩
    rw [sum_erase_eq_sub_univ_local, sum_univ_pair_fin3_local]
    rcases mem_pair_fin3_local hi with rfl | rfl
    · simp only [dqdvSub_apply]; rw [hdq00, hdq10, hq0]; simp [v]; norm_num
    · simp only [dqdvSub_apply]; rw [hdq01, hdq11, hq1]; simp [v]; norm_num
  have hActRow : gershgorinActiveRowCond (dqdvSub G B θ v Bset) (fun i ↦ v i)
      (fun i ↦ reactivePower G B θ v i) := by
    rintro ⟨i, hi⟩
    rw [sum_erase_eq_sub_univ_local, sum_univ_pair_fin3_local]
    rcases mem_pair_fin3_local hi with rfl | rfl
    · simp only [dqdvSub_apply]; rw [hdq00, hdq01, hq0]; simp [v]; norm_num
    · simp only [dqdvSub_apply]; rw [hdq10, hdq11, hq1]; simp [v]; norm_num
  have hReactCol : gershgorinReactiveColCond (dpdvSub G B θ v Bset) (fun i ↦ v i)
      (fun i ↦ activePower G B θ v i) := by
    rintro ⟨i, hi⟩
    rw [sum_erase_eq_sub_univ_local, sum_univ_pair_fin3_local]
    rcases mem_pair_fin3_local hi with rfl | rfl
    · simp only [dpdvSub_apply]; rw [hdp00, hdp10, hp0]; simp [v]; norm_num
    · simp only [dpdvSub_apply]; rw [hdp01, hdp11, hp1]; simp [v]; norm_num
  have hReactRow : gershgorinReactiveRowCond (dpdvSub G B θ v Bset) (fun i ↦ v i)
      (fun i ↦ activePower G B θ v i) := by
    rintro ⟨i, hi⟩
    rw [sum_erase_eq_sub_univ_local, sum_univ_pair_fin3_local]
    rcases mem_pair_fin3_local hi with rfl | rfl
    · simp only [dpdvSub_apply]; rw [hdp00, hdp01, hp0]; simp [v]; norm_num
    · simp only [dpdvSub_apply]; rw [hdp10, hdp11, hp1]; simp [v]; norm_num
  let invA11 : Matrix ↥Bset ↥Bset ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then -(5 / 24 : ℝ) else (1 / 24 : ℝ)
  have hA11_mul : dpdthSub G B θ v Bset * invA11 = 1 := by
    refine matrix_pair_ext_local ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, sum_univ_pair_fin3_local, dpdthSub_apply, hdpth00, dpdthSub_apply,
        hdpth01]
      simp [invA11]; norm_num
    · rw [Matrix.mul_apply, sum_univ_pair_fin3_local, dpdthSub_apply, hdpth00, dpdthSub_apply,
        hdpth01]
      simp [invA11]; norm_num
    · rw [Matrix.mul_apply, sum_univ_pair_fin3_local, dpdthSub_apply, hdpth10, dpdthSub_apply,
        hdpth11]
      simp [invA11]; norm_num
    · rw [Matrix.mul_apply, sum_univ_pair_fin3_local, dpdthSub_apply, hdpth10, dpdthSub_apply,
        hdpth11]
      simp [invA11]; norm_num
  obtain ⟨hA11_unit, hA11_inv⟩ := isUnit_and_inv_eq_of_mul_eq_one_local hA11_mul
  let invA22 : Matrix ↥Bset ↥Bset ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (13 / 168 : ℝ) else (1 / 168 : ℝ)
  have hA22_mul : dqdvSub G B θ v Bset * invA22 = 1 := by
    refine matrix_pair_ext_local ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, sum_univ_pair_fin3_local, dqdvSub_apply, hdq00, dqdvSub_apply, hdq01]
      simp [invA22]; norm_num
    · rw [Matrix.mul_apply, sum_univ_pair_fin3_local, dqdvSub_apply, hdq00, dqdvSub_apply, hdq01]
      simp [invA22]; norm_num
    · rw [Matrix.mul_apply, sum_univ_pair_fin3_local, dqdvSub_apply, hdq10, dqdvSub_apply, hdq11]
      simp [invA22]; norm_num
    · rw [Matrix.mul_apply, sum_univ_pair_fin3_local, dqdvSub_apply, hdq10, dqdvSub_apply, hdq11]
      simp [invA22]; norm_num
  obtain ⟨hA22_unit, hA22_inv⟩ := isUnit_and_inv_eq_of_mul_eq_one_local hA22_mul
  have hRank : HasFullRankDiagonalBlocks (dqdvSub G B θ v Bset) (fun i ↦ v i)
      (fun i ↦ reactivePower G B θ v i) :=
    hasFullRankDiagonalBlocks_iff_isUnit.mpr
      ⟨hA22_unit, by rwa [phaselessDpdth_sub_eq_dpdthSub]⟩
  have hsumB : ∀ g : ↥Bset → ℝ,
      (∑ k : ↥Bset, g k) = g ⟨0, by simp [Bset]⟩ + g ⟨1, by simp [Bset]⟩ :=
    sum_univ_pair_fin3_local
  have hnorm_AB :
      ‖(phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i)
          (fun i ↦ reactivePower G B θ v i))⁻¹ * dpdvSub G B θ v Bset‖ < 1 := by
    rw [phaselessDpdth_sub_eq_dpdthSub]
    have hle : ‖(dpdthSub G B θ v Bset)⁻¹ * dpdvSub G B θ v Bset‖ ≤ (1 / 2 : ℝ) := by
      refine l2_opNorm_le_of_sum_sq_le_local _ (by norm_num) ?_
      rw [hA11_inv, sum_sq_pair_fin3_local]
      simp only [Matrix.mul_apply, hsumB, dpdvSub_apply, invA11, Matrix.of_apply]
      norm_num [hdp00, hdp01, hdp10, hdp11]
    linarith
  have hnorm_DC :
      ‖(dqdvSub G B θ v Bset)⁻¹ *
          phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i)
            (fun i ↦ activePower G B θ v i)‖ < 1 := by
    rw [phaselessDqdth_sub_eq_dqdthSub]
    have hle : ‖(dqdvSub G B θ v Bset)⁻¹ * dqdthSub G B θ v Bset‖ ≤ (1 / 2 : ℝ) := by
      refine l2_opNorm_le_of_sum_sq_le_local _ (by norm_num) ?_
      rw [hA22_inv, sum_sq_pair_fin3_local]
      simp only [Matrix.mul_apply, hsumB, dqdthSub_apply, invA22, Matrix.of_apply]
      norm_num [hdqth00, hdqth01, hdqth10, hdqth11]
    linarith
  have hnorm_CA :
      ‖phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i) (fun i ↦ activePower G B θ v i) *
          (phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i)
            (fun i ↦ reactivePower G B θ v i))⁻¹‖ < 1 := by
    rw [phaselessDpdth_sub_eq_dpdthSub, phaselessDqdth_sub_eq_dqdthSub]
    have hle : ‖dqdthSub G B θ v Bset * (dpdthSub G B θ v Bset)⁻¹‖ ≤ (1 / 2 : ℝ) := by
      refine l2_opNorm_le_of_sum_sq_le_local _ (by norm_num) ?_
      rw [hA11_inv, sum_sq_pair_fin3_local]
      simp only [Matrix.mul_apply, hsumB, dqdthSub_apply, invA11, Matrix.of_apply]
      norm_num [hdqth00, hdqth01, hdqth10, hdqth11]
    linarith
  have hnorm_BD : ‖dpdvSub G B θ v Bset * (dqdvSub G B θ v Bset)⁻¹‖ < 1 := by
    have hle : ‖dpdvSub G B θ v Bset * (dqdvSub G B θ v Bset)⁻¹‖ ≤ (1 / 2 : ℝ) := by
      refine l2_opNorm_le_of_sum_sq_le_local _ (by norm_num) ?_
      rw [hA22_inv, sum_sq_pair_fin3_local]
      simp only [Matrix.mul_apply, hsumB, dpdvSub_apply, invA22, Matrix.of_apply]
      norm_num [hdp00, hdp01, hdp10, hdp11]
    linarith
  obtain ⟨hJ_unit, hJ_rank, _⟩ :=
    thm2_jacobian_nonsingular_and_unique_recovery G B θ v Bset hRank
      (Or.inl ⟨hnorm_AB, hnorm_DC⟩)
  have hdpne : dp ≠ 0 := fun h ↦ by
    have h0 : dp ⟨0, by simp [Bset]⟩ = 0 := congrFun h ⟨0, by simp [Bset]⟩
    simp only [dp, Pi.add_apply, Matrix.mulVec, dotProduct, hsumB,
      dpdthSub_apply, dpdvSub_apply, dtheta, dv] at h0
    rw [hdpth00, hdpth01, hdp00, hdp01] at h0
    norm_num at h0
  have hdqne : dq ≠ 0 := fun h ↦ by
    have h0 : dq ⟨0, by simp [Bset]⟩ = 0 := congrFun h ⟨0, by simp [Bset]⟩
    simp only [dq, Pi.add_apply, Matrix.mulVec, dotProduct, hsumB,
      dqdthSub_apply, dqdvSub_apply, dtheta, dv] at h0
    rw [hdqth00, hdqth01, hdq00, hdq01] at h0
    norm_num at h0
  have hdvne : dv ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, by simp [Bset]⟩; norm_num [dv] at h0
  have hdthne : dtheta ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, by simp [Bset]⟩; norm_num [dtheta] at h0
  have hJ_mul : powerFlowJacobian G B θ v Bset *ᵥ Sum.elim dtheta dv = Sum.elim dp dq := by
    rw [powerFlowJacobian_def, Matrix.fromBlocks_mulVec]
    rfl
  obtain ⟨hActRec, hReactRec, _⟩ :=
    thm1_active_eq_reactive_recovery_on_busSubset G B θ v Bset (fun i _ ↦ hv i)
      (Or.inl hActCol) (Or.inl hReactCol) rfl rfl
  refine ⟨G, B, θ, v, Bset, dp, dq, dv, dtheta, hG, hB, ⟨0, by simp [Bset]⟩, hBne, hv,
    hdpne, hdqne, hdvne, hdthne,
    ⟨⟨0, by simp [Bset]⟩, ⟨1, by simp [Bset]⟩, by decide,
      by rw [dpdthSub_apply, hdpth01]; norm_num⟩,
    ⟨⟨0, by simp [Bset]⟩, ⟨1, by simp [Bset]⟩, by decide,
      by rw [dqdvSub_apply, hdq01]; norm_num⟩,
    hActCol, hActRow, hReactCol, hReactRow, hRank,
    ⟨hnorm_AB, hnorm_DC⟩, ⟨hnorm_CA, hnorm_BD⟩, hJ_unit, hJ_rank, hJ_mul, hActRec, hReactRec⟩

end Papers.arxiv_2305_09661
