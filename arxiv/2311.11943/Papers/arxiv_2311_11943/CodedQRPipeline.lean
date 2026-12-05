module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Minh Nguyen, Iain Weissburg, Haewon
   Jeong, "Coded Computing for Fault-Tolerant Parallel QR Decomposition", arXiv:2311.11943 (v1),
   https://arxiv.org/abs/2311.11943. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11943.BlockMGS
public import Papers.arxiv_2311_11943.ChecksumPreservation
public import Papers.arxiv_2311_11943.EncodingAndMDS
public import Papers.arxiv_2311_11943.InNodeStorage
public import Papers.arxiv_2311_11943.OverheadAnalysis
public import Papers.arxiv_2311_11943.PostOrthogonalization
public import Papers.arxiv_2311_11943.SequentialMGS

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Coded Parallel QR Pipelines, Example C.1, Failure Patterns, and Joint Non-Vacuity

This module integrates the encoding, Modified Gram-Schmidt (sequential and block/parallel),
two-way checksum preservation, erasure recovery (out-of-node and in-node), sparse
post-orthogonalization, semi-random `Unif(0, 1)` MDS generator theory, MPI overhead bounds, the
concrete worked Example C.1, and the Figure 7.1 reverse-diagonal failure-injection model from Quang
Minh Nguyen, Iain Weissburg, and Haewon Jeong, *"Coded Computing for Fault-Tolerant Parallel QR
Decomposition"* (`arXiv:2311.11943v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_11943.exampleC1Gh`, `exampleC1Gv`,
  `exampleC1_encoding_recovery_and_decoding`, `exampleC1_transposed_subscript_counterexample`:
  worked `2 × 2` (`f = 1`, `p_r = p_c = 2`) encoding, iteration-1 node-failure recovery,
  iteration-3 decoding, post-orthogonalization `G₀ = [1 + g₁, v; v, -1]`, linear-system solve, and
  counterexample to the transposed subscript typo `$Q_{12}$` vs `$Q_{21}$`.
* `Papers.arxiv_2311_11943.exists_outOfNode_row_recovery`, `horizKroneckerGen`,
  `outOfNode_coded_seqMGS_pipeline`, `outOfNode_coded_blockMGS_pipeline`,
  `outOfNode_coded_blockMGS_pipeline_prob_one`, `inNode_coded_blockMGS_pipeline_prob_one`:
  end-to-end fault-tolerant coded sequential and parallel QR pipelines with per-iteration `f`-node
  recovery, post-orthogonalization, and exact linear-system solving.
* `Papers.arxiv_2311_11943.reverseDiagFailureSet`, `card_row_reverseDiagFailureSet`,
  `card_col_reverseDiagFailureSet`, `card_reverseDiagFailureSet`, `reverseDiagFailureSet_six_two`:
  Figure 7.1 reverse-diagonal failure pattern with exact row/column failure count `f` and total
  grid failure count `f * p`.
* `Papers.arxiv_2311_11943.joint_nonvacuity_witness_24000_8_8_2`: intended-domain experimental
  grid `(n, p_r, p_c, b, f) = (24000, 8, 8, 3000, 2)` jointly instantiating out-of-node and in-node
  coded PBMGS, semi-random MDS (`2 * K = 8 ≤ 8`), reverse-diagonal failures, and overhead bounds.

## Source correspondence

* Appendix C (`ex_article.tex:770-827`, Example C.1,
  `\eqref{eq:A_example}`): `exampleC1Gh`, `exampleC1Gv`,
  `exampleC1_encoding_recovery_and_decoding`, `exampleC1_transposed_subscript_counterexample`.
* Section 3.5 (`sysmod.tex:215-236`), Section 4 (`in_node.tex:160-228`), and Section 5
  (`q_factor_protection.tex:85-208, 326-334`): `exists_outOfNode_row_recovery`,
  `horizKroneckerGen`, `outOfNode_coded_seqMGS_pipeline`, `outOfNode_coded_blockMGS_pipeline`,
  `outOfNode_coded_blockMGS_pipeline_prob_one`, `inNode_coded_blockMGS_pipeline_prob_one`.
* Section 7.1 (`experiment.tex:7-12, 28-30`, Figure 7.1 `\label{fig:fail-pattern}`,
  `images/fail_pattern2.png`): `reverseDiagFailureSet`, `card_row_reverseDiagFailureSet`,
  `card_col_reverseDiagFailureSet`, `card_reverseDiagFailureSet`, `reverseDiagFailureSet_six_two`,
  `joint_nonvacuity_witness_24000_8_8_2`.

## Formalization Notes

1. In Appendix C (`ex_article.tex:812`, Example C.1), the vertical checksum and recovery formulas
   for the first column of $Q^{(1)}$ write $Q_{31} = g_1 Q_{11} + v Q_{12}$ and
   $Q_{11} = \frac{1}{g_1}(Q_{31} - v Q_{12})$ with a transposed subscript $Q_{12}$ instead of the
   second-row, first-column entry $Q_{21}$ displayed in `ex_article.tex:806`. On the full-rank
   matrix $A = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$ with $v = \frac{1}{2} \in (0, 1)$,
   `exampleC1_transposed_subscript_counterexample` proves that $\frac{1}{g_1}(Q_{31} - v Q_{12})
   \neq Q_{11}$ under `seqMGSQ A_tilde 1` (which matches the displayed matrix in
   `ex_article.tex:806`) and under `seqMGSQ A_tilde 3`, whereas
   `exampleC1_encoding_recovery_and_decoding` proves exact recovery with $Q_{21}$ (`Q_iter1 1 0`).
-/

public section

namespace Papers.arxiv_2311_11943

open PaperLib.Matrix
open scoped Matrix

/-! ### 1. Worked Example C.1 (`f = 1`, `n = p_r = p_c = 2`) -/

section ExampleC1

/-- Horizontal checksum generator `G_h = [1; 1] : Matrix (Fin 2) (Fin 1) ℝ` in Example C.1
(written row-wise as `[1, 1]` in `ex_article.tex:783` and multiplied on the right as `A G_h` in
`\eqref{eq:A_example}`). -/
def exampleC1Gh : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

theorem exampleC1Gh_def : exampleC1Gh = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp] theorem exampleC1Gh_apply (i : Fin 2) (j : Fin 1) : exampleC1Gh i j = 1 := by rfl

/-- Semi-random vertical checksum generator `G_v = [-1/2 v^2, v] : Matrix (Fin 1) (Fin 2) ℝ` in
Example C.1 for scalar parameter `v : ℝ`. -/
noncomputable def exampleC1Gv (v : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  semiRandomNodeGen (by decide : 1 ≤ 2) (Matrix.of fun _ _ ↦ v)

theorem exampleC1Gv_def (v : ℝ) :
    exampleC1Gv v = semiRandomNodeGen (by decide : 1 ≤ 2) (Matrix.of fun _ _ ↦ v) := by rfl

/-- Explicit entries of `exampleC1Gv v` and total nonsingularity of `exampleC1Gh` and
`exampleC1Gv v` when `v ≠ 0`. -/
theorem exampleC1_generators_mds {v : ℝ} (hv : v ≠ 0) :
    IsTotallyNonsingular exampleC1Gh ∧
    exampleC1Gv v 0 0 = -(1 / 2 : ℝ) * v ^ 2 ∧
    exampleC1Gv v 0 1 = v ∧
    IsTotallyNonsingular (exampleC1Gv v) := by
  have hGh : IsTotallyNonsingular exampleC1Gh := by
    rw [isTotallyNonsingular_def]
    intro k r c
    have hk : k ≤ 1 := by simpa using Fintype.card_le_of_embedding c
    interval_cases k
    · simp
    · rw [Matrix.det_fin_one, Matrix.submatrix_apply, exampleC1Gh_apply]
      exact isUnit_one
  have hsplit0 : (0 : Fin 2) = finSplitEquiv (by decide : 1 ≤ 2) (Sum.inl 0) := by
    ext; rw [finSplitEquiv_inl_val]; rfl
  have hsplit1 : (1 : Fin 2) = finSplitEquiv (by decide : 1 ≤ 2) (Sum.inr 0) := by
    ext; rw [finSplitEquiv_inr_val]; rfl
  have hGv0 : exampleC1Gv v 0 0 = -(1 / 2 : ℝ) * v ^ 2 := by
    rw [exampleC1Gv_def, semiRandomNodeGen_def, hsplit0, vertGenMatrix_apply_inl]
    simp [Matrix.mul_apply]
    ring
  have hGv1 : exampleC1Gv v 0 1 = v := by
    rw [exampleC1Gv_def, semiRandomNodeGen_def, hsplit1, vertGenMatrix_apply_inr]
    simp
  have hGv_tns : IsTotallyNonsingular (exampleC1Gv v) := by
    rw [isTotallyNonsingular_def]
    intro k r c
    have hk : k ≤ 1 := by simpa using Fintype.card_le_of_embedding r
    interval_cases k
    · simp
    · rw [Matrix.det_fin_one, Matrix.submatrix_apply, Fin.eq_zero (r 0)]
      rcases Fin.exists_fin_two.mp ⟨c 0, rfl⟩ with hc0 | hc1
      · rw [hc0, hGv0]
        exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hv)).isUnit
      · rw [hc1, hGv1]
        exact hv.isUnit
  exact ⟨hGh, hGv0, hGv1, hGv_tns⟩

/-- Complete formalization of Appendix C Example C.1 (`f = 1`, `n = p_r = p_c = 2`): encoding
formulas `\eqref{eq:A_example}`, iteration-1 structure and `Π(1, 1)` node-failure recovery (with
repaired subscript `Q_iter1 1 0` for $Q_{21}$), iteration-3 systematic QR decoding with vanishing
third row of `R^{(3)}`, explicit `G₀ = [1 + g₁, v; v, -1]`, orthogonality of `G₀ * Q₁`, and
equivalence of `A *ᵥ x = b` with `R *ᵥ x = (G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b)`. -/
theorem exampleC1_encoding_recovery_and_decoding {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsUnit A.det) {v : ℝ} (hv : v ≠ 0) (x b : Fin 2 → ℝ) :
    let g₁ : ℝ := -(1 / 2 : ℝ) * v ^ 2
    let Gv := exampleC1Gv v
    let Gh := exampleC1Gh
    let A_tilde := encodedMatrix A Gv Gh
    let Q_iter1 := seqMGSQ A_tilde 1
    let R_iter1 := seqMGSR A_tilde 1
    let Q_iter3 := seqMGSQ A_tilde 3
    let R_iter3 := seqMGSR A_tilde 3
    let Q₁ := leftCols (topRows Q_iter3)
    let R := topRows (leftCols R_iter3)
    let G₀ := postOrthoMatrix (by decide : 1 ≤ 2) Gv
    -- 1. Encoding checksums (\eqref{eq:A_example})
    (A_tilde 0 2 = A 0 0 + A 0 1 ∧ A_tilde 1 2 = A 1 0 + A 1 1 ∧
      A_tilde 2 0 = g₁ * A 0 0 + v * A 1 0 ∧ A_tilde 2 1 = g₁ * A 0 1 + v * A 1 1 ∧
      A_tilde 2 2 = g₁ * A_tilde 0 2 + v * A_tilde 1 2) ∧
    -- 2. Iteration-1 matrix view and processor Π(1, 1) failure recovery
    (Q_iter1 0 1 = A 0 1 ∧ Q_iter1 1 1 = A 1 1 ∧ Q_iter1 2 1 = A_tilde 2 1 ∧
      (∀ j : Fin (2 + 1), R_iter1 1 j = 0 ∧ R_iter1 2 j = 0) ∧
      Q_iter1 2 0 = g₁ * Q_iter1 0 0 + v * Q_iter1 1 0 ∧
      R_iter1 0 2 = R_iter1 0 0 + R_iter1 0 1 ∧
      Q_iter1 0 0 = g₁⁻¹ * (Q_iter1 2 0 - v * Q_iter1 1 0) ∧
      R_iter1 0 0 = R_iter1 0 2 - R_iter1 0 1) ∧
    -- 3. Iteration-3 decoding, G₀ = [1 + g₁, v; v, -1], and post-orthogonalized linear solve
    ((∀ j : Fin (2 + 1), R_iter3 2 j = 0) ∧ R_iter3 1 0 = 0 ∧
      A = Q₁ * R ∧
      G₀ 0 0 = 1 + g₁ ∧ G₀ 0 1 = v ∧ G₀ 1 0 = v ∧ G₀ 1 1 = -1 ∧
      (G₀ * Q₁).IsUnitaryCols ∧ R.IsUpperTriangular ∧ IsUnit R.det ∧
      (A *ᵥ x = b ↔ R *ᵥ x = (G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b)) ∧
      (A *ᵥ x = b ↔ x = R⁻¹ *ᵥ ((G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b)))) := by
  intro g₁ Gv Gh A_tilde Q_iter1 R_iter1 Q_iter3 R_iter3 Q₁ R G₀
  obtain ⟨_, hGv0, hGv1, _⟩ := exampleC1_generators_mds hv
  have hGv0' : Gv 0 0 = g₁ := hGv0
  have hGv1' : Gv 0 1 = v := hGv1
  have hg₁_ne : g₁ ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hv)
  -- Part 1: Encoding equations
  have henc02 : A_tilde 0 2 = A 0 0 + A 0 1 := by
    have h := congrFun (congrFun (topRows_rightCols_encodedMatrix A Gv Gh) 0) 0
    simpa [topRows_apply, rightCols_apply, Matrix.mul_apply, Fin.sum_univ_two, Gh, A_tilde] using h
  have henc12 : A_tilde 1 2 = A 1 0 + A 1 1 := by
    have h := congrFun (congrFun (topRows_rightCols_encodedMatrix A Gv Gh) 1) 0
    simpa [topRows_apply, rightCols_apply, Matrix.mul_apply, Fin.sum_univ_two, Gh, A_tilde] using h
  have henc20 : A_tilde 2 0 = g₁ * A 0 0 + v * A 1 0 := by
    have h := congrFun (congrFun (botRows_leftCols_encodedMatrix A Gv Gh) 0) 0
    simpa [botRows_apply, leftCols_apply, Matrix.mul_apply, Fin.sum_univ_two, hGv0', hGv1',
      A_tilde] using h
  have henc21 : A_tilde 2 1 = g₁ * A 0 1 + v * A 1 1 := by
    have h := congrFun (congrFun (botRows_leftCols_encodedMatrix A Gv Gh) 0) 1
    simpa [botRows_apply, leftCols_apply, Matrix.mul_apply, Fin.sum_univ_two, hGv0', hGv1',
      A_tilde] using h
  have henc22 : A_tilde 2 2 = g₁ * A_tilde 0 2 + v * A_tilde 1 2 := by
    have h := congrFun (congrFun (botRows_encodedMatrix A Gv Gh) 0) 2
    simpa [botRows_apply, topRows_apply, Matrix.mul_apply, Fin.sum_univ_two, hGv0', hGv1',
      A_tilde] using h
  -- Part 2: Iteration-1 structure and recovery
  have hQ1_col1 : ∀ m : Fin 3, Q_iter1 m 1 = A_tilde m 1 := fun m ↦
    congrFun (col_seqMGSQ_of_le A_tilde (1 : Fin 3) (by decide : 1 ≤ (1 : Fin 3).1)) m
  have hQ1_01 : Q_iter1 0 1 = A 0 1 := by
    have htop := congrFun (congrFun (topRows_leftCols_encodedMatrix A Gv Gh) 0) 1
    exact (hQ1_col1 0).trans (by simpa [topRows_apply, leftCols_apply, A_tilde] using htop)
  have hQ1_11 : Q_iter1 1 1 = A 1 1 := by
    have htop := congrFun (congrFun (topRows_leftCols_encodedMatrix A Gv Gh) 1) 1
    exact (hQ1_col1 1).trans (by simpa [topRows_apply, leftCols_apply, A_tilde] using htop)
  have hQ1_21 : Q_iter1 2 1 = A_tilde 2 1 := hQ1_col1 2
  have hR1_zero : ∀ j : Fin (2 + 1), R_iter1 1 j = 0 ∧ R_iter1 2 j = 0 := fun j ↦ by
    have h1 := seqMGSR_succ_of_ne A_tilde (by decide : 0 < 2 + 1) (by decide : (1 : Fin 3) ≠ 0) j
    have h2 := seqMGSR_succ_of_ne A_tilde (by decide : 0 < 2 + 1) (by decide : (2 : Fin 3) ≠ 0) j
    simp [R_iter1, h1, h2]
  obtain ⟨_, hQ1_chk, hR1_chk⟩ := lem_2way_checksum_seqMGS A Gv Gh 1
  have hQ1_rel : Q_iter1 2 0 = g₁ * Q_iter1 0 0 + v * Q_iter1 1 0 := by
    have h := congrFun (congrFun hQ1_chk 0) 0
    simpa [botRows_apply, topRows_apply, Matrix.mul_apply, Fin.sum_univ_two, hGv0', hGv1',
      Q_iter1, A_tilde] using h
  have hR1_rel : R_iter1 0 2 = R_iter1 0 0 + R_iter1 0 1 := by
    have h := congrFun (congrFun hR1_chk 0) 0
    simpa [rightCols_apply, leftCols_apply, Matrix.mul_apply, Fin.sum_univ_two, Gh,
      R_iter1, A_tilde] using h
  have hQ1_rec : Q_iter1 0 0 = g₁⁻¹ * (Q_iter1 2 0 - v * Q_iter1 1 0) := by
    rw [hQ1_rel]
    field_simp [hg₁_ne]
    ring
  have hR1_rec : R_iter1 0 0 = R_iter1 0 2 - R_iter1 0 1 := by linarith
  -- Part 3: Iteration-3 decoding, G₀ entries, and post-orthogonalized solve
  obtain ⟨_, hQ_unit, hR_tri, hR_det, _, hA_fac, hR_bot⟩ :=
    systematic_retrieval_seqMGS hA Gv Gh
  have hR3_row2 : ∀ j : Fin (2 + 1), R_iter3 2 j = 0 := fun j ↦ by
    simpa [botRows_apply, R_iter3, A_tilde] using congrFun (congrFun hR_bot 0) j
  have hR3_10 : R_iter3 1 0 = 0 :=
    isUpperTriangular_seqMGSR A_tilde 3 (by decide : (0 : Fin (2 + 1)) < 1)
  have hsplit0 : (0 : Fin 2) = finSplitEquiv (by decide : 1 ≤ 2) (Sum.inl 0) := by
    ext; rw [finSplitEquiv_inl_val]; rfl
  have hsplit1 : (1 : Fin 2) = finSplitEquiv (by decide : 1 ≤ 2) (Sum.inr 0) := by
    ext; rw [finSplitEquiv_inr_val]; rfl
  have hG0_00 : G₀ 0 0 = 1 + g₁ := by
    dsimp [G₀]; rw [hsplit0, postOrthoMatrix_apply_split]
    simp [vertGenLeft_apply, ← hsplit0, hGv0']
  have hG0_01 : G₀ 0 1 = v := by
    dsimp [G₀]; rw [hsplit0, hsplit1, postOrthoMatrix_apply_split]
    simp [vertGenRight_apply, ← hsplit1, hGv1']
  have hG0_10 : G₀ 1 0 = v := by
    dsimp [G₀]; rw [hsplit1, hsplit0, postOrthoMatrix_apply_split]
    simp [vertGenRight_apply, ← hsplit1, hGv1']
  have hG0_11 : G₀ 1 1 = -1 := by
    dsimp [G₀]; rw [hsplit1, postOrthoMatrix_apply_split]; simp
  have hGv_post :
      vertGenLeft (by decide : 1 ≤ 2) Gv =
        -(1 / 2 : ℝ) •
          (vertGenRight (by decide : 1 ≤ 2) Gv * (vertGenRight (by decide : 1 ≤ 2) Gv)ᵀ) :=
    semiRandomNodeGen_postOrtho (by decide : 1 ≤ 2) _
  have hG0Q_unit : (G₀ * Q₁).IsUnitaryCols :=
    (thm_G0 (by decide : 1 ≤ 2) Gv hGv_post Q₁ hQ_unit).1.1
  have hlin_iff :=
    (postOrtho_linear_system_iff (by decide : 1 ≤ 2) Gv hGv_post hA_fac hQ_unit x b).2.2.2
  have hsol_iff :=
    postOrtho_unique_solution (by decide : 1 ≤ 2) Gv hGv_post hA_fac hQ_unit hR_det x b
  exact ⟨⟨henc02, henc12, henc20, henc21, henc22⟩,
    ⟨hQ1_01, hQ1_11, hQ1_21, hR1_zero, hQ1_rel, hR1_rel, hQ1_rec, hR1_rec⟩,
    ⟨hR3_row2, hR3_10, hA_fac, hG0_00, hG0_01, hG0_10, hG0_11, hG0Q_unit, hR_tri, hR_det,
      hlin_iff, hsol_iff⟩⟩

/-- Concrete full-rank `2 × 2` counterexample with `v = 1 / 2 ∈ (0, 1)` showing that the transposed
subscript `$Q_{12}$` (`0 1`) in `ex_article.tex:812` fails to recover `Q_{11}` (`0 0`) under
`seqMGSQ A_tilde 1` (which coincides with the displayed matrix in `ex_article.tex:806`) and under
`seqMGSQ A_tilde 3`. -/
theorem exampleC1_transposed_subscript_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 1
    let v : ℝ := 1 / 2
    let g₁ : ℝ := -(1 / 2 : ℝ) * v ^ 2
    let A_tilde := encodedMatrix A (exampleC1Gv v) exampleC1Gh
    let Q1 := seqMGSQ A_tilde 1
    let Q3 := seqMGSQ A_tilde 3
    IsUnit A.det ∧ 0 < v ∧ v < 1 ∧
      Q1 0 1 = A 0 1 ∧
      g₁⁻¹ * (Q1 2 0 - v * Q1 0 1) ≠ Q1 0 0 ∧
      g₁⁻¹ * (Q3 2 0 - v * Q3 0 1) ≠ Q3 0 0 := by
  intro A v g₁ A_tilde Q1 Q3
  have hAdet : IsUnit A.det := by rw [Matrix.det_fin_two]; norm_num [A]
  have hv0 : 0 < v := by norm_num [v]
  have hv1 : v < 1 := by norm_num [v]
  have hg₁ : g₁ = -1 / 8 := by norm_num [g₁, v]
  have hg₁_ne : g₁ ≠ 0 := by rw [hg₁]; norm_num
  have hex := exampleC1_encoding_recovery_and_decoding hAdet hv0.ne' 0 0
  have hQ1_01_eq_A : Q1 0 1 = A 0 1 := hex.2.1.1
  have hQ1_rec : Q1 0 0 = g₁⁻¹ * (Q1 2 0 - v * Q1 1 0) := hex.2.1.2.2.2.2.2.2.1
  have hA00_t : A_tilde 0 0 = 1 := by
    have htop := congrFun (congrFun (topRows_leftCols_encodedMatrix A (exampleC1Gv v) exampleC1Gh)
      0) 0
    simpa [topRows_apply, leftCols_apply, A_tilde, A] using htop
  have hA10_t : A_tilde 1 0 = 1 := by
    have htop := congrFun (congrFun (topRows_leftCols_encodedMatrix A (exampleC1Gv v) exampleC1Gh)
      1) 0
    simpa [topRows_apply, leftCols_apply, A_tilde, A] using htop
  have hnorm_pos : 0 < colL2Norm (A_tilde.col 0) := by
    rw [colL2Norm_pos_iff]
    intro h0
    have h00 : A_tilde 0 0 = 0 := congrFun h0 0
    linarith
  have hQ1_10_pos : 0 < Q1 1 0 := by
    have hcol := congrFun (col_seqMGSQ_succ_self A_tilde (0 : Fin 3)) 1
    dsimp at hcol
    change 0 < (seqMGSQ A_tilde 1).col 0 1
    rw [Matrix.col_apply, hcol, seqMGSU_zero, hA10_t, mul_one, inv_pos]
    exact hnorm_pos
  have hA01 : A 0 1 = 0 := by simp [A]
  have hQ1_01 : Q1 0 1 = 0 := hQ1_01_eq_A.trans hA01
  have hfail1 : g₁⁻¹ * (Q1 2 0 - v * Q1 0 1) ≠ Q1 0 0 := by
    rw [hQ1_01, hQ1_rec]
    intro heq
    have hsub := mul_left_cancel₀ (inv_ne_zero hg₁_ne) heq
    have hvQ : v * Q1 1 0 = 0 := by linarith
    have : 0 < v * Q1 1 0 := mul_pos hv0 hQ1_10_pos
    linarith
  have hQ3_col0 : ∀ m : Fin 3, Q3 m 0 = Q1 m 0 := fun m ↦ by
    have hc := congrFun (col_seqMGSQ_of_gt A_tilde (0 : Fin 3) (by decide : (0 : Fin 3).1 < 3)) m
    simpa [Q3, Q1, Matrix.col_apply] using hc
  have hQ3_01_le : Q3 0 1 ≤ 0 := by
    have hcol1 : Q3 0 1 = (colL2Norm ((seqMGSU A_tilde 1).col 1))⁻¹ * seqMGSU A_tilde 1 0 1 := by
      have hc := congrFun (col_seqMGSQ_of_gt A_tilde (1 : Fin 3) (by decide : (1 : Fin 3).1 < 3)) 0
      have hs := congrFun (col_seqMGSQ_succ_self A_tilde (1 : Fin 3)) 0
      simpa [Q3, Matrix.col_apply] using hc.trans hs
    have hU01 : seqMGSU A_tilde 1 0 1 ≤ 0 := by
      rw [seqMGSU_succ_of_lt A_tilde (by decide : 0 < 3)]
      simp only [Matrix.of_apply, show (⟨0, by decide⟩ : Fin 3) < 1 by decide, ↓reduceIte,
        seqMGSU_zero]
      have hA01_t : A_tilde 0 1 = 0 := by
        have htop := congrFun (congrFun (topRows_leftCols_encodedMatrix A (exampleC1Gv v)
          exampleC1Gh) 0) 1
        simpa [topRows_apply, leftCols_apply, A_tilde, A] using htop
      have hA11_t : A_tilde 1 1 = 1 := by
        have htop := congrFun (congrFun (topRows_leftCols_encodedMatrix A (exampleC1Gv v)
          exampleC1Gh) 1) 1
        simpa [topRows_apply, leftCols_apply, A_tilde, A] using htop
      have hA20_t : A_tilde 2 0 = 3 / 8 := by
        have hbot := hex.1.2.2.1
        have hA00 : A 0 0 = 1 := by simp [A]
        have hA10 : A 1 0 = 1 := by simp [A]
        dsimp [A_tilde] at hbot ⊢
        rw [hbot, hA00, hA10]; norm_num [v]
      have hA21_t : A_tilde 2 1 = 1 / 2 := by
        have hbot := hex.1.2.2.2.1
        have hA11 : A 1 1 = 1 := by simp [A]
        dsimp [A_tilde] at hbot ⊢
        rw [hbot, hA01, hA11]; norm_num [v]
      let c0 := (colL2Norm (A_tilde.col 0))⁻¹
      change A_tilde 0 1 -
        dotProduct (c0 • A_tilde.col 0) (A_tilde.col 1) * (c0 • A_tilde.col 0) 0 ≤ 0
      rw [hA01_t, sub_nonpos]
      have hc0_nn : 0 ≤ c0 := inv_nonneg.mpr hnorm_pos.le
      have hdot_eq : dotProduct (c0 • A_tilde.col 0) (A_tilde.col 1) =
          c0 * A_tilde 0 0 * A_tilde 0 1 +
            (c0 * A_tilde 1 0 * A_tilde 1 1 + c0 * A_tilde 2 0 * A_tilde 2 1) := by
        simp [dotProduct, Fin.sum_univ_three, Matrix.col_apply]; ring
      have hq0_eq : (c0 • A_tilde.col 0) 0 = c0 * 1 := by
        simp [Matrix.col_apply, hA00_t]
      rw [hdot_eq, hq0_eq, hA00_t, hA10_t, hA20_t, hA01_t, hA11_t, hA21_t]
      positivity
    rw [hcol1]
    exact mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (colL2Norm_nonneg _)) hU01
  have hfail3 : g₁⁻¹ * (Q3 2 0 - v * Q3 0 1) ≠ Q3 0 0 := by
    rw [hQ3_col0 2, hQ3_col0 0, hQ1_rec]
    intro heq
    have hsub := mul_left_cancel₀ (inv_ne_zero hg₁_ne) heq
    have hv_eq : v * Q3 0 1 = v * Q1 1 0 := by linarith
    have hle : v * Q3 0 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv0.le hQ3_01_le
    have hgt : 0 < v * Q1 1 0 := mul_pos hv0 hQ1_10_pos
    linarith
  exact ⟨hAdet, hv0, hv1, hQ1_01_eq_A, hfail1, hfail3⟩

end ExampleC1

/-! ### 2. End-to-End Out-of-Node and In-Node Coded Parallel QR Pipelines -/

section CodedPipelines

/-- Horizontal row-block erasure recovery dual to `exists_outOfNode_column_recovery`: when
`GhTilde : Matrix (Fin p_c) (Fin f) F` is totally nonsingular and horizontal checksum blocks satisfy
`C_blk j = ∑ s : Fin p_c, GhTilde s j • A_blk s`, any `≤ f` node failures across the `p_c + f`
processors in a row are recovered exactly. -/
theorem exists_outOfNode_row_recovery {F : Type*} [Field F] {f p_c b_r b_c : ℕ}
    {GhTilde : Matrix (Fin p_c) (Fin f) F} (hMDS : IsTotallyNonsingular GhTilde)
    (A_blk : Fin p_c → Matrix (Fin b_r) (Fin b_c) F)
    (C_blk : Fin f → Matrix (Fin b_r) (Fin b_c) F)
    (hC : ∀ j : Fin f, C_blk j = ∑ s : Fin p_c, GhTilde s j • A_blk s)
    (A_fail : Finset (Fin p_c)) (C_fail : Finset (Fin f)) (hf : A_fail.card + C_fail.card ≤ f) :
    ∃ (C_sub : Finset (Fin f)) (_ : C_sub ⊆ C_failᶜ) (e : A_fail ≃ C_sub),
      let Ghat := erasureSubmatrix GhTildeᵀ e
      IsUnit Ghat.det ∧
      ∀ t : A_fail,
        A_blk t.1 =
          ∑ j : A_fail, Ghat⁻¹ t j • C_blk (e j).1 -
            ∑ l ∈ A_failᶜ, (∑ j : A_fail, Ghat⁻¹ t j * GhTilde l (e j).1) • A_blk l := by
  have hMDS_T : IsTotallyNonsingular GhTildeᵀ :=
    (isTotallyNonsingular_transpose_iff GhTilde).mpr hMDS
  exact exists_outOfNode_column_recovery hMDS_T A_blk C_blk hC A_fail C_fail hf

/-- Flattened `(p_c * b_c) × (f * b_c)` Kronecker horizontal checksum generator
`G_h = G̃_h ⊗ I_{b_c}` reindexed along `finProdFinEquiv`. -/
def horizKroneckerGen {R : Type*} [Semiring R] {p_c f : ℕ}
    (GhTilde : Matrix (Fin p_c) (Fin f) R) (b_c : ℕ) :
    Matrix (Fin (p_c * b_c)) (Fin (f * b_c)) R :=
  (kroneckerHorizGen GhTilde b_c).reindex finProdFinEquiv finProdFinEquiv

theorem horizKroneckerGen_def {R : Type*} [Semiring R] {p_c f : ℕ}
    (GhTilde : Matrix (Fin p_c) (Fin f) R) (b_c : ℕ) :
    horizKroneckerGen GhTilde b_c =
      (kroneckerHorizGen GhTilde b_c).reindex finProdFinEquiv finProdFinEquiv := by rfl

/-- End-to-end deterministic coded sequential MGS + post-orthogonalization + linear-solve pipeline
on `n = p_r * b_r` rows/columns. -/
theorem outOfNode_coded_seqMGS_pipeline {f p_r b_r d : ℕ} (hf : f ≤ p_r)
    (Vtilde : Matrix (Fin f) (Fin (p_r - f)) ℝ) (Gh : Matrix (Fin (p_r * b_r)) (Fin d) ℝ)
    {A : Matrix (Fin (p_r * b_r)) (Fin (p_r * b_r)) ℝ} (hA : IsUnit A.det) :
    let hfb : f * b_r ≤ p_r * b_r := Nat.mul_le_mul_right b_r hf
    let Gv := semiRandomKroneckerGen hf Vtilde b_r
    let A_tilde := encodedMatrix A Gv Gh
    let N := p_r * b_r + d
    let Q₁ := leftCols (topRows (seqMGSQ A_tilde N))
    let R := topRows (leftCols (seqMGSR A_tilde N))
    let G₀ := postOrthoMatrix hfb Gv
    (∀ t : ℕ,
      botRows (seqMGSU A_tilde t) = Gv * topRows (seqMGSU A_tilde t) ∧
      botRows (seqMGSQ A_tilde t) = Gv * topRows (seqMGSQ A_tilde t) ∧
      rightCols (seqMGSR A_tilde t) = leftCols (seqMGSR A_tilde t) * Gh) ∧
    A = Q₁ * R ∧
    botRows (seqMGSR A_tilde N) = 0 ∧
    G₀ * A = (G₀ * Q₁) * R ∧
    (G₀ * Q₁).IsUnitaryCols ∧
    R.IsUpperTriangular ∧
    IsUnit R.det ∧
    ∀ x b_vec : Fin (p_r * b_r) → ℝ,
      (A *ᵥ x = b_vec ↔ R *ᵥ x = (G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b_vec)) ∧
      (A *ᵥ x = b_vec ↔ x = R⁻¹ *ᵥ ((G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b_vec))) := by
  intro hfb Gv A_tilde N Q₁ R G₀
  have hGv_post := semiRandomKroneckerGen_postOrtho hf Vtilde b_r
  obtain ⟨_, hQ_unit, hR_tri, hR_det, _, hA_fac, hR_bot⟩ :=
    systematic_retrieval_seqMGS hA Gv Gh
  obtain ⟨hGA, hG0Q, _⟩ := postOrtho_qr_factorization hfb Gv hGv_post hA_fac hQ_unit hR_tri
  refine ⟨lem_2way_checksum_seqMGS A Gv Gh, hA_fac, hR_bot, hGA, hG0Q, hR_tri, hR_det,
    fun x b_vec ↦ ⟨?_, ?_⟩⟩
  · exact (postOrtho_linear_system_iff hfb Gv hGv_post hA_fac hQ_unit x b_vec).2.2.2
  · exact postOrtho_unique_solution hfb Gv hGv_post hA_fac hQ_unit hR_det x b_vec

/-- End-to-end deterministic coded Block / Parallel MGS + post-orthogonalization + linear-solve
pipeline on a 2D processor grid (`n = p * b`), including two-way checksum invariants at every block
step `t`, systematic retrieval after `p + f` block steps, sparse post-orthogonalization, and exact
linear-system solving. -/
theorem outOfNode_coded_blockMGS_pipeline {f p b : ℕ} (hf : f ≤ p)
    (Vtilde : Matrix (Fin f) (Fin (p - f)) ℝ) (GhTilde : Matrix (Fin p) (Fin f) ℝ)
    {A : Matrix (Fin (p * b)) (Fin (p * b)) ℝ} (hA : IsUnit A.det) :
    let hfb : f * b ≤ p * b := Nat.mul_le_mul_right b hf
    let Gv := semiRandomKroneckerGen hf Vtilde b
    let Gh := horizKroneckerGen GhTilde b
    let A_tilde := encodedMatrix A Gv Gh
    let Q₁ := leftCols (topRows (blockMGSQ A_tilde b (p + f)))
    let R := topRows (leftCols (blockMGSR A_tilde b (p + f)))
    let G₀ := postOrthoMatrix hfb Gv
    (∀ t : ℕ,
      botRows (blockMGSQ A_tilde b t) = Gv * topRows (blockMGSQ A_tilde b t) ∧
      rightCols (blockMGSR A_tilde b t) = leftCols (blockMGSR A_tilde b t) * Gh) ∧
    A_tilde = blockMGSQ A_tilde b (p + f) * blockMGSR A_tilde b (p + f) ∧
    A = Q₁ * R ∧
    botRows (blockMGSR A_tilde b (p + f)) = 0 ∧
    G₀ * A = (G₀ * Q₁) * R ∧
    (G₀ * Q₁).IsUnitaryCols ∧
    R.IsUpperTriangular ∧
    IsUnit R.det ∧
    ∀ x b_vec : Fin (p * b) → ℝ,
      (A *ᵥ x = b_vec ↔ R *ᵥ x = (G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b_vec)) ∧
      (A *ᵥ x = b_vec ↔ x = R⁻¹ *ᵥ ((G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b_vec))) := by
  intro hfb Gv Gh A_tilde Q₁ R G₀
  have hGv_post := semiRandomKroneckerGen_postOrtho hf Vtilde b
  obtain ⟨hAtilde_fac, _, hQ_unit, hR_tri, hR_det, _, hA_fac, hR_bot⟩ :=
    systematic_retrieval_blockMGS hA Gv Gh rfl rfl
  obtain ⟨hGA, hG0Q, _⟩ := postOrtho_qr_factorization hfb Gv hGv_post hA_fac hQ_unit hR_tri
  refine ⟨lem_2way_checksum_blockMGS A Gv Gh b, hAtilde_fac, hA_fac, hR_bot, hGA, hG0Q, hR_tri,
    hR_det, fun x b_vec ↦ ⟨?_, ?_⟩⟩
  · exact (postOrtho_linear_system_iff hfb Gv hGv_post hA_fac hQ_unit x b_vec).2.2.2
  · exact postOrtho_unique_solution hfb Gv hGv_post hA_fac hQ_unit hR_det x b_vec

/-- Almost-sure end-to-end out-of-node coded Block / Parallel MGS theorem: when `0 < p`,
`2 * f ≤ p`, and `GhTilde` is totally nonsingular, drawing `Vtilde` i.i.d. `Unif(0, 1)` yields with
probability `1` both MDS vertical/horizontal `f`-erasure tolerance and exact post-orthogonalized
parallel QR factorization and linear-system solving. -/
theorem outOfNode_coded_blockMGS_pipeline_prob_one {f p b : ℕ} (hp : 0 < p) (h2f : 2 * f ≤ p)
    {GhTilde : Matrix (Fin p) (Fin f) ℝ} (hGh : IsTotallyNonsingular GhTilde)
    {A : Matrix (Fin (p * b)) (Fin (p * b)) ℝ} (hA : IsUnit A.det) :
    let hf : f ≤ p := by omega
    let hfb : f * b ≤ p * b := Nat.mul_le_mul_right b hf
    let P := iidUniformMeasure f (p - f)
    P {v |
      let Vtilde := Matrix.of (Function.curry v)
      let GvTilde := semiRandomNodeGen hf Vtilde
      let Gv := semiRandomKroneckerGen hf Vtilde b
      let Gh := horizKroneckerGen GhTilde b
      let A_tilde := encodedMatrix A Gv Gh
      let Q₁ := leftCols (topRows (blockMGSQ A_tilde b (p + f)))
      let R := topRows (leftCols (blockMGSR A_tilde b (p + f)))
      let G₀ := postOrthoMatrix hfb Gv
      IsTotallyNonsingular GvTilde ∧ IsTotallyNonsingular GhTilde ∧
        @TauCeti.IsMDS ℝ (Fin (p + f)) _ (Classical.decEq ℝ) _
          (verticalSystematicCode GvTilde) ∧
        (G₀ * Q₁).IsUnitaryCols ∧ R.IsUpperTriangular ∧ IsUnit R.det ∧
        G₀ * A = (G₀ * Q₁) * R ∧
        ∀ x b_vec : Fin (p * b) → ℝ,
          A *ᵥ x = b_vec ↔ x = R⁻¹ *ᵥ ((G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b_vec))} = 1 := by
  intro hf hfb P
  have htns_prob := (thm_prob_det h2f).1
  apply le_antisymm MeasureTheory.prob_le_one
  rw [← htns_prob]
  refine MeasureTheory.measure_mono fun v hv_tns ↦ ?_
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  have hv_mds : TauCeti.IsMDS (verticalSystematicCode
      (semiRandomNodeGen hf (Matrix.of (Function.curry v)))) :=
    (isMDS_verticalSystematicCode_iff_isTotallyNonsingular hp _).mpr hv_tns
  have hpipe := outOfNode_coded_blockMGS_pipeline hf (Matrix.of (Function.curry v)) GhTilde hA
  exact ⟨hv_tns, hGh, hv_mds, hpipe.2.2.2.2.2.1, hpipe.2.2.2.2.2.2.1, hpipe.2.2.2.2.2.2.2.1,
    hpipe.2.2.2.2.1, fun x b_vec ↦ (hpipe.2.2.2.2.2.2.2.2 x b_vec).2⟩

/-- Almost-sure end-to-end in-node coded Block / Parallel MGS theorem: when `0 < p`, `f < p`, and
`2 * inNodeQRChecksums p f ≤ p`, for balanced data assignment `procD`, load-balanced checksum
assignment `procC`, and totally nonsingular `GhTilde` for in-node `R`-checksums, drawing `Vtilde`
from `iidUniformMeasure K (p - K)` yields with probability `1` simultaneous `f`-node in-node
recovery for both `Q` and `R` together with exact post-orthogonalized parallel QR factorization and
linear-system solving. -/
theorem inNode_coded_blockMGS_pipeline_prob_one {p f b d T_chk : ℕ}
    (hp : 0 < p) (hf_lt : f < p) (h2K : 2 * inNodeQRChecksums p f ≤ p)
    {procD : Fin p → Fin p} {procC : Fin (inNodeQRChecksums p f) → Fin p}
    (hD : IsBalancedDataDist procD) (hC : IsLoadBalancedChecksumDist procC)
    {GhTilde : Matrix (Fin (inNodeQRChecksums p f)) (Fin p) ℝ}
    (hGh : IsTotallyNonsingular GhTilde)
    (Gh_alg : Matrix (Fin (p * b)) (Fin d) ℝ) (hd : d = T_chk * b)
    {A : Matrix (Fin (p * b)) (Fin (p * b)) ℝ} (hA : IsUnit A.det) :
    let K := inNodeQRChecksums p f
    let hK : K ≤ p := by omega
    let hKb : K * b ≤ p * b := Nat.mul_le_mul_right b hK
    let P := iidUniformMeasure K (p - K)
    CanRecoverInNode procD procC (inNodeSysMDSMatrix procD procC GhTilde) f ∧
    P {v |
      let Vtilde := Matrix.of (Function.curry v)
      let GvTilde := semiRandomNodeGen hK Vtilde
      let Gv := semiRandomKroneckerGen hK Vtilde b
      let A_tilde := encodedMatrix A Gv Gh_alg
      let Q₁ := leftCols (topRows (blockMGSQ A_tilde b (p + T_chk)))
      let R := topRows (leftCols (blockMGSR A_tilde b (p + T_chk)))
      let G₀ := postOrthoMatrix hKb Gv
      IsTotallyNonsingular GvTilde ∧
        CanRecoverInNode procD procC GvTilde f ∧
        (G₀ * Q₁).IsUnitaryCols ∧ R.IsUpperTriangular ∧ IsUnit R.det ∧
        G₀ * A = (G₀ * Q₁) * R ∧
        ∀ x b_vec : Fin (p * b) → ℝ,
          A *ᵥ x = b_vec ↔ x = R⁻¹ *ᵥ ((G₀ * Q₁)ᵀ *ᵥ (G₀ *ᵥ b_vec))} = 1 := by
  intro K hK hKb P
  have hR_rec : CanRecoverInNode procD procC (inNodeSysMDSMatrix procD procC GhTilde) f :=
    thm_in_node_mds hp hf_lt hD hC hGh (by rw [inNodeMinChecksums_self hp])
  refine ⟨hR_rec, ?_⟩
  have htns_prob := (thm_prob_det_1_inNodeQR h2K).1
  apply le_antisymm MeasureTheory.prob_le_one
  rw [← htns_prob]
  refine MeasureTheory.measure_mono fun v hv_tns ↦ ?_
  let Vtilde := Matrix.of (Function.curry v)
  let Gv := semiRandomKroneckerGen hK Vtilde b
  have hQ_rec : CanRecoverInNode procD procC (semiRandomNodeGen hK Vtilde) f :=
    rem_alt_in_node hp hf_lt hD hC hv_tns (by rw [inNodeMinChecksums_self hp])
  have hGv_post := semiRandomKroneckerGen_postOrtho hK Vtilde b
  obtain ⟨_, _, hQ_unit, hR_tri, hR_det, _, hA_fac, _⟩ :=
    systematic_retrieval_blockMGS hA Gv Gh_alg rfl hd
  obtain ⟨hGA, hG0Q, _⟩ := postOrtho_qr_factorization hKb Gv hGv_post hA_fac hQ_unit hR_tri
  refine ⟨hv_tns, hQ_rec, hG0Q, hR_tri, hR_det, hGA, fun x b_vec ↦ ?_⟩
  exact postOrtho_unique_solution hKb Gv hGv_post hA_fac hQ_unit hR_det x b_vec

end CodedPipelines

/-! ### 3. Figure 7.1 Reverse-Diagonal Failure Pattern -/

section ReverseDiagFailurePattern

/-- Reverse-diagonal failure pattern on a `p × p` processor grid for failure budget `f`: processor
`(r, c)` fails iff `p - f ≤ (r.1 + c.1) % p` (matching Figure 7.1, `images/fail_pattern2.png`). -/
def reverseDiagFailureSet (p f : ℕ) : Finset (Fin p × Fin p) :=
  Finset.univ.filter fun rc ↦ p - f ≤ (rc.1.1 + rc.2.1) % p

theorem reverseDiagFailureSet_def (p f : ℕ) :
    reverseDiagFailureSet p f =
      Finset.univ.filter fun rc ↦ p - f ≤ (rc.1.1 + rc.2.1) % p := by rfl

@[simp] theorem mem_reverseDiagFailureSet {p f : ℕ} (r c : Fin p) :
    (r, c) ∈ reverseDiagFailureSet p f ↔ p - f ≤ (r.1 + c.1) % p := by
  simp [reverseDiagFailureSet]

private def addModEquiv {p : ℕ} (hp : 0 < p) (a : Fin p) : Fin p ≃ Fin p where
  toFun x := ⟨(a.1 + x.1) % p, Nat.mod_lt _ hp⟩
  invFun y := ⟨(y.1 + (p - a.1)) % p, Nat.mod_lt _ hp⟩
  left_inv x := by
    ext
    dsimp only
    rw [Nat.mod_add_mod]
    have hsum : a.1 + x.1 + (p - a.1) = x.1 + p := by have := a.2; omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
  right_inv y := by
    ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : a.1 + (y.1 + (p - a.1)) = y.1 + p := by have := a.2; omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt y.2]

private lemma card_filter_ge_sub {p f : ℕ} (hf : f ≤ p) :
    (Finset.univ.filter fun u : Fin p ↦ p - f ≤ u.1).card = f := by
  let emb : Fin f ↪ Fin p :=
    ⟨fun s ↦ ⟨p - f + s.1, by have := s.2; omega⟩, fun s₁ s₂ h ↦ by
      ext; have := congrArg Fin.val h; dsimp at this; omega⟩
  have hEq : (Finset.univ.filter fun u : Fin p ↦ p - f ≤ u.1) = Finset.univ.map emb := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hu
      refine ⟨⟨u.1 - (p - f), by have := u.2; omega⟩, ?_⟩
      ext
      have hemb : ∀ s : Fin f, (emb s).1 = p - f + s.1 := fun _ ↦ rfl
      rw [hemb]
      dsimp only
      omega
    · rintro ⟨s, rfl⟩
      have hemb : ∀ s : Fin f, (emb s).1 = p - f + s.1 := fun _ ↦ rfl
      rw [hemb]
      omega
  rw [hEq, Finset.card_map, Finset.card_fin]

/-- Every processor row `r : Fin p` in `reverseDiagFailureSet p f` (`0 < p`, `f ≤ p`) experiences
exact failure count `f`. -/
theorem card_row_reverseDiagFailureSet {p f : ℕ} (hp : 0 < p) (hf : f ≤ p) (r : Fin p) :
    (Finset.univ.filter fun c : Fin p ↦ (r, c) ∈ reverseDiagFailureSet p f).card = f := by
  have hmap :
      (Finset.univ.filter fun u : Fin p ↦ p - f ≤ u.1) =
        (Finset.univ.filter fun c : Fin p ↦
          (r, c) ∈ reverseDiagFailureSet p f).map (addModEquiv hp r).toEmbedding := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, mem_reverseDiagFailureSet]
    constructor
    · intro hu
      refine ⟨(addModEquiv hp r).symm u, ?_, (addModEquiv hp r).apply_symm_apply u⟩
      have h : ((addModEquiv hp r) ((addModEquiv hp r).symm u)).1 = u.1 :=
        congrArg Fin.val ((addModEquiv hp r).apply_symm_apply u)
      change (r.1 + ((addModEquiv hp r).symm u).1) % p = u.1 at h
      rw [h]
      exact hu
    · rintro ⟨c, hc, rfl⟩
      exact hc
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map, card_filter_ge_sub hf] at hcard
  exact hcard.symm

/-- Every processor column `c : Fin p` in `reverseDiagFailureSet p f` (`0 < p`, `f ≤ p`) experiences
exact failure count `f`. -/
theorem card_col_reverseDiagFailureSet {p f : ℕ} (hp : 0 < p) (hf : f ≤ p) (c : Fin p) :
    (Finset.univ.filter fun r : Fin p ↦ (r, c) ∈ reverseDiagFailureSet p f).card = f := by
  have hsymm :
      (Finset.univ.filter fun r : Fin p ↦ (r, c) ∈ reverseDiagFailureSet p f) =
        (Finset.univ.filter fun r : Fin p ↦ (c, r) ∈ reverseDiagFailureSet p f) := by
    ext r
    simp [Nat.add_comm]
  rw [hsymm]
  exact card_row_reverseDiagFailureSet hp hf c

/-- Total number of failed processors across the `p × p` grid under `reverseDiagFailureSet p f`
(`0 < p`, `f ≤ p`) is `f * p`. -/
theorem card_reverseDiagFailureSet {p f : ℕ} (hp : 0 < p) (hf : f ≤ p) :
    (reverseDiagFailureSet p f).card = f * p := by
  have hbij :
      reverseDiagFailureSet p f =
        Finset.univ.biUnion fun r : Fin p ↦
          (Finset.univ.filter fun c : Fin p ↦ (r, c) ∈ reverseDiagFailureSet p f).image
            (fun c ↦ (r, c)) := by
    ext ⟨r, c⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter,
      Prod.mk.injEq]
    constructor
    · intro hrc; exact ⟨r, c, hrc, rfl, rfl⟩
    · rintro ⟨r', c', hrc, rfl, rfl⟩; exact hrc
  rw [hbij, Finset.card_biUnion]
  · have hrow : ∀ r : Fin p,
        ((Finset.univ.filter fun c : Fin p ↦ (r, c) ∈ reverseDiagFailureSet p f).image
          (fun c ↦ (r, c))).card = f := fun r ↦ by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2,
        card_row_reverseDiagFailureSet hp hf r]
    simp_rw [hrow]
    simp [Nat.mul_comm]
  · intro r₁ _ r₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨c₁, _, rfl⟩ ⟨c₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-- Explicit specialization of the cyclic reverse-diagonal failure set `reverseDiagFailureSet 6 2`
matching a `p × p` processor grid (`p = 6`, `f = 2`), where failed columns in rows `0..5` are
`{4, 5}`, `{3, 4}`, `{2, 3}`, `{1, 2}`, `{0, 1}`, and `{0, 5}`, with `12` failed processors in
total (compare Figure 7.1 `images/fail_pattern2.png`, which illustrates a `p + f = 8`-column
anti-diagonal band across an encoded `(p_r + 2) × (p_c + 2)` grid). -/
theorem reverseDiagFailureSet_six_two :
    (reverseDiagFailureSet 6 2).card = 12 ∧
    (Finset.univ.filter fun c : Fin 6 ↦ ((0 : Fin 6), c) ∈ reverseDiagFailureSet 6 2) = {4, 5} ∧
    (Finset.univ.filter fun c : Fin 6 ↦ ((1 : Fin 6), c) ∈ reverseDiagFailureSet 6 2) = {3, 4} ∧
    (Finset.univ.filter fun c : Fin 6 ↦ ((2 : Fin 6), c) ∈ reverseDiagFailureSet 6 2) = {2, 3} ∧
    (Finset.univ.filter fun c : Fin 6 ↦ ((3 : Fin 6), c) ∈ reverseDiagFailureSet 6 2) = {1, 2} ∧
    (Finset.univ.filter fun c : Fin 6 ↦ ((4 : Fin 6), c) ∈ reverseDiagFailureSet 6 2) = {0, 1} ∧
    (Finset.univ.filter fun c : Fin 6 ↦ ((5 : Fin 6), c) ∈ reverseDiagFailureSet 6 2) = {0, 5} := by
  refine ⟨by simpa using card_reverseDiagFailureSet (by decide : 0 < 6) (by decide : 2 ≤ 6), ?_⟩
  decide

end ReverseDiagFailurePattern

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness `(24000, 8, 8, 3000, 2)` -/

section JointNonVacuity

/-- Concrete experimental configuration `(n, p_r, p_c, b, f) = (24000, 8, 8, 3000, 2)` from
Section 7.1 (`experiment.tex:28`) simultaneously satisfying all hypotheses of out-of-node and
in-node coded PBMGS, semi-random `Unif(0, 1)` MDS (`K = inNodeQRChecksums 8 2 = 4`,
`2 * K = 8 ≤ 8`), reverse-diagonal `f`-per-row/column failure injection, and concrete PBMGS coding
overhead bounds. -/
theorem joint_nonvacuity_witness_24000_8_8_2 {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    let n : ℕ := 24000
    let p : ℕ := 8
    let b : ℕ := 3000
    let f : ℕ := 2
    let K : ℕ := inNodeQRChecksums p f
    let hK : K ≤ p := by dsimp [K, p, f]; rw [inNodeQRChecksums_def, natDivCeil_def]; norm_num
    n = p * b ∧ p * p ≤ n ∧ 1 ≤ f ∧ 2 * f ≤ p ∧ K = 4 ∧ 2 * K ≤ p ∧
      (reverseDiagFailureSet p f).card = 16 ∧
      (∀ r : Fin p,
        (Finset.univ.filter fun c : Fin p ↦ (r, c) ∈ reverseDiagFailureSet p f).card = f) ∧
      (∀ c : Fin p,
        (Finset.univ.filter fun r : Fin p ↦ (r, c) ∈ reverseDiagFailureSet p f).card = f) ∧
      pbmgsCodingOverhead α β γ n b p p f ≤
        11 * pbmgsRectStepSum α β γ n n b p p ∧
      (iidUniformMeasure f (p - f))
        {v | IsTotallyNonsingular (semiRandomNodeGen (by norm_num [f, p] : f ≤ p)
          (Matrix.of (Function.curry v)))} = 1 ∧
      (iidUniformMeasure K (p - K))
        {v | IsTotallyNonsingular (semiRandomNodeGen hK (Matrix.of (Function.curry v)))} = 1 ∧
      ∃ (A : Matrix (Fin (p * b)) (Fin (p * b)) ℝ)
        (procD : Fin p → Fin p) (procC : Fin K → Fin p)
        (GhOut : Matrix (Fin p) (Fin f) ℝ) (GhIn : Matrix (Fin K) (Fin p) ℝ),
        IsUnit A.det ∧ IsBalancedDataDist procD ∧ IsLoadBalancedChecksumDist procC ∧
        IsTotallyNonsingular GhOut ∧ IsTotallyNonsingular GhIn ∧
        CanRecoverInNode procD procC (inNodeSysMDSMatrix procD procC GhIn) f := by
  intro n p b f K hK
  have hnpb : n = p * b := by norm_num [n, p, b]
  have hnbp : n = b * p := by norm_num [n, b, p]
  have hp2 : p * p ≤ n := by norm_num [p, n]
  have hdvd : p ∣ n := ⟨3000, hnpb⟩
  have hf1 : 1 ≤ f := by norm_num [f]
  have h2f : 2 * f ≤ p := by norm_num [f, p]
  have hK4 : K = 4 := by dsimp [K, p, f]; rw [inNodeQRChecksums_def, natDivCeil_def]
  have h2K : 2 * K ≤ p := by rw [hK4]
  have hp_pos : 0 < p := by norm_num [p]
  have hf_pos : 0 < f := by norm_num [f]
  have hf_le : f ≤ p := by norm_num [f, p]
  have hf_lt : f < p := by norm_num [f, p]
  have hrev_card : (reverseDiagFailureSet p f).card = 16 :=
    card_reverseDiagFailureSet hp_pos hf_le
  have hov := thm_overhead_pbmgsRect_coding_le hα hβ hγ (by norm_num [b] : 1 ≤ b) hf1 h2f h2f hp2
    hdvd hnbp
  have hov11 : pbmgsCodingOverhead α β γ n b p p f ≤ 11 * pbmgsRectStepSum α β γ n n b p p := by
    have h11 : (22 : ℝ) * ((f : ℝ) / (p : ℝ) + (f : ℝ) / (p : ℝ)) = 11 := by norm_num [f, p]
    rwa [h11] at hov
  have hprob_out := (thm_prob_det h2f).1
  have hprob_in := (thm_prob_det_1 h2K).1
  have hex_out : ∃ GhOut : Matrix (Fin p) (Fin f) ℝ, IsTotallyNonsingular GhOut :=
    exists_isTotallyNonsingular_of_le_enatCard hf_pos
      (by rw [ENat.card_eq_top_of_infinite]; exact le_top)
  obtain ⟨GhOut, hGhOut⟩ := hex_out
  obtain ⟨procD, procC', GhIn', hD, hC', hGhIn', hRec'⟩ :=
    inNodeMinChecksums_is_tight hp_pos hp_pos (dvd_refl p) hf_lt
  have hmin_eq : inNodeMinChecksums p p f = K := inNodeMinChecksums_self hp_pos f
  let eK : Fin (inNodeMinChecksums p p f) ≃ Fin K := finCongr hmin_eq
  refine ⟨hnpb, hp2, hf1, h2f, hK4, h2K, hrev_card,
    card_row_reverseDiagFailureSet hp_pos hf_le,
    card_col_reverseDiagFailureSet hp_pos hf_le,
    hov11, hprob_out, hprob_in, ?_⟩
  refine ⟨1, procD, procC' ∘ eK.symm, GhOut, GhIn'.reindex eK (Equiv.refl (Fin p)), by simp, hD,
    ?_, hGhOut, ?_, ?_⟩
  · rw [isLoadBalancedChecksumDist_iff hp_pos]
    have hC'' := (isLoadBalancedChecksumDist_iff hp_pos procC').mp hC'
    intro q
    have hcard :
        nodeBlockCount (procC' ∘ eK.symm) q = nodeBlockCount procC' q := by
      rw [nodeBlockCount_def, nodeBlockCount_def]
      refine Finset.card_bij (fun c _ ↦ eK.symm c) (fun _ hc ↦ ?_)
        (fun _ _ _ _ h ↦ eK.symm.injective h) (fun b hb ↦ ?_)
      · simpa using hc
      · exact ⟨eK b, by simpa using hb, by simp⟩
    rw [hcard, ← hmin_eq]
    exact hC'' q
  · rw [isTotallyNonsingular_def] at hGhIn' ⊢
    intro k r c
    rw [Matrix.reindex_apply, Matrix.submatrix_submatrix]
    exact hGhIn' k (r.trans eK.symm.toEmbedding) c
  · rw [canRecoverInNode_def] at hRec' ⊢
    intro failed hcard D₁ D₂ hEq
    have hD_eq : ∀ j : {j : Fin p // procD j ∉ failed}, D₁ j.1 = D₂ j.1 :=
      fun j ↦ congrFun (congrArg Prod.fst hEq) j
    have hC_eq : ∀ i : {i : Fin (inNodeMinChecksums p p f) // procC' i ∉ failed},
        (inNodeSysMDSMatrix procD procC' GhIn' *ᵥ D₁) i.1 =
          (inNodeSysMDSMatrix procD procC' GhIn' *ᵥ D₂) i.1 := fun i ↦ by
      have hi' : (procC' ∘ eK.symm) (eK i.1) ∉ failed := by simpa using i.2
      have h := congrFun (congrArg Prod.snd hEq) ⟨eK i.1, hi'⟩
      simpa [inNodeSysMDSMatrix_def, Matrix.mulVec, dotProduct] using h
    exact hRec' failed hcard (Prod.ext (funext hD_eq) (funext hC_eq))

end JointNonVacuity

end Papers.arxiv_2311_11943
