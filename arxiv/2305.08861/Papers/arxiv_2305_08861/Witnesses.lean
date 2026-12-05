module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laureano González-Vega, J. Rafael Sendra,
   Juana Sendra, "Eigenvalues of Real Matrices with Prescribed Principal Minors Sign and
   Descartes Law of Signs", arXiv:2305.08861 (v1), https://arxiv.org/abs/2305.08861v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08861.Eigenvalues
public import Papers.arxiv_2305_08861.EigenvaluesQR
public import Papers.arxiv_2305_08861.MatrixClasses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses for Principal-Minor Matrix Classes

This module constructs explicit non-degenerate (`Fin 1`, `Fin 2`, and `Fin 3`) real matrices
inhabiting all 24 principal-minor matrix classes (`P`, almost `P`, weak `P`, `P₀`, `N`, almost `N`,
weak `N`, `N₀`, `PN`, almost `PN`, weak `PN`, `(PN)₀`, `Q`, almost `Q`, weak `Q`, `Q₀`, `R`,
almost `R`, weak `R`, `R₀`, `QR`, almost `QR`, weak `QR`, and `(QR)₀`), verifying Remark
`\label{obs1}` (1) inverse duality, strict inclusions (`Q \ P`, `WeakP \ P`, symmetric
`AlmostQ \ AlmostP` on `Fin 3`, symmetric `R \ N`, symmetric `AlmostR \ AlmostN` on `Fin 3`,
symmetric `QR \ PN`, and symmetric `AlmostQR \ AlmostPN` on `Fin 3`), joint hypotheses and both
disjunctive branches (`0` and `2` real eigenvalues) for every theorem and corollary family
(`DescartesQ` 1–5, `DescartesP` 1–5, `DescartesR` 1–6, `DescartesN` 1–6, `DescartesQR` 1–6, and
`DescartesPN` 1–6), and explicit counterexamples to the literal typographical slips in
`Case P-matrix (4)`, `Case N-matrix (4)`, and `Case QR-matrix (1)` of González-Vega, Sendra, and
Sendra (`arXiv:2305.08861v1`).

## Main declarations

- `Papers.arxiv_2305_08861.exists_witness_p_family`: non-degenerate witnesses for `IsPMatrix`,
  `IsAlmostPMatrix`, `IsWeakPMatrix`, and `IsP0Matrix`.
- `Papers.arxiv_2305_08861.exists_witness_n_family`: non-degenerate witnesses for `IsNMatrix`,
  `IsAlmostNMatrix`, `IsWeakNMatrix`, and `IsN0Matrix`.
- `Papers.arxiv_2305_08861.exists_witness_pn_family`: non-degenerate witnesses for `IsPNMatrix`,
  `IsAlmostPNMatrix`, `IsWeakPNMatrix`, and `IsPN0Matrix`.
- `Papers.arxiv_2305_08861.exists_witness_q_family`: non-degenerate witnesses for `IsQMatrix`,
  `IsAlmostQMatrix`, `IsWeakQMatrix`, and `IsQ0Matrix`.
- `Papers.arxiv_2305_08861.exists_witness_r_family`: non-degenerate witnesses for `IsRMatrix`,
  `IsAlmostRMatrix`, `IsWeakRMatrix`, and `IsR0Matrix`.
- `Papers.arxiv_2305_08861.exists_witness_qr_family`: non-degenerate witnesses for `IsQRMatrix`,
  `IsAlmostQRMatrix`, `IsWeakQRMatrix`, and `IsQR0Matrix`.
- `Papers.arxiv_2305_08861.exists_witness_obs1_inv`: symmetric `Fin 2` witness for
  Remark `\label{obs1}` (1) inverse duality (`IsAlmostPMatrix A ∧ IsNMatrix A⁻¹`).
- `Papers.arxiv_2305_08861.exists_witness_q_not_p`,
  `Papers.arxiv_2305_08861.exists_witness_weakP_not_p`,
  `Papers.arxiv_2305_08861.exists_witness_symm_almostQ_not_almostP`,
  `Papers.arxiv_2305_08861.exists_witness_symm_r_not_n`,
  `Papers.arxiv_2305_08861.exists_witness_symm_almostR_not_almostN`,
  `Papers.arxiv_2305_08861.exists_witness_symm_qr_not_pn`,
  `Papers.arxiv_2305_08861.exists_witness_symm_almostQR_not_almostPN`: strict class separations.
- `Papers.arxiv_2305_08861.exists_witness_descartesP`,
  `Papers.arxiv_2305_08861.exists_witness_descartesQ`,
  `Papers.arxiv_2305_08861.exists_witness_descartesN`,
  `Papers.arxiv_2305_08861.exists_witness_descartesR`,
  `Papers.arxiv_2305_08861.exists_witness_descartesPN`,
  `Papers.arxiv_2305_08861.exists_witness_descartesQR`: non-degenerate joint-hypothesis witnesses
  for all six eigenvalue-counting theorem and corollary families (including `0`- and
  `2`-eigenvalue branches for `DescartesR` (3)/(6) and `DescartesQR` (3)/(6)).
- `Papers.arxiv_2305_08861.exists_counterexample_literal_p0_def`,
  `Papers.arxiv_2305_08861.exists_counterexample_literal_n0_def`,
  `Papers.arxiv_2305_08861.exists_counterexample_literal_qr_def`: counterexamples showing why
  the literal wording of `main.tex` lines 134, 144, and 183 requires the sharp repairs in
  `MatrixClasses.lean`.

## Source correspondence

- `main.tex`, Section 1.2 (all 24 matrix definitions and Remark
  `\label{obs1}`) and Section 2.

## Source notes

- Documents and counterexamplifies the literal wording of `main.tex` lines 134 (`P₀`), 144 (`N₀`),
  and 183 (`QR`), and witnesses the strict inclusion `AlmostPN ⊊ AlmostQR` (`main.tex` line 184).
-/

namespace Papers.arxiv_2305_08861

open Matrix

public section

/-! ### 1. Principal-minor computation helpers for `Fin 2` and `Fin 3` -/

private def pairEquiv {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    Fin 2 ≃ ({i, j} : Finset ι) where
  toFun k := if k = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
  invFun x := if x.1 = i then 0 else 1
  left_inv k := by fin_cases k <;> simp [hij.symm]
  right_inv x := by
    rcases x with ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hij.symm]

private lemma principalMinor_pair {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) {i j : ι} (hij : i ≠ j) :
    A.principalMinor {i, j} = A i i * A j j - A i j * A j i := by
  rw [Matrix.principalMinor_def]
  have hdet := Matrix.det_reindex_self (pairEquiv hij).symm
    (A.submatrix (Subtype.val : ({i, j} : Finset ι) → ι) Subtype.val)
  rw [← hdet, Matrix.det_fin_two]
  simp [pairEquiv]

private lemma principalMinorSum_fin_three_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    A.principalMinorSum 2 =
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
        (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
        (A 1 1 * A 2 2 - A 1 2 * A 2 1) := by
  have hpc : (Finset.univ.powersetCard 2 : Finset (Finset (Fin 3))) =
      {{0, 1}, {0, 2}, {1, 2}} := by decide
  rw [Matrix.principalMinorSum_def, hpc, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [principalMinor_pair A (by decide : (0 : Fin 3) ≠ 1),
    principalMinor_pair A (by decide : (0 : Fin 3) ≠ 2),
    principalMinor_pair A (by decide : (1 : Fin 3) ≠ 2), add_assoc]

private lemma forall_nonempty_finset_fin_two (P : Finset (Fin 2) → Prop)
    (h0 : P {0}) (h1 : P {1}) (h01 : P Finset.univ) :
    ∀ s : Finset (Fin 2), s.Nonempty → P s := by
  have hcases : ∀ s : Finset (Fin 2), s.Nonempty → s = {0} ∨ s = {1} ∨ s = Finset.univ := by
    decide
  intro s hs
  rcases hcases s hs with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h01

private lemma forall_proper_nonempty_finset_fin_two (P : Finset (Fin 2) → Prop)
    (h0 : P {0}) (h1 : P {1}) :
    ∀ s : Finset (Fin 2), s.Nonempty → s ≠ Finset.univ → P s := by
  have hcases : ∀ s : Finset (Fin 2), s.Nonempty → s ≠ Finset.univ → s = {0} ∨ s = {1} := by
    decide
  intro s hs hne
  rcases hcases s hs hne with rfl | rfl
  · exact h0
  · exact h1

private lemma forall_nonempty_finset_fin_three (P : Finset (Fin 3) → Prop)
    (h0 : P {0}) (h1 : P {1}) (h2 : P {2})
    (h01 : P {0, 1}) (h02 : P {0, 2}) (h12 : P {1, 2}) (huniv : P Finset.univ) :
    ∀ s : Finset (Fin 3), s.Nonempty → P s := by
  have hcases : ∀ s : Finset (Fin 3), s.Nonempty →
      s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨ s = Finset.univ := by
    decide
  intro s hs
  rcases hcases s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h01
  · exact h02
  · exact h12
  · exact huniv

private lemma forall_proper_nonempty_finset_fin_three (P : Finset (Fin 3) → Prop)
    (h0 : P {0}) (h1 : P {1}) (h2 : P {2})
    (h01 : P {0, 1}) (h02 : P {0, 2}) (h12 : P {1, 2}) :
    ∀ s : Finset (Fin 3), s.Nonempty → s ≠ Finset.univ → P s := by
  have hcases : ∀ s : Finset (Fin 3), s.Nonempty → s ≠ Finset.univ →
      s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} := by
    decide
  intro s hs hne
  rcases hcases s hs hne with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h01
  · exact h02
  · exact h12

/-! ### 2. Canonical `Fin 2` and `Fin 3` witness matrices -/

/-- Symmetric `2 × 2` `P`-matrix `![![2, 1], ![1, 2]]`. -/
private def matP2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 1], ![1, 2]]

private lemma matP2_isSymm : matP2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma matP2_isPMatrix : IsPMatrix matP2 := by
  rw [isPMatrix_iff]
  refine forall_nonempty_finset_fin_two _ ?_ ?_ ?_
  · rw [Matrix.principalMinor_singleton]; norm_num [matP2]
  · rw [Matrix.principalMinor_singleton]; norm_num [matP2]
  · rw [Matrix.principalMinor_univ, Matrix.det_fin_two]; norm_num [matP2]

private lemma matP2_isWeakPMatrix : IsWeakPMatrix matP2 := by
  rw [isWeakPMatrix_iff]
  refine ⟨by rw [Matrix.det_fin_two]; norm_num [matP2],
    forall_proper_nonempty_finset_fin_two _ ?_ ?_⟩
  · rw [Matrix.principalMinor_singleton]; norm_num [matP2]
  · rw [Matrix.principalMinor_singleton]; norm_num [matP2]

private lemma matP2_isP0Matrix : IsP0Matrix matP2 :=
  isP0Matrix_iff_matrix_isP0Matrix.mpr
    (isPMatrix_iff_matrix_isPMatrix.mp matP2_isPMatrix).isP0Matrix

/-- Symmetric `2 × 2` almost `P`-matrix `![![1, 2], ![2, 1]]` (also a `PN`-matrix). -/
private def matAlmostP2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 2], ![2, 1]]

private lemma matAlmostP2_isSymm : matAlmostP2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma matAlmostP2_isAlmostPMatrix : IsAlmostPMatrix matAlmostP2 := by
  rw [isAlmostPMatrix_iff]
  refine ⟨by rw [Matrix.det_fin_two]; norm_num [matAlmostP2],
    forall_proper_nonempty_finset_fin_two _ ?_ ?_⟩
  · rw [Matrix.principalMinor_singleton]; norm_num [matAlmostP2]
  · rw [Matrix.principalMinor_singleton]; norm_num [matAlmostP2]

private lemma matAlmostP2_isPNMatrix : IsPNMatrix matAlmostP2 := by
  rw [isPNMatrix_iff]
  refine forall_nonempty_finset_fin_two _ ?_ ?_ ?_
  · rw [Matrix.principalMinor_singleton]; norm_num [matAlmostP2]
  · rw [Matrix.principalMinor_singleton]; norm_num [matAlmostP2]
  · rw [Matrix.principalMinor_univ, Matrix.det_fin_two]; norm_num [matAlmostP2]

private lemma matAlmostP2_isPN0Matrix : IsPN0Matrix matAlmostP2 := by
  rw [isPN0Matrix_iff]
  intro s hs
  exact le_of_lt ((isPNMatrix_iff.mp matAlmostP2_isPNMatrix) s hs)

/-- Non-symmetric `3 × 3` weak `P`-matrix `![![1, 1, 0], ![-1, 0, 1], ![0, -1, 1]]` not in `P`. -/
private def matWeakP3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 0], ![-1, 0, 1], ![0, -1, 1]]

private lemma matWeakP3_isWeakPMatrix : IsWeakPMatrix matWeakP3 := by
  rw [isWeakPMatrix_iff]
  refine ⟨by rw [Matrix.det_fin_three]; norm_num [matWeakP3],
    forall_proper_nonempty_finset_fin_three _ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [Matrix.principalMinor_singleton]; norm_num [matWeakP3]
  · rw [Matrix.principalMinor_singleton]; norm_num [matWeakP3]
  · rw [Matrix.principalMinor_singleton]; norm_num [matWeakP3]
  · rw [principalMinor_pair _ (by decide : (0 : Fin 3) ≠ 1)]; norm_num [matWeakP3]
  · rw [principalMinor_pair _ (by decide : (0 : Fin 3) ≠ 2)]; norm_num [matWeakP3]
  · rw [principalMinor_pair _ (by decide : (1 : Fin 3) ≠ 2)]; norm_num [matWeakP3]

private lemma matWeakP3_not_isPMatrix : ¬ IsPMatrix matWeakP3 := by
  rw [isPMatrix_iff]
  intro h
  have h1 := h {1} ⟨1, Finset.mem_singleton_self 1⟩
  rw [Matrix.principalMinor_singleton] at h1
  norm_num [matWeakP3] at h1

/-- Symmetric `2 × 2` `N`-matrix `![![-1, 2], ![2, -1]]`. -/
private def matN2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, 2], ![2, -1]]

private lemma matN2_isSymm : matN2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma matN2_isNMatrix : IsNMatrix matN2 := by
  rw [isNMatrix_iff]
  refine forall_nonempty_finset_fin_two _ ?_ ?_ ?_
  · rw [Matrix.principalMinor_singleton]; norm_num [matN2]
  · rw [Matrix.principalMinor_singleton]; norm_num [matN2]
  · rw [Matrix.principalMinor_univ, Matrix.det_fin_two]; norm_num [matN2]

private lemma matN2_isN0Matrix : IsN0Matrix matN2 := by
  rw [isN0Matrix_iff]
  intro s hs
  exact le_of_lt ((isNMatrix_iff.mp matN2_isNMatrix) s hs)

/-- Symmetric `2 × 2` almost `N`-matrix `![![-2, 1], ![1, -2]]`. -/
private def matAlmostN2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2, 1], ![1, -2]]

private lemma matAlmostN2_isSymm : matAlmostN2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma matAlmostN2_isAlmostNMatrix : IsAlmostNMatrix matAlmostN2 := by
  rw [isAlmostNMatrix_iff]
  refine ⟨by rw [Matrix.det_fin_two]; norm_num [matAlmostN2],
    forall_proper_nonempty_finset_fin_two _ ?_ ?_⟩
  · rw [Matrix.principalMinor_singleton]; norm_num [matAlmostN2]
  · rw [Matrix.principalMinor_singleton]; norm_num [matAlmostN2]

/-- Symmetric `2 × 2` weak `N`-matrix and weak `PN`-matrix `![![0, 1], ![1, 0]]`. -/
private def matSwap2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

private lemma matSwap2_isSymm : matSwap2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma matSwap2_isWeakNMatrix : IsWeakNMatrix matSwap2 := by
  rw [isWeakNMatrix_iff]
  refine ⟨by rw [Matrix.det_fin_two]; norm_num [matSwap2],
    forall_proper_nonempty_finset_fin_two _ ?_ ?_⟩
  · rw [Matrix.principalMinor_singleton]; norm_num [matSwap2]
  · rw [Matrix.principalMinor_singleton]; norm_num [matSwap2]

private lemma matSwap2_isWeakPNMatrix : IsWeakPNMatrix matSwap2 := by
  rw [isWeakPNMatrix_iff]
  refine ⟨by norm_num, by rw [Matrix.det_fin_two]; norm_num [matSwap2],
    forall_proper_nonempty_finset_fin_two _ ?_ ?_⟩
  · rw [Matrix.principalMinor_singleton]; norm_num [matSwap2]
  · rw [Matrix.principalMinor_singleton]; norm_num [matSwap2]

private lemma matP2_isAlmostPNMatrix : IsAlmostPNMatrix matP2 := by
  rw [isAlmostPNMatrix_iff]
  refine ⟨by rw [Matrix.det_fin_two]; norm_num [matP2],
    forall_proper_nonempty_finset_fin_two _ ?_ ?_⟩
  · rw [Matrix.principalMinor_singleton]; norm_num [matP2]
  · rw [Matrix.principalMinor_singleton]; norm_num [matP2]

/-- Non-symmetric `3 × 3` `Q`-matrix `![![-1, -2, 0], ![2, 3, 0], ![0, 0, 1]]` not in `P`. -/
private def matQ3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-1, -2, 0], ![2, 3, 0], ![0, 0, 1]]

private lemma matQ3_isQMatrix : IsQMatrix matQ3 := by
  rw [isQMatrix_iff]
  intro k hk1 hk3
  simp only [Fintype.card_fin] at hk3
  interval_cases k
  · rw [Matrix.principalMinorSum_one, Matrix.trace_fin_three]; norm_num [matQ3]
  · rw [principalMinorSum_fin_three_two]; norm_num [matQ3]
  · have h3 := Matrix.principalMinorSum_card matQ3
    rw [Fintype.card_fin] at h3
    rw [h3, Matrix.det_fin_three]; norm_num [matQ3]

private lemma matQ3_not_isPMatrix : ¬ IsPMatrix matQ3 := by
  rw [isPMatrix_iff]
  intro h
  have h0 := h {0} ⟨0, Finset.mem_singleton_self 0⟩
  rw [Matrix.principalMinor_singleton] at h0
  norm_num [matQ3] at h0

/-- Symmetric `2 × 2` `R`-matrix `![![-3, 1], ![1, 1]]` not in `N`. -/
private def matR2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-3, 1], ![1, 1]]

private lemma matR2_isSymm : matR2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma matR2_isRMatrix : IsRMatrix matR2 := by
  rw [isRMatrix_iff]
  intro k hk1 hk2
  simp only [Fintype.card_fin] at hk2
  interval_cases k
  · rw [Matrix.principalMinorSum_one, Matrix.trace_fin_two]; norm_num [matR2]
  · have h2 := Matrix.principalMinorSum_card matR2
    rw [Fintype.card_fin] at h2
    rw [h2, Matrix.det_fin_two]; norm_num [matR2]

private lemma matR2_not_isNMatrix : ¬ IsNMatrix matR2 := by
  rw [isNMatrix_iff]
  intro h
  have h1 := h {1} ⟨1, Finset.mem_singleton_self 1⟩
  rw [Matrix.principalMinor_singleton] at h1
  norm_num [matR2] at h1

/-- Symmetric `3 × 3` diagonal almost `R`-matrix `diagonal ![2, -2, -3]` not in almost `N`. -/
private def matAlmostR3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![2, -2, -3]

private lemma matAlmostR3_isSymm : matAlmostR3.IsSymm :=
  Matrix.isSymm_diagonal _

private lemma matAlmostR3_isAlmostRMatrix : IsAlmostRMatrix matAlmostR3 := by
  rw [isAlmostRMatrix_iff]
  refine ⟨by rw [Matrix.det_fin_three]; norm_num [matAlmostR3], fun k hk1 hk3 ↦ ?_⟩
  simp only [Fintype.card_fin] at hk3
  interval_cases k
  · rw [Matrix.principalMinorSum_one, Matrix.trace_fin_three]; norm_num [matAlmostR3]
  · rw [principalMinorSum_fin_three_two]; norm_num [matAlmostR3]

private lemma matAlmostR3_not_isAlmostNMatrix : ¬ IsAlmostNMatrix matAlmostR3 := by
  rw [isAlmostNMatrix_iff]
  intro h
  have h0 := h.2 {0} ⟨0, Finset.mem_singleton_self 0⟩ (by decide)
  rw [Matrix.principalMinor_singleton] at h0
  norm_num [matAlmostR3] at h0

/-- Symmetric `2 × 2` `QR`-matrix `![![3, 1], ![1, -1]]` not in `PN`. -/
private def matQR2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3, 1], ![1, -1]]

private lemma matQR2_isSymm : matQR2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma matQR2_isQRMatrix : IsQRMatrix matQR2 := by
  rw [isQRMatrix_iff]
  intro k hk1 hk2
  simp only [Fintype.card_fin] at hk2
  interval_cases k
  · rw [Matrix.principalMinorSum_one, Matrix.trace_fin_two]; norm_num [matQR2]
  · have h2 := Matrix.principalMinorSum_card matQR2
    rw [Fintype.card_fin] at h2
    rw [h2, Matrix.det_fin_two]; norm_num [matQR2]

private lemma matQR2_not_isPNMatrix : ¬ IsPNMatrix matQR2 := by
  rw [isPNMatrix_iff]
  intro h
  have h1 := h {1} ⟨1, Finset.mem_singleton_self 1⟩
  rw [Matrix.principalMinor_singleton] at h1
  norm_num [matQR2] at h1

/-- Symmetric `3 × 3` diagonal almost `QR`-matrix `diagonal ![-2, 2, 3]` not in almost `PN`. -/
private def matAlmostQR3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-2, 2, 3]

private lemma matAlmostQR3_isSymm : matAlmostQR3.IsSymm :=
  Matrix.isSymm_diagonal _

private lemma matAlmostQR3_isAlmostQRMatrix : IsAlmostQRMatrix matAlmostQR3 := by
  rw [isAlmostQRMatrix_iff]
  refine ⟨by rw [Matrix.det_fin_three]; norm_num [matAlmostQR3], fun k hk1 hk3 ↦ ?_⟩
  simp only [Fintype.card_fin] at hk3
  interval_cases k
  · rw [Matrix.principalMinorSum_one, Matrix.trace_fin_three]; norm_num [matAlmostQR3]
  · rw [principalMinorSum_fin_three_two]; norm_num [matAlmostQR3]

private lemma matAlmostQR3_not_isAlmostPNMatrix : ¬ IsAlmostPNMatrix matAlmostQR3 := by
  rw [isAlmostPNMatrix_iff]
  intro h
  have h0 := h.2 {0} ⟨0, Finset.mem_singleton_self 0⟩ (by decide)
  rw [Matrix.principalMinor_singleton] at h0
  norm_num [matAlmostQR3] at h0

/-! ### 3. Public non-degenerate witnesses for all 24 matrix classes -/

/-- Non-degenerate real matrix witnesses for all four `P`-type classes (`P`, almost `P`, weak `P`,
and `P₀`) on `Fin 2` and `Fin 3`. -/
theorem exists_witness_p_family :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsPMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsAlmostPMatrix A) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsWeakPMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsP0Matrix A) :=
  ⟨⟨matP2, matP2_isSymm, matP2_isPMatrix⟩,
   ⟨matAlmostP2, matAlmostP2_isSymm, matAlmostP2_isAlmostPMatrix⟩,
   ⟨matWeakP3, matWeakP3_isWeakPMatrix⟩,
   ⟨matP2, matP2_isSymm, matP2_isP0Matrix⟩⟩

/-- Non-degenerate symmetric `Fin 2` real matrix witnesses for all four `N`-type classes (`N`,
almost `N`, weak `N`, and `N₀`). -/
theorem exists_witness_n_family :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsNMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsAlmostNMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsWeakNMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsN0Matrix A) :=
  ⟨⟨matN2, matN2_isSymm, matN2_isNMatrix⟩,
   ⟨matAlmostN2, matAlmostN2_isSymm, matAlmostN2_isAlmostNMatrix⟩,
   ⟨matSwap2, matSwap2_isSymm, matSwap2_isWeakNMatrix⟩,
   ⟨matN2, matN2_isSymm, matN2_isN0Matrix⟩⟩

/-- Non-degenerate symmetric `Fin 2` real matrix witnesses for all four `PN`-type classes (`PN`,
almost `PN`, weak `PN`, and `(PN)₀`). -/
theorem exists_witness_pn_family :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsPNMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsAlmostPNMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsWeakPNMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsPN0Matrix A) :=
  ⟨⟨matAlmostP2, matAlmostP2_isSymm, matAlmostP2_isPNMatrix⟩,
   ⟨matP2, matP2_isSymm, matP2_isAlmostPNMatrix⟩,
   ⟨matSwap2, matSwap2_isSymm, matSwap2_isWeakPNMatrix⟩,
   ⟨matAlmostP2, matAlmostP2_isSymm, matAlmostP2_isPN0Matrix⟩⟩

/-- Non-degenerate real matrix witnesses for all four `Q`-type classes (`Q`, almost `Q`, weak `Q`,
and `Q₀`) on `Fin 2` and `Fin 3`. -/
theorem exists_witness_q_family :
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsQMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsAlmostQMatrix A) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsWeakQMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsQ0Matrix A) :=
  ⟨⟨matQ3, matQ3_isQMatrix⟩,
   ⟨matAlmostP2, matAlmostP2_isSymm, matAlmostP2_isAlmostPMatrix.isAlmostQMatrix⟩,
   ⟨matWeakP3, matWeakP3_isWeakPMatrix.isWeakQMatrix⟩,
   ⟨matP2, matP2_isSymm, matP2_isP0Matrix.isQ0Matrix⟩⟩

/-- Non-degenerate symmetric real matrix witnesses for all four `R`-type classes (`R`, almost `R`,
weak `R`, and `R₀`) on `Fin 2` and `Fin 3`. -/
theorem exists_witness_r_family :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsRMatrix A) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧ IsAlmostRMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsWeakRMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsR0Matrix A) :=
  ⟨⟨matR2, matR2_isSymm, matR2_isRMatrix⟩,
   ⟨matAlmostR3, matAlmostR3_isSymm, matAlmostR3_isAlmostRMatrix⟩,
   ⟨matSwap2, matSwap2_isSymm, matSwap2_isWeakNMatrix.isWeakRMatrix⟩,
   ⟨matN2, matN2_isSymm, matN2_isN0Matrix.isR0Matrix⟩⟩

/-- Non-degenerate symmetric real matrix witnesses for all four `QR`-type classes (`QR`,
almost `QR`, weak `QR`, and `(QR)₀`) on `Fin 2` and `Fin 3`. -/
theorem exists_witness_qr_family :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsQRMatrix A) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧ IsAlmostQRMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsWeakQRMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsQR0Matrix A) :=
  ⟨⟨matQR2, matQR2_isSymm, matQR2_isQRMatrix⟩,
   ⟨matAlmostQR3, matAlmostQR3_isSymm, matAlmostQR3_isAlmostQRMatrix⟩,
   ⟨matSwap2, matSwap2_isSymm, matSwap2_isWeakPNMatrix.isWeakQRMatrix⟩,
   ⟨matAlmostP2, matAlmostP2_isSymm, matAlmostP2_isPN0Matrix.isQR0Matrix⟩⟩

/-! ### 4. Remark `\label{obs1}` (1) inverse duality and strict class separation witnesses -/

/-- Non-degenerate symmetric `Fin 2` witness for **Remark `\label{obs1}` (1)**: `A` is an
almost `P`-matrix and `A⁻¹` is an `N`-matrix. -/
theorem exists_witness_obs1_inv :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsAlmostPMatrix A ∧ IsNMatrix A⁻¹ :=
  ⟨matAlmostP2, matAlmostP2_isSymm, matAlmostP2_isAlmostPMatrix,
    (isAlmostPMatrix_iff_inv_isNMatrix matAlmostP2).mp matAlmostP2_isAlmostPMatrix⟩

/-- Strict separation `Q \ P` on `Fin 3`: there exists a `3 × 3` real `Q`-matrix that is not a
`P`-matrix. -/
theorem exists_witness_q_not_p :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsQMatrix A ∧ ¬ IsPMatrix A :=
  ⟨matQ3, matQ3_isQMatrix, matQ3_not_isPMatrix⟩

/-- Strict separation `WeakP \ P` on `Fin 3`: there exists a `3 × 3` real weak `P`-matrix that
is not a `P`-matrix. -/
theorem exists_witness_weakP_not_p :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, IsWeakPMatrix A ∧ ¬ IsPMatrix A :=
  ⟨matWeakP3, matWeakP3_isWeakPMatrix, matWeakP3_not_isPMatrix⟩

/-- Strict separation `R \ N` among symmetric `Fin 2` matrices. -/
theorem exists_witness_symm_r_not_n :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsRMatrix A ∧ ¬ IsNMatrix A :=
  ⟨matR2, matR2_isSymm, matR2_isRMatrix, matR2_not_isNMatrix⟩

/-- Strict separation `AlmostR \ AlmostN` among symmetric `Fin 3` matrices. -/
theorem exists_witness_symm_almostR_not_almostN :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧ IsAlmostRMatrix A ∧ ¬ IsAlmostNMatrix A :=
  ⟨matAlmostR3, matAlmostR3_isSymm, matAlmostR3_isAlmostRMatrix, matAlmostR3_not_isAlmostNMatrix⟩

/-- Strict separation `QR \ PN` among symmetric `Fin 2` matrices. -/
theorem exists_witness_symm_qr_not_pn :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsQRMatrix A ∧ ¬ IsPNMatrix A :=
  ⟨matQR2, matQR2_isSymm, matQR2_isQRMatrix, matQR2_not_isPNMatrix⟩

/-- Strict separation `AlmostQR \ AlmostPN` among symmetric `Fin 3` matrices. -/
theorem exists_witness_symm_almostQR_not_almostPN :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧ IsAlmostQRMatrix A ∧ ¬ IsAlmostPNMatrix A :=
  ⟨matAlmostQR3, matAlmostQR3_isSymm, matAlmostQR3_isAlmostQRMatrix,
    matAlmostQR3_not_isAlmostPNMatrix⟩

/-! ### 5. Joint-hypothesis witnesses for `DescartesQ`, `DescartesP`, `DescartesR`, `DescartesN`,
`DescartesQR`, and `DescartesPN` -/

/-- Non-degenerate symmetric `Fin 2` joint-hypothesis witnesses for
**Corollary `\label{DescartesP}`** (1)–(5) (`P`, weak `P`, `P₀`, and almost `P`). -/
theorem exists_witness_descartesP :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsPMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsWeakPMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsP0Matrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsAlmostPMatrix A) :=
  ⟨⟨matP2, matP2_isSymm, matP2_isPMatrix⟩,
   ⟨matP2, matP2_isSymm, matP2_isWeakPMatrix⟩,
   ⟨matP2, matP2_isSymm, matP2_isP0Matrix⟩,
   ⟨matAlmostP2, matAlmostP2_isSymm, matAlmostP2_isAlmostPMatrix⟩⟩

/-- Non-degenerate symmetric `Fin 2` joint-hypothesis witnesses for **Theorem `\label{DescartesQ}`**
(1)–(5) (`Q`, weak `Q`, `Q₀`, and almost `Q`). -/
theorem exists_witness_descartesQ :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsQMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsWeakQMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsQ0Matrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsAlmostQMatrix A) :=
  ⟨⟨matP2, matP2_isSymm, matP2_isPMatrix.isQMatrix⟩,
   ⟨matP2, matP2_isSymm, matP2_isWeakPMatrix.isWeakQMatrix⟩,
   ⟨matP2, matP2_isSymm, matP2_isP0Matrix.isQ0Matrix⟩,
   ⟨matAlmostP2, matAlmostP2_isSymm, matAlmostP2_isAlmostPMatrix.isAlmostQMatrix⟩⟩

/-- Non-degenerate symmetric `Fin 2` joint-hypothesis witnesses for
**Corollary `\label{DescartesN}`** (1)–(6) (`N`, weak `N`, `N₀`, and almost `N`). -/
theorem exists_witness_descartesN :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsNMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsWeakNMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsN0Matrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsAlmostNMatrix A) :=
  ⟨⟨matN2, matN2_isSymm, matN2_isNMatrix⟩,
   ⟨matSwap2, matSwap2_isSymm, matSwap2_isWeakNMatrix⟩,
   ⟨matN2, matN2_isSymm, matN2_isN0Matrix⟩,
   ⟨matAlmostN2, matAlmostN2_isSymm, matAlmostN2_isAlmostNMatrix⟩⟩

/-- Non-degenerate symmetric `Fin 2` and `Fin 3` joint-hypothesis witnesses for
**Theorem `\label{DescartesR}`** (1)–(6) (`R`, weak `R`, `R₀`, and almost `R`). -/
theorem exists_witness_descartesR :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsRMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsWeakRMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsR0Matrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsAlmostRMatrix A) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧ IsAlmostRMatrix A) :=
  ⟨⟨matR2, matR2_isSymm, matR2_isRMatrix⟩,
   ⟨matSwap2, matSwap2_isSymm, matSwap2_isWeakNMatrix.isWeakRMatrix⟩,
   ⟨matN2, matN2_isSymm, matN2_isN0Matrix.isR0Matrix⟩,
   ⟨matAlmostN2, matAlmostN2_isSymm, matAlmostN2_isAlmostNMatrix.isAlmostRMatrix⟩,
   ⟨matAlmostR3, matAlmostR3_isSymm, matAlmostR3_isAlmostRMatrix⟩⟩

/-- Non-degenerate symmetric `Fin 2` joint-hypothesis witnesses for
**Corollary `\label{DescartesPN}`** (1)–(6) (`PN`, weak `PN`, `(PN)₀`, and almost `PN`). -/
theorem exists_witness_descartesPN :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsPNMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsWeakPNMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsPN0Matrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsAlmostPNMatrix A) :=
  ⟨⟨matAlmostP2, matAlmostP2_isSymm, matAlmostP2_isPNMatrix⟩,
   ⟨matSwap2, matSwap2_isSymm, matSwap2_isWeakPNMatrix⟩,
   ⟨matAlmostP2, matAlmostP2_isSymm, matAlmostP2_isPN0Matrix⟩,
   ⟨matP2, matP2_isSymm, matP2_isAlmostPNMatrix⟩⟩

/-- Non-degenerate symmetric `Fin 2` and `Fin 3` joint-hypothesis witnesses for
**Theorem `\label{DescartesQR}`** (1)–(6) (`QR`, weak `QR`, `(QR)₀`, and almost `QR`). -/
theorem exists_witness_descartesQR :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsQRMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsWeakQRMatrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsQR0Matrix A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ IsAlmostQRMatrix A) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧ IsAlmostQRMatrix A) :=
  ⟨⟨matQR2, matQR2_isSymm, matQR2_isQRMatrix⟩,
   ⟨matSwap2, matSwap2_isSymm, matSwap2_isWeakPNMatrix.isWeakQRMatrix⟩,
   ⟨matAlmostP2, matAlmostP2_isSymm, matAlmostP2_isPN0Matrix.isQR0Matrix⟩,
   ⟨matP2, matP2_isSymm, matP2_isAlmostPNMatrix.isAlmostQRMatrix⟩,
   ⟨matAlmostQR3, matAlmostQR3_isSymm, matAlmostQR3_isAlmostQRMatrix⟩⟩

private def matAlmostQ3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, 2, 3]

private lemma matAlmostQ3_isSymm : matAlmostQ3.IsSymm :=
  Matrix.isSymm_diagonal _

private lemma matAlmostQ3_isAlmostQMatrix : IsAlmostQMatrix matAlmostQ3 := by
  rw [isAlmostQMatrix_iff]
  refine ⟨by rw [Matrix.det_fin_three]; norm_num [matAlmostQ3], fun k hk1 hk3 ↦ ?_⟩
  simp only [Fintype.card_fin] at hk3
  interval_cases k
  · rw [Matrix.principalMinorSum_one, Matrix.trace_fin_three]; norm_num [matAlmostQ3]
  · rw [principalMinorSum_fin_three_two]; norm_num [matAlmostQ3]

private lemma matAlmostQ3_not_isAlmostPMatrix : ¬ IsAlmostPMatrix matAlmostQ3 := by
  rw [isAlmostPMatrix_iff]
  intro h
  have h0 := h.2 {0} ⟨0, Finset.mem_singleton_self 0⟩ (by decide)
  rw [Matrix.principalMinor_singleton] at h0
  norm_num [matAlmostQ3] at h0

/-- Strict separation `AlmostQ \ AlmostP` among symmetric `Fin 3` matrices. -/
theorem exists_witness_symm_almostQ_not_almostP :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧ IsAlmostQMatrix A ∧ ¬ IsAlmostPMatrix A :=
  ⟨matAlmostQ3, matAlmostQ3_isSymm, matAlmostQ3_isAlmostQMatrix, matAlmostQ3_not_isAlmostPMatrix⟩

private lemma det_diagonal_fin_one (a : ℝ) : (Matrix.diagonal (![a] : Fin 1 → ℝ)).det = a := by
  simp

private lemma det_diagonal_fin_two (a b : ℝ) :
    (Matrix.diagonal (![a, b] : Fin 2 → ℝ)).det = a * b := by
  rw [Matrix.det_fin_two]
  simp

private lemma det_diagonal_fin_three (a b c : ℝ) :
    (Matrix.diagonal (![a, b, c] : Fin 3 → ℝ)).det = a * b * c := by
  rw [Matrix.det_fin_three]
  simp

private lemma roots_charPoly_diagonal_fin_one (a : ℝ) :
    (charPoly (Matrix.diagonal (![a] : Fin 1 → ℝ))).roots = {a} := by
  have hcp : charPoly (Matrix.diagonal (![a] : Fin 1 → ℝ)) = Polynomial.X - Polynomial.C a := by
    rw [charPoly_def, Matrix.charpoly_diagonal]
    simp
  rw [hcp, Polynomial.roots_X_sub_C]

private lemma roots_charPoly_diagonal_fin_two (a b : ℝ) :
    (charPoly (Matrix.diagonal (![a, b] : Fin 2 → ℝ))).roots = ({a} : Multiset ℝ) + {b} := by
  have hcp : charPoly (Matrix.diagonal (![a, b] : Fin 2 → ℝ)) =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
    rw [charPoly_def, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a)
    (Polynomial.X_sub_C_ne_zero b)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]

private lemma roots_charPoly_diagonal_fin_three (a b c : ℝ) :
    (charPoly (Matrix.diagonal (![a, b, c] : Fin 3 → ℝ))).roots =
      ({a} : Multiset ℝ) + {b} + {c} := by
  have hcp : charPoly (Matrix.diagonal (![a, b, c] : Fin 3 → ℝ)) =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
        (Polynomial.X - Polynomial.C c) := by
    rw [charPoly_def, Matrix.charpoly_diagonal, Fin.prod_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hp1 : Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hp2 : Polynomial.X - Polynomial.C b ≠ 0 := Polynomial.X_sub_C_ne_zero b
  have hp3 : Polynomial.X - Polynomial.C c ≠ 0 := Polynomial.X_sub_C_ne_zero c
  rw [hcp, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hp1 hp2) hp3),
    Polynomial.roots_mul (mul_ne_zero hp1 hp2), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]

private lemma countP_singleton_real (P : ℝ → Prop) [DecidablePred P] (a : ℝ) :
    ({a} : Multiset ℝ).countP P = if P a then 1 else 0 := by
  rw [← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero, zero_add]

/-- Both disjunctive branches (`0` negative eigenvalues on `Fin 1`, and `2` negative eigenvalues on
`Fin 3`) of **Theorem `\label{DescartesR}`** (3) and (6) are realized by symmetric almost
`R`-matrices. -/
theorem exists_witness_descartesR_almost_branches :
    (∃ A : Matrix (Fin 1) (Fin 1) ℝ,
      A.IsSymm ∧ IsAlmostRMatrix A ∧ negEigenvalueCount A = 0 ∧ posEigenvalueCount A = 1) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsSymm ∧ IsAlmostRMatrix A ∧ negEigenvalueCount A = 2 ∧ posEigenvalueCount A = 1) := by
  refine ⟨⟨Matrix.diagonal ![2], Matrix.isSymm_diagonal _, ?_, ?_, ?_⟩,
    ⟨matAlmostR3, matAlmostR3_isSymm, matAlmostR3_isAlmostRMatrix, ?_, ?_⟩⟩
  · rw [isAlmostRMatrix_iff]
    refine ⟨by rw [det_diagonal_fin_one]; norm_num, fun k hk1 hk1' ↦ by
      simp only [Fintype.card_fin] at hk1'; omega⟩
  · rw [negEigenvalueCount_def, roots_charPoly_diagonal_fin_one, countP_singleton_real]
    norm_num
  · rw [posEigenvalueCount_def, roots_charPoly_diagonal_fin_one, countP_singleton_real]
    norm_num
  · rw [negEigenvalueCount_def, matAlmostR3, roots_charPoly_diagonal_fin_three,
      Multiset.countP_add, Multiset.countP_add, countP_singleton_real,
      countP_singleton_real, countP_singleton_real]
    norm_num
  · rw [posEigenvalueCount_def, matAlmostR3, roots_charPoly_diagonal_fin_three,
      Multiset.countP_add, Multiset.countP_add, countP_singleton_real,
      countP_singleton_real, countP_singleton_real]
    norm_num

/-- Both disjunctive branches (`0` positive eigenvalues on `Fin 2` and `1 = n` negative
eigenvalues on `Fin 1`, vs. `2` positive eigenvalues on `Fin 3`) of
**Theorem `\label{DescartesQR}`** (3) and (6) are realized by almost `QR`-matrices. -/
theorem exists_witness_descartesQR_almost_branches :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      IsAlmostQRMatrix A ∧ posEigenvalueCount A = 0) ∧
    (∃ A : Matrix (Fin 1) (Fin 1) ℝ,
      A.IsSymm ∧ IsAlmostQRMatrix A ∧ negEigenvalueCount A = 1 ∧ posEigenvalueCount A = 0) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsSymm ∧ IsAlmostQRMatrix A ∧ posEigenvalueCount A = 2 ∧ negEigenvalueCount A = 1) := by
  refine ⟨⟨Matrix.of ![![1, 1], ![-1, 1]], ?_, ?_⟩,
    ⟨Matrix.diagonal ![-1], Matrix.isSymm_diagonal _, ?_, ?_, ?_⟩,
    ⟨matAlmostQR3, matAlmostQR3_isSymm, matAlmostQR3_isAlmostQRMatrix, ?_, ?_⟩⟩
  · rw [isAlmostQRMatrix_iff]
    refine ⟨by rw [Matrix.det_fin_two]; norm_num, fun k hk1 hk2 ↦ ?_⟩
    simp only [Fintype.card_fin] at hk2
    interval_cases k
    rw [Matrix.principalMinorSum_one, Matrix.trace_fin_two]
    norm_num
  · rw [posEigenvalueCount_def, Multiset.countP_eq_zero]
    intro μ hμ _
    rw [charPoly_def, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
      Polynomial.IsRoot, Matrix.charpoly_fin_two] at hμ
    have htr : Matrix.trace (Matrix.of ![![(1 : ℝ), 1], ![-1, 1]]) = 2 := by
      rw [Matrix.trace_fin_two]; norm_num
    have hdet : (Matrix.of ![![(1 : ℝ), 1], ![-1, 1]]).det = 2 := by
      rw [Matrix.det_fin_two]; norm_num
    rw [htr, hdet] at hμ
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] at hμ
    nlinarith
  · rw [isAlmostQRMatrix_iff]
    refine ⟨by rw [det_diagonal_fin_one]; norm_num, fun k hk1 hk1' ↦ by
      simp only [Fintype.card_fin] at hk1'; omega⟩
  · rw [negEigenvalueCount_def, roots_charPoly_diagonal_fin_one, countP_singleton_real]
    norm_num
  · rw [posEigenvalueCount_def, roots_charPoly_diagonal_fin_one, countP_singleton_real]
    norm_num
  · rw [posEigenvalueCount_def, matAlmostQR3, roots_charPoly_diagonal_fin_three,
      Multiset.countP_add, Multiset.countP_add, countP_singleton_real,
      countP_singleton_real, countP_singleton_real]
    norm_num
  · rw [negEigenvalueCount_def, matAlmostQR3, roots_charPoly_diagonal_fin_three,
      Multiset.countP_add, Multiset.countP_add, countP_singleton_real,
      countP_singleton_real, countP_singleton_real]
    norm_num

/-- **Case-1 counterexample (`Case P-matrix (4)`, `main.tex` line 134)**: requiring only proper
principal minors (`s ≠ Finset.univ`) to be nonnegative allows `A = !![0, 1; 1, 0]`, which has a
negative eigenvalue (`-1`) and violates **Corollary `\label{DescartesP}`** (1) and (4). -/
theorem exists_counterexample_literal_p0_def :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧
      (∀ s : Finset (Fin 2), s.Nonempty → s ≠ Finset.univ → 0 ≤ A.principalMinor s) ∧
      ¬ IsP0Matrix A ∧
      negEigenvalueCount A = 1 := by
  refine ⟨matSwap2, matSwap2_isSymm, ?_, ?_, ?_⟩
  · refine forall_proper_nonempty_finset_fin_two _ ?_ ?_
    · rw [Matrix.principalMinor_singleton]; norm_num [matSwap2]
    · rw [Matrix.principalMinor_singleton]; norm_num [matSwap2]
  · rw [isP0Matrix_iff]
    intro h
    have huniv := h Finset.univ
    rw [Matrix.principalMinor_univ, Matrix.det_fin_two] at huniv
    norm_num [matSwap2] at huniv
  · have hcp : charPoly matSwap2 =
        (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
      rw [charPoly_def, Matrix.charpoly_fin_two]
      have htr : matSwap2.trace = 0 := by rw [Matrix.trace_fin_two]; norm_num [matSwap2]
      have hdet : matSwap2.det = -1 := by rw [Matrix.det_fin_two]; norm_num [matSwap2]
      rw [htr, hdet]
      simp only [map_zero, map_neg, map_one]
      ring
    have hroots : (charPoly matSwap2).roots = ({1} : Multiset ℝ) + {-1} := by
      rw [hcp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
        (Polynomial.X_sub_C_ne_zero (-1))), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rw [negEigenvalueCount_def, hroots, Multiset.countP_add,
      countP_singleton_real, countP_singleton_real]
    norm_num

/-- **Case-1 counterexample (`Case N-matrix (4)`, `main.tex` line 144)**: requiring only proper
principal minors (`s ≠ Finset.univ`) to be nonpositive allows `A = diag(-1, -1)`, which has
`2` negative eigenvalues and violates **Corollary `\label{DescartesN}`** (2) and (5). -/
theorem exists_counterexample_literal_n0_def :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧
      (∀ s : Finset (Fin 2), s.Nonempty → s ≠ Finset.univ → A.principalMinor s ≤ 0) ∧
      ¬ IsN0Matrix A ∧
      negEigenvalueCount A = 2 := by
  refine ⟨Matrix.diagonal ![-1, -1], Matrix.isSymm_diagonal _, ?_, ?_, ?_⟩
  · refine forall_proper_nonempty_finset_fin_two _ ?_ ?_
    · rw [Matrix.principalMinor_singleton]; norm_num
    · rw [Matrix.principalMinor_singleton]; norm_num
  · rw [isN0Matrix_iff]
    intro h
    have huniv := h Finset.univ ⟨0, Finset.mem_univ 0⟩
    rw [Matrix.principalMinor_univ, det_diagonal_fin_two] at huniv
    norm_num at huniv
  · rw [negEigenvalueCount_def, roots_charPoly_diagonal_fin_two, Multiset.countP_add,
      countP_singleton_real]
    norm_num

/-- **Case-1 counterexample (`Case QR-matrix (1)`, `main.tex` line 183)**: requiring the sum
`E_k(A)` itself to equal `(-1)^{k-1}` (rather than having sign `(-1)^{k-1}`) fails on the
scaled `QR`-matrix `diag(2, -1)` whose `1 × 1` principal minor sum is `1` while its determinant is
`-2` (`≠ -1`), even though `diag(2, -1)` is a valid `QR`-matrix with `1` positive eigenvalue. -/
theorem exists_counterexample_literal_qr_def :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧
      IsQRMatrix A ∧
      ¬ (∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card (Fin 2) →
        A.principalMinorSum k = (-1 : ℝ) ^ (k - 1)) ∧
      posEigenvalueCount A = 1 := by
  refine ⟨Matrix.diagonal ![2, -1], Matrix.isSymm_diagonal _, ?_, ?_, ?_⟩
  · rw [isQRMatrix_iff]
    intro k hk1 hk2
    simp only [Fintype.card_fin] at hk2
    interval_cases k
    · rw [Matrix.principalMinorSum_one, Matrix.trace_fin_two]; simp
    · have h2 := Matrix.principalMinorSum_card (Matrix.diagonal (![2, -1] : Fin 2 → ℝ))
      rw [Fintype.card_fin, det_diagonal_fin_two] at h2
      rw [h2]; norm_num
  · intro h
    have h2 := h 2 (by norm_num) (by simp)
    have hsum := Matrix.principalMinorSum_card (Matrix.diagonal (![2, -1] : Fin 2 → ℝ))
    rw [Fintype.card_fin, det_diagonal_fin_two] at hsum
    rw [hsum] at h2
    norm_num at h2
  · rw [posEigenvalueCount_def, roots_charPoly_diagonal_fin_two, Multiset.countP_add,
      countP_singleton_real, countP_singleton_real]
    norm_num

end

end Papers.arxiv_2305_08861
