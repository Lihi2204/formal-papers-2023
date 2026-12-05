module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Rubinstein, "On Cayley algorithm for
   double partition", arXiv:2310.00538, https://arxiv.org/abs/2310.00538. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00538.CayleyReduction
public import Papers.arxiv_2310_00538.CoefficientsGen

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Worked Double Partition Example with a Zero Column

This module formalizes the worked $2 \times 4$ zero-column double partition example from
Appendix B (, –) of Boris
Rubinstein, *On Cayley algorithm for double partition* (`arXiv:2310.00538`), verified under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_00538.exampleZeroColMatrix`,
  `Papers.arxiv_2310_00538.isPairwiseNoncollinear_exampleZeroColMatrix`,
  `Papers.arxiv_2310_00538.reducedCoeffMatrix_exampleZeroColMatrix`: generator matrix
  $\mathbf{D} = \begin{pmatrix} 0 & 1 & 1 & 3 \\ 4 & 2 & 3 & 1 \end{pmatrix}$ with zero column
  $\mathbf{c}_1 = (0, 4)^T$ and reduced $2 \times 3$ matrix $\mathbf{D}^2$.
- `Papers.arxiv_2310_00538.cayleyTerm_exampleZeroColMatrix_col1`,
  `Papers.arxiv_2310_00538.cayleyTerm_exampleZeroColMatrix_col2`,
  `Papers.arxiv_2310_00538.cayleyTerm_exampleZeroColMatrix_col3`: explicit scalar-partition
  formulas for the three non-zero-column Cayley contributions $W^2_2, W^2_3, W^2_4$.
- `Papers.arxiv_2310_00538.generalTerm_exampleZeroColMatrix_col0`,
  `Papers.arxiv_2310_00538.generalTerm_exampleZeroColMatrix_col0_div4`,
  `Papers.arxiv_2310_00538.doublePartition_exampleZeroColMatrix`: zero-column contribution
  $\bar{W}^2_1(\mathbf{s})$ and complete closed-form scalar-partition reduction of
  $W(\mathbf{s}, \mathbf{D})$.
- `Papers.arxiv_2310_00538.expansionCoeff_exampleZeroColMatrix_row0`,
  `Papers.arxiv_2310_00538.expansionCoeff_exampleZeroColMatrix_row1`,
  `Papers.arxiv_2310_00538.expansionCoeff_exampleZeroColMatrix_row2`,
  `Papers.arxiv_2310_00538.expansionCoeff_exampleZeroColMatrix_row3`,
  `Papers.arxiv_2310_00538.expansionCoeff_exampleZeroColMatrix_table`: complete $4 \times 16$
  table of expansion coefficients $a_{1, j_x, j_y}$ for $0 \le j_y \le 3$ and $0 \le j_x \le 15$.
- `Papers.arxiv_2310_00538.binaryShiftTarget_exampleZeroColMatrix_all`,
  `Papers.arxiv_2310_00538.errata_qCayley08_counterexample`: exact evaluation of all $8$
  binary-shifted argument columns $\mathbf{s}^2_{000}, \dots, \mathbf{s}^2_{111}$ and a concrete
  counterexample to the extraneous outer summation in equations
  –.

## Source correspondence

Cites `main.tex` (`arXiv:2310.00538`, Appendix B, lines 2004–2131):
- : `exampleZeroColMatrix`, `isPairwiseNoncollinear_exampleZeroColMatrix`.
- : `cayleyTerm_exampleZeroColMatrix_col1`,
  `cayleyTerm_exampleZeroColMatrix_col2`, `cayleyTerm_exampleZeroColMatrix_col3`.
- , : `reducedCoeffMatrix_exampleZeroColMatrix`,
  `generalTerm_exampleZeroColMatrix_col0`, `generalTerm_exampleZeroColMatrix_col0_div4`,
  `doublePartition_exampleZeroColMatrix`, `expansionCoeff_exampleZeroColMatrix_table`,
  `binaryShiftTarget_exampleZeroColMatrix_all`, `errata_qCayley08_counterexample`.

## Formalization Notes

`errata_qCayley08_counterexample` demonstrates that equations
– in `arXiv:2310.00538` contain a typographical extraneous
summation over the binary multi-index inside the definition of the individual shifted target
vector $\mathbf{s}^{m+1-r}_{\mathbf{i}(r)}$; `binaryShiftTarget_exampleZeroColMatrix_all`
verifies the intended unsummed evaluation.
-/

@[expose] public section

namespace Papers.arxiv_2310_00538

open scoped Matrix

section WorkedZeroColumnExample

/-- $2 \times 4$ generator matrix $\begin{pmatrix} 0 & 1 & 1 & 3 \\ 4 & 2 & 3 & 1 \end{pmatrix}$
with zero column $\mathbf{c}_1 = (0, 4)^T$. -/
def exampleZeroColMatrix : Matrix (Fin 2) (Fin 4) ℕ :=
  ![![0, 1, 1, 3], ![4, 2, 3, 1]]

/-- All pairs of columns of `exampleZeroColMatrix` are linearly independent ($d_{ij} \ne 0$). -/
theorem isPairwiseNoncollinear_exampleZeroColMatrix :
    IsPairwiseNoncollinear exampleZeroColMatrix := by
  intro i j
  obtain ⟨jv, hjne⟩ := j
  fin_cases i <;> fin_cases jv <;> simp at hjne <;> (simp only [cayleyGenVec_apply]; decide)

/-- Removing the zero column $\mathbf{c}_1 = (0, 4)^T$ from `exampleZeroColMatrix` leaves the
$2 \times 3$ generator matrix $\mathbf{D}^2 = \begin{pmatrix} 1 & 1 & 3 \\ 2 & 3 & 1
\end{pmatrix}$. -/
theorem reducedCoeffMatrix_exampleZeroColMatrix :
    reducedCoeffMatrix (by omega : 1 ≤ 4) exampleZeroColMatrix 0 =
      ![![1, 1, 3], ![2, 3, 1]] := by
  ext row r
  fin_cases row <;> fin_cases r <;> rfl

/-- Lower summation bound $N_1^- = 0$ for column `0` of `exampleZeroColMatrix`. -/
theorem coeffMin_exampleZeroColMatrix : coeffMin exampleZeroColMatrix 0 = 0 := by
  decide

/-- Upper summation bound $N_1^+ = 15$ for column `0` of `exampleZeroColMatrix`. -/
theorem coeffMax_exampleZeroColMatrix : coeffMax exampleZeroColMatrix 0 = 15 := by
  decide

/-- Upper box sum bound $B_1 = 18$ for column `0` of `exampleZeroColMatrix`. -/
theorem coeffSumBound_exampleZeroColMatrix : coeffSumBound exampleZeroColMatrix 0 = 18 := by
  decide

private def cyclicShift3 : Fin 3 ≃ Fin 3 where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Explicit Cayley contribution $W^2_2(\mathbf{s}) = W(2s_1 - s_2 - 5, \{1, 5, 4\})$ for the
second column $(1, 2)^T$. -/
theorem cayleyTerm_exampleZeroColMatrix_col1 (s : Fin 2 → ℤ) :
    cayleyTerm exampleZeroColMatrix s 1 =
      signedScalarPartition ![1, 5, 4] (2 * s 0 - s 1 - 5) := by
  change signedScalarPartition (cayleyGenVec exampleZeroColMatrix 1)
      (cayleyTarget exampleZeroColMatrix s 1) = _
  rw [← signedScalarPartition_comp_equiv (otherColEquiv (by omega : 1 ≤ 4) 1)]
  have hvec : cayleyGenVec exampleZeroColMatrix 1 ∘ otherColEquiv (by omega : 1 ≤ 4) 1 =
      ![-4, -1, 5] := by
    ext k; fin_cases k <;> rfl
  have htarg : cayleyTarget exampleZeroColMatrix s 1 = 2 * s 0 - s 1 := by
    have hD0 : (exampleZeroColMatrix 0 1 : ℤ) = 1 := rfl
    have hD1 : (exampleZeroColMatrix 1 1 : ℤ) = 2 := rfl
    rw [cayleyTarget_eq, hD0, hD1]
    ring
  rw [hvec, htarg, signedScalarPartition_reflection,
    signedScalarPartition_of_nonneg (by decide : ∀ k : Fin 3, (0 : ℤ) ≤ ![1, 5, 4] k)]
  have hcard : (Finset.univ.filter fun k : Fin 3 ↦ (![-4, -1, 5] : Fin 3 → ℤ) k < 0).card = 2 := by
    decide
  have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ (![-4, -1, 5] : Fin 3 → ℤ) k < 0),
      (![-4, -1, 5] : Fin 3 → ℤ) k = -5 := by
    decide
  have habs : (fun k : Fin 3 ↦ ((![-4, -1, 5] : Fin 3 → ℤ) k).natAbs) =
      (fun k : Fin 3 ↦ ((![1, 5, 4] : Fin 3 → ℤ) k).toNat) ∘ cyclicShift3 := by
    ext k; fin_cases k <;> rfl
  have harg : 2 * s 0 - s 1 + -5 = 2 * s 0 - s 1 - 5 := by ring
  rw [hcard, hsum, habs, harg, scalarPartition_def, scalarPartition_def,
    linearDenumerant_comp_equiv cyclicShift3]
  ring

/-- Explicit Cayley contribution $W^2_3(\mathbf{s}) = -W(3s_1 - s_2 - 4, \{1, 8, 4\})$ for the
third column $(1, 3)^T$. -/
theorem cayleyTerm_exampleZeroColMatrix_col2 (s : Fin 2 → ℤ) :
    cayleyTerm exampleZeroColMatrix s 2 =
      -signedScalarPartition ![1, 8, 4] (3 * s 0 - s 1 - 4) := by
  change signedScalarPartition (cayleyGenVec exampleZeroColMatrix 2)
      (cayleyTarget exampleZeroColMatrix s 2) = _
  rw [← signedScalarPartition_comp_equiv (otherColEquiv (by omega : 1 ≤ 4) 2)]
  have hvec : cayleyGenVec exampleZeroColMatrix 2 ∘ otherColEquiv (by omega : 1 ≤ 4) 2 =
      ![-4, 1, 8] := by
    ext k; fin_cases k <;> rfl
  have htarg : cayleyTarget exampleZeroColMatrix s 2 = 3 * s 0 - s 1 := by
    have hD0 : (exampleZeroColMatrix 0 2 : ℤ) = 1 := rfl
    have hD1 : (exampleZeroColMatrix 1 2 : ℤ) = 3 := rfl
    rw [cayleyTarget_eq, hD0, hD1]
    ring
  rw [hvec, htarg, signedScalarPartition_reflection,
    signedScalarPartition_of_nonneg (by decide : ∀ k : Fin 3, (0 : ℤ) ≤ ![1, 8, 4] k)]
  have hcard : (Finset.univ.filter fun k : Fin 3 ↦ (![-4, 1, 8] : Fin 3 → ℤ) k < 0).card = 1 := by
    decide
  have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ (![-4, 1, 8] : Fin 3 → ℤ) k < 0),
      (![-4, 1, 8] : Fin 3 → ℤ) k = -4 := by
    decide
  have habs : (fun k : Fin 3 ↦ ((![-4, 1, 8] : Fin 3 → ℤ) k).natAbs) =
      (fun k : Fin 3 ↦ ((![1, 8, 4] : Fin 3 → ℤ) k).toNat) ∘ cyclicShift3 := by
    ext k; fin_cases k <;> rfl
  have harg : 3 * s 0 - s 1 + -4 = 3 * s 0 - s 1 - 4 := by ring
  rw [hcard, hsum, habs, harg, scalarPartition_def, scalarPartition_def,
    linearDenumerant_comp_equiv cyclicShift3]
  ring

/-- Explicit Cayley contribution $W^2_4(\mathbf{s}) = -W(s_1 - 3s_2 - 25, \{5, 8, 12\})$ for the
fourth column $(3, 1)^T$. -/
theorem cayleyTerm_exampleZeroColMatrix_col3 (s : Fin 2 → ℤ) :
    cayleyTerm exampleZeroColMatrix s 3 =
      -signedScalarPartition ![5, 8, 12] (s 0 - 3 * s 1 - 25) := by
  change signedScalarPartition (cayleyGenVec exampleZeroColMatrix 3)
      (cayleyTarget exampleZeroColMatrix s 3) = _
  rw [← signedScalarPartition_comp_equiv (otherColEquiv (by omega : 1 ≤ 4) 3)]
  have hvec : cayleyGenVec exampleZeroColMatrix 3 ∘ otherColEquiv (by omega : 1 ≤ 4) 3 =
      ![-12, -5, -8] := by
    ext k; fin_cases k <;> rfl
  have htarg : cayleyTarget exampleZeroColMatrix s 3 = s 0 - 3 * s 1 := by
    have hD0 : (exampleZeroColMatrix 0 3 : ℤ) = 3 := rfl
    have hD1 : (exampleZeroColMatrix 1 3 : ℤ) = 1 := rfl
    rw [cayleyTarget_eq, hD0, hD1]
    ring
  rw [hvec, htarg, signedScalarPartition_reflection,
    signedScalarPartition_of_nonneg (by decide : ∀ k : Fin 3, (0 : ℤ) ≤ ![5, 8, 12] k)]
  have hcard :
      (Finset.univ.filter fun k : Fin 3 ↦ (![-12, -5, -8] : Fin 3 → ℤ) k < 0).card = 3 := by
    decide
  have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ (![-12, -5, -8] : Fin 3 → ℤ) k < 0),
      (![-12, -5, -8] : Fin 3 → ℤ) k = -25 := by
    decide
  have habs : (fun k : Fin 3 ↦ ((![-12, -5, -8] : Fin 3 → ℤ) k).natAbs) =
      (fun k : Fin 3 ↦ ((![5, 8, 12] : Fin 3 → ℤ) k).toNat) ∘ cyclicShift3 := by
    ext k; fin_cases k <;> rfl
  have harg : s 0 - 3 * s 1 + -25 = s 0 - 3 * s 1 - 25 := by ring
  rw [hcard, hsum, habs, harg, scalarPartition_def, scalarPartition_def,
    linearDenumerant_comp_equiv cyclicShift3]
  ring

/-- Generalized column contribution $\bar{W}^2_1(\mathbf{s})$ for the zero column
$\mathbf{c}_1 = (0, 4)^T$. -/
theorem generalTerm_exampleZeroColMatrix_col0 (s : Fin 2 → ℤ) :
    generalTerm exampleZeroColMatrix s 0 =
      ∑ jx ∈ Finset.Icc (0 : ℤ) 15,
        (expansionCoeff exampleZeroColMatrix 0 jx (s 1 % 4) : ℤ) *
          signedScalarPartition ![4, 4, 12] (s 0 - jx) := by
  change ∑ jx ∈ Finset.Icc (coeffMin exampleZeroColMatrix 0) (coeffMax exampleZeroColMatrix 0),
      (expansionCoeff exampleZeroColMatrix 0 jx (s 1 % (exampleZeroColMatrix 1 0 : ℤ)) : ℤ) *
        signedScalarPartition (cayleyGenVec exampleZeroColMatrix 0)
          (generalColumnArg (exampleZeroColMatrix 0 0) (exampleZeroColMatrix 1 0)
            (s 0) (s 1) jx (s 1 % (exampleZeroColMatrix 1 0 : ℤ))) = _
  have hD0 : (exampleZeroColMatrix 0 0 : ℤ) = 0 := rfl
  have hD1 : (exampleZeroColMatrix 1 0 : ℤ) = 4 := rfl
  rw [hD0, hD1, coeffMin_exampleZeroColMatrix, coeffMax_exampleZeroColMatrix]
  refine Finset.sum_congr rfl fun jx _ ↦ ?_
  congr 1
  rw [← signedScalarPartition_comp_equiv (otherColEquiv (by omega : 1 ≤ 4) 0)]
  have hvec : cayleyGenVec exampleZeroColMatrix 0 ∘ otherColEquiv (by omega : 1 ≤ 4) 0 =
      ![4, 4, 12] := by
    ext k; fin_cases k <;> rfl
  have harg : generalColumnArg 0 4 (s 0) (s 1) jx (s 1 % 4) = s 0 - jx := by
    change s 0 - jx - (0 : ℤ) * ((s 1 - s 1 % 4) / 4) = s 0 - jx
    ring
  rw [hvec, harg]

/-- Rescaled form of $\bar{W}^2_1(\mathbf{s})$ with generator vector $\{1, 1, 3\}$ restricted to
indices $0 \le j_x \le 15$ satisfying $(s_1 - j_x) \bmod 4 = 0$. -/
theorem generalTerm_exampleZeroColMatrix_col0_div4 (s : Fin 2 → ℤ) :
    generalTerm exampleZeroColMatrix s 0 =
      ∑ jx ∈ (Finset.Icc (0 : ℤ) 15).filter (fun jx ↦ (s 0 - jx) % 4 = 0),
        (expansionCoeff exampleZeroColMatrix 0 jx (s 1 % 4) : ℤ) *
          signedScalarPartition ![1, 1, 3] ((s 0 - jx) / 4) := by
  have hcol : (fun k : Fin 3 ↦ exampleZeroColMatrix 0 (skipColEquiv (0 : Fin 4) k).1) =
      ![1, 1, 3] := by
    ext k; fin_cases k <;> rfl
  have hmax : coeffMax exampleZeroColMatrix 0 = 15 := coeffMax_exampleZeroColMatrix
  have h0 : exampleZeroColMatrix 0 0 = 0 := rfl
  have h1 : exampleZeroColMatrix 1 0 = 4 := rfl
  rw [generalTerm_of_b_zero_filter_dvd exampleZeroColMatrix s h0
      (by decide : 0 < exampleZeroColMatrix 1 0),
    hmax, h1, hcol]
  refine Finset.sum_congr rfl fun jx _ ↦ ?_
  rw [signedScalarPartition_of_nonneg (fun k ↦ by fin_cases k <;> decide)]
  rfl

/-- Row $j_y = 0$ of the $4 \times 16$ expansion coefficient table for `exampleZeroColMatrix`. -/
theorem expansionCoeff_exampleZeroColMatrix_row0 :
    (List.range 16).map (fun jx ↦ expansionCoeff exampleZeroColMatrix 0 (jx : ℤ) 0) =
      [1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0] := by
  decide

/-- Row $j_y = 1$ of the $4 \times 16$ expansion coefficient table for `exampleZeroColMatrix`. -/
theorem expansionCoeff_exampleZeroColMatrix_row1 :
    (List.range 16).map (fun jx ↦ expansionCoeff exampleZeroColMatrix 0 (jx : ℤ) 1) =
      [0, 0, 1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 2, 1, 0, 0] := by
  decide

/-- Row $j_y = 2$ of the $4 \times 16$ expansion coefficient table for `exampleZeroColMatrix`. -/
theorem expansionCoeff_exampleZeroColMatrix_row2 :
    (List.range 16).map (fun jx ↦ expansionCoeff exampleZeroColMatrix 0 (jx : ℤ) 2) =
      [0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 1] := by
  decide

/-- Row $j_y = 3$ of the $4 \times 16$ expansion coefficient table for `exampleZeroColMatrix`. -/
theorem expansionCoeff_exampleZeroColMatrix_row3 :
    (List.range 16).map (fun jx ↦ expansionCoeff exampleZeroColMatrix 0 (jx : ℤ) 3) =
      [0, 1, 0, 1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 0, 1, 0] := by
  decide

/-- Complete $4 \times 16$ expansion coefficient table $(a_{1, j_x, j_y})_{0 \le j_y \le 3,
0 \le j_x \le 15}$ for `exampleZeroColMatrix`. -/
theorem expansionCoeff_exampleZeroColMatrix_table :
    (List.range 4).map (fun jy ↦
      (List.range 16).map (fun jx ↦ expansionCoeff exampleZeroColMatrix 0 (jx : ℤ) (jy : ℤ))) =
      [[1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0],
       [0, 0, 1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 2, 1, 0, 0],
       [0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 1],
       [0, 1, 0, 1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 0, 1, 0]] := by
  decide

private theorem binaryShiftTarget_exampleZeroColMatrix_eval
    (jx jy : ℤ) (t : ℕ) (b0 b1 b2 : Bool) :
    binaryShiftTarget (by omega : 1 ≤ 4) exampleZeroColMatrix 0 jx jy t ![b0, b1, b2] =
      ![jx - 4 * ((if b0 then 3 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0)),
        (jy + 4 * (t : ℤ)) -
          4 * ((if b0 then 1 else 0) + (if b1 then 3 else 0) + (if b2 then 2 else 0))] := by
  ext row
  fin_cases row
  · change (jx + (0 : ℕ) * (t : ℤ) - (4 : ℕ) *
        ∑ k : Fin 3,
          if (![b0, b1, b2] : Fin 3 → Bool) k then
            (reducedCoeffMatrix (by omega : 1 ≤ 4) exampleZeroColMatrix 0 0
              ⟨3 - 1 - k.val, binaryShift_idx_lt le_rfl k⟩ : ℤ)
          else 0) =
        jx - 4 * ((if b0 then 3 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0))
    rw [Fin.sum_univ_three]
    have hb0 : (![b0, b1, b2] : Fin 3 → Bool) 0 = b0 := rfl
    have hb1 : (![b0, b1, b2] : Fin 3 → Bool) 1 = b1 := rfl
    have hb2 : (![b0, b1, b2] : Fin 3 → Bool) 2 = b2 := rfl
    have h0 : (reducedCoeffMatrix (by omega : 1 ≤ 4) exampleZeroColMatrix 0 0
        ⟨3 - 1 - (0 : Fin 3).val, binaryShift_idx_lt le_rfl 0⟩ : ℤ) = 3 := rfl
    have h1 : (reducedCoeffMatrix (by omega : 1 ≤ 4) exampleZeroColMatrix 0 0
        ⟨3 - 1 - (1 : Fin 3).val, binaryShift_idx_lt le_rfl 1⟩ : ℤ) = 1 := rfl
    have h2 : (reducedCoeffMatrix (by omega : 1 ≤ 4) exampleZeroColMatrix 0 0
        ⟨3 - 1 - (2 : Fin 3).val, binaryShift_idx_lt le_rfl 2⟩ : ℤ) = 1 := rfl
    simp only [hb0, hb1, hb2, h0, h1, h2]
    ring
  · change ((jy + (4 : ℕ) * (t : ℤ)) - (4 : ℕ) *
        ∑ k : Fin 3,
          if (![b0, b1, b2] : Fin 3 → Bool) k then
            (reducedCoeffMatrix (by omega : 1 ≤ 4) exampleZeroColMatrix 0 1
              ⟨3 - 1 - k.val, binaryShift_idx_lt le_rfl k⟩ : ℤ)
          else 0) =
        (jy + 4 * (t : ℤ)) -
          4 * ((if b0 then 1 else 0) + (if b1 then 3 else 0) + (if b2 then 2 else 0))
    rw [Fin.sum_univ_three]
    have hb0 : (![b0, b1, b2] : Fin 3 → Bool) 0 = b0 := rfl
    have hb1 : (![b0, b1, b2] : Fin 3 → Bool) 1 = b1 := rfl
    have hb2 : (![b0, b1, b2] : Fin 3 → Bool) 2 = b2 := rfl
    have h0 : (reducedCoeffMatrix (by omega : 1 ≤ 4) exampleZeroColMatrix 0 1
        ⟨3 - 1 - (0 : Fin 3).val, binaryShift_idx_lt le_rfl 0⟩ : ℤ) = 1 := rfl
    have h1 : (reducedCoeffMatrix (by omega : 1 ≤ 4) exampleZeroColMatrix 0 1
        ⟨3 - 1 - (1 : Fin 3).val, binaryShift_idx_lt le_rfl 1⟩ : ℤ) = 3 := rfl
    have h2 : (reducedCoeffMatrix (by omega : 1 ≤ 4) exampleZeroColMatrix 0 1
        ⟨3 - 1 - (2 : Fin 3).val, binaryShift_idx_lt le_rfl 2⟩ : ℤ) = 2 := rfl
    simp only [hb0, hb1, hb2, h0, h1, h2]
    ring

/-- Verification of the $8$ binary-shifted argument columns $\mathbf{s}^2_{000}, \dots,
\mathbf{s}^2_{111}$ for `exampleZeroColMatrix`. -/
theorem binaryShiftTarget_exampleZeroColMatrix_all (jx jy : ℤ) (t : ℕ) :
    let target := binaryShiftTarget (by omega : 1 ≤ 4) exampleZeroColMatrix 0 jx jy t
    let jyt : ℤ := jy + 4 * (t : ℤ)
    target ![false, false, false] = ![jx, jyt] ∧
    target ![false, false, true]  = ![jx - 4, jyt - 8] ∧
    target ![false, true,  false] = ![jx - 4, jyt - 12] ∧
    target ![false, true,  true]  = ![jx - 8, jyt - 20] ∧
    target ![true,  false, false] = ![jx - 12, jyt - 4] ∧
    target ![true,  false, true]  = ![jx - 16, jyt - 12] ∧
    target ![true,  true,  false] = ![jx - 16, jyt - 16] ∧
    target ![true,  true,  true]  = ![jx - 20, jyt - 24] := by
  dsimp only
  simp only [binaryShiftTarget_exampleZeroColMatrix_eval]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext row; fin_cases row <;> simp)

/-- **Complete worked double partition reduction** (, line 2084): for
$\mathbf{D} = \begin{pmatrix} 0 & 1 & 1 & 3 \\ 4 & 2 & 3 & 1 \end{pmatrix}$ and any
$\mathbf{s} = (s_1, s_2)^T$ with $s_2 \ge 2$,
$$W(\mathbf{s}, \mathbf{D}) = W(2s_1 - s_2 - 5, \{1, 5, 4\}) -
W(3s_1 - s_2 - 4, \{1, 8, 4\}) - W(s_1 - 3s_2 - 25, \{5, 8, 12\}) +
\sum_{\substack{0 \le j_x \le 15 \\ (s_1 - j_x) \bmod 4 = 0}}
a_{1, j_x, j_y} W((s_1 - j_x)/4, \{1, 1, 3\}).$$ -/
theorem doublePartition_exampleZeroColMatrix {s : Fin 2 → ℤ}
    (hs1 : 0 ≤ s 1) (hbound : (3 : ℤ) < s 1 + 2) :
    (doublePartition exampleZeroColMatrix s : ℤ) =
      signedScalarPartition ![1, 5, 4] (2 * s 0 - s 1 - 5) -
      signedScalarPartition ![1, 8, 4] (3 * s 0 - s 1 - 4) -
      signedScalarPartition ![5, 8, 12] (s 0 - 3 * s 1 - 25) +
      ∑ jx ∈ (Finset.Icc (0 : ℤ) 15).filter (fun jx ↦ (s 0 - jx) % 4 = 0),
        (expansionCoeff exampleZeroColMatrix 0 jx (s 1 % 4) : ℤ) *
          signedScalarPartition ![1, 1, 3] ((s 0 - jx) / 4) := by
  have hother : ∀ j : Fin 4, j ≠ 0 →
      0 < exampleZeroColMatrix 1 j ∧
        Nat.Coprime (exampleZeroColMatrix 0 j) (exampleZeroColMatrix 1 j) ∧
        (exampleZeroColMatrix 1 j : ℤ) < s 1 + 2 := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact ⟨by decide, by decide, by change (2 : ℤ) < s 1 + 2; omega⟩
    · exact ⟨by decide, by decide, hbound⟩
    · exact ⟨by decide, by decide, by change (1 : ℤ) < s 1 + 2; omega⟩
  rw [doublePartition_single_zero_col (by omega : 1 ≤ 4)
    isPairwiseNoncollinear_exampleZeroColMatrix rfl (by decide : 0 < exampleZeroColMatrix 1 0)
    hs1 hother]
  have herase : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  rw [herase, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, cayleyTerm_exampleZeroColMatrix_col1,
    cayleyTerm_exampleZeroColMatrix_col2, cayleyTerm_exampleZeroColMatrix_col3,
    generalTerm_exampleZeroColMatrix_col0_div4 s]
  ring

/-- Counterexample on `exampleZeroColMatrix` showing that the printed
formula with an inner summation over all binary indices $\mathbf{i}(r) \in \{0, 1\}^r$ in
equations – (`arXiv:2310.00538`) differs from the
individual shifted target vector $\mathbf{s}^2_{000}(t) = (j_x, j_y + 4t)^T$ when $j_x = 0,
j_y = 0, t = 0$. -/
theorem errata_qCayley08_counterexample :
    (let target := binaryShiftTarget (by omega : 1 ≤ 4) exampleZeroColMatrix 0 0 0 0
     let s0 : Fin 2 → ℤ := ![0, 0]
     (fun row : Fin 2 ↦
       s0 row - (4 : ℤ) * ∑ bits : Fin 3 → Bool,
         ∑ k : Fin 3,
           if bits k then
             (reducedCoeffMatrix (by omega : 1 ≤ 4) exampleZeroColMatrix 0 row
               ⟨3 - 1 - k.val, binaryShift_idx_lt le_rfl k⟩ : ℤ)
           else 0) ≠ target ![false, false, false]) := by
  dsimp only
  intro h
  have h0 := congrFun h 0
  rw [binaryShiftTarget_exampleZeroColMatrix_eval] at h0
  revert h0
  decide

end WorkedZeroColumnExample

end Papers.arxiv_2310_00538
