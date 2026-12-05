module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_07978.AlgorithmEKG1AndEx3
public import Papers.arxiv_2305_07978.AlgorithmEKG2
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FinCases

/-!
# Example 4: Perron-Vector Sensitivity and Edge Perturbation on `G₁` and `G₂`

Formalization of Example 4 (`\label{ex4}`, `main.tex`, lines 864–926)
of Silvia Noschese and Lothar Reichel, *Network analysis with the aid of the path length matrix*
(`arXiv:2305.07978v1`):

1. **Graph `G₁` (`matrixA1`) at `K = 2` (`lines 868–900`)**:
   - Stabilization `A₁^{2,⋆} = A₁^{3,⋆} = A₁^{4,⋆}`
     (`pathLengthMatrix_matrixA1_two_eq_three_eq_four`), explicit reciprocal `2`-path length
     matrix `A₁^{2,⋆,-1}` (`reciprocalPathLengthMatrix_matrixA1_two`), and harmonic
     `2`-centralities `h₂ = [3.5, 3.5, 3, 3, 3]ᵀ` (`harmonicKOut_matrixA1_two`,
     `harmonicKIn_matrixA1_two`).
   - Exact algebraic Perron root `ρ₂ = (3 + √97) / 4` (`perronRootA1`) and unit Perron eigenvector
     `x₂` (`perronVecA1`, `isRightPerronVec_perronVecA1`, `isLeftPerronVec_perronVecA1`), together
     with numerical bounds `x₂ ≈ [0.47, 0.47, 0.43, 0.43, 0.43]ᵀ` and `A₁(0, 1) = 0`
     (`perronVecA1_bounds`).
   - Edge selection `eKG1Pair matrixA1 2 = (0, 2)` and
     `eKG2Pair matrixA1 perronVecA1 perronVecA1 = (0, 2)` (matching 1-based `(1, 3)`), perturbed
     matrix `\tilde{A}_1` (`matrixA1Tilde`), global `2`-efficiency increase from `4 / 5` (`0.80`)
     to `19 / 20` (`0.95`), and invariance
     `globalKEfficiency (halveSymmEdge matrixA1 i j) 2 = 19 / 20` across every existing edge
     `0 < matrixA1 i j` (`globalKEfficiency_halveSymmEdge_matrixA1_of_pos`).
2. **Graph `G₂` (`matrixA2`) at `K = 2` (`lines 902–926`)**:
   - Exact reciprocal `2`-path length matrix `A₂^{2,⋆,-1}`
     (`reciprocalPathLengthMatrix_matrixA2_two`) and harmonic `2`-centralities
     `h₂ = [1.5, 1.5, 2]ᵀ` (`harmonicKOut_matrixA2_two`, `harmonicKIn_matrixA2_two`).
   - Exact algebraic Perron root `ρ₂ = (1 + √33) / 4` (`perronRootA2`) and unit Perron eigenvector
     `x₂` (`perronVecA2`, `isRightPerronVec_perronVecA2`, `isLeftPerronVec_perronVecA2`), with
     numerical bounds `x₂ ≈ [0.54, 0.54, 0.64]ᵀ` (`perronVecA2_bounds`).
   - Edge selection (`eKG1Pair_matrixA2_two`, `eKG2Pair_matrixA2_two`), perturbed matrix
     `\tilde{A}_2'` (`matrixA2TildePrime = halveSymmEdge matrixA2 2 0`), global `2`-efficiency
     increase from `5 / 6` (`≈ 0.83`) to `11 / 9` (`≈ 1.22`), diameter reduction from `2` to
     `1.5`, and equivalence with `(2, 1)` (`matrixA2Tilde` from Example 3).

## Main declarations

- `pathLengthMatrix_matrixA1_two_eq_three_eq_four`, `reciprocalPathLengthMatrix_matrixA1_two`,
  `harmonicKOut_matrixA1_two`, `harmonicKIn_matrixA1_two`
- `perronRootA1`, `perronRootA1_def`, `perronVecA1`, `perronVecA1_def`, `perronVecA1_apply`,
  `isRightPerronVec_perronVecA1`, `isLeftPerronVec_perronVecA1`, `perronVecA1_bounds`
- `eKG1Pair_matrixA1_two`, `eKG2Pair_matrixA1_two`, `matrixA1Tilde`, `matrixA1Tilde_def`,
  `matrixA1Tilde_apply`, `eKG1_matrixA1_two`, `eKG2_matrixA1_two`,
  `globalKEfficiency_matrixA1_two`, `globalKEfficiency_matrixA1Tilde_two`,
  `globalKEfficiency_halveSymmEdge_matrixA1_of_pos`
- `reciprocalPathLengthMatrix_matrixA2_two`, `harmonicKOut_matrixA2_two`,
  `harmonicKIn_matrixA2_two`
- `perronRootA2`, `perronRootA2_def`, `perronVecA2`, `perronVecA2_def`, `perronVecA2_apply`,
  `isRightPerronVec_perronVecA2`, `isLeftPerronVec_perronVecA2`, `perronVecA2_bounds`
- `eKG1Pair_matrixA2_two`, `eKG2Pair_matrixA2_two`, `matrixA2TildePrime`,
  `matrixA2TildePrime_def`, `matrixA2TildePrime_apply`, `eKG1_matrixA2_two`, `eKG2_matrixA2_two`,
  `globalKEfficiency_matrixA2_two`, `globalKEfficiency_matrixA2TildePrime_two`,
  `graphDiam_matrixA2TildePrime`, `matrixA2TildePrime_eq_matrixA2Tilde_results`

## Source correspondence

- `main.tex`, Section 4.1.2, Example 4 (`\label{ex4}`,
  lines 864–926):
  - `G₁` (`matrixA1`) analysis (lines 868–900): `pathLengthMatrix_matrixA1_two_eq_three_eq_four`
    through `globalKEfficiency_halveSymmEdge_matrixA1_of_pos`.
  - `G₂` (`matrixA2`) analysis (lines 902–926): `reciprocalPathLengthMatrix_matrixA2_two` through
    `matrixA2TildePrime_eq_matrixA2Tilde_results`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_07978

open Matrix SimpleGraph

/-! ### 1. Graph `G₁` (`matrixA1`) at `K = 2` (`lines 868–900`) -/

section ExampleFourG1

private lemma isSimpleWeightMatrix_matrixA1 : IsSimpleWeightMatrix matrixA1 := by
  rw [← graphG1_adjMatrix]
  exact isSimpleWeightMatrix_adjMatrix graphG1

private lemma isSymm_matrixA1 : matrixA1.IsSymm := by
  rw [← graphG1_adjMatrix]
  exact SimpleGraph.isSymm_adjMatrix graphG1

private lemma sum_erase_fin5 (f : Fin 5 → ℝ) (i : Fin 5) :
    ∑ j ∈ Finset.univ.erase i, f j = (∑ j : Fin 5, f j) - f i :=
  eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ f (Finset.mem_univ i))

private lemma pathLengthMatrix_matrixA1_two_le_four (i j : Fin 5) :
    pathLengthMatrix matrixA1 2 i j ≤ pathLengthMatrix matrixA1 4 i j := by
  rw [pathLengthMatrix_matrixA1_four, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [pathLengthMatrix_diag_eq_zero isSimpleWeightMatrix_matrixA1 2 i]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    by_cases hadj : (i.val < 2) ≠ (j.val < 2)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hadj).elim]
      calc pathLengthMatrix matrixA1 2 i j
          ≤ pathLengthMatrix matrixA1 1 i j :=
            pathLengthMatrix_antitone_k matrixA1 (by omega) i j
        _ = (1 : WithTop ℝ) := by
          rw [pathLengthMatrix_one_of_ne matrixA1 hij, matrixA1_apply, ite_eq_left hadj]
          simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hadj h).elim]
      let h : Fin 5 := if i.val < 2 then 2 else 0
      have hih : i ≠ h := by fin_cases i <;> decide
      have hhj : h ≠ j := by fin_cases i <;> fin_cases j <;> simp_all [h]
      have haih : matrixA1 i h = 1 := by
        fin_cases i <;> simp [h, matrixA1_apply]
      have hahj : matrixA1 h j = 1 := by
        fin_cases i <;> fin_cases j <;> simp_all [h, matrixA1_apply]
      calc pathLengthMatrix matrixA1 2 i j
          ≤ pathLengthMatrix matrixA1 1 i h + pathLengthMatrix matrixA1 1 h j :=
            (pathLengthMatrix_add_apply matrixA1 1 1 i j).trans_le
              (Finset.inf_le (Finset.mem_univ h))
        _ = (2 : WithTop ℝ) := by
          rw [pathLengthMatrix_one_of_ne matrixA1 hih,
            pathLengthMatrix_one_of_ne matrixA1 hhj, haih, hahj]
          norm_num

/-- **Example 4 (`\label{ex4}`, line 869)**: for `G₁` (`matrixA1`), the min-plus path length
matrices stabilize at `K = 2`: `A₁^{2,⋆} = A₁^{3,⋆} = A₁^{4,⋆}`. -/
theorem pathLengthMatrix_matrixA1_two_eq_three_eq_four :
    pathLengthMatrix matrixA1 2 = pathLengthMatrix matrixA1 3 ∧
      pathLengthMatrix matrixA1 3 = pathLengthMatrix matrixA1 4 := by
  have h24 : pathLengthMatrix matrixA1 2 = pathLengthMatrix matrixA1 4 := by
    ext i j
    exact le_antisymm (pathLengthMatrix_matrixA1_two_le_four i j)
      (pathLengthMatrix_antitone_k matrixA1 (by omega) i j)
  have h34 : pathLengthMatrix matrixA1 3 = pathLengthMatrix matrixA1 4 := by
    ext i j
    exact le_antisymm (h24 ▸ pathLengthMatrix_antitone_k matrixA1 (by omega) i j)
      (pathLengthMatrix_antitone_k matrixA1 (by omega) i j)
  exact ⟨h24.trans h34.symm, h34⟩

/-- **Example 4 (`\label{ex4}`, lines 870–878)**: exact `5 × 5` reciprocal `2`-path length matrix
`A₁^{2,⋆,-1}` with `0` on the diagonal, `1` across the bipartition `(i < 2) ≠ (j < 2)`, and `0.5`
within each part. -/
theorem reciprocalPathLengthMatrix_matrixA1_two :
    reciprocalPathLengthMatrix matrixA1 2 =
      Matrix.of fun i j : Fin 5 ↦
        if i = j then (0 : ℝ) else if (i.val < 2) ≠ (j.val < 2) then 1 else 0.5 := by
  ext i j
  rw [reciprocalPathLengthMatrix_def, Matrix.of_apply, Matrix.of_apply,
    pathLengthMatrix_matrixA1_two_eq_three_eq_four.1,
    pathLengthMatrix_matrixA1_two_eq_three_eq_four.2, pathLengthMatrix_matrixA1_four,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- **Example 4 (`\label{ex4}`, lines 879–880)**: harmonic `2`-out-centrality vector of `matrixA1`
is `h₂ = [3.5, 3.5, 3, 3, 3]ᵀ`. -/
theorem harmonicKOut_matrixA1_two (i : Fin 5) :
    harmonicKOut matrixA1 2 i = if i.val < 2 then 3.5 else 3 := by
  rw [harmonicKOut_def, sum_erase_fin5, Fin.sum_univ_five]
  fin_cases i <;>
    simp only [reciprocalPathLengthMatrix_matrixA1_two, Matrix.of_apply] <;>
    norm_num

/-- Harmonic `2`-in-centrality vector of `matrixA1` coincides with `harmonicKOut matrixA1 2`. -/
theorem harmonicKIn_matrixA1_two (i : Fin 5) :
    harmonicKIn matrixA1 2 i = if i.val < 2 then 3.5 else 3 := by
  rw [isSymm_harmonicKIn_eq_harmonicKOut isSymm_matrixA1, harmonicKOut_matrixA1_two]

/-- Exact Perron root `ρ₂ = (3 + √97) / 4` of `A₁^{2,⋆,-1}` in Example 4. -/
noncomputable def perronRootA1 : ℝ := (3 + Real.sqrt 97) / 4

/-- Definitional unfolding of `perronRootA1`. -/
theorem perronRootA1_def : perronRootA1 = (3 + Real.sqrt 97) / 4 := by rfl

/-- Exact unit Perron eigenvector `x₂` of `A₁^{2,⋆,-1}` in Example 4. -/
noncomputable def perronVecA1 : Fin 5 → ℝ :=
  fun i ↦
    if i.val < 2 then 6 / Real.sqrt ((291 + 3 * Real.sqrt 97) / 2)
    else ((1 + Real.sqrt 97) / 2) / Real.sqrt ((291 + 3 * Real.sqrt 97) / 2)

/-- Definitional unfolding of `perronVecA1`. -/
theorem perronVecA1_def :
    perronVecA1 =
      fun i : Fin 5 ↦
        if i.val < 2 then 6 / Real.sqrt ((291 + 3 * Real.sqrt 97) / 2)
        else ((1 + Real.sqrt 97) / 2) / Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) := by
  rfl

/-- Entrywise evaluation of `perronVecA1`. -/
@[simp, grind =]
theorem perronVecA1_apply (i : Fin 5) :
    perronVecA1 i =
      if i.val < 2 then 6 / Real.sqrt ((291 + 3 * Real.sqrt 97) / 2)
      else ((1 + Real.sqrt 97) / 2) / Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) := by
  rfl

/-- `perronVecA1` is a unit right Perron eigenvector of `reciprocalPathLengthMatrix matrixA1 2`
with eigenvalue `perronRootA1`. -/
theorem isRightPerronVec_perronVecA1 :
    IsRightPerronVec (reciprocalPathLengthMatrix matrixA1 2) perronRootA1 perronVecA1 := by
  have hs97 : Real.sqrt 97 ^ 2 = 97 := Real.sq_sqrt (by norm_num)
  have hs97_pos : 0 < Real.sqrt 97 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsnum : Real.sqrt (291 + 3 * Real.sqrt 97) ^ 2 = 291 + 3 * Real.sqrt 97 :=
    Real.sq_sqrt (by positivity)
  have hD_pos : 0 < (291 + 3 * Real.sqrt 97) / 2 := by positivity
  have hsD_pos : 0 < Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) := Real.sqrt_pos.mpr hD_pos
  refine isRightPerronVec_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [perronRootA1_def]; linarith
  · intro i
    simp only [perronVecA1_apply]
    split_ifs <;> positivity
  · rw [Fin.sum_univ_five]
    simp only [perronVecA1_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    have hne : Real.sqrt (291 + 3 * Real.sqrt 97) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
    nlinarith [hs97, hs2, hsnum]
  · ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul,
      reciprocalPathLengthMatrix_matrixA1_two, Matrix.of_apply, perronVecA1_apply,
      perronRootA1_def]
    have hne : Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) ≠ 0 := hsD_pos.ne'
    fin_cases i <;> norm_num <;> field_simp <;> nlinarith [hs97]

/-- `perronVecA1` is a unit left Perron eigenvector of `reciprocalPathLengthMatrix matrixA1 2`
with eigenvalue `perronRootA1`. -/
theorem isLeftPerronVec_perronVecA1 :
    IsLeftPerronVec (reciprocalPathLengthMatrix matrixA1 2) perronRootA1 perronVecA1 :=
  (isSymm_isLeftPerronVec_iff (isSymm_reciprocalPathLengthMatrix isSymm_matrixA1 2)
    perronRootA1 perronVecA1).mpr isRightPerronVec_perronVecA1

/-- **Example 4 (`\label{ex4}`, lines 880–885)**: numerical bounds
`x₂ ≈ [0.47, 0.47, 0.43, 0.43, 0.43]ᵀ`, strict dominance `perronVecA1 2 < perronVecA1 0`, and
non-adjacency `matrixA1 0 1 = 0`. -/
theorem perronVecA1_bounds :
    |perronVecA1 0 - 0.47| < 0.005 ∧
      |perronVecA1 2 - 0.43| < 0.005 ∧
      perronVecA1 2 < perronVecA1 0 ∧
      matrixA1 0 1 = 0 := by
  have h97_lo : (9.84 : ℝ) < Real.sqrt 97 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h97_hi : Real.sqrt 97 < 9.85 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hD_lo : (12.659 : ℝ) < Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hD_hi : Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) < 12.661 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  have hsD_pos : 0 < Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) := by linarith
  have hv0 : perronVecA1 0 = 6 / Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) := by
    rw [perronVecA1_apply, ite_eq_left (by decide)]
  have hv2 : perronVecA1 2 =
      ((1 + Real.sqrt 97) / 2) / Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) := by
    rw [perronVecA1_apply, ite_eq_right (by decide)]
  have hv0_lo : (0.465 : ℝ) < 6 / Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) :=
    (lt_div_iff₀ hsD_pos).mpr (by nlinarith)
  have hv0_hi : 6 / Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) < 0.475 :=
    (div_lt_iff₀ hsD_pos).mpr (by nlinarith)
  have hv2_lo :
      (0.425 : ℝ) < ((1 + Real.sqrt 97) / 2) / Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) :=
    (lt_div_iff₀ hsD_pos).mpr (by nlinarith)
  have hv2_hi :
      ((1 + Real.sqrt 97) / 2) / Real.sqrt ((291 + 3 * Real.sqrt 97) / 2) < 0.435 :=
    (div_lt_iff₀ hsD_pos).mpr (by nlinarith)
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_,
    by simp [matrixA1_apply]⟩
  rw [hv2, hv0]
  exact div_lt_div_of_pos_right (by linarith) hsD_pos

/-- **Example 4 (`\label{ex4}`, line 886)**: `eKG1Pair matrixA1 2 = (0, 2)` (matching 1-based
`(1, 3)`). -/
theorem eKG1Pair_matrixA1_two : eKG1Pair matrixA1 2 = (0, 2) := by
  obtain ⟨hpair, hp1_min, hp2_min⟩ := eKG1Pair_spec matrixA1 2
  obtain ⟨hp1_center, hp2_max⟩ := (isEKG1Pair_iff matrixA1 2 _ _).mp hpair
  have hp1_eq : (eKG1Pair matrixA1 2).1 = 0 :=
    le_antisymm
      (hp1_min 0 (by simp only [harmonicKIn_matrixA1_two]; split_ifs <;> simp at *; norm_num))
      (Fin.zero_le _)
  have hp2_eq : (eKG1Pair matrixA1 2).2 = 2 := by
    have hmax2 := hp2_max 2
    rw [hp1_eq] at hmax2
    simp only [harmonicKOut_matrixA1_two, matrixA1_apply] at hmax2
    cases hpeq : eKG1Pair matrixA1 2 with
    | mk p1 p2 =>
      rw [hpeq] at hp1_eq hmax2 hp2_min
      fin_cases p2
      · simp at hmax2; norm_num at hmax2
      · simp at hmax2; norm_num at hmax2
      · rfl
      · have hle2 : (3 : Fin 5) ≤ 2 :=
          hp2_min 2 (by simp [harmonicKOut_matrixA1_two, matrixA1_apply])
        omega
      · have hle2 : (4 : Fin 5) ≤ 2 :=
          hp2_min 2 (by simp [harmonicKOut_matrixA1_two, matrixA1_apply])
        omega
  exact Prod.ext hp1_eq hp2_eq

/-- **Example 4 (`\label{ex4}`, line 886)**: `eKG2Pair matrixA1 perronVecA1 perronVecA1 = (0, 2)`
(matching 1-based `(1, 3)`). -/
theorem eKG2Pair_matrixA1_two : eKG2Pair matrixA1 perronVecA1 perronVecA1 = (0, 2) := by
  let p := eKG2Pair matrixA1 perronVecA1 perronVecA1
  have hpos : ∀ i : Fin 5, 0 < perronVecA1 i :=
    (isRightPerronVec_iff.mp isRightPerronVec_perronVecA1).2.1
  have hexA1 : ∃ i j : Fin 5, 0 < matrixA1 i j := ⟨0, 2, by simp [matrixA1_apply]⟩
  obtain ⟨hp_pos, _⟩ := isEKG2Pair_iff.mp
    (eKG2Pair_spec hexA1 (fun i ↦ (hpos i).le) (fun j ↦ (hpos j).le))
  have hval : ∀ a b : Fin 5, 0 < matrixA1 a b →
      wilkinsonMatrix perronVecA1 perronVecA1 a b = perronVecA1 0 * perronVecA1 2 := by
    intro a b hab
    simp only [matrixA1_apply] at hab
    have hne : (a.val < 2) ≠ (b.val < 2) := by
      by_contra h; simp [h] at hab
    rw [wilkinsonMatrix_apply, perronVecA1_apply, perronVecA1_apply, perronVecA1_apply,
      perronVecA1_apply]
    by_cases ha : a.val < 2
    · have hb : ¬ b.val < 2 := fun hb ↦ hne (propext (iff_of_true ha hb))
      simp [ha, hb]
    · have hb : b.val < 2 := by tauto
      simp [ha, hb, mul_comm]
  have hscore_eq : ∀ q : Fin 5 ×ₗ Fin 5,
      (if 0 < matrixA1 (ofLex q).1 (ofLex q).2 then
        wilkinsonMatrix perronVecA1 perronVecA1 (ofLex q).1 (ofLex q).2
      else -1) =
        if 0 < matrixA1 (ofLex q).1 (ofLex q).2 then perronVecA1 0 * perronVecA1 2 else -1 := by
    intro q
    split_ifs with hq
    · exact hval _ _ hq
    · rfl
  let maxScore :=
    Finset.univ.sup' Finset.univ_nonempty fun q : Fin 5 ×ₗ Fin 5 ↦
      if 0 < matrixA1 (ofLex q).1 (ofLex q).2 then
        wilkinsonMatrix perronVecA1 perronVecA1 (ofLex q).1 (ofLex q).2
      else -1
  have hmax : maxScore = perronVecA1 0 * perronVecA1 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
    · rw [hscore_eq]
      split_ifs
      · exact le_rfl
      · have hprod : 0 < perronVecA1 0 * perronVecA1 2 := mul_pos (hpos 0) (hpos 2)
        linarith
    · exact (Finset.le_sup' (fun q : Fin 5 ×ₗ Fin 5 ↦
          if 0 < matrixA1 (ofLex q).1 (ofLex q).2 then
            wilkinsonMatrix perronVecA1 perronVecA1 (ofLex q).1 (ofLex q).2
          else -1) (Finset.mem_univ (toLex (0, 2)))).trans_eq'
        (by simp [matrixA1_apply])
  have hle_lex : toLex p ≤ toLex (0, 2) := by
    have hmem02 : toLex (0, 2) ∈ Finset.univ.filter fun q : Fin 5 ×ₗ Fin 5 ↦
        (if 0 < matrixA1 (ofLex q).1 (ofLex q).2 then
          wilkinsonMatrix perronVecA1 perronVecA1 (ofLex q).1 (ofLex q).2
        else -1) = maxScore :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmax]; simp [matrixA1_apply]⟩
    have hmin_le : (Finset.univ.filter fun q : Fin 5 ×ₗ Fin 5 ↦
        (if 0 < matrixA1 (ofLex q).1 (ofLex q).2 then
          wilkinsonMatrix perronVecA1 perronVecA1 (ofLex q).1 (ofLex q).2
        else -1) = maxScore).min' ⟨toLex (0, 2), hmem02⟩ ≤ toLex (0, 2) :=
      Finset.min'_le _ (toLex (0, 2)) hmem02
    simpa [p, eKG2Pair_def, maxScore] using hmin_le
  have hge_lex : toLex (0, 2) ≤ toLex p := by
    have hp_pos' : 0 < matrixA1 p.1 p.2 := hp_pos
    obtain ⟨p1, p2⟩ := p
    fin_cases p1 <;> fin_cases p2 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, matrixA1_apply] at hp_pos' ⊢ <;>
      first | decide | (exfalso; norm_num at hp_pos')
  exact toLex.injective (le_antisymm hle_lex hge_lex)

/-- Perturbed adjacency matrix `\tilde{A}_1` of Example 4 (`\label{ex4}`, lines 887–895) obtained
from `matrixA1` by halving the symmetric edge `(0, 2)` (`(1, 3)` in 1-based indexing). -/
noncomputable def matrixA1Tilde : Matrix (Fin 5) (Fin 5) ℝ := halveSymmEdge matrixA1 0 2

/-- Definitional unfolding of `matrixA1Tilde`. -/
theorem matrixA1Tilde_def : matrixA1Tilde = halveSymmEdge matrixA1 0 2 := by rfl

/-- Entrywise evaluation of `matrixA1Tilde`. -/
@[simp, grind =]
theorem matrixA1Tilde_apply (i j : Fin 5) :
    matrixA1Tilde i j =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (0.5 : ℝ)
      else if (i.val < 2) ≠ (j.val < 2) then 1 else 0 := by
  rw [matrixA1Tilde_def, halveSymmEdge_apply, matrixA1_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- **Example 4 (`\label{ex4}`, lines 886–898)**: `eKG1 matrixA1 true 2` returns
`(matrixA1Tilde, 4 / 5)`. -/
theorem eKG1_matrixA1_two : eKG1 matrixA1 true 2 = (matrixA1Tilde, 4 / 5) := by
  simp only [eKG1_def, eKG1Pair_matrixA1_two, ite_true, ← matrixA1Tilde_def]
  congr 1
  rw [globalKEfficiency_def]
  simp_rw [sum_erase_fin5, Fin.sum_univ_five]
  simp only [Fintype.card_fin, reciprocalPathLengthMatrix_matrixA1_two, Matrix.of_apply]
  norm_num

/-- **Example 4 (`\label{ex4}`, lines 886–898)**: `eKG2 matrixA1 perronVecA1 perronVecA1 true 2`
returns `(matrixA1Tilde, 4 / 5)`. -/
theorem eKG2_matrixA1_two :
    eKG2 matrixA1 perronVecA1 perronVecA1 true 2 = (matrixA1Tilde, 4 / 5) := by
  have h45 : globalKEfficiency matrixA1 2 = 4 / 5 := by
    simpa [eKG1_snd] using congrArg Prod.snd eKG1_matrixA1_two
  simp only [eKG2_def, eKG2Pair_matrixA1_two, ite_true, ← matrixA1Tilde_def, h45]

/-- **Example 4 (`\label{ex4}`, line 898)**: initial global `2`-efficiency of `matrixA1` is
`e_{G₁}^2 = 4 / 5` (`0.80`). -/
theorem globalKEfficiency_matrixA1_two : globalKEfficiency matrixA1 2 = 4 / 5 := by
  simpa [eKG1_snd] using congrArg Prod.snd eKG1_matrixA1_two

private lemma halveSymmEdge_comm {V : Type*} [DecidableEq V] (A : Matrix V V ℝ) (u v : V) :
    halveSymmEdge A u v = halveSymmEdge A v u := by
  ext i j
  simp [halveSymmEdge_apply, or_comm]

private def stepA1N (a b x y : Fin 5) : WithTop ℕ :=
  if x = y then 0
  else if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then ((1 : ℕ) : WithTop ℕ)
  else if (x.val < 2) ≠ (y.val < 2) then ((2 : ℕ) : WithTop ℕ)
  else ⊤

private def resA1N (a b x y : Fin 5) : WithTop ℕ :=
  if x = y then 0
  else if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then ((1 : ℕ) : WithTop ℕ)
  else if (x.val < 2) ≠ (y.val < 2) then ((2 : ℕ) : WithTop ℕ)
  else if (x.val < 2 ∧ y.val < 2) ∨ x = b ∨ y = b then ((3 : ℕ) : WithTop ℕ)
  else ((4 : ℕ) : WithTop ℕ)

private lemma stepA1N_min_eq_resA1N_of_mem {a b : Fin 5}
    (hab : (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4)) (x y : Fin 5) :
    min (stepA1N a b x 0 + stepA1N a b 0 y)
      (min (stepA1N a b x 1 + stepA1N a b 1 y)
        (min (stepA1N a b x 2 + stepA1N a b 2 y)
          (min (stepA1N a b x 3 + stepA1N a b 3 y)
            (stepA1N a b x 4 + stepA1N a b 4 y)))) = resA1N a b x y := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    revert x y <;> decide

private noncomputable def halfNatToReal (n : ℕ) : ℝ := (n : ℝ) / 2

private lemma withTop_map_half_add (u v : WithTop ℕ) :
    WithTop.map halfNatToReal (u + v) =
      WithTop.map halfNatToReal u + WithTop.map halfNatToReal v := by
  cases u <;> cases v <;>
    simp only [WithTop.map_top, WithTop.map_coe, top_add, add_top, ← WithTop.coe_add,
      halfNatToReal, Nat.cast_add, add_div]

private lemma withTop_map_half_min (u v : WithTop ℕ) :
    WithTop.map halfNatToReal (min u v) =
      min (WithTop.map halfNatToReal u) (WithTop.map halfNatToReal v) := by
  cases u with
  | top => simp only [WithTop.map_top, min_top_left]
  | coe m =>
    cases v with
    | top => simp only [WithTop.map_top, min_top_right]
    | coe n =>
      simp only [WithTop.map_coe, ← WithTop.coe_min]
      congr 1
      by_cases h : m ≤ n
      · rw [min_eq_left h, min_eq_left (by simp only [halfNatToReal]; gcongr)]
      · rw [min_eq_right (le_of_not_ge h),
          min_eq_right (by simp only [halfNatToReal]; gcongr; exact le_of_not_ge h)]

private lemma pathLengthMatrix_halveSymmEdge_matrixA1_two {a b : Fin 5}
    (ha : a.val < 2) (hb : 2 ≤ b.val) :
    pathLengthMatrix (halveSymmEdge matrixA1 a b) 2 =
      Matrix.of fun x y : Fin 5 ↦
        if x = y then (0 : WithTop ℝ)
        else if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then ((0.5 : ℝ) : WithTop ℝ)
        else if (x.val < 2) ≠ (y.val < 2) then ((1 : ℝ) : WithTop ℝ)
        else if (x.val < 2 ∧ y.val < 2) ∨ x = b ∨ y = b then ((1.5 : ℝ) : WithTop ℝ)
        else ((2 : ℝ) : WithTop ℝ) := by
  have hinf5 : ∀ f : Fin 5 → WithTop ℝ,
      Finset.univ.inf f = min (f 0) (min (f 1) (min (f 2) (min (f 3) (f 4)))) := fun f ↦
    le_antisymm
      (le_min (Finset.inf_le (Finset.mem_univ 0))
        (le_min (Finset.inf_le (Finset.mem_univ 1))
          (le_min (Finset.inf_le (Finset.mem_univ 2))
            (le_min (Finset.inf_le (Finset.mem_univ 3))
              (Finset.inf_le (Finset.mem_univ 4))))))
      (Finset.le_inf fun i _ ↦ by
        fin_cases i
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        · exact (min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        · exact (min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have h1 : ∀ u v : Fin 5, pathLengthMatrix (halveSymmEdge matrixA1 a b) 1 u v =
      WithTop.map halfNatToReal (stepA1N a b u v) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      rw [pathLengthMatrix_one_diag]
      simp [stepA1N, halfNatToReal]
    · rw [pathLengthMatrix_one_of_ne _ huv]
      rw [halveSymmEdge_apply, matrixA1_apply]
      simp only [stepA1N, huv, reduceIte]
      by_cases hab : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · have hbip : (u.val < 2) ≠ (v.val < 2) := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · intro h; rw [h] at ha; omega
          · intro h; rw [← h] at ha; omega
        rw [ite_eq_left hab, ite_eq_left hab, ite_eq_left hbip, ite_eq_right (by norm_num)]
        congr 1; norm_num [halfNatToReal]
      · rw [ite_eq_right hab, ite_eq_right hab]
        by_cases hbip : (u.val < 2) ≠ (v.val < 2)
        · rw [ite_eq_left hbip, ite_eq_left hbip, ite_eq_right (by norm_num)]
          congr 1; norm_num [halfNatToReal]
        · rw [ite_eq_right hbip, ite_eq_right hbip]
          simp only [WithTop.map_top, reduceIte]
  have hab_cases : (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4) := by
    fin_cases a <;> fin_cases b <;> first | decide | (exfalso; revert ha hb; decide)
  ext x y
  rw [show (2 : ℕ) = 1 + 1 by rfl, pathLengthMatrix_succ_apply, hinf5, Matrix.of_apply]
  simp only [h1, ← withTop_map_half_add, ← withTop_map_half_min,
    stepA1N_min_eq_resA1N_of_mem hab_cases]
  simp only [resA1N]
  split_ifs <;> simp [halfNatToReal] <;> norm_num

/-- **Example 4 (`\label{ex4}`, lines 896–900)**: halving any existing edge `0 < matrixA1 i j` of
`G₁` yields the exact same global `2`-efficiency `19 / 20` (`0.95`). -/
theorem globalKEfficiency_halveSymmEdge_matrixA1_of_pos (i j : Fin 5) (hij : 0 < matrixA1 i j) :
    globalKEfficiency (halveSymmEdge matrixA1 i j) 2 = 19 / 20 := by
  have heff_pair : ∀ a b : Fin 5, a.val < 2 → 2 ≤ b.val →
      globalKEfficiency (halveSymmEdge matrixA1 a b) 2 = 19 / 20 := by
    intro a b ha hb
    have hrec : ∀ x y : Fin 5,
        reciprocalPathLengthMatrix (halveSymmEdge matrixA1 a b) 2 x y =
          if x = y then 0
          else if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 2
          else if (x.val < 2) ≠ (y.val < 2) then 1
          else if (x.val < 2 ∧ y.val < 2) ∨ x = b ∨ y = b then 2 / 3
          else 0.5 := by
      intro x y
      rw [reciprocalPathLengthMatrix_def, Matrix.of_apply,
        pathLengthMatrix_halveSymmEdge_matrixA1_two ha hb, Matrix.of_apply]
      split_ifs <;> norm_num
    rw [globalKEfficiency_def]
    simp_rw [sum_erase_fin5, Fin.sum_univ_five]
    simp only [Fintype.card_fin, hrec]
    fin_cases a <;> fin_cases b <;>
      first | (exfalso; revert ha hb; decide) | (dsimp only; norm_num)
  rw [matrixA1_apply] at hij
  have hbip : (i.val < 2) ≠ (j.val < 2) := by
    by_contra h
    rw [ite_eq_right (not_not.mpr h)] at hij
    norm_num at hij
  by_cases hi : i.val < 2
  · have hj : ¬ j.val < 2 := fun hj ↦ hbip (propext (iff_of_true hi hj))
    exact heff_pair i j hi (by omega)
  · have hj : j.val < 2 := by
      by_contra hj
      exact hbip (propext (iff_of_false hi hj))
    rw [halveSymmEdge_comm]
    exact heff_pair j i hj (by omega)

/-- **Example 4 (`\label{ex4}`, lines 896–898)**: global `2`-efficiency of `\tilde{A}_1`
(`matrixA1Tilde`) is `e_{\tilde{G}_1}^2 = 19 / 20` (`0.95`). -/
theorem globalKEfficiency_matrixA1Tilde_two : globalKEfficiency matrixA1Tilde 2 = 19 / 20 := by
  rw [matrixA1Tilde_def]
  exact globalKEfficiency_halveSymmEdge_matrixA1_of_pos 0 2 (by simp [matrixA1_apply])

end ExampleFourG1

/-! ### 2. Graph `G₂` (`matrixA2`) at `K = 2` (`lines 902–926`) -/

section ExampleFourG2

private lemma isSymm_matrixA2 : matrixA2.IsSymm := by
  rw [← graphG2_adjMatrix]
  exact SimpleGraph.isSymm_adjMatrix graphG2

/-- **Example 4 (`\label{ex4}`, lines 902–909)**: exact `3 × 3` reciprocal `2`-path length matrix
`A₂^{2,⋆,-1}`. -/
theorem reciprocalPathLengthMatrix_matrixA2_two :
    reciprocalPathLengthMatrix matrixA2 2 =
      Matrix.of fun i j : Fin 3 ↦
        if i = j then (0 : ℝ) else if (i.val < 2) ≠ (j.val < 2) then 1 else 0.5 := by
  ext i j
  rw [reciprocalPathLengthMatrix_def, Matrix.of_apply, Matrix.of_apply,
    pathLengthMatrix_matrixA2_two, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- **Example 4 (`\label{ex4}`, line 910)**: harmonic `2`-out-centrality vector of `matrixA2` is
`h₂ = [1.5, 1.5, 2]ᵀ`. -/
theorem harmonicKOut_matrixA2_two (i : Fin 3) :
    harmonicKOut matrixA2 2 i = if i = 2 then 2 else 1.5 := by
  rw [harmonicKOut_def]
  have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [h0, Finset.sum_insert (by decide), Finset.sum_singleton,
      reciprocalPathLengthMatrix_matrixA2_two]
    norm_num
  · rw [h1, Finset.sum_insert (by decide), Finset.sum_singleton,
      reciprocalPathLengthMatrix_matrixA2_two]
    norm_num
  · rw [h2, Finset.sum_insert (by decide), Finset.sum_singleton,
      reciprocalPathLengthMatrix_matrixA2_two]
    norm_num

/-- Harmonic `2`-in-centrality vector of `matrixA2` coincides with `harmonicKOut matrixA2 2`. -/
theorem harmonicKIn_matrixA2_two (i : Fin 3) :
    harmonicKIn matrixA2 2 i = if i = 2 then 2 else 1.5 := by
  rw [isSymm_harmonicKIn_eq_harmonicKOut isSymm_matrixA2, harmonicKOut_matrixA2_two]

/-- Exact Perron root `ρ₂ = (1 + √33) / 4` of `A₂^{2,⋆,-1}` in Example 4. -/
noncomputable def perronRootA2 : ℝ := (1 + Real.sqrt 33) / 4

/-- Definitional unfolding of `perronRootA2`. -/
theorem perronRootA2_def : perronRootA2 = (1 + Real.sqrt 33) / 4 := by rfl

/-- Exact unit Perron eigenvector `x₂` of `A₂^{2,⋆,-1}` in Example 4. -/
noncomputable def perronVecA2 : Fin 3 → ℝ :=
  fun i ↦
    if i = 2 then (Real.sqrt 33 - 1) / Real.sqrt (66 - 2 * Real.sqrt 33)
    else 4 / Real.sqrt (66 - 2 * Real.sqrt 33)

/-- Definitional unfolding of `perronVecA2`. -/
theorem perronVecA2_def :
    perronVecA2 =
      fun i : Fin 3 ↦
        if i = 2 then (Real.sqrt 33 - 1) / Real.sqrt (66 - 2 * Real.sqrt 33)
        else 4 / Real.sqrt (66 - 2 * Real.sqrt 33) := by
  rfl

/-- Entrywise evaluation of `perronVecA2`. -/
@[simp, grind =]
theorem perronVecA2_apply (i : Fin 3) :
    perronVecA2 i =
      if i = 2 then (Real.sqrt 33 - 1) / Real.sqrt (66 - 2 * Real.sqrt 33)
      else 4 / Real.sqrt (66 - 2 * Real.sqrt 33) := by
  rfl

/-- `perronVecA2` is a unit right Perron eigenvector of `reciprocalPathLengthMatrix matrixA2 2`
with eigenvalue `perronRootA2`. -/
theorem isRightPerronVec_perronVecA2 :
    IsRightPerronVec (reciprocalPathLengthMatrix matrixA2 2) perronRootA2 perronVecA2 := by
  have hs33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have h33_lo : (5.74 : ℝ) < Real.sqrt 33 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h33_hi : Real.sqrt 33 < 5.75 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hD_pos : 0 < 66 - 2 * Real.sqrt 33 := by linarith
  have hsD_pos : 0 < Real.sqrt (66 - 2 * Real.sqrt 33) := Real.sqrt_pos.mpr hD_pos
  have hsD : Real.sqrt (66 - 2 * Real.sqrt 33) ^ 2 = 66 - 2 * Real.sqrt 33 :=
    Real.sq_sqrt hD_pos.le
  refine isRightPerronVec_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [perronRootA2_def]; linarith
  · intro i
    simp only [perronVecA2_apply]
    split_ifs
    · exact div_pos (by linarith) hsD_pos
    · positivity
  · rw [Fin.sum_univ_three]
    simp only [perronVecA2_apply]
    norm_num
    have hne : Real.sqrt (66 - 2 * Real.sqrt 33) ≠ 0 := hsD_pos.ne'
    field_simp
    nlinarith [hs33, hsD]
  · ext i
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      reciprocalPathLengthMatrix_matrixA2_two, Matrix.of_apply, perronVecA2_apply,
      perronRootA2_def]
    have hne : Real.sqrt (66 - 2 * Real.sqrt 33) ≠ 0 := hsD_pos.ne'
    fin_cases i <;> norm_num <;> field_simp <;> nlinarith [hs33]

/-- `perronVecA2` is a unit left Perron eigenvector of `reciprocalPathLengthMatrix matrixA2 2`
with eigenvalue `perronRootA2`. -/
theorem isLeftPerronVec_perronVecA2 :
    IsLeftPerronVec (reciprocalPathLengthMatrix matrixA2 2) perronRootA2 perronVecA2 :=
  (isSymm_isLeftPerronVec_iff (isSymm_reciprocalPathLengthMatrix isSymm_matrixA2 2)
    perronRootA2 perronVecA2).mpr isRightPerronVec_perronVecA2

/-- **Example 4 (`\label{ex4}`, line 911)**: numerical bounds `x₂ ≈ [0.54, 0.54, 0.64]ᵀ` and
strict dominance `perronVecA2 0 < perronVecA2 2`. -/
theorem perronVecA2_bounds :
    |perronVecA2 0 - 0.54| < 0.005 ∧
      |perronVecA2 2 - 0.64| < 0.005 ∧
      perronVecA2 0 < perronVecA2 2 := by
  have h33_lo : (5.74 : ℝ) < Real.sqrt 33 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h33_hi : Real.sqrt 33 < 5.75 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hD_lo : (7.38 : ℝ) < Real.sqrt (66 - 2 * Real.sqrt 33) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hD_hi : Real.sqrt (66 - 2 * Real.sqrt 33) < 7.39 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  have hsD_pos : 0 < Real.sqrt (66 - 2 * Real.sqrt 33) := by linarith
  have hv0 : perronVecA2 0 = 4 / Real.sqrt (66 - 2 * Real.sqrt 33) := by
    rw [perronVecA2_apply, ite_eq_right (by decide)]
  have hv2 : perronVecA2 2 = (Real.sqrt 33 - 1) / Real.sqrt (66 - 2 * Real.sqrt 33) := by
    rw [perronVecA2_apply, ite_eq_left rfl]
  have hv0_lo : (0.535 : ℝ) < 4 / Real.sqrt (66 - 2 * Real.sqrt 33) :=
    (lt_div_iff₀ hsD_pos).mpr (by nlinarith)
  have hv0_hi : 4 / Real.sqrt (66 - 2 * Real.sqrt 33) < 0.545 :=
    (div_lt_iff₀ hsD_pos).mpr (by nlinarith)
  have hv2_lo : (0.635 : ℝ) < (Real.sqrt 33 - 1) / Real.sqrt (66 - 2 * Real.sqrt 33) :=
    (lt_div_iff₀ hsD_pos).mpr (by nlinarith)
  have hv2_hi : (Real.sqrt 33 - 1) / Real.sqrt (66 - 2 * Real.sqrt 33) < 0.645 :=
    (div_lt_iff₀ hsD_pos).mpr (by nlinarith)
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
  rw [hv0, hv2]
  exact div_lt_div_of_pos_right (by linarith) hsD_pos

/-- **Example 4 (`\label{ex4}`, lines 911–912)**: `eKG1Pair matrixA2 2 = (2, 0)` (matching
1-based `(3, 1)`). -/
theorem eKG1Pair_matrixA2_two : eKG1Pair matrixA2 2 = (2, 0) := by
  obtain ⟨hpair, _, hp2_min⟩ := eKG1Pair_spec matrixA2 2
  obtain ⟨hp1_center, hp2_max⟩ := (isEKG1Pair_iff matrixA2 2 _ _).mp hpair
  have hp1_eq : (eKG1Pair matrixA2 2).1 = 2 := by
    have hle := (mem_harmonicKCenterIn_iff matrixA2 2 _).mp hp1_center 2
    simp only [harmonicKIn_matrixA2_two, ↓reduceIte] at hle
    cases hpeq : eKG1Pair matrixA2 2 with
    | mk p1 p2 =>
      rw [hpeq] at hle
      fin_cases p1 <;> simp at hle ⊢ <;> norm_num at hle
  have hp2_eq : (eKG1Pair matrixA2 2).2 = 0 := by
    have hmax0 := hp2_max 0
    rw [hp1_eq] at hmax0
    simp only [harmonicKOut_matrixA2_two, matrixA2_apply] at hmax0
    cases hpeq : eKG1Pair matrixA2 2 with
    | mk p1 p2 =>
      rw [hpeq] at hp1_eq hmax0 hp2_min
      fin_cases p2
      · rfl
      · have hle0 : (1 : Fin 3) ≤ 0 :=
          hp2_min 0 (by simp [harmonicKOut_matrixA2_two, matrixA2_apply])
        omega
      · simp at hmax0; norm_num at hmax0
  exact Prod.ext hp1_eq hp2_eq

/-- **Example 4 (`\label{ex4}`, lines 911–912)**: both `(2, 0)` (`(3, 1)` in 1-based MATLAB
column-major `ind2sub`) and `(2, 1)` (`(3, 2)`) satisfy `IsEKG2Pair` for `matrixA2`, while
row-major `eKG2Pair` selects `(0, 2)` (whose symmetric halving equals
`halveSymmEdge matrixA2 2 0`). -/
theorem eKG2Pair_matrixA2_two :
    eKG2Pair matrixA2 perronVecA2 perronVecA2 = (0, 2) ∧
      IsEKG2Pair matrixA2 perronVecA2 perronVecA2 2 0 ∧
      IsEKG2Pair matrixA2 perronVecA2 perronVecA2 2 1 := by
  let p := eKG2Pair matrixA2 perronVecA2 perronVecA2
  have hpos : ∀ i : Fin 3, 0 < perronVecA2 i :=
    (isRightPerronVec_iff.mp isRightPerronVec_perronVecA2).2.1
  have hexA2 : ∃ i j : Fin 3, 0 < matrixA2 i j := ⟨0, 2, by simp [matrixA2_apply]⟩
  obtain ⟨hp_pos, _⟩ := isEKG2Pair_iff.mp
    (eKG2Pair_spec hexA2 (fun i ↦ (hpos i).le) (fun j ↦ (hpos j).le))
  have hval : ∀ a b : Fin 3, 0 < matrixA2 a b →
      wilkinsonMatrix perronVecA2 perronVecA2 a b = perronVecA2 0 * perronVecA2 2 := by
    intro a b hab
    simp only [matrixA2_apply] at hab
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      simp [wilkinsonMatrix_apply, perronVecA2_apply, mul_comm]
  have hp_eq : p = (0, 2) := by
    have hscore_eq : ∀ q : Fin 3 ×ₗ Fin 3,
        (if 0 < matrixA2 (ofLex q).1 (ofLex q).2 then
          wilkinsonMatrix perronVecA2 perronVecA2 (ofLex q).1 (ofLex q).2
        else -1) =
          if 0 < matrixA2 (ofLex q).1 (ofLex q).2 then perronVecA2 0 * perronVecA2 2 else -1 := by
      intro q; split_ifs with hq
      · exact hval _ _ hq
      · rfl
    let maxScore :=
      Finset.univ.sup' Finset.univ_nonempty fun q : Fin 3 ×ₗ Fin 3 ↦
        if 0 < matrixA2 (ofLex q).1 (ofLex q).2 then
          wilkinsonMatrix perronVecA2 perronVecA2 (ofLex q).1 (ofLex q).2
        else -1
    have hmax : maxScore = perronVecA2 0 * perronVecA2 2 := by
      refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) ?_
      · rw [hscore_eq]; split_ifs
        · exact le_rfl
        · have hprod : 0 < perronVecA2 0 * perronVecA2 2 := mul_pos (hpos 0) (hpos 2)
          linarith
      · exact (Finset.le_sup' (fun q : Fin 3 ×ₗ Fin 3 ↦
            if 0 < matrixA2 (ofLex q).1 (ofLex q).2 then
              wilkinsonMatrix perronVecA2 perronVecA2 (ofLex q).1 (ofLex q).2
            else -1) (Finset.mem_univ (toLex (0, 2)))).trans_eq'
          (by simp [matrixA2_apply])
    have hle_lex : toLex p ≤ toLex (0, 2) := by
      have hmem02 : toLex (0, 2) ∈ Finset.univ.filter fun q : Fin 3 ×ₗ Fin 3 ↦
          (if 0 < matrixA2 (ofLex q).1 (ofLex q).2 then
            wilkinsonMatrix perronVecA2 perronVecA2 (ofLex q).1 (ofLex q).2
          else -1) = maxScore :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmax]; simp [matrixA2_apply]⟩
      have hmin_le : (Finset.univ.filter fun q : Fin 3 ×ₗ Fin 3 ↦
          (if 0 < matrixA2 (ofLex q).1 (ofLex q).2 then
            wilkinsonMatrix perronVecA2 perronVecA2 (ofLex q).1 (ofLex q).2
          else -1) = maxScore).min' ⟨toLex (0, 2), hmem02⟩ ≤ toLex (0, 2) :=
        Finset.min'_le _ (toLex (0, 2)) hmem02
      simpa [p, eKG2Pair_def, maxScore] using hmin_le
    have hge_lex : toLex (0, 2) ≤ toLex p := by
      have hp_pos' : 0 < matrixA2 p.1 p.2 := hp_pos
      obtain ⟨p1, p2⟩ := p
      fin_cases p1 <;> fin_cases p2 <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, matrixA2_apply] at hp_pos' ⊢ <;>
        first | decide | (exfalso; norm_num at hp_pos')
    exact toLex.injective (le_antisymm hle_lex hge_lex)
  refine ⟨hp_eq, ?_, ?_⟩
  · refine isEKG2Pair_iff.mpr ⟨by simp [matrixA2_apply], fun i j hij ↦ ?_⟩
    rw [hval i j hij, hval 2 0 (by simp [matrixA2_apply])]
  · refine isEKG2Pair_iff.mpr ⟨by simp [matrixA2_apply], fun i j hij ↦ ?_⟩
    rw [hval i j hij, hval 2 1 (by simp [matrixA2_apply])]

/-- Perturbed adjacency matrix `\tilde{A}_2'` of Example 4 obtained from
`matrixA2` by halving the symmetric edge `(2, 0)` (`(3, 1)` in 1-based indexing). -/
noncomputable def matrixA2TildePrime : Matrix (Fin 3) (Fin 3) ℝ := halveSymmEdge matrixA2 2 0

/-- Definitional unfolding of `matrixA2TildePrime`. -/
theorem matrixA2TildePrime_def : matrixA2TildePrime = halveSymmEdge matrixA2 2 0 := by rfl

/-- Entrywise evaluation of `matrixA2TildePrime`. -/
@[simp, grind =]
theorem matrixA2TildePrime_apply (i j : Fin 3) :
    matrixA2TildePrime i j =
      if (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) then (0.5 : ℝ)
      else if (i.val < 2) ≠ (j.val < 2) then 1 else 0 := by
  rw [matrixA2TildePrime_def, halveSymmEdge_apply, matrixA2_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- **Example 4 (`\label{ex4}`, lines 911–912)**: `eKG1 matrixA2 true 2` returns
`(matrixA2TildePrime, 5 / 6)`. -/
theorem eKG1_matrixA2_two : eKG1 matrixA2 true 2 = (matrixA2TildePrime, 5 / 6) := by
  simp only [eKG1_def, eKG1Pair_matrixA2_two, ite_true, ← matrixA2TildePrime_def]
  congr 1
  have heff := matrixA2_table1.2.2.2.2.2.1
  rwa [globalEfficiency_def] at heff

/-- **Example 4 (`\label{ex4}`, lines 911–912)**: `eKG2 matrixA2 perronVecA2 perronVecA2 true 2`
returns `(matrixA2TildePrime, 5 / 6)`. -/
theorem eKG2_matrixA2_two :
    eKG2 matrixA2 perronVecA2 perronVecA2 true 2 = (matrixA2TildePrime, 5 / 6) := by
  have h : eKG2 matrixA2 perronVecA2 perronVecA2 true 2 =
      (halveSymmEdge matrixA2 0 2, globalKEfficiency matrixA2 2) := by
    simp only [eKG2_def, eKG2Pair_matrixA2_two.1, ite_true]
  rw [h, halveSymmEdge_comm, ← matrixA2TildePrime_def]
  exact congrArg (Prod.mk matrixA2TildePrime)
    (by simpa [eKG1_snd] using congrArg Prod.snd eKG1_matrixA2_two)

/-- **Example 4 (`\label{ex4}`, line 922)**: initial global `2`-efficiency of `matrixA2` is
`e_{G₂}^2 = 5 / 6` (`≈ 0.83`). -/
theorem globalKEfficiency_matrixA2_two :
    globalKEfficiency matrixA2 2 = 5 / 6 ∧
      |globalKEfficiency matrixA2 2 - 0.83| < 0.005 := by
  have h : globalKEfficiency matrixA2 2 = 5 / 6 := by
    simpa [eKG1_snd] using congrArg Prod.snd eKG1_matrixA2_two
  exact ⟨h, by rw [h]; norm_num⟩

private lemma matrixA2TildePrime_eq_submatrix :
    matrixA2TildePrime =
      matrixA2Tilde.submatrix (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]

/-- **Example 4 (`\label{ex4}`, lines 921–922)**: global `2`-efficiency of `\tilde{A}_2'`
(`matrixA2TildePrime`) is `e_{\tilde{G}_2}^2 = 11 / 9` (`≈ 1.22`). -/
theorem globalKEfficiency_matrixA2TildePrime_two :
    globalKEfficiency matrixA2TildePrime 2 = 11 / 9 ∧
      |globalKEfficiency matrixA2TildePrime 2 - 1.22| < 0.005 := by
  have heq : globalKEfficiency matrixA2TildePrime 2 = globalKEfficiency matrixA2Tilde 2 := by
    rw [matrixA2TildePrime_eq_submatrix, reindex_globalKEfficiency]
  have h119 : globalKEfficiency matrixA2Tilde 2 = 11 / 9 := by
    have heff := matrixA2Tilde_table3_global.2.2.2.1
    rwa [globalEfficiency_def] at heff
  rw [heq, h119]
  exact ⟨rfl, by norm_num⟩

/-- **Example 4 (`\label{ex4}`, lines 922–924)**: diameter of `matrixA2TildePrime` is `1.5`,
strictly smaller than `graphDiam matrixA2 = 2`. -/
theorem graphDiam_matrixA2TildePrime :
    graphDiam matrixA2TildePrime = 1.5 ∧
      graphDiam matrixA2 = 2 ∧
      graphDiam matrixA2TildePrime < graphDiam matrixA2 := by
  have hd : graphDiam matrixA2TildePrime = 1.5 := by
    rw [matrixA2TildePrime_eq_submatrix, reindex_graphDiam]
    exact matrixA2Tilde_table3_global.1
  have hd2 : graphDiam matrixA2 = 2 := matrixA2_table1.1
  exact ⟨hd, hd2, by rw [hd, hd2]; norm_num⟩

/-- **Example 4 (`\label{ex4}`, lines 924–926)**: choosing `(2, 0)` (`matrixA2TildePrime`) or
`(2, 1)` (`matrixA2Tilde` from Example 3) yields identical global `2`-efficiency and diameter. -/
theorem matrixA2TildePrime_eq_matrixA2Tilde_results :
    globalKEfficiency matrixA2TildePrime 2 = globalKEfficiency matrixA2Tilde 2 ∧
      graphDiam matrixA2TildePrime = graphDiam matrixA2Tilde := by
  rw [matrixA2TildePrime_eq_submatrix, reindex_globalKEfficiency, reindex_graphDiam]
  exact ⟨rfl, rfl⟩

end ExampleFourG2

end Papers.arxiv_2305_07978
