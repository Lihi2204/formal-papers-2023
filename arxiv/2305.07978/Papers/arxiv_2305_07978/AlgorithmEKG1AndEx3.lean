module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_07978.EdgePerturbation
public import Papers.arxiv_2305_07978.GraphCentralityExamples

import Mathlib.Tactic.FinCases

/-!
# Perturbed Graph Example 3 (Table 3) and Algorithm `eKG1`

This module formalizes Example 3 (`\label{ex3}`, Table 3) and Section 4.1.1 (`eKG1`,
`\eqref{Atilde1}`, `\eqref{Atilde2}`) of Silvia Noschese and Lothar Reichel, *Network analysis with
the aid of the path length matrix* (`arXiv:2305.07978v1`):

1. **Example 3 (`\label{ex3}`, Table 3, lines 646–688)**:
   - Perturbed adjacency matrix `\tilde{A}_2` (`matrixA2Tilde`) obtained from `matrixA2` by halving
     the bridge edge `(1, 2)` (`v_2 \leftrightarrow v_3`) from `1` to `0.5`, preserving
     `IsSimpleWeightMatrix`, `Matrix.IsSymm`, and `IsStronglyConnected`.
   - Exact min-plus path length matrix `\tilde{A}_2^{2,\star}`
     (`pathLengthMatrix_matrixA2Tilde_two`), Table 3 global invariants (`graphDiam = 1.5`,
     `graphRadiusOut = 1`, `avgShortestPathLength = 1`, `globalEfficiency = 11 / 9 ≈ 1.22`, plus
     strict improvements over `matrixA2`), and Table 3 vertex-wise eccentricity, harmonic
     centrality, and closeness centrality (`matrixA2Tilde_table3_global`,
     `matrixA2Tilde_table3_vertices`).
2. **Section 4.1.1 (`eKG1`, `\eqref{Atilde1}`, `\eqref{Atilde2}`, lines 694–754)**:
   - Order-independent optimality predicate `IsEKG1Pair` (`isEKG1Pair_iff`,
     `isSymm_isEKG1Pair_iff`, `isUnweightedSimpleMatrix_isEKG1Pair_iff`), deterministic MATLAB-style
     first-maximum selector `argmaxFirst` (`argmaxFirst_spec`) and `eKG1Pair` (`eKG1Pair_spec`),
     and Algorithm `eKG1` (`eKG1_fst_eq_add_vecMulVec_of_false`,
     `eKG1_fst_eq_add_vecMulVec_of_true`, `isSimpleWeightMatrix_globalKEfficiency_le_eKG1`).

## Main declarations

- `matrixA2Tilde`, `matrixA2Tilde_def`, `matrixA2Tilde_apply`, `isSimpleWeightMatrix_matrixA2Tilde`,
  `isSymm_matrixA2Tilde`, `isStronglyConnected_matrixA2Tilde`
- `pathLengthMatrix_matrixA2Tilde_two`, `matrixA2Tilde_table3_global`,
  `matrixA2Tilde_table3_vertices`
- `IsEKG1Pair`, `isEKG1Pair_iff`, `isSymm_isEKG1Pair_iff`,
  `isUnweightedSimpleMatrix_isEKG1Pair_iff`
- `argmaxFirst`, `argmaxFirst_spec`, `eKG1Pair`, `eKG1Pair_def`, `eKG1Pair_spec`
- `eKG1`, `eKG1_def`, `eKG1_snd`, `eKG1_fst_eq_add_vecMulVec_of_false`,
  `eKG1_fst_eq_add_vecMulVec_of_true`, `isSimpleWeightMatrix_globalKEfficiency_le_eKG1`

## Source correspondence

- `main.tex`:
  - Section 4, Example 3 (`\label{ex3}`, Table 3, lines 646–688): `matrixA2Tilde` through
    `matrixA2Tilde_table3_vertices`.
  - Section 4.1.1 (`eKG1`, `\eqref{Atilde1}`, `\eqref{Atilde2}`, lines 694–754): `IsEKG1Pair`
    through `isSimpleWeightMatrix_globalKEfficiency_le_eKG1`.
-/

public section

namespace Papers.arxiv_2305_07978

open Matrix SimpleGraph

/-! ### 1. Example 3 (`\label{ex3}`, Table 3) -/

section ExampleThree

/-- Perturbed adjacency matrix `\tilde{A}_2` of Example 3 obtained from `matrixA2` by halving
the bridge weights `a_{12} = a_{21}` (`a_{23} = a_{32}` in 1-based indexing) from `1` to `0.5`. -/
noncomputable def matrixA2Tilde : Matrix (Fin 3) (Fin 3) ℝ := halveSymmEdge matrixA2 1 2

/-- Definitional unfolding of `matrixA2Tilde`. -/
theorem matrixA2Tilde_def : matrixA2Tilde = halveSymmEdge matrixA2 1 2 := by rfl

/-- Entrywise evaluation of `matrixA2Tilde`. -/
@[simp, grind =]
theorem matrixA2Tilde_apply (i j : Fin 3) :
    matrixA2Tilde i j =
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (0.5 : ℝ)
      else if (i.val < 2) ≠ (j.val < 2) then 1 else 0 := by
  rw [matrixA2Tilde_def, halveSymmEdge_apply, matrixA2_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `matrixA2Tilde` is a simple weight matrix. -/
theorem isSimpleWeightMatrix_matrixA2Tilde : IsSimpleWeightMatrix matrixA2Tilde := by
  rw [matrixA2Tilde_def, ← graphG2_adjMatrix]
  exact isSimpleWeightMatrix_halveSymmEdge (isSimpleWeightMatrix_adjMatrix graphG2) 1 2

/-- `matrixA2Tilde` is symmetric. -/
theorem isSymm_matrixA2Tilde : matrixA2Tilde.IsSymm := by
  rw [matrixA2Tilde_def, ← graphG2_adjMatrix]
  exact isSymm_halveSymmEdge (SimpleGraph.isSymm_adjMatrix graphG2) 1 2

private lemma graphG2_connected : graphG2.Connected := by
  have hadj02 : graphG2.Adj 0 2 := by simp [graphG2_adj]
  have hadj12 : graphG2.Adj 1 2 := by simp [graphG2_adj]
  refine ⟨fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact hadj02.reachable.trans hadj12.symm.reachable
  · exact hadj02.reachable
  · exact hadj12.reachable.trans hadj02.symm.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact hadj12.reachable
  · exact hadj02.symm.reachable
  · exact hadj12.symm.reachable
  · exact SimpleGraph.Reachable.refl _

/-- `matrixA2Tilde` is strongly connected. -/
theorem isStronglyConnected_matrixA2Tilde : matrixA2Tilde.IsStronglyConnected := by
  rw [matrixA2Tilde_def, ← graphG2_adjMatrix]
  exact isStronglyConnected_halveSymmEdge
    (connected_isStronglyConnected_adjMatrix graphG2_connected) 1 2

/-- **Example 3 (`\label{ex3}`, lines 663–667)**: exact path length matrix `\tilde{A}_2^{2,\star}`
with entries `[[0, 1.5, 1], [1.5, 0, 0.5], [1, 0.5, 0]]`. -/
theorem pathLengthMatrix_matrixA2Tilde_two :
    pathLengthMatrix matrixA2Tilde 2 =
      Matrix.of fun i j : Fin 3 ↦
        if i = j then (0 : WithTop ℝ)
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then ((0.5 : ℝ) : WithTop ℝ)
        else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then ((1 : ℝ) : WithTop ℝ)
        else ((1.5 : ℝ) : WithTop ℝ) := by
  have hinf3 : ∀ f : Fin 3 → WithTop ℝ, Finset.univ.inf f = min (f 0) (min (f 1) (f 2)) :=
    fun f ↦
      le_antisymm
        (le_min (Finset.inf_le (Finset.mem_univ 0))
          (le_min (Finset.inf_le (Finset.mem_univ 1)) (Finset.inf_le (Finset.mem_univ 2))))
        (Finset.le_inf fun i _ ↦ by
          fin_cases i
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (min_le_left _ _)
          · exact (min_le_right _ _).trans (min_le_right _ _))
  have hmin_coe : ∀ a b : ℝ, min (a : WithTop ℝ) (b : WithTop ℝ) = ((min a b : ℝ) : WithTop ℝ) :=
    fun _ _ ↦ rfl
  have h1_00 : pathLengthMatrix matrixA2Tilde 1 0 0 = 0 := pathLengthMatrix_one_diag _ 0
  have h1_01 : pathLengthMatrix matrixA2Tilde 1 0 1 = ⊤ := by
    rw [pathLengthMatrix_one_of_ne _ (by decide)]; simp [matrixA2Tilde_apply]
  have h1_02 : pathLengthMatrix matrixA2Tilde 1 0 2 = ((1 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_one_of_ne _ (by decide)]; simp [matrixA2Tilde_apply]
  have h1_10 : pathLengthMatrix matrixA2Tilde 1 1 0 = ⊤ := by
    rw [pathLengthMatrix_one_of_ne _ (by decide)]; simp [matrixA2Tilde_apply]
  have h1_11 : pathLengthMatrix matrixA2Tilde 1 1 1 = 0 := pathLengthMatrix_one_diag _ 1
  have h1_12 : pathLengthMatrix matrixA2Tilde 1 1 2 = ((0.5 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_one_of_ne _ (by decide)]; simp [matrixA2Tilde_apply]; norm_num
  have h1_20 : pathLengthMatrix matrixA2Tilde 1 2 0 = ((1 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_one_of_ne _ (by decide)]; simp [matrixA2Tilde_apply]
  have h1_21 : pathLengthMatrix matrixA2Tilde 1 2 1 = ((0.5 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_one_of_ne _ (by decide)]; simp [matrixA2Tilde_apply]; norm_num
  have h1_22 : pathLengthMatrix matrixA2Tilde 1 2 2 = 0 := pathLengthMatrix_one_diag _ 2
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  ext i j
  rw [pathLengthMatrix_succ_apply, hinf3, Matrix.of_apply]
  rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
  · rw [h1_00, h1_01, h1_10, h1_02, h1_20, zero_add, top_add, min_top_left, ← WithTop.coe_zero,
      ← WithTop.coe_add, hmin_coe]; norm_num
  · rw [h1_00, h1_01, h1_11, h1_02, h1_21, zero_add, add_zero, min_top_left, ← WithTop.coe_add]
    norm_num
  · rw [h1_00, h1_02, h1_01, h1_12, h1_22, zero_add, top_add, min_top_left, add_zero, hmin_coe]
    norm_num
  · rw [h1_10, h1_00, h1_11, h1_12, h1_20, add_zero, zero_add, min_top_left, min_top_left,
      ← WithTop.coe_add]; norm_num
  · rw [h1_10, h1_01, h1_11, h1_12, h1_21, top_add, min_top_left, zero_add, ← WithTop.coe_zero,
      ← WithTop.coe_add, hmin_coe]; norm_num
  · rw [h1_10, h1_02, h1_11, h1_12, h1_22, top_add, min_top_left, zero_add, add_zero, hmin_coe]
    norm_num
  · rw [h1_20, h1_00, h1_21, h1_10, h1_22, add_zero, add_top, min_top_left, zero_add, hmin_coe]
    norm_num
  · rw [h1_20, h1_01, h1_21, h1_11, h1_22, add_top, min_top_left, add_zero, zero_add, hmin_coe]
    norm_num
  · rw [h1_20, h1_02, h1_21, h1_12, h1_22, add_zero, ← WithTop.coe_zero, ← WithTop.coe_add,
      ← WithTop.coe_add, hmin_coe, hmin_coe]; norm_num

private lemma pathLengthMatrixReal_matrixA2Tilde_two (i j : Fin 3) :
    pathLengthMatrixReal matrixA2Tilde 2 i j =
      if i = j then 0
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 0.5
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else 1.5 := by
  rw [pathLengthMatrixReal_apply, pathLengthMatrix_matrixA2Tilde_two, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> rfl

private lemma reciprocalPathLengthMatrix_matrixA2Tilde_two (i j : Fin 3) :
    reciprocalPathLengthMatrix matrixA2Tilde 2 i j =
      if i = j then 0
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else 2 / 3 := by
  rw [reciprocalPathLengthMatrix_def, Matrix.of_apply, pathLengthMatrix_matrixA2Tilde_two,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma eccentOutTop_matrixA2Tilde (i : Fin 3) :
    eccentOutTop matrixA2Tilde i =
      (((if i = 2 then (1 : ℝ) else 1.5) : ℝ) : WithTop ℝ) := by
  have hp2 : ∀ a b : Fin 3, pathLengthMatrix matrixA2Tilde 2 a b =
      ((pathLengthMatrixReal matrixA2Tilde 2 a b : ℝ) : WithTop ℝ) := fun a b ↦ by
    rw [pathLengthMatrixReal_matrixA2Tilde_two, pathLengthMatrix_matrixA2Tilde_two, Matrix.of_apply]
    fin_cases a <;> fin_cases b <;> rfl
  rw [eccentOutTop_def, show Fintype.card (Fin 3) - 1 = 2 by rfl]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
  · rw [hp2 i j, pathLengthMatrixReal_matrixA2Tilde_two, WithTop.coe_le_coe]
    fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i
    · refine (Finset.le_sup' (fun j : Fin 3 ↦ pathLengthMatrix matrixA2Tilde 2 0 j)
        (Finset.mem_univ 1)).trans_eq' ?_
      rw [pathLengthMatrix_matrixA2Tilde_two]; rfl
    · refine (Finset.le_sup' (fun j : Fin 3 ↦ pathLengthMatrix matrixA2Tilde 2 1 j)
        (Finset.mem_univ 0)).trans_eq' ?_
      rw [pathLengthMatrix_matrixA2Tilde_two]; rfl
    · refine (Finset.le_sup' (fun j : Fin 3 ↦ pathLengthMatrix matrixA2Tilde 2 2 j)
        (Finset.mem_univ 0)).trans_eq' ?_
      rw [pathLengthMatrix_matrixA2Tilde_two]; rfl

/-- **Example 3 (`\label{ex3}`, lines 669–671)**: `\tilde{G}_2` (`matrixA2Tilde`) has diameter
`1.5`, radius `1`, average shortest path length `1`, and global efficiency `11 / 9` (`≈ 1.22`),
strictly improving `graphDiam`, `avgShortestPathLength`, and `globalEfficiency` over `matrixA2`. -/
theorem matrixA2Tilde_table3_global :
    graphDiam matrixA2Tilde = 1.5 ∧
      graphRadiusOut matrixA2Tilde = 1 ∧
      avgShortestPathLength matrixA2Tilde = 1 ∧
      globalEfficiency matrixA2Tilde = 11 / 9 ∧
      |globalEfficiency matrixA2Tilde - 1.22| < 0.005 ∧
      graphDiam matrixA2Tilde < graphDiam matrixA2 ∧
      avgShortestPathLength matrixA2Tilde < avgShortestPathLength matrixA2 ∧
      globalEfficiency matrixA2 < globalEfficiency matrixA2Tilde := by
  have hdTop : graphDiamTop matrixA2Tilde = ((1.5 : ℝ) : WithTop ℝ) := by
    rw [graphDiamTop_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [eccentOutTop_matrixA2Tilde, WithTop.coe_le_coe]
      fin_cases i <;> norm_num
    · exact (Finset.le_sup' (fun i : Fin 3 ↦ eccentOutTop matrixA2Tilde i)
        (Finset.mem_univ 0)).trans_eq' (by rw [eccentOutTop_matrixA2Tilde]; rfl)
  have hrTop : graphRadiusOutTop matrixA2Tilde = ((1 : ℝ) : WithTop ℝ) := by
    rw [graphRadiusOutTop_def]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · exact (Finset.inf'_le (fun i : Fin 3 ↦ eccentOutTop matrixA2Tilde i)
        (Finset.mem_univ 2)).trans_eq (by rw [eccentOutTop_matrixA2Tilde]; rfl)
    · rw [eccentOutTop_matrixA2Tilde, WithTop.coe_le_coe]
      fin_cases i <;> norm_num
  have hdiam : graphDiam matrixA2Tilde = 1.5 := by rw [graphDiam_def, hdTop]; rfl
  have hrad : graphRadiusOut matrixA2Tilde = 1 := by rw [graphRadiusOut_def, hrTop]; rfl
  have havg : avgShortestPathLength matrixA2Tilde = 1 := by
    rw [avgShortestPathLength_eq_quadForm isSimpleWeightMatrix_matrixA2Tilde]
    simp only [dotProduct, mulVec, Fin.sum_univ_three, Fintype.card_fin,
      show (3 - 1 : ℕ) = 2 by rfl, pathLengthMatrixReal_matrixA2Tilde_two]
    norm_num
  have heff : globalEfficiency matrixA2Tilde = 11 / 9 := by
    rw [globalEfficiency_def, globalKEfficiency_def]
    have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    simp only [Fin.sum_univ_three, Fintype.card_fin, show (3 - 1 : ℕ) = 2 by rfl,
      h0, h1, h2, Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      Finset.sum_singleton, reciprocalPathLengthMatrix_matrixA2Tilde_two]
    norm_num
  obtain ⟨hd2, _, havg2, _, _, heff2, _⟩ := matrixA2_table1
  refine ⟨hdiam, hrad, havg, heff, by rw [heff]; norm_num, ?_, ?_, ?_⟩
  · rw [hdiam, hd2]; norm_num
  · rw [havg, havg2]; norm_num
  · rw [heff2, heff]; norm_num

/-- **Example 3 (`\label{ex3}`, Table 3, lines 675–687)**: vertex-wise eccentricity, harmonic
centrality, and closeness centrality of `matrixA2Tilde`. -/
theorem matrixA2Tilde_table3_vertices :
    (eccentOut matrixA2Tilde 0 = 1.5 ∧ eccentOut matrixA2Tilde 1 = 1.5 ∧
      eccentOut matrixA2Tilde 2 = 1) ∧
    (harmonicOut matrixA2Tilde 0 = 5 / 3 ∧ |harmonicOut matrixA2Tilde 0 - 1.67| < 0.005 ∧
      harmonicOut matrixA2Tilde 1 = 8 / 3 ∧ |harmonicOut matrixA2Tilde 1 - 2.67| < 0.005 ∧
      harmonicOut matrixA2Tilde 2 = 3) ∧
    (closenessOut matrixA2Tilde 0 = 0.4 ∧ closenessOut matrixA2Tilde 1 = 0.5 ∧
      closenessOut matrixA2Tilde 2 = 2 / 3 ∧ |closenessOut matrixA2Tilde 2 - 0.67| < 0.005) := by
  have he0 : eccentOut matrixA2Tilde 0 = 1.5 := by
    rw [eccentOut_def, eccentOutTop_matrixA2Tilde]; rfl
  have he1 : eccentOut matrixA2Tilde 1 = 1.5 := by
    rw [eccentOut_def, eccentOutTop_matrixA2Tilde]; rfl
  have he2 : eccentOut matrixA2Tilde 2 = 1 := by
    rw [eccentOut_def, eccentOutTop_matrixA2Tilde]; rfl
  have her0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have her1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have her2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  have hh0 : harmonicOut matrixA2Tilde 0 = 5 / 3 := by
    rw [harmonicOut_def, harmonicKOut_def, show Fintype.card (Fin 3) - 1 = 2 by rfl, her0,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      reciprocalPathLengthMatrix_matrixA2Tilde_two, reciprocalPathLengthMatrix_matrixA2Tilde_two]
    norm_num
  have hh1 : harmonicOut matrixA2Tilde 1 = 8 / 3 := by
    rw [harmonicOut_def, harmonicKOut_def, show Fintype.card (Fin 3) - 1 = 2 by rfl, her1,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      reciprocalPathLengthMatrix_matrixA2Tilde_two, reciprocalPathLengthMatrix_matrixA2Tilde_two]
    norm_num
  have hh2 : harmonicOut matrixA2Tilde 2 = 3 := by
    rw [harmonicOut_def, harmonicKOut_def, show Fintype.card (Fin 3) - 1 = 2 by rfl, her2,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      reciprocalPathLengthMatrix_matrixA2Tilde_two, reciprocalPathLengthMatrix_matrixA2Tilde_two]
    norm_num
  have hc0 : closenessOut matrixA2Tilde 0 = 0.4 := by
    rw [closenessOut_eq_inv_mulVec_ones isSimpleWeightMatrix_matrixA2Tilde]
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Fintype.card_fin,
      show (3 - 1 : ℕ) = 2 by rfl, pathLengthMatrixReal_matrixA2Tilde_two]
    norm_num
  have hc1 : closenessOut matrixA2Tilde 1 = 0.5 := by
    rw [closenessOut_eq_inv_mulVec_ones isSimpleWeightMatrix_matrixA2Tilde]
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Fintype.card_fin,
      show (3 - 1 : ℕ) = 2 by rfl, pathLengthMatrixReal_matrixA2Tilde_two]
    norm_num
  have hc2 : closenessOut matrixA2Tilde 2 = 2 / 3 := by
    rw [closenessOut_eq_inv_mulVec_ones isSimpleWeightMatrix_matrixA2Tilde]
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Fintype.card_fin,
      show (3 - 1 : ℕ) = 2 by rfl, pathLengthMatrixReal_matrixA2Tilde_two]
    norm_num
  exact ⟨⟨he0, he1, he2⟩,
    ⟨hh0, by rw [hh0]; norm_num, hh1, by rw [hh1]; norm_num, hh2⟩,
    ⟨hc0, hc1, hc2, by rw [hc2]; norm_num⟩⟩

end ExampleThree

/-! ### 2. Section 4.1.1: The function `eKG1` -/

section EKG1

/-- Order-independent optimality predicate for the `eKG1` edge-selection rule (Section 4.1.1,
lines 733–753): `h₁` belongs to the `h^{K_in}`-center (`harmonicKCenterIn A K`) and `h₂` maximizes
the element-wise product `harmonicKOut A K j * A h₁ j` (`H .* A(h₁, :)` in line 11 of `eKG1`). -/
def IsEKG1Pair {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (K : ℕ)
    (h₁ h₂ : V) : Prop :=
  h₁ ∈ harmonicKCenterIn A K ∧
    ∀ j : V, harmonicKOut A K j * A h₁ j ≤ harmonicKOut A K h₂ * A h₁ h₂

/-- Characterization of `IsEKG1Pair`. -/
@[simp, grind =]
theorem isEKG1Pair_iff {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (K : ℕ)
    (h₁ h₂ : V) :
    IsEKG1Pair A K h₁ h₂ ↔
      h₁ ∈ harmonicKCenterIn A K ∧
        ∀ j : V, harmonicKOut A K j * A h₁ j ≤ harmonicKOut A K h₂ * A h₁ h₂ := Iff.rfl

/-- Symmetric specialization of `IsEKG1Pair`: for symmetric `A`, `h₁` belongs to
`harmonicKCenterOut A K` and `h₂` maximizes `harmonicKOut A K j * A h₁ j`. -/
theorem isSymm_isEKG1Pair_iff {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) (K : ℕ) (h₁ h₂ : V) :
    IsEKG1Pair A K h₁ h₂ ↔
      h₁ ∈ harmonicKCenterOut A K ∧
        ∀ j : V, harmonicKOut A K j * A h₁ j ≤ harmonicKOut A K h₂ * A h₁ h₂ := by
  rw [isEKG1Pair_iff, isSymm_harmonicKCenterIn_eq_harmonicKCenterOut hA]

/-- Unweighted characterization of `IsEKG1Pair`: on an unweighted simple matrix `A` where `h₁` has
an outgoing edge (`A h₁ j₀ = 1`) to a vertex with positive `harmonicKOut`, `IsEKG1Pair` selects an
existing edge `(h₁, h₂)` (`A h₁ h₂ = 1`) maximizing `harmonicKOut A K` among outgoing neighbors
of `h₁`. -/
theorem isUnweightedSimpleMatrix_isEKG1Pair_iff {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsUnweightedSimpleMatrix A) {K : ℕ} {h₁ h₂ : V}
    (hex : ∃ j₀ : V, A h₁ j₀ = 1 ∧ 0 < harmonicKOut A K j₀) :
    IsEKG1Pair A K h₁ h₂ ↔
      h₁ ∈ harmonicKCenterIn A K ∧ A h₁ h₂ = 1 ∧
        ∀ j : V, A h₁ j = 1 → harmonicKOut A K j ≤ harmonicKOut A K h₂ := by
  have hnn : ∀ j : V, 0 ≤ harmonicKOut A K j := fun j ↦
    harmonicKOut_nonneg hA.isSimpleWeightMatrix K j
  have h01 : ∀ i j : V, A i j = 0 ∨ A i j = 1 := (isUnweightedSimpleMatrix_iff.mp hA).1
  refine ⟨fun ⟨hh1, hmax⟩ ↦ ⟨hh1, ?_, fun j hj ↦ ?_⟩, fun ⟨hh1, hadj, hmax⟩ ↦ ⟨hh1, fun j ↦ ?_⟩⟩
  · rcases h01 h₁ h₂ with h0 | h1
    · obtain ⟨j₀, hj₀, hpos₀⟩ := hex
      have hle := hmax j₀
      rw [h0, hj₀, mul_zero, mul_one] at hle
      linarith
    · exact h1
  · rcases h01 h₁ h₂ with h0 | h1
    · obtain ⟨j₀, hj₀, hpos₀⟩ := hex
      have hle := hmax j₀
      rw [h0, hj₀, mul_zero, mul_one] at hle
      linarith
    · have hle := hmax j
      rwa [hj, h1, mul_one, mul_one] at hle
  · rcases h01 h₁ j with h0 | h1
    · rw [h0, mul_zero, hadj, mul_one]; exact hnn h₂
    · rw [h1, hadj, mul_one, mul_one]; exact hmax j h1

/-- Returns the least index in a nonempty finite linearly ordered type `V` maximizing `f`. -/
noncomputable def argmaxFirst {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (f : V → ℝ) : V :=
  (Finset.univ.filter fun i : V ↦ f i = Finset.univ.sup' Finset.univ_nonempty f).min'
    (by
      obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, hfx.symm⟩⟩)

/-- Specification of `argmaxFirst`: it maximizes `f` on `V` and is minimal among all
maximizers. -/
theorem argmaxFirst_spec {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] (f : V → ℝ) :
    (∀ j : V, f j ≤ f (argmaxFirst f)) ∧
      (∀ j : V, f (argmaxFirst f) ≤ f j → argmaxFirst f ≤ j) := by
  let S := Finset.univ.filter fun i : V ↦ f i = Finset.univ.sup' Finset.univ_nonempty f
  have hS : S.Nonempty := by
    obtain ⟨x, hx, hfx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hfx.symm⟩⟩
  have hm_eq : argmaxFirst f = S.min' hS := rfl
  have hmem : S.min' hS ∈ S := Finset.min'_mem S hS
  have hfm : f (argmaxFirst f) = Finset.univ.sup' Finset.univ_nonempty f := by
    rw [hm_eq]; exact (Finset.mem_filter.mp hmem).2
  refine ⟨fun j ↦ hfm ▸ Finset.le_sup' f (Finset.mem_univ j), fun j hj ↦ ?_⟩
  have hfj : f j = Finset.univ.sup' Finset.univ_nonempty f :=
    le_antisymm (Finset.le_sup' f (Finset.mem_univ j)) (hfm ▸ hj)
  rw [hm_eq]
  exact Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩)

/-- Deterministic `eKG1` index-pair selector on a nonempty linearly ordered finite vertex type,
breaking ties by choosing the smallest index (matching MATLAB `max` in lines 10–11 of `eKG1`). -/
noncomputable def eKG1Pair {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (K : ℕ) : V × V :=
  let h₁ := argmaxFirst (harmonicKIn A K)
  (h₁, argmaxFirst (fun j ↦ harmonicKOut A K j * A h₁ j))

/-- Definitional unfolding of `eKG1Pair`. -/
theorem eKG1Pair_def {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (K : ℕ) :
    eKG1Pair A K =
      let h₁ := argmaxFirst (harmonicKIn A K)
      (h₁, argmaxFirst (fun j ↦ harmonicKOut A K j * A h₁ j)) := by rfl

/-- Exact specification of `eKG1Pair`: it satisfies `IsEKG1Pair` and chooses the least maximizer
in each stage. -/
theorem eKG1Pair_spec {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (K : ℕ) :
    let p := eKG1Pair A K
    IsEKG1Pair A K p.1 p.2 ∧
      (∀ i : V, harmonicKIn A K p.1 ≤ harmonicKIn A K i → p.1 ≤ i) ∧
      (∀ j : V, harmonicKOut A K p.2 * A p.1 p.2 ≤ harmonicKOut A K j * A p.1 j → p.2 ≤ j) := by
  intro p
  have hp1 : p.1 = argmaxFirst (harmonicKIn A K) := rfl
  have hp2 : p.2 = argmaxFirst (fun j ↦ harmonicKOut A K j * A p.1 j) := rfl
  obtain ⟨hmax1, hmin1⟩ := argmaxFirst_spec (harmonicKIn A K)
  obtain ⟨hmax2, hmin2⟩ := argmaxFirst_spec (fun j ↦ harmonicKOut A K j * A p.1 j)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mem_harmonicKCenterIn_iff, hp1]; exact hmax1
  · rw [hp2]; exact hmax2
  · rw [hp1]; exact hmin1
  · rw [hp2]; exact hmin2

/-- **Algorithm `eKG1` (Section 4.1.1, lines 733–753)**: returns the perturbed adjacency matrix
(halving `(h₁, h₂)` when `flagsym = false`, or both `(h₁, h₂)` and `(h₂, h₁)` when
`flagsym = true`) paired with the initial global `K`-efficiency `globalKEfficiency A K`. -/
noncomputable def eKG1 {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (flagsym : Bool) (K : ℕ) : Matrix V V ℝ × ℝ :=
  let p := eKG1Pair A K
  (if flagsym then halveSymmEdge A p.1 p.2 else halveEdge A p.1 p.2, globalKEfficiency A K)

/-- Definitional unfolding of `eKG1`. -/
theorem eKG1_def {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (flagsym : Bool) (K : ℕ) :
    eKG1 A flagsym K =
      let p := eKG1Pair A K
      (if flagsym then halveSymmEdge A p.1 p.2 else halveEdge A p.1 p.2,
        globalKEfficiency A K) := by rfl

/-- The second output of `eKG1 A flagsym K` is the initial global `K`-efficiency
`globalKEfficiency A K`. -/
@[simp]
theorem eKG1_snd {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (flagsym : Bool) (K : ℕ) :
    (eKG1 A flagsym K).2 = globalKEfficiency A K := by rfl

/-- Rank-one update representation `\eqref{Atilde1}` for the directed branch `flagsym = false` of
`eKG1`. -/
theorem eKG1_fst_eq_add_vecMulVec_of_false {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (K : ℕ) :
    let p := eKG1Pair A K
    (eKG1 A false K).1 =
      A + (-A p.1 p.2 / 2) • vecMulVec (Pi.single p.1 1) (Pi.single p.2 1) := by
  rw [eKG1_def]; dsimp only
  exact halveEdge_eq_add_vecMulVec A _ _

/-- Rank-two symmetric update representation `\eqref{Atilde2}` for the undirected branch
`flagsym = true` of `eKG1`. -/
theorem eKG1_fst_eq_add_vecMulVec_of_true {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (K : ℕ)
    (hdiag : let p := eKG1Pair A K; p.1 ≠ p.2 ∨ A p.1 p.1 = 0) :
    let p := eKG1Pair A K
    (eKG1 A true K).1 =
      A + (-A p.1 p.2 / 2) •
        (vecMulVec (Pi.single p.1 1) (Pi.single p.2 1) +
          vecMulVec (Pi.single p.2 1) (Pi.single p.1 1)) := by
  rw [eKG1_def]; dsimp only
  exact halveSymmEdge_eq_add_vecMulVec hA hdiag

/-- Applying `eKG1` to any simple weight matrix `A` preserves `IsSimpleWeightMatrix` and does not
decrease `globalKEfficiency`. -/
theorem isSimpleWeightMatrix_globalKEfficiency_le_eKG1 {V : Type*} [Fintype V] [LinearOrder V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (flagsym : Bool) (K : ℕ) :
    IsSimpleWeightMatrix (eKG1 A flagsym K).1 ∧
      (eKG1 A flagsym K).2 ≤ globalKEfficiency (eKG1 A flagsym K).1 K := by
  rw [eKG1_def]; dsimp only
  cases flagsym
  · exact ⟨isSimpleWeightMatrix_halveEdge hA _ _,
      globalKEfficiency_le_halveEdge hA _ _ K⟩
  · exact ⟨isSimpleWeightMatrix_halveSymmEdge hA _ _,
      globalKEfficiency_le_halveSymmEdge hA _ _ K⟩

end EKG1

end Papers.arxiv_2305_07978
