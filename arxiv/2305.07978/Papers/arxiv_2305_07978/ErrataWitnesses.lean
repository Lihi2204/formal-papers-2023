module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_07978.HarmonicEfficiency
public import Papers.arxiv_2305_07978.PowersVsTropical
public import Papers.arxiv_2305_07978.BellmanFordAndGraphDist

import Mathlib.Tactic.FinCases

/-!
# Formalization Notes Counterexamples for `arXiv:2305.07978v1`

This module provides compiling Lean counterexamples on genuine `SimpleGraph` and `Matrix`
carriers satisfying every standing assumption of Silvia Noschese and Lothar Reichel, *Network
analysis with the aid of the path length matrix* (`arXiv:2305.07978v1`), establishing the exact
mathematical boundaries repaired in `MinPlusPathLength`, `BellmanFordAndGraphDist`,
`PowersVsTropical`, and `CentralityAndMeasures`.

## Main declarations

- `erratum_weighted_stabilization_bound`: refutes the unguarded `1 ≤ kHat < n - 1` bound and
  omitted reachability assumption on `pathGraph 3`, `pathGraph 2`, and a disconnected `Fin 3`
  simple weight matrix (`main.tex`, lines 156–161).
- `erratum_alg1_negative_weights`: exhibits an undirected zero-diagonal matrix on `Fin 3` with a
  negative weight `-1` for which Algorithm 1 (`pathlengthMatrixAlg`) diverges from
  `pathLengthMatrix` and ignores negative 2-cycles (`main.tex`, lines 176–177 and 197–209).
- `erratum_unweighted_diam_completeGraph_fin3`: shows that breaking inside the `1 : level - 1` loop
  and returning `count + 1` yields `2` rather than `1` on `K_3` (`main.tex`, lines 219–222).
- `erratum_prop1_diag_counterexample`: refutes Proposition 1 when `i = j` on
  `pathGraph 3` (`main.tex`, lines 331–343).
- `erratum_closeness_vec_not_scalar`: shows that `A^{n-1,\star} \mathbf{1}_0` is a non-constant
  vector rather than the scalar denominator on `pathGraph 2` (`main.tex`, line 465).
- `erratum_wilkinson_left_right_swap`: exhibits a `Fin 3` directed weighted matrix with positive
  Perron root `2` whose left and right Perron vectors differ, showing that pairing left-first `u`
  with right-second `v` as `u vᵀ` swaps the Wilkinson perturbation `v uᵀ` (`main.tex`,
  lines 761–763 vs. line 796).

## Source correspondence

Corresponds to the six entries in `README.md#formalization-notes` for
`main.tex` (`arXiv:2305.07978v1`, staged `2023-05-13`).

## Formalization Notes

All declarations in this file are formal counterexample witnesses for the documented discrepancies
in `main.tex`.
-/

public section

namespace Papers.arxiv_2305_07978

open Matrix SimpleGraph

/-- **Erratum witness (Section 1, lines 156–161)**:
1. Even on the connected path graph `pathGraph 3` (`n = 3`), `0 ≠ 2`, yet no `kHat` with
   `1 ≤ kHat < 3 - 1` makes `pathLengthMatrix ((pathGraph 3).adjMatrix ℝ) kHat 0 2` finite.
2. On `pathGraph 2` (`n = 2`), the range `1 ≤ kHat < 2 - 1` is empty.
3. Without a connectedness/reachability assumption, the disconnected symmetric simple weight
   matrix `B` on `Fin 3` has `pathLengthMatrix B k 0 2 = ⊤` for all `k`. -/
theorem erratum_weighted_stabilization_bound :
    ((0 : Fin 3) ≠ 2 ∧ (pathGraph 3).Connected ∧
      ∀ kHat : ℕ, 1 ≤ kHat → kHat < Fintype.card (Fin 3) - 1 →
        pathLengthMatrix ((pathGraph 3).adjMatrix ℝ) kHat 0 2 = ⊤) ∧
    ((pathGraph 2).Connected ∧
      ¬ ∃ kHat : ℕ, 1 ≤ kHat ∧ kHat < Fintype.card (Fin 2) - 1) ∧
    (∃ B : Matrix (Fin 3) (Fin 3) ℝ,
      IsSimpleWeightMatrix B ∧ B.IsSymm ∧ (0 : Fin 3) ≠ 2 ∧
        ∀ k : ℕ, pathLengthMatrix B k 0 2 = ⊤) := by
  refine ⟨⟨by decide, connected_pathGraph_add_one 2, fun kHat hk1 hk2 ↦ ?_⟩,
      ⟨connected_pathGraph_add_one 1, fun ⟨kHat, hk1, hk2⟩ ↦ by simp at hk2; omega⟩, ?_⟩
  · have hk_eq : kHat = 1 := by simp at hk2; omega
    subst hk_eq
    rw [pathLengthMatrix_one_of_ne _ (by decide)]
    simp [SimpleGraph.adjMatrix_apply, pathGraph_adj]
  · let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    refine ⟨B, isSimpleWeightMatrix_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ?_, by decide, fun k ↦ ?_⟩
    · dsimp only [B, Matrix.of_apply]; split_ifs <;> norm_num
    · fin_cases i <;> simp [B]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    · refine pathLengthMatrix_eq_top_of_cut ({0, 1} : Set (Fin 3)) (fun i hi j hj ↦ ?_) k
        (by simp) (by simp)
      rcases hi with rfl | rfl <;> fin_cases j <;> simp_all [B]

/-- **Erratum witness (Section 1, lines 219–222)**: on `completeGraph (Fin 3)` (`diam = 1`),
entering the `for count = 1 : n - 2` loop and returning `count + 1` on the first iteration yields
`2 ≠ 1`, whereas `unweightedDiamAlg` returns `1`. -/
theorem erratum_unweighted_diam_completeGraph_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let B : Matrix (Fin 3) (Fin 3) (WithTop ℝ) :=
      Matrix.of fun i j : Fin 3 ↦
        if (G.adjMatrix ℝ) i j = 0 ∧ i ≠ j then ⊤ else ((G.adjMatrix ℝ) i j : WithTop ℝ)
    G.Connected ∧ G.diam = 1 ∧
      unweightedDiamLoop B (Fintype.card (Fin 3) - 2) 1 (B, Matrix.of fun _ _ ↦ ⊤) = 2 ∧
      unweightedDiamAlg (G.adjMatrix ℝ) = 1 := by
  intro G B
  have hGconn : G.Connected := connected_top
  have hdiam : G.diam = 1 := by
    have hed : G.ediam = 1 := by
      refine le_antisymm (G.ediam_le_iff.mpr fun u v ↦ ?_) ?_
      · by_cases huv : u = v
        · subst huv; simp
        · exact (edist_eq_one_iff_adj.mpr huv).le
      · exact (edist_eq_one_iff_adj.mpr (by decide : G.Adj 0 1)).symm.trans_le edist_le_ediam
    simp [SimpleGraph.diam, hed]
  have halg : unweightedDiamAlg (G.adjMatrix ℝ) = 1 := by
    rw [unweightedDiamAlg_eq_diam G hGconn, hdiam]
  have hB : ∀ i j : Fin 3, B i j = if i = j then (0 : WithTop ℝ) else 1 := fun i j ↦ by
    dsimp only [B, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [SimpleGraph.adjMatrix_apply]
    · have hadj : G.Adj i j := hij
      simp [SimpleGraph.adjMatrix_apply, hadj, hij]
  have hstep_ne_top : ∀ i j : Fin 3,
      (pathlengthStep B (B, Matrix.of fun _ _ ↦ ⊤)).1 i j ≠ ⊤ := fun i j ↦ by
    rw [pathlengthStep_def]
    dsimp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ne_eq, not_false_eq_true, ↓reduceIte]
      have hBne : B i j ≠ ⊤ := by simp [hB i j, hij]
      have hinf_le :
          (Finset.univ.filter fun k : Fin 3 ↦ B k j ≠ ⊤ ∧ k ≠ j).inf
            (fun k ↦ B i k + B k j) ≤ B i i + B i j :=
        Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hBne, hij⟩)
      have htop_lt : B i i + B i j < ⊤ := by
        rw [hB i i, hB i j]
        simp [hij]
      exact ne_top_of_le_ne_top htop_lt.ne (min_le_of_right_le hinf_le)
  have hloop :
      unweightedDiamLoop B (Fintype.card (Fin 3) - 2) 1 (B, Matrix.of fun _ _ ↦ ⊤) = 2 := by
    rw [show Fintype.card (Fin 3) - 2 = 0 + 1 by decide, unweightedDiamLoop_succ]
    have hflt : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        (pathlengthStep B (B, Matrix.of fun _ _ ↦ ⊤)).1 p.1 p.2 = ⊤) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; exact fun p _ ↦ hstep_ne_top p.1 p.2
    simp [hflt]
  exact ⟨hGconn, hdiam, hloop, halg⟩

/-- **Erratum witness (Section 2, Proposition 1 `\label{fnnz}`, lines 331–343)**:
on `pathGraph 3` (`Fin 3`) at diagonal pair `(0, 0)`, `kHat = 2` (`1 ≤ 2 < 3`) is the smallest
positive power with `(G.adjMatrix ℝ ^ kHat) 0 0 > 0` (`= 1`), yet `a_{00}^{(1,⋆)} = 0 ≠ ⊤`,
`a_{00}^{(2,⋆)} = 0 ≠ 2`, and `G.dist 0 0 = 0 ≠ 2`. -/
theorem erratum_prop1_diag_counterexample :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    1 ≤ (2 : ℕ) ∧ (2 : ℕ) < Fintype.card (Fin 3) ∧
      (∀ h : ℕ, 1 ≤ h → h < 2 → (G.adjMatrix ℝ ^ h) 0 0 = 0) ∧
      (G.adjMatrix ℝ ^ 2) 0 0 = 1 ∧
      (0 : ℝ) < (G.adjMatrix ℝ ^ 2) 0 0 ∧
      pathLengthMatrix (G.adjMatrix ℝ) 1 0 0 ≠ ⊤ ∧
      pathLengthMatrix (G.adjMatrix ℝ) 2 0 0 ≠ ((2 : ℝ) : WithTop ℝ) ∧
      G.dist 0 0 ≠ 2 := by
  intro G
  have hpow1 : (G.adjMatrix ℝ ^ 1) 0 0 = 0 := by
    simp [pow_one, SimpleGraph.adjMatrix_apply]
  have hpow2 : (G.adjMatrix ℝ ^ 2) 0 0 = 1 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    have h01 : G.Adj 0 1 := by simp [G, pathGraph_adj]
    have h10 : G.Adj 1 0 := h01.symm
    have h02 : ¬ G.Adj 0 2 := by simp [G, pathGraph_adj]
    have h20 : ¬ G.Adj 2 0 := fun h ↦ h02 h.symm
    simp [SimpleGraph.adjMatrix_apply, h01, h10, h02, h20]
  have hd1 : pathLengthMatrix (G.adjMatrix ℝ) 1 0 0 = 0 := by
    rw [pathLengthMatrix_one_diag]
  have hd2 : pathLengthMatrix (G.adjMatrix ℝ) 2 0 0 = 0 := by
    rw [pathLengthMatrix_diag_eq_zero (isSimpleWeightMatrix_adjMatrix G)]
  refine ⟨by decide, by decide, fun h hh1 hh2 ↦ ?_, hpow2, by rw [hpow2]; norm_num,
    by rw [hd1]; exact WithTop.coe_ne_top, by rw [hd2]; norm_num, by simp⟩
  have heq : h = 1 := by omega
  subst heq; exact hpow1

/-- **Erratum witness (Section 3.1, line 465)**: on `pathGraph 2` (`Fin 2`), `A^{1,⋆} \mathbf{1}_0`
is the non-constant column vector `![0, 1]` rather than the scalar denominator `1`, whereas
`((A^{1,⋆} \mathbf{1})_0)⁻¹ = 1 = closenessOut A 0`. -/
theorem erratum_closeness_vec_not_scalar :
    let A := (pathGraph 2).adjMatrix ℝ
    (pathLengthMatrixReal A 1 *ᵥ Pi.single 0 (1 : ℝ)) 0 = 0 ∧
      (pathLengthMatrixReal A 1 *ᵥ Pi.single 0 (1 : ℝ)) 1 = 1 ∧
      ((pathLengthMatrixReal A 1 *ᵥ fun _ ↦ (1 : ℝ)) 0)⁻¹ = 1 ∧
      closenessOut A 0 = 1 := by
  intro A
  have h00 : pathLengthMatrixReal A 1 0 0 = 0 :=
    pathLengthMatrixReal_diag (isSimpleWeightMatrix_adjMatrix (pathGraph 2)) 1 0
  have h10 : pathLengthMatrixReal A 1 1 0 = 1 := by
    rw [pathLengthMatrixReal_apply, pathLengthMatrix_one_of_ne A (by decide)]
    simp [A, SimpleGraph.adjMatrix_apply, pathGraph_adj]
  have h01 : pathLengthMatrixReal A 1 0 1 = 1 := by
    rw [pathLengthMatrixReal_apply, pathLengthMatrix_one_of_ne A (by decide)]
    simp [A, SimpleGraph.adjMatrix_apply, pathGraph_adj]
  have hcl : closenessOut A 0 = 1 := by
    rw [closenessOut_def, Fintype.card_fin]
    have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [her, Finset.sum_singleton]
    have h01' : WithTop.untopD 0 (pathLengthMatrix A (2 - 1) 0 1) = 1 := by simpa using h01
    rw [h01', inv_one]
  refine ⟨?_, ?_, ?_, hcl⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, Fin.isValue]
    rw [h00, h01]
    norm_num
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, Fin.isValue]
    rw [h10]
    norm_num
  · have hcl_eq := closenessOut_eq_inv_mulVec_ones (isSimpleWeightMatrix_adjMatrix (pathGraph 2)) 0
    have hcard : Fintype.card (Fin 2) - 1 = 1 := rfl
    rw [hcard] at hcl_eq
    rw [← hcl_eq]
    exact hcl

/-- **Erratum witness (Section 1, lines 176–177 and Algorithm 1 lines 197, 207–209)**:
on the undirected zero-diagonal symmetric weighted graph `A` on `Fin 3` with edge weights
`0 ↔ 1` equal to `-1` and `1 ↔ 2` equal to `1`, `pathLengthMatrix A 2 0 0 = -2` (reflecting the
negative 2-cycle `0 → 1 → 0`), whereas Algorithm 1 resets diagonal entries to `0` and leaves
`pathlengthMatrixAlg A 2 0 0 = 0` and
`pathlengthMatrixAlg A 3 0 1 = -1 ≠ -3 = pathLengthMatrix A 3 0 1`. -/
theorem erratum_alg1_negative_weights :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1
        else 0
    A.IsSymm ∧ (∀ i, A i i = 0) ∧
      pathLengthMatrix A 2 0 0 = ((-2 : ℝ) : WithTop ℝ) ∧
      pathlengthMatrixAlg A 2 0 0 = (0 : WithTop ℝ) ∧
      pathLengthMatrix A 3 0 1 = ((-3 : ℝ) : WithTop ℝ) ∧
      pathlengthMatrixAlg A 3 0 1 = ((-1 : ℝ) : WithTop ℝ) := by
  intro A
  have hsymm : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by fin_cases i <;> simp [A]
  have h1_00 : pathLengthMatrix A 1 0 0 = 0 := pathLengthMatrix_one_diag A 0
  have h1_01 : pathLengthMatrix A 1 0 1 = ((-1 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_one_of_ne A (by decide)]; simp [A]
  have h1_02 : pathLengthMatrix A 1 0 2 = ⊤ := by
    rw [pathLengthMatrix_one_of_ne A (by decide)]; simp [A]
  have h1_10 : pathLengthMatrix A 1 1 0 = ((-1 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_one_of_ne A (by decide)]; simp [A]
  have h1_11 : pathLengthMatrix A 1 1 1 = 0 := pathLengthMatrix_one_diag A 1
  have h1_12 : pathLengthMatrix A 1 1 2 = ((1 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_one_of_ne A (by decide)]; simp [A]
  have h1_20 : pathLengthMatrix A 1 2 0 = ⊤ := by
    rw [pathLengthMatrix_one_of_ne A (by decide)]; simp [A]
  have h1_21 : pathLengthMatrix A 1 2 1 = ((1 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_one_of_ne A (by decide)]; simp [A]
  have h1_22 : pathLengthMatrix A 1 2 2 = 0 := pathLengthMatrix_one_diag A 2
  have hinf3 : ∀ f : Fin 3 → WithTop ℝ, Finset.univ.inf f = min (f 0) (min (f 1) (f 2)) := fun f ↦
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
  have h2_00 : pathLengthMatrix A 2 0 0 = ((-2 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_succ_apply, hinf3, h1_00, h1_01, h1_10, h1_02, h1_20, add_top,
      min_top_right, zero_add, ← WithTop.coe_add, ← WithTop.coe_zero, hmin_coe]
    norm_num
  have h2_01 : pathLengthMatrix A 2 0 1 = ((-1 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_succ_apply, hinf3, h1_00, h1_01, h1_11, h1_02, h1_21, top_add,
      min_top_right, zero_add, add_zero, hmin_coe]
    norm_num
  have h2_02 : pathLengthMatrix A 2 0 2 = (0 : WithTop ℝ) := by
    rw [pathLengthMatrix_succ_apply, hinf3, h1_00, h1_02, h1_01, h1_12, h1_22, zero_add, add_zero,
      min_top_left, ← WithTop.coe_add]
    norm_num
  have h3_01 : pathLengthMatrix A 3 0 1 = ((-3 : ℝ) : WithTop ℝ) := by
    rw [pathLengthMatrix_succ_apply, hinf3, h2_00, h2_01, h2_02, h1_01, h1_11, h1_21,
      add_zero, zero_add, ← WithTop.coe_add, hmin_coe, hmin_coe]
    norm_num
  let B : Matrix (Fin 3) (Fin 3) (WithTop ℝ) :=
    Matrix.of fun i j ↦ if A i j = 0 ∧ i ≠ j then ⊤ else (A i j : WithTop ℝ)
  have hB : B = pathLengthMatrix A 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [B, hdiag i]
    · rw [pathLengthMatrix_one_of_ne A hij]; simp [B, hij]
  have halg2_00 : pathlengthMatrixAlg A 2 0 0 = 0 := by
    rw [pathlengthMatrixAlg_def]; dsimp only
    rw [show (2 - 1 : ℕ) = 1 by rfl, Function.iterate_one, pathlengthStep_def]
    simp
  have halg3_01 : pathlengthMatrixAlg A 3 0 1 = ((-1 : ℝ) : WithTop ℝ) := by
    rw [pathlengthMatrixAlg_def]; dsimp only
    rw [show (3 - 1 : ℕ) = 2 by rfl, Function.iterate_succ_apply', Function.iterate_one]
    change (pathlengthStep B (pathlengthStep B (B, Matrix.of fun _ _ ↦ ⊤))).1 0 1 = _
    have hA1_00 : (pathlengthStep B (B, Matrix.of fun _ _ ↦ ⊤)).1 0 0 = 0 := by
      rw [pathlengthStep_def]; simp
    have hfilt2 : (Finset.univ.filter fun k : Fin 3 ↦ B k 2 ≠ ⊤ ∧ k ≠ 2) = {1} := by
      ext k; fin_cases k <;> rw [Finset.mem_filter, Finset.mem_singleton]
      · refine ⟨fun h ↦ (h.2.1 (by dsimp; rw [hB, h1_02])).elim, fun h ↦ by cases h⟩
      · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨Finset.mem_univ _, ?_, by decide⟩⟩
        dsimp; rw [hB, h1_12]; exact WithTop.coe_ne_top
      · simp
    have hfilt1 : (Finset.univ.filter fun k : Fin 3 ↦ B k 1 ≠ ⊤ ∧ k ≠ 1) = {0, 2} := by
      ext k; fin_cases k <;> rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨Finset.mem_univ _, ?_, by decide⟩⟩
        dsimp; rw [hB, h1_01]; exact WithTop.coe_ne_top
      · simp
      · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨Finset.mem_univ _, ?_, by decide⟩⟩
        dsimp; rw [hB, h1_21]; exact WithTop.coe_ne_top
    have hA1_02 : (pathlengthStep B (B, Matrix.of fun _ _ ↦ ⊤)).1 0 2 = 0 := by
      rw [pathlengthStep_def]; dsimp only [Matrix.of_apply]
      have hne02 : (2 : Fin 3) ≠ 0 := by decide
      have hne02' : (0 : Fin 3) ≠ 2 := by decide
      simp only [hne02, hne02', ne_eq, not_false_eq_true, ↓reduceIte]
      rw [hfilt2, Finset.inf_singleton, hB, h1_01, h1_12, ← WithTop.coe_add]
      norm_num
    have hC1_01 : (pathlengthStep B (B, Matrix.of fun _ _ ↦ ⊤)).2 0 1 = ((-1 : ℝ) : WithTop ℝ) := by
      rw [pathlengthStep_def]; dsimp only [Matrix.of_apply]
      have hne10 : (1 : Fin 3) ≠ 0 := by decide
      simp only [hne10, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [hfilt1, Finset.inf_insert, Finset.inf_singleton, hB, h1_00, h1_01, h1_02, h1_21,
        top_add, min_top_right, zero_add]
      norm_num
    rw [pathlengthStep_def]; dsimp only [Matrix.of_apply]
    have hne01 : (0 : Fin 3) ≠ 1 := by decide
    have hne10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [hne01, hne10, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [hC1_01, hfilt1, Finset.inf_insert, Finset.inf_singleton, hA1_00, hA1_02, hB, h1_01, h1_21,
      zero_add, zero_add, hmin_coe, hmin_coe]
    norm_num
  exact ⟨hsymm, hdiag, h2_00, halg2_00, h3_01, halg3_01⟩

/-- **Erratum witness (Section 4.1.2, lines 761–763 vs. line 796)**:
line 762 labels `x_K` and `y_K` as the *left* and *right* Perron vectors in that order and writes
`W_K = y_K x_K^T`, whereas MATLAB `[X,D,Y] = eig(Pr)` in line 796 returns right eigenvectors in `X`
and left eigenvectors in `Y` so `W = y x'` puts the left Perron vector on the left and the right
Perron vector on the right. On the asymmetric `Fin 3` directed weighted matrix
`M = !![0, 4, 0; 0, 0, 2; 1, 0, 0]` with Perron root `ρ = 2`, right Perron vector `u = ![2, 1, 1]`,
and left Perron vector `v = ![1, 2, 2]`, the swapped outer product `vecMulVec u v` disagrees with
the true Wilkinson matrix `vecMulVec v u` at `(0, 1)` (`4 ≠ 1`). -/
theorem erratum_wilkinson_left_right_swap :
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 4, 0; 0, 0, 2; 1, 0, 0]
    let u : Fin 3 → ℝ := ![2, 1, 1]
    let v : Fin 3 → ℝ := ![1, 2, 2]
    let ρ : ℝ := 2
    IsSimpleWeightMatrix M ∧
      (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      M *ᵥ u = ρ • u ∧
      Mᵀ *ᵥ v = ρ • v ∧
      (vecMulVec u v) 0 1 = 4 ∧
      (vecMulVec v u) 0 1 = 1 ∧
      vecMulVec u v ≠ vecMulVec v u := by
  intro M u v ρ
  refine ⟨isSimpleWeightMatrix_iff.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [M]
  · fin_cases i <;> simp [M]
  · fin_cases i <;> simp [u]
  · fin_cases i <;> simp [v]
  · ext i
    fin_cases i <;>
      simp [M, u, ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  · ext i
    fin_cases i <;>
      simp [M, v, ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  · simp [u, v]; norm_num
  · simp [u, v]
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [u, v] at h01
    norm_num at h01

end Papers.arxiv_2305_07978
